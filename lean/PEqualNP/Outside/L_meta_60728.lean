import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60728

def unpack (packed width index : Nat) : Nat :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)

def decodeNode (parentWidth width packed index : Nat) : Nat × Nat :=
  let entry := unpack packed width index
  (entry &&& ((1 <<< parentWidth) - 1), entry >>> parentWidth)

def treeBlock (start count : Nat) (check : Nat → Bool) : Bool :=
  (Nat.rec (motive := fun _ => Nat → Bool) (fun _ => true)
    (fun _ next i => check i && next (i + 1)) count) start

theorem treeBlock_at {start count i : Nat} {check : Nat → Bool}
    (h : treeBlock start count check = true) (lo : start ≤ i) (hi : i < start + count) :
    check i = true := by
  induction count generalizing start with
  | zero => omega
  | succ count ih =>
    change (check start && treeBlock (start + 1) count check) = true at h
    rcases Bool.and_eq_true_iff.mp h with ⟨here, rest⟩
    by_cases eq : i = start
    · simpa [eq] using here
    · exact ih rest (by omega) (by omega)

theorem treeBlock_merge {start left right : Nat} {check : Nat → Bool}
    (a : treeBlock start left check = true)
    (b : treeBlock (start + left) right check = true) :
    treeBlock start (left + right) check = true := by
  induction left generalizing start with
  | zero => simpa using b
  | succ left ih =>
    rw [Nat.succ_add]
    change (check start && treeBlock (start + 1) (left + right) check) = true
    change (check start && treeBlock (start + 1) left check) = true at a
    rcases Bool.and_eq_true_iff.mp a with ⟨here, rest⟩
    exact Bool.and_eq_true_iff.mpr ⟨here, ih rest (by
      simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using b)⟩

def rootWords (base : List Nat) (token : Nat) : List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token

def rootState (base : List Nat) (fuel token : Nat) : (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (fuel, rootWords base token, [])

def insertWord (w : Nat) (ws : List Nat) : List Nat :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws

def childState (mask token : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, history) := state
  let keep := token % 4
  let op := (token / 4) % 3
  let a := token / (4 * 3 * 64)
  let b := (token / (4 * 3)) % 64
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else
    let x := ws.getD a 0
    let y := ws.getD b 0
    let w := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
    if w == 0 || w == mask || ws.contains w then none
    else
      let rest := if keep.testBit 0 then ws else ws.erase x
      let rest := if op == 2 || keep.testBit 1 then rest else rest.erase y
      some (fuel - 1, insertWord w rest, (w, x, y) :: history)

def gateToken (a b op keep : Nat) : Nat := ((a * 64 + b) * 3 + op) * 4 + keep

def stockWord (mask : Nat) (stock : List Nat) (needed : List Nat) (word : Nat) : List Nat :=
  let v := word &&& mask
  if v == 0 || v == mask || stock.contains v || needed.contains v then needed
  else v :: needed

def recipeStart (mask : Nat) (stock words : List Nat) : List Nat :=
  (List.rec (motive := fun _ => List Nat → List Nat) id
    (fun word _ next seen => next (stockWord mask stock seen word)) words) []

def recipeClosure (mask : Nat) (stock : List Nat) (history : List (Nat × Nat × Nat))
    (start : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) id
    (fun (out, a, b) _ next seen =>
      next (if seen.contains (out &&& mask) then stockWord mask stock (stockWord mask stock seen a) b else seen))
    history start

def recipeNeeded (mask : Nat) (stock words : List Nat) (history : List (Nat × Nat × Nat)) :
    List Nat :=
  recipeClosure mask stock history (recipeStart mask stock words)

def maskFlat (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask

def flatCount (mask : Nat) (words : List Nat) : Nat :=
  List.rec 0 (fun word _ count => if maskFlat mask word then count + 1 else count) words

def availableB (mask : Nat) (bank : List Nat) (w : Nat) : Bool :=
  w == 0 || w == mask || bank.contains w

def recipeGate (mask : Nat) (bank : List Nat) (w a b : Nat) : Bool :=
  availableB mask bank a &&
    ((w == mask ^^^ a) || (availableB mask bank b && (w == a &&& b || w == a ||| b)))

def replayRecipes (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := w &&& mask
      if needed.contains v && !availableB mask bank v &&
          recipeGate mask bank v (a &&& mask) (b &&& mask) then
        v :: next (v :: bank)
      else next bank) recipes bank

def boundCloses (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    (let remaining := fuel - flatCount mask ws
     if remaining < lower then
       let start := recipeStart mask stock ws
       if start.length + remaining < lower then
         let needed := recipeClosure mask stock history start
         if needed.length + remaining < lower then
           let replay := replayRecipes mask needed history.reverse stock
           (replay.length + remaining < lower) &&
             ws.all (fun w => availableB mask (replay ++ stock) (w &&& mask))
         else false
       else false
     else false)

def knownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => boundCloses target state bound || later) bounds

def AvailableWord (mask : Nat) (bank : List Nat) (word : Nat) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank

def GateWord (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  (∃ a, AvailableWord mask bank a ∧ out = mask ^^^ a) ∨
  (∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b))

def WordBuilds (mask : Nat) (roots : List Nat) : List Nat → Prop
  | [] => True
  | w :: ws => GateWord mask roots w ∧ WordBuilds mask (w :: roots) ws

def Lower (mask : Nat) (roots : List Nat) (target : Nat) (minimum : Nat) : Prop :=
  ∀ values, WordBuilds mask roots values →
    AvailableWord mask (values ++ roots) target → minimum ≤ values.length

def Known (bounds : List (Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ bound ∈ bounds, Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1

theorem restrictWord (mask : Nat) (word : Nat) : word &&& mask &&& mask = word &&& mask := by
  simp

theorem projectGate {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots : List Nat} {out : Nat} (gate : GateWord mask roots out) :
    GateWord cut (roots.map (· &&& cut)) (out &&& cut) := by
  have av {word : Nat} (ha : AvailableWord mask roots word) :
      AvailableWord cut (roots.map (· &&& cut)) (word &&& cut) := by
    rcases ha with rfl | rfl | hm
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl submask)
    · exact Or.inr (Or.inr (List.mem_map_of_mem hm))
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq | eq⟩
  · refine Or.inl ⟨a &&& cut, av ha, ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    have cutAt := congrArg (fun n : Nat => n.testBit i) submask
    simp only [Nat.testBit_and, Nat.testBit_xor] at cutAt ⊢
    cases h : cut.testBit i
    · simp
    · simp [h] at cutAt
      simp [cutAt]
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inl ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    cases cut.testBit i <;> simp
  · subst out
    refine Or.inr ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inr ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases cut.testBit i <;> simp

theorem projectBuilds {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots values : List Nat} (builds : WordBuilds mask roots values) :
    WordBuilds cut (roots.map (· &&& cut)) (values.map (· &&& cut)) := by
  induction values generalizing roots with
  | nil => trivial
  | cons w ws ih =>
    exact ⟨projectGate submask builds.1, ih builds.2⟩

theorem availableWeaken {mask : Nat} {small big : List Nat} {w : Nat}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (av : AvailableWord mask small w) : AvailableWord mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h

theorem gateWeaken {mask : Nat} {small big : List Nat} {out : Nat}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (gate : GateWord mask small out) : GateWord mask big out := by
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq⟩
  · exact Or.inl ⟨a, availableWeaken sub ha, rfl⟩
  · exact Or.inr ⟨a, b, availableWeaken sub ha, availableWeaken sub hb, eq⟩

theorem extendKnown {bound : (Nat × List Nat × Nat × Nat)} {bounds : List (Nat × List Nat × Nat × Nat)}
    (old : Known bounds)
    (new : Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1) :
    Known (bound :: bounds) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact new
  · exact old _ h

def AgreesAt (i j : Nat) (word : Nat) : Prop :=
  word.testBit i = word.testBit j

theorem agreesAvailable {i j mask : Nat} {bank : List Nat} {word : Nat}
    (m : AgreesAt i j mask) (all : ∀ w ∈ bank, AgreesAt i j w)
    (av : AvailableWord mask bank word) : AgreesAt i j word := by
  rcases av with rfl | rfl | h
  · simp [AgreesAt]
  · exact m
  · exact all _ h

theorem agreesGate {i j mask : Nat} {bank : List Nat} {word : Nat}
    (m : AgreesAt i j mask) (all : ∀ w ∈ bank, AgreesAt i j w)
    (gate : GateWord mask bank word) : AgreesAt i j word := by
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq | eq⟩
  · simp only [AgreesAt, Nat.testBit_xor] at m ⊢
    rw [m, show a.testBit i = a.testBit j from agreesAvailable m all ha]
  · subst word
    simp only [AgreesAt, Nat.testBit_and]
    rw [show a.testBit i = a.testBit j from agreesAvailable m all ha,
      show b.testBit i = b.testBit j from agreesAvailable m all hb]
  · subst word
    simp only [AgreesAt, Nat.testBit_or]
    rw [show a.testBit i = a.testBit j from agreesAvailable m all ha,
      show b.testBit i = b.testBit j from agreesAvailable m all hb]

theorem agreesBuilds {i j mask : Nat} {roots values : List Nat} {word : Nat}
    (m : AgreesAt i j mask) (all : ∀ w ∈ roots, AgreesAt i j w)
    (builds : WordBuilds mask roots values)
    (av : AvailableWord mask (values ++ roots) word) : AgreesAt i j word := by
  induction values generalizing roots with
  | nil => exact agreesAvailable m all av
  | cons v vs ih =>
    have vg := agreesGate m all builds.1
    have hc : ∀ w ∈ v :: roots, AgreesAt i j w := by
      intro w h
      rcases List.mem_cons.mp h with rfl | mem
      · exact vg
      · exact all _ mem
    apply ih hc builds.2
    rcases av with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (by
        simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using h))

theorem buildsMap {m n : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots : List Nat} {bank : List Nat}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    {values : List Nat} (h : WordBuilds m roots values) :
    WordBuilds n bank (values.map f) := by
  have av {bank roots : List Nat} {v : Nat}
      (src : ∀ v ∈ roots, AvailableWord n bank (f v))
      (h : AvailableWord m roots v) : AvailableWord n bank (f v) := by
    rcases h with rfl | rfl | hv
    · exact Or.inl zero
    · exact Or.inr (Or.inl ones)
    · exact src _ hv
  induction values generalizing roots bank with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨?_, ih ?_ h.2⟩
    · rcases h.1 with ⟨a, ha, eq⟩ | ⟨a, b, ha, hb, eq | eq⟩
      · exact Or.inl ⟨f a, av supply ha, eq ▸ invert a⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inl (eq ▸ meet a b)⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inr (eq ▸ join a b)⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inr List.mem_cons_self)
      · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

theorem lowerMap {m n : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Nat} {goal : Nat} {minimum : Nat}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    (bound : Lower n bank (f goal) minimum) :
    Lower m roots goal minimum := by
  intro values build hit
  suffices AvailableWord n (values.map f ++ bank) (f goal) by
    simpa using bound (values.map f) (buildsMap f zero ones invert meet join supply build) this
  rcases hit with rfl | rfl | mem
  · exact Or.inl zero
  · exact Or.inr (Or.inl ones)
  · rcases List.mem_append.mp mem with hv | hr
    · exact Or.inr (Or.inr (List.mem_append_left _ (List.mem_map_of_mem hv)))
    · exact availableWeaken (fun w hw => Or.inr (Or.inr (List.mem_append_right _ hw))) (supply _ hr)

theorem buildsWeaken {mask : Nat} {small big values : List Nat}
    (supply : ∀ w ∈ small, AvailableWord mask big w) (build : WordBuilds mask small values) :
    WordBuilds mask big values := by
  induction values generalizing small big with
  | nil => trivial
  | cons v vs ih =>
    refine ⟨gateWeaken supply build.1, ih ?_ build.2⟩
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    · exact Or.inr (Or.inr List.mem_cons_self)
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

theorem gateBuildsIndex {mask : Nat} (bank values : List Nat)
    (legal : ∀ i, i < values.length →
      GateWord mask (bank ++ values.take i) (values.getD i 0)) :
    WordBuilds mask bank values := by
  induction values generalizing bank with
  | nil => trivial
  | cons v vs ih =>
    have first := legal 0 (by simp)
    have tail : ∀ i, i < vs.length →
        GateWord mask ((bank ++ [v]) ++ vs.take i) (vs.getD i 0) := by
      intro i hi
      simpa [List.take_succ_cons, List.append_assoc] using
        legal (i + 1) (by simpa using hi)
    refine ⟨by simpa using first, buildsWeaken ?_ (ih (bank ++ [v]) tail)⟩
    intro w mem
    exact Or.inr (Or.inr (by simpa [or_comm] using mem))

theorem lowerWeaken {mask goal minimum : Nat} {old new : List Nat}
    (lower : Lower mask old goal minimum) (supply : ∀ w ∈ new, AvailableWord mask old w) :
    Lower mask new goal minimum := by
  apply lowerMap id rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) supply
  exact lower

def properWord (mask word : Nat) : Prop := word ≠ 0 ∧ word ≠ mask

def binWord (isOr : Bool) (a b : Nat) : Nat :=
  if isOr then a ||| b else a &&& b

theorem binWord_comm (d : Bool) (a b : Nat) : binWord d a b = binWord d b a := by
  cases d <;> simp [binWord, Nat.land_comm, Nat.lor_comm]

variable {mask : Nat} {target : Nat}

def LiveWord (mask : Nat) (target : Nat) : Nat → Nat → Finset (Nat) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ properWord mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Nat)) (a : Nat), t=u+1 ∧ S=insert a U ∧ properWord mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Nat)) (a b : Nat) (d : Bool), S=insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (binWord d a b) U))
theorem LiveWord.stop {target : Nat} (hp : properWord mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
    (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
    (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Nat} {motive : ∀ (k t : Nat) (S : Finset (Nat)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : properWord mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
      (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
      (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)),
      motive k t (insert (binWord d a b) U) tail →
      motive (k+1) t (insert a (insert b U)) (LiveWord.binary ha hb hab hfresh tail))
    {k t : Nat} {S : Finset (Nat)} (h : LiveWord mask target k t S) : motive k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl,rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    rcases h with ⟨u,U,a,rfl,rfl,ha,hf,tail⟩ | ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
    · exact unary ha hf tail (ih tail)
    · exact binary ha hb hab hf tail (ih tail)

theorem liveWordProper {k t S} (h : LiveWord mask target k t S) : ∀ a ∈ S, properWord mask a := by
  induction h using LiveWord.ind with
  | stop hp => simpa using hp
  | unary ha hf _ ih => simpa using And.intro ha (fun a h => ih a (Finset.mem_insert_of_mem h))
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

theorem liveWordSize {k t S} (h : LiveWord mask target k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using LiveWord.ind with
  | stop hp => simp
  | @unary k t U a ha hf _ ih =>
    have hu : (mask ^^^ a) ∉ U := fun hm => hf (Finset.mem_insert_of_mem hm)
    rw [Finset.card_insert_of_notMem hu] at ih
    have hc := Finset.card_insert_le a U
    exact ⟨by omega,by omega⟩
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : binWord d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩

def wordRep (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  w ∈ ws ∨ ¬properWord mask w

def wordWitness (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  (∃ a ∈ ws, properWord mask a ∧ w = mask ^^^ a) ∨
  ∃ d a b, a ∈ ws ∧ b ∈ ws ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ w = binWord d a b

theorem pullWord {w : List (Nat)} {z : Nat} {k t S} (h : LiveWord mask target k t S)
    (hz : wordRep mask w z ∨ wordWitness mask w z) (sub : ∀ a ∈ S, a ∈ w++[z]) :
    ∃ k' t' S', k' ≤ k+1 ∧ LiveWord mask target k' t' S' ∧ ∀ a ∈ S', a ∈ w := by
  by_cases hm : z ∈ S
  · by_cases hw : z ∈ w
    · refine ⟨k,t,S,by omega,h,?_⟩
      intro a ha
      have hu : a ∈ w ∨ a = z := by simpa using sub a ha
      rcases hu with hu | rfl
      · exact hu
      · exact hw
    · have hp := liveWordProper h z hm
      rcases hz with hr | (⟨a,ha,hp',eq⟩ | ⟨d,a,b,ha,hb,pa,pb,hab,eq⟩)
      · exact False.elim ((hr.resolve_left hw) hp)
      · subst z
        let U := S.erase ((mask ^^^ a))
        have ht : LiveWord mask target k t (insert ((mask ^^^ a)) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : (mask ^^^ a) ∉ insert a U := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.unary hp' hf ht,by simpa using And.intro ha hu⟩
      · subst z
        let U := S.erase (binWord d a b)
        have ht : LiveWord mask target k t (insert (binWord d a b) U) := by simpa [U,Finset.insert_erase hm] using h
        have hu : ∀ v ∈ U, v ∈ w := by
          intro v hv
          obtain ⟨hne,hm⟩ := Finset.mem_erase.mp hv
          simpa [hne] using sub v hm
        have hf : binWord d a b ∉ insert a (insert b U) := by
          intro hh
          rcases Finset.mem_insert.mp hh with eq | u
          · exact hw (eq.symm ▸ ha)
          rcases Finset.mem_insert.mp u with eq | u
          · exact hw (eq.symm ▸ hb)
          · exact hw (hu _ u)
        exact ⟨_,_,_,Nat.le_refl _,LiveWord.binary pa pb hab hf ht,by simpa using And.intro ha (And.intro hb hu)⟩
  · refine ⟨k,t,S,by omega,h,?_⟩
    intro a ha
    have hn : a ≠ z := fun hh => hm (hh ▸ ha)
    simpa [hn] using sub a ha

def Masked (mask word : Nat) : Prop := word &&& mask = word

theorem maskedAvailable {bank : List Nat} {word : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (aw : AvailableWord mask bank word) :
    Masked mask word := by
  rcases aw with rfl | rfl | hw
  · simp [Masked]
  · simp [Masked]
  · exact all _ hw

theorem maskedGate {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (g : GateWord mask bank out) :
    Masked mask out := by
  rcases g with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, ea | ea⟩
  · have h := projectGate (mask := mask) (cut := mask) (by simp)
      (roots := bank) (out := mask ^^^ a) (Or.inl ⟨a, ha, rfl⟩)
    have ma := maskedAvailable all ha
    unfold Masked at ma ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bit := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_xor] at bit ⊢
    cases hm : mask.testBit i <;> simp_all
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    simp only [Masked] at ma mb ⊢
    rw [Nat.land_assoc, mb]
  · subst out
    have ma := maskedAvailable all ha
    have mb := maskedAvailable all hb
    unfold Masked at ma mb ⊢
    apply Nat.eq_of_testBit_eq
    intro i
    have bitA := congrArg (fun n : Nat => n.testBit i) ma
    have bitB := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at bitA bitB ⊢
    cases hm : mask.testBit i <;> simp_all

def binaryWitness (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ out = binWord d a b

theorem classifyBinary {bank : List Nat}
    (all : ∀ w ∈ bank, Masked mask w) (d : Bool) {a b : Nat}
    (ha : AvailableWord mask bank a) (hb : AvailableWord mask bank b) :
    wordRep mask bank (binWord d a b) ∨ binaryWitness mask bank (binWord d a b) := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  have ma : a &&& mask = a := maskedAvailable all ha
  have mb : b &&& mask = b := maskedAvailable all hb
  have absorbA : a ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) ma
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  have absorbB : b ||| mask = mask := by
    apply Nat.eq_of_testBit_eq
    intro i
    have h := congrArg (fun n : Nat => n.testBit i) mb
    simp only [Nat.testBit_and, Nat.testBit_or] at h ⊢
    cases hm : mask.testBit i <;> simp_all
  rcases classify ha with rfl | hma | ⟨ha', pa⟩
  · rw [binWord_comm]
    cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, wordRep] using
          (Or.inl hv : wordRep mask bank b))
  · rw [hma, binWord_comm]
    cases d
    · rcases hb with hz | hm | hv
      · exact Or.inl (by simpa [binWord, hz] using c0)
      · exact Or.inl (by simpa [binWord, hm] using cm)
      · exact Or.inl (by simpa [binWord, mb, wordRep] using
          (Or.inl hv : wordRep mask bank b))
    · exact Or.inl (by simpa [binWord, absorbB] using cm)
  rcases classify hb with rfl | hmb | ⟨hb', pb⟩
  · cases d
    · exact Or.inl (by simpa [binWord] using c0)
    · exact Or.inl (by simpa [binWord, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
  · rw [hmb]
    cases d
    · exact Or.inl (by simpa [binWord, ma, wordRep] using
        (Or.inl ha' : wordRep mask bank a))
    · exact Or.inl (by simpa [binWord, absorbA] using cm)
  by_cases eq : a = b
  · subst b
    cases d <;> exact Or.inl (by simpa [binWord, wordRep] using
      (Or.inl ha' : wordRep mask bank a))
  exact Or.inr ⟨d, a, b, ha', hb', pa, pb, eq, rfl⟩

theorem classifyWord {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (gate : GateWord mask bank out) :
    wordRep mask bank out ∨ wordWitness mask bank out := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, h | h⟩
  · rcases classify ha with rfl | hma | ⟨hm, hp⟩
    · exact Or.inl (by simpa using cm)
    · exact Or.inl (by simpa [hma] using c0)
    · exact Or.inr (Or.inl ⟨a, hm, hp, rfl⟩)
  · subst out; exact (classifyBinary all false ha hb).imp id Or.inr
  · subst out; exact (classifyBinary all true ha hb).imp id Or.inr

theorem extractWordLive {roots values : List Nat}
    (all : ∀ w ∈ roots, Masked mask w) (builds : WordBuilds mask roots values)
    (hit : AvailableWord mask (values ++ roots) target) (p : properWord mask target) :
    ∃ k t S, k ≤ values.length ∧ LiveWord mask target k t S ∧ ∀ w ∈ S, w ∈ roots := by
  have hm := (hit.resolve_left p.1).resolve_left p.2
  induction values generalizing roots with
  | nil =>
    exact ⟨0, 0, {target}, Nat.zero_le _, LiveWord.stop p, by simpa using hm⟩
  | cons w ws ih =>
    have next : ∀ v ∈ w :: roots, Masked mask v := by
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hv
      · exact maskedGate all builds.1
      · exact all _ hv
    have ht : AvailableWord mask (ws ++ w :: roots) target := by
      exact Or.inr (Or.inr (by simpa [List.mem_append, List.mem_cons, or_assoc, or_left_comm] using hm))
    obtain ⟨k, t, S, hk, live, sub⟩ :=
      ih next builds.2 ht ((ht.resolve_left p.1).resolve_left p.2)
    have available : ∀ v ∈ S, v ∈ roots ++ [w] := by
      intro v h
      simpa [or_comm] using sub v h
    obtain ⟨k', t', S', hk', hl, hsub⟩ := pullWord live (classifyWord all builds.1) available
    exact ⟨k', t', S', by simp only [List.length_cons]; omega, hl, hsub⟩

theorem insertWordMem {x w : Nat} {ws : List Nat} :
    x ∈ insertWord w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: insertWord w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]

theorem insertWordNodup {w : Nat} {ws : List Nat} (nd : ws.Nodup) (fresh : w ∉ ws) :
    (insertWord w ws).Nodup := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change (if w ≤ a then w :: a :: tail else a :: insertWord w tail).Nodup
    split
    · exact List.nodup_cons.mpr ⟨fresh, nd⟩
    have hn := List.nodup_cons.mp nd
    have hnot : w ≠ a ∧ w ∉ tail := by simpa using fresh
    exact List.nodup_cons.mpr ⟨by simp [insertWordMem, hnot.1.symm, hn.1], ih hn.2 hnot.2⟩

theorem insertWordSet (w : Nat) (ws : List Nat) :
    (insertWord w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [insertWordMem]

theorem eraseWordSet {ws : List Nat} (nd : ws.Nodup) (w : Nat) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]

theorem gateTokenFields {a b op keep : Nat} (hb : b < 64) (ho : op < 3) (hk : keep < 4) :
    gateToken a b op keep % 4 = keep ∧
    gateToken a b op keep / 4 % 3 = op ∧
    gateToken a b op keep / (4 * 3 * 64) = a ∧
    gateToken a b op keep / (4 * 3) % 64 = b := by
  unfold gateToken
  omega

def keepWord (save : Bool) (w : Nat) (ws : List Nat) : List Nat :=
  if save then ws else ws.erase w

theorem keepNodup {ws : List Nat} (nd : ws.Nodup) (save : Bool) (w : Nat) :
    (keepWord save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd

theorem keepSubset (save : Bool) (w : Nat) (ws : List Nat) :
    ∀ v ∈ keepWord save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h

theorem keepSet {ws : List Nat} (nd : ws.Nodup) {w : Nat} {U : Finset Nat}
    (eq : ws.toFinset = insert w U) :
    (keepWord (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [keepWord, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [keepWord, hw, eraseWordSet nd, eq]

theorem keepPairSet {ws : List Nat} (nd : ws.Nodup) {a b : Nat} {U : Finset Nat}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (keepWord (decide (b ∈ U)) b (keepWord (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := keepSet nd eq
  rw [x] at h
  exact keepSet (keepNodup nd _ _) h

theorem getWord {ws : List Nat} {x : Nat} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb

theorem unaryChild {mask fuel a : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x : Nat} {keep : Nat}
    (ha : a < ws.length) (ha64 : a < 64) (hf : fuel ≠ 0) (hk : keep < 2)
    (hx : ws.getD a 0 = x) (p : properWord mask (mask ^^^ x)) (fresh : mask ^^^ x ∉ ws) :
    childState mask (gateToken a a 2 keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (mask ^^^ x) (keepWord (keep.testBit 0) x ws),
        (mask ^^^ x, x, x) :: history) := by
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) ha64 (by decide : 2 < 3) (by omega : keep < 4)
  simp only [childState, ke, op, aa, bb, hx]
  simp [hf, Nat.not_le_of_lt ha, Nat.not_le_of_lt hk, p.1, p.2, fresh, keepWord]

theorem binaryChild {mask fuel a b : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x y : Nat} {keep : Nat}
    (d : Bool) (hab : a < b) (hb : b < ws.length) (hb64 : b < 64)
    (hf : fuel ≠ 0) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : properWord mask (binWord d x y)) (fresh : binWord d x y ∉ ws) :
    childState mask (gateToken a b (if d then 1 else 0) keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (binWord d x y)
        (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)),
        (binWord d x y, x, y) :: history) := by
  have oh : (if d then 1 else 0) < 3 := by cases d <;> decide
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) hb64 oh hk
  simp only [childState, ke, op, aa, bb, hx, hy]
  cases d <;>
    simp_all [Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, keepWord, binWord, properWord]

def WordViable (mask : Nat) (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  state.2.1.Nodup ∧ ∃ k t, k ≤ state.1 ∧ LiveWord mask target k t state.2.1.toFinset

def HasChild (mask : Nat) (state child : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  ∃ a b op keep, a < state.2.1.length ∧
    ((a = b ∧ op = 2 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4)) ∧
    childState mask (gateToken a b op keep) state = some child

theorem unaryProgress {mask fuel k t : Nat} {x target : Nat} {U : Finset Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x U) (fresh : mask ^^^ x ∉ insert x U)
    (tail : LiveWord mask target k t (insert (mask ^^^ x) U)) :
    ∃ child, HasChild mask (fuel, ws, history) child ∧ WordViable mask target child := by
  let a := ws.idxOf x
  have xm : x ∈ ws := by
    rw [← List.mem_toFinset, he]
    simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hx : ws.getD a 0 = x := getWord xm
  have p := liveWordProper tail (mask ^^^ x) (Finset.mem_insert_self _ _)
  let save := decide (x ∈ U)
  let keep := if save then 1 else 0
  have keepLt : keep < 2 := by dsimp [keep]; split <;> decide
  have keepBit : keep.testBit 0 = save := by
    unfold keep
    cases save <;> decide
  have fn : mask ^^^ x ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord save x ws
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (fuel - 1, insertWord (mask ^^^ x) rest, (mask ^^^ x, x, x) :: history)
  refine ⟨child, ⟨a, a, 2, keep, ha, Or.inl ⟨rfl, rfl, keepLt⟩, ?_⟩, ?_⟩
  · have eq := unaryChild (fuel := fuel) (history := history) ha (by omega) (by omega) keepLt hx p fn
    rw [keepBit] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup nd save x) (fun h => fn (keepSubset save x ws _ h)),
      k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord (mask ^^^ x) rest).toFinset
    rw [insertWordSet, keepSet nd he]
    exact tail

theorem binaryProgress {mask fuel k t : Nat} {x y target : Nat} {d : Bool} {U : Finset Nat}
    {ws : List Nat} {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 64) (hk : k + 1 ≤ fuel)
    (he : ws.toFinset = insert x (insert y U)) (xy : x ≠ y)
    (ordered : ws.idxOf x < ws.idxOf y) (fresh : binWord d x y ∉ insert x (insert y U))
    (tail : LiveWord mask target k t (insert (binWord d x y) U)) :
    ∃ child, HasChild mask (fuel, ws, history) child ∧ WordViable mask target child := by
  let a := ws.idxOf x
  let b := ws.idxOf y
  have xm : x ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ym : y ∈ ws := by rw [← List.mem_toFinset, he]; simp
  have ha : a < ws.length := List.idxOf_lt_length_iff.mpr xm
  have hb : b < ws.length := List.idxOf_lt_length_iff.mpr ym
  have hab : a < b := ordered
  have hx : ws.getD a 0 = x := getWord xm
  have hy : ws.getD b 0 = y := getWord ym
  let v := binWord d x y
  have p := liveWordProper tail v (Finset.mem_insert_self _ _)
  let saveX := decide (x ∈ U)
  let saveY := decide (y ∈ U)
  let keep := (if saveX then 1 else 0) + (if saveY then 2 else 0)
  have fields : keep < 4 ∧ keep.testBit 0 = saveX ∧ keep.testBit 1 = saveY := by
    unfold keep
    cases saveX <;> cases saveY <;> decide
  obtain ⟨keepLt, bx, by'⟩ := fields
  have fn : v ∉ ws := by simpa [← List.mem_toFinset, he] using fresh
  let rest := keepWord saveY y (keepWord saveX x ws)
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (fuel - 1, insertWord v rest, (v, x, y) :: history)
  refine ⟨child, ⟨a, b, if d then 1 else 0, keep, ha, Or.inr ⟨hab, hb, ?_, keepLt⟩, ?_⟩, ?_⟩
  · cases d <;> decide
  · have eq := binaryChild (fuel := fuel) (history := history) d hab hb (by omega) (by omega) keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup (keepNodup nd saveX x) saveY y)
      (fun h => fn (keepSubset saveX x ws _ (keepSubset saveY y _ _ h))), k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord v rest).toFinset
    rw [insertWordSet, keepPairSet nd xy he]
    exact tail

theorem wordProgress {mask : Nat} {target : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (width : state.2.1.length ≤ 64) (h : WordViable mask target state) :
    target ∈ state.2.1 ∨ ∃ child, HasChild mask state child ∧ WordViable mask target child := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨nd, k, t, cap, live⟩ := h
  cases k with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    left
    change ws.toFinset = {target} at eq
    rw [← List.mem_toFinset, eq]
    simp
  | succ k =>
    right
    rcases live with ⟨u,U,x,_,eq,px,fresh,tail⟩ | ⟨U,x,y,d,eq,px,py,xy,fresh,tail⟩
    · exact unaryProgress nd width cap eq fresh tail
    have xm : x ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have ym : y ∈ ws := by rw [← List.mem_toFinset, eq]; simp
    have diff : ws.idxOf x ≠ ws.idxOf y := by
      intro same
      apply xy
      rw [← getWord xm, same, getWord ym]
    by_cases h : ws.idxOf x < ws.idxOf y
    · exact binaryProgress nd width cap eq xy h fresh tail
    · have eq' : ws.toFinset = insert y (insert x U) := by rw [eq, Finset.insert_comm]
      have fresh' : binWord d y x ∉ insert y (insert x U) := by
        rw [binWord_comm d y x, Finset.insert_comm]; exact fresh
      have tail' : LiveWord mask target k t (insert (binWord d y x) U) := by
        rw [binWord_comm d y x]; exact tail
      exact binaryProgress nd width cap eq' xy.symm (by omega) fresh' tail'

theorem rootWordSublist (base : List Nat) (token : Nat) : (rootWords base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then rootWords ws (token >>> 1)
      else w :: rootWords ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _

theorem rootToken (base : List Nat) (S : Finset Nat) :
    ∃ token < 2 ^ base.length, (rootWords base token).toFinset = base.toFinset ∩ S := by
  induction base with
  | nil => exact ⟨0, by simp, by simp [rootWords]⟩
  | cons w ws ih =>
    obtain ⟨token, htoken, ih⟩ := ih
    let bit : Nat := if w ∈ S then 1 else 0
    have hbit : bit < 2 := by dsimp [bit]; split <;> decide
    let code := 2 * token + bit
    have low : code &&& 1 = bit := by
      rw [show (1 : Nat) = 2 ^ 1 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      dsimp [code]
      omega
    have high : code >>> 1 = token := by
      rw [Nat.shiftRight_eq_div_pow]
      change code / 2 = token
      dsimp [code]
      omega
    refine ⟨code, ?_, ?_⟩
    · simp only [List.length_cons, pow_succ]
      dsimp [code]
      omega
    · change (if code &&& 1 == 0 then rootWords ws (code >>> 1)
        else w :: rootWords ws (code >>> 1)).toFinset = _
      rw [low, high]
      by_cases hw : w ∈ S
      · simp [bit, hw, ih]
      · simp [bit, hw, ih]

theorem liveAgrees {i j k t : Nat} {S : Finset Nat}
    (h : LiveWord mask target k t S) (m : AgreesAt i j mask)
    (all : ∀ w ∈ S, AgreesAt i j w) : AgreesAt i j target := by
  induction h using LiveWord.ind with
  | stop => exact all _ (Finset.mem_singleton_self _)
  | @unary k t U a pa fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · simp only [AgreesAt, Nat.testBit_xor]
      rw [show mask.testBit i = mask.testBit j from m,
        show a.testBit i = a.testBit j from all a (Finset.mem_insert_self _ _)]
    · exact all _ (Finset.mem_insert_of_mem hw)
  | @binary k t U a b d pa pb ab fresh tail ih =>
    apply ih
    intro w hw
    rcases Finset.mem_insert.mp hw with rfl | hw
    · have aa : a.testBit i = a.testBit j := all a (Finset.mem_insert_self _ _)
      have bb : b.testBit i = b.testBit j := all b (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      cases d <;> simp [AgreesAt, binWord, Nat.testBit_and, Nat.testBit_or, aa, bb]
    · exact all _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hw))

theorem positiveInMask {i : Nat} (mt : Masked mask target) (ht : target.testBit i = true) :
    mask.testBit i = true := by
  have h := congrArg (fun n : Nat => n.testBit i) mt
  simpa [Nat.testBit_and, ht] using h

variable {rows : Nat}

def fullMask (rows : Nat) : Nat := 2 ^ rows - 1

theorem toNatMasked (v : BitVec rows) : Masked (fullMask rows) v.toNat := by
  unfold Masked fullMask
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt v.isLt]

theorem notNat (v : BitVec rows) : (~~~v).toNat = fullMask rows ^^^ v.toNat := by
  rw [← BitVec.xor_allOnes, BitVec.toNat_xor, Nat.xor_comm, BitVec.toNat_allOnes]
  rfl

theorem gateOfAvailable {bank : List Nat} {w : Nat}
    (av : AvailableWord mask bank w) : GateWord mask bank w :=
  Or.inr ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩

theorem toNatAvailable (bank : List (BitVec rows)) (i : Nat) :
    AvailableWord (fullMask rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))

def buildable (m g : Nat) : Nat → Finset (Nat) → Prop
  | 0, s => g ∈ s
  | n+1, s => buildable m g n s ∨
    (∃ a ∈ s, buildable m g n (insert (m ^^^ a) s)) ∨
    (∃ a ∈ s, ∃ b ∈ s, ∃ d, buildable m g n (insert (binWord d a b) s))

theorem supplyPool {m g : Nat} {n s q} (sub : s ⊆ q) (h : buildable m g n s) : buildable m g n q := by
  induction n generalizing s q with
  | zero => exact sub h
  | succ n ih =>
    rcases h with h | ⟨a,ha,h⟩ | ⟨a,ha,b,hb,d,h⟩
    · exact Or.inl (ih sub h)
    · exact Or.inr (Or.inl ⟨a,sub ha,ih (Finset.insert_subset_insert _ sub) h⟩)
    · exact Or.inr (Or.inr ⟨a,sub ha,b,sub hb,d,ih (Finset.insert_subset_insert _ sub) h⟩)

theorem supplyMore {m g : Nat} {n l s} (le : n ≤ l) (h : buildable m g n s) : buildable m g l s := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

abbrev maskedFlat (m a : Nat) : Prop := a &&& m = 0 ∨ a &&& m = m

def flatSet (m : Nat) (s : Finset (Nat)) := s.filter (maskedFlat m)
def visibleWords (m : Nat) (s : Finset (Nat)) := s.image fun w => w &&& m

theorem flIns {m a : Nat} {s : Finset (Nat)} (ha : a ∉ s) :
    (flatSet m (insert a s)).card = (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases f : maskedFlat m a <;> simp [flatSet,Finset.filter_insert,f,ha]

theorem flLe (m a : Nat) (s : Finset (Nat)) :
    (flatSet m (insert a s)).card ≤ (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [flIns old]

theorem prIns (m a : Nat) (s : Finset (Nat)) :
    visibleWords m (insert a s) = insert (a &&& m) (visibleWords m s) := Finset.image_insert ..

theorem cofNot {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    (mask ^^^ a) &&& m = m ^^^ (a &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun w : Nat => w.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at h ⊢
  cases he : m.testBit i
  · simp
  · have hm : mask.testBit i = true := by simpa [he] using h
    simp [hm]

theorem cofBinary (m a b : Nat) (d : Bool) :
    binWord d a b &&& m = binWord d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [binWord, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp

theorem flNot {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    maskedFlat m (mask ^^^ a) ↔ maskedFlat m a := by
  unfold maskedFlat
  rw [cofNot sub]
  constructor <;> intro h
  · rcases h with h | h
    · right
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
    · left
      have hh := congrArg (fun v => m ^^^ v) h
      simpa [← Nat.xor_assoc] using hh
  · rcases h with h | h <;> simp [h]

theorem flBoth {m a b : Nat} {d : Bool} (ha : maskedFlat m a) (hb : maskedFlat m b) :
    maskedFlat m (binWord d a b) := by
  unfold maskedFlat at *
  rw [cofBinary]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases d <;>
    simp [binWord, ha, hb]

theorem simpleBin {m a b : Nat} {d : Bool} (h : maskedFlat m a ∨ maskedFlat m b) :
    binWord d a b &&& m = 0 ∨ binWord d a b &&& m = m ∨
      binWord d a b &&& m = a &&& m ∨ binWord d a b &&& m = b &&& m := by
  rw [cofBinary]
  have top1 (x : Nat) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]
    simp
  have top2 (x : Nat) : m ||| (x &&& m) = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    cases x.testBit i <;> cases m.testBit i <;> rfl
  have right1 (x : Nat) : (x &&& m) &&& m = x &&& m := restrictWord m x
  have right2 (x : Nat) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  rcases h with (ha|ha)|(hb|hb) <;> cases d <;>
    simp [binWord, *, top1, top2, right1, right2]

def projectedStock (m : Nat) (s : Finset (Nat)) := insert 0 (insert m (visibleWords m s))

theorem maskedBuild {goal : Nat} {k t s} (run : LiveWord mask goal k t s) (m : Nat) (submask : mask &&& m = m) (properGoal : ¬ maskedFlat m goal) :
    ∃ n, n+(flatSet m s).card ≤ k ∧ buildable m (goal &&& m) n (projectedStock m s) := by
  induction run using LiveWord.ind with
  | stop =>
    refine ⟨0,?_,?_⟩
    · simp only [flatSet, Finset.filter_singleton, properGoal, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · change goal &&& m ∈ projectedStock m {goal}
      simp [projectedStock,visibleWords]
  | @unary k t u a pa fresh tail ih =>
    obtain ⟨n,cap,built⟩ := ih
    have nn : (mask ^^^ a) ∉ u := fun h => fresh (Finset.mem_insert_of_mem h)
    rw [flIns nn] at cap
    have card := flLe m a u
    have old : a &&& m ∈ projectedStock m (insert a u) := by simp [projectedStock,prIns]
    have sub : projectedStock m u ⊆ projectedStock m (insert a u) := by
      exact Finset.insert_subset_insert _ (Finset.insert_subset_insert _ (Finset.image_subset_image (Finset.subset_insert ..)))
    by_cases f : maskedFlat m a
    · have ff := (flNot submask a).mpr f
      simp only [f,ff,ite_true] at cap card
      refine ⟨n,by omega,supplyPool ?_ built⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rcases hw with rfl|rfl|rfl|h
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases ff with e|e
        · exact Or.inl e
        · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr (Or.inr h))
    · have nf := mt (flNot submask a).mp f
      simp only [f,nf,ite_false] at cap card
      refine ⟨n+1,by omega,Or.inr (Or.inl ⟨_,old,supplyPool ?_ built⟩)⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rw [cofNot submask] at hw
      tauto
  | @binary k t u a b d pa pb ab fresh tail ih =>
    let v := binWord d a b
    obtain ⟨n,cap,built⟩ := ih
    have nn : v ∉ u := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    change n+(flatSet m (insert v u)).card ≤ k at cap
    rw [flIns nn] at cap
    have ca := flLe m a (insert b u)
    have cb := flLe m b u
    by_cases simple : maskedFlat m a ∨ maskedFlat m b
    · have budget : n + (flatSet m (insert a (insert b u))).card ≤ k+1 := by
        by_cases fa : maskedFlat m a <;> by_cases fb : maskedFlat m b <;>
          simp only [fa,fb,ite_true,ite_false] at ca cb simple
        all_goals first | have vf : maskedFlat m v := flBoth fa fb; simp only [vf,ite_true] at cap; omega | omega | tauto
      refine ⟨n,budget,supplyPool ?_ built⟩
      intro w hw
      simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
      rcases hw with e|e|e|e
      · exact Or.inl e
      · exact Or.inr (Or.inl e)
      · subst w
        have cases := simpleBin (d := d) simple
        tauto
      · tauto
    · have fa : ¬maskedFlat m a := fun h => simple (Or.inl h)
      have fb : ¬maskedFlat m b := fun h => simple (Or.inr h)
      simp only [fa,fb,ite_false] at ca cb
      refine ⟨n+1,by omega,Or.inr (Or.inr ⟨a &&& m,?_,b &&& m,?_,d,supplyPool ?_ built⟩)⟩
      · simp [projectedStock,prIns]
      · simp [projectedStock,prIns]
      · intro w hw
        simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
        rw [cofBinary] at hw
        tauto

theorem availableB_spec {mask : Nat} {bank : List Nat} {v : Nat} :
    availableB mask bank v = true ↔ AvailableWord mask bank v := by
  simp [availableB, AvailableWord, or_assoc]

theorem recipeGate_spec {mask : Nat} {bank : List Nat} {v a b : Nat}
    (h : recipeGate mask bank v a b = true) : GateWord mask bank v := by
  simp only [recipeGate, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, availableB_spec] at h
  rcases h with ⟨ha, first | ⟨hb, second⟩⟩
  · exact Or.inl ⟨a, ha, first⟩
  · exact Or.inr ⟨a, b, ha, hb, second⟩

theorem replayRecipesBuilds (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : WordBuilds mask bank (replayRecipes mask needed recipes bank) := by
  induction recipes generalizing bank with
  | nil => trivial
  | cons recipe recipes ih =>
    obtain ⟨w, a, b⟩ := recipe
    change WordBuilds mask bank
      (if needed.contains (w &&& mask) && !availableB mask bank (w &&& mask) &&
          recipeGate mask bank (w &&& mask) (a &&& mask) (b &&& mask) then
        (w &&& mask) :: replayRecipes mask needed recipes ((w &&& mask) :: bank)
      else replayRecipes mask needed recipes bank)
    split
    · rename_i yes
      exact ⟨recipeGate_spec (Bool.and_eq_true_iff.mp yes).2, ih _⟩
    · exact ih _

theorem flatCountCard (mask : Nat) {words : List Nat} (nodup : words.Nodup) :
    flatCount mask words = (flatSet mask words.toFinset).card := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    have nd := List.nodup_cons.mp nodup
    have fresh : w ∉ ws.toFinset := by simpa using nd.1
    have bool : maskFlat mask w = true ↔ maskedFlat mask w := by
      simp [maskFlat, maskedFlat]
    change (if maskFlat mask w then flatCount mask ws + 1 else flatCount mask ws) = _
    rw [List.toFinset_cons, flIns fresh, ih nd.2]
    by_cases h : maskedFlat mask w
    · simp [h, bool.mpr h]
    · have no : maskFlat mask w = false := Bool.eq_false_iff.mpr (fun ht => h (bool.mp ht))
      simp [h, no]

theorem buildsAppend {mask : Nat} {roots first second : List Nat}
    (left : WordBuilds mask roots first)
    (right : WordBuilds mask (first ++ roots) second) :
    WordBuilds mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact right
  | cons w ws ih =>
    refine ⟨left.1, ih left.2 ?_⟩
    have same (bank other vals : List Nat) (perm : bank.Perm other)
        (h : WordBuilds mask bank vals) : WordBuilds mask other vals := by
      induction vals generalizing bank other with
      | nil => trivial
      | cons v vs ih =>
        exact ⟨gateWeaken (fun x hx => Or.inr (Or.inr (perm.mem_iff.mp hx))) h.1,
          ih _ _ (perm.cons v) h.2⟩
    exact same _ _ _ (List.perm_middle (a := w) (l₁ := ws) (l₂ := roots)).symm right

theorem buildableWords {mask goal n : Nat} {pool : Finset Nat} {bank : List Nat}
    (h : buildable mask goal n pool) (supply : ∀ w ∈ pool, AvailableWord mask bank w) :
    ∃ values, values.length ≤ n ∧ WordBuilds mask bank values ∧
      AvailableWord mask (values ++ bank) goal := by
  induction n generalizing pool bank with
  | zero => exact ⟨[], Nat.le_refl _, trivial, supply _ h⟩
  | succ n ih =>
    have add {w : Nat} (g : GateWord mask bank w)
        (tail : buildable mask goal n (insert w pool)) :
        ∃ values, values.length ≤ n+1 ∧ WordBuilds mask bank values ∧
          AvailableWord mask (values ++ bank) goal := by
      have growing : ∀ v ∈ insert w pool, AvailableWord mask (w :: bank) v := by
        intro v hv
        rcases Finset.mem_insert.mp hv with rfl | hv
        · exact Or.inr (Or.inr List.mem_cons_self)
        · exact availableWeaken (fun _ hh => Or.inr (Or.inr (List.mem_cons_of_mem _ hh))) (supply _ hv)
      obtain ⟨values, budget, build, hit⟩ := ih tail growing
      refine ⟨w :: values, by simp only [List.length_cons]; omega, ⟨g, build⟩, ?_⟩
      rcases hit with h | h | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (by simp only [List.mem_append, List.mem_cons] at *; tauto))
    rcases h with h | ⟨a, ha, h⟩ | ⟨a, ha, b, hb, d, h⟩
    · obtain ⟨values, cap, build, hit⟩ := ih h supply
      exact ⟨values, by omega, build, hit⟩
    · exact add (Or.inl ⟨a, supply a ha, rfl⟩) h
    · apply add (w := binWord d a b) ?_ h
      exact Or.inr ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [binWord]⟩

theorem boundClosesSound {state : (Nat × List Nat × List (Nat × Nat × Nat))} {bound : (Nat × List Nat × Nat × Nat)}
    (known : Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1)
    (submask : mask &&& bound.1 = bound.1)
    (viable : WordViable mask target state) :
    boundCloses target state bound = false := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨cut, stock, minimum, goal⟩ := bound
  obtain ⟨nd, k, t, steps, live⟩ := viable
  change k ≤ fuel at steps
  change LiveWord mask target k t ws.toFinset at live
  apply Bool.eq_false_iff.mpr
  intro hc
  let replay := replayRecipes cut (recipeNeeded cut stock ws history) history.reverse stock
  change ((target &&& cut) == goal && goal != 0 && goal != cut &&
    (if fuel - flatCount cut ws < minimum then
      if (recipeStart cut stock ws).length + (fuel - flatCount cut ws) < minimum then
        if (recipeNeeded cut stock ws history).length + (fuel - flatCount cut ws) < minimum then
          (replay.length + (fuel - flatCount cut ws) < minimum) &&
            ws.all (fun w => availableB cut (replay ++ stock) (w &&& cut))
        else false
      else false
    else false)) = true at hc
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at hc
  obtain ⟨⟨⟨goalEq, nonzero⟩, nonflat⟩, scan⟩ := hc
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  split at scan <;> try contradiction
  rcases Bool.and_eq_true_iff.mp scan with ⟨length, sources⟩
  simp only [decide_eq_true_eq] at length
  have pn : ¬maskedFlat cut target := by simpa [maskedFlat, goalEq] using And.intro nonzero nonflat
  obtain ⟨n, hn, build⟩ := maskedBuild live cut submask pn
  rw [← flatCountCard cut nd] at hn
  change n + flatCount cut ws ≤ k at hn
  have supply : ∀ w ∈ projectedStock cut ws.toFinset, AvailableWord cut (replay ++ stock) w := by
    intro w hw
    simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image,
      List.mem_toFinset] at hw
    rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact availableB_spec.mp (List.all_eq_true.mp sources v hv)
  obtain ⟨ys, hy, built, avail⟩ := buildableWords build supply
  have both := buildsAppend (replayRecipesBuilds cut _ history.reverse stock) built
  have hit : AvailableWord cut ((replay ++ ys) ++ stock) goal := by
    rw [← goalEq]
    exact availableWeaken (fun v hv => Or.inr (Or.inr (by
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hv))) avail
  have enough := known (replay ++ ys) both hit
  simp only [List.length_append] at enough
  omega

theorem knownClosesSound {bounds : List (Nat × List Nat × Nat × Nat)} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (known : Known bounds) (submask : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (viable : WordViable mask target state) :
    knownCloses target bounds state = false := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (boundCloses target state bound || knownCloses target bounds state) = false
    rw [boundClosesSound (known _ List.mem_cons_self) (submask _ List.mem_cons_self) viable]
    exact ih (fun b hb => known b (List.mem_cons_of_mem _ hb))
      (fun b hb => submask b (List.mem_cons_of_mem _ hb))

def encodePoint (f : (Fin rows → Bool)) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

theorem encodeBit (f : (Fin rows → Bool)) (i : Fin rows) :
    (encodePoint f).getLsbD i.val = f i := by
  simp only [encodePoint, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

theorem encodeNot (f : (Fin rows → Bool)) : encodePoint (fun j => !f j) = ~~~encodePoint f := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_not, encodeBit f ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
  simp [hi]

theorem encodeAnd (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i && b i) = encodePoint a &&& encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

theorem encodeOr (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i || b i) = encodePoint a ||| encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

def pointWord (f : (Fin rows → Bool)) : Nat := (encodePoint f).toNat

def relabel (sourceIndex : Fin rows → Fin rows) (word : Nat) : Nat :=
  pointWord fun i => word.testBit (sourceIndex i).val

theorem maskBit {i : Nat} (hi : i < rows) : (fullMask rows).testBit i = true := by
  simp [fullMask, Nat.testBit_two_pow_sub_one, hi]

theorem pointZero : pointWord (fun _ : Fin rows => false) = 0 := by
  have eq : encodePoint (fun _ : Fin rows => false) = 0 := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp
  simp [pointWord, eq]

theorem relabelZero (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex 0 = 0 := by
  simpa [relabel] using (pointZero (rows := rows))

theorem relabelMask (sourceIndex : Fin rows → Fin rows) : relabel sourceIndex (fullMask rows) = fullMask rows := by
  have all : (fun i => (fullMask rows).testBit (sourceIndex i).val) = fun _ => true := by
    funext i
    exact maskBit (sourceIndex i).isLt
  have bits : encodePoint (fun _ : Fin rows => true) = BitVec.allOnes rows := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [encodeBit _ ⟨i, hi⟩]
    simp [hi]
  simp [relabel, all, pointWord, bits, fullMask]

theorem relabelNot (sourceIndex : Fin rows → Fin rows) (a : Nat) :
    relabel sourceIndex (fullMask rows ^^^ a) = fullMask rows ^^^ relabel sourceIndex a := by
  have eq : (fun i => (fullMask rows ^^^ a).testBit (sourceIndex i).val) =
      fun i => !a.testBit (sourceIndex i).val := by
    funext i
    simp [Nat.testBit_xor, maskBit (sourceIndex i).isLt]
  simp only [relabel, eq, pointWord, encodeNot, notNat]

theorem relabelAnd (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a &&& b) = relabel sourceIndex a &&& relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_and, pointWord, encodeAnd, BitVec.toNat_and]

theorem relabelOr (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ||| b) = relabel sourceIndex a ||| relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_or, pointWord, encodeOr, BitVec.toNat_or]

theorem lowerRelabel (sourceIndex : Fin rows → Fin rows) {bank roots : List Nat}
    {src dst : Nat} {minimum : Nat}
    (old : Lower (fullMask rows) bank src minimum)
    (goal : relabel sourceIndex dst = src)
    (supply : ∀ w ∈ roots, AvailableWord (fullMask rows) bank (relabel sourceIndex w)) :
    Lower (fullMask rows) roots dst minimum := by
  apply lowerMap (relabel sourceIndex) (relabelZero sourceIndex) (relabelMask sourceIndex)
    (relabelNot sourceIndex) (relabelAnd sourceIndex) (relabelOr sourceIndex) supply
  rw [goal]
  exact old

theorem relabelXor (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ^^^ b) = relabel sourceIndex a ^^^ relabel sourceIndex b := by
  have eq : encodePoint (fun i => (a ^^^ b).testBit (sourceIndex i).val) =
      encodePoint (fun i => a.testBit (sourceIndex i).val) ^^^
      encodePoint (fun i => b.testBit (sourceIndex i).val) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    rw [BitVec.getLsbD_xor, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
    exact Nat.testBit_xor ..
  simpa only [relabel, pointWord, BitVec.toNat_xor] using congrArg BitVec.toNat eq

theorem lowerRelabelMasked (sourceIndex : Fin rows → Fin rows)
    {oldMask newMask : Nat} {bank roots : List Nat} {src dst : Nat} {minimum : Nat}
    (old : Lower oldMask bank src minimum)
    (masks : relabel sourceIndex newMask = oldMask)
    (goal : relabel sourceIndex dst = src)
    (supply : ∀ w ∈ roots, AvailableWord oldMask bank (relabel sourceIndex w)) :
    Lower newMask roots dst minimum := by
  apply lowerMap (relabel sourceIndex) (relabelZero sourceIndex) masks
    (fun w => by rw [relabelXor, masks]) (relabelAnd sourceIndex) (relabelOr sourceIndex) supply
  rwa [goal]

theorem extendKnownRelabel (sourceIndex : Fin rows → Fin rows) {bounds : List (Nat × List Nat × Nat × Nat)}
    {source destination : (Nat × List Nat × Nat × Nat)} (old : Known bounds) (mem : source ∈ bounds)
    (budget : destination.2.2.1 = source.2.2.1)
    (masks : relabel sourceIndex destination.1 = source.1)
    (goal : relabel sourceIndex destination.2.2.2 = source.2.2.2)
    (supply : ∀ w ∈ destination.2.1,
      AvailableWord source.1 source.2.1 (relabel sourceIndex w)) :
    Known (destination :: bounds) := by
  apply extendKnown old
  rw [budget]
  exact lowerRelabelMasked sourceIndex (old _ mem) masks goal supply

theorem relabelToNatBound (sourceIndex : Fin rows → Fin rows) (word : Nat) :
    Masked (fullMask rows) (relabel sourceIndex word) := toNatMasked _

theorem relabelBit (sourceIndex : Fin rows → Fin rows) (word : Nat) (i : Fin rows) :
    (relabel sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  encodeBit _ i

theorem relabelOutside (sourceIndex : Fin rows → Fin rows) (word i : Nat) (h : rows ≤ i) :
    (relabel sourceIndex word).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show (encodePoint _).toNat < 2 ^ rows from BitVec.isLt _)
    (Nat.pow_le_pow_right (by decide) h)

theorem relabelInj (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Nat} (ba : Masked (fullMask rows) a) (bb : Masked (fullMask rows) b)
    (eq : relabel sourceIndex a = relabel sourceIndex b) : a = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · obtain ⟨j, h⟩ := onto ⟨i, inside⟩
    have bit := congrArg (fun w : Nat => w.testBit j.val) eq
    simpa only [relabelBit, h] using bit
  · have ea := congrArg (fun w : Nat => w.testBit i) ba
    have eb := congrArg (fun w : Nat => w.testBit i) bb
    simp only [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, inside, decide_false,
      Bool.and_false] at ea eb
    rw [← ea, ← eb]

theorem kw_step (goal : Nat) (D D' : Finset Nat) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (huD : u ∉ D') (hvD : v ∉ D')
    (hsub : ∀ x ∈ D', x ≠ w → x ∈ D)
    (hf : ∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ D' ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false)
    (hr : ∀ e i e' i', goal.testBit e = true → goal.testBit e' = true → goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)
    (hcu : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = true →
      u.testBit e = true ∧ u.testBit i = false)
    (hcv : ∀ e i, w.testBit e = true → w.testBit i = false → c e i = false →
      v.testBit e = true ∧ v.testBit i = false)
    (hc : ∀ e i e' i', c e i = c e' i' → c e i' = c e i) :
    ∃ g : ℕ → ℕ → ℕ,
      (∀ e i, goal.testBit e = true → goal.testBit i = false →
        g e i ∈ D ∧ (g e i).testBit e = true ∧ (g e i).testBit i = false) ∧
      (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true → goal.testBit i = false → goal.testBit i' = false → g e i = g e' i' → g e i' = g e i) := by
  have hg : ∀ e i, goal.testBit e = true → goal.testBit i = false → f e i = w →
      ((if f e i = w then (cond (c e i) u v) else f e i) = u ∧ c e i = true) ∨
      ((if f e i = w then (cond (c e i) u v) else f e i) = v ∧ c e i = false) := by
    intro e i _ _ h
    rw [ite_eq_left (h)]
    cases c e i
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  refine ⟨fun e i => if f e i = w then (cond (c e i) u v) else f e i, ?_, ?_⟩
  · intro e i he hi
    obtain ⟨h1, h2, h3⟩ := hf e i he hi
    show (if f e i = w then (cond (c e i) u v) else f e i) ∈ D ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit e = true ∧
      (if f e i = w then (cond (c e i) u v) else f e i).testBit i = false
    by_cases hw : f e i = w
    · rw [hw] at h2 h3
      rcases hg e i he hi hw with ⟨hx, hcc⟩ | ⟨hx, hcc⟩
      · rw [hx]; exact ⟨hu, hcu e i h2 h3 hcc⟩
      · rw [hx]; exact ⟨hv, hcv e i h2 h3 hcc⟩
    · rw [ite_eq_right (hw)]; exact ⟨hsub _ h1 hw, h2, h3⟩
  · intro e i e' i' he he' hi hi' heq
    show (if f e i' = w then (cond (c e i') u v) else f e i') =
      (if f e i = w then (cond (c e i) u v) else f e i)
    have heq' : (if f e i = w then (cond (c e i) u v) else f e i) =
      (if f e' i' = w then (cond (c e' i') u v) else f e' i') := heq
    by_cases h1 : f e i = w
    · by_cases h2 : f e' i' = w
      · have h3 : f e i' = w := (hr e i e' i' he he' hi hi' (h1.trans h2.symm)).trans h1
        have hcc : c e i = c e' i' := by
          rcases hg e i he hi h1 with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
            rcases hg e' i' he' hi' h2 with ⟨hy, hy'⟩ | ⟨hy, hy'⟩
          · rw [hx', hy']
          · exact absurd (hx.symm.trans (heq'.trans hy)) huv
          · exact absurd (hy.symm.trans (heq'.symm.trans hx)) huv
          · rw [hx', hy']
        rw [ite_eq_left (h3), ite_eq_left (h1), hc e i e' i' hcc]
      · exfalso
        rw [ite_eq_right (h2)] at heq'
        have hm := (hf e' i' he' hi').1
        rcases hg e i he hi h1 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, heq']; exact hm)
        · exact hvD (by rw [← hx, heq']; exact hm)
    · by_cases h2 : f e' i' = w
      · exfalso
        rw [ite_eq_right (h1)] at heq'
        have hm := (hf e i he hi).1
        rcases hg e' i' he' hi' h2 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, ← heq']; exact hm)
        · exact hvD (by rw [← hx, ← heq']; exact hm)
      · have h1n : (if f e i = w then (cond (c e i) u v) else f e i) = f e i := ite_eq_right h1
        have h2n : (if f e' i' = w then (cond (c e' i') u v) else f e' i') = f e' i' := ite_eq_right h2
        rw [h1n, h2n] at heq'
        have h3 := hr e i e' i' he he' hi hi' heq'
        have h3n : ¬ f e i' = w := by rw [h3]; exact h1
        rw [h1n, ite_eq_right (h3n)]
        exact h3

theorem and_cu (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (_h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_and] at h1
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem and_cv (u v e i : ℕ) (h1 : (u &&& v).testBit e = true) (h2 : (u &&& v).testBit i = false)
    (h3 : (!(u.testBit i)) = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_and] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cu (u v e i : ℕ) (_h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = true) : u.testBit e = true ∧ u.testBit i = false := by
  rw [Nat.testBit_or] at h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

theorem or_cv (u v e i : ℕ) (h1 : (u ||| v).testBit e = true) (h2 : (u ||| v).testBit i = false)
    (h3 : u.testBit e = false) : v.testBit e = true ∧ v.testBit i = false := by
  rw [Nat.testBit_or] at h1 h2
  cases hue : u.testBit e <;> cases hui : u.testBit i <;> simp_all

def KWPartition (goal : Nat) (ws : Finset Nat) : Prop :=
  ∃ f : Nat → Nat → Nat,
    (∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ ws ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
    (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true →
      goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)

theorem kwFromLive {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 0 S) (tight : S.card = k + 1) : KWPartition goal S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    subst S
    exact ⟨fun _ _ => goal, fun _ _ hp hn => ⟨by simp, hp, hn⟩, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, eq, _⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · omega
    let w := binWord op a b
    have wU : w ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have wA : w ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
    have wB : w ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
    have tailSize := (liveWordSize tail).2
    change (insert w U).card + 0 ≤ k + 1 at tailSize
    rw [Finset.card_insert_of_notMem wU] at tailSize
    have paCard := Finset.card_insert_le a (insert b U)
    have pbCard := Finset.card_insert_le b U
    have aU : a ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h)] at tight
      omega
    have bU : b ∉ U := by
      intro h
      rw [Finset.insert_eq_of_mem h] at tight
      have := Finset.card_insert_le a U
      omega
    obtain ⟨f, hf, hr⟩ := ih tail (by
      change (insert w U).card = k + 1
      rw [Finset.card_insert_of_notMem wU]
      omega)
    have keepA : a ∉ insert w U := by simp [wA.symm, aU]
    have keepB : b ∉ insert w U := by simp [wB.symm, bU]
    have other : ∀ x ∈ insert w U, x ≠ w → x ∈ insert a (insert b U) := by
      intro x hx hn
      exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((Finset.mem_insert.mp hx).resolve_left hn))
    have ha : a ∈ insert a (insert b U) := Finset.mem_insert_self ..
    have hb : b ∈ insert a (insert b U) := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
    cases op
    · exact kw_step goal _ _ a b w (fun _ i => !(a.testBit i)) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => and_cu a b e i h1 h2 h3) (fun e i h1 h2 h3 => and_cv a b e i h1 h2 h3)
        (fun _ _ _ _ h => h.symm)
    · exact kw_step goal _ _ a b w (fun e _ => a.testBit e) f ha hb ab keepA keepB other hf hr
        (fun e i h1 h2 h3 => or_cu a b e i h1 h2 h3) (fun e i h1 h2 h3 => or_cv a b e i h1 h2 h3)
        (fun _ _ _ _ _ => rfl)

theorem liveDirected {mask goal : Nat} {k : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k 0 S) {p n : Nat}
    (hp : goal.testBit p = true) (hn : goal.testBit n = false) :
    ∃ w ∈ S, w.testBit p = true ∧ w.testBit n = false := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_,rfl,_⟩ := live
    exact ⟨goal, by simp, hp, hn⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, ueq, _⟩ | ⟨U,a,b,op,rfl,pa,pb,ab,fresh,tail⟩
    · omega
    obtain ⟨w, hw, wp, wn⟩ := ih tail
    rcases Finset.mem_insert.mp hw with eq | hU
    · subst w
      cases op
      · by_cases ha : a.testBit n = false
        · exact ⟨a, Finset.mem_insert_self .., and_cu a b p n wp wn (by simp [ha])⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            and_cv a b p n wp wn (by cases h : a.testBit n <;> simp_all)⟩
      · by_cases ha : a.testBit p = true
        · exact ⟨a, Finset.mem_insert_self .., or_cu a b p n wp wn ha⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..),
            or_cv a b p n wp wn (by cases h : a.testBit p <;> simp_all)⟩
    · exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU),wp,wn⟩

namespace PackedRect

theorem tb4095 (i : ℕ) : (4095 : ℕ).testBit i = decide (i < 12) := by
  have e : (4095 : ℕ) = 2 ^ 12 - 1 := by norm_num
  rw [e, Nat.testBit_two_pow_sub_one]

def tb (w e : ℕ) : Bool := !(Nat.beq (Nat.land (Nat.shiftRight w e) 1) 0)

theorem tb_eq (w e : ℕ) : tb w e = w.testBit e := by
  have h : Nat.land (Nat.shiftRight w e) 1 = 1 &&& (w >>> e) := Nat.and_comm _ _
  unfold tb Nat.testBit
  rw [h]
  generalize (1 &&& w >>> e) = X
  cases X <;> rfl

def rect (x J : ℕ) : ℕ → ℕ
  | 0 => 0
  | e + 1 => Nat.lor (cond (tb x e) (Nat.shiftLeft J (Nat.mul 12 e)) 0) (rect x J e)

def rectW (x : ℕ) : ℕ := rect x (Nat.xor (Nat.shiftRight x 12) 4095) 12

theorem rect_tb (x J i : ℕ) (hJ : J.testBit i = true) : ∀ n e : ℕ, e < n → x.testBit e = true →
    (rect x J n).testBit (12 * e + i) = true := by
  intro n
  induction n with
  | zero => intro e he; omega
  | succ n ih =>
    intro e he hx
    show ((cond (tb x n) (J <<< (12 * n)) 0) ||| rect x J n).testBit (12 * e + i) = true
    rw [Nat.testBit_or]
    by_cases hen : e = n
    · subst hen
      rw [tb_eq, hx]
      simp [Nat.testBit_shiftLeft, hJ]
    · rw [ih e (by omega) hx]
      simp

theorem rectW_tb (x e i : ℕ) (he : e < 12) (hi : i < 12) (h1 : x.testBit e = true)
    (h2 : x.testBit (12 + i) = false) : (rectW x).testBit (12 * e + i) = true := by
  apply rect_tb _ _ _ _ 12 e he h1
  show ((x >>> 12) ^^^ 4095).testBit i = true
  rw [Nat.testBit_xor, Nat.testBit_shiftRight, h2, tb4095]
  simp [hi]

def full : ℕ := 22300745198530623141535718272648361505980415

theorem full_eq : full = 2 ^ 144 - 1 := by norm_num [full]

theorem tb_land (a b q : ℕ) : (Nat.land a b).testBit q = (a.testBit q && b.testBit q) :=
  Nat.testBit_and a b q

theorem tb_lor (a b q : ℕ) : (Nat.lor a b).testBit q = (a.testBit q || b.testBit q) :=
  Nat.testBit_or a b q

theorem tb_xor (a b q : ℕ) : (Nat.xor a b).testBit q = Bool.xor (a.testBit q) (b.testBit q) :=
  Nat.testBit_xor a b q

theorem full_tb (q : ℕ) : full.testBit q = decide (q < 144) := by
  rw [full_eq, Nat.testBit_two_pow_sub_one]

theorem land_sub (h a : ℕ) (H : ∀ q, h.testBit q = true → a.testBit q = true) :
    Nat.land h a = h := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land]
  cases hh : h.testBit q
  · rfl
  · rw [H q hh]; rfl

theorem land_disj (a h : ℕ) (H : ∀ q, a.testBit q = true → h.testBit q = true → False) :
    Nat.land a h = 0 := by
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land, Nat.zero_testBit]
  cases ha : a.testBit q
  · rfl
  · cases hh : h.testBit q
    · rfl
    · exact (H q ha hh).elim

def orS (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftRight x s)

def orSL (x s : ℕ) : ℕ := Nat.lor x (Nat.shiftLeft x s)

theorem orS_tb (x s q : ℕ) : (orS x s).testBit q = (x.testBit q || x.testBit (s + q)) := by
  show (x ||| x >>> s).testBit q = _
  rw [Nat.testBit_or, Nat.testBit_shiftRight]

theorem orSL_tb (x s q : ℕ) :
    (orSL x s).testBit q = (x.testBit q || (decide (s ≤ q) && x.testBit (q - s))) := by
  show (x ||| x <<< s).testBit q = _
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, ge_iff_le]

theorem orS_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ p.testBit (k * j + q) = true) (q : ℕ)
    (h : (orS x (k * s)).testBit q = true) : ∃ j, j < n + s ∧ p.testBit (k * j + q) = true := by
  rw [orS_tb, Bool.or_eq_true] at h
  rcases h with h | h
  · obtain ⟨j, hj, hp⟩ := hx q h
    exact ⟨j, by omega, hp⟩
  · obtain ⟨j, hj, hp⟩ := hx _ h
    refine ⟨j + s, by omega, ?_⟩
    rw [Nat.mul_add, Nat.add_assoc]; exact hp

theorem orSL_ex (k p x n s : ℕ)
    (hx : ∀ q, x.testBit q = true → ∃ j, j < n ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true)
    (q : ℕ) (h : (orSL x (k * s)).testBit q = true) :
    ∃ j, j < n + s ∧ k * j ≤ q ∧ p.testBit (q - k * j) = true := by
  rw [orSL_tb, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
  rcases h with h | ⟨hs, h⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx q h
    exact ⟨j, by omega, hq, hp⟩
  · obtain ⟨j, hj, hq, hp⟩ := hx _ h
    have e : q - k * (j + s) = q - k * s - k * j := by rw [Nat.mul_add]; omega
    refine ⟨j + s, by omega, ?_, ?_⟩
    · rw [Nat.mul_add]; omega
    · rw [e]; exact hp

def rowM : ℕ := 5445847423328601499764522166702896582657

theorem rowM_tb (q : ℕ) (h : rowM.testBit q = true) : q < 144 ∧ q % 12 = 0 := by
  have hlt : q < 144 := by
    by_contra hq
    have h0 : rowM.testBit q = false := by
      apply Nat.testBit_lt_two_pow
      have h1 : rowM < 2 ^ 144 := by norm_num [rowM]
      have h2 : (2 : ℕ) ^ 144 ≤ 2 ^ q := Nat.pow_le_pow_right (by norm_num) (by omega)
      omega
    rw [h0] at h
    exact Bool.noConfusion h
  have hall : ∀ q : ℕ, q < 144 → rowM.testBit q = true → q % 12 = 0 := by decide +kernel
  exact ⟨hlt, hall q hlt h⟩

def rowsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 6) 3) 1) 1) rowM

def colsOf (p : ℕ) : ℕ := Nat.land (orS (orS (orS (orS p 96) 48) 24) 12) 4095

def hullC (p : ℕ) : ℕ :=
  Nat.land (orSL (orSL (orSL (orSL (rowsOf p) 6) 3) 1) 1)
    (orSL (orSL (orSL (orSL (colsOf p) 96) 48) 24) 12)

def hull (p : ℕ) : ℕ := hullC (Nat.land p full)

theorem rowsOf_tb (p q : ℕ) (h : (rowsOf p).testBit q = true) :
    (q < 144 ∧ q % 12 = 0) ∧ ∃ j, j < 12 ∧ p.testBit (j + q) = true := by
  unfold rowsOf at h
  rw [tb_land, Bool.and_eq_true] at h
  refine ⟨rowM_tb q h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (1 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 1 p _ 1 6 h0
  have h2 := orS_ex 1 p _ _ 3 h1
  have h3 := orS_ex 1 p _ _ 1 h2
  have h4 := orS_ex 1 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, by simpa using hp⟩

theorem colsOf_tb (p q : ℕ) (h : (colsOf p).testBit q = true) :
    q < 12 ∧ ∃ j, j < 16 ∧ p.testBit (12 * j + q) = true := by
  unfold colsOf at h
  rw [tb_land, Bool.and_eq_true, tb4095, decide_eq_true_eq] at h
  refine ⟨h.2, ?_⟩
  have h0 : ∀ q, p.testBit q = true → ∃ j, j < 1 ∧ p.testBit (12 * j + q) = true :=
    fun q hq => ⟨0, by norm_num, by simpa using hq⟩
  have h1 := orS_ex 12 p _ 1 8 h0
  have h2 := orS_ex 12 p _ _ 4 h1
  have h3 := orS_ex 12 p _ _ 2 h2
  have h4 := orS_ex 12 p _ _ 1 h3
  obtain ⟨j, hj, hp⟩ := h4 q h.1
  exact ⟨j, by omega, hp⟩

theorem hullC_spec (p : ℕ) (hp : ∀ q, p.testBit q = true → q < 144) (q : ℕ)
    (h : (hullC p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  unfold hullC at h
  rw [tb_land, Bool.and_eq_true] at h
  obtain ⟨hR, hC⟩ := h
  have r0 : ∀ q, (rowsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 1 * j ≤ q ∧ (rowsOf p).testBit (q - 1 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have r1 := orSL_ex 1 (rowsOf p) _ 1 6 r0
  have r2 := orSL_ex 1 (rowsOf p) _ _ 3 r1
  have r3 := orSL_ex 1 (rowsOf p) _ _ 1 r2
  have r4 := orSL_ex 1 (rowsOf p) _ _ 1 r3
  obtain ⟨j, hj, hjq, hr⟩ := r4 q hR
  obtain ⟨⟨hb, hm⟩, i, hi, hpi⟩ := rowsOf_tb p _ hr
  have c0 : ∀ q, (colsOf p).testBit q = true →
      ∃ j, j < 1 ∧ 12 * j ≤ q ∧ (colsOf p).testBit (q - 12 * j) = true :=
    fun q hq => ⟨0, by norm_num, by omega, by simpa using hq⟩
  have c1 := orSL_ex 12 (colsOf p) _ 1 8 c0
  have c2 := orSL_ex 12 (colsOf p) _ _ 4 c1
  have c3 := orSL_ex 12 (colsOf p) _ _ 2 c2
  have c4 := orSL_ex 12 (colsOf p) _ _ 1 c3
  obtain ⟨j', hj', hjq', hc⟩ := c4 q hC
  obtain ⟨hlt, e', he', hpe⟩ := colsOf_tb p _ hc
  have e1 : i + (q - 1 * j) = 12 * (q / 12) + i := by omega
  have e2 : q - 12 * j' = q % 12 := by omega
  rw [e1] at hpi
  rw [e2] at hpe
  have hb' := hp _ hpe
  exact ⟨by omega, i, e', hi, by omega, hpi, hpe⟩

theorem hull_spec (p q : ℕ) (h : (hull p).testBit q = true) :
    q < 144 ∧ ∃ i e', i < 12 ∧ e' < 12 ∧ p.testBit (12 * (q / 12) + i) = true ∧
      p.testBit (12 * e' + q % 12) = true := by
  have hp : ∀ q, (Nat.land p full).testBit q = true → q < 144 := by
    intro q hq
    rw [tb_land, full_tb, Bool.and_eq_true, decide_eq_true_eq] at hq
    exact hq.2
  obtain ⟨h1, i, e', hi, he, ha, hb⟩ := hullC_spec _ hp q h
  rw [tb_land, Bool.and_eq_true] at ha hb
  exact ⟨h1, i, e', hi, he, ha.1, hb.1⟩

def tw : List ℕ → ℕ → ℕ → ℕ
  | [], _, t => t
  | a :: l, o, t => tw l (Nat.lor o a) (Nat.lor t (Nat.land o a))

def priv (t a : ℕ) : ℕ := hull (Nat.land a (Nat.xor t full))

def hullsOK (t : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: l, acc => Nat.beq (Nat.land (priv t a) a) (priv t a) &&
      (Nat.beq (Nat.land acc (priv t a)) 0 && hullsOK t l (Nat.lor acc (priv t a)))

def avOK1 (as : List ℕ) : Bool := hullsOK (tw as 0 0) as 0

def orL : List ℕ → ℕ
  | [] => 0
  | a :: l => Nat.lor a (orL l)

def rectOK1 (l : List ℕ) : Bool := avOK1 (l.map rectW)

def IsRect (R : ℕ → Prop) : Prop :=
  ∀ e i e' i' : ℕ, e < 12 → i < 12 → e' < 12 → i' < 12 →
    R (12 * e + i) → R (12 * e' + i') → R (12 * e + i')

def Part (zs : List ((ℕ → Prop) × ℕ)) : Prop :=
  (∀ z ∈ zs, IsRect z.1) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → q < 144) ∧
  (zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False)) ∧
  (∀ q, q < 144 → ∃ z ∈ zs, z.1 q) ∧
  (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true)

theorem Part.rect {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, IsRect z.1 := h.1

theorem Part.bnd {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, ∀ q, z.1 q → q < 144 := h.2.1

theorem Part.disj {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) := h.2.2.1

theorem Part.cov {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ q, q < 144 → ∃ z ∈ zs, z.1 q := h.2.2.2.1

theorem Part.sub {zs : List ((ℕ → Prop) × ℕ)} (h : Part zs) :
    ∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true := h.2.2.2.2

theorem pw_forall {α : Type} {R : α → α → Prop} (hs : ∀ a b, R a b → R b a) :
    ∀ l : List α, l.Pairwise R → ∀ a ∈ l, ∀ b ∈ l, a ≠ b → R a b := by
  intro l
  induction l with
  | nil => intro _ a ha; simp at ha
  | cons x l ih =>
    intro h a ha b hb hab
    rw [List.pairwise_cons] at h
    rcases List.mem_cons.mp ha with ha' | ha'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · exact absurd (ha'.trans hb'.symm) hab
      · rw [ha']; exact h.1 b hb'
    · rcases List.mem_cons.mp hb with hb' | hb'
      · rw [hb']; exact hs _ _ (h.1 a ha')
      · exact ih h.2 a ha' b hb' hab

theorem tw_spec (q : ℕ) : ∀ (as : List ℕ) (o t : ℕ), (tw as o t).testBit q = false →
    t.testBit q = false ∧ (o.testBit q = true → ∀ a ∈ as, a.testBit q = false) ∧
    as.Pairwise (fun a b => ¬ (a.testBit q = true ∧ b.testBit q = true)) := by
  intro as
  induction as with
  | nil => intro o t h; exact ⟨h, fun _ a ha => by simp at ha, List.Pairwise.nil⟩
  | cons a l ih =>
    intro o t h
    obtain ⟨h1, h2, h3⟩ := ih (Nat.lor o a) (Nat.lor t (Nat.land o a)) h
    rw [tb_lor, Bool.or_eq_false_iff, tb_land] at h1
    refine ⟨h1.1, ?_, ?_⟩
    · intro ho b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · have h4 := h1.2
        rw [ho] at h4
        simpa using h4
      · exact h2 (by rw [tb_lor, ho]; rfl) b hb
    · refine List.pairwise_cons.mpr ⟨?_, h3⟩
      intro b hb hab
      have h4 := h2 (by rw [tb_lor, hab.1]; simp) b hb
      rw [h4] at hab
      exact Bool.noConfusion hab.2

theorem priv_in {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) : ∀ z ∈ zs, ∀ q,
    (priv (tw (zs.map Prod.snd) 0 0) z.2).testBit q = true → z.1 q := by
  intro z hz q hq
  obtain ⟨hq144, i, e', hi, he', ha, hb⟩ := hull_spec _ q hq
  have key : ∀ x, x < 144 →
      (Nat.land z.2 (Nat.xor (tw (zs.map Prod.snd) 0 0) full)).testBit x = true → z.1 x := by
    intro x hx hbit
    rw [tb_land, tb_xor, full_tb, Bool.and_eq_true] at hbit
    obtain ⟨hzx, ht⟩ := hbit
    have ht' : (tw (zs.map Prod.snd) 0 0).testBit x = false := by simpa [hx] using ht
    obtain ⟨_, _, hpw⟩ := tw_spec x _ 0 0 ht'
    rw [List.pairwise_map] at hpw
    obtain ⟨z', hz', hzq⟩ := hP.cov x hx
    by_cases hzz : z' = z
    · rw [← hzz]; exact hzq
    · exfalso
      exact pw_forall (fun a b h h' => h ⟨h'.2, h'.1⟩) zs hpw z' hz' z hz hzz
        ⟨hP.sub z' hz' x hzq, hzx⟩
  have h1 := key _ (by omega) ha
  have h2 := key _ (by omega) hb
  have h3 := hP.rect z hz (q / 12) i e' (q % 12) (by omega) hi he' (Nat.mod_lt _ (by norm_num))
    h1 h2
  rwa [Nat.div_add_mod] at h3

theorem hullsOK_sound (t : ℕ) : ∀ (zs : List ((ℕ → Prop) × ℕ)) (acc : ℕ),
    (∀ z ∈ zs, ∀ q, (priv t z.2).testBit q = true → z.1 q) →
    (∀ z ∈ zs, ∀ q, z.1 q → z.2.testBit q = true) →
    zs.Pairwise (fun z z' => ∀ q, z.1 q → z'.1 q → False) →
    (∀ q, acc.testBit q = true → ∀ z ∈ zs, ¬ z.1 q) →
    hullsOK t (zs.map Prod.snd) acc = true := by
  intro zs
  induction zs with
  | nil => intros; rfl
  | cons z zs ih =>
    intro acc hh hs hd ha
    rw [List.pairwise_cons] at hd
    have hz := hh z List.mem_cons_self
    have e1 := land_sub _ _ (fun q hq => hs z List.mem_cons_self q (hz q hq))
    have e2 := land_disj acc (priv t z.2) (fun q h1 h2 => ha q h1 z List.mem_cons_self (hz q h2))
    have e3 := ih (Nat.lor acc (priv t z.2)) (fun z' hz' => hh z' (List.mem_cons_of_mem _ hz'))
      (fun z' hz' => hs z' (List.mem_cons_of_mem _ hz')) hd.2 (fun q hq z' hz' hz'q => by
        rw [tb_lor, Bool.or_eq_true] at hq
        rcases hq with hq | hq
        · exact ha q hq z' (List.mem_cons_of_mem _ hz') hz'q
        · exact hd.1 z' hz' q (hz q hq) hz'q)
    show (Nat.beq (Nat.land (priv t z.2) z.2) (priv t z.2) &&
      (Nat.beq (Nat.land acc (priv t z.2)) 0 &&
        hullsOK t (zs.map Prod.snd) (Nat.lor acc (priv t z.2)))) = true
    rw [e1, e2, e3, Nat.beq_refl]
    rfl

theorem avOK1_sound {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) :
    avOK1 (zs.map Prod.snd) = true :=
  hullsOK_sound _ zs 0 (priv_in hP) hP.sub hP.disj (fun q hq => by simp at hq)

end PackedRect

def witnessWord (w : (Nat × Nat × Nat)) : Nat := w.1

def essentialB (mask target : Nat) (stock : List Nat) (entry : (Nat × Nat × Nat)) : Bool :=
  let (w,p,n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p != w.testBit n) &&
    stock.all (fun x => x == w || x.testBit p == x.testBit n)

theorem essentialRequired {stock : List Nat} {entry : (Nat × Nat × Nat)} {S : Finset Nat} {k t : Nat}
    (ok : essentialB mask target stock entry = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    witnessWord entry ∈ S := by
  obtain ⟨w,p,n⟩ := entry
  simp only [essentialB, Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨mp,mn⟩,tp⟩,tn⟩,unequal⟩,rest⟩ := ok
  by_contra no
  have all : ∀ x ∈ S, AgreesAt p n x := by
    intro x hx
    have h := List.all_eq_true.mp rest x (sub x hx)
    have hw : x ≠ w := fun e => no (by simpa [witnessWord, e] using hx)
    simpa [hw, AgreesAt] using h
  have agree := liveAgrees live (mp.trans mn.symm) all
  have falseBit : target.testBit n = false := by simpa using tn
  simp [AgreesAt, tp, falseBit] at agree

theorem essentialWordsIn {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {S : Finset Nat} {k t : Nat}
    (ok : witnesses.all (essentialB mask target stock) = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    (witnesses.map witnessWord).toFinset ⊆ S := by
  intro w hw
  obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  exact essentialRequired (List.all_eq_true.mp ok entry mem) sub live

theorem essentialLower {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {minimum : Nat}
    (proper : properWord mask target)
    (masked : ∀ w ∈ stock, Masked mask w)
    (ok : witnesses.all (essentialB mask target stock) = true)
    (bound : minimum ≤ (witnesses.map witnessWord).toFinset.card - 1) :
    Lower mask stock target minimum := by
  intro values build hit
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive masked build hit proper
  have card := Finset.card_le_card (essentialWordsIn ok sub live)
  have size := (liveWordSize live).2
  omega

theorem essentialLift {stock cutStock : List Nat} {witnesses : List (Nat × Nat × Nat)} {minimum cut prior : Nat}
    (proper : properWord mask target)
    (masked : ∀ w ∈ stock, Masked mask w)
    (ok : witnesses.all (essentialB mask target stock) = true)
    (submask : mask &&& cut = cut)
    (cutProper : properWord cut (target &&& cut))
    (supplies : ∀ w ∈ stock, AvailableWord cut cutStock (w &&& cut))
    (known : Lower cut cutStock (target &&& cut) prior)
    (bound : minimum ≤ prior + (flatSet cut (witnesses.map witnessWord).toFinset).card) :
    Lower mask stock target minimum := by
  intro values build hit
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive masked build hit proper
  have subW := essentialWordsIn ok sub live
  have subFlat : flatSet cut (witnesses.map witnessWord).toFinset ⊆ flatSet cut S :=
    Finset.filter_subset_filter _ subW
  have card := Finset.card_le_card subFlat
  have pf : ¬maskedFlat cut target := by simpa [maskedFlat, properWord] using cutProper
  obtain ⟨n, budget, built⟩ := maskedBuild live cut submask pf
  have starts : ∀ w ∈ projectedStock cut S, AvailableWord cut cutStock w := by
    intro w hw
    simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image] at hw
    rcases hw with rfl | rfl | ⟨x,hx,rfl⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact supplies _ (sub _ hx)
  obtain ⟨ys,len,built',out⟩ := buildableWords built starts
  have lower := known ys built' out
  omega

def unpackWitnesses (stock : List Nat) (codes : List Nat) : List (Nat × Nat × Nat) :=
  List.rec [] (fun code _ rest =>
    (stock.getD (code >>> 18) 0, (code >>> 9) &&& 511, code &&& 511) :: rest) codes

def DagAuto (mask goal : Nat) (select : Fin rows → Fin rows) : Prop :=
  Function.Surjective select ∧ relabel select mask = mask ∧ relabel select goal = goal

def mixStep (m : (List (Nat × Nat) × List (Nat × Nat))) (w : Nat) : Nat :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right

def BitLinear (f : Nat → Nat) : Prop :=
  ∀ w i, (f w).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (2 ^ j)).testBit i = true

theorem bitLinearZero : BitLinear (fun _ => 0) := by
  simp [BitLinear]

theorem bitLinearOr {f g : Nat → Nat} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f w ||| g w) := by
  intro w i
  change ((f w ||| g w).testBit i = true) ↔ _
  simp only [Nat.testBit_or, Bool.or_eq_true]
  rw [hf w i, hg w i]
  constructor
  · rintro (⟨j,hw,hj⟩ | ⟨j,hw,hj⟩)
    · exact ⟨j,hw,Or.inl hj⟩
    · exact ⟨j,hw,Or.inr hj⟩
  · rintro ⟨j,hw,hj | hj⟩
    · exact Or.inl ⟨j,hw,hj⟩
    · exact Or.inr ⟨j,hw,hj⟩

theorem bitLinearLeft (mask n : Nat) : BitLinear (fun w => (w &&& mask) <<< n) := by
  intro w i
  simp only [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨h, hw, hm⟩
    exact ⟨i-n,hw,h,rfl,hm⟩
  · rintro ⟨j,hw,h,rfl,hm⟩
    exact ⟨h,hw,hm⟩

theorem bitLinearRight (mask n : Nat) : BitLinear (fun w => (w &&& mask) >>> n) := by
  intro w i
  simp only [Nat.testBit_shiftRight, Nat.testBit_and, Nat.testBit_two_pow,
    Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨hw,hm⟩
    exact ⟨n+i,hw,rfl,hm⟩
  · rintro ⟨j,hw,rfl,hm⟩
    exact ⟨hw,hm⟩

theorem mixStepLinear (move : (List (Nat × Nat) × List (Nat × Nat))) : BitLinear (mixStep move) := by
  obtain ⟨left, right⟩ := move
  unfold mixStep
  apply bitLinearOr
  · induction left with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearLeft part count) ih
  · induction right with
    | nil => exact bitLinearZero
    | cons entry rest ih =>
      obtain ⟨part, count⟩ := entry
      exact bitLinearOr (bitLinearRight part count) ih

def mixMove (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (w : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) id
    (fun step _ next w => next (mixStep step w)) move) w

theorem bitLinearId : BitLinear id := by
  intro w i
  change w.testBit i = true ↔ ∃ j, w.testBit j = true ∧ (2 ^ j).testBit i = true
  simp [Nat.testBit_two_pow]

theorem bitLinearComp {f g : Nat → Nat} (hf : BitLinear f) (hg : BitLinear g) :
    BitLinear (fun w => f (g w)) := by
  intro w i
  change (f (g w)).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (g (2 ^ j))).testBit i = true
  rw [hf]
  constructor
  · rintro ⟨j,gj,fj⟩
    obtain ⟨k,wk,gk⟩ := (hg w j).mp gj
    exact ⟨k,wk,(hf (g (2^k)) i).mpr ⟨j,gk,fj⟩⟩
  · rintro ⟨j,wj,h⟩
    obtain ⟨k,gk,fk⟩ := (hf (g (2^j)) i).mp h
    exact ⟨k,(hg w k).mpr ⟨j,wj,gk⟩,fk⟩

theorem mixMoveLinear (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : BitLinear (mixMove move) := by
  induction move with
  | nil => exact bitLinearId
  | cons op ops ih =>
    change BitLinear (fun w => mixMove ops (mixStep op w))
    exact bitLinearComp ih (mixStepLinear op)

def permuteAxes (axes : List Nat) (offset row : Nat) : Nat :=
  offset ^^^ (List.rec (motive := fun _ => Nat → Nat) (fun _ => 0)
    (fun j _ next i => (if row.testBit i then 1 <<< j else 0) ||| next (i + 1)) axes) 0

theorem relabelLinear (select : Fin rows → Fin rows) : BitLinear (relabel select) := by
  intro w i
  by_cases inside : i < rows
  · let ii : Fin rows := ⟨i,inside⟩
    change (relabel select w).testBit ii.val = true ↔ _
    rw [relabelBit]
    constructor
    · intro h
      refine ⟨(select ii).val,h,?_⟩
      change (relabel select (2 ^ (select ii).val)).testBit ii.val = true
      rw [relabelBit, Nat.testBit_two_pow]
      simp
    · rintro ⟨j,h,bit⟩
      change (relabel select (2^j)).testBit ii.val = true at bit
      rw [relabelBit, Nat.testBit_two_pow, decide_eq_true_eq] at bit
      exact bit ▸ h
  · rw [relabelOutside _ _ _ (Nat.le_of_not_gt inside)]
    simp [relabelOutside _ _ _ (Nat.le_of_not_gt inside)]

theorem wordMoveAgreement {select : Fin rows → Fin rows} {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (bounded : Masked (fullMask rows) mask)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = relabel select (2 ^ i.val))
    {w : Nat} (masked : Masked mask w) : mixMove move w = relabel select w := by
  apply Nat.eq_of_testBit_eq
  intro i
  apply Bool.eq_iff_iff.mpr
  rw [mixMoveLinear, relabelLinear]
  have source {j : Nat} (bit : w.testBit j = true) :
      mixMove move (2^j) = relabel select (2^j) := by
    have m : mask.testBit j = true := by
      have eq := congrArg (fun x : Nat => x.testBit j) masked
      simpa [Nat.testBit_and, bit] using eq
    have within : j < rows := by
      have eq := congrArg (fun x : Nat => x.testBit j) bounded
      simpa [Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one, m] using eq
    exact basis ⟨j,within⟩ m
  constructor <;> rintro ⟨j,hj,hi⟩
  · exact ⟨j,hj,by rwa [← source hj]⟩
  · exact ⟨j,hj,by rwa [source hj]⟩

theorem relabelBasis {select inverse : Fin rows → Fin rows}
    (left : ∀ i, inverse (select i) = i) :
    ∀ j : Fin rows, select (inverse j) = j →
      relabel select (2 ^ j.val) = 2 ^ (inverse j).val := by
  intro j right
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases inside : i < rows
  · let pos : Fin rows := ⟨i,inside⟩
    change (relabel select (2 ^ j.val)).testBit pos.val = _
    rw [relabelBit, Nat.testBit_two_pow, Nat.testBit_two_pow]
    apply (Bool.eq_iff_iff).mpr
    simp only [decide_eq_true_eq]
    constructor
    · intro eq
      have e : j = select pos := Fin.ext eq
      rw [e,left]
    · intro eq
      have hp : inverse j = pos := Fin.ext eq
      rw [← hp, right]
  · rw [relabelOutside _ _ _ (Nat.le_of_not_gt inside), Nat.testBit_two_pow]
    have ne : (inverse j).val ≠ i := by have := (inverse j).isLt; omega
    simp [ne]

theorem dagAutoFromMove {select inverse : Fin rows → Fin rows} {mask goal : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (left : ∀ i, inverse (select i) = i)
    (right : ∀ i, select (inverse i) = i)
    (bm : Masked (fullMask rows) mask)
    (gm : Masked mask goal)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val)
    (sameMask : mixMove move mask = mask) (sameGoal : mixMove move goal = goal) :
    DagAuto mask goal select ∧ ∀ w, Masked mask w → mixMove move w = relabel select w := by
  have agree {w : Nat} (hw : Masked mask w) : mixMove move w = relabel select w :=
    wordMoveAgreement bm (fun i h => (basis i h).trans (relabelBasis left i (right i)).symm) hw
  exact ⟨⟨fun i => ⟨inverse i,right i⟩,(agree (by simp [Masked])).symm.trans sameMask,
    (agree gm).symm.trans sameGoal⟩,fun _ h => agree h⟩

theorem maskedBelow {mask w : Nat} (bm : Masked (fullMask rows) mask)
    (bw : Masked mask w) : Masked (fullMask rows) w := by
  unfold Masked at *
  rw [← bw, Nat.land_assoc, bm, bw]

theorem maskedTransfer {mask w : Nat} {select : Fin rows → Fin rows}
    (same : relabel select mask = mask) (hw : Masked mask w) :
    Masked mask (relabel select w) := by
  unfold Masked at *
  rw [← same, ← relabelAnd, hw]

theorem liveMaskedImage {mask goal : Nat} {select : Fin rows → Fin rows}
    (auto : DagAuto mask goal select) (maskBounds : Masked (fullMask rows) mask)
    {k t : Nat} {S : Finset Nat} (live : LiveWord mask goal k t S)
    (masked : ∀ w ∈ S, Masked mask w) :
    LiveWord mask goal k t (S.image (relabel select)) := by
  let f := relabel select
  have hmask : f mask = mask := auto.2.1
  have inj {a b : Nat} (ma : Masked mask a) (mb : Masked mask b) :
      f a = f b → a = b :=
    relabelInj select auto.1 (maskedBelow maskBounds ma) (maskedBelow maskBounds mb)
  have proper {a : Nat} (ma : Masked mask a) (ha : properWord mask a) :
      properWord mask (f a) := by
    exact ⟨fun eq => ha.1 (inj ma (by simp [Masked]) (eq.trans (relabelZero select).symm)),
      fun eq => ha.2 (inj ma (by simp [Masked]) (eq.trans hmask.symm))⟩
  have freshImage {S : Finset Nat} {v : Nat} (hv : v ∉ S) (mv : Masked mask v)
      (ms : ∀ w ∈ S, Masked mask w) : f v ∉ S.image f := by
    intro hw
    obtain ⟨w,hs,eq⟩ := Finset.mem_image.mp hw
    exact hv (inj (ms w hs) mv eq ▸ hs)
  induction live using LiveWord.ind with
  | stop hp =>
    rw [Finset.image_singleton, auto.2.2]
    exact LiveWord.stop hp
  | @unary k t U a ha fresh tail ih =>
    let v := mask ^^^ a
    have ma := masked a (Finset.mem_insert_self ..)
    have mv : Masked mask v := by
      apply maskedGate (bank := [a]) (by simpa using ma)
      exact Or.inl ⟨a, Or.inr (Or.inr (by simp)), rfl⟩
    have hnew : ∀ w ∈ insert v U, Masked mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem hU)
    have fve : f v = mask ^^^ f a := by
      change relabel select (mask ^^^ a) = _
      rw [relabelXor, auto.2.1]
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) (t+1) ((insert a U).image f)
    rw [Finset.image_insert] at ht hf
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht hf
    rw [Finset.image_insert]
    exact LiveWord.unary (proper ma ha) hf ht
  | @binary k t U a b op pa pb ab fresh tail ih =>
    let v := binWord op a b
    have ma := masked a (Finset.mem_insert_self ..)
    have mb := masked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : Masked mask v := by
      apply maskedGate (bank := [a,b]) (by simpa using And.intro ma mb)
      exact Or.inr ⟨a,b,Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),by
        cases op <;> simp [v, binWord]⟩
    have hnew : ∀ w ∈ insert v U, Masked mask w := by
      intro w h
      rcases Finset.mem_insert.mp h with rfl | hU
      · exact mv
      · exact masked _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
    have fve : f v = binWord op (f a) (f b) := by
      cases op
      · exact relabelAnd ..
      · exact relabelOr ..
    have ht := ih hnew
    have hf := freshImage fresh mv masked
    change LiveWord mask goal (k+1) t ((insert a (insert b U)).image f)
    rw [Finset.image_insert] at ht
    change LiveWord mask goal k t (insert (f v) (U.image f)) at ht
    rw [fve] at ht
    rw [Finset.image_insert, Finset.image_insert, fve] at hf
    rw [Finset.image_insert, Finset.image_insert]
    exact LiveWord.binary (proper ma pa) (proper mb pb) (fun h => ab (inj ma mb h)) hf ht

def dagMoveWords (m : (List (List (Nat × Nat) × List (Nat × Nat)))) (ws : List Nat) : List Nat :=
  List.rec [] (fun w _ next => insertWord (mixMove m w) next) ws

theorem dagMoveSet {m : (List (List (Nat × Nat) × List (Nat × Nat)))} {ws : List Nat} {select : Fin rows → Fin rows}
    (agree : ∀ w ∈ ws, mixMove m w = relabel select w) :
    (dagMoveWords m ws).toFinset = ws.toFinset.image (relabel select) := by
  induction ws with
  | nil => simp [dagMoveWords]
  | cons w ws ih =>
    change (insertWord (mixMove m w) (dagMoveWords m ws)).toFinset = _
    rw [insertWordSet, ih (fun w hw => agree _ (List.mem_cons_of_mem _ hw)),
      agree _ List.mem_cons_self, List.toFinset_cons, Finset.image_insert]

def chartRow (chart : ({ rows : List Nat // rows.length = 24 })) (i : Nat) : Nat :=
  chart.val.getD i 0

def chartBits (w : Nat) (rows : List Nat) : Nat :=
  List.rec 0 (fun r _ packed => ((w >>> r) &&& 1) ||| (packed <<< 1)) rows

theorem chartBitsBit (w : Nat) (rows : List Nat) (i : Nat) (hi : i < rows.length) :
    (chartBits w rows).testBit i = w.testBit (rows.getD i 0) := by
  induction rows generalizing i with
  | nil => simp at hi
  | cons row rows ih =>
    change (((w >>> row) &&& 1) ||| (chartBits w rows <<< 1)).testBit i = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftRight, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have lt : i < rows.length := by simpa using hi
      simp [ih i lt, Nat.testBit_succ]

def chartWord (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) : Nat := chartBits w chart.val

def ChartOK (goal : Nat) (chart : ({ rows : List Nat // rows.length = 24 })) : Prop :=
  (∀ i : Fin 12, goal.testBit (chartRow chart i.val) = true) ∧
  (∀ i : Fin 12, goal.testBit (chartRow chart (12+i.val)) = false)

def chartCheck (goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) : Bool :=
  chart.all fun c => @decide (ChartOK goal c) (by unfold ChartOK; infer_instance)

theorem chartOfCheck {goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    (ok : chartCheck goal chart = true) (c : ({ rows : List Nat // rows.length = 24 })) (eq : chart = some c) :
    ChartOK goal c := by
  subst chart
  unfold ChartOK
  exact of_decide_eq_true ok

theorem chartWordBit (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) {i : Nat} (hi : i < 24) :
    (chartWord chart w).testBit i = w.testBit (chartRow chart i) := by
  exact chartBitsBit w chart.val i (by rw [chart.property]; exact hi)

theorem chartPos {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart i) = true := ok.1 ⟨i,hi⟩

theorem chartNeg {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart (12+i)) = false := ok.2 ⟨i,hi⟩

theorem chartRectangles {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat}
    (ok : ChartOK goal chart) (nd : ws.Nodup) (kw : KWPartition goal ws.toFinset) :
    PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (chartRow chart p) (chartRow chart (12+n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q/12) (q % 12) = w),
    PackedRect.rectW (chartWord chart w))
  have partition : PackedRect.Part (ws.map part) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · intro z hz
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      intro p n p' n' hp hn hp' hn' h h'
      have divmod (a b : Nat) (lt : b < 12) :
          (12*a+b)/12 = a ∧ (12*a+b)%12 = b := by omega
      have h1 := h.2
      have h2 := h'.2
      rw [(divmod p n hn).1, (divmod p n hn).2] at h1
      rw [(divmod p' n' hn').1, (divmod p' n' hn').2] at h2
      refine ⟨by omega,?_⟩
      rw [(divmod p n' hn').1, (divmod p n' hn').2]
      exact (rectangle _ _ _ _ (chartPos ok hp) (chartPos ok hp') (chartNeg ok hn)
        (chartNeg ok hn') (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have member := (good _ _ (chartPos ok (show q/12 < 12 by omega))
        (chartNeg ok (Nat.mod_lt q (by decide : 0 < 12)))).1
      exact ⟨_, List.mem_map.mpr ⟨_,List.mem_toFinset.mp member,rfl⟩,hq,rfl⟩
    · intro z hz q hq
      obtain ⟨w,_,rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q/12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have h := (good _ _ (chartPos ok hp) (chartNeg ok hn)).2
      change (label (q/12) (q % 12)).testBit (chartRow chart (q/12)) = true ∧
        (label (q/12) (q % 12)).testBit (chartRow chart (12+q % 12)) = false at h
      rw [same] at h
      have bit := PackedRect.rectW_tb (chartWord chart w) (q/12) (q % 12) hp hn
        ((chartWordBit chart w (by omega)).trans h.1)
        ((chartWordBit chart w (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1_sound partition
  simpa only [PackedRect.rectOK1, List.map_map, Function.comp_def, part] using hw

theorem tightChart {goal mask : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat} {fuel : Nat}
    (ok : ChartOK goal chart) (tight : ws.length = fuel + 1)
    (viable : WordViable mask goal (fuel,ws,[])) : PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change (ws : List Nat).length + t ≤ k + 1 at card
  have ht : t = 0 := by omega
  have hk : ws.toFinset.card = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  subst t
  exact chartRectangles ok nd (kwFromLive live hk)

def dagForceWord {α : Type} (word : Nat) (cont : Nat → α) : α :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word

theorem dagForceWordEq {α : Type} (word : Nat) (cont : Nat → α) :
    dagForceWord word cont = cont word := by cases word <;> rfl

def dagForceWords (words : List Nat) (cont : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => dagForceWord w (fun v => next (fun rest => k (v :: rest)))) words) cont

theorem dagForceWordsEq (words : List Nat) (cont : List Nat → Bool) :
    dagForceWords words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change dagForceWord w (fun v => dagForceWords ws (fun rest => cont (v :: rest))) = _
    rw [dagForceWordEq, ih]

def dagBoundCloses (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    dagForceWord (fuel - flatCount mask ws) (fun remaining =>
      if Nat.blt remaining lower then
        dagForceWords (recipeStart mask stock ws) (fun start =>
          if Nat.blt (start.length + remaining) lower then
            dagForceWords (recipeClosure mask stock history start) (fun needed =>
              if Nat.blt (needed.length + remaining) lower then
                dagForceWords (replayRecipes mask needed history.reverse stock) (fun replay =>
                  decide (replay.length + remaining < lower) &&
                    ws.all (fun w => availableB mask (replay ++ stock) (w &&& mask)))
              else false)
          else false)
      else false)

theorem dagBoundClosesEq (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) :
    dagBoundCloses target state bound = boundCloses target state bound := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨mask, stock, lower, goal⟩ := bound
  simp [dagBoundCloses, boundCloses, dagForceWordsEq, dagForceWordEq, Nat.blt_eq]

def dagKnownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => dagBoundCloses target state bound || later) bounds

theorem dagKnownClosesEq (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) :
    dagKnownCloses target bounds state = knownCloses target bounds state := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (dagBoundCloses target state bound || dagKnownCloses target bounds state) =
      (boundCloses target state bound || knownCloses target bounds state)
    rw [dagBoundClosesEq, ih]

def dagAllowedRoot (witnesses : List (Nat × Nat × Nat)) (ws : List Nat) : Bool :=
  witnesses.all (fun entry => ws.contains (witnessWord entry))

def dagTrace (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ previous j =>
      let (parent, token) := forest j
      if parent == 0 then
        if token < 2 ^ stock.length then some (rootState stock fuel token) else none
      else (previous (parent - 1)).bind (childState mask token)) (fuel + 1)) i

def dagRef (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) (links : (Nat → Nat → Option (Nat × Nat))) (parent token : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  match links parent token with
  | none => false
  | some (destination, auto) =>
    Nat.blt destination count &&
      match states destination with
      | none => false
      | some saved =>
        saved.1 == state.1 &&
          if auto == 0 then saved.2.1 == state.2.1
          else match moves[auto-1]? with
               | none => false
               | some m => saved.2.1 == dagMoveWords m state.2.1

def dagPartition (directed : Bool) (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      Nat.beq p 0 || Nat.beq n 0 ||
      dagForceWord (p &&& w) (fun up =>
        dagForceWord (n &&& w) (fun down =>
          rest up down &&
            dagForceWord (p ^^^ up) (fun offP =>
              dagForceWord (if directed then n else n ^^^ down) (rest offP))))) ws

theorem dagOffBits {v w : Nat} {i : Nat} (bit : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at bit
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at bit ⊢

theorem dagPartitionSound {directed : Bool} {ws : List Nat} {positive negative : Nat}
    (fail : dagPartition directed ws positive negative = false) :
    ∃ p n, positive.testBit p = true ∧ negative.testBit n = true ∧
      ∀ w ∈ ws, if directed then w.testBit p = true → w.testBit n = true
                  else w.testBit p = w.testBit n := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
    by_contra! all
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i
    simp [all i]
  induction ws generalizing positive negative with
  | nil =>
    change (Nat.beq positive 0 || Nat.beq negative 0) = false at fail
    simp only [Bool.or_eq_false_iff] at fail
    obtain ⟨p,hp⟩ := nonempty (w := positive) (fun eq => by simp [eq] at fail)
    obtain ⟨n,hn⟩ := nonempty (w := negative) (fun eq => by simp [eq] at fail)
    exact ⟨p,n,hp,hn,by simp⟩
  | cons w ws ih =>
    change (Nat.beq positive 0 || Nat.beq negative 0 ||
      dagForceWord (positive &&& w) (fun up =>
        dagForceWord (negative &&& w) (fun down =>
          dagPartition directed ws up down &&
            dagForceWord (positive ^^^ up) (fun offP =>
              dagForceWord (if directed then negative else negative ^^^ down)
                (dagPartition directed ws offP))))) = false at fail
    simp only [dagForceWordEq, Bool.or_eq_false_iff, Bool.and_eq_false_iff] at fail
    rcases fail.2 with on | off
    · obtain ⟨p,n,hp,hn,agree⟩ := ih on
      rw [Nat.testBit_and, Bool.and_eq_true] at hp hn
      refine ⟨p,n,hp.1,hn.1,?_⟩
      intro a ha
      rcases List.mem_cons.mp ha with rfl | tail
      · simp [hp.2, hn.2]
      · exact agree _ tail
    · obtain ⟨p,n,hp,hn,agree⟩ := ih off
      have hp' := dagOffBits hp
      cases mode : directed
      · have hn' : negative.testBit n = true ∧ w.testBit n = false := by
          apply dagOffBits
          simpa [mode] using hn
        refine ⟨p,n,hp'.1,hn'.1,?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2, hn'.2]
        · simpa [mode] using agree _ tail
      · have hn' : negative.testBit n = true := by simpa [mode] using hn
        refine ⟨p,n,hp'.1,hn',?_⟩
        intro a ha
        rcases List.mem_cons.mp ha with rfl | tail
        · simp [hp'.2]
        · simpa [mode] using agree _ tail

theorem dagPartitionLive {mask goal : Nat} {ws : List Nat} {k t : Nat} {directed : Bool}
    (goalMask : Masked mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) :
    dagPartition directed ws goal (mask ^^^ goal) = true := by
  by_contra fail
  have openPair : dagPartition directed ws goal (mask ^^^ goal) = false := by
    cases h : dagPartition directed ws goal (mask ^^^ goal) <;> simp_all
  obtain ⟨p,n,hp,hn,agree⟩ := dagPartitionSound openPair
  have pm := positiveInMask goalMask hp
  have nm : mask.testBit n = true ∧ goal.testBit n = false := by
    rw [Nat.testBit_xor] at hn
    have implied := fun ht : goal.testBit n = true => positiveInMask goalMask ht
    cases hm : mask.testBit n <;> cases ht : goal.testBit n <;> simp_all
  cases mode : directed with
  | false =>
    have same := liveAgrees live (pm.trans nm.1.symm) (fun w hw => by
      simpa [mode,AgreesAt] using agree w (List.mem_toFinset.mp hw))
    simp [AgreesAt, hp, nm.2] at same
  | true =>
    have ht := noNot mode
    subst t
    obtain ⟨w,hw,a,b⟩ := liveDirected live hp nm.2
    have same := agree w (List.mem_toFinset.mp hw)
    simp [mode, a, b] at same

def dagForceCache (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => (List (Nat × Nat) → Bool) → Bool) (fun k => k [])
    (fun tag _ next k =>
      dagForceWord tag.1 (fun up => dagForceWord tag.2 (fun down =>
        next (fun tail => k ((up,down)::tail))))) tags) use

theorem dagForceCacheEq (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) :
    dagForceCache tags use = use tags := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag rest ih =>
    obtain ⟨a,b⟩ := tag
    change dagForceWord a (fun up => dagForceWord b (fun down =>
      dagForceCache rest (fun tail => use ((up,down)::tail)))) = _
    simp only [dagForceWordEq, ih]

def dagSignalContrast (directed : Bool) (full : Nat) (tag : (Nat × Nat)) : Nat :=
  if directed then tag.1 &&& (tag.2 ^^^ full) else tag.1 ^^^ tag.2

def dagCountStep (acc : (Nat × Nat × Nat)) (column : Nat) : (Nat × Nat × Nat) :=
  (acc.1 ||| column, acc.2.1 ||| (acc.1 &&& column), acc.2.2 ||| (acc.2.1 &&& column))

def dagCountSigns (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => ((Nat × Nat × Nat) → Bool) → Bool) (fun k => k (0,0,0))
    (fun tag _ more k =>
      dagForceWord (dagSignalContrast directed full tag) (fun column =>
        more (fun acc =>
          dagForceWord (acc.1 ||| column) (fun once =>
            dagForceWord (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
              dagForceWord (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => k (once,twice,thrice)))))))
    tags) use

theorem dagCountSignsEq (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : dagCountSigns directed full tags use =
    use (tags.foldr (fun tag acc => dagCountStep acc (dagSignalContrast directed full tag)) (0,0,0)) := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag tags ih =>
    change dagForceWord (dagSignalContrast directed full tag) (fun column =>
      dagCountSigns directed full tags (fun acc =>
        dagForceWord (acc.1 ||| column) (fun once =>
          dagForceWord (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
            dagForceWord (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => use (once,twice,thrice)))))) = _
    simp only [dagForceWordEq, ih]
    rfl

def dagHighest (value : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ offset => offset)
    (fun i next w offset =>
      let shift := 1 <<< i
      dagForceWord (w >>> shift) (fun upper =>
        if Nat.beq upper 0 then next w offset else next upper (offset+shift))) 8) value 0

def dagSampleMiss (sample : (Nat × Nat)) (full : Nat) (normal tight : (Nat × Nat × Nat))
    (x y out : (Nat × Nat)) (directed : Bool) (op keep : Nat) : List Nat :=
  let counts := if directed then tight else normal
  let dx := if keep.testBit 0 then 0 else dagSignalContrast directed full x
  let dy := if op == 2 || keep.testBit 1 then 0 else dagSignalContrast directed full y
  let rest := counts.2.2 ||| (counts.2.1 ^^^ (counts.2.1 &&& dx &&& dy)) |||
    (counts.1 ^^^ (counts.1 &&& (dx ||| dy)))
  dagForceWord ((rest ||| dagSignalContrast directed full out) ^^^ full) (fun missing =>
    if Nat.beq missing 0 then [] else [unpack sample.1 18 (dagHighest missing)])

def dagPairReject (mask goal : Nat) (directed : Bool) (ws : List Nat) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    let p := code &&& 511
    let n := code >>> 9
    goal.testBit p && mask.testBit n && !goal.testBit n &&
      ws.all (fun w => if directed then !(w.testBit p) || w.testBit n
                       else w.testBit p == w.testBit n)

theorem dagPairsOpen {mask goal : Nat} {ws : List Nat} {pairs : List Nat} {k t : Nat} {directed : Bool}
    (masked : Masked mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) : dagPairReject mask goal directed ws pairs = false := by
  apply Bool.eq_false_iff.mpr
  intro close
  obtain ⟨code,_,check⟩ := List.any_eq_true.mp close
  simp only [Bool.and_eq_true, Bool.not_eq_true, List.all_eq_true] at check
  obtain ⟨⟨⟨hp, mn⟩, hn⟩, bank⟩ := check
  have neg : goal.testBit (code >>> 9) = false := by simpa using hn
  cases mode : directed
  · have h := liveAgrees live ((positiveInMask masked hp).trans mn.symm) (fun w hw => by
      have pair := bank _ (List.mem_toFinset.mp hw)
      simpa [mode, AgreesAt] using pair)
    simp [AgreesAt, hp, neg] at h
  · have ht := noNot mode
    subst t
    obtain ⟨word,mem,on,off⟩ := liveDirected live hp neg
    have pair := bank _ (List.mem_toFinset.mp mem)
    simp [mode,on,off] at pair

def dagLocal (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  let (fuel,ws,_) := state
  ws.length > fuel + 1 ||
    (!ws.contains goal &&
      (fuel == 0 ||
        (if ws.length == fuel + 1 then
           chart.any (fun c => !PackedRect.rectOK1 (ws.map (chartWord c)))
         else false) ||
        cut state ||
        (if ws.length == fuel + 1 then !dagPartition true ws goal (mask ^^^ goal)
         else !dagPartition false ws goal (mask ^^^ goal))))

def dagSizeFloor (n op keep : Nat) : Nat :=
  (n - (if keep.testBit 0 then 0 else 1) -
    (if op == 2 || keep.testBit 1 then 0 else 1)) + 1

def dagTooWide (n fuel token : Nat) : Bool :=
  dagSizeFloor n (token / 4 % 3) (token % 4) > (fuel-1) + 1

def dagKept (ws : List Nat) (op keep x y : Nat) : List Nat :=
  keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)

def dagGateWord (mask op x y : Nat) : Nat :=
  if Nat.beq op 0 then x &&& y else if Nat.beq op 1 then x ||| y else mask ^^^ x

def dagDirectChild (mask : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (a b op keep x y out : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, history) := state
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else if out == 0 || out == mask || ws.contains out then none
  else
    some (fuel-1, insertWord out (dagKept ws op keep x y), (out,x,y) :: history)

theorem dagDirectChildEq {mask a b op keep : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (hb : b < 64) (hop : op < 3) (hk : keep < 4) :
    let x := state.2.1.getD a 0
    let y := state.2.1.getD b 0
    dagDirectChild mask state a b op keep x y (dagGateWord mask op x y) =
      childState mask (gateToken a b op keep) state := by
  obtain ⟨fuel,ws,history⟩ := state
  obtain ⟨keepEq,opEq,aEq,bEq⟩ := gateTokenFields (a := a) hb hop hk
  simp only [childState, keepEq, opEq, aEq, bEq]
  rfl

def dagTagBases (stock : List Nat) (positive negative width : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun w _ next i => (w, unpack positive width i, unpack negative width i) :: next (i+1)) stock) 0

def dagTagRoot (bank : List (Nat × (Nat × Nat))) (token : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun tag _ next k =>
      if Nat.beq (k &&& 1) 0 then next (k >>> 1) else tag :: next (k >>> 1)) bank) token

def dagTagKeep (keep : Bool) (w : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  if keep then bank
  else List.rec [] (fun tag tail next => if Nat.beq tag.1 w then tail else tag :: next) bank

def dagTagInsert (tag : (Nat × (Nat × Nat))) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  List.rec [tag] (fun old tail next => if Nat.ble tag.1 old.1 then tag :: old :: tail else old :: next) bank

def dagTagStep (mask full token : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  let keep := token % 4
  let op := token / 4 % 3
  let x := bank.getD (token / (4*3*64)) (0,0,0)
  let y := bank.getD (token / (4*3) % 64) (0,0,0)
  let tag := (dagGateWord mask op x.1 y.1, dagGateWord full op x.2.1 y.2.1, dagGateWord full op x.2.2 y.2.2)
  dagTagInsert tag (dagTagKeep (op == 2 || keep.testBit 1) y.1 (dagTagKeep (keep.testBit 0) x.1 bank))

def dagTraceTags (mask width : Nat) (root : List (Nat × (Nat × Nat))) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : List (Nat × Nat) :=
  let tags := (Nat.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun _ previous j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then dagTagRoot root token
      else dagTagStep mask (fullMask width) token (previous (parent-1))) (fuel+1)) i
  List.rec [] (fun tag _ rest => tag.2 :: rest) tags

def dagPackWords (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ tail => (w &&& fullMask 512) ||| (tail <<< 512)) ws

def dagLaneMarks (n : Nat) : Nat :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 512)) n

def dagOmitted (a b : Nat) (left right : Bool) : Nat :=
  (if left then 0 else 1 <<< (512*a)) ||| (if right then 0 else 1 <<< (512*b))

def dagPackedPair (mask goal packed marks erased out : Nat) (directed : Bool) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    dagForceWord code (fun code =>
      dagForceWord (code &&& 511) (fun p =>
        dagForceWord (code >>> 9) (fun n =>
          let up := (packed >>> p) &&& marks
          let down := (packed >>> n) &&& marks
          let contrast := if directed then up &&& (down ^^^ marks) else up ^^^ down
          let gateOK := if directed then !out.testBit p || out.testBit n else out.testBit p == out.testBit n
          goal.testBit p && mask.testBit n && !goal.testBit n && Nat.blt p 512 && Nat.blt n 512 &&
            gateOK && Nat.beq (contrast &&& (marks ^^^ erased)) 0)))

theorem dagPackBits {ws : List Nat} {i row : Nat} (inside : i < ws.length) (width : row < 512) :
    (dagPackWords ws).testBit (512*i+row) = (ws.getD i 0).testBit row := by
  induction ws generalizing i with
  | nil => simp at inside
  | cons w ws ih =>
    change ((w &&& fullMask 512) ||| (dagPackWords ws <<< 512)).testBit (512*i+row) = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp [fullMask, Nat.testBit_two_pow_sub_one, width, Nat.not_le.mpr width]
    | succ i =>
      have hi : i < ws.length := by simpa using inside
      have crossed : 512 ≤ 512*i.succ+row := by omega
      have offset : 512*i.succ+row-512 = 512*i+row := by omega
      have past : ¬ 512*i.succ+row < 512 := by omega
      simp [crossed, offset, fullMask, Nat.testBit_two_pow_sub_one, past, ih hi]

theorem dagMarkBits {length i : Nat} (inside : i < length) :
    (dagLaneMarks length).testBit (512*i) = true := by
  induction length generalizing i with
  | zero => omega
  | succ length ih =>
    change (1 ||| (dagLaneMarks length <<< 512)).testBit (512*i) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < length := by omega
      have crossed : 512 ≤ 512*i.succ := by omega
      have offset : 512*i.succ-512 = 512*i := by omega
      simp [crossed, offset, ih hi]

def dagCheckChildren (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (reference : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (sample : (Nat × Nat)) (tags : List (Nat × Nat)) : Bool :=
  let n := state.2.1.length
  (n ≤ 64) && !state.2.1.contains goal &&
  dagForceWord (dagPackWords state.2.1) (fun packed =>
    dagForceWord (dagLaneMarks n) (fun marks =>
      dagForceCache tags (fun tags =>
    dagForceWord (fullMask sample.2) (fun full =>
      dagCountSigns false full tags (fun normal =>
        dagCountSigns true full tags (fun tight =>
          let visit := fun a b op retains =>
            dagForceWord (state.2.1.getD a 0) (fun x =>
              dagForceWord (state.2.1.getD b 0) (fun y =>
                dagForceWord (dagGateWord mask op x y) (fun out =>
                  let xs := tags.getD a (0,0)
                  let ys := tags.getD b (0,0)
                  dagForceWord (dagGateWord full op xs.1 ys.1) (fun up =>
                    dagForceWord (dagGateWord full op xs.2 ys.2) (fun down =>
                      treeBlock 0 retains (fun keep =>
                        let token := gateToken a b op keep
                        if dagTooWide n state.1 token then true else
                          let directed := dagSizeFloor n op keep == (state.1-1)+1
                          let pairs := dagSampleMiss sample full normal tight xs ys (up,down) directed op keep
                          let erased := dagOmitted a b (keep.testBit 0) (op == 2 || keep.testBit 1)
                          if dagPackedPair mask goal packed marks erased out directed pairs then true
                          else match dagDirectChild mask state a b op keep x y out with
                          | none => true
                          | some (fuel, ws, history) => dagForceWords ws (fun forced =>
                            let child := (fuel, forced, history)
                            reference token child || dagLocal mask goal chart cut child)))))))
          treeBlock 0 n (fun a =>
            visit a a 2 2 && treeBlock (a+1) (n-(a+1)) (fun b =>
              treeBlock 0 2 (fun op => visit a b op 4)))))))))

def dagStateOK (mask : Nat) (ws : List Nat) : Bool :=
  (ws.dedup.length == ws.length) && ws.all (fun w => w &&& mask == w)

theorem dagStateOKSpec {mask : Nat} {ws : List Nat} (ok : dagStateOK mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, Masked mask w := by
  simp only [dagStateOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1, ok.2⟩

def dagCheckNode (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) (links : (Nat → Nat → Option (Nat × Nat)))
    (sample : (Nat × Nat)) (tags : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, history) => dagForceWords ws (fun forced =>
      dagStateOK mask forced && dagCheckChildren mask goal chart cut
        (dagRef count states moves links (i+1)) (fuel, forced, history) sample (tags i))

def dagCheckRoots (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (witnesses : List (Nat × Nat × Nat)) (reference : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool) (stock : List Nat)
    (fuel : Nat) : Bool :=
  treeBlock 0 (2^stock.length) fun token =>
    let state := rootState stock fuel token
    !dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart cut state || reference token state

theorem dagLocalOpen {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : Masked mask goal) (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (viable : WordViable mask goal state) (noCut : cut state = false) :
    dagLocal mask goal chart cut state = false := by
  obtain ⟨fuel,ws,history⟩ := state
  have ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + t ≤ k + 1 at card
  have fit : ¬ ws.length > fuel + 1 := by omega
  by_cases hz : fuel = 0
  · have kz : k = 0 := by omega
    subst k
    obtain ⟨_,eq,_⟩ := live
    have hm : goal ∈ ws := List.mem_toFinset.mp (by rw [eq]; simp)
    simp [dagLocal, fit, hm]
  by_cases tight : ws.length = fuel + 1
  · have ht : t = 0 := by omega
    subst t
    have dir := dagPartitionLive (directed := true) masked live (fun _ => rfl)
    have noChart : chart.any (fun c => !PackedRect.rectOK1 (ws.map (chartWord c))) = false := by
      cases opt : chart with
      | none => rfl
      | some c =>
        have vt : WordViable mask goal (fuel,ws,[]) := viable
        have ok := tightChart (chartOK c opt) tight vt
        simp [ok]
    simp [dagLocal, fit, hz, tight, dir, noCut, noChart]
  · have sep := dagPartitionLive (directed := false) masked live (by simp)
    simp [dagLocal, fit, hz, tight, sep, noCut]

theorem dagInsertLength (w : Nat) (ws : List Nat) :
    (insertWord w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change (if w ≤ a then w :: a :: ws else a :: insertWord w ws).length = _
    split <;> simp [ih]

theorem dagKeepLength (keep : Bool) (w : Nat) (ws : List Nat) :
    ws.length - (if keep then 0 else 1) ≤ (keepWord keep w ws).length := by
  cases keep
  · exact List.le_length_erase
  · simp [keepWord]

theorem dagWideChild {mask token : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : childState mask token state = some child)
    (wide : dagTooWide state.2.1.length state.1 token = true) :
    child.2.1.length > child.1 + 1 := by
  obtain ⟨fuel,ws,history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let i := token / (4 * 3 * 64)
  let j := token / (4 * 3) % 64
  let x := ws.getD i 0
  let y := ws.getD j 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let a := keep.testBit 0
  let b := op == 2 || keep.testBit 1
  let rest := keepWord b y (keepWord a x ws)
  let bad : Bool := fuel == 0 || j ≥ ws.length || (if op == 2 then i != j || keep ≥ 2 else i ≥ j)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, insertWord z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have eq : (fuel-1, insertWord z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  rw [← eq]
  change (insertWord z rest).length > fuel - 1 + 1
  rw [dagInsertLength]
  have h1 := dagKeepLength a x ws
  have h2 := dagKeepLength b y (keepWord a x ws)
  have h : ws.length - (if a then 0 else 1) - (if b then 0 else 1) + 1 > fuel - 1 + 1 :=
    of_decide_eq_true wide
  dsimp only [rest]
  omega

theorem dagKeepMem {ws : List Nat} {x w : Nat} {keep : Bool}
    (nd : ws.Nodup) (h : w ∈ keepWord keep x ws) : w ∈ ws ∧ (keep = true ∨ w ≠ x) := by
  cases keep
  · simpa [keepWord, nd.mem_erase_iff, and_comm] using h
  · simpa [keepWord] using h

theorem dagKeepNodup {ws : List Nat} (nd : ws.Nodup) (keep : Bool) (x : Nat) :
    (keepWord keep x ws).Nodup := by
  cases keep
  · exact nd.erase x
  · exact nd

theorem dagPackedPairSound {mask goal out : Nat} {ws : List Nat} {directed : Bool}
    {pairs : List Nat} {a b : Nat} {left right : Bool}
    (nd : ws.Nodup)
    (checked : dagPackedPair mask goal (dagPackWords ws) (dagLaneMarks ws.length)
      (dagOmitted a b left right) out directed pairs = true) :
    dagPairReject mask goal directed
      (out :: keepWord right (ws.getD b 0) (keepWord left (ws.getD a 0) ws)) pairs = true := by
  obtain ⟨code,mem,verdict⟩ := List.any_eq_true.mp checked
  apply List.any_eq_true.mpr
  refine ⟨code,mem,?_⟩
  simp only [dagForceWordEq, Bool.and_eq_true, Nat.blt_eq] at verdict
  obtain ⟨⟨⟨⟨⟨⟨hp, hn⟩, neg⟩, wp⟩, wn⟩, output⟩, closure⟩ := verdict
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨
    Bool.and_eq_true_iff.mpr ⟨hp,hn⟩,neg⟩,List.all_eq_true.mpr ?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | later
  · exact output
  have rightMem := dagKeepMem (dagKeepNodup nd left (ws.getD a 0)) later
  have leftMem := dagKeepMem nd rightMem.1
  obtain ⟨i,inside,eq⟩ := List.mem_iff_getElem.mp leftMem.1
  have atIndex : ws.getD i 0 = w := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside] using eq
  have omitted : (dagOmitted a b left right).testBit (512*i) = false := by
    have cleared (j : Nat) (keep : Bool) (h : keep = true ∨ w ≠ ws.getD j 0) :
        (if keep then 0 else 1 <<< (512*j)).testBit (512*i) = false := by
      rcases h with yes | diff
      · simp [yes]
      · have ne : i ≠ j := fun same => diff (same ▸ atIndex).symm
        cases keep <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, show 512*j ≠ 512*i by omega]
    simp [dagOmitted, Nat.testBit_or, cleared a left leftMem.2, cleared b right rightMem.2]
  let p := code &&& 511
  let n := code >>> 9
  let marks := dagLaneMarks ws.length
  let signal := dagPackWords ws
  have mark : marks.testBit (512*i) = true := dagMarkBits inside
  have test {j : Nat} (within : j < 512) :
      ((signal >>> j) &&& marks).testBit (512*i) = w.testBit j := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mark, Bool.and_true,
      Nat.add_comm j, dagPackBits inside within, atIndex]
  have h := congrArg (fun word => Nat.testBit word (512*i)) (Nat.beq_eq.mp closure)
  simp only [Nat.zero_testBit] at h
  change (((if directed then (signal >>> p &&& marks) &&& ((signal >>> n &&& marks) ^^^ marks)
      else (signal >>> p &&& marks) ^^^ (signal >>> n &&& marks)) &&&
    (marks ^^^ dagOmitted a b left right)).testBit (512*i)) = false at h
  have pt := test (j := p) wp
  have nt := test (j := n) wn
  cases directed <;> cases px : w.testBit p <;> cases nx : w.testBit n <;>
    simp [px,nx,pt,nt,Nat.testBit_and,Nat.testBit_xor,mark,omitted,p,n] at h ⊢

theorem dagEarlyOpen {mask goal a b op keep out : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : Masked mask goal) (viable : WordViable mask goal child)
    (parent : state.2.1.Nodup) (eval : dagDirectChild mask state a b op keep
      (state.2.1.getD a 0) (state.2.1.getD b 0) out = some child) (pairs : List Nat) :
    dagPackedPair mask goal (dagPackWords state.2.1) (dagLaneMarks state.2.1.length)
      (dagOmitted a b (keep.testBit 0) (op == 2 || keep.testBit 1)) out
      (dagSizeFloor state.2.1.length op keep == (state.1-1)+1) pairs = false := by
  obtain ⟨fuel,ws,history⟩ := state
  let x := ws.getD a 0
  let y := ws.getD b 0
  apply Bool.eq_false_iff.mpr
  intro closed
  have closed := dagPackedPairSound parent closed
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := out == 0 || out == mask || ws.contains out
  let bank := dagKept ws op keep x y
  change (if bad then none else if stale then none else
    some (fuel-1, insertWord out bank, (out,x,y)::history)) = some child at eval
  by_cases h : bad = true
  · simp [h] at eval
  by_cases h' : stale = true
  · simp [h,h'] at eval
  have eq : (fuel-1,insertWord out bank,(out,x,y)::history) = child := by simpa [h,h'] using eval
  subst child
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel-1 at cap
  have size := (liveWordSize live).2
  change (insertWord out bank : List Nat).toFinset.card + t ≤ k+1 at size
  rw [List.toFinset_card_of_nodup nd, dagInsertLength] at size
  have same : (out::bank).toFinset = (insertWord out bank).toFinset := by
    ext w
    simp only [List.mem_toFinset, List.mem_cons, insertWordMem]
  have openBank := dagPairsOpen (pairs := pairs)
    (directed := dagSizeFloor ws.length op keep == (fuel-1)+1) masked (show LiveWord mask goal k t (out::bank).toFinset by rwa [same])
  have available : (dagSizeFloor ws.length op keep == (fuel-1)+1) = true → t = 0 := by
    intro directed
    have exactBudget := beq_iff_eq.mp directed
    have first := dagKeepLength (keep.testBit 0) x ws
    have second := dagKeepLength (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
    change dagSizeFloor ws.length op keep = (fuel-1)+1 at exactBudget
    unfold dagSizeFloor at exactBudget
    dsimp only [bank, dagKept] at size
    omega
  have refuses := openBank available
  exact Bool.noConfusion (closed.symm.trans refuses)

theorem dagChildAt {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool} {state child : (Nat × List Nat × List (Nat × Nat × Nat))} {sample : (Nat × Nat)} {tags : List (Nat × Nat)} {a b op keep : Nat}
    (checked : dagCheckChildren mask goal chart cut ref state sample tags = true)
    (ha : a < state.2.1.length)
    (legal : (a = b ∧ op = 2 ∧ keep < 2) ∨ (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4))
    (eval : childState mask (gateToken a b op keep) state = some child)
    (masked : Masked mask goal) (viable : WordViable mask goal child) (nd : state.2.1.Nodup)
    (openChild : dagLocal mask goal chart cut child = false) :
    ref (gateToken a b op keep) child = true := by
  have narrow : dagTooWide state.2.1.length state.1 (gateToken a b op keep) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have tooMany := dagWideChild eval h
    obtain ⟨f,w,path⟩ := child
    simp [dagLocal, tooMany] at openChild
  simp only [dagCheckChildren, dagForceCacheEq, dagForceWordEq, dagCountSignsEq,
    Bool.and_eq_true, decide_eq_true_eq] at checked
  have width := checked.1.1
  have atA := treeBlock_at checked.2 (i := a) (Nat.zero_le _) (by simpa using ha)
  rcases Bool.and_eq_true_iff.mp atA with ⟨unary,binary⟩
  rcases legal with ⟨rfl,rfl,hk⟩ | ⟨ab,hb,hop,hk⟩
  · have atKeep := treeBlock_at unary (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := a) (op := 2)
      (keep := keep) (by omega) (by decide) (by omega)
    have direct := fields.trans eval
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.or_false] using atKeep
  · have atB := treeBlock_at binary (i := b) (by omega) (by omega)
    have atOp := treeBlock_at atB (i := op) (Nat.zero_le _) (by simpa using hop)
    have atKeep := treeBlock_at atOp (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := b) (op := op)
      (keep := keep) (by omega) (by omega) hk
    have direct := fields.trans eval
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.or_false] using atKeep

theorem readWordMasked {mask : Nat} {ws : List Nat}
    (all : ∀ w ∈ ws, Masked mask w) (i : Nat) : Masked mask (ws.getD i 0) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : ws[i]? with
  | none => simp [Masked]
  | some w => exact all w (List.mem_of_getElem? h)

theorem childStateData {mask token : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : childState mask token state = some child)
    (masked : ∀ w ∈ state.2.1, Masked mask w) :
    child.1 < state.1 ∧ ∀ w ∈ child.2.1, Masked mask w := by
  obtain ⟨fuel,ws,history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let a := token / (4 * 3 * 64)
  let b := token / (4 * 3) % 64
  let x := ws.getD a 0
  let y := ws.getD b 0
  let z := if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x
  let rest := keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := z == 0 || z == mask || ws.contains z
  change (if bad then none else if stale then none else
    some (fuel - 1, insertWord z rest, (z,x,y) :: history)) = some child at eval
  by_cases hb : bad = true
  · simp [hb] at eval
  by_cases hs : stale = true
  · simp [hb,hs] at eval
  have eq : (fuel-1, insertWord z rest, (z,x,y) :: history) = child := by simpa [hb,hs] using eval
  subst child
  have pos : 0 < fuel := by
    by_contra! h
    have he : fuel = 0 := by omega
    simp [bad, he] at hb
  refine ⟨by dsimp; omega,?_⟩
  have read (i : Nat) : AvailableWord mask ws (ws.getD i 0) := by
    simp only [List.getD_eq_getElem?_getD]
    cases h : ws[i]? with
    | none => exact Or.inl rfl
    | some a => exact Or.inr (Or.inr (List.mem_of_getElem? h))
  have hm : Masked mask z := by
    apply maskedGate masked
    unfold z
    split
    · exact Or.inr ⟨x,y,read _,read _,Or.inl rfl⟩
    split
    · exact Or.inr ⟨x,y,read _,read _,Or.inr rfl⟩
    · exact Or.inl ⟨x,read _,rfl⟩
  intro w hw
  rcases insertWordMem.mp hw with rfl | other
  · exact hm
  · apply masked w
    apply keepSubset (keep.testBit 0) x ws w
    exact keepSubset (op == 2 || keep.testBit 1) y _ w other

def DagMovesOK (mask goal : Nat) (width : Nat) (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) : Prop :=
  ∀ (i : Nat) (m : (List (List (Nat × Nat) × List (Nat × Nat)))), moves[i]? = some m →
    ∃ select : Fin width → Fin width, DagAuto mask goal select ∧
      ∀ w, Masked mask w → mixMove m w = relabel select w

def dagMoves (cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))) : Array (List (List (Nat × Nat) × List (Nat × Nat))) := (cert.map Prod.fst).toArray

def dagMoveRecordProps {width : Nat} (mask goal : Nat) (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Prop :=
  let (move, select, inverse) := entry
  (∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal

def dagMoveRecordOK {width : Nat} (mask goal : Nat) (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Bool :=
  let (move, select, inverse) := entry
  decide ((∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal)

theorem dagMoveRecordSpec {width : Nat} {mask goal : Nat} {entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))}
    (ok : dagMoveRecordOK mask goal entry = true) : dagMoveRecordProps mask goal entry := by
  rcases entry with ⟨move,select,inverse⟩
  unfold dagMoveRecordProps
  exact of_decide_eq_true ok

theorem dagMovesOfCheck {width : Nat} {mask goal : Nat} {cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))}
    (ok : cert.all (dagMoveRecordOK mask goal) = true) :
    DagMovesOK mask goal width (dagMoves cert) := by
  intro i m get
  simp only [dagMoves, List.getElem?_toArray, List.getElem?_map] at get
  cases e : cert[i]? with
  | none => simp [e] at get
  | some entry =>
    have eq : entry.1 = m := by simpa [e] using get
    rcases entry with ⟨move,select,inverse⟩
    obtain ⟨left,right,bm,gm,basis,mm,mg⟩ :=
      dagMoveRecordSpec (List.all_eq_true.mp ok _ (List.mem_of_getElem? e))
    subst m
    exact ⟨select, dagAutoFromMove left right bm gm basis mm mg⟩

theorem dagLinked {mask goal : Nat} {width count : Nat} {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {parent token : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (bounds : Masked (fullMask width) mask)
    (valid : DagMovesOK mask goal width moves)
    (masked : ∀ w ∈ state.2.1, Masked mask w)
    (ok : dagRef count states moves links parent token state = true)
    {k t : Nat} (live : LiveWord mask goal k t state.2.1.toFinset) :
    ∃ i saved, i < count ∧ states i = some saved ∧ saved.1 = state.1 ∧
      LiveWord mask goal k t saved.2.1.toFinset := by
  unfold dagRef at ok
  split at ok
  · contradiction
  next destination auto h =>
    have hd := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp ok).1
    have finish := (Bool.and_eq_true_iff.mp ok).2
    cases eq : states destination with
    | none => simp [eq] at finish
    | some saved =>
      simp only [eq, Bool.and_eq_true, beq_iff_eq] at finish
      refine ⟨destination,saved,hd,eq,finish.1,?_⟩
      have last := finish.2
      split at last
      · have same : saved.2.1 = state.2.1 := beq_iff_eq.mp last
        rwa [same]
      · split at last
        · contradiction
        next m hm =>
          obtain ⟨select,auto,agree⟩ := valid _ _ hm
          have same : saved.2.1 = dagMoveWords m state.2.1 := beq_iff_eq.mp last
          rw [same, dagMoveSet (fun w hw => agree w (masked w hw))]
          exact liveMaskedImage auto bounds live (fun w hw => masked _ (List.mem_toFinset.mp hw))

theorem dagAllNodes {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (cutSound : ∀ s, WordViable mask goal s → cut s = false)
    (autos : DagMovesOK mask goal width moves)
    (verified : treeBlock 0 count (dagCheckNode mask goal chart cut count
      (dagTrace mask stock fuel forest) moves links sample tags) = true):
    ∀ cap i saved, i < count → dagTrace mask stock fuel forest i = some saved →
      saved.1 = cap → ∀ k t, k ≤ cap → ¬LiveWord mask goal k t saved.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k t kBound live
    rcases s with ⟨remaining, words, history⟩
    let s : (Nat × List Nat × List (Nat × Nat × Nat)) := (remaining, words, history)
    let states := dagTrace mask stock fuel forest
    change states i = some s at stateEq
    have checked := treeBlock_at verified (Nat.zero_le i) (by simpa using iBound)
    change dagCheckNode mask goal chart cut count states moves links sample tags i = true at checked
    simp only [dagCheckNode, stateEq, dagForceWordsEq, Bool.and_eq_true] at checked
    obtain ⟨nd,masked⟩ := dagStateOKSpec checked.1
    have ok := checked.2
    have viable : WordViable mask goal s := ⟨nd,k,t,sFuel ▸ kBound,live⟩
    have scanned := ok
    simp only [dagCheckChildren, Bool.and_eq_true, decide_eq_true_eq] at scanned
    have wide := scanned.1.1
    have absent := scanned.1.2
    rcases wordProgress wide viable with hit | ⟨child, possible, cv⟩
    · simpa [hit] using absent
    obtain ⟨a,b,op,keep,ha,legal,eval⟩ := possible
    have r := dagChildAt ok ha legal eval goalMask cv nd (dagLocalOpen goalMask chartOK cv (cutSound _ cv))
    have ⟨less,cm⟩ := childStateData eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_,k',t',fits,clive⟩ := cv
    obtain ⟨j,dest,bound,restore,fuelEq,tail⟩ :=
      dagLinked maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' t' fits tail

theorem lowerDag {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal) (proper : properWord mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (autos : DagMovesOK mask goal width moves)
    (stockMasked : ∀ w ∈ stock, Masked mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (essentialB mask goal stock) = true)
    (known : Known bounds) (submasks : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (rootCheck : dagCheckRoots mask goal chart (dagKnownCloses goal bounds) witnesses
      (dagRef count (dagTrace mask stock fuel forest) moves links 0)
      stock fuel = true)
    (nodeCheck : treeBlock 0 count (dagCheckNode mask goal chart (dagKnownCloses goal bounds)
      count (dagTrace mask stock fuel forest) moves links sample tags) = true) :
    Lower mask stock goal (fuel+1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive stockMasked build hit proper
  have included : S ⊆ stock.toFinset := fun w hw => List.mem_toFinset.mpr (sub w hw)
  obtain ⟨token,tokenBound,eq⟩ := rootToken stock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := rootState stock fuel token
  have eq' : state.2.1.toFinset = S := eq
  have v : WordViable mask goal state := by
    refine ⟨(rootWordSublist stock token).nodup stockNd,k,t,?_,?_⟩
    · change k ≤ fuel
      omega
    · rwa [eq']
  have cutOpen (s : (Nat × List Nat × List (Nat × Nat × Nat))) (h : WordViable mask goal s) : dagKnownCloses goal bounds s = false := by
    rw [dagKnownClosesEq]
    exact knownClosesSound known submasks h
  have openRoot := dagLocalOpen goalMask chartOK v (cutOpen _ v)
  have allowed : dagAllowedRoot witnesses state.2.1 = true := by
    apply List.all_eq_true.mpr
    intro entry mem
    apply List.contains_iff_mem.mpr
    rw [← List.mem_toFinset, eq']
    exact essentialRequired (List.all_eq_true.mp essential entry mem) sub live
  have checked := treeBlock_at rootCheck (Nat.zero_le token) (by simpa using tokenBound)
  change (!dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart (dagKnownCloses goal bounds) state ||
    dagRef count (dagTrace mask stock fuel forest) moves links 0 token state) = true at checked
  simp only [allowed,openRoot,Bool.not_true,Bool.false_or] at checked
  have finish := dagAllNodes maskBounds goalMask chartOK cutOpen autos nodeCheck
  have fits : k ≤ fuel := by omega
  have still : LiveWord mask goal k t state.2.1.toFinset := by rwa [eq']
  have stateMask : ∀ w ∈ state.2.1, Masked mask w := by
    intro w hw
    exact stockMasked _ ((rootWordSublist stock token).subset hw)
  obtain ⟨i,s,hi,restore,cap,plan⟩ := dagLinked maskBounds autos stateMask checked still
  exact finish fuel i s hi restore cap k t fits plan

def dagLookupLinks (index data indexWidth sizeBits tokenBits destinationBits autoBits trials : Nat) :
    (Nat → Nat → Option (Nat × Nat)) := fun parent token =>
  let entry := unpack index indexWidth parent
  let size := entry &&& ((1 <<< sizeBits) - 1)
  let offset := entry >>> sizeBits
  let width := tokenBits + destinationBits + autoBits
  (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
    (fun _ next lo hi =>
      if Nat.blt lo hi then
        let mid := (lo+hi)/2
        let code := unpack data width mid
        let key := code &&& ((1 <<< tokenBits) - 1)
        if Nat.beq token key then
          some ((code >>> tokenBits) &&& ((1 <<< destinationBits) - 1),
            code >>> (tokenBits + destinationBits))
        else if Nat.blt token key then next lo mid else next (mid+1) hi
      else none) trials) offset (offset+size)

def projectDAGStock (mask : Nat) (source : List Nat) (indices : List Nat) : List Nat :=
  List.rec [] (fun i _ rest => (mask &&& source.getD i 0) :: rest) indices

theorem stockMaskedOfCheck {mask : Nat} {stock : List Nat}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, Masked mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)

theorem suppliesOfCheck {oldMask : Nat} {old new : List Nat} {rename : Nat → Nat}
    (h : new.all (fun w => availableB oldMask old (rename w)) = true) :
    ∀ w ∈ new, AvailableWord oldMask old (rename w) := by
  intro w hw
  exact availableB_spec.mp (List.all_eq_true.mp h w hw)

def dagShift (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (word : Nat) : Nat :=
  mixMove move (word &&& mask)

def dagShiftUnique (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : Nat → Nat → Bool :=
  Nat.rec (fun _ => true) (fun i next occupied =>
    if mask.testBit i then
      dagForceWord (mixMove move (2^i)) (fun col =>
        Nat.beq (col &&& occupied) 0 && dagForceWord (occupied ||| col) next)
    else next occupied)

theorem dagShiftLinear (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : BitLinear (dagShift mask move) := by
  apply bitLinearComp (mixMoveLinear move)
  simpa using bitLinearRight mask 0

theorem dagShiftBasis (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (i : Nat) :
    dagShift mask move (2 ^ i) = if mask.testBit i then mixMove move (2^i) else 0 := by
  have select : 2 ^ i &&& mask = if mask.testBit i then 2^i else 0 := by
    apply Nat.eq_of_testBit_eq
    intro j
    by_cases same : i = j
    · subst j
      simp only [Nat.testBit_and, Nat.testBit_two_pow, decide_true, Bool.true_and]
      cases mask.testBit i <;> simp
    · cases h : mask.testBit i <;> simp [Nat.testBit_and, Nat.testBit_two_pow, same, h]
  rw [dagShift, select]
  split
  · rfl
  · apply Nat.eq_of_testBit_eq
    intro j
    apply Bool.eq_iff_iff.mpr
    rw [mixMoveLinear]
    simp

theorem dagShiftUniqueSpec {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))} {n : Nat} {occupied : Nat}
    (ok : dagShiftUnique mask move n occupied = true) :
    (∀ j < n, ∀ b, (dagShift mask move (2^j)).testBit b = true → occupied.testBit b = false) ∧
    (∀ j < n, ∀ k < n, ∀ b, (dagShift mask move (2^j)).testBit b = true →
      (dagShift mask move (2^k)).testBit b = true → j = k) := by
  induction n generalizing occupied with
  | zero => simp
  | succ n ih =>
    let col := mixMove move (2^n)
    change (if mask.testBit n then dagForceWord col (fun w =>
      Nat.beq (w &&& occupied) 0 && dagForceWord (occupied ||| w) (dagShiftUnique mask move n))
      else dagShiftUnique mask move n occupied) = true at ok
    cases active : mask.testBit n
    · simp [active,dagForceWordEq] at ok
      obtain ⟨existing,unique⟩ := ih ok
      have dead : dagShift mask move (2^n) = 0 := by simp [dagShiftBasis,active]
      refine ⟨?_,?_⟩
      · intro j hj b h
        by_cases same : j = n
        · simp [same,dead] at h
        · exact existing j (by omega) b h
      · intro j hj k hk b a c
        by_cases e : j = n
        · simp [e,dead] at a
        by_cases e' : k = n
        · simp [e',dead] at c
        exact unique j (by omega) k (by omega) b a c
    · simp only [active,ite_true,dagForceWordEq,Bool.and_eq_true] at ok
      have disjoint := Nat.beq_eq.mp ok.1
      obtain ⟨existing,unique⟩ := ih ok.2
      have colEq : dagShift mask move (2^n) = col := by simp [dagShiftBasis,active,col]
      have old {j b : Nat} (hj : j < n) (h : (dagShift mask move (2^j)).testBit b = true) :
          occupied.testBit b = false ∧ col.testBit b = false := by
        simpa [Nat.testBit_or, Bool.or_eq_false_iff] using existing j hj b h
      refine ⟨?_,?_⟩
      · intro j hj b h
        by_cases same : j = n
        · rw [same,colEq] at h
          have bit := congrArg (fun w => Nat.testBit w b) disjoint
          simpa [Nat.testBit_and,h] using bit
        · exact (old (by omega) h).1
      · intro j hj k hk b a c
        by_cases e : j = n
        · by_cases e' : k = n
          · exact e.trans e'.symm
          · rw [e,colEq,(old (by omega) c).2] at a
            contradiction
        by_cases e' : k = n
        · rw [e',colEq,(old (by omega) a).2] at c
          contradiction
        exact unique j (by omega) k (by omega) b a c

theorem dagShiftGates {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))} {width : Nat}
    (bounded : Masked (fullMask width) mask) (checked : dagShiftUnique mask move width 0 = true) :
    (∀ a b, dagShift mask move (a &&& b) = dagShift mask move a &&& dagShift mask move b) ∧
    (∀ a b, dagShift mask move (a ||| b) = dagShift mask move a ||| dagShift mask move b) ∧
    (∀ a b, dagShift mask move (a ^^^ b) = dagShift mask move a ^^^ dagShift mask move b) := by
  let f := dagShift mask move
  have lin := dagShiftLinear mask move
  have uniq {j k i : Nat} (hj : (f (2^j)).testBit i = true) (hk : (f (2^k)).testBit i = true) : j = k := by
    have within {m : Nat} (a : (f (2^m)).testBit i = true) : m < width := by
      by_contra! big
      have eq := congrArg (fun w => Nat.testBit w m) bounded
      have zero : mask.testBit m = false := by
        simpa [Masked,fullMask,Nat.testBit_and,Nat.testBit_two_pow_sub_one,show ¬m < width by omega] using eq.symm
      simp [f,dagShiftBasis,zero] at a
    exact (dagShiftUniqueSpec checked).2 j (within hj) k (within hk) i hj hk
  refine ⟨?_,?_,?_⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    apply Bool.eq_iff_iff.mpr
    rw [Nat.testBit_and, Bool.and_eq_true, lin, lin, lin]
    constructor
    · rintro ⟨j,hj,h⟩
      rw [Nat.testBit_and, Bool.and_eq_true] at hj
      exact ⟨⟨j,hj.1,h⟩,⟨j,hj.2,h⟩⟩
    · rintro ⟨⟨j,hj,q⟩,⟨k,hk,r⟩⟩
      have same := uniq q r
      subst k
      exact ⟨j,by simp [Nat.testBit_and,hj,hk],q⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    apply Bool.eq_iff_iff.mpr
    rw [lin (a ||| b) i, Nat.testBit_or, Bool.or_eq_true, lin a i, lin b i]
    simp only [Nat.testBit_or, Bool.or_eq_true]
    constructor
    · rintro ⟨j,(left | right),same⟩
      · exact Or.inl ⟨j,left,same⟩
      · exact Or.inr ⟨j,right,same⟩
    · rintro (⟨j,left,same⟩ | ⟨j,right,same⟩)
      · exact ⟨j,Or.inl left,same⟩
      · exact ⟨j,Or.inr right,same⟩
  · intro a b
    apply Nat.eq_of_testBit_eq; intro i
    have l := lin a i
    have r := lin b i
    have v := lin (a ^^^ b) i
    cases pa : (f a).testBit i <;> cases pb : (f b).testBit i
    · rw [Nat.testBit_xor,pa,pb]
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨j,hj,h⟩ := v.mp yes
      have disj : a.testBit j = true ∨ b.testBit j = true := by
        rw [Nat.testBit_xor] at hj
        cases aj : a.testBit j <;> cases bj : b.testBit j <;> simp [aj,bj] at hj ⊢
      rcases disj with da | db
      · have := l.mpr ⟨j,da,h⟩
        change (f a).testBit i = true at this
        simp [pa] at this
      · have := r.mpr ⟨j,db,h⟩
        change (f b).testBit i = true at this
        simp [pb] at this
    · rw [Nat.testBit_xor,pa,pb]
      apply v.mpr
      obtain ⟨j,hj,h⟩ := r.mp pb
      have notA : a.testBit j = false := Bool.eq_false_iff.mpr (fun yes => by
        have := l.mpr ⟨j,yes,h⟩
        change (f a).testBit i = true at this
        simp [pa] at this)
      exact ⟨j,by simp [Nat.testBit_xor,notA,hj],h⟩
    · rw [Nat.testBit_xor,pa,pb]
      apply v.mpr
      obtain ⟨j,hj,h⟩ := l.mp pa
      have notB : b.testBit j = false := Bool.eq_false_iff.mpr (fun yes => by
        have := r.mpr ⟨j,yes,h⟩
        change (f b).testBit i = true at this
        simp [pb] at this)
      exact ⟨j,by simp [Nat.testBit_xor,hj,notB],h⟩
    · rw [Nat.testBit_xor,pa,pb]
      apply Bool.eq_false_iff.mpr
      intro yes
      obtain ⟨j,hj,h⟩ := v.mp yes
      obtain ⟨a',ha,q⟩ := l.mp pa
      obtain ⟨b',hb,r⟩ := r.mp pb
      have ea := uniq h q
      have eb := uniq h r
      rw [← ea] at ha
      rw [← eb] at hb
      simp [Nat.testBit_xor,ha,hb] at hj

def dagShiftCheck (width mask goal oldMask oldGoal : Nat) (stock old : List Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : Bool :=
  Nat.beq (mask &&& fullMask width) mask && dagShiftUnique mask move width 0 &&
    Nat.beq (dagShift mask move mask) oldMask && Nat.beq (dagShift mask move goal) oldGoal &&
    stock.all (fun w => availableB oldMask old (dagShift mask move w))

theorem dagShiftLower {width mask goal oldMask oldGoal : Nat} {stock old : List Nat} {min : Nat}
    (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (origin : Lower oldMask old oldGoal min)
    (ok : dagShiftCheck width mask goal oldMask oldGoal stock old move = true) :
    Lower mask stock goal min := by
  simp only [dagShiftCheck,Bool.and_eq_true,Nat.beq_eq] at ok
  obtain ⟨⟨⟨⟨bounded,unique⟩,masks⟩,goals⟩,supply⟩ := ok
  obtain ⟨andG,orG,xorG⟩ := dagShiftGates bounded unique
  have zero : dagShift mask move 0 = 0 := by
    apply Nat.eq_of_testBit_eq
    intro i
    apply Bool.eq_iff_iff.mpr
    rw [dagShiftLinear]
    simp
  apply lowerMap (dagShift mask move) zero masks (fun w => by rw [xorG,masks]) andG orG (suppliesOfCheck supply)
  rwa [goals]

def moveSchedule (stages : Array (List (Nat × Nat) × List (Nat × Nat))) (indices : List Nat) : (List (List (Nat × Nat) × List (Nat × Nat))) :=
  List.rec [] (fun i _ rest => stages[i]?.getD ([],[]) :: rest) indices

def hcsGateVal {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    BitVec rows :=
  let args := g.inputs.map fun i => bank.getD i 0
  match g.op with
  | PEqualNP.CircuitLowerBounds.GateOp.and => args.foldr (· &&& ·) (BitVec.allOnes rows)
  | PEqualNP.CircuitLowerBounds.GateOp.or => args.foldr (· ||| ·) 0
  | PEqualNP.CircuitLowerBounds.GateOp.not => ~~~(args.headD 0)
  | _ => 0

def hcsStep {rows : Nat} (bank : List (BitVec rows)) (g : PEqualNP.CircuitLowerBounds.Gate) :
    List (BitVec rows) :=
  bank ++ [hcsGateVal bank g]

theorem hcsGetDBit {rows : Nat} (bank : List (BitVec rows)) (i : Nat) (k : Nat) :
    (bank.getD k 0).getLsbD i = (bank.map fun w => w.getLsbD i).getD k false := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_map]
  cases bank[k]? <;> simp

theorem hcsAndBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· &&& ·) (BitVec.allOnes rows)).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).all id := by
  induction xs with
  | nil => simp [i.isLt]
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_and, List.map_cons, List.all_cons, id_eq, ih]

theorem hcsOrBit {rows : Nat} (xs : List (BitVec rows)) (i : Fin rows) :
    (xs.foldr (· ||| ·) 0).getLsbD i.val = (xs.map fun w => w.getLsbD i.val).any id := by
  induction xs with
  | nil => simp
  | cons a t ih => simp only [List.foldr_cons, BitVec.getLsbD_or, List.map_cons, List.any_cons, id_eq, ih]

theorem hcsGateBit {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp)) :
    (hcsGateVal bank g).getLsbD i.val =
      g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false) := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  rcases hop with rfl | rfl | rfl
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsAndBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, hcsOrBit, List.map_map]
    congr 1
    apply List.map_congr_left
    intro k _
    exact hcsGetDBit bank i.val k
  · simp only [hcsGateVal, PEqualNP.CircuitLowerBounds.GateOp.eval, BitVec.getLsbD_not, i.isLt,
      decide_true, Bool.true_and]
    cases ins with
    | nil => simp
    | cons k _ => simp only [List.map_cons, List.headD_cons, hcsGetDBit]

theorem hcsFoldBits {rows : Nat} (bank : List (BitVec rows)) (i : Fin rows)
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    (gs.foldl hcsStep bank).map (fun w => w.getLsbD i.val) =
      gs.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
        (bank.map fun w => w.getLsbD i.val) := by
  induction gs generalizing bank with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons]
    have hstep : (hcsStep bank g).map (fun w => w.getLsbD i.val) =
        (bank.map fun w => w.getLsbD i.val) ++
          [g.op.eval (g.inputs.map fun k => (bank.map fun w => w.getLsbD i.val).getD k false)] := by
      simp only [hcsStep, List.map_append, List.map_cons, List.map_nil,
        hcsGateBit bank i g (hfan g List.mem_cons_self).1]
    rw [ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg')), hstep]

theorem hcsGateWord {rows : Nat} (bank : List (BitVec rows))
    (g : PEqualNP.CircuitLowerBounds.Gate)
    (hop : g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp))
    (hlen : g.inputs.length ≤ 2) :
    GateWord (fullMask rows) (bank.map BitVec.toNat) (hcsGateVal bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  have zeroAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) (fullMask rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl | rfl
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal, fullMask] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inl (by simp [hcsGateVal, BitVec.toNat_and])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal] using zeroAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact Or.inr ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inr (by simp [hcsGateVal, BitVec.toNat_or])⟩
        | cons c t => simp at hlen
  · cases ins with
    | nil => exact Or.inl ⟨0, zeroAv, by simpa [hcsGateVal] using notNat (0 : BitVec rows)⟩
    | cons a _ => exact Or.inl ⟨_, toNatAvailable bank a, by simpa [hcsGateVal] using notNat (bank.getD a 0)⟩

theorem hcsBuilds {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or,
      PEqualNP.CircuitLowerBounds.GateOp.not} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
      g.inputs.length ≤ 2) :
    ∃ vs, vs.length = gs.length ∧ WordBuilds (fullMask rows) (bank.map BitVec.toNat) vs ∧
      ∀ v ∈ gs.foldl hcsStep bank, v.toNat ∈ vs ++ bank.map BitVec.toNat := by
  induction gs generalizing bank with
  | nil => exact ⟨[], rfl, trivial, fun _ h => List.mem_map_of_mem h⟩
  | cons g gs ih =>
    let v := hcsGateVal bank g
    have hg := hfan g List.mem_cons_self
    obtain ⟨xs, len, build, sub⟩ := ih (hcsStep bank g) (fun g' hg' => hfan g' (List.mem_cons_of_mem _ hg'))
    have eq : (hcsStep bank g).map BitVec.toNat = bank.map BitVec.toNat ++ [v.toNat] := by
      simp [hcsStep, v]
    rw [eq] at build
    refine ⟨v.toNat :: xs, by simp [len], ⟨hcsGateWord bank g hg.1 hg.2, buildsWeaken ?_ build⟩, ?_⟩
    · intro u hu; exact Or.inr (Or.inr (by simpa [or_comm] using hu))
    · intro u hu; have m := sub u hu; rw [eq] at m
      simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using m

def hcsCheckPow (p : Nat → Bool) : Nat → Nat → Bool
  | 0, s => p s
  | k + 1, s => hcsCheckPow p k s && hcsCheckPow p k (s + 2 ^ k)

theorem hcsCheckPow_spec {p : Nat → Bool} {k s i : Nat}
    (h : hcsCheckPow p k s = true) (lo : s ≤ i) (hi : i < s + 2 ^ k) : p i = true := by
  induction k generalizing s with
  | zero =>
    have e : i = s := by omega
    simpa [hcsCheckPow, e] using h
  | succ k ih =>
    simp only [hcsCheckPow, Bool.and_eq_true] at h
    by_cases hlt : i < s + 2 ^ k
    · exact ih h.1 lo hlt
    · exact ih h.2 (by omega) (by rw [Nat.pow_succ] at hi; omega)

theorem hcsLowerEq {m1 m2 g1 g2 min : Nat} {b1 b2 : List Nat}
    (hm : m1 = m2) (hb : b1 = b2) (hg : g1 = g2)
    (h : Lower m1 b1 g1 min) : Lower m2 b2 g2 min := by
  subst hm; subst hb; subst hg; exact h

theorem hcsEvalWord {n : Nat} (raw : List (BitVec (2 ^ n))) (goal : BitVec (2 ^ n))
    (f : (Fin n → Bool) → Bool)
    (hRaw : hcsCheckPow (fun r => (raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin n => r.testBit j.val) n 0 = true)
    (hGoal : hcsCheckPow (fun r => goal.getLsbD r == f (fun j : Fin n => r.testBit j.val)) n 0 = true)
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hev : ∀ x, C.eval (List.ofFn x) = f x) :
    (C.gates.foldl hcsStep raw).getD C.output 0 = goal := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  let y : Fin n → Bool := fun k => j.testBit k.val
  have hbank : raw.map (fun v => v.getLsbD j) = List.ofFn y :=
    beq_iff_eq.mp (hcsCheckPow_spec hRaw (Nat.zero_le j) (Nat.zero_add _ ▸ hj))
  have hfg : goal.getLsbD j = f y :=
    beq_iff_eq.mp (hcsCheckPow_spec hGoal (Nat.zero_le j) (Nat.zero_add _ ▸ hj))
  have hbits := hcsFoldBits raw ⟨j, hj⟩ C.gates hfan
  have hevj : (C.wires (List.ofFn y)).getD C.output false = f y := hev y
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (List.ofFn y)).getD C.output false = f y at hevj
  rw [← hbank, ← hbits] at hevj
  rw [hfg, ← hevj, ← hcsGetDBit]

theorem hcsLower {n : Nat} (raw : List (BitVec (2 ^ n))) (goal : BitVec (2 ^ n)) (min : Nat)
    (f : (Fin n → Bool) → Bool)
    (hRaw : hcsCheckPow (fun r => (raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin n => r.testBit j.val) n 0 = true)
    (hGoal : hcsCheckPow (fun r => goal.getLsbD r == f (fun j : Fin n => r.testBit j.val)) n 0 = true)
    (claim : Lower (fullMask (2 ^ n)) (raw.map BitVec.toNat) goal.toNat min)
    (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize n f t) : min ≤ t := by
  obtain ⟨C, hfan, hsz, hev⟩ := h
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates hfan
  let eb := C.gates.foldl hcsStep raw
  have same : eb.getD C.output 0 = goal := hcsEvalWord raw goal f hRaw hGoal C hfan hev
  have av : AvailableWord (fullMask (2 ^ n)) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length ≤ t := hsz
  omega

theorem promiseWord {n m : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hrep : PEqualNP.Represents.Represents A C) :
    (C.gates.foldl hcsStep raw).getD C.output 0 = goal := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hp
    · simp at hj
    · exact hp
  let u : Fin n := ⟨j / m, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
  let v : Fin m := ⟨j % m, Nat.mod_lt j hm⟩
  have hjEq : m * u.val + v.val = j := Nat.div_add_mod j m
  have hbank := hRaw u v
  have hfg := hGoal u v
  have hbits := hcsFoldBits raw ⟨j, hj⟩ C.gates hfan
  have hevj := hrep u v
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (PEqualNP.Represents.oneEach u v)).getD C.output false = A u v at hevj
  rw [hjEq] at hbank hfg
  rw [← hbank, ← hbits] at hevj
  rw [hfg, ← hevj, ← hcsGetDBit]

theorem promiseLower {n m : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    {min budget : Nat}
    (claim : Lower (fullMask (n * m)) (raw.map BitVec.toNat) goal.toNat min)
    (hbudget : budget < min) :
    ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      C.size ≤ budget ∧ PEqualNP.Represents.Represents A C := by
  rintro ⟨C, hfan, hsize, hrep⟩
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates hfan
  let eb := C.gates.foldl hcsStep raw
  have same : eb.getD C.output 0 = goal := promiseWord raw goal A hRaw hGoal C hfan hrep
  have av : AvailableWord (fullMask (n * m)) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length ≤ budget := hsize
  omega

theorem promiseLowerStock {mask goal min : Nat} {raw stock : List Nat}
    (sub : raw.all (fun w => w == 0 || w == mask || stock.contains w) = true)
    (bound : Lower mask stock goal min) : Lower mask raw goal min := by
  have hs : ∀ w ∈ raw, AvailableWord mask stock w := by
    intro w hw
    have h := List.all_eq_true.mp sub w hw
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    rcases h with (rfl | rfl) | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h)
  intro values built available
  exact bound values (buildsWeaken hs built) (availableWeaken (by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · exact Or.inr (Or.inr (List.mem_append_left _ h))
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_append_right _ hx))) (hs w h)
  ) available)

theorem twolitLower {n rows budget : Nat} (pair : Fin rows → Fin n × Fin n)
    (raw : List (BitVec rows)) (goal : BitVec rows) (mask : Nat)
    (hraw : ∀ r, raw.map (fun w => w.getLsbD r.val) =
      List.ofFn (fun k : Fin n => decide (k = (pair r).1 ∨ k = (pair r).2)))
    (hgoal : ∀ r, goal.getLsbD r.val =
      mask.testBit (n * min (pair r).1.val (pair r).2.val + max (pair r).1.val (pair r).2.val))
    (claim : Lower (fullMask rows) (raw.map BitVec.toNat) goal.toNat (budget + 1))
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (fan : PEqualNP.MetaComplexity.FanInTwo C) (size : C.size ≤ budget)
    (eval : ∀ i j : Fin n, C.eval (List.ofFn (fun k : Fin n => decide (k = i ∨ k = j))) =
      mask.testBit (n * min i.val j.val + max i.val j.val)) : False := by
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates fan
  let bank := C.gates.foldl hcsStep raw
  have same : bank.getD C.output 0 = goal := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    let r : Fin rows := ⟨i, hi⟩
    have he := eval (pair r).1 (pair r).2
    change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
      (List.ofFn (fun k : Fin n => decide (k = (pair r).1 ∨ k = (pair r).2)))).getD C.output false =
      _ at he
    rw [← hraw r, ← hcsFoldBits raw r C.gates fan] at he
    rw [hgoal r, ← he, ← hcsGetDBit]
  have hit : AvailableWord (fullMask rows) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : bank[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have h := claim vs built hit
  have hs : C.gates.length ≤ budget := size
  omega

def moveStages : Array (List (Nat × Nat) × List (Nat × Nat)) := #[]
def sBase : List Nat := [0x3f, 0x7c2, 0x7884, 0x39108, 0xd2210, 0x1a4420]
def sGoal : Nat := 0x4bb63
def s0Mask : Nat := 0x58019
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [0, 3, 4]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0StockWords, 5, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 15, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 4, 16, 3, 3, 3, 3, 3, 3, 3, 3, 3], rfl⟩
def s0Sample : (Nat × Nat) := (0x804808120803c060f020000600, 6)
def s0Witnesses := unpackWitnesses s0StockWords [271376, 531984, 9220]
def s0Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xe1 0x78813142020007 5 2 11 2 1 2
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 3 14 0xc4058a10104038 i
def s0Tags := dagTraceTags s0Mask 6 (dagTagBases s0StockWords 0x30303 0x3ab57 6) 4 s0Data
def s0States := dagTrace s0Mask s0StockWords 4 s0Data
def s0MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s0Moves := dagMoves s0MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Autos : DagMovesOK s0Mask s0Goal 21 s0Moves := dagMovesOfCheck (by decide +kernel)
def s0Check := dagCheckNode s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) 4 s0States s0Moves s0Links s0Sample s0Tags
def s0RootAt (token : Nat) : Bool :=
  let s := rootState s0StockWords 4 token
  !dagAllowedRoot s0Witnesses s.2.1 || dagLocal s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s ||
  dagRef 4 s0States s0Moves s0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RootBlock0 : treeBlock 0 8 s0RootAt = true := by decide +kernel
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 4 s0States s0Moves s0Links 0) s0StockWords 4 = true := s0RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block0 : treeBlock 0 4 s0Check = true := by decide +kernel
theorem s0Blocks : treeBlock 0 4 s0Check = true := s0Block0
theorem s0Known : Known s0Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Stock : Lower s0Mask s0StockWords s0Goal 5 := by
  apply lowerDag _ _ _ _ s0Autos _ _ _ s0Known _ s0Roots s0Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s0StockWords; decide +kernel
  · decide +kernel
  · simp only [s0Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s1Mask : Nat := 0x104825
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [0, 2, 5]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 5, s1Goal)
def s1Cuts : List (Nat × List Nat × Nat × Nat) := []
def s1Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 14, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], rfl⟩
def s1Sample : (Nat × Nat) := (0xa02c1c0b0102c2805010140400, 6)
def s1Witnesses := unpackWitnesses s1StockWords [262146, 5634, 529934]
def s1Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xb20288092020800000781 0x5b18481838102b1c5620431e33192314181d100d08080007 7 3 11 4 1 3
def s1Data : (Nat → Nat × Nat) := fun i => decodeNode 4 15 0x631788040c4b1e1020ec6458e2b14103a203440408070 i
def s1Tags := dagTraceTags s1Mask 6 (dagTagBases s1StockWords 0x6e07 0x346cb 6) 4 s1Data
def s1States := dagTrace s1Mask s1StockWords 4 s1Data
def s1MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s1Moves := dagMoves s1MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Autos : DagMovesOK s1Mask s1Goal 21 s1Moves := dagMovesOfCheck (by decide +kernel)
def s1Check := dagCheckNode s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) 12 s1States s1Moves s1Links s1Sample s1Tags
def s1RootAt (token : Nat) : Bool :=
  let s := rootState s1StockWords 4 token
  !dagAllowedRoot s1Witnesses s.2.1 || dagLocal s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) s ||
  dagRef 12 s1States s1Moves s1Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1RootBlock0 : treeBlock 0 8 s1RootAt = true := by decide +kernel
theorem s1Roots : dagCheckRoots s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) s1Witnesses (dagRef 12 s1States s1Moves s1Links 0) s1StockWords 4 = true := s1RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block0 : treeBlock 0 12 s1Check = true := by decide +kernel
theorem s1Blocks : treeBlock 0 12 s1Check = true := s1Block0
theorem s1Known : Known s1Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 5 := by
  apply lowerDag _ _ _ _ s1Autos _ _ _ s1Known _ s1Roots s1Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s1StockWords; decide +kernel
  · decide +kernel
  · simp only [s1Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s2Mask : Nat := 0x128029
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [0, 3, 5]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 5, s2Goal)
def s2Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca0e6c58b7a928398a410c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 5 := by
  apply lowerRelabelMasked s2Rows s1Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s3Mask : Nat := 0x1c0031
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [0, 4, 5]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 5, s3Goal)
def s3Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148c1ee6cd8b92928398a311020 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 5 := by
  apply lowerRelabelMasked s3Rows s1Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s4Mask : Nat := 0x99cf
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [0, 1, 2, 3]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4StockWords, 5, s4Goal)
def s4Cuts : List (Nat × List Nat × Nat × Nat) := []
def s4Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 11, 15, 0, 0, 0, 0, 0, 0, 0, 0, 2, 7, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2], rfl⟩
def s4Sample : (Nat × Nat) := (0x60f03830040c0382c0e08018200400, 7)
def s4Witnesses := unpackWitnesses s4StockWords [527367, 786435, 7683, 267783]
def s4Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x1 0xf 2 1 4 1 1 1
def s4Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x1e i
def s4Tags := dagTraceTags s4Mask 7 (dagTagBases s4StockWords 0xece0301 0x84f5653 7) 4 s4Data
def s4States := dagTrace s4Mask s4StockWords 4 s4Data
def s4MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s4Moves := dagMoves s4MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Autos : DagMovesOK s4Mask s4Goal 21 s4Moves := dagMovesOfCheck (by decide +kernel)
def s4Check := dagCheckNode s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) 1 s4States s4Moves s4Links s4Sample s4Tags
def s4RootAt (token : Nat) : Bool :=
  let s := rootState s4StockWords 4 token
  !dagAllowedRoot s4Witnesses s.2.1 || dagLocal s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) s ||
  dagRef 1 s4States s4Moves s4Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4RootBlock0 : treeBlock 0 16 s4RootAt = true := by decide +kernel
theorem s4Roots : dagCheckRoots s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) s4Witnesses (dagRef 1 s4States s4Moves s4Links 0) s4StockWords 4 = true := s4RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block0 : treeBlock 0 1 s4Check = true := by decide +kernel
theorem s4Blocks : treeBlock 0 1 s4Check = true := s4Block0
theorem s4Known : Known s4Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4StockWords s4Goal 5 := by
  apply lowerDag _ _ _ _ s4Autos _ _ _ s4Known _ s4Roots s4Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s4StockWords; decide +kernel
  · decide +kernel
  · simp only [s4Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s5Mask : Nat := 0x42ad7
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [0, 1, 2, 4]
def s5Fact : (Nat × List Nat × Nat × Nat) := (s5Mask, s5StockWords, 5, s5Goal)
def s5Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149c60f9398d5a909398a320820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5StockWords s5Goal 5 := by
  apply lowerRelabelMasked s5Rows s4Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s6Mask : Nat := 0x5b81d
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [0, 2, 3, 4]
def s6Fact : (Nat × List Nat × Nat × Nat) := (s6Mask, s6StockWords, 6, s6Goal)
def s6Witnesses := unpackWitnesses s6StockWords [262146, 533520, 794128, 9220]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6StockWords s6Goal 6 := by
  apply essentialLift (witnesses := s6Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s7Mask : Nat := 0x104ce7
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [0, 1, 2, 5]
def s7Fact : (Nat × List Nat × Nat × Nat) := (s7Mask, s7StockWords, 6, s7Goal)
def s7Witnesses := unpackWitnesses s7StockWords [527367, 5634, 792078, 267783]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7StockWords s7Goal 6 := by
  apply essentialLift (witnesses := s7Witnesses) (cut := s1Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s1StockWords) (by decide +kernel)
  · exact s1Stock
  · decide +kernel
def s8Mask : Nat := 0x12d82d
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [0, 2, 3, 5]
def s8Fact : (Nat × List Nat × Nat × Nat) := (s8Mask, s8StockWords, 6, s8Goal)
def s8Witnesses := unpackWitnesses s8StockWords [262146, 524291, 7683, 794129]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8StockWords s8Goal 6 := by
  apply essentialLift (witnesses := s8Witnesses) (cut := s2Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s2StockWords) (by decide +kernel)
  · exact s2Stock
  · decide +kernel
def s9Mask : Nat := 0x1c6835
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [0, 2, 4, 5]
def s9Fact : (Nat × List Nat × Nat × Nat) := (s9Mask, s9StockWords, 6, s9Goal)
def s9Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148c26f9398d5a928398a320820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 6 := by
  apply lowerRelabelMasked s9Rows s8Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s10Mask : Nat := 0x1f8039
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [0, 3, 4, 5]
def s10Fact : (Nat × List Nat × Nat × Nat) := (s10Mask, s10StockWords, 8, s10Goal)
def s10Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s2Fact, s3Fact]
def s10Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 15, 18, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 4, 16, 17, 19, 3, 3, 3, 3, 3, 3, 3], rfl⟩
def s10Sample : (Nat × Nat) := (0xa04826120804808120a03c220f0803c060f0a0142605088140805018142800020000600, 16)
def s10Witnesses := unpackWitnesses s10StockWords [271376, 531984, 9220, 795667]
def s10Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x1467a28d10684538a9b8ccd26433020004b8a4952228ccc6062e20000004494001111879416a0830047f8bf480000007c28001ec40007a880000000007990001d340007390000000e526dd0001b420006c88001b020006b8b584000d510003505936c7200000018a4000611ae640000000000000000b180002b14000a8453128cc0000004fa252c000931490a4451e400000023491828a2448a1c8000000000000000000043080010a28053a600000007223889bc8dc26d10000000d826b134919c80000000000000cc20000000000ca260500017c4a780002908000a2250127893849a200026092c40000000000000000000232800000038e0000dc40003520000c8c0003111808b1000000014200000002711308000000000121000040800000000000000000e203f403c001 0xab92c441959ecc50c80564d0131800486402138c686201c309942d40716d8708633554194a68ca10263a7a3145a0189cc0a4c003a170084cb1429d8a530c50796200b00425cc712c638b003048b142b80716525ab192c57995a94c7520638783145681392c04c5c012150083b98a04c02157258a432b471951d8c50e40566b029248098b402424010a69344018e29e4b14cc409632a23008840020880204331c518142a70e10cc6aa862952b14291880fe63ca2031388149080441e010946284db14a498a11ec400e0084b98e258c713c0609c92c4db10258c78bc0220d00849b100300212e048936200580426588530c409631f4a98da50c55246289101b468078ac024140108f92c048042358a118038a092d4fc96274cad3463a9031c4718a22c09cba0262a009040042258c10e0608501c41c9a200ca1006507e0344461c21a4d9092628292c40b1b1fccd8d206a7d0252d80e9040440e01077620028041e64b008010776203380e80c020f6c407a31f3c18f1d8c50e003e6601d2c8098a40240401074c3839b149c9880e2652703142c00f100048500106c92c3418a1580a87c0241a0083649619cc507802425008298140e4040d52605201c1c0081a1880ce62850012118041ba4b4db2586b6203498f998c50ae03e4f01e1f8098dc0484e012220082a81a114030c40205e3283081817d8c0bc650540342901a0d8040a20505a6302801414d890a26485692c2ab10150068a4022500083261c18e4b0c0c6c5d3362e19316cc74b2628580362b81a93c0d06a0242100826318118ca07a0504a6241e01a0ec0d0740504500c2200e1198a086060380341b00e0f4c6072c483e92c1e3100ecc64746283801e1b00e1370e09726c4992c2431291d8808466c4132a2001b0fc0d46e0683502a100040780a062c60260281598e0940a0480502b31c1180e0698804c652253141201488c0206726a32932184960bd8d45cc542d6201619a8a8ca8526282802a138148880a04203c200120f014050c500c010136200d1930140201a0380c31c0b31004004414020040080a31304d8801203c030080818e02cc70186280b00807310034044140200900803193014c5008024030080ec968718ac36c4c196200c19585cc7c2a63c123140881583c07c1003c07013010042de4b166c56ac62a55310284cad146547c31f3a98a1bc0acca0524e01f1a00987c024020100000f 13 4 12 8 1 4
def s10Data : (Nat → Nat × Nat) := fun i => decodeNode 8 20 0x92c01c38b401cb5031b462b0192dad92cad030b032bad01cae027ad62a0192cab62001c38a2629a292ca6620a6628a2620a2028a3031a232b0192d8b92c8b0309e32b8b92c9b6209b31d8b62191620910249731f9131b9131591620933149101b9131c8b92c8f3148b6288c01c8c0278b32a0163089c387d030879367d01c859317d9348392c7d6367d328803367d0347e0257d31f016207631f7692c7931e76620773147631401c38706297062070329703147002b0192d6692c6692c6c620669306a31f6662067314673146602901c384f92c4f01062030616364f6305e3285e3364f3264f31d4f6305a3144f0364f0354f92c506205001a50624530115032451008500344f01f01c38356304c936356244a92c3562535620356284300c4501c44030433363532a35036350353592c383183d6203831938314386243901e380343501c3602a350130193520932206303192c206352062a20620203352031c2b32a203142002a2002920329233142302923008230282001e2001220009010281e92d0262b02626023261a6200232b0231f026201631e0262613620133140202b0231c1001f0262009011093140b0080b010090080901e020130232603314030120300803008020080100f00 i
def s10Tags := dagTraceTags s10Mask 16 (dagTagBases s10StockWords 0xf8f0000f0000ff 0xcce472522729111b 16) 7 s10Data
def s10States := dagTrace s10Mask s10StockWords 7 s10Data
def s10MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s10Moves := dagMoves s10MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Autos : DagMovesOK s10Mask s10Goal 21 s10Moves := dagMovesOfCheck (by decide +kernel)
def s10Check := dagCheckNode s10Mask s10Goal s10Chart (dagKnownCloses s10Goal s10Cuts) 184 s10States s10Moves s10Links s10Sample s10Tags
def s10RootAt (token : Nat) : Bool :=
  let s := rootState s10StockWords 7 token
  !dagAllowedRoot s10Witnesses s.2.1 || dagLocal s10Mask s10Goal s10Chart (dagKnownCloses s10Goal s10Cuts) s ||
  dagRef 184 s10States s10Moves s10Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10RootBlock0 : treeBlock 0 16 s10RootAt = true := by decide +kernel
theorem s10Roots : dagCheckRoots s10Mask s10Goal s10Chart (dagKnownCloses s10Goal s10Cuts) s10Witnesses (dagRef 184 s10States s10Moves s10Links 0) s10StockWords 7 = true := s10RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block0 : treeBlock 0 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block16 : treeBlock 16 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block32 : treeBlock 32 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block48 : treeBlock 48 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block64 : treeBlock 64 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block80 : treeBlock 80 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block96 : treeBlock 96 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block112 : treeBlock 112 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block128 : treeBlock 128 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block144 : treeBlock 144 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block160 : treeBlock 160 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block176 : treeBlock 176 8 s10Check = true := by decide +kernel
theorem s10Verified : treeBlock 0 184 s10Check = true := (@treeBlock_merge 0 96 88 s10Check (@treeBlock_merge 0 48 48 s10Check (@treeBlock_merge 0 16 32 s10Check s10Block0 (@treeBlock_merge 16 16 16 s10Check s10Block16 s10Block32)) (@treeBlock_merge 48 16 32 s10Check s10Block48 (@treeBlock_merge 64 16 16 s10Check s10Block64 s10Block80))) (@treeBlock_merge 96 48 40 s10Check (@treeBlock_merge 96 16 32 s10Check s10Block96 (@treeBlock_merge 112 16 16 s10Check s10Block112 s10Block128)) (@treeBlock_merge 144 16 24 s10Check s10Block144 (@treeBlock_merge 160 16 8 s10Check s10Block160 s10Block176))))
theorem s10Blocks : treeBlock 0 184 s10Check = true := s10Verified
theorem s10Known : Known s10Cuts := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s3Stock) s2Stock) s0Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 8 := by
  apply lowerDag _ _ _ _ s10Autos _ _ _ s10Known _ s10Roots s10Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s10StockWords; decide +kernel
  · decide +kernel
  · simp only [s10Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def s11Mask : Nat := 0x5bbdf
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [0, 1, 2, 3, 4]
def s11Fact : (Nat × List Nat × Nat × Nat) := (s11Mask, s11StockWords, 8, s11Goal)
def s11Cuts : List (Nat × List Nat × Nat × Nat) := [s6Fact, s0Fact, s4Fact, s5Fact]
def s11Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 11, 15, 18, 0, 0, 0, 0, 0, 0, 0, 2, 7, 3, 4, 16, 2, 2, 2, 2, 2, 2, 2], rfl⟩
def s11Sample : (Nat × Nat) := (0x201202048200f0183c200d03834200c03830040c0382c040b080240809080200e08018200e06018040800018000400, 21)
def s11Witnesses := unpackWitnesses s11StockWords [527367, 795664, 1056272, 9220, 267783]
def s11Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xc4800b14000000095c0000000001f6001d20000070400001480013100000000d607001 0x1664048d019c38dd8db33363004440085f0e16936564b3033638074a0110c0213c384a4d9192c40cd8902908020e62824cd0b324b30e0c92ca98d8a62aa4cd8932a20c50600818042492c11882332a0cc7a202a0807b8c386a4dd892cd18d9462abccd8f32ab40dcd02b1c044500904020001f 10 4 12 5 1 4
def s11Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x49b870e332581c38ac9b564b2ac541c38849b424b2066d032a0b14380ac325883245b1520ca9062880110808180242c40231e100f08020203e0 i
def s11Tags := dagTraceTags s11Mask 21 (dagTagBases s11StockWords 0x1983003387007f000007f00000f 0x1d4384ba15502f144150a0a152f 21) 7 s11Data
def s11States := dagTrace s11Mask s11StockWords 7 s11Data
def s11Move0Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149be309398d5a909398a320820 5 i.val)
def s11Move0Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149be309398d5a909398a320820 5 i.val)
def s11MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := [([([(0x1b4ce7, 0), (0x1108, 1), (0x8000, 3)], [(0x2210, 1), (0x40000, 3)])], s11Move0Map, s11Move0Inverse)]
def s11Moves := dagMoves s11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Autos : DagMovesOK s11Mask s11Goal 21 s11Moves := dagMovesOfCheck (by decide +kernel)
def s11Check := dagCheckNode s11Mask s11Goal s11Chart (dagKnownCloses s11Goal s11Cuts) 27 s11States s11Moves s11Links s11Sample s11Tags
def s11RootAt (token : Nat) : Bool :=
  let s := rootState s11StockWords 7 token
  !dagAllowedRoot s11Witnesses s.2.1 || dagLocal s11Mask s11Goal s11Chart (dagKnownCloses s11Goal s11Cuts) s ||
  dagRef 27 s11States s11Moves s11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11RootBlock0 : treeBlock 0 32 s11RootAt = true := by decide +kernel
theorem s11Roots : dagCheckRoots s11Mask s11Goal s11Chart (dagKnownCloses s11Goal s11Cuts) s11Witnesses (dagRef 27 s11States s11Moves s11Links 0) s11StockWords 7 = true := s11RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block0 : treeBlock 0 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block16 : treeBlock 16 11 s11Check = true := by decide +kernel
theorem s11Verified : treeBlock 0 27 s11Check = true := (@treeBlock_merge 0 16 11 s11Check s11Block0 s11Block16)
theorem s11Blocks : treeBlock 0 27 s11Check = true := s11Verified
theorem s11Known : Known s11Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s5Stock) s4Stock) s0Stock) s6Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 8 := by
  apply lowerDag _ _ _ _ s11Autos _ _ _ s11Known _ s11Roots s11Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s11StockWords; decide +kernel
  · decide +kernel
  · simp only [s11Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s12Mask : Nat := 0x12ddef
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [0, 1, 2, 3, 5]
def s12Fact : (Nat × List Nat × Nat × Nat) := (s12Mask, s12StockWords, 8, s12Goal)
def s12Cuts : List (Nat × List Nat × Nat × Nat) := [s7Fact, s8Fact, s2Fact, s4Fact]
def s12Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 11, 15, 0, 0, 0, 0, 0, 0, 0, 0, 2, 7, 3, 10, 14, 17, 2, 2, 2, 2, 2, 2], rfl⟩
def s12Sample : (Nat × Nat) := (0x883c060f0a030220c070300e0c0702c0e0b0102c2808088201408038200608050180e060a0141405018140405050040601018000400, 24)
def s12Witnesses := unpackWitnesses s12StockWords [527367, 786435, 7683, 1056273, 267783]
def s12Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x1208000000011c6293f67c2f45d93656a2d0400000000cc4002e550c0013100000089000000422804001f1000000f08002ee5840015100048c00000000000888002022980c801 0xc008870082e02058c71681430c385ec6cb8cd96018950110a01090cd1118e2131c52060ab0e1431b1f3282602210021199a2031c44048924b11b102132a4063c0c021361c256363e650480d4e814820082468074cd0de1c1a3361e0222c020b80e1603028660458d0c61c1593626c6c48cd8818a0f03514010300a0631a0d9401606828040180e0301c112641e4b0331b0562a08654080a98e1c2b9364ec6c78cd8e01b990351c0222402408040001f 11 4 12 6 1 4
def s12Data : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0xc38070e2c636b0cdac028b40c6c936070e28030a58da8636070e1f6367e4b2062080092232a80c7a03287ccd81334740dc1c3868cd9a035070e0f01c5c0c169363ccc146363ccd8f63444c50f0353c0441940298d0c03428040a009064c8292c098d8262a08ca8201c0c0a820080407c0 i
def s12Tags := dagTraceTags s12Mask 24 (dagTagBases s12StockWords 0xf0fc7c003f8000007f0c0000ff 0xba72c8d024260f8911051b48408437 24) 7 s12Data
def s12States := dagTrace s12Mask s12StockWords 7 s12Data
def s12MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s12Moves := dagMoves s12MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Autos : DagMovesOK s12Mask s12Goal 21 s12Moves := dagMovesOfCheck (by decide +kernel)
def s12Check := dagCheckNode s12Mask s12Goal s12Chart (dagKnownCloses s12Goal s12Cuts) 50 s12States s12Moves s12Links s12Sample s12Tags
def s12RootAt (token : Nat) : Bool :=
  let s := rootState s12StockWords 7 token
  !dagAllowedRoot s12Witnesses s.2.1 || dagLocal s12Mask s12Goal s12Chart (dagKnownCloses s12Goal s12Cuts) s ||
  dagRef 50 s12States s12Moves s12Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12RootBlock0 : treeBlock 0 32 s12RootAt = true := by decide +kernel
theorem s12Roots : dagCheckRoots s12Mask s12Goal s12Chart (dagKnownCloses s12Goal s12Cuts) s12Witnesses (dagRef 50 s12States s12Moves s12Links 0) s12StockWords 7 = true := s12RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block0 : treeBlock 0 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block16 : treeBlock 16 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block32 : treeBlock 32 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block48 : treeBlock 48 2 s12Check = true := by decide +kernel
theorem s12Verified : treeBlock 0 50 s12Check = true := (@treeBlock_merge 0 32 18 s12Check (@treeBlock_merge 0 16 16 s12Check s12Block0 s12Block16) (@treeBlock_merge 32 16 2 s12Check s12Block32 s12Block48))
theorem s12Blocks : treeBlock 0 50 s12Check = true := s12Verified
theorem s12Known : Known s12Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s4Stock) s2Stock) s8Stock) s7Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12StockWords s12Goal 8 := by
  apply lowerDag _ _ _ _ s12Autos _ _ _ s12Known _ s12Roots s12Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s12StockWords; decide +kernel
  · decide +kernel
  · simp only [s12Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s13Mask : Nat := 0x1c6ef7
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [0, 1, 2, 4, 5]
def s13Fact : (Nat × List Nat × Nat × Nat) := (s13Mask, s13StockWords, 8, s13Goal)
def s13Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148c26f9398d5a909398a320820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13StockWords s13Goal 8 := by
  apply lowerRelabelMasked s13Rows s12Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s14Mask : Nat := 0x1ff83d
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14StockWords : List Nat := projectDAGStock s14Mask sBase [0, 2, 3, 4, 5]
def s14Fact : (Nat × List Nat × Nat × Nat) := (s14Mask, s14StockWords, 9, s14Goal)
def s14Witnesses := unpackWitnesses s14StockWords [262146, 533520, 794128, 9220, 1057811]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14StockWords s14Goal 9 := by
  apply essentialLift (witnesses := s14Witnesses) (cut := s10Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s10StockWords) (by decide +kernel)
  · exact s10Stock
  · decide +kernel
def s15Mask : Nat := 0x1fffff
abbrev s15Goal : Nat := sGoal &&& s15Mask
abbrev s15StockWords : List Nat := projectDAGStock s15Mask sBase [0, 1, 2, 3, 4, 5]
def s15Cuts : List (Nat × List Nat × Nat × Nat) := [s14Fact, s10Fact, s11Fact, s12Fact, s13Fact, s6Fact, s7Fact, s8Fact, s9Fact, s0Fact, s1Fact, s2Fact, s3Fact, s4Fact, s5Fact]
def s15Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 11, 15, 18, 0, 0, 0, 0, 0, 0, 0, 2, 7, 3, 4, 16, 10, 14, 17, 19, 2, 2, 2], rfl⟩
def s15Sample : (Nat × Nat) := (0x9848201202048280f0883c200f0183c260d080341c0d03834040d08830200c070300e0c01830040c0702c0e0b0102c2609080241409038240809088202008050200e080182014060381806060a0142605088142005070141405020140605010142001050040e01020040601010042800080000800018000400, 54)
def s15Witnesses := unpackWitnesses s15StockWords [527367, 795664, 1056272, 9220, 1319955, 267783]
def s15Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x3742c000000000dcf8b724ddc61b70e5dbc3f6ea3db98b6dc5dafbf6b83dad0b6aa5daa076a61da90768ccd9bbf6683d990b6586d94100000000000000d91180000000000000d8ca40000000036247d83af5e17000035de1d760f5c0c000035be1d6e0f5a4ad688759c3d660b5961d648b58e2d63075844d5ab75589d539754a2d4ea35362d4c8b51cbd460b5142000000000000035067d3c2f4ec2d3a874e05d30400000d2f840000d2f074ba1000034b43d26380000d248c0000d230f48a1d201747c20000347a1d19ab4622d17880000d1707448ad09c74241d080b41e1d07040000d060b402bcfd1f3f21cfb8b3e83cf9080000cf80b3dc2cf6873c2ccef8b3b07000033ae1000033ac1000033aa1000000000ce71f39820000338e5cd9d00000cd9073602000000000cd7873564ccc4f32e10000332a2cca073169cc21f3061cc00f2fc2000032f82cbd0b2f21cb72f2d82cb3180000000032c82000000000000032be5cae880000cac1400000000000000000000000000329abc9d4f2721c9c0726e1c9a0c0000000000000000032569c902c0000c8f8723c1000000000c8e872343c844b20c2c820b2061c81072021c7b2f1e82c788f1e01000000000000031d46000031d21c72171c61000031c41c700b1ae9c69171a02c668f1943000000000c631317a9c5d8b16e4c5a8b16050000000000000315e1c568b14e6c52880000000000000c4f1c00000000313a1c4e071342c482b11c2000000000000031125000000000c44071008c3a330c90c2f180000c2e840000c2e070b61000030b03c26af0943c240b07cac1e0b0723c1b880000c1b070663c14ab034fc099f0222c07880000c06880000000030162bffb2ffa2bfd88000000002fec500000000000002fe44000000000bf80afd08bf30afbc8be83af8ab00002f862be106f80200002f784bd8ac0000bd78af5a200002f56200002f4e4bcf26f3a1bcd8af322bcc06f2e100002f226bc236f042bc086efe2bbf06ee6bbb716eda100002ed62bb392ecc1bb112eaeb00002eaa2baa06ea61ba69ae905b9acee54bb938ee48300002e42300000000000002e3c3b864ae12300002e0e2b809ae001b7f0adf82b7d86df41b79200000b780adde1b7706dce7b73040000b7286dc24b6a36da04b61b40000b6106d82100002d80100002d7a3b58b00000b5804000000002d52700002d50100002d484b51840000b500ed28c000000000b49840000b4906d22100002d20100002d1a3b3fbacf4500002cf21000000000b39980000b39040000b38080000b32aecc81b31080000b2f12c9b1b2416c8a3b2206c861b1e980000b1b1ec50eb0fa6c3a2b0d8ac322b0c06c2e1b05b2c12200002c06600002bfa600002bf8100000000000002be8800000000000002bdc6000000000af60abbce00002bb0600002bae1aeb040000aea08000000002b9a7ae2a2b881ae1840000000000000ade980000ada26b66100002b62200000000000002b528000000000ad4040000ad386b36cacc880000acc06b2a3ac2440000ac186b022ac006afc2abe86af8100002af2300002af0100002aee1aba8aacb0aa8d2a8cbaa286a881aa1840000a9f92a66ca99040000a961aa561a9506a521a9406a465a8bb2a2a2a8a06a261a83b2a045a8086a001a7e129f61a7b169d2da711e9b67000000000a6d069b02a68200000000029984000029961a650400000000298c4a5e280000000000000a5d8696490000296020000000000000295c2a52a40000000000000a52040000000000000a4cae92e2a4a880000000029262000000000a488800000000291c3a41ac0000000000000a3f928f83a34ce8c66000000000a2f140000a2c180000000000000000000000a28200000000000000a242288e1a1b4686a1a198a8641a18840000a18040000000028508a1386838ba04527fe99fe0e7f23000027ec3000000000000027e639f3367c63000027c229ee167b619ed067b219ea167a619e9067a219e80679089e38400009e30678449db3276829d5a400000000000009d48a74850000274619cf1400000000273630000000000000273039c63271610000271039bfa66fc19be866f819bc126e089b3a66ca29b18a6c229b0066be19aaaa6a620000269a60000268e600000000000002682600000000000000000099ca000000000266e2994b800009921664610000263c598c9663010000000000000262659871661a1000026162000000000000026068000000000981040000980865eac97a040000979865e22970c25b85000000000000025ae5000025a830000000009690800000000259e39613657c495e84000095c900000958a256019578655c19539c000095304000095096540194f84000094f04000000000000000000000094b9e51c9946864fee000024fc193e080000000024f4200000000093c864ee2000024dc992e4a4b2300002498d9241248c29218e48220000247e20000247c1916c645819148e440990f86438390d0a41eb9060e41049021240618fe9a3f248fb8800000000000008fb040000000023d4c000023d028eb4a3aa1000023a818e98400008e80c00008e78400008e70639448ddbe36680000000008d42c00008d38400000000234c10000000008cf2233a18cc9000000000000000000232288c80631e18c70631a18c58a31410000000008beb62cf68b28a2c438b0080000000000000000000000000022b08000022aa38aa04000000000000000000000000002294a0000229218a406288400002286189aba23d788e8621b0886061f9087d0a1e86878121cca872861be6000021b648682e19a3861aa184185d2216e385a8a166200002152a8540614e184ea800000000212e684b0400000000212a100000000084a04000000002118883d48000083c860f0183b84000083b060d6b000020c49000020c2182f0c000000000000082c1a0ae182a8a0a62829060a218280609c28232208828208e08010000207e100002064d80ed60381000020361809a000008080c00000000201c200002018200002014280486010100002002700001fe6e7f04dfa8c7e4adf8c37e18df8227e005f7a37dd89f5cd7d58df5227d291f4817d18400007cf15f26b7c23df0237be91ef627bb15ed0e7b28dec817b08deb667ad05eb027ab09ea827a985e8517a009e7a379e05e76100001e74100001e5cc00001e5a17950de5027928c000079189e42278f0de3a100001e38178d09e32178b89e2c17898de03277f89dfa277d89df03774bddce277305dc6300001dc2276e91db6276b91daa276a05da4276809d9c27658dd77075c0dd6a37590dd5c47558dd54175311d48200001d233743a9d02600000000000000000073c24000073b85ce8373430000073385cca200000000000001cc8172cac000072c05caa372a05ca6172889ca0100001c9e17203c000000001c7e1718b9c5e27160c000071585c54100001c50270e31c34270c85c2a400001c28100001c26100001c22270805c04e6f469bca36f10dbbc46ee09bb046eb85ba646e80db9e16e59000000000000006e50400006e48400006e40400000000000006e385b8c16e28400006e205b6ed6da0db6616d905b6026d785b5a26d60400006d509b5216cd3c000000001b3026c349b0a16c189b0036bf0800006be09af6100001af416bc8400006bc05aee16b5b1abcd6ae0800006ac8daae26aa89aa246a789a9a26a589a9226a215a8616a089a7e200000000069f05a78269a9da6626980c000000001a5e16960da52369389a4c100001a4a169189a40368e8da32400000000068c05a2e168a0da2616880da1e168705a1a168605a16168488000068405a0e168305a082678cd9b7666c0c000066b859a456680999656650598e36628998626610597e365f05976365d0596e365b0400000000196826598596416588594ac00001948165185944165085940164f08000064e09936164d05932164c04000000000000064b840000000000000000000000646a9904b64085900100000000063f098f6363d058f02636318d23000018ce2631918c0362f098b6362b918ac162a858a62629058a2162805886d00001884162085880161f080000000018782616bc00006150c0000610a583e260f05836300000000060c0d82276070d81a16041580c20000180825ff957fc15fe857f81000017e695f9057e215f6157d61000017d41000017c675f1057b670000000005ec897a660000000000000179c50000000005e39d78a20000000005e01577e10000177830000000000000000000000176a75d43400005d30974a10000174625d10574215d00400005cf8573a20000173815cd8400000000000000000172c50000172a10000000005ca0400005c98571495c12170215c00400000000000005be116f045bb856ec15ba856e435b8856e015b7856dc15b58d6d415b4856d015b3096ca15b2056c42000000000000016c025af8400000000000000000000005af0400000000000005ae856a4b5a331672d59b0d66825981165e10000165a259415642758f0d636358c0d62e158b0562a15862561425831160a1582056061581040000000000000000015f4800000000057c855dcb576080000575840000575055cc4572855c81571095c21570055ba3568b156db553bc00005519153c554e85532454c0552a30000000005498952415488551c353cd4000053b894e64000014e22534a14d01533094c63530894be2000014b83000014b425273000005268549620000000005248800005230c00000000148065155945215138944835118400005110542cc0000142a1000014281509854241000000000506180000505840000000014141500a53e6e000013e414f88400000000000004f8053d65000013d414f3113ca10000000004f2053c234ef893bc1000013ba14ed893b034eb093aa14e90c00004e8853a014e78400004e70539824e41136944d98400004d90536024d78535a24cfb933454cb8c00000000132c14c91000004c6192f71000012e87000012e610000000004b61d2d420000000004b4852c09000000000000012b084aa8c00004a90c00000000000000000129864a1a400004a089253849025236548c89230148b0921a948605202b000012001000011fe100000000000000000000000000047c991dea000011dc1476840000476040000000000000000000000000000000471291a8e000011a610000000004642d18c24618d18414608400004600516e945b0516a100001168145908000045884000045805144e0000000004500800000000113c20000113a100001122c4469111244438910c144018000043d190f2143c04000000000000043a1000004369d0d8100000000000000000043410000043020000000000000042f84000042f050aa94243508e1416e8000041604000041584000041505050240eac000040d8800000000102870000102610000000004079000000000000000000101c10000100e73fd34000000000ff0200000fee10000000003fb0400003fa84000000000fe8100000fe610000000003f2b8fc053ee8cfb813ed84fb413ec08fa463e884000000000f9853e22000000000000003e108f7670000000003dd0400003db1000003da84f68100000f6610000000003d888f4cb3d284f4810000000000000000003d184f38700000f36100000f34100000f32100000f3013c7a4000000000f1c100000f1a13c604000000000f14200000f0480000000003c08400003c00400000000000003bf84eeaa3b244ec423b084ebe23af04eb823ad8400000000000003ad0400003a730000000000e9820000000003a508000000000e9020000000003a308e6b1399880000395a0e48739108000000000e2eb00000e2c138894e20138784e1c100000e1820000000003829c000038204df6900000df2200000000000000000000000de09000000000000000000377840000371b0000000000000000000000036ca8000000000000036c04000000000000000000000000000dae1365b0d6b600000d68100000d66100000d6413578c000000000d5c1350b4000034ba8d2c13498c000000000d18734508d10200000d0a334204d06134104000000000000034084cf4700000cd8e00000000000000cd6100000000033504cc6700000cc4100000cc2100000000033004caca320d4c80100000c7a331e04c72331b88c6a200000000031a04000031908c5e33160c000031584c52231388c48331010c3e130f04c38200000c36100000c30330b84c2a230988c24100000c22100000000000000000030804c1e1302a8be7200000be412f884bde22f704bda12f50c00002f48400002f404bce12f30400002f208bc612f104bc2100000bc012ef0800000000000000000000000000000002eaa400002ea04000000000ba422e4a4b9010000000002e384b8a22e10cb6122cbe4b2a22c4b0b10100000afe92b8b8ad092ad38aac400000aaa100000aa812a1c400002a088000000000000029f0ca66b29904a60229784000029514000029484a36e28c88a2c328a84000028988a20328708000028684a14328408000000000a0e100000a0c1281109e6f279049d67000000000274880000273889cc1272849c62269c09a412680899e12660c99422648498c325a4896610000096032578495832550894e32520c94612508893a424d0c932124b0c0000240588fe1000008fa2000008f4323c088ec22398c0000000000000000000000239040000000000000238088c1022e8c000022e0488f50000000002220c000022108882121f8887a200000000000000874321c8486e221b04000021a0886612180c85e12160c000020bd400000000082640000082220000081a42058800002040c0000000000000000000000000007f8c1fd8400001fc887d6e1f5047d021f3847ca2000007c811eb387aa1000007a810000079880000079230000078c30000000001e01800000000000000000000000000076e90000000000000000001db0400000000076a11d52c00000000000000000075210000000000000074281c8c072011c70800000000071631c31470a11c18870411bf8c6fc1000006f44000006f211bb0c6e82000006e611b80c6de11b60c6d42000000000000006d21000000000000000000000000000000006b8d0000000001ad0800001ac840000000006ae21a34400000000068a10000068811a18400001a104682100000680119f0867630000067410000000000000000000000067210000066090000065e11970463540000062860000061a70000061241840460c200000600617f84000017f045f82000005f61179a05e41000000000000000000175200000000005d21000000000000005ca416d2c5b2116c045ac216a84000016a040000169840000169045a020000000000000059c20000000001668400001660400001629c572c000000000000005685000000000000005661000005641000000000158840000000005509149d44e9f135284c2912ca049ea00000000000000000012688000011fb8000000000000011d9047031199400001188845c311684454310cc442e210b0442a110a0441e51060c40e5103044063100883fe2000003fa2000003f620f8a83e01000000000000003d840f5080000000003d020f30800000f18c3aae0ea043a610e9043a020000000000000000000e49c38090df8437c10de8437620000000000000000000000036870000036610d52433ad0cd8833220000032e20ca8832430c42800000c28c00000c09000000be9000000000000000bd0c0000000002ec40b5ac2d410b2942c810b18400000b0882ba40ad0c2b210ac042ae10a89828300000027a400000270500000266509904262109804256500000000009298000000000000000000242400000000000000000000000234700000000008c8400000891c00000888421e20000000000000000000849800000000021010000020e10000020c107ea41db0076040000073180000070181be106f041ba106c901ac3000001aa106a041a610661c000006508000006408000000000000006308000000000188200000000000000000000000000005f9415d10000000000000000000000000000539c12d10000012250000011660000010c5042841081041840fa600000000003c14000000000000003b840000038980000000000000000000d85000000000000000cc6000000000000000ca102f980bc102e080000000000000000000aa700000000002a0400000298400000290400000288409090000000000000000000000000000209c000000000000000000080100000000001f8407070144002d2000d40001 0x32a8f444b4250d2a892cc87990921e62abfb8d08fee32ab47810cd1e02b24b00444a800908380214c004c52f80714b6f4dd15bd332a6f444afa50b21c64245b18a2fec3423e00ca0e9e04d52f00c4cdc02924a00441f6008c8699614b064c45a98a2fea35852a0d30f7e3284af250316864045998a2f7c3403de8ca34b725052dbd112ba934d2b99394ae642c5818d1160628d298d394a6342bdd0cd0f74328b3680d4cda02924980441f4008d13b1014a434c3cd8c72fe834c3cd0c731649404ae18a14a0334bdd8ca0f3231c52cc94321a94d52c25054ae935d12a4d32a492c4ad98a949e340bf98ca8f1e31c5268104e9a03532f007492201107b8023448c405288d3111231cc860d3111031cbde25012b46285280cd31623284438c73444934d10a4d12b231c5293d114a2c38c861906fe863552818a743e628ca898812b031e24800d4e9802932d80441ec00852ac942fea94d52a25054a6935d0f24d32a092c4ab98a949e340c858ca90fa31c24781354980413a580d4cb401d07a802343a9342480d00f1831cd0e24d10f431cd0db10149a64c43c98a091e3585260d30f16328c851903212634bf90d02fe2334524b0e14906365238cd8cb00292458044496008ca7b0e321463652298d54886295219882fe033632b80a4914011125002329cc38c8418dafe43365208cd54803143a50104492008ca6bd1320e942bf79908e9234d32b0cd491231d1240c51494042523010148402851f80714bb25052e313d2c0c4d52d3107434c40ca630e12ac93652b19391b664cc8318d90f06285270d38f9434cbf70cd8f14328525813d47c0493a40106d1c03732a80a491001112380241e800850524d1412c4051e010147601c519b135454c415043103296c384fd193320a6364ea0d32fda3364d2813547402524280441dc008502b101408f4c51c013146e01c5143105406c40ca530e3204636bf50cdad1a03751b009c90401112280241da00850cb101416c40c7f1932fce34c50c18a146234050b8c7142c6285188d0142a9342408041428934509b10090031c51780a145c01c51a4941466f4450924d146464ec7e19313ee6425180d3afcc34c4e90d0945a049b4500a48fe0110758021452f44d05b1093ec642c5598d13a2342bda8cd2cd603523f00441d4008505b1013e6640c5798d139c340bdc8cd3158640bdb0d01452f44513190b15a6345118d0af6e334b3600d48fa0110748021444340bcb8ca1440334bcc0ca144ef44459250544c92ccf298a943e3344e68caaf2a31c50e80d6cbe01d23d80441ce0085108d0310a3285100cd310c32851130e144292c510188336031e23d00a6cb80110730021448f443de250544692cce118a943e3344f90cab10631c23c8105438035b2e80741ca00823d0cd2f1a31cc3d8c7143a640c3e18a08f234c50e0d02f1c328515bd11454c3951430e142493651299093e2636c4e98a143c3424e60cdaf5032850d810d320033b3380a48f001112100241c800850b8cd142e33423b80408ec31c50a80a142801c50cbd13416c38505a4b143064245299033ca6364f298a942c3423d88d033843364e10ca942603d23a80441bc00850898808e801106e802141e62023980741b80082398ca14206285070ca141a02923900441b60084539900f64340505007340ef44505b10b3e06424f198d33963424e00cd134603550480948e001106d00233c8640ce08d008de01106c802140a01c503b0e540cc38cf798db394336cd200df31e033502009c8da01112000241b0008d0430e7406c3850924dd41893350424b540692ccf118d93c462acdc0cd937032acd000df3120334d000ad312027236004447e00906b80213d46284f4a4d140231c4fe8c713ea6344f3a4d13fa3344fa24d53cc934ca4a4b13fe6354ff18a936e342bf28ca93f831e4ce81048d601106b00231fc9414f9a4d53c6934ca424b2fc832a23500441a80084f718a13da6284fc81213ca628bf10d3136a334c53a502f5c3284fa98a2f60328453a4d2f5e328c420ca13ecf444fa30e13e692c4f698d914a6344f298a93e43424da0caaf5831cb3480748d2011069802314ec40cdd0d013d0c384f224b115c6314d98ca933802923400441a40084f700f13d831c4f50c713d0c38cdf8cd936432a4f38c7933602923380441a20083cb0d0136031c4f230e114e936cdf0cd88cc01106780213e0c394f7b0e13da937452a4d93d69334f4a4b53cc92c4f298dd3c6620cdc8cd935e31ecd100df31c0334f080ad3be0274cf807d33201d232804447c00906700213c26284cc0ca13ba01c4ee98a13be9344cb8d013bc0284ee0071400f454fdbd113f4c384fc190f1f86414fb98dd3e26294f118a328e6204d70cdafc231e4f0010d3b603f4cf00dd32c035b44807c8aa01111e802419a0084e324d13a0634c7d8c713889344e7a4d5386934ca324b13b06354eb98a936c342c7d0ca93ac01d0658022fce9414e724d5380934ca2a4b31f232a22901041940084e498a1384628c7c0d3136a334bd925031443284e818a31483283d924d3146328bcb0ca13a2f444e7b0e139c92c4e498d8f626344e118a939a3424da0cab14231cb340074192008bd9310137c3404e2b0e138292c3dc18c536632a22880d41900084de0d0139031c4e2b0e13763364d88ca938801d06300211083404d80c71382c383d924d937433622800a418a0084dfb0e137c92c4de98caf2c62a4de18953766204420cd5374314ccd00a489c01d0620021396c394e530e13929373d8a4d938e9334e324b538692c4e118dd3806204dc8cd935e31ecd080df31a0334d680ac89a0294d5809d32a01f11d00241860084d918a13626284d80c711083343cb0ca136031c4d9b0e11089364d924b0f2c6364d898813603362260075328011061002136ef444db30e31f0341bf10cd536a3294da0c7535e31cca20c508960354c980a41820084d698a135201c4d498a13569344d500a135001c4ecbd153aaf444ea30e13a6643bf319053a46374e618a5370628ca1988135c336c7b8c79358043225010534e03f4c900ded1001f11c80241800084d1b1008a434c4ce18d08a23402280cd089c3284cd0c71348f444d1a4b13446424cf98a93326284d08d0889a3344ca8ca931002522200444700082260ca132831c4cf98a08963404c98cd13369344ce30e133692c4cd0cd9330026221804446e0084cc18a133af444cc98a132e03e220004446c0084ca0c7132831c4ca98a13263344d2bd113409344cf190932c6402250d313243424c380f487e01111a802313c934bd498d130c0344bf00a12e601c4be80a12e401c4be01013180344b880712e00404c580d12f601c4be19013186344b80d013163344c7bd1131c9424c6990931033521f0c744683144c501092f40284b7807087a31c4bb00a1310c4021e0c713000344ba80a3140628bd58ca130c940c7b18d31ea628bf00cd2fbe32821d804130293c21d004130892c4c198a930432a4c001048720111198023140628bd50ca12fac384be18d92f06204bd8cd92ec02921c00444640084bc18a086e0104bb24d086c0104bf24d52f4934ca124b31ec62a4bc98a52ee620bef0ca92ea04121a8044462008c4f98a2f563284b930e12e26364b80cd92da31411800212da6284b9a4d52de934ca0a4b31e862abf00ca92dc3294b60c5045e0084c83105312c40ca030e31e6936bee98d930e34d21a0c7445c3144c280d92fe0344ba00a12d601c51cbd1546af44516250d43493550124d327e92c4ed190b1e462a4d30d0afb832a4c8810d2d403fb4380ac866011116802417e0084679930f9234cb2a0104ca8029219004417a0084b28d012ca340218804086031c4b180a12c401c4b3c9412cc64e46519312c834e3e38d312c20493a38106ca603532980a485e01105d80212bcc4c44c1900f4a34044a98d0f48334caf3d112bcc38cae19092b863644998a32b43424ad0cd8f4632821700441740084ac8ca0f2631c4ae18d12b03403c90ca12b23284408c712b23284ad18d12b03404400ca12bf2504aea5012b664e44918d12ae34e3d10cd0e8c041b2900a485a01105c80212d12504b03d3b2acc4e4ab253923e64e45f99010a834e3e30d00e8a04f3718136ca003532800a4858011115802417000849f30e31e2636bed8cdad0c037215804444c00905a0023138634bd38cd12a2340bca0c712a2340c410c7129e0284a700712a72504a9193b1be64cc4d98a12a034ebe78d32f4c3284a68124e86035b3200a4854011059002129064c4a28d308520110588021292f444a430e128833621380441600084a33d1128ac384a20cd815e0084a100a128201c4a5bd15294f444a399092863424a000fc84c011112002415c008212804415800849f30e12306364270cd8e8403736f80d484801111180241560084aa30e129893749fa4d927a92c48b98db1e062a4268cdafb432a3a080dcdbc035b3f00ac8460111110024154008c8f30e124663748f1881098340bc48cd8f1231eb2780dcc9e01f2108044440009054002109434049d0ca10923344240cd0c8a01c4239900c8832849b80d126c01c49cc94124294d49c250723a92c49018a908c334bc40ca926a049321807483e011053002108a3344998c710883404980c710886344980cd32386204970ca522c035052802323692c49898d5086334bc38ca925e31e4968c7122a04120f00441480084210ca1082328495812108032849400f107e32841f0ca107a6344940d3122634048a010124e0284930071264f454963d11254643c8d1881078328bc28c7925204349280fd224035b26807c83801110f00241460084178d30f023404168cd10583344910121054334491c941242c4e465313324094e49019390503403c00cd2c840293210074836011051002123292c4138cd2f0832a20d00441420084128ca104832848e0c71236f444118c70832011050002103e33448cb0e103a32820c004413e00848f30e123a63748d18db1be63548c1881038328bc18c7ac9401f20b804443a00904f002103633448b0c7103432840c8ca122af4448a30f903032848980f881201110e0023224940489190102e334204004443600849dbd13268943c92250b1b6941c8ba4b126864349219091b664148f98ad22e62040b0cd2ef832a3be0c79222043b2080acc8201f203804443400904e80211e2f4446d250d19e94245f24b2ef6342b20010d0ee02b31b007480c01110a8024132008c4c310116894cbb68d011646344860d02ed832848619031006284588cd121403448480a121001c487494121a94e46c253519494c476a5051aa935c4924d117a92c458190121634ebb70d32ec63344838124e7e041b1d00d4c6a01d202804412e00847f313115e94047c8d3115cc404821901178c38456a50120663131a00a480801104b002115463445498d120204845424d312e334c53a4d114c62847fbd111fcc3845298a11f033647e80f8c6601d201004412a00845218d11f631c45198d310831c47d3d111f2c3847c18d91766204508ca0c6201104a002114063444f98d113c94047b00d11ea02847a007120af454813d1120094347e250917492c44e98d11ee34247980fd0ea02b3180074802011109802412600845ca4b0c5e01d2000044122008478bd111d894346fa50917092c44d990902034239f010cdb404143980acc5801d1ff804442400904800211de334bb58cd0c5601c3150ca11d604047500711dd25046c31351dac4147630e11a8936bbd0cd91d204939e81050dc02931480747fa01104700211ce32847030e11ca936bbc8cd91c832a31400747f801104680211c40484703d10c4e01d1fd80441180083130070c4a32846f00d11ba01c4733d151c6f44470a50d19494146fa4b2ef032a46e00fec7e02b31200747e6011108002411600846c81211ae34044d1900c4601c3110ca11a604c46900711b525046c3d391acf4446ab1391a894e44c993901c34e36c81351a203db1c80d50da02931080747e2011045002118ef44b1000d4c4001d1f800441100084670121198f4446580fac3e02930f80747dc0110438021192340c4ba4d112e634463bd1118cc42c4b250912c6424058d0918a33636b8106c3c02930f00747da0110430020dac04cb0e00a0c3801cb0d8cd0c36328461013118201c467bd1119ac434653109190c3946230e3124942449190901434239e010cdaa04146180dd180033b0d00a4c3401d1f2804441e0090428021172c38bbb8cd8c3201d1f2004410600844818d2ede34cbb50ca111e9344468c71178f4444618a117634230c00747c60110410021172c3844598d900e33636980d4c2e01d1f1004410200845f30e117a93745d24d917092c44518d900c336bbb0ca8e7603736900d6c7c02b30b00747c00111070024100008459b105156c4044e30e11306364489882eea33639c81047be01103f0022ee634c4440d0312a934bb40cd112a634bb48cd2ece31cc408c71168f44459b0e116464244d18a512662844818811623424438cdaec8328b1d80a47bc01103e802314e9404518d01158c38447a4b115c6254430cd87ba01103e0021158c3845398d911c6204510cd87b801103d802115403c45430e314e92c453988310832a4420c7914c0321ed00440f400845230e114692c451188310832a4468c500f200845000a113e01c457b0e515ac38455a4b115263745298d91186204508cd910632a44f00cd0f802b435807c7b201110680240f000844e3d111166204410d08e6e0351ec00440ee00844d250112a94044ba4d1128634c4ab0e112a92c44a18831023364408ca87ae01103b0021130f4444b24b11266344400d08e6c035b0e80747a801103a802111c934bb30c7111ec38447188111a33643f8c787a601103a0021122c3844818a511862844598810fc336bba0c78e6a0291e900440e6008442a4d2eca6344408c7110cc38bb2a4d910a92c4420cd90fe3141e880a50f601d039002110232843f8c71112f44bb9990511063544398a5106628441188110031e43f0c507a004143d00d4e6802903880207a233443d8ca10f662843e24d07a034c43d0d0116cf4445aa50d16093544ea4d113692c44c98ad12462a44518810fa342bb90ca90f204339980d6c7a02b435007c79e01110600240e000843625010ecc484359900d9804043a30f0d9604c3650130d9203443899310e034c3640100d8e04c43624f10d6c4039901010ef25043abd390e6f4443930f50dec3843725390da942435193900a34ebb10d08e6204e3670134d8a04cb1c010874a011105802121ef44483310d1e4c4247830e11d094346da5091a093745fa4d916e92c43c1909008342bb08cd8e600433620106c6e03743480acc0401d1d2004441400903780230a6c3842b98dd0a66204258d0302a33640a8c78e46041b0080dcc0201f10280240d400841d8d0107433441c8cd107064038f8d010c803443180710cd25042b25350ca941c2924b10aa62a41b8cd302832a431012500204138f00d4bf201d034002106c334c28a4b10be63541a8cd302632a38e80d40ce00841a0ca10663284190ca0e3832841898d0e3233438d80d10b602842d00710c0f4542f3d110ba643c281881060328c090c790b804342c80fce30029aff807c406009033002105c34c4068d010563344148cd10af25042b3138f8ec4cc2aa5390aa64e4140d010143341ca8134e2c041afc00a4bf001d032802109e92c4130cd302232a38a80d40c60084110ca1042328428bd1104031c38980740c400840f0cd109ec3840e8ca072603538900a40c2008429b0e10a463742818daf9e6354271881038328c080c790000371c900d4e22029afe807c404009030002304e92c4178cad04e314afb80acbee01310000240bc008c1324b105c32b4130c52bec02b2fb004c3fc00902e0020bd80102f58c710900284253d1105864142498d704a6204150c7908e03d2f500440b4008c12188108832940d80d40b200842100f107e03041f8d0103233440d00d107c01c422b0e5086c384208cdf04631442000dd07a03340c00a6be80130fe00240b000841c80a1076f444159905074629c11188105231e41c00f4ffa0292f480440ae008c1098800ac00838e00d106401c41b30e506ac3841a0cdf04031441980dd062033af9004c3f600902a802105a03c417bd1105cc384162509056936c15190b0526364150d09052336af40074bd001102a002103e620029802103c6200290021048c380288021042c38028002103e92c40f188009e008413a4b104c6204128cad04632a4110c7d04031e40e8c50ff801faf8004c3f40090270021036c3840d24c90320320fc802303063440c0cd03f000842630e109692cc2318df078636c1b98af06062ac0e188108c33741e0cd906e32b4180ca905031f40e0c5102e0373fd80aebce01f2f3804c3ee0090268021022c3840698d90126203880104bca0110258021026f444041880e1c0292f18044094008408bd1100e6201c80104e1a0352f10044092008406bd1101893d405a4b071a04138600d6bc201d2f08044090008404b0e1010636bb798d500e6201c600d4e160292f0004408e008384810102af4440a250d024942bb7250502092c407990d01c62b40518a900c6203fd010c71604138400d6bcc02b402807cbb80110fb002408c0083ff8d010069403ff0d00ffa3343fe0ca0ffe6403ff30e2ffa629bfe1880ffa3293fe0c52bb601e2ed80483ea0082ed0041005250c00a50700092c40099050006203fd8cd2ff432a3fd0c7abb202a2ec80783e8008433bd130c2943c2c250af94941c26a4b10c264342c1908f9464142a18ad09a62040b0cd300832a4020c78ff20431c50104e0e035aec00acbb001f0f9802408a0083edbd10f929423e2a4b0ef6342aeb810cec002b1bb80a43dc0090208022f4ac403df2530eea3403de18d0fe83403b98ca0fe8640bc918a0f763343f900d0fe20283f80070fed2503faa538f8e94cbd124d0f746403f98d38ef034c3b90cd0fde0493828106ba40351bb00a407e0083f3b130f729403f20d30f70c403f61900f88c383dba500fd66311ba80d407c0083da18d0f66934bd924d0fd0f443f3b0e0f626283f10cd807a0083d818d0f5e6343d698a2f2c31c3f2bd10fc8c383f198f8fc46363e19880f583281b900740780083d598d0f546343d4a500fc00343ef80a0fbc01c3f6bd14fd4f443f4a50cfcc9423e124b0f506343f08d08fba03f3af00ac6e20290f600240760081b800a40720083edbd10f9e9423d31908f06342382010cd3c0411b600a43d600901c0020fb00403eb8070fb32503eb0124e040413ad00a40620083b88ca0fa0c383e9a4d8ee0336380810405e0083e83d10dfe0350170020dfc3403e680d0f9801c3ea3d14fa4f443e8a50cf8e9413e7a4b0edc32a3e7010cf9603f37e80d6bac02b0f2802405a0080158020f90f4437e00d40540083e4bd10f8ec42bd12508f446423c00d08df604334c81043c8009014802004c0083d024d0f3c31c3e23d10f3a6283e18d0804a0083e2b0e0f849363ce18d8efa33637d00dcd2e0350f100240480083deb104f6ac403d3b0e0f4a6363d09880eda33637c81046b001d0118020ed834c3cd0d02f489343b48cd0f486343b40cd0eca31cbc98c70f7cf443deb0e0f786423d198a0f763423cc8cd8ec8328ae980a46ae01d0110022f649403d78d00f6cc383d024b0f706253cc0cd86ac0290108020f6cc383d918d8f3e6203d70cd86aa01d0100020f66c38bd924b0f64620bcb0ca8f2c31e00f8020f60c383d7a4b0f5c6203d68ccaf2c32a3cf0c506a401100f0020f560283d50070f72c393dbb0e0f6a92c3da18dcf626363ce9880f583363ca8ca8f520333c700aceb001f1a880743c200900e8020f4ef443ca0d08dee0351a780740380083d22502f48c383d224b2f263363c98ca80320083d2bd10f466343c90d08dec03500c0020f3e9343d030e0f3e6203cf0cd8f2231e00b8020f42c383ce98a0f2033637a80a402c0083cba4d0ece6343c98c70f30c383b3a4d8f2e92c3cb0cd8f223143c6807469401100a8020f263283c88c70f36f443b61904f346353cc98a4f2a6283ca1880f2431e3c80c50f1803537a00a469201100a0020f1a3283c698a0f1c9343c60d00f80f443dfa50cf749353d424d0f4c92c3d118a8f386203c78d08ec632a3c5810cde6035aea80aceae01f1a400743c00090098020f08c383c098d8efe6201a380740240083c3bd10f0c63e3bf188068a01d0088020f08f441a180740200083c0bd1001c0083bfb0e0efc6360068020f12f443c4250cf0a9423bc2504f0692c3c1190cf0062a3be9882ba202b3ab007c67a01d0ef80240180083bbbd12ba003519e00740140083b58d00ef2f44ae680a467401d0048020eeef443ba2508ede6423b50d08d2a041ae600a467201d0040020ed26403b30cd0eca3283babd10ee892c3b99908ec833437900d467001d0038020ee26283b83d10ede92c37880d6b9e01d0030020ed09403b398a0ecc6343b4b0e0ed092c3b398a8ecc6203b28cd866a0110028020edaf443b62508ed69353b524b0ec863437800d6b9c01d19a004400800834a0130ef6f443bd310cef0c423bb30e0ee49423b71908ec6342377810cd260413b100deb9402919980743bc0090018020eb29403afb120eb06403ae9930eb834c3aca4f0eb0c403770100ec12503af3d38eb6c383ad2538eae64e3ab0d38dda04e34901343ba0083fbbd10fdcc433ee3108fb4c383eaa50cf949423e324d8f8292c3c51908ef83423b08cd8dd80433488106b920373aa80ac6640290ee00240040080edb130e5c3583910d32e9cf4dba23d10ea4c4d3a72534e8892cba01908e8062a3900d32e0c3423830caab1c0422c700a85c001139d18a0e063583968d30e2e34039c98a0df232839c18a0e0034c37c0ca0e9834037a0c70e9834039a0c70e9401c3a7c940e9cf443a3b136e86c383a324d8e9a64eb9f98d8e666283a58d38dfa34c3960d0ae0a3363798ca0e92049ac680d85be0110ea8020df834c39b18d0dec334ac400a0e8ef4cba33130e8c94c39e190072a35838b0d30df6340ac380d0b0e02838a0d02e6e628b7f8d32dee3281c98d00e243343a23d10e869353a124b2e7c62a3958d087243403888cd2e0832aac580a85bc0110ea0020e7064c3878d30b0801cb9b24d2de234cb780cd0b0601c39b990072034c3868d00b0401c2c08072e6c94039b190071a34c3860d02afe0282bf8070e6a6341c60d00e163342bf0070e503403850cd2b0001c39cbd10e70c3839ba4b0e6c62a39a9880e683423930cdade432aac300a8e6401e16e80443a60083990d00e120403a04940e7ec4139f30e0e7a94139e24d8e7692c39d1938e666403928d3871634c3840d02dde336ac280d8e6202a2c90074af601c16d00443a400816c2500e5031c3930c70e5264039398d0af401c3948cc0e4e3303951920e503403930cd0af2010397c940e5cf44b81a536e5a941b9624d6e5692c3819934e5a64139618d4e56620b928ca8e4a31eabc00a8af001e0e88020e42f44b8ab0e0e2a620b880cd8e2031eabb80d8aee01e0e80020e42f44b8d310ae00c41b8a30e0e346423801904e28620b878cd8e1e31eabb00d8aec01e38f8120e3832838ebd10e3693e38d24b2e26620b870c78e3203eaba007839c0083850c70df8c4c3860cd2ade0282b78070e2ac3838a24b0e26636b7f98d4e24620b868c7aae401e0e68020ada0102b60040ad40102b48042ad001c2b40040ace0103883d10e1ec38387250ade2941386a4b0e1862a3859880e14336ab700a8e1201e2c88044ac80100e60020e46f4439130e4e40c38b8f250ee30942b7ea506e2e937b88a4b0e3c64338c1908dfa64138b98dce2c62b3889882e1032a3840c7ab2002bab180a8b2001f2b180783b40090e58020e0094c37c1930df894cb7b24d0de433437fa500dee640380bd10e00c3837e2504dfe92c3788ca8dfc03eab100a839400837e3102dec94037b1900dea63437cbd10df0c3837ba4b0dec62a37a9880de83423780caaac202a3770078392008ab00072abe01c3792500de26403780d02abc0283770d00e0d250382b104e08c38381a538e0494137ea500df693637d24b0de66403778cdaaba03637680a85b20290e40020ea72513a8c942ea0c4fba43106e82c383a8253ce909413a2a4dce8292cb9818d8e6062a3920d3871434c3838d02dd83363760caab1e037aad00d8b1e02b2ad00a85ac0110ec802438e0082a080a2dccf4db713d12dd4c423732534dd493537124b2dba64236e98a8d7834e35d8d32d463423518caaa800422a000a85aa0110df8020a7e028b70bd12dd0c43372250cdd0937370a4b2db864236e18aad403423500caaab2043a9f0108ab202b29f00a85a80110e3002421000836898a0d3834c3733d10d9e62834d8d30d72342169804437200836c1930d3434ca950100a540283724940daa64035c0d38d32340aa980d6a500342a980a4a50028169004436e00835b0d00dc0c38b6d98dad3e336a9e80d85a201105a8020dc0c3835a8cd85a00110da8020dc4c39370b0e0dbe92cb6d18a8d68336b4f0caaaac02ba9b80a859e0110e200243680083689930d6434c2910070db6f4436c2508da892cb4b0d0aa4e04236680a8aa201d290807059c01104d0020a4001c36dbd10da692c3588d08d9602a2a80074a3a01c1668044364008a9200d0d8e02828e0072a3603428d8072a3402828d0070db0f4436bb0e0d5434236b00daa9e029a8c80a0a9e01d28c80705960110d80020a3001c28b8070da8c38369a4b0da06363548cdad2a32aa9300a8a9c01d28b00705940110d78020da2c383681880d4e33636300785920110d7002058401036624c0d92340366bd10d96c3836524c4d9092c36398d8d8c342353010ad2803636ebd14db8f4436d30e0db293736aa4d8da492c3679908d4a342b498cdaaa4037a9180d8d9c02b36280a8a9601d28400705820110e1802435a0083618ca0a0e01c35f8070d7e01cb5bb0e2d8293636098a4d6e620b598cd8d8032a3598c7aa0c03635f00a8a0c01e0d58022d38c41b5b30e0d3864135b1882d643363590c7aa0a03628280783540083538c70d54334a8000a0a0001c35bb0e0d6c92c35a9882d6231ea81807834e00827e0040d5e63c27d8040d5c63c27d00409f201c27c00709ee01ca7f80709ec010357b0e0d5c92c35418d8d5a32aa7f00a8a9401d27a807034c008a7a00a09e8010355a4f29e601c27980409e40103540cc0d66f4435930e0d6292c35818f8d5863c35518a8d526203538cda9fa02a3530078a92011276804034a0083613d14d7af4435e30e4d76c38b5d250ed36941b5ca4ded6892c35d190cd3664135c98dcd7062b35a1882d4a32a3528c7aa9002ba7600a8a9001f27600783840090d20020d3894c3510070d3ef4434d2508d4293234c24b0d2c342a75810857e0290210020d3ef4415e80a434400834e30e033e00834d3d1033c00834c30e033a008a7480d29d002834b3d10d2ac3834a00daa8e029a7300a057401d0ce0020d46f453503d10d3cc3834ea50cd3694234ca4d8d2e92c3498cdaa8c037a7280d8d2402b15c80a43820090cd8020dd2f45373bd12dcac43b6f30e0dca943371a4dcdbc92cb6218d8d8862a3520d0ad223363488caaa84037a6180d8a8402b26180a85600110e000243340083434940cf6c4933a30e0ca894e3201938c6c6282eb8d38b903361bb8cd097404e1578044320008329a560cda94c3292500c7e65831e9900c6a6282eb0d60baa3401bb0cd0b1a04ca5c0100cd8c4c31a18d06ea3403353130c646342e38d0055c0110c70020c6664c3199930cd26341b90ca0cd06343188c70d1b2503463124d16c4833930e0d1494e333a500d1264e31818a0d1034e2e30cd86e2334156804431a008341b120c5e6281b80cd0c5c32829e0100c5a6342e20d00d0a32829d8130d0232829c8100d02c3833324d8c983362ac00d4318008341bd10ccac423259908bfc3423410ca8d003282c60108aae04129c01005580110c58020d0d25034230f4cfec3c338b0e0cc894e3251938c586282fe8d38b863361b60cd0b1604e2ab0134a6e04c155804431400830a98a0b843582de8cd0c286282e08d30b7833429b0160c266342dd0d00cc69403249900c1e6282fe0d00b6e33433dc940cecf443313138cf494e3241938c1c6342fd8d38b763422db0d00b1404e2aa8134a6804c155004431200830698a0b6a3342998100a6403433bb130c186342988100cf0f5833b30f033295830598a0b683342980130c1462830498a0a5c034330a4d0c1062830398a0a5a04029600d0ce8f44339b138ce4c42338b0e0ce094e3302508ca29363239908c7863630198a0bf43422ea0cd8b120422aa0104a5604025c80d8552011335bd306b032831d98d0ba63341ab8ca06ac3341aa8ca06a431c3363d10cd6c3833524f4cc292c3349908cbe6363340d08cba3362d98ca86a2328154004430e0083330ca0cca930313993069e3283081900b64328331a500c2464c2d88cd0cc29343031900cb83281a50c70cbe93432d8d0069231c32e0ca0cb862832ea4d0cb63401538040cb2930153004054a0101520c70cb004032b80a0cdd250329b134cdac41333b100cc8c3833124c4cc092c32f1938c4864c31d18d8cb434e2e90cd8b6032a1a40ca0cac04925c00d85460110c30020c4064c25b8100c3e64c25b00d0c3a6342c40100c0a634294810096a02832a4940ca6f4e3293138ca292c3211938c346402fc0d38b5e32a2c38138aa604d294013098403525a00d05440110c28020bee34c1a38ca0bea3343272520be83341a28ca0be23343260c70c969303139930be03401a18ca0c206342d58ca0c2494c3249900bde3402d50cd0c0c6402f70cd0bda01c3230c60bd80282f58cd0c8a0282f50cd0c8804830fb130bd034025980a0c9f250326b138c7ec4d32530e0c90931323a4b0c8664e3121930c846362f38d00ba23362d48ca867a32825900d853e0110c20020c4064c19e0ca296204030f9930674328a5700d0672328293013295003431d9900c3a63419c0ca0b0c04030298d0a4a040a5800a066a31c30fb130c7694019a0c7295e028292013295a0283204940c7ef4e31f3d10c7ac4e31e24b0c7464e31c9908c346402f30d38b4e32a1998ca0b0a04e2a90134a4604c31c010a980035a5280d05380110c18020c5ef443102508c3292c30998f4c146202e80d08b4c31e25881085360110bf8020c3e94c30ea4d0b9e34c2e70cd0b0604025780d0c68f44319a508c3092c31918f4c106203188d08b4a31e14d00442fa00828f80d0b463283170c70a3c040317bd10c4e94230ba4b0c5a6313039880bc43422d10c78b040422a80104a3a04014c80442f800831580d0c540482c08100c4c0283143d10c3e941313a4b0c246253031880b9a32a2d08c78c4a03e25700a852e0110bd8020c4604028e0130c4403c25680d095803425580a0a3404025500a0b0003430e0100c40f4430fb108c3cc3830ea508c0a6202f08d08b4031e2bf8108a9e04128c8100c3603226080a495202814a80442f400828b80d0c32c3830c24d8c2e92c3089894c086202f00cd8b9832a2cf8c78afc0362a700d4a2c03425400a85280110bc8020b3c34c2cc8c70b3a3402cc0c70a2a04c30818d0a2603430824d0bbe334309bd10c24c42308b0e0c1892c3079908bbc3422cb8ca8afa0422a68104a2404014980442f00082cb0c70a2203428800d0c1ac4c30618c0b2a31c2878100a1a02828600d0a160342538070a1402830530e0c1294230424d8c0e92c30318d8c0a62a3021880bba3362e58ca8af80362a600d4a1203425300a852401131b3d10c6ac433183108c58c38314a50cc48942310a4dcc3493630b24b0c2a64330a18dcc1c6313059884c066202ee0d08b943362ca0c78b240432bd8108a96041284010098003725280d850e0110cc00242ee0082fb0d30bca31c2bb8130be63342f20ca0aea0343002520be43342f18c70ae80342f88cd0ae60342ff24c0be03402f10c70ae40402ef8c70bf86402f78d00bbc3282b88100bdc3342ee8c70ae00342f48cd0bd03402f08cd0ade04025200a0bea63c2f998f0be26242f68030bd801c2f580f094601c2fbbd10becc382fa2508be49362f824b0bde6252f71880bd43422f48cd8bd032a2ed80d894402a0bb0020bc23342b701029400282b68100ad60282f20cf0ad40282b480d0ad00342508070ace0282ef8cd0acc0342b280a0bcaf442f1a508b9e9412f124b0bc262a2f01880b3c3412ef0c94bba3142ed010850c0412c880d4ac803425000a82ea0082ed80d0bb4010300c940bfec4e2eb3134bfac382e12534bf69312fd24b0bf264e2fc18d8bce3402f30cd8bb831c2ec813850a04d2c80104ac604024f80d82e80082e80c70b9e31c2b10100ba66402e70c70ac20402e58c709d40402e9a500b9a34c2e68d30ac00342af80d09d003427380d0ba0f442e7b108b9c9422e69908b986202ce8cd4b963142af0108a8e04127301005080350b98020baf2502eb3d38baac4e2e0a504ba892c2e91938ba234e2e50c70aba04e2a301349ca04c14181042e40082dd2520b4c31c2e3a520b666402d28c70b483282718100b463282710100b8ac3c2e224f0b4431c2708130b3c31c2700100b3a31c26f8130b3832826f0130b3631c26e80d0b7ec4c2dc24c050464c2cd0c709b80402cc8c70b3031c26d8130b2e32826d0130b729402d918d0b563342dd3d10b70c382d8a508b6e6422d50d08a8a0410b88020b2c31c26c80d0b6ac4c2ca8c709b00402d918d0b66c402d898c0b4234c2d00d009ae04c24f00d0b5a9301508c70b583342d61890b5a93c2d58cd0b5c9482d518c0b4234c14f0c709ac04024e80d0b5093c2d00d009aa04c24e00d09a603426900d0b486302d18cc09a204015098f053c630268010093602826780d099c034266810099804026580a0b3694026500d0992040264010098e0282cb250098c0342d33d10b4ac422d130e0b429422d024d8b3e92c2cf1908b3a6362ce18c4b346202cc8d08b303362cb8cc4b2a3142ae0108a8804126281009340360b80020b912502e33d38b86f442e13138b82c422e030f4b7cc382dea538b789422dda4f4b6c93c2da24b0b6064e2d79908b5234e2d38d08b2831c2ad8138a8604d26201309320420b7802050c34c2c88d004fe0102c88c70b246281428d60b2034c16c8cd04fc0102c20c70aec04c2c418d0b0c3342c18c70ac404c2b080d0ae60342c624c0b0431c2b90100afa3282b88100af831c2b800d0b003282c42500afe3342b78100b003282c32500afe3342b70100ad80402c018a0ac00402af80a0ad20342c018d0ad00342b380a0acc0342b280a0b08f442c1a4d4b0492c2c098d4afe62a2bf1880afa3252be0c50af20422b200d0abc02a2ae0048af433c2bc8040ada0102b60040ad601c2ba98f0ad40102b99890ad20102b30070aca0102b400a0ad00282b580c0adac382b624b0ad46362b018d4ad26202b40c78ace31426700d4acc0192b28020aeef442bb30e0ae89422b12504ae492c2701904ae26252b81880ade32a2b700a8ac80102b00040abe0102b024d0abe6342b13100ac29402af004099c3342702500ab80102c74940b1ac412c5b0e0b149312c4a4b0b0e6362c28cd8af631c2bc0138ac60402ae80d8ab602a2a898a057e33413d0040ab032813c8040aaec3c2a818a057a33413c0040a9a6342a28d004ee0102a618a04ec0102a7990097e03413a8040a9e64015d0ca297a03413900404e2010138004097c02813780404dc01013680404d80102a8bd10aa0c382a7a4d8a9c92c2a698c4a986202a48d08a8e3362a20c7897a03613e00444d40100cb0020a9463c2a48c704d20342a38c704d00402a2a4f0a8831c2acc940aacf442aab0f4aa8c382a9a508aa46422a598a0a9034e2a30d08a8633615c8cd097804213d80444c80100ca8020a826342910c70a0a04c29ebd10a6a93d297a4b0a5464229f98d8a4e3422908c709d604227200a8a7493c2900c70a3e01c28f0ca09c403429e0070a74c3828200d8a7201e29ebd10a7693129c24c0a5a92c28e8c70a0604227080a8a2a31c26f81009b602828a0ca0a6af44298b0e0a2432828101089b40362888c709b20282992500a20328299b130a629300cb9930a1e31c26c00a0a1c31c2868c70a1831c297b0e0a5c942296a4b0a5864229498a8a4a32a2848c70a0203627500a8a363402858ca0a54f442949880a3233428001089ae01e28d8d00a16328293bd10a4cc382929880a4833628c8cd09fa04226a80789f604029030e0a3663628c1880a283312870c509d203626a00489a401c28f8040a40c3828b9880a3c3252860c509f40362688048a36c3828d24b0a1631427980d89a001228c24b0a2e6202898c64a1431427900a89d001e267804899a0342648040a28c38289a4b0a2062027800d899001e2638040a229402880c9098c01028724b0a1a6362861880a1631e2850c509dc02a2738078a44c39290b0e0a3a92c28e18aca3262a28b1880a2a32b2890c94a1e3152848c509da03627300a898a0122838ca09f801027d8040a0862427d00409e001c27700409e602827f80709fc93c27980a09f033027b8cc09f092c27b98809e23192778c509ec01e27a18c09e263027780909f8c3827da4b09f462027c8cc89ea3302798c789e431427800649dc0082833d10a0ac38281a4b0a046252809880a0032a27e80a89da01027480409ce010274b0e09d031426680a49ce008275bd109be63527518809cc01026a00409a601c26900709c693027118c09a2010267004099a010266007099601026ea5004ce3402650040992010264007098e01026ca50098c01026800d04e801026b18c09a00342698c909a402413a0c9099663426398d09a8c38268a4b09a062a267988099c3362668ca89983252650c5099202a264009498c0082723d109c2c3827025089be93626f24c49b892c26d98d89b463126c18809ae33626a80d898a0102a03d14a7cf4429bb0e0a6c93729a24c4a6092d295a4b0a506362918cd8a1031c27601089ca03626200a898264025f81304c601025f01004c4010260a4d050834025e81304be01025f0cd097c62813480d097e634a5e8cd097a31c13401024d0028261250298064026018a050634c9418cd097805812f004096e640a588d0096231c25a98a29603282530c7096c94c2570d3295e3282560d009563402538ca096ef4425b310a96a92c25a98809663422548cd0948042a4f00a893c01e255a500946034a57253095c34c2598ca094404025618d294e628255990095664025630e095693625524b294e6202538c50942036a4d80789360122538c70962f4425830e095e942257190895a62925498a09506202530c50940042a4e00d893401225180d0942028251807094231c2520ca0944040a5000a094001024d80d24c201024e98c09360349308c9093662824f0cd093803424d0040975250a5cbd12970c4e25ca4b097064e25a18d096434ea528cd094a31c24f813a93204224c80a8d1f2503473d3cd0ef4e33f3d10cfac4f33e310ccf2c3d33ab0e4cdec3832aa538ca09423209938c6e64230118a0bb034e2e48d08b263361990cd0b1e04f2ad0138a8404d261813097604324c01084ba0110ca00242dc008a15bd10864943215a4b280c64220318aa7123439bb8d0871232b1bb8ca866031518a8c5255e04315780ac2d20090a780228fcf4c1ef98a092a3301ac0ca085c9349ef18d07bc6289ab8cd06ae328a3e24d28f69342490d209203401a48c728f4628a3ca4d09203401e80c7091c3402468ca054c02815280a0548334245810091402824a494085ec4d249b1068f0c40a1530e085a93624899387e664ca0298d879e6282478d389183491d10d066ec3361c00ca46903281870c5091204916f81045460290a680208e29342438cd08e0c4023519308a434c2430c908dcc402420d008fac41236b102852c38a0218da6ea3362418c986183140a600208ee62823b24d090201c23aa4d280464c24001227b86349aa8cd27ba6349ab0cd08f833c23d0cd269431c23d0cd27a231c23f3d108fac3823aa4d88f664223498da7b262823c8d0a7023299a88ca061231495400a429600823b80707b464023b00f08e86282398ca08cc6342280cd08e2324237b0e28d0636a288cd88dc3261838c50294008a3830e68dac3823aa4dc8e493323824b48da92ca3298d88ca62aa2a0cde89a336a248ccc8a832b2268ca88923271970c5460c314a2200de87c03322200ac87c0270b38024292008233a4d08cc9342300cf07b463422f8cc26a431c22f0cc08ba32423430e07b4936233a4b08cc620a270cd88c83262310c948b83242260c7860a314221807429000823218a08c493422ea4d08b631c22f24b08ba6201dc8ca88b0314221007428e00822d8ca08b031c23030e08be62922e18a285062022d0c788b231d22b8c508820350a300208d6f4423530e280464123498a48ca628a1398808c633e2308cf48ac33c2258cda6e431e1820c508800350a280208a893422824d089e630228b0e08a06202270cd889831e0a2002089831c22930e089a6282258cd82860082238ca088e934224b1008903342230ca088662821e809088432422118a08866282208cf0888934220190087803c21e8cd087002821b807087a93421d00a086c01c21d98c087404021b80a086e62821c24d086c04021f310087834c21c80d086a028242bd14904f4423fa50c8f093523624d284c92c22a990a80262a2298d0c8943422228cfe70e32b9b88ca865a3151818c5087e04321a00fe55a02b0b300242840081f8193086201c1f719308600481eb98a085c9401ea18d0865250217bd3a85ac4e216a53883664e1f2990072a34e9bf8cd46fe3291808c505a404d95100d45440290a0802084ac38a0018da6e033617f8c5027e0089fd99327b06289a78ca085033c214bd1084e64217e8c5027c008212b0e08306361c98cd85f831416800d427a008215b0e085493721324d884892c20b98da7fe62a1d08cdc7243369c28cae6d832a1960c545f631416f00dc59e03595580ac2ca00909e0022834c3820d188268e3362110c9468e31e1790c502760082100d2083cf44a0c988083a33e9a28c785e031420480d42740081f731308243482088cc0834c3820c98da7f663520c188082a3312080cc268631e1778c50272008a0ab0e082a92c9bf18d86fc62a192188282833620a0ca82700082070cd28183282060c70822620a078c7826e008207a4b081c62a206988081832a150804426c008a0824b082462b208188281632a2058c7a54002b150007c2c800909a80228129402049900842f44a0fa50e8389429f9a50682e92c20f990c8386421f9990483662b20b988082c3432098cf481433c9be8cae67a32a1be8c7c67a31e1918c545dc314204010e53e02b14f807c2c600909a0020800f441f825087c892c99e0d0879a3251e20c905d831414d80742640081f725327a89341ef19026683341e18c907ba9401e10cc07b66281ed18a080633c2023d108049421f1a4b07b26341e60c947803241750c5053401d098802077e3242003d107f69421f124b07b06421c80d087963251df0c905d2314166810453201d09800207fc3481fc0cf07f092c1fb8ca87ec3291fa8c5053001d09780207f8f441f725047f692c1fd0cf87f233d1fa0cf267432a1738c5052e01d09700207e433c1f50cf07de33c1f530e27aa9361ea98d87d23361f40cd47ce31416600d652c02914b007425a0081f83d107dcc421f6b0e27a89421ea190871a3421f60cc87d63311f30cc05cc314165810652a02914a80742580081e998a07c8c381f1a4d87c492c1e918d87c233d1c60cda67232a1728c5059403514a00742560081ee310077a3181eb98a266a3281de0c607763241dd0c607b63301eeb0e07b892c1ed18d87a66201e88ca87943191dc0c605c8314095002076e3181eb0c607ac6281eb98d07aa3241e998a07a26281efbd107bc9351eca4d07b092c1ea18a87a46201e80d0874033599c0ca87923191db0c605c631416e80d42520081e524d07903341e524d073e6341e424d079af441e63108796c381e4a50873c6429be18d86426201e38d0878c3361640104522029094002077ec381d68cd852001d09300207786341d60d007663341d50ca07769341d90cd077231c1e130e07706281e08cd8760328147807424a0081dfb0e076e6361d78cd858c03514700742480081dd24d075231c1dda4b07746201dc8ca82460081deb0e07786291dc18a076e6201d40c785b802909100207629341d924b076262014580442420081dab0e07686361d618d47666291d818a075e62014500442400081d48ca07523281d6b0e07589361d5a4b07546361d40cd858803594f007451201108f8020788c381e1a4dc7809361df24b076c6361d70cd874e32a16d80dc58603594e80ac51001d0b1002423c008161013080cf44202b10c802c421ffb0e07fa9431f9a5087e29371f2a4d87c092c1e7990873a3431c58d0a6f63379998cd879c32b1e28c9474c3241900c545c431416d010c58204194e00dc74a02b14380742c200908e80207406281cf8c6073e6341d0190073c3241d1c942744c419d0b0e07449411d0a4b273a6361ce98aa6f43361bd0ca863a31408e002063e9401cd8ca2728c381cca5047286209c88cd873032a1c88c780d60081c68cd0728c381c9988272031e08d802071c93c1c8bd1072092c1c798f871a62a1c6188050c01108d0020734f451cbbd1272c9439c924b072c6431ca98ac7246209c58ca871631e94280ac50a01f0b000242320081c431207029401c330f070664c1c0b1006fc3481be0cf07132501c3bd3870af441c230f4704c381c025386fe9421be99386f66421bd0d386f234218d0c5058004d08c00206e0f441b4a4f46c292c19e0d0822c0081ab990067434c19c0cd06ac9401aa25006a66281b998f06a43281babd106e893d1afa4b06a26341b90d0822a0081b724f06dcc381a824d868833615f00d42280081b83d106de9311b6a4c06bc92c1a7990868634215e81042260081a718d06803341b4bd106c8c381a6a5086d064219f8d0857804108900206ca9401b331306c893018e19306c634c1ae0cd06986281ad8cd06b86341ad8cd06c2c381b025086be9361af24b06ba6421a598d86b434219f0cd866c32a15d80d40500081aab10066a3281a98cc06acc381aaa4b06a86311a618806a43361a50ca82220081a8189069c6341a618a06946281ac3d106ae9351a8a4d069e92c1a698946966201a48d0866832a088002068c63c1a218906829301a0a4f06803341a3bd1068a94219d250468692c1a118f467e62519f188021e00819d98f066a33419a98d0678f4419d3108672c3819c250866e63119b188066834215d010650802908700206eef441bb310c6e2c421b630e06d69431b524dc6ce9311b124b46b292c1a4190867a3421998cd85b204315c81065060370af802421a008192993063e340195193064464c18e0ca065264019724d065064c1939930652628192b104654c389912506650936993a4b064464119418d864e62018f0cda63632a18d8c78570035192bd3064833c191253064232418fb13063c34c18e193063634c198bd34660f44997b13665ac4299630e065e94d196a50865892c195993864c64c191990a64063619018a863a34298d0cd863432a15b81045e634c17d0d0262094198024b0620641180188062e3429768ca85da31e16c00d6626c4197fb0e062664117f98805f23429760cd85d831e1740d305f03401883104626c38181250661693697f24b061e6361890d085e23369758ca856a03514100766146281883d3261293418799305ce3401718c70610628183a4d061462818519025c831c98424d660e92c18418d460e62017b8cda60a32a1828c7860a31c186b104618c38185990461262918318a25fa62017b0d086083369750c78604c4c1730cd060094117fa4b05fc64117e98a85f862017a8d085de32a9748c7856802917b8c705e694117d24d45f292c97419065f063597b18aa5ea6201740d045f033517b0ca85ea31415980a45e6c4217930e25e264197818da5ce63597798805e23411780cd85ce3351778c505c832817218a05dac4117630e05d694117524d85d292c17419085ce63617318a85ca6201718cd85640351408044630c4318b310462ac3898a250e62294198724de60693697da4b0628643188990461c63718198d860262b17d98805e83421770cda5c432a1710c785ae03715880d650002b140007c5ba62816e0c605b863416e99005b632413f80705b0c4c17049425bec4196f30e05be94116f24b25b463616d18aa5b233616c8ca85ae31493f00d84fc02a0af00225a2f44168a4b259c64216718aa57e34215f8ca856c31493d01084f402a0a8002059262816599024ea03413a80a05a2c3816824b259a62a95e8ca856831493c00a82b60081638c904e201c1630c904e001c1660cc24de02813780704dc01c1628c604d602893a007058ec3816324b058a6361620caa4e602a13e80742b40081673d1059ac38165a4d859492c164990a5743361640c945863241590c524e403616100a84f801d13500702b200815f24c24d202815fbd1057ac3815e24c457692c15d0cda4d00360ac002057064c13380704cc01015b30e256a94195a24b056a64115a18805663429590ca856431e93280a84ca01e16abd145a8f44969b10e59ec38169a50c5a4937167a4b258263616098aa58033795c8cd858032b15c8ca856e3151588c524f603793200d84f602b13200a82ba0090ab8020536628157312055094014d18a04f204015630f053262813c013052663413b813052462813b010054e62415300d054a01c154310052e64c152012052a64013a81304c60341508c7052e64c1500d204e803493080a053c31c13981024c003414a990053a33c13901324be0341480c9051e3241470c904e004014c0cf052c33013781004c402813700d051a330136810051831813600d04d60401458ca05166281308070520c38147a4d851c92c14698945186201450cd851232a13e80d44c002a0ab0020536f4414d3108532c3814ba50852a93614a24b0526631149188050c3421420cd85223251440c9050231413f81084f804113501004be0360aa802050c31c134810050831c13401304ce03413300d050464c1408c704ca04013f8c704fa32413e18a04e231c13ca4c04e031c1368ca04d831c1378cd04e80101378cd04e6030138b0e04e092c13798a84dc6201368c944d831413480a84d601913300204d20101338d004cc01013d3d104f0c3813ba4c44ec92c13a98d84e43361350c704d003613280204c433413080704c462813000604c663492f8cd04be31c157c94055af4e155bd10554c3d154b0e054694e151250853e64e14e190850e6281428d385063421400c504fc04e13d81344c804c12f01082a800824b3d12910c43a19b10a846c38244250c86694221624dc84692c203990a7486361d218a87383431c50d0a6f03379990cd86f032b1990ca86323151708c505ac04315801064ba03712e80ac2a600908600203b00400a9004249ac4d91530e049a94d11524b243263610c98aa3e43360f90ca83b60418c980d832602a0b680442d8010929250645292c129190445262090c0ca843031e12c00da3e202a0f8807a4a2c4d91430e04a294d11424b242e63610b98aa3e03360f80ca84b204112b81023240360c900a82d60110a8804244ef44113a4b242c64210b18aa3de3420f78caa3220420c880a82d4011927bd3644cf440e331284aac48127a53444c92c90a990842a62a8f70d083dc32a8c8010832002a0b4804429e010128bd2037a0400c400a029c01012901004a0c48126bd344a2f4a127bd10458c4d922310a44ac38126250843e64290a18d84083428f68cd83ae0420e281043760408c780d83320290b400464869340eb00d04960341250070492010126c962484c40126256042064c10618a03ca34c0f00ca04900480ea810030c0280a680404829341203100298010121a4d048694c90698a23c23288c380a02960100a50042482c4192030e048294112024b247c63611f18aa47433611d0caa47003691a00c847002a11a00982ce0110a4804046e01c0a4004047c62811b00d028a01011d98a047693c0a200a0478f4811d18a028604011b8c7028802811b8c7047062811b0cd0286040119007046001011918a046062811a24d0466028118807045e0101233d3448af44122253448493511fa4d244892c11e990a42662a11c8d0a3d832a11a810845c03e8c680a82cc0110a100403700401163d6041e6400f20d0036e04c8c280d030a0280a080404520340a0004044e94809f804036c03409f004036a03409e8040454c4d114312844cc38112a534448936111a4b043a63690918a84043368f58ca83a80360e200d43680348c500a82ca01109e00404023341000d002760100fe8cd03f832810e00d02740100fd0ca02720100fc807243863410e0cd03f0028110bd34440f4490fa53643c942908250643a92c10f993443c642108190443a6200fb8cd23be32a0ef8c784360428c200a830801e0b180442680100c100704300400c080702660100c0007042cc480bf80702640100d981002fc01c10698d02fa01c09880403640400be00702600100d881002f601c09700403600408bd00a02f401c096004035e0340bc8070256010095004041a9340e980d025201010cbd3442ef4a10abd10428c4d109b108424c38108a534420942107a4d841c92c10619083ec3428ef0cd83a40420e1810435a0408c180d841602a0cc00742ee01c0b0804423a0100ff8cd04100400d600d040c9480ff0d003a00400fe8cd039e0340fd8ca039c0280fd0ca02360340e680a03f20288fc8ca03f2028100b104400c380ffa5043fc92c8fe99063f86368fd98aa3f46200fe8d043f83360fd8ca83f43140fc00d83ea02a8bb00782ec01208d01003980340ba80403ea028104bd3440ef4a102bd1240894d901a50a3ca94190124b040864d10199083ca64110118803ee3348fb0ca83ec31e0fa01082c004108c81003b40350e580d22e802a0ba00783d29480f8810022e0280f7b12022c0280d181003c263408a80a034404008980a03d2f480d081003d00280d000d03ccf480e500d033c0400f1bd2033a03408880703c29340e480d022001c08780703380408b980a021c01c0f93d343e0f4a0f73d103dac4d0f631083d6c380f525343ce94a0f2a5083c89360f124b03c06420ef8d083bc3360e401083820410cd81022e40360ee80a82be02908680a03b6f580b00d303b43400af00403ac6340e780d03ac64c0e98c703940400e480702360340e680a03a633408d01003980340d630f83a0c388e7990639c6368e518d639a6200e78d0439c3360e50cd439a3148e600783980120d030f03946340e48cd03b0c4e8eba5363aa9358ea24b03ae64d0ea98d43a86208e90ca83a431e0e881082320400e580d239002a0e400782a00100cb80a02b80100ad804032c01c0ac80402b00280e33d1238ac4d8e230e038a94d0e224b23866360e198a83843428e08cd838232a8ca80d832a02a0ae80442ae0100d5010037cc480de30f8206c380dc250636c92c0dd18da36632a0d400da34602a0dd193035c31c0cf8100370c4c0d80cd033c03405aa4b036c6410da988236431e0d380aa34401e04d30e03669410d924b03626410d818a835e6200d70cd834a0368ce00a8352c3c0d30cc0358c3e0d5b0e035492c8d4190633e6358d398803503410cf8cd434e3148d2807834a0120d030f0084c380d1a50434492c0d098f833e6360cf18a833a6200ce00a837ec3908430e237a9438dda5063729378da24b037a6430dd99043726370db98ac3686208d68ca835a31e0d200da33602a0cd807832e0400cb01002aa0100cb993032c31c0ac00a03329580cc18a02be3340ca81302a80100c10c7030231c08b80a030031c0c8b1202fe31c08b00a02fc31c0c724f030e6340be8c7022a0280c600703169300be0c702260280bc0ca02e2034088807030e9340bd8d0022001c0bd0cd02f63400bb00d021e01c0bd0cd021c01c0c024f0304c410c0b0f82fec380bf25042fa9360be24b02f66360bd18a82f26200bc0c942ea0360b980a82e00120bb00d02ea0100b980402e26300b80040326f4d0c93d28320f440c7b13431ac420c530e03129310c4193830c6420c298d83083420c18cd82ee31c0ba01082e40360b780a821a0280b601002d4c480ae01002ce9340ad80d02c833c0ad00d02ac01c0b10c902b20400aa80702b00400ad00602a0c388ae25062b692c0ae19042b66208ac8ca82b231e8ac00a82b001e0ab00602aa31c0b6bd342d6f4a0b4bd122d0c4d8b3310a2cac380b425342cc9420b2a4b02c66428b098d82c262a0b00d0a2be3360af8ca82bc0420ae81042ae0408aa00d82a802a8a024b02806208998ca826631e88b80a822e01e89fb0e02a093e09f98822643360990c7a22c03608b007a2969340970d0025231c08800702949348950c7222201c8a524b02946208a40ca829031e8a200a828801e0a3806028e31c0a40c7028c0300a20c70298c380a598a429262889f188028a3368988c7828603688a80782583340a024f827e92c09f18a827a62009c8caa26031e08d80aa22601e09b809226e62009b8c5226c01e09b0048276c3889d18da25c63589c98802743360970cd427231409c00c426a030887807821e012093806024c0180950ca024a018092006025e030096809024600c09518a024400c0918c7024201c0918c7024231c093a4c824c92c09298a82486200910ca824002a08f8078266c3e09930e026293609824b025c63609618a82566200948cd823403688700a825001908f00600d6c3888d988023631488d00782340120888ca022862408898a022ec3e08b30e022a936089a4b0224625014188022033608780d821c02a0a9310c2a2c3e0a7b0e229c9438a6a4de28493689e24b029c6430a698dc2846360a098ac27862009a0cda23a32a08e8c7823803708c80da23002b88680a823001f08680784b6f4f12d3d344acf4a12a3d124a6c4f927313648ec43916b10a444c38129a53c49c94d123a50c45a942115a4dc44492c10d190a41463610518a83e63428ee0cd83b832a0ec810c38e0420e001043340408ca00de2dc0360ca00ac2dc02a0a9804421801087fa53620c94185ba4b01fe64d083190416e62084e0ca813831e82200a808801e882a50e16c92c082990c17c62b05b188213632a04d8c7a08602a021807a206c4185ab0e020664105a988213433604d0c7a084036021007a204c4385a30e021093e081190c17a63705a188213233604c8c7a0820360208078208948081a4f01fec4d082b12820cc41082b0f8204c3805e253420294187624da16692c07c18d814e33684c0ca80d203682000a81f264c07f0d000fe31c07e81021d4c4003f0c7004601c05d18a20fa32803e8c7204402801100701f2c3c87418a21ce62807b00d00280108730c721ca62807b00d00e201007fbd381f8f4a07dbd1017694107d24d61c893485924b01f064e05c98a81ee3420458d0212e32a0380c701ea042016810207e02a00980701e4c3c07198a01c46280708c701c031c0793d301be62806a8d001e233407800d01b493406a0d00194040074a4d41b0934858a4b212c32a81f00a81d062806f18a212a34081e81020f632881000a20f832881080a01cc02880a80401cc02883900401d4c38074a4b01d064206f18a81ce3360698caa0f031c07280d819202a80e80701c463007125001a03280708c701c001c03d0cd003e03406e8c701b801c0678ca018a02806ca4b21a432a86400aa1c693786fa4ce1b492d86c24b01c663706f98cc1bc62b06d989c1b462106c188219c32a0670c7a18602a06180781a26280680c7019e62803d0ca203c01006924b00f462a06898801a03320678c5218802a06100481acc3806aa4f81a892c84a8cd41a631d0670c7216031406080aa0780120638c7018c62806298a003e32883c804019092c06398c803e62a063188018a31406200a81840120610040198c3e065b0e019492c81e8cd419231d0618c7215e31406080aa128012079b10c1dec3f07730e41dac38076190c1d663707218a41ae628857188019a3368498c7818003681d807811233401600d0110340015810010e34001501000ec31c00c807017463403a8ca003002805f3d2817af4405e3138176c4285ca5081726420510d0810a3340328108052034056988212431e81d007815892c05a98fa12232a81c80aa11834083b8c7205c04080e0070162c380580cd815e036056a4f815892c04f8ca80c202a05ba50c16c93e05a24b016664305918ac15c62a055988013c32a8480c780c002a81c00780be028850a4b014231402f00d202402a00900480b602802d00a00b20280528040148c388500c500b001c808804810e94002a00d001c02802980a00a2010027807014292c0500caa11832904f8c5009c01c8080048152c4305430e214e64385318de14663684598d613c6200538d0c14c3370518cd81163350510c7c13c31402680a201801e006004812492c04498a810862080580a8122c3804d24f8110636041988201403604399020ea62803e8cd200c04080200a00f863403d0c700f201c04b30e012a63604118800f032804a00d8124c3e048b0e011863604098800ee33602480d811ac3804398d41186208048078112c3e04430e010e93604324b20ea63603a8cd809003603a0c7010893e041a4b010462a04098800e632a02380aa01001e03da4d00ec31c80280700f892c03d98800f432a03a0c500f202a03900780ec32803a0c700e431c03fb0f80fcc3803e98a40f062803b98800ea31e0398c500e20368038078138c4304db0f8132c3804c250c12e937049a4d812092c047990c11c63704598d811462b04298a81006200380cd808c03680180a80ba02883698d60c86200368cd40c83148260078098012831a4b00d663e0318c500b803482580a809601202d80a00ae02802b00a00cec388310c500aa01c825004805494002a00d009002802900a00a001002780700c893e031a4b00c432a8170ca40c2314027007209201282998800a600882918800a400802ca4b20a200802b24b20a000802998800a431402880780a001202780200be93702f24b00ba63702e18820b633782d0cae0b032a82b8c7e0aa31e8270c500b603702d00ac0b002a02b807c0aa01e02a004c09c00802630f8096c3802518da00c635024988009031e0238c500dcc4303630f80d4c38834990e0d063783318da05a63583018800d23430340cdc0cc3360168cd40ca31f0300c5009a028823007808c01201d24b006c63e01618a804e62000580a8072c3802124f806a63e01598d804c62000500d805464080c18a0044334004810000e02801098d003e31c00f007007cc3801a18f807a636012988003a32801e00d8074c3e01cb0e005c63600e0cd802003600d8ca006cc3e01ab0e006893601998d803433600780d8060c3e017b0e0054635017188000c01e01630f8056c3801524da03063600c0cd801c03600b8c70050c3e013a4f804c92c01298a802c32a00680a804093400c8c7000a01c010a4b004062000d8cc803e32a00b8c5003c02a00a807803662800c8ca002e31c00a8c70046c3801118a403a62800e188003433e00c0c7802c31400a00d800801e00930e002263600498d40206200078cf801c31e0068c5000a0280028ca0016c3e00530e001293600424b000e6360030cd8008036022310c086c3e020b0e008094301fa4dc07693601c24b006e64301918f806263701698d805262a012188002633600600d800602a085310c212c3e083b0e220094387a24de17e93685524b020064307a18dc17e63605c18ac15462004e8cda0de32a0378c7808a03680100a800401e530bd1347ac43cb4b10b278c3851ea50d2d29424aaa4dd27892c488190b0d063643418a8ff0342baa0cd8ea832a375810cd20041a4b80dc92e02b12e0044216009000802000003f 18 5 13 12 1 5
def s15Data : (Nat → Nat × Nat) := fun i => decodeNode 12 25 0x1e8800204ca5f00e52f80c697a4a147cc4fa3e7a252db1068fa4a14ae941a5749ad2b993a8fa4a149e941a4f49ad27bd129418714a0629a501a05278d3a8f8c9949834ca4c027d1f010a8fd87148e636a4719b52381028fcc6b486629a4331052180a28fc66b480314a4000e51f81268f9286002040a3b00e51d80968e9e8b2d404ca3700e51b809e8d9e892d5250a2d7a2516993a8b468146234ea2d01451700728b809345a94396a7a250db0e686de89452c38a1b7a251324b2898c85436f44a1f49650fb0e2881259440620a2019a50f8d0a86cc81438340a1c021d0da4d65a9e89426642a1319a50b8d0a84c05142801ca1401ed09a4de80cc41422628a0d3105078ca283405341a933a03621504807282804b41292da0361cd0230e281003940a027a04496501a4d25a8639402f459db31acfe18aa7f06693fa31e9fc7a24edb0e276c0913f26439db31bcedbd127c8c513eac389f24964f90d0a7c8c533b6c399e361c4f180f27b926f3c631c9ec499cf18c727a925b3c6c389e718f4f3a4b278cc6f3c6c389e43104f198a276cc513c20439db49a4ee00a2770c513ba01c9dc01fced990a5a9e8b34e6359d63154eb0076759e8934ec389a7321cd398de69de8939a6289d061c4e6a4b273468539a6299a761ccdcb0e26e526f37231c9c8499cdca4b66e587138801d9c44964dc98de6e58713826209b961c4dd24b26e8c653746259ba3104dd0c526e866d3726289a77a24d7b0e26bc65335e31d9af61c4d824b26c0c413603369b018e4d78cda69cc5135a0439a749a4d400a26a0c5135201c9a801fcd38d0a5a9e89324f449a14964d0990a6846853429349923144cf990a649e8932ec3899a4964cd0cda668c5132e62899801f4cb9902648c5132631c99419a4c98d0a6480872d4c4196b7a24c5250a628c8531463498b19a4c5810a6298812d6c409881a6cb5a50261806d2d692c9803154c00caa60127930204198001a4b5a4d65d58712f663697b19b4bda4d25d4c532ea6289783104baa4d25d80832ea02896b49acb630e25c0c6d2e033697049a4b60ca65b0c512da31496c00e4b580fe5a92840032509569284b0993a5846812ca34e9610144b100725880932c2f4e9569284abb0e25792812ae63495c3274ab98d25606512b23409581a74aba53a55926e002c3893d9284a6993a5346812a234e94d0144a7007253809329a93793d7a2ca03d12501e89290c389483214a03d125118712883369441a14a000a250403928203f94049b49eb0e24f925927a92c0017a24888ca24ea4a126a94193501a49b00724d809326a64391118e499bd16494c6b25a33493018f4968ca64b863925af44925024495990e49408724a34c926014493007249807f24a642911928490012248989d24064e920315c88b0e2460c6f23031c91c7a248d98da4618712326209183104888c72459e89226c3e91301f48999024480872226420017a2434c94241d29d20e64090c1a748380d242005121001c908024c83b10e1a5e8b1e6640904318c81bd123cc0912029438f37a247eb0e23f407d1fa9428f318e47dbd123e18711f06368f81a147980d23d00511e801c8f401fc79b10a1a5e891e2c3886919a477c9423a58831d2c388e902047500723a80931d2943869194473bd1637126d1c832a8e47a246e01223892871b8f448e049646e00d23740391ba03f8dc4a1434c9423440911b2f4e8d11a046bbd1234589d1a294e8d1026469007234807b1a29378697a24600122339887180f448cb01f465b10a300681192c398c07a2462b10a31466d18ac388c001bc6001323040391820338c049b434b0e22e126f170f448bb1a145da4da2e187117292c8b8496434bd121e52870f2f448b161c458990a2c468516293587961cc4f18962b987113cc388ac49644f00f22a8c6f13cc388a631045300ca298c6d13cc388a2496451188228866d13c02889f00e44f80ce2792690f2f4489c49643ca502268c570f2f4489349a44ba4b224d25912862089431a44998aa1e587111662988b61c446988223466d11a62888b31044598821e5e890fc63587e314c3f30e221125910833688431443f18821f865110231e87e18e43f8c521f86850f293487a31443d8d021e80870f264286992843531221d9e9d0d4c3c8747a243530f61a8c990e034c87061c435253a1a92850d493c86c620435993a1a80570d262a0017a23fcc9421892830c403486300e4318126188c86ff2f4585931ac2fbd12164c870b204385901442d007216807f0b26427f992842ab13a154c9d0aa62b7f961c42718de139e890a263684e61c4279882138c40ff2c3881749640bbd1211cc6b08e02884801ec238cde05d87307a32984461c41e80f210866f07a03783d1a041f00720f806707a3368177a241c18a60e005107203d838195c0bb0e60c587106233783101bc1880720c806706232a8177a2414b0e20a407905a94282949b4148d0a0a466d05231f81749640e988207465703ac3882419540e8c7e07587104231e81d49640f188207862903a31481761c40ca4ca06406503233481801bc0b8cd1fe5e8900a9438057a2409a50a015e8902292c805321c0298ae015e8901693d80b49640598aa01587100e636807310403988201403f00a31e7f94a0401c941fe8c82ff46207fa3203ffb0e1ff0652ff83147fc19a3fd0c79fe8086ff23420017a23aac941fbd29cfde6407f41a73f780d1fc0050fe001c7f0024bf7b10dd55e8afba6407ec318bf5bd11f75286fbaf447e761c3f3a509f75e88fc4c387e231f3f118d9f88684fba0347de0143ef0071f7807efbac427557a23edb0e1d564a0fac0407d700e3eb8125f59286eaaf457cb49b3e9bd11f2d286f96f447d04963e5810df2c068f9801c7cc01fbe5a509d55e88f8ef447c86213e3a4d9d55870f84f447c31a13e1a4d9f09258eaaf4478b4a1bc5bd11eed870f766427bb1a13dda4d5e2d872f526257b861c3d4b0e1ed9258f526377a961c3d91881ec8c6cf52c387ad4963d69881eb4664f5a3367a90143d50071ea8066f5293478b7a23d3a4b1e2de88f4692c7a431a3d198a9e2d870f3ac3879e3103cf0cd9e78c50f3a62078b7a23c818d5e40c52f20c387964963cb0cd9e58c50f206207901943c98c79e40638f223147901a13c5a4d1e30c50f1a34078c021bc59909d55e88efa94377d7a23c318f9e19284efaf447844963be990ddf5e88f0262a77d61c3bf18d9df8c40efa3427557a23b1310dd89e88ef2c427627a23bbb0e1d89e88ee692c7733213b9a509d88c50ee2f4476f4963b79909d89e88ec894276449abb224b1d91870eca92c7653153b29881d9466ceca6347641a13b100ddd8866ceab2507566243afbd39d58c98eb834c75c61c3ab2539d59278eb2c407583273ab0d39d58056eaa32a001928b763135d4a4a0dd894f6ec9283a4bd11d24c9ce9234074c1a73a48071d28092e929416ec7a63a32531d1926edd8f4474249aba124b1d09258dd9250731620b98b0e1cc5282e629367314963989939cc5e88e68c3873449639a18a9cd0c40e683427343203988d01cc8054e6262a6ec928392bd11c94c82e4a6357253103929921c98660e523407261983938cd1c9863ce4a34e6ec7a238430e5c21e88e42c3870802438f990dc21e88e3232871c49f38ca4b1c6407ce3264270831bb8418adc21870e2492c71231b3891881c48c40e10f4470961c384a509c25258e1262a7093103848cd9c2403ce1231e7081a03764941bb5882ddac386ed4a7376a505bb5e88dfcc386fe49637f00f9bf9280ddac406fc49b376a4b1bb5e88de8c386f449637a18a9bd0c40de83426f4320376a501bc0c80de03406f019b3768d01bb8054dda32a6ec021800a4d5ba9e8ad229376e87a2348bd11b99286d232506e449bb48b0e5b7d870dbec386e049636fa4b1a45e8ad8af446c57a236db0e1b1526ed8af446d661c36b00d9b5926cd8ac386d3496369a4b1b15870da06206d032136280adb15e88d8c9306cc61c36324c5b18680d9292c6c631b3630d09b18054d8a62a691194361bd15a94c52d7c32a6be00e35f80a9af9e88d4ac396a561c352990da94c6ed4a62b6a561c35aa4b1ad4c40d6a6206a57a235330e1a99258d4c63e6a661c356a4b1ab4654d5a63c6a649e35598a9a98c40d4c3306a819b3530079a9863cd4a3426917a2b490071a89264d42f446927a234fb0e1a49286d24c3869c4a13493d11a6926cd24c386984963493d11a51870d2803669419b34900ada48654d2204100192824c3d3d2624a0d10c496886243442539a20c9cd1034e6887a724c49419fc650d0ac3d67f7a23400ca9a01870d0232868061e33fbd1126189e930c4349892833d25399e987a930f5867662633bb0f19d9872930f4467062733831099c1870ce094e67061c24c4941959882cacf4466861c33424f59a0c84cd034266862032b0ca1999260ccac386564a0331a4c5959268cc292c65649a32f9939959268cb662865c1a032d8d39959260cb204065701432b812595929c9312506517a7328b139945258ca2942498928321252193989cc8431c64c498325b0e1908c80c929316424963210c61918050c8a04864432732118d9908c9c9312506387a731c3d118e189cc7092c6384a031d99398e0c84c7004263832124c3d1180d886c06f446314a131898f58c4684c62c426037a23168c718b8c62c5ac3860301a31581218a9286c06f4462549631280a189807cc4a94260302031180f188926ec06f4461b62130db0e186d284c3604061c01930da4d980d870c2e93661749630ba4b180cc86c066376037a2307b10983d870c1e93461032130798c580d898c1863060c310b01b0e1811284c0893660449630218d9810c54c0862060431030198a12624a0bb29486006272eca4c17f9870bb26405fc498aeca4b1764c9cbb26365d97a22f430e17a0c78bea9425e831e2f9a4d97a0c48be292c5e8312af418817a0018bda01c5ec01e2f58d097a066cbd032a5e81a02ec8cd9765e88bba33c5e44a12eea4b1774c54bba6205dd19a2ef8c95774628bba31c5d901a2ed004176809cbb234e4989282e53d3972989cb9492c5ca4a02e9993972869cb94f445cb6212e5a50972cc84b966205cb18a2e58c717286849312505944a42e3bd39651878b8893c5c47a22ca3139651884b28c3d5946262dfb0e165129cb2894259449eaca3d116dd280b72c385b73212dba4f1651898b6a92c5946202d898d16c8c60b6264e5943212ca25216a9278b566245ac19a2d598c16a869cb2893c5a81a12ca3d11655884b2a6305a31982d1b0e1655284b2a9365954962ca9909654c6cb2a6315954a02cd9881654684b2a336595198acaa501658628b2a31c59419b24c18a1640638b2234c590027a4c494156d882ab693058c61c2ada4c556d258ab694058831b2ada50161866cab6f4457c49aabe24b15f0c6aaf86345803152be18815f064aaf831457c18e2ad8cf15e8020af204e55b7a22b230e1590c78aea9425643122b9a4b1590c4aac86205641952b200a9591870aca92c5650182b598d9594c40aca31e56518a2b28065594010aca0105640202adb101579280abc93455f31a2af804157806cab601055c0152ad81392624a0a8632855861e2abbd1150d87aa86c385434a12a1990950de88a98c3854c49b2a624b1530c62a9862054c3142a198f1528638a9234e54318e2a38d0950d278a8831c54419b2a18135260c68a82f454c431b29fbd11311e88a7001c53c498a9c30e14e403ca7293053861c26224dd311e88a6a9314c4626298a5014c9260a6292d4c461c29625094b1258a5864252c4962623d114a4c40a526364c47a229230e1490c40a4833652419b26230e5425870a12c3851e00828f8c95479258a1262b50961c28d24b1468c54a1292c51731028b9881424656a12c385134962898c95425280a2032451018aa84a4b1428c6ca1462050a18f2850c51428628a1231c4c4194283bd113b58709da62450449627698953b4c409da32a4ed00e27fa4f13f80549dac384ee49627718813b86649dc92c4f631027b00793d86609dc6304f418f2770c513b8c609e20194ee01227780213b80209da0424c47a227318813998709ce3144e7004273804139806c988f444c549827118c138987098a9424c549b262a4c53152809ba92c4c531b26298c53152809b26204c519b26298c135806c98ac384c6192269009134925898c62a4c63102630cd931865498c3254c631a2658c5131805498c0254c631a263802131802098a02a4c402624c25012f12689826284bc31a25e98a12f863897a0584bc021a4c494126525893264e4997a225ab1092d4c4096a6344991942598d39265e8894cc384a64a12531909298c5294cc384aa49b25524b12a8c5094c6204a618e2538c512986389323284a000e25181012806389420104a002724c8cd1268c6093a03449a31424d8041268054932042498015800bd1097466092b250489620a448d21248c9c9123404901a72448d0123465091a34948902024500a122809291294325d19a2438c91219e8a868340484193241bd110d00389020484804a1a1a3d111e58708f233c47c32123c8cd11e86848f293543400e23b80f11d926e8da628473194239a4cd1b46488e292d46d61c2370c991b92588da9344347a222b30e1158c528acc384664962331881198c508ac62846419f22b24d118867a8acc38457314a2ba4b1174c408ba62845719422d8c7915c63a8ae31c45818a22b8cf1158c848689344541a1a1a30e112d87089c62044e3182278cd9138c5089631c44c19b2258d090d188088c33444649a2238ca111867e86893444031422098a1108678882640440021a1a31010d526887a34c43531821d81010e806886a93443631421b81010d805086a03f4344a112ec9410b40388620484307a7216a5010b929c85a93725d61c21224dd091e8884e33c428321213a4d909187084a92c42449612e8c95089e88810348420321a043d1107467c83a642408315a0430e1060c6c8306204183102040d0d02125882832a41419ea0418ad02cc4082262040b49620618a9030c4081832a40c18f2058cf1020c8081204340832112ebd10e9588674af4440219e201a50900988474af4440061c1d28d20ff928674af443f44961fa0cf8fd067a7e892c3f51951fa8ca4fd46287ea33c3f44a11d28cf0fc926e74af443e619e1f7b108f998707cc3323e61989f330e0f9c66c7ce3353e718a1f38cc0f9926c74ac383e149b1f0a4b0f8467a7c292c3a57a21e824d4f418707b492c3da1981ed98d8f692687a092c3d031a1ea98a0f586487aa62a3d03141e99880f40c507a23423d03211d28cace95e8878cc423c661c1e324d0f2928478c9343c81a11e30cd8f1864a74ac383a749b9d3b0e0f0466c7829363a761c1dfa4b0e9d87076e6293b74961dc9880ee46547726283b73101db98d8e9d87075e6363af3149d7a4b0ec4c407626283af3101d78cd8e9d8707509363a84961d418d8ea06507523363a81951d38c90e9405674a62a25d9281cea504e7525873a64039e31a1cf8c90e78c5473a34325d1941cdbd14e2d28273032a3987a21c5990ce2cc56716c383933101c99880e2de8871892c38c31f1c624f0e38c5471862038c18f1c58d089764a06f2c483887a71bcb0f0e19e886f2c3d3793261c1b0e0de588070294e3794a11bc8d20df8c9c6f233c37c3211bc8d38de46846f232b25d7a2199b10cccde886e493d37231e1b98d08dc9884666f4436d4989b6b0e0db92606dac383334a1999a4dcccde886d0642368498999b130d8d2806ca9303631a61b1a4b4ccd8706b494235a49b1ad24b0d68c846b463435b19a1ad8d08d69258666f4434949a9a4b0e0d492586a46313521981a98cd8d492686926243504961a498d0d38c4a69262834c3101a498a0d286846926423337a219f18f0d1928467c62434449619f18f4cf927868033434031299f1880cf8684666f4433431e19db108cd187066894233431899a1880cd0c6866a34233419b1998ca8975e9a634f4431a4a698d24d0cb928463492c31a32718d30e0c9cc506526363273101939930c69e9864833c32432118d2530c8464864262a31a62618f0d30c7868463464c31b1a618d8ca8c6862a4bac432e21a118bb104b898705c46432e261c1890d08c48c825c4f4c30f32618798dcb89882608c383043209821900c28c5260863530731018398a0c1063860a33630431b1713130c08c565c49412fc49617e1904bf0c545f86202fc31017124d4bd52585ea3352f518e17b8ca8bd46285ea3422e2621177b0e0bbc6825de3362ef18a1778cd8b898825c6c382e34a0971a4d8b8d2585c66422e331b17198a8b8cc405c66282e419b1718c78b886284bb2502d74a096ba4b0b5cc805b66342dc19216d98a8b5c6545aec4c2d818a16b810c975e8a562f442b14a1958a4dcac58705a092c2d0496158bd10b098705843302cc49b16124b0b08c845843252c261c16224b0b10c6c58832a2c419216100a8b08c5456232b2b17a215d24c0af98705749312ba49615d0cd8ae865456264c2b818a958b0e0ac8c825646202b21a11590c78ac862856204125d92812f3120ab9e9c4bcc3c2ac7a212f30f49798704bcc402a431215380d0a9403854a0482a44a712f25089786385423482a032712f0c70a7867853a64225e7a21443108a2187051033c2984a11440cc0a5926c51092c2883189441880a2064a510c3828949b144a4b0a24c4a5126202893141458cd8a2465451232428831412f0c70a1869c4bc31c2841a112f1930a0463850231425e18e13f81389786484fa62827c02692f3d109952604f2c38265498932a4b0994c6c4ca0102740181398cd89958704d692c26b31513598809ac64a4d631426b00c9358c709940204d20362651a013300409980104ca04c25e31a12f98a09800384c201826018e12f81089780564ba0110017a78863d344300824ae03625802012bbd284318904aaf4410c4a78860100949e9449ec482507a2127a5344324b049095824801a12480709240204920482484a18863d348b9e8845c94d22e4a6121a4d48b928248092c24049a11718a08f8c8445cf4823a49e11d98a08e868445c62823618e11b8cd08d808445c93422f01411798a08c803845e62823000811780f88b9284218f5822c49b886313488c068452c4a2234a4113b0e088d29a446936223496111a4b0431e9a436f4421b32690d990886cc4043633421c02110d9908431e9a4160402187a5105b120859e88416c4d20b621105b0e082d29a41694220b49b105a4b082d26841a64220b01510598a8431e9a3e80402087a50fa2520819e883e864d1f43210fa18807d18823f0c381f84a08fc24b07e06823f03361f81950fc0c507e00503f20361f819a0fa0c787d00503ea0421f41a10863d347740803e2f4a1dd6240f7bd1077589a3bac421dd61c0eea534775e903d00281e84a50eebd207992843ba9361dd7a40f1a4b07752683c26421dd1a10ee8cd87740543ba32a10c7ac0ed0d00768086218c4e1c83268e41930758c6a3906201c819a0e98c78720084390c381cc1a08e60cd87306283980121cc01a0e418d072466839201e1c80210863d1070529a38292c1c13150e08d0870465438204110c61c8cdb1206f8c86336c3e1bc3208cd99306e8c6e336c4c1b83158cd99046d4c4036a62019b4a08d724b06b8c8235c62a1ae3100d70cd86b863c336c3e1a561c0d2a4b06958783523411a518a0d28cc069802434a03619b4a08ce24b0670c7c338c3c1a031b0ce18a8670c4033802a19c00f0cd81004312b032a6281953260cb0c7065809832a02b10c7a68b7bd285bd890322f4416f6268b7a4f06398842de01c18c4980c5b0e05bd2622de64e16f49a0c399085bcc6c2de34216f19b0b7b1045e187c2f093c18061c0bc25045e126c2f092c17831b0bc18a85e0c402f032517818e0b780d05d40202ea04216f0080b980d85bcc602e00101700150b780a8431e9a2a804016c7a50aa31205a9e882a894d15449a0b3a5085512582a833c1643210aa0c90588c542a83421541950aa01085500822a86411583100ac006056863c2b001e1580200aa00605586382aa02a154008886310c43587c21a93e15061c086990c434c6e21ac381433148a19880528c5028631c14618e0a380c051866c28631c14401b0a198d8434c5621a93e13d49609e98a84f4c4027a62010d61c09a8cd84d462826a03113518a09b00484d806026a33610d61f08f30e047926c23c92c11e01809798d847804825a62a11e31008f18a04a866c23c01911e49908fa4b047cc5423e62011f18e0918ca847c63824202a11f00f08f806047863c21a03710d18a08d004846806c21a01f10d61f08730e043926c21c6241144960871894438c5022233610e01b08700a843803c21a01010c004800b10c00987c00493e10861c001310440587c20294810349e081b0e04052822026430027a707a8d003f40801faf4a0f57a207aa4d43d58781f264e0f51a107a80d03d80841ea6370026218603d303c06681e00340f061f86030e43018701806430c031b86030e03952581ca6420e519b07280a039806c1ca6290c031b86c25003806381c001c0e031986c18ac3606381b801c0dc31386c18843612581b26200d831406030e033927c19c92c0ce18e86724b033cc4019e3320cf18a0678c7033866c180c3e0c161c060a4b030463a18292c0c4319062188031062818802a0c418e06080403080541820360c031b0013d282e5e88172c4e0b962105c98d02e8c8417262b0024a1855a4f82acc7c16a92c0ab32185598ac2ad87015e3360af01b05798a82ad27c15892c0ac310055988000988613cc3809e1a184f0cdc27802014ac380a419b04f0c7c27925813e32a09f18a04f8c5027866c004c4307061f03824f82698700e094307049b83830e0250c6c12803609449b03830f824587012292c07032183818dc1c187011862008c31b03818ac1c187c10cc3808649b04324b0218c540e093e08149604098a8204c4010262007061f038b0e01c4c520e292c07931003c8ca81e40540f26280713100388ca01d863c0e231c07418a0388c701c806c0e233607018f001310c11866a0dac3e04631f035b0e011868608c33704661c0338cd811863e08c93e0614960308ca81846280c231404649b82724b0138c6e09c62004e01b82700ac1392580b202a04e00f82724b015803c09c01304e3100278c5013c03c09e01204f004027802013805008cc3e04761c02398d811cc4008e31e04718a023804811806c004c4300361f001a4f810987000694300349b801b0e00f0c6c07803603c49b001b0f80e587007292c003321801b0f80cd87006693603331b01998f800cc6e006c3e02e61c01718800b8c6c006c3e02a61c01524d80a8c54006c3e02549f012a4b0094c5404a62000361c00a18a405125803c62001e19500f00a8078c5002862001431400d8cf805065003231e01418e00b8c5005063802a03601419b001b0e0034c6c01a62000d19f0068c7803462801a03600361f00230e001126c00892c00431b0020cd801065000a036004015001807800801000203f000 i
def s15Tags := dagTraceTags s15Mask 54 (dagTagBases s15StockWords 0x3fe00387c01f00000001e0fc03e00000007ffe00000000000007ffc01f8000000000fffff 0x994a25293b0843961019405248c4e8c82324c512801cde212089210021118d810c0088432109038e7 54) 10 s15Data
def s15States := dagTrace s15Mask s15StockWords 10 s15Data
def s15Move0Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be709398d5a909398a320820 5 i.val)
def s15Move0Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be709398d5a909398a320820 5 i.val)
def s15MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := [([([(0x114ce7, 0), (0x1108, 1), (0x20000, 2), (0x8000, 3)], [(0x2210, 1), (0x80000, 2), (0x40000, 3)])], s15Move0Map, s15Move0Inverse)]
def s15Moves := dagMoves s15MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Autos : DagMovesOK s15Mask s15Goal 21 s15Moves := dagMovesOfCheck (by decide +kernel)
def s15Check := dagCheckNode s15Mask s15Goal s15Chart (dagKnownCloses s15Goal s15Cuts) 2658 s15States s15Moves s15Links s15Sample s15Tags
def s15RootAt (token : Nat) : Bool :=
  let s := rootState s15StockWords 10 token
  !dagAllowedRoot s15Witnesses s.2.1 || dagLocal s15Mask s15Goal s15Chart (dagKnownCloses s15Goal s15Cuts) s ||
  dagRef 2658 s15States s15Moves s15Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15RootBlock0 : treeBlock 0 64 s15RootAt = true := by decide +kernel
theorem s15Roots : dagCheckRoots s15Mask s15Goal s15Chart (dagKnownCloses s15Goal s15Cuts) s15Witnesses (dagRef 2658 s15States s15Moves s15Links 0) s15StockWords 10 = true := s15RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block0 : treeBlock 0 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block16 : treeBlock 16 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block32 : treeBlock 32 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block48 : treeBlock 48 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block64 : treeBlock 64 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block80 : treeBlock 80 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block96 : treeBlock 96 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block112 : treeBlock 112 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block128 : treeBlock 128 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block144 : treeBlock 144 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block160 : treeBlock 160 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block176 : treeBlock 176 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block192 : treeBlock 192 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block208 : treeBlock 208 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block224 : treeBlock 224 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block240 : treeBlock 240 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block256 : treeBlock 256 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block272 : treeBlock 272 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block288 : treeBlock 288 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block304 : treeBlock 304 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block320 : treeBlock 320 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block336 : treeBlock 336 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block352 : treeBlock 352 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block368 : treeBlock 368 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block384 : treeBlock 384 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block400 : treeBlock 400 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block416 : treeBlock 416 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block432 : treeBlock 432 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block448 : treeBlock 448 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block464 : treeBlock 464 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block480 : treeBlock 480 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block496 : treeBlock 496 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block512 : treeBlock 512 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block528 : treeBlock 528 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block544 : treeBlock 544 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block560 : treeBlock 560 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block576 : treeBlock 576 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block592 : treeBlock 592 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block608 : treeBlock 608 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block624 : treeBlock 624 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block640 : treeBlock 640 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block656 : treeBlock 656 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block672 : treeBlock 672 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block688 : treeBlock 688 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block704 : treeBlock 704 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block720 : treeBlock 720 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block736 : treeBlock 736 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block752 : treeBlock 752 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block768 : treeBlock 768 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block784 : treeBlock 784 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block800 : treeBlock 800 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block816 : treeBlock 816 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block832 : treeBlock 832 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block848 : treeBlock 848 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block864 : treeBlock 864 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block880 : treeBlock 880 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block896 : treeBlock 896 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block912 : treeBlock 912 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block928 : treeBlock 928 14 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block942 : treeBlock 942 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block958 : treeBlock 958 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block974 : treeBlock 974 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block990 : treeBlock 990 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1006 : treeBlock 1006 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1022 : treeBlock 1022 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1038 : treeBlock 1038 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1054 : treeBlock 1054 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1070 : treeBlock 1070 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1086 : treeBlock 1086 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1102 : treeBlock 1102 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1118 : treeBlock 1118 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1134 : treeBlock 1134 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1150 : treeBlock 1150 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1166 : treeBlock 1166 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1182 : treeBlock 1182 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1198 : treeBlock 1198 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1214 : treeBlock 1214 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1230 : treeBlock 1230 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1246 : treeBlock 1246 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1262 : treeBlock 1262 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1278 : treeBlock 1278 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1294 : treeBlock 1294 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1310 : treeBlock 1310 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1326 : treeBlock 1326 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1342 : treeBlock 1342 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1358 : treeBlock 1358 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1374 : treeBlock 1374 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1390 : treeBlock 1390 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1406 : treeBlock 1406 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1422 : treeBlock 1422 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1438 : treeBlock 1438 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1454 : treeBlock 1454 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1470 : treeBlock 1470 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1486 : treeBlock 1486 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1502 : treeBlock 1502 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1518 : treeBlock 1518 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1534 : treeBlock 1534 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1550 : treeBlock 1550 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1566 : treeBlock 1566 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1582 : treeBlock 1582 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1598 : treeBlock 1598 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1614 : treeBlock 1614 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1630 : treeBlock 1630 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1646 : treeBlock 1646 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1662 : treeBlock 1662 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1678 : treeBlock 1678 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1694 : treeBlock 1694 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1710 : treeBlock 1710 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1726 : treeBlock 1726 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1742 : treeBlock 1742 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1758 : treeBlock 1758 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1774 : treeBlock 1774 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1790 : treeBlock 1790 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1806 : treeBlock 1806 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1822 : treeBlock 1822 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1838 : treeBlock 1838 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1854 : treeBlock 1854 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1870 : treeBlock 1870 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1886 : treeBlock 1886 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1902 : treeBlock 1902 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1918 : treeBlock 1918 2 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1920 : treeBlock 1920 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1936 : treeBlock 1936 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1952 : treeBlock 1952 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1968 : treeBlock 1968 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block1984 : treeBlock 1984 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2000 : treeBlock 2000 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2016 : treeBlock 2016 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2032 : treeBlock 2032 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2048 : treeBlock 2048 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2064 : treeBlock 2064 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2080 : treeBlock 2080 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2096 : treeBlock 2096 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2112 : treeBlock 2112 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2128 : treeBlock 2128 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2144 : treeBlock 2144 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2160 : treeBlock 2160 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2176 : treeBlock 2176 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2192 : treeBlock 2192 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2208 : treeBlock 2208 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2224 : treeBlock 2224 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2240 : treeBlock 2240 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2256 : treeBlock 2256 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2272 : treeBlock 2272 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2288 : treeBlock 2288 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2304 : treeBlock 2304 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2320 : treeBlock 2320 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2336 : treeBlock 2336 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2352 : treeBlock 2352 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2368 : treeBlock 2368 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2384 : treeBlock 2384 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2400 : treeBlock 2400 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2416 : treeBlock 2416 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2432 : treeBlock 2432 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2448 : treeBlock 2448 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2464 : treeBlock 2464 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2480 : treeBlock 2480 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2496 : treeBlock 2496 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2512 : treeBlock 2512 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2528 : treeBlock 2528 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2544 : treeBlock 2544 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2560 : treeBlock 2560 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2576 : treeBlock 2576 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2592 : treeBlock 2592 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2608 : treeBlock 2608 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2624 : treeBlock 2624 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2640 : treeBlock 2640 16 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block2656 : treeBlock 2656 2 s15Check = true := by decide +kernel
theorem s15Verified : treeBlock 0 2658 s15Check = true := (@treeBlock_merge 0 1342 1316 s15Check (@treeBlock_merge 0 672 670 s15Check (@treeBlock_merge 0 336 336 s15Check (@treeBlock_merge 0 160 176 s15Check (@treeBlock_merge 0 80 80 s15Check (@treeBlock_merge 0 32 48 s15Check (@treeBlock_merge 0 16 16 s15Check s15Block0 s15Block16) (@treeBlock_merge 32 16 32 s15Check s15Block32 (@treeBlock_merge 48 16 16 s15Check s15Block48 s15Block64))) (@treeBlock_merge 80 32 48 s15Check (@treeBlock_merge 80 16 16 s15Check s15Block80 s15Block96) (@treeBlock_merge 112 16 32 s15Check s15Block112 (@treeBlock_merge 128 16 16 s15Check s15Block128 s15Block144)))) (@treeBlock_merge 160 80 96 s15Check (@treeBlock_merge 160 32 48 s15Check (@treeBlock_merge 160 16 16 s15Check s15Block160 s15Block176) (@treeBlock_merge 192 16 32 s15Check s15Block192 (@treeBlock_merge 208 16 16 s15Check s15Block208 s15Block224))) (@treeBlock_merge 240 48 48 s15Check (@treeBlock_merge 240 16 32 s15Check s15Block240 (@treeBlock_merge 256 16 16 s15Check s15Block256 s15Block272)) (@treeBlock_merge 288 16 32 s15Check s15Block288 (@treeBlock_merge 304 16 16 s15Check s15Block304 s15Block320))))) (@treeBlock_merge 336 160 176 s15Check (@treeBlock_merge 336 80 80 s15Check (@treeBlock_merge 336 32 48 s15Check (@treeBlock_merge 336 16 16 s15Check s15Block336 s15Block352) (@treeBlock_merge 368 16 32 s15Check s15Block368 (@treeBlock_merge 384 16 16 s15Check s15Block384 s15Block400))) (@treeBlock_merge 416 32 48 s15Check (@treeBlock_merge 416 16 16 s15Check s15Block416 s15Block432) (@treeBlock_merge 448 16 32 s15Check s15Block448 (@treeBlock_merge 464 16 16 s15Check s15Block464 s15Block480)))) (@treeBlock_merge 496 80 96 s15Check (@treeBlock_merge 496 32 48 s15Check (@treeBlock_merge 496 16 16 s15Check s15Block496 s15Block512) (@treeBlock_merge 528 16 32 s15Check s15Block528 (@treeBlock_merge 544 16 16 s15Check s15Block544 s15Block560))) (@treeBlock_merge 576 48 48 s15Check (@treeBlock_merge 576 16 32 s15Check s15Block576 (@treeBlock_merge 592 16 16 s15Check s15Block592 s15Block608)) (@treeBlock_merge 624 16 32 s15Check s15Block624 (@treeBlock_merge 640 16 16 s15Check s15Block640 s15Block656)))))) (@treeBlock_merge 672 334 336 s15Check (@treeBlock_merge 672 160 174 s15Check (@treeBlock_merge 672 80 80 s15Check (@treeBlock_merge 672 32 48 s15Check (@treeBlock_merge 672 16 16 s15Check s15Block672 s15Block688) (@treeBlock_merge 704 16 32 s15Check s15Block704 (@treeBlock_merge 720 16 16 s15Check s15Block720 s15Block736))) (@treeBlock_merge 752 32 48 s15Check (@treeBlock_merge 752 16 16 s15Check s15Block752 s15Block768) (@treeBlock_merge 784 16 32 s15Check s15Block784 (@treeBlock_merge 800 16 16 s15Check s15Block800 s15Block816)))) (@treeBlock_merge 832 80 94 s15Check (@treeBlock_merge 832 32 48 s15Check (@treeBlock_merge 832 16 16 s15Check s15Block832 s15Block848) (@treeBlock_merge 864 16 32 s15Check s15Block864 (@treeBlock_merge 880 16 16 s15Check s15Block880 s15Block896))) (@treeBlock_merge 912 46 48 s15Check (@treeBlock_merge 912 16 30 s15Check s15Block912 (@treeBlock_merge 928 14 16 s15Check s15Block928 s15Block942)) (@treeBlock_merge 958 16 32 s15Check s15Block958 (@treeBlock_merge 974 16 16 s15Check s15Block974 s15Block990))))) (@treeBlock_merge 1006 160 176 s15Check (@treeBlock_merge 1006 80 80 s15Check (@treeBlock_merge 1006 32 48 s15Check (@treeBlock_merge 1006 16 16 s15Check s15Block1006 s15Block1022) (@treeBlock_merge 1038 16 32 s15Check s15Block1038 (@treeBlock_merge 1054 16 16 s15Check s15Block1054 s15Block1070))) (@treeBlock_merge 1086 32 48 s15Check (@treeBlock_merge 1086 16 16 s15Check s15Block1086 s15Block1102) (@treeBlock_merge 1118 16 32 s15Check s15Block1118 (@treeBlock_merge 1134 16 16 s15Check s15Block1134 s15Block1150)))) (@treeBlock_merge 1166 80 96 s15Check (@treeBlock_merge 1166 32 48 s15Check (@treeBlock_merge 1166 16 16 s15Check s15Block1166 s15Block1182) (@treeBlock_merge 1198 16 32 s15Check s15Block1198 (@treeBlock_merge 1214 16 16 s15Check s15Block1214 s15Block1230))) (@treeBlock_merge 1246 48 48 s15Check (@treeBlock_merge 1246 16 32 s15Check s15Block1246 (@treeBlock_merge 1262 16 16 s15Check s15Block1262 s15Block1278)) (@treeBlock_merge 1294 16 32 s15Check s15Block1294 (@treeBlock_merge 1310 16 16 s15Check s15Block1310 s15Block1326))))))) (@treeBlock_merge 1342 658 658 s15Check (@treeBlock_merge 1342 336 322 s15Check (@treeBlock_merge 1342 160 176 s15Check (@treeBlock_merge 1342 80 80 s15Check (@treeBlock_merge 1342 32 48 s15Check (@treeBlock_merge 1342 16 16 s15Check s15Block1342 s15Block1358) (@treeBlock_merge 1374 16 32 s15Check s15Block1374 (@treeBlock_merge 1390 16 16 s15Check s15Block1390 s15Block1406))) (@treeBlock_merge 1422 32 48 s15Check (@treeBlock_merge 1422 16 16 s15Check s15Block1422 s15Block1438) (@treeBlock_merge 1454 16 32 s15Check s15Block1454 (@treeBlock_merge 1470 16 16 s15Check s15Block1470 s15Block1486)))) (@treeBlock_merge 1502 80 96 s15Check (@treeBlock_merge 1502 32 48 s15Check (@treeBlock_merge 1502 16 16 s15Check s15Block1502 s15Block1518) (@treeBlock_merge 1534 16 32 s15Check s15Block1534 (@treeBlock_merge 1550 16 16 s15Check s15Block1550 s15Block1566))) (@treeBlock_merge 1582 48 48 s15Check (@treeBlock_merge 1582 16 32 s15Check s15Block1582 (@treeBlock_merge 1598 16 16 s15Check s15Block1598 s15Block1614)) (@treeBlock_merge 1630 16 32 s15Check s15Block1630 (@treeBlock_merge 1646 16 16 s15Check s15Block1646 s15Block1662))))) (@treeBlock_merge 1678 160 162 s15Check (@treeBlock_merge 1678 80 80 s15Check (@treeBlock_merge 1678 32 48 s15Check (@treeBlock_merge 1678 16 16 s15Check s15Block1678 s15Block1694) (@treeBlock_merge 1710 16 32 s15Check s15Block1710 (@treeBlock_merge 1726 16 16 s15Check s15Block1726 s15Block1742))) (@treeBlock_merge 1758 32 48 s15Check (@treeBlock_merge 1758 16 16 s15Check s15Block1758 s15Block1774) (@treeBlock_merge 1790 16 32 s15Check s15Block1790 (@treeBlock_merge 1806 16 16 s15Check s15Block1806 s15Block1822)))) (@treeBlock_merge 1838 80 82 s15Check (@treeBlock_merge 1838 32 48 s15Check (@treeBlock_merge 1838 16 16 s15Check s15Block1838 s15Block1854) (@treeBlock_merge 1870 16 32 s15Check s15Block1870 (@treeBlock_merge 1886 16 16 s15Check s15Block1886 s15Block1902))) (@treeBlock_merge 1918 34 48 s15Check (@treeBlock_merge 1918 2 32 s15Check s15Block1918 (@treeBlock_merge 1920 16 16 s15Check s15Block1920 s15Block1936)) (@treeBlock_merge 1952 16 32 s15Check s15Block1952 (@treeBlock_merge 1968 16 16 s15Check s15Block1968 s15Block1984)))))) (@treeBlock_merge 2000 336 322 s15Check (@treeBlock_merge 2000 160 176 s15Check (@treeBlock_merge 2000 80 80 s15Check (@treeBlock_merge 2000 32 48 s15Check (@treeBlock_merge 2000 16 16 s15Check s15Block2000 s15Block2016) (@treeBlock_merge 2032 16 32 s15Check s15Block2032 (@treeBlock_merge 2048 16 16 s15Check s15Block2048 s15Block2064))) (@treeBlock_merge 2080 32 48 s15Check (@treeBlock_merge 2080 16 16 s15Check s15Block2080 s15Block2096) (@treeBlock_merge 2112 16 32 s15Check s15Block2112 (@treeBlock_merge 2128 16 16 s15Check s15Block2128 s15Block2144)))) (@treeBlock_merge 2160 80 96 s15Check (@treeBlock_merge 2160 32 48 s15Check (@treeBlock_merge 2160 16 16 s15Check s15Block2160 s15Block2176) (@treeBlock_merge 2192 16 32 s15Check s15Block2192 (@treeBlock_merge 2208 16 16 s15Check s15Block2208 s15Block2224))) (@treeBlock_merge 2240 48 48 s15Check (@treeBlock_merge 2240 16 32 s15Check s15Block2240 (@treeBlock_merge 2256 16 16 s15Check s15Block2256 s15Block2272)) (@treeBlock_merge 2288 16 32 s15Check s15Block2288 (@treeBlock_merge 2304 16 16 s15Check s15Block2304 s15Block2320))))) (@treeBlock_merge 2336 160 162 s15Check (@treeBlock_merge 2336 80 80 s15Check (@treeBlock_merge 2336 32 48 s15Check (@treeBlock_merge 2336 16 16 s15Check s15Block2336 s15Block2352) (@treeBlock_merge 2368 16 32 s15Check s15Block2368 (@treeBlock_merge 2384 16 16 s15Check s15Block2384 s15Block2400))) (@treeBlock_merge 2416 32 48 s15Check (@treeBlock_merge 2416 16 16 s15Check s15Block2416 s15Block2432) (@treeBlock_merge 2448 16 32 s15Check s15Block2448 (@treeBlock_merge 2464 16 16 s15Check s15Block2464 s15Block2480)))) (@treeBlock_merge 2496 80 82 s15Check (@treeBlock_merge 2496 32 48 s15Check (@treeBlock_merge 2496 16 16 s15Check s15Block2496 s15Block2512) (@treeBlock_merge 2528 16 32 s15Check s15Block2528 (@treeBlock_merge 2544 16 16 s15Check s15Block2544 s15Block2560))) (@treeBlock_merge 2576 48 34 s15Check (@treeBlock_merge 2576 16 32 s15Check s15Block2576 (@treeBlock_merge 2592 16 16 s15Check s15Block2592 s15Block2608)) (@treeBlock_merge 2624 16 18 s15Check s15Block2624 (@treeBlock_merge 2640 16 2 s15Check s15Block2640 s15Block2656))))))))
theorem s15Blocks : treeBlock 0 2658 s15Check = true := s15Verified
theorem s15Known : Known s15Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s5Stock) s4Stock) s3Stock) s2Stock) s1Stock) s0Stock) s9Stock) s8Stock) s7Stock) s6Stock) s13Stock) s12Stock) s11Stock) s10Stock) s14Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : Lower s15Mask s15StockWords s15Goal 11 := by
  apply lowerDag _ _ _ _ s15Autos _ _ _ s15Known _ s15Roots s15Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s15StockWords; decide +kernel
  · decide +kernel
  · simp only [s15Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end PEqualNP.Outside.L_meta_60728

open PEqualNP.Outside.L_meta_60728 in
theorem PEqualNP.Outside.L_meta_60728 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270648995 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  rintro ⟨C, fan, size, eval⟩
  let pair (r : Fin 21) : Fin 6 × Fin 6 := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 5)].getD r.val (0, 0)
  let raw : List (BitVec 21) := [0x3f, 0x7c2, 0x7884, 0x39108, 0xd2210, 0x1a4420]
  let goal : BitVec 21 := 0x4bb63
  let stock : List Nat := [0x3f, 0x7c2, 0x7884, 0x39108, 0xd2210, 0x1a4420]
  have checked : Lower (fullMask 21) (stock) goal.toNat (10 + 1) :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s15Stock
  have root := promiseLowerStock (raw := raw.map BitVec.toNat) (by decide +kernel) checked
  refine twolitLower pair raw goal 270648995 ?_ ?_ root C fan size eval
  · decide +kernel
  · decide +kernel

