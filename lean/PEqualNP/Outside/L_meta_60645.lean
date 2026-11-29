import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60645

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
def sGoal : Nat := 0x1b9d
def s0Mask : Nat := 0x814b
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [0, 1, 3]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0StockWords, 4, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 15, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s0Sample : (Nat × Nat) := (0x1e08078000200, 3)
def s0Witnesses := unpackWitnesses s0StockWords [266255, 1551, 528390]
def s0Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x1 0x7 2 1 3 1 1 1
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 1 4 0xe i
def s0Tags := dagTraceTags s0Mask 3 (dagTagBases s0StockWords 0x123 0x189 3) 3 s0Data
def s0States := dagTrace s0Mask s0StockWords 3 s0Data
def s0MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s0Moves := dagMoves s0MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Autos : DagMovesOK s0Mask s0Goal 21 s0Moves := dagMovesOfCheck (by decide +kernel)
def s0Check := dagCheckNode s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) 1 s0States s0Moves s0Links s0Sample s0Tags
def s0RootAt (token : Nat) : Bool :=
  let s := rootState s0StockWords 3 token
  !dagAllowedRoot s0Witnesses s.2.1 || dagLocal s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s ||
  dagRef 1 s0States s0Moves s0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RootBlock0 : treeBlock 0 8 s0RootAt = true := by decide +kernel
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 1 s0States s0Moves s0Links 0) s0StockWords 3 = true := s0RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block0 : treeBlock 0 1 s0Check = true := by decide +kernel
theorem s0Blocks : treeBlock 0 1 s0Check = true := s0Block0
theorem s0Known : Known s0Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Stock : Lower s0Mask s0StockWords s0Goal 4 := by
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
def s1Mask : Nat := 0x40253
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [0, 1, 4]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 4, s1Goal)
def s1Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149c60f939ac5a909398a320820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 4 := by
  apply lowerRelabelMasked s1Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s2Mask : Nat := 0x42ac0
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [1, 2, 4]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 4, s2Goal)
def s2Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149c60f3398a414891c841381ab 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 4 := by
  apply lowerRelabelMasked s2Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s3Mask : Nat := 0x99cf
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [0, 1, 2, 3]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 5, s3Goal)
def s3Witnesses := unpackWitnesses s3StockWords [266255, 1551, 530447, 790534]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 5 := by
  apply essentialLift (witnesses := s3Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s4Mask : Nat := 0x42ad7
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [0, 1, 2, 4]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4StockWords, 6, s4Goal)
def s4Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact, s2Fact]
def s4Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 11, 9, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 13, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s4Sample : (Nat × Nat) := (0x1a0b090240c090301c0207090100200, 7)
def s4Witnesses := unpackWitnesses s4StockWords [266770, 2066, 527878, 792077]
def s4Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x31000a40301 0x601c3328592c462a23141012000f 6 3 12 3 1 3
def s4Data : (Nat → Nat × Nat) := fun i => decodeNode 3 15 0x39a4b0b151328662840488078 i
def s4Tags := dagTraceTags s4Mask 7 (dagTagBases s4StockWords 0x6531e03 0xc500e85 7) 5 s4Data
def s4States := dagTrace s4Mask s4StockWords 5 s4Data
def s4MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s4Moves := dagMoves s4MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Autos : DagMovesOK s4Mask s4Goal 21 s4Moves := dagMovesOfCheck (by decide +kernel)
def s4Check := dagCheckNode s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) 7 s4States s4Moves s4Links s4Sample s4Tags
def s4RootAt (token : Nat) : Bool :=
  let s := rootState s4StockWords 5 token
  !dagAllowedRoot s4Witnesses s.2.1 || dagLocal s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) s ||
  dagRef 7 s4States s4Moves s4Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4RootBlock0 : treeBlock 0 16 s4RootAt = true := by decide +kernel
theorem s4Roots : dagCheckRoots s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) s4Witnesses (dagRef 7 s4States s4Moves s4Links 0) s4StockWords 5 = true := s4RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block0 : treeBlock 0 7 s4Check = true := by decide +kernel
theorem s4Blocks : treeBlock 0 7 s4Check = true := s4Block0
theorem s4Known : Known s4Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s2Stock) s1Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4StockWords s4Goal 6 := by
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
    rcases h with rfl | rfl <;> decide +kernel
def s5Mask : Nat := 0x5835b
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [0, 1, 3, 4]
def s5Fact : (Nat × List Nat × Nat × Nat) := (s5Mask, s5StockWords, 5, s5Goal)
def s5Witnesses := unpackWitnesses s5StockWords [266770, 2066, 528390, 791046]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5StockWords s5Goal 5 := by
  apply essentialLift (witnesses := s5Witnesses) (cut := s1Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s1StockWords) (by decide +kernel)
  · exact s1Stock
  · decide +kernel
def s6Mask : Nat := 0x5bbc0
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [1, 2, 3, 4]
def s6Fact : (Nat × List Nat × Nat × Nat) := (s6Mask, s6StockWords, 5, s6Goal)
def s6Witnesses := unpackWitnesses s6StockWords [268303, 4626, 528390, 792077]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6StockWords s6Goal 5 := by
  apply essentialLift (witnesses := s6Witnesses) (cut := s2Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s2StockWords) (by decide +kernel)
  · exact s2Stock
  · decide +kernel
def s7Mask : Nat := 0x104ce7
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [0, 1, 2, 5]
def s7Fact : (Nat × List Nat × Nat × Nat) := (s7Mask, s7StockWords, 4, s7Goal)
def s7Cuts : List (Nat × List Nat × Nat × Nat) := []
def s7Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 10, 14, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s7Sample : (Nat × Nat) := (0xa02c0c0b0701c0200, 4)
def s7Witnesses := unpackWitnesses s7StockWords [262145, 792078, 527878]
def s7Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x1 0xe 2 1 4 1 1 1
def s7Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x1c i
def s7Tags := dagTraceTags s7Mask 4 (dagTagBases s7StockWords 0xe21 0xa251 4) 3 s7Data
def s7States := dagTrace s7Mask s7StockWords 3 s7Data
def s7MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s7Moves := dagMoves s7MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Autos : DagMovesOK s7Mask s7Goal 21 s7Moves := dagMovesOfCheck (by decide +kernel)
def s7Check := dagCheckNode s7Mask s7Goal s7Chart (dagKnownCloses s7Goal s7Cuts) 1 s7States s7Moves s7Links s7Sample s7Tags
def s7RootAt (token : Nat) : Bool :=
  let s := rootState s7StockWords 3 token
  !dagAllowedRoot s7Witnesses s.2.1 || dagLocal s7Mask s7Goal s7Chart (dagKnownCloses s7Goal s7Cuts) s ||
  dagRef 1 s7States s7Moves s7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7RootBlock0 : treeBlock 0 16 s7RootAt = true := by decide +kernel
theorem s7Roots : dagCheckRoots s7Mask s7Goal s7Chart (dagKnownCloses s7Goal s7Cuts) s7Witnesses (dagRef 1 s7States s7Moves s7Links 0) s7StockWords 3 = true := s7RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Block0 : treeBlock 0 1 s7Check = true := by decide +kernel
theorem s7Blocks : treeBlock 0 1 s7Check = true := s7Block0
theorem s7Known : Known s7Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7StockWords s7Goal 4 := by
  apply lowerDag _ _ _ _ s7Autos _ _ _ s7Known _ s7Roots s7Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s7StockWords; decide +kernel
  · decide +kernel
  · simp only [s7Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s8Mask : Nat := 0x12856b
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [0, 1, 3, 5]
def s8Fact : (Nat × List Nat × Nat × Nat) := (s8Mask, s8StockWords, 5, s8Goal)
def s8Witnesses := unpackWitnesses s8StockWords [266255, 786437, 1551, 528390]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8StockWords s8Goal 5 := by
  apply essentialLift (witnesses := s8Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s9Mask : Nat := 0x1c0673
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [0, 1, 4, 5]
def s9Fact : (Nat × List Nat × Nat × Nat) := (s9Mask, s9StockWords, 5, s9Goal)
def s9Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148c26f939ac5a909398a320820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 5 := by
  apply lowerRelabelMasked s9Rows s8Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s10Mask : Nat := 0x1c6835
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [0, 2, 4, 5]
def s10Fact : (Nat × List Nat × Nat × Nat) := (s10Mask, s10StockWords, 4, s10Goal)
def s10Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148c1ec5152804ce6249c3089ab 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 4 := by
  apply lowerRelabelMasked s10Rows s7Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s11Mask : Nat := 0x1c6ec0
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [1, 2, 4, 5]
def s11Fact : (Nat × List Nat × Nat × Nat) := (s11Mask, s11StockWords, 5, s11Goal)
def s11Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148c14f3310524c69149c1381ab 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 5 := by
  apply lowerRelabelMasked s11Rows s8Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s12Mask : Nat := 0x5bbdf
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [0, 1, 2, 3, 4]
def s12Fact : (Nat × List Nat × Nat × Nat) := (s12Mask, s12StockWords, 8, s12Goal)
def s12Cuts : List (Nat × List Nat × Nat × Nat) := [s4Fact, s3Fact, s5Fact, s6Fact, s0Fact, s1Fact, s2Fact]
def s12Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 11, 8, 9, 0, 0, 0, 0, 0, 0, 0, 0, 1, 13, 16, 1, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s12Sample : (Nat × Nat) := (0x80301e0c068301a0b090241a09030240209078200c08008201a070301c02070901020040681020030780c1a02008081e00030000200, 24)
def s12Witnesses := unpackWitnesses s12StockWords [266770, 2066, 530447, 790534, 1054221]
def s12Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x5d940017410005c84001701ae5539e793325961ca864c524190146122850e38608002088000810bd99e82f0200000000000000003b840000006a68000000cc400000019420006408000000c610002e1d6c20005a08000000000590a824000000000268c000981000248c000901432a10400000000020850020000000000f466c70000000d42681321000000062100017880005c10001684a860002908000a023ca00000007420001c080000003610000a1c066001 0x523143c0352901d1d0120a0086c01c6a328680106bc386933160329503143a03567032490292801d1c012080085e3294e31427035480293901d1b012070085c31d5831c4d31442035340293301d2d01c1a012060084c314410293801d190120500861c405f64015010140106192c13010120105f92c1101062f44609345e634100101801c0f0105c634170280e0105931c59314400295701204008570285a620583283f035370295601e030080d010549400c0102c0105292c516365062a4f3354e32a4d31d4c3144b0323e0293601d2b01224011020083a940499342764048634453304031c4032846c38449364363642629416203f31e3e3142301c3b330210103cc383a9363963634629386203731e363143201e2001c3493433634320342e31c2e314180112c0082c01c306292f6202d3281701d2b008230342201c2101c2392c223142100829c3828936276362662925620243142002813028110281831c0f01c183281493412334146201262015c3813628113280f3280d6341dc381c9361b6361a629196201731e16314100360e01e0c00809930040100401c0a92c0862a0732a0631d0531403012020086dc38669366563664629636205d3375b31f5531e533154a314470373d035350293101f2a01e1f01d1e0130b012010080001f 13 5 12 7 1 5
def s12Data : (Nat → Nat × Nat) := fun i => decodeNode 7 19 0x30e0080e6cc38ce651a8cc7380868032cf26c058d80b148162003e897a4b30c9a5e92cbec6978cdc0b1a5c31f02c4158c52c99456028ae03d58c780ca054315032592d8da5b154b335966552cc76598a4b03296628064d2431a4803703870f8cc22c9b3e6367cc52f9881f1944031e7c628f80d40e1c363307726cd98d9b3103631e6c628d80a40c9a3263464068c807c0b14ab62056628b8ca1580e2c0085603c070e1049b2063640c5281881018a2092c426288402108142001d02026070e0649b0c63618c523188061941831e18628330e08b101462822c4048ca0881b0c3281e03c318d068040c012032580a4c04b150232a0463a08c50100e040120401008020080f80 i
def s12Tags := dagTraceTags s12Mask 24 (dagTagBases s12StockWords 0xf0380e0e060f01c180ffc000003ff 0xbc13d0c08164341090036c0b012409 24) 7 s12Data
def s12States := dagTrace s12Mask s12StockWords 7 s12Data
def s12MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s12Moves := dagMoves s12MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Autos : DagMovesOK s12Mask s12Goal 21 s12Moves := dagMovesOfCheck (by decide +kernel)
def s12Check := dagCheckNode s12Mask s12Goal s12Chart (dagKnownCloses s12Goal s12Cuts) 110 s12States s12Moves s12Links s12Sample s12Tags
def s12RootAt (token : Nat) : Bool :=
  let s := rootState s12StockWords 7 token
  !dagAllowedRoot s12Witnesses s.2.1 || dagLocal s12Mask s12Goal s12Chart (dagKnownCloses s12Goal s12Cuts) s ||
  dagRef 110 s12States s12Moves s12Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12RootBlock0 : treeBlock 0 32 s12RootAt = true := by decide +kernel
theorem s12Roots : dagCheckRoots s12Mask s12Goal s12Chart (dagKnownCloses s12Goal s12Cuts) s12Witnesses (dagRef 110 s12States s12Moves s12Links 0) s12StockWords 7 = true := s12RootBlock0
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
theorem s12Block48 : treeBlock 48 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block64 : treeBlock 64 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block80 : treeBlock 80 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block96 : treeBlock 96 14 s12Check = true := by decide +kernel
theorem s12Verified : treeBlock 0 110 s12Check = true := (@treeBlock_merge 0 48 62 s12Check (@treeBlock_merge 0 16 32 s12Check s12Block0 (@treeBlock_merge 16 16 16 s12Check s12Block16 s12Block32)) (@treeBlock_merge 48 32 30 s12Check (@treeBlock_merge 48 16 16 s12Check s12Block48 s12Block64) (@treeBlock_merge 80 16 14 s12Check s12Block80 s12Block96)))
theorem s12Blocks : treeBlock 0 110 s12Check = true := s12Verified
theorem s12Known : Known s12Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s2Stock) s1Stock) s0Stock) s6Stock) s5Stock) s3Stock) s4Stock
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s13Mask : Nat := 0x12ddef
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [0, 1, 2, 3, 5]
def s13Fact : (Nat × List Nat × Nat × Nat) := (s13Mask, s13StockWords, 7, s13Goal)
def s13Cuts : List (Nat × List Nat × Nat × Nat) := [s3Fact, s8Fact, s7Fact]
def s13Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 11, 8, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 10, 14, 17, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s13Sample : (Nat × Nat) := (0x78301c0c0702c22080782014080302002080701c0c070081c1e03008081e00028000200, 16)
def s13Witnesses := unpackWitnesses s13StockWords [266255, 1054222, 1551, 530447, 790534]
def s13Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x2e35299002420088bc800e16880182b1508003201 0x14041093410040fc380c040d32820070a3241c07080181c0a05628124b030344a4d5192c38cd4c3252cc50902918074201204020001f 9 4 12 5 1 4
def s13Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x49a864b032690c38799a84ca1a64a13140992280a420308028380e858a0b2584034180904020203e0 i
def s13Tags := dagTraceTags s13Mask 16 (dagTagBases s13StockWords 0xdf10e0e81fe0001f 0x7482981460800769012b 16) 6 s13Data
def s13States := dagTrace s13Mask s13StockWords 6 s13Data
def s13MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s13Moves := dagMoves s13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Autos : DagMovesOK s13Mask s13Goal 21 s13Moves := dagMovesOfCheck (by decide +kernel)
def s13Check := dagCheckNode s13Mask s13Goal s13Chart (dagKnownCloses s13Goal s13Cuts) 19 s13States s13Moves s13Links s13Sample s13Tags
def s13RootAt (token : Nat) : Bool :=
  let s := rootState s13StockWords 6 token
  !dagAllowedRoot s13Witnesses s.2.1 || dagLocal s13Mask s13Goal s13Chart (dagKnownCloses s13Goal s13Cuts) s ||
  dagRef 19 s13States s13Moves s13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13RootBlock0 : treeBlock 0 32 s13RootAt = true := by decide +kernel
theorem s13Roots : dagCheckRoots s13Mask s13Goal s13Chart (dagKnownCloses s13Goal s13Cuts) s13Witnesses (dagRef 19 s13States s13Moves s13Links 0) s13StockWords 6 = true := s13RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block0 : treeBlock 0 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block16 : treeBlock 16 3 s13Check = true := by decide +kernel
theorem s13Verified : treeBlock 0 19 s13Check = true := (@treeBlock_merge 0 16 3 s13Check s13Block0 s13Block16)
theorem s13Blocks : treeBlock 0 19 s13Check = true := s13Verified
theorem s13Known : Known s13Cuts := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s7Stock) s8Stock) s3Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13StockWords s13Goal 7 := by
  apply lowerDag _ _ _ _ s13Autos _ _ _ s13Known _ s13Roots s13Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s13StockWords; decide +kernel
  · decide +kernel
  · simp only [s13Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def s14Mask : Nat := 0x1c6ef7
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14StockWords : List Nat := projectDAGStock s14Mask sBase [0, 1, 2, 4, 5]
def s14Fact : (Nat × List Nat × Nat × Nat) := (s14Mask, s14StockWords, 7, s14Goal)
def s14Witnesses := unpackWitnesses s14StockWords [266770, 1054222, 2066, 527878, 792077]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14StockWords s14Goal 7 := by
  apply essentialLift (witnesses := s14Witnesses) (cut := s4Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s4StockWords) (by decide +kernel)
  · exact s4Stock
  · decide +kernel
def s15Mask : Nat := 0x1f877b
abbrev s15Goal : Nat := sGoal &&& s15Mask
abbrev s15StockWords : List Nat := projectDAGStock s15Mask sBase [0, 1, 3, 4, 5]
def s15Fact : (Nat × List Nat × Nat × Nat) := (s15Mask, s15StockWords, 6, s15Goal)
def s15Witnesses := unpackWitnesses s15StockWords [266770, 1048581, 2066, 528390, 791046]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : Lower s15Mask s15StockWords s15Goal 6 := by
  apply essentialLift (witnesses := s15Witnesses) (cut := s9Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s9StockWords) (by decide +kernel)
  · exact s9Stock
  · decide +kernel
def s16Mask : Nat := 0x1ff83d
abbrev s16Goal : Nat := sGoal &&& s16Mask
abbrev s16StockWords : List Nat := projectDAGStock s16Mask sBase [0, 2, 3, 4, 5]
def s16Fact : (Nat × List Nat × Nat × Nat) := (s16Mask, s16StockWords, 5, s16Goal)
def s16Cuts : List (Nat × List Nat × Nat × Nat) := []
def s16Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 13, 16, 5, 14, 17, 19, 13, 13, 13, 13, 13, 13], rfl⟩
def s16Sample : (Nat × Nat) := (0xa030240c068302404068100a04078000a00, 8)
def s16Witnesses := unpackWitnesses s16StockWords [1054222, 2066, 792077, 268303]
def s16Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x1 0x1b 2 1 5 1 1 1
def s16Data : (Nat → Nat × Nat) := fun i => decodeNode 1 6 0x36 i
def s16Tags := dagTraceTags s16Mask 8 (dagTagBases s16StockWords 0x1ce0e01f 0x8578022805 8) 4 s16Data
def s16States := dagTrace s16Mask s16StockWords 4 s16Data
def s16MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s16Moves := dagMoves s16MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Autos : DagMovesOK s16Mask s16Goal 21 s16Moves := dagMovesOfCheck (by decide +kernel)
def s16Check := dagCheckNode s16Mask s16Goal s16Chart (dagKnownCloses s16Goal s16Cuts) 1 s16States s16Moves s16Links s16Sample s16Tags
def s16RootAt (token : Nat) : Bool :=
  let s := rootState s16StockWords 4 token
  !dagAllowedRoot s16Witnesses s.2.1 || dagLocal s16Mask s16Goal s16Chart (dagKnownCloses s16Goal s16Cuts) s ||
  dagRef 1 s16States s16Moves s16Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16RootBlock0 : treeBlock 0 32 s16RootAt = true := by decide +kernel
theorem s16Roots : dagCheckRoots s16Mask s16Goal s16Chart (dagKnownCloses s16Goal s16Cuts) s16Witnesses (dagRef 1 s16States s16Moves s16Links 0) s16StockWords 4 = true := s16RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block0 : treeBlock 0 1 s16Check = true := by decide +kernel
theorem s16Blocks : treeBlock 0 1 s16Check = true := s16Block0
theorem s16Known : Known s16Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Stock : Lower s16Mask s16StockWords s16Goal 5 := by
  apply lowerDag _ _ _ _ s16Autos _ _ _ s16Known _ s16Roots s16Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s16StockWords; decide +kernel
  · decide +kernel
  · simp only [s16Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s17Mask : Nat := 0x1fffc0
abbrev s17Goal : Nat := sGoal &&& s17Mask
abbrev s17StockWords : List Nat := projectDAGStock s17Mask sBase [1, 2, 3, 4, 5]
def s17Fact : (Nat × List Nat × Nat × Nat) := (s17Mask, s17StockWords, 6, s17Goal)
def s17Witnesses := unpackWitnesses s17StockWords [268303, 4626, 528390, 792077, 1054222]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Stock : Lower s17Mask s17StockWords s17Goal 6 := by
  apply essentialLift (witnesses := s17Witnesses) (cut := s11Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s11StockWords) (by decide +kernel)
  · exact s11Stock
  · decide +kernel
def s18Mask : Nat := 0x1fffff
abbrev s18Goal : Nat := sGoal &&& s18Mask
abbrev s18StockWords : List Nat := projectDAGStock s18Mask sBase [0, 1, 2, 3, 4, 5]
def s18Cuts : List (Nat × List Nat × Nat × Nat) := [s12Fact, s13Fact, s14Fact, s4Fact, s15Fact, s17Fact, s3Fact, s5Fact, s6Fact, s8Fact, s9Fact, s11Fact, s16Fact, s0Fact, s1Fact, s2Fact, s7Fact, s10Fact]
def s18Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 11, 8, 9, 0, 0, 0, 0, 0, 0, 0, 0, 1, 13, 16, 5, 10, 14, 17, 19, 1, 1, 1, 1], rfl⟩
def s18Sample : (Nat × Nat) := (0x240c08830200c078301c0c06830020c0a02c240b0782c1c0b0682c0c0b098242409080241a09050240c09008242808088202008078201c08050200c080282002080701c1a070501c0c070081c2804098102404080101e04068100a040081028030880c20030780c1a030280c0203070081a020280802020a0002400078000c00028000200, 59)
def s18Witnesses := unpackWitnesses s18StockWords [266770, 1316366, 2066, 530447, 790534, 1054221]
def s18Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x8794b879018788287802877c18774200000876c28768187602873c987189870c386fc486ec4866e08615685f4885a15000000000000000859c18570b85682000000000000000852cf0000084fcc00000000000000084f0384e4384e01000000000084cc584ac8844d80000000000844818414d00000840c2840818404183f0583b8e839c70000000000000008370b000008358683541834c28348182ddb82d4282d010000082cc182c4282b8382b020000082ac1829c482942000000000082901000008288282745827010000000000825c58254282309822c10000082281822028218200000000008214100000820c281f8581f4181f0181c8a81c4181bc281b4281a8381a41819830000000000817c7000008178181741000008170100000816c1815078128a80b5d000000000080b018078e0000080702806c1805858024d00000800487fb9300000000007fb027fac17fa037f943000007f901000007f882000007f8027f6c57f681000007f6417f5c27f4077f3827f2c37f2817f1c37f0c47f081000007f002000007efc17ee467ec097e6187e5c1000007e28d7e0497df447de837de41000007db4c7da837d9c37d942000007d901000007d7087d2d17cdd47ca4e7c9c200000000007c942000007c9017c4537c18b7bfc77be07000007bdc17bd81000007bd4100000000007bd017bb477bb017ba827ba417b497000007b2887b2417b201000007b1c17b1427b0c27b0817b002000007afc17ad4a7acc27ab857ab41000007ab017aa827a74d7a70100000000007a5477a4837a4027a3827a302000007a2827a10679e8a79e0279d8279cc379c0379b820000079b4179a83794d7793857930200000792c179242792017914379044000007900178b927880e7854b784c278481783c3782c400000782420000078048780010000077fc177f4277c4c77b8377b027780c7764700000776017734b772837720200000771c177103770c1000007708176fc376f81000000000076f4176dc676d4276b0976a827631e7618676102000007600475f820000075f4175d4875d0175c43758ce757077548a7528875241752017518275141750c274e8974e0274c0800000749c9000000000000000000007498174884748417480174743000000000074701744c900000743460000074301742c1742810000000000742027414373e0d000000000073d820000073c0673bc10000073b8173b027384b00000000007380100000737437354873501000007344300000000007340100000733c17328573241731447310100000730c172f0772d86000000000072cc3000000000072c8172b06723dd723810000072341722057218272102720c171dcc71d810000071d4171cc2717957174171605714c571481714027101070f8270ec370dc470cc470b8570b0270a04709c170981709027058e70502704c170442703837034170301000006ff8e6fe846f9d3000006f9816f8456f8016f7826f7416f7016f6826f641000006f5446f5016f4826f4416f3c26eed46ee816ee026ed82000006ecc36ec816ec026ebc16eb426e6d2000006e6426e5c2000006e24e6e2016e1c16e1426dd506dc836dc416dc01000006db046da046d9c16d9426d8c26d8426d7836d7026d6436d5c26d5816d4846d4416d3836d3416d2c26d2036cd536ccc26cc426cbc26cb816cb026ca826ca026c9826c9026c3d56c381000006c3416c2446c2016c1826c1026c0c16c0816c0026bfc16bf426bf016be436bdc26bd816bd026bcc1000006bc816b7550000000000000000000000000000006b6c200000000006b642000000000000000000006b601000006b28e0000000000000006b1846a66d6a5446a4056a3046a2826a2416a1836a1416a08369d4d69c4469bc269b03699c5694d4694816938469284691846904568fc268f0368e4368d050000068c8268c0268bc168b0368ac10000068a0368982688c36884268801686c5686426858368541681ce6818100000681416810100000680c16804267b5467b0167a8267a416798367941678c267785676c3675c4674c467442673c2673036728267241670c6670816700266fc166f4266e8366b4d66b0166ac166a4266983000000000066941669016680466782666c366603665c10000066581664c36605265f8365e4565e0165d8265d0265cc165c4265bc265a46659c265981659026584365801657c1657036509a64f8464f0264e8264e4164d8364d4164cc2648d064881648026478264702646c164681645c3645426450164404643c16438164341643016400c63fc1000000000063f4263f010000063e8263dc363913638c163881637840000000000637410000000000636c26354663501634436330563243631c26318163102630436300162f820000062f4162919628436278300000626c36229161fcb61f4261e4461dc261d81000000000061b0a0000061ac16178d6174100000614ca61481613846130261204611826110260cd160b8560a4560983608c360803606c560642605c26058100000000006020e000000000060182000000000000000000005ff49000005ff015fec15fdc45f9135f8c1000005f54e000005f4c200000000005f24a000005f2015f1c10000000000000005f046000005ed8b00000000005ebc75eb815eb415eac25ea81000005e78c5e7025e6435e583000005e5025e0535df445dec2000005de81000005de415ddc25da4e5da01000005d70c5d508000005d4c15d48100000000005d3065d0c900000000005cf075cec15ce815ce025cdc1000005cacc5ca425c9835c9415c8c25c8425c783000000000000000000005c741000005c5c65c1525c0835c002000005bec55be425bd445b98f5b3d75b2465b2015b1435b0055af435ae8300000000005acc75ac42000005ab05000005aa82000005aa025a9045a7c55a7815a7415a6445a6015a5045a4825a3c35a3035a2435a183000005a1025a0435a00159f8259f020000059e4359e01598d559803597825968459641596015954359501594c1594030000059343592c2591c4591425910159082590020000058fc10000000000000000000058e0758d8258acb58a8158a4100000589c200000589425884457fe257d0b57cc157c035798a0000057749000005770100000576c10000057603574c500000000005744200000573050000057282000005724100000572015714356eca000000000056e420000056d050000056c820000056c410000056c0156b43568ca0000000000000005684256648565c256581000000000056541564c25620b5618256102560c15608100000560415600155d8a55d0255cc155c8155c4155bc2559c8559035588255841558015578255741000005570100000556c10000055681556020000055582550d35508100000000005504154fc2000000000054d4a54d0154b47549c600000549815480600000547c154742000000000054587545410000000000543c654381000000000000000541c700000000000000000000540855404100000000000000054001000000000053e0800000539920000053941537c6000005378153702000005368253641000005360100000535c100000535815354153501534c153403533c15338153341533010000000000532435320100000000000000000000000000000000000531c10000000000000000000052f0b52ec152a52529c20000052981000005294100000528445215c5200551f8251ec351d4651cc20000051c8151a8851a0200000519c1517c8516c45168100000000000000051506511cd51181510c350f4650d4850c0550bc150b4250a83509c3509815068c505c350581504c3503c450285502025010450082500024ffc14fec44fd464fd014fc824fc024fb434f9874f8454f8014f6c54f6420000000000000004f5c24f5814f541000004f5014f4c14f48100000000004f0124ef824ef41000004ef0100000000004ee824ed844ed41000004ed014ec824ebc34eb814eb414ea834ea414ea01000004e9434e90100000000004e8c1000004e6c84e6814e64100000000004e60100000000004e4084e3044dfcd4df81000004df024ddc500000000000000000000000004dc85000004dc4100000000004dbc24db424da8300000000004da414da01000004d9c14d9814d902000004d8c1000004d84200000000004d7c24d54a4cd604cd014cc824cc024cbc14cb814c6d34c40b4c3c14c381000004c188000004be8c000000000000000000004bd8400000000004bd02000000000000000000004ba0c000004b9c14b68d00000000004b602000004b408000004b3c14b0cc4b081000004ae0a4ad434acc2000004ac81000004ac41000004ac01000004a84f00000000004a8014a7044a643000004a6014a5044a4c1000000000000000000004a24a000004a20100000000004a1c1000004a18149ecb49e8149dc349d810000049d4149d0149cc10000049c810000049c414988f4984100000000004980100000496c500000496814964100000000000000049601495c1000000000049542000004950100000000000000049110490c10000000000000000000048fc448f420000048f010000048ec10000048e8100000000000000048e4148e01000000000048dc10000048d810000048d414898f481a0481024804347fc247f030000047ec10000047e81000000000047e410000047e01479d14794200000479010000047882478020000000000000000000000000477c1000004740f000000000047286472410000047183471414710146fc500000000000000046f0346e8246dc30000046d4246cc20000046c420000046bc246a46000000000046983000000000046884461db4618146102460430000000000460010000045fc145c4e0000045ac60000045a810000045a4145a0145982459020000000000458c10000000000458424580100000457c100000000004550b4514f00000000004510144f4744ec20000044e8100000000000000044e410000044e010000044b0c44ac144a03449430000044901448c14488100000448414480144704446c144681000004464144601000000000000000445824420e0000000000441434410100000440c14404200000440010000043fc143f42000000000043f0143ec10000043b4e0000043b010000000000000000000043a43000000000043a010000000000000004361000000000004358200000435410000043444000004340143382432c34324243183431024304342f830000042ec3000000000000000000000000042d0742cc1000000000000000000000000042b070000000000000000000000000429474264c426010000042543000004250100000424c1423c442303422c10000000000422810000042202421820000042141420834204100000000000000000000420010000041fc10000041e460000041ace00000000000000000000419c4000000000000000000000000041903418430000000000000000000000000000000000000000000004150d40ddd40d0340cc10000040c81000000000040ac740a8140a02409c14094240709000004064340583000000000040502000004048240384403414030140282401c300000401810000000000400c300000400813ffc3000003ff423fad23fa423fa013f982000003f5903f2cb3f2813f2020000000000000003f0863ed4d000003ecc23ec813ea493e9c23e9813e7493e6c23e5c43e5810000000000000003e5413e3093e2c1000003e2813e202000003e1c13df0b3dec13de813dd843dd4100000000003dd013dc823dc41000003dc013db820000000000000003db413db0100000000003d74f3d7013d6c100000000003d642000003d6013d5c13d581000003d1513d0c200000000003d0813cf843cf023cec13ce423cd833ccc33cc813cc413cb833cb413cb01000003ca433ca0100000000003c9c1000003c846000003c80100000000003c7c1000003c6c43c44a3c4013c3823c3023c2430000000000000003c201000003c1c1000003c1813c102000003c0c13c08100000000003bd4d3bd013bcc100000000003bb853bb413bac23ba423ba01000003b9c13b9813b941000003b901000003b58e000003b4843b441000003b40100000000003b382000003b3413b08b3a95d3a8053a7433a7013a6c13a585000003a502000003a48200000000003a4410000000000000003a4013a10c3a08239fc339f030000039ec139dc439d8139cc339c81000000000039c4100000000000000039c010000039bc139752000003970139643000000000039601395c1394850000000000000000000039384000000000000000392c3000000000039203000003914339101390c10000038fc40000038f810000038e84000000000038dc3000000000038d03000000000038c82000000000038bc338b81000000000038b4100000000000000038b010000038ac10000038a810000038a41389c2000000000038981389413890100000000003888200000388413841137c203790c3768a000003748800000374410000037344000003730100000371c5000003718136f0a0000036ec10000036d8536b880000000000000000000036ac33690736882368410000000000000003680100000367c100000367813650a36482000003644136383362c30000035f4e35ec235e8135e0235d820000035d410000035d0135c4335c01000000000035b82000000000035b020000035ac10000035a8135a0235553355010000000000354c10000035481352490000000000351c23500734e8634d45000000000034d0134c82000000000034b0600000000000000034ac100000349c400000000003498100000349413490134708346c1342d0000003418500000341413408334041000000000033fc233f8133f410000033f0133ec133e810000033e4133e0133d8200000000000000033d41000000000000000000000000033d0133ac900000336133358200000335020000033482333843334100000332c2332813318433102330c13304232f8332f020000032ec100000000000000032e810000032d060000000000000000000032cc10000032b46328ca00000328813280200000327c1000003278100000326843260232543325010000000000324820000000000323c33228532241322010000032143000003210100000000003208231f0631e8231e410000031e010000031dc10000031d810000031d410000031d0131c8231c41000000000031c01000000000000000000000000031bc131a8500000316cf3101b30fc130f030000030ec130e4230a113074b00000305480000030501000003040400000303c10000030381000000000000000301880000000000301022fe0c2fdc12fd42000002fc442fa480000000000000002fa012f8472f7830000000000000002f741000002f44c2f4010000000000000002f3c1000002f38100000000002f3412f04c2efc2000002ef812eec32ee03000002ea8e2ea022e9c12e9032e8c12e8422e7c2000002e781000002e7412e6832e6412e6012e5c1000002e5812e4c32e481000002e3c3000002e381000002e3412de93000002de022ddc10000000000000002dd032dcc12dc42000002dc012dbc100000000002db812db412d6542d5c2000002d581000002d4842d441000002d4012d3432d2832d2022d1432d0c22d0032cf4300000000002ce83000000000000000000002ce41000002ccc600000000000000000000000002cc81000002cb06000000000000000000002cac1000002c9462c68b000002c6022c5c12c581000002c484000002c4410000000000000002c3832c2842c2022c1c1000002c181000002c141000002c0c20000000000000002c0812c0022bc4f000002bb442bb01000002bac100000000002ba812ba022b9822b9412b7092b6c100000000002b68100000000002b545000002b501000002b4c12b442000002b40100000000002b3c12b14a0000000000000002b10100000000002b0c12b0422afc22af810000000000000002af4100000000002ae442ab8b00000000002aa062a904000002a8c100000000002a74600000000002a6050000000000000002a5c1000002a4c400000000002a481000002a441000002a4012a2080000000000000000000000000000002a0080000029fc129f810000029f4129ec200000000000000029e420000029e01000000000000000000000000029dc129c85298902919c2904528f830000028ec328e810000028dc328d810000028cc328c8128c4128b4428b010000028a43288482878328741286c2286422860100000285c12854228405283c1282c4000000000028281281c3281812808427f8427f4127ec227e8127e4127d830000027d4127d0127c820000027c4100000000000000027bc227b4227ac20000027a8127a02279c1000002798100000000002790200000000002739627302272430000027201271c10000027181271412708327041000002700126f8226f020000026ec10000026e8126dc30000026d810000026d4126d0126cc1000000000026c4226b8326b0226a4326a0100000269c126942268c20000026881267c326742000002670126643265c20000026581000002654126483263c32638100000263410000026301261c525adc25a03259c12598125902258432531524fcd24f8124c4d24c0124b8224b0224947248c224803247c124781000000000024741243ce2434224301242432414400000240c223cd023c4223b8323b412390900000238822350e23443233c22338123302232c10000023146230c2230420000022e0922acd229c4228462278322741227010000000000226c12234e222c22224222144220c222081220412200121fc121f0321e0421dc10000021d8121d0221910217c521685215c3215422144421383213412128321202211432110120c5320c0120bc10000020b8120a062098220902208c1208422078320702206c1206812058420541204830000020441203c200000203812034100000203011fe921fe411fe011fd431fcc21fc811fc021fb431fa441f9c21f9421f8051f7821f7021f6c11f5851f5021f4c11f4811f3c31f3811f3411f2c21f00b1ef431eec21ee811ee411ed831ed41000001ea8b1e6cf1e681000001e6021e5431e4c21e4811e441000001e3c2000001e342000001e3011e2c11e2811e2411e2011e1c1000000000000000000000000000000000001df4a000001da931da411d9c21d9421d7c61d7811d7411d7011d6431d5831d4c31d4811d4411d3c21d3811d2c31d2811d1c3000001d1811d1021d0c11d0811cfc31cf421cf01000001ca53000001c9c21c98100000000001c9021c8821c802000001c7c11c7031c6821c64100000000001c5c2000001c5811c5411c054000001bfc21bf8100000000001be451bb0d000001ba041b904000001b8c11b6c81b6811b6021b5431b4831b3841b3411b28300000000001b2411b0c600000000001b0811b00200000000001ae861ac0a1ab43000001ab0100000000001aac1000001aa42000001aa011a9c11a9421a68b00000000001a6411a601000001a5c11a3c8000001a3811a20600000000001a1c10000019f8919f41000000000019ec219e030000019dc119d8119d4119cc219c8119c0219bc10000019b0319ac10000019a8119a021974b0000000000000000000019701196c100000000001968100000196411934c000001930100000192c1192810000000000192410000019201000001918219141000001910118e0c000000000018d8218d410000018d0118c8218bc318b8118ac318a8100000189c30000018981189020000000000188c1188810000018706000000000000000186c10000018546182ca00000182810000000000181c300000000000000018142180c20000018081000000000000000000001800217fc117f810000017f4117f01000000000017c0c1755b00000174441734400000173011728217241171c21710300000000001708216f4516e8316d8416cc316c8116c020000016bc116989168c3168811680216704163cd00000163031624316183160841604115fc215f4215e440000015e010000015d820000015d4115d0115c8215c410000015b8315b4115ac200000158c8000000000015842157c2000001578115741156c21540b00000153c1000001534215283152021514315083150411500114f8214f410000014e830000014e410000014e0114d8214b8800000000000000014b4114b0114ac114a42149c200000149811470a14682145c30000014581145410000014501144c1143c4143810000014341142c2141c4140c41404213fc213f4213f0113e8213e0213dc113d420000013d0113cc113c4213b44000000000013ac213a420000013a0100000139c11390313510134c100000134420000013401133431328313241132010000013182000001314112f090000012ec112e8112e41000000000012dc20000012d810000000000000000000012c450000012a480000000000129c21298112941000001290112882000000000012802127c10000012781127021238e1228412202121821204511fc211f4211e440000011d8311d4111c8311c4111bc21194a1184411744116c211642115c2114c4114421140100000113431120511182111411110111043110010000010fc1000000000010f81000000000010e0610dc110d4210cc210a8900000109c31094210901108c110803107c100000107810000000000107410000000000105c6105811050200000104c11048110402101c90fe8d0fe02000000fdc1000000fd81000000fd020fc040fb430fb010fa820fa410fa010f982000000f941000000f9010f8c1000000f881000000f8020f7c10f742000000f7010f6c1000000f681000000f64100000000000000000000000000f6010f38a000000f34100000000000f2c2000000f281000000f24100000000000f1c200000000000f1420ec150eb8200000000000eb41000000eb010ea04000000e9c1000000e9420e8440e7440e701000000e6c10e6420e5c2000000e4460e401000000e3c10e3810e341000000e3010000000000000000e2820e202000000e1c10e1810e1410e0c20e081000000e0410000000000000000dfc200000000000df420db110d2e10d1460d0830cfc30ce850cdc30cc850cb060ca430c9440c8c20c7850c6840c6020c5820c445000000c3c2000000c3810c3410c2c200000000000c2420000000000000000c1c2000000bf4a0bec20be030bd82000000bd410bd01000000bcc10bc810bb060ba8200000000000ba41000000ba010b9820000000000000000b9020000000000000000b8820b60a0b58200000000000b541000000b50100000000000000000000000000b28a00000000000b2020b18200000000000b141000000b101000000000000000000000af080aad10a9c4000000a9030a8c10a8810a7450a6830a6410a5440a4440a4010a3820a284000000a2410a1830a141000000a10109f8609f4109e830000009d8409d410000009c44000000000009bc20000009b8100000000000000009b410000009948099010000000000098c10000009881000000984109801000000000000000095c9000000000009542095010000000000094c100000000000000000000092c8092810000009241091c208d9108c0608b8208b4108ac208a81085d3000000828d08145080c20000000000080810804107fc207d4a0000007b0900000000000000007a4307a01000000788600000078410000000000000000758b00000075020714f070050000006fc10000006e8506c4906c01000000000006bc1069c806942000000000006901066c90000006681065c306542000000000000000064c2000000648106441000000000006401061c90610300000060c105fc405f8105f4100000000000000005f0105c8a000000000005c020000005bc10000005b8105b020000005ac1057cc0578105702056430560100000055c100000000000554205501054c100000054810000005441000000540104fd104f8104f02000000000004ec104e810000004d450000004d010000004cc104c8104c4104c01000000000004bc104b8104b0204a8204a4104a0100000049c1000000490300000000000488200000000000484104801047c10439104302000000000000000042820000004241042010000003fc90000003f42000000000003f0103ec1000000000003e81000000000003e020000003d820000003d020000003cc1000000000003c81000000000000000000000379403702000000000003682000000364103583035410350100000034430000003401033c1033030324303201031c103103030c103042030010000002f4302f01000000000002ec1000000000002d0702cc102c81000000000002c41000000000002a87027cb02781000000274100000026c2026030258202502024c1024810000002441023c202381000000000002302000000000002282000000224102201021c10218102141000000000002101000000000000000000000000000000000000000001f080000001ad100000000000000001a03019c100000019810000000000019410000000000018c2017850174101701016820000000000016410000000000015c2015810000000000015020000000000014820000000000000000000000000014410000000000010500091d0006300001 0x7193105c2ec406d4b0e1b1c6405cb0cc540a3154c90c50fe203530c80749220120940021b183286c598d1c940106c518d1c920486c498a1b109347238071b0e9347228ca1b0c31c6c298a1c860107233d11b086287220cf53223143f78105c8403e30c00749200120930021c6062970898a1b506205ca8c6532031430b8104fdc01d247804824a0087083101b066402470041c7f250707a4d1b046342468040fde94c70724d0c2e64c6c098d1c96f44724250dc8294271a2505c5e935706a4d1b4e92c7201909b2e6356c018d1aac62b6a598a5a2e62071f0d0d8503415e68cad7243255888c7d59231e5020c5531e31471e810d02a02b3f680a4ec001f37b8078c2a01d27c804c9180120e0003c2da0090920021c749416d324b1aaa62b6a518a5a2c62065c8d0579832b5c88c9561c31f5630c794063154c70c5102802b3f600a4ebe01f37b0078c2801d27c004c9160120df803c2d60090910021a1a6205e40d0558a31e4c48c50dea01e309807491401208c8021c68c4171d30e1c5a9366e4a4d1b2c6376bf18d9a186205e30d0584a3375868c7d58831e4fe0c5531031448680dd1940353af007cde801e30900749ee013244804823000871b0041c6ef446ca98d5a166205e20d0558631e4c38c51c6a03e3798078c2201d244004822e008718b131c5c94c7193d11c62c387181909aa86356a918a5a1462060e0d057823295610c7930c31440700a4de401e308007490e01208b0021c5cc386ca18a5a126205e00d058363295608c7930a31448500a4de201e307807490c01208a8021c5834c7158ca1c540103530ca158001c55f80419460406a88c75a1031471300d55800127128021aa0629683988194434155f0c793083147140079c4e0127120041c70f4d71a3d31c66f44717b131c5a94c6a99905b266356a798a5a0c6206508d357863417148cf58343355df8ca557a31e4c18c5102404171180f121203540680a4de001e307007490a01208a0021c40010710bd11c3ac38682988193c34160c8ca557831e4c10c51c3e03e48400a4dde01e30680749080120880021c3ac4c70b2531c2894046380a1a0831464d00d583001d55d8049302008709a501c36635681988193234160b8ca557431e4c00c51c3403570c80d120e0293770078c1801d241804821e00870ab0e13f43154bf0c51bd403230500749040120870021c2ac3870918d9c2862967f188181e33555c8c792fa3143768078c1201d240804821a00870918812f831430400d5bd201a240004821800823f8041c20f4423f0040c1064070bb0e1c2c92d709a4b1c2263670618ada8462967e9881c1e3376070cd5c0c32b7010c9d61831f55c0c793f23154bd8c51c1c0376fa80adbe20276f40098eba01f3760078c0c01d27b004c8fa0120df003c2d20090858021c160306f38091c1401070518d1c169407048041c1894c70400f1bcc03070280c08f0010702a50193cf4c7032531c0803c23b8041c003286ff0041c009406ff250181832870131318166347008d31bfe3286fe8040dd601c6fd188120a0296fc8078c0a01d0850020c0a32830200a19f692c58518a9bf632a6fc0ca120803537500a8c060296fb80442120086fa0cc1be89406faa531be633c6f780a1bda01c6f7a501bda94048180a1be2c4c4810cd1be004c6f700a1bd801c6f08041bc00106f530e1bd26366f398a59f26206050cd556c31e4bd0c51bca01e6f18049bbe0106ef0041bce9406ee804156a01c5598041bca94055a007156401060480d1bc694064b01018100286f0a4b1bc032a6ef0c759ee3146ed80a556a0126ec8021bbc6346ed98d1bb66346ec8ca1bbe6346ee8ca59ec3146ee00d5bb401d55a0049bb00086f42501bcc63567a988192a3416038ca556231e4bc8c51bc801e6f10049bae01070f3105c38c3970c30e1c1a94070398dda7a63567a18819283417018cddbf83336fb0cc580c3295848c7d56031e4fc0c552f03146f900dcfca0356f580cdbac03248080a4eb801f3748078c0401d278804c8ec0120de803c2d00090840021ba60106ea3d11ba0c386e418d59e66206488d0577c3295578c792ee3146e900f90180293740078c0201d23a804820c0086e83131b9694c3f200a19e431464800d577a01d55700492ec0086e525019e26206478d057783295568c792ea3146e700d5b9a03440580a4dce01e30000748e801208280219e06205dc8cd555831e4ba0c50dcc01e2ff80748e60120820021b9692d6e524b1b8e62b677988176e3356e28cadb863275840c7d55631e4fb8c552e63146dd80adb6e0263ad807cdca01e2ff00749e001323900482060086e43131b8e94c2388041922f4c6e2a5308e00106e10d01b803286df0041b849406e0250176a3286df25017683286e1b1317666346e08d31b7e3286de8041b743306dd2501b7694c6dc8cf19dc6205d90cd555231e4b90c51b6c01e6da0049b64010554007154c0106db250154e01c55280417620346da25019180405d800a19da3146d800a55500126d70021b606346d818d174c3186d70ca1b646346760c51b620356d7807554e0126d68021b6e94067598819163415d78ca554831e4b88c51b6a01e6d98049b580106e8b105b9ec396e630e1b929406e318dd9d46206450d05b883376de0ccd75c3295830c7d54631e4fb0c552e03146dc00dd01e0356d580c90140293ad007cdc801e2fe80749de01323780482040086b518d1b52f446d41909b246296b418a19d26206010d05b4a3315510c792de3143718078bf801d23700482020086741881b4833d6410cd554231e4b70c50dc401e2fd80748da0120800021ace9346d00d008d601c6ce0041b463402350071b360102348041706c386d024d5b4692c6b318a99ce6206d100d91680293708078bf401d27680448d001007f8021402c386b298a08ce0106d03101ac86282330040dc00282328041ac66286ce24d5b3692c6b118a99cc6206008ca960631e37000780460086d2b105b48c386b0a4d99ca92c60018d960462a6d08d01b3e3366cf0ca916603536f80a8bf202927600748c801c6ce8045b3401007f0021b4e9356d324b1b2262b6b018a99c86206cc8cf59023355ff8cad60231f54f0c793ea3154b68c5120002b45900a4eb201f36f0078bf001d275804c8c601207e8021b2a9416aa24d5a849346c924b1a9c62a69c98a17fa3415c80c955f431d4af0c50fba0293a680748c40120740021b2ac4c6ca24d1b2af4c6ca2531b249406cbb131b2c94d6a9a505a7a9406c9a4d5b2292c6a698a9a6c62863d8d357f83355c78c955f231d4ad8c50eb004147d80d4fb80293a500748c20120728021b1a9406bf9905ad662063c0d057f63295c70c652b431447d00a4fb601d23000481c60086b524b171a3254f90c552b03143ed00a48be0120710021ad26205fa8cd57183194ab8c50fb201d22f00481c20086c60041b1603c6c48071b0c0106c430e1b0e3314ab0c50fae0356c280c88ba01206f80208b80106c1bd108b60103eb9901b1cc386c6a4b1b146376c218d9afa62b6b998a9ad06206c10cdd7e03356af8cad75a31f5c50c653e23154aa8c51b020376ad80ad01201f3eb00749d401322d004837800f0b300241bc0086bfb0e17583415f70ca52a43142fa80d51f002922c80481b40086be00c1af60106bd98d1af89406bd0041afa94c6bc80f1aea3346ba1901aee0346ba80a1ae892c5f60cd5ae43256af0c752a23143ea80a5ae00266ad00748b001206b80217d26346978ca1ae494063819017d06286970cd17d63286b78041ade3346b81901adc0106bb30e1ae66406378d05ae23316ae8ca57ce31d4a80c50fa40356b680c9ab202947b80748ae01206b0021ad26346b530e1ad26205f18cd5ace3254a78c508ac01206a8021aca33422a8071ac60106b298d08a80104f824b08a60106b298d08a40106b198d17c431c6b3a5017c26286b30d01ac83282288071ac40106b5a4b1ad06346b08cf58d83355f00c7529c3142f900a51e801d22800481a80086af18a089e010697989089c01069724c1abc6402268041abe94c6ae98d08980103ea98d1ab46286ad1901ab694c3e91901ab26346c7b0e1b009406bf1905af06376b618d9ac06206358d05ab83375ef8ca575631f5c38c653d83154a68c51ab00372f880d51e6029404007cf9e01d274804c8960120dd803c2ca0090698021aa8c406a92501a9c64053c0c70d6a01c53b8c70d6801c6aa31314ec31c3598070d4e01053a8c70d4c01c6a88041aa4c4c53a0c71aa003c3590071a9cc4c6ab3d35aaaf446a9b109a9e9426a699098d434d57f8cd574032957c0c754e231c4a60c511360413ab80d500e0293a48074d5e01c22500481a40086a4a4d5a8493469e24b1a726345ee8d05a6832557b0c754dc31c4a58c50eaa0293a38074d5401c22480481a000869da4b18d03416998c955e631d5358c712943143aa00a4e8c01d354807089001206780214d431c3540070d4e0105348c70d4c01c6a40041a92c4c5340c71a8e03c3528071a869406a280d1a8692c5ed8cd55e431d4a48c51a820263a2807488e0120658021a800106a018d1a8294069f8041a88c386a125018ca3415ed0ca55e231d4a40c50ea603569f00c91e40293a2007488c0120650021a706285338c70d4801c5330c70d4601c69e24d5a7692c69b98a98c83355780c754ca31c4a38c5112e0293a18074d4401c222804819200869c18817b03356990c652863143a600748880120628021a7063469ca501a6e6206310d057ae3296988c652843143a100d51e20293a5807488601206200214c031c34a007088001069924d1a603346978ca1a649406970cd17d632869798a1a5e6346982501a5c6345f598a1a5462869518d1a58935695a4b1a5262a44a80a4e7e01d061802112a33444a00d1a68c41699b0e1a629366968cd9a5033444980d4e7c02969380441840085270c70d4001c6a5b105a94c386a324dda7a93669d24b1a6c63669198818c23415eb0cdda6a32b6930c955ee31f5378c795d831d5268c713d63154a08c511e003744900d5a4a02b3a800a4e9001f3558078e7a01d34980709d001321f804837400f0b200241820086300cd527a31444880a4e7801d21f00481760085260c7087801052598a1a4434c21d8071a420105260c71a3c01068f0101a3e3415258c7536431444800d4f9a02939d8075a3a01205d00218be04062f0d0527831468d8049a466286900d25a3834862e8d055d631d5250c7127631468d012111e0353e600a4e7401d348807087401205c80219fe62862d0cd527231447780a4f9601d21c804816600868598d5a1462967e98a19d26205ea8cd570c31949c0c50f9401d21c004816400868698d59d062062c8cd570a31949b8c50f9201d21b80481620086700c919be02466f0cc1a2801c66e80919b83306890041a2a62968998819b633062c0ca526a3144460075a2201a21b004815a00844618a19b433c68818a19b233c62b8cd526831444580a5a1e01d21a8048158008685a4d5a1a92c68498a99de6285cf8cd526631444500a48680120558021a10010685b101a149406849901a0e03068118d1a0233468019019fc63468200a1a0201c68118a5a0062062a0ca59f83194990c50f8c01d67d006886601205400219fc6205ea0ca526231467c806886401205380219f894067c00419ee01067c0cd19ee32867d19019f263467b0041a0a935681a4b19fe64067e98d18a633567d8c957a631d4980c50f8602967a80991dc01d218804814c00867818d19e4028678188173c3294978c519dc01a218004814800867680419da32867718d19d8010679a4d59e292c67798d18a43355ce8c7525c31440300a59d6026402807485e012051802085c0106738cd085a01c67300419d262967418819ca3316280ca525a314442807485801205100208500106718d0084e01c67100419be01c66e80419c062966f188110801d66e006814000844218a19b662844180a59b401d04f80219ae01066b80d19b263c66c0cd527e31444100a4f7c01d66b004813c0086278cd525831444080a4f7a01d27380481d80083de0ca19a603466900a189c0346268cd525631466800a599e01d667004817c00868c2505a2e93568b24b1a1c63e68618d5a0c62b67a18a99d462967218819c233f66a8cf98983355e90cad73831f5c20c653d23154950c519a804166880fd99a03e47680ad100029402007cf7601d273004c84c0120dc803c2c200904e8020774010665004196c948665a4d189204c66480c07720106502500770010661809076e0101db0041976c3865024d98f463662e18810fe0356618098d2001e2e2807479c01226f004476a010047802198401066118a19869346608041974f44663b10993e942649a50598c936662a4d598893464224b18f264263498a58b66205c10c950fc04166000c8f740293470078b8801d1e680489ba0111da004011c0081d9804196ac4864c310197c93463b990076401065ec94196893c64ba4d18ec6341d8804076001065da4d075e01065d3d11790941659a4f990492c63418a58b26205c08c953ce3146240108f720293468078b8601d1e600489b80111d7004011800864724d075a010646a4d19706481d600419629405e524d19586281d58041822c4063a99019566341d5004196af4460824d18e863465518a075201065498a075001060825018e663463918a074e0101d3004074a0105f918d0748010658b0e182093565824b195e62a62b18813cc31462200d90f80293460078b8401d1e580489b60111d1804011200834580707440101d080417e69341d00041956c385f918a073e0101cf004073a01065630e1954935654a4b18e662a65418813ca31462180d90f60296538078b8201d1e500489b40111ce004011000843e24d0b8262843d00d0b8001c65b3d11968c41659b0e196493665724d18e263665698a594c62862a98813c831462101090f203565280a4d1401e2df807479201226c804473601004380219460105e23d31838c4c5e0253194403c1cd004073201065025007300101cb804072c01064e98a072a0101ca0041936c3c607a5019340341c9804072401064c3d1072201060498d181494064b004193ef4464f3105938c3e64cb0e192e94260725018ca63562998817a23294f18c518820423da80d592a03247600a4d1201e2df007479001226c004471c010042802071a01060f18d07180106493d107160105dca5019200341c5004071201064718f07100105d898d17649406460041926f44648b10591ec38646a50976e94062918817363294f10c5188004240180d591603240100a4d1001e2de807478e01226b804470e01004180219120341c300418dc6281c28041794c38643a4d590692c63698a98a26204f08c5190c03643b80a4d0e01e2de007478c01226b004470801004100207060101c10041906c3c1c08041910c3d642b0f1908c3860124d590492c63618a98a06204f00c5187e03643b00a4d0c01e2dd807478a01226a80446fe01004080218c662834281306fc0101be80406f801063f99018fc63463e80706f60105feb1318ca94063118a06f40101bc80418f46281bc00417ea9401bb80418ea93c1bb00418eef4463a18c06ea0105f9a4d06e801063ab0e17e46281b980417e46341b900406e201063a25018e663463918a06e00105f498d17d86406380cc06de0101b700418dc6341b680418dac3c5f198d06d801063cbd118f0c3863b25097e09405d619058e263e63798d98d86205e80ca57003194ef8c5187c0422dc80d51d60293d9007478801226a00446d601003f0020cfe01c1b50040cf801c1b48040cf601c1b400406ce010633a4d06cc0105eda5006ca01033d00706c801033c81006c60105ec25006c4010634bd117bac4163430e18cc93e632a4d98c892c63199098c463663018815d431d4ef0c5187a04243a00d4e6e02933f0078e6c01d33a807078601226980446be01003e80206bc01062f80418c062862f0120ce801c1ae80406b801062e18a06b601062a18a06b40101ac80406b001062c18a06ae0101ab00418ac6281aa80406a801062a19017a86341a9804173c6341a900406a2010628a4c06a0010269004189c01062db0e18b49415eaa4d58b292c62b98f973e63562a98c98a662a62918a58a06205bf8c653ba314627810589a03e61e00d90e60293d88074784012268804469e01003e002188e6286230c718886286218c70cf23406253d11892c3862424b188a63e62118c988262a62018a587e6203428d0587c32a61e8c758783145bf00653b80082660c7187404061c80d18700286643d1597ef4465e310d850c4165cb0e196e9435e3250594893e650a4dd92893664524d590292c640190d8f863f63d98dd8d663663518ad8c262962e98858986205e78cdd73432b5be8c955d231f50d0c6d3d03154ed8c5189604361d810986e03f47500dd0e403540080acf6002939a807cce601e2da8074a1401b26f804c77601226580446300100dc003c2b400903c8021848c4860b31017f4640185004186b250611a4f182a9345fc98d06120106163121828c405fc1900610010609b10060e01060f2501826c405fb990060c010182804185e93518b804860801060eb105824c40619250586293661824d585c9345ff19057ec6405ef18d56f833118b00489940111818041822c405fa190185663418100417e69341808041856c385f918a06000106163d118209345f898d185462817f8041866f45616bd11788941614a4f983893560724d180492c5fe98d57e06345ee98a57aa6205bd8c953b43143d780a4ce401e2da007462a01226480445fc01003c00205fa010613a50181a9345f798d05f80105e23d318369345f718d05f60105a4b1017cc64061118d05f40106123d116909345f298d184262817c804164a93417c0041844c3859218a05ee010610b10164662817b0041846f4c5a3a4d17c863461018a05ea01060f24d05e801060ebd105e60101790041838c4c60da5305e2010178004181e94060c00d05de0105a4b0f05dc01060b3d116909301768041822c3c17600405d6010609a4d57b863518a004899001117500417e66341748041822c385f918a05d00101738041828c3960930e1820932607a4b17b66295ea18813b03146050098ce201e2d9807462601226380445cc01003b00205ca010606004181201060498d18149406040041832c4160bb0e182a941607250168e931606a4b17b46355e998817a23416058cc95d031e4eb8c50f5c03560380c8ce001e2d9007462401226300445ba01003a80205b8010602a5005b601016d0041806c3c5f198a05b20105f10c717c26286008041808c4860131017c06286000d205b00105ee31017b263416b80417fcf445eda4d17b062816b00417fac4c5ed25017ae62816a80417ea94016a00417cc93016980417f4f445f298905a40105fa24f05a201016800417da9365fb98a56f4325188804898a011167804059c0105f9a4d059a01016600417e692c16580417e8c385f918a05940105fc30e57ecc385faa4b17e26325f618a97c66205bc8c653ac3143d68074620012262004459201003a002059001016380417d433016300417dac385f48c9058a0105f524b17d26345f619017d66305f40cc0588010592a4d05860105f330e164862816100417ca94059198d058201016000417c40105f198d17c233c15f80417f6c385fca5057e09405f7a4b17dc6415f398d97c86265f018817a03415cc8c796f03194ea0c50b620353d6007461e012261804457c01003980217b8c405ec990057a0105ef3d117b69345ec18d0cde01c15e00405760105ee30e05740105eda50057201015c00417b2c3815b80417b094015b00417baf4c5ed24d17ae6345738c70cdc01c15a80417a862815a00405660105ea18d05640105eab1017a6628158804061c01018680417a29345e818d061801061a3d35850f4c6133d1184a94d5e1a50583e93e60d24d580c9345ffa4b17f86355ef98d17ac6295e9188179e34d5cc0ca96ee3255730c793a631447280d4f560293368078b6001d185804898401114c00400e40085e231317829405d699005220105e431305200105dda50051e01014700417749405e524d051a01014600417709341458041792f445e23105790c385e024d976e9345e398f97586365cf98813a431443500d4cd801e2d7807452e012260804451401003880205120105e2bd105100105e23d3050e0105db24d050c01014280405080105e0b13178094c141804175462414100417523185dca5017506245de80d050201014000404fe01013f00404fa0105dd30e177292c5dc18c973c6204e88c517640263358078b5c01d14b004898001113e00400de00813d804176a31c5da00417620105d898d174c3185d9250174a6245d8004177cc415de30e17769415dba50176c92c5d2189173a6205cd8d057663325728c793a031440000d575e0323350078b5a01d14a804897e01113d00400dc00813c80404f00105d6b13175894c5cc8cd04ee0105d480a174e01c5d300417549355d424b0ffe0295d2809974601d0360020a380285d1a4d10d203428d80a174893443400d4ffc0295d100740d60085720c70cd201c13b004173c62813a80404e80105cf18d04e60105cfa50173a63413900405280105cda5005260105cc8cd179af4d5e63d11796c4d5e33131786c425e130e177e9425d7250175664257f98d57426305d018a57386205cd0d357303425718c7939e3144338104ffa0293340078b5801d149004897c01113500400d40085c6a5016e834059d8ca16743405ca0cd16e432859d19017286345c598a172cf445caa5097209355c524d170c92c5bd99055bc62a4e718817263425b88cd168632a59c8ca0cce02a2d580a44d201e58c80440d20085c2a4b170264156e98a939a6205a10ca967032833300a8b540291340079630011034002168233459f8ca1720c4c5a00d016da33459f0ca17189405b60ca16683345c6b0e171892c5bc98d53986205c58cd971232a5990ca04ce01e58b80440ce0085c4990171cc385c525017006415bc18a53966205c40cd96623345b48ca0b5203547200a44cc01e58b00440cc0085b40ca170c9355c2a4b16fe6354e518816ce32a5a80ca10c8029132807962a01103280204c40105a78d017063345968ca04c201c5960ca04c001c5bca5016563345b30ca04be01c5a60ca04bc01c5a580a165201c5c13d116f6c415c0b0e17009365bfa4b16ca3365a50cd167a32a5940ca16fc04243180d4cc602a2d300a497a01d12e007162801103200216f49405a48d014023345938ca04b601c5be3d116f29345a40cd164c32812d007164a3344f80ca04b201c5bd30e164832812c00716f29405918cd04ae01c5bdbd316f09345a38cd164432812b00716e06345b598a16e69405b518a16686345ba30e16e692c5b918d96de62a5a098a56646285b4188169033556d0c793923143310078b4a01d12a80480c60085b825016de6405b624b16d66355b518816cc3354e40c50b4802947180744a801203100216d0634129804169094059598d16cc62812900416ecc415bab0e16e29405b718d968063559898d16da6295b498a16ce6205b28d0568e32956c8c7938e31447100d51c20293308078b4601d12880480c20085ab98d16c6c385b024b16c46365ac18a96b66295aa98a16a46205a40cd55b031e4e30c50cc001e2d100744a001203000216c09405aa18a16bc6265a8988169c33556b8c7938a3145ae80a4cbe01e2d0807449e01202f80216b69405ab18d16ae92c5ab18816483294e20c5049c01202f00216b292c5ac18d56aa6345aa188169a3355918c753863142d000a568c01d12680480ba0085a918a56a26205a60ca538431442e807449801202e00204920101240041648634123804048c0105a7b0e16909355a724b169a62a5a6188169603642e00a4cb801e2ce807497801112200400b600859298d04860105a4b0e16486281210041690c4059198a04820102d018d168c6285b0a4d56be92d5ae24b16b462b5a998a96a06205a50cd568e32b5708c7d5a831e4e08c5168a02b42d00a4e6801f32d8078b3801d25d804c48001202d002168293459f98d14be31c32c80714bc31c32c007168294059fa500caa01c11f8041686c415a130e168093659f18d967a3415700c754b831c4e00c510b203539980a4e6401d32a007047c01202c802166863459db0e167463659b98a5664628598188164c33552f8c7937e3145900078b3401d11e80480b0008597988165833552f0c7937c31458f8078b3201d11e00480ae00859ba50166663459a24b16666205920ca537a31411d80480ac00859aa4b16646345958cd564631d4de0c50b30029470007447401202a802166062959798816543294dd8c510ac01d11c80480a800811b004046a01059218d0468010119804165ac3859324d565892c59598a965462059480d90aa02958e0078b2a01d25d0044462010029802164a634118004164ec3859218a045e010117004164a92c1168041648634116004164cc4059198a045601058f24d164093558fa4b163a62058e00d447001d4dd002167293559c24b166c62b59898a965c6205940cd564432b5700c7d4b831e4dc8c511be02b42980a564201f58d8078b2801d25c804c454012029002162e9342cd0ca0b260282cc8ca0b2402858ba500b303344718ca0b2203446f00a10ba32842800a10b83342ca8ca109e0342c700a1632c4158c30e162c93658aa4b162864156998a93706204710cd90b43343998ca8b2832846e80d909a03439880a8b1a0285c93105722c385c7a4dd70e9365c224b16fa6415bb98dd5be62b56918a936e6205b20cd968833459e0ca963432846e00dd09803539800acca602a2c600a497001f11480796260110288021618c4057d19015ec63456f0cc080202811000415ea62857a24d162001c10f804161e93c57998d15ba33020000a043c01058431007fe02810e80415e46341ff00a0438010586313161693c578990161433c5740cd07fa02810d80407f802810d0041610c4c583a4f15ca3341fd80a043201058280704300101fd00a160601058225216043481fc80a042e01057f30f15dc94056e0cf15a203410b004042a01057798d15fcc3c57018a15a003410a004042601057e25315da62856d8c9042401057924d042201057d31315e294010800415c83281fa807041e0101fa00a0c9201c10700415e49341f9807041a01057a807041801057a18c07e401c105804041401057925004120101f88070410010577a4c159e028103804040a01057b31055e6c38578a4d95e092c57718c55c062557698815d43415738cd94c032a4da0c5109403539400a559c01e27100747d801c114004896e011101004036e00d02800214963481f580704000101df007044a01057518d14323181de80a0448010150807054001057424d15ce32814f80704e201c13800415ca9405720ca04de01c57124c0496028111804047002810300415c23405700ca04c803411100715b433452f8c714bc31c52e8ca15ac31c56a8ca14b231c56d25015b093556ba4b15ac62556a988108e029566807809a0084238cd108a03456f31055bac3856e24c55b692c56c8cd95a833452e0c7108803556600a95a6011026002159e63411c0c7159e33011c0c9159a03451380415a263c56818c159c33456600c1622f4d5873d1161ac4d584b10960cc41580b0e160093d57fa4d95fa93157da4b15f264257c18d95ee63557618d15d66205748d355cc3425718cd95be3315690cc14303194d98c510860413c680d559602a27080a47d40283240078e4e01d110804896c0110f9004036c00d025802158694156124d557093455124b152a62554398814f032a5370ca0f1802952380780920085368ca14d863452300a1590010562a50554292c56398c552862554318814ee32a5358ca0f160295228078090008561b10558ac38560a4d955693454e18c550662042080d548801e02180214ec32835380714ea328560007157e010561bd31584c4c560a5314e832855f00f157294055d80d157292c541188156c026521807808200855a807156601055a98d156663455b250156801c5590041578c4155d30e157094055b98c55026203c480d556203246d80a548401e020002155894055700d155892c5401881552026520807807c008554007154c01055418d154c634554a50154e01c552804155ec41556b0e155694055518c54fe6203fd80d55480323fd00a548001e01e802147e0285500041544935550a4b153e63d54d98954fc62041f00a547c01e01e00214c832851c807153433454d25014c46343c280d1538c4154db0e152693154624b14e663653098d15323363c200d547002a54c00440740085300ca146e01c5490cd14be31c52f0c714ba328549250107403454ab105528c38549a4c551692c5488cd94b831c41c80d546c02a548004407200852d8ca146a01c51a00714b462852c8c714b03284cc004151cc4c546a531518630545989136a34c52b8ca1514048519807150a63453e8cd14ac31c54118a14aa31c52a0c714a632854298d14a434054018a150463454018d14a633453e98d14a43405280c714f6010544250950e93554324b150864254198d550262a53f98a54fc62053e0d093643415390c794e031d5278c7127431453d00f90700293c00074c8e01201c00214ec63435380414ec94053a80c14f0c4153bb0e14e86365398cc54c031d5390c5106e0353fc807546401201b0020c86010538188106c03539580a546201e3950044c8201001a00214d462953398814be31952a8c5146001201900214da01053318814d832552f0c654a8314517804806200835380414d494053480c14ce62953318814c63195288c5106801d517004806000851480414c692c52e98954b462051400794c401101700207da01052fa4d54bc92c52e98954b262041880a544e01e01680214b694052d0c914b231852c00f144c0105298ca14a632852b18d94aa62952a18814a43365288c514a0032418007405800853724d54d692c53418ad4ca6205320cad4c23255300c7d4b831952b8c5549e31446d00ad05e029527007d492013512804944400f0ac80240560085260d0149633d49d0c5105c0293bf80754480120150021492334521a4d14600285230cc145e028520a4d1486940520a50147e33c5168cd14580105158071476c400fa810145401c51480714503341f6807144e01051aa50146864051300707da01c515a4d1460935517a4b145c6205168c954583195150c5145202a51400947da01e513806544c0081008cf148ec41522b0e148894152124d948093551f24b147a63151e189547462051c8cd947033151b8ca946c3255198c5146402a51880a544a028512002144204050f80d144232850f8ca1444634510013143c04050e80d1592c4156330e158894155ea4dd560936551a4d553c92c54e98dd52e63154b18ad51e62554498854f26205388ca94de3295268ca149431446c80dd05a0353fc00acefc029524007d44601e50e006ce5201332000482b0009014802143262850b0d014243340f8807141a01050a8cd142232850c99314283405080cd136231441600d4efa02939300743e0012014002142a31c0f7804142a34050b0d0542831d4d80c510560353be00a4e4a01d0f7004804e0085088c703da0105088d014243415080c7535e31441500d4ef602939200743d801201300210563403bd8cd10520403bd00d02b80105068d0535c31450600d54160290af804941400850d19354306294d6988142e34c5098d0141e3344140104ef203539180a43d601e507004541201001280203d00104fdb1013e66400f38041400c4c4fd310140c9484f9190134e0480f3004140af444ffa5313f29344f898d13b43404e70c9134c0480f280413fc94c4f38d0139a3244d281203c80100f180413e06340f1004140293c4f798d03c201050030e13dc6280f000403be0104ffa4d53fc92c4f698a93d46204ec8ca936c31e41380a4c7e01e2c2807496a0110ef00400440084fba4d13a43400ee80403b80104fda4f134803c0ed80413f4c384ec0cd134603c0ed00413f29404f18d013ae3284d101203b20104e88cd03b00104fba5013c43404e80ca03ae0104f00cd03ac0104da8c703aa0100ea00413de9404f998f134203c0e980413e4c384f719013ac3344e60c6134003c0e900403a20104f818c03a00104f7a4b039e0104f718d13aa31c0e700413e29404f699313be3404ea0ca13963184cf812039a0104ef0d0136831c4cf0120c7801c0e600403960104f519313ba3344e50c6133a0480e500413380480f500413cc6284f28c713b06344e898d13c29304eb18d0c760104ed24d53ce92c4e918d53c86324f198a93c46294f018813be32a4ef0c753ba3144d6010535403e4ee00d904c0293bc0074c740122c2004403e0084ec18a13ac3284ea8c713b06344eb18d13aa3404ed31013b264c4eb98a13a83284e898a13a26344e925013a06344e618a13923284df8c7137c31c4de8c713986344de0ca139031c4e10c7137a31c4e498d13783284e40c7138831c4e20ca138c6294e2988138631e4e10c5104a01d31c8048b0601100f0020c700104de8c7137a3284df98a537c6204de0c7937631441200753740122c1004403a0084128ca0b0431c41180a0b0201c4e724d539a92c4e598a93946204e38ca93823284e00c7937231c41100a4c6e01e2c0007537001100e002038a01c4cd80f03880104db253136a34c4da0ca13340480e1807136434c4d88d013603344d78ca135c0104d60d013543404d48041348c404d0990134ef444d1a4d13406344d230e13469404d0b0e13409404cd8c7133201c0ae00413363284cc00413323284cc004134cc414d2b0e13449364cf98d933c6294ce98813383414cd0c7932e01e0af804940ec4d5023105406c3850125353fa94c4fe25053f09364fb24d53ea92c4fa19353d86364f598a53d26204f40d053b63404e98cd939e32a4db8c9136631e4d68c6935604d4d4012932c04841080d4eee02931b0078afe01d0f480489680110e1004036a00d00d80203920484bf98a12b23284bf24d12b03344ab0c712f831c4c9b0f9324c384c619093226364c398d530c6294bd98a12de6204b58d053203364af0ca52aa3284a58c7527031449180f8eec01d31a8048afc01100c00213166424c498d52dc6204b50d0529431d49b8c5124403e3ba8074c680122be804402e0080e481212a831c4c618a53166204a98c7926c31440f8074c660122be00440240084c3a4d531292c4c298a92e66284b48d052a432a4998c5124203e40f00a4c640122bd80440220084c3b10130c9404c299013080304be98d13020284bfa4c92fc92c4be98812d03354be0ca929231d4988c512400324bd0068c620122bd004401e0084bd18d13049354c024b12f66344b38d052903294980c5123e03e3ba00a52f202646c0074c600122bc804401c0084ba18d12ec0284ba18812cc3354978c5123c0324b90068c5e0122bc00440180084b918d12ee9354baa4b12e66344b28d0525c31448e80f8fee0294b88098fec01d3170048aee011005802129e31c4b798a52dc6204b20d0529c31e4968c5123803e40e0074c5a0122bb00440140084b10cf039204848d80f12d06284ae8ca12cc6284b418d12cc6344b5a4d52d492c4b498d52ce62a4b298a52c86204ae0ca928c31d49f8c5123603e40d80a4ee201d3140048e42011003802128a31c4b119312886284b08ca12c00104a498a12ba3404a18c712ba6344af25012906344ae0d3128431c4ab98d12b29324ac24b12ae6204aa0cd92ac32a4a88c7929e31448d00c8ee001100300212a83284a88cd129e3284ad24b12aa6344a98d092a43354a80ca929c31448c80f8aea02946b8074ede0110028020c4e0104a498a12863283120040c460104a498d0c44010313004128a0104a198d12969354a524b129062a4a3988128c3414a20cf928432a49e8c5123003e40c80a4e4401d3128048e4001130f004000800849f0c7127cc3c4a03d2127e34c49e8c7127803c30e804126431c4988c7126a31c4978c712643344988ca125e32849d30f527263549c18a526e62049b0d092683324998ca526031e4970c7525a31448b80f925803549580c903001d3b7004400600849400f125034c49380d124c028492807124062848d0ca123c62849018d123c63448d18d1228010489004122801c489007124693549124b124263548f98a923a62948e188123634148c8ca923031d48b8c5122c02948a807522601248880440420084ca250d31e9354c724b131a6434c519093106354c198ad2f062a4b818a52da6204b60d0d2c63414af8cfd2b632b4a68ca929831f4a08c752763154950c5125204349200fd22003e46b00ad02e0293fa807ceda01d38f804cc380122b88044a1200f0ab002400400848324d11f263448524d0bea64047c18d11fe63447b18a11fc63447a98a121833c485253118e0344828ca1206010484310520ec383b424d520c92c47918d51fa62a47718811d83414820cc51b631e46c0c50ed003548100c8e3c01e2b800749660120aa8020be463447a18a11fe33047f18d11fa62847925011e262847b0cc11f4c382b5a4d51f292c47c19051ee63647a98a91e86204758d051c831946b8c50ad60353fa0078ed801d25900482a80083a9a5011e49343a119011e263446d0c70e3a01c3e318a11de94c3e198d11dc62825880409600103daa5011d89342dc99011d663425780411d234c4740cd11ce3283d724d0b626344700cd11c632846f0040b3063447198a11c06342d218a0b3063447018a0b2263446f18a0b5294047224d11c43404708cd11be32846e8040f1294046da4d11b43283ba18d11b06282ba8cd11ae3284873d1121a94d485a5090249413f2a501212935480a4d120092c47e1908eb06412f899011f663547998d11e062947698811d434d4730cf51ca33546e0c951b231e46b0c50fe602a3b580a4e3801e2b7807495c0120a9802118a62846224d11a801c461a4d11a663c45718d11a00284670071196941468a4d519e93245aa4b119a63244d18a511a62043e8d050cc3254210c790403143b500a4adc01d0918021196c3845698d91146204350d0508231e40f0c5119233c46380d117c01845e8c9118a01c46218c11783244608ca117e31c45f007117a6244530c9117892c45518a914a625443988117633542d8ca517431e45c8c751703142b680742a200846330e118692c44c18d515262a452189510c62043c0d051843324600cc516e3304388ca507e31e40e8c50ad801d0a8002116834045aa4b115062a442988116633d43b0cd507c31e40e0c5113094044b18a1160c404560cc1154330457b0e115c92c456990515663645498a915062043a8d050e03294328c650343143b3807429e0084518ca11446344530ca109031c450990114a33044f0c7114631c4510c911429344240c9113c934452310114064c44f98d113a31c41b8c7106a31c44c8cc106831c44a8cd112801044d30e113093644ba4b112c63644898810e83414498c9506c31e4250c7505e31c40c8c50e3602938d007429c00844898a11203484170c711126284420cc11186284418cf111031844418d11126404438c9110862844198f111c941446a4b111663e44518d510c62a40318a510a6204410cf90e63354320c650303144408104ecc01d0a680210fe93443e24d10f662843d00a10eec3c43f3d110fac3843525050f293e43c24d900693543b24b10ea63643a18a50e66204318c9504c3143b280a4ace01d2568044298008438a4d10e06343b48c910c46304370d310da3344360ca0a386283ffa4d10d201c435313100094043418c10b032842900410ae3344308ca10a201042e8ca10a001042e0cd10aa32842780410a83283b48c7109c01042b98d10c26283b48cc10be92c42f18a90ba62042e0cd50b63264238c7904a3144188c710b092c42b98a90ac62042a8cd50a83264188c7904831442924b10a262a428188109e3354270c9908a31e4118c510ccc38432a4d90c892c43199050c463242218a90446204300cd90b433442c8ca90a632842680410923304190ca109031c423004109062442318910929304238cd106231c422804109693c42518d108833041a8ca108063041e24c10666344190ca107601041d98910789304188c710740104180c71064624419189106a92c41a18810663254188c650603140a58021084c38420a50507e9363fda4d507c92c41e98c507262541c188106e32a41b0ca505e3284170c50ec80290a5002105834c4158d01054334414804104a3284120c71046010413a53104c3404110c9104092c40f990903c63540e98a8fee62940e188103634140d0ca903231d40c0c50ec601d2b3004429200846930e5198c38465250519093745b24d901e93545924b116263745398d913863344d98ad12462944798851006204390d050de3374358ccd0ce32b4260c9508631f4168c7905031b4108c5502e3143b100a4e3201f2b280749580130a4002101c9404049900ac801c2b1807102633c408b0e100c6204018d050203324000ca4ff631e3fb8c50ac401c4073130ac201c2b00070fc80342af8071018c41405b0e100a6204010d04ff431e3fb0c50e3001e2af0070956012404b130aba0403fa00d0e2a9343fc8c70e2e01c40324d100a6342ac0070954010401b1010049402ab80709520103ff9890a3801c3ffa4d0a3601c4002500ffc6302ab0070ff86303fdb100ff49403fc8ca0aaa0103fba4d0fec6342aa0040aba3403fa0cd102af4d40a3d11024c42407b10101a94240525010106423ab98d500e629402188100234d3fe8ca4ff031e3fa8c50fe604238b0078aa601c2540048fb46402a00070fb06283eb98a0fe033c3f8bd10fde9423f024b0fdc6423ee98d4fac6343aa98a4f946203d78d04f4c3253c60c78eec3143890078aa401d29f007028e0083efa4b0ea86293e49880f723413d28c94f1631e3ba8c50e2201e2a88074a7a01c0a30020a7801c3f58cf0a7601c3e21880fce31e3b480a4e2001e2a8007428a0083f4b0e0ea66353e19880f6a3413f40cc8fcc3303d70ca4f1231e3ba0c50ed00293878078a9e01d0a20020fc803429d0070a7201c3f1b0e0f846203da0d04fc43323d50ca4f0e31e3b98c50e1c01e29c0070fa262829b8070a6c01c3f024d4fbe92c3e818a8f826203d98cd4f0c31e3b90c50e1a01e29a8070e986283850070fbac4c3a9a500e966283848070fb29403ec0cc0fb4c383eca4b0fae6363ea98a8fa26203d68cd4f483193b80c502860083ea0c90fa86343ea9900fa63303e898d0fb6c383eb2500fa46363e81880f643413d60ca4f463193b78c50a9c0353b600a42840082998070e1001c39e18a0f9a3483bf8c70e0e01c3e318a0f803303e418a0f7e33c3e28c60f8a6343e31900f883243e018a0f7e63c3e5a504f949353e4a4b0f8e63e3e198a8f846293e09880f7c33e3d88cd4f443193b70c50f7a0413de00f8ecc02909f8020a4c01c2928070f709343db98a0a4801c2918070f5a9403dd3d10f5ec413dcb0e0f6c93e3daa4d8f689353d9a4b0f6463639b98a4f626203bc0c50eca0353830078a9401d290007094e01109f0020f5a63428f8070f5a9403d7bd30f5c9343d618d0a3c01c3d49890a3a01c28e0070f5293428d8070f549403d418c0a3401c3d224d0f423343cb8ca0f2c3283ca8ca0f489403ca0cd0f403283cd0ca0f2a6283d0a500f286343d018a0f386283ce18d0f3c9353cea4b0f3662a3cd1880f1e31e3828078f2a6283ca98d0f2e9353cb24b0f2862a3c99880f4cc413d2b0e0f469363d124b0f1c62a3cf8cd8f323343cc0ca8f2432838200a8e0401c3c81890e020103c78cd0e0001c39418d0f1c33037f8070f146303c418c0f066243c124c0f0a0103c18070f049303c63104f16c383c4a4d8f0e9353c324b0f086313c09894f006203958ca4efe3143b200d4e0601209e8020dfc01c37e8070efa34c3be0d00ef633437e00a0ef401028a8040ef034028a0070ee03282898040a240102888040a2001037d8040ee06343bb24d4eea92c3ba18a8ee66293b91880ee23413b78ca8e4431d3b70c50ec602937d0048a9201128680402780083b424d0a9c6403b618d0a9001c2a38070ed23302a2007094c0102a18040ed4c383b424d8ece63638d98a4ecc6203b28d04ec831e3b18c50e2801e2a1007094a0123f6b104fd8c383f524dcfca9363f0a4d4fbc92c3ee18dcf9e6363e718acea06293e61884f766203d80d04f563373d38cacf223253c68c7cefc31e3bc8c6ceee3153b68c50ed60373b100d4e2601f37c8078a8201d286007094801309d8020ebac403aaa4d0e9a6403a398d0e240343aa24d0e8c63438880d0eb6c403a298d0ebac4c3a9a500e886403878100e3c0343adb130e300343a9a500e846283a618d0ea4c403aab104ea8c383a9a4d8ea292c3a598d8e7862039b8d04e5631e3940c74e4431438d80d42740083a098a0e180283a7bd30e8062838580a0e8a9343a618a0e140283a62500e9ac4c3a22500e9662838480a0e2e02838aa4d0e5431c35700d0e8a9343a2a500e82c4039f8cd0e8ec413a330e0e889363a1a4b0e846362a698a4e8062039b0d04e7c3252710c74e4031438e80d8e3403535000a8a9a029251804836800e09c8020e1002839e18a0e7634838380a0e7093c2510040e7294839ba4d0e6c63438300d094201039a0d00e663343990ca0e620103978d30e5c3403968cd0e566343950cd0e0603439418d0dfe0340d98030dfc02837e80a0e4c34c3928d00e4833437e00d0df601c39118a0e4234c3900ca0df4028387a500e3c93438e8ca0e3693438d18d0e2803438c2500e2e32838aa4d0a9a63438a0100e1433438800c0e18c403852500e1003c3808040e0031c38280d0e0431838080a0e0002437f0100dfa03437d8100e24c41388b0e0e1e93638724d4e1a92c35718a4e166203848cd8a6632a3570ca4e0e3143830104e080253818048dfe01137e0034df40083b03d34ebef443af3134eb8c423ad3104eb2c383ac2508eae9363ab24d4ea09343a724b0e946423a498d8e9063539e98d0e7462039a8d34e603312708ca4e583253948c78e4e31d3918c64e3e31438e0108e3204138b00d8e2603537c80d09400120d90038270008379a504de493537624d0dc692c36d98a4d9662035a8ca8d543283390104cce0252008074c6a00837aa504dc492c36d18a4d9262035a0ca8d523283468104ccc0252000074c68008379b104deac38378a4d8dca9343611880cd80411ff8074c640083598ca0de6f4c3793130de294c3590ca0dda940376a4b0d8062033880d47fc01d3188020dd601c377b104ddcc383762500db063535f9880d1204137500c4ce00291fe8074c600083732500dcc92c35e9880cd60351fe0074c5e0083743104dcec38372a500d786203440104cd40291fd8074c5c0081fd0ca0dc204037000a0dc693537124b0d7462036f80f4d0c0351fc8074c5a00836c2500d423283500ca0db203036bb100daa03436db104db4c3836c24d8dac92c3681880d243143410104da80253230048c5600836898a0d3e328368b100da4f4c36818a0d3c32836418c0d7233434e8c70d9492c36418c8d8262a35f18a4d766203668cd8d6231e3568c74d3831c05b0c50d020353328064c8a0123150020d8062834d8c70d3431c3653100d3231c36398a0d8a31c363a4d0d8a9343643100d8c6283620c70d7a628360b100d8063435f3100d7a63435da500d72934340b100d2c31c3673108d98c40365a4d4d9292c36198f8d8463535f98a8d7862935d1880d703423580c78d5831d34a8c7016a31435b8104d000353320064c880123148020d66634359a500d62c4035ab104d68c3835918d8d4031d3580c50cfe04133480747ea0113138020d5ac403210040d5c6293561880cfc0411fa0074c920113208040c4a00835418a4d4862034d8c50cde0351f98044c480083519880d3231433d80d47e40113118020d4e0103542500d4c33035218a4d4662034b8c50cf40291f88044c4400834fb100d3462034c0c50cee0293100020d3493434c18d0cee93434ea4d8d3893434d98a4d3262034b8c50d2c03533b00a4c3e0081f68040d54935354a4b0d4a62b3511880d4232b3500c7cd3c31534a8c50cea03533700acd2801f329004c7d8011328003cc7800930f0020d2431d05a8c50ce80351f58044c3a00833e98a0d2093434798c0cf832833d8ca0d189343458ca0ce2940335a500d0ec3c33c8c70cf0634341a4f0cee31c340b100cec31c33e8c90cee93433e30e0cde93533da4b0cf462033c8cd8cf033133b0c5077c01131d8020d1cf443393104d1ac383362504d1493e344a4d8d1093534324b0d0a64234218f4d046293401880cfe32a33f0ca4cea32833a0c50cc60251de8074c74008338a4d0cde328338a50054201c337b1005400103393d30ce09343370ca053e01c335a4d0cd694013880704e00103363130cd49403348ca04de01c33100d0cb201c32c0070cbc02832b8070ccac4032e80a0cac01c32e00d0caa01c3312500cbc93433024d4cbe92c32e9880cb80351258074c7200832ba4d0cb293532c24b0cac31432a80d447001131c0020ccec4133330e0cc892c3318d044c832931b8c50cc203632d80d0cb402a32a0070ca43343278100c9a0343278ca0c9a32832818d0c9c04c3260100c960341138c703f401011318a0c923340fc8070c8601c322b100c8401c3218c503f40123210020c8e6203230ca43f231e3220c50c820280e28070c7a62831e8cf0c760340e20040c7601c31c80a0c7001031fa530c7c64831e0ca0c7404031b809038601c31898a0c4801c3118070c5e62831898d0c5e6343108c70c4001031524d0c3e0103130070c4c04031018a0c486293119880c4431431080c8c3e00831aa4d4c6892c3199908c6463531818a8c5c6293169880c5833e3158c74c523143140104c4e01e3128074c3c01c30e8020deec4137b30e0de894137824dcdd293637224d4dbc92c36e98dcdb862b36998a4d9e62135b1880d5e32a3558ca4d263283488c50ce604133680dccd002b3298094ca201f1f50074c9401b324004cc8001231b0024c38008305a4d0c14c4030d1890a8003430418a0c0ec4029f80d0c32f4430c2508c2294130824d4c0c9342fe24b0c2e64230b18f4bde6292ee1880b683412d58c94afc3142b200a8aa402929f00a026e008309a504bf692c2f718a4bb46202e18d04b543252be8c50ac602a2a880a4a7a02809b0020c22c41309b0e0c1e9362ff24d0bea6362e99880b5e3412bd8c50ac4028308bd30c20c4c307a530ac2028304a500c1662430530e0c1292c30418d8c0e6312e79880b663352bd0c5026a0083028ca0c08010306b104c18c383032500bd86352e71880b7c3413018cc4b643292bc8c50a9e0352b800a42680082b000a0bfe9402af80a0bfe92c2e61880b5c3352bc0c50c02c4130030e0bfc9402e59880b7a3412d68ca4aee3142af00a0bf43402fe24d4bf692c2f918a8b926202fc8cf4b763352bb0c50bd89402f498a0a680282fa0cc0becc382fa9904be66362f91880b723412d88ca4b523192ba8c50ad60292ae8078a9c01d0998020a660282f68cc0bd6c402f40cd0bdec412f730e0bd89362f524b0bd26362f19880b6e3412f38c94b1631d2ba0c50ad40350990020bc862829900a0bc8c402f2bd30bc662829880a0bb26302e400d0a6001c2eea4d4bb692c2ec98c8ba462a2e698a4b946202d40c64ae63142f000d8ad20292ae0078a9801d29780701700082eeb100ba26282e818a0bbac402e798a0a5c01c2968070bb6c402960070bb06282eb0070bb09342eb24d0bb2c402eb98a0baa01c2e618a0ba06342e824d0ba09342e93100ba26402e798d0ab601c2e6b100b986342ad0070b949402e424d0bc2c422efb100bbc9412ee24d4bb492c2ea18f8ba66352e718a8b966292e49880b6c3352d38c64ae43142e38108ad00292ac8078a9601d293807016e0082e2a4d0a4c02829280a0b849342e098a0b800282d9a500b5c9402ac00a0b78c3c29100d0b7093c2908070b88f442da3104b86c382d7a504b7e93e2df24d8b7a9352dda4b0b7463d2dc98d8b6e6292db1880b4c3252c20c50ace0352ab80a8a9402929000a093e0110988020b6693428f80a0b669402da3d30b649342d898d0a3c0282d724d0b5c9402d7b130b5a9402ab00a0b4a3342cd0ca0b260102cc8ca0b240102cc0cd0b483282c88040b3e3282c80040b50c402cf0ca0b1e0102ce8cd0b2a3282c70040b4a9402cc18d0b486282cfa4d0b449352d0a4b0b4062a2cf1880b3a3352c18c50b2e9342cd24d4b3292c2cc18a8b2c6202ca8cd4b043142c824d0b269352c924b0b2262a2c79880b1c3352c08c50b56c412d530e0b529362d3a4b0b4c6412c01880b463362ce0cd0b3632a2ca0ca0b1a0102c598d0a3203428c00a0a2e0282c48d30b103402c38cd0a2c03428a8070b063282c10c70b020102c2a530b083402c00c90a280282bd18a0a2601c2890070af06282bd18d0af06342aa8070a1e0102b9a4d0a1c0102bf24d4afa92c2be1908af66352bc98a8aee6292bb1880aea32a2ba0c74ae43142b300a4aa801e2a48074a1a01c0980020a9e9402b824d0ad66342a400a0a8e0282b68cc0a8c01c2b4b100a8a01c2a200a093c0102a18070adcc382b624d8ad66362b518a4ad06202b38d04acc3142a100a093a0122b118d0ac49402b024d4abe92c2ad0c50ab00352aa8020ab63282ada4d0ab8c402ad0ca0ab06342aa8ca0ac8c412b1b0e0ac26362af18d0aba3362998c74ab23142ab8104aac01d2aa0020aa03302a300a0a98c402a280a0a8803424e0040a860282a324d0a8e92c2a28c50a880352a18020aa4c412a8b0e0a9e9362a718d8a9a6292a59880a943412a48c50a900362a100d09360122a030e0a6e62029f8cc4a5c31428f80d4a2600829b1880a5831429280d4a2400829e00c0a7492c2950c50a4803529c8098a3a01d2888020a6e62929b1880a5031429180a4a200082993100a5a6202958c74a523142878020a5a934295a4d0a5263429824d8a5e93429718a4a586202950c74a5031429080a4a1c00829330e0a3e935292a4b0a486292919880a443312908c50a2a00828fb100a3831828e18a0a3a63428d8c90a3004028b80d0a2a03428798a0a266292891880a2231d2880c50a1c00829f24d4a7a92c29d98aca7062929a9880a6832b2998c7ca623152938c50a4003528f00aca3401f28c804ca2c00f28a0024a1a00830ab104c28c383092504c1c93730124d8bfa9352fc24b0bee6372f898d8be062b2f318a4bc46212e31880b6a3412d80cdcb5832b2c60c94b1431f2c30c6cafe3152b88c50ade0372b280d4aa602a2a080a4a1802824d004c25e00824c8c70a0004c2830100a0603427f8070a1004028280d0a040282800d04a1031424c004892e0102830d04a0a31424b004892a0102818d04a0431424a00483f80100ae0040a0064c27f8d302be01c0fd80403f801027e8d049f83140fd8048a1464d284988092631e2838130a0804028080d09fc01e27d80709ecc40275250099234c26e0d309e0c402608d309ea6302638d009e832827a24d09eac402798ca09ecc4c27918f09b034c2630cd09660342600d009e0c4c26b8d3097e33425580d09da34027719209d834826a8d0098834027531309a834c2618cd096403427118a09a634c25b8ca094602826900d09a234027381309a03402678d0099c64c2728d009c833427118d099a34025e8cc036200c26f24d09b693426d18a098e94025880a098094025500a09acc3c262250096002825100709a40402680cd099e32826ebd10992c4126e30e098294126ca4f89b093626ba4d49aa92c26a18d89a6629268988099c3252668c5099803e25780d895a03525480a894e029250807893e01d24c8068258008264310098a6402653d1098e93426218d0990c38263a50098ac382622500992f4c26324d098663426024d0980940260b13097e94025e0cd097432825e0d0097434025e993097634025c8cd096e63425aa53096204025801009626282580ca096693425918d095e04c25300a093c01c2568d3094a03424e80a095404025518d0956940254813094c03424e007094c0402538d3094a04024d80a044e31c251010094432825198d044c328250813093c03424e00a093c04024e010093e34c24e81009360340fe010092e03424a80a03f804024b810092a04024c8d3093004c24b01009280340fd80409f2f4d27c3d109eec4d278b1089dec41275b0e09d294227424d49cc92c27198c49c262a27018809be34d2658d3098434225f0cd897033125b0ca8968314257010895804125400d894803525000a8934029249809836000e0958020904c4022f99003cc00822e98a090062823fa4d08b83342473d108fc62822d8ca0922f442482508910941243a4d48fa93423724b091e64223118d48b463422498a487062020f0c9480231e1f00c5091a04218a81045fc04014880a84d202511000783ca00824525048da92c22418a486e62020e8c9480031e1ef8c507980411d7010052002a134009443c01e0f200205180402443104914c3824324d88e493422c98d88686201ff8c787ba31414b810451404017d80d843a01e0ee8020510040179810050a02814201005e40282443d3090ec4c243253073404c14381005e203414180a072e04017800a09029401c981005de0280ed80205ce03423fb0e0904c38240a4b090063622398a486462023e0c947fc31e1ee0c508fc03618980d45cc03423c00a843801e0ed00205c433423d80a05c002823da4d072003416f80a08f8c401c78d005bc33423d00a072ec4023c1900908c41241b0e08fa94022318d486262023c8cc484a3291fe8c787b63141e4010471c04023b80d862402916e80a043601e0ec802071604014100a08e69401c5010050202813f00d08e692c21818807f831e1ed0c5052c03513e00d08e202a10d00783b00081c5b1008e264023ab1048e8c38239250085e6202110ca47f631e1ec8c5078e0411c381008e003614a80a44f402810c80783ae00822b18a05b204023580c08d403c1c080d070034022a98a08ce03423480d04c492c23398a48d262022a0c7885c3141ec00203c492c2298c708ce9342290c708d693523524b08a262a21698807f431e1eb8c508d003423300a88ca01e23724d48da92c22818a88586202360cf47f231e1eb0c508c803c1e280d46fe03416c00a842e01e0eb002088e93422218a05ac04010880708c4c4c22325008866281bd01305aa03410800708bc9401bb81005a80280e9802059c03422e30e08bec3822f24b08ba63622c18a88ac62020e0c647a831422d80d862003516480d089e02a13c80784ce0190e900204f004016380a058a03422700708b06401b7810089a028162007058003422a80908a60282298ca03a26202298ca08aa63422a00d08a401c22b18d08a203c1b600d057e01c2270c7089c334227990089a32823030e08b494022c99048ae636228188084832920d8c647a63141e201046d604022600d861e02915f00a04ee01e133006439a0081fa8c706d404c10a80d04ec028107807088e93422218d07e631c15e010041a01c1f90c706d00401058070574034105007088e9401b2810057202810480707e231c1b200d041001c15b80d08889401b1010056c0281b080d040801c1b00d0040632822100d07da010224b104890c3822324d888a92c22198d887c6202208c947e831e2028c747d831c1e90c507860411af810056a03622000a841c01e114007440401c0e600206bc0341008c7087804021f18a087a3481f58c708760481ae810040001c21998a06b403421918a05680341ac80d08563301ac00a086c6282150cf06ae03421818a04ea0341aa00a056602821999008646341a980d056401c13a00a08606341a900d04e601c21700a085a0301a800a085662821518f085003421ca50487093521ba4b086a63e21a18d486262a21798a48586202148cf88343191e88c5084e03e1e100d469e03415880a84e401e13280643940081a7010069a040212a4d08486341a601308426241a58100694034210a4d069204021125008406301a401308389341578d0083203420680a068c34020600a055a33420580a08389401a28d0055832820500d08300281a20cd082402820598a05540341a180d083294020518d08306281a1010055202820a18a067e03419f00d067802820a18d0676034208807067402819e0ca067e9342088c7082c93520aa4b082662a209188080831e1f20c5078203519c80d082002a0ff80783900081f78c706700400ff007081662815380d066c03415280a081663419a80d054801c19a00a081a93520624b081462a20498807de31e1f18c5078003519980d054602a204007838e00820f310483ac3820da4d883492c20198a87c46201df8d046643401510cd83fa32a0e30c5082e03620780d081c02a20380a066204020200d07de01c20298d080633019801307fc9341f98ca07e43281fe24d07fc94015080a07f894013880a07f403c1f818d07de31c1f70c704e001c0fd00407e69351f924b07e26201f80c947de3191f70c5077c03515000a87da01e0e20020802c4120030e07fe9411fea4d87f69351fca4b07f06311fb98947ec6201fa8ca87e83291f60ca07d63141de810453e03613780a84c80250fc80483860080fe010065e0400fc007065c0400fb807065a34c0fb0ca07d204c1f401007ce0340fd804065803419580a06540281948cd07c80281f180707ca94c1f10c906500401ee18a07a832814f00d064a03419200a07b462813700d053a0281ee18d064003414e00704da0281ed18d063e03413600707b00281eb80c063a0280fa80405360281ea18d063803414d00706360340fa00406340281f024d47be92c1ef19087ba6351ed98a87b26291eb18807aa3411e98ca87a431d1e88c507a00421de00d463203414c80a84d601e13180643e601200d002079c93413080904c00241e5a4d0794628189a50061c02814b25005280281e330f062094018680a04be0181df0c7044a01c12f00607820341e000a077c32812e806079af4418ab104798c3814ba50479293e1e424d878e9351e2a4b07886361e198a47846201df8c9477a31e1de0c5061803614980a84b802411200783e201a0f5002075663c1dd18a07326341d824b073262a1bc8ca86b8314193802075ec381dc24d87306361c698d476e62a1db18a476a6281c198806f03361b48c746b63141a3806464c0081d524f07249341d998a06ec3341d93d107526301c898a06ea3281d818a075ec3814618d47506321c098806d031d1ac8c5068c01919280207126281c418a075a33c1d318d051c6281d08c705d29341ba0cd07403281d530e05d06281b98ca073e31c1cf0c705d06341b90ca06e231c1658ca074c92c17418a474a6201d20c786ac31419180205986281d024b059631c1d0a4b073e6291cf18806e431e1ce8c506440081d5b0e07529351d424b074e62a1d198a06e032a1d10c7473831c1aa8c5064200814431005e694014219007326341cb0c7072893017398d0724c3817018a05c49341c80070730c381cba4d472a9321c9a4b072263617318d06ca3291a98c5071e0251a700746400081c630e04fc6341c48cc071ac381c5a4d471492c1c418d84f86341a90c5069601d18f80206dc31c14724b070a6291c118806da31e1a88c5063c0081c124c070c9311c224c070692c16c98a47026201b60c786a03141c000c463a0081b18c706fa3341be0ca05ac9401b298d06c431c1bc8c7059c6341ba18c06ecc381b98c905986281ba24b059631c1658ca06e66341b90ca06e231c1628cd06dc3281b6a4c05803281bc30e06ee92c1ba98d859263413c0cd46e03321b78ca86d83141a6807468a00d18e00206ce62815d18d056e6341b080a06d2c3815e24d46d092c1b318c86ca62a1b218806c63361b10ca86bc3141b0006466201118d80206bc31c1ae0c706a831c1ac0c706ac31c1aa0cd056632813a0ca06a26241ada4b06b463515a18a46b26201ab8cc84ea3291aa8c986a631e1a90c746a03141a200346340081a718a069a3281a50c606946281a598d06923241a080d04c402819b807066c01c15698d066a0281a1807067401c15518d066a3281a18c7067a3281a024b067831c19e98806783281a0a4b067e62919f188067631e19d0c506560081528ca066e92c15398a466c62019a8c78668314195002068ec38157a4d468c92c1a298a86886201948c5068402a19c80a067001e19980706623280fe010065e03419700a065601c1950040658640194806064e31c1918c7064401014e8ca04da32818f189053632819324b053c62919298806483361370ca46423261900c7863e31d18e8c5063801e18d80446340081dcb0e4768c381d8a4dc5fc9351d724b075863714518d47366321cd18ac71c62a1c398a46fe6201bf0cdc6f63331bd0cac6d632a1b50c7c6be31d1ae8c5469e3141a600ac69001f1990064660013196803c65000918c8020628c4018ba4d062264012d80c062cf44189a4d062063412d0090628c38189a50061c04012c8090622c3812c006062094018681004ae01818718a061a32818abd3062493418798d061804c12b00905f493c17724d05a63341853d105f263017698a05a432818124f05d89341688cd05d6934175a4d05a033418298a45e893517524d060e63518318a460862816b8cd459e33415e8ca4560025174a4d059a3341808ca0598628180a4b059631c18130e05d06281650ca060031c18430e4606c3814418d45fe63217998a45cc62816c98805ac3291648ca057831d15a0c5055e01914f00205fa63417298a059032814431005e46281638ca04869341618cd05f032817d30e04846281610ca05ee31c11718a05f092c1168c705ee9341160c705f2c4012098a058232817b0c705e8c38179a5005e464017398d048693017730e0484624174a4c05d662915d8ca45c60251660ca05d292c1658c705d892d17524b05d0626173988057431d1598c505c401914e80205c802817080705c692c17000705c262017018a05c493416f80705e0935177a4b05da63517318d048262517298805723291590c505bc025150804853800816e18d05b49301600c705b693c16ca4d057e31c15da4d057032816bb0e057462815b8c705ac94015c98d056c31c16718d0586624169b0e058431816698c058c62a1680c7455c01916618a0598620166a4b059631c168a4b459e92c16718805943261628c78580314156803453600816324b058a33411718a058692c1168c705846341160ca058032816a24b05a463516498d05906201638cd458832a1608c6857e314156003453400815da4d057033415eb0e057462815b8ca057692c15d18d057092c15b98d0578c4015c98a056c328150004056631c1598ca05689341590c7055c63415580d03c40281540070560c3815698a0554028153807054c0280e8807055c92c152807055a63415200a054c328155a4b054a31c15524d054831c1530ca055092c1528c7054c6201528ca054e9341520c7055ec4015618a05520281518070542628150007053a31c14d807053a32814d8ca053c93414e0c7053401c184b1045fcc4017e30e05f664114398d45ea63217898a45ba62816c18805aa32915f0ca056a31d1588c5054401914f804853200814b24d052c94014a010052863414bb13052a940149813051094014298d04f2334146250050063413f98d051c62813e98a051ac3814424d451892c14218a84f86281458cc84f032a13a8c504dc008144b0e0510c4013d98a050a94014219004fc63413fa4b04fc62013e8c984e83141368020504935140a4b050063513e18d04f66201398c504e201213600204f294013c19004e001013a0c704e832813a98d04e632813898d04e001c1368c704da32813718d04d8328148b104520c38147a504514940143a4d850c92c14198d84f463413b8cd842a32913b0c744e431413780484d6008133a4d04b434012a80d047a0281300d0047802812c0cd0476028133a5004be34012b8ca047403412a00a04bc33412600a049603411c00704ba334011810049402811b807049203413100a046c01c11a80704b063411a00a04a601c123007048a01c11900404c2c3812d24d44c092c12f98a84bc62012e8c504a402a12200a047e01e11880704b263412180d03c402811800704b6c3812c18a0484028117807045c0280e880704b292c11680704b063411600a04b4c4012b98a0482028115807047662812100d04a603412118d04683281298c704aa94011d18d04a8628129010048202812718a048403412400d045a02812718d048e034116007048c02812280a045a328124a4b0484629124188048e31e1230c5048a0081170ca048692c1168c704849341160c704a0935127a4b049a62a126188049631e1250c5048803412080a844601e11c0c7047e040103007047662811780d046a03411680a047663411a00d045801c11980a04640281168ca046c92c11798a446a62011a0c78466314119002045c32811824b045a31c117188045a328117a4d045831c11ea4d447892c11d18a847262011c0c7846e31411880d045602a10300784d2c4113430e04cc936132a4b04c862a13198804b834012b0cd844432a12880d848003411f00a84540281138c7044a0401138ca044a32811180d040c01c11418d044c328112013044403010e24d04223341068ca041862810f98c041632810d24d041432810e250041233410d250043063c10398d040c31c109990040a31c10518a042294010498d03f401010518a041832410518d0408028106a4d441692c10498a84106201038c9440c3191028c504060190fd00483e800810080f03fe0340ff00703f80400fd00a03f00340fb80a03ea0400fa0070440c4110f30e043a94110da4d843293510ba4b042c63110a98a842862510918804203361078ca841c3291010ca04003140fe80943f201e0fd80643f20120fb00343e60080f780d03da0280f781003da0400f88d303e004c0f701003d80340f501003b89340ea0cd03c29400eda4d03ce63c0e98cd03ccc380f019003b46280e90ca03be6400e88ca03c46300e80ca03c292c0e78c703c06290ef988039c31e0e58c5038a01200980203b06280ee18c03b692c0ed18d03b06340e818d03a83300e9a4b039e3340e88c903a06200e78ca03a46340e70d003880100e58d003900280e3807038a6400e200703d09410f2a4d43c892c0f199043bc6400ee98d43b262a0eb98a43ac6200ea8d0439a32a0e60c743943140e480f838c0190e180480340082463104916c38244a50490a93723b24d88de935231a4b08c263722598d889462b21f98a4874621213188084633720f8cac80c3252010c7c7d431e1f30c6c7c23151e78c5077604118c010061603714c00d852402b13500a8452025110807c3e401e0f5806c3d20090e1002037cc400de250034204c0d001003100340bc80a035e04c0c380d02f00280cf010030c0340bb80a037cc4c0d7013030a0400ce80d02ec0280cd81002ea0340c200a0378c4c0d681302e80400cd00d03060280db98a03683280d601303240400be00d02f60280d581003220340c100a036231c0c801003020340b880a03540400c780d036e6340d98c7035204c0c701003000340d4010031a0340bf80a02e001c0d381003180340d301003160340da18d036631c0d281303140400bf00d036234c0d2013033c9400cda50035431c0d380703543280d3004034e3280d30040342c410d7b0e035c9360d698d83586290d5988035231e0d40c5034a01e0d2004833ec400ce1900344f440cf24d03366340c324d02ea6340cfb0e033c9400ce30e03369400d0bd30340c4c0c2a50033a9340ba19003346340cb24d03286340cb25003289400c78c7031801c0c78ca03160100c60ca03160100cc310432ec380caa4d83266360c918a43226200c80d0431c31e0c68c5031401e0c324d03086340c325003089400c4310430ec380c2a4d83066360be18a43046200c08d0430031e0bf8c502fc01e0be24d02f66340bba4d02ea6340bba5002ea9400bcb1042f0c380bb24d82e86360b998a42e46200b88d042e03140e03d3437ef440deb1083769420dd24d437292c0dc193436c62a0da988036432a0d80c7834604c0cc81083120400be80d02f402a0b780a02d29340b318d028e02809b80702d8c480a300a026c01c0a900a026a01c0b531202d29400a200d02aa02809a00702ba3410ab8c5025c0120a180702cc94009980d02a80280a100702b231c0a700d027402809c807028201c0b1b10028001c0b13d201d80400a680a027e01c0ae01002b664c0b00d302be01009680402b80100ae99202b63480a600d027c02809880702580100a580a02b23280a500d027a0280ab8d2029202809e00702600100a924f02886340aa98a02663340aa0ca02a493c0a880902960100a5807024692c0a818a829e32a0a70c7429a3140a600d42940120a480202863280a280902866340a0a4d0280c3c0a3a4d428c92c0a218a828432a09d0c7427e31409f00d427a01209e002027462809c8ca026a62809a98d026e93509b24b026862a0998ca826431d05b8c50262035098002025a0400968cf025c64809601002dac410b5b0e02d09360b399202ca6360b218a42c26200af0d242b43410ac0c782ac3140a980d829003409d80a027001e097807025601209098f01a231d05a0c5011a035025004803200808724d01c43340700c7024ec3c06f8c7021831c09430e024063e09318d822e63508b18a421662808098801f834107a0cf824a3360740ca41bc3280680c7416431404e01040f0035034806409201200c002024693e08f98f823263508018801f63410798cf819e31d0588c5013604104600d40d0019024004802e00808e0c7416031404580d408e01200b002023c62806e0ca023c634023004023893c022804024293c09024d423e92c08e98a81b632a08d8c7415e31404500d408801200a802022e93508ca4b022a62a08198a01b432a0558c500e2035021804802200808bb10022c94008a99001e433c0890ca415431404300d40ee01d021004802000808698d021c92c08698801f43350788cc821832a0658c7414e31404d00d40ec029020804801e00804c8d0021401c089a4f822293c08824d421e92c08598d01f23410780cf81943290530c5013004104280d421202503a8074080012007002014a31404200d40e001d01f804801a00808218d02086200520c500de02901f0048018008083a4f020c935082a4b02066340518c50106035037007407a01200580201aa31c07f80d020262908018801a831e0510c501fc03104080a407801200500201f46280738ca01f463407e24d41f692c07c98a81cc32a0640c7417c31404000d406e012004802018e01c06318a01ee32807b00401e26280778ca01e493c07898d01de63407580401d601c07a24d41e692c07818a81dc32a0768c741d831403f80d41d401200400201966280738d0018a31c07398d01d094006518d01cc34c0620c701ba33c07098d01c093007124b01c262006e0cc81be32a06b8c781aa31404b80d40e8029033803400c00806ea4f01b863406c0cd01b063006ca4f01ae33406a8ca01c893e071a4b01bc63406d8cf81b433506b0ca81a831404b01040fc03503980740cc00d002802006c01006718f006601006598a018a328019004006201006724f019893c06598d006001001a804018e01006298d0186028068a4f81a0935067a4b019a63e06518a81926200640d0418c33e0620ca817631404a81040fa03506100640680120280044056010002002017a31c060310017831c05ea4d0178c3c05fbd2017c34c05d8c7017403c015004017093405b24d016033c0540c7014e31c05818f01420240570cc01400240568c7013e0300520c701523340548cc015463c0540cd014e32805298f01483280508c9014031c04f8cc016ec3e05ab0f416863e05998d4164629058988015e33e0560cc81563290530c7814631d0510c5012804104f00c80f8029032803400600804d18a012e32804d18d013202404b98d009e01004e24d413692c04c18a812c32a04a8c7412831403d80d409c01201080200f4340049010011e62804598f011693c04498a011031c04324f00ec63404224f00de63404124c00e8634048310411cc38046a4f80f093504624b011463e03898d410e63204298a8106629040988010034103f8cf80fc32a03e8c740f831403d81040f403e032006403e00803b18a00e832803ba4f00ec63403a18d00f0c4003a98a00e632803798a00da31803824f00de6340360c600da63003618a00e294003718d00d632403398a00c602802c00700ae01c02b00700ce63402a80a00c401c02e00700b602802980700ac31c03198d00aa3280310c700bc31c02f0ca00c062902f98800ba31e02e0c500b6029026804803c00801680400ac31c02b0ca00b062902b98800aa31e02a0c500a6029016804803a008034a4d40d092c03318a80ca6200320cd409831e00e0c500c202a02d00a00b201e029007009e040027807009a02801680400a0328027013009802402398f006601c02098a006401c018807008c01c02318c008e93c022807007c62802124f008263401fa4f007c634017807005c328016804005801001a807006a04001998c8064629018988006031401780d405c019016803405800802524f809293502424b008863e02198d408062a01e98a407862001d8d0407432501c8c6407031401b810406c01e01a007405601c015002005004001380d004c02801000d0046c3c01030f003c01c00e8040048f48011190004204c00f80d00380180098d0002c33c0078c7000c01c00b18f0028c3c009a4f001831c00818f001e32800698f00183280030ca0034c3d00c98f803062900b988002a33e0090cd80223290070c7801631d0050c5001204100400f800e0350028078008011001802025293e09224d424492c08d18f823063508a18ac21062a08118a41fa62007c0d041ea33f0748cf81ca32b0698ca81a431f0608c7417231504e8c5012604104880fc0f203503900ac0d401f0288064096013014804804a00f00d802400400871e3105c76c3871ca505c449376eaa4d9b549356cc24b1b206376ab98d9a9862b69218a5a32621666188186c3415e70cdd72e32b5890c9559431f50d8c7941031b4ca8c5521e31446a80dd02c0353f900acec202937c007cc3601e28580749f401b249004c3820120b7003c254009000802000003f 20 6 13 12 1 6
def s18Data : (Nat → Nat × Nat) := fun i => decodeNode 12 25 0x7a271e8043928091c92943e3d00e723bd13908651c8a33de4200872180fb909285c7a642e3d92871f8d0f8f4087c7ac4100161c000b0e38e9282002f4de237a271a80438d807dc6af4ce237a2711bd138c1871c60642e30626711b0e38b9299c4634ce2a19471500438a867bc4601ee2400971200d7894011c4a010e2401e711a4dc005e89c3e010e2001f70fb107759899c3ac39dd631af0c80d7864069c32c38dd661c70724b7839871c28629e144967071883848c6dc1cf44e1019bf0700df839281bac94ce084a070498d3828021c1203ce0831beeb2533811281c0a03ce0419beeb31337f4699bfa940e001946fea5037f8021bfa333dd61956fb98837e403dbf2328df7008efb8cc7759299be6940df419e6f980df759899bd804cdec4a06f780a37b1281bda01cdec019eeb30e37a4c6dbd2940dd74a06f398d775d281bca01edd74a06f1804b75d259bc032ade031a6ec18d3778653bb0035dd831a6ed8077760651bb2008dd80086eb80cb75926c002f44dd20086e980fb749883b56c4cdd061ced580d7734069b9ac38dab496ee524b3729281b56c4cdc74a66e398df6ad299b8a337dab6266dea503708699b7a940dc01946dea5036f8021b7a333dab4a66dca5036e8679b72037dab4a06d625036d803db58940db40096d618d36b406bb5a634db000eed68ca36b8011b5a010dac0196d5a4d4005e89b50642da849aecca4b3665883b34c38d9a4966d100db688681b34c40da019b6cd0cab668023b34935d9b4966cd804366867bb3292c0016266c8a537645e99b2894cd9449aec8a503649259b2263700161c6ac30e3605259b02010d8c01e6c598df604039b12c38d85198ec28043618065b0a636d817a26c18cdf60406fb02940d5861c6bf9907561299af2940d7a31a6bd80435e8079af2637d5801a6bbb0e35b4051aea92cd743206b6a5035c8663ada640d6e19a6b780435b8065ada636d584966b0b0e35a4c41ad2634d614a06b10d03588c69aca328d6231a6b1804358867bac2620d584a66ae9903578c69aba337d584a66ac9903568c69ab2037d5831b000bd37535e89a9ac4cd546216a6b133540021aa203cd504a16a6b133538c85a9a62b001620e92b0e3495899a8e010d4801e6a3a4df494069a8ac38d3e4966a1a5034f9281a7e634d4000869f80cb4f926da4a935d3b49669da4b3495281a6e634d3831069b98db494657a4ac41d2761c693a5034c926da4e940d2e31a69798d34b866da4e935d2949669498d34a8c55a52334d27008e938c97494057a4a62900131468d0d33484021a42349d1a1a0e8e8103478025a3a348d1a00968d8123468c42002941ccd49ae66a4b3334c53a2201cd143106888043448035a22628d0f00ee8798fb335259a1a635ccd620683a50341cc81a0e010d0801868398af33526b9ea028d0449667a98a7400039a02620d0032067a98833f8c699ea940cfc192e7a99033d8c699ec334cf719467b80433d804d9ea62accd49ae7580a33c92599d6620cf031a67598d33b06519da010cec01367598a7334c539ca620ce519a67300433986639ca620ccd1a0671004338867f99a629cdc00e66f98833700219ba01acdc31466d0077368c799ac335cd601a66b804b35867d99a041ccd01a66900a334807f99a029cce00ee67004b33807d99a62000149a6648043328061992f45c3762166024db30126b980934cc049a66098a3308021982032cc07a261ba4d32fa4a197ac43c3749a65dbd132e987186e648cb84a1e1bbd13295e8996ac41ca561c652a4db29587195e92ccaf315657a4d3294c5394ac38ca761c655a4d729d25994e620ca700f65398a329405394a93ec3700865180f328926f86e940ca07a264ab107254c5193ac3ec9561e64d00d326987192af44c984a164a804325806592a936c377a2645bd13249883916034c9061c64598f3239285916010c8c019645a4d70dc069912c3dc8249ae4300db219879904c38c8261e641a4b320925986e643c3732063e98d31f40398fa63fc3731be1b98a31e9e898d8c38c6c7a263ba50b1b18718ea940c7231a63918a31c8c7d8d8330c7031b63618d31b98798da620c6c31b61b98af0dde898c4c38c6249a633a4fb18926d8c492cc6232163118db188c5386e628c5e00862f8123178c4386e628c5c61c626a50713525989a628c5831f62698a3158c6589a640c5431562698a71352618a2620c4d020e26804313807d89a620c37021e1bbd130f187187892cc3c3146230c73118c7d878628c4318e62198cb0f0c55878629c3c31061e0cab0f063b878314c3c02161b81030e0069870028c3801fe1b8d040064a186af4dbcf7a2e14a5070b926d85c935c2e49ae17a4d30b9e89852f44c2a61c61598a30a927d852f4cbcf4a0613bd12f3d29b79ef44c247a661030e3089881842628c2049f5e7a4d3079e8983ac4cc1b4a660da4d6f3d88380e034c1861c603bd1305928380ec39c0f49ae09b0e303d871822932c0f496607a50301d25980e010c0c199603a503020c69812010c08019603a4d2f3d28180ac48c0061e601b103000021802348c004965e7bd12ff98997fa635bcf61c5f03d12fe92837c0c39bf1314dfbb0e2fc52597e2c38bf24965f998a2fc8c657e2940be04965f01906f818717da640be83185f424b2fa8c697d2330be831b5f030e2f992817ca626be031a5f08042f886797c2620be031a5e7bd12f79e997aec38bdc4a05eda4d2f5d8717b2940bd831a5eb98a6f3d8817a6634bd43145e99882f3d2697a0634bd01a6de78cdc005e9b730f44b98626dcc24d2f29e8978ec38bc731f5e3b132e61e8978af4cbc46215cc30e2e6189978094cbc04a15cc3106ebc06977ac38baf4a0dd7b0e2ee1259770632bb84a05d7a4b2ebc639768010bb41995d7a502ec0c69762010bb00195d7a502e6189975894cbac3215cc24d6e9405175292cba500e5d30042e9804d74a934ba249a5d18076e88c61730629b984a05ce98d2e78c6973a620b984a05cd8d36e60669732342b98195800bd12e4d285726634b941a15c9b106c4d871626c4cb9049bd89b0e2e2187171692cb8b19b5c5a502e20c81712336b8849b589a4d6e1525970a92cb1319a5c1bd12df98716fc936b7e4965bf010adf8c83626f44b7c7a65bc30e2de92816f2934b7831bd89b106d958716cac38b724965b918dadc92816ca940b6f3205b798dad94c536ca92cb6a31adb51882da8c516ca634b683105b298a2d986836ca336b1361c5b118dad8926b68a940b60496da2989ad740536ba92cb454a05ad98aed152596a8635b544965ab1882d58c696a8620b543155a298a6d44c416a2620b4561c5a5a4b2d2cc55696620b4b01b5a58cd6d15871692c40b48195da298a2d1805768a334b13620d9eb0e2cf5281682936b3d4a059f98dacf468367a32ab1361c59d18dace926b63692cb1b4a059b98aec6d25966492cb3331059998d2cc8c55636629b2f3105979882c6d87165292cb293155949882ca406d652335b1b61c593b102c8d25964a634b243145918caec6c03f636935b1c49658e24d2c78c41638035b1c00f58d8ca2c4d883628c38b144a058ba4dac51259628641b14008d898c94005e9b59601cb1049e587bd12b2d89b596c4cb0a49e5850cf2c29885596c4cb0749e583b106b2c03960a948b020085818d22c0987159693dacb49b565b0f2bf926359694cafc496565b132be8c85596636acb31ad65b106bb40395ea630af461c576a502bc926d5da92caed49857798c6bb4c415da634acb31056598d2ba869b596934ae71945738d0ab2d2815c8328ae419b565a4c2b886815c0328ae0198d65b106b4d8715a6931ad3496569a502b6866d5a6935ad549656a9896b54c415aa334ad3008d698cc2b2cc79598630acc1985678cd2b3006959a030acc0155658c7c005883438010ac8318d63b0e287187158a941a1c7a655f3132af929957c01cabf00855f80f2af926f438c41ab101a55db0e2ac5259572940ab1318d58a502ac8c6956a01cab231a5598042ac8065562936a1c620d5200d2ab987154892caac4a055218c6a9128154a634aa800e55298d2a9802154a032aa449ad0e24d6a7d25953e010aa031ed4fa4b2870c6f438c41a9861c54c2502a6866d530011a98318d0e18ae871883520c38a90498d482502a4866d520011a90312d0e3132a29299514630a8a3125450122a28c43438942a7a49ad3d24b29e8c6950a642a7a31ad3d18d2a08c554f4634a80314d3d18829e8c694fa342a7a00853d80fa9e8c41438c41a7261c53925029d40614ea636a72198d390c529c8655438620a70194d0e24d69380214da325a6c49652725029a40614d262ba4e314d331882998c4149c32ba4e496531004698864b49c31fa4e49ad2ea4b2974c4b4ba319a4e4a052c0c929606314b003ca5818ad2718da940c534a0620a501945298cda9406294a0032a5018a527007e938651438340a4c19ed258c5287066949201fa1c620d120cc2919871448941a244a0521a4da891281482935a2419e51fa4b2890c63448625a2462051d988289066d448331a241955120c96891281468640a3418a51200aa890053448935a26496513188289864b44c319a2649a5158c5289805544c025a2600cd130022898051448008a2400f50e18d287465144204ca1d19450f810287406943a01ba1c18f0009936824c99432629a091a65048d0685068142a31da141a05048d0684068142231da1019a5048046824683414035a0a014d05002282802141231b001626ccb2522819e8940ac4199661c4cb2536659279402c38a0049acff24b27f929932c94199649e4fdb0e27e92813f29369964a04fba4d665925932c64d99631e4f9b0e27c92813da6309f04964f798d27b8c993da636996314ccb19327a8c4132c3419964964ee18a27946393ca6329dc3154ee18a67712613c26209dc1954ee0c767706293b80369dc1a04cb3102750c993a86349d83144ea18d27546813aa3289d419b4cb2502740c693a26349d01954cb24d66e12593706349cc3154dc18826e0c6939031c9c81954dc18a6708c413843289c418f4e10c5270865137031e9b8314cdd18826e865137a31e9ba18a4dd004a6e86393700119b81924cb25326d06993683289b418f4cb0d326b868135c3349ae1944d700426b863532c3409ac026ccb0d026a402135204a9967a24d3b10665d87132ec389a44a04d1a4da65d8713429409a031b4cb98a665cc4132e3419971944cd8c7a65c65133001099800f4cb812265862a00294391061f4c830e2640c6d32033699049ac8824b2440c8722062998b3104c5990a4412593126359106204c22502610c81308030984315c8824d65e405130292c9794994be24b25f0c412f832a97c31a4bc98d25e804d2f262a91049acb880a25d92592e262097431a4b898d25c804d2e2629910314cb718825b8c4122034391049acb224b2590c6b2c86349683154b218d2598c532c86209641a0c8819325806512c001096019fc882502570c692ba34c95c195c8824b25392652ac92c9563104ab0caa558c6929c3289541a14a70cd65386692a232a94e1944a78c5253865522031f91049aca124b2508c6929262a9423104a10d0650802128a33e94231a4a18caa50863b220f4893c1a649e30f24f863927803c93c18ac8830f64acc6b25662992b3104958d0a4ac63926a33292b194c958cd24c465126231e92b1944978c764ac62925603592b0194958c5244008722034c92501a49280a249403924a03f91049ac88a4b2444c6b22263492031548898d2478c532226209111a0c8898d246865522231d91118a48880a644403b22201c914009488807244802322203e91018a000bd1235929b1ac33c90c4a146b253242926b1acc4190261c48124b240865120a33190200848180ca4092691ac92c8d619847f98d23f4c511fa6428d631ac6b30e23d12591e86418f431b47a0cc23d8c551e86208f431a46b24d23c4c691e26298d64a647718a23b8c411ac9348eb31a4758d363586991ce3348e71944738cf635866b1ac9348dd3144718d023746691ba6288e019446e98a23780211ba3258d649a46d0ca236863d1ac6288d719446b8c5235806e00201c8d431e469b0e605d26b19a0288d04994668072338c6519ac3881761c465a50605c67919293781701a463b0e22dc03918a6308c449645b8cca2dc6511823318b718e45f00722f8c4917a92c8b819ac5c0c7a2e063b1703148b819845ba4da05d2591663408b419ec59a4b205cc6f02ec408b061c45424b22a0c831503308ac31b4540cc22a8c551506208a831b40b8ca229866114ac4089d18e4518c9228926914264c89d31a44ea4d227863913a633817315c0bb0e224c66113293689349644998da24c669128010894192c4998a605cc51120348890310c0ba50620525910262888c31f44098d6204c8110e63488819244398aa204c4110262888431e4418cfa20408310262081749a43fbd121cd8710e693487a31443d00a21e927d0e693687361e43ba4b21ccc6d0e66298733104398d0605d2690e063487019bc0b8d321b06690d832886c199c0bb1321a00390d2630868195c0bb0e213526d09a92c84d320c2698ca134c510c233684d49642d98aa16cc410b633585b19342d8cd213465509a92c85431542a188215066b0a8326854194426a4b2138c5509c62084e19ac270c9a13802109a32581749e42218d211126108a62484819a422989211802108a33084418fc0bb0e20b928305c63084049b41724b20b8c6305c93083a31241d80420e8c4b05c62082e1954170ca60b9259060620830192c1818920c86330603148301944170c520b863d02e34c8291a04148cd20a402105231b8174a64110d0208865104631c8230084118c9208862b02e92c81832140c18d6060c550306208181a0c0c0caa06063b03031481818a40b80d4005e9afe6f447f319e409b109fcd8710203328106203f9b132039284fe6c4180b61c405a501fcd8990126427f3314bf9a4d2014c6900a6207f3620401250200869afe69407fe49a3ff98c1ff8652fe66307fc6203fca501fe4650ff231e7f349a3fb18d1fd8628fe63347f40213f980ac005e88fdc33c7f04a13f71909fb9882ec4c3876219e3f5a4ddd89870fcc3327e618f3f38cc1f9926cec40347e461c3f10cc9f8926aec49357df4963efa4b1d89898fba63776261c3e830e1f5d258fae3307d831b3eba501f40c80fa66347d41983e998d9f40c68fa26207d031b3b118add88690f9a6217624a0bde24d5ef1258f786287c831f3de1901f10c68f8a3247c43153de18a5ef0c40f786287c031e3df8cf9ef0082f7803e7bc3103b13d11ec5870f629347b73143dba4f9ec526cf629357b14963d898d9ec4c40f623417627a63d624d1eb1280f5a6347ac19bbb12501ea1268f526307a8195bb13105e49870f249407a449b3c924b1e49280f406287a019b3c924d5e69258f3463479c3153cd1881e68668f2432a79249abc9a4b1e4cc68f2a62a7933103c98ca1e4864aec462479019a3c78cc1e3863eec4c4177f61c3bf98c1e2926cefe63078849abbfa4b1dfc020f0a63177f00e3c1a4c1e08c4aefe62077f18a3bf8c79d88698ef434077a19a3bd0041de8636ec434077818abb124d5db9258edc62a76e314bb71881db8682edc6347701953b70c51db8628ec463476c01bbb130e1d8c660ed293676331b3b19881d8c682ec631e76318a3b180d5d88052002f4d6f97a237cb135be5898ebac426f96263adb105be5870df29426f949b37ca4d5be5882ea2c3875149b3a8b101d49258ea29346f97a63a7a4b1be5898e9694074c3143a59909be4c6cdf26356f9620b9f30e1cf9280e8a93673e49639f18d9cf9880e8262073e19a39f8c95cf8c68df262873b1a439d9881be5290e6c93c73849a39b18d1cd869adf234073119a3988ca1cc4020e623316f91a63968d01cb4668e5a3256f931a3950cd1ca863cdf263472818eb7c8d31c90680e4833472418cb7c98a1c80698e4032872018a37ca4d1c74650e3a0426f949a38d18d1c68082df294071719438b80d9be5268e2804071401ab7cb105be9870df403071049b37d24d5be9258df4c4070c31037d2501c2866cdf403c70818a37d0105be8068e0a0256fa00937d0c61c08050e02024700008b7d0101bf4068dfa00d6fa02037d8021be8068df201f001620b0e30e1871870dea94161c7a6378b131bc5298de293761c620b7530e1ba9258dda9406ea00e37580c5ba926cc38c416e561c372a4b1b99280dca93561c49ab6fa4b1b7c080dc00286e001eb6fa4b1870c6ec3862b61c620b6a30e1b50060db29366d462036ba4b1b50068daa0256d4314b0e3d31b41880da26286d0310b0e3109adc66cd9ac406b749ab5bb101b29258d6ec406c449a36398a1b11268d8a31c6c431f35b98d5add880d806346c031535bb101af4c68d7a6296b74a035d9881add268d723426b7020b5b9881871882d60c386b04a035998d9ac1880d623146b019530e18a5ab1880d5a6206ac194b0e24d5a51258d289406a60083538cc1a98c56d286296a33103519881a50656d2831f69462034f8c55a5126cd2c934696314b4b24d1a68c40d2c63469818a34b00d5a58628d2801f69419430e0c75a48628c3893468f318347bd119d1870ce893468b194345a4f99d126cce893567461e343a4b19d0c84ce863d67449e34198a59d1880d0262067419533a0ca59d0648cfac3867649633b18819d866ccec33167649a33b8c519d8650ce8314674020b0e3d319b9280ce293466e6203378ca19b806ec38c4c6694a0335a5019a4650cd202b61c620b2a30e1951880cca92c6541a0b2a250198806cca893565c49632e24d1978c40cb803565c01a32a00a995126acaa92c65549a32b8c5195406acaa01c654012b0e0cd194803ec3863464b194327813192c650c9a04064b01a325806d870668c9201361c3103208ca5905880c8a31464118a3210021908050c8201261c4a631b99218dc678c7a32863700e31d81018dc050c7001063801231b802587126ac3a92c61d32130e98d5874c68c6262a61d31a31798a5874c40c3a33e61d18eb0ea4d18a8628c3a04161d00f30e810189803ac3a62961f31030f8c5187c064c3e62862000430f8071874010c3a00861c00f0009891869e88c2c94261632130b18f5859882a18c3850c61c309a505431e98c1ec4c60f4a6307a4dd431882c06c38603312305b0e181d258c0e636607318b03a50180c650c08010604198b01a4d9431882bfcc385fe4962ffa5017f926aa189355f94962fc8d017e867abf292c50c31ba8630e17c8c82be43305f431b2f918817c8c6ca1862b50c620af3b0e179c660bda9365e76202f5a4b179cc6cbce3345e8192af398a5431e98bc6c405e43142f19885431884b8e0365e06202e3a50571d880bba9355c76202eda4b171d880baa9345d83142eaa4d1758038baa63e5c731aae3b10173cc80b9e9345d031a2e798a971d880b986345cc314ae3a501728c40b8e9345c80212e39881431268b8af445b661c2db24d1700c50b800285c049f2db24d96d926ab6cc3c5bc4962db18f56d8c6cb6c93c5b8314adb18816d8682a18f4c5b14a02d9a4d16c4c68b6233750c6262d6a5016b9280b5a32b50c620ac6b0e163526cb1ac405a84962c69905635280b486285a419b2c6a4d5675258b3a62a59d49a2cf988167466ab3a33458d1952c6a4d5655258b2a62a59549a2cb988165466ab2a32858d49aac724b1638c54b1c9345903102c70cd5638020b1a32550c31a2c58c7d430698b0e34058719a2c38c6d431298b003405801942c08c71604020b0232458018aa8624d55c9258ae464257231aab918d15e8c54ae4634578314ab918815c8654ae431d57249a2b98c515c8628a1893457001ba8630e1598660ada93656631b2b318a5599880ad26205661a0ab30c5159806aa18c4155461c2aa2501588c6caa893555f4962af98d155066caa8c4055a49a2ad8ca1568628aa8634558020aaa0075550650aaa0085540152863105509870a8433055049b2a118d9508c52a84c4054c3102a10d05508628a840365424962a1a4d1518628a860355430042a180d1508052a18c3853f198a9fa4d5435258a1a03053c315a86a4b14e404ca7262950d314a9b18814d8c40a1a32b50d18fa86b1014c862aa1a93652849a29418a54a1268a5a62052849a2958c754a0c68a5231452818a286b0e1485258a426295213102908cc5484628a4203550d62028f80ad434c68a3662851c19228d807d434026a1a04051701a28b803d434068a2a00950d314a87188143863aa1c31450e3142878021438010a1a02850c00e80099353ecc409f631450802627d8d05414628a0a0404fb1a0a810c514080689f664c4ff1a627f80793ec6829f83144fc00e27d806c005e9a926f44493626a49b1313c98809e69344f419427998f13c9884926c4c4f0620a4999213b06809da3484ec61c249b1313a9284926935493026273a4b124c6809c83344e4318a4998d1388c549266204931a6a49a4d1379e88998c384cc49a26d18a136927c9989364cc49aa6630f13592589986364cc314a660101348c409983344cf1942678c9533062899803e4cc1a6249bd11329e98986c384c84a0263a4d130d87098a9404c431a2618d0924d89897e9404c04a025f8cd924cc989723404bc1a025c8d012e866897233149331a25b8ca924d29896a31449349a25798d12bcc509603284b0026257810924c69895a0414934a025498d12a80989520364931a6252810129808094a03549331a2508ca128809894202a4931a624d810127808093604049c01a24d80a524c69892804c49402024b810125008092a034494013249804c005e8891a94248d321246bd1123808491ac411c261c0e130e1229282384f4c486626243253121926e384c4147761c23bb0e11f92588fc63647e61c23f80d91f92808eec4047a49a23d80a11e86628ee64047801b23ba4d87098828e0c38470496239a5011c0c808e203647049a8e124d51912588c833d46449aa32a4b1194c408d203446549a23380a919403c8ca03c4644960e13131188c6e384c3844c61c22da4b116cc6c8b6c3845c01b22da501130c8289864045831b22618d1144c688a403445219422980711480788a262044c3202268cd113865089a03644c31b0e118ac709882880c384404a0223a4d910125888094044431b22000d110864a88002a4403148e118a10ec69087604043c02421d988470928284e93542749621398a10d8c7c84e63542732021918d10c8c5484e634430314a1380a10b806085a62042731421598f10a867c84e03442801f213988070926884863442419b8e125010812688426304201958e1310501d87080e94041c49b203a4b101d28083062841801b203a4d5041258820634414315208188104063882202a41001a20380a901d26a81092c40831a20598a9020c4081001e4080142038c94708c688060344041982018c7c7098827d6c383eb4a09f5a500ff926c7d69403fc49a9f580f0fe92587d66313eb3129f59880fac6547d63293eb49a9f6a4b0fb4c407da3253ed18c9f68c50fb403c7da3283eb18a1f58c787080987ce0403e701a1f38c6c7092987c40283e300e1f18c90f8862a3849353d04961e81908f40c6a7a06343dc3151e818d0f68c527a00283d80181eb9880f406827a06343d41951e80c74f406287a00423d018a0e124d0f39e88778c383bc49a1e518a0f2927c7789363bc49a9de30f0f192587786363bc3149de1880ef00687800283c01929de0ca0ef863c7783143bc0208e118a0ee98726329363b53151da98a4ed4c5076ac383193141d9bd10ec926e6326283b061c1d7a4b0c6467875a63731961c1ce30e0ea926a73892c39c3151ce24b0e90c4074831e3a43141ce0c74e7125873a92c3a03149ce9880e7462873a31c39c31918c98acc64c68732c3838f49a9c78c70e5926471e9303944961c7b0e0e48c6c71e01c3900129c798a8c65870710c3838c49a9c424b0e2066071263638831498ca4c4e00c5270a9303804961c024c0e08c4070003138031018c8cdcc646686f832837c19998c8cacc646386f2c3836c4961b630e0dd8c6c6d892c37431a1b88ca0dc46386e233236c1951b60ca0db92606da31436c19518c8c7cc658706c092c3603141b398c8d80c546c062036019b1b00ca8d800506c201936018e98c8c70d7862a63231c35c4961a818d4d40c406a031c3581991a80c70d5864c6a033435418f1a80c74d40c486a231435018a18c98a0d3465069a02b31931a1a498a0d2864869201f31961c199a4b0cccc5466662033318e1a180a8ccd25867492c34031499d1880ce8c4067a32833c18f19d0c50ce805066601e33349619a1880cd063c66831433400e1998064c6465066201331901a19700a0cb801e63264032900e1950040ca803065200931918e193a4b0c68c4063433631a18e1910040c8864c63431e31a18e98d1890c7862863401e31a00898d0020c680106320401c249a18bbd10c59e98618c383144a0189a4d0c3187062294031031a18618a0c3465061a04c30c01b8e13d10c29882532c392ff31a98218a4c10c5260a62830461c17fb0e0c0125860231c30031917fb100a64c685fac3829932094cb0e0be98805ec92c2f849a17b8c70bd8c64532c382f44a01791900bc8c525329352de49616f30e0bb8c6a5bc92d2e7314975a4b0b9d2585d26262e731017398d0b78c405bc0282e4496171a4d0b7cc405c26282e000e16f8094b78c505326342dc49e16ca4c0b692685b262029961c16ba500b5865253292c2bf61c16998d4afd25a59431d2d04961651880b292585966202cc18e1658c98b28c6857e6202bf19a95fa4b0b1866858a32a2bf49616198d0b0863457e3282c018a15f8ca0a6587057ac402b649615d98d0ae8c5056c92c2b831a15b8ca0ad863a5329342b21941598c70ac8628532c382b0620151a4b0ab8c6855a6282a3496155a4d0aa805054692c2a849a1521880a9865054a31c2a400e1518064a64c5054001c2a000914ca4d0a6865053a31c29a19414d8070a680105320361c2626149a500a5928052663429402614980ac7098824d6c3826b4a093598a0a3987051692c28b199145a5009ad870512c4028849b135a4b09ad28050864028431b135a4d49ed2584f663527b49613e98809f464c4fa63427b31013d98d09ad2804f064027819b1358c749acc684e63282741941398c509acc684e001c27000913598d09b06504da32826c00413580a8709882454c3822a4a0133a4d88a925845462a22a31011500a09898704ba92c25d31512e98809746284ba34022a61c12db10095d2584b263425831412b8cd88a92804a462825218e129810094806c45493524149612098d0938c5448262024118f1208c5090525848a62024518f1228c5091401048a034241496121a4d090805448203422a02011f80a88a926a45692c22b31a11d98a88acc4045631e22b18a115a4b08c8c4046431e23218a11900208c806845692c23049a11618808b865045a31c22c01511580a08a804a3846342221941138ca088865044a04c22201a11180c088803e384c411f331810fb0e07cd2823e694021c49b0f9a50086926a3e663c2184960f998c47ccc543e66251f332010998807cd2804223361f31950f98ca47cd26a40632420c49610198d0828c544066202031929018c6480c62840602820400c9018ca07cc0784023141f301a0ff00707f804a3e60401fc00c8f980a07e80243e60341f70140fb80347cc0803e801c1f40040f980787086983d804c1ec0200f781007b00803da0341ec00d8e101007a80123849411c331e0f3b0e079926a38692c1c33208e198c07892583c26291df3100ef990070cc6a3866301dc4960ed98d0768c543866341d83148e1988070c6823863301d44960e998d07386483a26201d01940e78d0073865438631d1c31a00e58c5070c07c3860281c700e0e3806470cc8038801c1c40090e18020708024002f4d16f7a20b7b1306f98842dec4c1bc4a10b7a4d45bd2582de64d16f31a0db98a85bcc402de6341b318e0d98ca85bc69836231e16f61c0d224d8690c6c3486291a43100d20ca06a863c3483141a41940d3004069803c3480121a40260b7bd10689e98334c4c19a61c0cfa500679268334c3819c4a00cd98d06680842dec4118a61c0c5250065926c31494019431b0c518a4628c4031434118a1940c78c7862862831432818b0080c580786280802dec4117e61c0bf250061926c2fc94018431b0bf18805f86822fc31e17e18a0bf00785f80682de93417b31a0bd80a85bd8822e0c381704a00bba4d85c12802ea6361703148b818805c06822e03141700140b7803c005882256c4816c61c095b1205a52802d293612b324095a500598c6c25662912b6200b1bd20588c4025634c15f0080af8d244acc902b601015c1a40ad8d044ac6502b231e12b1a40ab8c504acc502a832815401b095a4f05440482a262a1491950a48c7452462829203514900e0a5804852401029203412b49a89e24b04f004828a62a13c31a0a18ca84f1268282c3c14018a09e00d44f002427800813c01409598a04e465027201e12b49a89824b04c0c6826a62a1301950980c744c006a26000813000e09599204b067825a04012c009095802400527c004c3812561e09398d849466c24a93500249f091a4b000927823693511b49608d98d0478c5423693c11c18e88d98f800925823263500262008aa500454c8022a62b00249f0848ca4449278212935109496084a4b0430c4021832a10c31a084807042804a21262a00249e081a4d440d25820662010431a08198a4008c521fc6200fe01a07f80c43f8c400049350f949607c98d03e8c541f234100219407b00403d867e0049350ea49607524f03c4c681e262a0ea31a0778ca83a863a1d43140ea00e07580483a867c0049400e631a0738d3039865600493e0d449606a24b037cc401be9300e019506f98d03512781b86340dc19f06a0cd43512781ae6300d819a06b8ca83506501aa3140d41950010c7c00927c1849350c249606124f0338c7c18493c0cb31a06598a8308c401843410c20080638cf8308c6818a32a0c2014061806430863a004c400c07a405d0d302e926817ac3c0bc18e05d00f02e862a0049340b861f04f24d02d987a13c63e09e31a84f18a4278c4013c63c0b019f04f0cc02b863815a33209e19484f18f029c6601523340a71940538c78278c781483280a418e84f0c5027864814231c0a019804f80c827862800493509449604a18d026404813262a09431a04b8ca825063a128314094020801010024807e004c4107a314047b0e01e927c0f492c07a49e04598f81e8c5011031c08831903d24f0218c540f493c08431483d24c0208c400f434107a19f03d0ca81e863a0f431407a02083d00f81e806a004c4007349e03b18d01d8c500e663407419403980ac0092800d693c06f31a03798d01acc600da62806c192035807c00926a0a492c05231a03398a8148c400a433505231a0310c701880540a462905b31002d8ca017863c0b631405b01482d80a014803c0a46290533100298ca015863c0a6314053014829807014803200432804c00e027813013005009a02404c00980124f80a926a05492c02a49e02298c011803808a63e02a31a81524f0104c6808262a02a49e01f18d00f8c5205462002a1a08150c940a863205431402a02081500780a808006a01d02a31901618a40b0c4005831402c01a81600640b001a05800802c00e01500200a802400404002601a01300a009801e004f4801c61e0119900070098038c3c02001a00e007007402003a01801c00480130f400cc7c00662900331000198f005867c006c3c01349e0098cd800c65200663c00f1940078c7800cc7801832800c18e8018c5000c08200603e00301a8018ca001803c006011003004001802000801000203f000 i
def s18Tags := dagTraceTags s18Mask 59 (dagTagBases s18StockWords 0x3f8001fe0000fe000ff8003f801fff0000f8000f00001fffff000000000000001ffffff 0x124913354c2c551524bc1010e8511070410700061c0101861010c0204c000821c1a70102228100080c2060cc3 59) 9 s18Data
def s18States := dagTrace s18Mask s18StockWords 9 s18Data
def s18MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s18Moves := dagMoves s18MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Autos : DagMovesOK s18Mask s18Goal 21 s18Moves := dagMovesOfCheck (by decide +kernel)
def s18Check := dagCheckNode s18Mask s18Goal s18Chart (dagKnownCloses s18Goal s18Cuts) 3660 s18States s18Moves s18Links s18Sample s18Tags
def s18RootAt (token : Nat) : Bool :=
  let s := rootState s18StockWords 9 token
  !dagAllowedRoot s18Witnesses s.2.1 || dagLocal s18Mask s18Goal s18Chart (dagKnownCloses s18Goal s18Cuts) s ||
  dagRef 3660 s18States s18Moves s18Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18RootBlock0 : treeBlock 0 64 s18RootAt = true := by decide +kernel
theorem s18Roots : dagCheckRoots s18Mask s18Goal s18Chart (dagKnownCloses s18Goal s18Cuts) s18Witnesses (dagRef 3660 s18States s18Moves s18Links 0) s18StockWords 9 = true := s18RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block0 : treeBlock 0 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block16 : treeBlock 16 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block32 : treeBlock 32 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block48 : treeBlock 48 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block64 : treeBlock 64 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block80 : treeBlock 80 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block96 : treeBlock 96 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block112 : treeBlock 112 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block128 : treeBlock 128 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block144 : treeBlock 144 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block160 : treeBlock 160 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block176 : treeBlock 176 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block192 : treeBlock 192 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block208 : treeBlock 208 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block224 : treeBlock 224 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block240 : treeBlock 240 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block256 : treeBlock 256 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block272 : treeBlock 272 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block288 : treeBlock 288 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block304 : treeBlock 304 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block320 : treeBlock 320 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block336 : treeBlock 336 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block352 : treeBlock 352 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block368 : treeBlock 368 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block384 : treeBlock 384 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block400 : treeBlock 400 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block416 : treeBlock 416 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block432 : treeBlock 432 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block448 : treeBlock 448 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block464 : treeBlock 464 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block480 : treeBlock 480 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block496 : treeBlock 496 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block512 : treeBlock 512 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block528 : treeBlock 528 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block544 : treeBlock 544 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block560 : treeBlock 560 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block576 : treeBlock 576 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block592 : treeBlock 592 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block608 : treeBlock 608 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block624 : treeBlock 624 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block640 : treeBlock 640 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block656 : treeBlock 656 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block672 : treeBlock 672 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block688 : treeBlock 688 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block704 : treeBlock 704 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block720 : treeBlock 720 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block736 : treeBlock 736 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block752 : treeBlock 752 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block768 : treeBlock 768 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block784 : treeBlock 784 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block800 : treeBlock 800 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block816 : treeBlock 816 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block832 : treeBlock 832 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block848 : treeBlock 848 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block864 : treeBlock 864 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block880 : treeBlock 880 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block896 : treeBlock 896 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block912 : treeBlock 912 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block928 : treeBlock 928 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block944 : treeBlock 944 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block960 : treeBlock 960 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block976 : treeBlock 976 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block992 : treeBlock 992 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1008 : treeBlock 1008 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1024 : treeBlock 1024 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1040 : treeBlock 1040 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1056 : treeBlock 1056 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1072 : treeBlock 1072 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1088 : treeBlock 1088 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1104 : treeBlock 1104 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1120 : treeBlock 1120 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1136 : treeBlock 1136 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1152 : treeBlock 1152 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1168 : treeBlock 1168 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1184 : treeBlock 1184 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1200 : treeBlock 1200 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1216 : treeBlock 1216 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1232 : treeBlock 1232 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1248 : treeBlock 1248 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1264 : treeBlock 1264 7 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1271 : treeBlock 1271 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1287 : treeBlock 1287 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1303 : treeBlock 1303 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1319 : treeBlock 1319 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1335 : treeBlock 1335 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1351 : treeBlock 1351 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1367 : treeBlock 1367 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1383 : treeBlock 1383 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1399 : treeBlock 1399 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1415 : treeBlock 1415 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1431 : treeBlock 1431 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1447 : treeBlock 1447 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1463 : treeBlock 1463 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1479 : treeBlock 1479 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1495 : treeBlock 1495 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1511 : treeBlock 1511 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1527 : treeBlock 1527 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1543 : treeBlock 1543 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1559 : treeBlock 1559 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1575 : treeBlock 1575 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1591 : treeBlock 1591 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1607 : treeBlock 1607 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1623 : treeBlock 1623 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1639 : treeBlock 1639 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1655 : treeBlock 1655 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1671 : treeBlock 1671 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1687 : treeBlock 1687 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1703 : treeBlock 1703 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1719 : treeBlock 1719 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1735 : treeBlock 1735 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1751 : treeBlock 1751 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1767 : treeBlock 1767 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1783 : treeBlock 1783 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1799 : treeBlock 1799 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1815 : treeBlock 1815 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1831 : treeBlock 1831 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1847 : treeBlock 1847 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1863 : treeBlock 1863 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1879 : treeBlock 1879 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1895 : treeBlock 1895 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1911 : treeBlock 1911 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1927 : treeBlock 1927 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1943 : treeBlock 1943 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1959 : treeBlock 1959 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1975 : treeBlock 1975 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1991 : treeBlock 1991 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2007 : treeBlock 2007 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2023 : treeBlock 2023 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2039 : treeBlock 2039 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2055 : treeBlock 2055 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2071 : treeBlock 2071 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2087 : treeBlock 2087 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2103 : treeBlock 2103 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2119 : treeBlock 2119 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2135 : treeBlock 2135 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2151 : treeBlock 2151 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2167 : treeBlock 2167 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2183 : treeBlock 2183 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2199 : treeBlock 2199 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2215 : treeBlock 2215 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2231 : treeBlock 2231 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2247 : treeBlock 2247 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2263 : treeBlock 2263 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2279 : treeBlock 2279 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2295 : treeBlock 2295 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2311 : treeBlock 2311 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2327 : treeBlock 2327 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2343 : treeBlock 2343 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2359 : treeBlock 2359 15 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2374 : treeBlock 2374 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2390 : treeBlock 2390 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2406 : treeBlock 2406 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2422 : treeBlock 2422 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2438 : treeBlock 2438 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2454 : treeBlock 2454 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2470 : treeBlock 2470 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2486 : treeBlock 2486 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2502 : treeBlock 2502 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2518 : treeBlock 2518 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2534 : treeBlock 2534 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2550 : treeBlock 2550 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2566 : treeBlock 2566 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2582 : treeBlock 2582 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2598 : treeBlock 2598 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2614 : treeBlock 2614 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2630 : treeBlock 2630 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2646 : treeBlock 2646 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2662 : treeBlock 2662 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2678 : treeBlock 2678 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2694 : treeBlock 2694 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2710 : treeBlock 2710 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2726 : treeBlock 2726 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2742 : treeBlock 2742 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2758 : treeBlock 2758 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2774 : treeBlock 2774 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2790 : treeBlock 2790 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2806 : treeBlock 2806 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2822 : treeBlock 2822 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2838 : treeBlock 2838 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2854 : treeBlock 2854 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2870 : treeBlock 2870 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2886 : treeBlock 2886 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2902 : treeBlock 2902 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2918 : treeBlock 2918 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2934 : treeBlock 2934 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2950 : treeBlock 2950 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2966 : treeBlock 2966 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2982 : treeBlock 2982 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2998 : treeBlock 2998 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3014 : treeBlock 3014 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3030 : treeBlock 3030 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3046 : treeBlock 3046 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3062 : treeBlock 3062 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3078 : treeBlock 3078 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3094 : treeBlock 3094 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3110 : treeBlock 3110 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3126 : treeBlock 3126 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3142 : treeBlock 3142 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3158 : treeBlock 3158 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3174 : treeBlock 3174 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3190 : treeBlock 3190 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3206 : treeBlock 3206 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3222 : treeBlock 3222 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3238 : treeBlock 3238 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3254 : treeBlock 3254 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3270 : treeBlock 3270 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3286 : treeBlock 3286 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3302 : treeBlock 3302 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3318 : treeBlock 3318 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3334 : treeBlock 3334 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3350 : treeBlock 3350 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3366 : treeBlock 3366 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3382 : treeBlock 3382 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3398 : treeBlock 3398 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3414 : treeBlock 3414 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3430 : treeBlock 3430 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3446 : treeBlock 3446 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3462 : treeBlock 3462 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3478 : treeBlock 3478 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3494 : treeBlock 3494 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3510 : treeBlock 3510 3 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3513 : treeBlock 3513 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3529 : treeBlock 3529 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3545 : treeBlock 3545 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3561 : treeBlock 3561 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3577 : treeBlock 3577 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3593 : treeBlock 3593 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3609 : treeBlock 3609 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3625 : treeBlock 3625 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3641 : treeBlock 3641 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3657 : treeBlock 3657 3 s18Check = true := by decide +kernel
theorem s18Verified : treeBlock 0 3660 s18Check = true := (@treeBlock_merge 0 1831 1829 s18Check (@treeBlock_merge 0 912 919 s18Check (@treeBlock_merge 0 448 464 s18Check (@treeBlock_merge 0 224 224 s18Check (@treeBlock_merge 0 112 112 s18Check (@treeBlock_merge 0 48 64 s18Check (@treeBlock_merge 0 16 32 s18Check s18Block0 (@treeBlock_merge 16 16 16 s18Check s18Block16 s18Block32)) (@treeBlock_merge 48 32 32 s18Check (@treeBlock_merge 48 16 16 s18Check s18Block48 s18Block64) (@treeBlock_merge 80 16 16 s18Check s18Block80 s18Block96))) (@treeBlock_merge 112 48 64 s18Check (@treeBlock_merge 112 16 32 s18Check s18Block112 (@treeBlock_merge 128 16 16 s18Check s18Block128 s18Block144)) (@treeBlock_merge 160 32 32 s18Check (@treeBlock_merge 160 16 16 s18Check s18Block160 s18Block176) (@treeBlock_merge 192 16 16 s18Check s18Block192 s18Block208)))) (@treeBlock_merge 224 112 112 s18Check (@treeBlock_merge 224 48 64 s18Check (@treeBlock_merge 224 16 32 s18Check s18Block224 (@treeBlock_merge 240 16 16 s18Check s18Block240 s18Block256)) (@treeBlock_merge 272 32 32 s18Check (@treeBlock_merge 272 16 16 s18Check s18Block272 s18Block288) (@treeBlock_merge 304 16 16 s18Check s18Block304 s18Block320))) (@treeBlock_merge 336 48 64 s18Check (@treeBlock_merge 336 16 32 s18Check s18Block336 (@treeBlock_merge 352 16 16 s18Check s18Block352 s18Block368)) (@treeBlock_merge 384 32 32 s18Check (@treeBlock_merge 384 16 16 s18Check s18Block384 s18Block400) (@treeBlock_merge 416 16 16 s18Check s18Block416 s18Block432))))) (@treeBlock_merge 448 224 240 s18Check (@treeBlock_merge 448 112 112 s18Check (@treeBlock_merge 448 48 64 s18Check (@treeBlock_merge 448 16 32 s18Check s18Block448 (@treeBlock_merge 464 16 16 s18Check s18Block464 s18Block480)) (@treeBlock_merge 496 32 32 s18Check (@treeBlock_merge 496 16 16 s18Check s18Block496 s18Block512) (@treeBlock_merge 528 16 16 s18Check s18Block528 s18Block544))) (@treeBlock_merge 560 48 64 s18Check (@treeBlock_merge 560 16 32 s18Check s18Block560 (@treeBlock_merge 576 16 16 s18Check s18Block576 s18Block592)) (@treeBlock_merge 608 32 32 s18Check (@treeBlock_merge 608 16 16 s18Check s18Block608 s18Block624) (@treeBlock_merge 640 16 16 s18Check s18Block640 s18Block656)))) (@treeBlock_merge 672 112 128 s18Check (@treeBlock_merge 672 48 64 s18Check (@treeBlock_merge 672 16 32 s18Check s18Block672 (@treeBlock_merge 688 16 16 s18Check s18Block688 s18Block704)) (@treeBlock_merge 720 32 32 s18Check (@treeBlock_merge 720 16 16 s18Check s18Block720 s18Block736) (@treeBlock_merge 752 16 16 s18Check s18Block752 s18Block768))) (@treeBlock_merge 784 64 64 s18Check (@treeBlock_merge 784 32 32 s18Check (@treeBlock_merge 784 16 16 s18Check s18Block784 s18Block800) (@treeBlock_merge 816 16 16 s18Check s18Block816 s18Block832)) (@treeBlock_merge 848 32 32 s18Check (@treeBlock_merge 848 16 16 s18Check s18Block848 s18Block864) (@treeBlock_merge 880 16 16 s18Check s18Block880 s18Block896)))))) (@treeBlock_merge 912 455 464 s18Check (@treeBlock_merge 912 224 231 s18Check (@treeBlock_merge 912 112 112 s18Check (@treeBlock_merge 912 48 64 s18Check (@treeBlock_merge 912 16 32 s18Check s18Block912 (@treeBlock_merge 928 16 16 s18Check s18Block928 s18Block944)) (@treeBlock_merge 960 32 32 s18Check (@treeBlock_merge 960 16 16 s18Check s18Block960 s18Block976) (@treeBlock_merge 992 16 16 s18Check s18Block992 s18Block1008))) (@treeBlock_merge 1024 48 64 s18Check (@treeBlock_merge 1024 16 32 s18Check s18Block1024 (@treeBlock_merge 1040 16 16 s18Check s18Block1040 s18Block1056)) (@treeBlock_merge 1072 32 32 s18Check (@treeBlock_merge 1072 16 16 s18Check s18Block1072 s18Block1088) (@treeBlock_merge 1104 16 16 s18Check s18Block1104 s18Block1120)))) (@treeBlock_merge 1136 112 119 s18Check (@treeBlock_merge 1136 48 64 s18Check (@treeBlock_merge 1136 16 32 s18Check s18Block1136 (@treeBlock_merge 1152 16 16 s18Check s18Block1152 s18Block1168)) (@treeBlock_merge 1184 32 32 s18Check (@treeBlock_merge 1184 16 16 s18Check s18Block1184 s18Block1200) (@treeBlock_merge 1216 16 16 s18Check s18Block1216 s18Block1232))) (@treeBlock_merge 1248 55 64 s18Check (@treeBlock_merge 1248 23 32 s18Check (@treeBlock_merge 1248 16 7 s18Check s18Block1248 s18Block1264) (@treeBlock_merge 1271 16 16 s18Check s18Block1271 s18Block1287)) (@treeBlock_merge 1303 32 32 s18Check (@treeBlock_merge 1303 16 16 s18Check s18Block1303 s18Block1319) (@treeBlock_merge 1335 16 16 s18Check s18Block1335 s18Block1351))))) (@treeBlock_merge 1367 224 240 s18Check (@treeBlock_merge 1367 112 112 s18Check (@treeBlock_merge 1367 48 64 s18Check (@treeBlock_merge 1367 16 32 s18Check s18Block1367 (@treeBlock_merge 1383 16 16 s18Check s18Block1383 s18Block1399)) (@treeBlock_merge 1415 32 32 s18Check (@treeBlock_merge 1415 16 16 s18Check s18Block1415 s18Block1431) (@treeBlock_merge 1447 16 16 s18Check s18Block1447 s18Block1463))) (@treeBlock_merge 1479 48 64 s18Check (@treeBlock_merge 1479 16 32 s18Check s18Block1479 (@treeBlock_merge 1495 16 16 s18Check s18Block1495 s18Block1511)) (@treeBlock_merge 1527 32 32 s18Check (@treeBlock_merge 1527 16 16 s18Check s18Block1527 s18Block1543) (@treeBlock_merge 1559 16 16 s18Check s18Block1559 s18Block1575)))) (@treeBlock_merge 1591 112 128 s18Check (@treeBlock_merge 1591 48 64 s18Check (@treeBlock_merge 1591 16 32 s18Check s18Block1591 (@treeBlock_merge 1607 16 16 s18Check s18Block1607 s18Block1623)) (@treeBlock_merge 1639 32 32 s18Check (@treeBlock_merge 1639 16 16 s18Check s18Block1639 s18Block1655) (@treeBlock_merge 1671 16 16 s18Check s18Block1671 s18Block1687))) (@treeBlock_merge 1703 64 64 s18Check (@treeBlock_merge 1703 32 32 s18Check (@treeBlock_merge 1703 16 16 s18Check s18Block1703 s18Block1719) (@treeBlock_merge 1735 16 16 s18Check s18Block1735 s18Block1751)) (@treeBlock_merge 1767 32 32 s18Check (@treeBlock_merge 1767 16 16 s18Check s18Block1767 s18Block1783) (@treeBlock_merge 1799 16 16 s18Check s18Block1799 s18Block1815))))))) (@treeBlock_merge 1831 927 902 s18Check (@treeBlock_merge 1831 464 463 s18Check (@treeBlock_merge 1831 224 240 s18Check (@treeBlock_merge 1831 112 112 s18Check (@treeBlock_merge 1831 48 64 s18Check (@treeBlock_merge 1831 16 32 s18Check s18Block1831 (@treeBlock_merge 1847 16 16 s18Check s18Block1847 s18Block1863)) (@treeBlock_merge 1879 32 32 s18Check (@treeBlock_merge 1879 16 16 s18Check s18Block1879 s18Block1895) (@treeBlock_merge 1911 16 16 s18Check s18Block1911 s18Block1927))) (@treeBlock_merge 1943 48 64 s18Check (@treeBlock_merge 1943 16 32 s18Check s18Block1943 (@treeBlock_merge 1959 16 16 s18Check s18Block1959 s18Block1975)) (@treeBlock_merge 1991 32 32 s18Check (@treeBlock_merge 1991 16 16 s18Check s18Block1991 s18Block2007) (@treeBlock_merge 2023 16 16 s18Check s18Block2023 s18Block2039)))) (@treeBlock_merge 2055 112 128 s18Check (@treeBlock_merge 2055 48 64 s18Check (@treeBlock_merge 2055 16 32 s18Check s18Block2055 (@treeBlock_merge 2071 16 16 s18Check s18Block2071 s18Block2087)) (@treeBlock_merge 2103 32 32 s18Check (@treeBlock_merge 2103 16 16 s18Check s18Block2103 s18Block2119) (@treeBlock_merge 2135 16 16 s18Check s18Block2135 s18Block2151))) (@treeBlock_merge 2167 64 64 s18Check (@treeBlock_merge 2167 32 32 s18Check (@treeBlock_merge 2167 16 16 s18Check s18Block2167 s18Block2183) (@treeBlock_merge 2199 16 16 s18Check s18Block2199 s18Block2215)) (@treeBlock_merge 2231 32 32 s18Check (@treeBlock_merge 2231 16 16 s18Check s18Block2231 s18Block2247) (@treeBlock_merge 2263 16 16 s18Check s18Block2263 s18Block2279))))) (@treeBlock_merge 2295 223 240 s18Check (@treeBlock_merge 2295 111 112 s18Check (@treeBlock_merge 2295 48 63 s18Check (@treeBlock_merge 2295 16 32 s18Check s18Block2295 (@treeBlock_merge 2311 16 16 s18Check s18Block2311 s18Block2327)) (@treeBlock_merge 2343 31 32 s18Check (@treeBlock_merge 2343 16 15 s18Check s18Block2343 s18Block2359) (@treeBlock_merge 2374 16 16 s18Check s18Block2374 s18Block2390))) (@treeBlock_merge 2406 48 64 s18Check (@treeBlock_merge 2406 16 32 s18Check s18Block2406 (@treeBlock_merge 2422 16 16 s18Check s18Block2422 s18Block2438)) (@treeBlock_merge 2454 32 32 s18Check (@treeBlock_merge 2454 16 16 s18Check s18Block2454 s18Block2470) (@treeBlock_merge 2486 16 16 s18Check s18Block2486 s18Block2502)))) (@treeBlock_merge 2518 112 128 s18Check (@treeBlock_merge 2518 48 64 s18Check (@treeBlock_merge 2518 16 32 s18Check s18Block2518 (@treeBlock_merge 2534 16 16 s18Check s18Block2534 s18Block2550)) (@treeBlock_merge 2566 32 32 s18Check (@treeBlock_merge 2566 16 16 s18Check s18Block2566 s18Block2582) (@treeBlock_merge 2598 16 16 s18Check s18Block2598 s18Block2614))) (@treeBlock_merge 2630 64 64 s18Check (@treeBlock_merge 2630 32 32 s18Check (@treeBlock_merge 2630 16 16 s18Check s18Block2630 s18Block2646) (@treeBlock_merge 2662 16 16 s18Check s18Block2662 s18Block2678)) (@treeBlock_merge 2694 32 32 s18Check (@treeBlock_merge 2694 16 16 s18Check s18Block2694 s18Block2710) (@treeBlock_merge 2726 16 16 s18Check s18Block2726 s18Block2742)))))) (@treeBlock_merge 2758 464 438 s18Check (@treeBlock_merge 2758 224 240 s18Check (@treeBlock_merge 2758 112 112 s18Check (@treeBlock_merge 2758 48 64 s18Check (@treeBlock_merge 2758 16 32 s18Check s18Block2758 (@treeBlock_merge 2774 16 16 s18Check s18Block2774 s18Block2790)) (@treeBlock_merge 2806 32 32 s18Check (@treeBlock_merge 2806 16 16 s18Check s18Block2806 s18Block2822) (@treeBlock_merge 2838 16 16 s18Check s18Block2838 s18Block2854))) (@treeBlock_merge 2870 48 64 s18Check (@treeBlock_merge 2870 16 32 s18Check s18Block2870 (@treeBlock_merge 2886 16 16 s18Check s18Block2886 s18Block2902)) (@treeBlock_merge 2918 32 32 s18Check (@treeBlock_merge 2918 16 16 s18Check s18Block2918 s18Block2934) (@treeBlock_merge 2950 16 16 s18Check s18Block2950 s18Block2966)))) (@treeBlock_merge 2982 112 128 s18Check (@treeBlock_merge 2982 48 64 s18Check (@treeBlock_merge 2982 16 32 s18Check s18Block2982 (@treeBlock_merge 2998 16 16 s18Check s18Block2998 s18Block3014)) (@treeBlock_merge 3030 32 32 s18Check (@treeBlock_merge 3030 16 16 s18Check s18Block3030 s18Block3046) (@treeBlock_merge 3062 16 16 s18Check s18Block3062 s18Block3078))) (@treeBlock_merge 3094 64 64 s18Check (@treeBlock_merge 3094 32 32 s18Check (@treeBlock_merge 3094 16 16 s18Check s18Block3094 s18Block3110) (@treeBlock_merge 3126 16 16 s18Check s18Block3126 s18Block3142)) (@treeBlock_merge 3158 32 32 s18Check (@treeBlock_merge 3158 16 16 s18Check s18Block3158 s18Block3174) (@treeBlock_merge 3190 16 16 s18Check s18Block3190 s18Block3206))))) (@treeBlock_merge 3222 224 214 s18Check (@treeBlock_merge 3222 112 112 s18Check (@treeBlock_merge 3222 48 64 s18Check (@treeBlock_merge 3222 16 32 s18Check s18Block3222 (@treeBlock_merge 3238 16 16 s18Check s18Block3238 s18Block3254)) (@treeBlock_merge 3270 32 32 s18Check (@treeBlock_merge 3270 16 16 s18Check s18Block3270 s18Block3286) (@treeBlock_merge 3302 16 16 s18Check s18Block3302 s18Block3318))) (@treeBlock_merge 3334 48 64 s18Check (@treeBlock_merge 3334 16 32 s18Check s18Block3334 (@treeBlock_merge 3350 16 16 s18Check s18Block3350 s18Block3366)) (@treeBlock_merge 3382 32 32 s18Check (@treeBlock_merge 3382 16 16 s18Check s18Block3382 s18Block3398) (@treeBlock_merge 3414 16 16 s18Check s18Block3414 s18Block3430)))) (@treeBlock_merge 3446 99 115 s18Check (@treeBlock_merge 3446 48 51 s18Check (@treeBlock_merge 3446 16 32 s18Check s18Block3446 (@treeBlock_merge 3462 16 16 s18Check s18Block3462 s18Block3478)) (@treeBlock_merge 3494 19 32 s18Check (@treeBlock_merge 3494 16 3 s18Check s18Block3494 s18Block3510) (@treeBlock_merge 3513 16 16 s18Check s18Block3513 s18Block3529))) (@treeBlock_merge 3545 64 51 s18Check (@treeBlock_merge 3545 32 32 s18Check (@treeBlock_merge 3545 16 16 s18Check s18Block3545 s18Block3561) (@treeBlock_merge 3577 16 16 s18Check s18Block3577 s18Block3593)) (@treeBlock_merge 3609 32 19 s18Check (@treeBlock_merge 3609 16 16 s18Check s18Block3609 s18Block3625) (@treeBlock_merge 3641 16 3 s18Check s18Block3641 s18Block3657))))))))
theorem s18Blocks : treeBlock 0 3660 s18Check = true := s18Verified
theorem s18Known : Known s18Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s10Stock) s7Stock) s2Stock) s1Stock) s0Stock) s16Stock) s11Stock) s9Stock) s8Stock) s6Stock) s5Stock) s3Stock) s17Stock) s15Stock) s4Stock) s14Stock) s13Stock) s12Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Stock : Lower s18Mask s18StockWords s18Goal 10 := by
  apply lowerDag _ _ _ _ s18Autos _ _ _ s18Known _ s18Roots s18Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s18StockWords; decide +kernel
  · decide +kernel
  · simp only [s18Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end PEqualNP.Outside.L_meta_60645

open PEqualNP.Outside.L_meta_60645 in
theorem PEqualNP.Outside.L_meta_60645 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 9 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (50973 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  rintro ⟨C, fan, size, eval⟩
  let pair (r : Fin 21) : Fin 6 × Fin 6 := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 5)].getD r.val (0, 0)
  let raw : List (BitVec 21) := [0x3f, 0x7c2, 0x7884, 0x39108, 0xd2210, 0x1a4420]
  let goal : BitVec 21 := 0x1b9d
  let stock : List Nat := [0x3f, 0x7c2, 0x7884, 0x39108, 0xd2210, 0x1a4420]
  have checked : Lower (fullMask 21) (stock) goal.toNat (9 + 1) :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s18Stock
  have root := promiseLowerStock (raw := raw.map BitVec.toNat) (by decide +kernel) checked
  refine twolitLower pair raw goal 50973 ?_ ?_ root C fan size eval
  · decide +kernel
  · decide +kernel

