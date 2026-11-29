import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60785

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
def sGoal : Nat := 0x6ee77
def s0Mask : Nat := 0x128029
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [0, 3, 5]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0StockWords, 4, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 15, 17, 0, 0, 0, 0, 0, 0, 0, 0, 3, 20, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], rfl⟩
def s0Sample : (Nat × Nat) := (0x1844280f0181428000a044060f0a0140600, 8)
def s0Witnesses := unpackWitnesses s0StockWords [2580, 262147]
def s0Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x84142 0xd8a202080e003 5 2 10 2 1 3
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x45c6 i
def s0Tags := dagTraceTags s0Mask 8 (dagTagBases s0StockWords 0xaacc33 0x5aa5a5 8) 3 s0Data
def s0States := dagTrace s0Mask s0StockWords 3 s0Data
def s0Move0Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149c8a4039a25a92139a301b10f 5 i.val)
def s0Move0Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149c8a4039a25a92139a301b10f 5 i.val)
def s0MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := [([([(0x100008, 0), (0x1, 15), (0x20, 12)], [(0x8000, 15), (0x20000, 12)])], s0Move0Map, s0Move0Inverse)]
def s0Moves := dagMoves s0MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Autos : DagMovesOK s0Mask s0Goal 21 s0Moves := dagMovesOfCheck (by decide +kernel)
def s0Check := dagCheckNode s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) 3 s0States s0Moves s0Links s0Sample s0Tags
def s0RootAt (token : Nat) : Bool :=
  let s := rootState s0StockWords 3 token
  !dagAllowedRoot s0Witnesses s.2.1 || dagLocal s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s ||
  dagRef 3 s0States s0Moves s0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RootBlock0 : treeBlock 0 8 s0RootAt = true := by decide +kernel
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 3 s0States s0Moves s0Links 0) s0StockWords 3 = true := s0RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block0 : treeBlock 0 3 s0Check = true := by decide +kernel
theorem s0Blocks : treeBlock 0 3 s0Check = true := s0Block0
theorem s0Known : Known s0Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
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
  · simp [s0Cuts]
def s1Mask : Nat := 0x99c0
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [1, 2, 3]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 5, s1Goal)
def s1Cuts : List (Nat × List Nat × Nat × Nat) := []
def s1Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 11, 15, 6, 6, 6, 6, 6, 6, 6, 6, 6, 7, 8, 12, 7, 7, 7, 7, 7, 7, 7, 7, 7], rfl⟩
def s1Sample : (Nat × Nat) := (0x100f0382c18060383c180b04018180f0402c0e06, 9)
def s1Witnesses := unpackWitnesses s1StockWords [5639, 265223, 527368]
def s1Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x40e1 0xb881b142020007 5 2 11 1 2 4
def s1Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x22e i
def s1Tags := dagTraceTags s1Mask 9 (dagTagBases s1StockWords 0x4912449 0x579ebab 9) 4 s1Data
def s1States := dagTrace s1Mask s1StockWords 4 s1Data
def s1Move0Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307a928339ac3aca418440 5 i.val)
def s1Move0Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307a928339ac3aca418440 5 i.val)
def s1Move1Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149c9cd5a9273460c43ca410460 5 i.val)
def s1Move1Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149c949346087b9a762ca408c40 5 i.val)
def s1MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := [([([(0x8080, 0), (0x40, 5), (0x100, 4)], [(0x800, 5), (0x1000, 4)])], s1Move0Map, s1Move0Inverse), ([([(0xc0, 5), (0x800, 4)], [(0x8000, 9), (0x100, 1), (0x1000, 4)])], s1Move1Map, s1Move1Inverse)]
def s1Moves := dagMoves s1MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Autos : DagMovesOK s1Mask s1Goal 21 s1Moves := dagMovesOfCheck (by decide +kernel)
def s1Check := dagCheckNode s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) 2 s1States s1Moves s1Links s1Sample s1Tags
def s1RootAt (token : Nat) : Bool :=
  let s := rootState s1StockWords 4 token
  !dagAllowedRoot s1Witnesses s.2.1 || dagLocal s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) s ||
  dagRef 2 s1States s1Moves s1Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1RootBlock0 : treeBlock 0 8 s1RootAt = true := by decide +kernel
theorem s1Roots : dagCheckRoots s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) s1Witnesses (dagRef 2 s1States s1Moves s1Links 0) s1StockWords 4 = true := s1RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block0 : treeBlock 0 2 s1Check = true := by decide +kernel
theorem s1Blocks : treeBlock 0 2 s1Check = true := s1Block0
theorem s1Known : Known s1Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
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
  · simp [s1Cuts]
def s2Mask : Nat := 0x104cc0
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [1, 2, 5]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 4, s2Goal)
def s2Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149c9cd5c60c79482181493a026 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 4 := by
  apply lowerRelabelMasked s2Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s3Mask : Nat := 0x128540
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [1, 3, 5]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 4, s3Goal)
def s3Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307b9ac594831014941c26 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 4 := by
  apply lowerRelabelMasked s3Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s4Mask : Nat := 0x12d800
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [2, 3, 5]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4StockWords, 4, s4Goal)
def s4Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307a92831483081cd61c4b 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4StockWords s4Goal 4 := by
  apply lowerRelabelMasked s4Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s5Mask : Nat := 0x1f8000
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [3, 4, 5]
def s5Fact : (Nat × List Nat × Nat × Nat) := (s5Mask, s5StockWords, 5, s5Goal)
def s5Cuts : List (Nat × List Nat × Nat × Nat) := []
def s5Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[15, 17, 18, 15, 15, 15, 15, 15, 15, 15, 15, 15, 16, 19, 20, 16, 16, 16, 16, 16, 16, 16, 16, 16], rfl⟩
def s5Sample : (Nat × Nat) := (0x261208044280f0804828110983c281209844200f, 9)
def s5Witnesses := unpackWitnesses s5StockWords [8724, 269840, 533523]
def s5Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x60c183059a3260c08100781 0x5b1850184810431c3e20331e2b192314181d100d08080007 7 3 11 4 1 5
def s5Data : (Nat → Nat × Nat) := fun i => decodeNode 4 15 0x6310061c08331c5c402c7858c8b14103a203440408070 i
def s5Tags := dagTraceTags s5Mask 9 (dagTagBases s5StockWords 0x24a48db 0x57b56a1 9) 4 s5Data
def s5States := dagTrace s5Mask s5StockWords 4 s5Data
def s5MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s5Moves := dagMoves s5MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Autos : DagMovesOK s5Mask s5Goal 21 s5Moves := dagMovesOfCheck (by decide +kernel)
def s5Check := dagCheckNode s5Mask s5Goal s5Chart (dagKnownCloses s5Goal s5Cuts) 12 s5States s5Moves s5Links s5Sample s5Tags
def s5RootAt (token : Nat) : Bool :=
  let s := rootState s5StockWords 4 token
  !dagAllowedRoot s5Witnesses s.2.1 || dagLocal s5Mask s5Goal s5Chart (dagKnownCloses s5Goal s5Cuts) s ||
  dagRef 12 s5States s5Moves s5Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5RootBlock0 : treeBlock 0 8 s5RootAt = true := by decide +kernel
theorem s5Roots : dagCheckRoots s5Mask s5Goal s5Chart (dagKnownCloses s5Goal s5Cuts) s5Witnesses (dagRef 12 s5States s5Moves s5Links 0) s5StockWords 4 = true := s5RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Block0 : treeBlock 0 12 s5Check = true := by decide +kernel
theorem s5Blocks : treeBlock 0 12 s5Check = true := s5Block0
theorem s5Known : Known s5Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5StockWords s5Goal 5 := by
  apply lowerDag _ _ _ _ s5Autos _ _ _ s5Known _ s5Roots s5Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s5StockWords; decide +kernel
  · decide +kernel
  · simp [s5Cuts]
def s6Mask : Nat := 0x99cf
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [0, 1, 2, 3]
def s6Fact : (Nat × List Nat × Nat × Nat) := (s6Mask, s6StockWords, 6, s6Goal)
def s6Witnesses := unpackWitnesses s6StockWords [7683, 267783, 527367, 786435]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6StockWords s6Goal 6 := by
  apply essentialLift (witnesses := s6Witnesses) (cut := s1Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s1StockWords) (by decide +kernel)
  · exact s1Stock
  · decide +kernel
def s7Mask : Nat := 0x104ce7
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [0, 1, 2, 5]
def s7Fact : (Nat × List Nat × Nat × Nat) := (s7Mask, s7StockWords, 5, s7Goal)
def s7Witnesses := unpackWitnesses s7StockWords [2580, 267284, 527367]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7StockWords s7Goal 5 := by
  apply essentialLift (witnesses := s7Witnesses) (cut := s2Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s2StockWords) (by decide +kernel)
  · exact s2Stock
  · decide +kernel
def s8Mask : Nat := 0x1f8039
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [0, 3, 4, 5]
def s8Fact : (Nat × List Nat × Nat × Nat) := (s8Mask, s8StockWords, 7, s8Goal)
def s8Cuts : List (Nat × List Nat × Nat × Nat) := [s5Fact, s0Fact]
def s8Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 4, 5, 15, 17, 18, 0, 0, 0, 0, 0, 0, 3, 16, 19, 20, 3, 3, 3, 3, 3, 3, 3, 3], rfl⟩
def s8Sample : (Nat × Nat) := (0x184828110983c20050181028000a04826110803c06050a01026000984820110183c28050981020000804806110a03c2605080100600, 24)
def s8Witnesses := unpackWitnesses s8StockWords [2580, 262147, 531984, 795667]
def s8Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xa4148290520a4148290520a4148290520a2344288510a03402714e09c1346684d09832c650c9192111620431843046084108210420841082104200be27c0f45bb370668bd1782874c48ccf29a428c3980e801 0x1d00e390106ec50e0ca1b98c300285e020d8041a808366206a63ac4c51a00eb300864638c8ca188082f01060c48bc0a15c9a2992c5cc4a80c95698e9731426054b24b15b102a3252a628a64b12994a8319286289e4b13313256204263c7cc64d18a1001e486508c0411498213341e038824b0fb14996203c65474040e4981b6343465064c60c313176202c65454c78a18a0e01227258498948b10100291e022380206c968c92c16c56298a84b100832b0e65218c9c298f843190662a08c50080f0000f 11 4 12 6 1 5
def s8Data : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0x72f010acca2931899881e31d78075e00878ca1b01069891002841894d31d364b0b6202cc94b92c28c64a92c21898862020ca070101e4c063341a4b0562914ca85010164c0463410ca043181189836200cca8331e0cc50392c098942620080a4201108020292d064b0162b058a8162004cac132904c9c131f04c64131504c50101e0403c0 i
def s8Tags := dagTraceTags s8Mask 24 (dagTagBases s8StockWords 0x5145148a28a26186181c71c7 0x67398c319ce698c673884211 24) 6 s8Data
def s8States := dagTrace s8Mask s8StockWords 6 s8Data
def s8MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s8Moves := dagMoves s8MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Autos : DagMovesOK s8Mask s8Goal 21 s8Moves := dagMovesOfCheck (by decide +kernel)
def s8Check := dagCheckNode s8Mask s8Goal s8Chart (dagKnownCloses s8Goal s8Cuts) 59 s8States s8Moves s8Links s8Sample s8Tags
def s8RootAt (token : Nat) : Bool :=
  let s := rootState s8StockWords 6 token
  !dagAllowedRoot s8Witnesses s.2.1 || dagLocal s8Mask s8Goal s8Chart (dagKnownCloses s8Goal s8Cuts) s ||
  dagRef 59 s8States s8Moves s8Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8RootBlock0 : treeBlock 0 16 s8RootAt = true := by decide +kernel
theorem s8Roots : dagCheckRoots s8Mask s8Goal s8Chart (dagKnownCloses s8Goal s8Cuts) s8Witnesses (dagRef 59 s8States s8Moves s8Links 0) s8StockWords 6 = true := s8RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Block0 : treeBlock 0 16 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Block16 : treeBlock 16 16 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Block32 : treeBlock 32 16 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Block48 : treeBlock 48 11 s8Check = true := by decide +kernel
theorem s8Blocks : treeBlock 0 59 s8Check = true := (@treeBlock_merge 0 32 27 s8Check (@treeBlock_merge 0 16 16 s8Check s8Block0 s8Block16) (@treeBlock_merge 32 16 11 s8Check s8Block32 s8Block48))
theorem s8Known : Known s8Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s0Stock) s5Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8StockWords s8Goal 7 := by
  apply lowerDag _ _ _ _ s8Autos _ _ _ s8Known _ s8Roots s8Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s8StockWords; decide +kernel
  · decide +kernel
  · simp only [s8Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s9Mask : Nat := 0x12ddc0
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [1, 2, 3, 5]
def s9Fact : (Nat × List Nat × Nat × Nat) := (s9Mask, s9StockWords, 7, s9Goal)
def s9Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact, s2Fact, s3Fact, s4Fact]
def s9Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 10, 11, 14, 15, 17, 6, 6, 6, 6, 6, 6, 7, 8, 12, 20, 7, 7, 7, 7, 7, 7, 7, 7], rfl⟩
def s9Sample : (Nat × Nat) := (0x3844280f06038100b0382828060a044180f040380e0b0a028180606044100f03838280b060281006040440e0f0a038180b040280e06, 24)
def s9Witnesses := unpackWitnesses s9StockWords [5140, 265223, 527368]
def s9Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x210842108421084201801f170dc06114444c8909802 0xf01c1c010364b263102c3143863a6cc50600e8b008912582988149950902a2e6282004c38044662988c4098ca5a98fa43140c0525407c28098400884c40ccc7d118a1301f0602608020080780007 10 4 12 4 3 5
def s9Data : (Nat → Nat × Nat) := fun i => decodeNode 4 16 0x1ca008892c701d50085620402a4013300830292013200820131008100f00070 i
def s9Tags := dagTraceTags s9Mask 24 (dagTagBases s9StockWords 0xaaaaaac30c3030c30c0c30c3 0x462108319ce6a95a9598c673 24) 6 s9Data
def s9States := dagTrace s9Mask s9StockWords 6 s9Data
def s9Move0Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149c9cd5c60c7a927418a410c20 5 i.val)
def s9Move0Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149c9cd5c60c7a927418a410c20 5 i.val)
def s9Move1Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307a928339ac3aca418440 5 i.val)
def s9Move1Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307a928339ac3aca418440 5 i.val)
def s9Move2Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149c949346087b9a762ca408c40 5 i.val)
def s9Move2Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149c9cd5a9273460c43ca410460 5 i.val)
def s9Move3Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149c9cd5a9273460c43ca410460 5 i.val)
def s9Move3Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149c949346087b9a762ca408c40 5 i.val)
def s9MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := [([([(0x101440, 0), (0x80, 1), (0x800, 4), (0x4000, 3)], [(0x100, 1), (0x8000, 4), (0x20000, 3)])], s9Move0Map, s9Move0Inverse), ([([(0x128080, 0), (0x40, 5), (0x500, 4)], [(0x800, 5), (0x5000, 4)])], s9Move1Map, s9Move1Inverse), ([([(0x80, 1), (0x100, 4), (0x40, 9), (0x400, 7), (0x100000, 0)], [(0x1800, 5), (0xc000, 4), (0x20000, 3)])], s9Move2Map, s9Move2Inverse), ([([(0xc0, 5), (0xc00, 4), (0x4000, 3), (0x100000, 0)], [(0x8000, 9), (0x100, 1), (0x1000, 4), (0x20000, 7)])], s9Move3Map, s9Move3Inverse)]
def s9Moves := dagMoves s9MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Autos : DagMovesOK s9Mask s9Goal 21 s9Moves := dagMovesOfCheck (by decide +kernel)
def s9Check := dagCheckNode s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) 16 s9States s9Moves s9Links s9Sample s9Tags
def s9RootAt (token : Nat) : Bool :=
  let s := rootState s9StockWords 6 token
  !dagAllowedRoot s9Witnesses s.2.1 || dagLocal s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) s ||
  dagRef 16 s9States s9Moves s9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9RootBlock0 : treeBlock 0 16 s9RootAt = true := by decide +kernel
theorem s9Roots : dagCheckRoots s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) s9Witnesses (dagRef 16 s9States s9Moves s9Links 0) s9StockWords 6 = true := s9RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block0 : treeBlock 0 16 s9Check = true := by decide +kernel
theorem s9Blocks : treeBlock 0 16 s9Check = true := s9Block0
theorem s9Known : Known s9Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s4Stock) s3Stock) s2Stock) s1Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 7 := by
  apply lowerDag _ _ _ _ s9Autos _ _ _ s9Known _ s9Roots s9Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s9StockWords; decide +kernel
  · decide +kernel
  · simp only [s9Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s10Mask : Nat := 0x1c6ec0
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [1, 2, 4, 5]
def s10Fact : (Nat × List Nat × Nat × Nat) := (s10Mask, s10StockWords, 6, s10Goal)
def s10Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact]
def s10Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 9, 10, 11, 13, 14, 18, 6, 6, 6, 6, 6, 7, 19, 20, 7, 7, 7, 7, 7, 7, 7, 7, 7], rfl⟩
def s10Sample : (Nat × Nat) := (0x2812098380e0d0a02c260a038242806098480e0e0a034260b038282809098180e120a038260d0382c280a098240e06, 21)
def s10Witnesses := unpackWitnesses s10StockWords [5140, 265223, 795667]
def s10Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xb42d0b42d0b42d0b42d0b42d0b42d0b42c1b02c0b02c0b02b1ac2749862484601789c2611080b802 0x1e31874ca3c31dc8c51c01d48021b32469881931ac4c51400860071700c5cc71602855891401c4cc6923144404500083e4b0e62ab4ca6c31dacc50d02930074b008298849620a0c7e731d98c6e331588c50801f1c074601b1404c400f0c02420080403c000b 10 4 12 5 1 5
def s10Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x18c48ca1803aa3244b1020c690038731c2814158908038431a198a0c0446010392c1315080a4403a2008131085880203e101d080d8404c201e100908040403c00160 i
def s10Tags := dagTraceTags s10Mask 21 (dagTagBases s10StockWords 0x4891252a549c38701c387 0xdb6db2492489249249249 21) 5 s10Data
def s10States := dagTrace s10Mask s10StockWords 5 s10Data
def s10Move0Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307a928339ac3aca418440 5 i.val)
def s10Move0Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307a928339ac3aca418440 5 i.val)
def s10MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := [([([(0x1c0080, 0), (0x40, 5), (0x600, 4)], [(0x800, 5), (0x6000, 4)])], s10Move0Map, s10Move0Inverse)]
def s10Moves := dagMoves s10MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Autos : DagMovesOK s10Mask s10Goal 21 s10Moves := dagMovesOfCheck (by decide +kernel)
def s10Check := dagCheckNode s10Mask s10Goal s10Chart (dagKnownCloses s10Goal s10Cuts) 31 s10States s10Moves s10Links s10Sample s10Tags
def s10RootAt (token : Nat) : Bool :=
  let s := rootState s10StockWords 5 token
  !dagAllowedRoot s10Witnesses s.2.1 || dagLocal s10Mask s10Goal s10Chart (dagKnownCloses s10Goal s10Cuts) s ||
  dagRef 31 s10States s10Moves s10Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10RootBlock0 : treeBlock 0 16 s10RootAt = true := by decide +kernel
theorem s10Roots : dagCheckRoots s10Mask s10Goal s10Chart (dagKnownCloses s10Goal s10Cuts) s10Witnesses (dagRef 31 s10States s10Moves s10Links 0) s10StockWords 5 = true := s10RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block0 : treeBlock 0 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block16 : treeBlock 16 15 s10Check = true := by decide +kernel
theorem s10Blocks : treeBlock 0 31 s10Check = true := (@treeBlock_merge 0 16 15 s10Check s10Block0 s10Block16)
theorem s10Known : Known s10Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s2Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 6 := by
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
    rcases h with rfl <;> decide +kernel
def s11Mask : Nat := 0x1f8740
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [1, 3, 4, 5]
def s11Fact : (Nat × List Nat × Nat × Nat) := (s11Mask, s11StockWords, 7, s11Goal)
def s11Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307b9ac594831014941c26 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 7 := by
  apply lowerRelabelMasked s11Rows s8Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s12Mask : Nat := 0x1ff800
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [2, 3, 4, 5]
def s12Fact : (Nat × List Nat × Nat × Nat) := (s12Mask, s12StockWords, 7, s12Goal)
def s12Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307a92831483081cd61c4b 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12StockWords s12Goal 7 := by
  apply lowerRelabelMasked s12Rows s8Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s13Mask : Nat := 0x1fffc0
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [1, 2, 3, 4, 5]
def s13Fact : (Nat × List Nat × Nat × Nat) := (s13Mask, s13StockWords, 9, s13Goal)
def s13Cuts : List (Nat × List Nat × Nat × Nat) := [s9Fact, s11Fact, s12Fact, s10Fact, s1Fact]
def s13Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 9, 10, 11, 13, 14, 15, 17, 18, 6, 6, 6, 7, 8, 12, 16, 19, 20, 7, 7, 7, 7, 7, 7], rfl⟩
def s13Sample : (Nat × Nat) := (0x402c0e0a0a02426060a04826110803c180e040340e0b0a028260908018261208044180f040380e0d0a02c260a0802418060804818110403c0e0e0a034260b080281809040181812040440e0f0a038260d0802c180a040240e06, 40)
def s13Witnesses := unpackWitnesses s13StockWords [5140, 265223, 527368, 794128, 1057811]
def s13Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x808080797169686861595142320d01 0x6c9a324d1726a762033102bd1138728c383c96198a8b87049361b1b898d42c40001f 8 3 12 4 1 4
def s13Data : (Nat → Nat × Nat) := fun i => decodeNode 4 16 0x934b934a9359f444c393c38392c262a2c381936163716351620101f0 i
def s13Tags := dagTraceTags s13Mask 40 (dagTagBases s13StockWords 0x45229148a428944a251206030180c081c0e0703870381c0e07 0x3c34303030161e1a1818838b8f8f8e4141454545c0c0c0c2c3 40) 8 s13Data
def s13States := dagTrace s13Mask s13StockWords 8 s13Data
def s13MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s13Moves := dagMoves s13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Autos : DagMovesOK s13Mask s13Goal 21 s13Moves := dagMovesOfCheck (by decide +kernel)
def s13Check := dagCheckNode s13Mask s13Goal s13Chart (dagKnownCloses s13Goal s13Cuts) 14 s13States s13Moves s13Links s13Sample s13Tags
def s13RootAt (token : Nat) : Bool :=
  let s := rootState s13StockWords 8 token
  !dagAllowedRoot s13Witnesses s.2.1 || dagLocal s13Mask s13Goal s13Chart (dagKnownCloses s13Goal s13Cuts) s ||
  dagRef 14 s13States s13Moves s13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13RootBlock0 : treeBlock 0 16 s13RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13RootBlock16 : treeBlock 16 16 s13RootAt = true := by decide +kernel
theorem s13Roots : dagCheckRoots s13Mask s13Goal s13Chart (dagKnownCloses s13Goal s13Cuts) s13Witnesses (dagRef 14 s13States s13Moves s13Links 0) s13StockWords 8 = true := (@treeBlock_merge 0 16 16 s13RootAt s13RootBlock0 s13RootBlock16)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block0 : treeBlock 0 14 s13Check = true := by decide +kernel
theorem s13Blocks : treeBlock 0 14 s13Check = true := s13Block0
theorem s13Known : Known s13Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s1Stock) s10Stock) s12Stock) s11Stock) s9Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13StockWords s13Goal 9 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s14Mask : Nat := 0x1fffff
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14StockWords : List Nat := projectDAGStock s14Mask sBase [0, 1, 2, 3, 4, 5]
def s14Fact : (Nat × List Nat × Nat × Nat) := (s14Mask, s14StockWords, 11, s14Goal)
def s14Cuts : List (Nat × List Nat × Nat × Nat) := [s13Fact, s8Fact, s9Fact, s12Fact, s6Fact, s10Fact, s5Fact, s7Fact, s0Fact, s3Fact, s4Fact]
def s14Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 2, 4, 5, 6, 9, 10, 11, 13, 14, 15, 3, 7, 8, 12, 16, 19, 20, 3, 3, 3, 3, 3], rfl⟩
def s14Sample : (Nat × Nat) := (0xa03c260e08034180b040280e090181828050981020020600410000184828110983c200e06034100b0382806090a0182605080101802040040e000a04826110803c180e040340e0b018282809098182005060101002038040600, 40)
def s14Witnesses := unpackWitnesses s14StockWords [2580, 267284, 527367, 786435, 1056272, 1319955]
def s14Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xe0801c1003820070400e0801c1003820070400e0801c1003820070400e0801c1003820070400e0801c1003820070400e0801c1003820070400e0801c1003820070400e0801c1003820070400e0801c1003820070400e0801c1003820070400e0783c0e0781c070341e0681c0d0381a070340e0681c0b0b812170240e0403c0803810070200e0401c0803810070200e0401c070780e0701c0e0381c060780a0f0140e0281c050380a070101e0201c04038060f00c0e0181c0303806070081e0083c00077fe0effc0dff81bff037fe06ffc0dff81bff037fe06ffc0dff81bff037fc0eff80dff01bfe037fa0eff40dfe81bfd037fa06ff01dfe01bfc037f806ff00dfe01bfa0b7f20efe01dfc01bf8037f006fdc1dfb81bf7037ee06fdc0dfb81bf6077ec06fd80dfb01bf6037ec06fd80dfa83bf4077e60efcc0df981bf2077e20efbc2df703bee037dc06fb80df701bed077da06fb01df583beb037d606fac0df581beb037d606fa81df501bea037d406fa41df481be9037d206fa01df401be8037d006f9c1df381be7037ce06f981df301be40b7c806f900df201be4037c806f900df201be4037c806f900df201be4037c806f900df201be4037c806f900df201be4037c806f900df201be4037c806f900df201be4037c806f900df201be4037c806f900df201be4037c806f900df201be4037c806f900df201be4037c806f900df201be4037c806f900df201be4037c806f900df201be4037c806f8c1df181be3037c606f8c0df181be2077c406f880df101be2037c406f880df101be2037c406f880df101be1077c206f840df081be0077c006f800df001bdf077be06f7c0def81bde077bc06f780def01bde037bc06f780def01bde037ba0ef740dee81bdd037ba06f740dee03bdb077b606f6c0ded81bdb037b606f6c0ded81bdb037b606f6c0ded81bdb037b606f6c0ded03bd9077b206f640dec81bd9037b206f640dec81bd9037b206f640dec81bd70b7aa16f540dea81bd5037aa06f540dea81bd4077a806f500dea01bd4037a806f4c1de981bd2077a406f480de901bd2037a406f480de883bd1037a00ef400de783bce0779a0ef301de601bcb0779606f2c0de581bc90b79206f240de481bc90379206f240de481bc90379206f240de481bc90379206f240de481bc90379206f240de481bc90379206f240de481bc90379206f240de481bc90379206f240de481bc90379206f240de481bc90379206f240de481bc90379206f240de481bc90379206f240de481bc90379206f240de481bc90379206f240de481bc90379206f240de481bc90379206f240de481bc90379206f240de481bc90379206f240de481bc90379206f201de383bc70378e06f1c0de381bc70378e06f1c0de381bc70378e06f181de301bc50778a06f140de281bc50378a06f140de281bc50378a06f140de281bc50378a06f140de281bc50378a06f101de201bc40378806f100de201bc3077840ef080de101bc20378406f002ddf83bbf0377c0eef41dde03bbb0777606ee81ddc83bb02775e0eebc0dd703bab0f7540eea80dd501ba9077500ee9c1dd381ba60774c06e941dd203ba40374806e8c1dd103ba20374016e800dd001ba00373e0ee7c0dcd89b9b0373216e5c2dcb03b95077241ee402dc609b890f70e16e181dc301b860370a0ee101dc183b7d1b6f80ede82dbd01b79076f206dd83dba83b74076e026dc00db687b68176d006d8c5db103b5c1b6b60ed642dac03b58036ae0ed581daa83b54076a806d500daa01b54036a806d500da983b53036a01ed3c1da703b4d0769a06d340da681b4c0769806d2c1da503b490768e16d085da101b410768206d001d9f83b3e0767a0ecf01d9d83b3a0767016cd43d9a03b320b6620ecc01d9783b2c0f65416ca41d9403b270764c0ec941d9185b22076420ec840d9081b200763e0ec781d8f01b1c0b6360ec681d8c05b170762e06c5c0d8b03b140b62416c441d8803b0f0761c0ec341d8603b0b076140ec184d8109b000b5fe0ebfc0d7f81aff035fe06bf81d7f01afd075f80ebf00d7d83afa075f016bdc1d7b03af5075e616bc81d7883aef0b5dc0ebb02d7505ae9075d00eba00d7401ae8035cc16b941d7203ae3075c40eb7c3d6f03add075b616b642d6c03ad50f5a80eb4c1d6903ad10759e16b342d6603aca0b5920eb201d6383ac31358606b081d6083ac00757e0eaf81d5e05abb075740eae02d5b05ab40b5660eac81d5883ab1035600eac00d5801aaf0755a16ab01d5601aab075540eaa02d5383aa50b5441ea802d4f05a9d0753a06a740d4e03a9c0353416a680d4c83a990353206a601d4c01a980353006a5c1d488da8c175160ea242d4403a841350416a041d4081a81035000e9fc1d3e85a7c074f60e9e81d3d01a7a034f0169dc1d3b81a76074ea0e9d01d3983a72074e20e9bc2d3685a6b0b4d40e99c3d3303a640b4c60e9881d3083a5f0b4bc0e9702d2d05a580b4ae0e95c0d2b03a56034ac069541d2a03a520b4a20e9401d2783a4e0749c069380d2701a4e0349a0e9340d2603a4b074940e9241d2403a470747c4e8f80d1f01a3e0347c068f80d1f01a3e0347c068f80d1f01a3e0347c068f41d1e81a3d034741e8e80d1d01a36134661e8bc4d1703a2d07456168a81d1405a260b44a0e8901d1183a2207444068841d1081a1e0f43c0686c3d0d03a1a03430168600d0b83a160742a0e84c2d0981a1303426068481d0883a1007420068382d0683a0d034180e8300d0583a0b03412168240d0481a080740e0e8181d0283a030b402168040d0081a00073fa1e7ec2cfd039f80b3f0067e00cfb839f50b3e80e7cc1cf9039f00b3de0e7b42cf5859eb033d40e7a41cf3859e7033cc0e7941cf2039e3073c60678c0cf1039e1073bc1e76c3ced819d90b3b2067601cec019d7073ae0675c0ceb819d7033ae0675c0ceb819d7033ae067503cea019d3073a60674c0ce9819d10b3a2067401ce8019d0033a0067400ce7839cf0339e067342ce5859c80f38e0e7181ce2839c4073860e7042ce0039bf0737e066fc0cde859bd033780e6ec1cdd819b80f370066dc1cda859b4073660e6cc0cd9039b107362066c01cd8019b00335e0e6bc0cd7039ad07356166ac0cd5039a9073500e69c1cd3039a50734a066940cd2819a5033480e6900cd2019a403348066900cd2019a4033480668c1cd1039a203344066880cd1019a2033420e67c2cce8599a0f334066680ccc8399903332066601ccb839950b3280e64c1cc903992033220e63c2cc70398e0331c066380cc70198e0331c066380cc68398d033180e62c1cc58198a073120e6240cc48198807310066200cc28798407308066100cc20198403308066100cc183982073020e6001cbf8397f032f6265e81cbd01979072f00e5dc1cbb81977032e81e5c04cb801970032de0e5b81cb70196d072d80e5b00cb60196b072d6065a81cb50196a032d4065a41cb481968072cc165902cb105961072be165781cac8b959032b2065640cac81959032b2065640cac81958072b0065600cac01958032ae0e5542ca985953032a40e5441ca8819510329a265301ca60194b072940e5241ca48194903292065201ca4019470728e065181ca3019450728a0650c2ca181943032860650c0ca10393c1b26e2e4d81c9a839320f2620e4c01c970592d072580e4b00c960192b072540e4a41c948192807250064a00c93839270324c0e4941c918592303246064881c9101922032420e4840c908192103242064840c908192103242064840c90819210323e1647c0c8f8191d0b2380e4700c8e0191c03238064643c8c8191807230064543c8a03913072260644c0c8981913032260644c0c8903912032220e4401c878390e0721a0e4340c850790a0320e1e4103c820190403208064100c800990003200064000c800190003200063f82c7f018fc0b1f8063e82c7c838f8071ea1e3d40c7a818f5031ea063d40c7a818f4071e8063d00c7a018f4031e8063d00c79838f3031e6063cc0c79818f3031e6063cc0c79818f3031e6063cc0c79818f3031e6063cc0c79818f3031e6063cc0c79818f3031e6063cc0c79818f3031e2163c40c78818f0071e0063c00c77058ed071da063b01c75838e90b1d2063983c73018e30f1c6063881c6f878dc0f1b4163680c6d018da031b0163600c6b838d6071aa0e3501c68878d10319e163381c67018ce0319c063302c65838c90b192063240c64038c803190063182c61878c00f17c162f02c5d058b80b16e0e2d03c578b8ae0715c062b41c55078a907152062a01c53838a50b1480e28c1c51818a2071401627c1c4f0389c0b134162584c4a838930b1240e2441c488189007120062400c478388e071181622c1c44078850f1080e20c1c3e8d87c070f8061ec1c3d0387a030f20e1e40c3c81879030f2061e01c3c01877070ee061dc0c3b038740b0e60e1c81c3901871070e00e1b82c368386c070cc361941c3281865030ca061940c32818630b0c01e17c1c2f8185f030be0617c0c2f8185d0b0ba0616c2c2d0385a030b40615c3c2a85854070a21e13c2c278184f0309c0e1380c268384c070941611c3c23038440b080261000c1f0583b0f076060e81c1c8383513066160c42c18818300705e0e0b81c168382c07058060b00c160182a0b054060a41c1481829030500e09c1c13818270304c0e0980c1283824070480608c1c10078200303e0e0703c0e0181a0b034060680c0d0181a03030160600c0b05815070280e0482c090181203024060402c080180f0701a1602c2c05038080b00c160084bfd8f7fa06ff015fdc1bfb817f606fe61dfc42bf7857eb12fd01df982bf1097e106fc205f801bef837de06fba0df644bec037d50efaa05f4c2be8857d006f9825f300be4877c806f8c15f141bdf8d7bd0af741dee80bdd017ba02f7405ee80bdc837b806f7005edc1bdb037b602f6815ed00bda017b10ef6205ec40bd8817b102f6205ec40bd8817b102f5e15ebc0bd6077aa0af5015e9c1bd3817a702f4e05e903bd1057a00af4005e7c1bce8579b0af3605e6c0bcc857960ef2425e402bc80178f06f1e05e381bc70178e02f1a0de301bc6017890ef100de200bc3057830ef0605e081bc00577e0aefa0ddf40bbd8577b02ef605de81bbd0177a02ef20dde01bbc0177706eea15dd01bb88777102ee00ddb43bb68176b0aed40dda41bb3077640aec025d800bb00175e0aeba0dd740bae8175912eb205d5c2bab8175606eac05d580baa8375502eaa05d501ba90574c1ae9805d300ba58374b02e940dd280ba50174a02e920dd240ba40374802e8e0dd1c0ba38174702e8e05d181ba28374406e860dd081ba00573f06e7c0dcf80b9c0d73706e6e05cdc0b9b8173702e6e05cdc0b9a8573502e6a05cd40b9a0373402e6805ccc1b998173302e640dcc02b978372e06e5c05cb41b960372c02e5805cac1b958172a06e5405ca80b950172906e500dc9c1b930372602e4a0dc940b920371f16e3e05c7c0b8f8171f02e3e05c781b8f0171e02e3a0dc701b8e017161ae1c45c302b858370b02e1605c281b848370806e0825c100b810570106e0205c040b80816f826dea1dbcc2b77896ed0add80dba43b6c236d412d8885b082b5d116b612d6425a794b4d8769a06d320da409b450d6880ad04359e0ab3a876730ace40d9c41b370766c0acd4159a02b2f9365d0acb22595c2b271364916c8c1d9180b21876400ec7a1d8e05b16196222ac3c258684b0b096140ac221d8344b040b6021abf24d7c09af6095e61abc035748eae7095cb0eb96057242ade1b5ba0ab720d6e40adc815b902b700d6e00adc015b802b70056dc1ada075b402b5a3d69c6ad2855a112b42056648acb855911ab12456183ac00d57f06af81d5b4fab29156406abc355606aab835511aa982d5204aa18b5410aa800d4fc1a9f0353d06a780d4e04a9b8353312a62154c01a970552a12a4a2d48c2a908551b1aa2e254542a89855110aa200d4382a860550812a062d4003a7e874f71a9ea153cc2a77894ea169d20d39c2a72854de1e9b4253602a6a874d30a9a21533c2a66854cb0a992153201a63834c6069861d3081a5f874ba169720d2e01a5a874b01695c152ac3a54074a70694c0d2941a52034a01293e0d26c4a4c074960a9261d2442a480348f069181d22c1a448548512902251f83a3d87476168e035198aa308b45e0e8b22d1583a2a834520e89a2d1244a230743f1e8742d0dc3a1a0742e1a858150ac1a14854270a8481d0882a0e0d41a0a8283504c1a080740d0e8180d0243a03854060680a0d0101a00093fc127f21cfd839fa053f0127da1cfb019f4873e60e7c61cf6899ec053d50e7a614f4039e6873ca0e7920cf2019e3053c5067841cf0419df073bc0a77414ee809dd013ba027720cee409db853b70276e04ed039d78b3ad0a7580ce9c59d2073a20a73e1ce7429cd073912671c1ce2849c3873801e6f824de439bb853740e6e60cdc819b80536d0e6d224d9c29b2073620a6c20cd6489ac8134f2a69a14d2449a38533d2a67a04cd489970f3203a63c14c6c398c853160e6261cc403987833091a60e14c00797d0d2f41a5e21cbbc2977032ec0a5cc34b8c3970072de0a5b61cb60396b052d30e5983cb2829628b2c20e57a2cae44958912ad1254e34a942951852a00e53c14a70294d052980a5223ca4409449128902502449f4493d0726f2e4de049bc0931992543e4a21c92099230524116482048f0591d052331e45c2c8a4591289224064460c888190e8b2191242a2484839078720a1640e1c8085900051ff063f81c7dc58f88d1ed123d6147a038f3051e2123c20c77838ee051db063ac2c74848e7871c722386246f468dd851b6163622c6b838d5871a51a3402c67438cd071980a3243464028c78318d0a3161462428c289181122fe145f428bc891770a2e81c5bc58b685169122c82c58828ae8b15a0e2b01454c58a80714a1a28e1c51818a18713f1227a144ec289b0b13602260344c008958b12b0224a34484488e8911a0e2244443848868310c062064c3f8587b8f0f6061e4243c02877050ec0a1d41439c3872850e20e1c404380286e870d5221a80c34c1867890cd0a196143281863870c50a18614300385f050bb0e172142d8385a830b30a162142b838538f0a31214214278384d870990a1282c24438478508d0a10a4420448400307e0a0f8141e8283b87076060e61c1c428378506d0a0d41c19c3832850630a0c21417c282e07058120aa1c14838280504d0e0941c1202822870430a0840c0fc381f0303c0a074140dc381a070310e0600c0b43815850280e04a1c08c280d910190a02e14050380983012060240404418080300a1a0120c01c2803030030e0001bff827fe04ff90dfee13fd427f984ff301fe40bfc807f804fed0dfd613fa037f304fe409fc803f8437eb94fd605fa033f2c57e30afc505f7a43ef407db0efb211f6013eb827d292fa405f364be5857ca04f8e19f1033df0c7bd04f7905ef203de017bb82f7605eec03dd807bb00f7601eec03dd417b984f6b21ed213d9837b300f630dec603d8427b002f5d0deba03d6c27ac84f5511ea613d4c07a70af4d05e9a03d2c27a580f4a05e9403d1457a184f4205e7a2bcf0179b8af3701e6a13ccc27970af2c09e4e2bc94278f0ef1c09e2843c4437860af051de041bbf457781aeec11dc453b88076e0ced12dda203b1ca75f12eb32dd6213ab4475584ea225d324ba3ca74312e8211cfc239e8473b86e7509ce2239bc273588e6615cc61b980372e08e5c01cb21b950572886e4a1dc940391847200ce3b15c644b8a8871386e2215c3053840870218df735be6237a896ef96dd81db9e4b71c86e10adbd15b741b6cc76d788dab11b4c2b69026cf8ad9b11b205b63436c30ed830db02135f056ba8ed720dade1b59c86b188d600daba1b56836ab86d5509aa61354036a686d4a0da8c2350c36a006d4001a78234c4b6960ad2715a3c4b470268b8ad140da221b430568486d03199fe233e8567a8acee1d9d61b3a0367304cdf1d9b233350566904cce119961b320366286cbc2596e2b2cc465512ca70d9403b274364b8cc931191c2b23026428ec820d8f4431dc36351ac66118c033158a62908c520189833124362090c410186c5b0cc361788c2d098406b070460e00c14218202303436030ec030d80212fec65fc84bee2d7d422f9455ef8cbda1579a6af1875e08abb5317545ae9455ce12b961971852e1085be8eb78156de4ad9c85ae94b59116b202d5445a80ab4c1169022d0865a100b392566c1acc065950cb1f2d6303ac4475860ab090d6082abe4b57890aea1d5ca2ab70956b8aacf215885ab0045599aab00d5523aa84855002a9d0d52652a48154708a8b0d5083a9f4753c88a6c354d802980c52b92a540d49c32910a51c96a302544a5a870950914a100940c527f0a4fd829f7113de427b034ea309c831390026f0c4d71c9a23132c6265414be329616d2be12548d4a31893b2d266424b074919291b212187a4243480128ef451c27237834679e8c139162822b054519289b2112252218b43e92875210e41a17d342e8484f390885a0c5340ea880e3d00659fc523f3947d644f9851ef8e3da147b10cf4281e6c63cd0279028f1431e1453be1277714ee621da893b30875934ea631d2893a11073b1ce5879c74f3879c70918dfe51be07376186e12cdb049b447363166bc28d6649ac033550c6a610d3a49a5873469268034cfa199b8f3331065a30ca249920931d9a62e34c5229884830a1a60734bec8979122ee8e5c560b70696a8e2cf9659234b0e595cd42b51255c38aa45152492a01253a18a6441494d28b9c50c2ca08413dcd277904e42c9ae69319125f8e4af4095039270c2491448f0c916211f8d23e04474208de29194a22d944551888889108221920426308422906092051c3fa407ce98f64e1e1ac3c00c76c50ecc31d70a3a91473e50e5891c9863892870a20df091b9923682c6b668d2d019d223216462280c0ce17d902f3205ce60b5d01649c2c21c57830abcd1540e29e2852c40a11213b1c270184be8896071251c23d3446068894b1072e201343ea60798f0e7ae1c138354b866900c3281773c2ab104f190971c10f7c20078399a0682c0b66814e7825130402806e480a6d8114e018a801e4c002e80001 0xd5f004159001c5650cd1592314d600021592620d5f802159093055d004157201055c004156c01055a8041566010559004156201c5588073578010563807158e01056280a158c01c56300d158601c561007158201055800d156003455780415863345628cc15886205610c5158a03456200a158602856080a158402856080d158201c560004157e01c560188157e00855f00d157a03455e0ca157833055d8ca157631c55d18a157431c55d18a157262855c98a15706205590c5156e6205588c5156c31c55b18a156c62855a8c5156a62055a0c5156862055998a156662855998a156431c558807156063055800d155e63455798a13e001055700a155c62855680d155602855698d15540284f780d1558034556250154863455518a154ec3855598d9522620d2d0cd73de329d148c514b40354f780a545200855519014b4c40554b0e15506295481881550940549a5013dc0104f6804154ec3c55380d13d80104f580413d401052c310154c01c5528ca154c92c5528c53516035d1400214360404f480414340344f40041436c4050c80a1432628d398ca14e602850c00d154802850c24d1548634d390cd14e4034d3898d14e233450b80d15460284ef80413bc010551b0e153a01c54d00715406205510cd744e31454d807953201ccf3804952e01c550b0f152c01c55024b1540932d130c533cc012cf280a33c401c54f188152c314cf2807744a00854fb0e152a01dd12002153c92c54e0ca9530328d3f00a744600854eb0e1538314d4500a73c4011d110021536c3854d24b553292c54c0c5152e02b54a004f44200854b24b152a64054a0d013ba01054980d15269405490101524c3c4ee00434d46345350cd142c0344ed80413b40104ec804152202854898d152062954780d13b00284eb804151e932cec0c774403144ec00754400084eb004138a0104e200413860284e180a138401054718a1382010546a4d138001054724d148c3284df804151c93454624d137c01c4de80713780104dd804151a62854600a1374010546a4d137201054624d13700104db804136c0104da804151601c4da00413660105458cd13640104d88041360010545007135e0104d7004135a01c5450cd135a01c4d6007135801c544a4d1354010544a4d13520104d4004134e0104d3004134a0104d0004133e0104cf00a133c02854424b14f462054380a933a01054324b14f262054280a933802853c18813380284cd80413340104cc80413300104cb804132c01054198a132a0104ca00413260104c900415080284c880415083284c800415069344c7804131c010541a4d131a01054100713180104c5804150433450a80d1314010d348cd13120104c4004130e01054018814fe01e4c3004130a010540b0e150092c4c200414fec3853f188130601c53e98814f801e4c100714fa92c53e30e130601c4c100714f69344c000414f69344bf80412fc01053da4d12fa0104be00412f60104bd00414f462853c8ca14f00284bc80412f00104bb80412ec0104ba804142803453b98d142603453b18d12c80104e580d12c60104e500a12c401053b98a14ec0284b0804138e01c50900d134201c4d100a14e862850880a14200285398ca14e43345380ca141e0285378ca14dc63450700d14d863450680d33aa010533810141803453598d141603450500d14ea62853ab0e14e862053699014cc01c53980714e2c3853724b343e31453280a94e401ecea00494e2c38536988343c314532007b3a601253080714e031c53780714c001c53730e14da620d0e8c533a401253618f33a20104e300714d6c38ce800414d463450480d141002850380714d463c503007339e01050280a140801c50180a3348010cd180432e8010cb98041404034cb90041402028cb88041400034cb8004140032852f81013fe034cb780432dc01053480a32da010cb600432d6010cb500413fc028cb480432d00104fe80732ce0104fe00a32cc0104fd80732ca010ce700a13443285330c714ca3285318ca14d001c5310c714c231c5300c714ce63c4e30c714c83405310d014cc3345300d014cc3344e30c714cac3853224b14c663253118814c23364e30ca94c0314ce7007743800852fb0f14b663552b188148a01e52f24b14ba63152a988148801e52b98854a8620521807948433452e0ca14ba0404b000414b8c3c4af80414823284af00412ba01c52980a12b801052900d12b60104ad00412b20104ac00412ae0104ab004147632852d80d12aa01051d0c714a20344aa004147201c51c0ca12a601052d00d12a401052d250149e0344a880414b202852c8ca12a001052c0ca129e0104a7004129a0104a600414b0c404a5807129601c4a480412900104a3804146e3284a3004146c3284a280412880105198ca14ae0344a1804149a0344a100412820105190ca128001049f804149803449f004127a01049e004127601052b00a127401049c80414aa02849c00414a802849b804126c01049a804149602849a00412660104990041262010498004146001c52998814a23355258c5145e01252924b149a62051680794a232851580714a03285278ca149cc38526188122201e52724f149a62851500714989305258c7149493c49780d149293c49780d1494340524810125c010496804148e040496004125601049500414803404948041250010493804147e334493004124a010492004149094051f0ca12460104910041490934490804124001048f804123c01048e804123801048d804123401048c804146233448c004122e01048b004122a01048a0041226010489004148e01c5230c7148c93448800a147664052280d148463c52200d147a92c519988148603452130f148231c51800d147434051780d1472340517010145a04051c18d147892c519188148063451f990147c63451ea4c145803451e24d147693051d0ca145603451c80a1470934488810146e31c51b0c7146a31c51a0c7146ec3851b24d946a63551a188146693051500d1464934518b0f14563405180ca145e02851718a54586205168ca545431451618c145663051518c144031451480a1452634514004145002850f8ca13f402850f0c713f201c5130c5144a012511004144e92c510804144c620512a4b14483295118c5144402a51080a144001c4fc00a143e3284fb80a143a31c4fb007143c33450e8cd143e92c50f188143a31450e00493ea0104fa00413e601c4f9004143801050e00d143262850c18d143693550d24b143262850bb0e1430629ce58ca73f43144e580a53f400850bb0e339431dcfc8c5139401d4fc802138e01c4e3007142c634d048cd141203450b18f340c31cd028ca140a0284d100a134201cd000ca3402334d008ca142a328cff0ca33fa31ccfe0ca142892c509188142632850918a14226205040c51406314cfc002142034050730e140a314cfb802141e01c50730e140e314cfb002141a93c50618f1414010505b0e1414c3850498f141031c5038cd140a92c50398833ea008502188140c029cfa002140692c5028ccb3e600850224c940692c4fd80a73e400850130e13f831450130e13f63145008cd14003284ffb0f13fcc3c4fea4c93f892c4fd988122204048800a13f43284fb80a13f23344fd24b13f26204fa80413e80104f980713f092c4f980213f092c4fb00a53e40084fba4b13ec6204fa80213ea0284fa18993e66204f90c513e292c4ec188125e01e4f824b13ae6204dd810123c0284f78cd12a40404f7a5013dc0404f730e13da92c4ee18813d40404f600d13786284f5a4f13d49304da01013660344a600a12940284f4a4d53d092c4ea18d13963344b180d13a66284e50ca12c40284e88c7138e01c4e80c7138c01c4f318813ca31e4f10c7135e0344f3b0e13cc92c4d700a93080284f2b0e13c86354f198813c43364d680d93c06204f0b0e13c092c4d580a93020284ef18813bec384ef24b1370c384eea4d92880404ee00a1352c3c49e810134e02849e98a127803449d81013b602849d98d13b66284ed24b13b262a4eb188139e31e49c80d13b03284eb80a134c03449a81013ac0344ea18d13a46284eaa4f13a231c48b00713a66404b6010122a01c4e919012d604048a007134603448b80713a8c384e9a4b13a46204e70c793a20364e800a93a03404b400d139e0344b280d139c31c4e70d013966344e498d139a3284e418a138e31c4e630e13946404e624f13906404d080d122001c4e5b0e139492c4e498c93906204e380d938c02a4e30d013483284d100a138a9404e20ca13860284de1901384c384d324b1384c384d298812b49304dd24d138031c4df007137e31c4de80713829344e0250137e9344dc98d137c9404dea4d13786284dd189137693c4dd24d137231c4db99013706344db0c7136a31c4dbb0e13269364db30e136a9364da0ca53663144d18c7134201c4d8990136031c4d60071364c384d8a4b1360c384d78ca535c3144d68049358c384d58c513549344d4990135293c4d418a134a9344d398a126a9344d330e134a6204d218a134631c4d18cd13446284d08c713423344ba0ca13409404cf8ca133c0284b98cd12f26204ce8ca13380284cda4b12f66204cc30e12f092c4cc30e12ee6204cd0c713329304cc24c52ea6204cbb0f132a6244cb24f13286404c80c7132a9344c78c7131c31c4caa4d131a31c4b88cd12e03284ca30e13269364c924b132232a4c830e131e9364c724b131a6364b88ca93183294c58c512dc3344b68cd13143284b60ca12d431c4c4190130e31c4c1807130c31c4c10071312c384c424b130e92d4c324b130a32b4c20c5130692d4c124b13023144c024d12fa6404bfa4d92fc92c4be98d92d232a4bd98a12fcc3c4bea4f12d031c4be18a12f692c4bd18a92ec6204b38c792ee9344baa4b12f26254b30ca92f0c384bb98812ec9324baa4b12e86284b930e12e66294b70ca52cc3144b930e12d631d4b28c512d431c4b88cd12e03284b7b0f12dcc384b6a4c92d892c4b598812d43364b40c512d2c3c4b40c712ce9324b324b12ca6204b198d12c26284b230e12c46404b224f12c26404b1b0e12c492c4b098812aa63549d18812ae92c4b018c52706204a1988526e6204ac30e12786204b030f12b2c3849b24b12be6354acb0e126a6204af0c712ba01c4ae18812a833549a0c512b692c4a118812aec404ad24c12b29314ac18a52646204aba4b12a66294a798952626204a018852606204ab19012aa9304aa0ca12a69344a830e12a462a49c98812a23284a830e127e6204a7b10129a31c4a5807129c92c4a6a4b12983144a5a4b12943144a4a4f1290c3849f188129093c4a30c7128a31c4a3b0e128cc384a2a4d928292c4a224f128693049e18a12846284a0b0f128093449f98d127292c49f988127c93049e98a127892c49d98a926662049aa4d127462449924b127263249c189526e62449b30e126a62049a0c7126693249924b126262a49818a125c93c49780d125cc3c49698c125693c4943101258640495b0e123a93648da4d523292c49518d524862049498d1250930488810124e93c49224d124c640492a4d124a940492190123e940490a501246634490310124293049130e123e935490a4c924092c48e18a923462948fb10123c93c48e989123864048da4c123494048b8ca122002848b0cd122a3284898ca122431c48c9891230c3c48b0cd12283284898ca122431c48b8ca122e34048b30e122a92c48a18812263354890c51222c3c4880ca1220340487b0e114092c39f8ca921c0362f280d0bc801045a988513e620af28ca6e7c31fb5e0c50bca02939f007cd780083d70d30bc60102f1004121a03442f8d3121a94045cbd11216c4248624d51506203938ca0bc201048580d116492cc471906e4c629b5d988111c3413930ca4d76314af00078bc001246ca4d0d0e04034300d120e93448300d1214c38484a4d916292c48400d920e94048280a0bbe034478bd2120c94048298a11e6c4147930f91dac38343a4d920893546c18d9160620c740d0703a336bcd8cd6bbe329b5d0c511d004140e80d8f360352ef80a4d7400846ba500d0a04c34201011f6034475bd1120694248024d9202935452a4b2f34641c7f98d6d726203cd0d051fe33535c8c5120404247d00d91f2034aef0078bbc012480b1311ee0344802506f32641b5c1880f3234135c0c511f002aaee8078bba0123cd3d311fec4c2ee01011ec03447f310514892c3910ca91fa0364763d10d0ac4247e31051f694247d25051f294046b19091f062a47b98a5146620c0e0d0af30341aee0cd71ec329b5b8c510380423cc0104bb803547b00a4d6e00847aa4d51e862b45118811e603447900d1170c41457a4b31e0641b5b18811e034135b0c511e2036aed8078bb60124783d111dec3845724b0e4232a47700d8bb4010475bd211da03444e24b2d6a62035a8c511d8036aec8078bb2012475bd1115a92cc7319071d4635b5a18811cc3414750cd4d68314aec0078bb0012447a4d11d20342eb80411d00342eb0040baa0102ea00411cec4847330f0ba601047280a0b9a0103c38cd0b980104729900f0c04047230e11c4620c430d06f16335b598c511c603646f80791bc01cae900491c463446e807310a335bc50ca6d64314ae8804af16940ae800a11c263547018811be33546f0cd11ba314c420106f12035ae80076d6200846e31051b6c3834181011b40362e580430266404098d00d04040c0698d101a33434080d30186284060ca0d00028c04990101234033f81011b2934c0398d100e33433f00d11b002846abd111ae935c1598d700c634b5818810563354030cd0d6031433e80d11ac02aae50078b9401246abd13054629c0298a2d5e6204150ca500a3283578c50cf8028ae48078b92012c0018a104e32833d80a0b90010bfd98a0ffe32833d00a0b8e010469a4b11a402a2e080a0b7a01046880a0b7801046a3d111a00282dd80411a6c3843c0cd90803342dd00411a4f4446899091a064043b810907e040465988518e6204630c7ed5c314462007ab8c012467bd11194620c3f0d070fa3354628c76d5a314460007917e01cae2804919cc39466b0e11926204660cdf08a335b560c5117c01e45e8072b88012465b0e119463646498d117801c46424c918e92cc3e0caf088329b558c52b860124633d130fc942c22a50118a642c3d8d0ab8402846230e118663746118d51826204600cdd17e33645f0cd517a33445e0c530f4037c2180d517601fae10076d54008ae08c76d523142e08074d520084453d11174c422dc804116cf4845c80d1166f4445c3105158942bfd190aefa641b541880ff43423be8d04d5031433c810916e036adc0078b7001245b3d2116a03445a3121166c4845924f115ec3c458a4d1160028457b0e315c629b53988115c3293538c52b6e01e2db8049138c38456a4cad4c6203530c52b6c01e2db00490e8f482da8041158948bfb98d0fee33433c00d2ee8641c3918a6d4a6203ba0d050e43293528c52b6801e2da0048ee89342d98042ee6635b521880ee63353520c52b6401e2d9004aee4641c5598a6d466203b90d051563293518c52b6201e2d88048ee4940455a4d0b6001045530e115293644ea4b2fe862a33b80a8b5e01045400a1142c3c453a50114c02844e30e114a935bf998daee0635c5218a6d446203f98cd8ee03354520ca4d4431433b00d914602a45100a2b5c01e2d70049142c3ec5018a6d426204500ca4d4231444f80a2b5a01e2d6804913c93ec3898d6d406204388cd4d40314ad60078b58012bb59906d3e6203b58d04d3e314ad58078b560122d5004313a635b4f188113a33534f0c52b5201e2d4804913893eb4e9880d3a314ad40078b50012bf798d104233433a80d0afa01044db13113463444c8cd11300342be004111e94c2bd8040af40102bc8040af00102bb8040aec01044bbd110e2c383890cd8aea0102ba004112ef4443824b0e2232a2b98040f50c3c2b90040ae201044b24c0ae0010446b10112862844880a0ade01044b31011266283838cd11200282b7004112cc4044918a112ac402b68041128c4c449b10112494c4462500e0c3282b60041122c4c44831011169402b58070e0a3282b500410be3342b4804111e9342b40040ace010446a4c0acc0104473120aca010446b10111862844580a0ac8010444a53111494044418a11060282b1804110e62844100a0ac4010444bd110b4c422b08041110f44443b10910c635442988110801e2b00041106f444413108e083282af8042fdc6284120ca0ce80282af004110094c43f98a10f232843b00a0aba0102ae0041102f442ad8041100c382ad00410fef4443f19050fa63543e18810f631e43d0078ab201043cbd110f062043b8078ab001c43b3d10ab001c43ab1010e894c2ab8040e063282ab00410e8c482aa80410e69342aa00410e0c402a980410e49342a90040ed6c402a88040aa00102a78040a9c010438bd110e092c2a68040a98010bf698d0ce603429f80410dec4c43718d10da33443600d0a7c01029e80410c8f4cbf61900ce404029e004106a92c43598d10d433443480d0a76010433a4c0a7401043430e106e92c29c80410cec404330ca0a7001041a1880a6e01029b0040a6a0104303d11066c384328ca8a6801029980410c0f4441924b10c833629900410c662843100a0a62010430b0f0a6001043030f506092c29780410be3342970040a5a01029600410bcf4842e24c0a5601029500410bac4829480410b694c42b18a109e02829400410b8c4042a98a109c02829380410a862842680a0a4c01042e31010a66282928042fd4640bf498d0ce204033800d0a4801042dbd110b4c4242cb0e10b063642b80d8a4601042b3d110aac4242a30e10a6942bf518d90a46354289880cde0364280078a44010427bd1109cc42426b0e0ce2636bf40cdafcc6403370100a42010bf2990109863433681010960342900042fc863433600d0a3e01028f0042fc462833580a0a3a010424a5310906284210ca107c02828e004108e6284208ca107a02828d8041094f44424b0e0a3401042430e508ec3842318dd08a635422188108601e28c8041084c39420b0e108062041f8078a3001c41f30e507ac3828c0071078c4041ca530a2e01041db109074c3841ca50afc263633500d8a2c01041ba4d0a2a01028a0041074f482898041072c482890042fc062833480a0a2201041c24d0a2001041bb0e106c936418a4b2fbe62a33400a8a1e0104193100a1c01041830e106a931bef18d906832a33380d8a1a0102860041066f4441924b0a16010418b0f9060c3828500409fe010417b0e104c92c3330100cca04027f00409fa01027e00409f6010415a500b1c04c33201009f4010414a50105c634331810105a03441424d0cc403427c804104e6282c580d0cc20282c501009f00104163d110460422c481009ee0104152530b1003427b00409ea010416312105094c27a00410483402c300a09e60103800ca0b0a0342790041056f4441530e105293e41424b104e3423ff8cd904402a2c200a09e201041324d0cc00402c100d0cbe0282780040b020282778040b0003432f00a09dc0102bf8100cba0342768040cb803441280a09d80102758040cb603432d00a09d401027480410429342a20100cb203432c00a10486282a100d0cae0284121900a820282a000a0cac01c41118a1046f4841119310426343ed0100caa03441024b102263540818d0ff262032a00d0fb004032980d0ca402840798d4fe0620b4e0c50ca2034ad3804903e64c40f18d0ca003440698d0c9e03440598a0fae03432700a101462832680a100e63432600d103a02840cbd1101263540318d0fe6620b4d8c50fac04232580d103802aad300490086283e980d0c9402840198d103632832480d103402840118a0fa403432400a1032f4440418a50026283fc1882d3431432380a2b4a01240c312100062832300a2b4801040ba520fa204032280d0fa004032200d0e029403e780d0c8602832100a0c820283e680a0c8001c3ff98a0f9803431f80a0ffc94040a8c70c7c04040a0070ffa62831e80a102cf443fe18a0c7802840abd10c7602840a3d11026f44407b0e0ffc6323fb9882e3231db4c8c50f96036ad18049026f4440924f501c92c406190900a6403f20d06e3031db4c0c50f9402aad100490166403e400a1024f4440898a50206283fb188100464c3e380a101ef4440724b101464240419050026403fa9880fc6341b8b8c76d2e314ad0804901af4440624b10166354051880fdc335b4b0c50f8c01ead00049012f4440424b0ffe62ab8d0c76d2a3143e280aab3e012403b0e500cc38402a4b100863740198ccffe62b40118850026204000cdcff632b3ee0c7ed283143e2007ab3c0123ff9930b060283ff3d10ffa6423fe1900ff664cace8040ff49483fb98d0c740343fb18d0ff262831c80d0ff06403fa98a0c7002831b8070fe6c383fc24b2d263143e180a8c6c01cace0048f8402831a8070feec383fb18c4fea6203f00cd6d243143e0807ab360123f8a4b0fe8335b488c50f8002a31a0072b340123f830e0fe663eb480c50f7e03631980a2b320123de80d0c640283f90070f780283188070c600283dd80a0c5e01c3f8b0f8fe0c383ee8cd6d1e3143170072b300123f7a4d0c5a034aa58040f7403431600a2a9401031580a2a920103f718a0c54028aa40040fdc640b810c72a8e0103148072a8c0103f6a4d0c50034a848040fd6f443f624d4fcc6353ef1880f7204231380d2a1001031300a2a0e0103f5bd10fc66293ee9880c4a028a830040fc462831200a2a0a0103f51900fd263431180d0fd001ca820040fcef483db80d0c44028a818040fccf443f2b0f8fc8c383f1a4b0fc46423f01880f6c02aa810040fc2f483f018a0c42028a808040fbec3e3ef30e0fba92c3da80a8c4001ca800042b2e04c30f80d2b2803430f00a0fb8628ac98100c3a028ac900d0c380283ee1932b22034ac800d0c3601caa280d0c3401c3edbd10fb0c383e88cd4f963293df8c52b2e041b470020fb6f443eca508fa83413e70ca4f9231d3df0c50f70041b468020fb4f443eca4b0fae3353e40c74f783143dd00d6b28029b460020fb0f443e90d04f8e31d3dd8c50fae9403e68ca0f8c31c3eb3d10faac3e3ea30e0fa69423e924b0f983293e28c74f8831c3e18c52b26035b458020fa2f443e830f4f9ec383e724b0f9a3423e60d04b0631d3e10c50f6e041ac900a6e28011b450020f96f443e530e0f9292c3e41908b066363e39880f8c3423e28d04f883402c18c74f823143db0106b22029b898046d120083e18d00f843283e08c70f80c3e3dfb0e0f7c92c3de98f8f786363dd9880f6a035ac800a6d100083dd2502a8a0343dcbd10f70c383db8ca4f6c31d3da8c50f429413b8a4b0dfe32a3da00d09d00103d980d09ce0103d2b0e0f5e93d3b7a4b0dfc32a3d900d8f620342730040ef892d3b724b0dfa32a3d800d09ca0103d33d10ee692c37d8ca8ec80422720040f5ef4837d0cd0f5c32827180409c401027080409c00103d3bd10ed8c383d6a504df233626f8040f4ef443b5a4b0df032a26f0040f5862837b8cd0f5602826e8040dec3283b101009b80103d524b0ec203426d8040f3e6413b51880dea31e3b000d09b40103cf1904ed262037a0078f52c383bda4b0de432a3af81009b20103af01009b001026b8040f4af4c3d430f09ac0103d3b0f4f4c9353b3a4b0de232a26a8040f4ac383ce24d4f1e9313b324b0de032a26a0040ef292d3b2a4b0dde32a2698040f483342690040f4694c3d10ca09a201036f0ca09a00103d03d20f42c3c36e8ca099e01036e0ca0f40f443bc24b0dbe32a36d8ca099c0102668040f3e63436d0ca0eba0403cf00d09980103ceb120f38c4036c8ca09960103cabd20f360342650040f22f443cd3104f329363b824b0dac32a3ae0108f300362648040f2e6343ac8100f2c0342640040f2af443ca30e0eee92c3c998d8daa32a3c900d8eb00342638040f22f443c830f8eec92c36a0ca898c0103c7bd30f186283c40ca0f0a0282628040eae0403ab00d09880103c730e0f1a0362618040f18c383c598d4f146203aa80d8f1201e2610040f10c383c39880ea80363c3007898201c3c2b0e0eae6362608070f08c483a881009800103a8010097e0103c1bd10eea92c3690ca8ea40423a7810097c0103a700d097a01025e0040f06c4825d8040e9802825d0040e9603425c8040f026283688cd0efe02825c0040f006283680cd0efc02825b8040d9a32825b0040f04f4425a8040f02f443c03108d9832825a0040efef443bf3108ef4c383a500d89660103beb120ef8c3c3b9a4d0d963282590040d943282588040ef69343648ca0e920402580040ef4f483bcb100eec9403640ca095e0103bc24f095c0103b830e0eee9323bb24b0e9002a2568040eeac3c3a380a09580103ba24d09560103b9b0e0ee49363b424b0e8c02a2550040ed6c403b8a4c09520103b3b0e0ee093e3b7a4c4edc9303a280d89500103a180d0eda028253804094c0103b63d10ed692c2528040ed46283a100d0ed20282520040e820342518040e800282510040ed0c3e3b3b0e0ecc9363b2a4d09420103b1bd10ebcc383a898d4ec86293a29880d8c01e3b1bd10eb46413a698a4e886203628078eba6413b118a4ec26283a11880ec03283620078ebe6293a49884e826203618078ebcf443ac1904e806203610078eba93c3a618a0d7e01c3ae3d10eb6c3e3ad30e0eb293e3ac24b0e966293a41880d7c01e3ab9900eac6343aa8c70ea801c3a9bd20ea4f483a8bd10ea0c3d3a7b0f0e9cc383a6a4b0e986423a59904e8e6202258078e94f483a4a4f0e906403a398a0d7a01c3a330f8e8ac383a224b0e8663e3a118c8e826303a0188094001039eb120e7e34039f010093e01037e0d3093c01039ebd2093a01037d8d3093801037d0d3093601039e24f0e2434c24d0040df034c24c8040e2034c39d80a093001039cb12092e01039b3d30e7494c24b0040e72f44392b108e40c4138eb0e0e70941397a4b0e1e34224a80409280102498040e6e9403770d30e443402490040dda3402488040e6cc3c248004091e0103870d30dd63402470040dd43402468040e1a04c3748100da434c30c813091801030c00d091601039ab120c2e0402450040c2c0402448040e5ec4030a80d09100102438040e680282430040e660282428040e1834c3858d0090801039a3d10e66c4139730e0e4894238fa504e3692c3850108e6494c3988d30dcc3402418040e60c402410040e60c4c3728cd0902010397a530e5c0282400040e50c4c23f8040e54c4c396a500e583403720cd08fc010394bd30dc634023e8040e54c3c23e0040e0233423d8040e56f443943104e54c3e394b0e0e4693638f24d4e1233623d0040e50f4c3710d30e1033423c80408f001036f0d008ee01036e8d008ec0103938cd08ea01036d8d30e0a33423a00408e60103933120e4a9302390040db03402388040c280282380040e480282378040e4694c36b8ca08dc01036b0d30e443402368040e423402360040e40c3c2358040c260342350040e3e0282348040e3cc4c3698cd08d001038d18d0e0033430900d08ce01038c9900c220402330040e3063430800d08ca0103820d008c801038b18d0c1e0342318040e2a62830700a08c40103658d008c20103650d30e063342300040e3a93022f80408bc01038e3d20d8e33422e80408b801030680a08b601038d80a08b401038c9900c1804022c8040e2e63430580d08b001038b18d0c1403422b8040c1202838a98a0c1002822b0040c0e02822a8040e3463430300d08a801038a00d0c0a0282298040e3464c2290040e32f4438c30e0e2e92c38b1904e2a6203810d08e2602a2288040c08028228004089e04030180a0e283343898ca089e040388bd30df0f4c38298d0e086343893d10e22c3838824f4e1092c38398c8e06620387a4c0e1c6403868070c040283861930e166403850070e1294c3712500e10934383b100e0c31c36da500e0a9343822500e0432830080a0d94940381a4d0e0432830000a089c04c2ff8100bfc0342260100bfa034380a5308940342fe00a08920342fd80a0e006342240100bf4034380193088e03422300d0bf202837c3d30dfec3c36e9930de2f4437f30f4dfac3c37e24d4dc692c36898f8df663537d18c8d966203630108da063037cbd10df0c3837124b0dee63e36d98d8d9462036d1930dec63437a8cd0d8804037a00d0de6935370a4b0de46353649880d8604036100d0de2f443783108ddec403762504dc092c36c9908da86413641880ddcf44376b0f8dd8c38372a4b0d9e6323639880d8203636c2530dd66403750c70dd201c3741930dce01c3733d20dca94037230f8dc6c3837124d8dc293137024b0dae63636998d4d9c62636000a8dbec4836f3d10dbac3836e24f8db693636d24c4db292c36c18c4dae62035f80a8dacf4436ab0f8da8c38369a4b0d7c0363693d20896034368bd10da0c42367a504d9c92c3669908d9831c365b0e0d94936364a4c4d9092c36398d4d7a02a3633d10d8ac3836224f8d8693c36124b0d8264122598a4d8062035f8d08d7c3412258ca4d7a3143509880d780283521880d4092c34f9880d3a62035da4f0d6cc3c35d00a0d6ac3835ca4d4d6063635c18a8d4462034d8cd8bf003635b80a8d6cc383539880d6ac3835a24c8d4c6203598ca4d643143588048d323342fb80d0bec0343579900d303282fa80a0d2c31c2fa0070d2a3282f980a0d60c38357a4b0d2831c2f90070d5c31c3548070d5c92c3568cacd583293558c50d54012354a4b0d5093c35218a0d4c63435124b0d4e6263531880d2631e2f88078d2431c2f80070d4a62835224b0d4662a34f1880d2231e2f78078d3e93434ea4b0d446323509894d2032a2f700a8d40c3834f9880d3c93234ea4b0d38c3834c8ca4d2031434700d8bda02834600a0bd801c34e30e0d3433534b8c74d1e3142f58070d2c31c2f50070d36c3834d24b0d2a31d34a0c70d2631434580a8bd201c34500a0bd001c34cb0e0d3092c34b9880d2c33634a8cd4d283343490c50d1201e3498cd0d2431c2f38070d2293234824b0d1e6203440078bcc01034730e0d1a92c34618d8d160353450074d120113440020d02634b278cd0c9e034343a500d0c93433f18d2c9833432600d0d0a94134224d4cfe63533e98d0cec620ac70d06cc8335b258cd2bf03142c70104cc803532580d0bf000833d98a2c8c3282c580d0cc20283413d10cf0620b0b8d06b14335b088c76bee31430b8104b140353088074bee008ac48cd6d06329afb0c50b1203534180a4bec0083413d10d0064233e1902cd8341ac40ca6c2031dafa8c50cd80412c400a4c2001d2fa8020d02f4434024b2ce8335b0a0ca6b0c31dafa0c50ce803530a00a4b0c01d2fa0020cfef44b098cd6b0a329b090c76be631430980d4b0a0293090074be600833f30e4cfac3833e24b2cf6337b3d0caeb0831daf90c50cf603733d00acb0801d2f90020cf464c2c180a0cf294833c18d2c7433431d00d2c6e31c31b8070cecc38ac10ca6cbe31db1b0c72be23142c100a4cbe01d31b0070be200833c30e2cd2335b068ca6b0231daf80c50cd203530680a4b0201d2f80022cee335ac00ca6cbc31db1a0c72bde31433b80d4b0002932f0074c6801c2f78020cec63eabf8cd6cba329b198ca2bdc3142bf80d4cba02931980a0bdc00833aa4d2c5a3342a20100cb203433a18a2c543282a100d0cae02833a1900c040342a080a0c0201cb148c70a8002832b0070ce6934b140cd0ce493533718d4cce620b138cd0cd6628b120ca0ce264033818d2c463343378c70cdcf44336b0f8cd8c383359908cd26203353d20cd2628b108ca0cd0c3e333b0e2c4031c332bd10c2e64132e9880bfe01e33318a4cc062132d9880ccaf443311904cb462032c0108bfc01e30a18d0cae0402fd8070cc8f44331b0f8cc4c3830998d4cbe6203308108bf401e33030f0cbe64030698d0bf201c32f30f8cbac3832e24f8cb693032d24b0cac03632cbd10cb092c32b8cd4c0432932b0c50ca6c39328b0e0c8a33731f0cccc743153198c50c3e037b06004ebda00832abd10ca492c3270cd4c843293188c50c5803530f00a6bd800832a0c74c723153180c50ca6f443292508c903413208ca4c5e314328b0e0c9a3373238cd4ca032731c0c54c5c31431580dcc4a035b05804ebd6008327bd10c9c935326a4b0c8032a31b8c50c54035b038046bd400832630e4c96c3832524dcc9293332424b4c8e92c31f8cacc6c31432300dcc3a02bb03004ebd2008322bd10c88c3d321b0e0c84942320a4b0c8034231f8d04c6a3143110106c1203530e00a6c0a011af40020c7cf4431e8d08c7834031d8040c74c3831ca4c4c7092c31b8cd8c6c33431a8ca8c42035b020046bce00831a24c8c6692c31918ccc6262b3181894c5e6213171880c5202b31000a4c3601faf30020c5af4431624d4c5692c3150cd4c5231430d00aac0001231430e4c4ec3831324dcc4a92c3120cdcc463333110cacc423153100c50c3ef4430f2508c3a341b048cd4c3832930d8c50c34042b018048c2e9403089900c183402270130bfe04030c24d0c1e6343050cd08980402fe80d0c32f4830c253089603430bbd10c2cc3d30ab0e0c286423099904c1a6203010108c1c6283040ca08940342fe00a0c286283038ca08920342fd80a0c2693430918d0c0c3342240100bf4034309193088e034308bd10c20c383079904c1c6203008108c1a6283020ca088c0342fc80a0c18f44305b0e0c1464130498d8c106203038d08c0c3413028cd8c083143000108c0603630118a0c0232830000a0bfef442ff30e0bfa6412fe1880bf63422fd0d04bf23142fb8ca4bdc3142f680a0be831c2f50070bf0c382f98c74be431c2f88c50bd201c2fbb0e0bec9302faa4b0be83362f98cd4be43342f80c50be23342f80c70bce01c2f7a4c8bdc92c2f30040bda92c2f618acbd66202f500acbd20292f4007cbce0092f30020b5a92c2f28cd0bc803424f80a8b6492c272010093802a27181309360342f180a0b58c382ba81009340362d5a4b09bc04024c80a8bc4f442d51880b5092c24b80a8ad204c26801008ee02824a013099e04023b00a0ace0402f080d08ea02826701309260402b500d08e802827e01309f603423980a0bc0c482b281008e40282edbd20bbe3342eb01309940402ecbd10bbcc412e52508bba9362d724b0b4c6422c70d08bb833627d010899204023680a8bb6f442dba4b0ba80422ed00d08d802a2ecbd10bb0c3e2db24b0ba604223580a8baef442eb30e0baa93e2ea24c8ba692c2e418a8b6a6202d20ca8b1602a2b081009860342e918d4ba26202e80c78ac004026100d0b9e6352e718809820342e698d49866342e61880b466402c50d0091404c27c01008cc0282c48d009ee0402e580d0b9294c2d118d0b1033428f81309ec03423280a09ea04c2af810090e03423200a0b406282c30ca0abc04023800d09e60282cf98d0b0a33423501009e403423380a0b94f442e4b0e0b3c6282c20ca0b900422e380d89e20282e39930b3a3282c180a0b8c6282e08ca0b7a0282ad8100ab40342e330e0b8a6372e218d4b866202e10c78ab203628c80d0b82c382e018dcb7e6352df1880ab003628c00d0b7ac382de18dcab66362dd98d4b746202dc81009660342dc3120b6493425901008c20282588130aac03423000a0b6c94028981008be02822f0100aaa03425700a0b5cc382dba4c8b6c92c2ce18a8b0432a2da80d88b803427800a895a0282cd98a0b0232828881008b603427780a0b689342a90100b6603425580a0b64c382d8a4d8b5292c2cd18a8b0032a2d800d8b5e03427700a89540282d5b100aa204025480d0b50c382d724f8b5a9312cc98d8afe33627680d89500342758130a9c03427480a0b58f442d5a4b0b540422528100a9e02a2a680a0b52c3e2d430e0a9803628500d0b4ef442d198d4b326202cb8d088b201e2ca0cd0a940402d3bd10b4a6412d098a4b306202a48108a0c04022c0078b406282a401008aa01c2d33d10b4ac382cf98a4b3c6282ce1880b263362d201088a801e2c90cd0a0604c2298070b46f442d130e0b4292c2d01908b3e6412cf1900b366202c88ca8a8e0422810100b3a03622900788a201c2ce1900b3662828081008a001c2cd30f8b32c382cc24b0b2032a2a300d8a000342cbbd10b2cc3d2cab0e0b289422c98d04b243292c88c74b203142a2810889e0122c7bd10b146352bf988089c01e2c7bd10b186412c398a4afc6202a1810889a01e2c318a0a840402248070b1cf442c6b0f8b18c382c298a4b086282c11880b160422240078b14f442c4b0f0b10c382c3a4b0b0c6422c29904b086402c09880a820422c180d888e01e2c11900b026282230070b00c3e2bfb0e0afc92c2a000d8af2c4c2ba3100aeec422bb3104ae6c402b930e0afa9362be24c4ad06412b198f4aba6312bd98a4aa66202a58cd8a880362bc31089bcc4024a1904aa26202bd3d10af2c382bc24b0ae26352b798c4acc6292b11894aa06202bbb0e09266352b518a4a9e6202bb30e0abe6292a71880aeac382ba24b4ae692c2b818acadc6272ab1884a9a6202b93d10aca6352a61880ae29402b824d0adec4c2b73100ac89402b698d0ad831c2b5807099c9402b524d0ad2f442b430e0ace93e2b324d89f89352b2a4b0ac86322af18a8aaa6202a40ca8a8402a2b1bd10ac4c422b098d0ac031c27aa530abe9402af1900a8e3282a080a0abaf442ae1908ab66402ad18d0ab231c2ac0070aaef48258a500aac93422f1900aaa6342aa30f8aa6c382a924f8aa292c2a818d89d663525298d0a9e62a2a718a4a9a6282a61880a8c31e2a00078a96f442a524d4a9292c2a40cd4a8e31d2a30c50a8a02a2a23d10a8692c2a10cd4a8231d2a00c50a66c4229b3104a64c4029830e0a7e93629f24c4a5a64129418f4a3863129e98a4a1c6202848cd8a5ec3829e24dca7693129098dca3663129d18aca7262929c189ca2a6212869880a1033629bbd10a6cc3829518d4a3c6292861880a6ac3929a30e0a6692d29924b0a6263329598aca4e62728a1884a1662029830e4a5ec3829498dca4c6332899884a146202973d10a5ac3829624f8a5693629524d4a5292c29298c8a3a62a2891880a0a32a2943d10a4ec4229330e0a4a94229218d8a466342820cd8a4431c290bd10a40c3e28fb0e0a3c94228e9908a226202810ca0a38c3928db0e0a3463628c8c70a3001c28bb0f4a2cc3c28ab0e0a28936289a4b0a2463622e18d0a2262a2808ca8a20933287a4c8a1c92d286a4b0a1862b28598a8a146202800c78a12c3928430e0a0e93728324b0a0a3372820ccca0632b2810c74a023152800c509fcf4424519049f063527698809fef4427e18d49ea62927598809fcf4427ea5089f264127a18a49d462027ea4b09f663524398a49d262027e31009f694023818d09e662827d3d109f2c3823518d49e462927898a09e062027c3d109eec3c27b30e09ea94227a24b09e664227919049e264027798809e064022d98d09de62827730f89dac3827624f89d693627524b09d2636270b1049bcc4026b30e09d0930267990495262026c30e49aac38273a4cc9cc931272a4c098063725c18cc9c8629271989c96462125418809c4f44270b0e09ae92c26698d497862925b989494c62027030e49bec3826f24b09ba63326718ac962621252988099864126e18a49b662825218809b432826c98a496062125198809b0f4426ba50898e64125d98a494462026b30e49aac3826a24d89a693426924cc99663726318d498a633268989c95e62125098809a0f44267b0e099c936266a4d4998931265a4b097462a2571880994c39264b0e0990933263a4b498c92c25c98ac95a620262b0e098863626198d098431c2608070980f4425fb0f497cc3c25eb0e097894225da4b097464225c990495862025c3d1096ec4225b190896a64025a0c70966c3c25930e096293625824c495e92c25718d895a63425618a895693325524c895292d25424b094e63325318ac94a62a252189c946625251188494262024cbd3092894c25024c08ec64c24bbd1093ec3d245250890c93d24f24d493a93223ea4b08cc64224e18d493663223098808b2342227010890e93423999008c863424d3d10932c3824c24f492693623ca4b08e8636230188092ef44248250492c93124aa4c08f092c23919088d664122f988091e93c24a30e092693622f1880924f44248b0f8920c38245a4d890a931240a4b08c663622e98808ae33622600d88b8620247b1308e294c247190091a31c2463d2091694c22580d0914f44244b0f4910c38243a5088e064223519048b66202433d1090ac4124030e08de942234a5048b492c2421908906f48241313090294024024c08fec4123f30f88fac3823e25088f694123d25008f293623c24b08dc63623418d48c462a22b0ca889402a23bbd108ecc3823aa4f88e8936239a4d48e492c23898c48e062a23798948dc62022a8ca889202a236bd108d8c3e235b0e08d4936234a4c48d092c23398d88a833622400d88ce64c2290cd088e0342333d108cac3823225088c664123118808a2328230b0e08c093622fa4b08bc63622e98d48b863422d98a88b46252280ca888c02a22cbd108b0c3822b99048ac62022a8d088a83412298cd88a43292288ca08a031422780d889cf44226b0e089864122598a48946202248d088903412238ca488c3141faa4b47b492ca2298d64f862b8fb188088a33513e0cac3ec31422200d22ec01e0bb00487c292c96b99064f262b8fa98805ae34113c8cac3ea3148ba80782ea01296b19364f0635a2198a63e862016b0d344f03352218ca43e83148ba00782e80121fa24b47b292c1f9b0e47b0c389e599064ee6378f9988079634113b8cdc3e63148b980782e60121f924b47ae92c96899064ec62b8f918805a234113b0cac3e43148b900782e40121f8a4b08852501eb24b04e832a0b880407e092d1ea24b24e662b8f898804e632b0f88c522e001e0b80048876f54220b1008800341fbc940872f4e21c3d3486ef4421fb10481c9421eea4b277c64d99a990a584641a1f18d64a26298f8188077c34d19a8d0858434121f0cd44a23290f80c5038004221e80d88780348b780782de0121fbc9407de92c938193658264192818a63de6201380d345823411280ca43de3148b700782dc01221dc9407dc92c9de190687463592798a63dc6201de0d048743351278ca43dc3148b680782da01221cbd107da92c95f19364de6419df98d649c6298f6988057c34d1378d0477e3351270ca43da3148b600782d801221c3d107d892c9b019366be63592698a63d86201b00d346be3351268ca43d83148b580782d601221bc94086cc4a21ab1207d692c9dd19064986298f598807743411260ca43d63148b500782d40120b4804084af4d2123d28846f48210bd10868c42219b104864c40205a5088629361f524b283a64d999190a574641a1818d63d462020e8d3466434215d0d048603350f50c5037e04221780d885c0348b400782d00122103d1085ac432163104818943205250885693721524d87b692c9af190e66264295c9906852637a1418d648e62b8f498806bc3431988d085723412148cdc8503351238cac3d23140df010884e03621300d22ce01e0b3804884af441f4a4b0848f45211bd107d092ca0d990e84463592318ae3d062020d8d0c8443351230cac3d03148b300782cc012210bd14840f4420fb0f87ce92ca0d190e48a62b8f398808343431228cac3ce3148b280782ca01220f494083af4420e3128836c3e20d30e08109361f324b26586361ad8cd837a0360b2004276c64195918d63cc6201db0d045643350f30c522c601e0b18048832941159250083092c1580d0082e02a0b080a02c001020b18d482a62120a188276a3419588cd482631f8f28c5082401e8b1004a7683419578cd62c231d8f20c5076804115780d42c201d0f200208212501f2a4b24ca64d9ad190663e64092018a63c66201328d346b434118f8d004803290f18c503780408af80782be01298f18d063c3340dd80d26b2641a0898d63c46201ac8d048223350f10c503740408af00782bc012208494081ec4e206a53881294c9bd99366b063598e98d247e6298f098806f634d1ac0cd463a33411f8ca43c23140dc80d22ba01e0ae804881ec381f224b26ae64d9d999064c463591f18a63c06201ab8d347663411310cd447c3290f00c522b801e0ae004a63063418c0cd0370034207494081ac389d919064946359aa98a662e6288ef98807643411250cd46aa32918b8ca03be3140db80a22b601e0ad804881925092219066a863598b18d24826298ef18804883411aa0cd462c3341208ca43bc3140db00d22b401e0ad0048816f452053d10812c38a04190e80e6379a998a662a6288ee98808103432038cdc6a632918a8ca03ba3140da80a22b201e0ac804880e95898918d06283340da00d02b0010a0318a68026288ee188080c3292008ca03b83141fd00a22ae01e0ab804a75e6419d718d63b66201d78d0475c3350ed8c522ac01e0ab004880cf44202a50c75e942202250480692c1d60d086e834020100a82a80280a98040802c3820018dc7fe6351ff18847fa6209d68cde6ea3351fe0c7e3b43141fd807a2aa0121fd30e27563379b98cd62a831d8ec8c507560371b980d42a801d0ec80227f264195018d63b06201fc8d045403350ec0c522a401e0a900487e4f4c1fc31507de94c1f83d107eec491fb31207eac3d1f2a5087c2934988990a53e6419fa18d64766298eb988062234214f8d047e833511d8ca43ae3140d9810a2a201e0a880487d89401f224d07e72501f930e07e294e1f6a4da53c64d9d498d64746298eb188053c34d1d48cd44743290eb0c522a001e0a800487e0f441f5a5087ce9409b719064726298ea98806dc34111c8ca43aa3148a7807829e0121eebd107dec381f724f87da9361f624d47d692c91c190675063598718aa5366298ea18804703411d40cd461c32a14d8ca43a83140d900aa29c01e0a700487d4c391edb0e07d29371f424c87ce92c9f318de46c6359a898ae61a62a94d18a63a66201f30cdc46c3351a88cac61a32a14d0ca43a63140d880aa29a01e0a680487caf441f2250a6d864191a98d66a062998598a23a46201b60d0446a3351a80ca46163280e90c503600288a600782980121f1a4d274a6419f118d65306298e8988074a3411f10cd45303290e88c5229601e0a580487c2c381f024d87aa92c9ef98de7bc6359a798ae61462a94b98a63a06201ef8cdc7bc3351a78cac61432a14b8ca43a03140d780aa29401e0a500487aec401eea52a74864194b18d639e6201d20d0452c3350e78c5229201e0a480487a8c381ee24fc7b693e1ed24c669c63798498da52a6359ec98a639c6201a70cdc61233614a8cd47b23290e70c5035c0368a400782900129a619367426359a498a639a6201a60d347423351a48ca439a3148a3807828e0121ec3d107ae92c9eb190e5246419d118ae7406298e618807ac3431490d0474432b1d00ca43983148a3007828c0121eab0f87a8c389cf98de6ca6358e5988073e3371b28cd43963148a2807828a0121e7bd60794f4c098804079af4e1e63d34792f4c1e43d107a6c421e930f477a94d1dc252476293d1e8a4d474c92c98199086903421130ca835a042098004079cf4e168bd304e094d1d224b044a32a097804025c0101e8494079ef441e730e078e9411e2a4f47769351dba4c474692c1120ca825a0101e6bd104de9411dfa4d474492c1118ca82580101e63d107669351d0a4b044432a0958040796f441e530e4792c381e324dc7889331d4a4b474092c1108ca82540101e449407749411cfa4b044032a094804078ec4c1e33100786948094004078af581e23d30786c581dcb1307849401e098a04363341e000a024e01015f313077ec4010d0ca024c0101df494077af441de3128776c421b03104774c381dca4f87649361d424b26006361a30cd835803609280407712501dbbd3876c9401da98a076802809200406aec581d9b13076494c97f98d043c3401a28cd04323280d580d02460101d8c94076094e1d7a53075c9401d698a07583281d580a02440101d5495053cc4c1d4b10047094c1d42500430328090804074ef4a1d33d1074ac4a1d230e07469421a625045249401d124d87429351d024d073e92c97f18a868832a0d500a82400101c83d38726f4d1c7bd3071af441cf310873ac3d1c5253470a9491bc24f47389351b4a4b25fa6421cd8cd835204208e8040718f441cd310c732c3d1bea50c6ee93d1cc24dc72e9351cb24cc6e092d1b424b25f86421ca8cd835004208e00407292501c9bd1070e9411bd24d46ce92c08d8040724f451c8bd10720c391c7b0e071c93f1c424dc7089331b7a4b46cc92c08d004071af451c63d1070c9431c1a4fc6dc92d1b2a4b02320101c5c940714f441c4b128710c421c3b10470cc381c124f86f29361b6a4b25f26360d380d82300101c2c940708f4e1c1bd10704c4e1c0a50870094097c19086fe6280d301086fc02808b80406fb2501be3d286f6f441bd31386f294e1b624b25ec6340d280d022c0101bc3d146eef441bb25086ea6281ba0ca06e602808a80406e4f491b8bd206e0f441b7b1086dcc381b6a50846c9401b624da5ea6360d200d82280101b5b0fc6d4c3e1b4b0e46d0c381b3a4dc6cc9361b2a4b25e862a0d180a82260101b149404ca94d1ad250469c92c10b0ca868604e09d013034404008880406840400d080d02200101b249406c09411aba4d469892c10a8ca821e0101b1a4d46a492d1a5a4b03400401b149406c2c4e1ae25346ac9351a524b068e34e10a0ca833e03408700406c2c381afa5044c49351a4a4b042632a1a080d821a0101b03d306bec4c12525006aa9341a30d3042032809b810033c03408600406bd2501aebd286b8f4412225046a89351a9a4d06a292c1ad8d3841e32a1a0010826c0400ce80d021601019f810033803408500406b52501acbd206b0f441abb1386acc381aaa5386a894d1a9a5306a092c1a28d386283421070ca867c03609a00d02120101a93d206a294c11aa5006a09341068ca02660400cd80d02100101a7bd2869cf441a6b128698c421a5b0f0694c381a4a50868834219e80d82640340cd00a020e0101a4494068ec381a3190443c6351a298a468862019e00d823c0340cc80a06872501a1313868294e1a0193467e63519f18a467a62019e013841801e19cbd1466ef44195990c64863f18f98d462262118498805e63439198c7e39431417601083300348a2004867725019c30e066864119418d463862918398806043411790cd639231417480d85d00340cb80a228601218d98d4674629188188460c6200cb00d067325019c313865c64d19398d463462918298805ce0340ca80a066ef44199990c65a64119b18cc63262918798846086201808d0c5f43419190c7e3903140ca00a228401219ac940668c41199b0e064c63618c18a462e62818718806003419170c7638e31417300d83260288a08048664f45198bd10660c43197b0fc65cc39196b0e064a63718b18a462a62818698806583431788cde45a31f8e30c505ca0360c900a2280012195c940654f49194bd10650c4e193b0e064c64e192993462862918618805ee34d9180d045e03359160c7638a31417180d85c40340c880a227e0121924940626934191993864464c1908c70320034190007063ef4418f310c63ac3818e250c63693d18a24dc63492d18ca4b063064318b990862c64118a990062862b189989861662017f8d0c5ec3411890cdc5de32b9158c7e45431d8e20c505c202a89f0048622f4418830f461ec38187190861a64018618d861662817a8d0645231d8e18c505c00360c780a227a01218530f8612c3818424fc60e93718324c460a92d18224b05fc33717a0cd45dc32b8e10c505be02a0c70072278012181c940604c41180b0e060064117f98a45fc6201768cda42e31e16f00d831a02888f80405faf4517e3d105f6c4317d30e05f264317c18fc5ee63717b18a45ea62117a18805ba0360c600a2224010179c9405e4c4e178993646064117818d45de62917718805da34e9140c7a2760400c580a05d8f44175b10c5d4c38174a50c5d0942173a4b05cc3431728d045c83371718cac5c43291708c745c031516f8c505bc04316e81045b803789d80d644e0138e080205a8f4d168bd30590f4416db0f058294d14b24b041632a146810820c0101653d1458ef4416d30fc5b2c3d16c30f055c94315324fc5ae93516b24cc53e92d14aa4b041432a146010820a01016ac9405a8f44164b0e057a94115524d454a931149a4b041232a14480d8208010169bd145a4f44168b0e05a093f15f24dc53c92d14924b041032a081804057894d167a4d459c934148a4b059a6341038ca851004016600d0204010165a4d453a92d14824b040c32a14381002020101654940592c4e15b2534552935147a4b040a32a14300d02000101643d1458ef44163310858ac4016230fc57694315aa50456893f161a4cc53892d14724b040832a07f8040585250160bd10580c4a15fb12057cc4215eb104578c3d15db0e055093614da4b03fa32a0fe0ca050a03607f0040574f4515cbd10570c3f15bb0f856cc3915ab0e054e93714d24b03f632a14200d81fa01015a3d1056694215925005626281580ca050604215780a01f8010157494055af491563d20556f441553138552c38154253854e94d14ca4b03f432a14080d850003407d804054d250152bd3854894e151a5305446280fc8cd054202807d0040540f4814fbd1053cc4214eb0f4538c3814da50853494014ca4d83f032813f80d81f201014c30fc52ec3e14b30e452ac3814a24fc52693714924d852293314824c451e92d14724b04fc02a07c004051af451463d10516c4314530e051294314424f850e93c14324b050a643142190450663f14118dc50262b14018a44fe62113f18803ee01e13b49604e0c5813eb0f04a09581128d6041634c07b80404e725013e3d244cac4e130b1244f6c4113d30f84aec3812025384f294113c24f847692c119993842c34e1050d3031404e07b00404c4c40126a53047c94010a8d6044434c1098d001ea01013bc9404ecf4413ab1244dec42129b0e049c94211d24b04e834e1040d304463421108d001e8010139c9404d8c4d13930f44e2c3c12930e049894e122a53447292c1100d381e6010135b12040634007900404e0f44137b10847092c07880404dd250136bd284d8f4413331084c0c3d12db0e047a94211ba4b04626421090d084043400c481081e001011b24b01de010135bd60496c5813525304d262810f8d6040234c13400a01dc010133c9504ccc580fd0d0031004007680404cb2501323d244c6f44131313849494e122253446a92c10f0d3830e03407600404c32501303d344b4f44124b138486c4d11a30e04be94e10e8d384bc02807580404bb25412e3d604b6c4c12d30f03fe34007500404b2f4d12c3d284aef4412b31384aac4d12a31304a6c4212930e0490942121250447893611798d84383421088cd83fc3340c300d81d20100fe8d001d0010128c9404a0f44127b12849cc42126b104498c38125a4f4494936124a4c449092c11718d84343421080cd83f83340c280d81ce010123c94048cf4a122bd10488c42121b0f4484c38120a50845a6421078d083f63400c201081cc010120a5604566401070d00306040072804048125011fbd1047cc4e11ea53447892c11518d043234e0c100d01c801011dbd10474c4211cb0e047094211ba50446c94011aa4d846893111498d84303421068cd83f03340c080d81c6010119c940464f44118a534460942117a4b045c64e116993445864211598d4454634114988042e34e1140d0844e0420c000d01c4010113494044af44112313842ac4d1043130446c421113104442c4011030e043e93d10f24d843a93110e24b043664a10d190843263610c188042e3360bf80d842d25010abd38428f44109b13842494d0fd24d442292c108193841e64d10718d441a62010601081c20400bf00d0416f451053d10412c43104310840ec3f10330f440ac3910230e0406943101250440293f0fd24dc4009330ffa4b43fc92c0fe990c3f86420fd99043f46370fc98c83f06200fb80d83e4c400f7990439e6200f8b0e03ec9310f198dc3b86310fa98a43e86270eb988439c6200e50cd82fa0360f618d43c06290e698803e6c380f924b03da62b0eb18843986200f8b0e03d66370f398d43aa6210e598803e0f440f7b0e03dc93e0f6a4d83d89350f5a4b03be62a0ea188038e32a0be00a83d4c390f4b0e03d09320f3a4b03bc62b0ee98a83a66200e30ca82f602a0f318d03ca31c0f200703c6f440f130f03c2c380f025083be6420ef19043ba6400e918803883280bd00a03b8c380ed98d83b431c0ec80703b0c3c0ebb0e03ac9360eaa4b03a86360e998d03a462a0e18ca82f202a0e8a4cc3a09320e7a4b439c92c0e698ac39862a0e5988038431e0bc0078394c380e4a4dc39092c0e38cdc38c3350e28cac38831d0e18c543843140e080a82ee01c0de18d43666210d718822743418d10cd63303348c50c7e2fa31409d01043440350cc00d031401f0be80203812500dc18a436e6280d9188235834189b8cd633c3298c98ca230a31d8be0c5035804109b80d433c0290c980a030a01d0be002037ef450df3d1036c6290da98a03626208de8d0e26c3358ce8ca63243288c20c7e2f63140de810c26c0350ce80a43240280c2007c2f60080de3d10376c430dd30f0372c380dc190c36e6420db190436a6400d818823563438d28d063683378c38cd62683298c18c7e30431d8bd0c503560430d281043680370c380d42680290c1807c30401d0bd0020366f440d919083626400d818a23483418998cd63363298c78ca230231d8bc8c5034804109980d43360290c780a030201d0bc802035ec3e0d730e23543378d18cd62643298cd0c7631c31c8bc0c503540370d180d42640290cd007431c01c0bc002035b2500d619043566290d5188231a32808f00d03320280bf8078352f450d43d1034e6430d318fc34a6290d218843466208c60ca0344f440d0b10c340c3c0cfb0e033c6430ce99043386370c398d43366210cd18803320420bf0078330c380cba4dc32c9310caa4b432892c0c98cdc3243350c88cac3203270c78c5431c3140c680dc3180350c580ae3000138bb80203152500c4a5343109350c3a4d030c92c0c2993830864d0c198d43046340c098803003340bf81381c20400bf00d02fac380be0cdc2f63350bd0c742f23150bc0c502ee01c0b93d302dc94d0a4a4b025e04c08301001ee02a0b83d102ecc3d0afa50c2ae93d0baa4d42e89330a8a4b429092c0a21908274342088810820a04007b00a82d69410ae24d428e92c087813025604008680d01ea02a0b9bd102e4c380b624dc2a092d0a324b02e2042081810025803609500d01e802a0b83d102d49430b2a50429e92d0a2a4b025204208c81001e602a0b7c9402dcf440b6b1282d8c420b5b1042d4c380ada4d829c92c0a098d826e3360b481381e204c093010824a04008600d81fc03407400a81ce0280b43d142cef440b330f82cac380ad24dc2b29360a6a4b028063609b0cd82c8042077810021603607e80d01cc02a0b1a5002c46280b08ca024804c07e01002c00280afc9402bcf480aebd102b8c4e0ada5382b494d0aca53029892c09f18d0268334091813822c04c0ac01081d804008480d01ca02a07200a02aef440ab25082aa6280aa0ca024404208a81002a60280a93d202a2f440a8310829ec380a7250829a9400a624d827a6360998cd824204208a010021003607c80d01c60280a5b0fc294c3e0a4b0e4290c380a3a4dc28c9360a2a4b027862a0990ca824003608980d020e02a07c00a0288f440a1b10c284c380a0990c28064109f98dc27c62909e988427862009d8cd823e04208901001c401e09d3d10272c4309c30e026e64309b190426a63709a18a4266621099188023c0420708078262f450983d1025ec38097250c25a942087a50420694009624d825693509524d025292c094190c1e264109398fc24c63709298d424863109198ac244625090988424062008f8ca823c02a08eb0e4238c3808da4dc23493608ca4b023063707798d422e63308b18ac22a62508a18842266200890ca8222f44088310c21ec4208730e021a942086190c21664108518dc1d863508498a4210621083988020cc39082b0e0208937081a4d8204933080a4c420092d07fa4b01fc63707e98d41f863307d98ac1f462707c98841f062007bbd141ecf4407ab10c1e8c42079b0e01e4943078a5081e0941077a5001dc93f076a4dc1d8936075a4c41d492d074a4b01d064307399081cc64107298dc1c863607198801c433607080d81b6f4c06aa53416892d05524b214664d83519060b462b820988014634d0350d040b432b0208c5205001e01400481b0f4407030f418894305d24f41be93506f24cc16692d054a4b211064383d190a0d264186e98d60b262b820188011034303d0d080d234106e8cd40b232b0200c50068042813807804e012068a50418093505924b415092c843193613e64184198d60b062b81f988010c34d04f8d0410633502c0cac07e314813007804c01206e3d101b6c3806d250c1a4937058a4b414e92c86c990e0ce64185018de13c63582b98ae07c62006c8d0c0ce3410500cdc13c33502b8cac07c314812807804a01206c3d101a0943065250416092d05324b213a64384799060ac62b81e988013a3430478d040ac32b01e8c5204801e01200481af25106b49401aaf4406a313c1a6c4a06931081a2c4106830e017e93705f24d815e92c867993e0a864d84d190e13264184118de0ea63683118d609662b82518a60786200678d3c0a834d04d0d0c1323410410cdc0ea3360310cd409632b0250ca407831401980da04601e011804819cf45066bd10198c43065b0f8194c3805ea4dc17893605724b2192643829190610263783a18da0c263582498ae0766200648d0c0a43410408cdc0e83360308cd409232b01d8c500640368110078044012064250213064d830190618e62986318a207462004c0d340c03410638ca418c32801d0c5018a02881080780420120624940186f4f0613d20182f44060313817e94f05f253817a94d05e253015a92c84b993e11864d85d990e09e64183f98d60e263482418ae08e62981c988012e34f0460d341763430278d040fe3350388cd009032b0238ca407231401880d204001e0100048174f4405ca50a12c643845990617062985b98a207062004b0d0c11634105c0ca416e32801c0c5016c02880f807803e01205abd20168f45059bd10164c43058b108160c38057a50815c940056a4da12a64384519060fc63783818da0ba63582318a606e62004a8d0c11434103f0cdc0e033602e8cd408c32901b8c5006003680f007803c01205630fc156c3e05530e4152c3805424dc14e93605324b212863784498d60fa62b83798aa0b862981b18801283370448cd40fa32b0378ca80b832901b0c5005e02a80e807803a012052c944149250051bd10144c4f050b13810cc4d033b130140c4204fb10413cc4004eb0e013894f02a253413694b04d250c13294104c24f412e93704b24c412a92d04a24b20dc63603e0cd808832a01700d8034010049bd14124f44048b10c120c42047b0e011c943029250411a93f04624dc11693104524b411292c83698d805a03600c8040111250043bd3c10cf4e042bd20108f44041b13810494f040a534100943027a5040fe93503f24b40fa92c03e0d3808632a03d810803604001600d003001003d3d100f2c4303c30f40eec3903b30e00ea64303a19040e663703918cc0e262903818840de6200370d0c0da3410360cde08a31f81a8c500d603601580a20380120353d140d2f44034310c0cec4203330fc0cac3d03230e40c6c38031250c0c294103024fc0be93702f24cc0ba92d02e24b008432a02d80d802e01002d49440b325002c3d3c0aef4e02b3d100aac4f02a31380a6c4d02931300a2c4b028310c09ec4202730f409ac3902630e009694f025253809294d024250c08e94202324b008a6420220d380863420210d0005404200b0040082c3902030e007e93701f24d807a92c01e18dc07663501d18cc07262b01c189406e62101b188006a32a01480a8068f44019990c06464101898a4060621017988205c3438168d060363358160ca60563288150c7e052314017010c05a04100d80d405802901580a005401f0148020050f45013bd1004cc43012b108048c38011a50c044941010a4fc04093700fa4c403c92d00ea4b003863600d8cd803404200c810003003600b80d002c02a00abd14028f44009b10c024c42008b0e0020943007a50401c93f006a4dc018931005a4b401492c804990e01064180398de00c63680298d600862b80198800123430040d0400e3370030cd800a3350020cac00631400100da00201e000804800003f 19 6 13 12 1 7
def s14Data : (Nat → Nat × Nat) := fun i => decodeNode 12 25 0xcd2a80c41532930a9700853200d2974069486028a3e01451e00a28d0039458620a2200451100d27a00693c43309d218e4e518a26e8c5135462099e3104ce98a2638c4130a6209823144bf0c725e80392f403492f31449118a2424c692069408fe31b47d19023e58711ec9408f501a47624b237c6291be6348d761c4688cd63398791989328c861c461a4b23098711803148c061c45fa4b62f925917c3148be015c5f24b22f4c811783408bc4a045c30f22d8c691486298a349945024d224d26911a93488c19a4428cd21ed2690ea92c86c01543624b21ac0550d632885849a42a0cd214587108c92c84561c4221882111259082c3884049a41d18a20d865106c02883631441500a20a987102262081100e404007a01d87100c31c80400e40230e2008c4100463c80161c3fe98f1fe0050fcc01c7d631e3e90cd1f1d870f8a92c7c53193e29881f1466cf8a3147c561e3dc24b1ec8080f60c3c7af01a3d12501e64650f26c4078901a3be80a1dc8050ee002876f3103b124b1d80650ebc32875c1943ad24f1d38c50e9493074818e3a18d01cf8080e7c93472b00e388a4d1c1c068e000346ff01a37f30f1bec638df06346ef32037398d1b95260dc89346e149836f0ca1b6c050db69346da61c366a4d9b34c6ad9a6206cd49836624d1b25878d903286c501436298a5b10652d886306c131836018c1af8c68d700286b24963569881ab1258d563296ab18a35580a9aac050d5601c6a249634a9881a54628d2a03468a49ab4224b1a10c50cfe62967e61c33e98f19e4650cdc92c66719433218a1984c40caa34065100e32530e1921278c8e63c64661c31eb0e18f0c78c7631c63a31031b80a58d4664c6893262f496317b0e1898668c4832862461e311b0f1889264c4292c621310310a4b17ccc40be692c5ec4962f518817a8050bd06265e73102f38c5179d258bcc92c5e54a02eeb0e176d258bb60345d949e2ea24c175126ab9892c5cc61c2e2a4b1711870b866355c33102e18cd970d870b8092c5bf61c2de24b16ed26cb740285b83142d8a4b16c0c54b603285ae0142d700d16a9278b4ac3859f4962cf988167c06cb3e34059e01a2cd8d01648650b1c93c58861c2c2a4b1614c64b0a62058501b2c28d01611280afa32857d0142beb0e15d1268adc94056d49a2b6a5015b1268ad862856949e2b324d1594638aca63456461c2b130e158526cac232956118a2b0b0e1571258ab6c3855a194aad0c51568024ab4c3855918a2aca4d1561278aac6285553142a9b0e1538c40a9c62854c19a2a418a1514668a8494053f19429f80a14fc650a7802853c49629d0c714c9260a6293153061e29624f14a9268a4cc3852449b29224b1490654a48c3852349b291a4b148cc6ca4632952318a2918ca1485870a3692c51b496a8d24b1468656a3431451a496a8ca4b1464628a3293451849b28bb0f1451278a2662851149628818a9440c4aa1cc3850c31028624c942d258a1662850a314a84b0e141c668a0a32850561e28230e140d264a0692c5033102818cd940d878a0431c502499280a4b1404c40a0293c4f561c27924b13c8c409e4c3c4e431aa700c713780389bc6204dc49626d24c135d2629ac6294d649626a99013492609a03284cd49a26618a9328650992c384c762026324b13112589863144c34962610c5130927898293c4bc61c25b30e12d526c96a93c4b349825998a12c58789609344b031025724c12b4c5095892c4ab31525598912a8c649526254a9312254b0e1298c4094c31c4a549925124b1288c549446284a201a25030f1278c6093664049761c24b18d5258c6892693049149e245990121128090464048131a23fb0e11ed2648f692c47b62023d24f11ccc488e664046f49823625011a4c488c0c3c45e1a0229b0e11492588a462045219aa290c5114987889834044861c22300d911928087c93543d01a21d30e10cd26c8660364334a021925010c0c5086093542f4a121681090b589885894142b62621531050a406c852c414284a121425050a128085062a428314a1400a50a126a84e62b42701a21300d109406c848f4442361c21180d908c0688440364217a22100cd508006883e03441e62420db0f106cc80830c3841701b20b98d1058c6a82662041319aa098cd104c628826c4141261c20900d904926881802840c49aa0580a902de88814f4440561c2023d1100cc848066404037a2200b0e500187080033740061c1ff98d8ffcc687fe9323fe4961ff3d10ff4c847fac383fc31b9fe18d4ff0c407f83373fc19b1fe0cd4ff06687f83143fc00f9fe3108fe80687f0c413f701b1fbbd20fd80687ecc483f56241f8a4f0fb12687d60283eb61c1f48ca4fa52647d09483e649a1f030e0f7d26c7be0283de4a01ee80a0f7526a7b83293dc0151ee00a0f7187c7b63293db0141eda4f8f6866a7ac93e3d56261e998d0f4c6687a60343d37a21e53100f11880786c4c3c26201e12530f09898782c403c149a1df3120eed8807746283ba0141dd2500ee5e8876ef443b66211db18d4ed8c4076c01e3b67a21dab108ed5e88760c383af7a21d71904eb8c6a75c6203ae18f1d70078eb9e8875a6203ad00f1d6bd10eb1880756c483a949a1d424d0e99e8874292c3a16261cf18d0e7866873c03439e31a1cd0cd0e68068734c383986201cb8ca0e5c6547243363903141c780a0e3d87871cc3d38d19a1c63d20e2589070ec403837a21c0b108e0587070263638101b1c0bd10e01884700c383804a11c018d4e00c4070001e3807a21bfb108dfd8706fe63437d01a1bebd10ddd8706eec3937661c1bb18dcdd8c6a6ec62037600f1bb30e4dd58706ea62037500f1bab0e4dd18706e8c403736211b93d20dbd8906dc93436c61c1b5a4d8dad2626d232a3697a21b3a4b0d9d87c6ccc3836661c1b218d0d780686bcc483577a21aa30e0d5127c6a892c3541a11aa24d0d4c05069c6403467a419f9930cfcc6867892c33b32619b98d0cdc05066602a33219419800a0cc1e8865cc4832d4a41963d10c8de88644f443217a218f3d10c70c5263862831c7a218d24b0c69e8863092c31831a98c1880c61e8862e92c31761c98b30e0c5925862c63731631998b1884c58c4062c33731632618abd10c50c84628640314326189a520c48c5062292c30e61c18618c4c30c4061833530b31f1850070c2587c60ac3830549a1821900c012685fc9352fd7a217d9900be4c685f201c2f97a417c3d10bdd87c5eec382f749617b9908bdde905ec6282f661f17ab0e0bd52585ea64c2f07a2175bd10ba52585d2f442e84a0173bd10b9987c5ccc382e64a117324b0b99e885c6c3d2e361c171a4b0b8c6845c63412e37a217130e0b892585c46422e23101710d08b886825c43402e21a01708ca0b846385c2c3e2e061c17024b0b80c7c5c06362e03101702500b7de885bcc382de19496f0c74b786285bc0342dc01a16d80d8b680685b40342d97a416b8ca0b5d2825a66282d1014168a4b0b3d870598c3c2c961e96424d4b2187058e3342c54a61620ca0b11878584f442c031a15e80d0af5890578c402bc01a15db104ae926c5740362ba31a15c80d0ae5e88570c382b831b15c00d8ae1e8856cc3e2b67a615ab0e0acc06c566c382b231a9591880ac803c564c382b13101588078ac5870560c482af6241553d10a91e88546c422a37a21513108a89890540c3c2a049a14f3d20a7588053a93c29c49914da4b0a6d87853493429961c14c24d8a6126052e93e29649894b24c0a5805052af4429349614998a0a48050524c3e28f61c147a4d8a3d26851e62928d7a214598a4a24c505123282893149443d10a1d27850cf4428561f142b0e0a1527c50a92c28532014218d0a1063850801c2847a4141bd20a09e88502c3d28161e140b0e0a05258502642281320940bd20a0127850064028031414030f89fd8704fe92c27f31f13f98c89fcc604fe62027f1a013e81009f5e904f693c27801413b25309cde884e49412724a0137b0f09b58904ccf4425f62092fa5309786984bcc4c25c4a612d80a096d2804b23402597a212ab0f89558704aaf4c25419a128312093526049a02824a4a61248d0092068048ec3c246014122313090d260474f4823801411a99308b1e88456c3822b49611599048acc404563342281941143d1088987044493d222498110990088003844064c21e32010f007087929843a93421d62010e0c7087126843694021a49a10c8ca086129842464c20f61e10630f482d87841693520b31a90598c882de88412c3820931f10498d082066841003420849a90398d481de8840ac42205620102bd1080d87c406c382033201010c7080803840464c20100e100bd20801280400c3e1ff61c0ffa4d87fd2623fe92c1ff6240ff3d107f58703fa93e1fd49b0fea4c47f52583fa6311fd3100febd107f187c3f8c381fc4960fe3d207ede883f4c421fa4a08fd24b07e8c843f431c1fa61c0fca4d87e52623f292c1f931a8fcbd107e18703f093e1f849e0fc24b07e0c823f06201f81a10fc0d047e06283f00281f749e0f600a07ad26a3d462a1ea0150f530e07a58703d09321e81948f30c507980243ccc381de4960ef24b076c6563b63291db18a0ed804876d2583b493c1d83130ea1880750c503a492c1d13150e898c873cc4a39ec381cd3100e6a4c8731258398c381c961c0e3a4b071d87038a92c1c53100e28cd871466a38a3341c519a0e20c7071126438692c1c33100e1b0e07092583846361c201a8e100747080223840081c24a00e024d070128237e9351bf0148ddbd106e9e8837092c1b87a20dbb0e46d987036c92c1b601b8db19306d5290368c381b101a8d818f86bd26835c6401ac49a0d524d46a4c8034e6341a718e0d3bd1069987c34cc381a63210d33d20694c5034ac3e1a461c0d218a4685e88340f4419e61f0cf30e067808433cc3c19c3200ce30f866d87033693e19b4980cda4b066de8833492c19a19a8cd0c50669e8833031d1977a20cb250865987032a3271957a20ca24d4651258328c3919361c0c9a4dc64d26632692d1934960c980dc64de88324c3d19261c0c925086492583243421921a08c93d106446843223401910080c8b0e064126232092c19019b0c80cd064065432093218f4960c798cc63cc5631e62518f3108c7988063de8831c93518e4960c70cd463862831cc3918d61c0c6a4dc63525831a33718d1998c68cac63462a31a31418d7a20c6250863068231832918c18a0c60108631e9031294c1897a20c430f462187031062818649a0c29930611e88306c381833208c1988060cc50304f4418161c0c09904604c6c3026201811a10c08d0460466c30231418101b0c098a06006503000281807a20bfb0e05fcc822fe62017f1a10bf8d045fc6282fec3817c61c0bda4c05ed2582f633617b19a8bd8cd05ec6682f431c17a4990bca4b05e52582f062b1783100bc00ac5e00522f001f1780048bc00205e06682ee0341770140babd105c80682dcc4816b19a0b4b1045a126c2d03361687a20b380d059de882ccc3e1667a20b2b0e059527c2ca9321654960b298d458cc402c631e16331a8b11880588c6a2c262016101a0afbd105698702b404215a3260acb0e0558c6e2ac6351563100ab0c785598702aa63715531a8aa98805558702a863715431a8aa18805500802a6c481524990a724b053806c29c93414c01a0a630e052d26c29603614b01a0a5a4f8525262292f441474960a3810851d87c28cc381467a20a1bd105058702820421417a209fb0e04fd25827e64213f32089f99004fc06c27e64013e31409f30f84f587027a92c13d7a209e30f44f187027894213c1a089e0ca44f063a27831413c7a209cbd104dd87c26ec3813702109bbd104d587826ac3813549609a99084d4c8226a64013501b09a99004d0c50268c3e13361c099a4b04cd26c262931131314898bd104b987025c92c12e61c096b0e04b187025692d12b496095bd104a928025293412962609431004a0c6825031c12800e09424d049de8824cc3812649f09324d849925824c6321267a2092b108494c6824a31c1254a00921900491e8824664212332009198d048c63824601c1237a409124d0488c68244c3e12161c090a4f848525824263612131509098a4484c502426201217a209024d448125824033512018e8900c50480054240f4411f49608f8cd447c63a23e31411f49b08f24c4478c5223c93711d49888e98ac474c5223a62711d7a208e30e0471872236c3811b49688da4b046cc66236c3911a61c08d3d1046587023293e11949b08ca4d4465258232f4411862108c30e046128423063611831a08c0c70461e8822ec3e11761c08ba50845cc8422ec3911661c08b18d845863822c01c11661e88ab0f045587022a93611549608a98d8454c5422a93311449908a24b445125822862b11431508a1880451872226c3811349b889a4b044c66e2263331131958898c7444c62a2263141137a20883d1043d25821cc4010d4a0086bd10431870218f4410a61e08530e042928421492c10a3210851904428c80214640109314084b0f842187021093e10849b08424b0420c6c21093010749988324c441926020c6291063138833d1041587020ac3910461c08224b0410c662086291033140818ca040cc52204f441014a1080b0e440187020093610049a08024cc400c4e200f440ff61c07fa4d83fd26a1fe9310ff49607fb0e43f98701fc9330fe49687f24b03f98701fa6360fd31a07e8c703f40381faf440fc61e87e30f03f18701f89420fc49607e19083f0c821f8f440fb62107d99083ecc801f631c0fb61e07d30e03e926c1f49310fa49607d18d83e8c681f462a0fa49987ca4c83e525a1f292c0f931987c98ac3e4c541f26270f931287c98843e4c401f29300f861e87ba4d43dd2641ee6350f731907bbd103d58701ea93d0f57a207a24c43d12601e8c380f249b0793d103c587c1e2c380f162607799003bc6381def480ee4a60773d103b587a1dac380ed4a1076bd103b18821d86420ec7a4075b1303ad2801d69300eb62087530f83a98701d49420ea4a087525003a926c1d492c0ea7a207430e03a127c1d09360e849a87424b03a0c621d062a0e831287418803a1e881cec3e0e761c073a4d839d2621ce92c0e73260733d103958701ca9420e532087298803958701c89360e449607218d8390c6a1c86340e43150721894391e881c6c380e3320871988038c6841c63410e319b0718ca438c6501c63140e301b071bd103898701c46410e231487118803886841c43410e21948710c5038866a1c20340e119486fc9403698801b00340d862086b8cd435c06c1ae0340d792806a0cd4351e881a6f440d2928068b1283458901a2c420cf620867b10033d26c19e3350cf01b06780d033d88619cc410ce49b86724d833866e19c3350ce01b06700d0339e8819af450cc7a20660cd4331e8a196f440cb61f065c940329e88194c4a0ca61f06530e032928219092c0c801506418d431cc4218e6200c718f863807831c66a1872500c261c060c9402fd87017f2500be7a285ebd102f587017a3430bd4ac05e3d102e52861729410b949605c80a82e58701706370b831a85c18842e0c4017031f0b800f05c30e02dc68216cc540b562485a31202d187a1683350b492805930e02c929c164f440b161c05824f82c126c1609350b049605830e42bd26e15e9320af4960578cdc2bde8815c9420ae49a0568cd42b58701589360ac19b8560cd42b129415693f0aa49f05524c42a8652154f440a84960540d0c2a187c14ec380a7621052b0f429526a14b2500a27a205130e0289e88142f440a07a204fb0e427d87013f25009e62604eb100275eb0138f4c09c62c04e2500270c5013802809c62004dc940269e88134c4a09a62104d30e026927c1352500997a704ca500264c5013202809962604c25302624a012e94e0974a604ba50025cc5012e32809701404bc95025988012c9400967a504abd1025589412ac380954a104aa4d825526a12a93409549604ab10825187a12893509419b04a310c24d87a12693709349a849a4cc24c66c1272500927a20493d14245e88122c3909161c048a4fc245e8a120f44090928047bd1023d89411ec4208f620847b0e023e4a011cf4e08e7a2047313823928411c94008e31404700a023a4a011af4a08d7a2046b13823529c11af4508c7a20462508230c5011832808c0140463d2422de90116f4408b621045b0e022d28411693608b61f84530f8229872114c3808a49b84524d822925811525008749a8434940215870108f4c083626041c940209e94104f440821a70414940201e90100f4408062704030e020129c10094d0804a60403d201fd2980fe93407f7a503f3d101f98940fcc4207e61e03f30e01f92840fd25007d61c03e99041f4c520fa62007d92803e31381f129c0f864d07c31a83e18a41f0c400f804e07c92803d18a41e64a00f0c4e0787a203b98cc1de4a00ecc4107661c03b3d141d5e880eac4307561f83ab0e41d58700ea34307592803a3d241d1e880e8c4e07461c03a19381d0c9a0e925007332703999301cc6380e601c0737a2039310c1c98700e494307249e83924b41c92580e464307232103919041c8c800e462b0723130390cdc1c9e880e2c3d07161c03899081c4c800e2636071314038b0f81c18700e093f07049b83824c41c125a0e092c070928037b1041bd8700de64106f31483798801bde8a0dcf4406e62183730e01b8c860dc63f06e31b83718a41b8c420dc62006e928036b1381b4c9a0da63506d31483698801b469c0daf4406c62183630e01b12860d894206c4960360d0c1b06820d833706c1958360ca41b063a0d831506c18a036010c1b00820d803706c61e035b0fc1a987a0d4c3c06a49a83524cc1aa4a00d2f440697a28343d101a18700d093f06849a833a4d019cc680ce03406749a833494019589c0caf450647a203231081918800c8c3f064499832494018de880c6c4a063624031b10818d8820c6c3d06361c031bd14189e880c4c3f06261f03130e41898700c4f440614a1030a500184c500c2328061014030c940181e920c0f480607a203031381818700c094e0604a6830494017de9c0be94e05f4a602f98a017c0500bef4805e7a202f310817987a0bcc3805e4a102f250017926c0bcc3f05d61f02eb0e41758700ba93f05d49b82ea4d81752660ba93105d49682ea4b0175e8a0b8f4405c62182e30e01712860b893e05c49e02e24b0170c860b864105c31f82e18dc170c560b862905c31082e18801718780b6f4905a62082d30f81692820b493e05a92802c3d101618920b034e05892802bb0f415d8780aef4405562102ac940151e940a8f440547ac0292530148c500a402805292a028b1601464a00a0f490507a202831381424a009ef4d04f4a702780a013e4a809cf5804e62602730f0139e9a09af4a04d7a2026b13813589a09ac4c04d621026b0e01364a0096f4404b625025b10812d882096c3804b49e825a4d812d26209692c04b9280253d28129e88094c4204a61e82530e01292b00932500487a2024313812129a09092c0487a2023b10811d87008e9420474a0823a50011d26c08e9310479280233d1011929a08c9420464960231938118c9a08c64204631a82318d0118c4008c3420460210234940115e8808ac4e045621022b10411588008ac3804549e822a4d811526208a92c0453250229908114c6c08a62004519b022c940111e9c088f44044627022253411125808864e04432682218d4110c400880420447a2821bd1010d886086c4204361f821b0f410d872086c380434a1821a50410d27e086933043496821a4b010cc8608664204332082198dc10cc6408662004301b021a4c4104c5208262704161c01fa4b00fd87007cf4403d61c01ea4f80f526c07a93503d49601eb0e40f187007893203c49601e18d00ec63807601c03b7a201d30f00e987007494203a32101d19040e8c80074c3803931b01c8c700e4038072c3c03861c01c24d80e125807063603831a01c18a80e126606e93203749681ba4b00dcc5606e62a03731001bb0e00d926e06c92c03619b81b0cd40d865606c31d03618a81b0c500d805406d2500347a2819bd100cc086066f4403262181930f00c987006464303232101919040c8c800640370327a201899080c4c8006262803161f01830e00c24a005e64102f31481798800bde8a05cf4402e32181718fc0b8c5205c62102e3100173d100b588605ac3c02d61c016990c0b4c8205a63702d31081698800b408405ac3802c49b81624c40b125a05892c02c19b8160cd40b065605832702c18a8160c500b006e05803502c01581649400ad29a05693502b49a015a4b00acc9c05664d02b31a81598d00acc4005633402b02701580d00ad87005433702a19a8150c740a862a05431402a00e01530f40a126a0509330287a201330e009808404cf440259280123d10091894048c4202462081230e009009c048f450237a2011b0f808d8700460420234a001118a0088650044028022928010bd20085e88042c4e0214a7010a5340852980420420217a20102508080c500403280200140103d2007de8803ec4201f61c00fa50807d28003e93601f61f80f30f807987203cc3801e49b80f24d807925803cf4401d62180eb0e0074c8603a64101d31b80e98a4074c4203a62001d19b00ebd10071886038c3801c32180e1904070c6e03862901c31080e1880071e8a036f4401b61c00da50c06d28403693601b49a80da4d006d25803664301b31f80d98dc06cc6a03663101b31580d989406cc4203662001b19500d80a806d872034c3801a49b80d24d806925803463701a31980d18ac068c4a03462101a31000d0ca8069e88032c4301962100cb0e006528403264301932080c98dc064c5203262101931000cb0e406187003093701849b00c24cc06126203092d01849600c18dc060c6a03063301831580c189c060c420306200187a280bbd1005d88602ec4201761c00ba50c05d28402e9410174a000ba4fc05d26e02e93601749880ba4b405d25802e64301732100b990405cc6e02e63601731000b8cd805c06c02ec3d01549a80aa4cc05466a02af4401361c009a50c04c686026f44012928808c940045e88022c4f011625008b108045882022c380111a7808bd14041e88020c4301061f00830e004068602094000f1948078ca003c05001f25000e7a78073d20039e8801cc4e00e4a7807253803929a01c94c00e1a18073d1003528401a32900d19400680a0035e90018f4500c7a2006310c031884018c3800c4a1006250003126c018c3f00b61f005b0e402d87001693700b49b005a4b002e4a201525000a7a2005313c02989c014c4200a620805310002987001494f00a4a5805250c02928201493d00a49b80524c402925a01492c00a7a2804bd10025886012c4200961c004a50c02527e012937009498804a4b40252580132500087a78043d38021e90010f44008627004253c02129a01094300849a80424b402125801034e0080210043d1001d88600ec3d00761c803b0e001cc8600e64100731b80398cc01cc5200e6210073100038d0c01c68200e33700701b003bd14019e8800cc4300662100330fc01987a00cc3900661c003250c01928200c93f00649b80324cc01925a00c92c00601b00349440164a000af4f0057a7002bd1001589e00ac4e005626802b13001589600ac43005621002b0f401587200ac380054a7802a53801529a00a9430054a1002a4b0014c8400a34e0051a10028d00015872008c3800449b80224d801125800863700431a80218cc010c560086250043108021880010654008f44003321801990400cc52006621003310001810c00c082006029003014001807c00c010006f450027a2001310c009884004c380024a1801250400927e00493700249880124b400925800463600219b001010800808000403600201a00100a8009e8a002f44001621800b1080058700029430014a0800a4fc00526e002931001496800a4b000468600234100119b8008cd800466a00232b00118a00080d800402400203f000 i
def s14Tags := dagTraceTags s14Mask 40 (dagTagBases s14StockWords 0x4905241490248892224880060018007041c107040e203880e201f007c01f 0xc1860c306060c30618303a79d38e9d1420a1450a0c1060c3060208100081 40) 10 s14Data
def s14States := dagTrace s14Mask s14StockWords 10 s14Data
def s14Move0Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307a928339ac3aca418440 5 i.val)
def s14Move0Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307a928339ac3aca418440 5 i.val)
def s14MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := [([([(0x1f80b9, 0), (0x2, 1), (0x40, 5), (0x700, 4)], [(0x4, 1), (0x800, 5), (0x7000, 4)])], s14Move0Map, s14Move0Inverse)]
def s14Moves := dagMoves s14MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Autos : DagMovesOK s14Mask s14Goal 21 s14Moves := dagMovesOfCheck (by decide +kernel)
def s14Check := dagCheckNode s14Mask s14Goal s14Chart (dagKnownCloses s14Goal s14Cuts) 2763 s14States s14Moves s14Links s14Sample s14Tags
def s14RootAt (token : Nat) : Bool :=
  let s := rootState s14StockWords 10 token
  !dagAllowedRoot s14Witnesses s.2.1 || dagLocal s14Mask s14Goal s14Chart (dagKnownCloses s14Goal s14Cuts) s ||
  dagRef 2763 s14States s14Moves s14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14RootBlock0 : treeBlock 0 16 s14RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14RootBlock16 : treeBlock 16 16 s14RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14RootBlock32 : treeBlock 32 16 s14RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14RootBlock48 : treeBlock 48 16 s14RootAt = true := by decide +kernel
theorem s14Roots : dagCheckRoots s14Mask s14Goal s14Chart (dagKnownCloses s14Goal s14Cuts) s14Witnesses (dagRef 2763 s14States s14Moves s14Links 0) s14StockWords 10 = true := (@treeBlock_merge 0 32 32 s14RootAt (@treeBlock_merge 0 16 16 s14RootAt s14RootBlock0 s14RootBlock16) (@treeBlock_merge 32 16 16 s14RootAt s14RootBlock32 s14RootBlock48))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block0 : treeBlock 0 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block16 : treeBlock 16 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block32 : treeBlock 32 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block48 : treeBlock 48 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block64 : treeBlock 64 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block80 : treeBlock 80 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block96 : treeBlock 96 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block112 : treeBlock 112 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block128 : treeBlock 128 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block144 : treeBlock 144 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block160 : treeBlock 160 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block176 : treeBlock 176 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block192 : treeBlock 192 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block208 : treeBlock 208 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block224 : treeBlock 224 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block240 : treeBlock 240 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block256 : treeBlock 256 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block272 : treeBlock 272 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block288 : treeBlock 288 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block304 : treeBlock 304 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block320 : treeBlock 320 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block336 : treeBlock 336 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block352 : treeBlock 352 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block368 : treeBlock 368 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block384 : treeBlock 384 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block400 : treeBlock 400 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block416 : treeBlock 416 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block432 : treeBlock 432 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block448 : treeBlock 448 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block464 : treeBlock 464 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block480 : treeBlock 480 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block496 : treeBlock 496 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block512 : treeBlock 512 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block528 : treeBlock 528 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block544 : treeBlock 544 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block560 : treeBlock 560 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block576 : treeBlock 576 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block592 : treeBlock 592 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block608 : treeBlock 608 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block624 : treeBlock 624 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block640 : treeBlock 640 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block656 : treeBlock 656 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block672 : treeBlock 672 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block688 : treeBlock 688 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block704 : treeBlock 704 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block720 : treeBlock 720 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block736 : treeBlock 736 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block752 : treeBlock 752 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block768 : treeBlock 768 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block784 : treeBlock 784 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block800 : treeBlock 800 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block816 : treeBlock 816 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block832 : treeBlock 832 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block848 : treeBlock 848 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block864 : treeBlock 864 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block880 : treeBlock 880 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block896 : treeBlock 896 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block912 : treeBlock 912 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block928 : treeBlock 928 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block944 : treeBlock 944 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block960 : treeBlock 960 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block976 : treeBlock 976 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block992 : treeBlock 992 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1008 : treeBlock 1008 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1024 : treeBlock 1024 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1040 : treeBlock 1040 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1056 : treeBlock 1056 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1072 : treeBlock 1072 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1088 : treeBlock 1088 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1104 : treeBlock 1104 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1120 : treeBlock 1120 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1136 : treeBlock 1136 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1152 : treeBlock 1152 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1168 : treeBlock 1168 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1184 : treeBlock 1184 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1200 : treeBlock 1200 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1216 : treeBlock 1216 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1232 : treeBlock 1232 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1248 : treeBlock 1248 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1264 : treeBlock 1264 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1280 : treeBlock 1280 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1296 : treeBlock 1296 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1312 : treeBlock 1312 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1328 : treeBlock 1328 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1344 : treeBlock 1344 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1360 : treeBlock 1360 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1376 : treeBlock 1376 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1392 : treeBlock 1392 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1408 : treeBlock 1408 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1424 : treeBlock 1424 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1440 : treeBlock 1440 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1456 : treeBlock 1456 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1472 : treeBlock 1472 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1488 : treeBlock 1488 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1504 : treeBlock 1504 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1520 : treeBlock 1520 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1536 : treeBlock 1536 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1552 : treeBlock 1552 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1568 : treeBlock 1568 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1584 : treeBlock 1584 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1600 : treeBlock 1600 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1616 : treeBlock 1616 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1632 : treeBlock 1632 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1648 : treeBlock 1648 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1664 : treeBlock 1664 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1680 : treeBlock 1680 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1696 : treeBlock 1696 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1712 : treeBlock 1712 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1728 : treeBlock 1728 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1744 : treeBlock 1744 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1760 : treeBlock 1760 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1776 : treeBlock 1776 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1792 : treeBlock 1792 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1808 : treeBlock 1808 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1824 : treeBlock 1824 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1840 : treeBlock 1840 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1856 : treeBlock 1856 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1872 : treeBlock 1872 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1888 : treeBlock 1888 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1904 : treeBlock 1904 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1920 : treeBlock 1920 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1936 : treeBlock 1936 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1952 : treeBlock 1952 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1968 : treeBlock 1968 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block1984 : treeBlock 1984 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2000 : treeBlock 2000 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2016 : treeBlock 2016 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2032 : treeBlock 2032 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2048 : treeBlock 2048 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2064 : treeBlock 2064 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2080 : treeBlock 2080 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2096 : treeBlock 2096 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2112 : treeBlock 2112 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2128 : treeBlock 2128 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2144 : treeBlock 2144 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2160 : treeBlock 2160 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2176 : treeBlock 2176 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2192 : treeBlock 2192 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2208 : treeBlock 2208 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2224 : treeBlock 2224 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2240 : treeBlock 2240 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2256 : treeBlock 2256 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2272 : treeBlock 2272 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2288 : treeBlock 2288 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2304 : treeBlock 2304 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2320 : treeBlock 2320 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2336 : treeBlock 2336 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2352 : treeBlock 2352 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2368 : treeBlock 2368 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2384 : treeBlock 2384 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2400 : treeBlock 2400 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2416 : treeBlock 2416 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2432 : treeBlock 2432 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2448 : treeBlock 2448 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2464 : treeBlock 2464 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2480 : treeBlock 2480 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2496 : treeBlock 2496 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2512 : treeBlock 2512 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2528 : treeBlock 2528 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2544 : treeBlock 2544 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2560 : treeBlock 2560 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2576 : treeBlock 2576 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2592 : treeBlock 2592 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2608 : treeBlock 2608 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2624 : treeBlock 2624 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2640 : treeBlock 2640 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2656 : treeBlock 2656 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2672 : treeBlock 2672 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2688 : treeBlock 2688 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2704 : treeBlock 2704 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2720 : treeBlock 2720 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2736 : treeBlock 2736 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block2752 : treeBlock 2752 11 s14Check = true := by decide +kernel
theorem s14Blocks : treeBlock 0 2763 s14Check = true := (@treeBlock_merge 0 1376 1387 s14Check (@treeBlock_merge 0 688 688 s14Check (@treeBlock_merge 0 336 352 s14Check (@treeBlock_merge 0 160 176 s14Check (@treeBlock_merge 0 80 80 s14Check (@treeBlock_merge 0 32 48 s14Check (@treeBlock_merge 0 16 16 s14Check s14Block0 s14Block16) (@treeBlock_merge 32 16 32 s14Check s14Block32 (@treeBlock_merge 48 16 16 s14Check s14Block48 s14Block64))) (@treeBlock_merge 80 32 48 s14Check (@treeBlock_merge 80 16 16 s14Check s14Block80 s14Block96) (@treeBlock_merge 112 16 32 s14Check s14Block112 (@treeBlock_merge 128 16 16 s14Check s14Block128 s14Block144)))) (@treeBlock_merge 160 80 96 s14Check (@treeBlock_merge 160 32 48 s14Check (@treeBlock_merge 160 16 16 s14Check s14Block160 s14Block176) (@treeBlock_merge 192 16 32 s14Check s14Block192 (@treeBlock_merge 208 16 16 s14Check s14Block208 s14Block224))) (@treeBlock_merge 240 48 48 s14Check (@treeBlock_merge 240 16 32 s14Check s14Block240 (@treeBlock_merge 256 16 16 s14Check s14Block256 s14Block272)) (@treeBlock_merge 288 16 32 s14Check s14Block288 (@treeBlock_merge 304 16 16 s14Check s14Block304 s14Block320))))) (@treeBlock_merge 336 176 176 s14Check (@treeBlock_merge 336 80 96 s14Check (@treeBlock_merge 336 32 48 s14Check (@treeBlock_merge 336 16 16 s14Check s14Block336 s14Block352) (@treeBlock_merge 368 16 32 s14Check s14Block368 (@treeBlock_merge 384 16 16 s14Check s14Block384 s14Block400))) (@treeBlock_merge 416 48 48 s14Check (@treeBlock_merge 416 16 32 s14Check s14Block416 (@treeBlock_merge 432 16 16 s14Check s14Block432 s14Block448)) (@treeBlock_merge 464 16 32 s14Check s14Block464 (@treeBlock_merge 480 16 16 s14Check s14Block480 s14Block496)))) (@treeBlock_merge 512 80 96 s14Check (@treeBlock_merge 512 32 48 s14Check (@treeBlock_merge 512 16 16 s14Check s14Block512 s14Block528) (@treeBlock_merge 544 16 32 s14Check s14Block544 (@treeBlock_merge 560 16 16 s14Check s14Block560 s14Block576))) (@treeBlock_merge 592 48 48 s14Check (@treeBlock_merge 592 16 32 s14Check s14Block592 (@treeBlock_merge 608 16 16 s14Check s14Block608 s14Block624)) (@treeBlock_merge 640 16 32 s14Check s14Block640 (@treeBlock_merge 656 16 16 s14Check s14Block656 s14Block672)))))) (@treeBlock_merge 688 336 352 s14Check (@treeBlock_merge 688 160 176 s14Check (@treeBlock_merge 688 80 80 s14Check (@treeBlock_merge 688 32 48 s14Check (@treeBlock_merge 688 16 16 s14Check s14Block688 s14Block704) (@treeBlock_merge 720 16 32 s14Check s14Block720 (@treeBlock_merge 736 16 16 s14Check s14Block736 s14Block752))) (@treeBlock_merge 768 32 48 s14Check (@treeBlock_merge 768 16 16 s14Check s14Block768 s14Block784) (@treeBlock_merge 800 16 32 s14Check s14Block800 (@treeBlock_merge 816 16 16 s14Check s14Block816 s14Block832)))) (@treeBlock_merge 848 80 96 s14Check (@treeBlock_merge 848 32 48 s14Check (@treeBlock_merge 848 16 16 s14Check s14Block848 s14Block864) (@treeBlock_merge 880 16 32 s14Check s14Block880 (@treeBlock_merge 896 16 16 s14Check s14Block896 s14Block912))) (@treeBlock_merge 928 48 48 s14Check (@treeBlock_merge 928 16 32 s14Check s14Block928 (@treeBlock_merge 944 16 16 s14Check s14Block944 s14Block960)) (@treeBlock_merge 976 16 32 s14Check s14Block976 (@treeBlock_merge 992 16 16 s14Check s14Block992 s14Block1008))))) (@treeBlock_merge 1024 176 176 s14Check (@treeBlock_merge 1024 80 96 s14Check (@treeBlock_merge 1024 32 48 s14Check (@treeBlock_merge 1024 16 16 s14Check s14Block1024 s14Block1040) (@treeBlock_merge 1056 16 32 s14Check s14Block1056 (@treeBlock_merge 1072 16 16 s14Check s14Block1072 s14Block1088))) (@treeBlock_merge 1104 48 48 s14Check (@treeBlock_merge 1104 16 32 s14Check s14Block1104 (@treeBlock_merge 1120 16 16 s14Check s14Block1120 s14Block1136)) (@treeBlock_merge 1152 16 32 s14Check s14Block1152 (@treeBlock_merge 1168 16 16 s14Check s14Block1168 s14Block1184)))) (@treeBlock_merge 1200 80 96 s14Check (@treeBlock_merge 1200 32 48 s14Check (@treeBlock_merge 1200 16 16 s14Check s14Block1200 s14Block1216) (@treeBlock_merge 1232 16 32 s14Check s14Block1232 (@treeBlock_merge 1248 16 16 s14Check s14Block1248 s14Block1264))) (@treeBlock_merge 1280 48 48 s14Check (@treeBlock_merge 1280 16 32 s14Check s14Block1280 (@treeBlock_merge 1296 16 16 s14Check s14Block1296 s14Block1312)) (@treeBlock_merge 1328 16 32 s14Check s14Block1328 (@treeBlock_merge 1344 16 16 s14Check s14Block1344 s14Block1360))))))) (@treeBlock_merge 1376 688 699 s14Check (@treeBlock_merge 1376 336 352 s14Check (@treeBlock_merge 1376 160 176 s14Check (@treeBlock_merge 1376 80 80 s14Check (@treeBlock_merge 1376 32 48 s14Check (@treeBlock_merge 1376 16 16 s14Check s14Block1376 s14Block1392) (@treeBlock_merge 1408 16 32 s14Check s14Block1408 (@treeBlock_merge 1424 16 16 s14Check s14Block1424 s14Block1440))) (@treeBlock_merge 1456 32 48 s14Check (@treeBlock_merge 1456 16 16 s14Check s14Block1456 s14Block1472) (@treeBlock_merge 1488 16 32 s14Check s14Block1488 (@treeBlock_merge 1504 16 16 s14Check s14Block1504 s14Block1520)))) (@treeBlock_merge 1536 80 96 s14Check (@treeBlock_merge 1536 32 48 s14Check (@treeBlock_merge 1536 16 16 s14Check s14Block1536 s14Block1552) (@treeBlock_merge 1568 16 32 s14Check s14Block1568 (@treeBlock_merge 1584 16 16 s14Check s14Block1584 s14Block1600))) (@treeBlock_merge 1616 48 48 s14Check (@treeBlock_merge 1616 16 32 s14Check s14Block1616 (@treeBlock_merge 1632 16 16 s14Check s14Block1632 s14Block1648)) (@treeBlock_merge 1664 16 32 s14Check s14Block1664 (@treeBlock_merge 1680 16 16 s14Check s14Block1680 s14Block1696))))) (@treeBlock_merge 1712 176 176 s14Check (@treeBlock_merge 1712 80 96 s14Check (@treeBlock_merge 1712 32 48 s14Check (@treeBlock_merge 1712 16 16 s14Check s14Block1712 s14Block1728) (@treeBlock_merge 1744 16 32 s14Check s14Block1744 (@treeBlock_merge 1760 16 16 s14Check s14Block1760 s14Block1776))) (@treeBlock_merge 1792 48 48 s14Check (@treeBlock_merge 1792 16 32 s14Check s14Block1792 (@treeBlock_merge 1808 16 16 s14Check s14Block1808 s14Block1824)) (@treeBlock_merge 1840 16 32 s14Check s14Block1840 (@treeBlock_merge 1856 16 16 s14Check s14Block1856 s14Block1872)))) (@treeBlock_merge 1888 80 96 s14Check (@treeBlock_merge 1888 32 48 s14Check (@treeBlock_merge 1888 16 16 s14Check s14Block1888 s14Block1904) (@treeBlock_merge 1920 16 32 s14Check s14Block1920 (@treeBlock_merge 1936 16 16 s14Check s14Block1936 s14Block1952))) (@treeBlock_merge 1968 48 48 s14Check (@treeBlock_merge 1968 16 32 s14Check s14Block1968 (@treeBlock_merge 1984 16 16 s14Check s14Block1984 s14Block2000)) (@treeBlock_merge 2016 16 32 s14Check s14Block2016 (@treeBlock_merge 2032 16 16 s14Check s14Block2032 s14Block2048)))))) (@treeBlock_merge 2064 352 347 s14Check (@treeBlock_merge 2064 176 176 s14Check (@treeBlock_merge 2064 80 96 s14Check (@treeBlock_merge 2064 32 48 s14Check (@treeBlock_merge 2064 16 16 s14Check s14Block2064 s14Block2080) (@treeBlock_merge 2096 16 32 s14Check s14Block2096 (@treeBlock_merge 2112 16 16 s14Check s14Block2112 s14Block2128))) (@treeBlock_merge 2144 48 48 s14Check (@treeBlock_merge 2144 16 32 s14Check s14Block2144 (@treeBlock_merge 2160 16 16 s14Check s14Block2160 s14Block2176)) (@treeBlock_merge 2192 16 32 s14Check s14Block2192 (@treeBlock_merge 2208 16 16 s14Check s14Block2208 s14Block2224)))) (@treeBlock_merge 2240 80 96 s14Check (@treeBlock_merge 2240 32 48 s14Check (@treeBlock_merge 2240 16 16 s14Check s14Block2240 s14Block2256) (@treeBlock_merge 2272 16 32 s14Check s14Block2272 (@treeBlock_merge 2288 16 16 s14Check s14Block2288 s14Block2304))) (@treeBlock_merge 2320 48 48 s14Check (@treeBlock_merge 2320 16 32 s14Check s14Block2320 (@treeBlock_merge 2336 16 16 s14Check s14Block2336 s14Block2352)) (@treeBlock_merge 2368 16 32 s14Check s14Block2368 (@treeBlock_merge 2384 16 16 s14Check s14Block2384 s14Block2400))))) (@treeBlock_merge 2416 176 171 s14Check (@treeBlock_merge 2416 80 96 s14Check (@treeBlock_merge 2416 32 48 s14Check (@treeBlock_merge 2416 16 16 s14Check s14Block2416 s14Block2432) (@treeBlock_merge 2448 16 32 s14Check s14Block2448 (@treeBlock_merge 2464 16 16 s14Check s14Block2464 s14Block2480))) (@treeBlock_merge 2496 48 48 s14Check (@treeBlock_merge 2496 16 32 s14Check s14Block2496 (@treeBlock_merge 2512 16 16 s14Check s14Block2512 s14Block2528)) (@treeBlock_merge 2544 16 32 s14Check s14Block2544 (@treeBlock_merge 2560 16 16 s14Check s14Block2560 s14Block2576)))) (@treeBlock_merge 2592 80 91 s14Check (@treeBlock_merge 2592 32 48 s14Check (@treeBlock_merge 2592 16 16 s14Check s14Block2592 s14Block2608) (@treeBlock_merge 2624 16 32 s14Check s14Block2624 (@treeBlock_merge 2640 16 16 s14Check s14Block2640 s14Block2656))) (@treeBlock_merge 2672 48 43 s14Check (@treeBlock_merge 2672 16 32 s14Check s14Block2672 (@treeBlock_merge 2688 16 16 s14Check s14Block2688 s14Block2704)) (@treeBlock_merge 2720 16 27 s14Check s14Block2720 (@treeBlock_merge 2736 16 11 s14Check s14Block2736 s14Block2752))))))))
theorem s14Known : Known s14Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s4Stock) s3Stock) s0Stock) s7Stock) s5Stock) s10Stock) s6Stock) s12Stock) s9Stock) s8Stock) s13Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14StockWords s14Goal 11 := by
  apply lowerDag _ _ _ _ s14Autos _ _ _ s14Known _ s14Roots s14Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s14StockWords; decide +kernel
  · decide +kernel
  · simp only [s14Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
end PEqualNP.Outside.L_meta_60785

open PEqualNP.Outside.L_meta_60785 in
theorem PEqualNP.Outside.L_meta_60785 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (279137463 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  rintro ⟨C, fan, size, eval⟩
  let pair (r : Fin 21) : Fin 6 × Fin 6 := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 5)].getD r.val (0, 0)
  let raw : List (BitVec 21) := [0x3f, 0x7c2, 0x7884, 0x39108, 0xd2210, 0x1a4420]
  let goal : BitVec 21 := 0x6ee77
  let stock : List Nat := [0x3f, 0x7c2, 0x7884, 0x39108, 0xd2210, 0x1a4420]
  have checked : Lower (fullMask 21) (stock) goal.toNat (10 + 1) :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s14Stock
  have root := promiseLowerStock (raw := raw.map BitVec.toNat) (by decide +kernel) checked
  refine twolitLower pair raw goal 279137463 ?_ ?_ root C fan size eval
  · decide +kernel
  · decide +kernel
