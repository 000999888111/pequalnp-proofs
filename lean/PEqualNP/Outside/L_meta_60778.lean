import PEqualNP.Defs

-- Replay helpers adapted from lean/PEqualNP/Outside/L_meta_60714.lean at
-- c9f0bb1538a12c3c9530101a8d73a228fe695596, under the Apache License, Version 2.0.
-- Uses a state-indexed lookup, independently checked against each destination.

namespace PEqualNP.Outside.L_meta_60778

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
    (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) (links : (Nat → Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Option (Nat × Nat))) (parent token : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  match links parent token state with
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

def dagCheckChildren (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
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
                            dagLocal mask goal chart (cut token) child || reference token child)))))))
          treeBlock 0 n (fun a =>
            visit a a 2 2 && treeBlock (a+1) (n-(a+1)) (fun b =>
              treeBlock 0 2 (fun op => visit a b op 4)))))))))

def dagStateOK (mask : Nat) (ws : List Nat) : Bool :=
  (ws.dedup.length == ws.length) && ws.all (fun w => w &&& mask == w)

theorem dagStateOKSpec {mask : Nat} {ws : List Nat} (ok : dagStateOK mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, Masked mask w := by
  simp only [dagStateOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1, ok.2⟩

def dagCheckNode (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : Nat → Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) (links : (Nat → Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Option (Nat × Nat)))
    (sample : (Nat × Nat)) (tags : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, history) => dagForceWords ws (fun forced =>
      dagStateOK mask forced && dagCheckChildren mask goal chart (cut (i+1))
        (dagRef count states moves links (i+1)) (fuel, forced, history) sample (tags i))

def dagCheckRoots (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (witnesses : List (Nat × Nat × Nat)) (reference : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool) (stock : List Nat)
    (fuel : Nat) : Bool :=
  treeBlock 0 (2^stock.length) fun token =>
    let state := rootState stock fuel token
    !dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart (cut token) state || reference token state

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
    {cut : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool} {ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool} {state child : (Nat × List Nat × List (Nat × Nat × Nat))} {sample : (Nat × Nat)} {tags : List (Nat × Nat)} {a b op keep : Nat}
    (checked : dagCheckChildren mask goal chart cut ref state sample tags = true)
    (ha : a < state.2.1.length)
    (legal : (a = b ∧ op = 2 ∧ keep < 2) ∨ (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4))
    (eval : childState mask (gateToken a b op keep) state = some child)
    (masked : Masked mask goal) (viable : WordViable mask goal child) (nd : state.2.1.Nodup)
    (openChild : dagLocal mask goal chart (cut (gateToken a b op keep)) child = false) :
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
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.false_or] using atKeep
  · have atB := treeBlock_at binary (i := b) (by omega) (by omega)
    have atOp := treeBlock_at atB (i := op) (Nat.zero_le _) (by simpa using hop)
    have atKeep := treeBlock_at atOp (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := b) (op := op)
      (keep := keep) (by omega) (by omega) hk
    have direct := fields.trans eval
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.false_or] using atKeep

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
    {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Option (Nat × Nat))} {parent token : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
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

theorem dagAllNodes {mask goal : Nat} {width count : Nat}
    {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : Nat → Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (cutSound : ∀ i token s, WordViable mask goal s → cut i token s = false)
    (autos : DagMovesOK mask goal width moves)
    (verified : treeBlock 0 count (dagCheckNode mask goal chart cut count
      states moves links sample tags) = true):
    ∀ cap i saved, i < count → states i = some saved →
      saved.1 = cap → ∀ k t, k ≤ cap → ¬LiveWord mask goal k t saved.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k t kBound live
    rcases s with ⟨remaining, words, history⟩
    let s : (Nat × List Nat × List (Nat × Nat × Nat)) := (remaining, words, history)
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
    have r := dagChildAt ok ha legal eval goalMask cv nd
      (dagLocalOpen (cut := cut (i+1) (gateToken a b op keep)) goalMask chartOK cv (cutSound _ _ _ cv))
    have ⟨less,cm⟩ := childStateData eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_,k',t',fits,clive⟩ := cv
    obtain ⟨j,dest,bound,restore,fuelEq,tail⟩ :=
      dagLinked maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' t' fits tail

theorem lowerDag {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {witnesses : List (Nat × Nat × Nat)}
    {cut : Nat → Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal) (proper : properWord mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (autos : DagMovesOK mask goal width moves)
    (stockMasked : ∀ w ∈ stock, Masked mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (essentialB mask goal stock) = true)
    (cutOpen : ∀ i token s, WordViable mask goal s → cut i token s = false)
    (rootCheck : dagCheckRoots mask goal chart (cut 0) witnesses
      (dagRef count states moves links 0) stock fuel = true)
    (nodeCheck : treeBlock 0 count (dagCheckNode mask goal chart cut
      count states moves links sample tags) = true) :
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
  have openRoot := dagLocalOpen (cut := cut 0 token) goalMask chartOK v (cutOpen _ _ _ v)
  have allowed : dagAllowedRoot witnesses state.2.1 = true := by
    apply List.all_eq_true.mpr
    intro entry mem
    apply List.contains_iff_mem.mpr
    rw [← List.mem_toFinset, eq']
    exact essentialRequired (List.all_eq_true.mp essential entry mem) sub live
  have checked := treeBlock_at rootCheck (Nat.zero_le token) (by simpa using tokenBound)
  change (!dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart (cut 0 token) state ||
    dagRef count states moves links 0 token state) = true at checked
  simp only [allowed,openRoot,Bool.not_true,Bool.false_or] at checked
  have finish := dagAllNodes maskBounds goalMask chartOK cutOpen autos nodeCheck
  have fits : k ≤ fuel := by omega
  have still : LiveWord mask goal k t state.2.1.toFinset := by rwa [eq']
  have stateMask : ∀ w ∈ state.2.1, Masked mask w := by
    intro w hw
    exact stockMasked _ ((rootWordSublist stock token).subset hw)
  obtain ⟨i,s,hi,restore,cap,plan⟩ := dagLinked maskBounds autos stateMask checked still
  exact finish fuel i s hi restore cap k t fits plan

theorem stockMaskedOfCheck {mask : Nat} {stock : List Nat}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, Masked mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)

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


def signedContrast (positive : Bool) (w p n : Nat) : Bool :=
  if positive then w.testBit p && !w.testBit n else w.testBit n && !w.testBit p

theorem contrastBinary {positive op : Bool} {a b p n : Nat}
    (h : signedContrast positive (binWord op a b) p n = true) :
    signedContrast positive a p n = true ∨ signedContrast positive b p n = true := by
  cases positive <;> cases op <;>
    cases ap : a.testBit p <;> cases an : a.testBit n <;>
    cases bp : b.testBit p <;> cases bn : b.testBit n <;>
    simp [signedContrast, binWord, Nat.testBit_and, Nat.testBit_or, ap, an, bp, bn] at h ⊢

theorem contrastUnary {positive : Bool} {mask a p n : Nat}
    (mp : mask.testBit p = true) (mn : mask.testBit n = true)
    (h : signedContrast positive (mask ^^^ a) p n = true) :
    signedContrast (!positive) a p n = true := by
  cases positive <;> cases ap : a.testBit p <;> cases an : a.testBit n <;>
    simp [signedContrast, Nat.testBit_xor, mp, mn, ap, an] at h ⊢

def Oriented (mask goal : Nat) (ws : Finset Nat) (sgn : Nat → Bool) : Prop :=
  ∀ p n, goal.testBit p = true → mask.testBit n = true → goal.testBit n = false →
    ∃ w ∈ ws, signedContrast (sgn w) w p n = true

theorem tightOriented {mask goal k t : Nat} {ws : Finset Nat}
    (mg : Masked mask goal) (h : LiveWord mask goal k t ws) (tight : ws.card + t = k + 1) :
    ∃ sgn : Nat → Bool, Oriented mask goal ws sgn := by
  induction h using LiveWord.ind with
  | stop hp =>
    refine ⟨fun _ => true, fun p n hp hn ng => ⟨goal, by simp, ?_⟩⟩
    simp [signedContrast, hp, ng]
  | @unary k t U a ha fresh tail ih =>
    let w := mask ^^^ a
    have wout : w ∉ U := fun h => fresh (Finset.mem_insert_of_mem h)
    have cnt := (liveWordSize tail).2
    change (insert w U).card + t ≤ k+1 at cnt
    rw [Finset.card_insert_of_notMem wout] at cnt
    have aout : a ∉ U := by
      intro ma
      rw [Finset.insert_eq_of_mem ma] at tight
      omega
    have tailTight : (insert w U).card + t = k + 1 := by
      rw [Finset.card_insert_of_notMem aout] at tight
      rw [Finset.card_insert_of_notMem wout]
      omega
    obtain ⟨sgn, hs⟩ := ih tailTight
    refine ⟨fun x => if x = a then !sgn w else sgn x, ?_⟩
    intro p n hp mn hn
    obtain ⟨z, mz, sep⟩ := hs p n hp mn hn
    rcases Finset.mem_insert.mp mz with rfl | mz
    · refine ⟨a, Finset.mem_insert_self .., ?_⟩
      simpa [w] using contrastUnary (positiveInMask mg hp) mn sep
    · refine ⟨z, Finset.mem_insert_of_mem mz, ?_⟩
      have nez : z ≠ a := fun e => aout (e ▸ mz)
      simpa only [if_neg nez] using sep
  | @binary k t U a b op ha hb ne fresh tail ih =>
    let w := binWord op a b
    have wout : w ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    have cnt := (liveWordSize tail).2
    change (insert w U).card + t ≤ k+1 at cnt
    rw [Finset.card_insert_of_notMem wout] at cnt
    have aout : a ∉ insert b U := by
      intro ma
      rw [Finset.insert_eq_of_mem ma] at tight
      have maxB := Finset.card_insert_le b U
      omega
    have bout : b ∉ U := by
      intro mb
      rw [Finset.insert_eq_of_mem mb] at tight
      have maxA := Finset.card_insert_le a U
      omega
    have tailTight : (insert w U).card + t = k + 1 := by
      rw [Finset.card_insert_of_notMem aout, Finset.card_insert_of_notMem bout] at tight
      rw [Finset.card_insert_of_notMem wout]
      omega
    obtain ⟨sgn, hs⟩ := ih tailTight
    refine ⟨fun x => if x = a ∨ x = b then sgn w else sgn x, ?_⟩
    intro p n hp mn hn
    obtain ⟨z, mz, sep⟩ := hs p n hp mn hn
    rcases Finset.mem_insert.mp mz with rfl | mz
    · rcases contrastBinary sep with sa | sb
      · exact ⟨a, Finset.mem_insert_self .., by simpa using sa⟩
      · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), by simpa using sb⟩
    · refine ⟨z, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem mz), ?_⟩
      have za : z ≠ a := fun e => aout (Finset.mem_insert_of_mem (e ▸ mz))
      have zb : z ≠ b := fun e => bout (e ▸ mz)
      simpa only [if_neg (not_or.mpr ⟨za, zb⟩)] using sep

def forcesDirection (mask goal : Nat) (ws : List Nat) (w code : Nat) (sgn : Bool) : Bool :=
  let p := code &&& 511
  let n := code >>> 9
  goal.testBit p && mask.testBit n && !goal.testBit n && signedContrast sgn w p n &&
    ws.all (fun v => v == w || v.testBit p == v.testBit n)

theorem forcesDirectionSound {mask goal : Nat} {ws : List Nat} {w code : Nat} {sgn : Bool}
    {assign : Nat → Bool} (ho : Oriented mask goal ws.toFinset assign)
    (h : forcesDirection mask goal ws w code sgn = true) : assign w = sgn := by
  let p := code &&& 511
  let n := code >>> 9
  change (goal.testBit p && mask.testBit n && !goal.testBit n && signedContrast sgn w p n &&
    ws.all (fun v => v == w || v.testBit p == v.testBit n)) = true at h
  simp only [Bool.and_eq_true, Bool.not_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hp,mn⟩,hn⟩,hw⟩,ha⟩ := h
  obtain ⟨z,hz,hsep⟩ := ho p n hp mn (by simpa using hn)
  rcases ha z (List.mem_toFinset.mp hz) with heq | heq
  · subst z
    cases ht : assign w <;> cases sgn <;>
      simp [signedContrast, ht, Bool.and_eq_true] at hw hsep ⊢ <;> simp_all
  · cases hsign : assign z <;> simp [signedContrast, hsign, heq] at hsep

theorem negativeForcesNot {mask goal : Nat} {ws : List Nat} {w code k t : Nat}
    (live : LiveWord mask goal k t ws.toFinset)
    (h : forcesDirection mask goal ws w code false = true) : t ≠ 0 := by
  intro ht
  subst t
  let p := code &&& 511
  let n := code >>> 9
  change (goal.testBit p && mask.testBit n && !goal.testBit n && signedContrast false w p n &&
    ws.all (fun v => v == w || v.testBit p == v.testBit n)) = true at h
  simp only [Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨hp,_⟩,hn⟩,hw⟩,ha⟩ := h
  obtain ⟨v,hv,on,off⟩ := liveDirected live hp (by simpa using hn)
  rcases ha v (List.mem_toFinset.mp hv) with same | same
  · subst v
    simp [signedContrast, on, off] at hw
  · simp [on, off] at same

def rejectsUnate (mask goal up down : Nat) (s : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  s.2.1.length == s.1 &&
    (s.2.1.find? (fun w => signedContrast true w (up &&& 511) (up >>> 9))).any
      (fun w => forcesDirection mask goal s.2.1 w up true &&
        forcesDirection mask goal s.2.1 w down false)

theorem rejectsUnateSound {mask goal up down : Nat} {s : Nat × List Nat × List (Nat × Nat × Nat)}
    (mg : Masked mask goal) (v : WordViable mask goal s) :
    rejectsUnate mask goal up down s = false := by
  obtain ⟨fuel,ws,history⟩ := s
  obtain ⟨nd,k,t,cap,live⟩ := v
  change k ≤ fuel at cap
  apply Bool.eq_false_iff.mpr
  intro bad
  simp only [rejectsUnate, Bool.and_eq_true, beq_iff_eq, Prod.fst, Prod.snd] at bad
  obtain ⟨size,hit⟩ := bad
  generalize ws.find? (fun w => signedContrast true w (up &&& 511) (up >>> 9)) = h at hit
  cases h with
  | none => cases hit
  | some w =>
    have ⟨yes,no⟩ := Bool.and_eq_true_iff.mp hit
    have nt := negativeForcesNot live no
    have total := (liveWordSize live).2
    rw [List.toFinset_card_of_nodup nd, size] at total
    have tight : ws.toFinset.card + t = k + 1 := by
      rw [List.toFinset_card_of_nodup nd, size]
      omega
    obtain ⟨sgn,hs⟩ := tightOriented mg live tight
    exact Bool.noConfusion ((forcesDirectionSound hs yes).symm.trans (forcesDirectionSound hs no))

-- Every hint is advisory: the checker verifies the selected closure or exact destination.
def hintBucket (spans packed i : Nat) : Nat × Nat :=
  (unpack spans 17 (i % 8), packed)

def findHint (hint : Nat × Nat) (token : Nat) : Nat :=
  let key := (token / 768) * 96 + token % 768
  dagForceWord hint.1 (fun span =>
    dagForceWord hint.2 (fun packed =>
      let start := span &&& 1023
      (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ _ => 0)
        (fun _ next lo hi =>
          if Nat.blt lo hi then
            let mid := (lo + hi) / 2
            dagForceWord (unpack packed 26 mid) (fun entry =>
              let tag := entry &&& 1023
              if Nat.beq key tag then entry >>> 10
              else if Nat.blt key tag then next lo mid else next (mid + 1) hi)
          else 0) 9) start (start + (span >>> 10))))

def hintLink (hint : Nat × Nat) (token : Nat) : Option (Nat × Nat) :=
  let code := findHint hint token
  if Nat.blt code 32768 then none else some (code - 32768, 0)

def hintCloses (mask goal sample : Nat) (bounds : List (Nat × List Nat × Nat × Nat))
    (hint : Nat × Nat) (token : Nat) (s : Nat × List Nat × List (Nat × Nat × Nat)) : Bool :=
  dagForceWord (findHint hint token) (fun code =>
    if code = 0 then false
    else if Nat.blt code 32 then
      (bounds[code-1]?).any (dagBoundCloses goal s)
    else if Nat.blt code 32768 then
      let bits := code - 32
      rejectsUnate mask goal (unpack sample 18 (bits &&& 127)) (unpack sample 18 (bits >>> 7)) s
    else false)

theorem hintClosesSound {mask goal sample : Nat} {bounds : List (Nat × List Nat × Nat × Nat)}
    (mg : Masked mask goal) (known : Known bounds) (sub : ∀ b ∈ bounds, mask &&& b.1 = b.1) :
    ∀ hint token s, WordViable mask goal s → hintCloses mask goal sample bounds hint token s = false := by
  intro hint token s v
  unfold hintCloses
  rw [dagForceWordEq]
  split
  · rfl
  split
  · cases h : bounds[findHint hint token - 1]? with
    | none => rfl
    | some b =>
      have mem := List.mem_of_getElem? h
      change dagBoundCloses goal s b = false
      rw [dagBoundClosesEq]
      exact boundClosesSound (known b mem) (sub b mem) v
  split
  · exact rejectsUnateSound mg v
  · rfl

def s0Mask : Nat := 0x100463
def s0Goal : Nat := 0x461
def s0StockWords : List Nat := [0x23, 0x442, 0x100420]
def s0Fact : Nat × List Nat × Nat × Nat := (s0Mask, s0StockWords, 4, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 6, 10, 0, 0, 0, 0, 0, 0, 0, 0, 1, 20, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s0Sample : Nat × Nat := (0xa02802060a0140200008282806008142800, 8)
def s0Data : Nat → Nat × Nat := fun i => decodeNode 1 3 0x6 i
def s0States := dagTrace s0Mask s0StockWords 3 s0Data
def s0Tags := dagTraceTags s0Mask 8 (dagTagBases s0StockWords 0xaacc33 0xa55a5a 8) 3 s0Data
def s0Hints (i : Nat) : Nat × Nat := let j := i / 8; (hintBucket 0x10040800 0x3251d0089c08032501e000003 i)
def s0Links (i token : Nat) (_ : Nat × List Nat × List (Nat × Nat × Nat)) : Option (Nat × Nat) := hintLink (s0Hints i) token
def s0Cut (i : Nat) := hintCloses s0Mask s0Goal s0Sample.1 s0Cuts (s0Hints i)
def s0Check := dagCheckNode s0Mask s0Goal s0Chart s0Cut 1 s0States #[] s0Links s0Sample s0Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (s0Cut 0) [] (dagRef 1 s0States #[] s0Links 0) s0StockWords 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block0 : treeBlock 0 1 s0Check = true := by decide +kernel
theorem s0Blocks : treeBlock 0 1 s0Check = true := s0Block0
theorem s0Known : Known s0Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Stock : Lower s0Mask s0StockWords s0Goal 4 := by
  refine lowerDag (width := 21) ?_ ?_ ?_ ?_ (by intro k m h; simp at h) ?_ ?_ ?_ ?_ s0Roots s0Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s0StockWords; decide +kernel
  · decide +kernel
  · intro i token s v
    refine hintClosesSound (by unfold Masked; decide +kernel) s0Known ?_ (s0Hints i) token s v
    simp [s0Cuts]

def s1Mask : Nat := 0x104825
def s1Goal : Nat := 0x4821
def s1StockWords : List Nat := [0x25, 0x4804, 0x104020]
def s1Fact : Nat × List Nat × Nat × Nat := (s1Mask, s1StockWords, 4, s1Goal)
def s1Cuts : List (Nat × List Nat × Nat × Nat) := []
def s1Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 11, 14, 0, 0, 0, 0, 0, 0, 0, 0, 2, 20, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], rfl⟩
def s1Sample : Nat × Nat := (0xa038040b0a014040001038280b010142800, 8)
def s1Data : Nat → Nat × Nat := fun i => decodeNode 1 3 0x6 i
def s1States := dagTrace s1Mask s1StockWords 3 s1Data
def s1Tags := dagTraceTags s1Mask 8 (dagTagBases s1StockWords 0xaacc33 0xa55a5a 8) 3 s1Data
def s1Hints (i : Nat) : Nat × Nat := let j := i / 8; (hintBucket 0x10040800 0x3251d0089c08032501e000003 i)
def s1Links (i token : Nat) (_ : Nat × List Nat × List (Nat × Nat × Nat)) : Option (Nat × Nat) := hintLink (s1Hints i) token
def s1Cut (i : Nat) := hintCloses s1Mask s1Goal s1Sample.1 s1Cuts (s1Hints i)
def s1Check := dagCheckNode s1Mask s1Goal s1Chart s1Cut 1 s1States #[] s1Links s1Sample s1Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Roots : dagCheckRoots s1Mask s1Goal s1Chart (s1Cut 0) [] (dagRef 1 s1States #[] s1Links 0) s1StockWords 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block0 : treeBlock 0 1 s1Check = true := by decide +kernel
theorem s1Blocks : treeBlock 0 1 s1Check = true := s1Block0
theorem s1Known : Known s1Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 4 := by
  refine lowerDag (width := 21) ?_ ?_ ?_ ?_ (by intro k m h; simp at h) ?_ ?_ ?_ ?_ s1Roots s1Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s1StockWords; decide +kernel
  · decide +kernel
  · intro i token s v
    refine hintClosesSound (by unfold Masked; decide +kernel) s1Known ?_ (s1Hints i) token s v
    simp [s1Cuts]

def s2Mask : Nat := 0x128540
def s2Goal : Nat := 0x8440
def s2StockWords : List Nat := [0x540, 0x28100, 0x120400]
def s2Fact : Nat × List Nat × Nat × Nat := (s2Mask, s2StockWords, 5, s2Goal)
def s2Cuts : List (Nat × List Nat × Nat × Nat) := []
def s2Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 10, 15, 6, 6, 6, 6, 6, 6, 6, 6, 6, 8, 17, 20, 8, 8, 8, 8, 8, 8, 8, 8, 8], rfl⟩
def s2Sample : Nat × Nat := (0x220f0403c280a04018280f08828100a0a0182206, 9)
def s2Data : Nat → Nat × Nat := fun i => decodeNode 2 7 0x1d5a9c i
def s2States := dagTrace s2Mask s2StockWords 4 s2Data
def s2Tags := dagTraceTags s2Mask 9 (dagTagBases s2StockWords 0x133206f 0x56f5aa4 9) 4 s2Data
def s2Hints (i : Nat) : Nat × Nat := let j := i / 8; (hintBucket 0x40002038020400 0x3a63800e987e03a61e40e9874800207600040d0327022000007 i)
def s2Links (i token : Nat) (_ : Nat × List Nat × List (Nat × Nat × Nat)) : Option (Nat × Nat) := hintLink (s2Hints i) token
def s2Cut (i : Nat) := hintCloses s2Mask s2Goal s2Sample.1 s2Cuts (s2Hints i)
def s2Check := dagCheckNode s2Mask s2Goal s2Chart s2Cut 3 s2States #[] s2Links s2Sample s2Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Roots : dagCheckRoots s2Mask s2Goal s2Chart (s2Cut 0) [] (dagRef 3 s2States #[] s2Links 0) s2StockWords 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block0 : treeBlock 0 3 s2Check = true := by decide +kernel
theorem s2Blocks : treeBlock 0 3 s2Check = true := s2Block0
theorem s2Known : Known s2Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 5 := by
  refine lowerDag (width := 21) ?_ ?_ ?_ ?_ (by intro k m h; simp at h) ?_ ?_ ?_ ?_ s2Roots s2Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s2StockWords; decide +kernel
  · decide +kernel
  · intro i token s v
    refine hintClosesSound (by unfold Masked; decide +kernel) s2Known ?_ (s2Hints i) token s v
    simp [s2Cuts]

def s3Mask : Nat := 0x1c6800
def s3Goal : Nat := 0x44800
def s3StockWords : List Nat := [0x6800, 0xc2000, 0x184000]
def s3Fact : Nat × List Nat × Nat × Nat := (s3Mask, s3StockWords, 5, s3Goal)
def s3Cuts : List (Nat × List Nat × Nat × Nat) := []
def s3Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 14, 18, 11, 11, 11, 11, 11, 11, 11, 11, 11, 13, 19, 20, 13, 13, 13, 13, 13, 13, 13, 13, 13], rfl⟩
def s3Sample : Nat × Nat := (0x261206848280e0682c2812098381a0e0a02c260b, 9)
def s3Data : Nat → Nat × Nat := fun i => decodeNode 2 7 0x1d5a9c i
def s3States := dagTrace s3Mask s3StockWords 4 s3Data
def s3Tags := dagTraceTags s3Mask 9 (dagTagBases s3StockWords 0x133206f 0x56f5aa4 9) 4 s3Data
def s3Hints (i : Nat) : Nat × Nat := let j := i / 8; (hintBucket 0x40002038020400 0x3a63800e987e03a61e40e9874800207600040d0327022000007 i)
def s3Links (i token : Nat) (_ : Nat × List Nat × List (Nat × Nat × Nat)) : Option (Nat × Nat) := hintLink (s3Hints i) token
def s3Cut (i : Nat) := hintCloses s3Mask s3Goal s3Sample.1 s3Cuts (s3Hints i)
def s3Check := dagCheckNode s3Mask s3Goal s3Chart s3Cut 3 s3States #[] s3Links s3Sample s3Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Roots : dagCheckRoots s3Mask s3Goal s3Chart (s3Cut 0) [] (dagRef 3 s3States #[] s3Links 0) s3StockWords 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block0 : treeBlock 0 3 s3Check = true := by decide +kernel
theorem s3Blocks : treeBlock 0 3 s3Check = true := s3Block0
theorem s3Known : Known s3Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 5 := by
  refine lowerDag (width := 21) ?_ ?_ ?_ ?_ (by intro k m h; simp at h) ?_ ?_ ?_ ?_ s3Roots s3Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s3StockWords; decide +kernel
  · decide +kernel
  · intro i token s v
    refine hintClosesSound (by unfold Masked; decide +kernel) s3Known ?_ (s3Hints i) token s v
    simp [s3Cuts]

def s4Mask : Nat := 0x99cf
def s4Goal : Nat := 0x98c9
def s4StockWords : List Nat := [0xf, 0x1c2, 0x1884, 0x9108]
def s4Fact : Nat × List Nat × Nat × Nat := (s4Mask, s4StockWords, 5, s4Goal)
def s4Cuts : List (Nat × List Nat × Nat × Nat) := []
def s4Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 3, 6, 7, 11, 12, 15, 0, 0, 0, 0, 0, 1, 2, 8, 1, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s4Sample : Nat × Nat := (0x100f0102c100600818040000800100c0103010070101c02070400c04030080c040f0083c100b0082c040604000020c, 21)
def s4Data : Nat → Nat × Nat := fun i => decodeNode 1 5 0x1e i
def s4States := dagTrace s4Mask s4StockWords 4 s4Data
def s4Tags := dagTraceTags s4Mask 21 (dagTagBases s4StockWords 0x831f0a1f064c380818382 0xa290924a512dad76baded 21) 4 s4Data
def s4Hints (i : Nat) : Nat × Nat := let j := i / 8; (hintBucket 0x20400 0x200000f i)
def s4Links (i token : Nat) (_ : Nat × List Nat × List (Nat × Nat × Nat)) : Option (Nat × Nat) := hintLink (s4Hints i) token
def s4Cut (i : Nat) := hintCloses s4Mask s4Goal s4Sample.1 s4Cuts (s4Hints i)
def s4Check := dagCheckNode s4Mask s4Goal s4Chart s4Cut 1 s4States #[] s4Links s4Sample s4Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Roots : dagCheckRoots s4Mask s4Goal s4Chart (s4Cut 0) [] (dagRef 1 s4States #[] s4Links 0) s4StockWords 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block0 : treeBlock 0 1 s4Check = true := by decide +kernel
theorem s4Blocks : treeBlock 0 1 s4Check = true := s4Block0
theorem s4Known : Known s4Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4StockWords s4Goal 5 := by
  refine lowerDag (width := 21) ?_ ?_ ?_ ?_ (by intro k m h; simp at h) ?_ ?_ ?_ ?_ s4Roots s4Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s4StockWords; decide +kernel
  · decide +kernel
  · intro i token s v
    refine hintClosesSound (by unfold Masked; decide +kernel) s4Known ?_ (s4Hints i) token s v
    simp [s4Cuts]

def s5Mask : Nat := 0x42ad7
def s5Goal : Nat := 0x40ad1
def s5StockWords : List Nat := [0x17, 0x2c2, 0x2884, 0x42210]
def s5Fact : Nat × List Nat × Nat × Nat := (s5Mask, s5StockWords, 5, s5Goal)
def s5Cuts : List (Nat × List Nat × Nat × Nat) := []
def s5Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 4, 6, 7, 9, 11, 18, 0, 0, 0, 0, 0, 1, 2, 13, 1, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s5Sample : Nat × Nat := (0x1a120682c040b008180400008001a09008241a070101c020706810040400810041200848020b068180406068000409, 21)
def s5Data : Nat → Nat × Nat := fun i => decodeNode 1 5 0x1e i
def s5States := dagTrace s5Mask s5StockWords 4 s5Data
def s5Tags := dagTraceTags s5Mask 21 (dagTagBases s5StockWords 0x831f0b070404f81a18382 0xc2905756d3c549607adf5 21) 4 s5Data
def s5Hints (i : Nat) : Nat × Nat := let j := i / 8; (hintBucket 0x20400 0x200000f i)
def s5Links (i token : Nat) (_ : Nat × List Nat × List (Nat × Nat × Nat)) : Option (Nat × Nat) := hintLink (s5Hints i) token
def s5Cut (i : Nat) := hintCloses s5Mask s5Goal s5Sample.1 s5Cuts (s5Hints i)
def s5Check := dagCheckNode s5Mask s5Goal s5Chart s5Cut 1 s5States #[] s5Links s5Sample s5Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Roots : dagCheckRoots s5Mask s5Goal s5Chart (s5Cut 0) [] (dagRef 1 s5States #[] s5Links 0) s5StockWords 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Block0 : treeBlock 0 1 s5Check = true := by decide +kernel
theorem s5Blocks : treeBlock 0 1 s5Check = true := s5Block0
theorem s5Known : Known s5Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5StockWords s5Goal 5 := by
  refine lowerDag (width := 21) ?_ ?_ ?_ ?_ (by intro k m h; simp at h) ?_ ?_ ?_ ?_ s5Roots s5Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s5StockWords; decide +kernel
  · decide +kernel
  · intro i token s v
    refine hintClosesSound (by unfold Masked; decide +kernel) s5Known ?_ (s5Hints i) token s v
    simp [s5Cuts]

def s6Mask : Nat := 0x104ce7
def s6Goal : Nat := 0x4ce1
def s6StockWords : List Nat := [0x27, 0x4c2, 0x4884, 0x104420]
def s6Fact : Nat × List Nat × Nat × Nat := (s6Mask, s6StockWords, 5, s6Goal)
def s6Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact]
def s6Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 6, 7, 10, 11, 14, 0, 0, 0, 0, 0, 1, 2, 20, 1, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s6Sample : Nat × Nat := (0x280e0102c280a00818280501000020001038280b0082804070081c28060101402050a000020b0a01c040600838040a, 21)
def s6Data : Nat → Nat × Nat := fun i => decodeNode 1 2 0x0 i
def s6States := dagTrace s6Mask s6StockWords 4 s6Data
def s6Tags := dagTraceTags s6Mask 21 (dagTagBases s6StockWords 0xa9461e0d868c1e1a1c0e0 0xa8894229214494a4aeed7 21) 4 s6Data
def s6Hints (i : Nat) : Nat × Nat := let j := i / 8; (hintBucket 0x800 0x9b003c000407 i)
def s6Links (i token : Nat) (_ : Nat × List Nat × List (Nat × Nat × Nat)) : Option (Nat × Nat) := hintLink (s6Hints i) token
def s6Cut (i : Nat) := hintCloses s6Mask s6Goal s6Sample.1 s6Cuts (s6Hints i)
def s6Check := dagCheckNode s6Mask s6Goal s6Chart s6Cut 0 s6States #[] s6Links s6Sample s6Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Roots : dagCheckRoots s6Mask s6Goal s6Chart (s6Cut 0) [] (dagRef 0 s6States #[] s6Links 0) s6StockWords 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block0 : treeBlock 0 0 s6Check = true := by decide +kernel
theorem s6Blocks : treeBlock 0 0 s6Check = true := s6Block0
theorem s6Known : Known s6Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s1Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6StockWords s6Goal 5 := by
  refine lowerDag (width := 21) ?_ ?_ ?_ ?_ (by intro k m h; simp at h) ?_ ?_ ?_ ?_ s6Roots s6Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s6StockWords; decide +kernel
  · decide +kernel
  · intro i token s v
    refine hintClosesSound (by unfold Masked; decide +kernel) s6Known ?_ (s6Hints i) token s v
    simp only [s6Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def s7Mask : Nat := 0x12856b
def s7Goal : Nat := 0x8469
def s7StockWords : List Nat := [0x2b, 0x542, 0x28108, 0x120420]
def s7Fact : Nat × List Nat × Nat × Nat := (s7Mask, s7StockWords, 7, s7Goal)
def s7Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact, s0Fact]
def s7Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 3, 5, 6, 10, 15, 0, 0, 0, 0, 0, 0, 1, 8, 17, 20, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s7Sample : Nat × Nat := (0x883c100f0a028100600818280500800280f08828100a0082828060881402050880c10030080c28000083c22060a00c2200040001005, 24)
def s7Data : Nat → Nat × Nat := fun i => decodeNode 4 16 0x92c162a16201329101043191314101e100f0 i
def s7States := dagTrace s7Mask s7StockWords 6 s7Data
def s7Tags := dagTraceTags s7Mask 24 (dagTagBases s7StockWords 0x24ec01c103a838f010060fcf 0xa59a5cd0cb175a65a30a24a0 24) 6 s7Data
def s7Hints (i : Nat) : Nat × Nat := let j := i / 8; (if Nat.blt j 1 then (hintBucket 0x18268c10428782c3116130a070d8020400 0x26c94c09b23a826c8e900023a026c8e009b222426c87909b21d01ac82909b207426c81a0b3502026c94c09b239826c8e509b238026c87e09b21e426c87409b20a426c826053507814d41d053502028c8e00a321f428c874073207422d40809b253026c8e909b238026c88a09b222426c87406b20a426c81208b504600101008b502026c94c09b239826c8e009b222826c87e09b21e426c87406b207426c8120ab60442ad8080b355302cd4e50b353802cd4860b352140008840b351d014d4290a3204426c80809b253600214c09b23ae001cea09b239c0008e509b23860018e009b222e00148909b221c26c87f09b21ee000c7909b21d60008740b350ac0004290b3509c2cd41f800107800041d09b206c0004130b3503c2cd409000102200000f i) else (hintBucket 0x600e1c00 0x26c94c09b239826c8e5000239026c8e009b221426c87d09b21d02cd42a0b350a42cd41d0b3502026c94c09b238026c88509b21d02cd4290b350742cd408 i))
def s7Links (i token : Nat) (_ : Nat × List Nat × List (Nat × Nat × Nat)) : Option (Nat × Nat) := hintLink (s7Hints i) token
def s7Cut (i : Nat) := hintCloses s7Mask s7Goal s7Sample.1 s7Cuts (s7Hints i)
def s7Check := dagCheckNode s7Mask s7Goal s7Chart s7Cut 9 s7States #[] s7Links s7Sample s7Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Roots : dagCheckRoots s7Mask s7Goal s7Chart (s7Cut 0) [] (dagRef 9 s7States #[] s7Links 0) s7StockWords 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Block0 : treeBlock 0 9 s7Check = true := by decide +kernel
theorem s7Blocks : treeBlock 0 9 s7Check = true := s7Block0
theorem s7Known : Known s7Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s0Stock) s2Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7StockWords s7Goal 7 := by
  refine lowerDag (width := 21) ?_ ?_ ?_ ?_ (by intro k m h; simp at h) ?_ ?_ ?_ ?_ s7Roots s7Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s7StockWords; decide +kernel
  · decide +kernel
  · intro i token s v
    refine hintClosesSound (by unfold Masked; decide +kernel) s7Known ?_ (s7Hints i) token s v
    simp only [s7Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def s8Mask : Nat := 0x12d82d
def s8Goal : Nat := 0xd829
def s8StockWords : List Nat := [0x2d, 0x5804, 0x29008, 0x124020]
def s8Fact : Nat × List Nat × Nat × Nat := (s8Mask, s8StockWords, 6, s8Goal)
def s8Cuts : List (Nat × List Nat × Nat × Nat) := []
def s8Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 3, 5, 11, 12, 14, 15, 0, 0, 0, 0, 0, 2, 17, 20, 2, 2, 2, 2, 2, 2, 2, 2, 2], rfl⟩
def s8Sample : Nat × Nat := (0x220f0a038040b0a01404000a03c220e01038220c01030280b0881404050880c04030a000040f0a030220b0a00c2200, 21)
def s8Data : Nat → Nat × Nat := fun i => decodeNode 4 15 0x78620163a2c5040e88131638603c404080b0 i
def s8States := dagTrace s8Mask s8StockWords 5 s8Data
def s8Tags := dagTraceTags s8Mask 21 (dagTagBases s8StockWords 0x531804263698f818303e3 0xd6b57c14a14a52a052950 21) 5 s8Data
def s8Hints (i : Nat) : Nat × Nat := let j := i / 8; (if Nat.blt j 1 then (hintBucket 0xa0f05064102e0017040a8504070040800 0x24c4e009311e824c47406b104426c00806b138024c47d06b11e81ac474083302024c4e88003032000c7c06b10a024c4e008331e820cc74043304426c00809313860020e009311fe001c7d09311ec24c47580061d020cc1f800507420cc1b800404e00080f0833026000408800903e00000b i) else (hintBucket 0xf028280a1400 0x24c54c09313a824c4e6093139424c4e0093122424c47e09311f424c47909311d01ac429083307816a41d093106420cc08093138024c47d09311d020cc1d083302024c4e009311d024c41d093106810cc08 i))
def s8Links (i token : Nat) (_ : Nat × List Nat × List (Nat × Nat × Nat)) : Option (Nat × Nat) := hintLink (s8Hints i) token
def s8Cut (i : Nat) := hintCloses s8Mask s8Goal s8Sample.1 s8Cuts (s8Hints i)
def s8Check := dagCheckNode s8Mask s8Goal s8Chart s8Cut 10 s8States #[] s8Links s8Sample s8Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Roots : dagCheckRoots s8Mask s8Goal s8Chart (s8Cut 0) [] (dagRef 10 s8States #[] s8Links 0) s8StockWords 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Block0 : treeBlock 0 10 s8Check = true := by decide +kernel
theorem s8Blocks : treeBlock 0 10 s8Check = true := s8Block0
theorem s8Known : Known s8Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8StockWords s8Goal 6 := by
  refine lowerDag (width := 21) ?_ ?_ ?_ ?_ (by intro k m h; simp at h) ?_ ?_ ?_ ?_ s8Roots s8Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s8StockWords; decide +kernel
  · decide +kernel
  · intro i token s v
    refine hintClosesSound (by unfold Masked; decide +kernel) s8Known ?_ (s8Hints i) token s v
    simp [s8Cuts]

def s9Mask : Nat := 0x12ddc0
def s9Goal : Nat := 0xdcc0
def s9StockWords : List Nat := [0x5c0, 0x5880, 0x29100, 0x124400]
def s9Fact : Nat × List Nat × Nat × Nat := (s9Mask, s9StockWords, 6, s9Goal)
def s9Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact]
def s9Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 7, 10, 11, 12, 14, 15, 6, 6, 6, 6, 6, 8, 17, 20, 8, 8, 8, 8, 8, 8, 8, 8, 8], rfl⟩
def s9Sample : Nat × Nat := (0x220f0403c280e0a02810060a03c220e08830100c0a02c220a0402810070a018280c0882c100b0a01c2206040382207, 21)
def s9Data : Nat → Nat × Nat := fun i => decodeNode 1 2 0x0 i
def s9States := dagTrace s9Mask s9StockWords 5 s9Data
def s9Tags := dagTraceTags s9Mask 21 (dagTagBases s9StockWords 0x3230162c1008f2f63078d 0xb7676e5dcdc0000091312 21) 5 s9Data
def s9Hints (i : Nat) : Nat × Nat := let j := i / 8; (hintBucket 0x400 0x40f i)
def s9Links (i token : Nat) (_ : Nat × List Nat × List (Nat × Nat × Nat)) : Option (Nat × Nat) := hintLink (s9Hints i) token
def s9Cut (i : Nat) := hintCloses s9Mask s9Goal s9Sample.1 s9Cuts (s9Hints i)
def s9Check := dagCheckNode s9Mask s9Goal s9Chart s9Cut 0 s9States #[] s9Links s9Sample s9Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Roots : dagCheckRoots s9Mask s9Goal s9Chart (s9Cut 0) [] (dagRef 0 s9States #[] s9Links 0) s9StockWords 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block0 : treeBlock 0 0 s9Check = true := by decide +kernel
theorem s9Blocks : treeBlock 0 0 s9Check = true := s9Block0
theorem s9Known : Known s9Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s2Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 6 := by
  refine lowerDag (width := 21) ?_ ?_ ?_ ?_ (by intro k m h; simp at h) ?_ ?_ ?_ ?_ s9Roots s9Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s9StockWords; decide +kernel
  · decide +kernel
  · intro i token s v
    refine hintClosesSound (by unfold Masked; decide +kernel) s9Known ?_ (s9Hints i) token s v
    simp only [s9Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def s10Mask : Nat := 0x1c0673
def s10Goal : Nat := 0x40671
def s10StockWords : List Nat := [0x33, 0x642, 0xc0210, 0x180420]
def s10Fact : Nat × List Nat × Nat × Nat := (s10Mask, s10StockWords, 6, s10Goal)
def s10Cuts : List (Nat × List Nat × Nat × Nat) := []
def s10Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 4, 5, 6, 9, 10, 18, 0, 0, 0, 0, 0, 1, 19, 20, 1, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s10Sample : Nat × Nat := (0x26120a02802060a01402000a048260a0082826090082428060981402050981002040a00002120a02426060a0102600, 21)
def s10Data : Nat → Nat × Nat := fun i => decodeNode 4 15 0x78620163a2c5040e88131638603c404080b0 i
def s10States := dagTrace s10Mask s10StockWords 5 s10Data
def s10Tags := dagTraceTags s10Mask 21 (dagTagBases s10StockWords 0x531804263698f818303e3 0xd6b57c14a14a52a052950 21) 5 s10Data
def s10Hints (i : Nat) : Nat × Nat := let j := i / 8; (if Nat.blt j 1 then (hintBucket 0xa0f05064102e0017040a8504070040800 0x24c4e009311e824c47406b104426c00806b138024c47d06b11e81ac474083302024c4e88003032000c7c06b10a024c4e008331e820cc74043304426c00809313860020e009311fe001c7d09311ec24c47580061d020cc1f800507420cc1b800404e00080f0833026000408800903e00000b i) else (hintBucket 0xf028280a1400 0x24c54c09313a824c4e6093139424c4e0093122424c47e09311f424c47909311d01ac429083307816a41d093106420cc08093138024c47d09311d020cc1d083302024c4e009311d024c41d093106810cc08 i))
def s10Links (i token : Nat) (_ : Nat × List Nat × List (Nat × Nat × Nat)) : Option (Nat × Nat) := hintLink (s10Hints i) token
def s10Cut (i : Nat) := hintCloses s10Mask s10Goal s10Sample.1 s10Cuts (s10Hints i)
def s10Check := dagCheckNode s10Mask s10Goal s10Chart s10Cut 10 s10States #[] s10Links s10Sample s10Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Roots : dagCheckRoots s10Mask s10Goal s10Chart (s10Cut 0) [] (dagRef 10 s10States #[] s10Links 0) s10StockWords 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block0 : treeBlock 0 10 s10Check = true := by decide +kernel
theorem s10Blocks : treeBlock 0 10 s10Check = true := s10Block0
theorem s10Known : Known s10Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 6 := by
  refine lowerDag (width := 21) ?_ ?_ ?_ ?_ (by intro k m h; simp at h) ?_ ?_ ?_ ?_ s10Roots s10Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s10StockWords; decide +kernel
  · decide +kernel
  · intro i token s v
    refine hintClosesSound (by unfold Masked; decide +kernel) s10Known ?_ (s10Hints i) token s v
    simp [s10Cuts]

def s11Mask : Nat := 0x1c6835
def s11Goal : Nat := 0x44831
def s11StockWords : List Nat := [0x35, 0x6804, 0xc2010, 0x184020]
def s11Fact : Nat × List Nat × Nat × Nat := (s11Mask, s11StockWords, 7, s11Goal)
def s11Cuts : List (Nat × List Nat × Nat × Nat) := [s3Fact, s1Fact]
def s11Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 4, 5, 11, 14, 18, 0, 0, 0, 0, 0, 0, 2, 13, 19, 20, 2, 2, 2, 2, 2, 2, 2, 2], rfl⟩
def s11Sample : Nat × Nat := (0x98481a120a0381a0b0102c2805010002812098381a0e01038280b098140405098101a0401010280001048260b0a0102600068001a05, 24)
def s11Data : Nat → Nat × Nat := fun i => decodeNode 4 16 0x92c162a16201329101043191314101e100f0 i
def s11States := dagTrace s11Mask s11StockWords 6 s11Data
def s11Tags := dagTraceTags s11Mask 24 (dagTagBases s11StockWords 0x24ec01c103a838f010060fcf 0xa59a5cd0cb175a65a30a24a0 24) 6 s11Data
def s11Hints (i : Nat) : Nat × Nat := let j := i / 8; (if Nat.blt j 1 then (hintBucket 0x18268c10428782c3116130a070d8020400 0x26c94c09b23a826c8e900023a026c8e009b222426c87909b21d01ac82909b207426c81a0b3502026c94c09b239826c8e509b238026c87e09b21e426c87409b20a426c826053507814d41d053502028c8e00a321f428c874073207422d40809b253026c8e909b238026c88a09b222426c87406b20a426c81208b504600101008b502026c94c09b239826c8e009b222826c87e09b21e426c87406b207426c8120ab60442ad8080b355302cd4e50b353802cd4860b352140008840b351d014d4290a3204426c80809b253600214c09b23ae001cea09b239c0008e509b23860018e009b222e00148909b221c26c87f09b21ee000c7909b21d60008740b350ac0004290b3509c2cd41f800107800041d09b206c0004130b3503c2cd409000102200000f i) else (hintBucket 0x600e1c00 0x26c94c09b239826c8e5000239026c8e009b221426c87d09b21d02cd42a0b350a42cd41d0b3502026c94c09b238026c88509b21d02cd4290b350742cd408 i))
def s11Links (i token : Nat) (_ : Nat × List Nat × List (Nat × Nat × Nat)) : Option (Nat × Nat) := hintLink (s11Hints i) token
def s11Cut (i : Nat) := hintCloses s11Mask s11Goal s11Sample.1 s11Cuts (s11Hints i)
def s11Check := dagCheckNode s11Mask s11Goal s11Chart s11Cut 9 s11States #[] s11Links s11Sample s11Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Roots : dagCheckRoots s11Mask s11Goal s11Chart (s11Cut 0) [] (dagRef 9 s11States #[] s11Links 0) s11StockWords 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block0 : treeBlock 0 9 s11Check = true := by decide +kernel
theorem s11Blocks : treeBlock 0 9 s11Check = true := s11Block0
theorem s11Known : Known s11Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s1Stock) s3Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 7 := by
  refine lowerDag (width := 21) ?_ ?_ ?_ ?_ (by intro k m h; simp at h) ?_ ?_ ?_ ?_ s11Roots s11Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s11StockWords; decide +kernel
  · decide +kernel
  · intro i token s v
    refine hintClosesSound (by unfold Masked; decide +kernel) s11Known ?_ (s11Hints i) token s v
    simp only [s11Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def s12Mask : Nat := 0x1c6ec0
def s12Goal : Nat := 0x44ec0
def s12StockWords : List Nat := [0x6c0, 0x6880, 0xc2200, 0x184400]
def s12Fact : Nat × List Nat × Nat × Nat := (s12Mask, s12StockWords, 6, s12Goal)
def s12Cuts : List (Nat × List Nat × Nat × Nat) := [s3Fact]
def s12Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 7, 9, 10, 11, 14, 18, 6, 6, 6, 6, 6, 13, 19, 20, 13, 13, 13, 13, 13, 13, 13, 13, 13], rfl⟩
def s12Sample : Nat × Nat := (0x261206848280e0682c280a0a048260e06838280b098282609068241a070a018260b0a0242807098181a06068282607, 21)
def s12Data : Nat → Nat × Nat := fun i => decodeNode 1 2 0x0 i
def s12States := dagTrace s12Mask s12StockWords 5 s12Data
def s12Tags := dagTraceTags s12Mask 21 (dagTagBases s12StockWords 0x2b401621880ce2a210fbf 0xaee7ce9bd3d4460c00000 21) 5 s12Data
def s12Hints (i : Nat) : Nat × Nat := let j := i / 8; (hintBucket 0x400 0x40f i)
def s12Links (i token : Nat) (_ : Nat × List Nat × List (Nat × Nat × Nat)) : Option (Nat × Nat) := hintLink (s12Hints i) token
def s12Cut (i : Nat) := hintCloses s12Mask s12Goal s12Sample.1 s12Cuts (s12Hints i)
def s12Check := dagCheckNode s12Mask s12Goal s12Chart s12Cut 0 s12States #[] s12Links s12Sample s12Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Roots : dagCheckRoots s12Mask s12Goal s12Chart (s12Cut 0) [] (dagRef 0 s12States #[] s12Links 0) s12StockWords 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block0 : treeBlock 0 0 s12Check = true := by decide +kernel
theorem s12Blocks : treeBlock 0 0 s12Check = true := s12Block0
theorem s12Known : Known s12Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s3Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12StockWords s12Goal 6 := by
  refine lowerDag (width := 21) ?_ ?_ ?_ ?_ (by intro k m h; simp at h) ?_ ?_ ?_ ?_ s12Roots s12Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s12StockWords; decide +kernel
  · decide +kernel
  · intro i token s v
    refine hintClosesSound (by unfold Masked; decide +kernel) s12Known ?_ (s12Hints i) token s v
    simp only [s12Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def s13Mask : Nat := 0x1f8740
def s13Goal : Nat := 0x58640
def s13StockWords : List Nat := [0x740, 0x38100, 0xd0200, 0x1a0400]
def s13Fact : Nat × List Nat × Nat × Nat := (s13Mask, s13StockWords, 5, s13Goal)
def s13Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact]
def s13Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 9, 10, 15, 16, 18, 6, 6, 6, 6, 6, 6, 8, 17, 19, 20, 8, 8, 8, 8, 8, 8, 8, 8], rfl⟩
def s13Sample : Nat × Nat := (0x9848220f0403c280a04018281209840221004040280f09828220a0402826090402428060884810120a040260f0a0242606088182209, 24)
def s13Data : Nat → Nat × Nat := fun i => decodeNode 1 2 0x0 i
def s13States := dagTrace s13Mask s13StockWords 4 s13Data
def s13Tags := dagTraceTags s13Mask 24 (dagTagBases s13StockWords 0x1038008786e963c030183f0f 0xd775bf822414699ac3288a40 24) 4 s13Data
def s13Hints (i : Nat) : Nat × Nat := let j := i / 8; (hintBucket 0x800 0xab403c00040b i)
def s13Links (i token : Nat) (_ : Nat × List Nat × List (Nat × Nat × Nat)) : Option (Nat × Nat) := hintLink (s13Hints i) token
def s13Cut (i : Nat) := hintCloses s13Mask s13Goal s13Sample.1 s13Cuts (s13Hints i)
def s13Check := dagCheckNode s13Mask s13Goal s13Chart s13Cut 0 s13States #[] s13Links s13Sample s13Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Roots : dagCheckRoots s13Mask s13Goal s13Chart (s13Cut 0) [] (dagRef 0 s13States #[] s13Links 0) s13StockWords 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block0 : treeBlock 0 0 s13Check = true := by decide +kernel
theorem s13Blocks : treeBlock 0 0 s13Check = true := s13Block0
theorem s13Known : Known s13Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s2Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13StockWords s13Goal 5 := by
  refine lowerDag (width := 21) ?_ ?_ ?_ ?_ (by intro k m h; simp at h) ?_ ?_ ?_ ?_ s13Roots s13Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s13StockWords; decide +kernel
  · decide +kernel
  · intro i token s v
    refine hintClosesSound (by unfold Masked; decide +kernel) s13Known ?_ (s13Hints i) token s v
    simp only [s13Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def s14Mask : Nat := 0x1ff800
def s14Goal : Nat := 0x5d800
def s14StockWords : List Nat := [0x7800, 0x39000, 0xd2000, 0x1a4000]
def s14Fact : Nat × List Nat × Nat × Nat := (s14Mask, s14StockWords, 5, s14Goal)
def s14Cuts : List (Nat × List Nat × Nat × Nat) := [s3Fact]
def s14Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 12, 14, 15, 16, 18, 11, 11, 11, 11, 11, 11, 13, 17, 19, 20, 13, 13, 13, 13, 13, 13, 13, 13], rfl⟩
def s14Sample : Nat × Nat := (0x98481a120883c280e0682c281209840221006840280f09838220e06838220c06830280b0884828100983c1a0f0a030260b0882c260c, 24)
def s14Data : Nat → Nat × Nat := fun i => decodeNode 1 2 0x0 i
def s14States := dagTrace s14Mask s14StockWords 4 s14Data
def s14Tags := dagTraceTags s14Mask 24 (dagTagBases s14StockWords 0x103800c780c023c679183f0f 0xb775efcaaa35211482488a10 24) 4 s14Data
def s14Hints (i : Nat) : Nat × Nat := let j := i / 8; (hintBucket 0x800 0xb3403c00040d i)
def s14Links (i token : Nat) (_ : Nat × List Nat × List (Nat × Nat × Nat)) : Option (Nat × Nat) := hintLink (s14Hints i) token
def s14Cut (i : Nat) := hintCloses s14Mask s14Goal s14Sample.1 s14Cuts (s14Hints i)
def s14Check := dagCheckNode s14Mask s14Goal s14Chart s14Cut 0 s14States #[] s14Links s14Sample s14Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Roots : dagCheckRoots s14Mask s14Goal s14Chart (s14Cut 0) [] (dagRef 0 s14States #[] s14Links 0) s14StockWords 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block0 : treeBlock 0 0 s14Check = true := by decide +kernel
theorem s14Blocks : treeBlock 0 0 s14Check = true := s14Block0
theorem s14Known : Known s14Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s3Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14StockWords s14Goal 5 := by
  refine lowerDag (width := 21) ?_ ?_ ?_ ?_ (by intro k m h; simp at h) ?_ ?_ ?_ ?_ s14Roots s14Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s14StockWords; decide +kernel
  · decide +kernel
  · intro i token s v
    refine hintClosesSound (by unfold Masked; decide +kernel) s14Known ?_ (s14Hints i) token s v
    simp only [s14Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def s15Mask : Nat := 0x1a443f
def s15Goal : Nat := 0x4439
def s15StockWords : List Nat := [0x3f, 0x402, 0x4004, 0x20008, 0x80010, 0x1a4420]
def s15Fact : Nat × List Nat × Nat × Nat := (s15Mask, s15StockWords, 5, s15Goal)
def s15Cuts : List (Nat × List Nat × Nat × Nat) := []
def s15Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 3, 4, 5, 10, 14, 0, 0, 0, 0, 0, 0, 1, 2, 17, 19, 20, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s15Sample : Nat × Nat := (0xa038280a0a014040000800260e08838040e09828220a0082826050881404050081426040101002040880c04030080c28000a010280309800220000838040a088102603, 30)
def s15Data : Nat → Nat × Nat := fun i => decodeNode 2 12 0xc7101c i
def s15States := dagTrace s15Mask s15StockWords 4 s15Data
def s15Tags := dagTraceTags s15Mask 30 (dagTagBases s15StockWords 0xe7fe00300007082000039061c0000840e00010e07fff3 0xe6d927cc124402102482048441240408224820649b60c 30) 4 s15Data
def s15Hints (i : Nat) : Nat × Nat := let j := i / 8; (hintBucket 0x202830081000 0xb3b1d034f4080b3b3802cec7e0b3b1f600047c0b3b1d032f0080cbc09c2cec170b3b03e000007 i)
def s15Links (i token : Nat) (_ : Nat × List Nat × List (Nat × Nat × Nat)) : Option (Nat × Nat) := hintLink (s15Hints i) token
def s15Cut (i : Nat) := hintCloses s15Mask s15Goal s15Sample.1 s15Cuts (s15Hints i)
def s15Check := dagCheckNode s15Mask s15Goal s15Chart s15Cut 2 s15States #[] s15Links s15Sample s15Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Roots : dagCheckRoots s15Mask s15Goal s15Chart (s15Cut 0) [] (dagRef 2 s15States #[] s15Links 0) s15StockWords 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block0 : treeBlock 0 2 s15Check = true := by decide +kernel
theorem s15Blocks : treeBlock 0 2 s15Check = true := s15Block0
theorem s15Known : Known s15Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : Lower s15Mask s15StockWords s15Goal 5 := by
  refine lowerDag (width := 21) ?_ ?_ ?_ ?_ (by intro k m h; simp at h) ?_ ?_ ?_ ?_ s15Roots s15Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s15StockWords; decide +kernel
  · decide +kernel
  · intro i token s v
    refine hintClosesSound (by unfold Masked; decide +kernel) s15Known ?_ (s15Hints i) token s v
    simp [s15Cuts]

def s16Mask : Nat := 0x1a47e2
def s16Goal : Nat := 0x46e0
def s16StockWords : List Nat := [0x22, 0x7c2, 0x4080, 0x20100, 0x80200, 0x1a4420]
def s16Fact : Nat × List Nat × Nat × Nat := (s16Mask, s16StockWords, 6, s16Goal)
def s16Cuts : List (Nat × List Nat × Nat × Nat) := []
def s16Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 6, 7, 9, 10, 14, 5, 5, 5, 5, 5, 5, 1, 8, 17, 19, 20, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s16Sample : Nat × Nat := (0xa038280a0401802060a014260e08838260a08828100a0082826090402402090401c02070a01826050881402050a024280709818220604038020e0882426070881c1005, 30)
def s16Data : Nat → Nat × Nat := fun i => decodeNode 2 12 0xc7103c i
def s16States := dagTrace s16Mask s16StockWords 5 s16Data
def s16Tags := dagTraceTags s16Mask 30 (dagTagBases s16StockWords 0xcfe070c4007020800000002180c13671ff8f382001c01 0xcf90ef38144108422ca21ac0000000306f10c44094410 30) 5 s16Data
def s16Hints (i : Nat) : Nat × Nat := let j := i / 8; (hintBucket 0x704878060c00 0x34e4e00d391f834e4790d391d014f41e053d07414f4080d3953034e4ea0d393a434e4e00d3922834e4850d391f834e47d80011f034e474053c0a814f029053c07814f01d053c02034e42f0d3907e00000f i)
def s16Links (i token : Nat) (_ : Nat × List Nat × List (Nat × Nat × Nat)) : Option (Nat × Nat) := hintLink (s16Hints i) token
def s16Cut (i : Nat) := hintCloses s16Mask s16Goal s16Sample.1 s16Cuts (s16Hints i)
def s16Check := dagCheckNode s16Mask s16Goal s16Chart s16Cut 2 s16States #[] s16Links s16Sample s16Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Roots : dagCheckRoots s16Mask s16Goal s16Chart (s16Cut 0) [] (dagRef 2 s16States #[] s16Links 0) s16StockWords 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block0 : treeBlock 0 2 s16Check = true := by decide +kernel
theorem s16Blocks : treeBlock 0 2 s16Check = true := s16Block0
theorem s16Known : Known s16Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Stock : Lower s16Mask s16StockWords s16Goal 6 := by
  refine lowerDag (width := 21) ?_ ?_ ?_ ?_ (by intro k m h; simp at h) ?_ ?_ ?_ ?_ s16Roots s16Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s16StockWords; decide +kernel
  · decide +kernel
  · intro i token s v
    refine hintClosesSound (by unfold Masked; decide +kernel) s16Known ?_ (s16Hints i) token s v
    simp [s16Cuts]

def s17Mask : Nat := 0x1a7ca4
def s17Goal : Nat := 0x5ca0
def s17StockWords : List Nat := [0x24, 0x480, 0x7884, 0x21000, 0x82000, 0x1a4420]
def s17Fact : Nat × List Nat × Nat × Nat := (s17Mask, s17StockWords, 6, s17Goal)
def s17Cuts : List (Nat × List Nat × Nat × Nat) := []
def s17Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 7, 10, 11, 12, 14, 5, 5, 5, 5, 5, 5, 2, 13, 17, 19, 20, 2, 2, 2, 2, 2, 2, 2], rfl⟩
def s17Sample : Nat × Nat := (0xa0381a0b0102c280a0a014260e088381a0e01038220c06830040c0a02c260a088281a070101c26050881404050a030260b0882c2807098301a0a0102826070881c1a05, 30)
def s17Data : Nat → Nat × Nat := fun i => decodeNode 2 12 0xc7105c i
def s17States := dagTrace s17Mask s17StockWords 5 s17Data
def s17Tags := dagTraceTags s17Mask 30 (dagTagBases s17StockWords 0x9f8670640000000007008839fe63e6100781782001c01 0x9e4e6f9914951350242220986c6419000000008242408 30) 5 s17Data
def s17Hints (i : Nat) : Nat × Nat := let j := i / 8; (hintBucket 0x704878060c00 0x36e4e00db91f836e4790db91d014f41e053d07414f4080db953036e4ea0db939436e4e00db922836e4890db91f836e47d80011f036e474053d0a814f4290db904814f411053d02036e4370db907e000017 i)
def s17Links (i token : Nat) (_ : Nat × List Nat × List (Nat × Nat × Nat)) : Option (Nat × Nat) := hintLink (s17Hints i) token
def s17Cut (i : Nat) := hintCloses s17Mask s17Goal s17Sample.1 s17Cuts (s17Hints i)
def s17Check := dagCheckNode s17Mask s17Goal s17Chart s17Cut 2 s17States #[] s17Links s17Sample s17Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Roots : dagCheckRoots s17Mask s17Goal s17Chart (s17Cut 0) [] (dagRef 2 s17States #[] s17Links 0) s17StockWords 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Block0 : treeBlock 0 2 s17Check = true := by decide +kernel
theorem s17Blocks : treeBlock 0 2 s17Check = true := s17Block0
theorem s17Known : Known s17Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Stock : Lower s17Mask s17StockWords s17Goal 6 := by
  refine lowerDag (width := 21) ?_ ?_ ?_ ?_ (by intro k m h; simp at h) ?_ ?_ ?_ ?_ s17Roots s17Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s17StockWords; decide +kernel
  · decide +kernel
  · intro i token s v
    refine hintClosesSound (by unfold Masked; decide +kernel) s17Known ?_ (s17Hints i) token s v
    simp [s17Cuts]

def s18Mask : Nat := 0x1bd528
def s18Goal : Nat := 0x1d428
def s18StockWords : List Nat := [0x28, 0x500, 0x5000, 0x39108, 0x90000, 0x1a4420]
def s18Fact : Nat × List Nat × Nat × Nat := (s18Mask, s18StockWords, 6, s18Goal)
def s18Cuts : List (Nat × List Nat × Nat × Nat) := []
def s18Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[3, 5, 10, 12, 14, 15, 16, 3, 3, 3, 3, 3, 8, 17, 19, 20, 8, 8, 8, 8, 8, 8, 8, 8], rfl⟩
def s18Sample : Nat × Nat := (0x883c100f0a038280a0a01426100884010100a03c260e08838220c04030260a08828100a0981422050880c10030a040260f0a030280304038260c040142603, 28)
def s18Data : Nat → Nat × Nat := fun i => decodeNode 2 8 0x719c i
def s18States := dagTrace s18Mask s18StockWords 5 s18Data
def s18Tags := dagTraceTags s18Mask 28 (dagTagBases s18StockWords 0x3867c0a0700080c7983f5207802c10070000800f13 0xbef6ef50444845c33b70a0000000410910a0000000 28) 5 s18Data
def s18Hints (i : Nat) : Nat × Nat := let j := i / 8; (hintBucket 0x704878060c00 0x34e0e00d381f434e07a0d381d034e0120dac04436b0080d3853034e0e90d3839834e0e00d381f836b07d0dac1d034e0290d3809834e01e0d3807600041c0dac04834e0110d3802034e0370d380be000027 i)
def s18Links (i token : Nat) (_ : Nat × List Nat × List (Nat × Nat × Nat)) : Option (Nat × Nat) := hintLink (s18Hints i) token
def s18Cut (i : Nat) := hintCloses s18Mask s18Goal s18Sample.1 s18Cuts (s18Hints i)
def s18Check := dagCheckNode s18Mask s18Goal s18Chart s18Cut 2 s18States #[] s18Links s18Sample s18Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Roots : dagCheckRoots s18Mask s18Goal s18Chart (s18Cut 0) [] (dagRef 2 s18States #[] s18Links 0) s18StockWords 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block0 : treeBlock 0 2 s18Check = true := by decide +kernel
theorem s18Blocks : treeBlock 0 2 s18Check = true := s18Block0
theorem s18Known : Known s18Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Stock : Lower s18Mask s18StockWords s18Goal 6 := by
  refine lowerDag (width := 21) ?_ ?_ ?_ ?_ (by intro k m h; simp at h) ?_ ?_ ?_ ?_ s18Roots s18Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s18StockWords; decide +kernel
  · decide +kernel
  · intro i token s v
    refine hintClosesSound (by unfold Masked; decide +kernel) s18Known ?_ (s18Hints i) token s v
    simp [s18Cuts]

def s19Mask : Nat := 0x1f6630
def s19Goal : Nat := 0x54630
def s19StockWords : List Nat := [0x30, 0x600, 0x6000, 0x30000, 0xd2210, 0x1a4420]
def s19Fact : Nat × List Nat × Nat × Nat := (s19Mask, s19StockWords, 6, s19Goal)
def s19Cuts : List (Nat × List Nat × Nat × Nat) := []
def s19Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[4, 5, 9, 10, 14, 16, 18, 4, 4, 4, 4, 4, 13, 17, 19, 20, 13, 13, 13, 13, 13, 13, 13, 13], rfl⟩
def s19Sample : Nat × Nat := (0x98481a120a038280a0a014281209840221006840260e088381a0e09828220a098241a09098142205098101a040884828100a0242804068282209068142204, 28)
def s19Data : Nat → Nat × Nat := fun i => decodeNode 2 8 0x419c i
def s19States := dagTrace s19Mask s19StockWords 5 s19Data
def s19Tags := dagTraceTags s19Mask 28 (dagTagBases s19StockWords 0x387cc0ac7833f503800402070000100f02c0800f13 0xbf6eef5c2dbb0a0124485409110a00000000000000 28) 5 s19Data
def s19Hints (i : Nat) : Nat × Nat := let j := i / 8; (hintBucket 0x704878060c00 0x34e4e00db01d034e41d0d3906836c0120d3904434e4080d3953036c0e00d3922434e4860db01f834e47d0d391d034e4290d3909836c01e0d3907434e4120d390460004100d3902034e4370d390be000027 i)
def s19Links (i token : Nat) (_ : Nat × List Nat × List (Nat × Nat × Nat)) : Option (Nat × Nat) := hintLink (s19Hints i) token
def s19Cut (i : Nat) := hintCloses s19Mask s19Goal s19Sample.1 s19Cuts (s19Hints i)
def s19Check := dagCheckNode s19Mask s19Goal s19Chart s19Cut 2 s19States #[] s19Links s19Sample s19Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Roots : dagCheckRoots s19Mask s19Goal s19Chart (s19Cut 0) [] (dagRef 2 s19States #[] s19Links 0) s19StockWords 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Block0 : treeBlock 0 2 s19Check = true := by decide +kernel
theorem s19Blocks : treeBlock 0 2 s19Check = true := s19Block0
theorem s19Known : Known s19Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Stock : Lower s19Mask s19StockWords s19Goal 6 := by
  refine lowerDag (width := 21) ?_ ?_ ?_ ?_ (by intro k m h; simp at h) ?_ ?_ ?_ ?_ s19Roots s19Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s19StockWords; decide +kernel
  · decide +kernel
  · intro i token s v
    refine hintClosesSound (by unfold Masked; decide +kernel) s19Known ?_ (s19Hints i) token s v
    simp [s19Cuts]

def s20Mask : Nat := 0x5bbdf
def s20Goal : Nat := 0x59ad9
def s20StockWords : List Nat := [0x1f, 0x3c2, 0x3884, 0x19108, 0x52210]
def s20Fact : Nat × List Nat × Nat × Nat := (s20Mask, s20StockWords, 6, s20Goal)
def s20Cuts : List (Nat × List Nat × Nat × Nat) := [s5Fact]
def s20Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 3, 4, 6, 7, 9, 11, 12, 15, 16, 18, 0, 1, 2, 8, 13, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s20Sample : Nat × Nat := (0x6848100f0682c040b04018020601000020006840101006830100c010301a090402402090681c10070101c02070681004040081010030100c0203040480412008481a0f0103c020f0402c020b068180406068001000010400210008300409040101a03, 44)
def s20Data : Nat → Nat × Nat := fun i => decodeNode 1 2 0x0 i
def s20States := dagTrace s20Mask s20StockWords 5 s20Data
def s20Tags := dagTraceTags s20Mask 44 (dagTagBases s20StockWords 0x80c70e3803640f801c70393038f000c080c07f00030403000fc00c3 0xa0a4880428148524120842b2acac963a54d535369c5a170936db53c 44) 5 s20Data
def s20Hints (i : Nat) : Nat × Nat := let j := i / 8; (hintBucket 0x400 0x41f i)
def s20Links (i token : Nat) (_ : Nat × List Nat × List (Nat × Nat × Nat)) : Option (Nat × Nat) := hintLink (s20Hints i) token
def s20Cut (i : Nat) := hintCloses s20Mask s20Goal s20Sample.1 s20Cuts (s20Hints i)
def s20Check := dagCheckNode s20Mask s20Goal s20Chart s20Cut 0 s20States #[] s20Links s20Sample s20Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Roots : dagCheckRoots s20Mask s20Goal s20Chart (s20Cut 0) [] (dagRef 0 s20States #[] s20Links 0) s20StockWords 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block0 : treeBlock 0 0 s20Check = true := by decide +kernel
theorem s20Blocks : treeBlock 0 0 s20Check = true := s20Block0
theorem s20Known : Known s20Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s5Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Stock : Lower s20Mask s20StockWords s20Goal 6 := by
  refine lowerDag (width := 21) ?_ ?_ ?_ ?_ (by intro k m h; simp at h) ?_ ?_ ?_ ?_ s20Roots s20Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s20StockWords; decide +kernel
  · decide +kernel
  · intro i token s v
    refine hintClosesSound (by unfold Masked; decide +kernel) s20Known ?_ (s20Hints i) token s v
    simp only [s20Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def s21Mask : Nat := 0x12ddef
def s21Goal : Nat := 0xdce9
def s21StockWords : List Nat := [0x2f, 0x5c2, 0x5884, 0x29108, 0x124420]
def s21Fact : Nat × List Nat × Nat × Nat := (s21Mask, s21StockWords, 9, s21Goal)
def s21Cuts : List (Nat × List Nat × Nat × Nat) := [s9Fact, s8Fact, s7Fact, s6Fact, s1Fact, s0Fact]
def s21Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 3, 5, 6, 7, 10, 11, 12, 14, 15, 0, 0, 1, 2, 8, 17, 20, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s21Sample : Nat × Nat := (0x883c100f0a038040b0a02810060081828050100002000a03c220e01038220c04030040c0a02c220a04028020a0401c04070081c28060881404050081422030400c04030080c28000103c020f0a030220b0402c020b0a01c220601018280308800100004038020e00830040a0881c1005, 50)
def s21Data : Nat → Nat × Nat := fun i => decodeNode 7 19 0x1261eb0e40c98f4029ef261d0ca7a014f4c380326e070e384967093602c51b0ca360146c93302651a40a74c988192d038718a4db149a62029c404d8a4b00e1c5e92cbcc41798a80c9e5c337038715e4cabc965762aae66a04d02a99581c387d26cf98928c963e6357cc54f9895f31a4c6207cc6128cd9f496416268263119882098f413198265108c52099a3e3407e03ef8c740c963962a72c40e4c79c98a019346e06e070e1849b3092c60c54c0c75818a3003503878b0ca16c9e2c02b03870824c50496206204063c800d5001a2401d400688804500042002a032607b0e0ac9b159312b2686a4b0a99a953342e63a54c50a814816301e64848ca0780e100341e026058906c960262a04038298941314086200463c080a41014040110401008020080f80 i
def s21States := dagTrace s21Mask s21StockWords 8 s21Data
def s21Tags := dagTraceTags s21Mask 50 (dagTagBases s21StockWords 0xa461c3800035c027001ee0420c07e3800f83a0e007f0003818070003fc01c1 0x2a4d30644cd82c41668981938c42241112020446423a2a4c1e44b24599b121c 50) 8 s21Data
def s21Hints (i : Nat) : Nat × Nat := let j := i / 8; (if Nat.blt j 8 then (if Nat.blt j 4 then (if Nat.blt j 2 then (if Nat.blt j 1 then (hintBucket 0x164b9221458f45066222aaa0ad50020400 0x174a6e0613552184d5306134e5184d380613495184d2146134740bcd0a458d01d13340205d29b8144d5482f354c0bcd3d42f34f20bcd3985134e50bcd3802f34890bcd1f82f347d0bcd1d0533c1e0bcd0642f341214cf04600101014cf0205d294c14cf398533ce014cf224533c8614cf1e8533c7914cf1d058d01214cf0345f2408174a6e0533d5214cf530533cf514cf3c8533cea14cf394533ce00c4f22458d07e14cf1e45f247414cf0c8533c2a14cf0a600102814cf068533c190002060533c08174a6e061354c14cf3c8533ce614cf380533c9514cf248533c8a14cf1f8533c7914cf1d0533c2914cf098313c1d133404829181117c90206135b900016e0613557184d54c000552184d53600314c184d3dc0004f5184d3cc0004f2184d3ae002cea184d39e0024e5184d386001ce0184d25c613493184d22c000c89184d21c61347f80061f8000c7d184d1ec61347500031d061343714cf0cc533c2b80050a4533c2714cf07c51341b0002064553813000304a000c11184d03c533c09800202201e5b980736e201c957806f55a01ad538068546019d4d8061530000cf700033d4000cf300033ae0174ea00033a4000ce70003384000ce0805b25e015895000224e01508b000221c00088500031fc000c7e803d1f400087b00021d600e07480360de00bc3500010ce00ac2b801f0aa005029000109c000c1f000106e003813000103c000409800102200001f i) else (hintBucket 0x482f0a1509084303614161007050244800 0x14cf890533dc214cf6f4533db80c4f5844cd1560a465545f254c15ca408533d010006400533cfe14cf3d85d28f214cf3c6004cf000033a85728e614cf380533ca214cf28456d49614cf244000c8a14cf22600448814cf1d0533c4214cf104533c3614cf0d6003c34143c0a82af00e0e35034533c08174a5306134e9184d3986134e0184d1f861347d184d1d061341214cf044533c08174a6e0613555184d54861354c184d3c86134e6184d3960034e4184d38061348a184d22461347d184d1d051342514cf07461341214cf044533c08174a6e0613552184d5306134f2184d380613489184d1f461347414cf09461341214cf044533c08174a530533ce914cf398533ce014cf1d063341e0a3d074533c1218cd044633408174a6e0613555184d54861354c184d38061348a184d22461347e184d1f461347414cf078533c1d800a07061341214cf044533c08174a5306134e6184d3946134e0184d1f461347a184d1d061341214cf044533c08174a6e0613552184d5306134f2184d3c46134ea184d3a60020e8184d380613489184d1f461347a184d1d02f342914cf06461341214cf044533c08 i)) else (if Nat.blt j 3 then (hintBucket 0x26468f1f930b050441a1b9708060285000 0x11396e0452956113954444e54c11393d44528e5113938044e4961139256005c9411392185d2885000221044e47414cf0d444e41214cf04600401014cf02044e5b8113954844e54c174a3d84528ea113939444e4e0113925444e49211392245ce47d11391d044e43214cf0a4533c0811396e60075b8113955e007156113954e006d51113953600654c11393dc000cf511393cc44e4eb00033a444e4e71139384000ce0113925e006095113924c44e48b113921c00088511391fc000c7e80161f444e47b11391d6005474184d0dc000435184d0cc61341f184d06c533c13800f04844e40f184d024000408174a6e05d2955174a5305d28f5174a3a85d28e980123a05d28e0174a2585d2895174a2285d2889174a1f45d287a174a1d04b2835174a0485134110002040513408174a5305d28e9174a3805d288a174a2245d287d174a1e85d287412ca0a45d281214cf04400081014cf020533db814cf558533d5114cf530313cf515b53a8533ce517c938057289614cf254001894174a218533c85801221057287a14cf1d047283614cf0d4533c2a14cf0a600402811ca068533c0811b95304728ea11b939446e4e011b922447287911b91d0533c2911b9068533c190002060533c0811396e0452956113954444e54c11393d450f0e91139380533c951139218533c850002210533c74114d0d844e435114d0985d2825113907844e41d801007044e408 i) else (hintBucket 0x122f9013c7880383212149205c78102000 0x114a5305d28e9114a38045287e114a1f4452874184d0a4452812184d02044e5b81139548452951801e54044e54c17393d444e4e911393805d2891113922444e47e11391f444e474184d0a444e412184d0204529b8114a5305d28f5114a3c84b28e9114a380452892174a244000890114a1f845287d114a1d04b2829114a04861340811396e044e54c17393d444e4ea11393a444e4e0113922844e48911391f844e47d11391d06134291139048613408114a5305d28e9114a38045287e114a1f4452874174a0a4452812184d02044e5b8114a55844e555801a55044e54c11393d45ce4e9113938044e495174a21444e47e11391f444e474184d0d461342a174a0a444e412184d02044e5b8173954844e551113953044e4f517393a444e4e0174a21444e47e11391f6005c7c11391d051343511390482f340811395305ce4e6113939444e4e0114a1e444e47414cf0a4533c08 i))) else (if Nat.blt j 6 then (if Nat.blt j 5 then (hintBucket 0x18370f17c40ae40470e200f0c468489000 0x184d6e0613551184d5306134f1184d380613496184d2446134740bcd0d45d2829174a0445d28080bcd6e02f35510bcd5305134f10bcd3802f34950bcd1f82f347414cf078533c1d80240702f341214cf04600881014cf020533d4c14cf394533ce014cf214533c740c4f0a45d281e174a020533db814cf544533d4c14cf3c46134e514cf380313c95174a2285d287414cf0d8533c3580240d0533c1a174a048533c1114cf020533d4c14cf394533ce014cf214533c74174a04833080814cf6e0533d5114cf530533cf114cf380313c95174a1f833087414cf0d8533c3580220d0533c2614cf074533c1a14cf0206135b814cf548533d4c14cf394533ce014cf248533c8514cf1d0533c3514cf0c8313c29174a048330808184d6e600a9b8184d55c613553802954461354d80285306134f7184d3cc0010f1184d386009ce0184d25c000c95184d24c61348b184d21c61347f80261f861347b184d1d4000c7414cf0de00943514cf0cc533c2b14cf09c533c1f802307451341b0cc204c000c12802104461340f14cf026008008 i) else (hintBucket 0x263b891b888ba90391a160e078781e3c00 0x17326e05ce555174a5485cc94c17323d85cc8f517323a85cc8e917323805cc88a17322245cc87e17321f45cc874184d0d844e435184d0a8613429184d020533d4c14cf38052f48914cf1f863347d18cd1d0533c1e18cd038533c08184d6e061354c184d3d46134ea184d3a46134e014cf228533c89802d22061347e14cf1f4533c74184d0a8613429184d068533c12184d020613624184d7086135be184d6f600b9bc184d6e0613562184d57861355d802c57061354c184d4046134f515ca3c46134ea184d3a46134e5184d3802f34a114cf2545d289114cf22444e485184d1f8533c7d14cf1d0613442184d10461343e184d09844e425184d07861341a14cf04861340e184d0206135b8184d5306134f2184d3986134e0184d22861347d184d1d0533c2914cf07461341214cf044533c08184d6e061354c184d3986134e0184d22861347e184d1f461347414cf0a4533c1e14cf07461341214cf044533c08184d6e0613555184d5306134f1184d3a86134e9184d380613495184d1f86134740bcd0d4533c1d184d048533c1114cf0206135b8184d55461354c184d3c45d28e611393946134e0184d254613486184d1d02f3435144d0a461341214cf044533c08 i)) else (if Nat.blt j 7 then (hintBucket 0x4643941cc70ca44541425130dc804e9c00 0x184d8906135b8184d588613561801c5805d295d184d55861355580375504b2951184d5305d2901184d3f85728fd00033f04b28f50f4a3c46134ea184d3a46134e015ca2845d289d0f4a2544b2891144d21461347e14cf1f4533c74184d0c84ad831184d0a8613429184d078533c12184d0204b29b8174a5484b295100045404b294c12ca3d84b28f512ca3a85d28e900053a04b28e012ca24457288912ca1f84b287d12ca1d0613435184d0a8613429184d0204b29b812ca5304b28f512ca3c84b28e912ca3984b28e012ca2484b289100022404b287e12ca1f44b2874184d0204b29b812ca5585d295500045504b294c174a3d44b28f212ca3a44b28e612ca38057289512ca2144b287e12ca1f44b287412ca0a461340812ca6e04b295215ca5444b294c174a3c44b28e015ca2544b288912ca1d061340812ca6e04b2956174a5444b294c174a3d44b28f212ca3a84b28e512ca3804b289615ca25400189412ca2184b288500022104b287414cf0a4533c1114cf0204b29b815ca5484b294c12ca3d84b28ea174a3944b28e012ca2544b2892174a2244b288612ca1f84b287d12ca1d0533c1d14cf0204b29b980356e04b295780345584b295300045444b294d80335304b28f700033d44b28f300033c84b28eb80323a8000ce912ca39c4b28e100033804b289700062544b289312ca22c4b288700022144b287f00031fa00c47d12ca1ec4b287580301d061342b00010a44b2827184d07c3d281b14cf04c4b280f184d024000408 i) else (hintBucket 0xa50ab1d890c8305824230b0ed50224400 0x174a5805d2950803f28000089000010605d29b980536e05d295780525585d295300055445d294d80505305d28f7804f3d45d28f3174a3ae0138ea174a39e0134e5174a386012ce0174a25e0124960002256010094174a24c5d288b174a21c0008860002214000884174a1d400087414cf0de00c43514cf0cc533c2b80210aa005829174a09e00f81f000106c533c1380110445d280f14cf026000c08174a6e05d2956174a5305d28f2174a3985d28e500053905d28e0174a2545d2892174a2285d2889174a1f45d287414cf0a844e42914cf074533c08174a6e05d2956174a5305d28e0174a2545d2892174a2245d287d174a1d045282914cf074533c08174a6e05d2952174a5305d28f6174a3a85d28e900053a05d28e0174a2545d2892174a2245d287d174a1e85d287412ca0a45d281d174a068533c08174a6e05d2952174a5305d28f2174a3945d28e0174a2145d287412ca0a45d281213340205d29b900016e05d2957174a54c000952174a53600f14c174a3dc0008f6174a3cc5d28eb803b3a85d28e700053945d28e1803a3805d289700022545d289300022485d288b00032245d2887174a1fe00e47e00031f45d287b174a1d4000c74174a0dc533c3314cf0ae00c02914cf09c533c1f802007a00541d174a06c5b401315ca03c533c0980020206135b812ca5545d2952184d5304b28f5174a3a46134e6184d3804b2891184d1f8533c7d14cf1d04b2835184d0c861341e14cf048613408 i)))) else (if Nat.blt j 12 then (if Nat.blt j 10 then (if Nat.blt j 9 then (hintBucket 0xa250c0f8406c202e0a148c074d8040800 0x5d28e0174a1f45d287415ca074533c08174a5305d28e9174a3985d28e0174a1e85d287980461e05d287415ca0a45d281d174a068533c08174a5305d28e5174a3805d2885174a1d0572829174a04858d008174a5305d28e0174a2185d287415ca0a45d281214cf044533c08174a3805d287a174a1d057281117c90205d294c174a3805d288a174a226010888174a1e85d2879174a1d057281d0cc204844e41117c90205d294d80485305d28eb174a39e011ce600043945d28e180453805d288b174a21c5d287f80441f85d287b80431e45d287580411d057282b00060a4533c2714cf07e00881e80170745d281b803f04c00040f14cf026001008174a39000040c i) else (hintBucket 0x1c3512160589a5c3618151505458142800 0x174a6e05d2951174a5305d28f1174a3805d2896174a256011094174a1e85d287412ca0d45d281e15b504458d008174a6e05d2955174a5305d28f6174a3d45d28e0174a2585d289580432505d287a174a1e4000878174a1d04b2835174a078533c1d14cf044533c08174a5305d28e6174a3805d2886174a1f85d287d80421f05d287412ca07456d41117c90205d29b8174a5485d294c174a3d85d28f5804c3d05d28ea174a3945d28e0174a2585d2895174a2285d288980412205d287a174a1e4000878174a1d04b28290cc207844e41d17c90445f2408174a5305d28ea174a3a45d28e0174a2245d287e174a1e45d287412ca0a4533c1e14cf074533c08174a6e05d294c174a3c85d28f1804a3c05d28ea174a3a45d28e5174a3805d2891174a2245d2885174a1f85d2879174a1d05728350f4a0a4533c2514cf07844e41d14cf0205d294c174a3a45d28e6174a3805d288a174a2145d287414cf0a844e42914cf074533c08174a5305d28e0174a2245d287e174a1e45d287415ca0a4533c1e14cf074533c08 i)) else (if Nat.blt j 11 then (hintBucket 0x5243141c908a2503d1a180b094a8204000 0x5d29b9805a6e05d2957174a54e01655200045445d294d80585305d28f700033d45d28f3174a3ae015cea00033a45d28e7174a384000ce0174a22e01548a174a21c000885174a1fc000c7e00021f601007c174a1ec5d287500021d057283700060d42f34330bcd0ae00942a80180a45d28270bcd07c57281b14cf04c5d280f0bcd026001408174a6e05d2952174a544001150174a5305d28f2174a3c45d28e0174a2545d288a174a226011088174a1f85d287d174a1d057283514cf078533c1d8024070533c08174a8905d29c2174a6f85d29bd00056f05d29b8174a5885d295d174a5305d2901174a3d85d28f5804e3d05d28f1174a3a85d28e9174a3805d28a2174a2860154a0174a2185d2885174a1f85d287d174a1d04b284114cf0d45d283114cf0a8533c2980230a056d41114cf0205d29b8174a5485d295100055405d294c174a3d85d28f1174a3a45d28e0174a2485d289100022405d2889174a2185d287414cf0d844e43514cf0a4533c1114cf0205d29b8174a5305d28f1174a3805d2892174a244000890174a2285d2874114a0d4533c2914cf044533c08174a5305d28e9174a3805d288a174a226011888174a1f85d287412ca0a456d41114cf0205d29b8174a5585d295500055505d294c174a3d45d28e6174a3960144e4174a3805d2896174a256011494174a2285d2885174a1d04b2835174a0a45d282614cf044533c08174a6e05d2952174a5445d294c174a3945d28e0174a2185d288500022105d2874174a0d45d28320c4f0a844e4290c4f044313c08 i) else (hintBucket 0x1a4d221e098ca8444281810080981a3400 0x5d29b8174a5545d294c174a3c45d28e6174a3945d28e0174a2545d287d174a1d04b2835174a098613408174a6e60181b8174a55c5d295300065445d294d805f5305d28f7174a3cc0010f1174a3860178e0174a25e015c95174a24c5d288b804e2245d2887174a1fc5d287b174a1d600e474184d0de00c835184d0cc61342b15ca09c61341f80260785d281b133404c5d280f184d026001808174a6e05d2956174a5545d294c174a3d45d28ea174a3a45d28e0174a2545d288a174a2145d287e174a1f601287c174a1d04b2835144d0a8513429144d0205d2a24174a6e05d2961174a5785d295d805c5705d2956174a5545d2951174a5305d2901174a3f45d28f5174a3c45d28ea174a3a45d28e0174a2485d2891174a2285d2885174a1f85d287d80491f05d287415ca10461343d0f4a0d4533c3114cf0a844e42914cf044533c08174a6e05d2955174a5485d294c174a3d85d28f5174a3a45d28e0174a2585d2891174a2285d2889174a1f85d287d80481f05d28740bcd0d844e435144d0a42f3408174a6e05d294c174a3d45d28ea174a3a45d28e0174a2285d2885174a1f85d287d80471f05d287415ca0d42f342a0bcd0a42f3408174a6e05d2955174a5485d294c174a3d45d28e9174a3985d28e0174a2185d288500022105d287e174a1f601147c174a1d0572835174a0a45d28260bcd0205d29b8174a5445d294c174a3c45d28e0174a2285d288980442205d287e174a1d05728350bcd0782f3408 i))) else (if Nat.blt j 14 then (if Nat.blt j 13 then (hintBucket 0x2247921f4d0c640532021ab060581a3400 0x174a6e05d2956174a5445d294c174a3d45d28f2174a3a45d28e0174a2445d2889174a1f85d287d174a1d05d2835174a0c8613429184d0205d29b8174a5305d28f5174a3c85d28e9174a3945d28e0174a2445d2889174a2145d287e174a1f45d2874174a0d45d283212ca0a45cc825184d0205d294d00045305d28eb00033a45d28e700033985d28e100033805d288b174a21c5d287f00031f800147d174a1ec5d287500051d05d282b00040a4613427000409861341f15ca06c533c13174a03c61340980080205d29b8174a5585d295500045505d294c174a3d45d28e9174a3985d28e0174a2545d2885174a1f85d287d174a1d04b2835184d0205d29b8174a5585d295500045505d294c174a3d45d28e9174a3985d28e0174a2545d2885174a1f85d287d174a1d04b2835184d0205d29b980666e05d2957806555800115580645505d2953174a53400054c174a3dc000cf5174a3cc5d28eb00033a45d28e700033985d28e100033805d289780582545d2893174a22c5d288700022145d287f00031fa01407d174a1ec5d2875803a1d061343780330d4613433174a0ae018c29184d09e018826184d07c57281b14cf04c5d280f184d026001c08174a6e05d294c174a3c85d28e6174a3805d2895174a1f45d2874184d0a861341d184d0205d29b8174a5545d294c174a3c45d28ea174a3a45d28e0174a2545d2889174a1d04b2835184d078613408 i) else (hintBucket 0x1c5b1428871287876342e1112d304a9400 0x174a6e05d2951174a5305d28f1174a3a85d28e0174a2545d287e174a1f45d287412ca0d461342a184d0a4613408174a6e05d2955174a5445d294c174a3d45d28f1174a3945d28e0174a2545d2891174a2285d2889174a1f85d287d174a1d04b283517320c4533c2a14cf0a4533c08184d6e0613551184d5306134f1184d3a86134e0184d25461348a184d2246134740bcd0d461341214cf044533c08174a8905d29c2174a7045d29b8174a5305d2901174a3f45d28f6174a3d45d28ea174a3a601b8e8174a3805d28a1174a2745d2891174a2285d2889806d2205d287e174a1f45d287412ca1045cc83d184d0d8613435184d0a8613429806c0a0613408174a53400114c174a3ac5d28e7174a3840014e0174a22c00108a00032245d2887174a1fc00147e00031f45d287b174a1d4000c7414cf0ac00102a802d0a45d282714cf07c5d281b18cd04c57280f14cf026002808184d6e0613555174a54861354c184d3d86134f517363a46134e015b622461347e14cf1f4533c74184d0d4613432184d078533c12184d0205d29b900046e05d294d00045305d28f700043d8000cf5174a3cc5d28eb00043a8000ce9174a384000ce0174a25c5d2893174a22c00108a000522601a888174a1fc000c7e00051f45d287b174a1d4001474184d0dc001036802c0d45d2833184d0ac00102a80690a461341f15ca06c533c13174a03c61340980090205d2a24174a7085d29c100047005d29be174a5885d295e174a57400115c174a4045d28f5174a3c85d28f100033c05d28ea174a3a60178e8174a3945d28e0174a2845d2895174a2445d2889174a2145d287e174a1f45d287412ca1045d2835174a0c861343100010c061342a184d0a6009c28174a094613408 i)) else (if Nat.blt j 15 then (hintBucket 0x345491260890eac5c36208f0c878468c00 0x5d294d00045305d28eb00043a8000ce9174a39c5d28e100033805d288b174a21c5d287f00031f800147d174a1ec5d287500051d061342b00040aa01dc29174a09c61341f15ca06c533c13174a03c613409800d0205d29b8174a5485d295100045405d294c174a3d85d28f5174a3a45d28e0174a2445d287e174a1f45d287414cf0d844e43514cf0a4533c08184d6e05d2952184d544001150184d5306134f6184d3d46134e9184d38051349114cf22461347e14cf1f4533c74184d0d8613435184d0205d29b980666e05d2957174a54c001152807854601d950174a53400054c174a3de0180f600033d45d28f3174a3ac000ce9174a39c5d28e100033805d2897174a24c000891174a22e01d489174a21c5d287f00031fa014c7d174a1ec5d2875803c1d0613437802a0da007435174a0cc61342b80740a4613427184d07c57281b14cf04c5d280f184d026003008174a8905d29b8174a5485d2951174a5305d2901174a3f45d28f5174a3a85d28e9174a3945d28e0174a2845d289d174a2545d2889174a2145d287e174a1f45d2874184d10461343d184d0d461342a184d0a45d2825184d0205d29b8174a5545d294c174a3d85d28f500043d05d28ea174a3805d288a174a2245d2879174a1d0613435184d074613408174a6e05d2952174a544001150174a5305d28f5174a3a45d28e0174a2445d287e174a1f45d2874114a0d4613429184d0205d29b980716e05d294d80705305d28f700033d45d28f3174a3ac000ce9174a39c5d28e100033805d2897174a24c000891174a22c5d2887174a1fc000c7e80521f45d287b174a1d600ec74184d0de007035184d0cc61342b80370a4613427184d07c57281b14cf04c5d280f184d026002c08 i) else (hintBucket 0x281d1f06c90122400 0x174a6e05d2956174a5545d294c174a3d45d28f1174a3a85d28e9174a3805d2895174a2445d2885174a1f85d287d174a1d04b283517320c461342a184d0a4613408174a7085d29c180707005d29bd174a6e05d2956174a5485d2951807a5405d2901174a3f45d28f6174a3d45d28e9174a3945d28e0174a2845d289d174a2445d2889174a2145d287e174a1f45d2874184d10461343d184d0d844e435184d0a4613425184d0205d29b8174a5305d28f5174a3c45d28ea174a3a45d28e0174a2545d2891174a2145d287e174a1f45d2874184d0d4613431184d0a8613429184d02061354c184d3a46134e0184d1f8533c7d14cf1d061341a14cf048613408 i)))))
def s21Links (i token : Nat) (_ : Nat × List Nat × List (Nat × Nat × Nat)) : Option (Nat × Nat) := hintLink (s21Hints i) token
def s21Cut (i : Nat) := hintCloses s21Mask s21Goal s21Sample.1 s21Cuts (s21Hints i)
def s21Check := dagCheckNode s21Mask s21Goal s21Chart s21Cut 123 s21States #[] s21Links s21Sample s21Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Roots : dagCheckRoots s21Mask s21Goal s21Chart (s21Cut 0) [] (dagRef 123 s21States #[] s21Links 0) s21StockWords 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Block0 : treeBlock 0 32 s21Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Block32 : treeBlock 32 32 s21Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Block64 : treeBlock 64 32 s21Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Block96 : treeBlock 96 27 s21Check = true := by decide +kernel
theorem s21Blocks : treeBlock 0 123 s21Check = true := (@treeBlock_merge 0 64 59 s21Check (@treeBlock_merge 0 32 32 s21Check s21Block0 s21Block32) (@treeBlock_merge 64 32 27 s21Check s21Block64 s21Block96))
theorem s21Known : Known s21Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s0Stock) s1Stock) s6Stock) s7Stock) s8Stock) s9Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Stock : Lower s21Mask s21StockWords s21Goal 9 := by
  refine lowerDag (width := 21) ?_ ?_ ?_ ?_ (by intro k m h; simp at h) ?_ ?_ ?_ ?_ s21Roots s21Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s21StockWords; decide +kernel
  · decide +kernel
  · intro i token s v
    refine hintClosesSound (by unfold Masked; decide +kernel) s21Known ?_ (s21Hints i) token s v
    simp only [s21Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def s22Mask : Nat := 0x1c6ef7
def s22Goal : Nat := 0x44ef1
def s22StockWords : List Nat := [0x37, 0x6c2, 0x6884, 0xc2210, 0x184420]
def s22Fact : Nat × List Nat × Nat × Nat := (s22Mask, s22StockWords, 9, s22Goal)
def s22Cuts : List (Nat × List Nat × Nat × Nat) := [s12Fact, s11Fact, s10Fact, s6Fact, s1Fact, s0Fact]
def s22Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 4, 5, 6, 7, 9, 10, 11, 14, 18, 0, 0, 1, 2, 13, 19, 20, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s22Sample : Nat × Nat := (0x98481a120a0381a0b0102c280a0081828050100002000a048260e06838040e0a02c260a0082826090682402090681c04070081c28060981404050081426040681004040081028000104802120982c020b0a0242807098181a06010182804098001a00008381a0a0102804090981c1a05, 50)
def s22Data : Nat → Nat × Nat := fun i => decodeNode 7 19 0x1261eb0e40c98f4029ef261d18a7a014f4c380326e070e384967093602c51b0ca360146c93302c51a40a74c988192d038718a4db149a62029c404d8a4b00c9e6063703871724cae4965c63502c81698ac0c965662aacc41598800e1c5092ca0c4140cd6818a5032a03870e64d9cb124c92c72c6ae58a9cb12b96348ec40e58c2299b3992c78c4cf0c620b103c31e78632f0ca1e98a3c33472680e807dc98f019346e06e070e1849b3092c60c40c0ca9818f3003503878b18a16c9e2c02b03870824c50496206204066a80cd1298ea03144003c800d108092002a032607b0e0ac9b159312b2686a4b0ab1a956202a66858c78a814819301e64848c707808100341e03e058906c960262a04638298941314086200465208c50100f020280602408020080f80 i
def s22States := dagTrace s22Mask s22StockWords 8 s22Data
def s22Tags := dagTraceTags s22Mask 50 (dagTagBases s22StockWords 0x947603800039c020701ec8410e0783800d0220601ff000f878070003fc01c1 0x294cd0644b982d01968982334d6230b132065d02409222500802b12599b422c 50) 8 s22Data
def s22Hints (i : Nat) : Nat × Nat := let j := i / 8; (if Nat.blt j 8 then (if Nat.blt j 4 then (if Nat.blt j 2 then (if Nat.blt j 1 then (hintBucket 0x2448111fc58e82c69282aaa0ad50020400 0x16ca6e0513152144c5305130f5144c3c85130e6144c3945130e0144c1f8513079144c1d02f30290c4f07827081d144c048313c118003040313c0816ca6e051314c144c3c85130e6144c380513095144c24851308a144c1f8513079144c1d0513029144c0982f301d113304827081117d00205b29b8184f548613d4c184f394613ce0184f254613c85184f1d0313c29173307444cc0816ca530533ce6144f380513c89144f218513c7a14cf1e4513c741733048513c0d17c80205b29b8144c54851314c144c3d45130f2144c3a85130e5144c3802f308917331f851307916481d0533032144f0a851302980030a0533c1a144c064000c18144c0205131b900016e0513157144c54c000552144c53600314c144c3dc0004f5144c3cc0004f2144c3ae002cea144c39e0024e5144c386001ce0144c25c513093144c22e001889144c21c51307f144c1ec000c79144c1d6001474184f0dc613c33184f0ac000829184f09c613c1f800407800081d144c06c5534138002048000811144c03c613c09000202201e5b980736e201c957806f55a01ad538068546019d4d8061532017cf7805b3d4000cf380593ac000ce70003394000ce180553800008970002254000893000222e013c8a000222400088700021fe00e07e00021f400087b00021d400087480360de00bc3500010ce00ac2b801f0aa005029000109e00381f000106c000813000103c000409800102200001f i) else (hintBucket 0x482f0a1509084303614161007050244800 0x144c8905131c2144c6f45131b816ca588513161000558051315e144c5585b2952144c546004d50144c530513102144c4045ad4f6144c3c45130e00bcc28444cc9609c225400088916ca21451307e00021f600447c16481d0513042144c104513036144c0d6003c34144c06836d419143c04851300816ca5305130e9144c3985130e0144c1d0613c1e09bd074513012184f044613c0816ca6e0513155144c54851314c144c3c85130e6144c3960034e4144c380513085144c1f4513074184f0a8270829184f074513012184f044613c0816ca6e0513152144c5305130f2144c380513085144c1d0273029184f074513012184f044613c0816ca5305130e9144c3985130e0144c1d0633c1e09bd07451301218cf044633c0816ca6e0513155144c54851314c144c38051307e144c1f600287c144c1d0613c2a09bd0a4613c1e184f074513012184f044613c0816ca5305130e6144c3945130e0144c1d051301d144c068513012184f044613c0816ca6e0513152144c5305130f2144c3c45130ea144c3a60020e8144c380513089144c1e45130740bcc0a451301d144c068513012184f044613c08 i)) else (if Nat.blt j 3 then (hintBucket 0x1048931f930b050441a1b9708060285000 0x3ce54c15b93983ce4e50f393803d28790f391d0533c29144f0203ce5b80f4a5583ce5510f395303ce4f50f4a3943ce4e00f392583ce49580162503ce48615ca214000c840f391d05130350f3904853301180100405130080f396e60075b80f3955e0071560f3954e006d510f3953600654c0f393de0060f50f393cc3ce4eb0f3939c000ce50f39386005ce00f3925c0008950f3924c3ce48b00022243ce4870f391fe00547e00021f43ce47b0f391d4000874144c0dc000435144c0cc51301f800f0783ce41b184f04c613c0f144c02400040816ca6e05b295516ca5305b28f616ca3d45b28e916ca3985b28e016ca2545b288a16ca22600488816ca1f85b287d16ca1d0492835144c07851301d000307051300816ca5305b28e916ca3805b288a16ca2245b287d16ca1e85b2874124a0a45b281214cf044000c1014cf0205331b814cc55853315114cc5303130f516b53a85330e516493805b289614cc25400149416ca21853308580122105b287a14cc1d03f283614cc0d453302a14cc0a60040280fca0685330080fb95303f28ea0fb93943ee4e00fb92243f28790fb91d05330290fb90685330190003060533008144c6e0513156144c54451314c144c3d45130e6144c394000ce4144c380513096144c254513086144c2145130740bcc0d45108290f390483ce41180100403ce408 i) else (hintBucket 0x123310158788e3839121812078781e3c00 0x3d294c0f4a3805728890f4a1f83d287d0f4a1d0513029144c0785130080f396e03ce5520f4a5460079500f395305728f10f393a43ce4e015b92543ce4890f391f83ce47d0f391d0513029144c0785130080f4a6e03d294c0f4a3c85728f100033c03d28e015ca2543d289210ca2243d287e0f4a1f43d2874124a0a451301e144c0203ce5b80f395303ce4ea0f393a43ce4e015b92543ce48a0f392243ce47e0f391f43ce474144c0a451301e144c0203d294c0f4a3805728890f4a1f83d287d0f4a1d05b2829144c0785130080f396e03d29560f395560069540f395303ce4f515ca3943ce4e00f3925456e4890f391f83ce47d0f391d0513035144c0a85b2829144c0785130080f396e056e5520f395443ce54c15ca3943ce4e00f3925456e4890f391f83ce47d80161f03ce474144c0d451301e144c0203ce5b80f395483ce54c15ca3d83d28ea0f393943ce4e00f392543ce4920f3922456e47d0f391d03ce432144c0a4513008 i))) else (if Nat.blt j 6 then (if Nat.blt j 5 then (hintBucket 0x1e358818c80a63446181d070cc78489000 0x144c6e0513151144c5305130f1144c38051307e144c1f600947c144c1d02f30350c4f0785130120c4f0460084100c4f02051314c144c3945130e0144c2145130740bcc0a45d281e174a0205131b8144c54451314c144c3c45130e5144c380513096144c256009494144c1e85130740bcc0d45d282a144c0485d2811174a0205131b8144c54851314c144c3945130e0144c248513085144c1d0513035144c0c82f302916ca04832f808184f6e0613d51184f530613cf1184f380613c96184f244613c740c4f0d45b282916ca0445b2808144f530513ce5144f380533c85144f1d05b28120cbe0205131b8144c54451314c144c3c45130e00bcc2545b287e0cbe1d0513c36144c0d6008434144f09851301d14cf068513008144c6e600a9b8144c55c513153802954451314d80285305130f7144c3cc0010f1144c386009ce0144c25e009895144c24c51308b144c21c51307f80241f451307b144c1d6008c74184f0dc000835184f0cc613c2b184f09c613c1f802207851301b0cbe04e008012000204451300f184f024000808 i) else (hintBucket 0x263b891b888ba90391a160e078781e3c00 0x16b26e05ae55516ca5485ac94c16b23a85ac8e916b23805ac89616b22545ac88a16b22245ac87e16b21f45ac874144c0d83ce435144c0a8513029144c02051314c144c38050f489144c1f8633c7d18cf1d051301e18cf038513008144c6e051314c144c3a85130e9802d3a05130e0143d254613c8a184f22451307e184f1f4613c74144c0a8513029144c078613c0e144c020513224144c7085131be144c6f600b9bc144c6e0513162144c57851315d802c57051314c144c4045130f515ca3c45130e90f393945130e00bcc284613c9516ca244613c8a184f224513085144c1f8613c7d184f1d0513042144c10451303e144c0983ce425144c07851301a184f048613c0e144c0205131b8144c5305130f2144c3985130e0144c22451307d144c1d0613c2a184f074513012184f044613c08144c6e051314c144c3985130e0144c22451307e144c1f4513074184f0a8613c1e0bc0074513012184f044613c08144c6e0513155144c5305130f1144c3a85130e9144c380513095144c1f45130740bcc0d4613c1e144c048613c11184f0205131b8144c55451314c144c3c45b28e60f393945130e0144c254513089144c1d02f3035144c098513012184f044613c08 i)) else (if Nat.blt j 7 then (hintBucket 0x4643941cc70ca445420220a0e8984e9c00 0x144c8905131b8144c588513161801c5805b295d144c5585131558037550492951144c5305b290115ca3f44928f510ca3c45130e5144c3805728a1144c2785b289d0002270432895124a244613c8a09c222451307e184f1f4613c74144c0c848d831144c0a8513029144c078613c12144c0204929b816ca548492951000454049294c124a3c45b28e9124a380492896124a25449288a15ca224001888124a1f849287d124a1d0513035144c0a8513029144c0204929b8124a5304928f2124a3c4000cf0124a380492895124a248492889124a21849287e124a1f4492874144c0204929b8124a5585b2955000455049294c16ca3d44928e5124a380572895124a248492889124a21849287e124a1f4492874124a0a4513008124a6e05b2952124a5304928f6124a3a85b28e5124a380492895124a248572889124a21849287e124a1f4492874144c074513008124a6e049295216ca54449294c16ca3c44928e016ca254492889124a1d0613c08124a6e049295616ca54449294c16ca3d44928f2124a3a84928e5124a38049289616ca254001494124a2184928850003210492874144c0a4533011144c0204929b980356e04929578034558492953000454449294d80335304928f700053d44928f3124a3ac4928e700033944928e180323804928970002254492893000224849288b8031228000889124a21c49287f80301f800087d124a1ec49287500021d051302b00010a4492827144c07c43281b184f04c49280f144c024000408 i) else (hintBucket 0x1037851a860bc6c430420850f158224400 0x5b294c16ca3805b288616ca1d05b282916ca048513c11144f0205b28e016ca1e85b287416ca0445f200816ca5305b28e016ca2285b2889803d2205b287a16ca1e45b287416ca07432f8120f390445f200816ca536010d4c16ca3ac5b28e780423980010e516ca3860100e016ca22c5b288716ca1fe00fc7e16ca1ee00f87916ca1d600f07416ca0ac001429144f09c513c1f802107a00581d16ca06e00e813000103c513c0980030205b28e400010305b296016ca54200e8a0000324000041816ca6e60139b816ca55e01355616ca54c00195116ca536012d4c16ca3de0128f516ca3cc5b28eb80493a85b28e780483945b28e180463805b28978044258000c95803b2505b289316ca22c5b28870003218000c8500032105b287500031d051303780300d4513033144c0ae00802a80150a45b2827803907c00041b144c04e00441115ca03c51300980020205131b8124a5545b2952144c5304328f1144c38043289515ca224513086144c1f8613c7d184f1d0492835144c0c851301e184f048513008 i)))) else (if Nat.blt j 12 then (if Nat.blt j 10 then (if Nat.blt j 9 then (hintBucket 0x2e278c10ca85c2c23140c8505060102000 0x16ca6e05b295216ca5305b28f616ca3d6011cf416ca3a85b28e516ca3805b289616ca2545b288a16ca22600f08816ca1e85b287900031e05b2874124a0a432f81e0f3907459241116480205b294c16ca3a85b28e916ca3805b288916ca1f85b287916ca1d049282914cf078533c1d14cf0205b29b816ca5305b28f216ca3c60114f016ca3a85b28e916ca3945b28e016ca2445b288916ca2145b287e16ca1e45b287416ca0d4492829144f094513c1e0f39074513c0816ca5305b28e916ca3985b28e016ca2285b288516ca1d0513c2a0f390a4533c1d144f0205b294c16ca3805b288916ca1f85b287916ca1d05b2829144f078513c1d144f0205b28e016ca1f45b287416ca074513c0816ca5305b28e916ca3985b28e016ca1e85b287980411e05b287416ca0a45b281d16ca068513c0816ca5305b28e516ca3805b288516ca1d05b282916ca0485ccc08 i) else (hintBucket 0x28340d16c58a0543b20158e07490162c00 0x16ca6e05b295216ca54400195016ca5305b28f616ca3c45b28e916ca3805b289216ca244000c9016ca2245b288616ca1d05130360f390d451302914cc04451300816ca6e05b294c16ca3c45b28e016ca2485b289100032405b288a16ca1d03d2835144c0a4533011144c0205b294c16ca3a85b28e980413a05b28e016ca2245b287d16ca1d049282916b507451380816ca6e05b295616ca55400195416ca5305b28f516ca3985b28e5804c3905b28e016ca2585b289580402505b288a16ca2145b2874124a0d45b282916ca098533011144c0205b29b816ca5485b295116ca5305b28e516ca3805b288616ca214000c8416ca1d05b283516ca0c82f302a0f390a43130110bcc0205b29b816ca5445b294c16ca3c45b28e016ca2585b2895803f2505b287a16ca1d049283516ca0785ad41117330205b29b816ca5545b294c16ca3d85b28f5803e3d05b28e016ca2585b289516ca1e85b287900021e05b2874124a0d453301d16ca048513011144c0205b294c16ca3985b28e016ca2185b287e16ca1f600f47c16ca1d049281d16b50445d2008 i)) else (if Nat.blt j 11 then (hintBucket 0x2444aa17c58a834471a1d0d0b458448800 0x5b29b816ca5485b294c16ca3d85b28ea16ca3a40018e816ca3805b289516ca2485b288916ca1f45b287a16ca1d049282916ca0745b281a144c0205b29b900016e05b295716ca54c000d5216ca53601614c16ca3dc000cf616ca3cc5b28eb80573a85b28e700063945b28e180563805b289700022545b289300022485b288b00022245b288716ca1fe01407e00021f45b287b16ca1d400087415ca0dc513033144c0ae00c829144c09c51301f802307a005c1d16ca06c5f401316ca03c51300980050205b29b816ca5305b28f216ca3985b28e016ca2545b287d16ca1d0613c2a184f074613c0816ca6e05b295516ca5305b28f116ca3a85b28e916ca3805b289516ca2245b2874124a0d4613c1e184f0205b29b816ca5545b294c16ca3c45b28e616ca3945b28e016ca2545b287d16ca1d049283516ca098613c0816ca6e05b295116ca5305b28f116ca3805b288a16ca22600fc8816ca1f85b287416ca0d4313c1e0c4f0205b29b816ca5485b294c16ca3c85b28e516ca3805b288516ca1d049282916ca04844cc0816ca6e60151b816ca55c5b295300055445b294d80535305b28f716ca3cc0010f116ca3860148e016ca25e01449516ca24c5b288b80492245b288716ca1fc5b287b16ca1d6014074184f0de00c435184f0cc613c2b16ca09c613c1f80220785b281b113304c57280f184f026001008 i) else (hintBucket 0x284f9023c98f8a453281fa107890183000 0x5b29b816ca5545b295216ca5305b28f616ca3c45b28ea16ca3a45b28e016ca2585b289516ca2245b287e16ca1f6010c7c16ca1d05130360f390d4513029144c0205b29b816ca5305b28ea16ca3945b28e016ca2545b288a16ca2245b287e16ca1f601087c16ca1d05b2835144c0a8513029144c0205b29b816ca5545b295216ca5305b28e616ca394000ce416ca3805b289516ca2245b288616ca1f85b287d80401f05b287416ca0d45b282916ca09851300816ca6e60179b816ca55c5b2953805d54800115116ca53601714c16ca3ae0168ea16ca39c000ce516ca384000ce016ca25c00089516ca24c5b288b805122800088916ca21c5b287f00031f800087d803b1f05b287b16ca1d400087416ca0dc001435144c0cc51302b80260aa00602916ca09c51301f15ca06c313c1316ca03c51300980060205b29b816ca5485b295100045405b294c16ca3c85b28f116ca3805b289516ca2285b2889803f2205b287e16ca1f45b287416ca0d451301e144c07600941c144c0205b2a2416ca7085b29be16ca6f40019bc16ca6e05b296216ca5745b294c16ca4085b2901805a4005b28e616ca3945b28e016ca2845b289616ca25601249416ca2445b288a16ca2245b287e16ca1f45b2874124a10451303515ca0c451302a144c0a600902816b507451300816ca6e05b295616ca5305b28f216ca3985b28e500063905b28e016ca2545b289216ca2285b288916ca1f45b2874144c0a83ce429144c07451300816ca6e05b295516ca5305b28e016ca2545b288916ca2185b287d16ca1d03d2835144c074513008 i))) else (if Nat.blt j 14 then (if Nat.blt j 13 then (hintBucket 0x225592264d0fe406f202fab0d098428400 0x16ca6e05b295616ca5445b294c16ca3c45b28e916ca3805b289516ca2485b288916ca1f85b287d16ca1d05b283516ca0c8513029144c0205b29b816ca5305b28f116ca3a45b28e516ca3805b289516ca2485b288916ca2145b287e16ca1f45b287416ca0d45b2832124a0a45ac825144c0205b294d00045305b28eb16ca39c5b28e100063805b288b00022245b288700022185b287f00061f800087d16ca1ec5b287500021d05b282b00040a4513027000409851301f15ca06c613c1316ca03c51300980080205b29b816ca5585b295500045505b294c16ca3d45b28e516ca3805b289516ca2245b288616ca1f85b287d16ca1d0492835144c0205b29b816ca5585b295500045505b294c16ca3d45b28e516ca3805b289516ca2245b288616ca1f85b287d16ca1d0492835144c0205b29b980666e05b2957806555800115580645505b295316ca53400054c16ca3de0170f516ca3cc5b28eb16ca39c000ce516ca3860158e016ca25c00089516ca24c5b288b00022245b288700022185b287f804b1f800087d16ca1ec5b287500021d051303780330d451303316ca0ae018c29144c09e018826144c07c57281b184f04c5b280f144c026001c0816ca6e05b295616ca5545b294c16ca3d45b28ea16ca3945b28e016ca2545b288a16ca2245b287e16ca1f601147c16ca1d0492835144c0a8513029144c0205b2a2416ca6e05b296116ca5785b295d80605705b295616ca5545b295116ca5305b28f216ca3c45b28ea16ca3945b28e016ca2845b289d16ca2545b289116ca2285b288916ca1f85b287d80441f05b287416ca10451303d124a0d4513031144c0a83ce429144c074513008 i) else (hintBucket 0x28580e28871287876342e1112d304a9400 0x16ca6e05b295516ca5445b294c16ca3d45b28f116ca3945b28e016ca2545b289116ca2285b288916ca1f85b287d16ca1d049283516b20c451302a144c0a451300816ca6e05b295116ca5305b28f116ca3a85b28e016ca2545b287e16ca1f45b2874124a0d4613c2a184f0a4613c08144c6e0513151144c5305130f1144c3a85130e0144c2545130740bcc0d4613c2a09bd0a4513012184f044613c0816ca8905b29c216ca7045b29b816ca5305b290116ca3f45b28f116ca3a85b28e9806e3a05b28e016ca2845b289d16ca2585b289516ca2285b2889806d2205b287e16ca1f45b2874124a1045ac83d144c0d8513035144c0a8513029806c0a051300816ca53400114c16ca3ac5b28e716ca3840018e016ca22c00108a00022245b288716ca1fc00187e00021f45b287b16ca1d4000874144c0ac00102a802d0a45b2827144c07c57281b18cf04c5b280f144c026002808144c6e051315516ca54851314c16b63a45130e0184f25826f49515b622451307e184f1f4613c74144c0d4513032144c078613c12144c0205b29b900046e05b294d00045305b28f716ca3cc5b28eb00043a80018e9806a3a05b28e100063805b2897000425800089516ca24c5b288b000422800088916ca1fc00187e00021f45b287b16ca1d4000874144c0dc001036802c0d45b2833144c0ac00102a80690a451301f15ca06c613c1316ca03c51300980090205b2a2416ca7085b29c100047005b29be16ca5885b295e16ca57400115c16ca4045b28f516ca3c45b28e916ca3945b28e016ca2845b289516ca2485b289100022405b288a16ca22601488816ca2145b287e16ca1f45b2874124a1045b283516ca0c851303100010c051302a144c0a6009c2816ca094513008 i)) else (if Nat.blt j 15 then (hintBucket 0x345491260890eac5c36208f0c878468c00 0x5b294d00045305b28eb16ca39c5b28e100063805b288b000422800088916ca21c5b287f00061f800087d16ca1ec5b287500021d051302b00040aa01dc2916ca09c51301f15ca06c613c1316ca03c513009800d0205b29b816ca5485b295100045405b294c16ca3c45b28e016ca2585b289516ca2245b287e16ca1f45b2874144c0d83ce435144c0a4513008144c6e05b2952144c544001150144c5305130f1144c3a45130e0184f258270895184f22451307e184f1f4613c74144c0d8513035144c0205b29b980666e05b295716ca54c001152807854601d95016ca53400054c16ca3dc5b28f300033c45b28eb80753a45b28e716ca3860160e016ca25e01509600022545b289316ca22c00088916ca21c5b287f804e1f800087d16ca1ec5b287500021d0513037802a0da00743516ca0cc51302b80740a4513027144c07c57281b184f04c5b280f144c02600300816ca8905b29b816ca5485b295116ca5305b290116ca3f45b28f516ca3a45b28e516ca3805b28a116ca2745b289516ca2285b288916ca2145b287e16ca1f45b2874144c10451303d144c0d451302a144c0a45b2825144c0205b29b816ca5305b28f616ca3d40010f416ca3985b28e016ca2545b288a16ca2245b287d16ca1d0513035144c07451300816ca6e05b295216ca54400115016ca5305b28f116ca3805b289516ca2245b287e16ca1f45b28740f4a0d4513029144c0205b29b980716e05b294d80705305b28f716ca3cc000cf116ca3ac5b28e716ca386015ce016ca25c00089516ca24c5b288b00022245b288716ca1fe01347e00021f45b287b16ca1d4000874144c0de007035144c0cc51302b80370a4513027144c07c57281b184f04c5b280f144c026002c08 i) else (hintBucket 0x281d1f06c90122400 0x16ca6e05b295616ca5545b294c16ca3d45b28f116ca3945b28e016ca2545b289116ca2285b288916ca1f85b287d16ca1d049283516b20c451302a144c0a451300816ca7085b29c180707005b29bd16ca6e05b295616ca5485b2951807a5405b290116ca3f45b28f116ca3a45b28e516ca3805b28a116ca2745b289616ca2545b288916ca2145b287e16ca1f45b2874144c10451303d144c0d83ce435144c0a4513025144c0205b29b816ca5305b28f516ca3c45b28e516ca3805b289516ca2445b288a16ca2245b287e16ca1f45b2874144c0d4513031144c0a8513029144c02051314c144c38050f489144c1f8613c7d184f1d051301e184f038513008 i)))))
def s22Links (i token : Nat) (_ : Nat × List Nat × List (Nat × Nat × Nat)) : Option (Nat × Nat) := hintLink (s22Hints i) token
def s22Cut (i : Nat) := hintCloses s22Mask s22Goal s22Sample.1 s22Cuts (s22Hints i)
def s22Check := dagCheckNode s22Mask s22Goal s22Chart s22Cut 123 s22States #[] s22Links s22Sample s22Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Roots : dagCheckRoots s22Mask s22Goal s22Chart (s22Cut 0) [] (dagRef 123 s22States #[] s22Links 0) s22StockWords 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block0 : treeBlock 0 32 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block32 : treeBlock 32 32 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block64 : treeBlock 64 32 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block96 : treeBlock 96 27 s22Check = true := by decide +kernel
theorem s22Blocks : treeBlock 0 123 s22Check = true := (@treeBlock_merge 0 64 59 s22Check (@treeBlock_merge 0 32 32 s22Check s22Block0 s22Block32) (@treeBlock_merge 64 32 27 s22Check s22Block64 s22Block96))
theorem s22Known : Known s22Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s0Stock) s1Stock) s6Stock) s10Stock) s11Stock) s12Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Stock : Lower s22Mask s22StockWords s22Goal 9 := by
  refine lowerDag (width := 21) ?_ ?_ ?_ ?_ (by intro k m h; simp at h) ?_ ?_ ?_ ?_ s22Roots s22Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s22StockWords; decide +kernel
  · decide +kernel
  · intro i token s v
    refine hintClosesSound (by unfold Masked; decide +kernel) s22Known ?_ (s22Hints i) token s v
    simp only [s22Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def s23Mask : Nat := 0x1f877b
def s23Goal : Nat := 0x58679
def s23StockWords : List Nat := [0x3b, 0x742, 0x38108, 0xd0210, 0x1a0420]
def s23Fact : Nat × List Nat × Nat × Nat := (s23Mask, s23StockWords, 7, s23Goal)
def s23Cuts : List (Nat × List Nat × Nat × Nat) := [s10Fact]
def s23Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 3, 4, 5, 6, 9, 10, 15, 16, 18, 0, 0, 1, 8, 17, 19, 20, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s23Sample : Nat × Nat := (0x9848220f0403c280a0401802060a01402000a04826100884010100a03c260a08828100a0082826090402402090a01826050881402050981002040880c10030080c28000884810120084828100983c020f0a02426060881828040a00c2600088001000008402209040142204040102603, 50)
def s23Data : Nat → Nat × Nat := fun i => decodeNode 1 2 0x0 i
def s23States := dagTrace s23Mask s23StockWords 6 s23Data
def s23Tags := dagTraceTags s23Mask 50 (dagTagBases s23StockWords 0x481e1c00000880f070c3c90d981e000e1c2211c07f8000e0400c001ff007cf 0x34bb93a99bf958044448024405a0cc88cc08de2d11b159901a8140245224020 50) 6 s23Data
def s23Hints (i : Nat) : Nat × Nat := let j := i / 8; (hintBucket 0x800 0x107c000417 i)
def s23Links (i token : Nat) (_ : Nat × List Nat × List (Nat × Nat × Nat)) : Option (Nat × Nat) := hintLink (s23Hints i) token
def s23Cut (i : Nat) := hintCloses s23Mask s23Goal s23Sample.1 s23Cuts (s23Hints i)
def s23Check := dagCheckNode s23Mask s23Goal s23Chart s23Cut 0 s23States #[] s23Links s23Sample s23Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Roots : dagCheckRoots s23Mask s23Goal s23Chart (s23Cut 0) [] (dagRef 0 s23States #[] s23Links 0) s23StockWords 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Block0 : treeBlock 0 0 s23Check = true := by decide +kernel
theorem s23Blocks : treeBlock 0 0 s23Check = true := s23Block0
theorem s23Known : Known s23Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s10Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Stock : Lower s23Mask s23StockWords s23Goal 7 := by
  refine lowerDag (width := 21) ?_ ?_ ?_ ?_ (by intro k m h; simp at h) ?_ ?_ ?_ ?_ s23Roots s23Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s23StockWords; decide +kernel
  · decide +kernel
  · intro i token s v
    refine hintClosesSound (by unfold Masked; decide +kernel) s23Known ?_ (s23Hints i) token s v
    simp only [s23Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def s24Mask : Nat := 0x1ff83d
def s24Goal : Nat := 0x5d839
def s24StockWords : List Nat := [0x3d, 0x7804, 0x39008, 0xd2010, 0x1a4020]
def s24Fact : Nat × List Nat × Nat × Nat := (s24Mask, s24StockWords, 7, s24Goal)
def s24Cuts : List (Nat × List Nat × Nat × Nat) := [s11Fact]
def s24Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 3, 4, 5, 11, 12, 14, 15, 16, 18, 0, 0, 2, 13, 17, 19, 20, 2, 2, 2, 2, 2, 2, 2], rfl⟩
def s24Sample : Nat × Nat := (0x98481a120883c280e0682c040b0a01404000a0482610088401a100a03c260e088381a0e01038220c06830040c0a02c2605088140405098101a040101022030100c28000884804120a040260f0683c040f0a030260b0882c28040a00c2600088001a0001040260c0681422040980c1a03, 50)
def s24Data : Nat → Nat × Nat := fun i => decodeNode 1 2 0x0 i
def s24States := dagTrace s24Mask s24StockWords 6 s24Data
def s24Tags := dagTraceTags s24Mask 50 (dagTagBases s24StockWords 0x481e1c000008c0f000e38109081e1c063e2331c07f8000e0400c001ff007cf 0x2cbb93a5b3f96c85524c06456c8089084808844d11b169301a4140244a44020 50) 6 s24Data
def s24Hints (i : Nat) : Nat × Nat := let j := i / 8; (hintBucket 0x800 0x107c00041b i)
def s24Links (i token : Nat) (_ : Nat × List Nat × List (Nat × Nat × Nat)) : Option (Nat × Nat) := hintLink (s24Hints i) token
def s24Cut (i : Nat) := hintCloses s24Mask s24Goal s24Sample.1 s24Cuts (s24Hints i)
def s24Check := dagCheckNode s24Mask s24Goal s24Chart s24Cut 0 s24States #[] s24Links s24Sample s24Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Roots : dagCheckRoots s24Mask s24Goal s24Chart (s24Cut 0) [] (dagRef 0 s24States #[] s24Links 0) s24StockWords 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Block0 : treeBlock 0 0 s24Check = true := by decide +kernel
theorem s24Blocks : treeBlock 0 0 s24Check = true := s24Block0
theorem s24Known : Known s24Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s11Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Stock : Lower s24Mask s24StockWords s24Goal 7 := by
  refine lowerDag (width := 21) ?_ ?_ ?_ ?_ (by intro k m h; simp at h) ?_ ?_ ?_ ?_ s24Roots s24Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s24StockWords; decide +kernel
  · decide +kernel
  · intro i token s v
    refine hintClosesSound (by unfold Masked; decide +kernel) s24Known ?_ (s24Hints i) token s v
    simp only [s24Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def s25Mask : Nat := 0x1fffc0
def s25Goal : Nat := 0x5dec0
def s25StockWords : List Nat := [0x7c0, 0x7880, 0x39100, 0xd2200, 0x1a4400]
def s25Fact : Nat × List Nat × Nat × Nat := (s25Mask, s25StockWords, 8, s25Goal)
def s25Cuts : List (Nat × List Nat × Nat × Nat) := [s14Fact, s13Fact, s12Fact, s9Fact, s3Fact, s2Fact]
def s25Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 7, 9, 10, 11, 12, 14, 15, 16, 18, 6, 6, 8, 13, 17, 19, 20, 8, 8, 8, 8, 8, 8, 8], rfl⟩
def s25Sample : Nat × Nat := (0x98481a120883c100f0a0381a0b0a02810060a0482610088401a1004040280f09838220e06838220c06830100c0a02c260a08828100a098241a09040241a070401c28060884810120a040260f0683c280c0982c220b0402c28090a01c2606088181a0604038260c0682822090981c2207, 50)
def s25Data : Nat → Nat × Nat := fun i => decodeNode 3 15 0xc38326c58d880f8 i
def s25States := dagTrace s25Mask s25StockWords 7 s25Data
def s25Tags := dagTraceTags s25Mask 50 (dagTagBases s25StockWords 0x280e1c000028c0f800e381010c1f1c003c0100c03f8181e8cc0c001ff007cf 0x2ab9d3a1b7797c452a4d068568c4a54cac18a54410a05020120442044a40820 50) 7 s25Data
def s25Hints (i : Nat) : Nat × Nat := let j := i / 8; (hintBucket 0x4c51241f920b560020400 0x174b6e05d2d51174b5305d2cf6174b3d45d2ce6174b3805d2c91174b2245d2c7e174b1f45d2c74184d0d84af035184d0a46134190c3e0483ce011184d0205d2db8174b5305d2cf6174b3d45d2cea174b3805d2c92174b244000890174b1f85d2c7d174b1d04b2c35184d0a46134190c3e0483ce011184d0205d2db8174b5305d2cf6174b3d45d2cea174b3805d2c95174b2245d2c79174b1d05d2c32184d0c4000430184d0784af01d0c3e0483ce011184d0205d2db980036e05d2d5780025585d2d53174b53400114c174b3de0004f6174b3cc5d2ceb00043a8000ce9174b39c5d2ce100033805d2c9700062545d2c93174b22c5d2c8700022145d2c7f00031f800187d174b1ec5d2c7500061d061343700050d4613433184d0ac00102a00050a45d2c27184d07c61341b00010640014130006048001411174b03c613409000502200001f i)
def s25Links (i token : Nat) (_ : Nat × List Nat × List (Nat × Nat × Nat)) : Option (Nat × Nat) := hintLink (s25Hints i) token
def s25Cut (i : Nat) := hintCloses s25Mask s25Goal s25Sample.1 s25Cuts (s25Hints i)
def s25Check := dagCheckNode s25Mask s25Goal s25Chart s25Cut 4 s25States #[] s25Links s25Sample s25Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Roots : dagCheckRoots s25Mask s25Goal s25Chart (s25Cut 0) [] (dagRef 4 s25States #[] s25Links 0) s25StockWords 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Block0 : treeBlock 0 4 s25Check = true := by decide +kernel
theorem s25Blocks : treeBlock 0 4 s25Check = true := s25Block0
theorem s25Known : Known s25Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s2Stock) s3Stock) s9Stock) s12Stock) s13Stock) s14Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Stock : Lower s25Mask s25StockWords s25Goal 8 := by
  refine lowerDag (width := 21) ?_ ?_ ?_ ?_ (by intro k m h; simp at h) ?_ ?_ ?_ ?_ s25Roots s25Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s25StockWords; decide +kernel
  · decide +kernel
  · intro i token s v
    refine hintClosesSound (by unfold Masked; decide +kernel) s25Known ?_ (s25Hints i) token s v
    simp only [s25Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def s26Mask : Nat := 0x12fdef
def s26Goal : Nat := 0xdce9
def s26StockWords : List Nat := [0x2f, 0x5c2, 0x2000, 0x7884, 0x29108, 0x124420]
def s26Fact : Nat × List Nat × Nat × Nat := (s26Mask, s26StockWords, 10, s26Goal)
def s26Cuts : List (Nat × List Nat × Nat × Nat) := [s21Fact]
def s26Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 3, 5, 6, 7, 10, 11, 12, 14, 15, 0, 0, 1, 2, 8, 13, 17, 20, 1, 1, 1, 1, 1, 1], rfl⟩
def s26Sample : Nat × Nat := (0x883c100f0a0381a0b0102c280a0401802060a014040000800280f088381a0e01038220c06830100c01030280b08828100a008281a070401c04070081c28060881404050081422030400c04030080c28000683c040f0083c280c0882c100b0082c2807088181a06010182803088001a0004000100e00838020c06828040a0881c1a05040141a03, 60)
def s26Data : Nat → Nat × Nat := fun i => decodeNode 1 2 0x0 i
def s26States := dagTrace s26Mask s26StockWords 9 s26Data
def s26Tags := dagTraceTags s26Mask 60 (dagTagBases s26StockWords 0x248e0e0e00001b6c011e001ef01041380ff1e001f01c800000000000000007000ff0001e03800e0000ff001e07 0xa49918191199808c2094c8980c8b0a1846a1444c06435100481000804425432046a2a2603c20962226666220d0 60) 9 s26Data
def s26Hints (i : Nat) : Nat × Nat := let j := i / 8; (hintBucket 0x400 0x43f i)
def s26Links (i token : Nat) (_ : Nat × List Nat × List (Nat × Nat × Nat)) : Option (Nat × Nat) := hintLink (s26Hints i) token
def s26Cut (i : Nat) := hintCloses s26Mask s26Goal s26Sample.1 s26Cuts (s26Hints i)
def s26Check := dagCheckNode s26Mask s26Goal s26Chart s26Cut 0 s26States #[] s26Links s26Sample s26Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Roots : dagCheckRoots s26Mask s26Goal s26Chart (s26Cut 0) [] (dagRef 0 s26States #[] s26Links 0) s26StockWords 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block0 : treeBlock 0 0 s26Check = true := by decide +kernel
theorem s26Blocks : treeBlock 0 0 s26Check = true := s26Block0
theorem s26Known : Known s26Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s21Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Stock : Lower s26Mask s26StockWords s26Goal 10 := by
  refine lowerDag (width := 21) ?_ ?_ ?_ ?_ (by intro k m h; simp at h) ?_ ?_ ?_ ?_ s26Roots s26Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s26StockWords; decide +kernel
  · decide +kernel
  · intro i token s v
    refine hintClosesSound (by unfold Masked; decide +kernel) s26Known ?_ (s26Hints i) token s v
    simp only [s26Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def s27Mask : Nat := 0x1c6ff7
def s27Goal : Nat := 0x44ef1
def s27StockWords : List Nat := [0x37, 0x100, 0x7c2, 0x6884, 0xc2210, 0x184420]
def s27Fact : Nat × List Nat × Nat × Nat := (s27Mask, s27StockWords, 10, s27Goal)
def s27Cuts : List (Nat × List Nat × Nat × Nat) := [s22Fact]
def s27Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 4, 5, 6, 7, 9, 10, 11, 14, 18, 0, 0, 1, 2, 8, 13, 19, 20, 1, 1, 1, 1, 1, 1], rfl⟩
def s27Sample : Nat × Nat := (0x98481a120a0381a0b0102c280a0401802060a0140400008002812098381a0e01038280b09828100a008282609068241009008241a070401c04070081c280609814040500814260406810040400810280004048041200848260b0402c020b0a0242807098181a06010182804098001a0004000100e008381a0a0102804090981c1a05040141004, 60)
def s27Data : Nat → Nat × Nat := fun i => decodeNode 1 2 0x0 i
def s27States := dagTrace s27Mask s27StockWords 9 s27Data
def s27Tags := dagTraceTags s27Mask 60 (dagTagBases s27StockWords 0x248ee00e00001e6c0101e01ee21011380f01e001d01880700fff0003e07800000000000000000e0000ff001e07 0xa49990191139808d00c9909810cc4c58460944c406474032066a22ac03830200448008803030962226666420b0 60) 9 s27Data
def s27Hints (i : Nat) : Nat × Nat := let j := i / 8; (hintBucket 0x400 0x43f i)
def s27Links (i token : Nat) (_ : Nat × List Nat × List (Nat × Nat × Nat)) : Option (Nat × Nat) := hintLink (s27Hints i) token
def s27Cut (i : Nat) := hintCloses s27Mask s27Goal s27Sample.1 s27Cuts (s27Hints i)
def s27Check := dagCheckNode s27Mask s27Goal s27Chart s27Cut 0 s27States #[] s27Links s27Sample s27Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Roots : dagCheckRoots s27Mask s27Goal s27Chart (s27Cut 0) [] (dagRef 0 s27States #[] s27Links 0) s27StockWords 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block0 : treeBlock 0 0 s27Check = true := by decide +kernel
theorem s27Blocks : treeBlock 0 0 s27Check = true := s27Block0
theorem s27Known : Known s27Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s22Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Stock : Lower s27Mask s27StockWords s27Goal 10 := by
  refine lowerDag (width := 21) ?_ ?_ ?_ ?_ (by intro k m h; simp at h) ?_ ?_ ?_ ?_ s27Roots s27Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s27StockWords; decide +kernel
  · decide +kernel
  · intro i token s v
    refine hintClosesSound (by unfold Masked; decide +kernel) s27Known ?_ (s27Hints i) token s v
    simp only [s27Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def s28Mask : Nat := 0x1fffff
def s28Goal : Nat := 0x5def9
def s28StockWords : List Nat := [0x3f, 0x7c2, 0x7884, 0x39108, 0xd2210, 0x1a4420]
def s28Fact : Nat × List Nat × Nat × Nat := (s28Mask, s28StockWords, 11, s28Goal)
def s28Cuts : List (Nat × List Nat × Nat × Nat) := [s27Fact, s26Fact, s25Fact, s24Fact, s23Fact, s22Fact, s21Fact, s20Fact, s19Fact, s18Fact, s17Fact, s16Fact, s15Fact, s14Fact, s13Fact, s12Fact, s11Fact, s10Fact, s9Fact, s8Fact, s7Fact, s6Fact, s5Fact, s4Fact, s3Fact, s2Fact, s1Fact, s0Fact]
def s28Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 3, 4, 5, 6, 7, 9, 10, 11, 12, 14, 15, 1, 2, 8, 13, 17, 19, 20, 1, 1, 1, 1, 1], rfl⟩
def s28Sample : Nat × Nat := (0x98481a120883c100f0a0381a0b0102c280a0401802060a01404000080028120984022100684010100a03c260e088381a0e01038220c06830100c01030280b09828220a04028020a098241a090402402090681c10070101c02070a01826050881404050081426040681004040081022030400c04030080c28000884810120104802120a040260f0683c040f0083c280c0982c220b0402c020b0a02428070981822060681804060a010280309800220006800100001040021004038020e09830020c06828040a0882404090981c22070681410050881010040980c1a03, 98)
def s28Data : Nat → Nat × Nat := fun i => decodeNode 11 24 0x31ac1219ac1201ac127a280131bc0b31ac0b19bc0b19ac0b01bc0b01ac0b7a20017a2bfc194c07014c077a23fc61cbfc19ac0301ac0361c3fc49e4014964004a13fc321bfc1a1bfc021bfc6210017a2be9314bf8014bf87a23e961cbe9314bf4014bf461c3e949e3f24963f14a13e97a23ed61c3ed4963ed49b3e9321be91a1be9021be94a10019283de7a23de6213de4a73de49a3e34a13de7a23df61c3df4a13df4a03de3218016203db31a3db7a2bd2620bd631b3d619abd601abd67a23d24a13d21a1bd2021bd23208017a2bbf4993cd19abcd01abcd7a23bf7a23ca61c3ca6213bf4a1bbf7a23c561c3c549b3c54a13bf61c3c249b3c24963bf195bbf015bbf31480161cbb1194bbb014bbb61c3b161c3b74963b731b3b749b3b161c3b24963b231b3b23153b231b3b13100019283a17a23a16273a16213a17a23a961c3a94a13a96203a149a3a74a13a1320ba16203a4314ba149a3a23103a11a180149a39e19a39e7a2b8c49b39931ab9919b39901ab997a238c62138c321b8c7a239162139149f391496391195391314b8c61c38e49b38e31038c021b8c1a08017a2b6661eb8731ab8701ab877a2366621b667a238361c3836213667a238161c3667a237c61c37c49b37c49637c4a13664a037a321b667a237561f37561c3754a1375320b6632637331bb667a236d62136d61c36d4a136d49636d314b6661c36849b36849636831b36831036601bb6619a8014a03613203611a0361020b619283394a435f7a73394a435d6273394a73394a6b397a235801f3584a633932035331a35300eb5300e3534a5339020b517a434d62634d4a634d026b4d4963394a034b3273397a23464a13464a03473103463263396203431a03431a73397a233e62133e32033f31033e1a63394ac33a32c33a1ac33a015b3918f8017a2adb31ab3501ab357a22db7a233061c3304a133031eb306212db7a232a61c32a4a132a49b32a31eb2a4a12db321adb19a3277a232501f325320adb1a032119a32100832131fadb1a031f7a431a62631a4a631a32031b32031a310adb19a31861f30b61c30b4a130b19431449931149631131b3114a030b49b30b31a30e32130b32030c31b30b3102db7a22f961c2f949b2f93212f931430531b2f961c30049630031b300198b0031a2f91942fe198af93202fa19a2fb1942fa18a2f91a12db49a2f761cadf49aaf4014af461c2df198af231b2df19badf1942ee008aee199adf4a02eb3202eb18aadf4962e131b2e13102e61952e631a2e11942e419b2e119a2e21952e118a2df01badf1a02db31f2dd1a62dc00fadb18f0017a2a7d31aad701aad77a227d7a22d261c2d24a12d231ead262127d7a22cc61c2cc4a12cc49b2cc31eacc4a127d321a7d19a2c97a22c701f2c7320a7d3202c331a2c300e2c331fa7d1a02c17a42bc6262bc4a62bc4a02bd3202bc310a7d19a2ba61f2ad61c2ad4a12ad49b2ad31a2b53212ad1942b34992af4962af31b2af3152af3202ad31b2ad31027d7a229b61c29b4a129b49b29b61c2a44962a431b2a4198aa449a29b3142a231b29b19a2a0198a9b31429c18e29d1a029c18a29b1a127d31429961ca81315296014a9661c281198a9449b28119ba8119a290008a90199a814a028d32028d18aa8149628331b28331528319428819b28331028419528418f28419a28318a28101ba811a027d31f27f1a627e00fa7d18e80161ca61194a79014a7961c26161c27549627531b27549b26161c27049627031b27031527031b26131a26e19ba6161c26b31b26b19aa6161c26649b26631b26631026618ea6149626231526219526218a26118a00192822d7a222d32425d62722d62122d7a225861c2584a125862022d31e2564a024f49a24f18e2533182524a025049a2501a424f4a722d49a24d4a122d7a224761c2474a124731e24849b2474a022d320a2d6202434a0243314a2d49a24031a24031022d1a0a2d62023c4a023c19aa2d4aa2394a423918fa2d6202354a02351a023518f22d6202314a02311a023118ea2d49a22e31a22e18a22d02180101a22b7a29e931aa2719aa2701b2277a21e90142257a221f61c21f31f21f61c22018ea2031e21f6211e901421d7a221761c21719f21761c21818f21819e2174a11e94a02153219e97a22116212114962113149e961c20c49b20c19820d31b20c3101e962020a1a19e97a220461c2044a1204314a0431020419a9e918f9e97a21fa6211fa31e1ff4a11fa4a01fd3101fa31a1fb1a11fa18f1e97a21f131e1f76211f14a11f13201f43101f149a1f21a11f118e9e961c1ea1981ee49b1ea31b1ea18e9ea18a1ea18a1e90208017a298761e9e431a9e419a9e47a21876219877a21df61c1df31f1df6211877a21dd61c1877a21d861c1d849b1d84961d84a118749e1d67a21cf6211cf61e9cf6201d101a1d161c1cf4a11cf49b1874a01cd3219877a21ca4a11ca3209877a21c46211c44a11c44961c40151c431498761c1c049b1c031b1c03101876201be1a198701a1bc7a21b761c1b749b1b73149b73101b71a098719b9874a61b23261b21a61b218f9877a21a66211a64a11a63209a63101a631a1ab1a11a661c1a731b1a718a1a71a01a618f1877a219131e1a362119161c1914a119149b19132099131899132019c31019149a19a1a119101419861c19249619231519219299219a19318a1921a019118e98761c18849b18849618831b18831518819a98818e98818a18818a18701a8017a28ee49918231a98219a9827a20ee7a217f61c17f6210ee4a18ee7a217961c17949b17919f1794a10ee61e1777a217062117061e97062017201a17261c1704a117049a8ee61c16d49b16d4960ee4a016b3218ee01a1697a216649a9664961663208ee3158ee61c15f49b15f31b15f31495f31015f3100ee62015d1a18ee7a21596211593101591a08ee7a215162115161c1514a115132095131015101b15119a8ee4a614d32614d1a614d18f8ee7a213862113831e1494a113849a9384961383209383129384a014331013831a1411a113801413f61c13931493931013918c93931a13a18a1391a013818f0ee7a212c62112c4a112c32092c31012c49a1311a112c61c12d49b12d18a12d1a012c18e8ee61c12649b12631b12619a92618a12618a0ee61c8ef19492201492261c0ef49b8ef61c11f4960ef31b8ef49611b31011b3100ef19b8ef61c11731011719a8ef18f8ef49611318a11318a0ef01b8ef61c10e49610e18a10e01a8ef0158ef3201091a01090201090098ef61c0ff3100ff19a8ff18a0ff01b0ff49610018a10000410001a0ff0090ef61c0f54960f519a8f518a0f501b0f54960f63100f60040f601a0f50088ef4960f03100f00148f00040f00040ef01a0ee0148014a00eb1a08eb9280a87a70a86270a84a00e74a70a84a60a87a20e16210e14a00e24960e149a0a84a00df3270a83260dd1a78a849a0db1a68a849a0d91a08a89280d34a70d34a68d34960d31a60d318e8a87a20c76210c74a10c73208c74a00cd3100c731a0cb1a10c731a0c918a0c81a00c718e0a83140c518a0a86200be4a00be0088be49a0bf31a0bf0080be0270a87a20a96210a94a10a961c0b83100b83140a931a0b61a10a93140b40208a90200b20088a961c0ac49b0ac31b0ac19a8ac18a0ac0080a918e0aa0040a90200a800f8014a08a53200a59280577a70576270574a78574a685749a85749605762009d3270573260577a209449a09961c0944a109432089431489431009432005792808f4a688f49608f32708f31505762008b32088b18f08b1a70579280854a70854a68854960853260851950577a20796210794a107932087932007f31007949a07d1a107919a07b18a07a1a00791940576200714a007118f07100f07149a07231a07200e0710270577a205c62105c4a105c32085c31005c61c06749606719a86718a06719a05c49a06502105c1a006300f05c61c05d49b05d31b05d19a85d18a05d00e05c01a05749a0583140591a005801505700980161c80219485301485361c00261c04f49604f31b04f49b00261c04a49604a31b04a31504a31b00231a04819b80261c04531b04519a80261c04049b04031b04031004018e80249603c31503c19503c18a00249a03a01b80261c03549b03518e83518a03501a80261c02d49b02d49602d31b02d19a82d18e82d18a02d01480261e02b3200281a002802002800980261c01949b01931b01961e02319a81931a02118a01919401f01b01949601a19501a19401b00401a01a01900900261c00a49b00a31b00a61e01419a80a19a01218a00a31401001b00a49600b31500b01400c00400b01a00a00880249600331500319500301480300880300400300400200400101f800 i
def s28States := dagTrace s28Mask s28StockWords 10 s28Data
def s28Tags := dagTraceTags s28Mask 98 (dagTagBases s28StockWords 0x9201e0f007800000000330c3001f0003c01e0f802083030c3003e1e00000783f0010cc00c38007fc03c000007d000f0c001c0000fff8000000fc003f0000e0000001fff00000fc003f 0xa927391c80e44631cf3c08b2b100a5223211800620a2828a3308149462420630061052097118421a81284c4230030a0d2110c840433508a942300174050096008844c66631841035500 98) 10 s28Data
def s28Hints (i : Nat) : Nat × Nat := let j := i / 8; (if Nat.blt j 65 then (if Nat.blt j 32 then (if Nat.blt j 16 then (if Nat.blt j 8 then (if Nat.blt j 4 then (if Nat.blt j 2 then (if Nat.blt j 1 then (hintBucket 0x2a7f18398a9a264b87a3dbd0f9e8020400 0xb7de242f7a6e0c1f55e307d558c1f54c307d3f8c1f4e0307d284c1f49e307d254c1f492307d228c1f489307d1f8c1f474307d0d4c1f43228fd0a4bf8c1d2b7d034bf8c082df7890bde9b82b7d5786df5521b7d5306df5011b7d3f86df4f51b7d3c86df4e61b7d3806df4a11b7d2786df4961b7d2286df47e1b7d1f46df4741b7d0d46df4321b7d0786df4192d7e044bb58082df7890bde9b828ed578a3b55228ed530a3b50128ed3f8a3b4f528ed3c8a3b4ea28ed380adb49e307d258a3f48a306d1f8a3b47928ed1d0a3b4352d7e0a45db41926f1020b7de242f7a6e0bc01522d7e544c1f54c2f003f8bc00f22d7e398bc00e02f00284bc009e2f00254bc00922d7e228c3b07e2f001d0bc00412f000f8bc00362f000a4bc00262fe3078937c121fe9044bc0008307d894000624307d70cc1f5bf307d6e40005b8307d58cc1f55f0003578c1f557307d54c004552307d53600214c307d40c000901307d3fc0008fe307d3dc0008f5307d3cc0008f2307d3ae001cea307d39cc1f4e10007380c1f4a30001284c1f49f0001278c1f4970004258c1f493307d22e00188a307d21cc1f47f00071f800187d307d1ecc1f47500061d0c1f4432d7e0fcc1f43700110d4b5f83300110c8b5f82b80050a4b5f8272d7e07cadf41b0002064b5f813000604a001011307d03cb5f80980030200006250001890000dc300036fc000dbe80556e60149b8000258c000961000257c00095e000755e013956000254c001d4d000753000050300014040004ff00013f80018f780493d80004f300063ac001cea00063a40004e700063840018e0000328c000c9f804725e011095001524c00088b000221c00088500061fc00187e803f1f400047b00151d600ec74000310c000c3f80390de00d03500110cc001c2b00070aa00b029000209c00041f000106c000419802704e006012800904400440f00110260008088411896102a24000770e0fedc200026fc001db900076e000196383e858800055f000655c001d560006554000553000653400194c83dd40e0f450100153fc0008f700023cc0008f100063ac0018ea83be3a40004e700153860ec0e083a028e0e2ca1001127c001c97000725a0d9495000224c00048b000121c00048583381fe0b687e827c1f400447b00111d6098074822c10e07a04100030fc001c3700070da06183500020cc00182b00060aa03b429000109e029c1f000306e015813000303c000c09800102200003f i) else (hintBucket 0x225e8f2b8494a48935434bb0b8c82a5400 0x2df76e0c1f555307d548c1f54c307d3c8c1f4e5307d380c1f495307d248c1f48a307d224c1f47e307d1d0adf4252cf1048c1f40d2081020b7ddb8307d548c1f54c307d3c8c1f4e0307d254c1f492307d224c1f486307d1e8c1f47430ec094b3c412307d034c3b0082df7530c1f4e030e021882047430e00a4c3802630e0078c3b01230e0020b7ddb8307d530c380f22081380c3809530e0248c3808a30ec1f8c3807430e00d4c3803230e00a8c38029800c0a0c3801a24df0487fa41130e0020c1f5b900016e0c1f557307d54c000d52307d53600394c307d3dc0008f5307d3cc0008f2307d3ae0034ea307d39cc1f4e10007380c1f4970001254c1f4930001248c1f48b307d21c000486307d1fc001c7e00061f4c1f47b307d1d4001874307d0dcc380331afd0acafec27306107cadf41b0002064c380130001048c1f40f0001034c38009800b02091822500018909181c324606fc000dbe24606e6005db8246058c000961246057c00095e246055e005956246054c91814d000753091810300014049180ff00013f89180f780153d89180f324603ac001cea00063a49180e724603840018e0246028c91809f246025e004c95246024c91808b246021c00088524601fc00047e24601ec00047924601d6004474246010cc1f43f00030f8c1f437800f0d8004435800a0d0918033307d0ac004429307d09cc1f41f307d06c000419307d0240044082df7890bde9b8307d584c1f55e307d554c1f552307d530c1f4fe307d3c8c1f4e5307d380c1f4a1307d278c1f496307d228c1f489307d1e8c1f474307d0d4c1f4322b7d094b5f81d26f1048a3b4112f00020b7de242f7a6e0c1f55e307d548c1f54c307d3f8c1f4f2307d380c1f4a1307d278c1f496307d228c1f489307d1f8c1f474307d0d4c1f43230ec0949bc41228ed044c3b008 i)) else (if Nat.blt j 3 then (hintBucket 0x2c499320078e25c5a20251c0b8803c7800 0xb7de2424606f89181b8246057891814c24604049180fe24603d89180f524603a89180e02460244bd807e24601e491807424600f8c1f435307d0a8c1f42980100a0c1f419307d020b7de2424606f89181b8246057891814c24604049180fe24603d89180f524603a89180e0246024491807924601d091803e307d0c4c1f42a307d074c1f40824606e091815224605309180f224603a89180e9246038091848a246021491807924601d09180322b7d0a4adf4192b7d020b7de2424606f89181bd80146f09181b8246058491815e246054891814c24604049180fe24603c89180ea24603a49180e0246122891808524601e491807424600f86df4291b7d0646df4082df76e0bd814c2f603c8bd80e62f60380bd80952f60248bd808a2f601f8bd80742f600c8bd801e2f0007600301c2860044bc00082df78909181b82460578918152246053091810124603f89180f624603a89180e0246028491809e2460258bd8095801225091808a24601f891807d24601d091803e2d7e0d8bde83524600a8bc0029800b0a0bc001d2f00034bc00082df76e0c1f552307d530c1f4f2307d3a4c1f4e0307d254c1f492307d228c1f489307d1e8c1f4742b59094b3c412307d034c3b0082df7890c1f5be307d6e0c1f562307d578c1f54c307d404c1f4fe307d3d8c1f4ea307d3a60040e8307d394c1f4e0307d284c1f49e307d248c1f48a307d224c1f485307d1f8c1f47d307d1d09180311afd0a4c184252b7d064b3c412307d034918008 i) else (hintBucket 0x3c5c1129c7930248f243eaa14dd8306000 0x2df7890bdf5be2f7d6e0bdf5622f7d578bdf54c2f7d404bdf4fe2f7d3c8bdf4ea2f7d3a4bdf4e52f7d380bdf4a12f7d278bdf4962f7d228bdf489801f220bdf4852f7d1f8bdf47d2f7d1d081a0311b7d0a4bda8252e70078bdf4192afd03481a0082df76e0bdf5552f7d548bdf54c2f7d3c8bdf4e92f7d380bdf4952f7d248bdf48a2f7d224bdf47a2f7d1d092042a2f7d094abf40d2481020b7ddb82f7d548bdf54c2f7d3c8bdf4e02f7d254bdf4922f7d224bdf4862f7d1e8bdf47430e8094b9c0122f7d034bfa0082df7530bdf4e030e821892047430e80a4c3a02630e8078bfa01230e8020b7ddb82f7d530c3a0f22481380c3a09530e8248c3a08a30e8226006c882fe81e8c3a07430e80d4c3a03230e80a8bfa01e24df0487fa41130e8020bdf5b900016e0bdf5572f7d54c000d522f7d53600754c2f7d3dc0008f52f7d3cc0008f22f7d3acbdf4e70002398bdf4e10007380bdf4970001254bdf4930001248bdf48b801c228bdf4872f7d1fc001c7e00061f4bdf47b2f7d1d40018742f7d0dcc3a0331b7d0acafec2730e807c00081e2f7d06c0008192f6a04cabf40f0001034c3a009801a02081a225000189081a1c320686fc000dbe20686e60099b8206858c000961206857c00095e206855e009556206854c81a14d000753081a103000140481a0ff00013f881a0f780243d881a0f320683ac001cea00063a481a0e720683840018e0206828c81a09f206825e008895206824c81a08b000222881a087000221481a07f20681ec00047920681d6008074206810cbde83f00030f8bde837801e0d800543580190d081a0332f7a0acbde8270002094bde81f0015074bde81b2f7a0240054082df78909181c124606f89181b82460578918151246053091810124603f89180f624603d49180e624603809180912460224bd807e24601e491807424600f8c1f43524600a4918026307d064c1f408 i))) else (if Nat.blt j 6 then (if Nat.blt j 5 then (hintBucket 0x3045931e0b0c43c532e1e100b0e0204000 0xb7de24206870481a1be20686e081a15e206854481a14c206840481a0fe20683d881a0f5206839881a0e0306825881a091206822481a07920681d081a03e2f7a0c481a0292068098bde81d2f7a020b7de2420686f881a1b8206857881a14c206840481a0fe20683d881a0f520683a881a0e0206824481a07920681d081a03e2f7a0c4bdf42a2f7a074bde8082df789081a1be20686e081a15e206853081a10120683f881a0f620683d481a0ea206838081a09130681f881a07920681d081a03e2f7a0d4bdf42a2f7a0a6007c282f7a064bde80820686e081a152206853081a0f220683a881a0e9206838081a085206a1f881a07920681d081a0322afa094abe81d2afa020b7de2420686f881a1bd80236f081a1b8206858481a15e206854881a14c206840481a0fe20683c881a0ea20683a481a0e0206821481a87e20681e481a07420680f86be8251afa0746be8082df76e0bdf14c30683c8c1a0e63068380c1a0953068248c1a08a30681f8c1a07430680c8c1a01e2e7e076006c1c28e80449200082df789081a1b8206857881a152206853081a10120683f881a0f630683d60084f420683a881a0e0206828481a09e206825881a08a20681f881a07d20681d081a03e2f000d8c1f43520680a8b5f829801a0a0b5f8192d7e044b5f8082df76e0bdf5522f7d530bdf4f22f7d3a4bdf4e02f7d254bdf4922f7d228bdf4892f7d1e8bdf4742ae6094b9c0122f7d034bfa008 i) else (hintBucket 0x24781536db9484493323d201690074e800 0x2df7890a195be28656e0ab955e287a558a1954c28653f8a194f62865398abe8e50012390a194e02865254bde88528651d0a3b43518e5064a3b4082df7890a195b82865578a195522865530ab94fe2f7a3d8a1e8ea2865380a194a12865278a194952865248a1948a2f651f4a1947a28651d0a194352f000a463940d2f00020a196250001890a195c328656fc000dbe28656e600cdb8286558ca1955f0003578a195578032558a19553286553600c54c286540c00050128653fc0004fe28653de00c0f628653cca194eb00013a4a194e70001398a194e10006380a194a3286527ca19497802f254a19493286522ca194870005214a1947f00061fa00b87d28651eca19475802d1d0a19443307d0fcc1f43700110d4a17433307d07c63941b0001064afec130011044a1940f307d0240044082afa6e0abe9522afa530abe8f22afa3a8abe8e92afa380abe88a2afa214abe87d2afa1d06394292b7d078abe81920680489180112b7d020b7de242afa6f86be9bd802b6f06be9b81afa5846be95e1afa5486be94c1afa4046be8fe1afa3c86be8ea1afa3a46be8e01afa2286be8851afa1f46be8741b7d0a46df41e1afa06481a01224600446df4082df7890adf5be1b7d6e06df5611b7d5786df5521b7d5306df5011b7d3f86df4f61b7d3a86df4e91b7d3809180951b7d2486df48a1b7d2146df4792ed61d0bdf4422afd0f86df43624600d4bdf4321b7d0a86df4292f7d098bdf41e2afd0686df41900010606df4082df7890abe9be1afa6e06be9611afa5786be9561afa5306be9011afa3f86be8f21afa3a86be8e91afa38081a0951afa2486be8851afa1f86be8792d551d0c1f4422b7a0f86bf43620680d4c1e832307a0a8adf4261afa0940008241afa0786be81d307d0686be8082df7a40000e2a2bfb890afedcd2bfb728c3b1c22bfb6e0afed6d2bfb5a8bf8d6224df5587fa5552bfb530bde90e0003428afed022bfb40600a9002bfb3f8afecf62f7a3c8afecf100023c0afecea2afa398afece50001390afece024602b8afe0aa2bfb288afeca1802928091809e2bfb258adf4922bfb2440008902bfb228afec89307d218afec742068138afec4a2bfb108afec41802810081a03e2bfb0d8afec352f7a0c8afec2a2afa098afec25000109081a00e2460034afec08 i)) else (if Nat.blt j 7 then (hintBucket 0x285c18281d8ca5450261e9809488285000 0x2df7890abe9be1afa6e06be9611afa5786be9561afa5306be8fe1afa3c86be8ea1afa3946be8e01afa2546be8851afa1d0a3b42928ed0786be8191afa048a3b4082df78906be9b82afa5786be9521afa5306be9011afa3f86be8f61afa3a86be8e01afa2846be89e1afa2546be8921afa2186be87e1afa1f46be8741afa0d46be8322f000746be8121afa034bc00081afa8940006241afa70c6be9bf00036f86be9b980386e06be96300025846be95f00025786be95780375586be9531afa534001d4c1afa40c0005011afa3fc0004fe1afa3dc6be8f300013c86be8eb00073a80018e91afa39c6be8e100063806be8a31afa27c6be897802a2546be8931afa22c6be88700022146be87f00061fa00d87d1afa1ec6be87580351d0c1f443307d0fcc1f42b00110a46be827307d07c00041e1afa06c0004192bfb04e00a01200110460028101afa03cc1f4090011020b7de242ae56f8a195b82865578a1e9512865530a1950128653f8bd94f528653c8a194e62865380bde8912865224a1947e28651f4a19474285d0a4639419307d044c1f4082df7890abe9be287a6e0a1e95e287a530a1e901287a3f8bde8f5287a3c8a1e8ea287a380bde891287a1f8a1e87d287a1d06be82918fa064c1f411307d020b7de2428656f8a195b82ae5578a1e9562865530a1950128653f8a194f628653a8bd94e900143a0a194e02865254bde88528651f8a1947d28651d0c1f435307d0a8bde82918e5064c1f411307d020b7de2428656f8a195b82865578a1954c2ae53f8bde8f628653c4a1e8ea2865380a194952865224bde87928651d0637431307d044c1f4082df7890a195be28656e0ab955e2f65548a1954c2865404a194fe28653d8bd94e92865398a194e02865228bde88528651f4a194741b7d0d46394191b7d0446df408 i) else (hintBucket 0x327115334a970f47b3430b10c0d82a5400 0xb7de242f7a6e0bde9612f7a578bde9562f7a530bde8fe2f7a3c8bde8e52f7a380bde8a12f7a278bde8952f7a248bde88a2f7a224bde87a2f7a1d0bde8352f7a0c88bc02a28650a4bc001d2afa034bc00082df7890bde9b82f7a578bde9562f7a530bde8fe2f7a380bde8a12f7a278bde8952f7a248bde88a2f7a224bde87e2f7a1d0bde8352f7a0c8a1e82930ec074abe80d30ec020b7de242f7a6e0bde95e2f7a548bde94c2f7a3f8bde8f22f7a380bde8a12f7a278bde8962f7a228bde8892f7a1f8bde8742f7a0d4bde83230e30948bc0122865044bf8c082f7a8940006242f7a70cbde9bf2f7a6e40005b82f7a58cbde95f0003578bde9572f7a54c0055522f7a53600f94c2f7a40c0009012f7a3fc0008fe2f7a3dc0014f62f7a3ccbde8eb803d3a8bde8e72f7a384001ce02f7a28c0004a12f7a27c00049e2f7a25c0004952f7a24c0004922f7a22e00f08a2f7a21cbde87f00071f800187d2f7a1ecbde87500061d0bde8432f000fcbde83700150d4bc003300150c8bc002b80350a4bc00272f0007c001c1e802d074bde81b2f0004cabe80f0001034bc00098003020b7de241afa6f8c1f5b82afa5786be9552f7a548c1f54c307d404c1f4fe307d3d8c1f4f5307d398c1f4e01afa2449bc47e28ed1f4c3b074307d0f86be835307d0c8c1f41e307d064c3b012307d046004010307d020b7de902f7a8b8abea2a307d890c1f5ce1afa728c1f5b8307d5b4c1f56a307d588c1f5618032580bde95d307d558c1f555803a5506be951307d530c1f50d307d428bde901307d3f8abe8fd00013f0c1f4f6307d3d46be8f1307d3a8c1f4e9307d380afeca12f7a274afec951afa244adf48526f11f8a3b47d2f001d0c1f44a307d0c86b8431307d0a8c1f429307d078c1f4192bfb048c1f411800f040c1f4082df78906be9c11afa6f86be9b82afa5786be9511afa5306be9011afa3f86be8f61afa3d46be8ea1afa3806be8911afa2246be87e1afa1f46be874307d0d4c1f42a307d0a4c1f41e1afa0646be812307d046003810307d020b7de241afa6f86be9b81afa5786be94c1afa4046be8fe1afa3d46be8f21afa3986be8e01afa2446be87e1afa1f46be874307d0786be8191afa048c1f411800d040c1f408 i)))) else (if Nat.blt j 12 then (if Nat.blt j 10 then (if Nat.blt j 9 then (hintBucket 0x366c1530dd910547322311313cc06edc00 0xb7de242f7a704bde9be2f7a6e0bde95e2f7a554bde94c2f7a404bde8fe2f7a3d8bde8f52f7a398bde8e02f7a258bde8912f7a228bde8892f7a1f4bde8741b7d0d8a194351b7d0a4abe8192f7a0486df411801d0406df4082df7890bde9be2f7a6e0bde95e2f7a530bde9012f7a3f8bde8f52f7a3c8bde8e62f7a380bde87e2f7a1e4bde8741b7d0c46df41e2865074bde8121b7d0460070101b7d020bdea250001890bde9c32f7a6fc000dbe2f7a6e60119b82f7a58c0009612f7a57c00095e2f7a55cbde9530002548bde94d0007530bde9030001404bde8ff00013f8bde8f780453d8bde8f32f7a3ac001cea00063a4bde8e72f7a3840018e02f7a28cbde89f2f7a22c00088a2f7a21c0008852f7a1fc00547d2f7a1ecbde87500151d0bde8431b7d0fc6df437802a0d46df4331b7d0ac001c2a802f0a4bde8271b7d07cabe81b0001064afec13001504a00a4118019040bde80f1b7d0260014082df7890bde9c12f7a6f8bde9b82f7a578bde9512f7a530bde8fe2f7a3d8bde8f12f7a398bde8e02f7a244bde8892f7a1d0a3b43628650d4a3b4292afa064bde81228ed020b7de242f7a6f8bde9b82f7a578bde94c2f7a3f8bde8f62f7a3c4bde8ea2f7a380bde8912f7a1d0a1e83528ed0a4abe8192f7a048a3b4082df7890bde9be2f7a6e0bde95e2f7a530bde9012f7a3f8bde8f52f7a3c8bde8ea2f7a380bde8892f7a1e4bde874307d0c4a3f41e2865074bde81228fd020b7de242f7a6f8bde9b82f7a578bde9552f7a530bde9012f7a3f8bde8f62f7a3d40048f42f7a3a8bde8e02f7a258bde8952f7a224bde8792f7a1d0c1f4311afa0a4a3b41e2865074bde81228ed020bdea250001890bde9c32f7a6fc000dbe2f7a6e6010db82f7a58c0009612f7a57c00095e2f7a55e0109562f7a54cbde94d0007530bde9032f7a3fc000cfe2f7a3de0104f62f7a3ccbde8eb00023a8bde8e70002394bde8e18040380bde8a32f7a27cbde8970015254bde8932f7a22cbde8870002214bde87500151d0bde84328ed0fca3b43780360d4a3b43328ed0ac001c2a802e0a4bde82728ed07cabe81b0004064afec130015048bde80f28ed026001008 i) else (hintBucket 0x6e68972e8b946389526413712cd062c400 0x2f7a8940006242f7a70cbde9bf00036f8bde9b980516e0bde9632f7a57c000d5e2f7a53601414c2f7a40c0005012f7a3fc0004fe2f7a3de013cf600063d4bde8f32f7a3ae0128ea2f7a39cbde8e10006380bde8a32f7a27cbde8972f7a24c0014912f7a22cbde8872f7a1fc00187e80421f4bde87b2f7a1d600f4742f7a10cc1f43f307d0de00c835307d0ccc1f42b803a0a4c1f427307d07cabe81b0001064c3b013802504a0058112f7a03cc1f4098007020b7de242f7a6f8bde9b82f7a584bde95e2f7a558bde94c2f7a3f8bde8f62f7a3d4bde8ea2f7a394bde8e02f7a254bde8852f7a1f4bde874307d0a8a194292f7a06481a0122460044c1f4082df7890bde9be2f7a6e0bde9612f7a578bde9562f7a554bde94c2f7a3f8bde8f22f7a3c4bde8e52f7a380bde8952f7a214bde87d2f7a1d0c1f431307d0a8a194292068048918011307d020b7de242f7a6f8bde9b82f7a578bde94c2f7a3f8bde8e02f7a244bde87d2f7a1d0bde8352068048918011307d020b7de242f7a6f8bde9b82f7a578bde9562f7a554bde94c2f7a3f8bde8e02f7a244bde8892f7a1f4bde874287a0d4c1f425307d07481a0122460044c1f4082f7a8940006242f7a70cbde9bf00036f8bde9b9804d6e0bde9632f7a57c000d5e2f7a53601314c2f7a40c0009012f7a3fc0008fe2f7a3de012cf600073d4bde8f32f7a3ae0128ea2f7a39cbde8e10007380bde8a32f7a27cbde8978041254bde8932f7a22e0120892f7a21cbde87f2f7a1ec0008792f7a1d600f0742f7a10cc1f43f2f7a0dcc1f43300040c4c1f42b307d09cc1f41f000707a00c01d2f7a06cbf8c13802404a0054112f7a03cc1f4098006020b7de242f7a6f8bde9b82f7a578bde9552f7a548bde94c2f7a404bde8fe2f7a3d8bde8f52f7a398bde8e02f7a278bde8952f7a248bde87e2f7a1e4bde8741b7d0c48bc01e2865074bde8122fe3046007c102fe3020b7de902f7a8b8bdea2a2f7a890bde9ce2f7a728bde9b82f7a5b4bde96a2f7a584bde95e2f7a57400095c2f7a558bde9552f7a544bde94c2f7a434bde90a2f7a408bde9018041400bde8fd2f7a3d8bde8f580483d0bde8f12f7a3a8bde8e92f7a380bde8aa2f7a248bde8912f7a228bde8852f7a1f8bde87d2f7a1d0afec41307d0f4afec351b7d0c48bc02a28650a4abe8192f7a048afec11801e040b5f808 i)) else (if Nat.blt j 11 then (hintBucket 0xb86c2f2a4c12260797a1e17094b81c3800 0x307da46029290307d8be028e2e307d8acc1f6250007890c1f5cf80a2738c1f5cb307d70c001dc20006704c1f5bf307d6e40019b880a15be02816d00155ac0009632b7d57c00095d000655c001956809f554c1f553001553602794c307d43e02710e0019436026d0c307d42c00650a307d40c001d020019406024d00307d3fc0008fe307d3dc0004f6307d3cc0004f200013c40004f000193ae0238ea307d39c0014e6307d3840064e0307d2be0228ae00112b4c1f4ab307d28c001ca20011284c1f49f307d25c000496307d24c000491001122e02108a001122601e088307d21cc1f47500111d0c1f44f8070138000c4d307d12cc1f4430007108000c41307d0fcc1f43700060d8000c35805b0d0c1f43300030ae015c2a307d09cc1f40f0003038000c0d307d024000c082df7a40bdea2e2f7a8a8bde9cd2f7a728bde9c22f7a7060141c02f7a6f4bde9b82f7a5b8bde96a2f7a558bde9522f7a5440009502f7a434bde90a2f7a408bde901804c400bde8fd2f7a3d8bde8f52f7a3a4bde8e62f7a3940004e42f7a380bde8a12f7a274bde8912f7a224bde8852f7a1f8bde87d2f7a1d0c1f441307d0f4c1f43628650d4c1f429307d094abe8192068048918011307d020b7de242f7a704bde9be2f7a6e0bde95e2f7a544bde94c2f7a404bde8fe2f7a3d8bde8f52f7a398bde8e02f7a244bde87e2f7a1f4bde87422f00d8a194352bfb0a4abe81920680489180112d7e020b7de24307d704c1f5be307d6e0c1f55e307d544c1f54c307d404c1f4fe307d3d8c1f4f5307d398c1f4e02b7d244afec8926f11f8a3b47d2f001d0c1f436285d0d4c1f4192068048918011307d020bdea250001890bde9c30002704bde9bf00026f8bde9b900076e0bde9632f7a57c000d5e2f7a55cbde9530002544bde94d0001530bde9030001404bde8ff00013f8bde8f700073d80018f52f7a3ccbde8eb2f7a39c0004e62f7a3840018e02f7a28cbde89f2f7a25cbde8930002244bde88b8054224bde8872f7a1fc00187e80431f4bde87b2f7a1d600f8742f7a10cc1f43f307d0dc001c3680330d4bde833307d0ae014c29307d09cc1f41f2afa06c0004192bfb04e0098128017044bde80f307d0260020082df7890bde9be2f7a6e0bde9612f7a578bde9562f7a530bde8fe2f7a3d8bde8f52f7a3a8bde8e52f7a380bde88a2f7a224bde8792f7a1d0c1f4352afa094c1f41d2068048918011307d020b7de242f7a6f8bde9b82f7a578bde9522f7a544bde94c2f7a404bde8fe2f7a3d8bde8f52f7a398bde8e02f7a244bde87e2f7a1f4bde874287a0d4c1f4292afa06481a0122460044c1f4082df7890bde9be2f7a6e0bde95e2f7a530bde8fe2f7a380bde8952f7a1d0c1f431307d07481a0122460044c1f408 i) else (hintBucket 0x20700f3454152fc6a34280a118d058b000 0x24606e091815224605309180f224603a89180e9246038091848a246021491dc7924601d091803524600c86df4291b7d0646df40824606e091815224605309180f624603a89180e0247725891dc8a24601f891807d24601d0bc00292f00074bc000d2f000209181b980616e091815780605589181532460534001d4c24603de017cf624603cc9180eb00073a80064e9246039c9180e10019380918097805e254918093246022c918087000221491807f24601ec00647924601d6017474307d0dc00643524600ccc1f42b00190a4915c27245707cc1f41b0001064918013307d03cc1f40900190208f5e25806f8908f5dc3806e7088f5dbf23d76e4001db823d758e01b56223d757c8f5d57000755800655523d754c8f5d4d00195308f5d03806c4048f5cff23d73dc8f5cf300023c48f5ceb805a3a48f5ce723d738601ace0307d28c0064a1307d27cc1f497000725800649580662508f5c9323d722cc1f4870001218000485000121000647f307d1ecc1f47500191d08f5c43806410800444123d70fc8f5c3700070d800443523d70cc8f5c2b23d709c00402600040948f5c1f806207800441d805c0708f5c1b23d70240044082adb890ab6dc22adb6e0ab6d622adb558ab6d512adb530ab6d012adb3c4ab6ce02adb284ab6c962adb2560164942dd7218ab6c850004210ab6c742dfa108b75c412dd70d8b75c352adb098b7dc250004090b75c082ae56e0ab954c2ae5398abe8e50012390ab94e02ae5254ab94741ae50d4adb4082ae5890abe9c22ae56e0ab95622f65554ab95522ae5530ab95012ae53c8bde8f100053c0ab94ea2ae53a60164e82ae5380ab94a22ae5284ab94922f7a2440014902ae5228ab94892ae51d06b94412ae5094ad68082adba40ab6e2e2adb890ab6dce2adb708ab6dc12adb6e0ab6d6e2adb5b4ab6d622adb574ab6d562adb5560169542adb530ab6d0e2adb434ab6d022adb3f4ab6cf62adb3d4ab6ce02afa2b8ab6cad2adb288ab6ca18058280bd6c962adb244bde8862adb2140010842f7a1e8ad68792adb1d0b7e84e2b5a134ad68422b5a104ad68362adb0c4ab6c262df7094ad6808 i))) else (if Nat.blt j 14 then (if Nat.blt j 13 then (hintBucket 0x4241091e4d0be4c4c48140f06468183000 0xab95b9806a6e0ab95572ae554cab954d8069530ab94f72ae53ccab94eb2ae539c0004e62ae53840064e02ae525e01a0952ae524cab948b2ae521cab947f80591f4ab947b2ae51d6019c74307d0dc0044352add0ccc1f41f307d06cb360130011044ab940f307d02400440823fa6e08fe94c23fa3d8b7e8e623fa380b7e87d23fa1d0c1f419307d0208fea2423fa6e08fe96223fa5848fe95623fa55601955423fa530b7e8fe23fa3f48fe8f623fa3c48fe8ea23fa3a48fe8e023fa2848fe89523fa214b7e87d23fa1d0c1f43d23e10c4c1f42a307d0a4c1f419307d0208f5db823d75488f5d4c23d73a88f5ce923d738091809523d72288f5c8523f71e48f5c7424600d48f5c322afd0a8abf42923d7068abf4190001060abf40823d78908f5dc223d76e08fdd6223d75588f5d5523d75308fe90223d74048f5cf623d73c48fe8e623f73940040e423d73808f5ca223d7286018ca024602788f809624572488f5c910002240915c8a23e02188f5c7400191048f5c3600190d48f5c260001094000424307d06491801124600346f9c0824606e091815124605309180f624603d491dce62460380918091246022491dc7924601d0c1f43524600a4c1f419307d0209181b8246053091dcf624603d491dcea246038091809124771e4918074307d0d4c1f429307d064c1f40824776e091dd4c24773d891dcf524773a891dce0247724491dc7924771d0c1f431307d074c1f408 i) else (hintBucket 0x343e99190f08c702a14100c05050142800 0x8f5e2423d76e08fdd6223d75848fdd5623d75308f5cfd2adb3a48f5ce0307d284c1f49523d7218c1f4850001210c1f47423fa1088f5c4123fa0d88f5c3580650d08fe8262df70948f5c1e23d707601801c23d70208fde2423f76e08fdd6223f75848fdd5623f7530ab6d0125f73d48fdce523f73808fdc9e307d27400109c307d228c1f489307d1d08fdc3e2df70f48fe83623f70a88fdc2923f70788fdc1d805f0708fdc0823d78908f5dbe23d76e0ab6d6223d75588f5d5523d75308f5cf623d73c4ab6ce923d73808f5ca123d72786df4961b7d25601a09423d72186df48500012106df47423fa1088f5c4123d70d88f5c3523fa098b7dc2523d70788f5c1d80630708f5c0823d78908f5dbe23d76e08f5d6223d75588f5d4c2adb3f88fdcf623d73a88f5ce923d7380bc009523d7228bc008980672208f5c7a2f001e40004782f001d08f5c4123d70f88fe83623d70d48f5c2a23d70a48fe81a2df70648f5c082ae56e0ab954c2ae53c8ab94e02ae5224ab947d2ae51d0ab7429307d044c1f4082ae56e0ab954c2ae53a8ab94e02ae5254ab947d2ae51d06b9435307d0a8bde829307d044c1f4082ae56e0bd95522ae5530ab94e62ae5380ab947d2ae51d06b94351b7d0446df4082ae56e0ab95522ae5530ab94e02ae5248ab947a2ae51d0ab94351ae50a4b36008 i)) else (if Nat.blt j 15 then (hintBucket 0x34438321028fe307318339c12d703a7400 0xc1f624307d6e0c1f562307d584c1f556307d53097dd012adb3d4adf4e52fe3380c1f49e2ce2274c1f492307d228c1f4892fe31f8c1f4742f7a108b3883d2f770c8c1f42a307d0a4bf8c1e307d07601c81c307d020c3b1c02fe3580b7dd0830ec7008fdd6c2fe358091dc902df712091ddb8247753091dcf624773d491dcea247738091dc912f771f891dc7924771d0c1f419307d02091ddb8247753091dcf624773d491dcea247738091dc9124771e491dc742ce20c4c1f41d307d02091de2424776e091dd62247758491dd56247755601cd54247753091dd022477406017d0024773d891dcf580723d091dcea24773a491dce0247727491dc912477214bddc7e24771e491dc7424600f4978031307d0a4c1f419307d020c1f690307d890c1f5ce307d734c1f5c2307d70601ddc0307d6e0c1f56e307d5b601b56c307d588c1f5618076580c1f556307d554c1f54c2adb43497dd012b7d3c49bc4ea28ed3a4bc00e0307d2a8c1f4a900042a0c1f49e25d4274c1f496307d254c1f48a307d21601d47e307d1d0bddc4a17db124c1f44225f70f4c1f436307d0d4bddc2a307d09601d01e307d07601c41c307d0208f5e2423d76f48f5db823d75888f5d6123f75488f5d4c23d73f48f5cf52adb3a48f5ce0307d288c1f4a1806a280c1f49523d7218c1f4850001210c1f47423d71088f5c4123d70d48fe83223fa098b7dc2523d70788f5c1d80610708f5c08 i) else (hintBucket 0x3a5e0f2b4e9201c891e3d25155f02e5c00 0x91822424606f89181b8246058891815624605309181022c4f40601fd0024603d89180ea24603a49180e02c77288b1dc962f0025601e8942f00224bc00792f001d091dc4224770d891803524600a8918029246007891801d805d0709180082c776e0b1dd552c77530b1dcf62c773d4b1dce62c77380b1dc912c771f8b1dc792c771d097dc35307d078c1f41d307d020b1de242c776e0b1dd622c77558b1dd55807d550b1dd512c77530b1dcfe2c773d8b1dcf52c773c4b1dcea2c773a4b1dce02c77274b1dc952c77244b1dc852c771f8b1dc792c771d097dc352c540c4c1f42a1f580a4c1f41e307d074c1f4082c77530b1dce02c77228b1dc7e2c771d07d601130e0020b1ddb82c77530b1dcf62c773a8b1dce02c77258b1dc95807b250b1dc862c771f8b1dc7d2c771d07d601d30e0044c380082c776e40071b82c7755c0031562c7754cb1dd4d0007530b1dcf72c773cc0004f22c773ac001cea00063a4b1dce72c773840018e02c7725cb1dc932c7722cb1dc870002214b1dc7f00011f8b1dc7b00011e4b1dc75807a1d0c1f42b00030a4b1dc27307d07c000c1d2c7706cc38013307d03cc1f409000302091822580838909181c380827089181bf24606e4001db8246058e020562246057c9181570007558001955246054c91814d000653091810380804049180ff24603dc9180f300023c49180eb00013a89180e700013949180e1807e380c1f4a3807c2880064a1807928091809f307d25c006495307d24cc1f48b307d21c00048524601fcc1f47b00031e8c1f47500191d09180438071108000c4124600fc91803700070d8000c3524600cc91802b00060a8000c29805c0a0918027246007c91801b00030689180090003020c1f624307d6e0c1f562307d584c1f556307d5309bc4ea28ed3a4c3b0e0307d278c1f492307d228c1f48530ec1f8c1f474307d108bddc322f770a8c1f42530ec078c1f41d8073070c1f408 i))))) else (if Nat.blt j 24 then (if Nat.blt j 20 then (if Nat.blt j 18 then (if Nat.blt j 17 then (hintBucket 0xe69a12c9d0f06c5d3621180a8d0204000 0x2e75730b13d6c2ef5400bbd8f02c77280b7dc8423d70a0abf6242afd6f8abf5b82afd588abf5562afd554abf54c2460404b944f62afd3c4abf4e52ef5380b7dca22460284bdf49e2afd258abf4952df7248bdf48a2df7218abf4850001210c3a07e2c771e8abf4742b7d104abf4362afd0d4abf42a2afd0a6018c2817fd068abf4088089a40c3b22e0007890bf8dce24df7087fa5c100066e202216e80875b4b945620002574b13d56000154602194c2afd43800550d808543091810a0002408adf4fe00023f40008fc00063d80054f5307d3c80054e02c772b80064ad001c2b081a0aa00072880064a12df72780004962df7248000491000124081a08a2c77218c1f485000321081a07e24601f4b1dc7a24601e40064748074138000c4d0007108000c4100060d8000c3580620d0000c262f7a094000c1d2460064000c0824608909181bd24606e0918162246058491815224605309180fd24603d4b13cea24603949180e0307d2849180952c77248c1f4852c771e8c1f474246010891804124600d491dc3224600a891802980610a091dc1a246002091822424606e0918162246058491815624605309180fd2c4f3a89180e52460380c1f4a12c77258c1f495807d250c1f4852c771e8c1f474247710891804124770d891803580730d091802a24600a6018028247706891800824608909181b82460588918161246055891814c24603f49180e52460380c1f49d2c77258c1f4892c771e8c1f4742477108918041805f10091dc3624600d601c83424600a8918029247706891800824608909181be24606e091815e246055891815524605309184f624603c49180e524603809180a124602786df4951b7d214b1dc7a1b7d1d091804124600f891803624600d491802a24600a601782824770689180082c4f6e0b13d522c4f530b13cf62c4f3a8b13ce02c77228b13c89807b220b13c7d2c4f1d0bddc2a2f600a4bd801e2f60074bd8008 i) else (hintBucket 0x5a2b1610020780c39560706020100c1800 0x2024a9030ec8b8001e242fe3738937dc21fe97040019b82df75ba02456d00165b000216a0002588b7dd5e000257400095c0001558b7dd5200015440005508090532023d0e0015434b74d0200023f47938f6175c3d40054e0808b2b80044ad1ed12886374a12dcf25800049120681f891807d00111d201d44e0003134001c42000310400183600030d4b14c192dcf034000c08307d890c1f5b8307d588c1f561307d548c1f54c26f13a8a3b4e930ec380c1f49e307d248c1f48a307d214c3b07e307d1d0c1f4422dfa0c8c1f42a307d0a60194282dfa078c1f4082f7a270ab587c23fa0a0b7e81c30ec700bde9082ad6280c1f690307d890c1f5ce307d734c1f5c2307d7060235c0307d6e0b13d6d307d5a8c1f562307d584c1f556307d554c1f54c80884360231012b7d3c49bc4ea28ed3a4bc00e0307d2a8c1f4a900032a0c1f49e307d274c1f496307d254c1f48a307d216022c7e307d1d0b7e84a1dcf124c1f442307d0f4c1f436307d0d4c1f42a307d0a60190282dfa078c1f4082b7d4209181002068280b7dc902c772108f5c342f7a2a08fe8281b7d3f0b7dcac2df7240b1dc8423d70d0000c24 i)) else (if Nat.blt j 19 then (hintBucket 0x28359415cb082d80b06040201818060c00 0xb162242c586f8b161b82c58588b161552c58548b1614c2c773c4b160e92c58380b160a12c58214b1607d2c581d08560412ae50a8ab942980680a0ab941e2ae5020b162242c77708b161b82c58588b161522c775440049502c58530b161012c773c4b160e02c58284b160852c581d08560412ae50a8ab942980590a0ab941e2ae5020b162242c586f8b161b82c77588b1dd562c58530b161012c583f8b160f62c583a4b160e62c58380b160a12c58254b160792c581d0b1603e21580d4ab941e2ae5076019c1c2ae5020b16225809a890b161c30012708b161bf2c586e60261b82c5858e025d622c5857cb161570001554b161530001548b1614d0006530b161038096404b160ff2c583dcb160f300053c4b160eb00063aa0254e92c5839cb160e18094380b160a30011284b1609f2c5822cb160870001214b1607f00111f4b1607b2c581d40044742ae510c000c412ae50fcab942b00060a8000c2980660a0b160272ae507e01601e2c5806cc1f413286503cab94090003020b7dd680008580b7dd502df7570b7dd5000088a0005dcc00185b0bf8d60307d420ab58a0 i) else (hintBucket 0x5e66182d1790ad84f2c1c8d0b0d8224400 0xc1f69000158a8bc02240005738c3b1c22f006e0bc016d2f005a8bf8d6224df5587fa5552f00530b1dd0e2f00428b1dd022f004040071002f003f8bc00f62f003d60250f42df73c8bc00ea2df7398bc00e50001390bc00e02f002b4bc00aa2f00288bc00a12f00258bc00952c4f228bc00852f001d0ab6c4a2f00108bc00412f000d8bc00352f000a8bc0029806b0a05f6c0e1dcf034bc00082c77890b1ddc12df76f8b1ddb82c77588b1dd612c77548b1dd4c2c773f4b1dcea2c773a4b1dce02c77284b1dc8a2c77214b1dc7e2c771f601f47c2c771d097dc412afa0a8abe8292afa078abe8082c77a40b1de242c77738b1ddcd0012730b7ddc92c77708b1ddc1809d700b1ddbd2c776e0b1dd6d2c775a8b7dd6900015a0b1dd622c77584b1dd5d2c77558b1dd552c77530b7dd0d2c77424b1dd012c773f4b1dcf12c773a8b1dce92c77380b1dca12c77274b1dc962c77254b1dc8a2c77214b1dc7e2c771f601f07c2c771d097dc412c540f4abe8361f580d4abe82a2afa0a4abe81e2afa020b1de25001c890b1ddc3000c708b1ddbf2c776e4001db82c7758cb1dd5f0001578b1dd5700075580019552c7754cb1dd4d0006530b1dd030016404b1dcff2c773dcb1dcf300023c4b1dceb00063a80070e92c7739cb1dce1001c380b1dc970011254b1dc932c7722c00048a2c7721c0004852c771fc00707e00111f601e47c2c771ecb1dc7500111d0abe83700030d4b1dc332afa0ac000c292c7709cabe81f2c7706cc1f41325f703cabe8090003020b162242c776f4b161b82c58584b1615e2c58548b1614c2c773f4b160f52c583a8b160e92c58380b160952c58214b1607d2c581d0ab94352ae50a8ab9429806a0a0ab941e2ae5020b161b82c77558b1614c2c583d4b160e02c58254b1607d2c581d08560352f650a8b7dc292f65078bd94082c58890b1ddc22c586e0b161622c58558b161558099550b1614c2c58404b1dcf12c583a8b160e92c58380b160a12c58258b160952c58214b1607d2c581d08560412ae50d8b7dc352ae50a8ab942980690a0ab941e2ae5020b162242c586e0b1dd622c58574b1dd562c58530b161012c583d4b1dce52c58380b1609d2c581f4b160742ae5104ab94352ae5078ab9408 i))) else (if Nat.blt j 22 then (if Nat.blt j 21 then (hintBucket 0xa87973e18190c09858361116d7858b000 0x2c584300021002df73c091808823d70d0c1f624307d6f4c1f5b8307d588c1f561307d548c1f54c2b7d3f40020f526f13a8a3b4e92f00380c1f4a2285d284c1f48520681f891807d307d1d0c1f442307d104c1f42a307d0a4c1f408307da40c1f629307d890c1f5ce307d734c1f5be307d6e0adf56980a65849bc55628ed554bc014c307d438c1f50d809a430b7dd0a307d408c1f50180a5400b1dcfe307d3d8b7dcf2307d3c40004f080923a8b1dce6307d380c1f4ae307d2b4c1f4a1307d278b13c96307d24602248a307d226020c88307d1d0c1f44e307d134c1f441307d0f8c1f436307d0d601bc342adb0a85f6c0e1dcf034c1f408307da40c1f624307d738c1f5cd307d708c1f5b830ec5a49bc55628ed554c3b14c2c77438c1f50d0012430c1f50a2c77408c1f501809d400c1f4fe307d3d8b7dcf2307d3c40004f030ec3a8b1dce6307d380c1f4ae307d2b4c1f4a2307d2860234a02c4f258c1f49130ec228c1f4898082220c1f474307d138c1f44d307d108c1f4418077100c1f436307d0d601b8342adb0a85f6c0e1dcf034c1f408307da40c1f624307d738c1f5cd307d708c1f5b828fd5b4bf8d612b7d544bf8d4c2c77438c1f50a307d4240039082c77408c1f4fe307d3d8c1f4f580973d0b7dcf22fe33a8b1dce6307d380b13cae307d2a4c1f4a2307d258c1f4952fe3228c1f4898081220c1f474307d138c1f44d806d130c1f442307d10601d840307d0d8c1f4352adb0a85f6c0e1dcf034c1f4082b7d8d0a3f5d82fe3730b7dd18307d450b1dd0c0019420b161002df73c2023ce880882e20230ac2afd220ab6c5825f71308f5c342adb0a06df6901b7d8a86df6241b7d7386df5c21b7d7046df5b81b7d5886df55d0015554bb594c2df7438adf50d00164306df50a1b7d4086df5018096400b7dcfe1b7d3d8b7dcf21b7d3c40004f000153a8b1dce61b7d3806df4ae1b7d2b46df4a21b7d284b13c961b7d24400548a1b7d2260214881b7d1d0ab6c4e2b7d1346df4421b7d1046df4361b7d0d601b0342adb0a85f6c0e1dcf0346df40828eda40a3b62e28ed890a3f5ce306d708a3b5bd28ed6e000556d176d5749bc54c2c77438a3b50d001c430a3b50a28ed408a3b5018095400b7dcfe28ed3d8b1dcf2307d3c40038f0175c3a8b1dce628ed380a3b4ae28ed2b4a3b4a228ed284b13c96307d24400548a28ed1d0a3b44e28ed134a3b44228ed104ab6c362b6d0d60168342adb0a85f6c0e1dcf034a3b408 i) else (hintBucket 0x1a84103e079d2a0c1145b9c26df8b97000 0x81a1b8206853081dcf620683d481dcea206838081a09120771e481a0742f7a0d4bde8292f7a064bde80820686e081a152206853081a0f220683a881a0e9206838081dc85206a1f881a07920681d081a03520680c86de8251b7a0746de80820686e081a152206853081dcf620773a881a0e0206825881a08a20681f881a07d20681d0b5f8292d7e064b5f8112d7e02081a1b980b06e081a15780af55881a153206853400694c20683de02b8f620683cc81a0eb001a3a80018e9206839c81a0e1000638081a09780ad25481a093206822c81a087001a21481a07f20681ec00047920681d602b0742f7a0dc00683520680cc81602b2f7a09c0008252f7a07c00681d205806c81a0132f7a03cbde809001a020bde9b82b6d548adb54c2b6d3c8adb4e02b6d1e4adb4742b6d0d46db4292cd8020bdea241f586f87d61b82b5a5787ddd561f585307d61021f583d87d60ea1f583a47d60e02d7e2547d60862d7e2140008841f581f8b5f87d80aa1f07178741f581047d603e1f7d0d87d60351f7d098b1dc251f580787d601d1f58020bdea2580bc890bde9c380bb708bde9bf2f7a6e40069b82f7a58e02e9622f7a57cbde957001a5580019552f7a54cbde94d0006530bde903001a404bde8ff2f7a3dcbde8f300023c80008f100023c0bde8eb00063a80068e980b73a0bde8e72f7a3840068e02f7a28e02d4a20015284bde89f2f7a25cbde89300132480014912f7a22c00188a0015224bde8872f7a1d40054741f5810e02cc411f580fc7d603780580d4bde8331f580acabe827000109400681f2f7a06c7d6013001504a02c41180ab040bde80f1f5802602a4082f7aa4603aa902f7a8be03a62e2f7a8acbdea250007890bde9cf80e8738bde9cb2f7a70c001dc20006704bde9bf2f7a6e40019b82f7a5be03996e001a5b603956c2f7a5ac00696a2f7a58c0009622f7a57c00095e000257400095c2f7a55c001956001a5560381542f7a54c0005522f7a53400694c2f7a43e03790e0015434bde90b2f7a40c0009022f7a3fc0008fd2f7a3dc0018f600153d4bde8f32f7a3840054e080dc2be0368ad00112ac001ca3000728a0360a12f7a27c0004972afa24c000491001a22e0238892f7a21c00108500151fc00547e80d21f603187c2f7a1ec00447580c41d0bde84f80bd138000c4d2f7a12cbde8430007108000c4180a8100bde83f2f7a0dc00183600030d4bde8332f7a06c000c1a0003064000c138057048bde80f2f7a024000c08 i)) else (if Nat.blt j 23 then (hintBucket 0x124a1a1e850e07852261fa406c78183000 0xbde9b82f7a530bde8f62f7a398bde8e02f7a1e4bde8742ae50747df4082f7a890bde9b82f7a578bde95d2f7a558bde9512f7a530bde9022f7a404bde8f62f7a3d602d8f42f7a3a8bde8e92f7a380bde89d2f7a244bde8852f7a1f8bde87d2f7a1d07df4411f7d0d4ab94292afa0647df4081afa6e06be94c1afa3c86be8e51afa3806be8951afa1d06b94291afa048adb4081afa8906be9c21afa6e06be95e1afa5586be9551afa530abe9011afa3f86be8f21afa3c40008f01afa3a86be8e980b43a06be8e01afa2886be8a11afa2486be8911afa2286be8891afa1d06b94351f580a86be8251f580487d601180b20407d60081f586e07d614c1f583c87d60ea1f583a47d60e020682547ddc851f581f87d60791f581d081a0351f580c87d60262b7a0940008242b7a078ade81d2b7a0207d62241f777087d61b81f585887d61561f585547d614c1f7d4087d61012f7a3c87ddcf100133c07d60ea1f583947d60e0001a2847d609200022440008901f582280068892f7a1e47178741f581087d604180b210081a03e20580d87da0321f680a88160261f58094000424206804881a00e1f5802081a1b8207754481a14c20683d881a0f5206839881a0e0207724481a08920681e481a0742f7a0c481a0292f7a074bde80820776e081dd4c20773d881dcf520773a881dce0207724481dc7920771d0bde8312f7a074bde808 i) else (hintBucket 0x385aae21ce8d46451341b8a0b460428400 0x81de2420776e081dd62207758602bd60207755881dd5580c055081dd4c207740881dd0120773d881dcf580bf3d081dcea20773a481dce0207727481dc91307722881dc8520771e481dc7420680f485a0312f7a094bde81d2f7a020bdea902f7a890bde9ce2f7a73602edcc2f7a708bde9c180c3700bde9b82f7a5b8bde96d2f7a588bde96180c2580bde9562f7a554bde94c2f7a428bde9090005420bde8fe2f7a3f4bde8f62f7a3c4bde8ea2f7a3a4bde8e02f7a2a8bde8a92f7a288bde89d2f7a258bde8912f7a228bde8892f7a1d0abe84d1afa1048bc03628650d4abe8258075074bde81280c104602f8102d7e020bdea242f7a6f4bde9b82f7a588bde9612f7a548bde94c2f7a3f8bde8fd00023f0bde8f52f7a3a8bde8e980b93a0bde8e02f7a278bde89d2f7a254bde8922f7a228bde8892f7a1d0ab94411f580d4abe8251f580487d601180b00407d60082f7a890bde9b82f7a588bde9612f7a558bde94c2f7a3f8bde8fd00053f0bde8ea2f7a3a4bde8e02f7a278bde89d2f7a258bde88a2f7a224bde8742afa1046be8352afa0947ddc121f7704602bc101f77020bdea242f7a6e0bde9622f7a584bde9562f7a530bde9012f7a3d4bde8e62f7a3940008e42f7a380bde8a22f7a284bde8962f7a25602d8942f7a218bde8852f7a1d07d603d2ae50a47d60121f5804602b8101f58020bde9b82f7a530bde8f12f7a380bde8892f7a1d0ab94352b6d0a4bde8122b6d020bde9b82f7a530bde8f62f7a380bde8962f7a254bde8892f7a1d06be8292ae5074bde8122b6d020bde9b980b96e0bde9572f7a54cbde94d001a530bde8f72f7a3ccbde8eb2f7a39c0008e52f7a38602e0e02f7a25c0054952f7a24cbde88b2f7a21cbde87500151d0adb43780b40d4adb4332b6d0ae0164292f7a09cadb41f2b6d06cb360130015048bde80f2b6d02602a808 i)))) else (if Nat.blt j 28 then (if Nat.blt j 26 then (if Nat.blt j 25 then (hintBucket 0x7c49961f5789c68342e0e8506060183000 0x81a22580d189081a1c380d070881a1bf20686e4001db8206858e033d62206857c81a1570007558001955206854c81a14d000653081a10380ce40481a0ff20683dc0008f620683cc0008f120683ac81a0e7000139481a0e180cc380bde8a380ca2880068a180c728081a09f2f7a25cbde8930002244bde88b001a224bde88720681fcbde87b00031e8bde875001a1d081a04380be108000c4120680fc81a03700070d8000c3580ab0d081a03320680ac00182a00030a481a027206807c81a01b000306881a0090003020b75e242dd76f8b75db82dd7584b75d5e2dd7558b75d4c2df7408b7dcf62dd73a8b75ce52dd7380b75ca12dd7254b75c852dd71d0b75c3e25d70d4adb42a2b6d0a602a8282b6d020bdea9000118a8b5fa242d7e734b5f9ca30ec708b5f9b800045b8bf8d6224df5587fa5552d7e530b7dd0e2d7e428b7dd022d7e404006d002d7e3f8b5f8f62df73c8b5f8f100023c0b5f8ea2d7e3a60314e82df7398b5f8e02d7e2b4b5f8aa2d7e288b5f8a12dd3258b5f8912d7e228b5f8892d7e1d0ad684a2d7e108b5f8412d7e0d8b5f83580a90d0b5f82a2d7e0a467680e1d53034b5f8082f7a890bde9b82f7a588bde9612f7a558bde94c2f7a3f8bde8fd2f7a3c8bde8ea2f7a3a4bde8e02f7a288bde89d2f7a248bde88a2f7a224bde874287a104abe8352afa094c3b01d2f7a048c3b01180c0040c3b0082f7a890bde9b82f7a588bde9612f7a558bde94c2f7a3f8bde8f22f7a3a8bde8e52f7a380bde8a22f7a248bde88a2f7a214bde87422f00a8a194292fe3074bde8122fe304602fc102fe30207dddcc30ec700bf8d6024602a081dc2420776e081dd4c20773d881dcf520773a881dce02e6b24481dc7920771d0b9ac312f7a074bde80820776e081dd4c20773d881dcf520773a881dce02ceb244c1dc7e20771e481dc742f7a064bde808 i) else (hintBucket 0x344a10210e8ce3c583a1d870d0784a9400 0x206889081a1be20686e081a15e206855881a155206853081a0f1206a3a881a0e5206838081a0a120682786de8911b7a224b7dc7a1b7a1d081a04120680f881a03620680d602b43420680a881a029207706881a0082dd36e0b74d522dd3530b74cf62dd33a8b74ce02df7228b74c8980c9220b74c7d2dd31d0c1dc2a30680a4c1a01e3068074c1a008206889081a1be20686e081a1622dd3586033560206855881a14c206840881a0f620683a881a0e92068380b7dca22df7258b5f89580c8250b5f8852d7e1f4b5f874207710881dc3620680d481a02a20680a602b028206807881a01d2068020b7ddb82df7554b7dd4c2df73d8b7dcf52df7398b7dce02df7244b7dc7e2df71e4b7dc7425f70d4bdf41e2f7d074bdf4082df7890b7ddb82df7578b7dd562df7554b7dd512df7530b7dd022df73d8b7dcf580cb3d0b7dcf12df73a8b7dce92df7380b7dc9d2df7254b7dc912df7228b7dc852df71e4b7dc7425f70d4b750312f7d0a8bdf4292f7d0788f5c1d2f7d020b7dd4c2df7380b7dc8a2df71f8b7dc7423d7044c3a0082df76e0b7dd4c2df73d8b7dcf580c93d0b7dce62df7380b7dc962df7228b7dc7e2df71f4b7dc7430e80748f5c1130e8020b7ddb9001b6e0b7dd572df754c0009522df7534001d4c2df73dc002cf62df73ccb7dceb00073a80018e92df739cb7dce10006380b7dc972df724cb7dc8b0002228b7dc870002214b7dc7f2df71ec0004792df71d60320742f7d0ac000c292df709cbdf41f0003074b7dc1b30e804cbdf40f2f7d024000c08 i)) else (if Nat.blt j 27 then (hintBucket 0x45b062c03952848874271b0ccc0366c00 0x2f7a4207df4342df7430b7dcfc2df73906de8901f58100000c242dd3730b3d96c2df7400b7dcf02d76280b5d8841f580d0adea242b7a708ade9b82b7a578ade9562b7a554ade94c2068404ade8f12cce3a8ade8e52d76380b7dca22068284c1e89e307a258b7dc922b7a2440008902b7a228ade8892df7218c3807e2df71e8ade8742b7a104ade8362b7a0d602c8342b7a0a8ade82919fa068ade80880d7a40c3b22e0007890bf8dce24df7087fa5c100066e203596e80d55b4b74d620002574b33956000154603514c2df743800690d001b43091810a0002408b7dcfe00023f40008fc00063d80068f52df73c89180ea2df7398bde8e500033900068e02b7a2b80044ad80d32b081a0aa00072880044a12f7a2780004962b7a248000491000124081a07e24601f481a07a2df71e400447480c1138000c4d0007108000c4180b110000183600030d4000c262f7a094000c112068034000c08206889081a1bd20686e081a162206858481a1522068530b74d0220683f481a0f5206839481a0e02f7a27481a0952df7248bde8892df71e8bde874206810881a04180b010081a03520770c881a02a20680a481dc1a206802081a22420686e081a162206858481a156206853081a0fd206839481a0e02f7a274b7dc962f7a224b7dc7a2f7a1d081dc42206810602bc4020770d881a03580c00d081a02a20680a481dc1a206802081a22420686e081a162206858481a156206853081a0fd2dd33a881a0e52068380bde8a12df7258bde89580cb250bde8852df71e8bde874207710881a04120770d881a03580bf0d081a02a20680a602b828207706881a008 i) else (hintBucket 0x564f04268891250755e23140c9600c1800 0xbdea902f7a890b74dcd2f7a728bde9c22f7a704bde9b82f7a5b8bde96d2f7a588bde96180df580bde9562f7a554bde94c2f7a428bde9090003420bde8fe2f7a3f4bde8f62f7a3c4bde8ea2f7a3a4bde8e080d62b60374a122f0258a194952afa216023c7d2d7e1d0bde84a1d53124bde8422f7a0f4bde8362f7a0d602d4342f7a0a8bde8292adb048bde808307d420ab587c1f7d0d0b7e810287a8e0c3b22c2afa750b7dd782f7a5d0b7dd6c001a5a0b7dd5c2dd755203591880dd432022c882b7a1f0abe8581afa1307d60402dfa040b75e242dd7708b75db82dd7578b75d562dd7544b75d4c2dd7404b75cf12dd7380b75c952df7214b75c7e2dd71d0975c411afa0d86be83580b40d0b75c121afa0206bea901afa8b86bea241afa7286be9c21afa7046be9b82df75b8abe96d00165b06be96a1afa588b7dd5e1afa57400095c1afa5586be95580db550b7dd521afa5306be90e1afa434b74d021afa3f46be8f61afa3d46be8e000112846be8961afa2440044892df72146be87e00111f6034c7c2d551d06be84e2afa1346be8421afa10602cc401afa0d86be8351afa068754c192b5a0486be8082dd7890b75dc22dd76e0b7dd622df7548b75d510014540b75d4c2dd7404b75cf12dd7380b75ca12df7214b75c7425d7104a194362ae50d60164342dd7048a194082865a40a1ea2e2865890a195ce2f65704a195be28656e0b7dd6e28655b4006d6c28655a8a195622df7578bde95d000f570a1955628655560365542df7548a1954c2865438a1950d2dd3408bde8fd28653d8a194f528653800044ad18e52446374892df721400447d22f01d0a1944e2865134a194422ae510601604028650d8a194352865068754c192b5a048a194082df74209181002df739081a0a02b7a2407d604c i))) else (if Nat.blt j 30 then (if Nat.blt j 29 then (hintBucket 0x5e68b626cb10a44741a339b131b02c5800 0x2df7a40b7de242df7734b7ddca2df77240009c82df7708b7ddc12df76f4b7ddb82df75b8b7dd6d00145b0b7dd692df7588b7dd6180e7580b7dd5d2df7558b7dd552df7530b7dd012df73f4b7dcf62df73c4b7dcea2df73a4b7dce02df72b4b7dca92df7284b7dc9d2df7258b7dc952df7214b7dc7e2df71f603287c2df71d097dc412dd40f4bde8362f7a0d4bde82a23d70a4ab6c122f7a020b7de25001b890b7ddc32df76fc0009be2df76e4001db82df758c002d622df757cb7dd5700075580019552df754cb7dd4d0006530b7dcf700023d8b7dcf300023c4b7dceb00153a4b7dce72df73840054e02df728c0058a12df727cb7dc970007258006c952df724cb7dc8b2df721c0004852df71fc00547e001b1f6031c7c2df71ecb7dc75001b1d0bde83700030d4b7dc332f7a0ac000c292df709cbde81f217706cadf4132df703cbde8090003020b75e242dd76f4b75db82dd7588b75d5d2df7548b75d4c2dd73f4b75cf52dd7380b75ca22dd7284b75c952df7214b75c7e2dd71d0bde8422f7a10602e4402f7a0d4ab6c122f7a020b75e242dd76e0b7dd622dd7574b7dd562dd7530b75cfd2dd7380b75ca12dd7254b7dc852dd71f8b75c742f7a104bde8352adb048bde8082dd76e0b7dd552dd7530b75ce92dd7380b75c892dd71f8b75c742f7a0d8b1dc3525d70a4ab6c122f7a020b75e242df7704b75db82dd7588b75d6180e2580b75d562dd7530b75d022dd7404b75cf52dd7394b75ce02df7274b75c952dd7228b75c892dd71f8b75c742f7a108b1dc4125d70d4bde82a2f7a0a602e0282adb048bde8082dd78960392242dd770e038dc22dd76fcb75db900076e0b75d630014588b75d5f2dd755c0009562dd754c0009512dd753603854c2dd740c0055012dd73fcb75cf72dd73cc0008f12dd73840054e02dd728e036ca12dd727cb75c97000725a0364952dd724cb75c8b2dd721c0010852dd71fc00547e2dd71ecb75c7580c51d0bde8430003104bde83f2f7a0dc001c3600030d602dc342dd70ccbde81f2f7a06cadb413805a048b75c0f2f7a024000c082f7a890bde9b82f7a588bde9612f7a548bde94c2f7a3f8bde8f22f7a3a8bde8e52f7a3808bc08a2865224bf8c7d2fe31d0bde8422f7a0c8bde82a2f7a0a602d8282adb048bde808 i) else (hintBucket 0x487d3a300b95214a4603a2c12180306000 0x81246e60485b8812055c004d53001353604794c811d3dc0040f300063ac0004e700103860468e0811925e045895001524c00688b001321e04547f80b71f400407b00151d604487481110de04343500110ce04302b80660a4004427001907c00401b810804e03f81280f404400440f001102603bc088185896060624000770e05f9c200026fc001db900076e205f563817858800415f000755c001d56816f554000953001053605b14c816a40e05950100153fc0008f700023cc0008f181643ae0380e9001039c0054e1815e3820570a3815828400449f000725c001c968150254000893001922c004087000421605307f81371fa04ac7d00111ec00447581251d0000c430003104000c3f00030dc001c3600030d603b83400020cc000c1f000306c000c13805b048000c0f0003024000c082f7a890bde9bd2f7a6e0bde9622f7a584bde9522f7a530bde8fd2f7a3a8bde8e92f7a3808bc0a228652840020952afa21481a07e24601f4b5f8742f7a108bde8412f7a0a8bde8292f7a020b7dd680008580b75d5420681f07d604c2f7aa40bdea292f7a890bde9ce2f7a734bde9be2f7a6e0bde96e2df75a8bde96900025a0bde9622f7a58603b1602df7578bde9562f7a5560391542df7548bde94c2dd3438bde9092f7a404bde8fe2f7a3d8bde8f52f7a3808bc0ae28652b603aca12afa2460248892df7214bde87e80d71f603447c2d7e1d0bde84e2f7a13602f04c2f7a104bde83e2f7a0d8bde8352f7a068754c192adb048bde8082f7aa40bdea242f7a738bde9cd2f7a708bde9b82df75b8bde96a2f7a5a4003d682df7588bde95e2f7a558bde95580e3550b7dd522f7a530b74d0e2f7a424bde9022f7a3d8bde8f52f7a380a1e8ad30ec284abe89130ec224b7dc852f7a1f8c3b07d80d01f0c3b0742f7a138bde84d80bb130bde8422f7a106030c402f7a0d8bde8352f7a068754c192adb048bde8082f7aa40bdea242f7a738bde9cd2f7a708bde9b82df75b8bde96d00145b0bde96a2df7588bde96180e7580bde95e2f7a558b7dd522f7a5440009502f7a530bde90e2f7a434bde9022f7a406037d002dd33d8bde8f12f7a380c38ca922f0258a194952fe3224b7dc852f7a1f8bf8c7d80cf1f0bf8c742f7a138bde84d2f7a108bde84180c2100bde8362f7a0d602e8342f7a068754c192adb048bde8082df7890b7ddc12df76f8b7ddb82df7588b7dd612df7548b7dd4c2df7404b7dcea2df7394b7dce02df7274b7dc8a2df7224b7dc7e2df71f6032c7c2df71d097dc412f7a0a8bde8292adb048bde808 i)) else (if Nat.blt j 31 then (hintBucket 0xa43151c508a02c45161d0b0bc58489000 0xc1f54c2cd8380b360742cd8068b95c08307d53603e14c307d3acc1f4e7307d38603dce0307d22cc1f4870019218c1f47f307d1ecc1f47500191d06bf42b2cd809cc1841f2cd806cb95c13307d03cb3600980f60209181b980fd6e0918157246054c91814d80fc5309180f724603cc9180eb246039c9180e1001938091809780fb254918093246022c91808724601fc91807b24601d603e874307d0de03e43600110d603d43424600ccc1f42b00110a4c1f427307d07cc1f41b307d0240044082f7a6e0c1f552307d530c1f4f2307d380c1f474307d0d4c1f4322cd8074adb4112cd8020bde9b8307d548c1f54c307d3c8c1f4e0307d1d0c1f435307d0c86df4292b6d044b360082f7a6e06df5521b7d5306df4f21b7d3986df4e01b7d1d06df4351b7d0c86db4112cd8020bde9b82cd8548b36151307d530b360f22cd8398b360e02cd8248b360742cd8098b95c08307d6e40005b8307d55cc1f5530011548c1f54d80f3530c1f4f7307d3cc0044f2307d3acc1f4e7307d38603c8e0307d25cc1f493307d22cc1f487307d1fcc1f47b307d1d4006474307d0dc0044352cd80cc0044322cd80ae03c4292cd809cb3601f2cd806cb95c1380aa044c1f40f2cd802603c008 i) else (hintBucket 0x421f090d450562023180b8d028280a1400 0x81a1b981076e081a157206854c81a14d001a53081a0f720683cc81a0eb206839c81a0e1810638081a097810525481a093206822c81a08720681fc81a07b20681d60410742f7a0de040c3600150d603fc3420680ccbde82b2f7a09cbde81f0015074bde81b2f7a02400540824606e091814c246038091808924601d0c1f43524600a4918026307d0209181b824605309180e02460254918074307d0d8c1f43580f70d0c1f429307d0209181b8246054891814c24603c89180e024601d06df4291b7d0209181b8246054891814c24603809180742cd80d8bde8352cd80a8b3602980f60a0b3601d2cd8020c1f5b8307d530c1f4e9307d394c1f4e0307d248c1f489307d214c1f47424600c46bf4293061094b36008307d530c1f4e0307d1f8c1f4742cd8020c1f54c307d380c1f486307d1d0b36008 i)))))) else (if Nat.blt j 48 then (if Nat.blt j 40 then (if Nat.blt j 36 then (if Nat.blt j 34 then (if Nat.blt j 33 then (hintBucket 0x1422880f4606234240a0f85068282a5400 0x81a1b8206853081a0e0206822481a0742f7a0d4bdf42a2f7a0a60404282f7a02081a1b8206854881a14c20683c881a0e020681d06be81d1afa02081a1b8206854881a14c206838081a0742cd80d8c1f4352cd80a8b3602981000a0b360112cd8020bdf5b82f7d530bdf4f22f7d3a4bdf4e52f7d380bdf4892f7d214bdf47420680c46df4292f6a094b360082f7d530bdf4e92f7d380bdf4742cd8020bdf54c2f7d380bdf47a2f7d1d0b95c082f7d530b360e02cd81e8b360742e57020bdf54d8102530bdf4eb2f7d39c0068e62f7d3840068e02f7d22cbdf4872f7d1fcbdf47b2f7d1d60404741b7d0acb360272cd807cbdf41b2f6a04cb95c0f2cd8026040008 i) else (hintBucket 0x164b231cce8ac2c4b201d900ad10122400 0x6be9b81afa5486be94c1afa3806be8921afa2186be8741afa0d46be8321ae5074b360081afa6e60441b81afa55c6be9531afa536043d4c1afa3dc6be8f300193c86be8eb1afa39c6be8e100193806be897810b2546be8931afa22c6be8871afa1fe02d07d1afa1ec6be875810e1d06b842b00110a4c1f427307d07cc1f41b2cd804e042412001104603d4101afa03cc1f4090011020c1f6242afa708c1f5be307d6e0ab95622add578c1f54c307d3d4c1f4f22afa3c40004f0307d3a4ab94e5307d3806df4a12cd8254bde8912add224ab94852b6d1f4b36074307d1086b8441307d098a19425307d068b36012307d044c1f4081afa6e06be9521afa5306be8f21afa3806be87d1afa1d06b942920680489180111b7d0206df5b81b7d5486df54c1b7d3809180951b7d248b360741b7d0d89180352f7d0c8abf42a1b7d0a4bdf4262f7d0786df41a1b7d0206be9b81afa5306be8f21afa38081a0951afa248b360741afd0d881a035307a0c8c1e82a1afd098ade81e1afa074c1f41a1afa020b362242cd86e0b95d4c2cd8408b36101810b400b360fe2cd83d8bde8f22e573a8c1f4e62cd8380b360a22cd82860428a02460278b360962cd8248b95c8a2cd8224c1f4862cd81d0b360422cd810604244020680f8b360362cd80d4bde8322e570a8b95c26206803891800d2cd802081a1b8206853081a0e0206822481a07420680a481a0262f7a074bde808 i)) else (if Nat.blt j 35 then (hintBucket 0x46471d1c458cc2c5b481b9d06870183000 0xbde9b981186e0bde9572f7a54c0069522f7a53400694c2f7a3dcbde8f32f7a3acbde8e72f7a386045ce02f7a22cbde8872f7a1fc00547d2f7a1ecbde87500151d06df437810b0d46df4331b7d0ae01a0292f7a09c6df41f1b7d06cb36013001504a04281180ff040bde80f1b7d02603c4082f7a890bde9b82f7a588bde95e2f7a558bde9522f7a5440009502f7a530bde9022f7a3f8bde8f62f7a3c8bde8e02f7a288bde8a12f7a248bde87a2f7a1e4bde8741afa104ab94352e570a4c1f4252b5c074adb4192f7a048b95c112e57020bde9b82f7a530bde8f22f7a380bde8922f7a1d0bde8352f7a0c8ab94292cd8074b360082f7a6e0bde9522f7a530bde8f22f7a380bde8742f7a0d4bde8321afa074ab94112e57020bde9b900016e0bde9572f7a54c0055522f7a53604514c2f7a3dcbde8f32f7a3acbde8e72f7a3840068e02f7a25cbde8930015248bde88b2f7a21cbde87f2f7a1ecbde87581131d0bde83700150d4b3603300150c8b3602b810e0a4b360272cd807e019c1d2f7a06cb95c132e5703cb3600980f0020c1f624307d6e0abe9612f7a5746be955307d544c1f54c2f7a404c1f4fe307d3f40040fc1afa3d4c1f4f1307d380b360a12f7a274b360951afa244adb47d2cd81d0c1f4321ae10c4c1f42a307d0a4c1f41e2cd8048c1f41180f9040c1f4081afa6e06be94c1afa3a86be8e01afa2246be87d1afa1d06b9435307d0a8c1f4291afa048c1f41180f8040c1f4081afa6e06be94c1afa3c86be8e01afa2546be87d1afa1d0c1f4291afa048c1f41180f7040c1f408 i) else (hintBucket 0x4845191c458cc2c5b481b9d06870183000 0x2f7a6e6047db82f7a55cbde9532f7a53400054c2f7a3dcbde8f32f7a3acbde8e72f7a386046ce02f7a25c0068952f7a24cbde88b2f7a21cbde87f001a1f4bde87b2f7a1d4006874307d0de043c35307d0ccbde82b00130a4c1f427307d07cc1f41b2cd804c00681280fc044bde80f307d02603c8082f7a890bde9b82f7a584bde95d2f7a554bde94c2f7a3c8bde8f12f7a398bde8e02f7a284bde89d2f7a254bde87d2f7a1d0bde8412f7a0f8c1f43d00110f06be8352ae50a4bd901d2068048918011307d020bde9b82f7a530bde8e02f7a254bde87d2f7a1d0ab9429307d07481a0122460044c1f4082f7a6e0bde94c2f7a380bde8952f7a224bde8741afa0a4bde81d2068048918011307d020bde9b900016e0bde9572f7a54cbde94d811c530bde8f72f7a3ccbde8eb2f7a39cbde8e1811b380bde8970010254bde8932f7a22e045c892f7a21cbde87f2f7a1ecbde87581131d0c1f437307d0ccc1f42b00190a4c1f427307d07c00641d2f7a06cb95c1381060480064112f7a03cc1f4090019020bdea242f7a6e0bde9612f7a578bde95d0013570bde9552f7a544bde94c2f7a404bde8fd2f7a3d4bde8f12f7a380bde8922f7a244bde88a2f7a1f8bde87d2f7a1d0b36041307d0f4b360351b7d0c4ab94292f7a048b360118103040b360082f7a6e0bde9552f7a530bde8e02f7a228bde8892f7a1f4bde8742ae50d46df4292f7a0486df41181020406df4082f7a6e0bde94c2f7a398bde8e02f7a254bde8741afa0a4ab941d2f7a0486df41181010406df408 i))) else (if Nat.blt j 38 then (if Nat.blt j 37 then (hintBucket 0x30583a1d8c0bc2c53162424090c8162c00 0x23d78908f5dbe23d76f48f5db823d75788f5d5223d75308f5d0123d73f88f5cf623d73a88f5ce02df7288b75c9223f72288f5c7e23d71f48f5c7423d70f8bc002923d7078bc001d80f0070bc000823d789400062423d770c8f5dbf00116f88f5db9812a6e08f5d6300025848f5d5f00025788f5d5781295588f5d5323d7534001d4c23d740c00110223d73fc8f5cf781283d88f5cf323d73ac001cea00193a48f5ce723d73840064e023d728c0044a123d727c00449e23d725e049c9523d724c8f5c8b23d721c00088523d71fe03147d23d71ec8f5c7581261d08f5c43307d0fc000c3e307d0dc000c35307d0ccc1f42b00070a8000c2980ef0a08f5c272d7e04cc1f40f307d024000c082f7a704bde9bd2f7a6e0bde9562f7a548bde9012f7a3f4bde8e92f7a394bde8e02f7a284bde89d2f7a224bde8852f7a1f4bde874307d104c1f43d2ae50d4c1f429307d09481a0122460044c1f4082f7a6e0bde94c2f7a380bde8922f7a1f4bde8742ae50d4b3602920680489180112cd8020c1f5b8307d530c1f4e02cd8224adb47d2cd81d0ab7435307d06881a0122460044c1f4082f7a6e6047db82f7a55cbde9532f7a53400054c2f7a3dcbde8f32f7a3acbde8e72f7a3860470e02f7a25cbde8932f7a22e048c892f7a21cbde87f80b91f4bde87b2f7a1d6045074307d0de01a8352f7a0ccc1f42b81220a4c1f427307d07cc1f41b2cd804e041c1280fd044bde80f307d02603cc082f7a890bde9b82f7a548bde9512f7a530bde9012f7a3f4bde8f52f7a394bde8e02f7a284bde89e2f7a27400549c2f7a254bde8892f7a1f4bde8742afa104c1f43d1afa0d4ab94292068048918011307d020bde9b82f7a530bde8e02f7a224bde87d2f7a1d0bde835307d0a481a0122460044c1f408 i) else (hintBucket 0x18640f2e53126e45a3021130bcb0326400 0x23d76e08f5d4c23d73d4b75cf22dd73988f5ce023d72448fdc7923d71d0c1f435307d0a4c1f40823d76e08f5d4c23d73d88f5cea23d73808fdc962dd72188f5c7e23d71f48f5c7430e00a48f5c1e30e007603d81c30e00208f5db9812f6e08f5d57812e5588f5d5323d7534001d4c23d73dc8f5cf300193c88f5ceb00073a80064e923d739c8f5ce100193808f5c9723d724c8f5c8b23d721c00088523d71fc8f5c7b00191e48f5c75812d1d0c1f43700030d4c1f433307d0ac001c2a00030a603d42823d709cc38013307d03cc1f40900030208f5e2581368908f5dc381357088f5dbf23d76e4001db823d758e04d16223d757c8f5d57000755800655523d754c8f5d4d00195308f5d0381334048f5cff23d73dc8f5cf300023c48f5ceb23d739c0064e523d738604c8e023d728e04c0a2001128604b0a023d727c8f5c9700112548f5c9323d722c8f5c8700042148f5c7500111d0918043000310491803f24600dc001c3600030d603d03423d70cc91801f246006cc1f4130011048000c11805c0408f5c0f2460024000c0823d78908f5dc123d76f88f5db823d75788f5d5123d7530b7dd0223d73d88f5cf523f73988f5ce023d72848f5c9e23d72448f5c892dd71f48f5c7423d70f8c1f436307d0d603cc34307d0a4c1f40823d78908f5dbe23d76e08f5d5e23d7530b7dd0223f73d88f5cf523f73a88f5ce023d72848f5c9e23d7244b75c7d23d71d08f5c3e307d0d4c1f429307d0208fde242df77088fddbd23f76e08fdd4c23f74048fdcfe23f73d88fdcf523f73a88fdce023f72848fdc9e2df725497dc8923f71e48fdc7423f70f897dc29307d078c1f41d307d0208f5e2423d76f88f5db823d75848f5d5e23d75488f5d4c2df7408b7dcf623d73a88f5ce923d73808f5ca123d72788f5c8a23d7214b75c7d23d71d08f5c3e23d70d48f5c321b7d0a86df42980f10a06df408 i)) else (if Nat.blt j 39 then (hintBucket 0x3049951f8a0d45c53361c0d0ace01e3c00 0x8f5e2423d76f48f5db823d75888f5d6123f75488f5d4c23d73f48f5cf523f73948f5ce023d72848f5c9523d7248b7dc8523d71d0918042246010603f44024600d48f5c12246004601841024600208f5e2423d76e08fdd6223d75848fdd5623d75308f5cfd23f73948f5ce023d72848f5c9623d725604c4942df72148f5c74246010491803523d7048918011806004091800823f78908fddb823f75888fdd6123f75588fdd4c23f73f48fdce523f7380b7dc9d23f72588fdc8923f71d097dc3524600a891802923f7048918011805f04091800823d78908f5dbe23d76e08f5d5e23d75588f5d5523d75308f5cf623d73c48fdce523d73808f5c952df72148f5c7423d71048f5c3e24600d891803580fb0d08f5c12246004601781024600208f5e2423d76f88f5db823d75888f5d5623d75308fdd0223f73d88f5cea23d73a48f5ce023d72888f5ca123d72588f5c95812d2508f5c892df71e48f5c7424600d491802a24600a603e82823d7048918011805d04091800823d76e08f5d5523d75308fdcf623d73d4b75ce623d73808f5c9123f71e48f5c74307d0d4c1f429307d0208f5e2423d76e08f5d6223d75588f5d5581315508f5d5123d7530b75cfe23f73d88f5cf523d73c48f5cea23d73a48f5ce023d72748f5c9523d72448f5c8523f71e48f5c74307d104c1f435307d0c4c1f42a307d0a603e428307d0208f5db823d75448f5d4c23d73d88f5cf52dd73a88f5ce023d72448fdc7923d71d0c1f436307d0d603e034307d0a4c1f408 i) else (hintBucket 0x24550b27c9918487a1039121814070e000 0x23d76e08f5d5523d75308f5cf623d73d4b7dce623d73808f5c9623d72448fdc7923d71d0bdf4362f7d0d60408342f7d0a8bdf429813f0a0bdf40823d76e08f5d5223d75448f5d4c23d73808f5c8523d81e48f5c7423d70d48f5c322f7d0208f5db82df75548f5d4c23d73d48f5cf223d73988f5ce023f72448f5c7e23d71e48f5c742f7d0d8b7dc3523d70a48f5c262f7d078bdf41d8101070bdf40823f76e08fdd5223f75308fdcf223f73a88fdce523f7380b7dc9623f72288fdc8923f71d08fdc3523f70c88fdc2a30e80a4c3a01d2afd044c3a00823d75308f5ce023f7228b7dc7e23d71d08f5c1d23d7068c3a00823d76e08f5d4c23d73d88f5cf5813a3d08f5ce623d73808fdc962df72288f5c7e23d71f48f5c7423d70a48f5c2623d7078c3a01d8100070c3a00823d76e604f9b823d755c8f5d5300025488f5d4d00075308f5cf7000b3d88f5cf323d73ac001cea813d3a48f5ce723d738604f0e023d725c8f5c9323d722c00088a23d721c00088523d71fc8f5c7b813b1e48f5c7581391d08f5c3700030d4bdf43300030c8bdf42b00070a8000c2980ff0a08f5c2730e804cbdf40f2f7d024000c0823d7896052e2423d770e0529c223d76fc8f5db900076e08f5d6381485888f5d5f23d755c001d5681475548f5d5323d753605194c23d740e05150123d73fc8f5cf700023d88f5cf300023c48f5ceb23d739e0510e523d73860508e023d728e0500a2001528604e0a023d727c8f5c9723d724c00089123d722c00548923d721c8f5c7500151d081a043000310481a03f20680dc001c3600030d603f83423d70cc81a01f206806cbde813000304481a00f2068024000c08 i)))) else (if Nat.blt j 44 then (if Nat.blt j 42 then (if Nat.blt j 41 then (hintBucket 0x3448941f4d0c63855361d110a4f0162c00 0x8f5e2423f77048f5db823d75848f5d5e23d75588f5d4c23f73f48f5cf523d73a88f5ce523d7380b75ca123d72588f5c95813c2508f5c8523d71d081a0422df710481a03520680a881a02981060a081a01120680208f5e2423d76f88f5db823d75788f5d5623d75548f5d4c23d73c48fdce523d73808f5c912dd72248f5c7423d71048f5c3e20680d881a03581050d081a01120680208fde2423f77088fddb823f75848fdd5e23f75588fdd5123f75308fdd0223f740604ed0023f73c48fdce023f72888fdca123f72588fdc952df71f88fdc74206810481a03620680d481a029206807481a01120680208f5db823d75488f5d4c23f73d88fdcea23d73808f5c8a23d722604e8882dd71f48f5c7430680a4c1a01130680208f5e2423d76f88f5db823d75888f5d6181435808f5d5623d75308fdd0223f73d88f5cea23d73a48f5ce023d72888f5ca123d72588f5c9581392508f5c852dd71f48f5c7420680d481a02a20680a6041028206804481a00825f76e0b7dd5525f753097dcf625f73d497dce625f738097dc9225f724497dc7e25f71e497dc7425f70a497dc262f7d078bdf41d2f7d0208f5e2423d76e08f5d5e23d75588f5d5523d75448f5d4c2df74088fdcf623d73d60504f423d73c48f5cea23d73a48f5ce023d72748f5c9523d72448f5c8a23d72148fdc7923d71d08f5c4123d70f8bdf4352f7d0c4bdf42a2f7d0a6040c282f7d020bdf54c2f7d3a4bdf4e02f7d228bdf4892f7d1e8bdf47424810a8bdf4252481034920408 i) else (hintBucket 0x445e1e279d8c65c4c221d900acb8285000 0x23d78908f5dbe23d76e0b7dd6223d75588f5d5523d75308f5d0123d73f88f5cf623d73c48fdce523d73808f5ca223d72848f5c9e23d72588f5c9523d72488f5c8a23d7218b7dc8500042108f5c7423d71048f5c3e1b7d0d86df435810a0d08f5c122afd046018c1023d70346df40823d78908f5dc223d76e0b75d5e23d75588f5d5523d75308f5d0123d73f88f5cf123f73948f5ce023d72888f5ca123d72788f5c9623d72488f5c9100022408f5c8a2dd72248f5c8623d71d0abe8411afa0d86be83581090d0ade811307d0346be80823d7a408f5e2e23d78908fddce23d77088f5dc123d76e08f5d6e23d75b6053d6c23d75a88f5d6223d75788f5d5d00025708f5d5623d75488fdd5100105408f5d4c23d74388f5d0d814e4308f5d0a23d74088f5cfe23d73f40008fc23d73d8b75cf523d73c88f5ce023d72b88f5cad814d2b08f5caa23d72888f5ca123d72788f5c9623d7248b7dc9100042408f5c7a23d71e48f5c7400031348f5c42000310604204000030a4bde825000307491801923d7048000c1180620408f5c0d1be70208f5e2423d76f48f5db823d75888f5d6123f75488f5d4c23d74088f5cfd23d73d48fdce523d73808f5c9d23d72548f5c922dd72248f5c74206810881a041810710081a035206804481a00823d78908f5db823f75888f5d6123f75588f5d4c23d73f48fdce523d73808f5c9d23d7258b75c8923d71d081a04120680d481a01120680208fddb823f75588fdd4c23f73d897dcf523f73948fdce023f72288fdc892df71f88fdc7425f70d4bde82a2f7a0a48f4c1d2f7a0208fde2423f76e08fdd6223f75848fdd5623f75308fdcfe23f73f60524fc23f73a88fdce523f7380b7dca123f725897dc9581412508fdc8523f71d097dc3520680a881a029206804481a00823d78908f5dc223d76f48f5db823d85888f5d4c23d74048f5cf123d83948f5ce023d72888f5ca1813d2808f5c9223d724400149023d71d081a041206804481a008 i)) else (if Nat.blt j 43 then (hintBucket 0x225b1727c911a58772a3116131a82e5c00 0x8f5e2423d76e08f5d612dd75788fdd5623d75308f5cfd2dd73a48f5ce023d7254b7dc8523d71f48f5c742afa104a1e83523d7048a1e80823d78908f5dc223d76e08fdd622df75588f5d5500145508f5d4c23d74048f5cf12dd73a48f5ce023d72848f5c9623d7254b7dc8523d71f48f5c7428651048f5c3523d70c88f5c1228650208fde2423f76e08fdd622df75748fdd5623f7530b7dd0125f73d48fdce523f7380b7dc9d23f71f48fdc7425f70d4a1942a2ae50a48fdc1228650208f5e2423d76f88f5db82df75888f5d552df75488f5d4c23d73d88f5cf12dd73a48f5ce023d7284b7dc8523d71f48f5c7423d71048f5c3e28650d8ab943580680d08f5c1228650208f5e2423d76f88f5db823d75888f5d5623d7530b75cfe23f73d88f5ce92df73988f5ce023d72848f5c952df71e48f5c7428650d4a1942a2ae50a6019c2823d7048a194082865890a195b82865588ab955e2865530a1950228653c8a194f100013c0ab94e92865398a194e52865380a194a12865224ab948528651f4a19474307d104c1f419307d044c1f40823d7896055e2423d770e0559c223d76fc8f5db981556e08f5d6381545888f5d5f23d755c00655523d754c00515223d753400654c23d740e054d0123d73fc8f5cf723d73cc0014f123d73ae0364e923d739c8f5ce181523808f5ca300112848f5c9f23d722c8f5c8700042148f5c7f00111f48f5c7b23d71d4004474286510c000c4128650fca1943781510d8000c3580660d08f5c33286507ca1941b307d04c00441223d703ca1940900030208f5e2423d76f88f5db823d75788f5d5623d75548f5d4c23d73d88f5cf12dd73a48f5ce023d7254b7dc8523d71f88f5c7d23d71d08f5c4123d70f86be8361afa0d6042c3423d70486be808 i) else (hintBucket 0x746b992f9891a6474243116131b82a5400 0x8f5e2500018908f5dc323d76fc0055be23d76e6058db823d758c00156223d757c8f5d5781625588f5d5323d7534001d4c23d740c8f5cff00153f88f5cf781613d88f5cf323d73ac001cea81603a48f5ce723d7386057ce023d728c0054a123d727c00549e23d725e05649523d724c8f5c8b000722a05488923d721c8f5c7f23d71ec00107923d71d60498742f7a10cbde83f2f7a0dc000c352f7a0ccbde82b00070a8000c2981120a08f5c272f0004e01ac1223d703cbde80900030208f5e2423d77048f5dbe23d76e08fdd6223d7584b75d5223d75308f5cfd2dd73a48f5ce023d72848f5c9e23d7228b7dc8523d71f88f5c7d81311f08f5c741afa104abe83523d7048c1f4118065040c1f40823d7a408f5e2423d77388f5dcd81567308f5dc923d77088f5dc1815d7008f5dbd23d76e08f5d6d2dd75a88f5d6900105a08fdd6223d75848f5d5d23d75588f5d5523d75308f5d0d23d74248f5d0123d73f48f5cf12dd73a48f5ce023d72788f5c9d23d72588f5c9523d7228b7dc8523d71f88f5c7d81301f08f5c742afa134bde8491afa104c1f43d307d0d8c1f43581110d08f5c12307d046019010307d0208f5e2423d76f48f5db823d75888f5d612dd75588f5d4c23d73f48f5cf52dd73a48f5ce023d72848f5c9623d7254b7dc8523d71f88f5c7d812f1f08f5c741afa1086be8418110100abe83523d70486be80823d78908f5db823d7584b75d5e2dd75488f5d4c23d73f4b75ce923d7380b7dc8523d71f88f5c7d812e1f08f5c741afa1046be83523d70486be80823d78908f5dbe23d76e08f5d6223d75588f5d4c2dd73f8b75cf223d73a88f5ce923d73808f5ca123d72788f5c892df71e48f5c742afa0d46be82a1afa0a604382823d70486be80823d7896056e2423d770e0569c223d76fc8f5db900076e08f5d6323d757c00655e23d755c001d5600195548f5d5323d753400654c23d740e053d0123d73fc8f5cf723d73cc0008f123d73ae036ce923d739c8f5ce181593808f5c9700112548f5c9323d722c8f5c8700042148f5c7f814d1f800447d812c1f08f5c7b23d71d40044741afa10c000c411afa0fc6be83700070d8000c35810d0d08f5c331afa07c6be81b307d04c00441223d703c6be80900030208f5e2423d76f48f5db823d7584b7dd5e23f75488f5d4c23d73f48f5cf52dd73a48f5ce023d7254b7dc8523d71f48f5c742865108ab9441806a100a1943523d7048a19408 i))) else (if Nat.blt j 46 then (if Nat.blt j 45 then (hintBucket 0x3867ba25540da60552621170ac88346800 0x8f5e242df77048f5db823d75848f5d5e23d75488f5d4c2dd74048f5cea23d73948f5ce02df72748f5c9523d72288f5c8923d71f88f5c7d813c1f08f5c742f7a108b7dc4123d70d48f5c322f7a0a8bde82981170a08f5c122f7a0208f5e2581688908f5dc323d76fc0009be23d76e4001db823d758c002d6223d757c8f5d57000755a059d5523d754c8f5d4d81665308f5cf700023d88f5cf300023c48f5ceb00153a48f5ce723d73840054e023d728e053ca123d727c8f5c97000725a054c9523d724c8f5c8b23d721c00108523d71fc00547e814e1f604e07c23d71ec8f5c7581271d08f5c430003104bde83f00030f8bde83700070d8000c3581160d08f5c332f7a07cbde81b1b7d04e01b01223d703cbde80900030208f5e9023d78b88f5e2423d77388f5dca23d77088f5dbe23d76f40009bc23d76e08f5d6e2dd75a88f5d6223d7584b75d5e23d75308f5d0e23d74348f5d0223d73f48f5ce623d73948f5ce023d72b48f5ca223d72848f5c9523d72448f5c892dd72148f5c7e23d71f48f5c742f7a134bde8422f7a1060454402f7a0648f5c122f7a0208f5e2423d77088f5db823d75788f5d5123d7530b75cfe23d73d88f5cf523f73988f5ce023d72848f5c9e23d72588f5c9523d7224b7dc7923d71d0bde8362f7a0d60450342f7a0a48f5c122f7a0208f5e2423d77088f5db823d7530b75cfe23f73d88f5cf523f73a88f5ce023d72848f5c9e23d72548f5c892df71e48f5c742f7a0d4bde82923d7048bde80823f7890b7ddbe23f76e097dd5e23f75308fdd0223f73d88fdcf523f73a88fdce023f72848fdc9e23f7248b7dc9100042408fdc7e23f71f48fdc7425f70a4bde81e2f7a0748fdc122f7a0208f5e2423d76f88f5db823d75888f5d5623d75448f5d4c23d83d88f5ce023d72848f5c9e23d72548f5c8923d71d0bde83523d7048bde80823d7890b75dbe23d76e08f5d5e23f75548f5d4c23d74088f5cf523d73c88f5cea23d73808f5ca123d7278b7dc9123d72248f5c7e23d71f48f5c742f7a0d8b7dc352f7a0a4bde81e2f7a076044c1c23d7048bde808 i) else (hintBucket 0x347115335e92070746620930b8e8224400 0x23d78908f5dc123d76f88f5db823f75748f5d5123d7530b75d0123d73c48f5ce923d7380b7dc9d23d72588f5c9523d72248f5c7e23d71f48f5c742f7a108b7dc412f7a0d8bde835811c0d0bde82923d7048bde80823d78908fddc223d76f48f5db823f75548f5d4c23d73f4b75cf523d73808f5ca12df72448f5c8923d71f88f5c7d23d71d0bde8412f7a0d8b7dc352f7a0a48f5c122f7a0208f5e2500018908f5dc300107048f5dbf23d76e605b9b823d758c00096123d757c00095e23d755e05b55623d754c8f5d4d00075308f5d0300104048f5cff23d73de0598f523d73cc8f5ceb23d739c0008e523d7386057ce023d728c8f5c9f00042748f5c9700192548f5c9323d722c001c8a00192248f5c8723d71fe05187e00191f48f5c7b23d71d40064742f7a10c0018420003104bde83700030d4bde8332f7a0ac001c2a00030a604682823d709cbde81f2f7a06cc1f41300190488f5c0f2f7a024000c0825f7890b7ddc125f76f897ddb825f758897dd6125f754897dd4c2df740497dcfe25f73a897dce525f738097dc9e2df727400109c25f722897dc8925f71f897dc7d81411f097dc7425f70d497dc322f7a0a8bde82925f7048bde80823d7a408f5e2423d77348f5dca23d77240009c823d77088f5dc123d76f48f5db82df75b88f5d6d00145b08f5d6923f75888f5d61816b5808f5d5d23d75588f5d5523d75308f5cfe23d73f48f5cf623d73c48f5cea2dd73a48f5ce023d72b48f5ca923d72848f5c9d23d72588f5c952df72148f5c7e23d71f605007c23d71d08f5c4d23d7128bde8490003120bde8412f7a0f4bde8362f7a0d60464342f7a0748f5c122f7a020bde9b82f7a554bde94c2f7a3d8bde8f52f7a398bde8e02f7a258bde8912f7a1f4bde8742b7d0d8a194352b7d0a4adf4192f7a048adf411813f040adf40823d78908f5dc123d76e08f5d6223d7584b7dd5223d75308f5d0223d73f48f5cf623d73d4b75ce923d73808f5ca223d72848f5c952df72148f5c7e23d71f604f87c23d71d0bde8422f7a1060460402f7a0d8bde83581690d08f5c122f7a0208f5e2423d76f88f5dbd23d76e08f5d4c23d73c48f5ce023d72848f5c9523d71f88f5c7d813d1f08f5c7423d71048f5c3e23d7048bde808 i)) else (if Nat.blt j 47 then (hintBucket 0x2448111fc80de2c64162c97108985ebc00 0x23d78908f5dbe23d76f605ddbc23d76e08f615223d75308f5cfd23d73d48f5ce023d72848f5c9523d71f88f5c7d23d71d0bde83523d7048bde80823d78908f5db823f75588f5d4c23d73f88f5cfd00053f08f5ce023d72848f5c9e23d72548f5c7e23d71f48f5c742f7a0d48f5c122f7a0208f5e2423d76e08f615623d75308f5cf623d73d48f5ce023d72848f5c9623d72548f5c7e23d71f48f5c742f7a0d48f5c122f7a0208f5db823f75588f5d4c23d73808f5c9523d71f88f5c7d23d71d0bde83523d7048bde8082f7a6e0bde9552f7a530bde8e02f7a254bde8741afa0d4abe8292068048918011307d0208f5e2423d77088f5dc181737008f5db823d85888f5d5623d75548f5d4c23d74048f5cf123d73808f5ca123d72548f5c7e23d71f48f5c742f7a104bde8362f7a0d605c83423d7048bde80823d88908f61b823f75888f615d23f75588f615123d85308f60f523f73948f60e023d82788f609523d82248f607e23d81f48f60742f7a0d48f60122f7a0208f5e2581768908f5dc381757088f5dbf81746f48f5db981716e08f5d6381705888f5d5f23d753400414c23d740e059d0123d73fc8f5cf723d73cc0014f123d73ac8f5ce723d73860580e023d728c0064a123d727c8f5c9700192548f5c9323d722c8f5c8723d71fe051c7e00191f48f5c7b23d71d40064742f7a10c000c412f7a0fcbde81f2f7a06cc1f41300190488f5c0f2f7a024000c08 i) else (hintBucket 0x6664a9280d10c646d2a2c16109b8162c00 0x23d789606022423d76e605fdb823d758c00256281755848f5d5f23d755e05e95623d754c8f5d4d816d5308f5d0323d73fc0014fd23d73dc8f5cf323d73ae038ce923d739c8f5ce181623808f5ca381562848f5c9f23d725e05749523d724c8f5c8b23d721c00108523d71fe05287e81351f48f5c7b23d71d604a4742f7a10c000c412f7a0fcbde83700030d4bde8332f7a07cbde81b307d04e01b81223d703cbde80900030208f5e9023d78908f5dce23d773605d5cc23d77248f5dc223d77048f5db823d75788f5d5d23d75588f5d5581705508fdd5223d75308f5d0d23d74248f5d0123d73c48f5ce923f73948f5ce023d72b48f5caa23d72a40044a823d72848f5c9623d72548f5c8923f72148f5c7e23d71f48f5c742f7a104bde8362f7a0d604743423d7048bde80823f78908fddc223f76e08fdd6223f75848fdd5623f75448fdd4c25f74048fdcf12df73a48fdce023f72588fdc9523f7228b7dc8523f71f88fdc7d23f71d097dc412f7a0d8bde8352f7a0a8bde82923f7048bde80823f78908fddc223f77048fddb823f75788fdd5d23f75448fdd4c2df74048fdcf125f73a48fdce023f7278b7dc9d00042708fdc9623f72548fdc7e23f71f48fdc742f7a0d8bde8352f7a0a48fdc122f7a0208fde2423f77088fddc123f76e08fdd4c23f73f4b7dcf523f73a48fdce023f72848fdc922df724400109023f72248fdc7e23f71f48fdc742f7a104bde82923f7048bde80823f78908fddb823f75888fdd612df75748fdd5623f7530b7dd0123f73f497dcf523f73948fdce023f72288fdc8923f71f88fdc7d23f71d097dc352f7a0a8bde82923f7048bde80823f789605f22423f76e605edb823f758c00296200075848fdd5f23f755e05e95623f754c8fdd4d00075308fdd0300144048fdcff23f73de05acf523f73cc8fdceb23f739c0008e523f73860584e023f728c8fdc9f817927800109d00042708fdc9723f724c8fdc8b000722a05508923f721c8fdc7f81481fa04d07d23f71ec8fdc7581281d0bde83700030d4bde8332f7a0ac001c2a00030a48fdc272f7a07cbde81b307d04e01b41223f703cbde80900030208f5db823f75488f5d4c23d73808f5c9523d71f88f5c7d23d71d0bde83523d7048bde808 i))))) else (if Nat.blt j 56 then (if Nat.blt j 52 then (if Nat.blt j 50 then (if Nat.blt j 49 then (hintBucket 0x746dae2b4c9285c7d32323a0a8a82a5400 0x2079e2581e38920789c381de708004dbf00136e60771b8000658e075d62000157c00195781ce558001955000154c00194d000653207310381c94040054ff001a3dc004cf300053c40018eb00063aa070ce9000139c0054e181bf38206f4a381b628400449f81b525e024c95001124c00048b000121c00048581b11fe06947e81901f400447b00111d6061c74000310c000c4100030fc000c2b00060a8000c2980ee0a0000427000307e02a01e000306c000c13000303c000c0900030208f5e2e23d78b605fe2c23d78a48f5e2423d77088f5dbe23d76f40009bc23f75b88f5d6d817b5b08f5d6923d75888f5d6123d75548fdd5223d754400415023d75308f5d0d23d74248f5cfd23d73d48f5cf12dd73a48f5ce023d72b48f5ca923d72888f5ca123d72548f5c912df72148f5c7e23d71f48f5c742f7a134bde8492f7a108bde8418124100bde8352f7a0c48f5c122f7a0208fde2423f76f88fddbd00026f08fddb823f75888fdd6123f75308fdcfd23f73d4b7dce923f73808fdca223f72848fdc952df72148fdc7e23f71f48fdc742f7a108bde8412f7a0d4bde82923f7048bde80823d78908f5dbd23d76e08f5d6223d75848fdd5223d75308f5cfd2dd73a48f5ce023d72888f5ca123d7254b7dc8523d71f88f5c7d23d71d0bde8422f7a106048c402f7a0d48f5c122f7a0208f5e2423d76f48f5db823d75888f5d6123f75488f5d4c23d73f48f5cf52dd73a48f5ce023d72888f5ca123d7218b7dc8500042108f5c7e23d71f48f5c74307d108c1f4418122100c1f43523d7048c1f40823d7894001e2423d770c8f5dbf00026f48f5db900016e08f5d63000758a05d96123d757c8f5d5723d754e06115223d753605b94c23d740c8f5cff00023f48f5cf781833d48f5cf323d73ae0390e923d739c8f5ce181633808f5ca3000728a055ca123d727c8f5c9781822548f5c9323d722c8f5c8700042148f5c7f814b1fa04d87d23d71ec8f5c75812a1d0bde8430007108000c4181211008f5c3f2f7a0dc000c352f7a0ccbde81f2f7a06cc1f413806f0488f5c0f2f7a024000c0823d78908fddc223d76e08f5d6223d75848f5d5623f75448f5d4c2dd73d48f5ce523d73808f5ca12df72448f5c8923d71f88f5c7d23d71d0bde8412f7a0a48f5c122f7a0208f5e2423d76f88f5dbd23d76e08fdd6223d75848fdd5223d75308f5cfd2dd73a48f5ce023d72848f5c952df72148f5c7e23d71f48f5c742f7a104bde83523d7048bde808 i) else (hintBucket 0x2e5d9a284991c447d2c3395148c074e800 0x1f77890b1ddbe1f776e085dd5e1f775307ddd021f773d87ddcf51f773a87ddce01f772847ddc9e1f77248b1dc9100052407ddc7e1f771f47ddc7425f70a4c1f41e307d0747ddc12307d0207d62241f586f87d61b82c585787ddd561f585307d61021f583d87d60e91f583987d60e01f582847d609e1f58254b1dc851f581f87d607d1f581d0c1f435307d0a8b7dc29307d078c1f41d80f20707d6012307d0207d62241f587087d61b81f58530b160fe1f773d87d60f51f773a87d60e01f582847d609e1f582547d60892c771e47d6074307d0d4c1f4291f58048c1f4081f588907d61be1f586e07d61621f585587d61511f585307d60f61f583807d60a11f582787d60951f582247d6074307d0d47d6012307d0207d62241f586f87d61b82c58578b161521f585307d61021f583d87d60ea1f583a47d60e01f582847d609e2c772147d607d1f581d0adf4351b7d0786df41d80f10707d60121b7d0207d62241f586f87d61b82c585787ddd561f585307d61021f583d87d60ea2c773947d60e01f582847d60952c772147d607428ed0d4a3b41e2b6d07602a81c1f58048a3b4081f588907d61be1f586f47d61b81f585787d61521f58530b160fe2c773d87ddcea1f583807d60a21f582547d60921f582287d607e1f581f47d60741f580c8bc00291f58048bc001180f0040bc00081f588940006241f5870c7d61bf00116f87d61b9818f6e07d61631f5857c00455e1f5855e0639561f5854c7d614d818d5307d610300044087d60ff1f583de0630f61f583cc7d60eb818b3a80018e91f5839c7d60e100063807d60a300112847d609f00112787d6097818a2547d60931f5822c7d608700052147d607f00061fa06247d1f581ec7d607581881d0c1f443307d0fcc1f43700030d4c1f433307d07c00181e000307603bc1c1f5806cb5f81380a90487d600f307d024000c08 i)) else (if Nat.blt j 51 then (hintBucket 0x26578b2909124208a243c28141c0306000 0x1f586e0b1dd561f585307d60f21f583a47d60e61f583807ddc851f581f87d60791f581d07d60351f580c8c1f42a2df70a4c1f41e307d07603dc1c307d0207d61b81f585487d61511f585307d60e01f582147d60791f581d07d60351f580c8c1f4081f776e07ddd521f775307ddcf21f773a87ddce51f77380b1dc961f772287ddc891f771d07ddc351f770c87ddc2a30e00a4c3801d2b7d044c380081f585307d60e01f77228b1dc7e1f581d07d601d1f58068c380081f586e07d614c1f773d8b1dcea1f583807d60961f58256064c941f582187d607e1f581f47d60741f580a47d60261f58048c3801180f6040c380081f586e6065db81f5855c0031561f5854c7d614d81965307d60f71f583cc0004f21f583ae0654ea00063a47d60e71f583840018e01f5825c7d60931f5822c7d608781942147d607f00011f87d607b00011e47d607581921d07d603700030d4c1f43300030c8c1f41f0006078000c1d80f50707d601b30e004cc1f40f307d024000c081f588960692241f5870e0689c21f586fc7d61b981a16e07d616381a05887d615f1f5855e067d5600065547d61531f5853400194c1f5840e0679011f583fc7d60f71f583ce0674f11f583ac0004ea1f5839c0004e51f58386066ce01f5828e0664a200112860644a01f5827c7d609700112547d60931f5822c7d608700012147d607500111d0918043000310491803f24600ac00182a00030a603d0281f5809c91801f246006cc1f413000304491800f2460024000c081f58890b161be1f586e07d615e1f775447d614c1f584087d60f61f583d47d60e61f583807d60a11f58278b1dc911f582247d607e1f581f47d6074307d0a4c1f41e307d07603cc1c1f58048c1f408 i) else (hintBucket 0x28479a1d470ce6c4c221d9e07458244800 0x7d62241f586f87d61b81f585787d61561f585547d614c1f773c47d60e51f58380b160951f582147d60741f581047d603e24600a891802980fb0a091801124600207dde241f777087dddb81f775847ddd5e1f775587ddd511f775307ddd021f774047ddcf61f773d47ddce01f772887ddca181942807ddc912c771f47ddc74246010491803624600d4918029246007491801124600207d61b81f585487d614c1f773d87ddcea1f583807d608a1f58226064c882c581f47d60742f600a4bd80112f600207d62241f586f87d61b81f775887ddd561f585307d61021f584060671001f583d87d60ea1f583a47d60e01f582887d60a11f582587d60958192250b160891f581e47d607424600d491801e246007603e81c246004491800821776e0b1dd55217753085dcf621773d485dce6217738085dc92217724485dc7e21771e485dc7425f70a485dc26307d078c1f41d307d0207d62241f586e0b1dd621f775587d6155819a5507d61511f585307d60fe1f583d87d60f51f583c47d60ea1f583a47d60e01f582747d60951f582447ddc851f581f87d60791f581d07d60411f580f8c1f435307d0c4c1f41e307d07603e41c307d020c1f54c307d394c1f4e0307d228c1f489307d1f8c1f4742081094b3c412307d0348204081f586e0b1dd511f585307d60f61f583d47d60ea1f583807ddc911f581f87d60791f581d0c1f42a307d0a6066028307d078c1f41d80f8070c1f408 i))) else (if Nat.blt j 54 then (if Nat.blt j 53 then (hintBucket 0x4c5b391f4b8cc40562e1f9a09488285000 0x1f586e606a5b81f5855c7d6153001a5487d614d001a5307d60f781a83d87d60f31f583ac0068ea00063a47d60e71f583840018e01f5825c7d60931f5822c7d6087001a2147d607f1f581ec0004791f581d6069c742f7d0dc000c352f7d0ccbdf41f0006078000c1d80ff0707d601b30e804cbdf40f2f7d024000c081f5889606c2241f5870e06bdc21f586fc7d61b9001a6e07d616381ae5887d615f1f5855c00695600065547d61531f5853400194c1f5840e06b5011f583fc7d60f71f583cc0068f11f583ac7d60e700013947d60e181ac3807d60a381aa2880054a181a62807d609f1f5825c7d609300052447d608b00152247d60871f581d4005474206810c000c4120680fc81a02b00060a8000c2980fe0a07d6027206807c81a01b2f7a04c005412000304602ac101f5803c81a00900030207d62241f776f47d61b81f585887d61611f585487d614c1f773f47d60f51f583a87d60e51f58380b160a11f582547d60921f582147d607424600d491802a24600a603f42824600449180081f776e07ddd561f775307ddcea1f773a47ddce01f7725885dc951f77214b1dc7d1f771d097dc352f600a8bd80291f4f044bd80081f778907dddb81f775887ddd611f775587ddd4c1f773f87ddcfd81a33f07ddcea1f773947ddce02c772847ddc9621772560668941f772147ddc7425f70d491802a24600a491801124600207d62241f777087d61b81f585887d61551f585487d614c1f584047ddcf11f583a87d60e51f583807d60a21f582860658a02c582547d60851f581d091804124600d8b7dc3524600a891802980fc0a091801124600207d62241f586e07ddd621f585847ddd561f585307d60fd1f773947d60e01f582747d60962c582247d6074246010491803524600449180081f588907d61c21f586f47d61b81f585887d614c1f584047d60f11f583947d60e01f582887d60a181952807d60921f582440010901f581d09180412460044918008 i) else (hintBucket 0x2a42971b8d8a6344638150f06c601e3c00 0x1f588907d61b81f775887d61611f775587d614c1f583f47ddce51f583807d60a11f582587d609581ab250b1dc851f581d081a04120680d47d6012206804602b81020680207d62241f586f87d61b81f585787d61561f585547d614c1f773c47d60ea1f583947d60e02c772447d60891f581d07d60411f580f881a02a20680a60414281f5804881a01180ad04081a0081f588907d61be1f586e07ddd621f775587d614c1f584087d60f61f583a87d60e91f583807d60a21f582847d60961f58256069c942c772147d607d1f581d081a035206807881a01d81040707d6012206804602b01020680207d61b81f585547d614c1f773d87d60f52c583987d60e01f582447ddc791f581d0bdf4352f7d0a4bdf4081f588907d61b82c585787ddd561f585547d61511f585307d61021f583d87d60f581ab3d07d60f11f583a87d60e91f583807d609d1f582547d60911f772147d60791f581d0bdf4412f7d0d4bdf4312f7d078bdf41d8103070bdf4081f586e0b161551f585307d60f61f583d47d60e61f583807ddc911f581e47d60742f7d0a4bdf41e2f7d07604081c2f7d0207d61b81f585307d60f52c583c8b160e61f583807d60911f771e47d60742f7d0d4bdf4292f7d0207d61b81f585307ddcf62c583987d60e01f582587d608a1f581f87d607d1f581d0c3a0291f58048c3a0118100040c3a008 i)) else (if Nat.blt j 55 then (hintBucket 0x7473282f8b94e78894433bb0b0c0285000 0x1f5889606ee241f5870c0031c21f586fc7d61b981ba6e07d61631f5857c00055e1f5855e06e55600065547d61531f5853400194c1f5840e06d1011f583fc7d60f71f583cc0014f11f583ac0018ea81b83a47d60e71f5838606dce01f5825c0044951f5824c7d608b00012287d608700012147d607f81b21f800447d81911f07d607b1f581d40044741f5810c000c411afa0fc000c3e1afa0ac00182a00030a60434281f5809c6be81f80b30787d601b307d04cc1f40f1afa024000c081f58a407d622e1f588a87d62241f58738b161ca1f586e07d616e1f585847d615e1f5857400055c1f585587d61552c585447d614c1f584347d61011f583f47d60f52c583c47d60ea1f583a47d60e01f582b87d60ad1f582487d60911f582287d60851f581f87d607d1f581d0c1f44d307d0a8c1f429810c0a07d601e307d034c1f4081f588907d61be1f586e07d615e1f585587d61551f58530b1dcf11f583a47d60e02c582547d608a1f582147d607e1f581f47d60741f581047d603e1afa0a86be829810b0a06be81e1afa0207d62242c586f87d61b81f585887d61561f585547d614c1f584047d60fe1f773c47d60e51f583807d60a21f582847d609e1f58258b160951f582487d608a1f582187d608500012107d60742b7d1046df42a1b7d0a60428282afd044bdf40d1b7d0207d62242c777087d61b81f585787d61561f585547d614c1f584047d60fe1f773c47d60ea1f583947d60e01f582887d60a11f582787d60961f58248b1dc9100052407d608a1f582247d60861f581d07d60411f580f86be82a1afa0a60424281f58048ade81180b20407d600d1afa0207d62901f778b87d62241f587387d61c21f587047d61b81f585b87d616d81b45b07d616a1f585887d615e1f77574004d5c1f585587d61521f585440005501f585307d610e1f5843606cd0c1f584287d61021f583f8b1dcfd00053f07d60f61f583d47d60f21f583807d60ae1f582b606c8ac1f582a87d60a22c582847d609e1f582587d60921f582440004901f581e87d60791f581d0000c4d1f580d8000c3581080d0000c292f7a0947d601e000307602c41c1f58064000c1120680347178081f588907dddbd1f586e07d61621f585847d61521f585307ddcfd1f583d47d60e51f58380b1dc9d1f582547d60921f582247d607420680d481a02a20680a6041c281f5804881a01180b004081a0081f778907dddb81f775887ddd611f775587ddd4c1f773f47ddce51f77380b1dc9d1f772587ddc891f771d097dc3520680a881a0291f7704881a01180af04081a008 i) else (hintBucket 0x385fb323098f2745c3820110bcb0326400 0x85de242c7770485ddbe21776e085dd62217758485dd52217753085dcfe2c773f40014fc21773a885dce92177380b1dca1217727885dc8a217721485dc7e21771f606687c21771d097dc3521770c86be82a1afa0a46be81e1afa0207d62901f58890b1ddce1f587340049cc1f587247dddc21f5870606f9c01f586f47d61b81f585b47d616a1f585a40005681f585887d61611f585747d61561f585547d614c1f584347d61091f584047d60fd2c773c47d60ea1f583a47d60e01f582787d609d1f58258b160951f582287d60851f581f87d607d81991f07d60741f581347d604a2f7a124000c481afa104c1f43d307d0a8c1f42981110a07d601e307d044c1f4082afa6e0abe9512afa530abe8f62afa3d4abe8ea2afa380abe8912afa224abe87e2afa1f4abe8742ae50d4c1f41e2afa064abe812307d046066010307d0207d62242c776f47d61b81f585887d61611f585587d614c2c773f47d60f51f583a87d60e91f58380b160a11f582587d60951f582287d60851f581f87d607d81971f07d60741afa0d8abe83581bc0d06be82a1afa0a60440281afa0786be8081f58890b1ddc21f586e07d615e1f585547d61521f585307d61012c773c47d60ea1f583a47d60e02c582547d608a1f582147d607e1f581f606587c1f581d07d60411f580f86be8362df70d46be82a1afa0a6043c281afa0786be8081f588907d61be1f586f47d61b81f585307d61011f583d47d60e01f582447d607e1f581f606547c1f581d07d60411f580f86be81e1afa0207d62242c777087d61b81f585787d61562c775447d614c1f58404b1dcf11f58380b160951f582287d60851f581f87d60741f581047d603e1afa0a86be82980b40a06be81e1afa0207d62241f586f87d61b82c77588b1dd561f585307d61011f583f87d60f21f583a87d60e91f583807d60a11f58278b160891f581f87d60791f581d07d603e1f580d47d60321afa0786be81d810e0706be808 i)))) else (if Nat.blt j 60 then (if Nat.blt j 58 then (if Nat.blt j 57 then (hintBucket 0x226e97318b160d47b3031961349874e800 0x1f588907d61b81f58584b1615e1f775587d614c1f583d4b1dce51f583807d609d2c582247d607e1f581d0bde8412f7a0d4bde81e2f7a0207d62241f587047d61b82c775887d616100125807ddd561f585307d61021f584047d60f52c773947d60e01f582747d60952c582247d607e1f581d07d60411f580f8bde8352f7a078bde8082f7a890bde9c22f7a6e0bde9522f7a5440009502f7a530bde9022f7a3f8bde8f62f7a3c8bde8f12f7a380bde8a12f7a244bde8741afa104ab943528ed074abe8192f7a048a3b4081f588960722241f5870e071dc21f586fc7d61b9001a6e07d616381c65887d615f1f5855c0069561f5854c0049511f5853607154c1f5840c0055011f583fc7d60f71f583cc0014f11f583840054e01f5828e06e0a11f5827c7d609780952547d60931f5822c7d608700042147d607f00151f87d607b1f581d60624742f7a10c000c412f7a0fcbde82b81c40a8000c2980b70a07d60272f7a07c00541e1f5806ca3b4132f7a03cbde80900030207d62242c777087d61b81f585787ddd511f585307d61011f583f87d60f61f583d47d60e61f583807d60a11f58278b160951f582247d60791f581d07d603e2f7a0a4bde81e2f7a07604501c2f7a0207dde242c777087dddbd1f776e07ddd4c1f774047ddcfe1f773d87ddcf51f773a87ddce01f772847ddc9e2c7725485dc891f771e47ddc741f770f897dc292f7a078bde81d2f7a0207d62241f586f87d61b81f585787d614c2c774087ddcf61f583d47ddcea1f583807d60a11f582787d60912c581f47d60741f580f8bde8352f7a0a4bde8081f588940006241f5870c7d61bf00156f87d61b981c26e07d616300055887d615f1f5855e0705561f5854c7d614d001a5307d610300014047d60ff00013f87d60f781c03d87d60f31f583ac0068ea00063a47d60e71f583840018e01f5828c0054a11f5827c00549e1f5825e06dc951f5824c7d608b80942247d60871f581fc7d607b00011e47d607581881d07d60432f7a0fc000c3e2f7a0dc000c352f7a0ccbde81f0006078000c1d81120707d601b2f0004cbde80f2f7a024000c08 i) else (hintBucket 0x5e69992e989126470242f3709ca8244800 0x1f588960756241f5870e0751c21f586fe074dbd1f586e60741b81f5858e073d621f5857c7d614d00135307d6103001a4047d60ff1f583dc0068f51f583cc7d60eb1f5839c7d60e1001a3807d60a381b92847d609f1f5825c7d609300042447d608b1f5821c7d607f001a1fa067c7d1f581ec7d6075818b1d0bde8430003104bde83f2f7a07c00681e1f5806cc1f4132f7a03cbde80900030207d62241f587047d61be1f586e07ddd621f58584b161521f585307d61011f583f87d60ea2c773947d60e01f58274b160891f581f87d607d81ab1f07d60742f7a104bde8352f7a078bde81d80b6070bde8081f58a407d62241f58734b161ca1f58724004dc81f777087d61c11f586f47d61b81f585b87d616d81c65b07d61691f585887d616181cd5807d615d1f585587d61551f585307d60fe1f583f47d60f62c773c47d60ea1f583a47d60e01f582b47d60a91f582847d609d2c582547d60851f581f87d607d81aa1f07d60742f7a134bde8492f7a104bde83d2f7a0a8bde82981190a0bde81e2f7a07602d41c2f7a0207d62242c587047d61b81f585887d61611f585487d614c2c773f47d60f61f583d47d60e91f58380b160a11f582547d60851f581f87d607d81a91f07d60742f7a0d4bde82a2f7a0a60460282f7a078bde8081f588907d61b81f58584b1615e2c585487d614c2c773947d60e01f58274b160891f581f87d607d81a81f07d60742f7a104bde8352f7a078bde8081f58896072e241f5870c7d61bf001a6f87d61b9001a6e07d616381ca5887d615f1f5855c00695600065547d61531f5853400194c1f583dc7d60f300053c47d60eb00153a47d60e71f583840054e01f5828e06d0a11f5827c7d609780962547d60931f5822c7d608700012147d607f00151fa06cc7d81a61f07d607b1f581d60628742f7a10c000c412f7a0fcbde82b00060a8000c2981160a07d60272f7a07c00541e1f5806c6df4132f7a03cbde80900030207d62241f776f47d61b81f58588b1dd5d1f585487d614c2c773f47d60f51f58380b160a11f582547d60851f581f87d60742f7a0d4bde82a2f7a0a602e4282f7a078bde8081f778907dddb81f77588b1dd5d1f775587ddd4c2c773f47ddce02c7728485dc951f772147ddc7e1f771d097dc352f7a0a8bde8292f7a078bde808 i)) else (if Nat.blt j 59 then (hintBucket 0x16399218488a04040161a8b0a8b8264c00 0x1f586e07ddd511f585307d60e91f583807d607e1f581f47d60742f7a0a4bde81e2f7a0207d62241f586e07d615e1f5857607595c1f585447d614c1f584047d60e91f583807d609d1f582247d607e1f581f47d60742f7a0a4bde81e2f7a0207d62241f586e07ddd561f585307d61011f583f87d60f51f583807d609e1f5827400109c1f581f87d607d1f581d0bde8352f7a078bde8081f588907d61b81f585547d614c1f584047d60ea1f583a47d60e01f582287d60891f581f87d607d1f581d0bde8292f7a078bde8081f586e07ddd561f585307d60f51f583807d607e1f581f47d60742f7a0d4bde81e2f7a020bde9b82f7a554bde94c2f7a380bde8952f7a224bde8741afa0d481a0122460044c1f4081f588907d61c21f587060749c01f586e07d61621f585587d61551f585307d61011f583d47d60e01f582847d60911f581f87d607d1f581d0bde8412f7a0d8bde83581d10d0bde81e2f7a0207d62241f586e07ddd621f585747ddd561f585447d614c1f583f87d60f51f583a47d60e01f582547ddc851f581f87d607d1f581d0bde8352f7a078bde808 i) else (hintBucket 0x6e6f1a311e90e54722a2e95120a866cc00 0x7dde2581e18907dddb981e06e07ddd6300095880019611f7757c7ddd5781d95587ddd531f7753400194c1f7740c7ddcff81df3f80014fd00053f07ddcf71f773cc7ddceb00063aa071ce91f7739c7ddce181c13807ddca300122847ddc9f1f7725e06f8951f7724c7ddc8b1f7721c0004851f771fe06bc7e81a21f47ddc7b1f771d60638742f7a0dc000c352f7a0ccbde82b00060a8000c291f7709cbde81f80bb0787ddc1b307d04cbde80f2f7a024000c081f588907dddbd1f586e07d61611f585787d61521f58530b1dcfd1f583d47d60ea1f583a47d60e02c582847d60951f582147d607e1f581f47d60742f7a108b7dc412f7a0d4bde82a2f7a0a6047c282f7a078bde8081f588960776241f5870c004dc21f586fc7d61b900016e07d616381d85887d615f1f5855c0005551f5854c0005521f5853400194c1f5840c0069011f583fc7d60f71f583cc0014f11f583ac0018ea001a3a47d60e71f583840068e01f5828e06e8a11f5827c7d609700132547d60931f5822c7d608700012147d607f001a1fa06847d1f581ec7d6075818d1d0bde8430003104bde83f2f7a0dc001c3600030d4bde82b00060a8000c29811e0a07d60272f7a07c00681e1f5806cc1f4132f7a03cbde80900030207d62241f777087d61b81f585887d61611f585587ddd511f585307d61012c773c47d60e91f58380b160951f582147d607e1f581f47d60742f7a104bde8292f7a078bde8081f588907dddc21f587047d61b81f585787d615d1f775447d614c1f58404b1dcf11f583a47d60e01f58274b160951f581f87d607d1f581d0bde8412f7a0a4bde81e2f7a0207dde241f777087dddc11f776e07ddd4c1f773f8b1dcfd00053f07ddcf51f773a47ddce02c772847ddc911f772247ddc7e1f771f47ddc742f7a0d4bde8292f7a078bde8081f588907d61b81f775887d615d1f775587d614c1f584047d60f52c773947d60e01f58274b160891f581f87d607d1f581d0bde8412f7a0d4bde82a2df70a4bde81e2f7a0207d622581db8907d61b981da6e07d6163000a58a0751611f5857c7d615781d95587d61531f5853607614c1f5840e0719011f583fc7d60f781cd3d47d60f31f583ac7d60e700053947d60e181c03807d60a31f5827c00109d1f5825c7d60931f5822e025c891f5821c7d607f81ae1fa06807d1f581ec7d6075818c1d0bde8430003104bde83f2f7a0dc000c352f7a0ccbde81f80ba0787d601b307d04cbde80f2f7a024000c08 i))) else (if Nat.blt j 62 then (if Nat.blt j 61 then (hintBucket 0x326e1930cb958e87252249a0bcc82c5800 0x7dde241f776e07ddd5e1f7757400055c1f775587ddd551f775307ddd012c773c47ddcea1f773a47ddce01f77284b1dc951f772147ddc7e1f771f47ddc742f7a104bde8352f7a0a8bde8292f7a078bde8081f588907dddbd1f586e07d61621f585847d61521f585307d60fe2c773f40014fc1f583a87d60e91f58380b160a11f582547d60851f581f87d607d1f581d0bde8352f7a0a8bde82981230a0bde81e2f7a0207d62241f776f47d61b81f585887d61611f585487d614c2c773f47d60f51f583a87d60e91f58380b160a11f582147d607e1f581f47d6074307d0d4c1f42a307d0a60488281f58078c1f4081f588960776241f5870c7d61bf81e66f47d61b900016e07d616381d55880019611f5857c7d61571f5854c0005521f5853400194c1f5840c7d60ff00053f47d60f781e53d47d60f31f583ac0018ea81c83a47d60e71f583860708e01f5828e0268a11f5827c7d609781e42547d60931f5822c7d608700012147d607f81b01fa06907d1f581ec7d6075818f1d0bde83700030d4bde8332f7a0ac00182a00030a60484281f5809cbde81f80bc0787d601b307d04cbde80f2f7a024000c081f58a407d62241f586f87d61bd1f586e07d616e1f585b607516c1f585a47d61621f585847d61561f58556073d541f775447d614c1f584347d610a1f584240055081f584047d60f51f773c47d60ea1f583a47d60e01f582b47d60a91f582847d60951f772447d60851f581f87d607d1f581d0bde8412f7a0a8bde82981200a0bde81e2f7a0207dde241f777087dddb81f775887ddd611f775587ddd511f775307ddcf61f773d47ddcea2c773947ddce021772847ddc912c772247ddc7e1f771f47ddc7425f7104bde8362f7a0d4bde82a2f7a0a4bde81e2f7a0207dde241f776f87dddbd1f776e07ddd621f775847ddd521f775307ddcfe2c773f40014fc1f773a87ddce91f77380b1dca121772547ddc851f771f87ddc7d1f771d0bde8352f7a0a8bde8292f7a078bde8081f778907dddb81f775887ddd612c775747ddd561f775307ddcea1f773a47ddce02c772847ddc9d21772547ddc851f771f87ddc7d1f771d097dc352f7a0a8bde8292f7a078bde808 i) else (hintBucket 0x167714368998e4cb42c4f38199c05cb800 0x97ddb82c7754897dd4c25f73d897dcea25f738097dc7e25f71f497dc74307d074c1f40825f789097ddbe25f76e097dd5e25f753097dd0225f73d897dcf525f73a897dce025f728497dc9e25f724897dc9181ee24097dc7e25f71f497dc74307d074c1f40825f789097ddc225f76f497ddb825f753097dd0125f73f897dcf625f73d497dcea25f738097dca125f727897dc9525f722497dc7925f71d0c1f41d307d02097de242c776f897ddb825f758497dd5e25f755897dd4c25f740897dcf625f73a897dce525f738097dca12df725497dc8525f71d0a3b42925d7074a3b40825f789097ddbe25f76f497ddb82c77578b7dd5225f753097dd0125f73f897dcf625f73a897dce025f728897dc9525f724897dc8a25f71f897dc7d25f71d0bc001d2f00044bc000825f789400062425f770c97ddbf00116f897ddb981ef6e097dd63000258497dd5f000257897dd5781ed55897dd5325f7534001d4c25f740c00110225f73fc97dcf781ec3d897dcf325f73ac001cea00063a497dce725f73840018e025f728c0044a125f727c00449e25f725c006c9525f724c97dc8b25f721c00088525f71fc00187e81eb1f497dc7b25f71d607a87425f710cc1f43f307d0ac000c2925f709cc1f41f000307497dc1b2d7e04c85dc0f307d024000c08822a896089a24000770e0879c200026fc001db900076e0001963821658800055f000655c001d560006554000553000653400194c821440e03950100153fc0008f700023cc0008f100063ac0018ea82103a40004e70015386082ce0820928e026ca1001127c001c97000725a080c95000224c00048b000121c00048582021fe07e47e81f01f400447b00111d607a47400030dc000c3500020cc000c2b00030a4000427000307c000c1b000304c000c0f0003024000c081f778b87d622d81e08b07d62291f588907d61c21f586f87dddbd00136f07d616e1f585b607696c1f585a47d61621f585847d61551f585487d615100015407d614c1f584347d61092c773f47d60f51f583c47d60ea1f583a47d60e01f582b47d60a92c582847d60951f582447d60851f581f87d607d1f581d0bde84d2f7a124bde8352f7a0c4bde82a2f7a0a60490282f7a078bde808 i)) else (if Nat.blt j 63 then (hintBucket 0x2a5610270711c64751c3399139b0306000 0x97de2425f76e097dd6225f758497dd5625f753097dcfe25f73f607dcfc25f73a897dce525f738097dca125f725897dc9581f225097dc8525f71d0918029246004491800825f789097ddb825f758897dd6125f755897dd4c25f73f497dce525f738097dc9d25f725897dc8925f71d0918029246004491800825f76e0b7dd5225f753097dcf625f73a897dce025f7228b1dc89807b22097dc7d25f71d0bd801d2f60044bd800825f7890b7ddbe25f76e097dd6225f755897dd4c25f740897dd0181f440097dcf625f73a897dce925f738097dca225f728497dc962c7725601e89425f722497dc7925f71d09180292460074918011246002097ddb82c7755497dd4c25f73d897dcf525f739897dce025f724897dc9125f71f897dc7925f71d0c1f41d307d02097de2425f76e097dd6225f755897dd5581f2550b1dd5125f753097dcfe25f73d897dcf52c773c497dcea25f73a497dce025f7274b1dc9525f724497dc8525f71f897dc7925f71d0c1f429307d074c1f40825f789607e22425f770e07d9c225f76fc97ddb900076e097dd6381f558897dd5f25f755c001d56000655497dd5325f753400194c25f740c006d0125f73fc97dcf725f73cc0008f125f73ac0004ea25f739c0004e525f738607cce025f728e07c4a2001128601e4a025f727c97dc97001125497dc9325f722c97dc87000121497dc7500111d091803700030d497dc3324600ac000c2925f709c91801f246006cc1f413000304497dc0f2460024000c0825f789097ddc125f76f897ddb82c7757897dd5125f753097dd0225f73d897dcf525f739897dce025f728497dc9e25f7244b7dc8925f71f897dc7d25f71d0c1f435307d0a8c1f429307d074c1f408 i) else (if Nat.blt j 64 then (hintBucket 0x2a548e26cc9043874322db6094b81c3800 0x25f789097ddb825f758897dd6125f755897dd4c25f73f897dcfd81ff3f097dcea25f739497dce025f728497dc9625f725607ec9425f721497dc7420680a481a011206802097ddb82df754897dd4c25f73d897dcea25f738097dc8a2df722603248825f71f497dc743068074c1a011306802097de242df76f897ddb825f758897dd6181fd58097dd5625f753097dd0225f73d897dcea25f73a497dce025f728897dca125f7258b7dc9580c825097dc8525f71f497dc7420680a481a01d206804481a00825f76e0b7dd5525f753097dcf625f73d497dce625f738097dc9225f724497dc7e25f71e497dc742f7d074bdf40825f789097ddb825f757897dd5625f7554b7dd5125f753097dd0225f73d897dcf581fb3d0b7dcf125f73a897dce925f738097dc9d2df725497dc9125f722897dc8525f71e497dc742f7d0a4bdf41d2f7d02097de25820189097ddc3820070897ddbf25f76e4001db825f758e07f96225f757c97dd57000755800195525f754c97dd4d000653097dd03001c40497dcff25f73dc0008f625f73cc0008f125f73ac97dce7000139497dce181fc38097dca381fa2880054a180c728097dc9f25f725c97dc93000224497dc8b001522497dc8725f71d400547420680dc000c3525f70cc81a02b00030a497dc27206807c81a01b2f7a04c000c11217703c81a009000302097de2425f76f497ddb825f758897dd6125f754897dd4c25f73f4b7dcf525f73a897dce525f738097dca12c7725497dc9225f721497dc74246010491803624600d4918029246004491800825f76e097dd5625f753097dcea25f73a497dce025f725897dc9525f721497dc7d25f71d0bd80292f60044bd8008 i) else (hintBucket 0x1e61912c8993ecc6c6e1a97078801c3800 0x25f789097ddb825f758897dd5d25f755897dd4c25f740497dcf525f739497dce025f727497dc7d25f71d0856029286502097de2425f770897ddb825f758897dd5225f754400355025f7530b7dd0125f73c497dce02c7728497dc8525f71d085603525d70a4a1940825f7890b7ddbe25f76e097dd6225f755897dd4c25f740497dcfe25f73d897dce925f739897dce025f7284b1dc9525f71e497dc7421580a4a1941d286502097de25820889097ddc3001270897ddbf25f76e6081db825f758e08196225f757c97dd57000155497dd53000154897dd4d000653097dd03001b40497dcff25f73dc97dcf300053c497dceb00063aa0814e925f739c97dce1820438097dca3001128497dc9f25f722c97dc87000121497dc7f00111f497dc7b25f71d400447421540dc000c3525f70cca1942b00030a497dc27286507c85dc1b307d04c97dc0f2865024000c0825f7a4097de2e25f789097ddce25f770897ddc125f76e097dd6e2df75b400596c25f75a897dd6225f757897dd5d000257097dd5625f754897dd51000154097dd4c25f7438b7dd0d001b43097dd0a25f740897dcfe25f73f40008fc25f73d897dcf525f73c897dce025f72b8b1dcad001c2b097dcaa25f728897dca125f727897dc9625f724897dc91000124097dc7a25f71e497dc740003104000c3500030a4bde825000307485dc19000304497dc0d2beb02097de2425f76f497ddb825f758897dd6125f754897dd4c25f740897dcfd2df73d497dce525f738097dc9d2df725497dc9225f722497dc74206810481a03620680d481a029206804481a00825f789097ddb825f758897dd6125f755897dd4c25f73f497dce525f738097dc9d25f725897dc8925f71d081a029206804481a00825f76e097dd5625f753097dcf625f73d497dce525f738097dc8a25f722497dc7e25f71d0bde8292f7a074bde808 i)))))))) else (if Nat.blt j 98 then (if Nat.blt j 81 then (if Nat.blt j 73 then (if Nat.blt j 69 then (if Nat.blt j 67 then (if Nat.blt j 66 then (hintBucket 0x26620b2e4a14ae06d302aaa0aca82c5800 0x97de2425f770897ddbd25f76e097dd4c25f740497dcfe25f73d897dcf525f73a897dce025f728497dc9e25f725497dc8925f71e497dc742f7a074bde80825f76e0b7dd5225f753097dcf625f73a897dce025f71f897dc7d25f71d0bde81d2f7a02097de2425f76f897ddb825f757897dd4c25f740897dcf625f73d497dcea25f738097dca125f727897dc9225f724608349025f71f897dc7d25f71d0bde81d2f7a02097de25000189097ddc325f76fc0055be25f76e6083db825f758c00156225f757c97dd57820e55897dd5325f7534001d4c25f740c00050125f73fc0004fe25f73de0830f625f73cc97dceb00073a80018e925f739c97dce1000638097dca3001528497dc9f001527897dc97001c25497dc9325f722c001c8a820422497dc8725f71fc97dc7b00011e497dc7581ea1d085dc432f7a0fcbde82b00030a497dc272f7a07c000c1d25f706cbc001325f703cbde809000302097de242c7770497ddbe25f76e097dd6225f758497dd5225f753097dcfe2c773f40070fc25f73a897dce925f7380b1dca125f727897dc8a25f721497dc7e25f71f607c87c25f71d0abe8292afa02097de9025f789097ddce25f77340049cc25f772497ddc225f77060829c02c776f497ddb825f75b497dd6a25f75a400056825f758897dd612c7757497dd5625f755497dd4c25f743497dd0925f7404b1dcfd25f73c497dcea25f73a497dce025f727897dc9d25f725897dc9525f722897dc8525f71f897dc7d81f11f097dc742afa0d4abe8292afa02097de2425f76f497ddb825f758497dd5e25f754897dd4c25f73f4b7dcf525f73a897dce925f7380b1dc9525f721497dc7d25f71d085604128650d8a1943528650a4a1940825f789097ddc225f76e097dd6225f755897dd55001455097dd4c2df740497dcf125f73a897dce925f7380b1dca125f725897dc9525f721497dc7d25f71d097dc3528650a4a19408 i) else (hintBucket 0x6463982bd510a54701e309612d98306000 0x97de25821c89097ddb9821b6e097dd63000d588001d6125f757c97dd57000d55897dd5325f7534001d4c25f740c00510125f73fc97dcf782153d497dcf325f73ac97dce7000239497dce1820c38097dca325f727e08689e0004276085c9c25f725c97dc9325f722c001c8a820622497dc8725f71fe07f87e81f51f497dc7b25f71d607b0742f7a0ac000c2925f709cbde81f217706cc1f41325f703cbde809000302097de242df770497ddbe25f76e097dd6225f758497dd5225f7530b7dd0125f73f897dcea25f739497dce025f7278b7dc9d001b27097dc8a25f722497dc7e25f71f607ec7c25f71d0bde8292f7a02097de9025f789097ddcd25f772897ddc9000272097ddc225f7704b7ddbd25f76e097dd6e25f75b400516c25f75a497dd6225f75860855602df757497dd5625f755497dd4c25f73f897dcfd25f73d897dcf125f73a897dce925f738097dcad25f72a497dca12df727497dc9625f725497dc8525f71f897dc7d81fa1f097dc742f7a0d4bde8292f7a02097de2425f76f497ddb825f758897dd5d25f754897dd4c25f73f4b7dcf525f738097dca225f7284b1dc9525f721497dc7e25f71d0bde8412f7a0d8bde83525d70a4bde80825f789097ddb825f758897dd5d25f755897dd4c25f73f497dce025f728497dc9525f721497dc7e25f71d0975c292f7a02097de2425f770497ddb825f758897dd61001258097dd5625f753097dd0225f7404b7dcf525f739497dce025f7274b1dc9525f722897dc8925f71f897dc742177104bde8292f7a02097de25821389097ddc3821270897ddbf25f76e4001db825f758c00516225f757c97dd57000255897dd53000254497dd4d821153097dd03001540497dcff25f73dc97dcf300023c497dce1001538097dca3001c28497dc9f25f725c001c96820525497dc9325f722c97dc87000421497dc7f00151f897dc7b25f71d607ac742f7a0dc000c3525f70cc97402b00030a485dc272f7a07c85dc1b28ed04c97dc0f2f7a024000c0825f789097ddc225f76e0b7dd5e25f754497dd4c25f740497dcfe25f73d897dcf525f739897dce025f728497dc9e25f725897dc952c7722497dc7925f71d0bde8352f7a0a8bde8292f7a074bde808 i)) else (if Nat.blt j 68 then (hintBucket 0x64478c20cc0d6605326200f0c478448800 0x97de25822489097ddb982236e097dd63000d58800196125f757c97dd57000d55897dd5325f753400194c25f740c97dcff82223f80014fd821f3f097dcf725f73cc97dceb00063aa0848e925f739c97dce1820e38097dca3001228497dc9f25f725e08289525f724c97dc8b25f721c00048525f71fe08007e81f61f497dc7b25f71d607b4742f7a0ac000c2925f709cbde81f217706cc1f41325f703cbde8090003020bde9b82f7a558bde94c2f7a394bde8e02f7a214bde874307d0a8a194292068048918011307d02097de2425f770897ddb825f758897dd6125f755897dd5125f753097dd0125f73c497dce925f738097dc9625f725497dc8a25f721497dc7e25f71f497dc742f7a0d4bde82a2f7a0a60874282f7a02097de2425f770897ddc125f76e097dd5e25f757497dd5125f753097dd0125f73c497dce925f738097dc9e25f727608649c25f725897dc9525f71f897dc7d25f71d0bde8352f7a0a8bde8292f7a02097de2425f76e097dd6225f758497dd5d25f755897dd4c25f740497dcfd25f73d497dce525f738097dc8a25f722497dc7e25f71f497dc742f7a0a4bde80825f76e097dd5125f753097dcf12df73a497dce025f725897dc9525f71f897dc7d25f71d0bde8352f7a0a8bde8292f7a02097ddb825f755897dd4c25f73a897dce525f738097dc962df7254006c9425f722897dc8525f71d0bde8292f7a044bde80825f76e60865b825f755c00355625f754c97dd4d000753097dcf7001b3d497dcf325f73ac97dce7000239497dce1820d38097dc9725f724c97dc8b000722800108925f71fe08607e00041f497dc7500041d0bde82b00030a497dc272f7a07c85dc1b307d04c97dc0f2f7a024000c08 i) else (hintBucket 0x76478c20cc0d6605326200f0c478448800 0x25f7894001e2425f770c97ddbf00026f497ddb900016e097dd63000758800196125f757c97dd5725f754c00055225f753400194c25f740c97dcff00023f497dcf782293d497dcf325f73ac0018ea82133a497dce725f7386083ce025f728c001ca2820828497dc9f25f725e08a09525f724c97dc8b25f721c00048525f71fe08047e81f81f497dc7b25f71d607bc742f7a10c000c4125f70fcbde83782270d8000c352f7a0ac000c2925f709cbde81f217706cc1f41325f703cbde8090003020bde9b82f7a558bde94c2f7a394bde8e02f7a228bde8892f7a1d0abe8252068048918011307d02097de2425f770897ddb825f758897dd6125f755897dd5125f753097dcf625f73d497dcea25f739497dce025f728497dc9125f722497dc7e25f71f497dc742f7a0d4bde82a2f7a0a60894282f7a02097de2425f76f897ddbd25f76e097dd6225f758497dd5225f753097dcfe25f73f60884fc25f73a897dce925f738097dca125f725497dc8525f71f897dc7d25f71d0bde8362f7a0d4bde8292f7a02097de2425f76e097dd6225f758497dd5d25f755897dd4c25f73a897dce925f738097dca125f727497dc9525f721497dc7e25f71f497dc742f7a0a4bde80825f76e097dd5225f753097dcea25f73a497dce02c7725497dc8525f71f897dc7d25f71d0bde8362f7a0d4bde8292f7a02097ddb825f755897dd4c25f73a897dce525f738097dc962c7725400709425f722897dc8525f71d0c1f429307d044c1f40825f76e60885b825f755c00355625f754c97dd4d000653097dcf725f73cc97dceb00063a80014e925f73840014e025f725c00709525f724c97dc8b25f721c00048525f71fc00147e82201f497dc7581ee1d0bde82b00030a497dc272f7a07c85dc1b307d04c97dc0f2f7a024000c08 i))) else (if Nat.blt j 71 then (if Nat.blt j 70 then (hintBucket 0x328d313a6e91860745824190bcc82c5800 0xbdea2425f7708c1f5b825f7554b7dd52307d530c1f501307d3f8c1f4f6307d3d4c1f4ea307d380c1f4a1307d27897dc952df7224adf4792fe31d0c1f43e25f70d4c1f432307d078c1f41d2fe3048c1f4082f7aa40b7de2e2c778a8c1f62425f773885ddca307d6e0c1f56d307d5a8c1f562307d5860639602df7574c1f556307d55608bd5425f7544c1f54c307d438c1f502307d40604a1002df73f4c1f4f6307d3d608b8f425f73c4c1f4ea307d3a4c1f4e0307d2b4c1f4aa2df7284b1dc9d25f725485dc912b7d2149bc47e28ed1f4bc0074307d128c1f43225d40c4c1f42a307d0a4c1f41e307d074b5f812307d020bdea91825fa40bdea25825e890bde9cf825c738001dcd81de730bde9cb0002724bde9c3825b708001dc18257700bde9bf00026f4bde9b900076e0bde96f824e5b800196d81785b0bde96b00015a4bde963824c5880019618246580bde95f0001574bde95700075580019552f7a54cbde94d0006530bde90f80e6434bde90b0005424bde9038245404bde8ff00153f4bde8f72f7a3cc0008f12f7a3ac0018ea82423a4bde8e72f7a38608fce02afa2be0270ad307d2ac0010a9307d28e08f8a1307d27c00449d307d25c001c96823b254bde893307d22cabe887000121608e07f82341fa08c07d2f7a1ecc1f475822d1d0bde83f00030f8000c3d2f7a0dc001c3600030d4bde8332f7a0ac00182a00030a4bde8272f7a07e02f41e2f7a06cc1f4138070048bde80f2f7a024000c082f7a890bde9c22f7a704bde9b825f7578bde95d2f7a544bde94c2f7a408bde9012f7a3d8bde8f52f7a398bde8e02f7a244bde87e2f7a1f4bde874307d0d8a194352afa06481a0122460044c1f40825f78b897de2d82238b097de2925f789097ddc225f76f897ddbd00026f097dd6e25f75b6086d6c25f75a497dd6225f758497dd5525f754897dd51000154097dd4c25f743497dd0925f73f497dcf525f73c497dcea25f73a497dce025f72b497dca925f728897dca125f725497dc9125f721497dc7e25f71f497dc742f7a104bde8362f7a0d608ac342f7a0a4bde8082df7890b7ddbd2df76e0b7dd622df7584b7dd522df7530b7dcfe2df73f40008fc2df73a8b7dce92df7380b7dca22df7284b7dc952df7214b7dc7e2df71f4b7dc742f7a104bde83523d70a4bde81d2f7a020b1de242c776f4b1ddb82c77588b1dd612c77548b1dd4c2c773f4b7dcf52c773a8b1dce92c77380b1dca22c77284b1dc862c772140004842c771f8b1dc7d2c771d07d6041307d0d4c1f429307d044c1f4082f7a890bde9bd2f7a6e0bde9622f7a574bde94c2f7a408bde9012f7a3c8bde8e92f7a398bde8e02f7a274bde87e2f7a1f4bde874307d108a194412afa06481a0122460044c1f408 i) else (hintBucket 0x367b21355a1426c86303721135a0326400 0x81a22425f7704b7ddbe20686e081a162206858481a156206853081a0fd30683a881a0e5206838097dca12f7d258b7dc9580cb250bde8852f7a1d097dc4120680f881a02a20680a481a01e2f7a04881a01180bf04081a00825f7890b7ddc225f7704000dc02c776f897ddb825f757897dd5625f7554b7dd5125f753097dd0225f73d897dcf581413d0b7dcf125f73a897dce925f738097dc9d2df725497dc9125f722897dc8525f71e497dc7425f710497dc3e2f7d0a8bdf4292f7d078bdf41d2f7d02081a290206889081a1ce206873606bdcc2df772481a1c2206870608ddc025f76f481a1b820685b881a16d81485b0b7dd69206858881a161823658097dd5d206855881a1552068530b7dd0d206842497dd0120683f4c1a0f620683c481a0e52068380bdf4ae2df72b60328ac2c772a4bdf4a225f728608d4a02177274bde8912f7a224bde87420680f897503d20680d881a03520680a881a0292068078bde812206804602f810206802091822425f7704b7ddbe24606e0918162246058491815624605309180fd2f603a89180e5246038085dca1307d258b1dc95807d250c1f485307d1d097dc4124600f891802a24600a491801e307d0489180118073040918008246089097ddc12df76f89181b82460588918161246055891814c24603f49180e5246038097dc9d307d258c1f489307d1d097dc4124600f891802a24600a491801e307d04891801180720409180082177890b1ddc225f7704000dc02df76f885ddb8217758885dd5621775560669542df754485dd4c21773f885dcf621773d4b7dcf121773a885dce9217738085dc9d2df725485dc91217721485dc7e21771e485dc7425f710485dc3e307d0a8c1f429307d078c1f41d307d02091829024608909181ce24607360689cc2df77249181c2246070608cdc025f76f49181b824605b891816d81345b0b7dd692460588918161823258097dd5d24605589181552460530b7dd0d246042497dd0124603f49180f12f603a89180e52460380c1f4ae2c772b601f0ac2df72a4c1f4a2217728608c4a025f7274c1f495307d214c1f47424600f897503d24600d891803524600a89180292460078c1f412246004601c4102460020bdea2421776f8c1f5b82c7757897dd552df7548c1f54c307d408c1f4f6307d3d4c1f4ea307d380c1f4a1307d27885dc9126f11f8a3b47d30ec1d0c1f43e25f70d4c1f432307d078c1f41d30ec048c1f408 i)) else (if Nat.blt j 72 then (hintBucket 0x6e4a961fcb0d2b83b1019840bcb8306000 0x2177a40b1de2e25f78b4000e2c2df78a885de2900038a085de24217773885ddcd823d73097ddc9217770885ddc181be700b7ddbd21776e085dd6d21775a897dd6900015a085dd622177584b7dd5d217755885dd55217753097dd0d2177424b7dd012c773f485dcf121773a885dce92177380b1dca12177278b7dc9d217725885dc95217722885dc8521771f885dc7d82311f085dc7425f713485dc4a25d41246be8361afa0d46be82a1afa0a46be81e1afa02085de2425f7704b7ddbe21776e085dd61217757885dd56217753085dcfd21773a885dce92177380b1dc95217721485dc7d21771d097dc4121770f8a1e82a287a0a4a1e81e287a020a1962425f7704b7ddbe28656e0bde96225f7574abe956286553097dd012df73d4bde8e5286538097dc9d307d1f4c1f47425f7104a1943e28650a8ab94292865078c1f4122865020a196902865890abe9ce2c777340049cc2df7724a1e9c2217770608f5c025f76f4a195b828655b8a1956d81545b0b7dd692865588a19561823c58097dd5d2f65554a195522865530b7dd0d2c7742497dd0121773f4bde8f128653a8a194e92865380b1dcad2df72a485dca125f7274639485307d1f4c1f47428650f897503d28650d8ab943528650a8a194292865078c1f4122865020adf55c25f74307ddd0023f73d0b7dce82afa240b1dc7c2df7070bd95002f643d097dce821771f07dde3830ec8b08fddd82fe3730b7dd78823a5d097dd6c82395a0bde95c2afa540b7dd182c7745097dd0c2177420adf4fc2c772e0b7dcb421772b097dca82afa24201d42880c107201d010206889097ddc12df76f881a1b8206858881a161206855881a14c20683f481a0e5206838085dc9d2f7d258bde8892f7a1d097dc4120680f881a02a20680a481a01e2f7a04881a01180c004081a008 i) else (hintBucket 0x767a372f4b14e58915c3199128c862c400 0xbdea25824b890bde9c30003704bde9bf00016f8bde9b9824a6e0bde9638249588001d612f7a57cbde9578247558bde9532f7a534001d4c2f7a40e090d012f7a3fcbde8f780e73d4bde8f32f7a3acbde8e70002394bde8e18240380bde8a3307d27c00109d2afa25cc1f493307d22c001c8a823c224bde8872fe31fe08d87e82321f4bde87b307d1d608b8742f7a10c000c412f7a0fc000c3e2f7a0ac001c2a00030a4bde8272f7a07e03081e2f7a06cc1f4138076048bde80f2f7a024000c0825f7a40b7de2e25f78b4000e2c2c778a897de2900038a097de2425f773497ddca25f77240009c825f770897ddc12df76f497ddb825f75b897dd6d82435b097dd6925f758897dd61816b580b7dd5d25f755897dd5525f7530b7dd0125f73f8b1dcfd25f73d897dcf125f73a897dce925f738097dcad25f72a4b1dca12df727497dc9625f725497dc8525f71f897dc7d82351f097dc7425f713497dc4a2154124bde8362f7a0d4bde82a2f7a0a497dc122f7a020bdea2425f7704b7ddbe2f7a6e0bde9622177574bde9562f7a53085dcfd2f7a38085dca12c77254abe8852f7a1f8a3b47425f7104bde83e2f7a0a8bde8292f7a078a3b4122f7a02097de2425f7704b1ddbe25f76e097dd6125f757897dd5625f7530b7dcf525f739497dce025f727497dc8a25f722497dc7e25f71d097dc4125f70f8bde82a2f7a0a497dc122f7a020bdea902f7a890bde9ce2f7a736071dcc2df7724bde9c22f7a7060911c025f76f4bde9b82f7a5b8b7dd6d00145b0b1dd692f7a58897dd61824358085dd5d2f7a558bde9512f7a530b7dd0d2c7742497dd0121773f4bde8f12f7a380b1dcad2df72a485dca125f7274a3b4962865254abe8852f7a1f8a3b4742f7a0f897503d2f7a0d8bde8352f7a0a8bde8292f7a078a3b4122f7a020bdea242177708bde9b825f7554b7dd522f7a530bde9012f7a3f8bde8f62f7a3d4bde8ea2f7a380bde8a12f7a27885dc952c77224abe87930ec1d0bde83e25f70d4bde8322f7a078bde81d30ec048bde8082f7a89097ddbe2f7a6e0b7dd5e25f7554b7dd522f7a530bde9022f7a3d8bde8f52f7a3a8bde8e02f7a284bde89e25f72448bc07e28651f4bf8c742f7a0f897dc352f7a0c8bde81e2f7a074bf8c122f7a020bdea902c778b8b7de2a2f7a89085ddce25f7728bde9b82f7a5b8bde9622f7a5860705602df7574bde9562f7a55609055425f7544bde94c2f7a434bde90a2f7a408bde9018161400b7dcfd2f7a3d8bde8f582403d097dcf12f7a3a8bde8e92f7a380bde8ad2f7a2a8b1dca12df727485dc9525f72448bc08a2865224abe8792f001d0bde84a2f7a0c89750312f7a0a8bde8292f7a078bde81d2f00048bde808 i)))) else (if Nat.blt j 77 then (if Nat.blt j 75 then (if Nat.blt j 74 then (hintBucket 0x505c1a27960e46858361e950a080306000 0x2f7aa40bdea242f7a6e0bde96e2f7a5b4bde9622f7a58609556023f7574bde9562f7a55609515425f7544bde94c2f7a4348fdd012f7a3f497dcf521773c4bde8e52f7a380bde8aa307d2a6093ca82afa2848fdc9d217725497dc91307d228a1948920681f891807d307d1d0bde83225d40c4bde82a2f7a0a4bde81e307d048bde8082f7a890bde9c22f7a704bde9b82f7a584b7dd5e2f7a554b7dd522f7a530bde8fd2f7a3d4b7dce92f7a380a1e8a1307d244b1dc8920681f891807d307d1d0bde8412f7a0f8bde8352f7a0c8bde81e307d048bde8082f7aa40bdea2e2f7a8b4000e2c2df78a8bdea242f7a6e0bde96e2f7a5b4bde9622f7a5860765602df7574bde9562f7a5560935542f7a544bde94c2f7a434b7dd012c773f4bde8f52f7a3c4bde8e52f7a380c1f4a92c77284b7dc9d307d254c1f491307d228a1948920681f891807d307d1d0bde84d2f7a128bde8322f7a0c4bde82a2f7a0a4bde81e307d048bde8082f7a890bde9c22f7a6e097dd622df7584bde9562f7a544bde94c2df7404bde8f125f73a4bde8e0307d258a1949525f721481a07e24601f4c1f4742f7a0d8bde8352f7a0a8bde829821d0a0bde81e307d048bde8082f7a890bde9c22f7a704bde9b82df757897dd5d2f7a544bde94c25f7404bde8f12df73a4bde8e025f7274c1f496286525481a07e24601f4c1f47425f7104bde83e2f7a0d8bde8352f7a0a8bde8292f7a078c1f4122f7a020bdea242f7a6e0bde9612df7578bde9552df7548bde94c2f7a3f4b7dce92f7a380bde8a120681f891807d307d1d0bde8412f7a0f8bde8352f7a0c8bde81e307d048bde8082f7a6e097dd552c77548bde94c25f73d4bde8e92f7a38097dc912f7a1f8c1f47d307d1d097dc352f7a0c8bde81e307d048bde8082f7a89097ddc22f7a704bde9b825f75547ddd522f7a530bde8fe2f7a3f60920fc25f73d4bde8e92f7a380abe8a125f72447ddc8920681f891807d307d1d097dc352f7a0c8bde81e307d048bde808 i) else (hintBucket 0x2041181a8c0a4184c1620900c480428400 0x2f7a6e0bde94c2f7a3d497dce92f7a380bde892307d2460948902f7a1f8c1f47d307d1d097dc292f7a098bde81e307d048bde8082f7a8907dddc223f7704bde9b82f7a530bde8fe2f7a3f60958fc2f7a3d497dce92f7a380abe8a12f7a248c1f491825124085dc8920681f891807d307d1d097dc292f7a098bde81e307d048bde8082f7a890bde9c225f7704bde9b825f75848fdd5e2f7a53085dcfd2f7a3d48fdce92f7a38085dca12f7a248c1f4918250240abe88920681f891807d307d1d097dc412f7a0f8bde81e307d048bde808307d380c3b07425f7074c1f41a30ec048c1f4082f7a530bde8e02f7a1f8c1f47d82531f0c1f47425f70a4bde8262f7a078c1f4122f7a020bde9b82f7a530bde8f22f7a3c60948f02f7a380abe8952177224bde87e307d1f4c1f47425f70a4bde8262f7a078c1f4122f7a020bde9b825f7554b7dd522f7a53085dcf12f7a38085dc952afa224bde87e307d1f4c1f47425f70d4bde8322f7a078c1f4122f7a020bdea242f7a6e0bde9622f7a5860945602df7574bde9562f7a55609415425f7544bde94c2df7404bde8fd25f73d485dcf12f7a394bde8e02afa284b7dc9d217725497dc91307d228a194892f7a1f8c1f47d307d1d0bde83225d40c4bde82a2f7a0a4bde81e307d048bde808 i)) else (if Nat.blt j 76 then (hintBucket 0x6a7d213654162b08534359b140a876ec00 0xbdea902f7a8b8bdea2d81e08b0b7de292f7a890bde9ca2f7a724bde9c225f76f8bde9bd00026f0bde9b82f7a5b8bde96d817b5b0b7dd692f7a588bde9612f7a554bde95225f75440005502f7a530b7dd0d2c77424bde8fd25f73d485dcf12f7a3a8bde8e92f7a380b1dcad2df72a4c1f4a2286528485dc9525f7244abe88520681f891807d307d1d0bde8422f7a104bde8362f7a0d608ac342f7a0c4bde82a2f7a0a4bde81e307d048bde8082f7a890bde9b82f7a588bde9618256580b1dd5d2f7a558bde955824855097dd512f7a530bde9012c773f497dcf521773c4bde8ea2f7a3a4bde8e02c77284c1f49d217725497dc912afa214bde87e307d1f4c1f4742f7a0c89750312f7a0a8bde8292f7a078c1f4122f7a020bdea902f7a890bde9b82f7a5b8bde96d2f7a588bde96182555807ddd5d2f7a558bde955824755097dd512f7a530bde90a2f7a4260975082f7a4047ddcfd25f73d485dcf12f7a3a8bde8e92f7a380abe8ad1f77284c1f49d217725497dc912afa21481a07e24601f4c1f4742f7a0c89750312f7a0a8bde8292f7a078c1f4122f7a020bdea902f7a8b8bdea2d00038b0b7de2a2f7a890bde9b82f7a5b8bde96d2f7a588bde961817a580b7dd5d2f7a558bde955824d550bde9512f7a530bde9092df7404b1dcfd2f7a3d4bde8f12f7a3a8bde8e92f7a380a1e8ad2c77284b7dc9d307d254c1f4912afa21481a07e24601f4c1f4742f7a134bde84a2f7a0c8bde8312f7a0a8bde8292f7a078c1f4122f7a020bdea242f7a708bde9b825f7588b7dd612f7a558bde9512f7a530bde8f62f7a3d485dce52f7a380b1dca12afa24485dc8920681f891807d307d1d0bde8362f7a0d4bde82a2f7a0a60894282f7a078c1f4122f7a020bdea242df76f897ddbd2f7a6e0bde9622f7a584bde9522f7a53085dcfd2f7a3a8bde8e92f7a38085dca12c77254abe88520681f891807d307d1d097dc412f7a0f8bde8362f7a0d4bde82a2f7a0a4bde81e307d048bde8082f7a890bde9b82f7a584b7dd5e2f7a554b7dd522f7a530bde9012f7a380c1f49d2c7722481a07e24601f4c1f4742f7a104bde83e2f7a0d4bde8322f7a078c1f4122f7a020bdea25825a890bde9c30003704bde9bf00026f8bde9b982596e0bde96382585880019612f7a57cbde9578254558bde9532f7a53400194c2f7a40cbde8ff00053f4bde8f72f7a3ccbde8eb00063aa0910e92f7a39cbde8e18241380c1f4a3823d284c1f49f2afa25e027495307d24cc1f48b2afa21c00048530ec1fe08dc7e82331f4bde87b307d1d608bc742f7a10c000c412f7a0fc000c3e2f7a0ac00182a00030a4bde8272f7a07e030c1e2f7a06cc1f4138077048bde80f2f7a024000c08 i) else (hintBucket 0x3095373ccc9b454c52a583d1cde86cd800 0x2df7890b7ddc22df76e0b7dd5e2df7554b7dd4c2df7404b7dcfe2df73d8b7dcf500123d0b7dcea2df7380b7dca12df7258b7dc952df7224b7dc792df71d0b1dc3525f70a4a3b41e1f58074a3b4082df78940006242df770cb7ddbf00116f8b7ddb982696e0b7dd630002584b7dd5f0002578b7dd578268558b7dd532df7534001d4c2df740c0011022df73fcb7dcf782673d8b7dcf32df73ac0008ea2df739c0008e52df73860998e02df728c0044a12df727cb7dc970015254b7dc932df722cb7dc870002214b7dc7500151d0b7dc4328ed0fca3b43781eb0d4a3b43328ed0ac001c2a81890a4b7dc2728ed07e03141d2c7706cb5f8132c7703ca3b4098004020b7de242df76f8b7ddbd2df76e0b7dd612df7578b7dd562df7530b7dcfe2df73c8b7dce52df7380b7dca22df7254b7dc922df7228b7dc892df71e8b7dc741c5e0a87d60292f000746f9c1223d7044bc00082df7890b7ddbe2df76f4b7ddb82df7578b7dd562df7530b7dcfe2df7380b7dca22df7254b7dc922df7228b7dc892df71f8b7dc741f770a4c3b01d1be70488f5c1130ec020b7de242df76f8b7ddbd2df76e0b7dd622df7548b7dd4c2df73c8b7dce02df7284b7dc9e2df7258b7dc8a2df7224b7dc7e2df71d08fdc292fe30747178121f58044bf8c082df78940006242df770cb7ddbf00116f80055bd2df76e40005b82df758cb7dd5f0011578b7dd572df754c0055522df753609914c2df740c0009012df73fc0008fe2df73dc0014f62df73ccb7dceb82633a8b7dce72df7384001ce02df728c0010a22df727cb7dc970001254b7dc930001248b7dc8b8262228b7dc872df71fc001c7e00061f4b7dc7b2df71d40018742df710cbc003f2c770dcbc00332f000ae07a8292f0009cbc001f000707a06201d2df706cbc0013000604a0498112df703cbc0009800302000062500018900011c300116fc0045be827b6e609e1b8000258c000961000257c00095e000755e09d156000254c001d4d000753000110300044080004ff00063de09bcf600013cc0018eb00073a80018e9000139c0018e100063800010a3001128400449f001127a09b497826a254005493000222c000887000221400187f00061fa09947d00011ec00547582611d000104300030fe08b43781e90d4000c3300070ac001c2a81870a4000827000607c00181e812507400041b80c404c000c0f00030260008082f7aa40bdea2e2f7a8b609662c25f78a4bdea242f7a738bde9cd2f7a708b7ddbe2f7a6f40009bc2f7a6e0bde96e2f7a5b609296c25f75a4bde9622f7a584bde9552f7a548b7dd510001540bde94c25f743485dd092f7a3f4b7dcf52c773c4bde8ea2f7a3a4bde8e021772b497dca9307d288a194a12c77254b7dc912afa21481a07e24601f4c1f47425f7134bde84a25d4124bde8422f7a104bde8362f7a0d4bde82a2f7a0a4bde81e307d048bde808 i))) else (if Nat.blt j 79 then (if Nat.blt j 78 then (hintBucket 0x3268b0284d10e5073741c9509088264c00 0x2df7890b7ddc22df76e0b7dd552df7548b7dd4c2df7404b7dcfe2df73d8b7dcf52df7398b7dce02df7284b7dc9e2df7254b7dc922df71f8b7dc792df71d097dc352df70a471781e1f58074bf8c112fe3020b7de902df78b8b7de2a2df7890b7ddce2df7728b7ddb82df75b4b7dd6a2df7584b7dd5e2df757400095c2df7558b7dd552df7544b7dd4c2df7438b7dd022df7406099d002df73f4b7dcf62df73d609b8f42df73c4b7dcea2df73a4b7dce02df72b4b7dcaa2df7248b7dc912df7228b7dc852df71f8b7dc7d2df71d0b7dc41307d0f497dc352d7e0c471782a1f580a46f9c1e23d7074b5f8112d7e020b7de242df7704b7ddbe2df76e0b7dd5e2df7554b7dd4c2df7408b7dcf62df73d4b7dce62df7380b7dca12df7278b7dc962df7244b7dc8a2df7224b7dc7d2df71d06df4361f580d4adf4291b7d0788f5c1d1b7d020b7de242df7708b7ddb82df7530b7dd012df73f8b7dcf52df73c8b7dce62df7380b7dca12df7278b7dc7e2df71e4b7dc742df70d4b7dc291b7d0787d601d1b7d020b7de250001890b7ddc32df76fc0045be2df76e609b1b82df758c0009612df757c00095e2df755cb7dd530002548b7dd4d0007530b7dd030004408b7dcff2df73de09acf62df73ccb7dceb00073a80018e92df739cb7dce10006380b7dca30011284b7dc9f0011278b7dc8b0002228b7dc870002214b7dc7f00151f4b7dc7b2df71d40054742df710c6df43f2df70dc006c351b7d0cc6df42b00070aa0628292df709c6df41f000607a049c1d2df706cb5f8132c7703c6df4098005020b7de242df7704b7ddbe2df76e0b7dd5e2df7544b7dd4c2df7408b7dcf62df73c4b7dce62df7380b7dca12df7244b7dc892df71d0a3b4361f580d4a3b4292dd7074a3b4082df7890b7ddbe2df76e0b7dd5e2df7530b7dd022df73d8b7dcf12df73a8b7dce02df7284b7dc912df71d07ddc3528ed0a4b75c1d28ed020b7de242df7708b7ddb82df7530b7dd012df73f8b7dcf52df73c8b7dcea2df7380b7dca12df7224b7dc792df71d0b7dc3525f70a4a3f41e1f58074a3f408 i) else (hintBucket 0x2e658e2f5b90c5c6f2e2c0e128986edc00 0x2df7890b7ddbe2df76e0b7dd5e2df7548b7dd512df7530b7dd022df73d8b7dcf52df7398b7dce02df7284b7dc9e2df7244b7dc7e2df71f4b7dc741f770d4c1f429307d0788f5c1d307d020b7de242df7708b7ddb82df7530b7dcfe2df7380b7dca12df7278b7dc952df71d08fdc35307d0a4c1f41d307d020b7de250001890b7ddc32df76fc0045be2df76e609ddb82df758cb7dd5f0011578b7dd4d8276530b7dd030004408b7dcff2df73de09d4f600063d4b7dcf32df73ae09c0ea2df739cb7dce10006380b7dca30011284b7dc9f0011278b7dc972df724c0014912df722cb7dc872df71fc00187e82681f4b7dc7b2df71d6098c742df710cc1f43f307d0de063835307d0ccc1f42b822f0a4c1f427307d07c00181e8129074b7dc1b30ec04cb1dc0f307d026001c082df7890b7ddb82df7584b7dd5e2df7558b7dd4c2df7408b7dcf62df73d4b7dcea2df7394b7dce02df7284b7dc9e2df7254b7dc852df71f4b7dc74307d0d4c1f42a1f580a4c1f41d307d020b7de242df7708b7ddb82df7584b7dd5e2df7558b7dd552df7530b7dcf22df73c4b7dce52df7380b7dca12df7278b7dc952df7214b7dc7d2df71d08fdc35307d0a87d6029307d074c1f4082df7890b7ddbe2df76e0b7dd4c2df7380b7dca12df7278b7dc912df71f4b7dc741f770d4c1f429307d074c1f4082df7890b7ddbe2df76e0b7dd622df7558b7dd552df7530b7dcfe2df7380b7dca12df7278b7dc912df7224b7dc7d2df71d07ddc3523f70a4c1f41d307d020b7de250001890b7ddc30004708b7ddbf2df76e609cdb82df758cb7dd5f2df753609c94c2df740c0009012df73fc0008fe2df73de09c4f600073d4b7dcf32df73ae09c0ea2df739cb7dce10007380b7dca30011284b7dc9f0011278b7dc978267254b7dc932df722e09b8892df721cb7dc7f2df71ec0008792df71d60988742df710cc1f43f307d0de04a035307d0ccc1f42b822e0a4c1f427307d07c001c1e818c074b7dc1b2fe304cb1dc0f307d026001808 i)) else (if Nat.blt j 80 then (hintBucket 0x3e8cab3b9d966bc84303618151e82e5c00 0x2081890c3b1c230e06e0c3815e24df5587fa55530e0530b7dd02827f3f8c184f62df73c8c380f100023c0c380ea2df7398c380e50001390c380e02dd3258c380912cce228c3808530e01d0c3804130e00d8c3803530e00a8c3802930e0038c1f40d30e002091829024608b891822424607389181c224607049181b82df75b891816d001b5b091816a2460588b7dd5e246057400095c2460558b7dd522460544000550246053091810e2460434b74d0224603f49180f624603c49180e024602b80044ad827e2b00044a1000124481a074246013891804d246010891804124600d89180352460068918019246004491800882d98960b5a24000770e0b45c200026fc001db900076e000196382cb58800055f000655c001d560006554000553000653400194c82ca40e0b190182c23fc0008f700023cc0008f100013ac0004ea000139c0004e582bb3860ab0e0001128e0a68a200112860a00a0000427c001c970011254000893000122c000487000121400107500111d208c04381f0104000c3f00070dc001c3681900d400083300060ac00182a812b0a4000427827d07c000c1b001104e01e011000303c000c098009020b7de902df78b8b7de2a2df7734b7ddca2df7708b7ddc18276700b7ddbd2df76e0b7dd6e2df75a8b7dd562df7548b7dd510002540b7dd0e2df7408b7dd018272400b7dcfd2df73d8b7dcf52df73a4b7dce62df73940004e42df7380b7dcad2df72a8b7dca12df7274b7dc912df7224b7dc852df71f8b7dc7d2df71d0c1f441307d0f4c1f4361f580d4c1f429307d094c1f41e23d7074c1f4082df7890b7ddc12df76f8b7ddb82df7578b7dd512df7530b7dd022df73d8b7dcf52df7398b7dce02df7284b7dc9e2df7244b7dc7e2df71f4b7dc741c5e0d87d60352d7e0a46f9c1e23d7074b5f8082f7a890c1f5c1307d6f8c1f5b8307d578c1f551307d530c1f502307d3d8c1f4f5307d398c1f4e0307d284c1f49e2b7d244b5f88926f11f8a3b47d2f001d0c1f436307d0d4c1f41e307d074c1f4082df78940006242df770c0009c12df76fc0009be2df76e4001db82df758cb7dd5f0011578b7dd572df754c0009512df753400054c2df740c0011022df73fcb7dcf700073d80018f52df73ccb7dceb2df739c0004e62df73840018e02df728c0044a12df727c00449e2df725cb7dc930002244b7dc8b827a224b7dc872df71fc00187e82691f4b7dc7b2df71d60990742df710cc1f43f307d0dc001c36818f0d4b7dc33307d0ae09e429307d09cc1f41f000607a04a81d2df706cb5f8132c7703cc1f4098008020b7de242df76f8b7ddb82df7588b7dd562df7530b7dcfe2df73d8b7dcf52df73a8b7dce52df7380b7dca12df7278b7dc8a2df7224b7dc792df71d0c1f435307d0a88f5c29307d074c1f408 i) else (hintBucket 0x125289270392a647c5628a50b150040800 0x2df7530b7dcea2df7380b7dc792df71d082041e1f580748204112081020b7dd4c2df7380b7dc892df7218b7dc741f770a4c3801d2c77044c380082df7530b7dcea2df7380b7dc742c77074b1dc1130ec020b7dd4d0006530b7dceb2df739cb7dce18286380b7dc8b8285228b7dc872df71fe0a107e2df71ecb7dc7500071d0c3802b30e009cb1dc1f807b074c3801b30e004c001c128193044b7dc0f30e00260030082df76e40005b82df755cb7dd532df75360a2d4c2df73de0a28f62df73ccb7dceb82893a8b7dce72df7384001ce02df725e0a1c9600062560a0c942df724cb7dc8b2df721c0004862df71fc001c7e00061f4b7dc7b2df71d400187430e00dcc380332c770ae01e82930e009cc3801f000707a06481d2df706cc38013000604a04b4112df703cc38009800b020b1de242c776e0b1dd622c775840031602df7574b1dd562c775540031542c77544b1dd4c2c77404b1dcfe2df73f40004fc2c773d4b1dcf22c773c40004f02c773a8b1dce92c77380b7dca12c77274b1dc952c77244b1dc852c771f8b1dc792c771d0b1dc3225d40c4c1f42a1f580a4c1f41e307d074c1f40882986e60a55b8000755e0a4d56000254c001d4d00075300004f700013cc0004f200063ac001cea00063a40004e700063840018e0829225e0a3c93000222c000887000221400047f00011f800047b00011e60a307582821d20a043780790d4000c3300070ac001c2a81910a4000827000607c00181e812c07400041b827e04c000c0f00030260028082dd8250b7dc84 i))))) else (if Nat.blt j 89 then (if Nat.blt j 85 then (if Nat.blt j 83 then (if Nat.blt j 82 then (hintBucket 0x2446971d928a2483f221710078482a5400 0xb7ddb82df7554b7dd4c2df73d8b7dcf52df7398b7dce02df7248b7dc912df71f8b7dc792df71d07ddc352c770a4c1841e23d7074b74c113061020b7ddb82df7544b7dd4c2df73d8b7dcf52df73a8b7dce02df7248b7dc912df7228b7dc862df71f8b7dc7a2df71e40008782df71d08fdc352c770a471781e1f58074b6901130e0034c380082df7704b7ddbd2df76e0b7dd622df75860a39602df7574b7dd562df7530b7dd022df74060a35002df73f4b7dcf22df73a8b7dce92df7380b7dc962df7248b7dc8a2df7218b7dc850002210b7dc7e2df71e8b7dc7900011e0c38041307d0f4b1dc351c5e0a87d60291be70788f5c1d30e0044c3800d30e0020b7ddb82df7558b7dd4c2df7394b7dce02df7258b7dc958286250b7dc8a2df7224b7dc7e2df71d082042a1f580a482041d1be70488f5c112081020b7ddb82df7530b7dcf52df7380b7dc962df7254b7dc8a2df72260a20882df71e8b7dc741f770d4c380292c770746f9c1223d7044c380082df76e0b7dd562df7530b7dce02df7258b7dc958284250b7dc892df7218b7dc7a2df71d0b1dc292c770746f9c1223d7044c3b0082df7530b7dce92df7380b7dc892df71d07ddc2923f7074b1dc1130e0020b7ddb82df7530b7dcf12df73a4b7dce52df7380b7dc962df7254b7dc8a2df72260a20882df7214b7dc7e2df71d08fdc3530e00a4c380252c770747178121f58044c38008 i) else (hintBucket 0x2459aa22488f09852401910088203c7800 0xc1f5b8307d544c1f54c307d3d8c1f4f5307d3a8c1f4e02b7d244b3c47e307d1e4820474307d0d8c1f43581980d0c1f41e307d074c1f40e307d020b7ddb900076e0b7dd572df754c0009512df753400054c2df73dc001cf600063d4b7dcf32df73ae0a5cea2df739cb7dce10006380b7dc972df724c0008912df722cb7dc872df71fc00047e2df71ec0004792df71d60a2c74307d0dc001c3681970d4b7dc33307d0ae0a58292c7709cc1f41f000607a04bc1d2df706c820413307d03cc1f409800e020b7ddb82df7548b7dd4c2df73d8b7dcea2df7394b7dce02df7258b7dc8a2df7214b7dc742c770d46f9c2a23d70a4c1f41930ec044c3b0082df76e40031b82df753400314c2df73dc0004f52df73cc0004f22df73acb7dce70001398b7dce10006380b7dc972df724e0a50912df722cb7dc872df71fc00047e2df71ec0004792df71d60a24742c770dc003035307d0ccb1dc2b000c0a4c1f427307d07c00181e812e074b7dc1b30ec04cc1f40f307d0260034082df7890b7ddb82df7584b7dd5e2df757400095c2df7558b7dd4c2df7404b7dcfe2df73f40004fc2df73c8b7dcea2df73a4b7dce02df7248b7dc912df7214b7dc7e2df71e4b7dc742df7104b7dc3e307d0f4000c3c2c770d46bf42a1f580a46bf41e23d70746bf4082df76e0b7dd562df7530b7dcf22df73a4b7dce62df7380b7dc852df71f8b7dc792df71d0b1dc352c580a4c1b81e23d7074c1b8082c77280b160942df72108f5c282df7890b7ddc22df76e0b7dd5e2df7558b7dd552df7530b7dd022df7404b7dcf12df73a8b7dce52df7380b7dc962df72560a44942df7248b7dc8a2df7218b7dc850001210b7dc742c771047178361f580d46f9c2a23d70a60a40112df7034afec08 i)) else (if Nat.blt j 84 then (hintBucket 0x225f082d891487c858022910d1281e3c00 0xb7ddb82df7558b7dd4c2df73a4b7dce02df7258b7dc95829d250b7dc8a2df7224b7dc7a2df71d085dc292c770746f9c1223d7044c3b0082df7530b7dcea2df7380b7dc7d2df71d085dc1d2c77044c3b0082df76e0b7dd4c2df73d8b7dcf22df7380b7dc962df7228b7dc7e2df71f60a747c2df71e4b7dc742c770a485dc1d30e00647178121f58044bd80082df7890b7ddc22df76e0b7dd622df7578b7dd4c2df7408b7dcf62df73a8b7dce9829e3a0b7dce52df7380b7dca22df72860a70a02df7248b7dc8a2df7224b7dc852df71f8b7dc7d2df71d0b1dc3521770a4c380251c5e0787d601d1be70488f5c112460020b7de2582ab890b7ddb982aa6e0b7dd6382a9588b7dd5f2df755e0aa15600075560a8d542df754c0009512df7534001d4c2df740cb7dcff00013f8b7dcf782a13d80018f52df73cc0004f12df73ac001cea00063a4b7dce72df73840018e02df728cb7dc9f0015274b7dc978292254b7dc93829f244b7dc8b2df721c0008852df71fc00047e2df71ec0004792df71d60a6c742c7710e01f041307d0fcc1f43782310d4c1f43300030c4c1f42b00070aa0664292df709cc1f41f000607a04c01d2df706c918013307d03cc1f409800f020b7ddb82df7558b7dd552df7530b7dcf22df73c4b7dcea2df7394b7dce02df7214b7dc792df71d0b1dc35307d0a87d60292dd7074c1f4082df7708b7ddc1000c700b7ddbd2df76e0b7dd562df7548b7dd510002540b7dd012df73f8b7dcfd00013f0b7dcf62df73d4b7dcea2df73a60a64e82df7394b7dce02df7284b7dc9d2df7244b7dc892df7214b7dc7e2df71e4b7dc742c77104c1f43d307d0d87d6035307d0a4b1dc25307d0788f5c1d307d020b7ddb82df7558b7dd512df7530b7dcf62df73c4b7dce02df7244b7dc852df71d0c1f4361f580d4b75c29307d074c1f408 i) else (hintBucket 0x20490d21480eaa44c1820160a888326400 0x2df76e0b7dd512df7530b7dcf62df73d4b7dcea2df7380b7dc912df71f8b7dc792df71d085dc35307d0a4c1f41e23d7074c1f4082df76e0b7dd4c2df73c8b7dcf100043c0b7dce02df7244b7dc852df71d08fdc35307d0a4b1dc1d307d020b7ddb82df7548b7dd4c2df73a8b7dce52df7380b7dc962df7228b7dc892df71d0b1dc352b590a88f5c292df7048ad64112b59020b7ddb982a76e0b7dd570007554b7dd532df75360a994c2df73de0a94f600063d4b7dcf32df73acb7dce70001398b7dce10006380b7dc972df724e0a90912df722cb7dc872df71fc00047e2df71ec0004792df71d60a7874307d0de066835307d0ccb1dc2b807d0a4c1f427307d07c00181e8131074b7dc1b30ec04cc1f40f307d0260040082df76e0b7dd562df7530b7dce52df7380b7dc912df7214b7dc741f770d48fdc292c77074c1f4082df7890b7ddbd2df76e0b7dd4c2df7408b7dd012df73d8b7dcea2df73a60a88e82df7380b7dc9d2df7244b7dc852df71e4b7dc7423f7104b1dc35307d0a4c1f41e1f58074c1f4082df76e0b7dd562df7530b7dcf22df73a8b7dce92df7380b7dc852df71f8b7dc792df71d0b1dc35306e0a8856029306e0788f5c1d306e020b7de242df7708b7ddb82df7578b7dd562df7554b7dd4c2df73c4b7dcea2df7394b7dce02df7258b7dc9582a0250b7dc8a2df7224b7dc742c77104c184361f580d4c1842a23d70a4b7dc123061044c18408 i))) else (if Nat.blt j 87 then (if Nat.blt j 86 then (hintBucket 0x526c1530df90880644221990a8d0204000 0xb7ddb900066e0b7dd572df754e0ac9522df75360ac54c2df73de0ac0f62df73ccb7dceb82af3a8b7dce72df7384001ce02df725cb7dc932df722e0a708a00112260a0c882df721cb7dc7f00111f4b7dc7b2df71d40044742f600dcbd80332f600ae07d0292f6009cbd801f000707a06701d2df706cbc0013807f044b7dc0f2f600260048082df7890b7ddc22df76e0b7dd4c2df7408b7dcf62df73d4b7dcea2df7380b7dca22df7284b7dc912df7228b7dc7d2df71d08fdc3524600a491801e1f580749180112460020b7de250001890b7ddc32df76fe0ae5be2df76e60ae1b82df758e0add622df757cb7dd5782b6558b7dd532df7534001d4c2df740e0ad10200064060ab9002df73fcb7dcf782ad3d8b7dcf32df73ac001cea00063a4b7dce72df73840018e02df728c0054a20005284b7dc97829b2580044958282250b7dc932df722c0044892df721cb7dc7f2df71ec0004792df71d4004474246010c91803f24600de07cc3524600cc91802b00070aa066c292df709c91801f000607a04c81d2df706cbc0013807e044b7dc0f24600260044082df7890b7ddc22df77060a99c02df76f4b7ddb82df7588b7dd612df7544b7dd4c2df7408b7dd012df73f4b7dcf62df73d4b7dcea2df7380b7dca12df7274b7dc912df7214b7dc7e2df71e4b7dc742177104c1f43d307d0d87d6035307d0a4c1f41e23d7074c1f4082df7890b7ddc22df76e0b7dd5e2df7574b7dd562df7548b7dd510002540b7dd4c2df73f8b7dcf62df73d4b7dce92df7398b7dce50001390b7dce02df7274b7dc912df7224b7dc852df71f8b7dc792df71d0b1dc41307d0d87d6035307d0a4c1f425307d0788f5c1d307d020b7de242df76e0b7dd4c2df7404b7dcfe2df73d4b7dcf22df73a8b7dce92df7394b7dce02df7274b7dc912df7224b7dc852df71f8b7dc792df71d0b1dc412c770d485dc29307d094c1f41e23d7074c1f4082df7890b7ddc12df76e0b7dd4c2df7408b7dd012df73c8b7dcea2df73a60a88e82df7394b7dce02df7274b7dc912df7224b7dc852df71f8b7dc792df71d07ddc412c770d4c1f429307d094c1f41e23d7074c1f4082df76e0b7dd522df7530b7dcf62df73a8b7dce52df7380b7dc8a2df7214b7dc792df71d0b1dc35307d0a88f5c29307d074c1f408 i) else (hintBucket 0x323c9219d088c243d1e170f07c901a3400 0x2df7890b7ddc22df76e0b7dd4c2df7408b7dd0182af400b7dcf62df73d4b7dcea2df7380b7dca22df7284b7dc952df7228b7dc89829e220b7dc792df71d07ddc3524600a491801e23d70749180112460020b7ddb82df7554b7dd4c2df73d4b7dcf22df73a4b7dce62df7380b7dc952df71f8b7dc7d82881f0b7dc741f770d48fdc2925f70749180112460020b7de242df76e0b7dd612df7578b7dd552df7548b7dd5182b2540b7dd4c2df7408b7dd012df73d8b7dcf582b53d0b7dcf12df73a8b7dce02df7274b7dc962df7254b7dc8a2df72260a1c882df71f4b7dc7423f71049180352f600c497dc2924600787d601d24600449180082df7530b7dce02df7228b7dc7e2df71d0b1dc1d1c5e0487d601130e0020b7ddb82df7530b7dcf62df73a8b7dce02df7228b7dc8982b3220b7dc7d2df71d0bd80292f600787d601d2c4f044bd80082df76e0b7dd562df7530b7dcf22df7394b7dce02df7224b7dc7d2df71e8b7dc742f600a87d60292f60074b13c112f60020b7ddb82df7530b7dcf52df73c8b7dce92df7398b7dce02df7254b7dc922df71f8b7dc7d82851f0b7dc741f770d4bd802925f7074b13c112f60020b7ddb82df7558b7dd4c2df7380b7dc892df71f8b7dc7d829d1f0b7dc741f770a4bd801d2c4f044bd8008 i)) else (if Nat.blt j 88 then (hintBucket 0x4062102d0d932cc66242a1b0e4d83c7800 0x2df7890b7ddc12df76f8b7ddb82df7588b7dd612df7558b7dd4c2df73f8b7dcfd2df73d8b7dcf52df73c8b7dcea2df7398b7dce50002390b7dce02df7274b7dc962df72560a34942df7224b7dc7423f710497dc3524600a87d60292460074bd801924600449180082df76e0b7dd522df7544b7dd4c2df73d8b7dce62df7380b7dc952df71e4b7dc742df70a4b7dc2624610788f5c1d24610449184082df7890b7ddbe2df76f4b7ddb82df7588b7dd6182bd580b7dd522df7530b7dd022df73c8b7dcea2df73a4b7dce02df7288b7dca12df7224b7dc792df71d0b7dc352df70c891802a1f580a491801e23d70749180112460020b7de2d2df78a8b7de2982c08a0b7de242df7738b7ddcd82bf730b7ddc92df7708b7ddb82df75b8b7dd6d82be5b0b7dd692df7588b7dd562df7554b7dd4c2df7408b7dd0182bc400b7dcfe2df73d8b7dcf22df73c40008f02df73a8b7dce62df73940004e42df72b8b7dcad00052b0b7dca22df72860a30a02df7254b7dc852df71d091804d246012497dc4124600d87d603524600a88f5c29246007491801924600449180082df76e0b7dd4c2df73d8b7dcea2df7380b7dc962df72560acc942df7218b7dc7e2df71f4b7dc742c770a471781e1f580746f9c1223d7044c380082df7890b7ddb82df7588b7dd562df7530b7dd022df74060ac9002df73d8b7dcea2df73a4b7dce02df7288b7dca12df7258b7dc9582ba250b7dc892df71e4b7dc7424600d491802a1f580a491801e23d70749180112460020b7de242df7708b7ddb82df7578b7dd512df7530b7dd022df74060ac5002df73d8b7dcf52df7398b7dce02df7288b7dca12df7254b7dc892df7218b7dc792df71d09180361f580d491802924600788f5c1d24600449180082df7890b7ddb82df7584b7dd5e2df7554b7dd522df7530b7dd022df7404b7dcf62df73d60ad4f42df73a8b7dce02df7284b7dc962df72540054942df7228b7dc89828a220b7dc792df71d07ddc4124600d497dc2924600788f5c1d2460044918008 i) else (hintBucket 0x68599826ca90c58705024110dcd03a7400 0xb7de2582c8890b7ddc32df76fc0009be2df76e4001db82df758cb7dd5f0001578b7dd5700075580019552df754cb7dd4d0006530b7dcf700023d8b7dcf300023c4b7dceb2df739c0004e52df73860af0e02df725c0044952df724cb7dc8b2df721c0004852df71d40044742df710c006c4124600fe0b1c3e24600dc001c36819e0d4b7dc3324600ac00182a81330a4b7dc27246007c91801b1b7d04e0200112df703c9180098013020b7de242df7708b7ddb82df7588b7dd562df7554b7dd4c2df73c4b7dcea2df7394b7dce02df7288b7dca182a0280b7dc952df7214b7dc7424601049180361f580d491802a23d70a49180112460020b7de242df7708b7ddb82df7588b7dd562df7554b7dd4c2df73c4b7dce52df7380b7dca22df7254b7dc852df71d091804124600d87d603524600a88f5c29246004491800824608909181c224606e09181622460558918155246053091810224603c4bd80ea24603949180e02460258918095246022891808924601d0b7dc422df70d4b7dc252460048b7dc082df7a40b7de2e2df7890b7ddce2df7708b7ddc12df76e0b7dd6e2df75b4b7dd5d2df7558b7dd512df7530b7dd022df74060b15002df73d8b7dcf582c43d0b7dce02df72b8b7dcad829f2b0b7dca12df7244b7dc7e2df71f400547c2df71e4b7dc7424601349180421f5810491803623d70d491801e24600760b0c1c24600449180082df76e0b7dd562df7530b7dcf22df73a8b7dce92df7380b7dc852df71f8b7dc792df71d0b1dc35307a0a87d6029307a0788f5c1d307a020b7de242df7708b7ddb82df7588b7dd562df7554b7dd4c2df7408b7dd012df73c4b7dcea2df7394b7dce02df7288b7dca182c1280b7dc952df7214b7dc7424601049180361f580d491802a23d70a49180112460020b7de242df7704b7ddbe2df76e0b7dd622df7584b7dd562df7530b7dcfe2df73f4b7dcf62df73d60af4f42df73a8b7dce52df7380b7dca12df7258b7dc95828e250b7dc852df71d07ddc4125f70d491802a23d70a4b74c1d2460044918008 i)))) else (if Nat.blt j 93 then (if Nat.blt j 91 then (if Nat.blt j 90 then (hintBucket 0x1e66142e0a946cc705e20910c0e0285000 0xb7de242df76e0b7dd4c2df73f4b7dcf12df7380b7dca12df7278b7dc8a2df71d07ddc4124600d491802924600449180082df7890b7ddc22df7704b7ddb82df7530b7dcfd2df73c4b7dce92df7380b7dca12df7244b7dc8a2df72260a88882df71d07ddc4123f70d491802924600449180082df7890b7ddc22df76e0b7dd622df7544b7dd4c2df7408b7dcf62df73d4b7dce02df7288b7dc952df71e4b7dc7424601049180361f580d491801e24600749180112460020b7de2582d0890b7ddb982cf6e0b7dd6382ce588001d612df757cb7dd5782cd558b7dd532df7534001d4c2df740cb7dcff82cc3f4b7dcf72df73ccb7dceb2df739c0008e52df73860ab4e02df728cb7dc9f0004274b7dc9782a1258b7dc932df722c0044892df721cb7dc7500111d0918043813410491803f24600de08c83524600cc91802b00070aa0680292df709c91801f246006cc1f4138081044b7dc0f24600260054082df7a40b7de242df7734b7ddca2df77240009c82df7708b7ddc12df76f4b7ddb82df75b4b7dd6a2df75a40005682df7588b7dd612df7574b7dd562df7554b7dd4c2df73f8b7dcfd2df73d8b7dcf12df73a8b7dce52df7380b7dca22df72860a48a02df7274b7dc952df7214b7dc742df7134b7dc4a2460124000c4825f710491803d24600d87d603524600a88f5c2924600749180112460020b7ddb82df7554b7dd4c2df73d8b7dcf52df7398b7dce02df7258b7dc912df71e4b7dc742f7d0d87d60352f7d0a4bdf41e23d7074bdf4082df7890b7ddc12df76e0b7dd622df7584b7dd562df7530b7dd022df73f4b7dcf62df73d4b7dce52df7380b7dca12df7258b7dc9582c9250b7dc852df71d09180421f5810491803624600d4006c3424600a88f5c2924600449180082df7890b7ddbe2df76e0b7dd5e2df7558b7dd552df7530b7dcf62df73c4b7dce52df7380b7dc952df7214b7dc7424600d87d603524600a88f5c292460044918008 i) else (hintBucket 0x745d18288b91648793230360a8a82a5400 0x2df7894001e242df770cb7ddbf00026f4b7ddb900016e0b7dd6300075880019612df757cb7dd572df754c0005522df753400194c2df740cb7dcff00023f4b7dcf782d83d4b7dcf32df73ac0004ea2df739c0004e52df73860ae0e02df728c0044a12df727cb7dc970011254b7dc930011248b7dc8b2df721c0004852df71d4004474246010c001c4281a4104b7dc3f24600de0b5c3524600cc91802b00060aa04d8292df709c91801f246006cc1f4138083044b7dc0f2460026005c082df7890b7ddc22df76e0b7dd622df7584b7dd562df7544b7dd4c2df73d8b7dcf12df7394b7dce02df7288b7dca182a7280b7dc912df7224b7dc74246010491803623d70d491802924600449180082df7890b7ddbe2df76f4b7ddb82df7588b7dd612df7548b7dd4c2df73f4b7dcea2df7394b7dce02df7284b7dc952df7248b7dc852df71d07ddc4124600d491802a23d70a49180112460020b7de242df76e0b7dd4c2df73f4b7dcf12df7380b7dc9e2df727400109c2df7228b7dc8982a5220b7dc7423f710491803524600a49180112460020b7de242df7708b7ddb82df7588b7dd562df7544b7dd4c2df7408b7dcf62df73d4b7dce02df7288b7dca182a4280b7dc912df71f4b7dc74246010491803623d70d4bd8025246007891801d24600449180082df78960b56242df76e60b51b82df758e0b4d620006584b7dd5f2df755e0b35562df754cb7dd4d0006530b7dd032df73fe0b48fd2df73dcb7dcf32df73ac0004ea2df739c0004e52df73860ad8e02df728c0044a12df727cb7dc9782a825800449582a3250b7dc932df722cb7dc870001214b7dc7500111d091804381a210491803f24600de08cc3524600cc91802b00060aa04d4292df709c91801f246006cc1f4138082044b7dc0f24600260058082df7890b7ddc22df76e0b7dd622df7584b7dd562df7544b7dd4c2df73c4b7dce52df7380b7dca22df7254b7dc852df71d091804124600d87d603524600a49180112460020b7de242df7708b7ddc12df76e0b7dd5e2df7574b7dd512df7530b7dcfd2df73c4b7dce02df7274b7dc952df7218b7dc7423f71049180361f580d49180292460044918008 i)) else (if Nat.blt j 92 then (hintBucket 0x54728238cf988ac99762f310b4a8306000 0x20bd9b982f36e0000957000254c0009520007534001d4c00063de0bc4f600013cc0018eb00073a80018e9000139c0018e100063820bc09782ed24c00088b0002228000887000221400047f00011ec00047982ea1d60b807482df0de031c3500030cc001c2b00070aa069829000209c00181f000607a04e01d000106e0b7013000303c000c098019020b7dc902dd72209206242fe86f8c3a1b82fe8588937d561fe9554c3a14c2df740a0b74fe30e83d8b7dcf230e83c40008f02f6a3a8b7dce630e83940004e430e8380b9449630e8244b73c8a30e8214c3a07430e8104c3a03630e80d4c3a02a30e80a4c3a00e2f7d034c3a0082068a4081a22e206889081a1ce206870881a1c120686e0b7dd6e20685b400716c20685a881a1622df757881a15d000257081a1562df754881a151000154081a14c206843881a10d206840881a0fd2dcf3d881a0f1206838081a0ae00152b60b70ac000227400549524601d081a04e206813481a042206810481a03620680d481a01a206806481a01120680220cde258334890001dc3832f7080009bf00076e4001db8000658e0ca562000157c0019570007558001955000154c00194d00065320ca10383244060c80ff00023dc0008f600023cc0008f100013ac0004e700013960c64e1830a3800054a382f82880054a182de28000149f000225c000893000224400188b001522400048700051d4005474823410e07e44100030fc001c3700070da06943500020cc00182b00060aa04dc29000109e0b6c1f000306c00541380c6044000c0f00030260060082df78b8b7de2d82d48b0b7de292df7890b7ddc22df76f8b7ddbd00026f0b7dd6e2df75b60b3d6c2df75a4b7dd622df7584b7dd552df7548b7dd510001540b7dd4c2df7434b7dd092df73f4b7dcf52df73c4b7dcea2df7394b7dce02df72b8b7dcad82aa2b0b7dca92df7284b7dc952df7248b7dc910004240b7dc852df71d091804d24601249180421f5810491803524600c491802a23d70a49180112460020b7de242df76f4b7ddb82df7588b7dd612df7548b7dd4c2df73f4b7dcea2df7394b7dce02df7284b7dc852df71d09180421f5810491803524600a88f5c29246004491800824608909181bd24606e0918162246058491815224605309180fd24603d4bd80ea24603949180e0307d2849180952460248c1f485307d1d0918042246010491802a24600a491801a2460044918008 i) else (hintBucket 0x124d1920448f044670e3010141584a9400 0xb7dd4c2df7380b7dc892df7218b7dc7423f70a4c3a01d2df7044c3a0082df7534001d4c2df73acb7dce72df73860b9ce02df722e0b988a2df721cb7dc7f82e21f8b7dc7b2df71d400187430e80acc3a0272df707e03241d30e806cc3a013000604a04e8112df703cc3a009801b020b7dd4c2df73a8b7dce02df71f4b7dc741f770a48fdc1d2df7044c3a0082df76e0b7dd4c2df73d4b7dce02df7258b7dc952df7228b7dc8982e4220b7dc7a2df71d08fdc3530e80a4b7dc1d1c5e0487d601130e8020b7dd4c2df73a8b7dce02df71d0b7dc1d2df7044bfa0082df76e0b7dd562df7530b7dce02df7258b7dc9582e2250b7dc892df7218b7dc7a2df71d0b7dc292df70747178121f58044bfa0082df76e40005b82df755cb7dd532df75360ba54c2df73de0ba0f600073d60b94f42df73ccb7dceb2df739c0008e62df7384001ce02df725e0b8c962df724cb7dc8b82e1228b7dc872df71fc001c7e00061f4b7dc7b2df71d400187430e80dcc3a0332df70ae03202930e809cc3a01f000707a069c1d2df706cc3a013000604a04e4112df703cc3a009801a020b7de242df76e0b7dd612df7578b7dd5d0002570b7dd552df7548b7dd510002540b7dd4c2df7408b7dd01000b400b7dcfd2df73d8b7dcf5000b3d0b7dcf12df73a8b7dce92df7380b7dca12df7274b7dc952df7244b7dc8a2df7214b7dc792df71d0b7dc3221540c4bdf42a2f7d0a4bdf41e23d7074bdf408 i))) else (if Nat.blt j 95 then (if Nat.blt j 94 then (hintBucket 0x84e1e1f8b8ce48554a1812078a8122400 0x2df7280b7dc902dd72207d60342df7890b7ddbe2df76e0b7dd622df7558b7dd552df7530b7dd022df7404b7dcf62df73c4b7dce52df7380b7dc962df7248b7dc910002240b7dc8a2df72260bbc882df7218b7dc742df71047178361f580d46f9c2a23d70a60bb8112c77034afec082df76e0b7dd512df7530b7dcf62df73d4b7dcea2df7380b7dc922df7244b7dc8a2df7218b7dc7e2df71e8b7dc7900011e0b7dc741f770d4b7dc291be70788f5c1d2da5044c3a00d30e8020b7ddb82df7554b7dd4c2df73d8b7dcf52df7398b7dce02df7248b7dc912df71f8b7dc792df71d08fdc352df70a4bda81e1f58074b73c112f6a020b7ddc12df76f4b7ddb82df7588b7dd6182ec580b7dd5d2df7548b7dd4c2df7408b7dd0182eb400b7dcfd2df73d8b7dcea2df73a4b7dce02df7258b7dc922df7228b7dc862df72140008842df71f8b7dc7a2df71e400047830e8104bdf43d2df70d471782a1f580a46f9c1e23d7074c3a01130e8034c3a0082df76e0b7dd562df75560b9d542df7530b7dce92df7380b7dc962df7228b7dc892df71e8b7dc7424810a87d602924810746f9c1223d70449204082df76e0b7dd4c2df73c4b7dce92df7394b7dce02df7258b7dc952df7228b7dc8982e4220b7dc852df71f8b7dc741f770d4c3a02930e8094b7dc1d1be70488f5c1130e8020b7dd4c2df7380b7dc8a2df71e8b7dc7424810746f9c1223d7044920408 i) else (hintBucket 0x4a590f28c9122a867222b260c100204000 0xb7ddc12df76f8b7ddbd00026f0b7ddb82df7558b7dd5582f7550b7dd522df7408b7dd01000b400b7dcfd2df73d8b7dcf52df73a4b7dce62df73940004e42df7380b7dca12df7274b7dc962df7244b7dc892df7214b7dc792df71d0b7dc412f7d0f4bdf4361f580d4bdf4292df7094bdf41e23d7074bdf4082df76e0b7dd4c2df73d4b7dcf22df73a4b7dce62df7380b7dc912df71e4b7dc742c580d4bdf4292f7d0788f5c1d2f7d020bdf5b82f7d554bdf54c2f7d3d8bdf4f52f7d398bdf4e02481258bdf4912b7d1e49204742f7d0d8bdf4352f7d078bdf41d813f070bdf40e2f7d020b7ddb900076e0b7dd5782f5554b7dd532df753400054c2df73dc001cf600063d4b7dcf32df73acb7dce70001398b7dce10006380b7dc970002258b7dc930002244b7dc8b2df721cb7dc7f2df71ec0004792df71d60ba4742f7d0dc001c3681a90d4b7dc332f7d0ae0bd0292df709cbdf41f000607a04f81d2df706c9204132f7d03cbdf409801d020b7ddb82df7548b7dd4c2df73d8b7dcea2df7394b7dce02df7258b7dc8a2df7214b7dc742df70d471782a1f580a4bdf41930e8044c3a0082df76e4002db82df7534002d4c2df73dc0008f52df73cc0008f22df73acb7dce70002398b7dce10007380b7dc972df724e0bc8912df722cb7dc872df71fc00087e2df71ec0008792df71d60b84742df70dc002c352f7d0ccb7dc2b000b0a4bdf4272f7d07c001c1e81a8074b7dc1b2fe804cbdf40f2f7d0260070082df7890b7ddb82df7584b7dd5e2df757400095c2df7548b7dd4c2df7404b7dcfe2df73f40004fc2df73d8b7dcea2df73a4b7dce02df7248b7dc912df7228b7dc852df71e4b7dc742df7104b7dc3e2f7d0f4000c3c2df70d46df42a1f580a46df41e23d70746df4082df76e0b7dd522df7530b7dcf62df73a8b7dce52df7380b7dc8a2df7214b7dc792df71d0b7dc352f6d0a87d60292dd7074bdb408 i)) else (if Nat.blt j 96 then (hintBucket 0x225a1926c9112208122381f14600224400 0xb7ddb82df7548b7dd4c2df73d8b7dcea2df73a4b7dce02df7228b7dc852df71e4b7dc742df70d4bdb42a1f580a4bdb41e25d7074bdb4082df7890b7ddbe2df76e0b7dd622df7558b7dd552df7530b7dcf62df73c4b7dce52df7380b7dc962df7254b7dc8a2df72260bf8882df71d0b7dc412f6a0d87d60352f6a0a88f5c292df7048bda8112f6a020b7ddb82df7530b7dcf62df73c8b7dce02df7258b7dc8a2df71f8b7dc7d82fb1f0b7dc792df71d0b7dc2925f7074c3a0191be70488f5c113068020b7dd4c2df73a8b7dce02df71f4b7dc7425f7074b7dc113068020b7ddb82df7558b7dd4c2df73a4b7dce02df7258b7dc9582fb250b7dc8a2df7224b7dc7a2df71d097dc292df70747178121f58044bfa0082df7890b7ddc22df76e0b7dd622df7578b7dd4c2df7408b7dd0182fc400b7dcf22df73a8b7dce92df7394b7dce02df7288b7dc962df7228b7dc8982fa220b7dc852df71f8b7dc7d2df71d0b7dc3525f70a4c3a0251c5e0787d601d1be70488f5c112068020b7de258309890b7ddb983086e0b7dd632df757c00095e2df755e0c1d560007554b7dd530002544b7dd4d0007530b7dd038306408b7dcff2df73de0c10f600063d60bfcf42df73cc0004f12df73ac001cea00063a4b7dce72df73840018e02df728cb7dc9f0011274b7dc9782f0254b7dc9382fd244b7dc8b0002228b7dc870002214b7dc7f2df71ec0004792df71d60be4742df710e0328412f7d0fcbdf43782350d4bdf43300030c4bdf42b00070aa06a8292df709cbdf41f000607a05001d2df706c81a0132f7d03cbdf409801e020b7ddb82df7548b7dd512df7530b7dcf62df73d4b7dce92df7398b7dce02df7214b7dc792df71d0b7dc352c580a4bdf41e23d7074bdf408 i) else (if Nat.blt j 97 then (hintBucket 0x32460c200d0cc405620230d0e48052a400 0xb7de242df76e0b7dd4c2df7404b7dcfe2df73d4b7dcf22df73a8b7dce92df7394b7dce02df7274b7dc912df7224b7dc852df71f8b7dc792df71d0b7dc412df70d497dc292f7d094bdf41e1f58074bdf4082df76e0b7dd552df7530b7dcf12df7380b7dc912df7214b7dc741f770d48fdc292df7074bdf4082df7890b7ddc12df76e0b7dd4c2df7408b7dd012df73c8b7dcea2df73a60c14e82df7394b7dce02df7274b7dc912df7224b7dc852df71f8b7dc792df71d08fdc412df70d4bdf4292f7d094bdf41e1f58074bdf4082df76e0b7dd522df7530b7dcf62df73a8b7dce52df7380b7dc8a2df7214b7dc792df71d0b7dc352f7d0a87d60292f7d074bdf4082df76e0b7dd562df7554b7dd4c2df73c4b7dce92df7380b7dc912df7228b7dc852df71d097dc352f7d0a87d60292f7d074bdf4082df76e0b7dd4c2df73c8b7dcf100053c0b7dce02df7244b7dc852df71d07ddc352f7d0a4b7dc1d2f7d020b7ddb82df7548b7dd4c2df73a8b7dce52df7380b7dc962df7228b7dc892df71d0b7dc352ae60a87d60292df7048ab98112ae6020b7ddb983036e0b7dd570006554b7dd532df75360c094c2df73de0c04f600073d4b7dcf32df73acb7dce70002398b7dce10007380b7dc972df724e0c00912df722cb7dc872df71fc00087e2df71ec0008792df71d60be8742f7d0de0504352f7d0ccb7dc2b80cb0a4bdf4272f7d07c001c1e81ab074b7dc1b2fe804cbdf40f2f7d026007c08 i) else (hintBucket 0x246d1e2f0695e64967e2ba00dd082c5800 0x2df76e0b7dd562df7530b7dcf52df73c8b7dce92df7398b7dce02df7224b7dc7e2df71f60b907c2df71d07ddc3523f70a497dc1d206804481a0082df7890b7ddb82df7584b7dd5e2df7554b7dd522df7530b7dd022df7404b7dcf62df73d60c38f42df73a8b7dce02df7284b7dc962df72540044942df7228b7dc8982e3220b7dc792df71d08fdc4120680d497dc2920680787d601d206804481a0082df76e0b7dd562df7530b7dce02df7224b7dc7e2df71f60bec7c2df71d08fdc293068074b74c113068020b7de242df7708b7ddb82df7530b7dd022df74060c31002df73d8b7dcf52df73a8b7dce02df7288b7dca12df7254b7dc8a2df72260be8882df71e4b7dc7423f70d481a02920680787d601d206804481a0082df78940006242df770cb7ddbf83176f8b7ddb983166e0b7dd638315588001d618310580b7dd5f2df755e0c3d562df754cb7dd4d0007530b7dd03830d408b7dcff2df73de0c2cf62df73ccb7dceb00073a80018e92df739cb7dce10006380b7dca300112880010a12df725e0be49600152560b80942df724cb7dc8b2df721c0008852df71fc00547d2df71ecb7dc7500151d081a04320680fc81a03781fc0d481a03320680ac001c2a81ac0a4b7dc27206807c00181e8142074b7dc1b2d7e04e0330112c7703c81a0098020020b7de242df7708b7ddc12df76f4b7ddb82df7588b7dd612df7554b7dd4c2df7408b7dd018302400b7dcfd2df73d8b7dcf52df7398b7dce02df7284b7dc9d2df7258b7dc912df7214b7dc792df71d097dc412f7d0f4bdf4361f580d4bdf4292f7d0788f5c1d2f7d020b7de242df76f8b7ddb82df7578b7dd5d2df7558b7dd522df75440009502df7530b7dd022df73d8b7dcf52df73a4b7dce62df73940004e42df7380b7dc9d2df7258b7dc912df7224b7dc852df71e4b7dc742df7104bdf4361f580d4bdf4292f7d094bdf41e23d7074bdf4082df7890b7ddbd2df76e0b7dd4c2df7408b7dd012df73d8b7dcea2df73a60c14e82df7380b7dc9d2df7244b7dc852df71e4b7dc741f77104b7dc352f7d0a4bdf41e23d7074bdf408 i))))))) else (if Nat.blt j 114 then (if Nat.blt j 106 then (if Nat.blt j 102 then (if Nat.blt j 100 then (if Nat.blt j 99 then (hintBucket 0x364c211dc48dc3c5f1e28120f9482a5400 0xb7de242df7708b7ddc18312700b7ddb82df7578b7dd512df7530b7dd022df73d8b7dcf52df7398b7dce02df7288b7dca12df7244b7dc892df7218b7dc7d2df71d081a0361f580d481a02920680788f5c1d206804481a0082df7890b7ddb82df7584b7dd5e2df7554b7dd522df75460c4d502df7530b7dd022df7404b7dcf62df73d60c38f42df73c4b7dcea2df7380b7dc9d2df7258b7dc952df7228b7dc8982e8220b7dc7d2df71d07ddc4120680d4c1a03125f70a481a01e23d707481a0112068020b7dd4c2df7380b7dc8a2df71f8b7dc742df70746f9c1223d7044c3a0082df76e0b7dd4c2df73d8b7dcea2df7380b7dc8a2df72260c50882df71f4b7dc7430680a4c1a01e23d7074b74c113068020b7ddb82df7548b7dd4c2df73d8b7dce62df7380b7dc892df7218b7dc7d2df71d0c1a02930680788f5c1d2dd3044c1a0082df76e0b7dd4c2df73d4b7dcf22df73a4b7dce62df7380b7dc952df7248b7dc7e2df71f60b987c2df71d08fdc3530680a497dc1d2dd3044c1a0082df76e4001db82df755cb7dd538313548b7dd4d8312530b7dcf783113d8b7dcf32df73ae0c30ea2df739cb7dce10006380b7dc972df724cb7dc8b82fc22800548982e5220b7dc872df71fc00547d2df71ecb7dc7500151d0c1a03730680ccc1a02b81fd0a4c1a027306807c00181e8143074b7dc1b2e7e04e0334112c7703cc1a0098021020b7de242df7708b7ddb82df7530b7dd022df73d8b7dcf52df73a8b7dce02df7288b7dca12df7244b7dc8a2df71f4b7dc741f770d481a02920680788f5c1d206804481a008 i) else (hintBucket 0x3464202a0e916407b3630330b490366c00 0x2df7890b7ddc22df76e0b7dd622df7558b7dd552df7530b7dd022df7404b7dcf62df73c4b7dce52df7380b7dca22df72860c7ca02df7244b7dc892df71d081a04120680d87d603520680a88f5c29206804481a0082df7890b7ddc12df76f8b7ddb82df7588b7dd612df7558b7dd4c2df73f8b7dcfd2df73d8b7dcf52df73c8b7dcea2df7398b7dce50001390b7dce02df7274b7dc962df72560bb0942df7224b7dc741f7710497dc3520680a88f5c292068074c1a019206804481a0082df7890b7ddc12df76f8b7ddb82df7588b7dd612df7558b7dd4c2df73f8b7dcfd2df73d8b7dcf5831b3d0b7dcea2df7394b7dce02df7284b7dc962df72560bac942df7214b7dc7423f710497dc3520680a87d60292dcf07481a0112068020b7ddb82df7548b7dd512df7530b7dcf62df7398b7dce02df7254b7dc792df71d0b7dc292df709881a81e1f5807481a811206a020b7de242df76f8b7ddbd2df76e0b7dd622df7548b7dd4c2df7408b7dd01831b400b7dcf22df73a8b7dce92df7380b7dca22df7284b7dc852df71f4b7dc742df70d4b7dc3220680a87d602920680788f5c1d206804481a0082df78b4b7de2a2df78a60c7a282df7890b7ddce2df77360c75cc2df7724b7ddc22df76e0b7dd6e2df75b60c716c2df75a4b7dd622df7558b7dd552df7530b7dd022df74060c69002df73f8b7dcf62df73c8b7dcf100023c0b7dcea2df7398b7dce50001390b7dcae2df72b40010ac2df7288b7dca182ea280b7dc912df7224b7dc74206813481a04925f710481a0361f580d481a02a23d70a481a01d206806481a0112068020b7ddb82df7530b7dcf62df73d60c50f42df7398b7dce02df7258b7dc8a2df71f8b7dc7d2df71d0b7dc291c5e0787d601d1be70488f5c1130e8020b7de242df76e0b7dd622df75860c4d602df7558b7dd4c2df7408b7dcf62df73a8b7dce92df7380b7dca22df7284b7dc962df72560c60942df7214b7dc7d2df71d081a03520680a87d602920680788f5c1d206804481a008 i)) else (if Nat.blt j 101 then (hintBucket 0x3862142c1a0f854673027960e540224400 0x2df7890b7ddc12df76e0b7dd622df7584b7dd562df7530b7dcfd2df73d8b7dcf52df73a8b7dce52df7380b7dc9d2df7258b7dc958327250b7dc892df71d081a0421f5810481a03620680d400703420680a88f5c29206804481a0082df7890b7ddbe2df76e0b7dd5e2df7558b7dd552df7530b7dcf12df73a8b7dce52df7380b7dc912df7224b7dc7420680d87d603520680a88f5c29206804481a0082df78960c9a242df770cb7ddbf00026f8b7ddb900076e0b7dd632df757c00055e2df755c001d560006554b7dd532df753400194c2df73dcb7dcf300023c4b7dceb00013a8b7dce70001394b7dce1831a380b7dc972df724c0008912df722c0054892df721cb7dc7500151d0b7dc43001c10481a03f83250f881a03700070da06b4352df70cc81a02b00060aa0514292df709c81a01f206806c6be81380ce044b1dc0f20680260088082df7890b7ddc22df76e0b7dd622df7558b7dd552df7530b7dcf12df7394b7dce02df7288b7dc912df7224b7dc74206810481a0361f580d481a02a23d70a481a0112068020b7de242df7708b7ddb82df7588b7dd562df7554b7dd4c2df73d8b7dcf12df7394b7dce02df7288b7dca182fe280b7dc912df7224b7dc74206810481a0361f580d481a02a23d70a481a0112068020b7de242df7708b7ddb82df7588b7dd562df7554b7dd4c2dfa408b7dcf62df73c4b7dce52df7380b7dca22df7244b7dc892df71d081a0361f580d481a02a23d70a481a0112068020b7de902df78b8b7de242df7738b7ddc22df7704b7ddb82df75b8b7dd6d2df7588b7dd5d2df7544b7dd4c2df7438b7dd0d82fd430b7dcfd2df73d4b7dce02df7288b7dca18323280b7dc962df72560c88942df71f8b7dc7d00111f0b7dc7a2df71d081a04d20681087d604120680d88f5c352068074b7dc1220680460c84102068020b7ddb82df7548b7dd4c2df73d8b7dcea2df73a4b7dce02df7228b7dc852df71e4b7dc742df70d4bdf42a1f580a4bdf41e23d7074bdf408 i) else (hintBucket 0x3066172d49146508f323b3610178224400 0x2df7890b7ddc22df76e0b7dd622df7584b7dd562df7544b7dd4c2df73d8b7dcf12df7394b7dce02df7288b7dca18303280b7dc912df7224b7dc74206810481a0361f580d481a029206804481a0082df7890b7ddc22df7704b7ddb82df7578b7dd5d2df7544b7dd4c2df73f4b7dcf62df73c4b7dce02df7284b7dc912df7224b7dc862df71d08fdc4120680d87d603520680a481a0112068020b7de242df76e0b7dd4c2df73f4b7dcf12df7380b7dc9e2df727400149c2df7228b7dc898301220b7dc741f7710481a03520680a481a0112068020b7de242df7708b7ddc12df76e0b7dd4c2df73f4b7dcf12df73a4b7dce02df7274b7dc952df7228b7dc898305220b7dc741f771048fdc3520680a481a0112068020b7de242df7708b7ddb82df7588b7dd562df7544b7dd4c2df7408b7dd018300400b7dcf12df7380b7dca22df7258b7dc952df71f8b7dc74206810481a0361f580d4bde8252068074b7dc12206804481a0082df78960cba242df76e60cb5b82df758e0cb1620007584b7dd5f2df755e0cad562df754cb7dd4d0007530b7dd032df73fe0ca8fd2df73dcb7dcf32df73ac0008ea2df739c0008e52df73860c2ce02df728c0054a12df727cb7dc97830425800549582ff250b7dc932df722cb7dc870002214b7dc7500151d081a043814810481a03f20680de08d83520680cc81a02b00070aa06b8292df709c81a01f206806cbde81380cf044b1dc0f20680260090082df7a40b7de242df7734b7ddca2df77240009c82df7708b7ddc12df76f4b7ddb82df75b4b7dd6a2df75a40005682df7588b7dd612df7574b7dd562df7554b7dd4c2df73f8b7dcfd2df73d8b7dcf12df73a8b7dce52df7380b7dca22df72860bc0a02df7274b7dc912df7224b7dc742df7134b7dc4a2068124000c4825f710481a03d20680d87d603520680a88f5c29206807481a0112068020b7ddb82df7544b7dd4c2df73d8b7dcf52df73a8b7dce02df7244b7dc7e2df71e4b7dc74307a0d87d6035307a0a4c1e81e23d7074c1e808 i))) else (if Nat.blt j 104 then (if Nat.blt j 103 then (hintBucket 0x2a69982edd102546c2a2b8f120a866cc00 0x2df7890b7ddbd2df76e0b7dd622df7584b7dd522df7530b7dd022df73f4b7dce52df7380b7dc9d2df7224b7dc7420681087d604120680d481a02a23d70a481a011206802081a22420686f481a1b8206858881a161206854881a14c306840881a0fd20683d481a0e52068380bde89d206825481a0922f7a224bde874206810881a04120680a881a029206806881a0112068020b7de250007890b7ddc32df76fc0009bd2df76e40005b82df758c001d620006584b7dd5f2df755cb7dd530001548b7dd4d0006530b7dd030002408b7dcff00023f4b7dcf783363d4b7dcf32df73acb7dce70001394b7dce18316380b7dca32df727c00089d2df725c0054952df724c0054922df722c0054892df721cb7dc7500151d081a043000710a06c0412df70fc81a03783350d481a03320680ac00182a814b0a4b7dc27206807c81a01b2f7a04e0344112c7703c81a0098026020b7de242df7708b7ddb82df7588b7dd612df7558b7dd512df7530b7dcf12df7394b7dce02df7288b7dc952df7214b7dc74206810481a03623d70d481a029206804481a0082df7890b7ddbe2df76f4b7ddb82df7588b7dd612df7548b7dd4c2df73f4b7dce52df7380b7dc9d2df7248b7dc892df71d07ddc4120680d481a02a23d70a481a0112068020b7de242df76e0b7dd4c2df73f4b7dcf12df7380b7dca12df7278b7dc8a2df71d08fdc4120680d481a029206804481a0082df7890b7ddc22df76e0b7dd622df7544b7dd4c2df7408b7dcf52df7380b7dca22df7258b7dc952df71e8b7dc74206810481a03623d70d481a01d2df704881a0112068020b7de258333890b7ddb983326e0b7dd6383315880019612df757cb7dd57832b558b7dd532df753400194c2df740cb7dcff83303f4b7dcf72df73ccb7dceb2df739c0004e52df73860c3ce02df728cb7dc9f0005274b7dc978307258b7dc932df722c0054892df721cb7dc7500151d081a04381af10481a03f20680de08dc3520680cc81a02b00060aa0528292df709c81a01f206806cbde81380d0044b1dc0f2068026009408 i) else (hintBucket 0x4678c22bc195814a70a510b25f3062c400 0x2df7890b7ddbe2df76f4b7ddb82df7588b7dd562df7530b7dd022df74060cfd002df73c8b7dcea2df73a4b7dce02df7288b7dca12df7258b7dc952df7248b7dc8a2df7218b7dc850002210b7dc7e2df71f4b7dc7a2df71d0b1dc351c5e0a87d60291be70788f5c1d2d76044b1dc0d2d55020b7de258341890b7ddc38340708b7ddbf2df76e4001db82df758cb7dd5f0001578b7dd5700075580019552df754cb7dd4d0006530b7dd030015404b7dcff00153f8b7dcf72df73cc0008f12df73ac0004ea2df739c0004e52df73860cf8e02df728e0a48a20015284b7dc9f0015278b7dc970002258b7dc9300022480008910002240b7dc8b00062280054892df721c0004862df71d40054742c7710c0070411afa0fc6be83700070da06c8352df70cc6be82b00060aa0534292df709e0ce81f000306c6be81380d3044b1dc0f00030346be8098028020b7dd6c2df7570b7dd502df75b0b7dd5c2df75400004900003060b7dd6c2df7570b7dd500002270000c182df7760b7ddc82df76f20cf17800025a000055c833b460000908833a2e000049c0003090b7de918360a40b7de2f835e8b8b7de2b2df7894001e242df773e0d71ce2df772cb7ddc300077080019c12df76fcb7ddb900066e0b7dd6f835b5ba0d696d83575b0b7dd6b83525a8b7dd630002588b7dd5f000257800095d0002570b7dd570001558b7dd5300015480005510001540b7dd4d834c530b7dd0f834a43800550d8345430b7dd0b0015428b7dd030002408b7dcff00023f80008fd00023f0b7dcf700063d80054f52df73cc0004f22df73840054e02df72be0d08ae00112b60cf4ac2df72ac0044aa2df728c001ca20011284b7dc9f0002278b7dc970001258b7dc9300012480004910001240b7dc7b00051e80010792df71d4004474823813e08084d000312c001c43000710a06c4412df70fc00183700060da0530352df70ce0ce42b808e0a4000c27000309400541f80d2074b1dc1b00030640044138084044b7dc0f0003034000c098027020b7de2e2df78b60cca2c2df78a4b7de242df7708b7ddbe2df76f40009bc2df75b8b7dd6d832d5b0b7dd692df7588b7dd612df7554b7dd522df75440005502df7530b7dd0d2df7424b7dd022df73f4b7dcf52df73c4b7dce52df7380b7dcae2df72b60c20ac2df72a4b7dc9d2df7254b7dc922df72440014902df7224b7dc74206813481a04920681087d604120680d481a03120680a88f5c29206804481a008 i)) else (if Nat.blt j 105 then (hintBucket 0x4692423890184b4957c2ba10d8f0306000 0xb7de242df76f8b7ddbd2df76e0b7dd622df75860d1d602df7548b7dd4c2df7408b7dcf62df73a8b7dce92df7380b7dca22df7284b7dc962df7254b7dc922df7228b7dc892df7218b7dc7e2df71e8b7dc7900011e0b7dc742df70d471782a1f580a46f9c1e23d7074bbd4112df7034bb58082df78960d26242df770cb7ddbf00026f8b7ddb900076e0b7dd638348588b7dd5f2df755c001d560006554b7dd532df753400194c2df740c0045012df73fc0044fe2df73dc0008f62df73cc0008f12df73acb7dce70001394b7dce18346380b7dca382f02880044a12df727c00449e2df725c001c960011254b7dc930002248b7dc8b0001228b7dc8700012180004850001210b7dc7500111d0b7dc43001b1046df43f1b7d0dc001c3681b30d4b7dc331b7d0ac00182a814e0a4b7dc27833b07c000c1b1b7d04e0214112df703c000c0d1b7d02600a4082df7890b7ddc12df76f8b7ddb82df7588b7dd612df7548b7dd4c2df73f8b7dcfd2df73c8b7dcea2df7394b7dce02df7288b7dc9e2df727400149c2df7258b7dc922df7228b7dc892df7218b7dc742177104b1dc351be70a88f5c2930ec074ade8112c77034c3b0082df7890b7ddc22df7704b7ddbe2df76f4b7ddb82df7584b7dd5e2df757400095c2df7558b7dd552df7544b7dd4c2df7408b7dd012df73f4b7dcf52df73c8b7dcf100013c0b7dcea2df73a4b7dce02df7284b7dc9e2df7274b7dc952df7248b7dc912df7228b7dc852df71f8b7dc792df71d0b7dc41307d0f4b1dc352f7d0c471782a1f580a46f9c1e23d7074ab58112bfb020b7de902df7890b7ddce2df7734b7ddc92df7708b7ddc18344700b7ddbd2df76e0b7dd6d2df75a8b7dd6900015a0b7dd622df7584b7dd5d2df7558b7dd552df7530b7dd0d2df7428b7dd090005420b7dd012df73f8b7dcfd2df73d8b7dcf12df73a8b7dce52df7380b7dcae2df72b4b7dcaa2df72a4b7dca22df72860d0ca02df7278b7dc9d0015270b7dc962df7248b7dc910002240b7dc8a2df7224b7dc862df71d0b1dc4d206812485dc4100030f47178361f580d46f9c2a23d70a6022c1d2b7a044b1dc0d2bfb020b7de242df76f4b7ddb82df7588b7dd612df7558b7dd4c2df73f4b7dcf62df73d4b7dcea2df7394b7dce02df7288b7dc9e2df727400089c2df7258b7dc958327250b7dc922df7228b7dc892df7218b7dc741afa1087d60412afa0d46be82a23d70a4ade8112c770346be8082df7890b7ddb82df7584b7dd5e2df7548b7dd4c2df73f8b7dcfd00053f0b7dcf22df73a8b7dce52df7380b7dca22df7278b7dc9d0005270b7dc962df7248b7dc8a2df7224b7dc862df71d0b1dc412c770d46be82a23d70a4ade8112c770346be8082df76e0b7dd522df7544b7dd4c2df73d8b7dcea2df7380b7dc962df7254b7dc922df7228b7dc892df7218b7dc7e2df71e8b7dc7900021e0b7dc742c770a471781e1f58074b5d8112c77034b55408 i) else (hintBucket 0x4c7c033d6016a80957c2ba10d8f0306000 0x2df7890b7ddc12df76f8b7ddb82df7588b7dd612df7558b7dd4c2df7408b7dd012df73f8b7dcf62df73d4b7dcf22df73a8b7dce62df73940008e42df7380b7dc9e2df7274b7dc962df72560cfc942df7228b7dc892df71f8b7dc7d2df71e4b7dc7423f710497dc351c5e0a87d60292cf6074b1dc192c4f044afec082df78a07dddcc23f75b0b7de902df78b4b7de2a2df78a60d42282df7890b7ddce2df77360d3dcc2df7724b7ddc22df76e0b7dd6e2df75b60d396c2df75a4b7dd622df7558b7dd552df7530b7dd0e2df7434b7dd022df74060d19002df73f8b7dcf62df73c8b7dcf100023c0b7dcea2df73a4b7dce62df7380b7dcae2df72b4b7dca22df72860cf8a02df7278b7dc962df7254b7dc922df7228b7dc862df72140004842df71f8b7dc7d2df71e8b7dc792df71d20d344d2f7a12497dc411c5e0d87d60351be70a88f5c2980d4074b1dc198086044b7dc0d2bfb020b7de242df7704b7ddbe2df76e0b7dd622df7584b7dd522df7530b7dcfe2df73f4b7dcf22df73a8b7dce52df7380b7dca22df7278b7dc9d0004270b7dc962df7248b7dc8a2df7224b7dc862df71d097dc412df70d471782a1f580a4bf8c1d2afd044b7dc0d2fe3020b7de902df7890b7ddcd2df7728b7ddc90002720b7ddc22df7704b7ddbd2df76e0b7dd6e2df75b4b7dd692df7588b7dd61834b580b7dd5d2df7558b7dd552df7530b7dd0d2df7428b7dd090004420b7dd012df73f8b7dcfd2df73d8b7dcf12df73a8b7dce52df7380b7dcae2df72b4b7dcaa2df72a4b7dca22df72860d0ca02df7278b7dc9d0011270b7dc962df7254b7dc922df7228b7dc862df72140004842df71d0b7dc4d246012497dc4100030f47178361f580d46f9c2a23d70a6023c1d2afd044b7dc0d2bfb020b7de242df7704b7ddb82df7588b7dd612df7548b7dd4c2df7408b7dcfd2df73d8b7dcf52df7394b7dce02df7288b7dca12df7278b7dc962df72560b24942df7248b7dc8a2df7218b7dc850001210b7dc741b7d1087d60412b7d0d46df42a23d70a4abf4112df70346df4082df7890b7ddb82df7584b7dd5e2df7548b7dd4c2df73f8b7dcfd00043f0b7dcf22df73a8b7dce52df7380b7dca22df7278b7dc9d0004270b7dc962df7248b7dc8a2df7224b7dc862df71d0b7dc412df70d46df42a1f580a4abf4112df70346df4082df76e0b7dd522df7544b7dd4c2df73d8b7dcea2df7380b7dc962df7254b7dc922df7228b7dc892df7218b7dc7e2df71e8b7dc7900011e0b7dc742df70a46f9c1e23d7074bbd4112df7034bb5808 i)))) else (if Nat.blt j 110 then (if Nat.blt j 108 then (if Nat.blt j 107 then (hintBucket 0x2e511722c290c606e5a2080104d84c9800 0xb7de242df7708b7ddb82df7588b7dd562df7554b7dd4c2df73c4b7dcea2df73a4b7dce02df7284b7dc952df7214b7dc7e2df71f4b7dc742f65104bd94361f580d4bd942a23d70a4bd94082df7890b7ddc22df76e0b7dd622df7558b7dd552df7530b7dd012df73c4b7dce92df7380b7dc962df7254b7dc852df71f8b7dc7d2df71d0bd90412f640d87d60352f640a88f5c292f6402097dd0c1f584008f5cf41f581008f5c342df7890b7ddc22df76e0b7dd622df7558b7dd552df7530b7f5022df73c4b7dcea2df73a4b7dce01c5e2587d60951be72288f5c8930eb1d0b7e8422df70d8a174352df7094b7dc1e2460074b7dc082df7a40b7de2e2df7890b7ddce2df7708b7ddc12df76e0b7dd6e2df75b4b7dd5d2df7558b7dd552df7530b7dd022df74060d59002df73d8b7dcf583553d0b7dcea2df73a40010e82df7398b7dce02df72b8b7dcad2df7288b7dca12df7244b7dc8a2df7224b7dc7e2df71f400147c2df71e4b7dc7482391347178421f581046f9c3623d70d4b7dc1e83540760d4c1c2bfb020b7de242df7708b7ddb82df7588b7dd562df7554b7dd4c2df7408b7dd012df73c4b7dcea2df73a4b7dce02df7288b7dca12df7258b7dc952df7214b7dc7e2df71f4b7dc7483511047178361f580d46f9c2a23d70a4afec082df7890b7ddc12df76f8b7ddb82df7588b7dd612df7558b7dd4c2df73f8b7dcfd2df73d8b7dcf583473d0b7dcea2df73a4b7dce02df7288b7dca12df7278b7dc962df7254b7dc922df7228b7dc862df72140004842df71f8b7dc7d2df71e8b7dc741f7710497dc351be70a88f5c292dd3074b9d4112df7034afec08 i) else (hintBucket 0x688e9c405a19acc9a5e359d138b070e000 0xb7de902df7890b7ddce2df7734b7ddc22df76e0b7dd6e2df75a8b7dd69835f5a0b7dd622df7578b7dd562df7548b7dd510001540b7dd4c2df7438b7dd0a2df74240015082df7408b7dcfe2df73d8b7dcf52df73c8b7dce02df72b8b7dcad2df72a8b7dca22df72860d10a02df7278b7dc962df7248b7dc910001240b7dc7a2df71e4b7dc741f77134c3b0411be70d88f5c3530ec0a4bde82530ec074b1dc1930ec044b7dc0d30ec020b7de242df7708b7ddb82df7588b7dd612df7544b7dd4c2df7408b7dcf62df73d4b7dcea2df73a4b7dce02df7288b7dc962df7254b7dc8a2df7224b7dc7e2df71e4b7dc7430e31047178361f580d4b7dc1e30e3074b7dc0d30e3020b7de902df7890b7ddce2df7734b7ddc22df76e0b7dd6e2df75a8b7dd69835d5a0b7dd622df7578b7dd562df7548b7dd510002540b7dd4c2df7438b7dd0d2df7428b7dd022df74060d2d002df73f8b7dcf62df73c8b7dcf100023c0b7dce02df72b8b7dcaa2df72a40010a82df7288b7dc9e2df7258b7dc952df7248b7dc7a2df71e4b7dc7423f7134bf8c411c5e0d87d60352fe30a4bde8252fe3074b1dc192fe3044b7dc0d2fe3020b7de902df7890b7ddcd2df7728b7ddc90002720b7ddc22df7704b7ddbd2df76e0b7dd6d2df75a8b7dd6900015a0b7dd622df7584b7dd5d2df7558b7dd552df7530b7dd012df73f8b7dcfd2df73d8b7dcf12df73a8b7dce92df7380b7dca12df7278b7dc9d2df7258b7dc952df7228b7dc852df71f8b7dc7d2df71d0b7dc4d2df7128bde849000312097dc4100030f47178361f580d46f9c2a23d70a603581d8088044afec082df7a40b7de2a2df7890b7ddca2df7708b7ddc12df76e0b7dd622df7578b7dd5d0002570b7dd562df7548b7dd510001540b7dd4c2df7408b7dcfe2df73f40008fc2df73d8b7dcf52df73c8b7dce02df7288b7dca12df7278b7dc962df7248b7dc910001240b7dc7a2df71e4b7dc742df7134b7dc4a1c5e1087d60411be70d88f5c35833c0a4000c2580d5074b1dc198087044b7dc0d2bfb020b7de242df7704b7ddb82df7588b7dd612df7558b7dd4c2df7408b7dcfd2df73d8b7dcf52df73a4b7dce02df7284b7dc962df7254b7dc8a2df7214b7dc7e2df71f4b7dc741afa1087d60411afa0d8abe83500160d06be82a23d70a46be8082df7890b7ddbe2df76e0b7dd5e2df7558b7dd552df7530b7dcf62df73c4b7dce92df7380b7dc952df7228b7dc852df71f8b7dc7d2df71d06be8361f580d46be82a23d70a46be8082df78960d66242df770cb7ddbf00026f8b7ddb900076e0b7dd632df757c00055e2df755c001d560006554b7dd532df753400194c2df73dc0008f62df73cc0008f12df73ac0054e92df739cb7dce10015380b7dc970011254b7dc932df722c00048a2df721c0004852df71fc00047e00011f4b7dc7b2df71d40044742df710c0058411afa0fe0d603e1afa0dc001c3681b40d4b7dc331afa0ac00182a814f0a4b7dc271afa07cb1dc1b1b7d04cb7dc0f1afa02600a808 i)) else (if Nat.blt j 109 then (hintBucket 0x4e6f3729cb9206477322f08159d0387000 0xa196902c778b8a1962a2865890b161ce2ae5728a195b828655b8a195612865578b7dd5d0001570a195552865548b161510001540a1954c2865434a195012c773f4a194f52c583c4a194ea28653a4a194e0307d2b4639485307d1f4c1f474286513885504d28650c8a1943128650a8a1942981510a0a1941e2865038a19408838a8960e1a24838570e0e09c200146fc0051b983806e0001963837b58800055f000155c000555000154c000552000653400194c837940e0dd10100153fe0dc8f700143cc0014f100063ac0018ea836c3a40004e700153860d9ce0001128c0044a1000427c00048b000121c00048500111fc00447d00041ec00107500111d208ec438203104000c3f83660de024c3500030cc00182b00060aa054029000109e03601f000306c004413000303c000c09802c020b7de242df76f4b7ddb82df7588b7dd612df7548b7dd4c2df73f4b7dcea2df73a4b7dce02df7288b7dca12df7214b7dc7e2df71f4b7dc741c5e1087d604100080d46f9c2a23d70a4afec082df7890b7ddbd2df76e0b7dd622df7584b7dd522df7530b7dcfd2df73d4b7dcf22df73a8b7dce52df7380b7dca12df7254b7dc922df7214b7dc7424601087d604124600d491802a23d70a49180112460020b7de242df76f4b7ddb82df7588b7dd612df7548b7dd4c2df7408b7dcfd2df73d4b7dcf22df7394b7dce02df7274b7dc952df7248b7dc892df71d081a0421f5810481a03520680a88f5c29206804481a0082f7a5a00021602afa540adf508246040081a0a02afa240bde8242df7a40b7de292df7890b7ddce2df7734b7ddbe2df76e0b7dd6e2df75a8b7dd6900025a0b7dd622df75860d91602df7578b7dd562df7548b7dd510001540b7dd4c2df7438b7dd0a2df74240009082df7408b7dd018363400b7dcfe2df73d8b7dcf52df73c8b7dce02df72b8b7dcad2df72a8b7dca22df72860d88a02df7278b7dc962df7248b7dc910001240b7dc7a2df71e4b7dc741c5e1387d604d83611046f9c3623d70d60248292f7a096035c1d2c770660224112df7034afec082df7890b7ddc22df76e0b7dd622df7558b7dd552df7530b7dd022df73d8b7dcf52df73a4b7dce62df7380b7dca22df7284b7dc912df7228b7dc892df71f8b7dc7d2df71d0c3b0411be70d88f5c352c77094b7dc1e30ec074c3b008 i) else (hintBucket 0x2066932e991105473263018120886edc00 0xb7de242df76e0b7dd5e2df757400515c2df7558b7dd4c2df73d4b7dce52df7380b7dc9d2df71d0b7dc4125f70d4b160292865020b7de242df7704b7ddb82df7588b7dd5d2df7558b7dd4c2df7408b7dd012df73d4b7dce52df7380b7dc9d2df7254b7dc742c7710497dc352c580a4a194082df78960dc6242df770e0dc1c22df76fcb7ddb9836f6e0b7dd63836e588b7dd5f2df755cb7dd5300145480049510012540b7dd4d836d530b7dd030015404b7dcff2df73dcb7dcf300053c4b7dce10015380b7dca30011284b7dc9f2df722cb7dc870004214b7dc7f2df71ecb7dc7500111d0a194438205104a1943f28650de0254352df70cca1942b80d90a4b1dc27286507cb1dc1b28ed04cb7dc0f286502600b8082df7890b7ddc22df76e0b7dd5e2df7544b7dd4c2df7404b7dcfe2df73d4b7dcf22df7398b7dce02df7284b7dc892df71e4b7dc742c580d4a1942928650788f5c1d2865020b7de242df7708b7ddb82df7530b7dd012df73f8b7dcf52df73c8b7dcea2df7380b7dca12df7224b7dc792df71d0b1dc3521770a4a1e81e23d7074a1e8082df7890b7ddbe2df76e0b7dd622df7558b7dd4c2df7404b7dcfe2df73d8b7dcea2df73a40050e82df7380b7dca12df7254b7dc8a2df7224b7dc792df71d097dc352df70a4a1941e23d7074a194082df7890b7ddbe2df76e0b7dd5e2df7530b7dd022df73d8b7dcf12df73a8b7dce02df7284b7dc912df71d08fdc3528650a4b1601d2865020b7de250001890b7ddc32df76fc0055be2df76e60dadb82df758c0015622df757cb7dd57836a558b7dd532df75360da54c2df740c0005012df73fc0004fe2df73de0da0f62df73ccb7dceb00013a4b7dce70001398b7dce10006380b7dca30011284b7dc9f2df725c0044952df724cb7dc7f2df71ec0004792df71d40044742c7710ca1943f28650de08103528650cca1942b80940a4b7dc27286507c00181e8152074b7dc1b2f0004cb7dc0f286502600b408 i))) else (if Nat.blt j 112 then (if Nat.blt j 111 then (hintBucket 0x305711275a0d24857441a9208c80264c00 0x2df7890b7ddbe2df76e0b7dd622df7558b7dd550014550b7dd4c2df73c8b7dcf100053c0b7dce92df7380b7dca12df7258b7dc952df7214b7dc7d2df71d0b7dc412df70d4a1942a23d70a4a194082df7890b7ddb82df7578b7dd5d0014570b7dd522df7530b7dcea2df7394b7dce02df7274b7dc7d2df71d0b7dc412df70d4b160292865020b7de258378890b7ddc32df76fe0dddbe2df76e60dd9b82df758e0dd5622df757cb7dd570001554b7dd530001548b7dd4d0006530b7dcf783733d8b7dcf300053c4b7dceb00153a4b7dce72df73840054e02df728c0044a12df727cb7dc8b2df721c0004852df71fc00447d2df71ecb7dc7500111d0b7dc43001b104a1943f28650de0258352df70cca1942b00060aa054c292df709ca1941f2c7706c6df4132df703ca19409802f020b7de242df76f8b7ddb82df7578b7dd4c2df7408b7dcf22df73a4b7dce62df7380b7dca12df71e4b7dc742df7104a1942928650788f5c1d2865020b7de902df78b8b7de2a2df7890b7ddce2df76e0b7dd6e2df7584b7dd5e2df757400055c2df7554b7dd522df7530b7dd0e2df74360dcd0c2df73c8b7dcf12df73a8b7dce92df7380b7dcad2df7214b7dc7d2df71d097dc4d2865104a1943d28650d4a1942a23d70a4b74c1d2865020b7de242df76f4b7ddb82df7578b7dd5d0012570b7dd522df7530b7dcfd2df73d4b7dce02df7254b7dc852df71d0b1604128650d4b75c292865020b7de242df76e0b7dd5e2df757400495c2df7558b7dd4c2df73f4b7dce02df7254b7dc852df71d0b1dc4121770d4b75c29287a020b7de242df7708b7ddb82df7588b7dd562df7544b7dd4c2df7404b7dcf12df7380b7dca12df7258b7dc952df7214b7dc7425f7104b7dc352dd70a4a19408 i) else (hintBucket 0x2660902c4a13ac46c2a2bac0acb02a5400 0x2df7890b7ddc22df76f4b7ddb82df7578b7dd5d2df7544b7dd4c2df7404b7dcf12df73a4b7dce02df7274b7dc7d2df71d08fdc412c580d4a194292865020b7de242df7704b7ddbe2df76e0b7dd4c2df73f4b7dcf52df73a4b7dce02df7244b7dc7d2df71d0b1dc4123f70d4a1e829287a020b7de242df76e0b7dd622df75840029602df7558b7dd4c2df7404b7dcf52df7394b7dce02df7274b7dc8a2df7224b7dc7d2df71d08fdc4128650d4b7dc292865020b7de25837f890b7ddb9837e6e0b7dd63000a588b7dd5f0014574b7dd57837d558b7dd532df75360df14c2df740e0db9012df73fcb7dcf7837a3d4b7dcf32df73acb7dce70005394b7dce18368380b7dca32df727c00109d2df725cb7dc932df71fc00447d2df71ecb7dc7500111d0a194438154104a1943f28650de08f03528650cca1942b80970a4b7dc27286507cb1dc1b307d04cb7dc0f286502600c0082df7890b7ddc12df76f8b7ddb82df7588b7dd5d2df7548b7dd4c2df7404b7dcfe2df73a8b7dce52df7380b7dc9d2df71f4b7dc7425f7104b7dc352c580a4a1941d2865020b7de902df7890b7ddcd2df7728b7ddc90014720b7ddc22df7704b7ddbd2df76e0b7dd6e2df75b60db96c2df75a4b7dd622df75860de9602df7574b7dd552df7548b7dd4c2df73f8b7dcfd2df73d8b7dcf12df73a8b7dce92df7380b7dcad2df72a4b7dca12df7274b7dc852df71f4b7dc742df7134a1944925f7104a1943d2c580d4a1942a23d70a4a1941d2865020b7de242df7704b7ddb82df7584b7dd5e2df7548b7dd4c2df7408b7dcfd2df73d8b7dcf52df73a4b7dce02df7254b7dc852df71f4b7dc742c58104a1943528650a88f5c292865020b7de242df76e0b7dd622df7558b7dd552df7530b7dcf62df73c4b7dce92df7380b7dca12df7254b7dc852df71f4b7dc742df7104bd94362f650d4bd942a23d70a4bd9408 i)) else (if Nat.blt j 113 then (hintBucket 0x6e75a431cc15e549a66339813dd8285000 0x2df78960e06242df770cb7ddbf83896f4b7ddb900016e0b7dd630001584b7dd5f0001578b7dd572df754c0005522df753400194c2df740cb7dcff00053f4b7dcf783883d4b7dcf32df73ac0018ea83713a4b7dce72df73860dace02df725c0044952df724cb7dc8b2df721c0004852df71fc00447d2df71ecb7dc7500111d0a19443809a104b7dc3f28650de0e1c3528650cca1942b00060aa055c292df709ca1941f2c7706cc1f4132df703ca194098033020b7de902df7890b7ddbe2df76f4b7ddb82df75b4b7dd6a2df75a40005682df7588b7dd612df7554b7dd522df75440005502df7530b7dd0d2df7424b7dd012df73d4b7dcf12df73a8b7dce92df7380b7dca12df7214b7dc7d2df71d0b1dc4d286512485dc412c580d4b7dc3128650a88f5c292865020b7de242df7708b7ddb82df7588b7dd612df7558b7dd55000f550b7dd4c2df73d8b7dcf52df7394b7dce02df7284b7dc912df7228b7dc892df71f4b7dc742177104a1e83623d70d4abe829287a020b7de242df76f8b7ddbd2df76e0b7dd612df7578b7dd522df7530b7dcfd2df73a8b7dce92df7380b7dc952df7214b7dc7d2df71d0b1dc41287a0d4a1e82a23d70a4a1e8082df78960e12242df76e60e0db82df758c0005612df757c00055e2df755e0df5562df754cb7dd4d0006530b7dd032df73fc0014fd2df73dcb7dcf32df73ac0018ea83703a4b7dce72df73860da8e02df725c001c952df724cb7dc8b2df721c0004852df71fc00447d2df71ecb7dc7500111d0b1dc430012104a1e83f287a0de08f435287a0cca1e82b00060aa0558292df709ca1e81f2c7706cc1f4132df703ca1e8098032020b7de242df76f4b7ddb82df7588b7dd610014580b7dd522df7530b7dcfd2df73d4b7dcea2df73a4b7dce02df7288b7dca12df7254b7dc852df71f4b7dc742df7104a1943528650a88f5c292865020b7de258381890b7ddc30014708b7ddbf2df76e40005b82df758e0df1622df757cb7dd5700145580019550014550b7dd532df753400194c2df740e0dd9012df73fcb7dcf72df73cc0014f12df73ac0018ea836f3a4b7dce72df73860da4e02df728c0044a12df727cb7dc970007258001c952df722cb7dc870001214b7dc7f00111f4b7dc7b2df71d4001c74286510e081c4128650fcb7dc3700140d4a1943328650ac00182a81550a4b7dc27286507cb1dc1b307d04cb7dc0f286502600c4082df7890b7ddc22df76e0b7dd622df7584b7dd522df75440029502df7530b7dd012df73c4b7dce92df7380b7dc852df71f4b7dc742865104b1603528650a4a19408 i) else (hintBucket 0x28863a349694aec6a561f970a0a0285000 0x2df7890b7ddc22df76e0b7dd4c2df7404b7dcfe2df73d4b7dcf22df7398b7dce02df7284b7dc9e2df71f8b7dc792df71d0b1dc352c770a46be81e23d70746be8082df78940006242df770cb7ddbf00156f8b7ddb9838f6e0b7dd630005588b7dd5f2df755e0e39562df754cb7dd4d0007530b7dd030001404b7dcff00013f8b7dcf72df73cc0004f22df73ac001cea00063a4b7dce72df73840018e02df728c0044a12df727c00449e2df722c0044892df721cb7dc7f00011f8b7dc7b00011e4b7dc7500111d0b1dc431afa0fcb1dc37001c0d46be8331afa0ac001c2a81b70a4b7dc271afa07c00181e8159074b7dc1b2f0004cb7dc0f1afa02600d4082c77a40b1de242c77738b1ddcd000c730b7ddc92c77708b1ddc1000c700b1ddbd2c776e0b1dd6d2c775a8b7dd6900015a0b1dd612c77578b1dd5d0001570b1dd562c77554b1dd4c2df7434b1dd092c77404b1dcfd2c773c4b1dcea2c773a4b1dce02c77254b1dc8a2c77214b1dc7e2c771f60a047c2c771d0b1dc3e25d40f46be8361f580d46be82a1afa0a46be81e1afa0220e76258398890001dc383977080009bf00076e4001db8000158c00055f00015780019570007558001955000154c00194d00065320e590383574040054ff00023dc0008f300023c40018eb00063aa0e40e9000139c0054e1838d380001c970011254000893000122c00048a000121c00048500111fe0cf47e00111f60a007c00041ec00107500111d20e3043809b104000c3f00070dc001c3681b60d400083300060ac00182a81580a400042780da07c000c1b001104c000c0f000302600d0082df78b8b7de2d83838b0b7de292df7890b7ddc22df76f8b7ddbd00146f0b7dd6e2df75b60df96c2df75a4b7dd612df7578b7dd552df7548b7dd510001540b7dd4c2df7434b7dd092df73f4b7dcf52df73c4b7dcea2df73a4b7dce02df72b4b7dca92df7254b7dc912df7214b7dc7d2df71d0a1944d2865124b1604128650d4a1943128650a88f5c292865020b7de242df76e0b7dd5e2df757400055c2df7554b7dd522df7530b7dd012df73c4b7dcea2df73a4b7dce02df7284b7dc952df7214b7dc7d2df71d0a1e8412afa0d4a1e82a23d70a4a1e8082df7890b7ddbd2df76e0b7dd612df7578b7dd522df7530b7dcfd2df73a8b7dce92df7380b7dc952df7214b7dc7d2df71d0b1604128650d4a1942a23d70a4a194082865890a1e9bd28656e0bd95612865578a195522865530bde8fd28653d4a194ea28653a4a194e0285d254639485307d1f4c1f4742ae5104a1942a28650a4a19408 i))))) else (if Nat.blt j 122 then (if Nat.blt j 118 then (if Nat.blt j 116 then (if Nat.blt j 115 then (hintBucket 0x5e5a16278891a5478303012139a0346800 0xb7de902df7890b7ddcd2df7728b7ddc90002720b7ddc22df7704b7ddbd2df76e0b7dd6d2df75a8b7dd6900015a0b7dd612df7578b7dd5d0001570b7dd562df7554b7dd4c2df73f8b7dcfd2df73d8b7dcf12df73a8b7dce92df7380b7dc952df7228b7dc852df71f8b7dc7d82921f0b7dc742df7134b7dc4a1afa124000c482c771046be83d1afa0d87d60351afa0a88f5c291afa0746be8082df7890b7ddbd2df76e0b7dd622df7574b7dd562df7530b7dcfd2df73d4b7dce02df7284b7dc962df7254b7dc8a2df7214b7dc7e2df71d06be8421f58104abe8352dd70a46be8082df7890b7ddb82df7578b7dd5d0012570b7dd522df7530b7dcfd2df7380b7dc8a2df7214b7dc7e2df71d0b1dc412c770d4b75c291afa020b7de242df7708b7ddb82df7558b7dd552df7530b7dd012df73c4b7dce92df7380b7dc952df7228b7dc852df71f8b7dc742c771046be8361f580d46be82a1afa0a46be8082df7890b7ddbd2df76e0b7dd622df75840049602df7558b7dd4c2df7408b7dd012df73d4b7dce52df7380b7dc9e2df727400109c2df7224b7dc7e2df71d0b1dc412c770d46be82a1f580a46be8082df7890b7ddc22df76e0b7dd5e2df7544b7dd4c2df73f8b7dcf62df73c4b7dce02df7284b7dc912df71d0b1dc4128ed0d87d603528ed074a3b4082df78960e56242df770e0e51c22df76fcb7ddb900076e0b7dd632df757e0e4d5e2df755c0009562df754c0009512df75360e494c2df740c0055012df73fcb7dcf72df73cc0008f12df73840054e02df725c0044952df724cb7dc8b8391228b7dc870004214b7dc7f00151f8b7dc7b2df71d40044742c7710c0070411afa0fc6be83700070da06e0352df70cc6be82b80db0a4b1dc271afa07cb1dc1b28ed04cb7dc0f1afa02600d8082df7890b7ddc22df76e0b7dd5e2df7544b7dd4c2df7404b7dcfe2df73d8b7dcf52df73a8b7dce02df7284b7dc9e2df7254b7dc8a2df7224b7dc7e2df71e4b7dc741afa0d87d60352afa0a46be81e23d70746be808 i) else (hintBucket 0x32832f35cc97c68a42e469c1c5f066cc00 0xb7de242df7708b7ddc12df76e0b7dd5e2df7574b7dd512df7530b7dcfe2df73d8b7dcf52df73a4b7dce62df7380b7dca12df7244b7dc892df71f8b7dc7d2df71d0c1f4361f580d4c1f41e23d7074c1f4082df78b8b7de2d000c8b0b7de292df7890b7ddc22df76f8b7ddbd00026f0b7dd6d2df75a8b7dd6900015a0b7dd622df7584b7dd562df75560e7d542df7544b7dd4c2df7434b7dd092df73f4b7dcf52df73c4b7dcea2df73a4b7dce02df7284b7dc962df72560e78942df7228b7dc852df71f8b7dc7d82981f0b7dc742c771346be8491afa1087d60411afa0d4b1dc311afa0a88f5c291afa020b7de242df7708b7ddbd2df76e0b7dd622df7574b7dd4c2df73f4b7dcf52df73a4b7dce02df7284b7dc962df7244b7dc8a2df7224b7dc7e2df71f60a5c7c2df71d06be8421f58104b75c351afa0a46be8082df7890b7ddbd2df76e0b7dd622df7584b7dd562df7530b7dcfd2df73a8b7dce92df7380b7dca12df7258b7dc952df7228b7dc852df71f8b7dc7d83271f0b7dc741afa1087d60412afa0d46be82a23d70a46be8082df7890b7ddbd2df76e0b7dd622df7574b7dd4c2df7408b7dd012df73d4b7dcf22df73a8b7dce02df7274b7dc952df7224b7dc7e2df71f4b7dc74307d1087d6041307d0788f5c1d307d020abea242afa6f4abe9b82afa588abe9612afa558abe94c2afa3f4abe8f52afa3a8abe8e92afa3806394a1307d254c1f48a2afa214abe87e307d1f60a587c307d1d0abe8422afa10606f0402afa0a8abe8292afa068c1f4122afa020b7de250007890b7ddc32df76fc0009bd2df76e40005b82df758c001d620006584b7dd5f2df755e0e71562df754cb7dd4d0006530b7dd032df73fc0008fd2df73de0e6cf52df73ccb7dceb00063aa0e54e92df739cb7dce1838f380b7dca30011284b7dc9f2df725e0e68960011254b7dc8b0001228b7dc870001214b7dc7f83411f800447d82951f0b7dc7b2df71d40044741afa10c001c4281bb104b7dc3f1afa0de0e64352c770cc6be82b00060aa056c292df709c6be81f2c7706cc1f4132df703c6be8098038020b7de25000c890b7ddb9000c6e0b7dd630001584b7dd5f0001578b7dd572df754c0005522df753400194c2df740cb7dcff00053f4b7dcf72df73ccb7dceb00063aa0e50e92df739cb7dce1838e380b7dc8b0001228b7dc870001214b7dc7f83401f800447d82931f0b7dc7b2df71d40044742c7710c0030411afa0fcb1dc37000c0d46be8331afa0ac00182a815a0a4b7dc271afa07cb1dc1b307d04cb7dc0f1afa02600dc08 i)) else (if Nat.blt j 117 then (hintBucket 0x569c38400a9d6b0bf3253301dae8326400 0xb7de902df78b8b7de2a2df78a40006282df7890b7ddb82df75b8b7dd6d2df7588b7dd61837d580b7dd5d2df7558b7dd5583a7550b7dd4c2df7434b7dd012df73f4b7dcf52df7394b7dce02df72a8b7dca900042a0b7dc922df72440044902df7228b7dc892df71f8b7dc7d82a11f0b7dc7423f7134b1dc412f7a0f4c1f435307d0a87d6029307d044c1f4082df7a40b7de2e2df78b400462c2df78a8b7de2900048a0b7de242df7734b7ddca2df77240009c82df7708b7ddc12df76f4b7ddb82df75b8b7dd6d2df75a4b7dd612df7578b7dd5d0001570b7dd562df7554b7dd4c2df7404b7dcfe2df73f4b7dcf62df73c4b7dcea2df73a4b7dce02df72b4b7dcaa2df72a4b7dc962df7254b7dc8a2df7214b7dc7e2df71f60d0c7c2df71d0b7dc4d307d124b1dc412f7a0f47178361f580d46f9c2a23d70a603741d808c044afec082df7890b7ddc12df76f8b7ddb82df7588b7dd5d2df7548b7dd4c2df73f4b7dce02df7284b7dc9e2df7228b7dc852df71f8b7dc742177104b1dc352dd70a4a3b41128ed020b7de902df7890b7ddce2df77360dc1cc2df7724b7ddc22df77060e91c02df76f4b7ddb82df75b4b7dd6a2df75a40049682df7588b7dd612df7574b7dd562df7544b7dd4c2df7434b7dd092df7404b7dcfd2df73c4b7dce02df7278b7dc9d2df7258b7dc952df7228b7dc852df71f8b7dc742c77134bde8492177104a3b43d28ed0d87d60352dd70a4a3b41128ed020b7de242df7708b7ddb82df7554b7dd522df7530b7dd012df73f8b7dcf62df73d4b7dce62df7380b7dca12df7278b7dc952df7248b7dc7e2df71e4b7dc7421770d4b1dc291be70788f5c1d30ec044c3b0082df7a40b7de2e2df78a8b7de242df7738b7ddca2df76e0b7dd6e2df7588b7dd61836a580b7dd5d2df7558b7dd5583a2550b7dd512df7530b7dd0d2df7428b7dd012df73f8b7dcfd00013f0b7dcf62df73d4b7dcf12df73a8b7dce92df7380b7dcad2df72a8b7dc922df7244b7dc8a2df7224b7dc7e2df71e4b7dc742c77104bde83d21770d4bc00311c5e0a87d60291be70788f5c1d2f00044bc00082df7a460ebe902df78960eba242df773e0eb5ce00077360e09cc2df772c0009c92df770e0eb1c200077060ea1c02df76fc0009bd2df76e4001db82df75bc00056d2df75ac00056a00015a40005682df758e0e99620006584b7dd5f0001574b7dd5700075580019552df754cb7dd4d0006530b7dd0f835b434b7dd0b0005424b7dd0383a5404b7dcff00153f4b7dcf72df73cc0008f12df73ac0018ea83a33a4b7dce72df73860e84e02df727c00449e0004274b7dc9700072580044952df724cb7dc8b0001228b7dc870001214b7dc7f83421f800447d829a1f0b7dc7b2df71d40044742c7713e02704d307d12c000c49307d10e08f841307d0fc000c3d307d0dc001c3681bd0d4b7dc33307d0ac00182a815c0a4b7dc2780dc07cb1dc1b307d04e0228112df703cc1f4098039020b7de242df7708b7ddc12df76e0b7dd5e2df7574b7dd562df7544b7dd4c2df7404b7dcf12df73a4b7dce02df7254b7dc8a2df7214b7dc7e2df71f60a647c2df71d0b1dc411afa0d87d60352dd70a46be808 i) else (hintBucket 0x6c79a633569406c8538349614de02e5c00 0xb7de902df78b8b7de2d83838b0b7de292df7890b7ddca2df7724b7ddc22df76f8b7ddbd00026f0b7ddb82df75b4b7dd6a2df75a40005682df7588b7dd612df7554b7dd522df75440005502df7530b7dd0d2df7424b7dcfd2df73d4b7dcf12df73a8b7dce92df7380b7dca22df7284b7dc962df72560e78942df7244b7dc8a2df7214b7dc7e2df71f60aa87c2df71d0b1dc4d2f7a124c1f4421f581046be835307d0c4c1f42a23d70a4c1f411307d020b7de902df7890b7ddb82df75b4b7dd6a2df7584b7dd5e2df757400055c2df7558b7dd552df7544b7dd4c2df7424b7dd012df73f4b7dcf52df73c4b7dcea2df73a4b7dce02df7248b7dc912df7228b7dc852df71f8b7dc7d82a91f0b7dc742c77134b1dc41287a0f485dc35307d0c4c1f42a23d70a4c1f411307d020b7de902df78b8b7de2d00078b0b7de2a2df7890b7ddb82df75b8b7dd6d2df7584b7dd5e2df757400055c2df7558b7dd5583a7550b7dd512df7530b7dd092df7404b7dcfd2df73d4b7dcf12df73a8b7dce92df7380b7dcad2df72a8b7dc922df7244b7dc8a2df7214b7dc7e2df71f60aa07c2df71d07ddc4d2c77104bde83d307d0d4c1f431307d0a88f5c29307d044c1f4082df7890b7ddbe2df76e0b7dd622df7584b7dd562df7544b7dd4c2df73d8b7dcf52df7394b7dce02df7258b7dc912df7228b7dc89000c220b7dc7e2df71f60a9c7c2df71d0b1dc41307d0d88f5c351afa0a4c1f411307d020b7de242df76f8b7ddbd2df76e0b7dd622df7584b7dd562df7530b7dcfd2df73a8b7dce92df7380b7dca12df7278b7dc962df7254b7dc8a2df7214b7dc7e2df71f60a987c2df71d085dc412afa0d4c1f42a23d70a4c1f411307d020b7de242df76e0b7dd5e2df757400115c2df7548b7dd4c2df7404b7dce02df7278b7dc9d0004270b7dc922df71f8b7dc7d82a51f0b7dc7423f7104c1f4352c770a4c1f411307d020b7de2583ab890b7ddc30007704b7ddbf00026f8b7ddb983aa6e0b7dd6383a95880019612df757cb7dd572df754c0005522df753400194c2df740cb7dcff00053f4b7dcf72df73ccb7dceb00063aa0e90e92df739cb7dce183a2380b7dca30007284b7dc9f0011278b7dc8b0001228b7dc870001214b7dc7f83441f800447d82a31f0b7dc7b2df71d4004474307d10e06f841307d0fcb1dc37809d0d4c1f433307d0ac00182a815d0a4b7dc2730ec07cb1dc1b307d04e0234112df703cc1f409803a020b7de242df7708b7ddb82df7578b7dd522df75440005502df7530b7dcf52df73a4b7dce02df7278b7dc922df7244b7dc7e2df71f60a887c2df71d07ddc4123f70d4b1dc29307d044c1f408 i))) else (if Nat.blt j 120 then (if Nat.blt j 119 then (hintBucket 0x6e7c97388b99638bd2655371cde86cd800 0x2df78940006242df770c0015c22df76fcb7ddb983b96e0b7dd632df757cb7dd4d83b8530b7dd030001404b7dcff00013f8b7dcf783b73d80018f52df73ccb7dceb83b23a8b7dce72df73840018e02df728c0054a12df727c00549e2df725e0da8952df724cb7dc8b83a2224b7dc872df71fcb7dc7b00011e4b7dc7582631d0b1dc432f7a0fcbde83781c10d4bde8332f7a0ae0904292f7a09cbde81f000607a05881d2df706cc3b0132df703cbde809803d020b7de242df76f8b7ddb82df7588b7dd562df7530b7dcfe2df73d8b7dcf52df73a8b7dce52df7380b7dca12df7278b7dc8a2df7224b7dc792df71d0bde8352f7a0a87d60292f7a074bde8082df7890b7ddbe2df76e0b7dd622df7558b7dd552df7530b7dcfe2df73c8b7dcf12df7394b7dce02df7284b7dc9e2df7244b7dc8a2df7224b7dc7423f70d4bde82a1f580a4bde81d2f7a020b7de242df7704b7ddb82df7530b7dcf22df7380b7dca12df7254b7dc922df71d07ddc412f7a0a4bde81d2f7a020b7de242df7708b7ddb82df7578b7dd562df7554b7dd4c2df73f8b7dce02df7284b7dc9e2df7254b7dc852df71f4b7dc741f770d48fdc292f7a074bde8082df78940006242df770cb7ddbf00156f8b7ddb983b56e0b7dd632df757c00555e2df75360ed14c2df740c0015022df73fcb7dcf783b33d8001cf52df73ccb7dceb83b23a8b7dce72df7384001ce02df728c0054a12df727c00549e2df725cb7dc930004244b7dc8b2df721cb7dc7f00071fa0da07d2df71ecb7dc7582621d0b1dc432f7a0fcbde83781610d4bde8332f7a0ae0900292f7a09cbde81f000707a07001d2df706cbf8c132df703cbde809803c02000062500018900015c300156fc0055be83bd6e60ee9b8000558c001562000257c001d5783b65580009530007534001d4c000140c00050100013fc0004fe00063de0ec4f600013cc0018eb00073a80018e9000139c0018e100063800014a3001528400449f001527a0e8497838d254004493000722c001c8a836722400088700011fc00047b00011e400447582611d000144300030fe08fc37820b0d4000c3300070ac001c2a81bf0a4000827000607c00181e815e07400041b809e04c000c0f000302600ec082df7a40b7de2e2df78b60eaa2c2df78a4b7de242df7738b7ddcd2df7708b7ddbe2df76f40009bc2df76e0b7dd6e2df75b4b7dd692df7588b7dd612df7558b7dd55001a550b7dd512df7530b7dd0d2df7424b7dcfd2df73d4b7dcf12df73a8b7dce92df7380b7dcad2df72a8b7dca92df7288b7dca12df7258b7dc952df7228b7dc852df71f8b7dc7d82ab1f0b7dc742177134c1f449307d1087d60412afa0d4b1dc31307d0a88f5c29307d044c1f408 i) else (hintBucket 0x6e6c2f2a4c12260797a1e17094b81c3800 0x20f422583cc890001dc383c97080009bf00076e4001db883c858e0f1162001257c0009570002558000953000254400494d83c153000550300154040014ff00023dc0008f300023c40014e100153820e8ca3839028400449f000725c001c96836c25400089383c022c004487000421400547f00151f800147b00111d6099474824210e08404100030fc001c3700070da070c3500020ce0efc2b80e00a4000c27001507c000c1b809f04c000c0f000302600fc082df7a40b7de2e2df78a8b7ddce2df7708b7ddc183b8700b7ddbd2df76e0b7dd6e2df75a8b7dd562df7548b7dd510002540b7dd0d2df7428b7dd022df74060ed1002df73f4b7dcf62df73d4b7dce92df7398b7dce50001390b7dce02df72b4b7dcaa2df7284b7dc9d2df7258b7dc952df7224b7dc852df71e4b7dc742f7a104bde83d2f7a0d87d60352f7a0a4bde8252f7a0788f5c1d2f7a020b7de242df7708b7ddb82df7578b7dd512df7530b7dd012df73f8b7dcf62df73d4b7dce62df7380b7dca12df7278b7dc962df7254b7dc792df71d07178361f580d4bc00291be70788f5c1d2f00020bdea242f7a708bde9b82f7a578bde9512f7a530bde9012f7a3f8bde8f62f7a3d4bde8e62f7a380bde8a12f7a2788bc0962865254bc00892afa1e4bc00742f7a0d8bde8352f7a078bde81d2f7a020b7de250001890b7ddc30005708b7ddbf2df76e4001db82df758cb7dd5f0015578b7dd572df754c0009512df753400054c2df740c0005012df73fc0004fe2df73dc001cf600063d4b7dcf32df73acb7dce70001398b7dce10006380b7dca30015284b7dc9f0015278b7dc97000725a0dac952df724cb7dc8b83bc224b7dc872df71fcb7dc7b00011e4b7dc7582641d0b1dc432f7a0fcbde83700070da0708352df70ccbde82b83bb0a4bde8272f7a07c00181e8163074b7dc1b2f0004cb7dc0f2f7a02600f8082df7890b7ddb82df7584b7dd5e2df7558b7dd4c2df7408b7dcf62df73d4b7dcea2df7394b7dce02df7284b7dc9e2df7254b7dc852df71f4b7dc742f7a0d4bde82a23d70a4bde81d2f7a020b7de242df7708b7ddb82df7548b7dd512df7530b7dd012df73f8b7dcf62df73d4b7dce62df7380b7dca12df7278b7dc952df7224b7dc792df71d07ddc352f7a0a4bde81e23d7074bde8082df7890b7ddbd2df76e0b7dd4c2df7380b7dc9d2df7254b7dc922df71f4b7dc7423f7104bde8292f7a074bde808 i)) else (if Nat.blt j 121 then (hintBucket 0x2a799038d9960609828423b125104e9c00 0x2df7890b7ddc12df76f8b7ddb82df7578b7dd5d2df7544b7dd4c2df73c4b7dce92df7380b7dc9d2df7258b7dc952df71f8b7dc742df7104bde8361f580d4bde8292f7a020b7de242df7708b7ddbd2df76e0b7dd4c2df73f4b7dce02df7284b7dc912df7224b7dc7e2df71d07ddc412df70d4bde8292f7a020b7de2583c7890b7ddb983c66e0b7dd630002584b7dd5f0002578b7dd5783c5558b7dd532df7534001d4c2df73dc0018f52df73ccb7dceb2df739c0008e52df73840054e02df728cb7dc9f0004274b7dc972df724cb7dc8b000722a0db8892df721cb7dc7f00151f8b7dc7b2df71d6099c742df710c0050412f7a0fcbde83782430d4bde8332f7a0ac001c2a81c60a4b7dc272f7a07cb1dc1b28fd04cb7dc0f2f7a0260104082df7890b7ddc22df77040049c02df76e0b7dd5d2df7544b7dd4c2df7408b7dd012df73c4b7dce92df7380b7dc9d2df7258b7dc952df7224b7dc7e2df71d0b1dc412f7a0d87d60352f7a0a4bde8082df7890b7ddc22df77040025c02df76e0b7dd552df7530b7dcfd2df73d8b7dcf52df7380b7dca12df7244b7dc892df71f8b7dc741f77104b1dc352f7a0a4bde8082df78940006242df770c0049c12df76fcb7ddb983c36e0b7dd630012588001d610012580b7dd5f2df755e0f09562df754cb7dd4d0007530b7dd0300064080019012df73dc0048f52df73ccb7dceb2df739c0008e52df73840018e02df728cb7dc9f0004274b7dc978392254b7dc932df722c001c8a836d224b7dc872df71fc00487e2df71ecb7dc7582661d0b1dc430012104bde83f2f7a0de0844352f7a0ccbde82b00070aa0714292df709cbde81f2c7706ca3b4132df703cbde8098040020b7de902df78b8b7de242df7738b7ddca2df7708b7ddbe2df76f40009bc2df76e0b7dd6e2df7588b7dd5d2df7530b7dd0d2df73f4b7dce02df72b8b7dcad83912b0b7dca22df7284b7dc862df7214b7dc7e2df71d097dc4d28ed1087d604128ed0d4bde83128ed0a4b13c1128ed020bdea902f7a8b8bdea242df7738bde9ca2f7a708b7ddbe2f7a6f40009bc2f7a6e0b75d6e2f7a5a8bde9622dd7578bde95d0002570bde94c2f7a434bde8fd2f7a3806be8ad28ed288a194a128ed254b7dc9128ed224b75c852f7a1f8a3b4742f7a13897404d2f7a108bde84181c4100bde8262f7a094bde81a2adb048bde808 i) else (hintBucket 0x286f9432db92850802636b10f120306000 0xb7de242df76f4b7ddb82df7588b7dd5d2df7548b7dd4c2df73f4b7dcf52df7380b7dca22df7284b7dc852df71f8b7dc7428ed1087d604128ed0d4b75c2928ed020bdea242f7a6f4bde9b82f7a588bde95d2f7a548bde94c2f7a3f4bde8f52f7a380a3b4a22865284a3b4952afa214bde87e28ed1d0bde8422f7a104bde8292f7a020b7de250007890b7ddc32df76fc0009bd2df76e40005b82df758c0009622df757c00095d2df755cb7dd5383cf548b7dd4d83c3530b7dd032df73fc0008fd2df73dc0054f52df73ccb7dce10015380b7dca3000728a0dc4a12df727cb7dc9783ce254b7dc932df722cb7dc870004214b7dc7f00151f8b7dc7b2df71d609a4742f7a10c001c4281c8104b7dc3f2f7a0de0f34352f7a0ccbde82b80e40a4b1dc272f7a07cb1dc1b28ed04cb7dc0f2f7a026010c082df7890b7ddc22df76e0b7dd622df7584b7dd522df75440025502df7530b7dce52df7380b7dca12df7244b7dc892df71f8b7dc742f7a104b75c352f7a0a4bde8082df7890b7ddbe2df76f4b7ddb82df7588b7dd5d2df7548b7dd4c2df73f4b7dce02df7284b7dc952df7214b7dc7e2df71d07ddc412f7a0d4b75c292f7a020b7de2583cb890b7ddb983ca6e0b7dd630009588b7dd5f0012574b7dd5783c5558b7dd532df75360f094c2df740cb7dcff00053f4b7dcf72df73ccb7dce10015380b7dca38370284b7dc9f2df725e0e90952df724cb7dc8b2df721c0010852df71fc00547e2df71ecb7dc7582681d0bde84381c7104bde83f2f7a0de0910352f7a0ccbde82b80e30a4b1dc272f7a07cb1dc1b28ed04cb7dc0f2f7a0260108082df7a40b7de242df7734b7ddca2df77240009c82df7708b7ddc12df76e0b7dd5e2df7574b7dd562df7548b7dd510002540b7dd4c2df7404b7dcf12df7380b7dcad2df72a4b7dca12df7258b7dc952df7224b7dc852df71f8b7dc742df7134bde84925f7104bde8361f580d4b75c292c77094bde8082df7890b7ddc22df76e0b7dd622df7584b7dd562df75540039542df7530b7dd012df73c4b7dcea2df73a4b7dce02df7258b7dc952df7214b7dc7e2df71d097dc412f7a0d87d60352f7a0a4bde808 i)))) else (if Nat.blt j 126 then (if Nat.blt j 124 then (if Nat.blt j 123 then (hintBucket 0x38a53e43199b2bcaa5a3ebb109582e5c00 0x2f7a890bde9c12f7a6e0bde9622f7a584bde9522f7a530bde9022f7a3f4bde8f52f7a3a4bde8e02b7d288a194a12b7d254abe8852f7a1f8adf47d82f41f0adf4742f7a108bde8412f7a0a8bde82981690a0bde81e2f7a038bde8082df7894001e242df770e0f65c12df76fcb7ddb900016e0b7dd6300075880019612df757cb7dd572df754c0005522df753400194c2df740c0009022df73fc0008fd2df73de0f60f600153d4b7dceb00153a4b7dce72df73840054e02df728c001ca28378284b7dc9f2df725e0f5c952df724cb7dc8b2df721c0004852df71fc00547e83491f60bcc7c2df71ecb7dc75826c1d0bde843000710a072c412df70fcbde83783d60d4b7dc332f7a0ac00182a81680a4b7dc272f7a07cb1dc1b1b7d04cb7dc0f2f7a0260118082df7894002e242df76e4002db82df758c0009612df757c00095e2df755cb7dd530002548b7dd4d0007530b7dceb00023a8b7dce70002394b7dce10015380b7dca32df727c00109d2df725cb7dc932df722c001c8a8375224b7dc872df71fc00547e83481f60bc47c2df71ecb7dc75826b1d0b7dc43000b104bde83f2df70dc002c352f7a0ccbde82b00070aa0728292df709cbde81f2c7706c6df4132df703cbde8098045020b7de902df7890b7ddcd2df7728b7ddc90002720b7ddc12df76f8b7ddbd00026f0b7ddb82df75b4b7dd6a2df75a40005682df7588b7dd612df7574b7dd562df7554b7dd4c2df73d8b7dcf12df73a4b7dce02df7278b7dc9d2df7258b7dc952df7228b7dc852df71f8b7dc7d82f01f0b7dc742df7134b7dc4a2f7a124000c482df71046df43d1b7d0d87d60351b7d0a88f5c291b7d0446df4082df7a40b7de242df7734b7ddca2df77240009c82df7704b7ddbe2df76f40009bc2df76e0b7dd6e2df75b4002d6c2df75a4b7dd622df7584002d602df7574b7dd562df7554b7dd4c2df73d8b7dcf12df73a4b7dce02df72b4b7dca92df7284b7dc9d2df7258b7dc952df7214b7dc7e2df71f60b7c7c2df71d0b7dc3e21540f4bde8362f7a0d4bde82a23d70a4ab6c122f7a0220f6a2583d58900009c300026fc0009be00076e4001db8000658e0f5162000157c0019570007558001955000154c00194d00065300008f700023d80008f300023c40018eb00153a40004e700053840054e083d328e0d5ca1001127c001c97000725a0dd095000224c00048b000121c00048500151fc00547e83451f60b787c00051ec004475826a1d20f484380e5104000c3f00070dc001c3681c90d400083300060ac00182a81650a4000427001507c000c1b80a004c000c0f00030260110082df78b8b7de2d83ca8b0b7de292df7890b7ddc22df76f8b7ddbd00026f0b7dd6e2df75b60f196c2df75a4b7dd622df7574b7dd552df7548b7dd510012540b7dd4c2df7434b7dd092df73f4b7dcf52df73c4b7dce02df72b4b7dca92df7288b7dca12df7254b7dc912df7214b7dc7e2df71d0bde84d2f7a124bde8421f58104bde8352f7a0c4b75c292f7a020b7de242df76f8b7ddbd00026f0b7ddb82df7588b7dd5d2df7530b7dcfd2df73d4b7dce92df7380b7dca22df7284b7dc952df7214b7dc7e2df71d0bde8421f58104bde8352f7a0a4bde808 i) else (hintBucket 0x78845d2acc92464795e25190c4b8346800 0x2df78960f86242df770c0019c12df76fc0005be2df76e60f81b82df758e0f7d620007584b7dd5f2df755cb7dd530002548b7dd4d0007530b7dd030006404b7dcff00153f8b7dceb00023a8b7dce70002394b7dce10015380b7dca32df727c00109d2df725cb7dc932df722c001c8a837a224b7dc872df71fc00547e834b1f60bfc7c2df71ecb7dc75826e1d0bde843816b104bde83f2df70de039c352f7a0ccbde82b00070aa0734292df709cbde81f80df074b1dc1b2fe304cb7dc0f2f7a0260120082df7a460f9e902df78960f9a242df773c0009cd2df772c0009ca00027240009c82df770e0f95c20007704b7ddbf00026f4b7ddb900076e0b7dd6f83e45b800196d83c45b0b7dd6b00015a4b7dd6383e258800196183de580b7dd5f0001574b7dd5700075580019552df754cb7dd4d0006530b7dcff00153f80014fd2df73dc0008f62df73cc0008f12df73ac0018ea00153a4b7dce72df73840054e02df72be0d6cad2df72ac0010a92df728e0e94a12df727c00449d2df725c001c968379254b7dc932df722cb7dc870001214b7dc7f00151fa0d287d82f81f0b7dc7b2df71d609b4742df713e03984d2f7a12c000c492f7a10e0914412f7a0fc000c3d2f7a0dc001c3681cc0d4b7dc332f7a0ac00182a816a0a4b7dc272f7a07e03781d2c7706e0284132df703cbde8098047020b7de242df76f8b7ddbd2df76e0b7dd622df7584b7dd552df7548b7dd4c2df73d8b7dcf12df73a4b7dce02df7284b7dc952df7214b7dc7e2df71f60bdc7c2df71d0b7dc412c580d4bde82a23d70a4bde8082df7890b7ddbe2df76e0b7dd5e2df7574b7dd562df7544b7dd4c2df7408b7dd012df73d8b7dcf52df7398b7dce02df7284b7dc962df7254b7dc892df71e4b7dc742f7a0d87d60352f7a0788f5c1d2f7a020b7de2d2df78a8b7de2900028a0b7de242df7708b7ddc183dc700b7ddbe2df75b8b7dd6d000b5b0b7dd692df7588b7dd612df7554b7dd522df75440005502df7530b7dd022df73f4b7dcf62df73d60f6cf42df73a4b7dce02df72b4b7dca92df7288b7dca12df7254b7dc912df7214b7dc7e2df71f60bd87c2df71d0b7dc4d2f7a124bde8421f58104bde8352df70c4bde82a23d70a4bde8082df7890b7ddb82df7584b7dd5e2df7554b7dd522df7530b7dd022df73f4b7dcf62df73d4b7dce92df7380b7dca12df7254b7dc852df71f8b7dc7d82f51f0b7dc742c58104bde8352f7a0a88f5c292f7a020b7de242df7708b7ddbd2df76e0b7dd612df7530b7dd022df7404b7dcf22df73a4b7dce62df7380b7dca22df7284b7dc952df7224b7dc792df71d0bde8421f58104bde81e23d7074bde8082df7890b7ddc12df76e0b7dd622df7584b7dd522df7530b7dd022df73f4b7dcf62df73d4b7dce92df7380b7dca22df7284b7dc852df71f8b7dc7d82c91f0b7dc741b7d1087d60412b7d0d46df42a23d70a46df408 i)) else (if Nat.blt j 125 then (hintBucket 0x6c712b2dd31225c7a5a269b0c8e02c5800 0x2df7a40b7de2d2df78a8b7de2900028a0b7de242df7728b7ddc92df7708b7ddbe2df76f40009bc2df76e0b7dd6e2df75b60f196c2df75a4b7dd622df7584b7dd552df7548b7dd510001540b7dd4c2df7408b7dcfd2df73d8b7dcf583db3d0b7dcf12df73a8b7dce92df7380b7dcad2df72a4b7dca22df7284b7dc952df7244b7dc852df71f8b7dc7d83081f0b7dc742df7134bde8492f7a1087d60412f7a0d4bde8312f7a0a88f5c292f7a074bde8082df7a40b7de2e2df78a8b7de2900028a0b7de242df76e0b7dd6e2df75b4b7dd622df75860f15602df7574b7dd562df75560f8d542df7530b7dd0a2df74240015082df73c8b7dcf100153c0b7dcea2df73a4b7dce02df72b4b7dca12df7274b7dc952df7214b7dc7e2df71f60c1c7c2df71d07ddc4d2df7104bde83d2f7a0d4bde82a23d70a4bde81d2f7a020b7de902df7890b7ddb82df75b4b7dd6a2df7584b7dd5e2df757400095c2df7558b7dd552df7544b7dd4c2df73c8b7dcf12df73a8b7dce52df7380b7dca92df7284b7dc9d2df7254b7dc912df7228b7dc892df71f8b7dc7d83061f0b7dc742df7134b7dc412f7a0f497dc352f7a0c4bde82a1f580a4bde81d2f7a020b7de242df7704b7ddb82df7578b7dd5d0002570b7dd522df7530b7dcfe2df73f4b7dcf22df7380b7dca12df7224b7dc7e2df71f60c147c2df71d07ddc4123f70d4b7dc292f7a074bde8082df7a40b7de2e2df78b4001a2c2df78a8b7de242df76e0b7dd6e2df75b4b7dd612df7578b7dd5d0002570b7dd562df75560f8d542df7544b7dd4c2df7434b7dd0a2df73c8b7dcf12df73a8b7dce52df7380b7dca92df7284b7dc9d2df7254b7dc912df7228b7dc892df71f8b7dc7d83041f0b7dc7423f7134b7dc412f7a0f4bde8352f7a0c4bde82a1f580a4bde81d2f7a020b7de242df76f8b7ddb82df7588b7dd612df7558b7dd512df7530b7dcf62df73c4b7dcea2df73a4002ce82df7380b7dc962df7254b7dc852df71f8b7dc7d83031f0b7dc742df7104bde8361f580d4bde8292f7a074bde8082df7890b7ddc22df7704b7ddb82df7578b7dd5d2df7554b7dd4c2df7404b7dcfe2df73d8b7dcf12df73a8b7dce92df7380b7dc9d2df7258b7dc952df71f8b7dc7d83021f0b7dc7425f7104bde8361f580d4bde8292f7a074bde8082df7890b7ddb82df7578b7dd5d0005570b7dd522df7530b7dcfe2df73f40014fc2df73c8b7dce02df7284b7dc7e2df71f60c047c2df71d07ddc412f7a0d4b7dc292f7a074bde808 i) else (hintBucket 0x2a921743599b494b5404aa81b5b86cd800 0xb7de242df76e0b7dd622df7574b7dd562df7554b7dd4c2df73f4b7dcf52df73a4b7dce02df7284b7dc952df7214b7dc7e2df71f4b7dc741f77104bde8352f7a0a4bde8082df7890b7ddc22df7704b7ddb82df7578b7dd5d2df7548b7dd512df7530b7dcfd2df73d4b7dce92df7380b7dca12df7244b7dc892df71f8b7dc7d2df71d07ddc4123f70d4bde8292f7a020b7de2583ef890b7ddc300067080019c12df76fcb7ddb983ee6e0b7dd4d83ed530b7dd032df73fc0014fd2df73de0f14f52df73ccb7dceb83e33a4b7dce72df73860ec8e02df728e0df4a12df727cb7dc972df724c0010912df722e0e9c892df721cb7dc7f832b1fa0b347d2df71ecb7dc7582701d0bde84381d9104bde83f2f7a0de05e8352f7a0ccbde82b824d0a4bde8272f7a07cb1dc1b307d04cb7dc0f2f7a0260128082df7a40b7de242df76e0b7dd6d2df75a8b7dd6900025a0b7dd622df7584b7dd5d2df7558b7dd4c2df73f8b7dcfd2df73d4b7dcf22df73a8b7dce52df7380b7dcad2df72a4b7dca12df7274b7dc8a2df7224b7dc7e2df71f4b7dc742df7134bde84923f7104bde83d2f7a0d4bde82a1f580a4bde81d2f7a020b7de902df7890b7ddb82df75b8b7dd6d000a5b0b7dd692df7588b7dd612df7558b7dd4c2df7434b7dd092df7404b7dcf52df7394b7dce02df7278b7dc9d2df7228b7dc892df71f8b7dc7d2df71d0b1dc4d2f7a124bde8412f7a0d4bde82a1f580a4b13c112f7a020bdea902f7a890bde9b82f7a5b8bde96d000a5b0b7dd692f7a588bde961000a5808fdd5d2f7a558bde94c2df7434b1dd0923f7404bde8fd2f7a3d4bde8e52f7a380b1dcad2f7a2a8b7dca900112a0bde8a123f7274c1f48a286522481a07e24601f4c1f4742f7a0f8bde83d2f7a0d4bde8322f7a0a8bde8292f7a078c1f4122f7a0220fea2583f78920fd9b983f36e0001d6383f0588001d61000257c001d5783ec5580009530007534001d4c83eb40e0f110100153fe0f88f783de3d40054f300023ac0008e700023940054e183b13820fa8a3001127c00109d83a625c004493000722c001c8a837b224000887835c1fe0ca47e82cb1f400447b00111d609bc7483e910e05e04100030fe09303782460d4000c3300070ac001c2a81d70a400082780e807c000c1b80a204c000c0f00030260124082df7a40b7de2e2df78b4b7de292df7890b7ddce2df7734b7ddc22df77040065c02df76f8b7ddb82df75b8b7dd6d83e05b0b7dd692df7588b7dd612df7554b7dd522df75440005502df7530b7dd0d2df7428b7dd092df7408b7dcfd2df73d8b7dcf52df73a8b7dce92df7380b7dcad2df72a4b7dca22df7284b7dc952df7244b7dc852df71f8b7dc7d83091f0b7dc7425f7134bde8492f7a1087d60412f7a0d4b7dc312f7a0a88f5c292f7a074bde808 i))) else (if Nat.blt j 128 then (if Nat.blt j 127 then (hintBucket 0x5063972c0b932e85f162a13105602a5400 0xb7de902df7738b7ddcd2df7708b7ddc183ed700b7ddbd2df76e0b7dd6a2df75a40005682df7558b7dd522df75440009502df7434b7dd012df73f4b7dcf12df73a4b7dce52df7380b7dca92df7284b7dc9d2df7258b7dc952df7224b7dc852df71f8b7dc7d2df71d08fdc4d2f7a104bde83d2f7a0d87d60352f7a0a4bde8252f7a020b7de242df7708b7ddc12df76e0b7dd5e2df7574b7dd512df7530b7dd022df7404b7dcf12df7380b7dc9d2df7258b7dc952df71f8b7dc7d2df71d097dc412f7a0d87d60352f7a0a4bde8082f7a890bde9c22f7a704bde9b82f7a578bde95d2f7a544bde94c2f7a404bde8f12f7a3a4bde8e0307d274c1f496286525481a07e24601f4c1f4742f7a108bde8412f7a0d8bde8352f7a020b7de250006890b7ddc383f1708001dc12df76fcb7ddb900076e0b7dd5f000157800055d2df755cb7dd530002544b7dd4d0001530b7dd0383c6404b7dcff2df73dcb7dcf300023c4b7dceb83f53a4b7dce72df73860ed0e02df728cb7dc9f0004274b7dc97000725a0df8952df724cb7dc8b2df721cb7dc7f832d1fa0b3c7d2df71ecb7dc7582721d0bde843817b104bde83f2f7a0dc001c3681da0d4b7dc332f7a0ae0fd0292f7a09cbde81f2c7706cc1f4132df703cbde809804c020b7ddb82df7544b7dd4c2df7380b7dc7e2df71f4b7dc7425f70d4bde82a2f7a0a4bde8082df7890b7ddb82df7578b7dd5d83f2570b7dd522df7544b7dd4c2df73f4b7dce92df7380b7dca12df71f8b7dc7d2df71d07ddc412f7a0d4bde8292f7a020b7de25000a890b7ddb9000a6e0b7dd4d83f1530b7dd032df73fc0014fd2df73dcb7dcf32df73ae0f7ce92df739cb7dce183b3380b7dca3000a284b7dc9f2df725cb7dc932df722cb7dc872df71fe0cb07e82ce1f4b7dc7b2df71d609c4742f7a10c0028412f7a0fcbde837000a0d4bde8332f7a0ae0924292f7a09cbde81f2c7706cc1f4132df703cbde809804b020b7de242df76e0b7dd622df7574b7dd562df7554b7dd4c2df7404b7dcf52df7394b7dce02df7274b7dc952df7224b7dc7e2df71f4b7dc7423f7104bde8352f7a0a4bde808 i) else (hintBucket 0x408a253bd418edc904c3518148c074e800 0x2df7a40b7de242df76e0b7dd6e2df75b400256c2df75a4b7dd622df7584b7dd562df7530b7dcfe2df73f4b7dcea2df73a4b7dce02df72b4b7dca92df7284b7dc952df7214b7dc7e2df71f4b7dc742df7134bde8492f7a104bde8352f7a0a88f5c292dd3074bde8082df7a40b7de242df76e0b7dd6d2df75a8b7dd6900015a0b7dd622df7584b7dd5d2df7558b7dd4c2df7434b7dd092df7404b7dcfd2df73a8b7dce92df7380b7dc9e2df7274b7dc952df7248b7dc8a2df7214b7dc7e2df71f4b7dc742c77134bde8491f77104a1e83d307d0d4c1f42a23d70a4c1f411307d020bdea902f7a890bde9b82f7a5b8bde96d00095b0b7dd692f7a588bde96100095807ddd5d2f7a558bde94c2df7434bde90a2c774240055082f7a4047ddcfd2f7a3a8bde8e92f7a380b1dcad2df72a47ddca1307d274c1f4952afa21481a07e24601f4c1f4742f7a0f8bde83d2f7a0d4bde8322f7a0a8bde8292f7a078c1f4122f7a02210262584068921015b984026e000196383ff588001961000157c00195783ec558000553000653400194c83fe40c0054ff00053f60f94f700153cc0018eb00063aa0f24e9000139c0054e183b63820ff4a3838228400449f83ac25e0ea095001124c00048b000121c000485835e1fe0cbc7e82d11f400447b00111d609d07483fc10e07784100030fe096c3782570d4000c3300060ac00182a817e0a400042780e907c000c1b80a304c000c0f00030260138082df7890b7ddce2df77340029cc2df7724b7ddc22df76e0b7dd622df75840019602df7558b7dd522df75440009502df7434b7dd092df7404b7dcf12df73a4b7dce52df7380b7dcad2df72a4b7dc962df7254b7dc892df7214b7dc7e2df71f4b7dc742f7a134bde8492f7a104bde8361f580d4bde8292f7a094bde8082df7890b7ddc22df76e0b7dd622df7584b7dd562df7544b7dd4c2df7408b7dd01000b400b7dcf12df7380b7dc962df7254b7dc852df71f8b7dc7d2df71d097dc412f7a0d87d60352f7a0a4bde8082f7a890bde9c22f7a6e0b7dd622f7a584bde9562f7a544bde94c2f7a404bde8f12f7a3a4bde8e0307d258a194952df721481a07e24601f4c1f4742f7a108bde841821d100bde8362f7a0d4bde8082df7894001a242df770e0fb9c22df76fcb7ddb900076e0b7dd6300065880019612df755c0009562df754c0009512df753400054c2df740e0f85012df73fcb7dcf72df73cc0008f12df73ae0fe4e92df739cb7dce183b5380b7dca32df727cb7dc97000725a0dfc952df724cb7dc8b2df721c0010852df71fe0cb87e82d01f4b7dc7b2df71d609cc742f7a10e092c412f7a0fcbde83700070da076c352df70ccbde82b83f80a4bde8272f7a07cb1dc1b307d04cb7dc0f2f7a026013408 i)) else (if Nat.blt j 129 then (hintBucket 0x746d282c8b9365c8474250b0fc9858b000 0x2df7894001e242df770e0fbdc22df76fcb7ddb900066e0b7dd630007588001d612df755c0005562df754c0005512df753400054c2df740cb7dcff2df73dc0018f683cb3d4b7dcf32df73acb7dce70005394b7dce183b9380b7dca383ab284b7dc9f2df725cb7dc930001244b7dc8b8408224b7dc872df71fe0ccc7e82d51f4b7dc7b2df71d609dc742f7a10e0968412f7a0fcbde83700060da0600352df70ccbde82b84070a4bde8272f7a07cb1dc1b307d04cb7dc0f2f7a0260144082df7a40b7ddca2df77240009c82df75b8b7dd6d2df7588b7dd6183ed580b7dd5d2df7554b7dd522df75440005502df7530b7dd092df7404b7dcfd2df73d4b7dcf12df73a8b7dce92df7380b7dcad2df7284b7dc9d2df7254b7dc912df7214b7dc7e2df71f4b7dc741f77134bde8412f7a0f4bde8352f7a0c4bde82a23d70a4bde8082df7890b7ddbe2df76f4b7ddb82df7588b7dd612df7548b7dd4c2df73f4b7dcea2df73a4b7dce02df7288b7dca12df7214b7dc7e2df71f4b7dc742177104c1f435307d0a88f5c29307d020bdea242f7a6f8bde9bd2f7a6e0bde9622f7a584bde9522f7a530bde8fd2f7a3a8bde8e92f7a380a1e8a1307d254abe88520681f891807d307d1d0bde8422f7a104bde82a2f7a0a4bde8082df7894001e242df76fc0009be00026f4b7ddb900016e0b7dd6384005880019612df757cb7dd572df754c0005522df753400194c2df740cb7dcff00053f4b7dcf72df73ccb7dceb00063aa0f28e92df739cb7dce183b8380b7dca38383284b7dc9f2df725e1010952df724cb7dc8b2df721c0004852df71fe0cc87e82d41f4b7dc7b2df71d609d8742f7a10e0780412f7a0fcbde83784030d4bde8332f7a0ac00182a817f0a4b7dc272f7a07cb1dc1b307d04cb7dc0f2f7a0260140082df76e0b7dd512df7530b7dce02df71f8b7dc7d2df71d097dc352f7a0a8bde8292f7a020b7de242df76e0b7dd5e2df757610055c2df7548b7dd512df7530b7dd012df7380b7dc9d2df7224b7dc7e2df71f4b7dc7423f7104bde8352f7a0a4bde8082df78940026242df76e40025b82df753610014c2df740c0025012df73fcb7dcf72df73ccb7dceb2df739cb7dce183b7380b7dca32df727c00109d2df725cb7dc932df722e0ea4892df721cb7dc7f83311fa0b4c7d2df71ecb7dc7582751d0bde8430009104bde83f2f7a0dc0024352f7a0ccbde82b82580a4bde8272f7a07cb1dc1b307d04cb7dc0f2f7a026013c08 i) else (if Nat.blt j 130 then (hintBucket 0x609bba3f5819ae8937a2b260c0c0306000 0xb7de902df78b8b7de2a2df78a4000a282df7890b7ddce2df7728b7ddc90002720b7ddb82df75b8b7dd6d2df7584b7dd5e2df757400055c2df7554b7dd522df75440005502df7530b7dd092df7404b7dcfd2df73d4b7dcf12df73a8b7dce92df7380b7dcae2df72b4b7dc922df72440044902df7214b7dc7e2df71f4b7dc74307d1387d604d307d104bde83d307d0d4c1f431307d0a88f5c29307d020b7de250007890b7ddc32df76fc0009bd2df76e40011b82df758c001d620006584b7dd5f2df755cb7dd530001548b7dd4d0006530b7dd032df73fc0008fd2df73de0d90f52df73ccb7dceb00063aa0f38e92df739cb7dce183bc380b7dca300072880044a12df727cb7dc8b2df721c0004852df71fe0d887e00111f4b7dc7b2df71d4004474307d10c001c4281e4104b7dc3f307d0de029435307d0ccc1f42b00060aa0608292df709e03ac1f2c7706cc1f4132df703cc1f4098053020bdea902f7a8b8b7de2a2f7a8a4000a282f7a890bde9ce2f7a728bde9c90002720bde9b82f7a5b8bde96d2f7a584bde95e2df757400055c2f7a554bde9522f7a5440005502f7a530bde9092f7a404b7dcfd2f7a3d4bde8f12f7a3a8bde8e92f7a380c1f4ae28652b4c1f4a12df7274c1f495307d244abe88520681f891807d307d1d0bde84e2f7a134bde8322f7a0c4000c302f7a0a8bde8292f7a020bdea250007890bde9c32f7a6fc0009bd2f7a6e4000db82f7a58c001d620006584bde95f2f7a55cbde9530001548bde94d0006530bde9032f7a3fc0008fd2f7a3de03b0f52f7a3ccbde8eb00063aa0f34e92f7a39cbde8e183bb380c1f4a3000728a0e1ca12f7a27cc1f49780a5254c1f493307d22cabe88700012160d847f83351fa0b5c7d2f7a1ecc1f47582791d0bde8430007108000c412f7a0fcbde82b00060a8000c292f7a09cbde81f2f7a06cc1f4132f7a03cbde8090003020001e2500078900009c300026fc0009bd00016e40005b8000658c001d62000658400055f000155c000553000154800194d000653000090300023fc0008fd84103de103cf500153cc0018eb00063aa0f30e9000139c0054e183ba380001ca3000728a0e18a1000227e103897840d254004493000122c00048700012160d807f83341fa0b587d00111ec00447582781d0001c43000710a078c4100020fe103037840b0d4000c3300060ac00182a81810a400042780ea07c000c1b80a404c000c0f00030260148082df7890b7ddce2df77340025cc2df7724b7ddc22df76e0b7dd622df7584001d602df7558b7dd522df75440005502df7434b7dd092df73d8b7dcf52df73a4b7dce52df7380b7dcad2df72a4b7dca12df7244b7dc892df7214b7dc7e2df71f4b7dc742f7a134bde8492f7a104bde83623d70d4bde8292f7a094bde8082df7890b7ddc22df76e0b7dd622df7584b7dd562df7544b7dd4c2df73d8b7dcf52df7394b7dce02df7288b7dca1000c280b7dc912df71f8b7dc7d2df71d085dc41307d0d88f5c35307d0a4c1f4082f7a890bde9c22f7a6e0b7dd622f7a584bde9562f7a544bde94c2f7a3d8bde8f52df7394bde8e01afa284abe891307d22481a07e24601f4c1f4742f7a108bde8418225100bde8362f7a0d4bde808 i) else (hintBucket 0x19256c8f966635c1a98074e800 0xb7de902df78b8b7de2d2df78a4b7de242df7728b7ddc92df7708b7ddbe2df76f40009bc2df76e0b7dd6e2df75b60fd56c2df75a4b7dd622df7584b7dd552df7548b7dd510001540b7dd4c2df7438b7dd0d83db430b7dd092df73f4b7dcea2df73a4b7dce02df72b4b7dca92df7288b7dca12df7254b7dc912df7214b7dc7e2df71f4b7dc7425f7134bde8492f7a1087d60412f7a0d4bde8312f7a0a88f5c292f7a020b7de902df78b8b7de2d84048b0b7de292df7890b7ddca2df7724b7ddc22df76f8b7ddbd00026f0b7ddb82df75b8b7dd6d2df75a4b7dd622df7584b7dd552df7548b7dd510001540b7dd4c2df7434b7dd092df73f4b7dcf52df73c4b7dcea2df73a4b7dce02df72b8b7dcad839e2b0b7dca92df7288b7dca12df7214b7dc7e2df71f4b7dc742177134c1f449307d1087d6041307d0d4bde831307d0a88f5c29307d020bdea902f7a8b8bdea2d84038b0bdea292f7a890bde9ca2f7a724bde9c22df76f8bde9bd00026f0bde9b82f7a5b8bde96d83f45b0bde9692f7a588bde9612f7a554bde9522df75440005502f7a530bde90d2f7a424bde8fd2f7a3d4b7dcf12f7a3a8bde8e92f7a3806be8ad307d2a4c1f4a22865284c1f4952df7244abe88520681f891807d307d1d0bde84e2f7a13608ac4c2f7a124bde8422f7a104bde82a2f7a0a4bde8082df78be10162e00078b6100a2c2df78ac000a292df7894001e242df770c0009c22df76fc0009be00026f40009bc2df75be0fd96e00065b60fcd6c2df75ac0005692df758c001d620006584b7dd5f2df755c0005552df754c00055200015440005502df753400194c2df743e0f990d2df742c0055092df740cb7dcff00023f4b7dcf784143d4b7dcf300053c4b7dceb00063aa0f40e92df739cb7dce183bd380b7dcaf83ae2b4b7dcab00112a4b7dca3000728a0e28a12df727cb7dc978413254b7dc930004244b7dc8b2df721c0004852df71fe0cdc7e82d91f4b7dc7b2df71d609ec742f7a13e09784d2f7a12c000c492f7a10c001c4281e7104b7dc3f2f7a0de1048352f7a0cc000c312f7a0ac00182a81850a4b7dc272f7a07cb1dc1b307d04cb7dc0f2f7a0260154082df7a40b7de2e2df78a8b7de2900028a0b7de242df7738b7ddca2df77240009c82df76e0b7dd6e2df75b4b7dd612df7578b7dd5d0001570b7dd552df7548b7dd510001540b7dd4c2df7424b7dcf22df73c40054f02df73a8b7dce92df7380b7dcae2df72b4b7dca12df7274b7dc952df7244b7dc852df71f8b7dc7d2df71d0bde84e1f58134bde8412f7a0f4bde8352f7a0c4bde82a23d70a4bde8082df7894001e242df770cb7ddbf00026f4b7ddb900056e0b7dd6300075880019612df757cb7dd572df754c0005522df753400194c2df740cb7dcff00023f4b7dceb00063a80054e92df739cb7dce10015380b7dca3000728a0e20a12df727cb7dc978364254b7dc932df722cb7dc870001214b7dc7f00151fa0d8c7d2df71ecb7dc75827a1d0bde843000710a0794412df70fcbde83780ec0d4bde8332f7a0ac00182a81830a4b7dc272f7a07cb1dc1b80a604cb7dc0f2f7a026015008 i)))))))))
def s28Links (i token : Nat) (_ : Nat × List Nat × List (Nat × Nat × Nat)) : Option (Nat × Nat) := hintLink (s28Hints i) token
def s28Cut (i : Nat) := hintCloses s28Mask s28Goal s28Sample.1 s28Cuts (s28Hints i)
def s28Check := dagCheckNode s28Mask s28Goal s28Chart s28Cut 1045 s28States #[] s28Links s28Sample s28Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Roots : dagCheckRoots s28Mask s28Goal s28Chart (s28Cut 0) [] (dagRef 1045 s28States #[] s28Links 0) s28StockWords 10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block0 : treeBlock 0 32 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block32 : treeBlock 32 32 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block64 : treeBlock 64 32 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block96 : treeBlock 96 32 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block128 : treeBlock 128 32 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block160 : treeBlock 160 32 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block192 : treeBlock 192 32 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block224 : treeBlock 224 32 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block256 : treeBlock 256 32 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block288 : treeBlock 288 32 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block320 : treeBlock 320 32 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block352 : treeBlock 352 32 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block384 : treeBlock 384 32 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block416 : treeBlock 416 32 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block448 : treeBlock 448 32 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block480 : treeBlock 480 32 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block512 : treeBlock 512 32 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block544 : treeBlock 544 32 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block576 : treeBlock 576 32 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block608 : treeBlock 608 32 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block640 : treeBlock 640 32 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block672 : treeBlock 672 32 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block704 : treeBlock 704 32 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block736 : treeBlock 736 32 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block768 : treeBlock 768 32 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block800 : treeBlock 800 32 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block832 : treeBlock 832 32 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block864 : treeBlock 864 32 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block896 : treeBlock 896 32 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block928 : treeBlock 928 32 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block960 : treeBlock 960 32 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block992 : treeBlock 992 32 s28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Block1024 : treeBlock 1024 21 s28Check = true := by decide +kernel
theorem s28Blocks : treeBlock 0 1045 s28Check = true := (@treeBlock_merge 0 512 533 s28Check (@treeBlock_merge 0 256 256 s28Check (@treeBlock_merge 0 128 128 s28Check (@treeBlock_merge 0 64 64 s28Check (@treeBlock_merge 0 32 32 s28Check s28Block0 s28Block32) (@treeBlock_merge 64 32 32 s28Check s28Block64 s28Block96)) (@treeBlock_merge 128 64 64 s28Check (@treeBlock_merge 128 32 32 s28Check s28Block128 s28Block160) (@treeBlock_merge 192 32 32 s28Check s28Block192 s28Block224))) (@treeBlock_merge 256 128 128 s28Check (@treeBlock_merge 256 64 64 s28Check (@treeBlock_merge 256 32 32 s28Check s28Block256 s28Block288) (@treeBlock_merge 320 32 32 s28Check s28Block320 s28Block352)) (@treeBlock_merge 384 64 64 s28Check (@treeBlock_merge 384 32 32 s28Check s28Block384 s28Block416) (@treeBlock_merge 448 32 32 s28Check s28Block448 s28Block480)))) (@treeBlock_merge 512 256 277 s28Check (@treeBlock_merge 512 128 128 s28Check (@treeBlock_merge 512 64 64 s28Check (@treeBlock_merge 512 32 32 s28Check s28Block512 s28Block544) (@treeBlock_merge 576 32 32 s28Check s28Block576 s28Block608)) (@treeBlock_merge 640 64 64 s28Check (@treeBlock_merge 640 32 32 s28Check s28Block640 s28Block672) (@treeBlock_merge 704 32 32 s28Check s28Block704 s28Block736))) (@treeBlock_merge 768 128 149 s28Check (@treeBlock_merge 768 64 64 s28Check (@treeBlock_merge 768 32 32 s28Check s28Block768 s28Block800) (@treeBlock_merge 832 32 32 s28Check s28Block832 s28Block864)) (@treeBlock_merge 896 64 85 s28Check (@treeBlock_merge 896 32 32 s28Check s28Block896 s28Block928) (@treeBlock_merge 960 32 53 s28Check s28Block960 (@treeBlock_merge 992 32 21 s28Check s28Block992 s28Block1024))))))
theorem s28Known : Known s28Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s0Stock) s1Stock) s2Stock) s3Stock) s4Stock) s5Stock) s6Stock) s7Stock) s8Stock) s9Stock) s10Stock) s11Stock) s12Stock) s13Stock) s14Stock) s15Stock) s16Stock) s17Stock) s18Stock) s19Stock) s20Stock) s21Stock) s22Stock) s23Stock) s24Stock) s25Stock) s26Stock) s27Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Stock : Lower s28Mask s28StockWords s28Goal 11 := by
  refine lowerDag (width := 21) ?_ ?_ ?_ ?_ (by intro k m h; simp at h) ?_ ?_ ?_ ?_ s28Roots s28Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s28StockWords; decide +kernel
  · decide +kernel
  · intro i token s v
    refine hintClosesSound (by unfold Masked; decide +kernel) s28Known ?_ (s28Hints i) token s v
    simp only [s28Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
end PEqualNP.Outside.L_meta_60778


open PEqualNP.Outside.L_meta_60778 in
theorem PEqualNP.Outside.L_meta_60778 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (274910649 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  rintro ⟨C, fan, size, eval⟩
  let pair (r : Fin 21) : Fin 6 × Fin 6 := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 5)].getD r.val (0, 0)
  let raw : List (BitVec 21) := [0x3f, 0x7c2, 0x7884, 0x39108, 0xd2210, 0x1a4420]
  let goal : BitVec 21 := 0x5def9
  have root : Lower (fullMask 21) (raw.map BitVec.toNat) goal.toNat (10 + 1) :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s28Stock
  refine twolitLower pair raw goal 274910649 ?_ ?_ root C fan size eval
  · decide +kernel
  · decide +kernel

