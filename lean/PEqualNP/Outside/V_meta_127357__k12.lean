import PEqualNP.Defs

-- SPDX-License-Identifier: Apache-2.0
-- Generic checker adapted from public proof V_meta_125790__k9 in pequalnp-proofs.
-- Instance data and circuit generated independently.

namespace PEqualNP.Outside.V_meta_127357__k12_aux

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

theorem dagMask64Bit (i : Nat) : (fullMask 64).testBit i = decide (i < 64) := by
  rw [fullMask, Nat.testBit_two_pow_sub_one]

def dagPackWords (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ tail => (w &&& fullMask 64) ||| (tail <<< 64)) ws

def dagLaneMarks (n : Nat) : Nat :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 64)) n

def dagOmitted (a b : Nat) (left right : Bool) : Nat :=
  (if left then 0 else 1 <<< (64*a)) ||| (if right then 0 else 1 <<< (64*b))

def dagPackedPair (mask goal packed marks erased out : Nat) (directed : Bool) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    dagForceWord code (fun code =>
      dagForceWord (code &&& 511) (fun p =>
        dagForceWord (code >>> 9) (fun n =>
          let up := (packed >>> p) &&& marks
          let down := (packed >>> n) &&& marks
          let contrast := if directed then up &&& (down ^^^ marks) else up ^^^ down
          let gateOK := if directed then !out.testBit p || out.testBit n else out.testBit p == out.testBit n
          goal.testBit p && mask.testBit n && !goal.testBit n && Nat.blt p 64 && Nat.blt n 64 &&
            gateOK && Nat.beq (contrast &&& (marks ^^^ erased)) 0)))

theorem dagPackBits {ws : List Nat} {i row : Nat} (inside : i < ws.length) (width : row < 64) :
    (dagPackWords ws).testBit (64*i+row) = (ws.getD i 0).testBit row := by
  induction ws generalizing i with
  | nil => simp at inside
  | cons w ws ih =>
    change ((w &&& fullMask 64) ||| (dagPackWords ws <<< 64)).testBit (64*i+row) = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp [dagMask64Bit, width, Nat.not_le.mpr width]
    | succ i =>
      have hi : i < ws.length := by simpa using inside
      have crossed : 64 ≤ 64*i.succ+row := by omega
      have offset : 64*i.succ+row-64 = 64*i+row := by omega
      have past : ¬ 64*i.succ+row < 64 := by omega
      simp [crossed, offset, dagMask64Bit, past, ih hi]

theorem dagMarkBits {length i : Nat} (inside : i < length) :
    (dagLaneMarks length).testBit (64*i) = true := by
  induction length generalizing i with
  | zero => omega
  | succ length ih =>
    change (1 ||| (dagLaneMarks length <<< 64)).testBit (64*i) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < length := by omega
      have crossed : 64 ≤ 64*i.succ := by omega
      have offset : 64*i.succ-64 = 64*i := by omega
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
  have omitted : (dagOmitted a b left right).testBit (64*i) = false := by
    have cleared (j : Nat) (keep : Bool) (h : keep = true ∨ w ≠ ws.getD j 0) :
        (if keep then 0 else 1 <<< (64*j)).testBit (64*i) = false := by
      rcases h with yes | diff
      · simp [yes]
      · have ne : i ≠ j := fun same => diff (same ▸ atIndex).symm
        cases keep <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, show 64*j ≠ 64*i by omega]
    simp [dagOmitted, Nat.testBit_or, cleared a left leftMem.2, cleared b right rightMem.2]
  let p := code &&& 511
  let n := code >>> 9
  let marks := dagLaneMarks ws.length
  let signal := dagPackWords ws
  have mark : marks.testBit (64*i) = true := dagMarkBits inside
  have test {j : Nat} (within : j < 64) :
      ((signal >>> j) &&& marks).testBit (64*i) = w.testBit j := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mark, Bool.and_true,
      Nat.add_comm j, dagPackBits inside within, atIndex]
  have h := congrArg (fun word => Nat.testBit word (64*i)) (Nat.beq_eq.mp closure)
  simp only [Nat.zero_testBit] at h
  change (((if directed then (signal >>> p &&& marks) &&& ((signal >>> n &&& marks) ^^^ marks)
      else (signal >>> p &&& marks) ^^^ (signal >>> n &&& marks)) &&&
    (marks ^^^ dagOmitted a b left right)).testBit (64*i)) = false at h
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

abbrev GuidedState := Nat × List Nat × List (Nat × Nat × Nat)
abbrev GuidedBounds := List (Nat × List Nat × Nat × Nat)
abbrev GuidedLinks := Nat → Nat → Option (Nat × Nat)
abbrev GuidedChart := Option ({ rows : List Nat // rows.length = 24 })

def dagLookupFast (index data iw sb tb db kb trials : Nat) : GuidedLinks := fun i token =>
  dagForceWord (unpack index iw i) (fun entry =>
    dagForceWord (entry >>> sb) (fun start =>
      let size := unpack entry sb 0
      let width := tb + db + kb
      (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
        (fun _ next lo hi =>
          if Nat.blt lo hi then
            dagForceWord ((lo+hi)/2) (fun mid =>
              dagForceWord (unpack data width mid) (fun word =>
                dagForceWord (unpack word tb 0) (fun key =>
                  if Nat.beq token key then some (unpack (word >>> tb) db 0, word >>> (tb+db))
                  else if Nat.blt token key then next lo mid else next (mid+1) hi)))
          else none) trials) start (start+size)))

def dagGateSlot (token : Nat) : Nat :=
  let a := token / (12*64)
  let b := token / 12 % 64
  let op := token / 4 % 3
  4*b*(b-1) + 2*b + 8*a + (if Nat.beq op 2 then 0 else 4*op) + token % 4

def dagUnpackGuides (isolated falls both iw fw : Nat) (links : GuidedLinks) : GuidedLinks := fun i token =>
  match links i (if Nat.beq i 0 then token else dagGateSlot token) with
  | some (idx, 1) => some (unpack isolated 28 idx, 1)
  | some (idx, 2) => some (unpack falls 24 idx, 2)
  | some (idx, 3) =>
    let c := unpack both (iw + fw) idx
    some (unpack isolated 28 (unpack c iw 0) ||| (unpack falls 24 (c >>> iw) <<< 28), 3)
  | other => other

def dagSignAt (w p n : Nat) (sign : Bool) : Prop :=
  w.testBit p = sign ∧ w.testBit n = !sign

theorem dagBinPositive {a b p n : Nat} {d : Bool} (h : dagSignAt (binWord d a b) p n true) :
    dagSignAt a p n true ∨ dagSignAt b p n true := by
  cases d
  · by_cases ha : a.testBit n = false
    · exact Or.inl (and_cu a b p n h.1 h.2 (by simp [ha]))
    · exact Or.inr (and_cv a b p n h.1 h.2 (by cases e : a.testBit n <;> simp_all))
  · by_cases ha : a.testBit p = true
    · exact Or.inl (or_cu a b p n h.1 h.2 ha)
    · exact Or.inr (or_cv a b p n h.1 h.2 (by cases e : a.testBit p <;> simp_all))

theorem dagBinSigned {a b p n : Nat} {d sign : Bool} (h : dagSignAt (binWord d a b) p n sign) :
    dagSignAt a p n sign ∨ dagSignAt b p n sign := by
  cases sign
  · have swapped : dagSignAt (binWord d a b) n p true := ⟨h.2, h.1⟩
    rcases dagBinPositive swapped with ha | hb
    · exact Or.inl ⟨ha.2, ha.1⟩
    · exact Or.inr ⟨hb.2, hb.1⟩
  · exact dagBinPositive h

theorem dagNotSigned {mask a p n : Nat} {sign : Bool}
    (mp : mask.testBit p = true) (mn : mask.testBit n = true)
    (h : dagSignAt (mask ^^^ a) p n sign) : dagSignAt a p n (!sign) := by
  cases sign <;> cases ap : a.testBit p <;> cases an : a.testBit n <;>
    simp_all [dagSignAt, Nat.testBit_xor]

theorem dagReadOnce {mask goal k t : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k t S) (tight : S.card + t = k + 1) :
    ∃ sign : Nat → Bool, ∀ p n,
      mask.testBit p = true → mask.testBit n = true →
      goal.testBit p = true → goal.testBit n = false →
      ∃ w ∈ S, dagSignAt w p n (sign w) := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨_, rfl, _⟩ := live
    exact ⟨fun _ => true, fun p n _ _ hp hn => ⟨goal, by simp, hp, hn⟩⟩
  | succ k ih =>
    rcases live with ⟨u,U,a,rfl,rfl,_,hf,tail⟩ | ⟨U,a,b,d,rfl,_,_,ab,hf,tail⟩
    · let z := mask ^^^ a
      have noZ : z ∉ U := fun h => hf (Finset.mem_insert_of_mem h)
      have size := (liveWordSize tail).2
      change (insert z U).card + u ≤ k + 1 at size
      rw [Finset.card_insert_of_notMem noZ] at size
      have noA : a ∉ U := by
        intro h
        rw [Finset.insert_eq_of_mem h] at tight
        omega
      rw [Finset.card_insert_of_notMem noA] at tight
      obtain ⟨sign, hsign⟩ := ih tail (by
        change (insert z U).card + u = k + 1
        rw [Finset.card_insert_of_notMem noZ]
        omega)
      refine ⟨fun w => if w = a then !sign z else sign w, ?_⟩
      intro p n mp mn hp hn
      obtain ⟨w, mem, hit⟩ := hsign p n mp mn hp hn
      rcases Finset.mem_insert.mp mem with rfl | other
      · exact ⟨a, Finset.mem_insert_self .., by simpa using dagNotSigned mp mn hit⟩
      · exact ⟨w, Finset.mem_insert_of_mem other, by
          simpa [show w ≠ a from fun h => noA (h ▸ other)] using hit⟩
    · let z := binWord d a b
      have noZ : z ∉ U := fun h => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
      have size := (liveWordSize tail).2
      change (insert z U).card + t ≤ k + 1 at size
      rw [Finset.card_insert_of_notMem noZ] at size
      have noB : b ∉ U := by
        intro h
        rw [Finset.insert_eq_of_mem h] at tight
        have := Finset.card_insert_le a U
        omega
      have noA : a ∉ insert b U := by
        intro h
        rw [Finset.insert_eq_of_mem h, Finset.card_insert_of_notMem noB] at tight
        omega
      rw [Finset.card_insert_of_notMem noA, Finset.card_insert_of_notMem noB] at tight
      obtain ⟨sign, hsign⟩ := ih tail (by
        change (insert z U).card + t = k + 1
        rw [Finset.card_insert_of_notMem noZ]
        omega)
      refine ⟨fun w => if w = a ∨ w = b then sign z else sign w, ?_⟩
      intro p n mp mn hp hn
      obtain ⟨w, mem, hit⟩ := hsign p n mp mn hp hn
      rcases Finset.mem_insert.mp mem with rfl | other
      · rcases dagBinSigned hit with ha | hb
        · exact ⟨a, Finset.mem_insert_self .., by simpa using ha⟩
        · exact ⟨b, Finset.mem_insert_of_mem (Finset.mem_insert_self ..), by simpa using hb⟩
      · have na : w ≠ a := fun h => noA (Finset.mem_insert_of_mem (h ▸ other))
        have nb : w ≠ b := fun h => noB (h ▸ other)
        exact ⟨w, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem other), by simpa [na, nb] using hit⟩

def dagRises (w p n : Nat) : Bool := !w.testBit p || w.testBit n

theorem dagRisesSpec {w p n : Nat} : dagRises w p n = true ↔ (w.testBit p = true → w.testBit n = true) := by
  cases e : w.testBit p <;> simp [dagRises, e]

theorem dagBinRises {a b p n : Nat} {d : Bool} (ha : dagRises a p n = true)
    (hb : dagRises b p n = true) : dagRises (binWord d a b) p n = true := by
  apply dagRisesSpec.mpr
  cases d
  · simp only [binWord, Bool.false_eq_true, ite_false, Nat.testBit_and, Bool.and_eq_true]
    exact fun h => ⟨dagRisesSpec.mp ha h.1, dagRisesSpec.mp hb h.2⟩
  · simp only [binWord, ite_true, Nat.testBit_or, Bool.or_eq_true]
    exact fun h => h.elim (fun h => Or.inl (dagRisesSpec.mp ha h)) (fun h => Or.inr (dagRisesSpec.mp hb h))

theorem dagOneNotChain {mask goal p n q m k t : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k t S) (one : t ≤ 1)
    (mp : mask.testBit p = true) (mn : mask.testBit n = true)
    (mq : mask.testBit q = true) (mm : mask.testBit m = true)
    (hp : goal.testBit p = true) (hn : goal.testBit n = false)
    (hq : goal.testBit q = true) (hm : goal.testBit m = false)
    (rise : ∀ w ∈ S, dagRises w p n = true ∧ dagRises w n q = true ∧ dagRises w q m = true) : False := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨_, rfl, _⟩ := live
    have h := (rise goal (by simp)).1
    simp [dagRises, hp, hn] at h
  | succ k ih =>
    rcases live with ⟨u,U,a,rfl,rfl,_,_,tail⟩ | ⟨U,a,b,d,rfl,_,_,_,_,tail⟩
    · have eq : u = 0 := by omega
      subst u
      have fall (i j : Nat) (hi : goal.testBit i = true) (hj : goal.testBit j = false)
          (other : ∀ w ∈ U, dagRises w i j = true) :
          dagSignAt (mask ^^^ a) i j true := by
        obtain ⟨w, mem, hi', hj'⟩ := liveDirected tail hi hj
        rcases Finset.mem_insert.mp mem with rfl | mem
        · exact ⟨hi', hj'⟩
        · have e := other w mem
          simp [dagRises, hi', hj'] at e
      have f₁ := dagNotSigned (sign := true) mp mn (fall p n hp hn (fun w h =>
        (rise w (Finset.mem_insert_of_mem h)).1))
      have f₂ := dagNotSigned (sign := true) mq mm (fall q m hq hm (fun w h =>
        (rise w (Finset.mem_insert_of_mem h)).2.2))
      have e := (rise a (Finset.mem_insert_self ..)).2.1
      have an : a.testBit n = true := f₁.2
      have aq : a.testBit q = false := f₂.1
      simp [dagRises, an, aq] at e
    · apply ih tail one
      intro w mem
      rcases Finset.mem_insert.mp mem with rfl | other
      · have ha := rise a (Finset.mem_insert_self ..)
        have hb := rise b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
        exact ⟨dagBinRises ha.1 hb.1, dagBinRises ha.2.1 hb.2.1, dagBinRises ha.2.2 hb.2.2⟩
      · exact rise w (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem other))

def dagRowsOK (mask goal p n q m : Nat) : Bool :=
  (mask.testBit p && mask.testBit n && mask.testBit q && mask.testBit m) &&
    (goal.testBit p && (goal.testBit n == false) && goal.testBit q && (goal.testBit m == false))

def dagIsolated (mask goal code : Nat) (ws : List Nat) : Bool :=
  let p := unpack code 6 0
  let n := unpack code 6 1
  let q := unpack code 6 2
  let m := unpack code 6 3
  let w := ws.getD (code >>> 24) 0
  dagRowsOK mask goal p n q m &&
    (w.testBit p && (w.testBit n == false) && (w.testBit q == false) && w.testBit m) &&
    ws.all (fun v => v == w || ((v.testBit p == v.testBit n) && (v.testBit q == v.testBit m)))

def dagChain (mask goal code : Nat) (ws : List Nat) : Bool :=
  let p := unpack code 6 0
  let n := unpack code 6 1
  let q := unpack code 6 2
  let m := unpack code 6 3
  dagRowsOK mask goal p n q m &&
    ws.all (fun w => dagRises w p n && dagRises w n q && dagRises w q m)

theorem dagIsolatedSound {mask goal code k t : Nat} {ws : List Nat}
    (live : LiveWord mask goal k t ws.toFinset)
    (noShare : t ≠ 0 → ws.toFinset.card + t = k + 1) :
    dagIsolated mask goal code ws = false := by
  apply Bool.eq_false_iff.mpr
  intro checked
  let p := unpack code 6 0
  let n := unpack code 6 1
  let q := unpack code 6 2
  let m := unpack code 6 3
  let w := ws.getD (code >>> 24) 0
  change (dagRowsOK mask goal p n q m &&
    (w.testBit p && (w.testBit n == false) && (w.testBit q == false) && w.testBit m) &&
    ws.all (fun v => v == w || ((v.testBit p == v.testBit n) && (v.testBit q == v.testBit m)))) = true at checked
  simp only [dagRowsOK, Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨⟨⟨⟨⟨mp,mn⟩,mq⟩,mm⟩,⟨⟨⟨hp,hn⟩,hq⟩,hm⟩⟩,
    ⟨⟨⟨wp,wn⟩,wq⟩,wm⟩⟩,same⟩ := checked
  have eqs (v : Nat) (hv : v ∈ ws.toFinset) (ne : v ≠ w) :
      v.testBit p = v.testBit n ∧ v.testBit q = v.testBit m := by
    have h := List.all_eq_true.mp same v (List.mem_toFinset.mp hv)
    simpa [ne] using h
  have posNot : t ≠ 0 := by
    intro zero
    subst t
    obtain ⟨v,hv,vq,vm⟩ := liveDirected live hq hm
    by_cases h : v = w
    · rw [h, wq] at vq
      contradiction
    · have e := (eqs v hv h).2
      simp [vq, vm] at e
  obtain ⟨sign, choose⟩ := dagReadOnce live (noShare posNot)
  obtain ⟨a,ha,sa⟩ := choose p n mp mn hp hn
  obtain ⟨b,hb,sb⟩ := choose q m mq mm hq hm
  have wa : a = w := by
    by_contra ne
    have e := (eqs a ha ne).1
    cases h : sign a <;> simp [dagSignAt, h, e] at sa
  have wb : b = w := by
    by_contra ne
    have e := (eqs b hb ne).2
    cases h : sign b <;> simp [dagSignAt, h, e] at sb
  rw [wa] at sa
  rw [wb] at sb
  have clash := sa.1.trans sb.1.symm
  simp [wp,wq] at clash

theorem dagChainSound {mask goal code k t : Nat} {ws : List Nat}
    (live : LiveWord mask goal k t ws.toFinset)
    (checked : dagChain mask goal code ws = true) : ¬ t ≤ 1 := by
  intro one
  let p := unpack code 6 0
  let n := unpack code 6 1
  let q := unpack code 6 2
  let m := unpack code 6 3
  change (dagRowsOK mask goal p n q m &&
    ws.all (fun w => dagRises w p n && dagRises w n q && dagRises w q m)) = true at checked
  simp only [dagRowsOK, Bool.and_eq_true, beq_iff_eq] at checked
  obtain ⟨⟨⟨⟨⟨mp,mn⟩,mq⟩,mm⟩,⟨⟨⟨hp,hn⟩,hq⟩,hm⟩⟩,rise⟩ := checked
  apply dagOneNotChain live one mp mn mq mm hp hn hq hm
  intro w mem
  obtain ⟨⟨a,b⟩,c⟩ := by simpa only [Bool.and_eq_true] using
    (List.all_eq_true.mp rise w (List.mem_toFinset.mp mem))
  exact ⟨a,b,c⟩

def dagSignCloses (mask goal kind code : Nat) (state : GuidedState) : Bool :=
  let fuel := state.1
  let ws := state.2.1
  if Nat.beq kind 1 then (ws.length == fuel) && dagIsolated mask goal code ws
  else if Nat.beq kind 2 then (ws.length == fuel) && dagChain mask goal code ws
  else if Nat.beq kind 3 then (ws.length + 1 == fuel) && dagChain mask goal (code >>> 28) ws &&
    dagIsolated mask goal (unpack code 28 0) ws
  else false

theorem dagSignClosesSound {mask goal kind code : Nat} {state : GuidedState}
    (viable : WordViable mask goal state) : dagSignCloses mask goal kind code state = false := by
  obtain ⟨fuel,ws,path⟩ := state
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change ws.Nodup at nd
  change LiveWord mask goal k t ws.toFinset at live
  have size := (liveWordSize live).2
  have card := List.toFinset_card_of_nodup nd
  rw [card] at size
  change k ≤ fuel at cap
  apply Bool.eq_false_iff.mpr
  intro checked
  simp only [dagSignCloses] at checked
  split at checked
  · obtain ⟨width, isolated⟩ := Bool.and_eq_true_iff.mp checked
    have wide := beq_iff_eq.mp width
    have sound := dagIsolatedSound (code := code) live (fun pos => by rw [card]; omega)
    rw [sound] at isolated
    contradiction
  · split at checked
    · obtain ⟨width, chain⟩ := Bool.and_eq_true_iff.mp checked
      have wide := beq_iff_eq.mp width
      exact dagChainSound live chain (by omega)
    · split at checked
      · obtain ⟨w, isolated⟩ := Bool.and_eq_true_iff.mp checked
        obtain ⟨width, chain⟩ := Bool.and_eq_true_iff.mp w
        have wide := beq_iff_eq.mp width
        have two := dagChainSound live chain
        have sound := dagIsolatedSound (code := unpack code 28 0) live (fun _ => by rw [card]; omega)
        rw [sound] at isolated
        contradiction
      · contradiction

def dagActualLinks (entries : GuidedLinks) : GuidedLinks := fun i token =>
  match entries i token with
  | some (dst, 0) => some (dst, 0)
  | _ => none

def dagUsedBounds (bounds : GuidedBounds) (bits : Nat) : GuidedBounds :=
  List.rec (motive := fun _ => Nat → GuidedBounds) (fun _ => [])
    (fun b _ next bits => if Nat.beq (bits &&& 1) 0 then next (bits >>> 1)
                          else b :: next (bits >>> 1)) bounds bits

theorem dagUsedBoundsSub (bounds : GuidedBounds) (bits : Nat) : dagUsedBounds bounds bits ⊆ bounds := by
  induction bounds generalizing bits with
  | nil => simp [dagUsedBounds]
  | cons b tail ih =>
    intro x h
    change x ∈ (if Nat.beq (bits &&& 1) 0 then dagUsedBounds tail (bits >>> 1)
                else b :: dagUsedBounds tail (bits >>> 1)) at h
    split at h
    · exact List.mem_cons_of_mem _ (ih _ h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih _ h)

theorem dagUsedBoundsSound {mask goal bits : Nat} {bounds : GuidedBounds} {state : GuidedState}
    (known : Known bounds) (submasks : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (viable : WordViable mask goal state) :
    dagKnownCloses goal (dagUsedBounds bounds bits) state = false := by
  rw [dagKnownClosesEq]
  exact knownClosesSound (fun b h => known b (dagUsedBoundsSub bounds bits h))
    (fun b h => submasks b (dagUsedBoundsSub bounds bits h)) viable

def dagGuidedRef (mask goal count : Nat) (states : Nat → Option GuidedState)
    (entries : GuidedLinks) (i token : Nat) (state : GuidedState) : Bool :=
  match entries i token with
  | some (dst, 0) => dagRef count states #[] (fun _ _ => some (dst, 0)) i token state
  | some (code, kind) => dagForceWord code (fun concrete => dagSignCloses mask goal kind concrete state)
  | _ => false

theorem dagGuidedLink {mask goal count i token : Nat}
    {states : Nat → Option GuidedState} {entries : GuidedLinks} {state : GuidedState}
    (viable : WordViable mask goal state)
    (ok : dagGuidedRef mask goal count states entries i token state = true) :
    dagRef count states #[] (dagActualLinks entries) i token state = true := by
  cases e : entries i token with
  | none => simp [dagGuidedRef, e] at ok
  | some entry =>
    obtain ⟨code, kind⟩ := entry
    cases kind with
    | zero => simpa [dagGuidedRef, dagRef, dagActualLinks, e] using ok
    | succ kind => simp [dagGuidedRef, e, dagForceWordEq, dagSignClosesSound viable] at ok

def dagForceHistory (history : List (Nat × Nat × Nat))
    (use : List (Nat × Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => (List (Nat × Nat × Nat) → Bool) → Bool) (fun k => k [])
    (fun step _ next k =>
      dagForceWord step.1 (fun z => dagForceWord step.2.1 (fun x => dagForceWord step.2.2 (fun y =>
        next (fun tail => k ((z,x,y)::tail)))))) history) use

theorem dagForceHistoryEq (history : List (Nat × Nat × Nat))
    (use : List (Nat × Nat × Nat) → Bool) : dagForceHistory history use = use history := by
  induction history generalizing use with
  | nil => rfl
  | cons step tail ih =>
    obtain ⟨z,x,y⟩ := step
    change dagForceWord z (fun a => dagForceWord x (fun b => dagForceWord y (fun c =>
      dagForceHistory tail (fun rest => use ((a,b,c)::rest))))) = _
    simp only [dagForceWordEq, ih]

def dagGuidedNode (mask goal count : Nat) (chart : GuidedChart) (bounds : GuidedBounds)
    (states : Nat → Option GuidedState) (entries : GuidedLinks) (active : Nat → Nat)
    (sample : Nat × Nat) (tags : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, history) => dagForceWords ws (fun forced =>
      dagForceHistory history (fun recipes =>
        dagStateOK mask forced && dagCheckChildren mask goal chart (dagKnownCloses goal (dagUsedBounds bounds (active i)))
          (dagGuidedRef mask goal count states entries (i+1)) (fuel, forced, recipes) sample (tags i)))

theorem dagGuidedAll {mask goal width count : Nat} {chart : GuidedChart} {bounds : GuidedBounds}
    {states : Nat → Option GuidedState} {entries : GuidedLinks} {active : Nat → Nat} {sample : Nat × Nat}
    {tags : Nat → List (Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (known : Known bounds) (submasks : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (verified : treeBlock 0 count (dagGuidedNode mask goal count chart bounds states entries active sample tags) = true) :
    ∀ cap i saved, i < count → states i = some saved →
      saved.1 = cap → ∀ k t, k ≤ cap → ¬LiveWord mask goal k t saved.2.1.toFinset := by
  have autos : DagMovesOK mask goal width #[] := by intro i m h; simp at h
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k t kBound live
    rcases s with ⟨remaining,words,history⟩
    let s : GuidedState := (remaining,words,history)
    change states i = some s at stateEq
    have checked := treeBlock_at verified (Nat.zero_le i) (by simpa using iBound)
    change dagGuidedNode mask goal count chart bounds states entries active sample tags i = true at checked
    simp only [dagGuidedNode, stateEq, dagForceWordsEq, dagForceHistoryEq, Bool.and_eq_true] at checked
    obtain ⟨nd,masked⟩ := dagStateOKSpec checked.1
    have viable : WordViable mask goal s := ⟨nd,k,t,sFuel ▸ kBound,live⟩
    have scanned := checked.2
    simp only [dagCheckChildren, Bool.and_eq_true, decide_eq_true_eq] at scanned
    rcases wordProgress scanned.1.1 viable with hit | ⟨child, possible, cv⟩
    · simpa [hit] using scanned.1.2
    obtain ⟨a,b,op,keep,ha,legal,eval⟩ := possible
    have accepted := dagChildAt checked.2 ha legal eval goalMask cv nd
      (dagLocalOpen goalMask chartOK cv (dagUsedBoundsSound known submasks cv))
    have r := dagGuidedLink cv accepted
    have ⟨less,cm⟩ := childStateData eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_,k',t',fits,clive⟩ := cv
    obtain ⟨j,dest,bound,restore,fuelEq,tail⟩ := dagLinked maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' t' fits tail

theorem lowerGuided {mask goal width fuel count : Nat} {stock : List Nat} {chart : GuidedChart}
    {states : Nat → Option GuidedState} {entries : GuidedLinks} {active : Nat → Nat}
    {sample : Nat × Nat} {tags : Nat → List (Nat × Nat)}
    {bounds : GuidedBounds} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask) (goalMask : Masked mask goal) (proper : properWord mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (stockMasked : ∀ w ∈ stock, Masked mask w) (stockNd : stock.Nodup)
    (essential : witnesses.all (essentialB mask goal stock) = true)
    (known : Known bounds) (submasks : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (rootCheck : dagCheckRoots mask goal chart (dagKnownCloses goal bounds) witnesses
      (dagRef count states #[] (dagActualLinks entries) 0) stock fuel = true)
    (nodeCheck : treeBlock 0 count (dagGuidedNode mask goal count chart bounds states entries active sample tags) = true) :
    Lower mask stock goal (fuel+1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k,t,S,hk,live,sub⟩ := extractWordLive stockMasked build hit proper
  have included : S ⊆ stock.toFinset := fun w hw => List.mem_toFinset.mpr (sub w hw)
  obtain ⟨token,tokenBound,eq⟩ := rootToken stock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := rootState stock fuel token
  have eq' : state.2.1.toFinset = S := eq
  have fits : k ≤ fuel := by omega
  have still : LiveWord mask goal k t state.2.1.toFinset := by rwa [eq']
  have v : WordViable mask goal state := ⟨(rootWordSublist stock token).nodup stockNd,k,t,fits,still⟩
  have closed : dagKnownCloses goal bounds state = false := by
    rw [dagKnownClosesEq]
    exact knownClosesSound known submasks v
  have openRoot := dagLocalOpen goalMask chartOK v closed
  have allowed : dagAllowedRoot witnesses state.2.1 = true := by
    apply List.all_eq_true.mpr
    intro entry mem
    apply List.contains_iff_mem.mpr
    rw [← List.mem_toFinset, eq']
    exact essentialRequired (List.all_eq_true.mp essential entry mem) sub live
  have checked := treeBlock_at rootCheck (Nat.zero_le token) (by simpa using tokenBound)
  change (!dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart (dagKnownCloses goal bounds) state ||
    dagRef count states #[] (dagActualLinks entries) 0 token state) = true at checked
  simp only [allowed,openRoot,Bool.not_true,Bool.false_or] at checked
  have stateMask : ∀ w ∈ state.2.1, Masked mask w := by
    intro w hw
    exact stockMasked _ ((rootWordSublist stock token).subset hw)
  have autos : DagMovesOK mask goal width #[] := by intro i m h; simp at h
  obtain ⟨i,s,hi,restore,cap,plan⟩ := dagLinked maskBounds autos stateMask checked still
  exact dagGuidedAll maskBounds goalMask chartOK known submasks nodeCheck fuel i s hi restore cap k t fits plan

theorem dagCutsSubset {mask : Nat} {bs : List (Nat × List Nat × Nat × Nat)}
    (h : bs.all (fun b => mask &&& b.1 == b.1) = true) :
    ∀ b ∈ bs, mask &&& b.1 = b.1 :=
  fun b hb => beq_iff_eq.mp (List.all_eq_true.mp h b hb)

def sBase : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def sGoal : Nat := 0x72eef0c0eeeec0c0

def s0Mask : Nat := 0xa000a000a000a000
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [1, 4, 5]
def s0Fact : Nat × List Nat × Nat × Nat := (s0Mask, s0StockWords, 6, s0Goal)
def s0Witnesses := unpackWitnesses s0StockWords [7693, 277005, 540223]
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s0Sample : Nat × Nat := (0x5a3f0e8fc1e3f1e8fc5a0d0e8341e0d178fc3e3f, 9)
def s0Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x36dfdf2fdf36d0ffd34f1fef35d2fef35d3fdf36d 0x0 0x0 3 1 (fun i t =>
  (dagLookupFast 0x13381b4c3801 0x6f1aa601bc629806f18a6013d1f17b5dd534bd0b129094150108007 9 4 5 3 2 4) (i - 0) t)
def s0Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 12 0xc4162901100e (i - 0)
def s0Tags := dagTraceTags s0Mask 9 (dagTagBases s0StockWords 0x4c95247 0x78fc7e3 9) 5 s0Data
def s0States := dagTrace s0Mask s0StockWords 5 s0Data
def s0Active : Nat → Nat := fun i => unpack 0x0 1 i
def s0Check := dagGuidedNode s0Mask s0Goal 4 s0Chart s0Cuts s0States s0Links s0Active s0Sample s0Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 4 s0States #[] (dagActualLinks s0Links) 0) s0StockWords 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block0 : treeBlock 0 4 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Blocks : treeBlock 0 4 s0Check = true := s0Block0
theorem s0Known : Known s0Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Stock : Lower s0Mask s0StockWords s0Goal 6 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s0Known _ s0Roots s0Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s0StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s1Mask : Nat := 0xf0000000f0000000
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [0, 1, 5]
def s1Fact : Nat × List Nat × Nat × Nat := (s1Mask, s1StockWords, 6, s1Goal)
def s1Witnesses := unpackWitnesses s1StockWords [14876, 277532, 540223]
def s1Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([(0x8000000080000000, 0)], [(0x1000000010000000, 15), (0x2000000020000000, 14), (0x4000000040000000, 1)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 6 :=
  dagShiftLower (width := 64) s1Move s0Stock (by decide +kernel)

def s2Mask : Nat := 0x8800880088008800
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [2, 4, 5]
def s2Fact : Nat × List Nat × Nat × Nat := (s2Mask, s2StockWords, 4, s2Goal)
def s2Witnesses := unpackWitnesses s2StockWords [7691, 275979, 538171]
def s2Cuts : List (Nat × List Nat × Nat × Nat) := []
def s2Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s2Sample : Nat × Nat := (0x5e3b178ac360b0f8ec363b178fc3e3f, 7)
def s2Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x0 0x0 0x0 1 1 (fun i t =>
  (dagLookupFast 0x9 0x7 2 1 3 1 2 1) (i - 0) t)
def s2Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s2Tags := dagTraceTags s2Mask 7 (dagTagBases s2StockWords 0x188eeb 0x1be783 7) 3 s2Data
def s2States := dagTrace s2Mask s2StockWords 3 s2Data
def s2Active : Nat → Nat := fun i => unpack 0x0 1 i
def s2Check := dagGuidedNode s2Mask s2Goal 1 s2Chart s2Cuts s2States s2Links s2Active s2Sample s2Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Roots : dagCheckRoots s2Mask s2Goal s2Chart (dagKnownCloses s2Goal s2Cuts) s2Witnesses (dagRef 1 s2States #[] (dagActualLinks s2Links) 0) s2StockWords 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block0 : treeBlock 0 1 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Blocks : treeBlock 0 1 s2Check = true := s2Block0
theorem s2Known : Known s2Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 4 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s2Known _ s2Roots s2Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s2StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s3Mask : Nat := 0xf0000000f000000
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [0, 1, 5]
def s3Fact : Nat × List Nat × Nat × Nat := (s3Mask, s3StockWords, 4, s3Goal)
def s3Witnesses := unpackWitnesses s3StockWords [12824, 275480, 537658]
def s3Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([(0x400000004000000, 1), (0x800000008000000, 4)], [(0x100000001000000, 13), (0x200000002000000, 10)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 4 :=
  dagShiftLower (width := 64) s3Move s2Stock (by decide +kernel)

def s4Mask : Nat := 0xff00000000000000
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [0, 1, 2]
def s4Fact : Nat × List Nat × Nat × Nat := (s4Mask, s4StockWords, 4, s4Goal)
def s4Witnesses := unpackWitnesses s4StockWords [29240, 291387, 555064]
def s4Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([(0x8800000000000000, 0)], [(0x1100000000000000, 45), (0x2200000000000000, 30), (0x4400000000000000, 15)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4StockWords s4Goal 4 :=
  dagShiftLower (width := 64) s4Move s2Stock (by decide +kernel)

def s5Mask : Nat := 0xff000000ff000000
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [0, 1, 2, 5]
def s5Fact : Nat × List Nat × Nat × Nat := (s5Mask, s5StockWords, 8, s5Goal)
def s5Witnesses := unpackWitnesses s5StockWords [12824, 275480, 555064, 799802]
def s5Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact, s3Fact, s4Fact]
def s5Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s5Sample : Nat × Nat := (0x1c8fc723a0f8ec3c180d8e8343b0c8ec32381e060363f0d0e0341c1e8ec783a0f0e87c3b1e0fc3c3f0e8fc321c1c8e032181c8ec78380d0603e3f1e0707c3f0e870363b1f0e8343a0f0707a3f, 34)
def s5Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x73cfdf171eef91ffee392ffee393fdf73c3ef971e0e39ffe071eef90ffee391ef971e2ef971e4fdf73c 0xef9e3cffee9e73ce39e39edbe9a61dffee9a 0xa30e14462492110608080 4 3 (fun i t =>
  (dagLookupFast 0x139e344336bcd054da633583b00e801 0x3d0664ad05a389924452221b3a29c6cdb65d926b0bdc52c25156d1c4450ed9353d27450f671336913e48b22f815209902a207600d1c69b8adb860a2d514b295842a0bd45202500ab3650e2e696b08d24a32309174b1f0cf2871034816409203916fbb6d982ab5552925450e835017a8a404a01496e43619866b7353925c50e02c415809c02840410000f 11 4 7 4 2 4) (i - 0) t)
def s5Data : Nat → Nat × Nat := fun i =>
  decodeNode 3 15 0x24b4c96192cec4c64b298a1024601240208078 (i - 0)
def s5Tags := dagTraceTags s5Mask 34 (dagTagBases s5StockWords 0xc08d8b324c23f85eb3c7340d7bad20f931 0xef6feb5760143c1e3ee4fe257699278951 34) 7 s5Data
def s5States := dagTrace s5Mask s5StockWords 7 s5Data
def s5Active : Nat → Nat := fun i => unpack 0x2db89749 3 i
def s5Check := dagGuidedNode s5Mask s5Goal 10 s5Chart s5Cuts s5States s5Links s5Active s5Sample s5Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Roots : dagCheckRoots s5Mask s5Goal s5Chart (dagKnownCloses s5Goal s5Cuts) s5Witnesses (dagRef 10 s5States #[] (dagActualLinks s5Links) 0) s5StockWords 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Block0 : treeBlock 0 10 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Blocks : treeBlock 0 10 s5Check = true := s5Block0
theorem s5Known : Known s5Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s4Stock) s3Stock) s1Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5StockWords s5Goal 8 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s5Known _ s5Roots s5Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s5StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s6Mask : Nat := 0xaa00aa00aa00aa00
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [1, 2, 4, 5]
def s6Fact : Nat × List Nat × Nat × Nat := (s6Mask, s6StockWords, 7, s6Goal)
def s6Witnesses := unpackWitnesses s6StockWords [7693, 269835, 537097, 800315]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6StockWords s6Goal 7 := by
  apply essentialLift (witnesses := s6Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel

def s7Mask : Nat := 0xa0a0a0a000000000
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [1, 3, 4]
def s7Fact : Nat × List Nat × Nat × Nat := (s7Mask, s7StockWords, 6, s7Goal)
def s7Witnesses := unpackWitnesses s7StockWords [20005, 285221, 548415]
def s7Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([(0xa000000000000000, 0)], [(0xa000000000, 24), (0xa00000000000, 16), (0xa0000000000000, 8)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7StockWords s7Goal 6 :=
  dagShiftLower (width := 64) s7Move s0Stock (by decide +kernel)

def s8Mask : Nat := 0xa0a0a0a0a0a0a0a0
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [1, 3, 4, 5]
def s8Fact : Nat × List Nat × Nat × Nat := (s8Mask, s8StockWords, 7, s8Goal)
def s8Witnesses := unpackWitnesses s8StockWords [3589, 285221, 535045, 802367]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8StockWords s8Goal 7 := by
  apply essentialLift (witnesses := s8Witnesses) (cut := s7Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s7StockWords) (by decide +kernel)
  · exact s7Stock
  · decide +kernel

def s9Mask : Nat := 0xf000f000f000f000
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [0, 1, 4, 5]
def s9Fact : Nat × List Nat × Nat × Nat := (s9Mask, s9StockWords, 7, s9Goal)
def s9Witnesses := unpackWitnesses s9StockWords [14876, 269324, 539149, 802367]
def s9Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([(0xa00000000000a000, 0), (0x50000000, 9), (0xa0000000, 16)], [(0x500000000000, 23), (0xa00000000000, 16), (0x5000000000005000, 7)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 7 :=
  dagShiftLower (width := 64) s9Move s8Stock (by decide +kernel)

def s10Mask : Nat := 0xff00ff00ff00ff00
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [0, 1, 2, 4, 5]
def s10Fact : Nat × List Nat × Nat × Nat := (s10Mask, s10StockWords, 11, s10Goal)
def s10Witnesses := unpackWitnesses s10StockWords [12824, 269324, 531466, 799241, 1061946]
def s10Cuts : List (Nat × List Nat × Nat × Nat) := [s5Fact, s6Fact, s9Fact]
def s10Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s10Sample : Nat × Nat := (0x7a381e8347a0c17828583b0f834340c070ac720a178305a3b160603e3a0f87036291e8e8721c170a03a090d8a8361c070247828168a03c380d8e07c1c0e8ec3228078a4342807060720b0c8e81e3b070ec582a0e860343f1e0ec72181682c780c178a458081f0a8583f0c8fc1c080d8241e0c1f0e03c3b078285c0a0f0603408070a858291683072090f030320817834722a1e8707818170ec320a0c8e05a2b1c8fc360a178a81e2b1782c722b070fc320c170ac343b0d8ac32290c8ec5838168fc783a1c8a0581c0f0e81e0916824342a0d070580d1e0fc3e3b0d8e85e3b1c8e8320b1e8ec7c3b0d8fc5c3a0702c5828070703a0c078fc5c3f0c824340b0c870320d070343a3f0d0e05c2a0f0fc580c1c8a47838070303218168a472380d060781c070285e2b1f0e83a0d1c8ec5a0d1f0fc360b0f0701e0b0d028363b078343a1c0f8fc343a1e8fc5e3f, 147)
def s10Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x5fdb22c5fdd32c1eef35d5fde32c5fde32d471aa2c6fef2db3aac71e132c2cf3ef970f2feea395e1a32c1ef936f332cedb1a5dfef1279fef4fef2f90a5dfef3ed9e1a0e1aed92ed9e1a4fcf2592fdd73e3fdd73e173efdd5fcf2594fef2593ffd71e073cfdf5fef2595fdf73c3fef2594fdfa2c3fdfa2c3aace1a4edb22c2aace1a4e9a22c3aac71a2aac71a232cedb5edb36d2ef936f2ef935f4fed35b3fefa5d3fed35b234fed9061aef91fdd32e032efdd1ef971f3fdd32e5fdd32e232efdd134fef94fed2db071fef94fdd32e5fed2db071effd161aef9132cfdf036ce9b5e1936c4fde36c4fde32c5e9b36c1fef2792fef6191fef71d2fee35d2fef2791fcf2791279fcf132dfde1fefa793ef929a4ef929a0fef35d4fef2da3fef2da4e9b36c5eef35d5fef2db2a79fef5fef29a3fed35d0ef971e162cfdb1fcf71d122cfdb132cfdd132cfcf032efdf2fdd32e132efdd132cfde0639fdf3fefa391639fde1ecf7192fdf72c072cfdf4edf32c1feee192ef92db4ef92da2ed929a3ef92db3ed970f3ed929a1fcf2193ef971a171aef9071aef922daef912daef9134fed92ed934f3ed934f4fdf73c3fdf72c2ffd71e3edb32c3ef961a4fee71d371dfee3fcf6193fee71d271eef93ffee391fee6192ed970f232ce9a032cfdb4fdb32c171deee1fcf7190eee71d3eee71d1efe71d2efe71d0efe71d1fefa391ffee391fcf6192ffee393ef92da0ffeaf91fee71d1eee71d2eee71d2efd71e0efee391efd71e271deee071deee071defe2fdf32c0fee71d1a39fef4e9a72c4ef971e2ef92da1619fcf2619fcf271dfee02daef9071dfee171dfee1ef92da2e39ffe235dfee135dfee2fee71d17192cf4fdba2c3fef619032dfdf5fdf36c036cfdf2fdf36d4fdf36c0edb32c234e6191ffd34f134e619136dfdf3fdf36d5fdf32d3edb72c6fdf36d0ffe71d0a79fef022cfdf036dfdf1ef961a034fef96e9b32c2fefa793ef934f2ef970f0fefa390a39fef1ef970f2ef934f2fef35d4fdf32d1eb934f1fdd36f3fdd36f136ffdd2fcf6192fefa391eb970e3fef71d1eb934e0ffee39132cedb2fef71d0e9a32c1fec71d3e9a72c6fefa794edb32c5fefa5d6fef35d4fdf22c032ce9b3fefa79132ce9a2ef929a1fef35d4fef29a3fef29a3eef29a3eef35d4eef35d4fef2db5fdf36d4fdf36d6e9a32c5e9b32c4e9b32c3ef971e1a79fef235dfef032cedb5fef2792ef971e4fefa792ef971a4fef2794fefa5d1ef971a3fdf22c3fdf32c3e9a32c1ffd71e2ef961a6edb32c1ef934f0e39ffe3fed2db3fef2db1e39ffe5fefa79135dfef035dfef171eef9071eef9032ce9a5edb32c5e9a32c4e9a32c5fee35d3fee35d4fee35d1ef971e032cfdf4fdf32c5fdf32c4fef35d3fef35d5fef35d6fdf32c 0xfdd33c35d73e2ce32effee9eacf259fdd71a2cf35deda29e2dbef9fdee1afdbe1aed922ceda2aced920e36d279ffce9aaed35dfeea2caed279aed259fdee9aa6d35da79e1aa5961a25963e61a28e34e29bfec30efeea8e2cf36de1961afdd32cfcf2d9fda28efdd32dfeea8ffda29eed920ffce29aef9a3cffeebcef9a2dfeeaadfdd30f61a2afff9e19fce33cfce32ded928fe9a299fda28f2ce32d72ca3970e29be9a21973ce3de39edfe9a21dfda61def9e3cfdfe9afcf36cffde9afcf34e2ce33cef9a2cfeeaac70e29afeea9aeda28fffee9bfce32c35d73c2ce32ceda2ae34e29afdd30eff9e9afdbe9aff9e1affeeb936da7928e32cacf35d30e29a71936d71934fe9a28eeda28effce1affee9afda61929a61928e33def9a6de9a639e9a61de39edb30e29b61926fa2c31f73ce3961922d71d32fe1920f71d34f71d36de9a28fe9a619 0x4a139abfd606d4064a443b134827485a48377e2dd207d011a003a020b02fce04560128242815960256234613465a463746296229cc12c224ca052412c812c2226211448d7e674a0148121a03a001280146013211c203c602c402250dc220c003be04be22288dbca604a748e0246124ff5603243cba035403b0fd5606b804b6048804b43a545b241e281e5406b20454f72420b0035602b00c241aae04aa1124f124f0ac114044241642124205a002aa04a806a6032810a42a24584c02421140e424bea216a405a202365aa02d282e9e5a322d422d480e460e320c420c7e2b28cc9ccc2a0c9604243650cf246a2867283324347ecd7ecc243224312430242f980426c796058a6f7c8c9207589d900586294e224e8d3a448e058e2224ab241f661f247a4e7a4e88507e24768c7e841e241d50a4241b8a05880524228604840424595088827382058006248d248b4e24240f4e0c7e075093248f7805247324441805760526077405707772066c736c756c0570066e056c3f6a0668056605640502050024243362046068282d5e0c2467280d24155c045a63243d2424242e241928032438580632052456244f5604242d540452054e2a4e2b4e0550534c2a4e044c2b4c05383d4c04380d24183a04480646063a033a11420440023e042805382a38053806241128023c0c2407280c3a02382b380424022401242c24000e373606340632043004020c060c2e062c050e06002d2a04240d280b240c220b240b2804240524032602222b24042204002a0413040e04242012000700151e061c03022418111a20181f180918020202040100111a01020300171a051a1e061d1a1d1803180416021604140612061005060f0605060206030e0e000b000d020b000c060b0c060a060805000900080604040602040005000300040002 9 7 (fun i t =>
  if Nat.blt i 528 then
    if Nat.blt i 240 then
      if Nat.blt i 96 then
        if Nat.blt i 48 then
          (dagLookupFast 0xc289bb9cb84db48fb0cfad8da65da0979c12988e95cb920f8d5389118747819778e374d06d1f6ac963dc608d5c90559c52cb4e914c4943a33f123bcd384e364831932f8828db2689240a22081fc91d4a1a4c174c150912c90bdc06d4005a0001 0x424734146f428394293640d204101c404124140e40c0842483c3282407714076dc306b41769c216741765407614243702e364073540731c0f2f4172dc012b41729c212740725c0d234241dc2c1c41b1b41a17407134140bc150a8000940659c2e5840657406534064f4063f4273b40637c183640635412254272140e13c315902c58c0357c2453c244fc244bc1047c013702436c0135c0131c012d0161d0111cc011bc0173c016340359c055840753c004a40247403434023fc033640429c03204040bc140a40409412824267440a644255c40158401494013940136401334262f4262b4011c4010e40183029824077dc307bc00784036940165c236340361c2458407534074bc0f4a41743c073ac223640129c1c274011dc021c4011bc021940117c0f1540113c0f114010bc120a4010942483c05824077540771c2f704196dc0f6c417694176540c61c0436400294001dc011c4001bc011940017c011540013c01114000bc060a4000940183c05824247dc2274403714016d40c69c0060c0158c04524004bc0142c1b2f4001dc061c4001bc0112c0108c2e5840653c0b4a4133b40637c1736406354062d40125401214061b40e13401094030141259c2e58411574115340b4f4114740437c1636404354042d4041bc2d5902558c2c53c264fc224bc0e47c263f02436c043100928c041d0101cc041bc0413c0409401824147b4036c4016b402604035f412584144a408424043a4033640323403204031c4031940312403114040840200401824067b403744017302072406674035c4015b412584144a408424233a403364031c40319403114030e412584224a408424213a403364031c4200e403590205841f53c29514024f4034b4024740343c2a414023fc2b3641f3141729c2928c28204031dc261c4031b40317403134030bc1a0a40309403830228241775c0173402714036dc276cc026b01f6a40261c035f403590215841753c21514024f4034b40343c0042c02414023fc24364173141729c2128c08204031dc261c4031b40317403134030bc1a0a40309c00074018240173402704036f4035c4015b41158408424143a4033640d204031c4030e4030d40c084030040183c25824177d4037940175c237340371c0070c026f40361c2458417534174b41743c2142c073a40137c223640135401314012d40129c0f28401254011dc121c401134010b01d0a40109c0d074068241470402604145c404394043640430404204040841483c0582404794177541771c21704176d41769c006841765c216440c6140037c04364003540031c01304002d40029c0128400254001dc061c400134000b01b0a40009c0107c205841b5340543c1d3a40137c05364012d4012941c25c1f154050bc1e0a4050940183c058241b7dc027401972403694016540c61c0158c015240043c013ac01154000bc060a4000940183c058241a7d40175c1c74403714016d40369c006841965c0f6440c61c0158400534004bc014a40043c0142c013ac1b36c01334001dc191c400134000bc010a40009c0107406824117841174411684116440458404564045240442404334041a403824187340d6b402644036340b5f4025c403584034940245402424113641728409204021c4020a402074068241670415604045c404494043640430404204040840183c05824147d404794017540371c1a704016dc126c40c6940361015604015dc025c01658400534004bc064a008424003b0143a40037c043640035c063440031c19304002d4002540021c01204001b0031940009c0108c185840653c0a4a406434133b40637c1736406354062d4062940625401214061b40e134060b40109401054030141259c1858405574115340b4f411474114340437c1636404354042d404294041b40359c17584105340b4f40247403434023fc1636c0930404294041b404134040b4040940682402704036c402604035c404364043040420c125901258c1553c144fc124bc0c47c133fc123b01136c063100728c0621c061d0101cc061bc0613c060fc060900f0140c5840c3a40c3640d2040c1c4041240c0e40c0740c8300d8240c75c0d7340b7140c6dc0f6b40b69c036740c65c0d6340359c1158407534024f4034b4024740343c103640c3140c2940c1dc0e1c40c1b40c1740c0bc0c0a4067740a734086f40a6b40836408204081c408124080e40637c0b3640635406314062540a214061dc0a1c40a1340a0f40859c0b584094f4084b4093f4041dc091c4041340682409704086c409604085c4043640434404304042040859c0a584054f4084b4093f4083b4041dc091c404134040f00b5900a58c034fc074bc0847c0743c011d0091cc011bc01170080b0070a40183c05824077dc02744036940165c0158c015240043c01274000bc060a4068240270402604045c404584043a40436404204040740682405704036c40260404584044a40436404304040740183c05828007d404794017540471c03704016dc026c40369c006840165c0158400534004bc014a4004340037c04364003540031c01304002d400294001d0041c4000b0030a0315902f5802d5302a4f0284b01e4701c4300c3f02b360273101a29006200261d0231c0181b01717005130130b00e0a002093f9593cb583c0533ae4f39b4b34e473304326e3f2563b3bc363883131a292042111b2037a1d3701c3071b2e617107130e50f2ba0b2800a0b9090650503401001000001f 16 6 8 10 2 6) (i - 0) t
        else
          (dagLookupFast 0xb10cab96a751a509a14f9d119c4398ce92998d948c848c808bc3871384c9818d7c5579ca73d871c86f4a6c8b679465495dde5a8d584956c6538d50cb4ec84c4a4ac64889419c3b1a38c9315e2f09279e244d1c211696140a0f9206e304c80013 0x4052a02570318868241ba20d9104c08458422121071082c84125dda292b50754bb9540c720e292304997452322056102928142409b204cd325e8128c793204938244811c408b204490d68afa24ccf2b239191480584021200d90066802f4014604990049b722400e20059002486825eb02b97108b08442421d210710824840e435a20699592c8c9241c52020900f8806c4028f0921006c8030401620090b60c8183e5c12a5f506f28175e436701a106c3ca584029e1129006fc236e1186f0b1004bbc07514e4005226208182513daf1ad06c8826048ac2892944848336419420c91063883164189206d1014a839e40ce95e71071d818c41456ee210304587b41b6205ad06c8826048ac1512888848336419420c71062d801441896e4417768bba541d120685031c838a48c1149b086c881584ca520509026c8128409220471022d8d1440896fc414538b640800a44c40a6388c14460821ad0a944839a294b2b23919144262402c2014900948042401b200a10048801c400b604510025b7104241215910cb08b424e1f2e8bd0a388516428921ad1034c50a45647232290104807c403260501005e801c400b200490d6881a641cd26659591c8c8a4041201d100d88064402c201550084803640142009100388016c08a2004b6e208682413822d8106b884584221210e9086c84204201a1ad10744819e564b23249071481864041201d100d8805c402c2015900a4804a401d200c0745c802cdb952003408188007268321a090ce8865843292189d6e3e86194708a1a0904d08260422e21161087484364210210650822868245b420d9104c08458422521109086c8428420aa103503064b8247bea11e502ebc76cdeb420d8502bbc95840299052900768037e11b664c1004a802125069241d1d048e6c472c299291c6c863447182e4b11c34818323c1291f506f2817541b8a05b77cc18d585629ab12d58878d42561bf20d9586aac315616ab0a71e50ac1de38e2b06f0234ac17c68b6e04958178d0adf04219cd70b686584326f19310c948636431a218c10c58a9115b86a381d0948a29c4ac8212310b10b6485895400522620b49058222bca908308c14460821a096cf0b57045b02116108a48445421b210b108568424420e210490d04b370463622da1086c8433e299210c10822840d4203ad2095ed695674231ad1616882b31c598521a0964d08c6445b021125086c841c420d210590824b059e32c2c51d6086840be28521a092ae0836c57b221105086c8430420e2102953064582423ca91d488e2436d5234901a158cb8d64deb010925006f8436401aa00c5005a3f2b1f15200a70250801d208e2006c7a348017c08b6dc490307c482523ea05d506e2816d5734f0da132cb8f64c0ac2014d00968043c0a1708d90062801dcc8e2006f02348017c08b6d8490017810a4341209c118d88260422c21129086c8430420d2060f0b05007d423ca05d506e3807040b6a0da700d0ac65c6b26056100a6804b4021e0509006fc236401aa00c5005a8029c094200747439b6124005e042b6c108e7b5339a19bd1cd68e64472c239091c6c8e1c4641efe0918ebbf7345b8a31b782d68b69ddb3a31977ec7be5c41ac8e1610ea6824f41a5a091d0687be3ade9b230c51853bd20460ef007118368c174605ef4290d0486744332219610ca48642431b218a10c46811f430e21859021a81831b41449f508f281754238eedc102dbba6c41b4ee5a102cbb85cdbac2014d0097b74a4021edce9006fbc36401aa00c76e60802d4014ed881003bb71cdb072002f6e15b60431c198608c0fa5e792eba959c4aada46641bb017d60b8a6514b1e21168dcb26c4f3527188eca0983a481c1c8b0d44946f8a57351b7a8cd946468d20518e21049061c8c0840c1205cd06de836c413020d7d24b0944a442120ce9066c8d20418e20c6518108307da832080148fbb27b41bce15dd02ea297341b8885bd02dba56b41b4e459f62b0a4534a2582d092676333a409beb4d9026a81314096a049502438220408ee487102368113c1092043c641c8109c684205cd06de816b419b20c810638831241870b1630aa7854b05216d0ef0a6e2536c29ae14c70a5b8525d290e14742439851bd289e943f66123001 16 6 8 7 2 6) (i - 48) t
      else
        if Nat.blt i 144 then
          (dagLookupFast 0xeb05cc2b960f0c8e181c00f7e0efc0df03bc0b7806ec1db0ba54714de00ab7a353727ea4c8d99012f0e523478b8f011d061e743817f20f819e823a8a7500e905d2036116810c2396872a4b424a6288b2490581b9423502290011 0x41898840a419610645419090636418d08f1f41871060a2381d37032202a1d82875b08c58874ea141c87446000a2140088a0212308a1e21d88875821968885821209065841471051a4142905002260d0682215c10b6020d710439410d904204107c821e41071041a41039040d4102904044100c9083236090479849d6127122dc2126d4b1961261d45812c5dcfd710037cf0d90035400c5002940097372340087372040077371cd486b010a40004810041a09066c419910658418d9063441871060a4041d430341a093d6040d71045841109043a410d904204107d041c41069040e41035040a4101104034100101831fe09247d405d50371405b52c6540d87516046577415ccdd6100534012d0043cdd09003bcdceb3c36400c5002940077371cd48690017c042900011f80106b440e8903924b2390c8a406190082401b10064401710058401190042400e90036400d1001c40039000dcdc310682419b10664419610642418d906344047d061c4185906154381d01031da806e8c1e87875981b6107958411310c3c410e10682445e10b68445910458411090436410d1041c4105904151d8d90382409b1025c40d6d03581d545023a444d8732845881021c4082902044080d401e41a08737042d806c5c4112504391a8e10436410ad042041071041a41065040a41011040341961423a414d9052041471050e41961053641481051c41a09035c41161044a1c521043a410d9042041034700c1b96101821b5ed0270405ad4163445606c42410e9033640c81031c40c69021240845030a41011030041961404e4fcf90536414ad051c41465050a41a09167045581045c4112504411a901043641081041c41069040a41011040341a09026040d71045841109043a410d9042f4109d041c41069040a41011040041a09027040d91045841109043a410d9042841071040a4100101831ee08787d411e5017540dc47470405b52c65431873d60405746b5c1dd6100534012d00431c909003b1a4e90037d08d90035400c500294009500211a081001d124706f1a4005f010a40017370419c0d00012da0cb2822b9f73779d41d73a71299c3506dd3d973a61259834f5d24d70ad58d394f4e4bd390c9b42d38ec803a2acdcaa36d38d74e31d38a74e25d38847d20d3874a41c26468390a1f0046600431610c42430e90c36434810c1c410490c0e4300d29ad41aa53ba5406853b9d40658479440e48389044a09296c44d71015840529013a404d90130404b1012440481010d034310107190190e82439b10e64439612642438d9062c438a137154dc374c82419f50675115b13e5d419674b584195d0653d1129063f4eced063712cdb05300d8b13b254ec874d0d1881d29b449274589949239078a4a56119514013452494910b0d4041cfb3f3c4a4d9242843c720016848491283d32090481445f51179445d70d6ccf5a10059d296100574014f014a400df4936c04c3372c 15 6 8 8 2 6) (i - 96) t
        else
          if Nat.blt i 192 then
            (dagLookupFast 0xb49baddbac46aa09a3d99dd89a0f95538c64890d84d182897a61794479017786709c6a1a66cd61955adb57cc578155c74e1f4b4b42e242814241408740413fc23c8d3c4139ca31a129df22dc1ed01b0f11e50ecc0a9102df0242020100470001 0x15083316090479461d7566c849a61265461852c5ddad70c348cdd050037db0db3730400b500294009737234008752204002f370a40017520440004bf00409675a5853d4d484f5352d4f474090d2d3f434ef693ad74d90431410a5041dd6c71041b4105d04134103f5b0e4102f6a0a410250405d6c1104012f0010658538e9051c41439050a4141106824b971045841128bc48410e9040d4102904044060f5a82535f5017540da501654b985195dd9d7352584014f524a2f5210043400ef523acf0d900294002f680a400250005d481100012ec00e3833860b667dcdde7507536db33a69d4194c65c381634e5336528d348d390cbe3a37cdcde36340c34e2dd38a4ba20d382ccc0a264110182405cd036740d91026040d7d125828d28924240cd9031c40c45030a40c1d02004060a257b409c1016b4398d0c5c4dd6d115828909043a40cd9032040c71031a40c49030d40c29040440c00b1ad41aa53ba540e8901a12a6813b9d43a550392406449790406390e8d256311282285b0906444d71015840509013a404d901344049101204047cb81e404712c0e4042901084041cb7064b0110103cfc092782281d08f6c405610142404d90123404714c1a52865011140c29030044a089f6c41991135c405610142404d90134404b1012752c814a1f4047106164dc39010a40c0137824ddb1375c4dd61433a4dcd9371c430290e00d9209067d419d5066d279b10665235913e5d4196763584195d06534192d06474190c7f42418fd3b3b418dca536d68d13b254ec84b51fc1471370f4182c7b0a4ec24b4074dc14b303404050676419990e62894187a0a2a28124902c078790a410190c022c6d2129d8766a129929e61078a84a27568884a18af58465461d4e40137654c849252c4141cf9003dcdcf2123a4b0e73f38850d9242084871451a80028780044a0f648241205117d445e76178445d52c6d445a759684b1973f64401674a584015d00534012d00474010f3742400df6036d48d3011c4002c770a41a09026040d71045841109043a410bd04274107d041c41069040a4100106b44069903a240e492c8e40e290082401f1006c401910051401250041cf1010036400d1002440071000a40020ac064060f6382851f50379d61e101754b1b50369d61a12c65d55910361d296100534012f3c4a4010f3c42400df3c36cf0d10025d0871000bd08290009cf01d018240dd1035c4056d1258275288c4248ce9033640c71030a40c1c760a8760a1d6c2a0da1d2088872000a1d4010383d8a0a1d75409c5036dd51b1036540d64a9588754ca7514093d034b40d0d023f40cef543ad84da1d31874a49c28874848b2040c77581c40c5d031340c3f000a40c04740041a090674419b106584192906364189d061c40445370d4040d01832960a127d411e501754b1b50369d45a12c65cfd910361d7d81015dd816100534012f374a4010f3742400ed0037cf0d90031400b50029cdca10025400843a1c4003f370d4002c490a400050510414e09da0492410e8c50968a31e288190c024188906625256906735196d0658419350642418d90634418cca01f41871060a27c1d3703524e21d82875d21d6c8759c9d58874ea141c87466000a1cc00a18327a090479849d61271271c2126d849a52c658498756604b1773f5ccdd250037cf0d90035400c5002dcdcad0029400950021cdc81001dcdc71001bd486b5e194002f010a400047200519675a584155d42535213d474b5091d4643508fd0c3bd70e90437d74d90435410c5042d410a50425410875b20410775b1c4106d04174104d040fd6c39040bcec2904011c4010183d6a09457d411e5017540da5016540d852c5dd4d7352584014f524a269210043400ef523a400df3c36400b50029400950021d4881000bcdc2900011bc010182491ed016b4398d0b604397d125849109043a40cd9032040c71031240c290404408010182419ed017340dbd066343171375b44961244248ce9033640c71030e40c290c0440e0c988241dd73773409c5036dce9ad0269d459d036540d77375b40d64975841d4f56514093d034b4091d0343ce905033bd5ce7593641cc5442949087562040c77581c40c6d031740c3d030bd44290305c00010e82439b10e64439612642438d939344047d0e1c4382937084041d0e82409c1035c5056d0c58431090c3a430d90d20430712b1a430390c0d430290c044300d0c004060c9582849f50379405d50371d51c1016d4b1973f584b14d2c4b4b10f3f424b0ef3f3a4b0df55364b0d52c314b0a52c254b08741204b0773f1cd4c692c17c34292c01250008a0a41419050c23281039043a30921e224289106430090610 16 6 8 8 2 6) (i - 144) t
          else
            (dagLookupFast 0xb7976aa6ca5d7adac1b549e9d651ee9c3f28fe465c5d8891507d5fe8bdd07762e9a9c95357e67d8c1f1709ab75539a9e4928a221841567da8e0d9ae934c85fd0a9b1409268c3dfc7530d89143822303b483be0512088c0d2000d 0x2068240cd881991032c2063640c68818b103142061c44c0e9880d034123d6845cc881161021b2043440858810a1020e2068247ad08b991022c2044a40884810d9020e2040d4080e8100d034123d604c0b881125021c8e9384086c810ad020e2041a4082481039020525a824c2e69058d172c26042408748b8d9170e22e1a45c2481039170522e0040cb097cf9029b2052b40a3881439028520682404c0811710228a04411d280810d9020e2041a4082481039020520682404c081171022c2044240874810d902182041c4083481055020520407408008060c77412247d402ea80dc500b6a2c6541ac39fd812f2e8ea5c1dab08014d0025a00431d684800ec741d63c3640062800a5000e8ec1c176348005d0009e37124001e39c3b00852000120b0640a0b3f3ee5075c74e3941b727b2e7d611f2c19f1747b2e10158c9ca79392f27218fc42c9c763c8e8801b64e31c9c3a3f8705d0d64e17c9c263c04b270787d0e076143bc04730020173406de80d91092c250424467480cd906902031c4082480c392856a06a94774a806786ece201994772a8063865c6212824a0e8361c928322135c402b08054900a12013a4023e39079008e20116402248043913c12556c426b88056100a12433a4026c804b1031220120cc904819f46d3a0d77240cda315911f2ea0659cc6b0349490327a064bcb484818fd1d9d8e21f40c3a33c732d0b23b134761e84a0f324120481422fb965d108b8a116dcd6c880167252c637524009e8012f29212001dcc03994859035a201a64033c95e3901c520082400f8801d06b3920064ceaa0801271e202001c4002c8004900c1e63824a0fb9edd101b8a016dce0c880d87252c63c521aaa08012f36212001dc78398f0590009a1282448e88919100ac2265240274818cd0097a011c40224805cd01b7a11584488488ce9019b20d2040638810490187201831bb0481df501bca0175ca0e680da71d33a0165cb2b081d4d03a5e564a4ba87958e9009be7b364026a804c720982012d40252804746e0e2011bc6e328045f1d0aa010bc7414819ed03358c462446b68196103292064240c6c8908d098fa061c40c2c9420c6d416667c408f2861d50c38e7a70430db959b20934c1265cd6b98dd471ba08c3384006f8f0d9001aa0031c6e60800b50014e52204003b8dc710005e370aca408819fd013da38774a0e6809bd01b5a4664194c480d6101212023a4246c950a10c1223820404389185901092020e40cb39e561032ba065340c9e8192f2d212063f40676818df261b2063540c62310a12812a232140c3a338732d0b203134061e81a09013e22b6449ec0811450224e5d404086c810a102122041c4082c8104901ace7958470ae9414d0127a034bce284808fd021be78364086a810c73794204254083b974732e8b20413424b39316102aba11534229e8452f36a125c3f4aa76810df3c1b204354086396ca10212a04214083b9c8732d8b204131b0b235d631dabe7653cee9f9992f3b23e514319274358dc6a9b63735c6e638dcb71b948bd20c6e3a350731b8de37171861d8dc2c668509a0440d04819d103322065840c9a96cf5031b206334b44690c7d030e20682406e88f581172e2045840884810e90219a041c408248060c69412597d402eb8e9d11738e7470432db905b101b4a0165c6eb08014d0025e374a400878dceb3a9b6732b4005280074688e2001bc6e328005d0005e370a40d04819d067392066c40cb0819490325206274023e8196103252063640c6080964672c2055749ea69593d2c25e6d4249e7e808ed021be5d364086a810c73514204254084281077390e63b164081e8060c67c12587d408f2805d71d3666b64406c280577302c20053c6e94335231ba12003b4006f8f0db1b98668284004a800871b86a3982472e8329c91cb22395844c848047d1c8e23916472b0899091c9b23928472388e459232c8ca58484ae9094d2b27a514b4848e9190d159be71364566a8acc51596a2b294564a8ac87349022b1dcda388ac6d158ba2b134561f9b4391585e6d0a456128ac172e0222b01190008a8d91e9022a1c4541c8a829150222b584569432121159d22b3641a408ac35158522b044030632e090c3ea0379402ea80da500b2e6b584aea79ad2864a4257434ae779ace92b9be70364ae5a95ca52b92a5721cce4095c2f3585257094ae0b94c112b808c700188e4819ad2b2da065840ca48191503212551f40c388185903052500740cb0819150321206364903e81871030b2060a4a80e95164622c205574a2a69453f37272514b8248f0490d289fa0c3bcda74810df379b2043540862810b50214a0425c7646810872d902041dc76388102f1d8520405cb608810046100206584a49c944e9029b2052040a3e3047902852050440c6c874290e80206581825c8142902802068240ed8861706124204414086c810c102102041f1803c81035020520404 15 5 8 9 2 5) (i - 192) t
    else
      if Nat.blt i 384 then
        if Nat.blt i 288 then
          (dagLookupFast 0xb594b0d3ab95a616a24fa0489d8b9b8899889788929490888ec78a9188498648815480057d4b7bc67b427948758f724d6e8f66a0634d60ca595e53974cdb4a0b429e3f8c389c350e31cd2a1f270c22d11bdc19891845148f0ed70c0b045f0011 0x138ace925840aae9c14d3827a704b4168e8a50f481f20437d1a6c810d50218a042d40853a349d020ee911c408368105d14ace8f588189f0312d05a3a29434487e8a4ef4697e8d274083ba3871020de8c1a4082e8104d0207a0401d16004996492ac6034fc60978851f10a1e103fd14764889c8f0fe011d248398046f008be0113c021e47434900591f0ac021380414fdac9e9583ce9e7892cea239d04333c7e65cecde139df1d3b8386d46cd70b99513316226203cd5059a20a2f21257814940091c004495a806988b52201994772a84a09123e22464426b880525009ce3a384023880449008722782452d884d911bae2013640250804911b9066482226f8819b485b223e5d22092464e5030e90d1c476268ec3d0941e6482cb2f8845c508b6e37494003b98071094120e7c448c884d7100a6a0e494023880439123da016b422b089109061d2031c406248303900c19168240efb959ed01b4a0165ca0c79656103a9e3f524ba87958e9009b915364025b8e8ad0094e3f27402178e8290335a135b40cb0819350324a243d46e7281871034120b60448b881125020e204124081c8920c89c120779d12f08b1d71fba25d694bacb8dd05001b912364005b8dcad0014e3727400178dc2903412067440cd881991031b2011f40c38804451b86a0682404e082d8101ae204584089481109021d2018322104911f501b8e5470402da80da728b422c65c7ec98dd610025e374a400878dd0b1b9d2001dc6e388002c87852068240cf8819b10320a0139403064360907bee3a74406c280577302c63752c6e84800ef1b8fa066b4deb681925149ca061c40c149b96137052068240ee8811050213a041f4081a4283102052248321705959d12eb4a5d6540ec28b1771ba0e3727400178dc290004a000540002424008d4191882cacfa451d31d34e506522eb04454b27219083a21c4f9382c860525a824c2e68398d06ae2435b45cb098109021d22e3645c388b86917092040e45c148b80114d6a3ba5403428ee75074aa03924b5223ea4100c72268d1f11884a0914b622964426b880561009d2013640268804b1009420124402408047116072010a4bc108041c83032190440207904092d4126b6c40cc896961369d25a364b468968b1031425a1c46e1c96829170024382486d890d7121ac2433640c4890c81218e20d0a44c0199209033ea067540cda3f5b103328f56447cbb98d610329a3b3b40c6e3fcdb2d1a2063140c5a3c4b1031487f284764a8ec87220e2370f40c163b8292d04904074860a40c0d0080a1283cc904845f508bca1175458da8b9a73a3421965c82c9a21610029a0037cc06d948d10018a002dc6e58800a71b946011c400163b42900c1e6382452fa80de500baa2c6d45cd3a19a10cb2e8364d10b08014d0025e3c4a400878f109001be3c36c7868800c50016e3c2c400538f0a3210e2000bc781481a09033a2066c40cb0818d90313a061c40c32818552d08a430d403063fe0907bea0175458da8b9a73a3421965c82c880d8500aee6058400a68012f1ba520043c6e84800ef1e1b20021c32388003f3406a000b1d814800271b83a0005c6e06800050339a6c5b40cb081935031b2063440c58818a1030e2060a4d60e90c0d14c18fd82448eb049c60936a2469458ca8b98742302195dc82b98dd271e1b20031c6e56800771b8e2001bca4348005d0009e37124001f8dc390005e010a400023ac0131412617341cc68f581132fa2e584d484810e9171b22e1c45c2481039170522d004c504819ed2d37a066b41ab890d6d2d2c269424b46c968812d0e25a0a418088ba0c7dc122e75c6ee68b9b516b4e746745ccb8dd8d172ea03591f4b081d4d01a5e87494048e80d0d019de8539ce86c8b8c51714a2e21d0841a1871170ba2e0f45c179d0291702e430044d04899b113322265844c6c898d103162262844c3889829218425a0744d048b971332da0d5841a84834e9069b20d2041a3e83471068d2041241a1c83429068220d0341a008060c7c412247d402ea80dc500b6a2c65c82b08654d0ca5a1943c8284864ef209d6833643262864a50c8ee411ccce348645d0c89e37124321f9043b0785219011ee0081961031b2063440c58818a1030e2060a4520e90c0d032c2051c40a348142902802068247ac089171021ca0436408408107c7a0f2041c408348104902072040a408088100d14c18f582448eb049c60936a2c65448c3a09810caee415cc786c800c5000ee371cca4348005d0009e37124001f8dc3b0085200011e60081a09033a2066440cb081929031b25a234023e81871328aa060a403063c609323ea017545ce39d1c100b6e3a6c406d280595162ee3758400a68012f1ba520043400778dceb1e1b2003140053a04a10010a001dc6e388003d0005e370a4000ba000f0080206b445d248663906c525e8640104801b100322005c400b0800d9001a2002c400508009100102001c 16 6 8 9 2 6) (i - 240) t
        else
          if Nat.blt i 336 then
            (dagLookupFast 0xcca598072c16484c7877a56f20dd83b9877302e40dc41b7855e46b03511499a32d1a5224611890d0f0e1c0c3028486fb39ee23dc07b80f509e80bac97406d451a8034826414b8411f4a1c83aa46150a281248153e231c2488012 0x89164a8ac2074b5008ea010d059fa243b2a04e5007f458e204174081e4b83b4d86a040b29e148102502029332628a804c850a23114d382624c53030a1ad1301e2961481a090bb82076c294c85097102248c24840883a6901021ca04364086081081020f92f1e40838810390206a040a4080e81010a2191432a290389fc412e91251184fc2051430a205143624a2908a608a3b5a0768482c651925149b2242b4484083c70a10d25d1244823a644102072070840e0e89001032c23f3e40a6c814a10293a051c40d049f5c1063620b68452c89f181022c2044e4089a5013102252044640884811049ea02043640868810c102162042840d04815e1123a20760448b881125021b204334085e810ac971520427408388106902092040e40800819611fa32053640a248144502802065840a4e8147d028520682448e0831b105b422964408a2811049ea02043640868810c102162042840824810449e082040040ca29ece5031b2063440c328182902b92225a4f45c4ccc89c1c13132260544dc71028c206584f4ac95139029b2052c40a568147d028e2051a40a32304610288a050740a0081961028ca050d40a144cc7899061310a40cb04c10902978c12e40a4e8147102852050740a00819610293a050a452b24e9609ca79364b4488e8310d121fa293b26a5e810749a0e2041b25e348105d0209a040f408124b81d0200e98002583882c41032c2733e40a6c814ad02902051c40a34814210283a050040d044adb122302045c408924a921021ca04364085681081020e2041a4082a810210203a04004530657609023ca24752b6e2561b5123495568458cb835910630e3d60452ba50570aba493f394006f810d9001aa00314005a550b0a91594e2a40053804a10012a002127c404ec7c968f2001d2ac388006ca48d20017c022c8004f1b892000f2521c9d1453ca6a78414ee6c8a49d3a11a771c4e81c819dd1239a146f428d68399d14b1a14494e2829dce4939c229364524e89081080e217124281c83021120269249d2483a5ce5031be963640c6a818c50316a0629d1e4e818951490a061dc88388186d030ba14134e41e838251482a2959d2cb08513d0a25a0b4745286890ff4697e8d274083ba2c71020da041740826810274582206584ec9c9d4f9029b2053040a4e81455028221459d24b08155d0ba9a174fd2a9c85d2d0ba3e944642e8682cfe1b1da0437d1a6c810d50218e93304085a810a50212a0421d1a3e81074908e204134081fa4c3502059230a4081281015032c2744e4e67c814d90293a052040a0881a090a382146c42ec08517102249214840882810d9021a204304084e81081020ca04154081081011082ce445840a9e83d2d05a3a0f434287e9c8ef4893a041dd16388106d020be8e15408268103d0204a0405 15 6 8 9 2 6) (i - 288) t
          else
            (dagLookupFast 0xcd83980f127e087b339409a762ce039b052d2652249c29189143e260c44283170211ec63d417a80f111e00bb827700ed05d80ba437480e805c43335555469651261a20b43048114ec595df22a4363c56589850b200f1c0a50005 0x298145fce0bf0614b0a30105049cd22384126f824bf099720924c3c368244707082090e17d0a838088300ca5002065840ca481915031b28a1f40c38818293d2c97b5840aae9cd4d39a7e9d4e4e696a251d44a1a733f41876810df4f1b20435408638ecc10216a04294084b8ec8d0210a041dc76388102f1d852040540803a6800c2c198182408f3049d60938e9c70824db959b20934c12652f8c904985162ee6b5cc6e9230d231ba097a404006f9b0d9001aa0031c6e60800b50014a0025c6e468008729102001dc6e388002f1b8520005ca4099780d0000949002e0eca219943a216b0a40a0c81440b5052050640a7081430b7d02249041d185e16942a21771e2d2145d81906012866e40cbc9246103082062240c208198924ad206262c414819ccba2da065840c9a81914b6a22064240c6c818d103199731f40c3881828b903a37032d0145c0e0b38541d8283ae9075b20eb396f5883a7509c720e8cc1d118001458c010324a863940c388182942ac96d585088ea110d419fa0c3bc764e8102f1d85204094080380c00b43b167a02c5185ad68b50f166402cac45a0e0b31c165582c8b459d61200f1628240cb0814bd028e2051a40a1481400b4c1a06822c6e082d80b0ae20449408721a8e1021b2042b408408107cb00f2041c408348106502072040d40814810110201975832e304811e6093ac12712dce1049b60934a2c65824c395981162ee3f5cc6e92800df361b2003540062800b71b95a00294004b8dc8cb61120021c6e40800771b8e2001bca435978650005e010a4000257c010339a06634f6b68196103272064d2a2988192903212064127480818d9031a2063040c58818a11488a370d41c0e8a40d3d242221e40e2081291114e217904091881620ae4227a48500544e47a000a4131027080534c8a44615a5a26e8052cc896132179028f08a01109b1c14a2a2563c56471020c20c144182081031034127a784a8e085da1063220b6028cb8811610229204464088a5411102212043a408724d4e1021b2042c40857a68a9021420424408408107c950f2041c4083481064610c204164082481a0907b820c6c416d083d910220a043640868810cca79920430408508109c9a13204114081a8101d0201a248240ed685d9d0231a075c448b6891610ba0a0c3d40e7485c9d3e8fa241c4481a83c2903412077440ed881105021ca04274083e81055020692e0c40814819610297a051c40a3481401034120768418c882d81122e2044940872810d902102041f2a63c81071020d2041640824810390324a064150472818d903142062740c388196139a72814640a6c814c102902051f40a388143502852065840a4e81471028b20515 15 6 8 9 2 6) (i - 336) t
      else
        if Nat.blt i 432 then
          (dagLookupFast 0x9c1e97d195c88e5e84e682c87ed07e817c0a77927588720e6d536911668a62905a6156115504520c50474ec649d441233ec93a523848345032092e4f2ace288921db21031dcd19d016cc12d00bdc0b420a8307cb068505c30503009200410001 0x150c19b482434ebab9d12238a446d434d3aada10cb2e4164434c28b1771ba49b248d5a6dab0cf1b91a00214003b8dc710009a000f400166bc290004e37074000b8dc0d0000e010040ce66b1c94eada065840cac819490326a064240c66818bd4591a9b1f40c3881869030b28b0751606819610326a064240c66a747d030e2061a51406a2d64d62c2055751aa6a353f552728d4b51a8e8310d469fea93e51676810df379b2043540862810b71d95a04294084a810871d902041bc76328105d02059210a40813aa0210202a8b8335b04811e546baa8d71d4ce0a35b7533628d69458caa35874e3028b5dd4cb98dd24d5a420037cd86c800d71b9a20031c6e60800b71b95a00294004a800871b902001bc6e328005f1b8aa000b24014800271b8420005c6e089bd452426a9e4153a6ca18cd3791a771c4de10819dd0839a106f41cd6a2d9d4db1a9d3935270a70d90819a10204203883c49060728b085160881871502c2925553a84a74f4d39e29f3649258818914f0b29d1234c72818df539b2063531a66818c50316a062940c4aa7085030ee441c40c368185d0809a370f53612a6c1503412107441ec0810bd0213a041c40824810214e2cea7584209e8312d45a3a9b434207e81077458e2041b4082e8104f4c0920409350b2695631da7ea34bd468f8fd0f531fea53b3483a68c731b8d98c19c6e2f8dc4f1b879560b23e158dc271b82a298251ad6891910731a0b6041cbea3525241ca29364485689081080e244124081c89029120422407490b0a69454726a483644856a388d240e2990e4fa14a381d14c12247351ade819ad062e2375b51a92920e4d01c22936448568407146872240a4480e8301112419a18240ee281db72b35a4469d38ce911971bb1a245933eb081d3d03a5a444748887a7105121dea13acae73a709d120eea41c436368685d0389e56114481ea342f5185412098240a89004aa8020e734f6b6839610726a0e453388889909071b2393440c58838a1070e2981246e1a838294c042290740c92a18e5030e2060a448b26716147a3a8f4340e7f8ec9d0205e3b0a40812810150200e030041cb082d15059b20b2b4163882c3905852975852c5ea58714b0d2960a52c0083a0903b420c67448b89056d0624a0c3933470830d90615a0d204183e66479060e22b1a4082483039060520c04418068a60ccec122479448eb049c60936a2469d42d195d9f1fa4a2c37d446c8b0d51618a2c2dc7e568b0a51612e3f23336448b087209022c1dc7e388b06f358d22c17458278dc491607e3f0e458178342916009980040cd69bd6d0324a293940c5e8189d148fa061c40c148920ccb4165674cacd8975a52eb2a0761458bb8dd071b93e3715c6e1a8002f1b85200094000a80004aa00287515289a89115431b2872350c38a1c394a8522473522dea45ad1233a0e6352292a18e4ca1c22936448408407147892910e448148902106022925850c84a18f5491b2942c50c40a08714a0d2061231e92648e74b1b206314524281874c68e2061b40c2ea444d4807a060b2a2148a4251b82a2959d2cb0a453d48a5a244741887a2cbd020ee8b1c408368105d0205e8b0ad30108196103292063640c56a287d030e2061950c1a8182948ac98f5851ea6a3d3f4ea728f4b51e8fa811947a1c123f41877a2cd90218e3b3040852810771d8e20413c76228103d0205e3b0a408138ec1d0202a04012a000a48e5031b2061c420b26356107a5a0f4741886a44fd481de8b1c4081e8102ca785204094080a64d64c8ac6564bd3e8fa7d0f2b1fe3f3b31c4e640731b8be370b318158dc271b829520129c00819cd3dada065840c9a818d9031a2062c40c50818710305229074860681a091eb02245c40892810e4749c204364085681081020f9531e408388106902092040e408148a60cc54122475824e3049b51234a2c65448c3959810caee415cc6e939b0d90018e372b4003b8dc71000de521a4002e8004f1b892000fc6e1c8002f00852000131200a39d9470f43d624a2908143146d02249c301288e6312a3927a6a30eb481c89468f4121030c0c8197946222483887c5481841033543e5a40c5c951c903312062640ce6311c9033597b6a308b68196103292064540c84818d91211a8b1f40c3881859030a9831140c146081e1e8314d0a 16 6 8 9 2 6) (i - 384) t
        else
          if Nat.blt i 480 then
            (dagLookupFast 0xbf90ba55b611b28ead55abc6a55aa3c6a1899bd792668e118b0c85d57d2379cd76cc76036e5f6b8b690a67c55fe05b52545c514c50054ad5431f40c939dc380736472f1d26a22584234922051e8e1d84195114d2114e0f09089a05cb04460011 0x33ca8ec53940c6fa9cd9031aa063140c5aa2c954d90a061dd2c388186f4b0d27b1346e1e9ec2514ace96588749f0e92d1223a29434487e830ef4c17ec4274083ba6071020da041740827a60490207a040b2a6148100745806c3593bcb1b053f60a5ea447d4487a90fce317e6c1d346399b06f360be6c13c08164902b36049dd08492b0a314946289d75051c8aab8e9249b2942b5184692470b80aa8c1155c1c9e42945c128d7c3b2f4a35d10d399d67251ace8198d46ae28b5b51a9271521379c9db385166ca44ad458e16f1551a22a34390a05206584de72818d90315a061c40c1495164ecac2054f4a2969110d289fa0c3b4086f8ecd9021aa04314084a81085020ee6f1c408368105d0209e3b114081e8102f1d85204094080a8100749802493644456a308d248e2ae0e4f214a3524e22426f393ae70ab4d91115aac1c51a1c88829112c9d65843e9e87d2d2221e9c4143e7e888ef4e139c3264443bb0871220da221743e27af0451107a8d0bd7a15048260902a2201c5200a360f534169c743b0e4911c52236e9c6cd56d6755a92230e9c5f824bb8dd6d46ac9da584889e9112d2221ec042d3882910fe091de9c273844ca3477608e2441b4882e9744f4f88c120f51a17a982a0904c12052dc0656c07108028d734deb6a2d6113252914551a74a2cd8c015a44245163ea2c71030ca0e1548824a34450a0543d084deb0a2145202728c4d56a8a9bcd94395a6f1c2fe32a2038ad05a740a51704a35cd46b828d6f51acea357145ada8d494de72748e1459b2912b41a40a2c70be8ca8d0e5161a5642d0a052040841808a360ce9c124479488eba71cd2238ec070d38de911874e2fc125dd3892a34df609b2443548862910b52214e41284ba4ba7c8e0910a8d1dd4c390484cbe08c120f51a167442a0904e37078240b8fc0cac00e2100564a2a35355922a733e4f47aa28d93d15a3d20552389e82902842b4074e600a65455726a99454fc7ca20f5379b2872b510469bc713a05288074fc0081499028a2511040cfea35ed3d3c28d7738aeca35cd443828d6f382dca35ad46b3a0e63516b0a854948a2a8d3a5166c9e8ad221228d205143e73c79458e2541948824a343937869ce0c428147342106022b3585149aabd09219d2aa3656458a2871578d20612562229e8014eac2864d560849bcf54e9b2ae2c4ee38ab8693788a880040c90abce103172542a55c3c819673cac2065740ca66cd490327a064b40c8e63d150321a063f51676818dcd61b2062d2f656818a54692a8b213963e81874df8e2061b188328185d4689a8b0f3941a8182f49051c90946e0a81a0946be27a78510e0911810228eb0504089281105021b2042b408498ec89020e204194082481029020428b59cf2b0a355f5cab28d5351a9fae13946a5a8d4741886a34fd021be6f364085ba78ad0214a0425d7e4681074df0e2041bcde328105d0209a040bd1a14810274c0428a584f4a486944e22827a454f474a28e5451b27a2b55238a34393d052ad3644456ab07146872220a4446e710d90f9aa1f3148853a709d0f92a22214443baf871220da221743e27af0451107a8d0bd7a15048260902a2201d76009e9675d2c2734f4e697a752b55a49c3484e67fa74f53d1da7a3738a6c9ccd53998a4429d384e9cc953d10a7a1dd72389106d3d0ba7313d3a229e83d4685eb60a82413048153d00e95004deb0a3915441d26f394de6ca1cad378e2880e4e814a2167552c27e4f4fc9694cff371ea543b5106e704d93f1aa7e314fc53adc9d2992a54215103bae0713f0da7e174fc27a80452a07a880bd54150a0261402a5401d28008196103292064d40c66aa87d030e26f0340cb0aa55944232053340a4681471028928b5937eb08155d46a9a8d4fd6c9ca352d46a3a0c4351a7fad4f9459da043737c6c810d50218e3b304085b8ecad0214a0425408428106f1d8ca04174081648c290204a0405398b2721631dabe9c53d389e7093b4e25e9c473808da710f4e1fe3f3b38e6e718db1b9ae3731364618dcb71b94e372531c478dc871b8e9ab1cc6e265e8471b87e370b37a158dc246183e37052ae02488010324aa63955038a9c28dbbd2066b4deb681905149c9bb3840c5e818710305206494de7296cbd030e2060ac7682a8cdcdc9b2442d4885286c950590eb41540a17acc290284a050540a0387401032c26f3940c388182951ac9b75854aafac9590da9a44474888686cfd061da0437c766c8102f1d85204094080a8100749802a38337505ac5d0dc3924469488ca86d85162e9b650c6e838dc7f560aa000bc6e14800250002a0001c0200819ccd9b926f5b40cb0819550322a5b3d40c6c81871030ca06154522290c3503052065840caa819152d9ea063640c38818652186a060a542b26cd610d29eae524889e9112d0d23eab4641a86868fd061deb036d5e678ec8d0210a041dc76388104d0207a040b36214810271d83a040540803a4c01032c222525447c814d90299a052b40a408147d028e2050a40a10819612f9f2053640a5681471028520682444e88f581122e2044936290810e4d81c2043640866810ad02102041f4083881029020420404 16 6 8 9 2 6) (i - 432) t
          else
            (dagLookupFast 0x9f819f809f419f019e049a109a00998296cb8e2384a6820a7d147a4b72de71076bd56a4665d25c27598a570a4f204e044bc94989460e444740503e4839543709354730932f842dc729d0249522c71ed01bcc180f168612510ade084a04ce0013 0x4225a20d3820c1c4065846e194050d4050a4295920f5820e4f20b4b40c434243f4293b4041d20a1c0c01a40417404134040f10a0740401cc9002081c40b10406822076c402604045c40436404204041c4041a4041540407404004298321d82404794247521b712186d2156842c65c0d6440c61c3d604295d2125c2174940037c423640035400311092c40029c01284002540021211202101f2091e4001d2161c0bf1a40017c011640013c37124000f2060e2518324582c3779c7e7523f7123b6d23468c4f6523164c7e6122e60c4f5d22a5c238492433724136c4e35c4e311082cc4e290fc28c4e252282322322c4e210f220c4e1d2361c0be1ac4e1709b16c4e1322112c4e0f0800e03c0a21e01205004884d4884948e454294146f1c47e124880e4740a4240848e0446f7f46f7b46f7746f734486f47b6b49d584864d4884646f4246f3d2033c49d364882c46f2846f204771c4291a44816429124885148c4d48e4546f364872b46f1c405124880e4740a4050848e0448857488531e6514884f1db4d4884b48e471a0454294346f37cc83648835488314882d1942b42929488252012346f2146f1d1a91c1871b178174881346f0f1ce0e4290b1270a429094480544442405274051f4051c4050a405034050048d7348d6f48d6c48d674446048d5f48d491cf4846f391ce3848b364912b40d2048b1c177154140a4040848d071ff0640c04444004051f4051c405194050a405074050083d6b40c6449863407604985b1cd494294142936424284242340f1c4071a404164c6151fd14186124240a42400424791e877424751e57348d711da6f48d6d1d36b4246919f674296519d631cc49202392003842937cc3364a3354a1314242d1932b429294242542921c7e2048b1d1a81c1851b1751748d13c9c1248b0f1fe0e4290b1260a429091fc0842905c3f0449d584864d49d3648c2c4062446f204771c48c1a406124480e4061d1a71c4061b406174881346f0f4060bc920a429094480549d59cc55846f5746f5346f4f1924d47b4b46f4749d431f54246f3f1fa3d1f93c49d3b49d371a636184351743146f2dcc72c49d2946f2549d211ca2047b1dc971c47b1bcc71a4bb1747b131ef124bb0f406364062f4061c4060a1f77a4066b46f5b406494064145b2f4c31f4061c4060a49d584864d4c54549d364b02848c244771c4c4124880048b7349d631f56247b584294d4c34549c3648b2848d24443204291c429124430e424004065840645406364062b4c21f4061c4060a48d731f37248d6b46f5bcc75a48b58429524914548b364242b4062748b1c183194bf0e4be0d4140a40649406414c139406364061c406154c0114060a48b731cb7249d6349d5b1ca5a49b584904d48b424433a49b361732f4bf2c4be2b4721c84a1a4061248b111f1104370e48d00406584064d4064540636406304062c4061c4060a4bd03406414243940636406334061c406194060a1c97347b6b1ef6a47b5bcc75a47b584294a429454103642434406304072f1ee2e1822c84a204291c4290a498044ba034064946f394061c4060a4064944839406364062b4061c4060a4bc07437734bb63437584374d4373d1ec3c4433a4373640624437231eb22437204371c4981a4ba1940e001c8491f8391e1371de361ba351b4311962d1912b18a291f6251f4211ad1d1a51c1811b171171f2131f00f15d0b1250a1ed091ea054066b406634295b4064946f394061c4060ac3763c375b424591e858cc64a44447444434073f4243bc3b274040bc3b0a404094040540401c030046f58488494b9454883d46f3648c334242b4b8244b72346f1c4990e4740a48d6b46f5b1e65a429584ad4942445429394293648d334262f4242b426274101c48d0e4240a4265843d364b62b43d1c43d0e43d0a429824247848d6b48d4946f391e438429364ad2f4242b424204291f4101c4071240d0e4240a4240840d04424831e582cc6784446944465c9c63407614245dc9c41ca43641a29cae27c5623424214241d1e31c4441bc9c1942417c411540713c56114240fc410d48d0bca30a812098120542401c30004067349d5b406514064947b39406364062c4061c4061a4290740682424744076842464404494042f404274041f4041c4041a40416404124040a40400429831e182ca47448d7148d6d4246942c65c56601c749cad2fc6c274001d1a41c4001b40017c37124000bc010a1e008 16 6 8 10 2 6) (i - 480) t
  else
    if Nat.blt i 768 then
      if Nat.blt i 624 then
        if Nat.blt i 576 then
          (dagLookupFast 0xac06abc1a9c8a0669e8799948db0895180a37e0a781874cd70d068a1654d624c5b5c580d56c552d04c1b488e41db3fc83e073dc13c0739c9364e2e602a8f270e20d91c911c0219c91981188416c712130e4f0c090c000b82080e044f010d0004 0x4cb664ca4440e2e4062a40e268250621a0a4349023d5a4304442f2a40c0c2190a4040640c0223eb4812a581da2812a1444928128e4348a81289cd2888128681273814584194a45d46812428123dccd3c8123a812368122c812284ca2481223ccc228122023c1c8121a8121642c15c3f144c81240011c37108120e42c0dc3f0c0430a218004d1a8435a04699840e944d1384351e40c0c406824067c406704066c40667406584064e4064a40646406454d0394063640634406304062c44f1f4061c46b114370d4060a23a8323982404818127d81279cd7788127581271cd6708126dc846842c65c3f648126142c5d40059c3c584005740053c37524004f4004bc374640043c37424003fc373d4003b40037c3736c372c40029c372840025ccb24c3723400214001dc371cc371a40017c371640013c37124000f0420a40001217004385b4065840656406524064d2254c4064a406364062b4062746b234371f4061c4061940615410114370d41083237824047940f75c847042c6dc3f6c40f69c896842c65c3f64812618125d40037c3c36c373440031c37304002dc372b2242a40029c372840025400210411cc37114000fc370d4000b2160a40009c370740005c3703469734066b4375b4694944839469364692b4691c4690a42407cd56bc376342459235584674f4074b44447444434243bcd03ac842746a1dcd41c46a1b46a1746a13c841146a0f46a0bc840a46a0946a0546a012150040e734425b40e584264a40e4540e364063440e304392c40e1c40e0a437084370340e824cd6840c6740c4940c3919a3840c3640c2b40d2040c1c42b1a4041240c0e40c0a40c0440c0342983233824247942475812718126d42461cd160c575fc3f4942c37ca23642c3542c3142c2d42c29c412842c25c3f2342c2142c1dc3f1c42c1bc371a42c17c3f1642c13c6b1242c0f42c0b2320a42c01c0d004c8824c86b4ce6440e6340b6040e5f4343642f204341c42f124040e4340a4ce074c8824ca7342f6f4066b40c5c4375b434364341c4340e4340a4ce0740c044348323082433714346dccc6b43369c826743465c37634345922f584334f4344b4334743443cd2414343bcd13ac57394341dcd31c4341b434174340f4340bc890a43405040004565b40e5840e454264240e36439344062c40e2840e1c4370d40e0a4370842907497584961c4961a4960a4960040e824cc684245c4415b40c3940c3640d2040c1f22c1e40c1c42b1a4041240c0e40c0a40c0440c034298322d824247942475812718126dcd06842c37c553642c3542c3142c2942c25c3f2342c21c412042c1dc3f1cc6b1a42c1742c13c371242c0fc3f0ec0d0a42c0122b004067347b5b406584063640634406304062c406284061c46b114370d4060a4290743703429832298242475812718126dc846842c65c3f6442461ccf6042c5dc3f5cc3749c4236400314001dc371cc371a40017c371640013c37124000fc370e03f0a40001220004306f4cb6b40e634301c430124300e4300a40c044061d2251c406174cb134cb0fc460a437054061c430592255840c434313f4303bc450a404052275922658cce47ccd43c3f3bc370b2240ac370503e00406734066b40658406524064240636401234ca1f4061c40616406154ca114060a46b074ca8322282404794ca7542f71c82704ca6dc3a6c42f694ca65ccc6442c5dc6b5cc3749ccb4140037c3c364003540031c37304002d4002940021c52204001dc371c4000bc370a40005c5204c5e0303d00406824676840c6440b604245c4044940436404204041f0f41e4041c4041a40416404124040e406824677040c6c4246840c64404514043640434404304042c40428404114040740400406b446a9a42c964249242c8e40c8a4298640073400584004e4004a400464004522044400424003a4003921f384003640034400304002c400284002440020406734c95b406584064e4064a406424064120f404063640634406304062c4062846b114370d40e074c8034221e4c710404a44229c4048c4058821c844364820e1e800144161020d402148c21a5a20c40208262138420b382071e2191c40c1440c104040c4068243678411704676840c644045840452404464044240439404364042c40428404244041f4041c4041a4041640412406824677040c6c40b6840f64404364043440430404284042720a26404114040d404074040346a6b4046346a5b469584073a467274671c4670d4670a2141c47f10429822136b4076844163429364242040f1c4181a4031242411cca104040e4070742400406824057842474415604245c40436404334042f10a2a404274041c4041a404124040e40400406824677040c6c40b6842964404514043640434404304042c404284041140400406364063446e194060a 16 6 8 10 2 6) (i - 528) t
        else
          (dagLookupFast 0xd095ca59c809bfa2b91ab5cdb095a9dba70b9ee19d46971993cd8aa5859482cb7f8d7e847cc7794e75ce71d06f8966655de258d456895584519046ac44c73f953dc73b8939c736cc33cc32c42f0f2e042b4b22251ecd191714d10d1f0a8a002a 0x27a732766b2716327f5927d58c5653c744fc3a4bc5147c3a432633a27936c7d31c7d29234202751d2741cc7d1bc7d17c7d0b26f0a429ad401a943ba5401a143b9d4039a26498412824296c429644135c40158401424013a40136401344012c4012840124401204011c42c0e4010dc3f0c4010a437824376c4375c4375843736439244371c40c0a40e00ce08240e7d40e7540e6d2336c40e6522d6443e5d40e59cdf5840e5740e5340e4b40e4740e430f84243b3f43b3b40e37266360cb3440e3140e2d2622c40e290952843b2543b210471c4370f26c0d40e0b0620a4010141283ce082411814117d4117941175cd07042c59cde5842c5742c5342c4b42c4742c43c414242c37cdd36c6b3442c3142c2dc372c42c29c3f28c0d1c42c0b25f0a426824037440d5840d4240d3a40d2740d1f40d1c4041a40d1640d1240d0a40d0040eb4401a64db9a4038a42c8242c7c42c6c42c6442c5142c4942c41c834042c36457344002c42c2842c2442c1c42c0a42c082690640183cdf824297d4037940175cdb7040361cde5842c5342c4bca24a42c43c554242c37c5536c703442c3142c2dc3c2c42c29c552842c25c481c42c0bcd90a42c09c830740e8240e7440e6c40e584264a40e36439274371f40e1c40e1940615401832668240f7d4037940175cda70403614015dcdd5842c5342c4bc3f4a42c43c3f4242c3b42c37c553642c3142c2d42c29c412842c2542c21c471c42c0fc6b0d42c0b25e0a42c09c3f0742c05c370342c014397b4375b4df584df424df364df1ccdc734035926458407534024f4034b402474de43cd0364db314db294db21cd0204db1dcdb1c4db1b4db174db134db0f4db0bcda0a4db094db054db0125c0040682406744066c40664406584065240636406274011f4061c40615401114060a401832628245d7d404794017540371c51704016d4036940165c3a6442c5dc3758400534004bc374a40043c37424003bc373a40037c3c364003540031c37304002d40029400214001dc371c4000fc370d4000bc370a40005c5e03c010040eb44db9a42c8242c6c42c6442c5c42c5842c4642c4242c3a42c364573442c2c42c2842c2442c2042c1c42c0e42c0dc3f0c40e824cc7040c5840d4240c3642b344042c40c2840c1c40c1640c1540e824cc7040c5840c4a40c4240c3640d2840c1c40c1640c1542b0d40c07404034dd364dc204dd1c4dd0a42b734db5b25d5a4cc364cc204cc1c4cc0a40e824237c4cc6840c4119a4040c3640d2040c1c42b1a4041240c0e40c0a40c0440c03426824037440d5840d4240d3a40d3640d2740d1c40d1a4041240d0e40d0a40d0440d0040e824036c4026040c5840c4a40c4240c3a40c3640d2040c1c42b1a40c1540c0a42b0740c0440c004378240c5840c4240c3a40c3640c1c42b1240c0a40b0040183062824247d4037940175403714016d25c6842c6525f5842c5342c4b42c432324242c3b25b3a42c37cd93642c3542c3142c2942c2542c2125a2042c1d25e1c0c71a42c1742c13c371242c0f2590ec0d0a42c05c3f042580342c0126d8326b82c7e7dc3a79c5075c3a71c506d2636826a58c4f53c4f4bc4f4323142c4f3b22a3a2683726736c4f35c4f31c4f29c4f25c4f210f620c4f1d2651c0c61ac4f17c4f1326112c4f0f0930e0460a26001257004da7b4d27748e704d86c4d2674d264456584884e4d94a429454d23d456364d23444230435204561c4d8114480d4280a4d207434904d1724355a430440a32e0922640c0c4040640c024051c4050a40507405008256b4076840e6340c5c4375b42939429364242040f1c4181a403124040e4c60d2530c4240a42400406a9429a5240a123e9d4249a235984299640e9523394434924299122f904298e40e8d22d8c23a734565b2555a47b584244e4294a4294522744429424293a41036450340a1304ca2c0902881224254204291c4291142c0e4290dc3f0c4290a42908429072520642c044c803c3f024063640634406304061c46b114d70d4060a4388246f7846c7447b6f4d6644565f2505e4385845656446524d24644f3a438364422b4bb27442234bb1f4c91c4d51a4d41945611406a44d2844cb664064840144406404ca2a4d0a444f844cb6e0a05008f484371e84d18406104370c406414463940636406334061c406194060a46b731ef6a4425b46b5846b4a46b4546b364063024c2e46b2c46b0a4d303437734bb63437584374d4433a4373640624437204371c4981a4ba1940e00406364061c406194060a47b634d45b47b584294241036450344012c40628407272492684d204291c4370e4ba0d4290a406364061c4060a46b07437584373d4433a43736406244372324722437204371c4d31940e002397324f5b40659c6358406574065310b4e4064b0fd4a406472294522644406430f5424063f47b3b40637237360c5344063109e304062d2222c4062908d2824e2524d210451c24b114370f24a0d4060b21d0a47b09248074370524603406824247441568424644042f404274041f4041c4041a40416404124040a40400406b4429a646a9a42c964349242c8e4248a400734005140049c3c4840041c3c404003640034400304002c40028400244001c4000a400082440642959c635884b4f84b4b424474294340c3bcc4274041dcc91c4041b40417c98124040f4040b0f40ac8b0047b83c63828147981475cd47042c6dca26c42969cd36842c65c556442961c3c5140037c3c36c6c3440031c3c304002dc3c2c40029c3c2840025c041cc6c114000bc420a40009cd808c3c0724206406ac4ada44069442f904068c4d1724d25a4304409d2e08c26812b4812a6c37a48129e41a9dcae9c444928128e4008dc378c4158a81289c82888128640085c37842408281d6c8126b4446881264433608125c81249cd7488143645d2c8122881223cce22812208121c8121a8121681d1509c1442f128120e81d0d08b0c0440a21b00 16 6 8 10 2 6) (i - 576) t
      else
        if Nat.blt i 672 then
          (dagLookupFast 0xc987c2dbc089bd8cb855b3d2b08dabd3a6d4a252a1059f86991a8eaa8b0e81a67f88781e76087543718f6c55694c60e25f075a5356ce4de44b4a45973f593a543848339331492f092957258f22cb204a199b164d128f100a0dc9069d04c70013 0x4068243d604105c4041c4040e40408404044108329f8240f7540f71c82704196dc416c42e6942c6548d6148b5dc3c3640029400214001d29e1c4001b40017c371540013c37114000fc370d4000bc060a4000940005406824067c40674406514064940139406364061a40107406824037443d6840364404584044a404424043a404274041f4041c404164018329c824107dc7b7442e7142c6d4036940165c5160cf358c3c524004b1a44a40043c3c2fc3c274001dc061c4001b4001729b08cf25840653ca7524064b4133b40637c173640635406314062d45a25437214061d4061b401134010f401094030141259cf25842d5740c534114f4114b4114740437c163640435404314042d4041bcf15929958cf053c864fc554bc5847c7b43c583f29836c3c311a330c3c29c421d0101cc3c1bc3c17c3c13c3c0bc3c0940182401734e9644e863402604035f4125848b4a4e6424033a4033640d204031c403164031140c0e4030a403084030740200401824e77b426734036c40e6b2946a4035c4015b4125848b4a4e64240336403204031c403164030a4030740304439584394a439364391c4390a4395842a3642a2842a1c42a0a42a0040359294584e5534024f4034b4024742b434023f4033bcef3642b3142b29c6d2842b2142b1dc711c42b1b42b1742b1342b0f42b0b2930a42b0942b0542b01c6d00403832968248d75cee73402714036dc416b4026940365ced64c3f6329262403592955848d534024f4034bc3a4940247403434033bceb3acea39cec3648d3181229ca62842f21ce9204031dc581c4031b40317403134030f4030bc130a4030940305ce70440301c51004128249b74406644135c401584014240136406284011c401124010d4010a4010840107401832908248b7dca57b4037940175403714016d40369ceb68cea67cec5848b538124bca54a4ca434013bc373a40137c7b3640135401314012d401294012540121c3a204011dc121c4011b40117401134010fc370e4010bc3a0a40101c3a00406584064a4064240636406284e30d401074e0034ca8328e82404794ca7542e7142c6d42f69ce9684ca6542f61c82604005dc375c40037c3c3640035400314002d40029c37284002540021c37204001dc061c4001b40017400134000fc370e406824067c4066c4064928b4840139406274061c406584064a4061c4035928b584e25342d4740d434023f4033bce83640429c6a28404214040bc140a40409404054018328c824e27dc3a74c3a6c42e6942c65403614015dc6058c375240043c37424003bc372728a26c370d4000bc060a400094000540682406744066c40664406584064d40636406284061c4060a401074010340183288824e17d4017542e7142c6d403694016540361c51604015dc3a5cc6058400534004bc374a40043c37424003bc373ac3c3640031c372b4001dc061c4001b40017400134000fc370e4000bc370a40001c370040682406744066c40658406524011f4061540183286824587d4047940175c3a6c403614015dc605840053c374ac37424003b40037c3c36c37304002540021c3703406824067440664406584065240642406364063345a234061c4010d4060a401074e00340183284828127d404794017542c6dc6b6c40369ce7684016540361c51604005dc375cc6058400534004bc374a400434003bc373a40037c3c3640031c68304002d400294002540021c372004a1cc37194000bc370a40001c37004065840652406424062f401234011f4061c40616401074010340183282824017540371c51704016dc3a6c42c6540361c51604015dc3a5cc3c3640031c37304002940021c372040017c371500f0a40005c37042b7592aa582a7532a34f2a04b26f47265432913f28f3b2a53629d31236291a22828d2129a1d2971c10c1b0fe17289132870f0480b00e0a285092830528101424a54019d4019540185c3f844247b45a77401734036f4016b403642646241258424424233a40336403204031c403124030e437824376c4375c437584433a43736406244372027c7b278732736b27e5bce65845a5345a4b235424133b45a37ce33645a3545a3145a254012145a1d2701c401134010f4066b4135b40658406514064d4064943739406364061c4068242b6440b604044940436404204041c404124040e4248327c82404714076d4446944465cdc5cc37414003727b364003540031c372f4002dc372b40029c37274001dc3c1c4001b400174000bc370ac7d73c376b41259ce65842d57411534114f4114bcd04242e37ce23642e3542e3142e1dce11c45a82406744696445a5845a494013945a3645a334062f4431f45a1c45a8242d7843d6042e5846a424043a42e2f42e1c42e124040e40183278824077dce5784017542e71c74704016d4036940165c7d5845e5345e4bc374a45e43cd53ace43645e29c7d2745e1d2771c45e1bc7d1945e17c371545e0bc7d0a400a5ce49c4009545a82403744db644026042e5842e5246a4242e2f42e1c42e12c3c73c3c6b40359ce358424534024f4034bcdb424023fce23642e31cd42842e1dc861c42e13406824066c40664406584064a406364011f4061c401114370d406824027040b604035c40458404424043a404364042040183273824447d404794017540371c54704016d40369c516840165c3a64c3758400534004b40043c3742c373a40037c3c3640035400314002d40029c37284001dc371c4000b2720a4067b45a7345a634375b45a584694a45a36c3773c7d6bc7d5b403592705840f5342d4f4034bcda424023f4033bce13642e31c842842e2142e1dc861c42e1342e0f 16 6 8 10 2 6) (i - 624) t
        else
          if Nat.blt i 720 then
            (dagLookupFast 0xcec8ce03ca4fc554c24cbfcab723b292ad94ac45a5da9a6e96508bea898981df7f0b76a2734d6a645fab5c8c58cf4e6a4d834a8c48c7458d4406434340ca3e0b3acd3a0335d1334a2d582b0928c920e01cd01852168711d30e8d0acf02230008 0x406824067c4066c4064940641401392cf384061c4e0584064a4061ccf5584e25340543cb3424053b401372cd364612d40b2940325401214050bc1e0a4050940505401832ce824e27dc3a742cc7242e6942c65403614015dc6058c375240043c37424003bc3727c371f4000bc060a400094000540682406744066c40664406584064145b3d406364062f401234431f4061c406824027840d7440458404524044a404424042f404244041c401832ca824ee7d40175c3a7440371c51704196dc416c42e6942c65403614015dcf358400534004bc374a40043c37424003bc373a2c9364002940021c371f4001d29b1c4001b40017c37154000bc190a40009400054000140182401734036f4036c402604035f4125848d4a48d424033a4033640d204031c403154030a4030740c0440200401824507b426734036c4016b4036440e632c5624035c4015b4125848d4a48d4240336403204031c403154ed124ec114030a4395843942439364391c4390a403592c5584eb534024f4034b40247403434023f42b3bc6d3642b3142b2942b21c6d2042b1dc711c42b1b42b1742b1342b0f42b0bc6d0a42b0942b0542b01c3500403832c78244475c6673402714036dc416b40365c5f64c3a63402614035dced5cc3f5b2c45a403592c658444534024f4034bc3a4940247c514540343c5f424023f4033bc59364443144429cf82881221c9c204031dc581c4031b40317403134030f4030bc510a4030940305c5f0340301015004128248b6c406644135c4015840142401364032c4032b4ea204be1f4011c406164010a4010840107401832c28248d7dca67b403794017540371c51704016dc506b4036940165c595848d5348d4b81243ca6424013bc373a40137c7b3640135401314012d401294012540121c3a204011dc3a1c4011b4011740313c5112c51114010bc020a4010940105c370440101c3a00406734065840652406424e31f4061c40616401074e0034ca832c082404794ca7542f71cf7704ca6d42e6942c6542f61c82604005dc375cc374940037c3c364003540031c37304002d400294002540021c37204001b400174000b0140a4000940005c370440682406744066c406644065840651406364061c406164010740103401832be8241a7d40175403714016d42e6942c6540361c51604015dc3a5cc3758400534004bc374a40043c37424003bc373ac3c3640031c372f400294001dc371c4001b400174000bc010a4000940005c370440001406824066c40664406584064a4064240636406304011f4061c45a11401074e003401832bc828127d404794017540371c39704016d42c65c6b6440361c51604005dc375cc3758400534004b40043c37424003bc373a40037c3c36400354003140029c68284002540021c37204001dc371c40017c37160040a400012e4832dd82ca67dc3779c5075c3a712d470c506d2d26cc7d69c4f65c3a612c360c505d2c15c2dc58c4e53c4e4b2d04ac4e431aa42c4e3b2bf3a2da372d836c4e352cb34c4e312c830c4e2dc4e29c4e25c4e212bd20c4e1b0cc19c4e170a41504c0b0130ac4e09c4e052bb044237c4257341363456491a948423364232340d204231c40c0e403084040440182401734036440163402604015b4115848b4a48b424033640d284031c40c164030a403004107d2a97b403792a477401752a273403712706f4016d2666b40369295674016529063cf658410534104b1a84a4ca434133b2b93a40137cf13640135401314012d401294012540121c3a204011dc121c4011b40117401134010fc3f0e4010b401092b80840105c3a04406491a7484061c438731a67241358425424133d2b63c4433a413364372041316401124e00e406824067c4066c40649406414c31f4061c4278249c74425644435c401584c34540136443204011a426124010e4030a40300406584064d4062f406274bd1f4061c45a5846b4a45a3645a82406742b27246b6c45a5845a5245a272b12645a154d30d43782437744375c437584433a437364d32b40e124e00e40c0a40e004128249b7449b6c401584264a4013a4013640e304011c4010a40104401034030045b5845b4a45b1c4278249b744e36c413644e05c401584013d2ad3c4013a40136401304e0204011c4011a401194030a403004017340e6b403674016340336403204031c40c0e40308403042a65829f532374b1a54a28e432b53b29c372993610d350ff3128c2d288292b4252b32104b1d0121c2861b284172b0132af0f2820b2ae092ac052ab014135b4265140e4948b454064149c36410204101c48b044107349b634283949c3640d204101c40c0e48b0840404410832a98240f7140f6dca36b40f6940f6548d6148b5dca55b410372a83640f3540f31c412f40f2d40f29c3f2748d25ca62348b21c371f4101dcf01c40f1b40f174e2134e10f40f0bc150a458098120540659cf25840657406534064f4064b4063f4273b40637c1836406354063145a2543721412134270fcf6592a658cf557cec53ce14fcdd4bcec47cec43cf33729836c6035c6031c602dc6029c491d0111cc601bc60174067b4066b406634015b406584064a4061cc3773c3763c375b403592a45840f53cf44a42d47403434023f4033bcf53640429c3b28404214040bc140a404094040541282426744106c4255c401584014540139401364262f4262b401274011c40108401824107b4027840367411584104a40d3a403364032b403204031f4031c40d0e40d0840304401832a28240f7dca37bcf478403694016540361c3a5f4015dcec5840f5340f4bc414a40f43ca3424ca3bc7b3640129c3a23401214011d2a11c4011b40117c411540113c41114010fc3a0d4010bc120a40109401054010140658406364062f4062b40627410234431f4061c 16 6 8 10 2 6) (i - 672) t
          else
            (dagLookupFast 0xf6ebef1fecc9e65ae058d9dad4d4cfd4cdc8c69dbc2ab98ab5cfae9dacc7a9cca3d89e959b0e984b954c918f8e4d84e67c2377d16cec694e6883678463125f4f5ad2506a47e2450b3ed93b4e32a32dd32c07251c19ed160f0be9090b00e10003 0x401832ff824227dcae7b403714016dd116b40369cf468d0e6740165403614015dc5958422534444bcae4a4ad434ad3bcae3a40137d123640135d1034d0f33401314012dc3a2cc3a2b2f52a4012940125401214011dc3a1c401134010f4010bc7b0a401094010540101c1c0040183d0d824a17d403794017540371d00704196dc836c42e6942c65d0c5840053c75524004bc3c4a40043cad42400372c9364002d40029d0b244001dc3c1c4001b40017c3c15d0b124000bc1b0a406631b362406584065545b3d406364061c4430d4060a4a1832fc8241a75cae74444714446d41a69cab684196542e6142c5dc37391b238c7536d0a33400214001dc371c400134000f4000b2ea0a400094000540001c0100d09584fa5343a4b43a4343a3bcb43a4fc37d083643c3543c314fa2d4fb294fa254f92143a1dd071c43a1343a0f43a0bd060a43a0943a0543a01c1f004f883d05824f77dd03742fa72403714016d4f769419654f76142c5dd04584004b400434003bcac3a4001dc371c400134000f4000bc3c0a400094000540001c01004018241a7b40374401734016b40e6343d604265f4125841a4a41a424043a4033640323403204031c403124030a4040440200401824067b40374401732f6724036f4066340d5c4435b4125841a4a41a424233a4033640323403204031c4030e4030a40c04412584224a422424213a403364031c4200e4030a403592f65841f53cbc514024f4034b4024740343d02414023f4033bc593641f3144429cbc2842221cbc204031dc581c4031b40317403134030f4030bc510a403094030540301c2700403832f88245975c37734036dc516cc3a6b2f56a40269c516740365402614035dc375b403592f75845953cab514034bcf44ad01494024740343c3a414023f4033bcff39c59364593144429cab2841a21cab20d001c403174030f4030bc510a403094030540301c0000426824266c4266442658426364261c426154f612401114260a426824035c4665b40d5840d4240d3a40d3640d2040d1f40d1c40d0e40d0d40d0a40d0440d00401832f3824247d40175403714016d4f56142c5dc4158419534194b41943c41424193bc413ac833641931419214191dc411c419134190f4190b2f20a4190941905c410341901c0f0040658406364061c40615429114430d4060a4068243d604245c4043940436404204041f4041c4040e4040d4040a404044a1832f08241a75444714446d41a69c516841965c416442e6142c5dc3c36400214001dc371c400134000f4000b2ef0a4000940005c370340001c0100406b4401a64039a4199640d8a4018640082400744006c400644005c40058400554003a40039c37384003640019400154000a4000440682406744066c406644065840655406424064145b3d406364061c406164260740103406824117c43d684116440458404554044240441404364041c40416406824227443d60404411b140404394043640433404204041f4041c4040a401824f47b401734016b4416341158424424043a40336403204031c402124030a4040440300406824f37c438604045c4045140449404411b04040436404204041c4040a40404401832ec8241a7d40175c7b74403714016d42e6942c6540d61c7f604015d2e95c2eb58400534004b2ea4a400431af424003b2e83ac3c36c3c33400314002940021c3720c3c1f4001d29b1c4001b400174000bc010a4000940005c3704400013058330182cfe7dc50752fe74c3a71c506dc3a692f468c7c652f164c7d61c4f5d30058c4e53c4e4b2fb4ac4e432ee42c4e3b1ae3a2fd362f933c4e21c4e1d2c81cc4e13c4e0f2ed0b2e70ac4e09c4e0507d0304e01017004018240173402704036f4035c4015b4115848d4248d3a4033640d204031c4030e4030d4030a40c044030048bad406a943ba5403a2401a12d7a04019e43b9d2d39c45a9940e9540392401912c6904018e43b8d2c28c4128248b7448b6c4ca644135c401584015640152401424013a401334012f4012440123c3a22401204011f2961e4011c4011642c0e40108401072e5064010440103c3a02412824067448b6c4135c4015840152401364062f40128401274011c40108401034030040636406334061c406584064a2e248406364278249b744e36c4015c40158401424433a4013640130401232e12243720401194011640112401114030a403004128248b6c48b6440158426424013a401364012840127401244011f4011c40e164010a403004278248b7448b6c413644e05c401584013d4013a401364012f4012b4012840124401234011c4e00e4030a40300c64824067d406752d1744066d1ad6c406652c06443e5d406592d958406572ce56406532ca524064f4064b40647406432be424063f43b3b406350cf33406310a52f43b252e32343b212e01f4061dc051c4061b406172bc1645a134370f43b092df0743b052de034010141283c6482404814117d41179cf97841175cec7442e7142c6d41169c596841165c596440059cfd5840057c605640053cf3524004f4004b4004740043c374240035c603340031c602f4001d0161c4001b40017c3716406824037443d604035c404584044a404424043a4041f4040a40404406b4401a6403a24019e403924018e4038a400824007c400744006c40064400512c9504004940041c3c40400334002f40024c37224001c40016400082db06406824067c406744066c4065540651406454013d40139406364063040619401114010d401832d98248b7d40379c587840175c7b7442e7142c6d40369c586840165c7b6440361cfd5840053c3c524004bc6c4a40043c3c4240035c3c3340031c3c2f40025c3c234001dc041c4001b40017c3c164001340009c3c07401824067b40374401732d6724066b40364401634035c4015b4125848b4a4e6424233a403364031c403164030840307412584ac4a4f2424213a403364031c42008403592d6584ab53cbd514024f4034b40247403434023fcfb3d4033bcfc364ab314ab29cbd2842f21cfa204031dc581c4031b40317403134030f4030bc1a0a40309403054030140383c3a8248d75c3773402714036dc516cc3a6b2d56a4026940365c37634035dc515cc3a5b403592d75848d53ca6514024f4034b40247403434023fc513d4033bc513acf93648d3181229ca62842f21cf7204031dc581c4031b40317403134030f4030bc1a0a4030940305c3904403014128248b7448b6c40158426524013a4013640e2f4032c4032b40124401234011c4010440103401832d38248d7d4037940175c5073403694016540361c5f604015dc505bcec5848d5348d4bca64a81243ca6424ca3b40137c7b364013540131c41304012d4012940125401214011d2b81c4011b40117c3f1540313c5f12c51114010bc120a4010940105401014066b1ac6a406634065840652406424062f48b234011f4061c48b0348b832d1824047948d7548d71c517048d6dca66c42e6942c6548d61cf86048b5dc37411ab40c373940037c3c364003540031c37304002d400294002540021c37204001b40017c37154000bc060a40009400054ef584a84a4a81c 16 6 8 10 2 6) (i - 720) t
    else
      if Nat.blt i 912 then
        if Nat.blt i 816 then
          (dagLookupFast 0xe00ed763d44cd248cf4cc6e2c195ba1eb68eb506af96a761a48b9d1e9a4b968f8f1e8c4b898b81617864750d70146ccd690f641460105ccd594e50e24d8d4a0e461041923f8839d7374a35092e9a291624d11be41a07164f130d0aa2041a0010 0x4a7735096f402604035f435411ce40403364032340d204031c4030a4030740c0440200406a948da548da248da1326a048d9d4039a48d993229848d9648d953209445a9140e8d23a631cc6248b584a1524a14a48d3a48b364442448d2048b1f32f1e48b1c090154441248d11c9c1048d0e4010d32e0c4140a42c044d06b1cb6a49b5848b424433a49b3608f2f5082c5062b4721c48b1148d0048b584294a48b36507205061f48b1c406154140a44f6b1ca6a401584a6424013d4433a401365052c4011c401114370e40300239631c86240659c635840657406532fc524064f4064b2f04a40647406434063f48b3b406372d1364062d4062948d2548b2132c1f4061d31d1c4061b4061708d1548d1332b1148b0f32a0d4060bc050a45a0943705406b448da648da24039a48d964448a400631c76240051c755040049c3c48400414003640024c37224001c4001540012c37104000a48b83c638248d79d187848d7548d71c587048d6dd186c42e6942c6548d61c3c411c64040037c3c364002d4002940025d1a234001d31c1c4001b40017c3c1540013c3c114000bc040a4000948b8248d7441a733257248d5c48b5b4d1411c54048b3648b1c08c1548d1148d0e4140a4ad411c4404ad364ac1c48d0e4220a422593255841f4f41f4b44443c9c4141f3f4223bcae1f1c31e4221dd191c4441b4221741f134220f48d0bcbd0a812098120542201c290048d83ca682444714446dc9c6ccab6b3246a444618125d48d59326584444f4444b44443cc042c9c414443f8123bcd71f1c21e48d1dd181c4441b4441745d138120f48d0bca60a812098120508b0305401c21004018240173406634035c4015b435411c140403364031c4030e4030a40383c3a82402714036dc3a6b402614035dc375b40359322584024f4034b40343c3a414023f4033bcd61f1c01e4031dc581c4031b40317403134030f4030bc510a403094030540301c000048b584264a48d3a48b364442448b1f48b1c40e154441248d114140a48b8248d7348d7048d6f48d5c48b5b48b3948b3640d2048b1c48d0e48b0d0530b4140a40c0448d83320824447944475c9c7344471cc070c9c6f444618125d48d37d183644435444314442d44429c412845d258122148d1dca61c812138120f48d0b31f0a8120981205c3f0305201c21004066b1bf6a4066340658406524064249b1f4061c4061648b07401034068248b784026848b64404491be4840441404234041c404164040748b8331d824047948d7548d71ca67048d6d42e6942c6548d61c516048b5dca65cc37411bd40c37394003731c364003540031c37304002d400294002540021c37204001b400174000b01b0a4000940005c370432d8332982c3779c9c75c9c7132370c9c6dc9c6932168c9c6531e64c7d61c4f5d238391bc383283732736c4e35c4e312fb30c4e2dc4e292ee28c4e25c4e21c4e1d2d01cc4e13c4e0fc4e0b31b0ac4e09c4e05080030510101a004247b4036f4016b4a76740e6341258424425043a4031c403124030e4030a40c044a3ad401a6313a44019943b9545a9140e8d412824a37c4a3644135c4014140139319384f82f4011c401124010e4010a42c04427824296c425645015c401364a72c4012840124401204011c4a61a437164370ed17584064b4a6431bb424a63b4061d2cf1c4a71b40617401134010f4a60bd160a4a6094a605c648230c7c4066d406651ba6443e5d30a413173931638d052f4061d2ce1c4061b4061743b1343b0f4060bc050a45a094370541283c6482c597c3107a411714116d42e6942c65c3741d042f4001dc601c4001b400174000bc010a412824a37c4a3644255c4014d4014940e414f82f4011c401124010e4010a40b044a37b4036f4016b45a6740e63411584a3424a33a4f82f4031c403124030e4030a40c04401833138241b7dcb17b40369c3a6740165c506340361d145f4015dc3d5bc595841b53cb152444434a33bcb13a40137312364012dc3a2b40129c3a274012540121c3f1fd03154010bc3a0a401094010540101c020041159d15584114f4114b42d4740c43d092f4041dcf51c4041b404174040bc200a411824a37c4a3644a35c4014d4014945a4540e414fc2f4011c401124010e4010a40b04d15584064b406431b9425033bd082f4061d2cd1c4061b40617401134010f4060bc050a45a094370531058cb153c3b43c3b3b1b83a30f3730e36c502dc5029d1425c3d212fa15c3b0b2cc0ac3b09c3b050500101900406631b76240658406415023d501394061c4060a4a38330c8250079d137841b75cb174444694446542e6142c5dc37391b63840037c37364002540021c371f4000bc370a400094000540001c0100406824066c4066440636406344062c4061c4060a45a07437034068240b6042e5c40458404424043a4041c4041a404124018330a824a37d403714016d42c6542e61c746042c5dc3f5cc37584004b40043c37424003bc373a4001dc371cc521a4001740013c37124000fc010a40001309003188331582cb17d3117430d72c3a69c5065c7d61c4f5d3145830b52c4e43c4e3b1b53a3081f2f915c4e0b2cb0ac4e09c4e0504f0101800401824f47b401734016b40d644f6634985b41158404424243a40336403284031c4031a4030a40403403004a1ad401a643ba52ffa4401a143b9d4039a401992f79840196426952f39445a9140e8d412824a1744a16c4a1644135c401584f8554013d4013a4013640124401204011c401154011240111306104190e4010dc410c4010a42c0445b8245b7445b6445b3645b1c4c30d45b0a412824066c429644135c401584014a46d3a40136401344ea204011c406154010a498044030044382443744436c4435f4435c443584c345443364431c443114430e40d0a42600c64824067d406752fc744066d2f06c406651b46443e5dd0d58d0555406433043d43b3b406372ca364062d4062943b2543b214061d2ec1c4061b4061707f1543b13303114430f3020d4060bc050a45a09437054010141283c64824117dc597c411794117541171c59704196dc416c42e6942c65d0c58d04554004340037cf3364002d400294001d2eb1c4001b40017c37154000bc010a412824ad744ad644255c4015840156401554014e4014d2f64c4013643c204011c4fe124010d4010a 16 6 8 10 2 6) (i - 768) t
        else
          if Nat.blt i 864 then
            (dagLookupFast 0xfb12f947f6caefdcee85e994e494dfd3d89dd15dcdcec817bfa2bc8cb8cfafa5a52a9e5b9b0d97cd8da9861e828e7d1674246e9666df634e5a25531c49a6460e40573d0d3a8a3690329031062c92298c28062353200d1c10184f0d2d03a6000e 0x4227b40377401734036f4016b4036740163412584224a422424233a40336403204031c403124030e4030a403044da411d74042136421234211c5090e4210a5105848d4a48d425093a420364201c420154200a420074f100d2c584225348d4b3254a4ad431d6424133b35d3a40137d123640135401314012d4012940125401214011d2d61c4011b40117401134010f35c0e4010b0200a40109401054030150f394ad364ac1c48d0e4220a4223735a3641f3541f3144429c9c2741f25422214221dd2b1c4441b4221741f134220f48d0bcbd0a812098120542201c290041259d2c5841157411534114bd1d49411474114341137d2a3641135411314112d411294111dcfc1c4111b411174110bc2b0a401824227b402784037443c6b4026041158422524224a422424223a403334032f4032b403274031c403124030a4030440359d125842253d2b514024f4034bd1c4940247403434023f4033bd2a3648d31d19304ad29cc2284ad214031dc581c4031b40317403134030f4030bc260a403094030540301c510035e5935b58cbc5335951c514fc3a4bc5147c3a4334141c513fc3a3b35836cbc31c9c2932428cae211d5203571d3561cc3a1bc3a17c3a13c3a0fc3a0b2d50ac3a09c3a050570101f004018241a7b4016b40260411584045241a4a41a424033640427402244031c403124030a401b4400a54039e3549c4008d4028ac51884018248d7b403744036c4016b402604115848d5248d4a48d424032f403274031c40315403124030a40383c7b8248d75c3c734026940365c3c6340261c585fc585c40359d125848d53d29514034bc584ad1b4940247403434023fd213648d31d183081429cc1284031dc581c4031b40317c5815403134030bc260a40309406824066c40664406584064240636406344062c4061c4370d4060a43703406824676840b6040458404424043a40436404204041c4041a404124040a40404404034040040183351824247d4047940175403714016dd286842c6540361c516042c5dc3758400534004b40043c37424003bc373a40037c3c364003540031400294002540021c37204001dc371cc371a4001740013c37124000fc010a4000135000c3a8336f82c9c7536773c5171c3a6d3626c35f6b3556ac5161c3a5d34f5b36e5936958c9c5336551c514fc3a4bc3a433424234041c513fc3a3b36436c9c31c9c293232823f211d4203531d3521cc3a1bc3a17c3a13c3a0fc3a0b2d40ac3a09c3a050a6030560101e0048dad401a943ba5403a2401a1343a04019143b8d4128248d6c48d644135c401584014a4013a4013640124401204011f33f1e4011c401154011240111c3a104010a401044278248b7448b6c4015840142401364012f4bf2c4be2b4011c401114030a40300412824067448d644135c401584015240136406274011c4bf0e4be0d4010a40300d268248d7d48d7548d6d3206c23e651d36443e5d43b59d225843b5743b5343b4f43b4b2f34a43b4743b4343b3f43b3bc503a43b372d33643b2d43b2943b25d272443b2134c1f43b1d2df1c43b1b43b170951543b13d271234b1143b0bc250a43b0943b054010141283d2682411814117dc597b41179c6178c5977411694116541159d215841157411534114f4114bc414a411474114341137cec364112d411294111d33d1c4111b41117c3f154110bc240a4118248d6c48d644015843c514014d4013a4013940136401244011f4011c401124010ac5958444534444b44443c9c428123bc9c3a40137c3a3640131d02304012540121d1b1c401174010f4010b33c0a401094010540101d2500c59824447d444754446d44465c9c648125dc9c5cd235843b4bd1149d244543b4343b3b43b373483643b35c5034c50333473243b3143b2dc502b43b2943b2543b2143b1dc501c43b1343b0f43b0b33b0a43b0943b0543b01c230043bb4401a6d23a4403a2401a14038ac3a884118248d7c48d6c48d644015140149c83484014140136401244011c42c1540112c41104010a40183d228248d7d40379c5878d1b77403694016540361d205fd215848d5348d4bd184a81443cc14240137c7b364012d40129401254011d33a1c4011b40117c551540113c83114010bc220a4010940182403744035c4015b4125848d4a48d4250e3a403364031c4031540312403114030a40383c628244475402714036dc546c402614035d403593435844453cc0514024fd1f4d4034b4023fd1e3d4033bc61364443144429cc02881d21cc0204031dc581c4031b40317403134030f4030b3380a4030940305c540340301c0000d1d58444534444bc9c4a44443c9c428123bc9c3a43c37d1c3643c35d023443c3143c2d43c2943c2543c2143c1dd021c43c13d021143c0f43c0b3370a43c0943c0543c01c2a0040183c50824447d4037940175c3a74c507334172403614015dc5958444534444bc9c4a44443c9c428123bc9c3a40137d1b3640135c3a34401314012d4012940125401214011dc3a1c40113c3a114010f4010b3350a401094010540101c02004018240173402604035f4125848d4a48d42403364031c40315403114030a403074020043bb443ba5403a2401a14018643b85c50844118248d6c48d6448d5c401584014e4014a4013a40136401204011f33f1e40119401154010a40104412824117b411784117741164411634115840d424113641228412274111c40c164115848d4248d3a40336420304ea204be1f4031c4030a403004118248d6448d5c4015843c494013940136401344013333c324011f4011c4010e4010d4010a4010040182402784037740364401634035f4115848b4a48b424033640328403274031c40c164030a40d074ec584e4364e4284e41c4e40a4e400403824026c4025c4035b3395a4035848d514024d402454023a403394113648d2848d204021c4020a402044020050d5848d4a48d4248d3a42036420344201c420194200e4200d4200a4200050c5850a4250c3650b1c50a0a50a00401824037440173337724035c4015b3365a4115848d4a48d4248d3a40336403344031c403194030e4030d4030a403004118248b6c48b64401584013a401364ea284e82740324403234011c4010a4010048b8248d7c48d7348d7048d6f4045c48d5148d4923d411d24048b3640d2048b1c4030e4140a40c0440182401734e9644e863402604035f4125848b4a48b42403364031c40316403114030a40200401832df8248d7d403794017533b7340371338703356f4016d40369401654015dc3a5c3345b33d5848d5348d4b23c431d14248b3b3333a4013733a3640135401314012d401294012540121c41204011d2b81c4011b401174010f2c70e3320d4010b01d0a4010940105c3f0440101c3a0034d8334a82c9c7dc3a79c507534673c3a71342703406fc3a61c505d34958c9c53c9c4bc9c4331e4223b3b1d03a3453734436c5035c5031c502dc50292f128c5025c5021c501d2d21cc5013c500f33e0b3310ac5009c5005093030550101c0048d7348d6f48d6c4446048d5f4d1411cf4048b3640d2048b1c092154140a48d0744400 16 6 8 10 2 6) (i - 816) t
          else
            (dagLookupFast 0x8283c0c220192fa5a7c243c769d53ae78c70acb7835b1aad41367e8b342d8a40bf575e45ad2816318a9df520ba6d8d2d268f9c4626a223d023c79dd3b469cc38dc2862302d2f95940a51e4f4d25e7102b47c1436dd19c68af7c47c01f910b130445016ae002d 0x406364062c406284061c40616426074ca0342982424734101c403124040e4240a404044070040682402604045c404304041c4040a4040740404404004298338e824247548d7148d6d42e6942c6540d61c7f604295d38d5c40031400294001d29e1c4001b4001740013c37124000f38c0e4000bc010a4000940005c370440658406414013d4ca3940636406304061c4060a4ca8338a8242f79c82784ca75c3a744ca6d42f694ca6542e6142c5d40037c37364002540021c371fc3c1c40017d3b164000f4000bc370a400094000540001c01003998339682c5675c567139370c7c6d3906cc9c69c9c65c7d61c4f5d37f36c4e29c4e2138f1d38b1cc4e1b38919c4e172ee15c4e13c4e0f0f20dc4e0b29d0ac4e09c4e0505c01027004247b4016b411584244240d3a4032f4031f4031c4031240d0e4030a40d04429ad401a6381a4401a143b9d45a9940e954039237e90412824297c4296c4135c401514014940139d1238401364012c40124401204011c42c0e4010738706412824296c426644255c401514014140139401364012c42628401204011c42616c6482c637c406754066d1e16c43e5dd0d51c6349d3a394063729c36406354063137c2c43b2543b214061dc051c45a134370f38507429b44249ed399c48d994078ac56884295842452c83504004d48d4942c414073ec413c4a12f429274101c459124240a41283c6482d217c411794117542e7142c6dc5968d0c51c884940037cf3364003540031c372c4001dc011c412824267c4296c4255c4015542651426494034640136401204011c40183381824247dd397b403714016dd236b4036940165d3760d215842453c835248d4b42943ca44240137c7b3640135c7b3340131c832f4012d40129c8327d37244011dc7b1c4011b401174010bc220a42983c638242479d387841975c837448d7148d6d42e6942c6540035c3c3340031c3c2f4002d40029c3c274001dc3c1c4001b400174000bc040a4267b403744036f4266b4266341258424424213a4031c4030e4030a40383c3a8240775c4173d376c40269c516740365c4163402614035dc415b4035937e5840753c5651d374a4024740343c3a414023f4033bc59364442942421c56204030bc510a403094030540301c000040682406744066c4066440651406494063640627401234011f4061c4060a4018337c824597d40371c51704016dc3a6c403694016542e6142c5dc37584004bc374a40043c37424003bc373ad0b2fd0b274001dc371c400134000fc370d4000bc370a400094000540001c010038683384823837d38074353713456d275692686537d603825837f523284b243431df422fd2f100272da1d29a1c0df1b0ab1737b1205a0b0260a4297dd327b40379d127740175d227340371ce36f4016dcdf6b40369d1267d305848b5347b4bcc34a4133bd363a40137cf13640135401314012d40125c7b2440121d12204011dc2d1c4011b401134010fc550e40109c7b0837658c6353c634b1de4ad353b2d93729936c6335c6331c632dd2225d2221c4b1d0251cc631bd3413d330fd2209d120142983d328248d71d296f48d6d424694296542461d2f5f42937d313648d35c3c3348d31d182f4242d42929c552742425c832348b1dcf01c4501b8141741a134290bc2c0a4290940659cf25840657406534064f4123f4273b40637c2e364063545a254372141213d305937658d2157d2153ce24fcde4bd2147cfd3729836c4a35c4a31c4a2dc4a1d0241cc4a1b40383d128242475c837340271c586f4036dc836b4026940365c836340359d125842453d2f514024f4034bd20494024740343d213648d3142929ca4284031dc581c4031b403174030bc260a40183c638241a7d40379c587840175c7b74403714016d42e6942c65c4a5840053c3c524004bd1a4a40043c6c4240037c3c364002d40029c3c274001dc3c1c4001b400174000bc040a40259c795844f5744f534564f47b4b40437d2e3640435404314041dc781ccc41240183c63824297d4037940175c7b6cc4a5840053c3c4a37248c6c4240037c3c36c3c303795937858377533524f3444b27447267433743f3753632731241291dc282d81d2971c0de1b0aa17373130590b0230a37109401832de8248d7dca67b4037940175403714016dc626cc506b403694016540361c5160c3a5fd2d5848d5348d4bca64a81243ca6424ca3bc373a40137c7b3640135401314012d4012940125c3a2340121c3a204011dc3a1c4011b40117c621540113c3a12c3a114010b0220a4010940105c370440301c5100401b4450a54039e4019d35e9c4018d40386401852c78448d7b40377401734036c4016b3436a40367401634125848d4a48d424233a40336403204031c403154031240311c51104030e4030a403044278248b7448b6c4015c40158401424433a401364012f4bf2c4be2b4011c401114370e4030a40300413824237c423744257335d725095c4d2411db4042336423234231c42315423115090e4230a40182403744e95c4be5b4125848d4a48d424233a403364031c403154030a4020040182403744017335c724125848d4a48d425093a403364031c403154030a4030740200401832de8248d7d3687b4037940175363743617335b724036940165351634015d36a5c36d5bd2c5848d5348d4b3264a240431da424133b36c3a40137d123640135401314012d4012940125401214011d2d71c4011b401170a9154011336b114010f36a0e4010b0210a401094010540301406631d9624135b40658406514064140139406364061c4060a4508336882404714186d4446542e6142c5dc37391d83840037c37364003540031c372f4002540021c371f4001dc3c1c4001b40017400134000f4000bc370a400094000540001c010048b8248d7441a7335a7248d5c48b5b4283948b3648b1c0a81548d1148d0e4140a48d83ca682444714446dc9c6ccab6b3596a444618125d48d3736636444354443144429cc028c9c27444258122148d1dd291c4441b4441745d138120f48d0bca60a81209812050a70305801c210041283d2d824117941175c5974c5973358724116941165c376341259d2c5841157411534114bc614ac5949411474114341137d213641135411314112d411294111dcf91c4111b41117c61154110bc240a4018248d7b40367401634035c4015b35c5a4125848d4a48d424233a403364031c40315403114030e4030a40383c3a8244475c9c7340261c515f4035dc3a5b403593635844453c9c514024f4034b40343c5442c3a414023f4033bc59364443144429c9c2881221c9c204031dc581c4031b40317403134030f4030bc510a4030940305c540340301c27004128241a7c4067441a6c41a644255c401584014d4014940145401414013d401394013640133406274431f4011c4010e4010a4018241a7b40278403744016b43d604115841a5241a4a41a424043a40336403334032f4032b40327403204031f4031c403124030a404044030040183361824597dcab7bc517840175c3a7440371c51704016d4036940165c5063403614015dc595845953cab524594bc374a44443cab4241a3bcab3a35436c3a2b40129c3a27c3a2340121c3a1f4011d3601c4011bc3a1940117401134010fc370d4010bc3a0a401094010540101c0200 17 6 8 10 2 6) (i - 864) t
      else
        if Nat.blt i 960 then
          (dagLookupFast 0xd5e2d152cc54c754c4cac013be08bc47b715b34fb04cad4ca560a28ba00a995b94158dd98acc884a84507b64790972d96c1b6a4763da5e565b8b588c554d515047a74294376d2e642bca24dc22c821071a5b17ca154a0eda0c89098c0398000e 0x41281c647f4127dd2c7b41279d2c7741275d267341271ce66f4126dce06b41259d305841257412534124f4124b4123f4273bd2d3a41237cf636412354123141225c5924427213bf204121dc311c412134270fc3f0ec645937658c6457c6453c644fc644bc643fd443bc64372a636c6435c6431d2625d4421c4c1d02c1cd4313d420f3be593bd583b5573a6533644f3494b2794726a43382373753631435300311172d101292dc1d2a51c0e01b0ad1705f0b02b0a424a5401954018d40185c3a844247b403743a5724036f4016b45a674016341258424424233a4031c403124030e4030a40304427824296c425644435c401364012840124443204011c4430e3b87b3b46b3b1633ba5bc64584064b406431e8424133b4061d2a41c4061b40617401134010f4060bc050a45a09401054135b406584064d4064940641443394061c4060a4068243d604041c404124040e4040a40404424833b882444694446542e614245d400373b7364002dc372b40029c37274002540021c371f4000bc370a400094000540001c0100c376bc376341259c6458d3f524114f4114b42d47411434041dcf51c4041b404174040bc030a40682406744066c40664406364062b4011f4061c40615401114430d4060a40682403744027043d604035c404584044a404424043a404194040a40404401833b4824447dd3e7440371c54704016d40369c516840165c3a6442e614015dc37584004bc374a40043c37424003bc373a4001dc371c40013c37114000f4000b3b30a4000940005c370340001c0100406824066c4066440636406344062c406284061c4370d4060a443034068242d6843d6040458404424043a4041c4041a404124040e401833b1824247d403714016dd416842c6542e61c746042c5dc37584004b40043c37424003bc373a4001dc371cc681a4001740013c37124000fc370ec010a400013b0003b6733b2633af5b3bb593b958c56533a44ac5147c3a43c743fc3a3b3b536c3729c37211e720c370b2a30ac3709c370505e0102a00424ad403aa3a5a84019943b954019143b8d4128242474424644135c40158401494013a40139c3a3840136401334012f401274011c401124010e4010a401044da631e66242558425494253d425364253342524425234251c4a70e4250a427824296c42564401584013640128401204011c4030a403004128248d6c48d644a75c4015843c4943c39401364013340124401234011c401154010a4010740300d2c824247d424753927448d6d429651e56443e5d3ac5c3815843b4b2ff4943b4343b3b3ab3943b373853643b3539d3343b312f32f43b2d43b290f82743b1d2a21c43b1b43b1743b1343b0f3aa0e43b0b0290a43b0943b054010150f5b429584ad49429394293648d334101c48d0e4240a424593a858d40564444744443c9c414073f4243bd393641a29cae27424214241d3a21c4441bc9c1942417407134240f48d0bca30a418098120542401c300041283d2c82d3f80411714116dc596b4116941165d21584114bc594941143411373a13641135c593341131c412f4112d41129c41274111dcec1c4111b411174110bc240a4016b4015b41258424424031c4200e4030ad3e63403593a558407534024740343d3d414023f4033bd3f36407314442942421cc6204031dd001c4031b40317403134030f4030bcf40a403094030540301c000043bb4424ad403aa43b954118242474424644245c40158401494013a40139c3a38401334012f4012b401274011c401124010e4010a401044295b429584245648d49429364ad2f424204291f4101c512124240a41282411804117341158411514124241241411364112c40d284111c40d16426824247c40d5140d4940d411e44040d3640d2040d1c4041240d0e40d0a40d04426824036c4026040d5840d4a40d4240d3a40d3640d3040d2040d1c40d1540d0a40d0740d0440d0040183385824247d3a27bd007840175403714016d3486b40369401653a1584245348d4b429431e3424293b3a03ac7b3640131d122f4012940121c3a20d121f4011d2a11c4011b4011740113c3a124010f39f0e4010bc020a4010940105c410440101412824067c48d6c48d644255c4015840152401512f650406414013a4013940136401304012f4011c40115401114010e4010a4018339d824447dc9c7b40379c517840175c50734016d4036940165c3a64c506334762403614015dc595844453c37524444b44443c9c428123bc9c3a40137c3a3640131c3a30c3a2f2f52e4012540121c371fc7b1c40117d1016d0f154010f4010bc3a0a4010940105d100340101c02003ad833a982c567d3a77b3a478c3a69c506534663c3a61c505d3a658c5653c564b3904ac9c43c7e3b1e23a38036c50292fe27c50213a31d39e1cc501b39c19c50172f115c5013c500f0f60dc500b2a00ac5009c500505d01028004077340d6c5116b424364241c40319404154040d40f0a40700424a542fa2424a1394a04249e4269d3929c48d9948d9545a9140e8d429584243a429364ca334a12f42927407244242339a22419204ca1fc411e4101c4441248d0e4240a42c044295846d3a42936401334062f406274101c4240a443584433640624443204431c4430e42600c63584064b406434293b4063738e364063538a33406312f02f4062d406290f5274242539823443213971f4061d29f1c4061b4061748d1348b0f4060bc050a45a09437054ca824ca7343d604265f42f3642f1c42f124040e42f0a404044ca8242f6f4066b4066340d5c4435b42f3642f2042f1c42f0a42f833958241569c826742f65c37634156142f5dc375b42f593945842f4bd3c494154742f434153f42f3bd381c42f1742f0f42f0bc820a42f0942f0542f01c2f004265842636406334262f4262751124424234261c4260a426824245c4665b40d3940d3640d2040d1f40d1c4041240d0e40d0a40d04424833928244469444654f56142c5dc833641929419214191d3911c4191bc371941917c4115419134190fc410d4190bc410a419094190541901c0f00406b4424a24199e40d8a42486400334002f4002b400274001c400124000e4000a40004 16 6 8 10 2 6) (i - 912) t
        else
          if Nat.blt i 1008 then
            (dagLookupFast 0xb9d2b123aec9aad0a6d09d669c449811958a9541918f8d518b878a4585938190772a740c730470c96b9568cb654e6444608f5b5559c6580754104be149c8468d43cb42463c97365931932fc7281f2647221120471d0d155f13090bdd0362000d 0x412824067448d644255c40158401525194a401364062740123401204011f3e81e4011c4bf0e4be0d4010a40300d44824297d48b7547b6d1f46c43e653f0645185d3975cd3a5843b5343b4b3ef4543b372b33643b3543b3143b2d43b293e72843b253ee2443b213022043b1dc251c43b1b43b1743b1343b0f1030e4010bc3a0a4010137e00406631f362406584064a406364c21f4061c406154060a412824066c429644255c401585175545b3d40136401344ea204011c40615401114010d4010a40300406824066c40664406584064e4064240636406344062c4c21f4061c46b114060a401074370340400d268248d7d48d753ec7448d6d24e651f26443e5dd4a5c43b59d225843b5743b533eb5243b4f43b4b43b4743b4343b3f43b3b43b372c23643b2d43b293ea2743b1d2e31c43b1b43b1743b0fd490e3e60d43b0bc250a43b0943b0540101c3a004a6584a7424a81c4a70a4278248b7448b6c4a65c401585163d401364012f4bf2c4be2b4011c401114030a4a608401073e806403004be824c2744be6c4be584be364c22f4be1c4be114e90a4ec004061049d584864d46f424063e4433a49d363e52f4bf2c4be2b4771c86c1a4061246f0e4880a488004278248b7448b6c44f6b3e46a4015c40158401424063e4433a401364012f4bf2c4be2b4011c4030a40300406514064946f39406364062b4061c4060a4063640630406204061c4060a40637c793640635406314062d3e12b406294062546f214061d2e21c4061b406174881346f0f4060bc920a5150944805c6458406534064b3e2423e0404133b40637c6336406354063140625401214061d2e11c401134010fd448248b7d48b7532c7424d6d1f06c43e6543b5d32a5c43b59d225843b5743b5343b4f43b4b43b4743b433e74243b3f43b3b3023a43b372e03643b3543b310b52f43b2dd492c3e62b43b1dc251c43b1b43b1743b133e3113df1043b0f0b30e4010b2c70a401012c6004067b406731ef6a4565b406584064540642406364062c406284bd0d4060a40636406304061c4060a40658406524064a4063a40636406153dc144bd0d4060a40659c79584065740653406473db45406434063f44f3b406372b2364062d406294352544f211ef153d40d4060bc4c0a47b094560545a8246b6c4066445a5845b3d45a3645a2c4062845a0a45a074010340682406744066c4066440658406564065240642406364c0234011f4060a4010740103406584064a4063640615d48584065324c4a406434133b40637d47364062d4062940625401214060b3d70a4010940105d438245a7d45a753dd6c3da6a24b6443e5d45a59d345845a5745a533d94a45a3f43b3b45a372b0363d8303d62e43b2543b213d3034bd584bd4d4bd36406244bd1c4bd0e4d3824bd6c3d46a4d35c4d3584d33646b2440682406744066440658406524064a4063640627401234011f4061c406154c20d4060a46b0740400d42824377d437754376d24a6c43e654985d2465c43759d335843757437534374b43b4743b434373f4983b1033a437372af364373143b2d43b29437253d224498210b320c4d1c3d3194010bc3f0a43701038004014940139401334262f426274011c4010e4010a4018240374401732f672406634035c4015b403364031c40315403114030e4030a401584264a4013a40136401244011f4011c40e1540112401114010a40e584264240e364062c40e284370d401753d073403713cf6f4016d3ce6b401653cd63d1236401314012940121c3a204011d2ab1c4011740113c3a124010f2c70e0300a40105c3f043bd58396533294b245431e9423f53b384373783631535301311182d102293f1253ed212dd1d2aa1c0e11b0b2173e9133de0f0610b02f0a3d5093d1053cc01424a14249d48d9948d95424914298d4135b3c75a424514034d48d494294142936424204101c4441248d0e4240a424044566b41358425424133d413364132c4131c3c95b42457424533925148d4f3c24d48d4b32049424474294322d4142937d32364a3354a1314242d429294242542921c7e2048b1d2a91c4501b0b11748d13d461248b0f4290bc320a4290942905425734236f4d24142336423234231c4230a4249d48d994295b3c75a424554245148d4d48d49424454294142936424204101c4441248d0e4240a4240450f7b42877428584283d428364281c5141648d7348d6f48d6c4026048d5f48b3640d2048b1c0b0154140a48d0740c044440042479424753a87348d713666f48d6d42469429653c53942937d31364a3354a1314242d429294242542921c412048b1d2a81c4501b0af1748d13c371248b0f3c40e4290b02e0a4290942905c3f044068240673406634015b406364061c40615403114060a403833c282404714036d40365d456442e6142c5d40059c37584004f4004bc37494003f4003bc37394001dc3c1c4001b40017400134000f4000bc370a4000940005c650340001c01003ca833c882c5671c566d3a76bc9c6936567c9c65c5661c7e5d3c6373c336c5635c56313902fc9c2d3c12bc9c2931e27c5625c7e2122a1f3831d3771ccb11bcfe17c5613c7e0fca60b2a70ac66090ae050600102d004127b4127741274411604125f4125840d3a412364122f4121c4121140c0e41100 16 6 8 10 2 6) (i - 960) t
          else
            (dagLookupFast 0xaccca699a38c9b22959694068dd985237ddd736a6fce6bd0680f5fe15fc05f425b1156534b2d4692430e3d573bc639c833992b6120ab1e0a1b0c190810a20e880b8c088c039401490005 0x200dbd002d685a67400b1a0d504406808031c40189200c390061482e0840182204eb879358813a941f52a04e8507d3a8139941f4aa159ac404d481358409a3204d090267a4133c4651d204cd9026588132846512200481026388131a4098b232039046f882573411b7a3490440280823364118e2010490061c8230a40204208c1078ef882379409ba8eb1cd046e236c6f409b6a08da5026ca2554110020204cdf26c6c8133540998a04cb5026528132520891a04c87082408131d15c8e204c6d0262e81313c1b89204c3c65c1c8130b01985204c250260b83f0441256a006987a1488019941dcaa16a450771a812824123e209191026b880149400a0a004bd0023e40e1e4008e2004490021c8010a42f04200411006e891e5848f2124787123c1c91e0a414d6a006990774a3aba4400d0a0ee750033283b95413c120a5b1026c88ca5c400ac20051481c8880136400962004a100248801204008e2004690022c8010e4018020060c775048247dc3f3da005d7074e880371400b6e141ad006d280165c96ac20914d11a9682943c3f212328ef082759123640098a004a50023b83a1c4008da0045d0022783a1240087e10439002178020a40084a004170820880301446d6a006a50774a8019e41dce8f3a7100734801991b5cc20ee550032283b8d409412235d111ac88135c400ac2005490027c8013a4009b20049d002388010e4008690243100214801084008220060c697048447dca33da00de5002ea8016dc1d36649dad006d385168400b2e49d8d006c28015dc2cac21114d088978374a42221c048ef1387480137c3d9b2004d50026383a3040096a004a50024a801214008ee0e871002268010fc1b86a0042f074148010940082a00407004008be82401b622fdad004c08e95f474ac2475291d2848e9364748e2474551d2148e90747200201955110a28884d44424a2391522a8286f3644395a014911104086f1c43f092220390e81485408447022141ed00cee80173401b7a005ad024b08504220420208ce90066c8042440190200c71006248030e445d6a006a50774a801a1400cf20ee74699388019941dcaa00e29003123cf88413c1222dd1116d881364400ae2005610028c801424009d2004d90025e8012c400959024a9002388011a4008b20044480e208010e4018010142903a0c86f5844428a22135110948b54543f1f2220f50de6c8872b4029220f4810de384041543a052014211100887e00400c12005cd006de8036c40130200d7d024b088d4a446a120d504806808033a4019b20109101a408031c4018aa00c2900400801831b6c12235f5006f2801751d539a00dc46d4de8016d19fb6200da5002ca80361c28b00da97c77eb088d53446a58cbd284a8861fe424009d8cb8e90026f912364009aa004c50025a8012940092a00487082408011d14b0e20046d0022e0b8154008580c829002124020740082e0fc1100603851004033fa0d5ed06aee8357343db1a13d612388a8043e41a9d213cd919e48835204148aa35c347fa188120a4148423481100ef680677400b9a00d9d002c681258403a5208ce90066c8042440190200c290061080304414d6a16aa50774a801a141dcea0065879b2881282414b61001a9052c88135c400ac2005290bc7c8013a4009b2004c07fe5c801244009020040c7f8048dc3646e15a3707100a248dc0a46e02203191234b091b421fea02468e92346c91a1c4300920a6b50035283ba5400d0a0ee750032c837951364a209e09052d8813644642e2005610028c801424009d2004d900258801284009220048100238801191fe0c200c010030627e824123ea00de5002ea80371400b6a0b19707ec983f5841629a0b12d0588783f424161de0fce90586f855364161aa0b0c50585282c2541610e104810583b83f1c4160ba0b04f06e2482c0fc1f87003429018023ca7d1e43d8eede4772ee3ad751d4b98db9c46d2de34d6d1a53589fda44face26d65135b18ef960732a632d4b128a187ed08824764103a1c31b8de4d86306a3053108d168414a481e4a40d21206100b907456e380e31b05b0b902c4c814244060f20087018c2c062143fe091fd828fe8110acd61fa6a409ac204cd9026588062440090204c7100c248130e1282087e50100c3a2b61c4030da0185d002268010f40305e118290b412801054032c20194900c6c806274030e2018651841a8060a127b587e1a907cb39355841f2ba0f94d07c9e83e4b41f23a0f90c7e08483e3f1fc1e8fdcf107c763973a41f1b8ad4d907c6a83e3141f16e528b107c5283e251fb1220f8846544083e1dc1a0e20f86d07c2e83e1341f0789183900cc61f7624031b2018cd00c5e806274030e20182900d04806744033620199100c6c8062740091a0187100c2a8011140086a0182900d048066c403322018d900c688062c403142018710b4228060a42d03a0dc0f0c9043f47c40336a019943ecc883e5d1f9a48fc9046085e3ef1f4030e8ad07100c368061741d89a0ec3d00c178050a42d04a0ec151acd61f56a412ac20951504a6c8a62841292209471042008c382461b6230cd9186408c31c 16 6 8 11 2 6) (i - 1008) t)
def s10Data : Nat → Nat × Nat := fun i =>
  if Nat.blt i 512 then
    if Nat.blt i 256 then
      if Nat.blt i 128 then
        if Nat.blt i 64 then
          decodeNode 11 24 0x19483d19403d18f03d19903519303531003a18d03561c0380210357a203600f03500480101903200d03261c80200483061c00249602e49980261c02c49600231b8027a202931980231380231080261c0244960243100027a201f61c01f61c02031e01f19b80218a01d19980218a01b19380249e01918f80218d80261c01402101401901418a80261c00f49600f31000f00480f18a0027a200d01b80261c80761c00731000718a80718a00701300200f80231000318a00300980200400100f800 (i - 0)
        else
          decodeNode 11 24 0x7a207e00407e0130660048667a206701207a61c07961f86761c06749607649887532106732107319906731807000c07018f06761c06e61e86c19906c01f06719806a0190670130670068670040660078010080647a28350088627a203561f83561c0354a183549f83549983500805b49683549603561e8574a405732183531f8354a705231005332505231983562405031583531383500804d3108357a204900c8490088493100357a204719f0357a203d32183d31f83d31883d31003d1a103d (i - 64)
      else
        if Nat.blt i 192 then
          decodeNode 11 24 0x40bf0190ba3180bb3180bc0040bb0130ba0098010120b70080b77a28660128b30088b30068b37a20669280af0120b061c0af61f86661c0660080ac49686649606661c0a74960a84988a73210667a20a53100660120a20080a27a289c01289f00889f7a209c61c09d32109c19906631809a18f0667a209761c0970210667a209400409401f0660120910080917a288101288e00888e7a208161c08c32108101208a7a288261c08661c08701e0863210827a208401f082012082004081019066 (i - 128)
        else
          decodeNode 11 24 0x7a20ff3100e67a20fd1990e67a20fa61c0fa0210e67a20f70040f701f0e67a20f30120f40040f30190e67a20f100f0e60048e67a20e761c0e73100e71990e701f0e71980e90190e700d0e70040e600d8010120e47a28ba0128e27a20ba61c0ba4968ba4960ba7a20dc3100dc31f0ba7a20da3190ba61c8d461c0d44968d44960d43100d43180ba7a20d13100d13130ba7a20cd61c0ce3180cd18a0ba7a20c761c0ca3180c73180c80040c701f0ba7a20bf61c0c43180bf3180c03120c10120c0 (i - 192)
    else
      if Nat.blt i 384 then
        if Nat.blt i 320 then
          decodeNode 11 24 0x1892901312919813c00e13c01292961c12e31b92e01813831013731992e31292e31012e01213200c13218a13119913018f12e00892e01212931012c31f12a31812a00d12900491c01812761c91d61c11d31011d18a12319291d31812118a91d18a11d01291d00c91d00411c0130017a29080189197a210861c1087a211549611549f1087a21124961124991087a210f18a10f1929087a210d18a1087a210900c10a00410901910800f8010081067a28e60089030069037a20e661c0e64960e6 (i - 256)
        else
          decodeNode 11 24 0x1817e00c17e18a17d19f17a61c17b19817a00991c01e1760121760081767a295f01e9720129720089727a215f01817061c16f32115f61c16d01415f01e16a01216a7a296001816861c16401816661c16501e1643211607a216201f16001216000415f00791c7a212902415c32192901e15a31015931f9293189293101291a112919512901215319492961c14f19294f18a14f19412901814c00c14c18a14b19f14a18f12931014831e94231894200c14518a14419e14318f14201f12931a140 (i - 320)
      else
        if Nat.blt i 448 then
          decodeNode 11 24 0x61c1be4961be18a1bd19291c0181bb7a21b64961b949e1b661c1b74981b618f91c7a21af61c1b33181af3181b00181b018a1af18d91c7a21ab61c1ac3181ab18a91c0181a961c9a301a1a70189a661c1a33109a33101a318a11c7a219f0181a061c19f01b91c7a219861c19c01419801819901219900419801991c7a219600f91c01819461c98c01899261c18c31018c61c18f19298c61c18d18a18c00e91c7a218900418900d91c01e1860081867a297a01e98200e9820089827a217a7a217d (i - 384)
        else
          decodeNode 11 24 0x81ff00d1fc18c1fd0091fc61c91c01a9f901a1f90189ea61e1f70159ea19e1f50139ea49e1f300f9ea00e1f100d9ea31e1ee3121ee0099ea01a1eb0141eb0079ea61c11c61c1e831b91c01e1e67a21e30181e43101e331991c7a21e00091e031091c61c1dd0091dd31011c0181db61c1d561c1d949e1d50181d761c1d631e1d519b91c7a21d10181d218a1d119991c0121cd00c1cd0091cd61c9bd0129c900c9c90099c961c1bd4969bd4961bd4961c34961c43181c331b1bd4961c119b1bd (i - 448)
  else
    if Nat.blt i 768 then
      if Nat.blt i 640 then
        if Nat.blt i 576 then
          decodeNode 11 24 0x321a0592823c01e23d31023c31fa057a2a397a2239318a057a223731020561c2351a12057a223218a23219f2057a222f61c22f0212057a222b01222c00422b01f2057a2229014a0561ca2461c22461c22518a2240142057a222200f20519a21f01821f004a057a220602421c321a0601e21a31021931fa06318a063102061a120631021431ea1301f206013206012a0661c20a31ba0a01820d31020c319a0a31020a01220631020831f20700d20600420501380101a2030189fc014a010181fc (i - 512)
        else
          decodeNode 11 24 0x61ca6f01ea7e61c26f7a227b49627b49ea6f49626f7a227731027731ea6f310a6f31026f7a227218a27219ea6f61c27018a26f01b8017a2a5700ca6c7a225761c257008269496a574962577a226631025761c2641a12577a226200f257004a5761c25831025801e25d1a125801925801325800d258006a5800425701980101e25201325200c2530082527a2a0502025001ea46015a46013a4631224c00ea4600ca46192249008a46014247006a467a2205008244496a050082424962057a2240 (i - 576)
      else
        if Nat.blt i 704 then
          decodeNode 11 24 0x192bb7a22be0132bb7a22bc0072bb18a8010192b80092b861ca8101a2b6019aab015aab013aab49e2b11922b100faab00daab009aab01a2ad007aab004aab61c2817a22a84962a8499a8161c2a649628161c2a431ba817a22a13102a1319a817a229e31029e313a817a229b00929b310a8161c2984962983102817a229261c29261c29318a29319e29201ba817a2290019a817a228e013a817a228a61c28b19228a00fa817a228800da817a2286009a817a2284007a817a2282004a8118a001 (i - 640)
        else
          decodeNode 11 24 0x7a22ff49f2e74962e77a22fc3192e749e2fa314ae77a22f561c2f561c2f631e2f51a12e77a22f218a2f219f2e77a22ef18a2ef1992e718aae77a22e861c2e83192e801f2e80192e818a2e718d8010082e57a2abb014ade3182e20142e1012ade008ade006ade7a22bb61c2bb0082db496abb7a22d94962bb61c2d561c2d631e2d53212bb7a22d331f2bb7a22d13192bb0182cf7a22cc4962cd49e2cc3152bb7a22c94962c93132bb7a22c461c2c461c2c501e2c40212bb7a22c201f2bb7a22c0 (i - 704)
    else
      if Nat.blt i 896 then
        if Nat.blt i 832 then
          decodeNode 11 24 0x1233f18ab3161c33231433c49eb3249633201e33932133249e33601e336320b3201eb3201933200cb3218a33119980101232e00c32e7a2b1b012b2a00eb2a00cb2a7a231b496b1b49631b61c32461c32531e32432131b61c3221a131b7a231f18a31f19f31b7a231c49631c18a31b1938010183197a2b08018b160183167a230861c3087a231249631249f30861c30e496b0e49630e49e3087a230c4993087a2309004309012b0818f80100e3067a2ae701ab0200eb0200cb027a22e761c2e7 (i - 768)
        else
          decodeNode 11 24 0x49937b61c37e02137b7a237c00f37b31080161cb7161c371499b7161c37649637101bb7100fb71318372009b713100017a234f61cb4f01eb6a01936a00eb6a00d36a61c34f7a236849eb4f496366498b4f49634f61c36331f34f7a236031036031eb4f61cb5601935c00d35c61c35649635a498b56496356310b5631035631e34f4a4354310b4f31034f7a235000435001eb4f19b8017a2b31012b4b00eb4b7a233161c33149634731434749eb31496b3149633161c34332133149e341320b31 (i - 832)
      else
        if Nat.blt i 960 then
          decodeNode 11 24 0x133bf61cbbd61c3bd49600161cbaf01ebba61c3af7a23b74963b749ebaf4963af7a23b318a3b319ebaf7a23b00043b001ebaf31b8017a2b9c01f3aa018baa00d3aa7a239c61c3a861eb9c61c39c61c3a54a139c310b9c61eb9f61c39f01939f00d39f31039c7a239d18eb9c31980101439a7a2b89014b97012b977a23897a239461c3943213897a239131039131f389310b897a238c01f38c00d38c3103897a238a18eb893138010083877a2b7b008b857a237b61fb7b61c37b7a238149f37b (i - 896)
        else
          if Nat.blt i 1024 then
            decodeNode 11 24 0x3123ff009bfa1983fd18e3fc007bfa0073fa61c80101abf601a3f60153f6019bcc61f3f2318bf2198bf2015bcc19f3ee19abee0153ee013bcc49f3ea4993ea192bea00fbcc0083e81993df194bdf312be531e3e400ebdf1993e0194be11983e000e3df00dbcc31f3d618c3dc19abdb31e3d63193d63133d618a3d73123d6009bcc31e3d418ebd20153d2007bcc49ebcd320bcd31ebcd19ebcd004bcc61c0017a2bc101ebc97a23c101e3c7496bc1018bc400d3c44963c17a23c2194bc1499801 (i - 960)
          else
            decodeNode 11 24 0x1a413019bfa014c110193fa015bfa19a40e013bfa0133fa00fbfa00f3fa19440719840800e40700dbfa18a40518cc04198403008c0200d3fa31e3ff (i - 1024)
def s10Tags := dagTraceTags s10Mask 147 (dagTagBases s10StockWords 0x7c78e19044ff091cf9ac87c99b5101735b803e68fbafac7a5598eed8af34ddf09ed6b9ddbdfafacf6a7afd7eeae4ea1de74dfc3769f6cec5d39739cc853ff1443d701b38f5a5c45c7f6fa77dcae7268b20de7fd3a987e86b4271757b 0x4495a9ef3d8b8c304bb6ffa4fbd307b31a84f883d88f17783190075049ec5f7964d2b954becc8910400446402a820c090e023cf321168ec66a44043ed1c39026ff75927ff1a2c01d6e7a691120a59a9a414899efa19d7a3dca217d6b 147) 10 s10Data
def s10States := dagTrace s10Mask s10StockWords 10 s10Data
def s10Active : Nat → Nat := fun i => unpack 0xbcff7ffc07c007b6d2ff9bffffdbffffc8002527f949f4da5fffff3cf3cfffffc9fffffffffffdb7dbedf7ffffefb7fbedffffefffffffffffffdf6ffbdff923fe4f27ffc8249e4ffffff9ffdb7fe493f8bc0000e3f3f9fffe493fffffffff7fffdf6ffffffdeffa7da6fe4f6fb7fff7ffffedfffffffe4ffffbedffffc9ffffffffff7fed3fe7e7fe4ffff7fffedbf907ffffb7fedfff9fdffdffffffb6fbfffffb7fffd2ffaffa3fde9174f37fefaed2ebebdbfefbe9bcffefffbbf8403fd81fb2006581ffb4f74fa6df6df5da6d34db6bb6fb4d37f24dbed3c43c594926dffcb6dfedb6fb6db7db4da79b6db6db6fb6db0db6dc8802800126c00802806d00000000db7a403ded2cf34002800002bf5d34006d000b6807ff4dbfd3c93fffffffffffffffff3fffedff93edbffffffcfffffdbfffffe7bb5ff6db6c24ddbf36e25dafd7bc21fffd82ff48a541a1ffede0402820000006f27fe00e021d2409fff5ffffffffff87f90bfffffffffa7ff7fffffffffff7fb7fffffff97ffffffffedfeffeff6fffd9 3 i
def s10Check := dagGuidedNode s10Mask s10Goal 1044 s10Chart s10Cuts s10States s10Links s10Active s10Sample s10Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Roots : dagCheckRoots s10Mask s10Goal s10Chart (dagKnownCloses s10Goal s10Cuts) s10Witnesses (dagRef 1044 s10States #[] (dagActualLinks s10Links) 0) s10StockWords 10 = true := by decide +kernel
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
theorem s10Block176 : treeBlock 176 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block192 : treeBlock 192 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block208 : treeBlock 208 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block224 : treeBlock 224 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block240 : treeBlock 240 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block256 : treeBlock 256 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block272 : treeBlock 272 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block288 : treeBlock 288 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block304 : treeBlock 304 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block320 : treeBlock 320 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block336 : treeBlock 336 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block352 : treeBlock 352 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block368 : treeBlock 368 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block384 : treeBlock 384 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block400 : treeBlock 400 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block416 : treeBlock 416 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block432 : treeBlock 432 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block448 : treeBlock 448 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block464 : treeBlock 464 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block480 : treeBlock 480 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block496 : treeBlock 496 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block512 : treeBlock 512 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block528 : treeBlock 528 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block544 : treeBlock 544 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block560 : treeBlock 560 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block576 : treeBlock 576 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block592 : treeBlock 592 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block608 : treeBlock 608 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block624 : treeBlock 624 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block640 : treeBlock 640 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block656 : treeBlock 656 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block672 : treeBlock 672 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block688 : treeBlock 688 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block704 : treeBlock 704 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block720 : treeBlock 720 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block736 : treeBlock 736 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block752 : treeBlock 752 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block768 : treeBlock 768 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block784 : treeBlock 784 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block800 : treeBlock 800 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block816 : treeBlock 816 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block832 : treeBlock 832 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block848 : treeBlock 848 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block864 : treeBlock 864 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block880 : treeBlock 880 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block896 : treeBlock 896 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block912 : treeBlock 912 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block928 : treeBlock 928 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block944 : treeBlock 944 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block960 : treeBlock 960 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block976 : treeBlock 976 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block992 : treeBlock 992 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block1008 : treeBlock 1008 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block1024 : treeBlock 1024 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block1040 : treeBlock 1040 4 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Blocks : treeBlock 0 1044 s10Check = true := (@treeBlock_merge 0 528 516 s10Check (@treeBlock_merge 0 256 272 s10Check (@treeBlock_merge 0 128 128 s10Check (@treeBlock_merge 0 64 64 s10Check (@treeBlock_merge 0 32 32 s10Check (@treeBlock_merge 0 16 16 s10Check s10Block0 s10Block16) (@treeBlock_merge 32 16 16 s10Check s10Block32 s10Block48)) (@treeBlock_merge 64 32 32 s10Check (@treeBlock_merge 64 16 16 s10Check s10Block64 s10Block80) (@treeBlock_merge 96 16 16 s10Check s10Block96 s10Block112))) (@treeBlock_merge 128 64 64 s10Check (@treeBlock_merge 128 32 32 s10Check (@treeBlock_merge 128 16 16 s10Check s10Block128 s10Block144) (@treeBlock_merge 160 16 16 s10Check s10Block160 s10Block176)) (@treeBlock_merge 192 32 32 s10Check (@treeBlock_merge 192 16 16 s10Check s10Block192 s10Block208) (@treeBlock_merge 224 16 16 s10Check s10Block224 s10Block240)))) (@treeBlock_merge 256 128 144 s10Check (@treeBlock_merge 256 64 64 s10Check (@treeBlock_merge 256 32 32 s10Check (@treeBlock_merge 256 16 16 s10Check s10Block256 s10Block272) (@treeBlock_merge 288 16 16 s10Check s10Block288 s10Block304)) (@treeBlock_merge 320 32 32 s10Check (@treeBlock_merge 320 16 16 s10Check s10Block320 s10Block336) (@treeBlock_merge 352 16 16 s10Check s10Block352 s10Block368))) (@treeBlock_merge 384 64 80 s10Check (@treeBlock_merge 384 32 32 s10Check (@treeBlock_merge 384 16 16 s10Check s10Block384 s10Block400) (@treeBlock_merge 416 16 16 s10Check s10Block416 s10Block432)) (@treeBlock_merge 448 32 48 s10Check (@treeBlock_merge 448 16 16 s10Check s10Block448 s10Block464) (@treeBlock_merge 480 16 32 s10Check s10Block480 (@treeBlock_merge 496 16 16 s10Check s10Block496 s10Block512)))))) (@treeBlock_merge 528 256 260 s10Check (@treeBlock_merge 528 128 128 s10Check (@treeBlock_merge 528 64 64 s10Check (@treeBlock_merge 528 32 32 s10Check (@treeBlock_merge 528 16 16 s10Check s10Block528 s10Block544) (@treeBlock_merge 560 16 16 s10Check s10Block560 s10Block576)) (@treeBlock_merge 592 32 32 s10Check (@treeBlock_merge 592 16 16 s10Check s10Block592 s10Block608) (@treeBlock_merge 624 16 16 s10Check s10Block624 s10Block640))) (@treeBlock_merge 656 64 64 s10Check (@treeBlock_merge 656 32 32 s10Check (@treeBlock_merge 656 16 16 s10Check s10Block656 s10Block672) (@treeBlock_merge 688 16 16 s10Check s10Block688 s10Block704)) (@treeBlock_merge 720 32 32 s10Check (@treeBlock_merge 720 16 16 s10Check s10Block720 s10Block736) (@treeBlock_merge 752 16 16 s10Check s10Block752 s10Block768)))) (@treeBlock_merge 784 128 132 s10Check (@treeBlock_merge 784 64 64 s10Check (@treeBlock_merge 784 32 32 s10Check (@treeBlock_merge 784 16 16 s10Check s10Block784 s10Block800) (@treeBlock_merge 816 16 16 s10Check s10Block816 s10Block832)) (@treeBlock_merge 848 32 32 s10Check (@treeBlock_merge 848 16 16 s10Check s10Block848 s10Block864) (@treeBlock_merge 880 16 16 s10Check s10Block880 s10Block896))) (@treeBlock_merge 912 64 68 s10Check (@treeBlock_merge 912 32 32 s10Check (@treeBlock_merge 912 16 16 s10Check s10Block912 s10Block928) (@treeBlock_merge 944 16 16 s10Check s10Block944 s10Block960)) (@treeBlock_merge 976 32 36 s10Check (@treeBlock_merge 976 16 16 s10Check s10Block976 s10Block992) (@treeBlock_merge 1008 16 20 s10Check s10Block1008 (@treeBlock_merge 1024 16 4 s10Check s10Block1024 s10Block1040)))))))
theorem s10Known : Known s10Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s9Stock) s6Stock) s5Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 11 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s10Known _ s10Roots s10Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s10StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s11Mask : Nat := 0xffffffffffffffff
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [0, 1, 2, 3, 4, 5]
def s11Fact : Nat × List Nat × Nat × Nat := (s11Mask, s11StockWords, 12, s11Goal)
def s11Witnesses := unpackWitnesses s11StockWords [8720, 265220, 527362, 808996, 1057281, 1324090]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 12 := by
  apply essentialLift (witnesses := s11Witnesses) (cut := s10Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s10StockWords) (by decide +kernel)
  · exact s10Stock
  · decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8281821476213932224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  intro t h
  let raw : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
  let goal : BitVec 64 := 0x72eef0c0eeeec0c0
  have root : Lower (fullMask 64) (raw.map BitVec.toNat) goal.toNat 12 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s11Stock
  have size := hcsLower (n := 6) raw goal 12 _ (by decide +kernel) (by decide +kernel) root t h
  exact size

open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [0, 4]⟩, ⟨.not, [7]⟩, ⟨.and, [8, 2]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [1, 11]⟩, ⟨.and, [9, 12]⟩, ⟨.and, [1, 11]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 10]⟩, ⟨.or, [16, 13]⟩], 17⟩
end PEqualNP.Outside.V_meta_127357__k12_aux

open PEqualNP.Outside.V_meta_127357__k12_aux in
theorem PEqualNP.Outside.V_meta_127357__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8281821476213932224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (8281821476213932224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  exact ⟨⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩, lower⟩
