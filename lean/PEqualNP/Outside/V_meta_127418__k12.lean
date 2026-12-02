import PEqualNP.Defs

-- SPDX-License-Identifier: Apache-2.0
-- Generic checker adapted from public proof V_meta_125790__k9 in pequalnp-proofs.
-- Instance data and circuit generated independently.

namespace PEqualNP.Outside.V_meta_127418__k12_aux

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
def sGoal : Nat := 0xff70cc4077ff47cf

def s0Mask : Nat := 0xaaaa
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [1, 2, 3]
def s0Fact : Nat × List Nat × Nat × Nat := (s0Mask, s0StockWords, 5, s0Goal)
def s0Witnesses := unpackWitnesses s0StockWords [3589, 262661, 525835]
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s0Sample : Nat × Nat := (0xe0d0382c060500814120d0482c0e050182c0e0f, 9)
def s0Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x12c914701472c9 0x3c71493c3141 0x0 1 1 (fun i t =>
  (dagLookupFast 0xd1 0x7cad6a874007 4 3 5 1 2 3) (i - 0) t)
def s0Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s0Tags := dagTraceTags s0Mask 9 (dagTagBases s0StockWords 0x630bc7 0x66eea8b 9) 4 s0Data
def s0States := dagTrace s0Mask s0StockWords 4 s0Data
def s0Active : Nat → Nat := fun i => unpack 0x0 1 i
def s0Check := dagGuidedNode s0Mask s0Goal 1 s0Chart s0Cuts s0States s0Links s0Active s0Sample s0Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 1 s0States #[] (dagActualLinks s0Links) 0) s0StockWords 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block0 : treeBlock 0 1 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Blocks : treeBlock 0 1 s0Check = true := s0Block0
theorem s0Known : Known s0Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Stock : Lower s0Mask s0StockWords s0Goal 5 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s0Known _ s0Roots s0Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s0StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s1Mask : Nat := 0xa0a00000a0a0
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [1, 3, 5]
def s1Fact : Nat × List Nat × Nat × Nat := (s1Mask, s1StockWords, 5, s1Goal)
def s1Witnesses := unpackWitnesses s1StockWords [3589, 265743, 527911]
def s1Cuts : List (Nat × List Nat × Nat × Nat) := []
def s1Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s1Sample : Nat × Nat := (0x178b40e271789c5e0f038140e0f, 6)
def s1Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x3ef9c709c73ef29c73ef 0x0 0x0 2 1 (fun i t =>
  (dagLookupFast 0xd1 0x1b8ad4520d0007 4 3 5 2 2 3) (i - 0) t)
def s1Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s1Tags := dagTraceTags s1Mask 6 (dagTagBases s1StockWords 0x2cb3f 0x3895d 6) 4 s1Data
def s1States := dagTrace s1Mask s1StockWords 4 s1Data
def s1Active : Nat → Nat := fun i => unpack 0x0 1 i
def s1Check := dagGuidedNode s1Mask s1Goal 1 s1Chart s1Cuts s1States s1Links s1Active s1Sample s1Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Roots : dagCheckRoots s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) s1Witnesses (dagRef 1 s1States #[] (dagActualLinks s1Links) 0) s1StockWords 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block0 : treeBlock 0 1 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Blocks : treeBlock 0 1 s1Check = true := s1Block0
theorem s1Known : Known s1Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 5 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s1Known _ s1Roots s1Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s1StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s2Mask : Nat := 0xaa000000aa00
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [1, 2, 5]
def s2Fact : Nat × List Nat × Nat × Nat := (s2Mask, s2StockWords, 5, s2Goal)
def s2Witnesses := unpackWitnesses s2StockWords [4619, 266765, 528937]
def s2Cuts : List (Nat × List Nat × Nat × Nat) := []
def s2Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s2Sample : Nat × Nat := (0x562d1583c1229178b456291582c5e0f04834120b, 9)
def s2Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x2eba4902c9a6b2a492eb 0x0 0x0 2 1 (fun i t =>
  (dagLookupFast 0xd1 0x1b8ba4521d0007 4 3 5 2 2 3) (i - 0) t)
def s2Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s2Tags := dagTraceTags s2Mask 9 (dagTagBases s2StockWords 0x6f049bc 0x5c34c8d 9) 4 s2Data
def s2States := dagTrace s2Mask s2StockWords 4 s2Data
def s2Active : Nat → Nat := fun i => unpack 0x0 1 i
def s2Check := dagGuidedNode s2Mask s2Goal 1 s2Chart s2Cuts s2States s2Links s2Active s2Sample s2Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Roots : dagCheckRoots s2Mask s2Goal s2Chart (dagKnownCloses s2Goal s2Cuts) s2Witnesses (dagRef 1 s2States #[] (dagActualLinks s2Links) 0) s2StockWords 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block0 : treeBlock 0 1 s2Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Blocks : treeBlock 0 1 s2Check = true := s2Block0
theorem s2Known : Known s2Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 5 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s2Known _ s2Roots s2Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s2StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s3Mask : Nat := 0xaaaa0000aaaa
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [1, 2, 3, 5]
def s3Fact : Nat × List Nat × Nat × Nat := (s3Mask, s3StockWords, 8, s3Goal)
def s3Witnesses := unpackWitnesses s3StockWords [3589, 262661, 525835, 786977]
def s3Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s1Fact, s2Fact]
def s3Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s3Sample : Nat × Nat := (0x158940e25038340e0b0189c0229008345e29158845605048845e231782c56271583412050388c060f17834562d1789406051583c5e2d0389c020b0188c12290383c5629008845e270482c5e0f0381456231582c120d0182c0205, 40)
def s3Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x32c914712c914722c91471b492eb1a492eb2b472eb29c73eb03c786b03c986b2a492eb13c916b016b3c902ebb492b492eb13c78eb02eba4939c73eb21472c901472c911472c923c78eb3a492eb02c914739c72eb4a492eb 0x8c32c93c7149b471499c71493c31419c3149b6b2c73492ebb492c3a41147b412c3b492c79c7141 0x137cb5a6655391c25c6c352a18ca43118080200 5 4 (fun i t =>
  (dagLookupFast 0x279336393447162890c47c539a5b8acc8577a81d1d28073e11c18b943b118286ac058001 0x9b66ec54a9dc9c81cd465497522f38a70d94b34e709b6e0d10adde73499405d00b042b80a5017683500730070d94af4e7149a568db8a560d30052d95ac689d19c465518e463460c462918020d90ad1e9379c405c595402f28a1c2149c6a69a155e2978052d99b4569119c46486104629188dcdb6b442b762c929459cd265017d65b591403d00b1029001d603536429749c403f48d400740052d9934629119c466518e463438c462949c60497910c4178a5e217875c29680587158a56115830c0958052d9524468c2a246711964654394464518a536144e431923e40d9028409c426408d0204071019d061016403900d08313b64ad139c4655188cedb32c489411c4c5f211403f28a40171834004a3622b30a52473117c03c50d1a28487c014181020000f 13 5 7 5 2 5) (i - 0) t)
def s3Data : Nat → Nat × Nat := fun i =>
  decodeNode 5 17 0x1258192c9b1004ca83258e02a700938c502038c620580c84044264843182806180a0a03040090b1008020201e0 (i - 0)
def s3Tags := dagTraceTags s3Mask 40 (dagTagBases s3StockWords 0x81de3b055881ff3b15dc7118a98960f9deffad7a 0xcdb499b710370a735cceea477f8965181cc2e9da 40) 7 s3Data
def s3States := dagTrace s3Mask s3StockWords 7 s3Data
def s3Active : Nat → Nat := fun i => unpack 0x7bf92386fd402e7f 3 i
def s3Check := dagGuidedNode s3Mask s3Goal 21 s3Chart s3Cuts s3States s3Links s3Active s3Sample s3Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Roots : dagCheckRoots s3Mask s3Goal s3Chart (dagKnownCloses s3Goal s3Cuts) s3Witnesses (dagRef 21 s3States #[] (dagActualLinks s3Links) 0) s3StockWords 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block0 : treeBlock 0 16 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block16 : treeBlock 16 5 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Blocks : treeBlock 0 21 s3Check = true := (@treeBlock_merge 0 16 5 s3Check s3Block0 s3Block16)
theorem s3Known : Known s3Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s2Stock) s1Stock) s0Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 8 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s3Known _ s3Roots s3Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s3StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s4Mask : Nat := 0xa0a00000a0a0000
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [1, 3, 5]
def s4Fact : Nat × List Nat × Nat × Nat := (s4Mask, s4StockWords, 5, s4Goal)
def s4Witnesses := unpackWitnesses s4StockWords [12827, 271899, 533041]
def s4Cuts : List (Nat × List Nat × Nat × Nat) := []
def s4Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s4Sample : Nat × Nat := (0x72331c86c76331c8c42633088c4761b0c86c261b, 9)
def s4Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x26d3c790c796d31cd36f92cd36fb16d3c79 0x0 0x0 3 1 (fun i t =>
  (dagLookupFast 0xd1 0x671525a92440007 4 3 5 3 2 3) (i - 0) t)
def s4Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s4Tags := dagTraceTags s4Mask 9 (dagTagBases s4StockWords 0x793cc55 0x5e10fd7 9) 4 s4Data
def s4States := dagTrace s4Mask s4StockWords 4 s4Data
def s4Active : Nat → Nat := fun i => unpack 0x0 1 i
def s4Check := dagGuidedNode s4Mask s4Goal 1 s4Chart s4Cuts s4States s4Links s4Active s4Sample s4Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Roots : dagCheckRoots s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) s4Witnesses (dagRef 1 s4States #[] (dagActualLinks s4Links) 0) s4StockWords 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block0 : treeBlock 0 1 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Blocks : treeBlock 0 1 s4Check = true := s4Block0
theorem s4Known : Known s4Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4StockWords s4Goal 5 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s4Known _ s4Roots s4Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s4StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s5Mask : Nat := 0xa0a00000a0a00000
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [1, 3, 5]
def s5Fact : Nat × List Nat × Nat × Nat := (s5Mask, s5StockWords, 5, s5Goal)
def s5Witnesses := unpackWitnesses s5StockWords [14879, 273951, 536119]
def s5Cuts : List (Nat × List Nat × Nat × Nat) := []
def s5Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s5Sample : Nat × Nat := (0x1e8dc7a1f1f8dc2e371f87c6a370e87c2e1f, 8)
def s5Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x7ffdd70dd77ff2dd77ff 0x0 0x0 2 1 (fun i t =>
  (dagLookupFast 0xd1 0x1b8ad4520d0007 4 3 5 2 2 3) (i - 0) t)
def s5Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s5Tags := dagTraceTags s5Mask 8 (dagTagBases s5StockWords 0xecea39 0xb44bff 8) 4 s5Data
def s5States := dagTrace s5Mask s5StockWords 4 s5Data
def s5Active : Nat → Nat := fun i => unpack 0x0 1 i
def s5Check := dagGuidedNode s5Mask s5Goal 1 s5Chart s5Cuts s5States s5Links s5Active s5Sample s5Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Roots : dagCheckRoots s5Mask s5Goal s5Chart (dagKnownCloses s5Goal s5Cuts) s5Witnesses (dagRef 1 s5States #[] (dagActualLinks s5Links) 0) s5StockWords 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Block0 : treeBlock 0 1 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Blocks : treeBlock 0 1 s5Check = true := s5Block0
theorem s5Known : Known s5Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5StockWords s5Goal 5 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s5Known _ s5Roots s5Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s5StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s6Mask : Nat := 0x808080808080808
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [3, 4, 5]
def s6Fact : Nat × List Nat × Nat × Nat := (s6Mask, s6StockWords, 4, s6Goal)
def s6Witnesses := unpackWitnesses s6StockWords [1547, 525859]
def s6Cuts : List (Nat × List Nat × Nat × Nat) := []
def s6Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s6Sample : Nat × Nat := (0x56331586c26330982c76331588c06231d86c560b0986c060b, 11)
def s6Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x2ebcd31cd32eb 0x0 0x0 1 1 (fun i t =>
  (dagLookupFast 0xa82 0x7480395 4 2 4 1 2 2) (i - 0) t)
def s6Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xae (i - 0)
def s6Tags := dagTraceTags s6Mask 11 (dagTagBases s6StockWords 0x19b0e566c 0x15c3a528f 11) 3 s6Data
def s6States := dagTrace s6Mask s6StockWords 3 s6Data
def s6Active : Nat → Nat := fun i => unpack 0x0 1 i
def s6Check := dagGuidedNode s6Mask s6Goal 2 s6Chart s6Cuts s6States s6Links s6Active s6Sample s6Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Roots : dagCheckRoots s6Mask s6Goal s6Chart (dagKnownCloses s6Goal s6Cuts) s6Witnesses (dagRef 2 s6States #[] (dagActualLinks s6Links) 0) s6StockWords 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block0 : treeBlock 0 2 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Blocks : treeBlock 0 2 s6Check = true := s6Block0
theorem s6Known : Known s6Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6StockWords s6Goal 4 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s6Known _ s6Roots s6Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s6StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s7Mask : Nat := 0x8888000088880000
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [2, 3, 5]
def s7Fact : Nat × List Nat × Nat × Nat := (s7Mask, s7StockWords, 4, s7Goal)
def s7Witnesses := unpackWitnesses s7StockWords [271899, 534067]
def s7Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([], [(0x808000008080000, 16), (0x8080000080800000, 4)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7StockWords s7Goal 4 :=
  dagShiftLower (width := 64) s7Move s6Stock (by decide +kernel)

def s8Mask : Nat := 0xaaaa0000aaaa0000
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [1, 2, 3, 5]
def s8Fact : Nat × List Nat × Nat × Nat := (s8Mask, s8StockWords, 8, s8Goal)
def s8Witnesses := unpackWitnesses s8StockWords [12827, 289329, 534043, 795185]
def s8Cuts : List (Nat × List Nat × Nat × Nat) := [s4Fact, s5Fact, s7Fact]
def s8Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s8Sample : Nat × Nat := (0x1c8dc2a1b098dc26311c8cc2e330987c7e331c86c761f1f86c7a371e87c2a311a8cc2a370a87c321f0e86c2e1b098cc76370c8c42e371d8cc7e1f1c8c47e371d86c6a371a8c43a1f0c86c261b0b87c2231, 36)
def s8Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x4c516fb06fbcd74cd76fb27d7dfb3c536fb3dd76f947d7c7917d7c791c797d71c797d30c797d73cd76fb06fbdd717d7dfb3dd76fb27d7c7937d7c794dd76fb 0x7d3df57ffdf5dfb6d9df5c537d9c51df5c59df5c79dd36d97d7df5dd76dd6d1c75cd36dd7d3cf5dd36dddf5c55c75dd7df5c51 0x2016b40c5246811905110e300cc129c8119c420880200400 5 5 (fun i t =>
  (dagLookupFast 0x16a0a67cbbe5830ef787b4bd986b2d4b725052427ac36396a4a4852028093848c84031c208ac060001 0x27d591450ca21210c557054b65cd0ba4808109c426509142290844adf7b6d8d12ad4aa6425908741ccc67911562c40a5625585420438a29621429ae98b9e2e27b696c262f84a261f9c7201a1a2a0070c02458975a655850a4b680b259f807201a804b810423460a801c28052df7b6cac13ad4ea64a5928739cca6770d4e2c20a402500540054b660d108a42dc83684d613144950a15e7729cda697935e3d0810601737d8db5b080b60294695721402f50a4025005d20d00104016c058610b7d0d86b518c512d42a501dce7101b405d08bc6290b7ccda03580c7228407729c57610ca430913e4ed903440a102442714b64ad109c42443d854414b64ec139c50350b64e7131a4ad9230462918742dc4360cd42b106a1125407421c0469013c628b372ad89b524c47a8c4970a1c07489c1c6b013c03c58a141c481020000f 13 5 7 5 2 5) (i - 0) t)
def s8Data : Nat → Nat × Nat := fun i =>
  decodeNode 5 17 0x2abc96864b03871462b0b138588032590326098f058ad8c4ec31408088402432582c383b158989c4c402326118f08020201e0 (i - 0)
def s8Tags := dagTraceTags s8Mask 36 (dagTagBases s8StockWords 0x89fa04fe089f866f98453fb157237601dd86 0xbd170fb6142e8f049ea259c5552effbfddde 36) 7 s8Data
def s8States := dagTrace s8Mask s8StockWords 7 s8Data
def s8Active : Nat → Nat := fun i => unpack 0x5defdfa917bd1553fb 3 i
def s8Check := dagGuidedNode s8Mask s8Goal 24 s8Chart s8Cuts s8States s8Links s8Active s8Sample s8Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Roots : dagCheckRoots s8Mask s8Goal s8Chart (dagKnownCloses s8Goal s8Cuts) s8Witnesses (dagRef 24 s8States #[] (dagActualLinks s8Links) 0) s8StockWords 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Block0 : treeBlock 0 16 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Block16 : treeBlock 16 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Blocks : treeBlock 0 24 s8Check = true := (@treeBlock_merge 0 16 8 s8Check s8Block0 s8Block16)
theorem s8Known : Known s8Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s7Stock) s5Stock) s4Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8StockWords s8Goal 8 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s8Known _ s8Roots s8Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s8StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s9Mask : Nat := 0xa000a000a000a00
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [1, 4, 5]
def s9Fact : Nat × List Nat × Nat × Nat := (s9Mask, s9StockWords, 5, s9Goal)
def s9Witnesses := unpackWitnesses s9StockWords [4619, 291369, 528937]
def s9Cuts : List (Nat × List Nat × Nat × Nat) := []
def s9Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s9Sample : Nat × Nat := (0x1c86c561b0c82c120b1d86c72291582c1229158a4321b, 10)
def s9Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x2eba492a592eb2a492eb 0x0 0x0 2 1 (fun i t =>
  (dagLookupFast 0xd1 0x1b8b64521d0007 4 3 5 2 2 3) (i - 0) t)
def s9Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s9Tags := dagTraceTags s9Mask 10 (dagTagBases s9StockWords 0x33aac52a 0x16c87e9 10) 4 s9Data
def s9States := dagTrace s9Mask s9StockWords 4 s9Data
def s9Active : Nat → Nat := fun i => unpack 0x0 1 i
def s9Check := dagGuidedNode s9Mask s9Goal 1 s9Chart s9Cuts s9States s9Links s9Active s9Sample s9Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Roots : dagCheckRoots s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) s9Witnesses (dagRef 1 s9States #[] (dagActualLinks s9Links) 0) s9StockWords 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block0 : treeBlock 0 1 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Blocks : treeBlock 0 1 s9Check = true := s9Block0
theorem s9Known : Known s9Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 5 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s9Known _ s9Roots s9Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s9StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s10Mask : Nat := 0xa0a00000a0a
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [1, 3, 5]
def s10Fact : Nat × List Nat × Nat × Nat := (s10Mask, s10StockWords, 5, s10Goal)
def s10Witnesses := unpackWitnesses s10StockWords [4619, 263691, 524833]
def s10Cuts : List (Nat × List Nat × Nat × Nat) := []
def s10Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s10Sample : Nat × Nat := (0x158845629048a4120b0188c02211588c020b1582c060b, 10)
def s10Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x1a492eb02eba492a492eb 0x0 0x0 2 1 (fun i t =>
  (dagLookupFast 0x3a381 0xaa602f11484418890007 6 3 5 2 2 3) (i - 0) t)
def s10Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 5 0x32e (i - 0)
def s10Tags := dagTraceTags s10Mask 10 (dagTagBases s10StockWords 0x30af2b2b 0x3b871c6f 10) 4 s10Data
def s10States := dagTrace s10Mask s10StockWords 4 s10Data
def s10Active : Nat → Nat := fun i => unpack 0x0 1 i
def s10Check := dagGuidedNode s10Mask s10Goal 2 s10Chart s10Cuts s10States s10Links s10Active s10Sample s10Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Roots : dagCheckRoots s10Mask s10Goal s10Chart (dagKnownCloses s10Goal s10Cuts) s10Witnesses (dagRef 2 s10States #[] (dagActualLinks s10Links) 0) s10StockWords 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block0 : treeBlock 0 2 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Blocks : treeBlock 0 2 s10Check = true := s10Block0
theorem s10Known : Known s10Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 5 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s10Known _ s10Roots s10Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s10StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s11Mask : Nat := 0xa0a0a0a0a0a0a0a
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [1, 3, 4, 5]
def s11Fact : Nat × List Nat × Nat × Nat := (s11Mask, s11StockWords, 7, s11Goal)
def s11Witnesses := unpackWitnesses s11StockWords [4619, 263691, 553513, 786977]
def s11Cuts : List (Nat × List Nat × Nat × Nat) := [s9Fact, s4Fact, s10Fact]
def s11Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s11Sample : Nat × Nat := (0x1d82c72331c86c56331586c260b1588c320b0482c2633048a4060b1d8cc7231158a4560b1c8a4761b0c86c261b, 20)
def s11Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x2ebcd326d38eb4cd32eb3cd32eb 0xa492c3 0x0 2 1 (fun i t =>
  (dagLookupFast 0x39381 0x729b71d92568541c000f 6 3 6 2 2 3) (i - 0) t)
def s11Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 13 0x24b201e (i - 0)
def s11Tags := dagTraceTags s11Mask 20 (dagTagBases s11StockWords 0xfa0fce54cffbafe9e5b5 0x526e8784c7adb3fffd97 20) 6 s11Data
def s11States := dagTrace s11Mask s11StockWords 6 s11Data
def s11Active : Nat → Nat := fun i => unpack 0x1f 3 i
def s11Check := dagGuidedNode s11Mask s11Goal 2 s11Chart s11Cuts s11States s11Links s11Active s11Sample s11Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Roots : dagCheckRoots s11Mask s11Goal s11Chart (dagKnownCloses s11Goal s11Cuts) s11Witnesses (dagRef 2 s11States #[] (dagActualLinks s11Links) 0) s11StockWords 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block0 : treeBlock 0 2 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Blocks : treeBlock 0 2 s11Check = true := s11Block0
theorem s11Known : Known s11Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s10Stock) s4Stock) s9Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 7 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s11Known _ s11Roots s11Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s11StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s12Mask : Nat := 0xaaaaaaaaaaaaaaaa
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [1, 2, 3, 4, 5]
def s12Fact : Nat × List Nat × Nat × Nat := (s12Mask, s12StockWords, 11, s12Goal)
def s12Witnesses := unpackWitnesses s12StockWords [3589, 262661, 525835, 797189, 1049121]
def s12Cuts : List (Nat × List Nat × Nat × Nat) := [s3Fact, s8Fact, s11Fact]
def s12Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s12Sample : Nat × Nat := (0x7e231a86c6a0d178cc5e1b0e8c42e310887c121f038c47e311e8c45e050e8dc32230b88c122d018dc7a0b1a83c7a271d89c760f1c82c2a331f82c6a290e8a422231e8cc6a050b82c22210189c060f1e83c762d0a82c220b038dc0e1f018cc6a1f0e81422330486c06210186c7a1b0a88c562515814721f0082c72251c8340e231c884560d018c476231c8dc02311d82c22050382c1221038347a250a86c0e25158845e251788c263700834561f1782c56310987c7e0f1f89c5637178a42a27098c47a0d0b89c2e0f0a8dc2a0f1c88c320f0a89476310988c2e330a8340229178342a1f1a884320d1f8cc5e370c8a47e1b1787c321f0b86c7a371c8cc56331a88c260b1e87c561b1c86c560f0181456270e8b43a0b1a8b402211e8a46a330886c0e271d8dc32311d87c2a310482c722d158b46a270383c06230e83c12050e86c2e370a8145e0f038145e2d1789c320b1582c56231a8dc56290b87c3a1f1f8dc7e1f1d8cc0205098cc761b0182c3a0d1a894321b1c8c47a2d1a8c47229088c412290986c120d, 173)
def s12Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x5dd72ef02efdd707dd15338eb7d737dda6b11492c75a493ef11436dd51492c747d79ef56d38eb01492c712c714907ddb6f23c714947dd14759d72eb12ebc590dd92eb37ddc531dd73ef19472c942c994729472c90dd32eb57dd14762c914718c18431cd32eb42c91470dd76eb4dd77eb5dd77eb0dd73eb32c99475c532eb12eba4913dd1534a593ef1359c755a593ef03dd15312dd15302dd15313498f54dd73ef02ebc534c532eb4cd32eb4cd92eb27dd8eb4a493eb46d38eb27dda6b02c994703efdd71dd92eb07d79eb07d79ef1df53472df534717d7a6b3c7534918f534908f534907d78eb16f5b6f17f5b6f17f534706f5b6f27f5b6f1b6f7f507f5b6f2141c751df5b6f0df5b6f1c7534922d914723dd14703dd14712d914722dd14712dd14702dd14747d79eb37d79eb02c114717ddc531df514727dd94751436dd17dd94727ddc5323c9c552c7534946dd14726dd94706dd94718c314136dd14736dd94716dd94756dd1470dd72eb12dd14103c114302c934712c31411cf514736d9a6b26d9a6b23c914336dd14326dd14322c994716dd14306d9a6b12c994706dd14316d9a6b5c593eb3a492eb4349c7528eb7d76a492eb6dd73ef5cd73eb37d79ef32c714937dd1470c537dd1dd76eb1dd73eb6c512eb09472c94ddd2eb12ebcd303ebdd727d7c6b0c6b7d717d7c6b02ebcd34cd73eb26c714926d38eb03ebc594cd93eb5c593ef0b6f7f507d7a6b17d79ef01473dd01472d911472dd27d79eb5dd73ef6cd72eb09476dd51476dd01436dd02ebc510c7534952c914732c91473349c7557d78eb03472d127c715511572d941572d911472d116d78eb16c9a6b17dda6b07dda6b5c592eb27dd14736d315501556d317c715516d31552dd72eb27d7a6b27c9a6b03492d55a592eb37d315517d315527d315501557d307d315507d38d517c916b07d916b37d9a6b02ebc574c572eb13498eb2b492eb2a492eb02ebc5927d98eb3c592eb4c592eb1dd72eb02ebdd93dd72eb03498f507d996b17d996b13492eb3dd92eb096b7d94dd92eb07d9a6b07ddb6b27d9a6b17d9a6b0349c7506dd14717d79eb5dd73eb4c593eb5cd32eb22c714931477dd31476dd21477dd02c914702ebcd74cd72eb5cd72eb27d79ef36d38eb51472c941472c931472c936d78eb26d78eb1a6b7dd5c512eb4c512eb21472c96cd32eb0a6b6d90a6b7dd3dd73eb1a6b6d94dd73eb02eba493a6b7d918eb7d708eb7d72a6b7d92a6b7c937d786b27d786b03496d54a592eb1c557d337d3c55116b7d90c557d317d3c5527d3c55016b7d917d78eb0a6b7d94a492eb1a6b7d911477dd17dd14712ebdd726dd14711472c922c91471349c7516dd14721476dd11476dd02ebdd701476dd5a492eb2349c754dd72eb47d78eb01472c901477dd37d78eb27d78eb12c91475dd72eb6dd72eb07dd147 0x7d3df5ddd349deb2c99eba79dd37dddf5c557c7153cf9a6bb6f3d7cc11472c11556d9c75a498418c1155ceb2c92c937d6d3df5cd37dd3c11759c115db412c3df5c79a4115d6d3c759c7175df5947cc38413c7155b471417c7151dc71537c79f5cc32d9975c51dc71597d1c756d1c75cf9a49b47155a49347dc7349cf9841cd36dd7c71499c7159dd77dddc71516d3cf58c3155cc32c9cc31413c31551418799c3159dc3151df58413c3175c516dd7c31499c315d7c38f5dc32dd3c71759c715d7c7143349a6b7d7df5349a79b6b2c97d3cf5dd36dda6b2c7c759ffb75c53c758d735d6ff1432ef975c79df5c51dd5149b6b2d3dc71437c71419c7155dc7149dc32c9b6b2d7b75c513c9a799c32d9dc12c97d5149dc32d9b75c57df9a497c31419c3155dc3149dc3141c492c3975c53b6b8c37dd349b49147c55147a49147a492c335d7ff1473ef84115da41157b6f2c7dd51473492c31412fbc411573492d3a492d37d5147c412c3b6f3c73492ebc79a6bb492d3b492ef1412ef975c7fdf9a6f3492ffc79a7fc5516f3492efb492d7a41155c79a6fa492d7a492c73492c7b492c7c41147b6b2c7c79a49b492c3b6b2c3dd51417d5141dc7141 0x3382cc00880355a0a49051441cee0377042a200086a80853f1aa0c0a440600dd5c91c2848010474823e1a9f104cc0664033101a18aa402458aa8f412b84a382460413e3c32014fa40e0033f0420a29063d1a03750196114b012c8033e8e801163006e80374253a1062c2714134120a080d982480a53f52b2114b14a7d1a412280464022f04128909a8048f8eadc0888414384a18070a82840941c2184250482814140035fc12dca40d5230a91f812ee0d002d2a175f4bae05a67029f014dc1afa025304b7175f0b4f60d6104aa208b104a68264583d2ccf96600b36e4106a09850480836c419f010f906f28302851f964f97c7c59782c8041c0208a8125309370483424ca1200243b848b02480b07641a01050016809d407b9f3d801ec580b4016320b400bc004b000c960a9d40ae0295c7e3201101307c46004b80119d41ac82f7404b202571f4003d004b00255cc1ae4023e799f3d1013800be3f04803bc00aee20261011600400eece2c674a2991dc08e7c933e23b3a054d027c813e491f240f8ec7c0b67069f3ad90047c2d6f06b7035b404d8026b011f391a804d202672ea99694dc47ce23e6e98b8100147e0a3e08800d401ac00d541002034cf9a660d241692a0514c28a014680a1f025482000103e05202040114003200050020500eaa8752c3aa99d4f82858cf670b33058f8b400ce003832104b0067c00503a9f9d594eab600640020b2cc16400ca40081f84190947c1000251f128cc2c6416310b18114c000c675623ab09d4c02cc0160016980f8002c664a33042f850c06abcc22c0a2c0417420b84a2c08189296c94584a5a6112b092c20b2140a082c1755cb4625a320498824c0b26614320a18850c18060bf305f2b03554126605300c98014c094660d320118828c40460115406960354c04a40d3e5719ad0c96862b43f029f0a4000a00b052019f80cf80682094125182bd0010000b00570002000026e094001a8821402a9e0d3723a2808f8047a024e0602014088c9a140d0a260503404305a072d2116818b406024b048284c113e94090a0101a440cb4780e490101845082e0a170603240251c1e8c0f450781a18180880054402800450c52040906070100900247e123e0918040001200834204a10080024020d021a1b9dcb0046e0240069f808c0048202000220058fc2c7c16002082824f41278093b0103024200a0c023a069c824e0126e5b360480824d4126809330819040c420600921010c8546c8e5e072e199681c842654070423161045c0e341319098c04cac8a541329099404ca02e4e39261c928e4901e0e0f0709839088c183240181f870fc840a2e0404088c0a41c0832331819838cc88764207201c8f8e47c123c3317098e8cc5c0a2e331a038e0241068363007010e0086c040813190b8b85c602e2e0604030d05c1c2e2e231804820bc5c12080919068c008105a2e0204020b054541a2809130489034441210240e11870783838201f0e0e840703c1a1c0908048406c341218090b0485024240a1019080c0401020040a0e070703030140406090403820080c0c040400018080800040000 9 8 (fun i t =>
  if Nat.blt i 432 then
    if Nat.blt i 192 then
      if Nat.blt i 96 then
        if Nat.blt i 48 then
          (dagLookupFast 0xb965b121acd1a94ea511a482a10e9c5396d6938d8a268610815378a3715d6fc66c4e688f63945f125b10584b53934f124b1048c9464a41d23fc83bd03a46368f329031452dce2913254f24c221cc1dd01b0b1a821690138c0ba0061600570001 0x4058303082c507441171c3d6f4116dc4f6b40469c336740565c0e6402f6240559c51584114f4114b40447c2745405434053bc493ac0639c4136c411f40a1dc4e1c43d1b43c17411134050f4050bc4d0a4050940505c0e0340501c040043383c4c824137941375413714136d40569c4968c0667c4058c404143337c4b3641335413314012d4012941325c072443321c38204331dc4a1c4171b40117c0d1541313c07124330f4010bc030a41301c480043959c4758433574335340d4f40d4b4333f4393b439370293640d3540d31c222f4332543921433134150f43982433804337c413604335c43355433514024d40249439364022f41324402124020e43959c475843357433534294f4394b4333f4393b43937c46364023540231c212f4332543921402134020f43a5840d28439590295843357433534054f4394b4393b43937c46364023540231439214020fc450ec445902c58c4357c4353c434fc434bc4147c404302b3702a36c4335c4331c282dc2829c421d0281cc281bc28170161540d8243674430604135c40258402414023d4023640233402284022740224402234021c402154071240211c3f104020a40208402074020043859c2b584194f4304b4373f4023bc1836c181f4021dc2f1c402134020fc3e0e43683c2b8243579c3d7843075c077440b714306dc3c6c4306943265411614015dc2858c2851c283940137026364012dc072b40129c0d28025264011dc2a1c4011bc0619401174010fc3a0ec390d4010bc3b0a4010940105c0d0340101c020040d824296843364402584024940236402304022f0152e4172c4021c402124020d4020a402084020740d824096840764402584023940236402284022740224402234021c4061a4020e4020d0140c4020a40204402034020040883c2b8240b7940a75405714326d405694016540561c27604015dc385cc2858c2841401370233640135401314012dc3a2cc392b4011dc3b1c4011b40117c0616c0d150131440113c33124010f4010bc010a401010220041783c3782406794067540671c33704066dc076c40669405614175dc3658c3449c283941737c353640635c073440631c33304062d40125401214171dc321cc310ac060340101c000040d5840d414053d40d3640d34405114055901f58c30524194f4314b4043f4023bc2d36c2d1f4021dc2f1cc171a402134020f40559c2b584194f4304bc2e464043f4023bc2d36c2d2fc2d1f4021dc2f1c402134020fc2c0e40883c2b8240b7942e75c29704056940165c276001e5ec2858c284140137c2a36c0d344012d40129c0628c062401d22c0619c2258c224940d37c253640d3540d31c193040d2dc192b42c2542b2140d1d408134150f00d0a40809c26084050140859c225841957428534054f4024b40547c184540237c24364023540231c18304022dc182bc150a40d584184a4093d40936409274091c4091640915409114090a4090040d824197842874402674186040b5c402584024940233402304022f0152e4022b4021240211019104020e4020a4020842a59c25584294f4024b42947c14454283f40b3bc2436c212f4021d40213c23114020fc140a40209c14084020140859c225841957427534054f4024b4053fc183d40237c21364023540231c183040225c1823c130040d5840945409364091c4091940912409114090a4090840d584093d409364091c4091640915424114090a40c074090042659c19584194f4184b42547402434253fc173dc18364021d0151c40213c20114020b0140a40209c1707c120040d5840d494053d40d3640d3040d2c0102a405074055901258c1f524194f4184b4044740243c1836c18274021dc141c4021b40217c1716c171200f10421364202f4212741d234221c4201641d3701036c1e3041c2d41c2941e2541d21c1b1cc1d15c1b0d4200bc1c0a41c0940905c1a0440559c19584194f4184b4044740243c163e00f3cc1836c182fc18274021dc141c4021b40217c171640d5840d4140d3640d2840f154055900d584194f41a4b4043f4023bc1536c131f4021dc141c402134020fc120ec0b03c115901b58c104fc0f4bc0e47c0d43c0e3f0113d01a36016270181d0171cc0d1bc0d1701316c0d1300e110030b00c0040d5840d4e40d4a40d4640d4240d364173440d33005324162c40d27413114080d4120741503414584141c40d82409704136c40468412644023640234402304022c40228402040090240d8240a7441168407644023640233402244021f4021c4061a40219c0a184020d4020a402084020740d824096840c64404604105c402364022c4022840224402204021c40f3640f1c40e590055840c4f40c4b40c4740c434043f40e3b40e1dc0c1c40c1b40c17402134020f40e0bc0b0a40d82409704056c40468402644023640234402304022c4022840212c0a104088300a8240b7940a754057140269c086840865c076440561c04604015dc035c40137c0936401354012dc062c401290072840125c022440121c01200081c4011bc051a006190041840113c00120030d0505904f5804b4f0494b0404703f4302e3f02d3b04d360271f0451d0411c03b1b03a17024130210f0380b0310a0200901c0500b03002013455933c583304f31b4b2f3472eb4324d3f2293b339361ef2330f1d3021c2d21b2c9171dd131a00f2ad0b2720a17d0913c0712f0505101001000001f 16 6 8 10 2 6) (i - 0) t
        else
          (dagLookupFast 0xd186ce4dcb8bca06c592c406c208bf8abe06ba8eb7cbb2d4aed0a42b9ae5959591518c93889080a07a9871e370076c1066d55da558945451510d4bd5441f404f3c503a0934962c61288f264921d21e4e1a5016ce12d011850c9408510315000c 0x412b095d0904a085f4041a6c95c2902ac860584329e92d2d04a385e4640a86808773b8e2021b4042e16c5b380420d82412f0811d1012c202454046c80871010b20215404148082106ac2564a4ac8c8247104852090841b0492dd104b824b6c496d092d91012c2024d0b69880915011b20234404668087101092020a404119d81906ac20d4d41a6c8b08d068e20d1a4a86c94c8d2a0e2551542222950292903a510049ab092d15269b24b2b49a3894065278905810430149382106ac24b4a4968c8247104852090849ab2165610ca7a4c4b0ae9492d1d25a1e75360ac56808773a0e2020b032158f82102ace19584329e8612d0223a02434043b85071010da0217c2e2c8416739ac24a4f494969291d2521a093f420779c8db3811a101dce2389286d250ba02134041e8402c048520201c14001b564362c0694f0ce961891c30a186b360ba5619874320e05c1b0b42e1545801858540a0a6104b60c96411297924aea481c48fb69136921ed04319485320c061178c02e9745c2e12b582048a3bd10569c924372446c470d48d988ed2d1d658398a46d140a62514648280844f101191d22a383606c6b0d0cd1918e303145c620b09c131342423c3c37068520c426f398ddd09bae6973426e39a5bd09b6e636b40ad39459d19b2e4c63c88b191105199be4b364266a84cc51b16a08294264b81c911990e69204663a0dc710b8da0817c222a84c4f03892330f4101684c27038420805cde08139601620e4c370886d98cd73198e2b2dc565398c9726108391d06c398dc6f158b81b15cc6279303c0505e6309cdc0b9a4051cace4758466ae8cd4d06a7a0d4b4667e8e4ed1c9be5c364846a834c71117a3325472428cc4d0a87e445909cb190d5f21a9e434fc86979051f2021e6b370866d90cd72198e282dc5053908741a8e6361bc502e0685519c121374426e681d8109afa3358466828ccd90392213234663882c550389235084040881c0109c184c8240ed381d9d03b2a1961c7abe82d77032da1359cc6b081d2f36256074940e8e81d0d089fa133bc866d90c7d098ee621c40e3681c5d0589a0b0f4261795c290304a0b05c200682c0509ace695840e9e81d2d03a3a07434927e84cef219b6652fc863e84c772b8e2071b40e2e8184d2407e170d42616120292404e6d074900a9200509c1e698240ef39b1e303bba076940eca8458509aee4358c867284cdc239b2072d40e528c0971e11a0a214263b9a471038de071ac0e3212861038ba1113c9e2284c3f1c06a130bcae14818251702e0f03414028cd61199b2132f4664e8cc71048aa47084670481d8119ada3358466828ccd9099a2133309064828ad1993a0724426468cc71140aa0a0841b04829d108b420764404b080905011ca023640466808a10113a02244043e80871030d202154041c808340c862020a404008ce0f264121379cc4f084dd423ba21371426da829a519b2a1361cd4c08cd771c2e66b580568284cd41f19a1331cc45e804b71515a01290464e8cc77250e2171b4022e060550989e3f124661e8042d0084846084020b8181323ac647494726f96cd9211aa0d31c4a5e8ccb51c94a33254724283475068da0d17466268543d1985a39094720a8cc051cace4758466ae8cd4d1527a394b4668e8e50d1c9be5a364846a808c71217a332d472528086d010ba3382426f084dd103b02135c42666808ad0113a331c4042a81c49010420204c96b2111633127e624bc9c8f92d0f311fe4b3b0866c0a89f258e8341cc6a378a85c0b8ae6213c961f8242f1504e2a050840284e0f32416657440ee381dbd03b6e076b40cc38cd7d02aee065b426b39a56103a7a074bcd084810ff139ea133bc866d90c7d098ee621c40e3781c691809a050fcc014818271481a05014270798e0903bca0775cd0e08158509aee4358c867284cdf311b6072c4644a8c8873383a3382426f084dd109b823358426a28cd05199b2132b426508089c1e932331c4042a84c450104233584269c8ccd91993a331c4122a84c45018520908426b398d6103a7a074b40e8f81d19129fa133bc866d90c7d098e83d1c40e37984590109e2c114041f97c290304e1703404039980109c1e638240ef381de103bae077440ee281db503b4e076847ac284d7721ac66551c867284cdf321b20725c0e468048703906061f0783c84c741f0e6611640227818450087e5f0a40c138340d0080a1383cc70481de503bae0768478c284d7721ac643394266f988db309a20125402438181d1cc12396b472b08cd5919a12423346646908591981a33830730484de509bae607040ad28cd971c2e64258c84828ccdf259b65f344025a804a72f1063119cba088cddd19b9a056f472d68e58d1cac239494726c84c91199020f164262480839198265c58052928e4df2d9b20d3541a628e4a51992a392141a3a9105c198b2331342a1e8e4151980a3959cb8b08cd5d19a9a054f472968e50d1c9be5a364046a808c51c94a4417cb22c8e5672dac2294f472968e50d199fa393bcb46d918bd010ea4417cb02c8084d0107a39054660290d6106a4a4336428388382907ac8335841c9e8392d0223a0f4341c7e83cef2c9b6452741e3b96071010da021741c2683c3d01058090a41c03828001bac83658cae9f95d2f26a3e4a43c94760d4d81413e4a1d068398ec6f1d8be4a0f010179581419022088240ade9059106b1a096041abe821610420a053d4546c8d49105102051c40a2a818490288e551040a1481c212083a040040ab3951610ca7a1a4b4087e8f8ef291b6521f47c3b94c711f09a3e0f 16 6 8 9 2 6) (i - 48) t
      else
        if Nat.blt i 144 then
          (dagLookupFast 0x90148f438b5089c685917f987d88789473d36fd06e076b8a66d3640b5f145d085a4b549752c751464c544b054908478646c34507444340113b1439c5390334d12be4284e24ce21cc1fc81c4e190d151010d10f850c0e094b058f01cf00c40003 0x436090d7722dd90d6b211a90d58435590d52435390d4a435150d2c434ac052a4348d081f42045150d43429150843561091c424290d82425c1056c411a102644097d0236408d10230408b102284088d0212408448d10408010d36434c10d2b454350d0a45421055922d61194f52d2d0447221190243410fc7c3d40877821c4086d02171fc5902131e0447100436094b7452dc14b6c52da102644097d025840935024120d010236408b102284089c7e264088d021c408690219408490211df8410200411611b4a55905043646c8d290a46c1d1b004160904744d1bd4b6b41191056341561094541109043d414d9042b220a9291c52c5904114102904084101d04004360909705c1ad025f40961024d408d90230408b102284088d021c424690919440490c11408290207408010d82425e10874415c1026c4097d025840959025240939024a408f502244088f8022408010d58435490d45434b10d2b434291508435616f52424f509364248d091c4246909124244509004216484584655d6e534253d084b414fc7b3d408df8136408d5023120cc102251dc8d0213dc04b80111c0010d5853129093d424d9092b4247109114242909084241d0900436093478531d14c6c4097d0258409450245408d902284089c81264087102194085902114082902084081d0200435611b46424f5091c5b445090a4241d0900435615042424f50936424cd091c424490911424290907424010d82425c1056c411a102644097d0258409347f4c408d90234408c1022f1f8b9022340871021a40865021240845020a4081d020043561045246d19091c4245909121d4410d58424d90930424907422424490d825b1f10970415b10468409910258409347c4c409047b40408d90234408c1022c408a102241cc890212df8416b365a8b16a241d889681c435611b4646cf8753c424bc792e42471091643561043e1d0f10936424c109125a47167125a0291d36478c1662455c54761447c295704484d91f1c594592158475491e46475091e3e474e92136424bd1d2b1d4a9211f1d0791f1c47069091659049090e436090970415b104684099104601cd79025840945024d1e13102411dd010236408d10230408b102284084b7e10435611b3e42471090e4240d0d58424d90928436090968415910460409710258409147144408e47038408d9022c408a1022440881020d02431088323a090b7952dd50271df9c1086ddf5b1056921da101652199105611e97f7f58231348a4c215048240404df0936404d70d34404c48930404b4802c404a47d284049472234044c0612df04404101bc012c77535cd0d6f421ad0858415352a36534c10b2453481051c4406902124143b7b58181350d37194d90d35434c459304b095632143477191cdcc690d134203d0859ded6119575354d094f4212d0237de8d90235408c77530dc8696258531296136584ad611c42459610a584210b824259d19644d58c6a624b1614c4a579251936464ad191c46459190a528214c58581195f45530d94f2f4288d4c1c528454c0a53c110a03160091a00536094c78579dd4d5852d154d36530a14b2715c994d1c408654b1553c486810460294a08436091978535d14c6042d710258409350233408c1022fdd0b9021c440690212408441410408390d58435550d36450d10d2b4a96465584253d294b534fd0b3bde8db773340877141cdc4690213de445020f575615c42568d95a2b17ca95a1c540595a12de0415a0a568210282425bd096c409ac636a435610442565050936424ac5e2a424710916424290908422090470565bd08584153505454a4d94b304d4b14b28414711012414290508c10190d36434c10d1a414355836548295208 16 6 8 8 2 6) (i - 96) t
        else
          (dagLookupFast 0xc8c6c452ba68b78baf22ab8ea2659dd29d03991093d593038f8e8e8489d388c484d07ae87691744973446f116e046a1060675ec65a134fe94c8d489040223c4f32e6300b295b268b1f5d1c8b198c16cb15c414850fd30e850cc70b8506d3001b 0x11458450d9042b450710e0a528010582411d1346f611ad3b644498d045c5d56cbe5a4156109454ed090539414d9042b4a471040a410210583e820b0474445c78f6f445b79e6b411a7006741597046441577495cc0d6d05592fd61114f4452d0447c11150543410ff9c3d414ef493ae7cdb0423428779d1c4f46d3c174104d0a0f4142cbd0a414270407414150501c9c010d82411a10267408d90228408910220408710215408490200436d1029a44e597095ce2510592406479a9040609016f2edb90163e4589015840539014a405190142404f9013a404d91734404cf9b32404c1162c404a10127218990124408490211c2041010060a098370609ad825840935823640cb112284cc71091a60c65021240c29120344a0f998240de5037540dc5036d409a79468449979163e61630145448df973640cd50331404b5012940c97832444887032044874b91c4586f96194045d0313e0c49120f4042f380a408279508e501d0301e0c010d82435e10d74435c10d6c435610d5643554b154435490d4e435290d492112133236007d8211454350d58424d909004360909784cdd10570609b1025840959025240939024a4089313224087d020e40834b60c43609817c429c1136c429a10258409550246409050236408d10233e00c902284089c832640871021a4086502122ac410d58424d90930436090970421b1056840991025840939024a409190242408d902284089cb326435610d36434c10d2f42164b1584655d0a534253d084b4151d0243408df8236408d50231408b5022940877451c4085f8016c605540584fcd93f284246508824d1dd0a73415bd056c2bda93b644498d08584153509454ed092936428a1051c4146580832de090b81605f508794c9d50271e4dc1806dd0db108692b9a10165e45910159c256101574054d014fca139014b2d129014729d190143c050901372d4d90135e48d0b2332c0c90131ca0c1012dc04b10129260a08527208990d82425a138644dd81025c4096102452a91102392a0e10236408b10228408910220408670a185f5617f4a5f0f97d365f4717e195ec357d0a4240d0d585e8f9091c424390d824d1e11174445b14b6040944ab50408d9022b408a0aa2640871021940839020d408290203435610936424a1091943609348040df1797440961034d40928a848409090241408d90233408ad0228408710219436d135aa42a990a9e40a490a8e44629018640609017b4059ca9664056ca75a40561014d40528ac4840509014101d010136404cd012c404af062a404a101204047f021e40471011a404677c1840459011240439010d200311258448d9092b44871130a504010d824d1e103745e1b10258409450245408d902284089d02204487ca51e40871021940859020d4082902085e20f90824d5e78f785ddd7837442dc5776de39b177694c9950261429777f58c0947023d404df0136404b7832b404a70228404873a20c047d011de3471011be306501174044f02114043f3a0e4042ca40a404270207404150101c18010d82409910460409710236408b1022b408710216408547f1440849020043609765c40961024d409050236408cd02284089c7e2640891021c408690219408290200436d1029a42259059240639058a406190182405bca26e4058f016240561014e405290149285210146405170244404d90134404cf7c32404c1012c404a101271f4990124404490111c18410100436090468449910258409350236408d1022f40871021a408650212c4841020a5d40d0883e2e090b79429d505714c9b50269421950561e1d81015dc0d738a58c05150137c04d90135404c5012dc04b10129c049d011d27c71011be24650117e20590113c0049010f4042f060a404270108c041d0101c04010d82411c1466c409272d48408d90234408c1021c408290203436d105a24ca79029241a39058a45a190182405cd016727599015bc05690158405590152405190142404f9013a404d9011c418690119c1461010d25c317582459c1036c5d561164940915753640cd1163045838090c45a0f8682401e50075401c70070401b7836c401a50261459778558c0127013d458df8436400d78334400c70030400b5012540485161d26c290009c001d0101ccc010d824b5c1046841180965e408d90234408a10224248890219436092d7841580955e40961025640929023e244f10233e00c90212436092d704f9b10258409250245408d90234408c10228400210d5841149091c424690d58424d90934424a10919436096c7c425a1056441181025c409610245259110239254e10236408d1022c408a10224408810219df86174365c4b171245cc71721a435612f4646cf9092f24cb9091c424390d584bd390936424a10919436092d70425a1056441181025c409610251409149244408e49138408d9022c408a10224408810219df8610db452289029a42259059240639058a252210182405bc996e4058c986240561015640539014a405190142404f8903c404cf7c32404ac972a4044b0510 16 6 8 8 2 6) (i - 144) t
    else
      if Nat.blt i 288 then
        if Nat.blt i 240 then
          (dagLookupFast 0xd3cdcbe0c80fbf24ba92b6cfb603b114a7e5a313a0c99d8d97d7954a91118c928b8487518644811576aa730e6b9e67cf5fa15bcf580f544f514c50834f844b1247103ea23a51355430d22c912794225520871b941790135112c20e5204e60013 0x436090978411d11b60408d9022b40881021f40871021140839020a4080d0db440aa905a640a49058e4122901864060901673b999015b40561014d404e90139c04e10136404a101273a49901244048f022240481011c404690119df061011640449010d170310d82425e11374409610241408d91333408a1022740881021f4087102154082102074160f2b82409e72c78411d7077442dc5306d411a5326541185015dca1632839404df0636404b7072b404a50121c0483061f40474ec1c4046d01174044f06114043f010e4042faf0a404250105c340d0101436090a74445a10a64409710236408cd02244087d021c4086902193a061020d16c31020a408210207436091b74409610245408e50236408cd02204087d021c40865020d4082902084081d0d5842471090a436090968431918b6044171025840914e844408e50236408b10228408910220408710c1a408670a18408594a12436d181a640a69819642a49818e42a29018640609016f3a9b901674056d015840555014e40534e94c404f9013a404e70138404d90134404ccce32404c1012c404ace72a40491011f16879010a404210107c08190d82435bd0d63435610d55435190d414b0f50d3645cd10d33370c90d27164990d1c434690d1944c45810d560d9522354871521954835520a54821520754801945851cd9472f51cad471f51c715a1964c395a0d39031470a51c2147076060911684299fae66605610a45604e58136604d1923338cc9112c5d8afad2a64091761f610710a1952c34570c4282977084c01d0d584bd390936424ad091f42471091942435090a424010d8263dd12d70409610251409150239408d902204087ce11e40871021940835020a408210207436090a74445a18d64408d9023340891021f408718e1a40864de1863459020d15831020a408210207631618c1c630290903436090a74445a10c64409610245379110239408d9023340891021f40871020d4082902084081d0f58435050f3643c710e59371610c4f4312d0c474310d8b3f438efac36e007d0e1dc30710c1b4305d02134083d0e0bc2c290c094081502016060ce58242de50a75389d18a714c9b50a69ea9a18165c1d910a6140577ab5837d14b439404df0936404d4e033404c50125ce89101212847d011dcec71011bc1468dd1936c6101174044d010f22434550c4042c460a404273a08c181d0101436090970415b12d684f9910236408d10230408b1022840871020a4081d0203436d102a242279489a62659029241a39058a45a1901824059cd9664056d015840559015240539014a405190142404f9013a404d9011c40457a214400490111c0041010d50a090d6350961135645d490e4e45d29423644c8d421f508711719434550e1150835178335e090679419d50671c15c1066dc1db10669c15a30a6441585175dea563923945cdfa836418d70734418c70530418b70a2ce9ca1012540485171dd7473320a418270507df00d0101436090d6f345b90d63435610d4e435290d46435090d364349d0e114203514074540d0d82425c10e6c411a1146440961024de99310241408d90234408c1022c408a1020043a09886f61d810e5b439610c45420e50e36430b10c2843871050d4302987084101d0d82425a1056441181025c408d9022c408a1022440881021c408350d36434710d15435611b4642471091641564d1584653d114b4251d0543410fd023b40877821c4086d02174084d020f4082fa60a40814d003436090a74445a10c64409610245408e50236408cd02244087d021c40835020a4082102074220cd58242de50a75409c5086d409a77e6842194d36441587046040577965cdfd60d24533d10b239404df0936404d50131404b77c2c404a4ce2840497022440487892040474d41c4043c030d439dd0e73439bd0e6b4159d0f6343d61084143cd90c24438810f1c414550c12438390c0840813a5582c5050f37e90d90e35438c50d2d434a50e2543c850f1d0cc710d17c64550e1343c3d0d0b438251505438050f59e95610e574394d0e4f4392d054743d0d0f37e8cd90e35438c5022d408a50f1dd64710217c60550f82439e10e74431810e5c43d610241438cd0e2f408ad022743c710215430490e0e40821020443d67a4584393d0e4b4a51d0f43438fd0f3be8cdb822743c77581c4085f14154384d0f0f4082d0209408150e0133164cb58c293f0a4bc291f0a43e84ff9b3b328d8b01f32474c81cc286f0a17df04f7c0fe6c2c320adf0145403018050d82411a10460408d9022c408810207436d1029a42259059241629018640609016f319b9015b40561014e405290146404f9013a404cfa2324041f00064220f2b8242de53175c9da10561405772858ca0e50137ca8db062c404950121e20833307502093f684159104604f9713e584f914c2444f8e4af384f8d93e2c4f8a13e244f8810219c286140584fc710582411d365724d1bd116b4119d046430989055841115043a408e5291c52c49040a4101104032200908b44169935a142a75059941658c39441639088dc1e310882415bd04684099f086641591055c4056f9a5a4216105453051108392b8e12936410b10a2844491052041471051a41467a11841459051241439050d21c310882415f18577429cd166f415b13b644498d025c4556d0858415152a3641471051941449050a408213b07 16 6 8 8 2 6) (i - 192) t
        else
          (dagLookupFast 0xc995c29cb82ab296af8ca91aa453a18b9cd393e48e1785a281517fc67a1770a66ccf67d45ee459954fa84b514ac246d044c840d040033c1032672ece2a91278c2606248620cf1d4e1cc21891150e13c5120710080c100ac508c8084204ce0013 0x8360904b42076447ac080d71012c2024540472808d90114202244044080871030d20219c1430800490106a020a4821081c1d06c122d70412d081d9102302035c404b0809147aa2202394046ca94c10116202284044e384990111a02204043881869010ce0a18400248083501052410840e0e8080106da202aa54d4c9226901492078e47b1480e1900c12017b402ce3d19900ada015840e8c8051703a2201424028247901209f2013dd0678804e9009c91d384026ca94c10096201284024e38099009220123d184480481008e2061a402338286100092010d41b688f26901492078e4791480e1900c1201671e6cc8056d00ac2a5564028c80509009f2013a40257a9ca9008ceb41840223808413ac121670400c080d713aac202454ea6c840d1209221620420328584506da205a24053484e5902c92128e4110c8060900b78f26e402c68056100ab2014e402948051900a12013a402678c8c9009589b2a4021d8c831008211a0241b04835dc78bb20d6b41ab08355906a920d4e41a94834b0069524427466468207d068b2a415d7828a08450a86aa482428c885981092e2a4584049aa90d93a94203244ea409d4590a2cebc584209e8412d04a3a14434207e850ef5d9b1082b4283bae871010da0217420268503d0105e0b0a420028220c8c4120b79508ea809c759b82086dcaed8815a45eb420165172c8821775cac1074d1e0982d505009be09364026babcd10098e3b304025a290b1009489f28402421bc4806082010fcac1a804146a021170322c049760904b420564408c0809713b2c2764520c889d8e53b1b276344ec589d8a13b12276204ec389d8693b0ceb5184ec2c9d8493b068630c4036880a85014f2019d2293880a65014320185c07088360902b22596321cc481181012fe9c5e404b88096101229054440472808d90116202284044880881010e2021a404339f861010b202124041a188310ac120d7741ae8835cc88b92176f506c88cd8d06ae2085b41ab083505069b20d1c41a2a854214183a5d584ba82974d92e9a25d1c4ba2a8156488ac2114f422968111d3b21a043f40477ad8db5b0fa761dd70389d86f5a8d276174ec269d83d3b05eb70a4ec129d8175a81a7601405079be0904b8e2c6f404db821b35a359106a412d38159d0132a025dd28b98e16d02ac912584229e8452d0223a46434087f820f5011de943ad266da4c7d010ee2f1c404368085d0109a020f40417acc290104a0205cfc0680805384125974546dea0d7109ada70585448a9c0e5381b2701c542329c0350a85204084120ea720916b420764408c080d71242c2484520888920e5241b2482c490509209124102481c40c3480867050c2481640024a02d10450a059a4b33243a6102c5212864e10ba461140412086f206dc8219d402da295840a9ca05295023281424147c820e9041b206344106634cc904182082c41056434a90b122081f0c23c82029028420507c080c84d6734ac2074f40e9681d1d03a1a043f4267790cdb218fa131dd643881c6d038ba48134901e84c2f2b85206094900a9200509c1e698240ef281dd503b8eb16f40eda8158724b02135dc70b790d6303a2e43394266fac8d9039aa073140e5b81cb10394e07284144a82085098ee571c40e3781c6b038c90b1840e2e8184d0407e7d0d40e1781c290284e4908c4e0e8200506ac20d4e41a948351906a120d3641a68834cc689920d3041a588349c301320d114101a8201d0a81a0d58412388360904b82056c408d080991011b2023440460808b10114202120e2208083501022020321004975614f1d25a1c4b434968492d0525a030be0480a0904b7a096c404d6419a904b3a095c404b683561049ea093a41238824490485209030bc04a7161168e22d0a41104815bd02302705b4526c8d4b105142052040a3881469028c9041840a1a81429020420407411064260905bca0a7540ae28c9b5013490568410ca40d9102b0e0460402bb80571009be09364026a804c500968ee2c402523a8a10092e02244024380481008e9071c4023636468690c8cf184022e318590089e01124021e230342e8622c77414e6815bd4c35a056741ac68a8d9059220a2040a388145502892050840408834dc7d1b20d3541a62834b50694a2c255024283474788e20d1b41a2e22c550409a9d0f410128541505c120967468be86571012de955a458b0845292f24a191c432148640d4e2c22d2f45a3882435168524707536b08e4bd4d8e2990e53414a64010541211784bcee828d90891a0a1c50234a28647f0c24b12422223f4410106a840a49606836090cbc20a74422c082d710119a022f404568089d010e202154042480821010220d3641a5e8a9647d2c2294f48c968a51d0121a0a3f4167680877580e2021b4042fa08550109a020f404128081502c120474ca0e4825bd4535a045f404b6815614ba12043d452388b469020522d0353104a5dc1231b2462c48c0e8356117a320936412388244504852090341ab08bd19048e2961641222824290481a090041b04825e11eba22d68404a23d941011b20223404408087c7a8f2021c52c2c8084501052020341b04a55a1011b296344040e8360902382055c4046c808d101102021940408834d9068b205591e2b08653d4225a044740486814ed010eeb01c404368085d0107a0205d4c0840564802c0ff4f1f8963e11c7ba18c13f176763ec747c8e0f41b1e62e2a44c51078f20b1e014274244c8288a03 16 6 8 9 2 6) (i - 240) t
      else
        if Nat.blt i 336 then
          (dagLookupFast 0x826ac0b21fda0f6627a243c045d1bae4d0706837731b988d85269e93413990c0c60960c92e8796a28b11056882a44149a2a0914fc227621302c958a478d22f35093a80123da99bdc0c9d45b272aea93198911e419c1e4a0c6b04b6020940b15040600b540016 0x40ab3bd96108a7a114b4128e8150d049fa053bdea6dbd08d3b0eef41c4ec37bd0693b0ba76134ec1e9d82ca68527601d6a00975612d1b25a2b4b438968492d0525a074b40080a0904b7a096c404d6535a90a2da0d5857e8496505049ea093641256824710485209074120080a0ca7c120971ce0de809b779366896b29cd4825a772b3a0265d12c681567722c2114f422968251d02a1ef14140a77bb0eb759cef336ce04680877790e2021b4042e8084d0107a020b29814808073f002105858882b0cf5081b20423420388402906002c28257ee0965bd60adac25840a9a85115611b2102c42850838710a08a140a420108401ca5032100042907bc209083ca1075420e3bb5bd0836a0569dd8d1bad9f77ac6e645d2c7a850df771b2103542062814b54094a1025dca48850874b102141d292388202c698521401ce600834df6f1b20d3541a62834b50694a2c255024283477750e20d134101e8342c688520d094100a8a9676f2c2094f452968251d14a1a0a3f4167680877748e202134041e8082f4105202094040a8360904b82056c408c080971011b20234404608089101102020a4040e835610d9f2091c57a1c81567752c2194f508968251d02a1a043f4047680877748e2021b4042e8084d0107a020bd4c1480824a203ee85928eb1b9d3f7025e7047dcc879c0ff731de891d28c39a246f448be8913d121e5142ca1850d20119e008360904bc21074404b080915011b2141f4043880859010aa0211404148081d010020583dc904809e7383c20475dcae882dc52736a026940aca8098502aeee358d127a804df469b2012ddca56804a74493a011dd12388046d008be89154021fa243b4486a010b28214804073e00203585789480cd90491a031c5762aae84501852070041b04a11d1423421464404b0809350122a023640468808cd010fa021c404228082901042020727e0c8080140c1ee482416f2829d7713a20271572da809a540b2a0a61dc0c0a05774b2e6e358d128ba24f5009bee1364026bb84cd0098a012dd1259a24ad008e93e1c40216338290080e89002f8b25ed60bc279754b2da8e5b10ca59f9483b2f26c5088cba0e9711c2d6365a85ca00993d0f2c6165402866808c700dbf05a2dbd06acede5841a9e8352f6e2568b464587eae0ef6d19a0d1dc56388344d4007e990750107b7e0905c0ab77d404e2a01b76bb420159dbab08053d00a5e8a4ad148db64cd008ee281c45507b7a090138a296ddacd0add8554aeedd58d829bb60cd008ee2a1c40227b04450087e970741107a2e0905bca0a75404d3a55a10432e87604026fb04d90096a0129c025180493448ca010b18c14ade0f6e4120b7955cebb6dd10534a8165d14b1a2115009bec136d1049a20650085e880ad10104c4195b2c2b63641256ad8715ac12b26856ab0809355a9b2b22c5680e4d8195a41eda82564f2ac9d55938ab26d404d2ad19767306d958d128aad0df6c1b2b23556462804b50094ece245683a4d4710085ea20a566c68216102a2a2a364044880c81590ca050a482108581102c193382408e3a55bd58b6e836b408c3a557d02aeed55b40ab3a816158a7ab14b4087e814ef6a1ced736d0e46ab8776b0e204135141fb381d0280e2700406b3b4d6120a7a414b4127e80cef691b6d0234063bb44736783a0201c7e009e20f45c120279d2af09ddd741ba20b714eeda80985532ee8a58c027a804df469b20125c02468048744106011f2623c80477008e201134021fa203b0086ece07402038180366c193b82d98f3b2dd700b4eca65264c04e9609c22ec9372726db24b7649493728260484d06462858c40a42b0481d912cb1a0460404be809610122a0236404488088f641120220404388086500092020a4821081c1d048022ca95034a822854c4ea059a41b3244a6109cb28095cd3288164904488bf904251c836374cc628082410de405b94031a2a5840a9ca05293c23208425527ca04e9041b2173441066330c904182162c4104e1b499041220112426239204104072080d06018820210903ec706402088200c97016c482212de401b85bb1a0d59246b08355d06a9a0d4fc569c8352c72a520d47d208c8350f45a122c3f55676834dc8c1b20d351ae68354cc659920d31c5660834b7431620d2911c4e1b0994012a9d2141a2798c454007ec60d50013a641d0a82ec50341002a020f624120b81502fa821e5193aa0271d26e0a01b721b620869d3ed0805974c3220159d84b08055d00a9a014fc509c8052f55a520147cfe8c8050f452120137d726c804d7549a67f3319464804c714182012dd0a58804a73f9386b2650b04829d108b420764422c08d5611aa2a353946a6c81cb101142352446a38818691a8ce0a1846a1a1a8311a85234084680eaa6d1014ca1992405238b24105c72a08d25518866291ac4e8f884170c8061700c222c82414e8ab1cd08b420764422c080d7105ac20b451fe8882ce5059b20b2c4165082c91059020b1c40c3482c67050c20b164002482c34348620d584ae8c824f5049b2092b4123e82471048b25a151c82882445048524a084180e824014e4122d6840ec89258101ae24858490a2921147f22248394906c818b10115e0a2a490508009124102021f2503c92071240d2481655a2a38c5124092ad11d862092039054120478482e88e571052c211514227a3f4f1051b202334225e800ad0894239204063e8287108872840a4220e8440140da20aaa559528464903c72118a4070ca060905338fc66502b6a0561182320a4250282389013b9f20a3dd1c78828e9409b2ab345506649cc908962012bd685481ca14093e0726422488288c9311203204023f80c79420e2061a4143382861188b200124961a19c3106da20baa5034c80a6909cb20a924251c82a2954c320182402de3edb900b1a0155402a28053900a68ec4c402948052704a4201464028ba351100a120141c0280804d90b9a2013319264804c10b16201270cc4c80491008920111044208043900868260c402108041f00832010440207a340906c120d771f4ec835ad06ac2425641aaba915106a92754e41a92195210695a0d2746646aa87d068ca0d155042285435154192382452f28c9d50138e2f70452dbac9b114b4e9d68402cba5d9140b0aa95dd84b1825347ca6609414026f824d9009aea834c1266320c90098e2a304025ba10b10094e09270c84c804950090a0113c12228043f1506a0109d820e804176001a010141b048f9b104b425963404be80d71012c2024540472808d9011a202284044880c81010e2061a40433afc6120892020d40414800210303a020041168816990150aa89d40d2480a4702c82058e4111bafa31004520589c01108161900c29218441104a9db1023420764410c7ac58902302055fc08bc80d71042c205451f088820e5149b2483440858a28a13b922052040a3881869240ce051840024920354c5a2a7a248d2481e3902c520386465048c99c7bb32325b464b08c9391923232424647c8c8e94495e0a2a40233ad0611908ebd10 17 6 8 9 2 6) (i - 288) t
        else
          if Nat.blt i 384 then
            (dagLookupFast 0xe3dedbe0d2e4ce13ca10c592bddfbb0bb557aca3a3a49f129b10965394488e9789558160796071de69a1678862d35e915a5155d2530b4b20469241553cd2394e37c633522ed22d852855245020111bd1175215c6144610110d0c0a4b04d60013 0x20883d170482de6003aa0271d2ae0821b76ab620569e16d1c29910130a085d4026fb04d9009ae013440263804c10096e012cd1250804950090a011d300385fc2b4481a01011b201a1a0ccfc160079c00eb801c4cd386006d332d9801a4c7b418d64c02c3c2574cf2c17e3de126e674db001a99834c006265cc300169892c30e51b249764909961d32838604289a018d8011ac00841e739bba1075ce6e6841c739b7a106dce6d6815a77233a1465de0c7c19637422a1437e066c840d50818a052d5025284097841221421d2c4085074b10e21013dca248503f39872080b1981484027728420805dd0085e960a3a2f03372e66d9ccd73998ee42ddc8539cc977810ebc1d2c2399cc4f78078d50b196159cc278382e7301584b3c11610a2ba145341a9e8352d0a1fac23b5846fbecd90a12ac22141a3ba94710a09a800fe0cb25e963392be7253ce49f9c92f79a3eef43dde6e5c8db391ae7231dc65bb8ca7778e9601ccfe16328290841eff82494d3b959d2532ee563432c39c17d05aef055b420b39cd612525ee54adca929291d2521a113f420779c8db7391a101dd2c389286d250ba0b134161e8402caf8520b01c1400851610a1b2092b42046850712d0aa101141c14824210803a4a00420b39cd612527a4a4b4948e9290d049fa103bce46dc00bf3811a101d2ee389286d250befe16420179c4290104a0205de80680807050021083ce704929e772bc6e577494d29299508b0a105dce4b1b80f5081be71364945a928a77f13a4e2541443b887d080ee961c49437b946b728c976184942fb94550889e89114201fa5835080595d0a41403828010a41f0382420f3a59e1083ae7174420e2841b50134a1465420c3b95810a2ee965cddeb1a2515081ae7133420639c4bd0096e892b40253b849d0a0e95c1c42027b94490a07e960e40216324290084e89084020ba2413822c6de4d5846e56cd90a16ac2294284ab0885068eea41c41a368345d0a09aaa0f42816b08256102a1401584b3c11610a2ba14534129eb092d0a23ac2435846fbe8d90a16ac2294043ba8c71010da0217e06b25cd6338a7e714bde48fbb90f389feee3b2e46c518af5d0e95a1cce227bb83f04858c80adc213b84174b00a105859082b20e5081b209234203884029060021482420d8841ad62b1a4a60420be851610122a103d4286c840d1251221023df844840810a0e24a1242022838290104210072e00c92801082cf02584949e9292d2523a4a434127e840ef809b6f4234203b9c471250defe1a4942e9d84d3b07a100b2d2149d8070500210832df05c01d12538ee56f494dbbf9b372b596e6a420b39cd612527a4a4b49487b950b72a0a093f42077bb4e7391b670234203b9c471250dee51a4942e8084d0107a100b2d01480807050021083ce704929e5253aa4a71dcae1b95bd02b0ef15f420bb9c963731ea1037ce26c928d52518a4a2ddca58928a77294205255724284074b38e2100bce614820274483a1005d2c0682007050021083ce704929e772bc24a75dcae8929c52536a4a69dcad0929950130a105dce4b1c0147449ea1037dfe6c84077388e24a17dca2dbf8550089a010fdc21a8402cb30520101c14008420f39c124a79494ebbf9d12538a4a6d494d3b95a12532ee564404c284177392c6893d4206f9c4d9251aee534dfc66804974491a01214203a594710805e960a40213a241d0082e890340203828010a2c214364b45685071250920e0a4200e928010a4121074420de841b108359696a420b88516d0a2c2c5414207a840e90a1b2092b428389284907052100749400852093833a4a60428b68516102a2a143642068840c10a0e202194282a928490808a0e0a4200e928010a4121078420e8929810a2c210514048a850d908102141f42838808550808a100e41c148401d250021482420e8841c10836214584048a850d90115a4a244283e85071010ca02154942484045070521007494008520908382106c494c0841710a2c2143642068840c125122102042907af209083ca1075420e25a1c108369676c404d2851950830efd60428bba597377ac145454286fae8d9081a9663442062594c10096a01294204bbf0910a10e962040217a6c29008496407428ee851cd06b7ac26b428ceb098d612c2054d5846c840910a1020f1c428328404902872100a42810850137dac6ea4d5846e56cd9069aa0d314285ab08a50a12ac22141a3a0cc71068debc19428268203d0a05e730a58412b08150a00ac259df6b08515d0a29a094f584968511d6121ac237df46c808d50118a142d58452808772c8e2021bd76328520904b3a3563420be8516d0a2c2104a42092850d90c95a141c41c148401d2500210584206cb1c8d080e2100a4180085209083c21077428b0a11150a1b284274204685071010ca14154942484044af082140d41c148401d25002c282428f0851d108302145c584b0809350119a022f42856b089d078e21419404248083908052140842808b196106aaa43365846685071612c95b584129eb092d0a23ac2434287eb08ef7d1b6e9334043b96071010def819404268083d0a05e710a58412b08150a00a1482420de841ad0a31a14584128a840e90a1ca14364085685071250920e0a408108401d25002c282582d6841a10a33ac2584049ab08d908122142041e38808690a0ca021242823be44108052100042904841e1083a2106c494c0851610122a14364044e85071010ca100e4281a8382901042100749400b0a0908302145c584b080935611b2022f42058850ad078e2021a42833bdc61010921411dee208402908002c5584e08ab14d9628e2c51a5882483561049b2092b41238824695d8920d82420d8555a904b421464408c080971012c2024528888808d901181542e40458808a1011220220428b3af1610827a104b4207e850ef5d9b2141ddf0388404d0a07ef70e42904841c1083624a60420b8850d9081a2103049448840810705162592c2b057d3caea594c4729286564fcac1d960362865657074ad0e1411b27c2e55c4cab078d40b0641454c24a903951010a600856093835a0c644b2c681181012fa02584048a808d9011220223d904480881010e24a1240414928210603a0900 16 6 8 9 2 6) (i - 336) t
          else
            (dagLookupFast 0xf917f3d5ee17e992e3d7e2c4dd95dc06d714d118cbd5c9c8c456b92daf67a79fa01e985f92d68dd4861f7d63761d6d246796648c5ba4569455064f964ad3406a3e483897370631572c93222a20081a571905158e1349104c0dca06dc030f000c 0x1cf96345a2a1437e066c840d50818a0d2d41a52840950a10a141de78388406f398ca0d17e722c8404d0a07a0d0b1b814840256882a1001428b3cf961082ba10534209e8412d04a3a14434286fcf4d9081aa10314045a850775d8e2101bce4328085f8d0b2020bd58148516781ac2104f420968251d0a21a103f42877cf4db9d15a141de76388406f388ca0217e302c8404d0a07a020bc1814808250102a100142904841c1083624a60420b8851610122a143642068840c10810210194202c80854d38a20e0a4200e840110a2cf3c584209e8412d04a3a14434207e850ef5d9b1a92b4283bcec71010da0217420268503d0105e0b0a40413bdc1d0a02a1001e2e0083561048e2090a4120eb416745ac2194f422968251d6821a093f5a076808779d0e2021b4042e8084d01059a90a404139c01d0102e9504404023a0010a2c214364125685071070524a00420b3ce5612527a4a4b4948e9290d049fa103be346db408d080ef181c494369285d0109a020f4201669c290100e0a00e36b26b9638ba7f174be2e8fc5d0f4a9ff383b35a6c6a08f9c0e9ac1ce2e37c5c5f0089e010f356166a82b8b8485307c020a6981073808db0041b04835bd06b1a0d5841aaa8353906a6a0d4241a828b0f5069b20d3341a60858b10693a0d1c41a2c8345506852120750206835610d25209364123e8247104872090d4120683609423a28468424c8809610126a02414046c808d10119a02284044e8087d010e202164042a80848d1882020a404089d40cc601281833490482de5053af3774514e28c9b50134a8165414c3a798140aee035cd14b180517009ca0137d826c804d76099a01314025b804b30095a01294024380483008fa011d344388046f448ca0117d102c8044f00092010fc021a8042c230520105c02098040d0080e0100e6d067720b663cf33753aee9cd5c79a36e0169e64cbccd84df307325d374b876d60e4229b63dd926e758db649a9d533d9263b24b4e3961c62b3a63a72c73648d93d19d922e4dc5b64899b31235e226944364878e60b1b415b2404d08073082d16ce9d56797ac21657d8eac8594f43292164fe369dc552906a3a0d4342c7e9d4ed3a9bf233642c4bb1c8d3a90f311fe2039b68550b09e7311e621a8342c6b85216095000a858053ac1f308242d02859f50b3ce857842cebb49d10b38e8570ce4d8809a53ab2a7559e5cb08595f692b21653d0aa48593f8d277144a4028e8050d3a9bf2236e1e39b64550085ea90a4eb07cbe090b3ce847842cebb45d10b38e8470ce2d8809a53ab2a16614eabbcb96360a2a7537e426c858974211a7521d2e3fc38736c0aa1613e2623cb4350085ea80a40212804150b00a7582420d8b258d00302165f4eab0809150b1ea753642068904910b11f2c2242c409d471080ca001242c2285c29010421607400008596795ac2004f400968011d049fa163be546dca48d0b0ee841c40037c58693b09a760f30c14800277f03a7601c0a0085a0cce4171f74400e3a0dbd0036f246cc00d666da90b2ce86584009e8012d0023ee5424127e858ef941ce8536d2a4685877420e2001be2e348084d01079850a40013b941d0100e050040707b1e0920bca4175482d3a0da341b3a0561e4ebe80d77692c6d53d4066fb44d9209ae833448263a0cc12096a052559a4280c77638e2411bd0635a0c64c88c208134061f80c34c20520009dca0e82007038020383d8f04905e741bc24175d06e8905c520b6a4169d06d08098501aeed258e4ca3804f5019bf25364063bb4471208df1216402268043f60869830a40013b941d0080e070042d07a1a09003ca0075e48e8801c700382006dd06d8801a50130a165dd0ab1804f50b1be84364005bc5cb39215a0125c0246804850b0ef091c40037c5c6b000c98b18402268043f00869820a40013b941d0080e05004eb6885a890b4f2169a4212c802290b4327582402ce9d5610b2b216524209c85929001f2163a4ea38ad055000921611c002085c293ac121670420d89d5610b24a02454ea6c840d10b182751c42e14800013ac1f238242cf2859d50b389907031cd8809a53ab2a1661e40c09d57701ae722583008a9d4df909b2163531468620c10096a012942c4b998913a90f092022e388586ca88c9351542c2780048ca88a010bcba14858053ac12036c42cd6b318d3aac2484542c7a9d4d9019a24a2442c409d47125092031142c1c85c290104216072e00c85811092c2123645a5684871098524100406b3b1d6120a7a414b4828e9050d169fa033bda46dc2c8d018eed11c482369045d2409a480f40616648290004a48054900381c013ac121674420de859ad0833acb64568c68597d01ae2145b4eab0b31050b1ea033a4ea6c8b4ad3a8e2411242e1485a0cc9c171f74400e3c5dbd0036f116b400d3b959d0032e8364c00c6645890030ee55f490bbc79738eada1659d0cb08013d0025a004740087a0d0b0020a2d3f42c77c70e7429b70b2342c3ba1071000de831a4002e9204d2407a160b3201492007028021482494c0851611f22a143642068808650808a1083ce704929e5253aa4a71dcae0929b51f30a105dce4b1c28f5081be71364946a928c77296289255124284074c70e6890751203828010a2c214364125685071070524a00420b3c6d612527a4a4b4948e9290d049fa103be346da548d080ef181c494369285d0109a020f42016630292504a0205d9e0880807050021482420f0841d1253021458420a2809150a1b2102b420508089d0811a10204283e85071010aa10114201c838290841f1b82494f3c5de1253aee574494e2929b52534f1768494ca80985082ef1a58e32a3804f5081beff364945bb94ad2514f1728e2e4e62c992512ee52340243b3c83448fa101de30389286d250bf1716e2c2a8044d0087ec10d42016628290080e0a004eb04859c13aac202454ea6c90491010ca161142d07c5609003ca0075400e2801b788b42026142cbbc5163449ea1637e266c800d7891a200314024a804850b0e9881cd120e804075380275584ea6c968ad3a8e2170a4eb04859d101b7a166c42cd6619a90b2e2755859282840e93a9b2092b4ea3885c29094127067424b081515091b203344066084871098521282406f080dd1092c203514048a848d901902121c4042a80c3909852758242ce8859c101b6275584048a9d4d90115a751c42e149d60f88412167942cea859c4c2b82166d308d8809a53ab2e965ce1eb05fd153a9bf0e3642c6a60cd10b18982304025a804a786902751d22e39c30390085e320ae18088360916b823e6c408c080971011b20234404608089101102021c4042a808490108a020a41b04825c102b62055c4046c808d10118202204043880839010520204 16 6 8 9 2 6) (i - 384) t
  else
    if Nat.blt i 624 then
      if Nat.blt i 528 then
        if Nat.blt i 480 then
          (dagLookupFast 0xf020e7e1de66d564d387d08cca59bfabb52aad9eaacba4d89fd49d4a998f97c7948d914d8f09872085c5820f78e5721b6a5f65545f585cca5756558753c74f5244ea424a40c63b56339f324531832dcf24a51fd31ccc13660f110e0408d50023 0x40b07a2e09013ce9578408eba1dd105b8a116d408d28c9950130e956040aba804df469b2012dc0256804a5008ee011c402368045d0087e010ec021a8042cef8520109d120e8041500808ee00d41067ba0b00bc9ec78d0eea7a5d36638f696dd0ed3cd19700b0ed55d3dab0778f7b51b9e836d925a660af6494ec91d3ce39b246f648bec90f38e1c71834f3059e00ad92125001f64828ed011d601b7e0b45b7e8b6741ab3b796106abf5b5541aa68353f45a768b4d4587fda0f5559da0d37eac6c834d77219a0d31db860834b7431668b2b35c54834a57712a9d2141a3a394710689aab0f41a16690295584e99075560bcd80d4080aab83dbf0482e0540bef617c514f28c9d50138aab6d502d3d21a155b2e9864402b3b756100abedd55402a68053faa2768a4d4026fae4d9009aee33340263a28c10096e852cd14566b4a90094a011dd56388042f4505258365da4e94871290ca52114a414948014a2c2473648e6691cad2391a471c4b424a4c44ed082470a4b41091c0124acf675845a9ebb12d16a3aec434147ea04efb31b7652fec657d8c8d568e9d91c55a37bd065568bf641655a27ca4455687aad0b1c614ab407b18028183ec504ba9c57536a0a69502ca82987a3b07375f384bca0577b0ac73745e6e7aa04dfb01b2ea35ec069d7cccec19281314145bd78b3ae95a81294144bd1c93ae919c42250242ba474e90e2ea1bdc432a045f6d8b2ea13e6e22a043d40858e20a50203cdc0155c1ede82514f28c9d50138aab6d502d3cdda155b2e9764502c2aa577ae2e6dd58d829bb0515009bf55364026bb84cd0098ec1304025ba10b360959ac2a40252804976092201214023b824710089ec1124021fb04350085ec10a40213b04236083a010151f07d6e09013caeb75eb4e8a29c7ac38202695d6caba98574aeedd58eb2a3b0517609ea0137d826c804b76095a0129d825075071008dec11940227b044500858e00a40203b040106c128f74404b0809450126a02454046c808cd01102021c40414836d174d328aa25b72484a39544320182402de8059d00ac201563a8a88053900a6a013ac0270804cd00959b42a4023880439008520104e1204b6609423428467380ccb65614226a84455b26cba0d13b19a842c4ec56704a973922921f50838b1c48e7882840a58e1083609492e20258404aa80935011b202244044680871010020d8258ee8825a163b22d96058eb88096101229ca444047a808d901162022b4041480801262c2d93d4986cb648d260e250114340093167abac2194f49e9673d296c9fac73bc2a6c6e48d010ee741c4040268c0106c12c7745b2c080d71012c202454047a6e0f1011b2022c404568082901002a48242cc084971522c2024d4ea7aa90d9210e216005b307d5a0905bca84753a4e8809c54236a846937ed0a1194deb22a85dd72b072534dba2a0137eaa6c804d7a99a75033402427447d008ee3b1c3a024738410087a010b344147342100829cc0341ab0b9929729f2091c4120083609423a2846c508d0a1191011b20234404668087d010e20212394208082901042020350307a2e0905bca0a75e6ee8a29c51936a0269502cbccd910530e9e60502bbccd71009bec1364026bb04cd0098a012dc0259804ad008e9c91c40237a2465008be0116402278044b00889a8104021e8042c750520101c02009e20f45c1202794eeea82dc53bb6a7769464ca84585052ef5458c027a804df469b2012d4025280477008e2011b4022e8042fa98520109c020e804150080e010043707a2e09013cae475ea4e8b91c51936a02695c8ca8298540aee8a58c028b804f5009bf51364026bb04cd0098a011dea0388046f448ca011740227804450087a010b1d21480407008028182414e8829cce1b928163422c08297d40ac20a455026c904910511a02205b23882865000920a0a482108d411088020559e9eb08453d08a5a04474ec86824fd029df4e36e52469d877948e2761be52349d85d3b09a760f4ec16704293b04ef4074ec0a9d80756802df584148ab7cd9711a2dd245c446b7c71718cade0a5ba00b8964e1ac2dd475ba86b74fd051df4d36e8e46b8877a60e2dd1be9634b745d0889ae10f5c416700296e84f4a074140a82807570025d584b46c968ad2d0e25a124b414968216fac2df3650856b7c716e892de0a5b210b660901b7a846c404d6705a904b3a35634eab6b656142252844938090a11056c9b2842b5b238a10296c8420a8338b04845c741b7a116de8ed9805ace2352da69c00ceb699508b0e955f414bbd196d052cf49584229e8452fa3a569e4938490b691d6d21a113f41477ccce7a41b69e234143bcdc716d0dadc17422268283d6d859bf0a5b413b801d0502a0a01d5400a0a09412c2844d4248aa08d9098e2c7124241480c210901a12584246c8b4ad090e2130a4820080d6763ac2414f482969051d20a1a2d3f40677b48db8591a031dda2389046d208ba48134901e80c2cde05200094900a92007038021283d330480de501baa0371406da829a50932e9858e668b80cf5091be97364066a80cc50516a81294243a6f4710b0de96195022e80c4f418960311376208483d4085e070a4240380c0106ac2d94a5087c8247104802d5585aa38a340106c128474508d0b6191011b20234404668087d010e20212372208082901041b8065ae06a060f45c120b79414ebcddd14538a326d404d2a05950530e9e60502bbd1171009bec1364026bb04cd0098a012dc0259804ad008e9b71c40237a2465008be881640227d144b00889b0104021fd103900858df0a40203804013ac121670420d88018101ae275584048a9d4d9081a2163042c409d471080ca021540024858450b8520304400009d6090b382036c420b89d5610122a753642c409d4710b072170a42c0885a0f434120079400ea801c700382006dd06d8801a7003471764404c28597742ac6013d42c6fa10d9001aa0031c0060800b78b96600284024a804850b0e9b51c400268043fa1876010d262186d0290004f1707c020680407028020d82508e8a11a10a32202584049a80914d8a22023640468808cd010fa021c40422808290103a02005a8b0b507146052d3075a6b3d09616927ad24b5a48eb490d049fad33b5a63bd0471690dad21740426b4c2cd8852d209e800e808179f82202011bc00a060f45c120b79414ebcddd10138acd6d404d2a05950530e9e60502bbce173452c60145c027a6c0f1009bec1364026bb04cd0098a012dc0259804ad008e9b21c40237a2465008be881640216374290080e0100 16 6 8 9 2 6) (i - 432) t
        else
          (dagLookupFast 0xbd0dbb86bac3b70fb292af4dabceaa85a78ca645a2ce9f8d9f029b8e9a8497cb9589920e90088c10879281987f887f027d867a0e71636e0d6d4368545fa35a5552604a9f439c41493b1930aa26a81da41894168812510e500c09098a02db000b 0x405824047420f724096f48a6b40967405634045c40558405414043a4291c4040a40d5840936409284091c409154090a40d584091c4090a40d824097843d744025120d50402364022b402284022720c26402204021c402154020e4020a40883d758240b792107520e704026940865cd55c40137d743620b344012d40129c012017f194010b0f20ac010442c774d97340d6f4086b4086342a3640b244d9204051c4051a402124050e4050440d372023640d3540d3140d2942c254c72140d1d0f11ccea1a40d1740d134080f408054f7584844a4f61c4f60a4f60840b82409674196443563207624025b42c584844a45e494191c4190a4190840d584091c45a16409124090a4d9824847845e774d936484274d91c4841a4021920518484154e71248a0d4840a4d90840d82419784d9744846040b5c402334022f402274021c4021a402124020e4020440d3640d3442a59202584094f4294b429434d93f40b3b4021dcb01cce91a40217402134020f4020540d584091c409154090a408824086b429364022448a204051c4021240511200104050e4050040d824196048a5c402364022f4021c402124020e4020040559cea584194f4d94b4093f1f63e4053b4021dce91c402134020f1ca0e402010710040d824f5604055c4023640224402204021c4020020959208582064f2044b1f5471f3431ff3b2031d2011c1df1b1c9171fe0f1070b0f00a1fd081fc05415824056445963404604025f402364022c4022440223cc822402204021c4021940216402124020a402084020740559d4f584114f4114b40447476434053bd733a4761dd291c4761bd291a4761747613d29124760f4760b1f80a47609cf40747605d7204476011060045d584f34245a1c45a1a45a1245a0a45a081f706458364520a4095845742409411f74040d364570a402824096f4096c4026b1f86a4025b40d5840442459414091c4091a4090a409081f606402831fa8240971c956f4026dd3a6cc016b1f96a40969c95674026540559c8b584114f4114b40447446434053bc873ad70394021dd3a1c4021b4021740213c95124020f4020b1f50a40209c700740205c9504402011050040882404704596f4085b42936484304352c484284051c405124050a405084050349c5842d1c42d0a40559d71584f24f4114b42d474054342d3f4481dd581c4481b44817448134480f4480b1f20a44809c700744805448011040040883ccd8240a7940a7540571cd56f4086d40569c8768d706748137cd6364a6354f1314052d48129d332840a25d462448121d33204081d1f31c4081bce6194081740813cd512cd5111f1104080f4080b1030a40801ca00022859227582244f21f4b21847217431f43f1f03b21e1d21c1c2121b211171de131c80f20a0b1fb0a17e091420713805102010ef00cdf82c8b6740d59cde5840d4fcc74d40d4b40d3fcc73d4083bccd3940d37cde3640d3540d3140d29c8b28c8b2742c254f02140d1dd561c40d1bce41940d174081349d0f40d0bc2b0a40d09408054050140883cdf8240281d6f804057dcd27c40b7947875405714326d402694086540159d6c584014fcd24d4014b40137c8a36401354013140129d5428c8a274011dcb91c4011bce319401174010bc280a40283c8d8240969c83674026540559c8b584194f4774b40447446434093f4053bd6f36c95234021dc951c4021b40217402134020f4020b1e50a40209c70074020540201c2c00412584123642d2b403234121c447154130a409084410040359cc7584414f4414b441474414342d3f4033bcd236d262fd0b234031d1eb1c4411b4411740013ce5114480f4030bcd10a4480944805d630344801c070040383cc78244171c836f4416d44169d6e674416540461d6d5f4035dcd258c873d40337cc73644135c833344131c832f4412dc832cc832b1ea2a4412940425c012340321c031f4031dcd11c4411b441174041340a0fd520d4030b1e40a40009ce5074050540501c070040883cde8240b7947875405714326d402694086540561c04604015dc035cd6c58c8d4540137cc03640135401314012d40129c8d28d512740125c0224c8d234011d1e31c4011bc8d194011740113c83124010f4010bc060a40109c0108c8d0740101c010042a83cde8240279c957842975cd174429714326d4026942965478614a95dc8a58c014540137cc03640135cd1334013140121c0120cc11f4011dd6b1c4011bc891940117401134010f4010b0ec0a40109c010740105c01044010140db4402aa403a64049a405864018240167401584014e1834c4013ac03384013640134401284012740120401194010a40104402824125b40d58409364092b4091c4090a40908412824036f457674b35b412584044541236403334032f4022b41227441244121f4121c41b154130a4040840d82404604125c402584024d40236402304022f40224402234021c4021a4021240211412044020048282403604125c482584024d482364022f4331c4030040d824097840474402584023d402364021c4020e4020d4020040583d5682402791e578404751e47440b714786d40269405654055dcb9581df45401371e336401211e21f4011dd6b1c40117d5316d50154010f4010bcaf0a1e1084010540d82409784047440968402364021f4021c40216402154020a40208 16 6 8 10 2 6) (i - 480) t
      else
        if Nat.blt i 576 then
          (dagLookupFast 0xeadfe9c4e68ddde3da4ed0e6cc13c90cc024bc4fbb83b694ae61a8d6a3d49e569a8f95168f578a547fab76656d646893670661d559a1584552d651854c5543643a64361131532dce2c8527161f5f1b501987135912050e1005e101d001030004 0x4598323f824be794be75da1744be71d286f4be6dda258d7045d9e3d45937da0364be354be314be2d4592940a25481214591dd9f1c4be1bceb194591740813d9d115090f4590b10e0a40801c8b00403585083e4031c4070048282483704a26f5035b482364032c412284131c405124120a4030823d064120341283c9982403794037540371cd46f4036d40569c9468d9e6741237c973640335403314052d4812940325c832441221c03204121d23c1c4161bc96194081740313c8312c0311233104120fc030e4080bc070a41201cc7004128240378403744036c4125843545412364022b435274121f4121c435154130a4350840383cc78244179c837844175c8374441714416dc836c4416944165411614035dcd258d463d40337d25364412dc832b441294a025c01234a021d461f4031dc031c4411b441174a0134a00fd460d4030b23a0a40009ce5074a0054a001c070041282403704036c4035c412584054541236403344033044124403204121c416194051544112403114130a4160444100412824035c4125840545412364033440330403204121c4030e4130a4160440383cc7824417944175441714416dc836c44169c8368c8364405614035dcd258cd53d40337cd13644135c833444131c83304412dc832cc8328405254a8214031d2381c400134080fcd50d2370a40009c0007cd50340801c070048282483704a16f5035b482584054d4124523444482364032c412284131c4120a4030740300412584121c4130a40359cc7584414f4414b44147441435063f4031dcd11c4411b44117505135050f4030b2340a40009ce5075050550501c070041283c9982403794037540371cd46f4036d40569c9468d9d67c9858cd545c033d2333c41237c973640335403314052d4812940325c832441221c03204121d2351c4161bc9619408174080bc070a41201cc700d9c58d714541237d9536403354033149c2d49c2940325412214121dd9a1c4161bc731949c17403134120f49c0bc690a40309408054030141259d9c5840357403534034f4034b42d4741237d9b3640335403314482d448294121dd991c4161bc7219448174480bc430a41259d95584034f4034b42d47412434033f4123bd9b36d582b4121dd981c4161bc711944817403134120f4480bcb20a44809448054030141282403704036c4035c4125844845412364033440330441244032041619448154130a4160441259d9a584034f4034b42d47412434033f4123bd99361f22b4121dd981c4481b44817403134120f4480bc570a448094750540301c8300cc75923158c834fc834bc8347c8343d0b3fc033b230361f123c031d22f1cc831bc8317d9713d970f22e0b22d0ac000905307d970510d0110b0048282483704156f41264482635035b482584054d48241482364032c412284131c4051644115405124120a41204412031920241283c9982403794037540371d946f4036d40569d9368c8b67412654125dc035cc995bd9658ca045c993941237d953640335403314052d4812940325d922441221c03204121d22b1c4161bc73194081740313c83124120fc990d4080bc070a40805ca004d920341201c0300c998324c82c0379c0375c03712486fc036dcd5692406823e6724b581f04523b3dc913724a36c0335c0331cd52dd3229c032523924c91211ba202461d2411cd091b14819cca17c0313236122321122c10c910f10c0b10a0ac990122a0040a79d8b7740a75d497340571ca06f4086dd816b40569c8b6740865ccd6348137d86364a6354f1314052d4812940a25d912448121d33204081d2091c4081bce8194081740813cd5124080f4080b1010a40809c010840805ca004cde3721d36c8b35c8b31c8b2dc8b29d8b25d3621d751d2081cc8b1b14719c8b17ccd13d900f1090b1000ac8b09ccd054f7584114a4f61f4f61c4f60a4f60340a59d8f584114bd474a80047502434113f40a3b5021dd8e1c5021b50217502135020f5020b2070a50209d8d0750205502012260040b83d8c8241969c956740b6541961c955f40b5dd875cd465b2255a40a59d8b584114bc9e4ad89498004740b434113f40a3b40b1dd871c40b1b40b1740b1340b0f40b0b2060a40b09ce70740b0540b010ff0049c5842d1c4471542d0a4090848b59d715842d4f4494b40a4742d3f48b3bd8a2f4481d2231c4481b4481744813c70114480f4480bd580a4480944805d6303448010fe0040d584091c45a114090a4090340459c8b584094f41b4b44b4741b3f4463b4021d2211c4021b40217d291640213c70124020f4020bd3a0a4020940205402012050040a83d498241179c9e78d897780069800654116140a5d40a37d37368002d4dc294112540a21d371f40a1dd331c8001bd321ad35192221840a1741113d8812c01112201040a0fd330d2100b2040a80009ce00740a0540a010fc0048183cde8240b79d877840a75d377448a714326d402694816540a61c9e604a95dccc5c40135cc13340131cc12f4012dc012b40129cc1274011d2031c4011bc89194011740113c01124010f4010b0fb0a40109c010840105c010440d372023640d35cde3340d3140d2d40d2942a2549d2140d1d0fa1c40d1b40d1740d134aa0f4ab0950105d865921d58cd64fd804bd3a47cd643d373fd5c3bd741d2011ccc11b14619cc117cc113cc10fc090b0f90acc109cc105408824a76c4086342a364483440224405204051c4481940512405114050a40208405044085842a364051c500194050a40559d85584ff4f4fe4b4043f4053b4053721a36404354fd3140425405214fd1dd841c4fd1b404134fd0f20f0a40509d830740501c50004058321b82d82742197240471c956f48a6dd356b40461c955f4055dcd55b40559ca0588004f8004bd7f424043f4053bcd53948a1dcd61c48a1bd0b1a4041348a0f20e0a40509d0b07405010f80040883d818240b7980075d7f70446614085d43237d8036d7e2c4322543221d0a11c0107432010f70040d5842f4e40936409274091c4fb194090a4a659d7d584095743d534194f8644b4f847d7c464093f4a63b40237216364022540221d7b204021dd7a1c402134020fd7a0d20d0a40209d7907402010f60040d584131f4091c4090a409034a659c8b584194f4f94b4f8474093f4a63b4021dd3a1c402134020f20c0a40209c950740201214004a683c8b8240279c957843d75d787440b718006d48a69d0b68402614a65dd59512155040137c8d3640125c012340121c0120c011f2131e4011dcc11cd7716401134010fcc10d20b0a40109c0107401010f4004f183c8b8240b794dc75d7668402614f15d40137cc136d77344012540121c8911c0107401010f30048a324022a48a1e40558405364291c4040a 16 6 8 10 2 6) (i - 528) t
        else
          (dagLookupFast 0xf397e92adfa6de45da50d221cd53c59fc2cbbc1bb12cab57a615a0189e479b4c95588f58899781227e4b78d6774672d2700b6b9269c7688563d361895f885c0e54dd4c23422839a230a42c90259c230a1d571b09180c150c12c90b5e045c0011 0x40559db9584194f4774b40447446434093f4053b26b36cc8234021dd3a1c4021b40217402134020f4020b2580a40209cc8074020540201dc10040883cc58240a7940a75405714326d4026940865c486423f6340561c04602705f26a581fa4540137db83640135401314012d4012940125c022426f2326e2240121c01204011d2571c4011b14f194011740113c00124010f4010bc6f0a40109c8308c480740201c950041583cc58240d79c8b7740d75d5b74c8b732637240d71c866f40d6d4085dc8b5cccd5bdc058c8b4540d37cde3640d3540d3140d2d40d2940a254812140d1ddb41c40d1bce41940d174081349d0f40d0b1120a40d09da80740805c8b044050140d58409364091c409194090a415824076c4706b405604025f402584023e4023d26b3c4023a4023640233416244021c40312407114028326a8240979d6f7740275db774c8a732627240971c856f4026d40859dc05840a5740a534054f4464b40843da742da24140237db73640235402314022d402294021dc151c4021bcf319402174020bc930a415824056445963404604025f402584024540236402344022440223cc8224021c40219402124020a402084020740900402832688240969d3a6740265d5d6340559d5b584114f4114b40447446434053bda63ada139db736d3a234021dd3a1c4021bd3a1a40217402134020f4020b2560a40209cf2074020540201c080041458414364092b410234141c45a154101140e0a409084100744a0041059d1b5844a4f44a4b44a4744a434093f4103bd1a36d192fc95234101d2661c44a1b44a17d161644a13ce5114020fccf0e4100bd180a4020940205d290340201c0a0040a83c8b8241179dbf7841175d477441171c9e704116dc836c48a69432654026140a5dc8a58c013d40137cc1364012dcc12b40129d5d2740125c012340121d5d1f4011dc011c4011bc011ac0019265184011740113c01114010fc010d4010b2550a40109c89074010540101cb400dbe58d4f4545d37dbd3645d35d4f3445d3145d2d45d2940a254812145d1ddb61c45d1bcf61945d17408135140f45d0b1110a40d09408054050140859dbe5840a5740a534054f4764b4084347637d4e3647635d4e34476314762d476294761ddb51c4761bcf519476174760bcb60a42a59dbd584294f4764b409474294340a3f4813bd4e36d292b4761d2541c4761bcf41947617476134760fd290d4760bcb80a476094760547601d2900458365131f4521c452114520a452034520045d5845a3645a2b45a2345a1c45a1545a1145a0a45a084f4072600645a0048b59d4f584094f4494b40a47481434093f48b3bd4e36dbc2fd29234761d25f1c47613cf4114760fd720e4760bd290a4760947605d290347601cb500dbb5926358d474fd474bda647d5d43d3a3fdba3b262361f923d5d1d2611cd5d1b25e1ad5d17d5d13d5d0f25a0b2520ad5d0914e07d5d05114011100042a59db9584294f4464b40947429434783f40b3bdb736d3a2b4021ddb31c4021bcf21940217402134020f4020bc2f0a402094020540201cc80040283db88240971c846f4026d40961d3a5f4025dd3a5ccc15b25c5a42a59cde584294f4464b42943da542da04140a3f4813bdb736d3a2b4021ddb31c4021bcf21940217402134020f4020bc2f0a40209402054020145d82404704055c4765847645476364763447620476194760a47604401b4402a14029e4019d25a9c4099a1859840286d098440d824047050b64459634055c4025840245402364023440220402194020a4020440d58409364092b4091c4090a40908415824076c4706b404604025f402584024d40236402244022325822402204021c4021a40312407114750440900402824025b40d584044245941409364092b4091c409124090a4090840d8245a7848474484704036c4025840245402364022b476274021f4021c4021940215402124750d4020a4020845d5845a3645a3345a1c45a1a45a0345a0045d5845a3645a2345a0a45a0040559db6584844f4844b40947405434053bdb5361f82b4761d2541c4761b47617253124760f4760bcb70a25008476054a4825126b4a4584024d4a43640324475204421c4160045d5845c3a45a3645a231f72245a1c4500e45a00402824096f4096c4026b2506a40d584043a4be3940936409231f6224091c4090e409004028325782409711e56f4026d2566c2556b2526a4025d2515b40559db4584844f4844b40543da442d9f414053bc15361f52b4021ddb31c4021b402174020f4020bcb30a24f08402052718326d82c95711ec6fc016d2676c2646b25d6ac956919a67c0165ca05926c58c9e4fc9e4bc8747d7e43cd53b2403a23e39269361f423c011d25b1cc011bc0117c0113c010f2590b24e0ac010914b07c01051130110f00db282ccd6fc996748259db15841257412534084f4ab4b41247cc74648243c99424123f4823b48237dab3647535cf033480314122dcc72cc992b2312a4822941225cd424482214801dc691c41213c03124800fd920d4820bc990a41209c0308cc7074120148283db282412814127d41279dae774127540871da770da26f48259db05841257412534084f4ab4b41247cd24648243c984248237daa3647535cef33480314122dcd22cc982b2302a482294801dc431c4820bd960a48283db18241279dad774127542971da570da06f412614825ddb058cd64dc974548237da93647535cee33429314122dcd12cc972b22f2a4822941225482214291dcb21c429134ab0f4820bd950a41209cd10748205c970341201503824086f4b3674b35f503584b356503364cc334b32b4b0244b3235101c4be124b30a4b3084b3074b38324982daf7c4b0794b0754ca69d286740865dae58cd545cd43d4b337dad364b035cd4344052d511294b0254b3212471c4ca1bd1c194b013cd4114080bcb10a4b301d9400503824b37c4c96f4b35c503584054d4b345503365101c4b30a482b4412a2247a050b9a4599941286dac84482824086f41267482584125640346412424123a475334122b2372a4131c4750e4120a41204c030250f82408775036f50f5850e3645924503235031c4b30040882404684be6740858405454053d429364c728435244c7204050a40500412824836850d6741258405454033d23d3c4123644124403204070a4030048282482584054d4123d4823640324412204331c4030048283dab82412794127540571da470d9f6f4825d2455bdaa581f34d23c4548237da93640535484314122d23a2c482291bd28482214081dc571c244124a40f4820b22b0a24308482052420340583c4882404714116dda66c50c694056550b59da8584834f50b4b4834750b43da736c942350b1dda51c50b1b50b1750b1350b0f50b0bda40a50b09c940750b0550b01d9300470824596f4a267470584593d47036459334a12b4ce244701c40312407114150a4080845907da3064be00 16 6 8 10 2 6) (i - 576) t
    else
      if Nat.blt i 720 then
        if Nat.blt i 672 then
          (dagLookupFast 0xa59746a67a9ccf397171ff6317446e851f02bdf393da6781ae0fdb373470655cc5a97a8ae295b0aaf3954527794c9294a51f522aa3f3277b4e269aad338e60b4b4695e527e04d908e68fef1d92372065489990ea410681080010 0x4128248463412584e24541239412364842b4121c441124130a44f08412584123642d2b403234121c447154130a40908441004828241278412774125c4825b482584d94d482364d92f412204821f4331c44c1a403124d90e412044120329d024030040d824097840374482644025840245205444023640233476304022f1c12e402244751f4021c40216476154020a4020840382441704416f403584e73d4031c4e70d4030a40207403034070041283d9a824037929e78dcd7748469412654125dd99582044541237dc9364782d484291d227412214121d29c1c4841b29b19412171bd1529a124120f2850d4840bc570a27c08475055088240d7740d5540d51508494823d508394393640d3440d2c40d28482164820748203412824036c4036b40967484634125b412584034d4034a412364842b4121c4130a44f084828241278412734825840b4d4823640b2f40324412234331c40b1a402124120e412044030040d82409704036c402584024540236402304022f4022c402274021c4750d4020a4020827b0640d824f074478604125c402584024d4023d4023640233402304022740224402234021c4021a40207412044020041258412364092b409154030e4130a48282403604125c482584024d4123d4022f412284331c4021241211293104120e482832988241279dcb7841275dc974402714826d4826541261297604825d2965cdcc582034d40135d6b3340131d552f48229dc7274011dc4a1c27a1a4a41740113295124010f2940e482052920440d77508735086b48267508635085842a554393642a344122442a204820e4820848204dca582025540d37c5b36279345163140d2d40d29482254aa21508175080f4820b50809508054820150859dca5840957508535084b482475084340237c5a36dc534516314022d4022950817482824127841274403604125c402334022f4331c402124020e2905928f58db34fda94bda943dc93fda93b28e3620133c091d0341c2781adc217d6b13d6b0fda90528d01412824036c4125840245412364022b402274121c4130a45d5845a3645a2b45a1c45a0a40d8241264459634025840245200444023640234402304022f28a2e402284021c4020a4b363412584054541236403344033040319405154030e4130a48283dc8824127941275405714826d2456bdaa581ff4d48237da936405354a8314122528b2448221285204081dc4a1c40813289124820f2420e41201288004128240967475634125840349412364192b4121c4130a482824825848a4d482364922f4331c402124120e4030040d82409704036c40258402454023640228402274021c4020a41282403704036c41258402454022741619402154030e4130a48283dab824127941275402714826d41261286604825d2855cdaa581fe4d48237dc73640135401311d12f4011dc4a1c40113284124a40f1cc0e412012830042c7744c7340d6740863408584054542a3644c2840b2444c204050a4020840504dc658cea4540d372793640d2d40d29d572842c2544d2140d0b00d0a40d094080540859dc6584195744c53409474084340237dc5364022d40229c15284020bc150a4625844f4a46136461234611c4090e4610040b824095f4195c4355b27e5a42c5844f4a45e4941936419234191c4190e4190044c8244f7845e7744c584d93d44c3644f204c71f1cf1e44c1c402114c70d41a0040d58409364090e4090d4090040d824197844c7444f6040b5c40258402454022b4022840227c74264020a402084020727b064020440d5840d4d40d1c40d1942a5927958409474294344c3f40b3bdc536ce92b4020bc140a40209c790740205281592805827d4f27c4b24f3f2443b27f361fd2327a1d2781c1e1131d00f1ce0e06f0100c00475824036f4166b475584c941475364f52b4751c4170a4a482416604d85c4a4364d524475204421c416004128240378403744125840245412364121c402154130a4a483dc4824757947575402714a46d47561276604a45d2425cdc3581fc4d2753d4a437dc236401354013147525274244a4211cc204011dc561c4750109b002a7592a55829f4f2994b24e47241432873b2a3361fb2b2911d28c1c1e01b1cb172820f1150b0310a2770827305402a14029e4019d2689c4029940195415824056445963404604025fc9c5e4025840245402364022440223cc822402204021c40219402124020a4020840207c9406415825157c43e6c4056445963402584024540236402234021c40219402124020a402084020740900415824056445963404604025f4025840245402364021c40219402124020e4020a402084020740900 15 5 8 10 2 5) (i - 624) t
        else
          (dagLookupFast 0xc4b38332eae5bebb0bb584aa36d1789e6533ca53a48ae8c2b0c620f4bfb27c58f3a9dc5b81c6ecad7b1a5532ee64c8c3b17a6aee35ad8a6f931e22bc3e7872d0d67990e2e9c54c49e58fff1d54324456708d00da011cc1b4001b 0x4a583ddc824457944575441714a56ddd668445614a55dddb58dda51d773d4a537dd93644525d12234a521dd7204031ddd81c401134010fdd5074a501c610040373412634125843c4541236445344412440320416194130a4410843c04403832cd8244171c836f4416dc836b49561c955f4035dc035b40359cc7584414f4414bc83494953f4033bc0339cd236d76234031dcd11cdd61a495134dc0fd110743c01c070040d82404604035c402584024540236517344022840224416204021940883c8b8240b795187540271c95704086dc836c402614085dc8a58c013d40137cc13640135c013440131c0030dd52c4012540121c01204011d2cb1cc891a05318c890740101cb400cc7832d182c8379c83752cc68c0161c035d2d0582113dc03372cf362ce34cc925cc921187112ca0711b0103a004b36341258405454033d4123640334441244032041619403114130a4020841604412a9412a5412a2dd2a040d99482954128ec998c482824086f4825841256412424033e4123a4753341223288224331c47516403124080e412032c802db282d756f482592c058dd25640d4f40d4bc99424123f4823bd1033dd42340d1d0391cd3116412134800fdd20348283db282412814127dc9878402714826dc986448259db058c98564014f4014bc9842d0f334011dc421cd2216412b44039a2b998402914a08d40386c0384412824037440373403704035c4125840b45412364033440320416194130a41604412824035c412584035148a45412364162b48a27403204121c492154030e4130a41604412b4403aa403a94039a403864128221067412584034e4e9414033a41236403342c3324012b4122740320c031e416194130a41604482b4412aa412a6412a24128e4038a41286482824016f41256d98544014d4014941242c91404753341223283224331c47516401124010e41203d25025088240d774a455482454823d439364a430482154820d482832c082dc978402714826dc9764412614825ddb058d744dd0e33dc9234011dc4b1cdd116401134010fc9703412824036f4036b41667405634035c412584b3414033a4042b4121c4130a41282403784125848a4541236492274121c40219412154130a4088240470408584054d405454293648a304022c412284051c4050a412832a8822be74403712b96f4036d2bd6b4166918567405652bc63c035c41259dd2584034f4034b404474124324741c033ac983620e2b4121ddc91c4041b48a174050bc600a41258412364092b4121c4130a41282403744036740364402632ba624035c41258412364092b4121c4130a412824036f4125843d45412364022b412274121c48f154130a41282403804037c412584034540342402412b6404033a4022b4121c402154030e4130a412584092b4121c4130a41282403784037441258403512b6504024541236403204121c4030e4130a40d82409704036c4096841264402584024d20c4c4024540236402344021c4020a40d584091c4090a41259d9a584034f4034b4094741243d99362b32b4121dd981c4020bdd30a41283dd282403792b978403752b874403714036d4026941265c98582b75120b4541237292364032d1832b401292b5282b4272b226c03204121dd981c4011b401171d415c030e4010bc5f0a41283c99824037940375c03704056941265dac63c9858cd54541237c97364052d4a82940325c832441221c0320c9619c03114080bc380a40809c010841205c030440301c830041283c99824037940375402694126540361c83604125dc035cc9858c014541237c9136c03344012d40129c0127d0d19c03114010bc5e0a40109c010847505d090440301c830047583d31824167941675402694756541661c00604755dc035cd2258c0145d093d47537dd1364012d4012941625c832447521d0920d0c19d0c11053104010bc320a41601c00002c7832c6822c4792c2752bb7025969246652b05c2c55820a452c1372bf362b1341e62d1d3292af20181191190b0380a2ae04412824037440373403704036b4125840b45412364032b435274121f4121c40b154130a40b08482824127741274403604125f482584d94d482364331c44c1a402124d90e4120440300412824126c4126b483684126341258402454123640334412304121c4120d4130a402084088240d6f4416c408634096040d5f408584054d4053d42a36435244d9204051c4051a4050747504404005036b41264482584054d4123d4823640324412204331c402124750e41279dce7741275d9a7340571db46f4826ddab6b48265dc863dcf582094d4823729036405354d93148229412252ac24482212ab204081d0371c2811a4a417412132aa124080f2a90e482052a804412774127340d6f4826b4823640324412204331c403124050e2a4582084d2983728f36d5635d5631dab29d9a25dab211181d0361c2801adc417d9a13dd00fdab052a60150859dca5840d5740d535084b4823f5083b40d37c5c36dc6345163148225480215080fdcf592a458d9957d9953c154fdaa4bdaa43dcc3728e36cb935cb931daa29cb91d0351c27f1adc317482824127441273403604125f4825840b4d4823640324412234331c40b1a402124350e412044030048582484744f6704846841264435584354d2074c4354543536435344032c402284351c4351227e104350a435084750348282482584024d482364331c402124750e40300412832a282419691e56740b652a1634125d2a05b41259dce584034b29e4adcd4948447412434123bd99362062b4121ddcb1c40b1b40b174120f40b0bc570a27d0847505 15 5 8 10 2 5) (i - 672) t
      else
        if Nat.blt i 768 then
          (dagLookupFast 0x8fc6c685a22c7096082c7bf879edbaede4730fb854db0c8d06066283214188a0be585bae2d22d5abaa8d25050a637d28268d1c42121f080edaa6da532911814cb4324faa256990e747c2c346717e90af404f22239011420774c32a4149306110204008200010 0x412824b36341258405454033d2ff3c41236403344121c403194130a405084410040d8243e6c403644be63409604be5b40258402454023d40236402344022c40328402204021c4411a402194001240211170104020a4020041283dd282403794037540371dec6c405694126524963c985821b453003d41237d9836403352e1344052d4a82940325c662441221c03202a81c4161b1931940313c83122fe114080bc640a408092fd0847505d09044030141283dd282deb7c40379cc77740375cc77341669c866740865ccd63d9c58ca04541237d953640335cc7344052d4ee294032541221dd21c4161bc861940313cc7114080bc690a4030940805ca00440301412824036c4b36340545412364033444124403204121c4161944112403114130a4020841604403832fa8244171d266f4416dd266b40061d1f5f4055ddf25b40359deb584414f4414bd26424043f4033bdaf39d82234031ddf01c4411bd261a4041348a0f2be0a40009d1f0740501c650041283c988240379cd27740375cd27341669c856740865def6341259d9c584035740353cd24a4054741243dae4141237d9b3640335cd2344052d48a29c981c4161bc85194080bc430a40383cc78244179c837844175441714416dc836c4416948a614035dcd258d353d40337cd1364412dde62cdf12b477254a821d5f1f4031dc031c4411bc831ac83192e01847713c01114030fc030d2bd0a40009d11074a801c070041283d9882df07441669c846742965cd66340361cd15f4125dc975b41259d9558cd14a4294741243dad414033f4123bd9b36cd62bdc91c4161bc841940313c970d4290bc620a429094f0054030140882404684035c4085840545408394293648a2840224403204051c51e1a4b219441124480d4050a41604417034050040883ccd8251f7940a754057140569c876840865405614085dc035cdef58cd545cd53d4a837cd6364a8354052d4a829dee2840525c01244a821c03202bc1c4081bded1ad1d1940813c8312d9711191104080bcbe0a408012f500301832fc822f974c83712e76fc836d2f76bc006119a5fcd55d2f45bcc7592fb58c834fc834b2ef42c873fc033b248392f83621823c031d2f61cc831b2df1ac8713d350f2bb0ac000918f071200104000d9682d816741259d9558cc74e49847498434033f4123bc732bc8b19cc7114980bc630a403094800541283d9682403814037dcd278446694126541259d9b58cd24e4324743243c722bc8a194320bc430a41283d9582cd1784466941265403614125dd9b58d8045c712bcc119cd1114320bc620a432094320540383dec82d2674441714416d40061ce55f4a75d40359cc7584414f4414b4973f4033bcd236d7f234031dcd11cc831a4a7134a70fd0b074a701c680040383cc78244179c837844175c8374441714416dc836cc8368446614035dcd258d7e3d40337d253643225c012343221d7e1f4031dc031c432134320fd7e0dce50743201c070040d8242d7040764404604035c40258402454023640224402204021940883c8b8240b794da7540271c95704086dc836cd0b68402614085dc915cc8a58c013d40137cc13640135c013440131c013040125401214011d2ed1cc891a05318c890740101cb400cc7832f282c8379c83752ef70d7e61c035d2f1582173dc03372f0362ee2cd3425d342118d112ec0711f0103f00d9c82deb7bc8b6741259d955840347cc74540d43cd342c8b412da404033fcc73d4123bc993941237d9536ddc3040d2d40d29d5b274032541221dd21c4161bd1b1940313c990d40d0bc630a4030951c054030141283d9c8240381cd2804037dcd27c403794037540371cd270402694126541259c985840347cd24540143cd242c8a412d94041237d9b36ddb304012d40129cdd27c981c4161bd1a194010bc430a40359cd3584414f4414b441474093f4033bcd236cd0234031dcd11c4411b402134020f2ba0a40009ccf0740201c3f0040383d2582d267444161c835f4025dddf5cc015b2e85a40359cc7584414f4414b441474093f4033bcd236c95234031dcd11c4411b402134020f2b90a40009d170740201c070040383cc78244171c836f4416d44169c8368c836743d614035dcd258d783d40337cc7364413544131c832f4412dc832cc832b2e02a43d25c012340321c031f4031dcd11c4411b477134cd0fd5a0d2b80a40009ce5074a601c070040383deb8244181d26804417dd267c441714416d44169d2668402614035d40359d25584413fd263d4013bde23ad59392de38d59234031dde81cdda16401134010fd590d2b70a40009d190740101c650040359d25584414f4414b44147c66464093f4033bcd236de9234031dcd11c4411bdea164020fd3a0d2930a40009cfc0740201c070041283d9582403794037540371d2570402694126540361c66604125dc035cc9858c8d45d253d41237c973640335dd9304012d40129cc1272921c4161bcff1940313c8312d25114010bc640a40109c8d08d25072e40641205c03044030141283d958240379cd17840375cd17440371cd1704026941265403614125dd9b58de851cc14541237c97364032dcd12b40129cd128cc1272d826d981c4161bd181940313cd1114010b03e0a4010940105cc104403014128240374403734b3634125840351448454033d412364032b4032840323403204121c44815403114030e4130a4020840359cc7584414f4414b441474414342d3f4033bcd236d262fd0b234031d29d1c4411b4411740013ce5114480f4030bcd10a4480944805d630344801c0700403832e182d2674441714416dc836cc836b2e06a4416944165de764de66340061d175f4485d40359cc7584414f4414bc834ac8349441474414342d3f4033bcd439cd236d262fd0b234031dd251c44113c83114480fddf0e4030bcd10a4480944805d580344801c070040359de5584414f4414b44147de2464093f4033bd7b234031dde41c402134020fd7b0d2b60a40009de30740201c3f0040383cd38244179ddf7844175ddf74441714416d44169ddf68402614035dcd258de2512de50c883d40337d25364031dcd11cdd716401134010fcc10d2b50a40009ccf0740101c3f0040d824096840764404604035c40258402452144440239402364022c40228402204021c4061a40219400124020d4020a40304413034020051c83c8b8240b7940a7548a7140269c956851c65ddf6440261c956051c5dc035cc8a58c014521344c013d40137cc136401354012dc012c40129c88284012540121c01202b41c4011bd431ac891940113c0012c011118b104010b11e0a401012dc00d9c58cdc4541237d95364033540d2d40d294032541221d9a1c4161bd39194031340d0bc630a4030951c054030141259d9c5840357403534034f409474124341237d9b364022d40229d991c4161bd1a194020bde00a41259d95584034f40947412434033f4123bd9b36d3a2bd981c4161bd1819403134020bde10a40209403014a659cdc584194f4114b4f8474093f4a63b4021dd3a1c402134020f2b30a40209cd007402012d60040d584091c4090a4090340d82409684076443d604035c40258402452d64440239402364022c40228402204021c4061a40219c0a18400124020d41359c63584074f4074b4074743d3f4133bde036de01f4131dde11c4071b4020fdd30a40609c170340201ddf00cd3592da58ddf4fddf4bddf47cd03fdde3b2d9362d723dde1d2d81cddf1bc8813c880f2b20ad43091a6072d5012d400cc7832ea82c83792e778c83752e674c8371c836dc83692df68c0161c035d2e9582e5512123dd25372e336c832519823cc9212dd202db1f2d31ec031d2e21c2ce16cc913cc90f1d50d2b10ac00091890711c0103b00d9c82c8b6741259d9558ddc5640d4740d434033f4123bd152bc8b19cc71140d0bc630a4030951b0541283d9c82403814037dcd270402694126541259ddd58ddb564014740143d142bc8a194010bc430a41283d9582cd1704026941265403614125dddd58cc145d132bcc119cd1114010bc620a4010940105 17 6 8 10 2 6) (i - 720) t
        else
          if Nat.blt i 816 then
            (dagLookupFast 0xa1714ec7e673d292a92a7c7582302b0ea6844c40d55fb2efc067ba9bd61de49aec1972ecb8255ab58cca461b2ae99162c8ab5850d3a61951dcc875e3ef31e158dbd464662d9295754a3224cd322508f088693c305113f10885c314c111e05cb01660039e0007 0x41283d9c8240381cd280cd27f403714036d40a694126541259d9b584034f4034b4784748143d614141237c983640335cd234cd233325324033140a2dc8a2b41229c98274121dd991c4161bc72194b7174810bc430a40383e058244169441654776140a5dd375b40359cc75844147c8345441434113fe043d4033bcd236c9e234031dc031c4411bc831a44117411134030f4030b29e0a40009ce5074ae0540a01c6c0040383d2582441694416545e614ac5dcd258d893d40337c03364412dc832b4412945e25d89234ac214031dc031c4411bc831a44117411134030f4030bdcd0a40009ce5074ac054ac01c070041283c998240379c0378c037740375403714036d40a69412654125dc035cc915bc9858d334541237c973640335403314782d48129d602741221c0320c911f4121d29c1c4161bc96194b71740313c83124120fc910d4810bc690a40309c830848105d330440301c830041282403784037741258484454033d41236484274121c4481941215403114130a4d9084410040383cc782441794417544171c8370c836f481614035dcd258d2651d323d4033732a36441354413140025ce5234ab214031dcd11c477134ab0fd600d4030bc030a4ab09d970740305c03034ab01c070041282403704036c4035c4125848a454033d41236403344033049227403204121c416194b71544112403114130a40208416044410040383cc7824417944175c8374441714416d44169c8368c836448a614035dcd258d2651d353d40337328364413544131c832f40025c00234a821d351f4031dcd11c4411bc831ac8316477134a80fd5f0d2c30a40009c0007ccb034a801c0700d9c58deb51d714541237d9a3640335403314162dc732b49c2940325412214121dd951c49c1b49c17d6715403134120f49c0bc690a403094d0054030141259d9c5840357403534034f42d474124341237e023640335403314162dc722b448294121dd9b1c4481b44817d66154480bc430a40359deb5844157d2656441534414742d3f4033b40337323364412d4412940025e032344821d8a114030bdf00a4480944805d650344801c65004125842d2b4121c447154130a409084128240378403744035c412584035132350448454033d403334032f4162b448274121c4ad154030e4130a4480841604412584033a4121c44715441124130a42d0840d58459414573e409364092b409234091c409154090e45a0d1da0c4090a4090041259d9a584034f4034b42d47412434033f4123be02362232b321234121ddc91c4481b448171d915403134120f4480bc570a44809320084750540301c8300cc75932658c834fc834bc8347c8343d0b3fc033b325363242f222233221d31f1cc831bc8317c001317611d970fc030b3170ad9709d97051d8031270104a0040d8240764404604035c4025840245221444023640228476274022447623402204021c40219400124020d4020a44108407074020040583c8b8240279c957840475c8374411714116d4046943265402614055de015cc8a58c013d2203c4013731d3640135c013340131d5d30c012f1c42e4012dc892cc002b1762a401294011dcc11c4011b40117401134010fc010ed5d0d4010b29b0a40109c89074010540101cb400cc78332f82c837932d7832c77c8369c8365c9e61c035d32e5821f3dc033731636c832dc8329d6925d33211d71fc031d32b1cc831b3291a3271931e18c8317c9e1331c11c030f1ba0d2c20b2990ac000917507ccb051250104900e0082cde6f41257d955541253d955140d4fcde4d40d4bcde494123fd953d4823bdb139482372983647535d033340d314122dcc72c48229412254822140d1dc4c1c40d1bc8b1a40d17c9016412134ab0f48209c990748205d95034120148283e008241281c98804127dd9b7c4127941275402714826d41269cd26848265c986441257d9b5541253ddd514014fc8a4d4014bcdd4948237dcc3647535cef33401314122dcd22c482294011dc6b1c4011bc8a1a40117c8a1641283df98240371cd16f4036d41969c956740b65dff634125dc035cc975b41259d95584034f4034b40a47412434033fc033d4123bc033ac9836d872b4121ddcb1c4161bc961940b17403134120f40b0bc620a40b0940b054030141259d95584034f4034b42d47412434033f4123bd9b36df02fd582b4121ddc91c4161bc711944817403134120f4480b0480a4480944805d63044030141283d9582403714036d40a694126540361dfe604125dc975bd9b58d374541237c973640335cd134cd133317324033140a2dcc12b41229c972740325dfe24cd1234121ddc91c4161bc71194b717403134120f4810b0470a481094f005df3044030140383c03824416ddfe6cc836b44169c83674416541161c955f40a5dd335b40359d25584414fc834d4414bdfe4a44147441434113f4033bcd236c9e234031dcd11c4411b441174771340a0f4030b2970a40009ce5074ae0540a01c6a0041283c998240379c037840375c0373403714036d40a6941265c9858ccc4541237c973640335403314a92d4a929d5c2740325c8324c03234121d2961c4161bc96194a91740313c83124120f4a90bc380a4a909c010841205c030440301d920040383cc782441794417544171c83704416dc836c44169402614035dcd258c013d40337cd1364412dc832c4012540121cc11f4031d40013c00114010fc010d2830a40009d110740101c3f0040883c8b8240b7940a75405714326d40269c956840865c8364402614085dc8a58c013d40137cc136401354013140129c0128cc12740125c012440121cc11f4011d2951c4011bc001a4011740113c89114010fc880e4010bc010a401010220040359dfd584414f4414b44147441434093f4033bdfc36c70234031ddfb1c4411b44117402134020f4030b0a50a400094020540201c3f004f083c908240b7947875df374478714326d402694816547861d69604a05dc035cc8a58c0145c013d40137cc13640135cc133401314012dc012b40129c012840125c0124c01234011d2941c4011bc89194011740113c8312c8911311104010f4010b0260a40101c0200d958331a82c037931878c037531674c0371c036dc0169c9165c036131560c915d3145c3195821e45c03352e233c03312cf2fcc92d1e72bcc9291d6272c11d2911cd091b17419cc917c031331312c910f1240b0450acc90931208cc9053100441279d957741275d957342a71cde6f4826ddb16b41269d956748265db163df758d864d482372903647535d033342a314122d4822941225cd1244822142a1dc4b1c42a1b5211741213cd1124aa0fdfa0e4120b48209c970848205df90430c5821d4d2c03728f36d2f3517333cde31d952ddb129d9525db1211231d0441ccde1bcde17d9513df80fd950bdb109db105d950150859dca584a457d045540d534824f5084b4823f5083b40d37c473640d3540d314822552221508135080fdf75930c58d9b57d9b53db74fdb04bd9b47db043db03728e36d2e3517233cdd31d9b2ddb029cc21d0431ccdd1bcdd1741283c918240371cd16f4036d40a69d3a6748165d606341259d95584034f4034b40a47412434123bcd13ac9739d9b36d372b4121ddc91c4161bc71194b717403134120f4810bc620a481094f00540301c830048283db1824127941275481714826d41269cd168c9767db058d5c4d48237da93647535cee334a9314122d4822941225cd124482214a91dc4b1c4a91b4a917d5c164a913cc1124820fc970e4120bc030a41201d250041283d958240379cd17840375cd174403714026941265403614125dd9b58cc14541237c91364162dc842b40129cc127dc91c4161bd1319c970d4010bc620a4010940105cc10440301c830048283db182c9778402714826d4126948265cd160db058cc14dd2d33c972b4011dc4b1c4011b40117cc11242a83cde82429794327540271d3a704296dcd16c4026942965481614a95dcdd58cc14540137d6b3640135c8434401314012dce12b40129cc12840125401214011dc011c4010bc090a40105cc104cc10340101c010041259d95584034f4034b40947412434033f4123bdf636cf22b4121ddf51c4161bc711940217403134120f4020bc620a402094020540301df40052183cde824f07943275402714ab6d4f0694a965d5c644f061df3604a05dc975ccdd58cc14dcc13d40137d6b3640135ce133401314012dcc12c4012940125cd124ce12330522401214011dc2a1c4011bcc11acc1194010bc010a40101c8d0041283d958240379c037840375cd17440371402694126540361c83604125dc035c40335cd1334012dc012b40129cc12728d1c4161bc961940313c83124010b0420a40109c010840105c010430e5930d582f64f2f04b25b4724a4330a3f3093b30b3621c2b2bf1d28c1c19d1b1711913917308133070f1220b0410a306093040530301403a62faa4403a14039d416914088d412824036c4b36341258405454033d412364033444124403204121c416194411240311c83104130a4050841604412824036c4b363412364033444124403204121c4161944112403112ff104130a4050841604403584b0394031c4411a4030a4410740700 17 6 8 10 2 6) (i - 768) t
          else
            (dagLookupFast 0xcf66c625be9eb565afd6a5a99c2693a28b6183de7f9177617197686560de5b5652644d9348553e68356431ce2a1f284722971d16122c09e10027 0x40383cc78244175c8374d927344171d92704416dd926b4416944165411614035de0c58d913d40337c03364412dc832b4412944125c83234a921e101f4031dd251c4411b441174a9134a90fe120d4030b2ac0a40009d08074a9054a901c070041283c998240379c037740375c0374403714036d40a694126540361c8360c035fc9858d334541237c913640335403314782d481294121d2ab1c4161bc96194b71740313c83124120f4810bc690a48109c010848105d330440301c830040383cc782441794417544169c8368405614035dcd45bcd258cd53d40337cd13644135c833444131c83304412d405254a8214031d44113c83114080fcd50d2880a40009ce50740801c070040383cc7824417944175441714416d40365c0364c036340261c94604035dc035bcd258c013d40337cd13644135441314412dc832c40329c032840125401214031d2aa1c4411bc831a4031740013ce5114010f4030bc030a40101c480041059c735844a4f44a4b44a4744a434043f4103bc7236e11234101dc711c44a1b44a17404135250f4100b0be0a44a094050540501c550040883ccd8240a7940a7540571ca06f4086d40569c8b6740865d926440561c9560c8b5fe0b58ca045ca03d48137dfa364a6354f1314052d4812940a25e102448121d33204081d2a91c4081bce8194081740813c0012ce811347104080f4080b0300a40501c0400cc77933777cc77532f73cc7712fb6fcc76d2f26bca06926c67c996524c6333b5822845d953730e36cc735cc731ca02dd3629cc72534b24c992134a202c71d2a71cc861b17c19ccd17cc71334912c990f12d0b0500acc70934808ccd0534604d9c82d8b6741259c99584034fcc74d4034b40347cc74542c43e084141237d9536403354033142c2d42c29d682741221cc720c991f4121dd9a1c4161bc731942c17403134120f42c0bc630a403094810540301d9200db282d366f48259db15841257412534f04f4ab4b41247cc746c994548237dab3647535cf0334b8314122d4822941225cc724482214ab1dc4c1c4121b4ab174ab13c8b124ab0fd360e4120bc030a41201d2500d9c82ccd6741259d955840357cc75640353cc7524034f408474ee434033f4123b41237c99364032dcc72b48029ccd27dd41c4161bc7319c990d4800bc630a4030948005ccd0440301c8300db282d906f48259db158c995649d4f49d4b4124748243cc73ed3133c992b49d1dc4c1c4121b48017c8612d9c82c8b6741259d955840357403534034fcc74e4124bc994a40d4740d434033f4123b41237d9a3640335cc734412314162dc732b40d2940325412214121dc991c40d0bc630a48005c8b04d920340301c8300e0f58ce84541437d033641035410314052d5242941025414214141de0e1c4101bc731940817410134140f4080be0d0a410094080541001ce500e0a82ccd6fccd5f4ab59df85851c5751b534084f4ab4b481474ab434813fe083e4ab3bd363a48037dd03648035d0733480314802dccd2c4802948025c8624d072333f22480214801dcc61c4801bc8b1ad92194080bca00a408010bf0040379cc77740375cc77340371cc76f40569c8b6741265c996341237d9536403354052d4812940325d922441221c03202a61c4161bc731940313c83124080bc690a40309c830840805ca00433a582274531a3730d362ea352d1311ee2d1dc2934425343212c61d2a51c19f1b17b1913b17342133410f12c0b04f0a3400933e0533d0141281d967f4127dd9c7b41279d9c7741275d967340871dc06f4826ddb26b48259df75841257412534084f4ab4b4123fe0c3e4823bc983a48237dcf3647535d06334803141225cd224482214801dc441c41213cd2124800fe0b0ee005930c58d9c57d9c53cdf4fcdf4bd9c3fdb23bdb2372a436d303517a33cdf31d9c25db221cc41d04e1cd9c13e0a0f33b5933a583355732e532f84f2f14b2694724b433193730b362e9352d0311ed2d1db292c51d2a31c19e1b1791913a1712b0b04d0a41283d95824037940375e0574d2573403714036d40a694126540361c8360d255f33658d8c4541237df93640335403314a92d4a92940325d9224d25234121d2a21c4161bcff194a91740313c83124120f4a90b04c0a4a909c01084a905e090440301c830041283d958240371cc76f4036d42c69c8b6742c65e08634125dc035cc995bd9658d8b4541237d9536403354033142c2d42c2940325cc72341221c03204121ddce1c4161bc731942c17403134120f42c0bc630a403094810540301482824127c4127b403604125f482584033e4123d4823641433403244331c402124350e412833368240371cd26f4036d41969d6f6740b65e076341259d965840353cd252cd2514034f4034b40a474124341237c9836403354033140b2d40b294121dd991c4161bc721940b1740b0bc430a41458414364092b4141c40e0a4100744a0041059d1b5844a4f44a4b44a4744a434093f4103bd1a36c95234101dd181c44a1b44a17402134020f4100b3340a44a0940205ccf0440201c0a004858240a744f668411604035c43558435452264443539435364352c44124402204351c4351950216400124350d4350a43504435034350048183e088240b7940a75d3774800714a06d40a69d8d684816540a61c9e604815dc035ce0758d464522544d463d4a037dff364a0354a0314a02dd462c4a0294a025c83244a021c01204a01d2a11c4a01bd05194a017e06164a013c0012d4611333104a00f4a00b12a0a4a00133200d258333882c83692e767c8365d87611ec5fccc5d3315bcc75933758c834b32d4a32c49c8347c8343c9e3fc033b3353622423c031d3181cc831bc8317ccc13ccc0f2c40b29f0ac000917807ccc051290104b00d9c82d496741259d95584034f4034b4784748143d62414033fd923e4123bc993941237c993640335cc734cc733326324033140a2dc8b2b41229c992740325d9224cc7234121dd9a1c4161bc73194b717403134120f4810bc690a403094810540301 16 6 8 10 2 6) (i - 816) t)
def s12Data : Nat → Nat × Nat := fun i =>
  if Nat.blt i 448 then
    if Nat.blt i 192 then
      if Nat.blt i 64 then
        decodeNode 10 22 0x3330098803c6200f40903c31f008c6c02f440e4c5402c390cb0e03292c0c988032c380cc0383231400bd102f33c0bc0dc0203300b0e02892d0a24b028c380a58802802500a4b02532409407c0292c0880202201b00804c02c3807c1001d02807403c02c380324b00c01c0658840c620030c940c620050c501431a0330e0120350324b01003403c0740cc380340200c00d00bd100300c0258800332600cc7403c38014c700301900c0240200800407c00 (i - 0)
      else
        if Nat.blt i 128 then
          decodeNode 10 22 0x6341f98907e3261bd8d07b3301ec1046f6241e58d0733301ccc60763281d0090740401cc0a46f3341c00c0700081bc06452c3914f0e05392c14ccf06a63714c0706863314d88453c381958805363c18ccdc5333314f0e05e33017ccd85e32914cc7c5363416cc6c53c3815807058632158ca45631a14cc505301214c060520090070e402c3800b0e04e92c00bd104c637008c704a6330098a04893e1180484662100b0e04292c10802442620008cdc02 (i - 64)
        else
          decodeNode 10 22 0xc382f40f0be3142f4108526402ec0fc526202e40f852f442b8060b692c2b98c8ae3242cd8a4aec382c58a0ae63c2bcd08ae0311498c0a79302a8c90aa34029d8c0a803c29c0ac52024294c50a402a149900a163028409c5262027c0985234027407c5231426c07852640240cf090328240cd0950302541309062424ccd0910302440d09001b14bd106f01c2358d46fc3822d8d06f6261bcca0883421bccf86f3311bf0e08362620ccc06f324204ca86f (i - 128)
    else
      if Nat.blt i 320 then
        if Nat.blt i 256 then
          decodeNode 10 22 0x6373c0c70fd01c3f58ccf06213c30e0fa6203c0cdcf03333c24c0f50243d4c7cf031b3c0c54f0c383c4c50f0334148d00ee32b149880ec32a149900e763439ccd0e832839cc9c52f4436c060e462838e4f8db0243858a4db33536ccd0de31d36f0e0dc31c36cc9852340364c7c52f4435cc7852f44339880ce33e338cd4cec38340034d0334338c98ce31d14b0e4c8c383224b0c8621321880c831c149900c631b148c6852648304cf0c233430410c52 (i - 192)
        else
          decodeNode 10 22 0x104fd8813e01b4f404401f444c30e13092c4c0cd5303264c0041366204d4c7530f444cc109300244c40a93000f0040312ef4514bd1052c38148d212a943148091286284980a12693f14a4b452f4448e4b05204848590c5263f148cc11d0304758ac526271480311a62114bd111600d4580311662014a5211434314b0e110c384458f1103421499310d328434cfc5231c42ccf852f4440c0310862040d8f10634240cc710433e40ccd452c393c30e0f0 (i - 256)
      else
        if Nat.blt i 384 then
          decodeNode 10 22 0x3145fc0d57e0130070e53dc384f70e17a92c4f58dd3d6205dcc71766334f58853dc385ca4b1726204f404170f445b98f16e3374f4ccd3d31f4f4c6d3d63c5a59096463e5918a964626590045643154f70e551c385464b1516375440715e63354588551c3856d881510375440cd5101f54406d5163c5518915401354404551009544c513df445318f14c63c534c514c0374f40414a6205240cd3dc3850d8814331550c0454431450c0a53d31450407d3d (i - 320)
        else
          decodeNode 10 22 0x3146fc109a16206ecc51bc01c6ec0f9a101c6e0041b86206dc0d5a16206d0c51b401e685881b03146c40d1b001d6870e1a692c699881a6315698c51a63146a40a5a631469c039a601c687d11a201c68d881a200868406c01f445fb0e17e92c5fbd119b63c66d9097e63e5f98a97e6265f98857e01d6558817ef44640c519233c640c51903425f98818e33e5f8c518c324628c518a32a5f9881883265f98f1866426098f98262a609899823145f98817f (i - 384)
  else
    if Nat.blt i 640 then
      if Nat.blt i 512 then
        decodeNode 10 22 0x337f006dfc0127f003dfc3147c3d11f563c7d58f1f63307dc041f63147d40ddf06207c4c51f201c7c40cdf0029007d11dec3877a509de6207acca1ea93e77a4b1de620778c55de9427864f9e192c784095e1012784c51de31477c0d5de01f007d11a1c38684071da6207658a1d893e6864b1a16296864d1d46216864f9cc025730079cc63273c071cc012730035cc620684071ca620724cd5a132a684ca5a1f446fd8f1bfc3870d8c1bf63c7018c1c0 (i - 448)
      else
        if Nat.blt i 576 then
          decodeNode 10 22 0xf448fcd062a0108f58823c0358a8c523a02a8a9882373148dc07a2a6208ccc52340348cc0762ac388b64b22d6208b4c562d3148b40722a6208ac0222a0330070e5f0c387c00222603c8958ddf062088cc7220620884072206337c1885f0c38875881f0f448664b21a93c864cddf03337c24b21693084c0221402484cc7df031b7c24fe0b93c83d90a0b930830c920c62a82cc55f0c397f30e1fc33c81d8ddfc31c8158cdfc6217f30e2026207f007200 (i - 512)
        else
          decodeNode 10 22 0x92c9e00f27e6379e18ce780109ed88678c389e5882780129cc10a740359d00aa7400f9ccc5001f459381066e0299b80a26ef4493b0e24e0349afd126a92c93bd126863e9398826631c9958f64ec3897a4b25e6209780426062097cc7a5e63c9380f25c62093a5225a3159380a258f4493d8fa4f63d93d8825301e94d8f24f03d93d8f25001293cc524e037007d122ac388aa4b22af449259062a94c91d8862a03d90807a42012908036426208a8d0a2a (i - 576)
    else
      if Nat.blt i 768 then
        if Nat.blt i 704 then
          decodeNode 10 22 0x92caba4fabc63daf0cf6bc642ab8cf2ba942aca4fab2931aca4c2b6326ac8c96b2329accc92b262aab80faae026ab803aae3150040aaa8026aa007aa801aaa003aa8c399cc026a6c389cf0e2a492c9cfd12a033da800f6a06379ce50a9a00ca758829a31da6807a9a6339cfd1292042a480fa9201ea4806a9201ca4c03a926219cf0e68dc38a364b28d009a358827302aa218928a01ea20022880339cc10a8303ea0c07a83008a0c06e73c399e30e278 (i - 640)
        else
          decodeNode 10 22 0x34bfc076fd012bf7d12f4c38bd3d12fa93ebd24b2f463dbd1882f4008bd40f6f4337007d12ecc38bb24b2ec642bb0caaec620bb4046ec333007d12d3c38b4c0f2e8942b4e4fad3931b4c042e492cb4d882d3f44b818f2e0342b4e4c2de026b4c022dc025b4f0e2d492cb51882d4029b50cd2d6009b50022d4024b4cc7c01f44b2b0e2ca92cb298aacaf44b34d0aca620b2c046ca31b004032c8f45abbd12aec38aba50eae628b0e4feae92dabbd12c0 (i - 704)
      else
        if Nat.blt i 832 then
          decodeNode 10 22 0x28cfc03f3d009cf70e001c39ceb0e33a92c007d1331c38cc7d133692ccc4c533401ccc80233203dcc58dc01f44c730e31c942c725071c620c724b32a31ec724b32831dc730e31f92cc7d8971f930c8d8871f029c8004b20620c7cc731c92cc740771c633007d1310c38c4250b10628c5e4fb10042c400fb1001ec4004b1001cc4403b106210070e703c38c0f0e30c92cc0c0df03033c0c07f0301bc0c04f03028c1403f03009c0d88001f45bd00d6fd (i - 768)
        else
          decodeNode 10 22 0x2ad1809b4601ed1804b4601cd1c03b46c390040af3d027cf407f3d01bcf404f3d (i - 832)
def s12Tags := dagTraceTags s12Mask 173 (dagTagBases s12StockWords 0x1f0707ecc304176da139de4242b67bd2ca7016f392f0e7373fff9e38cb4d8c21cfffcf6f74777a97097dbfd4e5f57aa0c0a5db694e7790d09fdcf723b8e5f5e5757f9f4e3dc56c302017b136f9376d941da235fc5e0cc134d28c82d3866172a7dfeb0723695701a2c5edbb802 0x12cef99799294c5bc57c4faaf4b8781bdd744672a2fc5ff4408401ed8816042b244289bf9c037806017d8d534c059b89f52c690aa0ec9543d3e1f3a8baa5674755c86337809e6c0ec926ae7afb16a684f434f6fc5e8c83b30eff9aefdb991a88dbd3f3137ffd47a9ed3efb902 173) 10 s12Data
def s12States := dagTrace s12Mask s12StockWords 10 s12Data
def s12Active : Nat → Nat := fun i => unpack 0xfffffffff7fba4ff6cffff5bfdfed9fd06fffef7ffffffd93fffdfeffdfffefffffeffffffffefffb77ffefcffffdfffffffefffff7ff7fb7ffffffffffffdbffe47ffffffdfff7ff3fffffffb3f9efff7ff86ff36f61f6588dbff9ff99fefffbefbf7ffb0f75ffffe4d97fbffe69649bd9bcfedfadb4bfffbf7dfeffdb6fd7dfff965ef0fffffffffffa037fff6fbfffbeefb0c9ffcff6ebfff26cbff28dfbfff7bfffffff3f7fcfdff7ffffffb64b0db6596db6e7fffffdf3fbfbef4fffee773b6ffebbbdbf7ef3fffffffff87fffffffffffffffcbe7fffefffffbed7edffdffdf7fffcfff8377ffdffffffffffffffffffffff3ffff7fdec9fdf7fffe7fcffffffffffdffedb7fa7db3cb67ffffedb7fffffb3cfefdffdffdecbbd7ff6dfef9ffb75ffdfffffff2ffff9a4d3fffffbfffcff48f7cfefffffedfdb 3 i
def s12Check := dagGuidedNode s12Mask s12Goal 844 s12Chart s12Cuts s12States s12Links s12Active s12Sample s12Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Roots : dagCheckRoots s12Mask s12Goal s12Chart (dagKnownCloses s12Goal s12Cuts) s12Witnesses (dagRef 844 s12States #[] (dagActualLinks s12Links) 0) s12StockWords 10 = true := by decide +kernel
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
theorem s12Block96 : treeBlock 96 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block112 : treeBlock 112 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block128 : treeBlock 128 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block144 : treeBlock 144 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block160 : treeBlock 160 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block176 : treeBlock 176 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block192 : treeBlock 192 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block208 : treeBlock 208 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block224 : treeBlock 224 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block240 : treeBlock 240 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block256 : treeBlock 256 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block272 : treeBlock 272 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block288 : treeBlock 288 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block304 : treeBlock 304 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block320 : treeBlock 320 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block336 : treeBlock 336 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block352 : treeBlock 352 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block368 : treeBlock 368 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block384 : treeBlock 384 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block400 : treeBlock 400 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block416 : treeBlock 416 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block432 : treeBlock 432 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block448 : treeBlock 448 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block464 : treeBlock 464 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block480 : treeBlock 480 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block496 : treeBlock 496 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block512 : treeBlock 512 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block528 : treeBlock 528 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block544 : treeBlock 544 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block560 : treeBlock 560 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block576 : treeBlock 576 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block592 : treeBlock 592 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block608 : treeBlock 608 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block624 : treeBlock 624 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block640 : treeBlock 640 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block656 : treeBlock 656 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block672 : treeBlock 672 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block688 : treeBlock 688 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block704 : treeBlock 704 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block720 : treeBlock 720 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block736 : treeBlock 736 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block752 : treeBlock 752 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block768 : treeBlock 768 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block784 : treeBlock 784 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block800 : treeBlock 800 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block816 : treeBlock 816 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block832 : treeBlock 832 12 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Blocks : treeBlock 0 844 s12Check = true := (@treeBlock_merge 0 416 428 s12Check (@treeBlock_merge 0 208 208 s12Check (@treeBlock_merge 0 96 112 s12Check (@treeBlock_merge 0 48 48 s12Check (@treeBlock_merge 0 16 32 s12Check s12Block0 (@treeBlock_merge 16 16 16 s12Check s12Block16 s12Block32)) (@treeBlock_merge 48 16 32 s12Check s12Block48 (@treeBlock_merge 64 16 16 s12Check s12Block64 s12Block80))) (@treeBlock_merge 96 48 64 s12Check (@treeBlock_merge 96 16 32 s12Check s12Block96 (@treeBlock_merge 112 16 16 s12Check s12Block112 s12Block128)) (@treeBlock_merge 144 32 32 s12Check (@treeBlock_merge 144 16 16 s12Check s12Block144 s12Block160) (@treeBlock_merge 176 16 16 s12Check s12Block176 s12Block192)))) (@treeBlock_merge 208 96 112 s12Check (@treeBlock_merge 208 48 48 s12Check (@treeBlock_merge 208 16 32 s12Check s12Block208 (@treeBlock_merge 224 16 16 s12Check s12Block224 s12Block240)) (@treeBlock_merge 256 16 32 s12Check s12Block256 (@treeBlock_merge 272 16 16 s12Check s12Block272 s12Block288))) (@treeBlock_merge 304 48 64 s12Check (@treeBlock_merge 304 16 32 s12Check s12Block304 (@treeBlock_merge 320 16 16 s12Check s12Block320 s12Block336)) (@treeBlock_merge 352 32 32 s12Check (@treeBlock_merge 352 16 16 s12Check s12Block352 s12Block368) (@treeBlock_merge 384 16 16 s12Check s12Block384 s12Block400))))) (@treeBlock_merge 416 208 220 s12Check (@treeBlock_merge 416 96 112 s12Check (@treeBlock_merge 416 48 48 s12Check (@treeBlock_merge 416 16 32 s12Check s12Block416 (@treeBlock_merge 432 16 16 s12Check s12Block432 s12Block448)) (@treeBlock_merge 464 16 32 s12Check s12Block464 (@treeBlock_merge 480 16 16 s12Check s12Block480 s12Block496))) (@treeBlock_merge 512 48 64 s12Check (@treeBlock_merge 512 16 32 s12Check s12Block512 (@treeBlock_merge 528 16 16 s12Check s12Block528 s12Block544)) (@treeBlock_merge 560 32 32 s12Check (@treeBlock_merge 560 16 16 s12Check s12Block560 s12Block576) (@treeBlock_merge 592 16 16 s12Check s12Block592 s12Block608)))) (@treeBlock_merge 624 112 108 s12Check (@treeBlock_merge 624 48 64 s12Check (@treeBlock_merge 624 16 32 s12Check s12Block624 (@treeBlock_merge 640 16 16 s12Check s12Block640 s12Block656)) (@treeBlock_merge 672 32 32 s12Check (@treeBlock_merge 672 16 16 s12Check s12Block672 s12Block688) (@treeBlock_merge 704 16 16 s12Check s12Block704 s12Block720))) (@treeBlock_merge 736 48 60 s12Check (@treeBlock_merge 736 16 32 s12Check s12Block736 (@treeBlock_merge 752 16 16 s12Check s12Block752 s12Block768)) (@treeBlock_merge 784 32 28 s12Check (@treeBlock_merge 784 16 16 s12Check s12Block784 s12Block800) (@treeBlock_merge 816 16 12 s12Check s12Block816 s12Block832))))))
theorem s12Known : Known s12Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s11Stock) s8Stock) s3Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12StockWords s12Goal 11 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s12Known _ s12Roots s12Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s12StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s13Mask : Nat := 0xffffffffffffffff
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [0, 1, 2, 3, 4, 5]
def s13Fact : Nat × List Nat × Nat × Nat := (s13Mask, s13StockWords, 12, s13Goal)
def s13Witnesses := unpackWitnesses s13StockWords [5131, 265220, 524292, 787979, 1058820, 1310752]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13StockWords s13Goal 12 := by
  apply essentialLift (witnesses := s13Witnesses) (cut := s12Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s12StockWords) (by decide +kernel)
  · exact s12Stock
  · decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18406436254326409167 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  intro t h
  let raw : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
  let goal : BitVec 64 := 0xff70cc4077ff47cf
  have root : Lower (fullMask 64) (raw.map BitVec.toNat) goal.toNat 12 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s13Stock
  have size := hcsLower (n := 6) raw goal 12 _ (by decide +kernel) (by decide +kernel) root t h
  exact size

open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 3]⟩, ⟨.or, [7, 5]⟩, ⟨.not, [6]⟩, ⟨.and, [9, 2]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [14, 12]⟩, ⟨.not, [11]⟩, ⟨.or, [16, 15]⟩], 17⟩
end PEqualNP.Outside.V_meta_127418__k12_aux

open PEqualNP.Outside.V_meta_127418__k12_aux in
theorem PEqualNP.Outside.V_meta_127418__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18406436254326409167 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18406436254326409167 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  exact ⟨⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩, lower⟩
