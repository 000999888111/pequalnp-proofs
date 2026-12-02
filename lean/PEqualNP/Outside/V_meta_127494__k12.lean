import PEqualNP.Defs

-- SPDX-License-Identifier: Apache-2.0
-- Generic checker adapted from public proof V_meta_125790__k9 in pequalnp-proofs.
-- Instance data and circuit generated independently.

namespace PEqualNP.Outside.V_meta_127494__k12_aux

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
def sGoal : Nat := 0xf888fdddf000f05f

def s0Mask : Nat := 0x3333
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [0, 2, 3]
def s0Fact : Nat × List Nat × Nat × Nat := (s0Mask, s0StockWords, 5, s0Goal)
def s0Witnesses := unpackWitnesses s0StockWords [2053, 262661, 524296]
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s0Sample : Nat × Nat := (0x1809060141a09060200209000201a05020140205, 9)
def s0Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x214120c020c141124114c224114d114120c 0x0 0x0 3 1 (fun i t =>
  (dagLookupFast 0xd1 0x671525a92440007 4 3 5 3 2 3) (i - 0) t)
def s0Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s0Tags := dagTraceTags s0Mask 9 (dagTagBases s0StockWords 0x793cc55 0x5e10fd7 9) 4 s0Data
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

def s1Mask : Nat := 0x30300000303
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [0, 3, 5]
def s1Fact : Nat × List Nat × Nat × Nat := (s1Mask, s1StockWords, 5, s1Goal)
def s1Witnesses := unpackWitnesses s1StockWords [16417, 262152, 524833]
def s1Cuts : List (Nat × List Nat × Nat × Nat) := []
def s1Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s1Sample : Nat × Nat := (0x5021140244008140a44021000205008008840209, 9)
def s1Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x2288412841228 0xa60200a68201 0x0 1 1 (fun i t =>
  (dagLookupFast 0xd1 0x7cba8e4a4007 4 3 5 1 2 3) (i - 0) t)
def s1Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s1Tags := dagTraceTags s1Mask 9 (dagTagBases s1StockWords 0x7d34803 0x4c9dbb3 9) 4 s1Data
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

def s2Mask : Nat := 0x222200002222
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [2, 3, 5]
def s2Fact : Nat × List Nat × Nat × Nat := (s2Mask, s2StockWords, 5, s2Goal)
def s2Witnesses := unpackWitnesses s2StockWords [517, 262665, 524833]
def s2Cuts : List (Nat × List Nat × Nat × Nat) := []
def s2Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s2Sample : Nat × Nat := (0x1a29068945a29068241a05008840209168940205, 9)
def s2Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x224114d014124d014d241124114d 0x0 0x0 2 1 (fun i t =>
  (dagLookupFast 0xd1 0x1f8d948aa90007 4 3 5 2 2 3) (i - 0) t)
def s2Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s2Tags := dagTraceTags s2Mask 9 (dagTagBases s2StockWords 0x10be5f2 0x72ac893 9) 4 s2Data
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

def s3Mask : Nat := 0x333300003333
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [0, 2, 3, 5]
def s3Fact : Nat × List Nat × Nat × Nat := (s3Mask, s3StockWords, 8, s3Goal)
def s3Witnesses := unpackWitnesses s3StockWords [2053, 262661, 524296, 786977]
def s3Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s1Fact, s2Fact]
def s3Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s3Sample : Nat × Nat := (0x5021140244025068941a08060245a09160a45825120841829060140808000840825168144805100a44008168841a09100841a29008245a25168a41a05060205029120945008020140221008140008, 35)
def s3Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x228841020c141314120c324114d014d241120c141114120c224114d4841228214120c 0x14022824186094da68a6820124116484114da68200 0x33d68ac92140608080 4 3 (fun i t =>
  (dagLookupFast 0xfdb5ab262a719a25cd524c8b806801 0xbb7e5b32d5753a9c1452f610ac8cd4df22cd74ea1c4492029009cb655aeecd04ba1c449882970a80159bf0da06b031590ec8113bb9c447860356cc3550ee87182e10a5db287176cab350e2cd9538a3650e0ad936a92d0d5a07443889b08514db36b92d1d5927483989bc078c2810000f 10 4 7 4 2 4) (i - 0) t)
def s3Data : Nat → Nat × Nat := fun i =>
  decodeNode 2 14 0x24b162158813294c5192c98823298c52008403c (i - 0)
def s3Tags := dagTraceTags s3Mask 35 (dagTagBases s3StockWords 0xe3c1f4ce1bf6235f407fee6bd40d008df06 0xb1e656cc89e50d6b44c24e02957bfbeff6e 35) 7 s3Data
def s3States := dagTrace s3Mask s3StockWords 7 s3Data
def s3Active : Nat → Nat := fun i => unpack 0x1ffdc9eff 3 i
def s3Check := dagGuidedNode s3Mask s3Goal 11 s3Chart s3Cuts s3States s3Links s3Active s3Sample s3Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Roots : dagCheckRoots s3Mask s3Goal s3Chart (dagKnownCloses s3Goal s3Cuts) s3Witnesses (dagRef 11 s3States #[] (dagActualLinks s3Links) 0) s3StockWords 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block0 : treeBlock 0 11 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Blocks : treeBlock 0 11 s3Check = true := s3Block0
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

def s4Mask : Nat := 0x888800008888
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [2, 3, 5]
def s4Fact : Nat × List Nat × Nat × Nat := (s4Mask, s4StockWords, 5, s4Goal)
def s4Witnesses := unpackWitnesses s4StockWords [1543, 263691, 544263]
def s4Cuts : List (Nat × List Nat × Nat × Nat) := []
def s4Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s4Sample : Nat × Nat := (0x1182c46071582c4e070182c1e0b0781c0607, 8)
def s4Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x22c31cf01cf2c302c31cf12c31cf 0x0 0x0 2 1 (fun i t =>
  (dagLookupFast 0xd1 0x1f8fa593290007 4 3 5 2 2 3) (i - 0) t)
def s4Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s4Tags := dagTraceTags s4Mask 8 (dagTagBases s4StockWords 0xf02616 0xac53 8) 4 s4Data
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

def s5Mask : Nat := 0x11111111
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [2, 3, 4]
def s5Fact : Nat × List Nat × Nat × Nat := (s5Mask, s5StockWords, 4, s5Goal)
def s5Witnesses := unpackWitnesses s5StockWords [6152, 262152, 524304]
def s5Cuts : List (Nat × List Nat × Nat × Nat) := []
def s5Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s5Sample : Nat × Nat := (0x1818060503818060203814000200814, 7)
def s5Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x0 0x0 0x0 1 1 (fun i t =>
  (dagLookupFast 0x9 0x7 2 1 3 1 2 1) (i - 0) t)
def s5Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s5Tags := dagTraceTags s5Mask 7 (dagTagBases s5StockWords 0x53e7d 0x1d6d25 7) 3 s5Data
def s5States := dagTrace s5Mask s5StockWords 3 s5Data
def s5Active : Nat → Nat := fun i => unpack 0x0 1 i
def s5Check := dagGuidedNode s5Mask s5Goal 1 s5Chart s5Cuts s5States s5Links s5Active s5Sample s5Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Roots : dagCheckRoots s5Mask s5Goal s5Chart (dagKnownCloses s5Goal s5Cuts) s5Witnesses (dagRef 1 s5States #[] (dagActualLinks s5Links) 0) s5StockWords 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Block0 : treeBlock 0 1 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Blocks : treeBlock 0 1 s5Check = true := s5Block0
theorem s5Known : Known s5Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5StockWords s5Goal 4 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s5Known _ s5Roots s5Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s5StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s6Mask : Nat := 0xaa000000aa
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [1, 2, 5]
def s6Fact : Nat × List Nat × Nat × Nat := (s6Mask, s6StockWords, 4, s6Goal)
def s6Witnesses := unpackWitnesses s6StockWords [17953, 262661, 524833]
def s6Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([(0x8, 1), (0x20, 11), (0x80, 13)], [(0x200000000, 25), (0x800000000, 23), (0x2000000000, 13), (0x8000000000, 11), (0x2, 1)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6StockWords s6Goal 4 :=
  dagShiftLower (width := 64) s6Move s5Stock (by decide +kernel)

def s7Mask : Nat := 0xaaaa0000aaaa
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [1, 2, 3, 5]
def s7Fact : Nat × List Nat × Nat × Nat := (s7Mask, s7StockWords, 7, s7Goal)
def s7Witnesses := unpackWitnesses s7StockWords [17953, 262661, 524809, 786977]
def s7Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact, s4Fact, s6Fact]
def s7Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s7Sample : Nat × Nat := (0x4629118944e051182c46070682c1a090681c1a05008240205118845a291689456291582c0221138941e0b1381c1e070182c0607, 23)
def s7Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x114d2c3014d2c311c324d22c314d48411e732c314d 0x0 0x0 3 1 (fun i t =>
  (dagLookupFast 0xe2c2a21901 0x6ec871bb31c46cc711b8f65eaab51489c4b682c2500f 8 4 6 3 2 4) (i - 0) t)
def s7Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 13 0x92cb104c5201e (i - 0)
def s7Tags := dagTraceTags s7Mask 23 (dagTagBases s7StockWords 0xf81f500f1e509e31e7c09bf 0xc01ec12c9649a69168e809f 23) 6 s7Data
def s7States := dagTrace s7Mask s7StockWords 6 s7Data
def s7Active : Nat → Nat := fun i => unpack 0x64d 3 i
def s7Check := dagGuidedNode s7Mask s7Goal 4 s7Chart s7Cuts s7States s7Links s7Active s7Sample s7Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Roots : dagCheckRoots s7Mask s7Goal s7Chart (dagKnownCloses s7Goal s7Cuts) s7Witnesses (dagRef 4 s7States #[] (dagActualLinks s7Links) 0) s7StockWords 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Block0 : treeBlock 0 4 s7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Blocks : treeBlock 0 4 s7Check = true := s7Block0
theorem s7Known : Known s7Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s6Stock) s4Stock) s2Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7StockWords s7Goal 7 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s7Known _ s7Roots s7Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s7StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s8Mask : Nat := 0xf0f00000f0f
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [0, 1, 3, 5]
def s8Fact : Nat × List Nat × Nat × Nat := (s8Mask, s8StockWords, 6, s8Goal)
def s8Witnesses := unpackWitnesses s8StockWords [16417, 280097, 524296, 786977]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8StockWords s8Goal 6 := by
  apply essentialLift (witnesses := s8Witnesses) (cut := s1Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s1StockWords) (by decide +kernel)
  · exact s1Stock
  · decide +kernel

def s9Mask : Nat := 0xffff0000ffff
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [0, 1, 2, 3, 5]
def s9Fact : Nat × List Nat × Nat × Nat := (s9Mask, s9StockWords, 10, s9Goal)
def s9Witnesses := unpackWitnesses s9StockWords [2053, 280097, 524805, 786440, 1049121]
def s9Cuts : List (Nat × List Nat × Nat × Nat) := [s3Fact, s7Fact, s8Fact]
def s9Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s9Sample : Nat × Nat := (0x4e21120144408100281c09070141a0a06094180b00820002116884560714084440b0682018290601c1c080688406210082c0007160a45429100a4400802020040b15884560a1502c4c0511824460506014060916094440707824180900028442107814082501814060a030141e0a1502046291402856090702c080706894020706028040811894460b0701c0209068a41a0b110280c0a1301c4e051309418080681c5008068141a091008446071582c4621020140407168945a291502800080182c1c0a0782c50291209402210081456290781c4e0713894040a0301c0607, 99)
def s9Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x12c314c214d2c352c31e7428294d52821e748411e7328314d42c396d5a411e741c3220096d2c34a411e741c322851c322821c3a4d31c3a4d31c328c114d2c3220c1c3014d282428214d68411e742c314d51c320c31c322042c394d094d2c311c328c21c328c41c328c11c320c21c320c41c320c01c320c01e784132c396d52c314d014d2c332c314d31c320c020c1c3120c1c358411e7 0x2c11462c186294d1441c18601c022a1e38602e38602e3868a602041e3864a4420094da68a602009671c6a68202a68204a4d1442c11671e796d2c1144841144a6822094c200944200a411442c186096da68a4c200a68201a682001c32eb2821e784114d 0x8027c36831c378b2cb74a70a1836d41044131241805121d15501ce50f48c4ce0cd48b1c84400c74044003c13983413012012002142c318a0d41ca2832402020cb0c30d61c61851441140c40c008a041001 6 6 (fun i t =>
  if Nat.blt i 48 then
    (dagLookupFast 0xbd0af21bc82f01b996caeae26aa7a1ca68f969e3ee8a2e14a7f31e8a7719c6b65e18685da14974d2930246ad162402cee9381cce92ea8b8129a49e427809c1239c883208c7e21c9868515a44a60ea022c00c0001 0x16b1234c858142c368bac461585a6d112315804360a2cf11177822e4456c54b517588a2b279574ea89d39171b6806010009159d32c2715d38a6913b4d9be94d9364207004d2c22d491a9c8f3e4d1b20c9d1c148e59d22c23d5f46ac8f5347a7a3d2f4495a046471da38dc4e6c8e21470ee84711c1f9f0d03000ca0f3d0503811840255f452f19c70143740d752ab22f58ceab254ec4c3004004cc12160114c8803d428e2145900068683c44140e050cfb9b784332e29712ab22458cd2b2550f0674030ac8022616730b0814b4421a04fd30779923c08e2185d301e86054c2ce616102969843409fa60ef003885174c07a00172eb22258c62be314f1887953bcb1b884db18539421010564c152704836845322297102b0864a432320cf914468a0d45a120d05066c821c420722c1106f69477452c22cf9067482364a1422c9106221e104181a2a0c3f04838141bee49ed28f39077453aa296722b1035781a9a0cff167c8a3bc51d218df186d85284312e409114428a010e8024e0906d08a6441b0205612e8c803e4506a2a0907008b6041ae20155046c8b244181a2a0f1f048381c74020df606f28a7541b0e2d8114bb8a5c452c86d612aaf8d554aa9a54df186c9525c4922288514021a004341e220a0702867dc33c6159308c09559c3ac60cf9066c821c41bfa0ded28ee8a73452c22cf906748136459220c442e208a58409b2296704b088574429a0cfd14768637c09b20c950c42151141c102dbd06b08b5245a883d35066c092f410e20e0917008b7f41ac20cd90866821c454120e0106f88b6041ae2015500a2813640122296704b085574529a0cfd14768537c01b200950042922e4a4102ddd00e6945807aaa4d290a6c0830420e22a0926f08a5845a70320911040b8045be20161006c8030400e249511e308c10492a2346114209158481b239611eac8c4a46a3238d91c388b58462b22919166c891244410260010f0877003b72016100ac0618028821a0908f0835c42ac2015900748159c0ac2095d04a6813b409be00d9004216590a2c04d5c24a60e4f06a5844dc206c0a35021880c74043857592aac1455c9ea63d4f1e25870ec966e49361a1a894c43242231d100e0603c0200001f 14 5 8 7 2 5) (i - 0) t
  else
    (dagLookupFast 0x3ec5f343bc8e9af8aed8d327ebfd2e0fb802d65ad467fb9936339872dfef7aa9b3c66357ce5c955114cbd2e247251a1450d14044090463940b1a26ac98125848c5220874a1d005eb0d54302089c1e2041c008 0x20cd904388b0a4581a2c0106fe837c4531a2d8106be8a585128a2905026c802441889744106148307418222c0114ac834d451ca08d906388b1a550920c0116fe937041ada0d6116ac835241a896d41063e821c458020dfd06f694774539a298d14b08b3e419d204d916489420418aa0c2906088b5745a9a113d0696833b419beb4d8746a33314596a0ca50642941dda8e22c6d282e940f4182e7c0c2e008381d9bfa0df764f69479d63ba29d71ee68a650fb1a296722b039571929a290d067f8b3e451d970e90c6f97364314a0c94b44886212c88960402c148a05c502229675cb1075783a9a0d3d14968a43419fa28ed0c6f9936419aa18c50c5283254310a285f682a150a4502ebd6494b19e57cf29e3d0f647f8f3bc41b888db1053b225c4109584428158f0541ac20cd904388b03458022a0906f8837b8dbba2d8106be8a5818a8a2905167c833d409b1509106225310418520c110706528281b88ddbe06da835dc52da0d6766b08b53d8a96c146069e464d41a5a0ced066fad36819ac0cc4605e8321c70fc0c771839030f098022a090700837f4531a0d7114b68a58419d228e5026c8b24418520c110707b28245c0ec60360fe947141b6a0d7724b68359272c2553d2a96833b419b940d9286b84334198a0c87143e861dc60e2183c24008a824531a2d8114b68a5842aaa2905167c833d409b20c2907048b7445b9a95bd16b8835bc5ad20d6116aa8b52419ca7cbd063e821c4580222094af08b7422b8201390072831f400e2003500008a83d7c120e075b00837d273e111e514ea8a6541b09358114bb8a5c4aabea1552aa62f51452186d052a6f96364a94a54949848952108852281714089959cc2c2652d108e8843451faa4ef5c47821c498ba4c3d26129305c8ac929630eaf9153c8a1eb4ff22762437109b61ca7504ba82108056441528b08536420e22c0d080086828d3fa09d10cc6995886a940cf9007494364a13a2c9104469411240825029280e94048dc1271f13cd8a75b8d2c2a14938a3043a8a9b278c34e5ca61f880e414341e008b6a21ad41aa10148428c52c440e122afc945a17281148882002d5021911002858a041224a2c100dd0a6c2b30420e2101d28b3ac58822ba514d087e943b211be1cda086a2a308212c1087363894134a008fc012906478281bc8ddde06eb83734a2eead7320b63e5a4a2ceb16206ae46554a29ea92928779039221be1cda066a29308190e6c730c1a0e004541e3e090702837dd53c2297514b39158c5a7228ec1a008b1045bd46ac107588b5e1dad0e84116200c0a1c41411712cb7a95a8d2c418da2261091f880e02c011104366041ae2016100a48041401b200910046800a4b020e60f3d0503811bc040df716f903794abac0dc606ba95591aac254ef12729537d41b674c12a438d1fcd0e028010edc8c188cd845ea14740a25a471920c886620a17e47190c60a30f119588a2b69d534630090044410ba0140f1a5764fb009cc90046800a 14 5 8 7 2 5) (i - 48) t)
def s9Data : Nat → Nat × Nat := fun i =>
  if Nat.blt i 64 then
    decodeNode 7 19 0x87e078f98dc0b198103c74038ebd15afa238c426a084db0e1ab158101c67e8a9bd118e2126c384d258aa4b15c962c00856078aa50933202692c4e6389989c0e1c2462103870864b10b1001f443a03878020e81981c38340106809c080d8101c2f87208074ae1c02937052660a4b41496029351ec6e098cc17a20cc4216c560b1082ca1056400a638140702b138262104c4008020080f80 (i - 0)
  else
    decodeNode 7 19 0x72e81958930b605560076c00e58c390203b5b0e008155301ca7e894a4dc0c96509330387d3010a60154c92d038712a4b0080e48f447d26af80a22c96be0288725afc0a20c96c0 (i - 64)
def s9Tags := dagTraceTags s9Mask 99 (dagTagBases s9StockWords 0x780f00f3f3103c0c2e4f386580f9df1871590dd4583e4738c19f23e2212b330e8b7ec2c68eab028a23facdfb0f1f03a5c3fc12c8e03348b54cdc4b7329f9 0x409a4ce2021410888209307483ac3a5fb49c2fc6be2a43f8888a1084016c3a07283a9380aec4a29182c090a5b33c4325c1be6df6fe6ffde97cfcebff2ffb 99) 9 s9Data
def s9States := dagTrace s9Mask s9StockWords 9 s9Data
def s9Active : Nat → Nat := fun i => unpack 0xf3dbed83fffffed9f4900037f00ae7f5c5e4016fbfffffefffff7dbffbbf87c1feffdb 3 i
def s9Check := dagGuidedNode s9Mask s9Goal 94 s9Chart s9Cuts s9States s9Links s9Active s9Sample s9Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Roots : dagCheckRoots s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) s9Witnesses (dagRef 94 s9States #[] (dagActualLinks s9Links) 0) s9StockWords 9 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block0 : treeBlock 0 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block16 : treeBlock 16 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block32 : treeBlock 32 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block48 : treeBlock 48 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block64 : treeBlock 64 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block80 : treeBlock 80 14 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Blocks : treeBlock 0 94 s9Check = true := (@treeBlock_merge 0 48 46 s9Check (@treeBlock_merge 0 16 32 s9Check s9Block0 (@treeBlock_merge 16 16 16 s9Check s9Block16 s9Block32)) (@treeBlock_merge 48 16 30 s9Check s9Block48 (@treeBlock_merge 64 16 14 s9Check s9Block64 s9Block80)))
theorem s9Known : Known s9Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s8Stock) s7Stock) s3Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 10 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s9Known _ s9Roots s9Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s9StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s10Mask : Nat := 0x22222222
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [2, 3, 4]
def s10Fact : Nat × List Nat × Nat × Nat := (s10Mask, s10StockWords, 5, s10Goal)
def s10Witnesses := unpackWitnesses s10StockWords [517, 262665, 524817]
def s10Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([(0x2222, 0), (0x22220000, 16)], [])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 5 :=
  dagShiftLower (width := 64) s10Move s2Stock (by decide +kernel)

def s11Mask : Nat := 0x33333333
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [0, 2, 3, 4]
def s11Fact : Nat × List Nat × Nat × Nat := (s11Mask, s11StockWords, 6, s11Goal)
def s11Witnesses := unpackWitnesses s11StockWords [2053, 262661, 524296, 786448]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 6 := by
  apply essentialLift (witnesses := s11Witnesses) (cut := s10Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s10StockWords) (by decide +kernel)
  · exact s10Stock
  · decide +kernel

def s12Mask : Nat := 0xcccccccc
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [0, 2, 3, 4]
def s12Fact : Nat × List Nat × Nat × Nat := (s12Mask, s12StockWords, 6, s12Goal)
def s12Witnesses := unpackWitnesses s12StockWords [3079, 263687, 525322, 787474]
def s12Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([], [(0xcccccccc, 2)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12StockWords s12Goal 6 :=
  dagShiftLower (width := 64) s12Move s11Stock (by decide +kernel)

def s13Mask : Nat := 0xcccc
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [0, 2, 3]
def s13Fact : Nat × List Nat × Nat × Nat := (s13Mask, s13StockWords, 5, s13Goal)
def s13Witnesses := unpackWitnesses s13StockWords [3079, 263687, 525322]
def s13Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([], [(0xcccc, 2)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13StockWords s13Goal 5 :=
  dagShiftLower (width := 64) s13Move s0Stock (by decide +kernel)

def s14Mask : Nat := 0xcccc0000cccc
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14StockWords : List Nat := projectDAGStock s14Mask sBase [0, 2, 3, 5]
def s14Fact : Nat × List Nat × Nat × Nat := (s14Mask, s14StockWords, 6, s14Goal)
def s14Witnesses := unpackWitnesses s14StockWords [3079, 263687, 525322, 806407]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14StockWords s14Goal 6 := by
  apply essentialLift (witnesses := s14Witnesses) (cut := s13Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s13StockWords) (by decide +kernel)
  · exact s13Stock
  · decide +kernel

def s15Mask : Nat := 0x101010101010101
abbrev s15Goal : Nat := sGoal &&& s15Mask
abbrev s15StockWords : List Nat := projectDAGStock s15Mask sBase [3, 4, 5]
def s15Fact : Nat × List Nat × Nat × Nat := (s15Mask, s15StockWords, 4, s15Goal)
def s15Witnesses := unpackWitnesses s15StockWords [8, 262160, 544776]
def s15Cuts : List (Nat × List Nat × Nat × Nat) := []
def s15Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s15Sample : Nat × Nat := (0x4008140c05018140200008100c05038, 7)
def s15Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x0 0x0 0x0 1 1 (fun i t =>
  (dagLookupFast 0x9 0x7 2 1 3 1 2 1) (i - 0) t)
def s15Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s15Tags := dagTraceTags s15Mask 7 (dagTagBases s15StockWords 0x1ec039 0x8d9dd 7) 3 s15Data
def s15States := dagTrace s15Mask s15StockWords 3 s15Data
def s15Active : Nat → Nat := fun i => unpack 0x0 1 i
def s15Check := dagGuidedNode s15Mask s15Goal 1 s15Chart s15Cuts s15States s15Links s15Active s15Sample s15Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Roots : dagCheckRoots s15Mask s15Goal s15Chart (dagKnownCloses s15Goal s15Cuts) s15Witnesses (dagRef 1 s15States #[] (dagActualLinks s15Links) 0) s15StockWords 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block0 : treeBlock 0 1 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Blocks : treeBlock 0 1 s15Check = true := s15Block0
theorem s15Known : Known s15Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : Lower s15Mask s15StockWords s15Goal 4 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s15Known _ s15Roots s15Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s15StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s16Mask : Nat := 0x1111111111111111
abbrev s16Goal : Nat := sGoal &&& s16Mask
abbrev s16StockWords : List Nat := projectDAGStock s16Mask sBase [2, 3, 4, 5]
def s16Fact : Nat × List Nat × Nat × Nat := (s16Mask, s16StockWords, 6, s16Goal)
def s16Witnesses := unpackWitnesses s16StockWords [6152, 262152, 524304, 806920]
def s16Cuts : List (Nat × List Nat × Nat × Nat) := [s5Fact, s15Fact]
def s16Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s16Sample : Nat × Nat := (0x5838160d048140e0e038340602038180e05078381402008141e0d05038000204834, 15)
def s16Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x120051c220051c051c200 0x0 0x0 2 1 (fun i t =>
  (dagLookupFast 0x39 0x6cd5c4280f 3 2 6 2 2 2) (i - 0) t)
def s16Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 5 0x1e (i - 0)
def s16Tags := dagTraceTags s16Mask 15 (dagTagBases s16StockWords 0xe0da37237f67fd9 0xd89bf7765b33499 15) 5 s16Data
def s16States := dagTrace s16Mask s16StockWords 5 s16Data
def s16Active : Nat → Nat := fun i => unpack 0x3 2 i
def s16Check := dagGuidedNode s16Mask s16Goal 1 s16Chart s16Cuts s16States s16Links s16Active s16Sample s16Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Roots : dagCheckRoots s16Mask s16Goal s16Chart (dagKnownCloses s16Goal s16Cuts) s16Witnesses (dagRef 1 s16States #[] (dagActualLinks s16Links) 0) s16StockWords 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block0 : treeBlock 0 1 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Blocks : treeBlock 0 1 s16Check = true := s16Block0
theorem s16Known : Known s16Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s15Stock) s5Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Stock : Lower s16Mask s16StockWords s16Goal 6 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s16Known _ s16Roots s16Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s16StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s17Mask : Nat := 0x4444444444444444
abbrev s17Goal : Nat := sGoal &&& s17Mask
abbrev s17StockWords : List Nat := projectDAGStock s17Mask sBase [2, 3, 4, 5]
def s17Fact : Nat × List Nat × Nat × Nat := (s17Mask, s17StockWords, 6, s17Goal)
def s17Witnesses := unpackWitnesses s17StockWords [7178, 263178, 525330, 807946]
def s17Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([], [(0x4444444444444444, 2)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Stock : Lower s17Mask s17StockWords s17Goal 6 :=
  dagShiftLower (width := 64) s17Move s16Stock (by decide +kernel)

def s18Mask : Nat := 0xcccccccccccccccc
abbrev s18Goal : Nat := sGoal &&& s18Mask
abbrev s18StockWords : List Nat := projectDAGStock s18Mask sBase [0, 2, 3, 4, 5]
def s18Fact : Nat × List Nat × Nat × Nat := (s18Mask, s18StockWords, 10, s18Goal)
def s18Witnesses := unpackWitnesses s18StockWords [3079, 263687, 525322, 787474, 1068551]
def s18Cuts : List (Nat × List Nat × Nat × Nat) := [s12Fact, s14Fact, s17Fact]
def s18Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s18Sample : Nat × Nat := (0x7607150684e1b13858463a118283e0a0f02c1e1a070e81c360305c661a1982c46361186c440b1101c3c320f04c3c07010c8040b1f0686e131981c4e3a1185c3e160706c1c16030485407070687c161d84c6e3a1305846130705c7c32110d87632110e83e1a078280c361d8686e3201848760b1586c5432170d84632110280412030286e16170e8540b0104c4e32130c83c360f84c060a198e8563a198d83e0b0f0e86e071301c3e071182c1c0b0f058661b0f06c46070f06844320701c04070f05c4e170785c66170786c4e36198c86613030581c0a1d86c560b1f0d8543a150287c3a01028763a0782c3e1b0182c1e071381c3e171b8d86e17130d80c070184c0607, 115)
def s18Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x32c359e21cf2c321c369e11c369e51c328e42c359e059e2c342c3d9e1d9e2c321c3e9e0d9e2c311c3e9e3282d9e32c3d9e22c3d9e42c358e158e2c321c368e058e2c311c368e328258e32c358e22c358e11ce2c341ce2c342c31ce11c32ce01c32ce22c359e228e1c331c6cb321c6cb301c6ca301c6eb301c6db312c31ce01e6ebb01ce2c332c61ce32861ce15c328e01cf28601ce2c601ce28622861cf22c61ce32861cf22861ce32831ce42821cf22825cf01c6eab32825cf328259e11c6cb3428259e22831ce32821cf32c31ce21c32cf11c32cf01c6db722c31ce52c31cf11cf2c30db36df41c328e42c31cf01cf2c331c328e128e1c31cb31c62cb31c601c6cb3028e1c311c328e22c31cf0cb31c621c328e32c31cf 0xd8e2821c22aa5f3ca26f3ca3dbeeabe8e282d9eeaadaeeaaea2282d862822c31f74c31ef1c659e2c31c64c31c6da61c66c31e6eaa2a26ebca26e7ca65e7ca26f3ca6ea2286eaa2866cf1c66f3ca2eaa28eda61c3da71c3eaa2822824b35861efdb75df6821e7ebb6dfc821cfdbeeaa6c31c65861c3eaa283d861c3 0x5cfa024c2a71a230381cc0250120b3c017301071cb10c9f0a28a1c10209eea17a1b901c9e5606c0112d60644f330064433e18b665b040c9618b32f3275938c9b12d090c186243321b0056321180a981482228d1448a03c0ae10122b013c5025cb2c5842c98600b22a00401a210f1820b380160c41470534218101085812c0142891440a1c48c245122010c284040080030010200002000 7 6 (fun i t =>
  if Nat.blt i 96 then
    if Nat.blt i 48 then
      (dagLookupFast 0x83c881897a1e6eed6d466c83679461595e4c54a752c75281514550c250424c504ac64a424a404a0149434901490048c146894155408340413fc23f813f413f403f013cc938d0325a30092dc9275a229320491b9315980f980e0607d9005e0001 0x10a58405592942428d9091c4a0692712404290a5849509043e428d92633494a1091c49069010a405672c584115d04534113f2b4e4112d23474050d043fca4e901370b8d90435410c5232dca8ad0129410972920404742d1c8446e11174104d210bc50292109ca0231a004060f278241205047d411e72078411d726730d1c90471c81c1046d40da5016541187255c4056436584115f20564114d044f4112d03474050d043fc94e901370c4d9042dc80ad0029c68a30f270b099011d0bc720b1b82c5f220e4002f070a400271d08c44010d82405a10d5847d390936478b10a58428d9091c4056724584115d04534113d044b4751d0143404dc2936410d50431474b5012940477081c4706d1c1746c2f070a42a0f238240605017d405e50175469c50a6dc81810a590a96101574054d1a4f4292f203e0a0f10a37c54d91935464c7222c46077071cc84491082401e1007043d610156451491546430d90c1f430710c16430290c83c66090081401f51379431d50071c59c10c6d401a7166843195006143164265844d5d0c534013f164e4312d00474310d003f450df1836400d7203444cc71f30448b51229400971d24430770f1c4302f1e0ac3c13000044209006843d602152051190c36430d01b3c069982050045102322404181044404a81744404aa1382849e2116f8458021588455a114d844f8163c080da11240348a0e1c8446a1112c68410c58074dd0f36064c1001c4001c1850070a81c3607560172e06c401836060da15588493a1145064da1134844ac171c8382a1108401671c5840d5d035382d3d004b40d1d0043400dc1e3682cd60b3140cb5002906877181c82c6e0b1705859000bc6c28135840520102e03d401358038b9012e03cd80f3684d62124e845141036844d2112b038720e0a844220f8282de20b70051620b56048d9062b844a10027c6898111c8445a0b1503452100a438210c83c66090081401f60b79431d50071431b7166043164245882d5d0c534013d0c4bc58f8153c088df183682cd60b3107cc00c2443077171cc3c690d82405c10d58405390a42424d90c34430a10a0343609017043561014e429090936430d10c284280d0a8302a090181405f50179405d50071429b713684296409584055d01534013d0a4bc49190a37c54da0b3582cc7112cc40810c1dc5073001ac3c390a59c396101574054d004f4292d0a43428ed0a37c34d90835420c50a29428850c1dc2c710c174303d0a0542a09018040555004d428d9012042471000e404110a59c396101574054d004f4292d0a43428ed0a37c30d90835420c50a29428850c1dc28710c174303d0a05429670d584055d015342d3d0a4b4290d013f428ed0a37c30d90b35428c50a29404950a2142c77091c42c5d081341c3f080a428150101425670b584155d05534153d054b4150d033f424ed0937c28d90535414c5052940c95092142477091c4145d081341c3f070a40015000140477081c4186d06174002f070ac19640758c155f0553c153f054bc111f0143c04ec0637014db0535c14c7042dc04a70121c0474041cc0c6f0317c043f020b00c2b000500800935924960905723d4c7c4f1e92c63471850c433f0ecec8a371fcd877351d8c45b2d168a438250dc846e1d1a470571b1345c2b1309c3c4a0b11828250902c14080100400001f 16 6 8 8 2 6) (i - 0) t
    else
      (dagLookupFast 0xd78ed684d251c7eac199becbbb0fb0aaab55a558a4059c9e9b4593de91c88fc887a17a757650721165f15fd859d8525e4ade480b458a3d223b083a82378c36c3338d32c32f8d2a16268e23cb1aa51651121111430d500b870a45055404830012 0x46412020118b0995566a8a011500845d40401d23cd93260801c40072002918b08f364c982007100b3d55841aba193d009683474021974d90c6a832d4c8ef50710c368617df8b2002f36148083e9c120e072d00837d41bca19c500da83694032a0d8500ba80592fac2193f749a864be924a0cff2c7a803be89d170e0bc6c8635dd19e3c9d064b96234c8ee60710c368617dd0b20c4d341e800bcd8520025000a8001c20022a0f4704817940baa01c7a0e08a6dd0342058514bb8f4d451be54d90c6a8631d0162049514428c1dc38e2304d181fa0074500e040161049980582c205156072b0364c98264bd6038880a43002c2090cc0b058431f2c0d93260992f43122648d603886124c88a2029021086004cc1f06090d02867d433cee9e10cea86714336a19a50ccb0b6185aea6564b2b08657dd2b2194d0c9e864b4323a190e167f0b3b4c9b960d9244ba0238590a64779e388617df8b6f8561626990f4c85eec2924130b058580e0c01610499804cbc265c132de546e582c2655932aab039581b0849d603eb01c588d23064a03086126506a20290c00b0824cbc265c132dfcd6e43302c16132acc94e4ca6f25310c7cb0361013a1891603eb01c588d22c649e3086124c88a20290c00c858639b308718414c100612cf396182aec1536227b112d828ec243609fb08ed846e5436621ab10c5825ac2296092b08858c3bcd1c430da185d8826c30f6105f30298412c2056100f2c0180b0bf365d0e2e8297200ba59e52c2e55d72a6bc4f5d25ae51d7486b93f5d1dae8dca46cbc355e18ae4b57452b9255d10af8779238861b430baf04d761eba0be4052e825740aba01e3802d9616cac91465c1b25471502c950a48802e161548cb73e5c1b2a871482caa0a4880255678cb0915748a9ad13f8a9c954b48a3a550d227fc33e4a9da54dca06cb4354a98a44b52a5291254a90ad4749e38911b5a0ba644d601e950be205254252a0ba8044a80f08013307c1824340a19f50cf3c078433aa19c774e0866d4334ee9a374ce53664332c2d8616ba99592b2c2195f74ac86534327ee9390c968647dea36e914a2888643859fc2ced326e5536431aefcd37c670b254c90a647762389213858787c353217b90a8584ef0231e0e4e064c82c2c0706009082403c225d100d08f58582b2c149328cb0424619a30bd183e8c1c460d2300d00008f8245bc225d116d08f5845ab22549168c8b334597ac08d623e8b1c458d2c01d600680004641e66090102807d4cbca31d500e396704636e1db100d28c654030e598118ba8c59262c2655d18a6804fcda72312f0e9480474621a00ff2c7c8c3b581b92cd9326bbb344c98ec4c1005a98294c92ee8916043b920460de7865182f97154605e082918138f084602ac96770b0895744a9a253d129680475921ac8ed646fb736449aa24c5605ab1295910a247716388c1b460bac83d18168c05c3802c96770b0895744a9a253d129680475921ac8ed646fb636449aa24c5605ab1295910a247714388c1b460bac83d18168c05c3802c9676eb0895744a9a253d12968b475921a24fd6476b237db1b224d512628b2d5914a24956442891dc48e22c6d162e89135907a2c2f1014b1095882a24070e01b25924ac61d5f0ea7874fc3a5e1d1f0e87b33fd91ded4dc906d8735c398e1cb70e53b325d910ed0748e39871bc38bec44f601f940b0185678273c0b8f01010022a0914b08142421f228d908488120448e20049001c810a4541205dd02e6806f4635a296d14b08a36448e2042903064582423ce81dd08ea8471d037a11b740d68369cb33a01971ec7a758422ba113d068e8137221b210d50862832d4094a10975c40811dc40e42c6e162e84134005e1c2900139300463ba35612a9c81461fa2224d918583d2a451b22471026e4136421aa10c5065a8129408ee20715e36af174005e1c29009a8a36448e65915026e3f36421aa10c5065a8129408ee20715c36ae174005e1c29146c912c448e204dc7a6c84354218a0cb50252811dc40e2b46d5a2faf124005e1c2b20ff8f6f452c9096102ae81534027a292f408da03e201e228df2a6d0b358598e94b340483e22460ee1c731e243c1045412060102c88460452c20555009a8a36421220481123880124007204291504818040b22296102aa81514026a3125146c891c40852060f4f048481d040211f508f3a0784238a11b506d281654230e817102b23a584227e81350897a04941a3e591500878f411c9b210d74066832dcb15a047710390b1b858ba104d0017870a4004e48011507a38240bca05d500e28a6dd73468181146f9536859ac2cc74a59a024460ee1c731e248a8240c0205ec6af481784ab222961029a814a46248b92114728a364f94224712a34810a451b22471021481591aac2113d0896834740a1a10fd023a301c558daac5d0826800bd685200270a008158489d204d92240811c42852100102b08136408e2142908008a8240bc2559108c0815f19af229612a84843e451b27ca11238951a4009204446420810e408520421020e8a58448e204291504817840b98c1c954c88460452c2055954848a364099a04c1165e2d2e448e2a86902148107 16 6 8 7 2 6) (i - 48) t
  else
    if Nat.blt i 144 then
      (dagLookupFast 0xbbc9b90bb786b40ead9aab49a693a5c3a503a443a209a0c59dcc9b4a99c693998f908c4d822980867a987690738c696963195f105d475b485750544c50504d8b41713b58390933182f8e281e268621d31dd01cc418910dac0c06061804470011 0x429fd0c77429bd0d58429093236430a10a1c4280d0a82405dd0173401bd0a6b4059d0a58429050a3642471010a455611539410cd2a1c44429110042a09046040555013d428d9192f42471061253c39010a40421010723019040042a0c8e82236010179405d50071429b50169429947855179343945428dc6c36464d51931404b50a2922c810c1dcd4710c1b4305f0f0e4282c060a429fd0c77429bd0d58428e93236430810a1c428110d59d656130574c14d0a4f4352d0d43434ed1037ce0d91035440c51029440850d1dc38710d174343d0d05428d9091c404290a3642471010a428d9091c404290d58404f8873c4c8d90c24218890a1c4284885104d96136414e0d9151c454290d82405810d584c1453236464914a20428710a12428448310404011082401814e584c149193e528e90c36430710c12400010d82405810d58404f93236430908959221607d571ed4c664f1892c44471090c843b1d4dc6b36164d456310d8b42a29208844c1d12070261b0905c810f0242c050a20014020042a090173465bd04604057d0a5840549043e428d9192f404ad091c41849190e40429010842a09196f465ad01674296d0a5840545194d428d9192f404ad091c4042901831fa090479c81dd0475419a73a67419973a6341187205f4057727584115f26494191f3a45410fd01371f4d90435410c75b30418b5012941095012140477081c4186d0617d00550413c8045010f4642f070a44c260b05404070500405fd0a58400cd012b42471010ac99dd01591ed6104574114f204e4011d0143410fd013b404dc7436418b50629410950121c586720114302f070a430250c0540407050042a09017c411810a5840545194d40515043e404f50a36464bd091c418494f0e40429010842a09018042961194d529250145404e90a36464bd012042471010a4060f2782412072080411f50479c81d10471411b506694059504614057501591e5610647ce9150643d7105043fc80f5013b1e0db202f418b73a2b41097202340477081c4186d0617ce85504134043d190bc1c29130982c150101c14010183c9e090479d6de10475c81c10069405950461405772055404dc7336418b50629410950121c586720114302f070a430250c05404070500436090a80429f101684c1553051429350d49434e53236464b13028428710a1a4280d010042961015642ccd012b4048d091c404290a82405e1046042ccd012b4048d091c404290477411d106674198d045f411710158411350139404d9043040471061541045050a410010182412014c4553d05043d410e90136410cd011c41855050a410011982419c10668465614c4e419191936418c1062f418b10627464710011464282303408010a82405e10468429610446428d9042441471001a40059010042a0f5a8240605017d405e70878405d47474465c50a6d405a50a65405847260429750a591d5610157c215901531cd49194f4292d01474290d013f1c4f90a3b464d74f33464c4552f404b42f2b428a715274c077341c4506c22174644c70124c03f390e4282f010a428246f08428150d59d65610f574354d0a4f4352d0a474350d0d3b43cdf373643cd50f314c0b53129538850d1dc34710d1b4345d0d0f4282d0d05c20010d8242a010f55429350a454c8d90f20428710a0443567595843d5d0d534293d0d4b4291d0d43434ed0f37cd8d90f3543cc5302d4c4a54e21434770c1c4346d0d174343d0a0b43417080042a090178411810a5840559043e464cd192f404ad091c41849190e404290108c55646d58c215f0853c613f154bc211f1543c20ff153b1b0dc6b36c60d71531c20b71529c2097152112c74471cc606f1817d3c4f580fc542c040ac542715051a8040200401610039400d90b1c40c290300432091977431ad0c6340d81005f43161054a40cf90f36464c1062446481001c40065000a4002100071a0190c82465dd19734019d0064195890c5b431611955431250c4143cd91930400710019400290c5843cd9193040073565840d5d064f40d1d0037194d90635400c5032d400a5191dc6071061b4185f3f164002f570a4020c678240de7167740dd50671ce9bd066dce9ad0361c597d005dd4570645ad596103574193f3a4dc3d05033fc3ce50037198d90635400c5032d400a7502840c95002146477181c4186d0617ce85903134683d000bc58290009c581d0005400070400431dd0d58405390936404650a0ac3dbd0a591896101574054d004f4292f2046404fd0a3b428df1536418d50631c80b10125428850c1dc1c710c134303f2007428070100401610039400d93c3342c71030a40c010c8240d810c58465550c4940115033e400f50f36464c1062453481001c4002900084001c6006 16 6 8 8 2 6) (i - 96) t
    else
      (dagLookupFast 0x8816104724961a3f64ccc108c010 0x10136404710615414290400454d92a1c444291100405dd015f429610152410f9013d258f10a36464bd012b42471061246439010a404210107254190400c9dff2777d59bf27674296489584055d01534013d0a4b4051d0a43428df1536464d51931404b50a29250810c1dcc8710c1b4305f0f0e4282f060a239648858c9d5f2753d4d3f234bc9d1f2343c8cef5a371b4db4135d04c7272dc8ca72321c6474491cc646f1917c643c0a0b01c2b2305008010a824298d0a58405150a3641091012042471041240039010a404210183246090471c81bd046dc81ad0369c599d0165c418d0461c817d015dc9d61044f40d1d043fc40e48d36410d5032d41097202340477081c4186d06174104d010f4002f070a400250005404070500c81372033c58af202340477081c4186d06174104d010f4002f070a400250005404070500 14 6 8 8 2 6) (i - 144) t)
def s18Data : Nat → Nat × Nat := fun i =>
  if Nat.blt i 64 then
    decodeNode 8 20 0x92c3f0283c92c3d01c3c03301c383992c3902b0102701c382cc383593c2c0403201c3292c2c93c306202c92c2d6202d3242c01f01c382892c290342801b01c382601301c380c0282392d0cc382092c206260c92c16c381b92c1c01c1b6211692c1792c186201731a160340cc380dc381392c0d6200d92c0e92c0f6200e3180d02a0c00f01f4409c380900901c380292d0292c026200231402008020080101f00 (i - 0)
  else
    if Nat.blt i 128 then
      decodeNode 8 20 0x92c01f447d92c7d63701c387b63301c387892c7862b0162701c386f93e6f9326f0426f0366f01e6f0126f62101c386a92d6a92c6a0096a6200101068f446492c6492c6503c6433701c38623330101060c385c92c5c92c5d0305c32b0132701c385892c5831f01c384e92c4e92c543404e92c523344e92c4f6204f0104e31b01c384b92c4b31501c384792c476204731401f444492c4403701c383c92c410343c (i - 64)
    else
      decodeNode 8 20 0x34950109502694c3901c3801f44919370193301f448bc428b0108c0268b92d01c3980c3880034850288501c850338001c830278001b8000f80 (i - 128)
def s18Tags := dagTraceTags s18Mask 115 (dagTagBases s18StockWords 0x7e07e0f85f78df9d8e69515cfd0b8830c39c838a9a020d7a744994a8e187c0721de35a7831965aaa87f7500cfc0e6bdb63a11cf0fb55d9926fe5f47807c0d16f9113f5941fcc1ff3 0x431121004794709ce8010183502878fb35bf7ffbdeb7dd0767fd6a8f4df9b0648903a62b0763680877f80240c9216a9508108213927e9100fed08aed6a49801806217dcfe4c0fd7 115) 9 s18Data
def s18States := dagTrace s18Mask s18StockWords 9 s18Data
def s18Active : Nat → Nat := fun i => unpack 0x4fe7f7faffb2db5ff5ff67fef97fffcf5c0fedec8ff6effff800003ffca03ffedb6dbfffcd039fa4fe4fff100900000120000027fffbf49e0 3 i
def s18Check := dagGuidedNode s18Mask s18Goal 151 s18Chart s18Cuts s18States s18Links s18Active s18Sample s18Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Roots : dagCheckRoots s18Mask s18Goal s18Chart (dagKnownCloses s18Goal s18Cuts) s18Witnesses (dagRef 151 s18States #[] (dagActualLinks s18Links) 0) s18StockWords 9 = true := by decide +kernel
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
theorem s18Block144 : treeBlock 144 7 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Blocks : treeBlock 0 151 s18Check = true := (@treeBlock_merge 0 80 71 s18Check (@treeBlock_merge 0 32 48 s18Check (@treeBlock_merge 0 16 16 s18Check s18Block0 s18Block16) (@treeBlock_merge 32 16 32 s18Check s18Block32 (@treeBlock_merge 48 16 16 s18Check s18Block48 s18Block64))) (@treeBlock_merge 80 32 39 s18Check (@treeBlock_merge 80 16 16 s18Check s18Block80 s18Block96) (@treeBlock_merge 112 16 23 s18Check s18Block112 (@treeBlock_merge 128 16 7 s18Check s18Block128 s18Block144))))
theorem s18Known : Known s18Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s17Stock) s14Stock) s12Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Stock : Lower s18Mask s18StockWords s18Goal 10 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s18Known _ s18Roots s18Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s18StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s19Mask : Nat := 0x3333333333333333
abbrev s19Goal : Nat := sGoal &&& s19Mask
abbrev s19StockWords : List Nat := projectDAGStock s19Mask sBase [0, 2, 3, 4, 5]
def s19Fact : Nat × List Nat × Nat × Nat := (s19Mask, s19StockWords, 9, s19Goal)
def s19Witnesses := unpackWitnesses s19StockWords [2053, 262661, 524296, 786448, 1049121]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Stock : Lower s19Mask s19StockWords s19Goal 9 := by
  apply essentialLift (witnesses := s19Witnesses) (cut := s3Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s3StockWords) (by decide +kernel)
  · exact s3Stock
  · decide +kernel

def s20Mask : Nat := 0x303030303030303
abbrev s20Goal : Nat := sGoal &&& s20Mask
abbrev s20StockWords : List Nat := projectDAGStock s20Mask sBase [0, 3, 4, 5]
def s20Fact : Nat × List Nat × Nat × Nat := (s20Mask, s20StockWords, 6, s20Goal)
def s20Witnesses := unpackWitnesses s20StockWords [16417, 262152, 524304, 786977]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Stock : Lower s20Mask s20StockWords s20Goal 6 := by
  apply essentialLift (witnesses := s20Witnesses) (cut := s1Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s1StockWords) (by decide +kernel)
  · exact s1Stock
  · decide +kernel

def s21Mask : Nat := 0x2222222222222222
abbrev s21Goal : Nat := sGoal &&& s21Mask
abbrev s21StockWords : List Nat := projectDAGStock s21Mask sBase [2, 3, 4, 5]
def s21Fact : Nat × List Nat × Nat × Nat := (s21Mask, s21StockWords, 6, s21Goal)
def s21Witnesses := unpackWitnesses s21StockWords [517, 262665, 524817, 786977]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Stock : Lower s21Mask s21StockWords s21Goal 6 := by
  apply essentialLift (witnesses := s21Witnesses) (cut := s10Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s10StockWords) (by decide +kernel)
  · exact s10Stock
  · decide +kernel

def s22Mask : Nat := 0xffffffffffffffff
abbrev s22Goal : Nat := sGoal &&& s22Mask
abbrev s22StockWords : List Nat := projectDAGStock s22Mask sBase [0, 1, 2, 3, 4, 5]
def s22Fact : Nat × List Nat × Nat × Nat := (s22Mask, s22StockWords, 12, s22Goal)
def s22Witnesses := unpackWitnesses s22StockWords [2053, 280097, 524805, 786440, 1048592, 1311265]
def s22Cuts : List (Nat × List Nat × Nat × Nat) := [s9Fact, s18Fact, s19Fact, s7Fact, s11Fact, s8Fact, s14Fact, s20Fact, s21Fact, s17Fact]
def s22Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[1, 3, 40, 51, 55, 59, 0, 2, 4, 6, 13, 15, 7, 5, 8, 10, 11, 33, 37, 41, 54, 58, 9, 19], rfl⟩
def s22Sample : Nat × Nat := (0x1c7e3a1e8a47a19198485e1b160945607150e050211181444360f8d43c120f02c3a130e0d818181f86c6619160a45621138d0463a0f8683a29070e81c360686004100082c66111785c5a21120d83e360f04c383a0084c02081f8d878301b8945838160d04e161205046360e0d4381b0104c040b000847c1a1e8546e3a150684c250e0d008101b8c4540b140c03a110e0e476171b8505e3a1208440290f8641e131982c5e360e0581e1a0602808250201c6e13120c03838068943a310e05c6e32118a43e160e0644e32120144e150706c0c141d8e0461b0f8547c161d868443a1f85c381a030d854081182c0408008401a350685c38150686c1a0b0202076131d82c46250702c1a19070580c12018241c1a068e46615130d03e0b0681c7c321d8c876311184c40301e0d87835138146e071402846170701c76191102840081e8c43e070685402071e0e81c17018144c0713058060a1e0e44631068a43c36000145c36158e46e34150c80010170e83c3a030281808118c80c05068246e160681406110184838140101c4c321586c04120f84c663a140e078340e86c38180f06c7838198e46636168d43a35168e43a171181c563a1b854661b020501c0a1188466350e8e43c171582c5a25168a43a19138d43c160786c4e17120d01e17158a400080e85440210f0684e361985c5029008241e0b110c87c361984c1e07140200c16198c87c3a020144e07198c4540a010284825008847a351d86c7a39150e84e2500844763a008143e1b0182c3e171d8e40c071b8d86e17130d86e350184c0607, 256)
def s22Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x12c314c022894124f384168412eb5d9e2206d9e22072c314d5220d9e4220d9e3220d9e0d9e22032c251c42c251c4a4114d051c2c2021c1c331c321c21c321c68431e75e9e1e36e9e1e371c320c41e3e9e31e3e9e21e3e9e69414f36a414f3022884114f38411228841014d283428314d04f384159414f3114d282328314d21e784111e7a41122894131e784101e72c301e7a4102201c3414322062c31e352c31e30a64cb301cd2c612c61cd22c61cd1964cb35a414f352c3d1c196d2c352c394d194d2c341c3a4d0d2c2c3054d2c331c3e0c0d0c2c321c3e0c4282d0c42c3d0c32c3d0c32c3d2c42c354d41c360c150c282096c2c321c3a4c094c2c342c394c11c3a4c32c394c21c364c054c2c342c354c11c364c32c354c4a68cb332c396c1a4d1c30a4d1c3160c1c3060c1c3024c1c3124c1c3320c1c3620c1c359412280a6d1c32964db7322884331c3a6d21c3a6d151c282694322842c3dbc11c324c494320c220c94302281c341c3e1c31c3e1c1a68db718414f308414f31860cb31a411e70d1c2c31964db30a411e708411e742c3d1c52c396d11c6ca321c6ca301c6ca31a68eb30a68eb31a68ebb1964db70a68db70964db322c314c48411e7428614d014d286328614d48432285843228114c2c352c314c114c2c631c620c014c2c621c620c42c614c32c614c014c2c30a68ebb42c314c628251c051c282014c283428294d328294d32c314c428314c528254d054d282328214d528214d328314c21c324c41c324d014d28231c324c528250c050c2820964cb3124d1c3024d1c331c324d21c324d151c2c328601e72a68cb33a68cb311e78414a411e70a64ca71864ca718601e71860da70864ca70860da74a414f31a68cb362c31e722c314d68414f358414f342c396d6a411e751c3220096d2c35a411e751c322841c322061c322822c350c428250c11cd2c301cd2c351cd2c311c32cd52c31cd22c31cd42c31cd21c32cd32c31cd62c314d394320c78432280ca31c6328254d428254d528251c428214d0da786058411e70a68cb30964db76841228214d2c351c320c61c320c78414f3784122831c3a4d094d2c332c394d21c3a4d42c394d52c350c150c2c321c360c31c360c050c2c332c350c328250c42c350c32c351c11c320c32c396d1cb3a6801e7841220c1c30228843294320c41c320c114d2c30228943020c9435943228120c1c3120c943684322832c314d0cb3a68328251c31c320c42c351c428251c020c1c30db7964014d2c321c320c78411e768411e752c314d42c314d 0x5cc2286fb2286fb4206f34286f34205f74206f34005c1868d6d14dd41a68dbc400d9c400da0a685f34004c18606c18686e38685e3868ea02016e38645e3864ea42045c4228e84200e44200d4ca68d6d8684c11444c11644c114dea020dc4116ceaa2024c0228d6ca684c116dc4116dd8c2005c1268e8c200e4d164e80144da414d1c451c2c11446c1144d802285c1228c41164e41166e41164ea8224d7ce28e81144d4d2686e38601c34f394451c841144c4114c5c1860c41144da4a68ea0200d842006c1164e411446dc524db3400da41435e3860da41446c08602c34f35c02286cd164c8020ca68201e8d1446c1864ea0204ea8144e4d144d4da686c18606eb22aea82225c18625c022adada6ae8d1465e38626e38626e386a6e3866ea02065e3866e84202d4da6aea0202ea8206e4d1466c11674c116e6c1146c41146e41146a682026c1862d6da6a580228c4114ddbce2aea820eda715dea7141da7143db3441da41415841676c31e7c8014dea8220d6da686eba685e7964dbce28ea820cea8202ea820058414dcb3441e841415861e7ea8204ea820148016d69c50458416dd8416de8414369c524c8014fea822dd8414fea820f584143ea8203584141d8414dd84141e80141ea820dd84143 0x18184c85629bd300a6a41cb82a282b148a960aca006542b280a620222bb04c60c41552020f82a4c143efe92170e8547860ba19742a278be482b220a900ac792e38051a155a540c06d4ca83e27183aa3150782910141e2fa305065eac4003e068a00048f43c2d8c028c3bd15d6c4e81e74a3b9019c8c4548b0c8f151146a26334737893906058302b8a712538515c08a5d892a2d14d3c33104d6c6e9b3721db4b44915249ab5cd5ac345413478997c4c18d854852a0c12a106506195919410ca04043c4c4f680c09c6050302a181322b21199606c718630c315404a9e2460120c080604630465a2a22afe018006bd455d3baec0d70b45e182f8c2d93d0630a4183ca50053404ac001c0027065604cb829580f2e08560f2547b570dbf82968648e5418540c1cdf820d810572fbe8617020f8186c003e041ec0eb0182a0c2bab95ca8ae09580c950095d5aaeac5c013d041600eae0d57013c811ac766a3219543c835e0288c111f190f03960267032061922899185232201b420021114f2ee7b450b9b0c864646a0e7106b88440076680e58003b061d544ce0f580917839d008e61572068fa7dc4003048184a8c078609ece107000378294800c807500ab7055b4203091183d0c23d4c02308c1845a38001914d80743068fa247c66d6156a0aa2878784294881e43898104d0cd2106803ab9cc7c1ace074a05331f478fe027c353e099f07cf23c7b123cb21cc18e69e2e57080c82114e4ca766436831b57414c60a1937b102860e82473610aa7855802ab0105f082f04064703038181ba29b878d4306f471aae855700e320a12368c020606c306c5b34a291878ceae1f190fa298d68c4306359010c0d5600254055703ab9915c00326218312880478c2925456008d0087c022654550289001180aa80d5300098c91c1aa40d1e0aa880140029e141e19a496d38009a054719a280130003e001e028995d2c1a30564a0ca48c920648a1918190f0091c04320e12190c00918148a0a450aa280460a86207070222028f4148604420aa0854f41a80053f291f000b0046c492d131b8a40c505a1e2e0f16084648e06202d1f9b1046480063d2d0c9a8086436680d340119840c8306210300817840bc045e002c0a96828b0145a15290a9781c646a5a002e0016804b00a32022b1715040a414320d1b0a9401c0c2a06352702930cc681a4a0d2402918348814421020080f8107814300d1d050d828680e32041c008d8146008340019000c0286000301518018c0040c602e15050002854102a2a2d160102008144c06291314000a0143c06211310000801408001c050c8183054182a02030d8a0044c04240d12010180844302010010680840040400160f0a8701434220c0d0c0805840281e120a080383828001a000a000703000101406000306828280c1406090103800101402080503020100804000000 9 8 (fun i t =>
  if Nat.blt i 336 then
    if Nat.blt i 144 then
      if Nat.blt i 48 then
        (dagLookupFast 0xaa615216a0253a3a3dd40ba784cdca99912d32552c8b08e1b14be15a3fb87c1aeaedc0ab49c6656c5b97c7abde53249a61276a48345208528ede9ad732d65fb0b1714ac259e479c8170eac1a1a2bc446886ef09e00bc001b0001 0x415b5c3ab440aab40aa7408a34159fc1096c039202f6641559c5958403574035343637c4936c582c02c98414824197c419704015840182414584195240036401824006c414584008302c8240d81434794007540d71c546402b584025740237c573640235c5630c551c401b502db440cab401a7400a3c0e96c529202a6640359c535840357c2552c2346c443641559c1b5841957419534153b40137c503640121c511141583c1b82405794157540a614155d40537c4f36402254022141083c508240779407754105d41037c4f3640221c0a8302882c0379c0375c0b71c096dc093702736c2235c2231c431d0261c40aa54155840a3a4103640424c459d40a83024824047940475c4e7340d71c4c6f40a6dc486440a37c4d3643235432314001dc491c40ab5c4bb4404a34049f40b9b40a97c488e40a37c4a3640335403314081dc491c401b5c47b4431ab401a74009b40197c438e40359c4658c45524034f4034bc254a4011dc441c03db503bb4c42abc42a7c41a3c409f034960318e0238a03a5903958c3f57c3f5302e420223ec3e370383602928021240251440aabc0aa9c0aa5400a3c3ba1c3a9dc129600b9440a93c0a9141559c3c5841a5741a5340a47c2d3e4153bc093a40137c20364012dc032440121c3b20c3a5901a58c2b57c2b53c0a47c0a3fc3a3bc263700e36c052dc0a25c0521c3a0940ab5c0ab440c9bc2a9940c97c3d95c068e4048b40a83c0a8240475c0374c037340c71c2a6f40a6dc06644046140a37c093640c3540c31c2a2f4042541a1dc071c40613c0ab4404abc03aac03a94009bc068e4048bc038940a59c0d584034f4034b4043fc093640035c0b33c092f404254011dc071c40113415b5c3ab440aabc09aa40aa7c0da641aa34159fc109640a9340a8bc038a41587c098640357c365540353c225140a47c094540337c1e364032d40325c222440321c22204150941459c21584144f41947419434153f42f3b42e1b42e1342e0942e05c3c8301a82c0479c397500a6cc0d69c0d61c395dc043700d36c042dc3625c3621c3909401b441aa94079e4019d400960099440091400894145841a5240c3e4023a400364072340007400b5018b440ca3c2aa140c9fc229dc118e40d8bc0b8640083c3b8240c79c2a77400754006dc386cc0c6bc11640086240d61c0b5f41a37c043640c3540c31c293040b254001dc241c40013c3ab440aab400a3c38a2c0ca1c108e40a8b41559c395842b5740a4fc034ec094a40a3fc073640125c0a1c40a1341ab5c2bb440cabc2aaa42ca7c03a640ca34039f40c9b42b97c0f8e40c8b40359c37584033f40337c363640331c2830c222f403254031dc1d1c4031342683c3582427794277542871c32644286142a37c34364023542725c331c426134258241e6c4245841e83c3182420814237941e7542071c2e6442061013584203f42237c30364023541f25c2f1c41e1340483c2d8241c7941c7541d69c2c5c40437c03364022dc070a41ab5c2bb440cabc2aaa403a740ca3c29a240c9bc279ac229901498c0996c0f8e40c8bc226f0126e40359c225840357c2856c22554033fc253640325c0223c221c40313c221201110401b5c26b441aab401a7400a3c24a2c079ec0e9640093c248a40187c098640359c045840357c1d56c255240847c233e4033bc223a4012dc012b41859c21584104f41947419434103f4183b4011b41013410094010541883c2182c1674410714056941865410614185d4051b410134020940205c208300e82c0779c07750076cc0769c1f61c1e5dc1e3700d36c072dc1d25c1d21c010941559c1b58417574175340a474153b40137c17364012dc1c2440121c121941583c1b8240579c1a774157540a6940a614155d40537c16364052d40e2540e21c14194150941458413524003641223400194001140007400830098240c7940c7540d61c115c40e37c1a3640e35c193040b25c181c40013c110741083c17824077940775407694105dc155b41037c16364072d40e21c131940a83c1282404794047540d71c116f40a6d40a37c143640e3540e314001dc131cc128300b82c0679c0675c11710086fc106dc0661c103700a36c0f35c0f31c0625c0e1d0071cc001300607c039dc0c9540a83c0a824047940475c037340d71c0b6f40a6dc066440a37c0d3640c3540c314001dc071c40ab5c0ab4c03a6404a34049f40b9b40a97c068ec084940a37c093640335403314081dc071c401b5c05b4406ab401a7c039e4009b40197c008e40359c0458c03524034f4034bc024a4011dc011c01f8301e8201d7901c75017710166d005640046101b370193601535010310032500f1d00c1c002132768326b8225d79254751f2711e76d12d64122610f75d22f37222361d53518e310d6250ba211711d1611c0ae130830f03e0302001001000003f 15 5 8 10 2 5) (i - 0) t
      else
        if Nat.blt i 96 then
          (dagLookupFast 0xe9a3832df8b707db0b5e7d327482d187460d1833c5cd131adc226f0cba12d2bacc2a85a4327ca9a2a50c928e32c87aa1a27dc9d8f71a5b4965416b557993f044d8ef23344ba92d0c9ad1cd06c312c42cf098c013 0x119b45422902584094902364089102234087061b5dded219ab17ea92ca78668d039f8666e198f40d645e5840d0d0337e14db763040ca7731cc88291b98481ba3ce28e7694fd247a814e5a4fca85c06536a1442a16ad23aa28f20a3678e11db7a1080c2919b415ea94ca2e0a814b8adf9d84e2a4088d021c15a51442a151323b588e93855368d4d0541c8e60a3a7814d1056368c6d238a28d686198e14a3239828d9e14a77e11d9486315cdb7910854292683e0e09277949dd526654a8df82364a8a7810a47a0f8082482052379479d51e65dfd637d46488df7e36518a77c0a51609447050d81440a4fe0f7b82509e77a784fdd779684fd753e37138d93e21de0005bb5dded219ab166a903a71468b759a14262198f13db9035916163765640d0c4d10c882914b4416a9023d414d90203406d762b4866ad01a7dd289019740d644b58dcd59364bd80eb431c4616771584414d1943460ef5036404a51821dc84501054620f7182441d5186544185185dd3cd90529460850205dc20c4982d99e76675d99b76e5ddbcdc4836d98c76d21098736c0f4556110364281d0a591196104574114d0d4f4292d0a37da4da1935864c5001dd987343a1115991559dad6219578654f4846404df6636d0cb11582440d90a83daa090481411f50479411d53871429b50a5910d61384f4292d0a37da4d90235408c5371dd987115b5da2d10aab42a9d08a34567f4892109991559d9d61035740d4d3637d98db652c4020f6482436061979401d763584095d0237d84d901b5d8ad219ab4069f5c92101990359d856360461fa0c7c821e1e47775191c4636d1119473371c4d85d35130c4412912874471c0fc5c250a4578d15df4076d2ed74574037ceceb190ac4093092e82455b10a6842981155c44161014a405190a3e404eb0a2e454352e82455910a60461610a46404f92e83d7e091981465f73a6cd2da115614b9753c59d41602d4ad1d19153f4f0ec282e0f0352eee4579115e04574115c842b110abc456e1037f40ded156cd65a90a68d2999105840d29034640cf9033ac24b9150d4541d2eb5d7ed105ab4ba9f5b9ece65b4d924562d2e87415675e58d4d2b464640cfd033b09cbb5b0dd6c1d10b5d42d107ab41e9f5a9ec1e5b49924022d1087441675e58d252b494640cfd033b098bb010d4ba09156c429a110584052901464ecf8362a454351558440d9162442a0c3682411e50475435c75c6f429b50a37d74d90e35438c5001dd687115b50ded10aab42a9d00a3d0e85159fc423b488a455675b584e95d3a53c410b483e404df5a36c38a343240d4410a6c455611036c2a090479435c706644296433584115d04534353d0a4bc19090a37c34d939354e4c5001dc1c733ab442aaf09a54028f0ca1c4258326645567395880d5e0353c0d190137c1cdb0c2c456090a6c440d90a83c2a090481411f50479411d53871429b706644296430584e13d0a4b428df0936408d502314dc77491c 14 5 8 8 2 5) (i - 48) t
        else
          (dagLookupFast 0xd51736fc546fadbc16de9abe2a26a59a8499d9e4788e9a32486360697b35d8a6fb5be06d919ec5dd160b56114884e9d07a3c2cd4e3294b2c26b09812220861200c7651d807221634488085016505801030384007 0x10182451615a52564e9003623a090d81c91fd5679e91cd0d71c91bf1864e95615657560dfa336558d7a230e847099832620b4c81e81e74175d31c48f64235709758e595c953724cdb9635244c0901c1000c2a00466d10e9655239508a409610252229410236408b102244088d02154082919825519155604cc8d330a5520f9f824c9e79e78545d79d5c408dc8a36d580154b5e72d132abe6ea92ca74ca8d039f4ca6f988ee5e19035922d61034fe5937254a40cdf9a3640cd72530224bb991ce584b6003c8c010a83e52090479411d50a37e54d90a83e52090479411d50a37d34d915b5e4ed10aab42a9f458a21e20865e455675b58406d792b4552ad01a740d674658d08e8adb52b2d391abcfa9f41a329258a28ed062c9d8a26e189a5f23178a9592a1633f572994b3f3f220f8853a294d8a12c0fc54290a210010a58471190a3652cbd071c410290a3641c71040a410010aa942a250a5f209791558539451036408910a1c428450a07204190400428df6936188d45c31428a5001de40710017e3c2b8da9e1a851559dad60615716d4d154b200e90137dc0d90131c28707f06455678a588b55e2d534552d0137dc8d90131d44738e0ee2d647258ddd5f7753da12f683bd88dc4936d88c762210a073680f1f41d0a82428d9071c4102915b442a963ea1412290a89455605a51440d87b24428710a071e8190ab51e6d2199b17e66199742a3f8d82e31ce19711b9bd0a37da4da1935864c4592f428a6191dd98721917c0c2b8ca942964765840d3d034b4290f5c3340477661c4045f030a415550a3d440d90a1c4ce65048e42a0904774298d4b2f41c71040a466d133a21b669024e4087102154082915b5e2ed10aabda6a90aa71da986ca34567d159742a2c758a4561d0357e1555035316145154bd9d250337dbcd9033140c94742440c87091c4543d1459dc56114534651d19434bcef1b364b8a52e21e28452e05dae0c7282d85e76b75dadb76961dad744b37120db6131e1497852109c736b0f402090063414d90d1c4342901b48f6a50195451623152864f9023a400d9001c4004500071c01a3eb449eb94a968f609537449dce19648dcd94a30e10ba341c80c286b8c8b36902d61ab1933ba866da37a815d406d221a110676e159406b22401611436154c10d1c4341c542e1a04389585495e194f434dc6936864d61931548b4671de2072191b14c5b870ae1a0a1979199106a37d84da1935148c3741c402d46fb48668c5fa18667f609d4023f5c8e196338682865e46e77d0d8c6c37d84da1935144c10829dd0730b0a455676b58d21391543c242a3de25456862064101860b48663a3d828b0da35308d072030a 14 5 8 8 2 5) (i - 96) t
    else
      if Nat.blt i 240 then
        if Nat.blt i 192 then
          (dagLookupFast 0x9f2b33d64ecc80e89f30c3e0b6bf327a9ef029d653a637026d3e59b6320b6020b3e553a292a508e91fd0db20c73e5a76b0e161b28326060a0b46958828d2446c86110441e9034c45b70a2a12cc1c4c323046f078a0aa40c4800c 0x10a83e52090481d21fd047d411e504754e1c7dd6f429b50a592fd61384f4292d0a37d34d90e35438c5371dd9873060031a0cc582d1607457dd15e74575f71c7426d2f990c45930d63dc4fd092cc237304db9635e58c7db1d3007042030bc016eb5f6ad166ab5ba9d35a3f62896e9f4d66d6e97d96390359f65610357e5959035340d3d034be592bd33e5b8dfc6365b877d71cd940f5800456d7d6b442aad0aa74228d159ff52591559d6d61035740d4fd3464d8dfd536356d4d4b4d0aaf42a7f4a8f409f3425b428b33228c98631d7cbd5e34d64d258cfd5f3f5333d1bd137344dbd1252f0908520104542e0a2ec0163e34f37d01d34f33d01c8e4b19148258df1006058d710139d04e10136404a101245ae0fac82f29f11979465d501615ad7792394f0dfc536e48a13c254f0856bee58f9105e042b6163c858af101b858df0b47a40ddd0373454e74238594d9032840c916903f400914b5eb2d34da64168d059fe8e59638b4521faf39414dfc436edca1032540c87cf03d06650a59d356345564c53d314bd04cd011df0c73b60e5aed163aa58e59628a58dffcd7e5a95565364089169035a209466c518d94683f3a091f8147df52379519d51f71519b7cb6451964b35847d3d464b488dfcd36408d5023151877cc1c58ed7cab458aafc9aa58a9d62a3efe89629f59a6d6397f023bbf772c9d963592d161034ff1d35034b58cdfc83640cd7c63340cc5031df087101b5f16d164ab4069fc39edb259018759567c458f0949033bf047d01b5e4ad162ab4069d009bd0e656359e8d63c0524e93f6c1c2e6d4b8b4efeaf3ea72d67b419bcfa5caf8e2dd64b6582c54b3f4fcfd2f3e1d2c070a10e57f8d3cdf4076d01d0e4b38a3c64031101c3ecf09019126641148257df1546845591006040d71015840539013e404bd011c4042901084040f9291262411983eb2091981e7df11969e71a39364405855d5deed63924e4f0ff622f0b473be11e48293c09e480d19b443a59548e4ca29025f25979023e40855020a4080115b442a59048a41cd90224428550a0a467b95fe4417813ad057f2154c44570102bc406e1039125641037f40df0a77a40da10367e69991564d6d89035840d39033e40cf4ab3c40cbd031c40c2903084541caa0640c0d14b5eb2d105abe8e7ba3964164fa392ebe39028b4521fa36724d9ba858edd39033fe68f7612fd4c73460a40c27af07ef40d19b457e59549252e289266408f5021c57ed79fb4552afbcaa40e9fb88eeca28915e40d64a758c94f8893cc942901b5eeed15fab4069f4496ec648906640d67a858e651bba3ad107101b5e4ad154ab4069f0e8ed72289f8823d793a59e8d63983ec38288e90452095f7c551a1605c40561014eecc60a3b4552afb9a54028fb6a1c3a5bb08a235795f59e8d615457ee14b973ed10dbb62c2781901b5e4ad15eab4069fb69e40d67b758e58f901b4552a50096e9a51008e451615452474f90a3a400d900154002900074020fa6824c9e50975c61710e37ed4dbb400ece093279435c71864550dfa3364c8d7b230ec47100b5282d132a3e6e85099fd16750d9bd32675c8ec92189e844020fb3824c9e79b77401d50d71d71909f62ec1715437e8cd93235ec8c3b11cd700f5200428df4d36271791559ebd63453e406d792b4552ad01a7d32290359e8d63963e402c558a94069500a14025ba69423a310182435811458569490d3e408e900364009100154002bad8246605006146567ac584655f9f52400fd5d3bea4d90125d90542c0aeb81d0183eb6095881405f7636ce959102592516363150ac29198255d91575c4cd6133034cc0119b4562a905a656259588e4ce29008640a090280409810255409489250408d902244088c962240855020a4be091474451b13345450bd141c4520fac82416050579e8db3a3644cd85145d25161023fea0d90225eac8f6115d5c291982569915c604cc8d330a56a0f9f8255de7aa78409d7a25c408dc9236d58010083ea6095879401d7a164408dfa836e9c83550a4020fa682436075c7f559e50075c617363585595d5837e8cdb5400 15 5 8 8 2 5) (i - 144) t
        else
          (dagLookupFast 0xa3d33e4e7444c71970f283244647888c5713aa203c327835902a1fa5bd12784eed1dc98b8e2700edd95aa8b2b560a6b4e554aa7b749ae8858f8c1cb336d466b8b2d960229944ea496390161b662dc84d707530b1c0ccc0698006 0x42b0482a01053620460512aa8cd45081b2332446640857b905700eede415b882b61056420ac04097882ae101b98e67242ab680d5501a8a0a42dd880840d9019220320e10b08155f26a520a3f40a6fc00d91992a332142b6bc1ed326d30eca440b468567f26cb6f48e415168561f51a88e550d5e72814df2f1b203254064287a0f83412567943cebb9171011bf05364036ba4ad11955a01a7c99459326b79c30ea6e406b3a8d6380ab6964e4155282a954450a0a96df72836631443ba15584087c828e9081b20424e08ee85567712c219574147e854ef281b20a2542b6882aa9055320a965011c81229054320277404aa840d9011221583dc504a1de726b66f964414c28557781aae5e364044aa220f824123279510ebbd971011bf0336421079420903bca0775df0c8840df2f1b0e8831cf05c09e7813af01711bac83617072268e6371ca6d894d4718e6e05840eafbfd29069fa1037e006c8cc951990a1083dc10481de503bae666c41ac284175081be5e364044a80885085aee0b4d874c3869103d1a079fccd2dbca3906c5a1087d8272380e1081be5e36dd65080c950190efe03dfa9a828df269b2853550862800777e0e20a83df704811e5023aef75c4146f934d9055ae94b41bd488128d024fa0d9bcb93282a5f78c30dd484146f934d91d1aa3a31dd44080077330e283584f26ca09cc6cb90db5a506b0828e93c9b2792c4faeea0561401d27d364fa58366093f3cefa734f8e3bd9bf7bb26f64ddec7aa00df7c9b232354fc4bbe0713e89ef612dee07bd8006d5a204a3deb3a9ce6f724cef18edc8bfbcd246c2420a37de86c9e8d53d18a0425dc8409e477790e27913dc825bc40f72000f5b51e7683ca9877d2645a3c8b3f9326f214b8dc8e1af0c3a52471240ed371d66d8fcd71f988cf20c823a37c710af1a15df46db68bb5d0ae8693ce415888570f73612159118d208ba09393820a6042ab8841613723215424147c8d8e90a97a151c42a14854210a81e939118b208ba0f784121981432fbbb5c10ab0a2e5d4f0b3b81613c23eda46d2684854fd3c1de682fc7439b58291704e930345ddc857910af0215d04158885701055e215b842b2230a4101bfa037b414e1bb1b9082c2034642a8480cf9019d2152f42a38854350a8522eb5de1689dead1753e5b9e42b279364b2dc72158b45d0f96d9c60b327759dbcb09dd1f6ca365b424067e80cef3397e591ccb61b96c29085aee0b440f5681e9f334f20793d8725b0e390445a1087d86ce30199082cede58dd69c80cfd019de662fc9239b54291b04eef0342b6ba4ed10555a0aa741147bba850acfa0a8bc9115b522466c46d45f17cbc855672dac23a57474a7ba9191b1be663646c4b9949308056d4004e56bbb6d10251a729f4db369ca5f754726d8bdc90db4d7d051beec364066a80cc5390eeeb1c4e427b4c4b6980215b44154a9d685054b6e99442ab0840d9021220a154141482a0f74c120479408ea9d1c773b7a0a6d4146fba0d9071aa0e314ea3b99873030020ab519d688128f22d0a049f41737b6265054be488e41507b9a09023ca0475c8ae682dc772b7a0a6dc90c833589051be4d364646a8c8c5040eec31cc900780c010aac21036414b232d6106a7a0a4b4146f934d9011aa02314003bb0c70652f21559cb6b080d5d01a9ee4464026fb0cdb209222eb442b3c82a49174127270420b09c5190adae93b44156682abd0555a0aa7411468567f6a4b6458a42b0632209043ca157542ab396d6101aba0353da68c8d8df619b6db244156282ab50554a0aa546f4285675054b6949442b0481181052e215584087c828e9081b2042446e4082855050521583dc7048dde50abaa0a6142aba85567712c21957432a6828fd0a9da7137dc06c828953890e6a15c1414856d1055920aae4152c8122905432377742ae685561081b2042446e4082855050521583dc70482a05053ea377942aea2fdb10530a155d42ab3b8561012ba02534e26fb7cd90512a71210862a0c0290ada20aaa4154c82a59024520a8642b04809550128a10364044880881050aa0a0a42b07b8a090540a0a7d4e0f2855d726b620a6142aba8556770ac2705742aa69c0df6f1b20225404439a457048521083dc10481e0503bea077940eeb999b11c30a105d420b3b7d611c1fa103b4206fb78d90112a0221ccc2b924290ac12377742ab685561081b20a0a 15 5 8 9 2 5) (i - 192) t
      else
        if Nat.blt i 288 then
          (dagLookupFast 0xa58ba406a0cd9f469c8b93a48d59898f8806821881438083799c77c775896c656658630d61475f875b51580d541050104bd14791435142053e8e3dc33a8d35d332cc2cd8265a2505218e1ecb1c8915db134a0ed20c4a088f05cb04460287000a 0x2158323b04a59e54b3aef568c9cc1a91551e1befc36d72518242902bfa155f420b0815290a8e2150d53f4282a59054720a5f52ea281119021f207364b250828550506a0a0a41400a7f6924692918840478950994591215b44152c812492728a043e40e6c808b1050aa0a0d41408828011777215e442bbe477788b6da15d04159882af10add91cba42b2241a420f3f9107b414e1bd1b9053421567c9acc855932db1210584be94a35190aa111b3e83074854bd0a93a151c42a1a854290a84215072340c8540f785a205abd4753abe7b8d4d2158bd5f13abd9c82b320559cbcb1a8d2902a3ea346d5e85078fe0f1de6b2fcd64f8e4735786e5b0a45c13abc1f5781a019142904a85f13cb828e68540b88056100a52012f4024e804710088a010a402108041d506f29fba490f49edb947332483c4036a45ed20c55c18a7e454b90e5b5b476415f22cb3a8d620c2bc1853e40a5b911a0c1ff133e4026fc84db5b1420125c862b90c3706056410052784a7a414ec229cba527208c0188a77418e4539bea5b5e0c69c19c846589062278a4411382536c8a31820c2ff105e456b90796209a9459514f48c9e8f9019d447364a8508c4920c8ac190d806150600112ed293c252120a6a112fb52986652888923894ced297ba44350a4e412fb529866498889381888f745ae452dbf063720c6df20da49fa90634f8fe9419c846589062878f5041889e29104420a09c04597f4f4d09e9820c2ff125e406b915d635c202313e8307bc3cf20c1b4182c83048a508f8e91419158321b00c2a0c006e0b440f57bf297334f7189a40117c721761b390466420b397963792720747d868db0d0a2b9fc573bccc5f9989f038e71b11e1814804277781e43a1204bc8556757ac41957832a7bc51b241f20137ccc6d838a321926100ae332a828df8d1b2323546462800778c0e201a945d049e5c10534210584028c3ec9b20d0a15832170482a05053ea007942aea8556757ac41857830a7b911b229f20137d866d904907d0621583e2f0482a05053ea007942aea85567712c29357526a6804df701b60a0a42b6882a59053fa0a7b400ee855cd05361016a42ab0810f9051d210364084880081050aa0a0ae2f0482a05003c9036c42ab3c596149aba93534147e854ed009bf15364144a80484230a8330a42b6882aa9054b2048a42b0482a01053e20a6c408c08297149aaa93514206ca4491499020a1541415b8a0902bce4d6c414c2855678b2c2055742aa79a529051fa153b40a6f978d94992a9221cd22b8342b704120779cccd883585082cf155840eae81d4f332520d3f42076840df2f1b29325524439985703852007742ab0840d90508a0a0acb8de8296481ac20457408a68353d0525a0a37c9a6ca44d54898a001dccc39818010aac21036414148296480ac20457408a68353d0525a0a37cd26ca44d54898a001dccc398180084c164579c98e240990842c90758c8aaf9154f2627e424b20084418dc829b71435e286390474820e0450306400856d10552a8ea14152c812290544a1558520a2840d9461220a1541415b9ad10255e45aac9d4a8128f274ea7a9be273392239052c8fe584f49fc41353d25e48424146f934d93d1aa7a31e245ea3877618e64803c0601c46d118d5a00a3c99448026f21c728d59d46b08c55f882b23153d2ca48c53d18a5f0f4adc87c804df209b64328d6c4027879008ef0e1cd6c1d90c0f06002007742ab09cd39081b20a07cb8de829647dac20457408a68353d0525a0a37cd26d064d60c98f0d2c4003b9987321d08fa6642ab39ad620cabc1953de29d92119009be6636c8659906850aace5b58830af0614f72236423a4026fc30d88fda642ab23d4b9068c8ad090d96219244297c7faf11959230b04495c87a98d746c847e3f4f8649d63e3721c6c288a31f128fc2413640110547c868310a1f00082aa50552a00a142b3a82a5b4a4a0db8c42ab0840d9021220adb415ae8034d0ae7a0ac8d298c36af900b98e87242ab63d9690aac272424087c828e9081b20424400408556783ac21957432a6828fd0a9da0137dc06c828950090e92731cee5a4d6c7a2d21559e0eb08655d0ca9eed424147e854ed009bee0364144a804872750e4c991bd19915572626a0a37c9a6c9e8d53d18a001dd863885567842c21957432a6804df701b70b4d4146f934d9429aa84314003bbfc7078ac64e57dfa9e3c108771b8ec36e146bc24c7520e8e11c 16 6 8 9 2 6) (i - 240) t
        else
          (dagLookupFast 0x944d21ba27e44458424ff49fa23d31769ee8a5c1836116a4ed02587caf8b5dcab4b95d629b050589d9926aa3a9468686390b0a0a63ca67330d8719ca2fa054d4a0492ab240a3d587430c90159c26283e7064c08a00d200d6800d 0x8019d0a2c254524a874800d9000514e82464f3a91cd06b0e185fc307a950df519b23235e88609e8973a0e20013c3000802d4a85a232a3e63428ca7fa1cea0d8b4010f8621b21c294d8429f048c9e798bbe437341ac39717f21ada5437d466c8c8d7989820d25410439d0710009a0001c22008c9dd06ae2053646460834712a54a54a5401228023900c69458c428b095149191f2543a4006c8008d0008f4210400148001ca5832000442eb3d05610babf3d524008e8d90d2a1fa5f3be566c804b50092f2723d4c228042c048520109d5c0e8041509c123274464b8844010bda254aa4a94c9523919452548641caaa99489f28205454ee82838d907122a6232904483829040221483e8304815a502b2eb5644a8c297d749b1b2052d41c4bd008d0285e1a0a40a12a9c150033a14584a8a4950e9001b2002340022800290003a008328b048c9e5193af3f73c307a950df5a9b23235e76609e8950490f2f1c40026800070c0014a8329305cc5e798bae5c61c86ba51170a39b94636d306a4f4c32e12eee2126a3990c4f21808080042ab3abd63242720a3f42a76854070800217b441d428ca29072c20e5241c6c838910711a0e0a4a96bcced11955f31aa4654e8ca8d194fa329bd31328ca2e0cc3a3a59282b08e8fd1d1de65394746fcf8db981823a2547443cb0711d09a3a01c1e0085ed12a5513ea849945ce681194570576e6e65cd0a90711a0e0a4270495191193021123422149520f9ec123279e78f08c9d51930c195de76b8a98dc9f1b2a62554c42a98070c8022683e750489de513baa286144cba8a8df9c9b228254544289807190021e83e0d04882079c3fa237943cea881850f2ee7f584407e888df829b2232548c4287807170025483e67048c9e5193aa326154aba838df9b9b20e2541c42838079b0027983e6b04a91e53cbaa6c37e686c952d799da232abe65548ca9f98d113da0ceb344f2611945c1987276dc8e9649fac730564747e8e8ec9d0c139104740383c010a5a205aa26d504d23102a6a0e3d40a38814590701a148240ad8814710041f2b824a8f2951d506b4a0065e5ec8838dc9b1b20d2d41053cb8810005e180a54638a8d649a2c23b4754686a8c2f9685201b5d2568952ad00d3e74a226b408024d00c793384474b24dd63962b2004746c87a60eb3615a010bc1c1590c110c2cf2a584209e8412d0ba1a183b4203b85c71008ba180f4020bcac110c41f2a82420e2841b50c32f2963420c286175080ee161c40a2e8404d0c07a0e05544b3ca56107a7a0f4b41e7fca0f5078ee151c41e27c9c03384193182cccf3999d73334e6665cdcba4bd6f379b93036ccc5b998a79310e5a0b00e159b014af4195c822b0f255dd4a6389436f284da48d8486ae953372a26c500d49c188dc251a0424c874970e0af131481e0d004028020ad74039e82aa50050e949442ab0828e9081b20020d294ba4a7749c2a1559e48b08655d0ca9a153b4026fb80d90090a15b44155482a59081b204244156ba52d10255f25aa4094e8128f22d12049f4113682a5f244720a59250b080d3d01a5a0a372546c820d76c19a0a3146c3bb0c710ada20aaa4152c81229352aa1036415ae4a35901e7a15b7c856c856d1055520aa64152c82a39024520255404a2840d9011220220d473babe150ac1f248240af2855d726b671a64414c285575029be5e364044a8088500dae92b4465568069f91d164c9ae330c80d6751ac6964ed873bb06150841ee08240ef281dd733367186441ac284175081be5e364044a80887244ee9482408f3921dd06b8e5c6f4146f934d9191aa32314003b9987094ce92595259064ae0b22bce4575c98e3909b491b210c5c24e6e498db4b1ae9631c823a490710ac12046842ab0a5d450223207364b250828290ac49218845d04a69ed053820a68420b0981294b1f2151c42a228541d05001099045d07bc2088a409117d1b4e1b99a0902e23c59dc0b028d2b88a363a1c 15 5 8 9 2 5) (i - 288) t
  else
    if Nat.blt i 480 then
      if Nat.blt i 384 then
        (dagLookupFast 0xb986b512b1cdb142b005ae08aacda985a64da38ba14999de968d8edf879d83517b6075586ce2690f649260905d4d571953104c1c4b04488a43943e943c88390e34d132892e902d452a0d27c9211b1d4f1c05198a17490ee20b4e0693030e000c 0x4f307d960958bca79755606fd90d92fdaf4fb44a957d46a901d3f63a23014080a4e2bc797f76406b3d2d6101a3a03432fc5480c2f128574704d2d3a8020f534123279400ea83585002ea3037d466c834950410a0001c48008282905019349c40a8c854710a8397b064146fd88d9191aa0425414428004d0500e0300c85524ce510aac97a584a8ae8291d0aa1e453e2f278804b726122150bc1214866d125c52023940446808292a5ae9cb446547d868901cfa028b8310e80cdcbb9b203254064280c071180219b44bf5483a7954c9202494048c80915011ca022f40438808290cda233a24653483a39012c2024e4041a8080d010025fb5d3968952ad01d3a54a3ec145a62590149c188f4a917d7e2901c3a03592eab080d5f4cab203474068680cb75d13a0325d2c49a648f300aa030bc441480c250182a03012e800806d7495a28dab4034e8028f21cb64c8a406b39196101abf4752ebc8da58f8c65a98bb4d23578fa9f20d1983a23053c4ca5b20c9e3e8f2f9158fa1cbc431895930cb18fd5cc0ab17d52c828fb450cbb1f63f3b2e6758f8b458158a5270942b8f82c078563e052e408842afae54ee0a5ce13c4c671084dee099dc12a8024fabc8f548d430b3d61610827a104b4be8e9790f619f2183bdde759c0bd080ee201c402368045d0c07f5c0e4020bd5c13ad2c96b58dc09fb812fa7a3f4f43dc07fd50ec2497e501d01c39b146f628bee013ea81fb80276282a10b5ebb6999a5903c9a078fd871a9522d2fc3f5b8542107d720903baec374d86e7999b103b4a07654a8c28417777ada1037eb26c81cb50394a5425ea24697c87330aa070bc0e14990255582ee0b440f57b0eab61d4e669640f27bf2350045a1059cbcb081d1d03a1a033f40677d64d90396ec3274004bbbc7f330aa070bc0e14804250082a18b5eb568842afacd5210a7cbd4d9be79084da1097461268623d0845ec38a4310fbbe190827e5e4d42097b792501a3f4b4540687d39073797a101dc3c389946d018ba10134301fd64390184a0305e96099c5450c1be21364286a850c50c16aaf294304aabc850c8da1917430268bc3d5784aaf05eb1065ae08983a65e71cbcdbb11a7a9b2e5e61ea6ba120bf2f0e80d1cd8837b105f2f09f530fe9c13d3817a3ceec18d40107d5e092a3ca007541ad280197a92e23037d886c834b50414f4d204001787c2b704120779cccd881da5081bf563640e5a81ca52f90e661540e17d54290002f54b442157bbea7374f12f9c42137c7257a94921859ea6b08413d0825a5e434207fb0cfb779e9683cdde759b8bd080ee1e1c4022e8404f778770c004bf6bd3ed361d3254a3ea34480e7d0149c578fea08280cdfa59b2032d40653d1c810185e1d0a4bd6bd3ed12fd5a03a7e4d3c80a6e2bcbf4d924bd1e97e2fa64520387ddf0c80d67a72c2034f40697d1d1b3697a031dc3a3880c5fa38b203134061fbbc390180f4b00420b3d296103a7f491c4036bb16d13255a01a7d872c592538dc726559d88b1b092900daec5b4557568069f364f2018f40117d222b77c320359d88b1bf93901a1f47424067fd1cfb779d66c2fc023991000b84196f822dcf25b5d497361246921cca5a584b3ae96c372d46c37cb46894966252ca4211c541c0580c0a2c61258815023fa0477464de82961051b2322f40e38810010554a54a1415128297cb02f215584a8a2840d9191220a11e8c20828290503a04002b35253e874a48a1559d5eb09515d2a29a0a4742a8657ce9009be70364025a804a50a85e120ada8088ed67a2ac2aa4f42c7e8ecef938e2011347603870036b2c95258e66afccd4f4a23e9343d2677a48dc989b6922dd24525749349108370b01615a4c15054120a364645e81c710200215b44154a952850548a048a41512855612a28a10364644882844ad8820a0a42b68952850ac6a0a8642ab095145051d210364141482ad4ad5a2329be63328ca5d0245a0a87da90a5660b2739a3271e62de81187242fa0a37c9a6c8c8d51918f322f4084a828852a0ee661c4c4269503d0500e0600c9d5390e65052c956584649e8c92d021fa0a3bcb86680477330e201134021e828070300205a140aaa828f5081b20a0a551328121b244220a82408ee8c9bd052da322f40e38810010bda2a8a24653483a64a44c20e4e41c38838350700215b5dad6882aaf26d520aa72ad4c9528ca3d0a159f415268563d05459558a42b0e8e95f9f2aa3a5327ea28291f26a2a1543cb6828e8df379b2632d474528e894aa1223a2142a17840290a84a1505da80885167952c2144f4289685d1d0ba1f453e45e768b8770d8e22e1b45c2e8b83d1702eaf832a505a8de4a33beaf75c9ad3abd9726b0eaf5d26e6e4c0db5196ea329e7c4bcf8872d8580a0ad5e13abc1500da254a94034a8024500c6a14584a8a48c8f9549d2003640023d084100052000740368952a554d2a008e4031a53a310a2c254524a874800d9000520004 16 6 8 9 2 6) (i - 336) t
      else
        if Nat.blt i 432 then
          (dagLookupFast 0xaf48aad2a70fa34f9fce9bd098cc94529383920690478e098b0c865381d27d5279ce75d070d46b956a066886641262085fc95d8959cf574a5587534951484eca4623434b3b60349b328829a4294127c6209d1c9018cf10230d8a061e030c000c 0x219b44a95492e2bc2bb2292bef2548088d0105254b5d39688caafb0d5203a7d374480a2e0c439a26e406b26b96312ab2033f40677e1c44cb0820301c44008aaa51552a26a144d2dcea511348ad18d5a0b089cf9151d2263644c488985513052260459eb3e2d610caba264759e868a8fd679df69365a25ab4497418aad10bc6a14b44256882acfb4455548aa99154b2278a4550c8095514a2acf4156a6c80891150aa2a0a45408b420fc5c122979e72d88a5a514b2a2a6159ebbda0d91496a0225d042a8a42f1a052290959e0a89a0f9d412277944eea8a185132ea2a37e726c8a0951510a2601c64006b20cd5c178a79f14ebe25c4d43278961f0eba6a8dcd49b69635f124be2084c00e787130a007e1c040a0064d764144685429051be4d364084a828850500e030034adc85564d32c20a3f42a76854070480219b44a954b3a8bc2d024b8a59a57dd8a90111a020a59107e1a09653caca7558ec2b2175661bf85365944ab24856400f84004a96ba72d11955f61aa4074fa6e8bc1cd1a298405170621d01ac9a358c4aac80cfd019df821132a2080c07110021eb144552896950f50a1e96e0d2887a4512c6a2582440c089161101f2223a43c6c878910f0aa1e0a43c09e06090f34a1e61588b3e01610caba22474d086878fd621df673644a5a89497400aa250bc6214894251282a2583f030488a0512bee7f6c43cd289595622cf7f584448e9a10f3f8aa250b02614b12d11155221a64452c88e290f432c482446c0809551122a67415666c80891110aa220a48c088920fc04122181442f3c15b110b4a2165444c289177bfac221474447fd98d91096a0225cfc2a8842f18052c4095860a6820ccfc177e81efaf3c79d7bf3893b64efcc3c7974cf2c77e3f33a6e670db4b1af7d25ef8425fc738f0984f03e3c02048010aac988584148e8550d0a85e090a41507a5209023ca04754146f928d92fdae9cb44a957deea901d3e91a2405270623ccd422035930eb1ae95901a3a0343d2c7480c2f1105199024336897a89614d7799849715dd9b9012c2021157f07dea095f3cabe7557edab04dfbc9b2be31ef038aea0fbbc12b979574eaae9b55e1bf763657263dd4715bdae9cb44bd57dd2a901d3c189fee735dca48cb4819566406b265d6101a9e254ec446c9b2a54152a79994f31dcd63141ac2733e4d8749e4713c8926959ee2b08653d3c9fa693beca38a084d34da26caa4f74c9b2395245279864049aac071010928383ee3049edc79a3226c61506bbd907101099938332505dc1e7b7baf5e69272b8644dcc81b6962d2fc1474ad4e85a69bab39d558fe9f4dd19b7a2d37366be68d6cc9a7983492c4e23b4b4590f87342de66db8e6ac9c958c7eae6d558d92ae3f3fc7e765f4db1f928a61f330398fc4cca0918f1010a1a1300f1f80810004a9528025b534a2018d428b095149191f2023a4002a800290003a5fe3479be8037100edf6bdaeb9ac807434967201cb4798e80313536123cbf4290497e012fbe254684bec88018101ae2014d40292804fb861e201394025e80471008b2010e402088040cc68121983e830486607b54074f7c402e29e1b74e3421965d38c8805852eaea3c4fd8a9baed251e1fee03dedc73988bd1e0ee261c4782fa48591e09a3c0f4780ba480d0cda20e964a114809490112202234042a808290cf725fe440bc097f71086c23ad04618885701015e201b84070080dff5d3f2037ce96f4815bd3bb5a03682eecc80d9101b1975624ca9a80d25019f2033de967880ce50197a031c4062c8d8390183a030440606628090a8e219b44bf546223125c52021cc9428852d7a0da205ab30b5597a989bcf2059b40b2fa8e4902c797a8e405168521d02a7ec44dd509280cffa71ef6d390965e81477020e20517c8c2c8144d5387987074060ba680d0a5a2059e40b2c81657544a2188d4671297a150a412057426ce4815ad0a2da052f40a3897c1d0041f6c824a8f2801d73a3620d69400bbac5152f9bea83651c5a97c87b01067415c3e14802d7abda254a3ec1429527fa3ceeb19641b268023f58c770e8d309188021f77c2a0083ed704951e7b03ba0075ce8d84d5a906b4a0065e42c6801752f9b9853641a5a820a52f90f6020ce82a8002f120520005eb96881ead03c9a1059cbcb1b0d5903a3a074340e1781c292fdaf6ab44a957d82a91653ec3a64a94680e7f964b2029388f1e97e1d01acf4b584068e80d0f6ba0a033bd3275d1ce5019beba364065a80ca50190e9920ce62a80c2f0e852030544d07da6095a3cab475450d2899955a9bf68364505aad0a51305e330a43d07d9e09593ca1e75440d287995599bf66365645a918a50f05e2f0a 16 6 8 9 2 6) (i - 384) t
        else
          (dagLookupFast 0xb64eb544ad21aac9a5179d209bc5969591d389e0868d819478a476496e9f69d3629d5aa0561254c553c44ae445d4409540023fc13f813c8c38cf358d35413501320c3182314131012f862e45295420251c8e151e148212880ecf0b8d08cb0023 0x946d119cca508e5cf04945dd28b7a3264538b6940d973182d42f4a0389400d2800219b45a9148088d010525fb5f5f68952ad01d3a54a34573e5065901499138f4a31677a292fc3a0359d34b080d4fa5a91b3514068e80d0d019f9dd3d4066fd2cd90196a03294064a5d093a59185e15406178dc290184a0305433688caa907472025840472808bd010e2020340400867b92a7220ae04a9b880f611d64202bc4a97080e0901b1a035b406a480d44db28203454068280cd90192203233b64480c550185203044bf6be42d12a55faeaa4594f936992a51a2b9fe7d2c80a4e0f47a028b4bf0e80d674d2c2034740687b6505019de9a394066fae8d90196a03294064ba688d0190e8515406178d8290184a03054dd048d5b172ac2335246a6c8d60fd6c126f814defa959e51abaa6f7146adbb9d911aac9d858404ae8094d37a7a354b4046fb64d90118fac3046a3beac71375aedab4537569ba9d1ad1a6e9fccb2db6228ebaf20359db2b080d4f12a97aa46d2c7c9b8df6b9b6c62cd8c48796d4f25a69bab3c355ea69cf05369ba3c7f3fa6e6fd44b9408ed2d1644a1cefac9dc58c7e7f8fceceb1c9da373b26d8fcc4da981b22fc7e4b8fc871f8e9811cc7e278fc3c2e81e3f0102a008c9e125b7a326452eb692d6125ab24b4d4966c92c7d258e24b124960692c012a5524ea14a92ca6a35194524e8949cee9397cea2f24e5849c82938f9271ea4e3649c5893891270aa4e0a49c0e92c012a72254e3f47c48677d2a6e254dbf27b493f512a699b0d24a991ccf190ce1911bf4a942682812fc1254804a8fe8c98101ae25f5b3a6b497d612fa0a323e4be7297cd95b961932a42a4e8c8914a0f85b1543414950110aacee2585c6ae828fd0a9df49364024a85407050069ca133f408660fd0c121981d3901e41fd0cb4a19654a8c297577d3adf4f584328fa7d052a1ffa639d386c864b74e161922ad264e95097d2921d122f483f9dc550c85e2b0a4321297c152fda254aa5bf53e82a12a50a549649714b7a252a3ba5f584be828c8f92f9ca5f3656e588c8912a1185a1543414952d4e7da232a3d3d45e3e8799472328b8b50e9520fd1c123279ec2f1e89dce43b23271ec2dfcc9911930c5a5dec29bd44d91892ebc1fef6391684fba09059038b4038a8010cf7254e4407c09537154ea203d3355a4857411d64202bc4a97080e84ced020380406fe6d9f901b3a0363406b080d05019f203394066c80cb0c895215274064880c8cba11203154061480c11275a24ba14973c92e6525c724b865bd048c9e12737a326452eb692d35259b24b1f4963892c492581a4b004336892e492a452024540438866d125d5232a24040097ed7d0da254ab38f549528fc6511aea13534069a789fcb202932211e80a2ce64525f87346ee671dba5ac2034714e8280cfce51f1cb3930e6c80cb4cb961902acb64e80c94e51269a230b02a80c2f1105203094060a9360fd04123281464fba119124b0a4d5d5b6b3e7d63cf212db3f5b677e74ebce19f9c1c49a27e704b4201a4d01f360097ed12a4b2548e38d1a70631194525f854bf04951dd2a3613e6a490c68c981242da54554be6c978b11912254230ae2a86828e2330562e0aa2815052434144978826df0d590e2ac413568269b0d508e21b41a1c8262414c0a42da449aa827430d659194941377386bc719613d2327a3ef2e79068da0996413240a42897e092a3ba546c464c095154dfa2a5f364bc588c8912a119bd1543414b6420de0a1bb1490b05125e209b7c3564380b104d5a09a6c354237e6d0687209891ba0237698b60a96b0c2d818872b10e938de1b4353437639e681a1cc143a78374886f4dbcc8825483f27048c9e74f3c23275464e3ac9bfa23223261d649a6f8f52a1b9c1364f44be5c8fcc0e41313f2c246e40fca80254b5f29688ca8fc7516b2a14653fcc6391945c1887d2f0c70a14dc4225483f27048c9e7b0bc79277390ec8c9d51938e9b6fe62c84f5891930c185de40b7a6d352a1b9c7364f44ab5487488e41813ee6241440e0c00e290043368952a90150a0e9646714809dd012c202414046c808b10112202234042a808292a5ae9cb446557acaa91653a32a3f234480e7d194de2599e611c80a2e09c3e256f406b3d2d61019fa033bc4a7280cdcdb1b20325c4a4680c875d0e20313c4a259d80d0180e2800433048cc010cda254aa5a91480915011ea022336844808292a5af90b446557e3ea91653f8ea2405171661d01ac9b3584067e80cefc691a0301c4400a52d11554ad1a544d4293e5b9d4a226915a71ab4961011d24f3649e2a93c294a5a219a549f2cb4961139f2023a49e6c89891278aa4f0a52a0893ed4d8da2a8a3c8b42aa27f4b4ea1b9bc99339d6390dc5a4f8749f066c209543cf8a77550ebe1dcd0db8f896fceac84f1890db0f895f49ebbc7d6d549bf8c364646a86c955490f631c49e279d40d2780e2700 16 6 8 9 2 6) (i - 432) t
    else
      if Nat.blt i 576 then
        if Nat.blt i 528 then
          (dagLookupFast 0x9e129a8e91a491028f478dc68d818cc3871781d57f897c0e7a4775d2719170066fc16f03695769016843670567006682634d61485e0d59534fa74d0a4b0844d93f953c4d38ce3689309830022e472897250e1e1c171c134f100d089e04cf0013 0x401b4454a94009e4019d40096145944018d400894006741458454524323e4543a4003640023400154000a40007cb3824327940d61c183d45437ca33643235cb23047a2540921cb11c4001340001c1800400b520eb4432a3c97a14329fc979dc188e20d8c40083cb38243279c9777400754006dcb16ccb66bc18641446240d614005dcb65bc243d45437ca3364323543231c973047a25409214001dcb11c400134000fc180340001c24002085e06b14207901c67a4056e48e6620b3c06a2e40a06401824006c414581c5524003606914068021c450208220671440083dbc8240d8140d7d81879400754006dc5c644005920958818578185340d4f4004bc5c4220737ca33681835818311c3304001dcb11c06602401b5d11b4818ab401a74019fc4396c4c92c4c8a2065e20a59ca35881857818531c252c2446d133e40137d0e36c412cc412406514454a914e94400914006741458454524543a400364000acb36745f59cac584545745453d935248e4745f3b40137d6c364012d40121c8615dba0a45482432641fe3d4322f4541c1fb0340c0045fb4454aa405a6454964328a1fd674545545452454511c15048e4545f364322445423202221fa1541a0a4660841483cac8240575ca36c40569454614145dca34540537ca8364052d45425dae2345f21c6115c040a4d509401824006c414581c052400361f9141f8021bf501fe221f71440083cb38240d8140d7d81279400754006dc1864400591ff58812578125340d4f4004bc18421fd37ca33681235812311be304001dcb11c1f6021f8441f76e1bd501fb2240058414361bc3040d1c40d071bb2e1f810dbb58452578064f40d371f93680635806314522d1f71dc881c8061b1ba16c870ac8682806791f6441fa37c6136806351b930c741c40083dba8240c79400754006dc186441a37c043640c3540c31d95304001dc1f1c2048320382c9779cb675cb66d14d64c24611fc3d2013720036c9735c97311b830db925cb61d1841ccb6131f5031f400220b521cb4c9ba31e1a1c9b9f2189d20f8ec4c8bc418720c86205851f38421b8321a82c9b7921677c4175c416d1ed6c1ec6b14c6414362c4c61c415d1155b2123721136c9b35c9b311b730c4c25cd221c411d1831cc4113c410f06403c41010170042e83cf0824ec81c94784156942e65d5c5843c4742e0bc3a0a40ab4404a242d9a4048e402334071c404034040042eee415e44f2dc4f1db415c840abc42b7f40a7841577c4d76415741a6724156742e634105842b3e415364152740a2440a231f0224151f415154150a41504cf0b4405abdb8aadb7a9caf96415934158bc5e584054742b3f1e9364152dcaf2741525c4d23caf1fc6b1542e0bc390a42e0942e05400b5d0cb44f4a34f39f40d8b40087cb1864f237db8364f2254f2214f201c3800401b5c92b44f0ab4f0a74008b40187cb6864f159db758db64e4003f4363b40101c0c00415b44f0a140a964048a41558410364022440a1540a0ac94b4404abc45aa404a34329bdb699c488e4048b40a591eb5842b4fc964d4043f40a3b40a37c4d3642b354042540a21cc31c46213c480340a01c03004151c41503415591e95840a4741543c423a4150bc0a0a1f1b4c42abc41a31eda21eca11428ec428b1ef591ee58da857c424f1ea4e1a44ac423fc403b18236c3e251e81cc421309b0d06303c400101600451a9451a14549649d8d4328a45189451584ee524ed514513640224451154510a45000454e4454e3db0e24e7df454db419d7454d34eccf454c8d33c6419c3114bf45f8246e634326042c5c45f5b1e65a45f5845452454514323e4033a45f36432240611541a0a4540441983daf824196941965cda63454614eb5ddb55b41959d905841953c9c52d905141947419434543f45d3b41937d6a364192d41929454254ea21c77154190bc2b0a4190945f0545fb4454964508a4e78945f5845452454514323e4543d45f3643224454230601541a0a454074e883db482432794e8754e4714e86ddb16445437db33643231cb2304e81ddb21c454b51e3b4d318e4328b81887c97861e28445483db0824327943275432714326dd3164432618185d45437dae3643231cb230d8f2f47a254d5214541dd601c431134540f05f0381801c2a00c4ea1c4c99c4555c4c4d40a37c4d3642c314042540a214001dcc31c400134000f40a01c0300419ee454e442ce043ac8451bc454b840367403634035840352403514033d4033640324403231db22403154030a40304 16 6 8 10 2 6) (i - 480) t
        else
          (dagLookupFast 0xf44bf08fe95de6cae34ee187da5dd221cfc9c95ac60dc1d1c0c4bad8b74eae25a69ea2519e8f95e391d091819006895b81607b19778e71d76cd4698d62db60895c5157d24e664a8f42613f0d35e5330b2928251021cd1d5212ab0965068b001a 0x4faa140a9640a8e4043e40a3d4103640a2340a1540a0a40a0440400415b440aaa40a964048a454554545140a454154141036432244542040a1540a0a40a0840a0442eee415e4415df23fde45fdb415d040ac4415c323ec245f7f45f7b4156f42e6b40a604155fc4d5e418584544645f424543e4153d23d3c4153a4152f4151c4151a415164150e40a0043235432314042540a214001dcc31c400134000f40a01c0300c41a1454574545340a4741543c453e40137cef364012d40129c412423b224150bc090a419b4454aa44ca2d39a044b8ad05764020a419ee454e4403e0402dc40ad8454d443ac8402bc454b84037c4037b2397a4037840377c9a7640373403674036340358415414033640327403204031f2361e403154030a4030840304454b5dd0b4432ab403a7402a3214a24329f4329b2139a42b971548e4028b11b87403531ca514034f1db4e4034b1ca494033f4033b40337c963640325403214031dd4b1c403134030f0ab0d0740340301c2200419b440e964328a4023e4023d402154020a4020440200419ee45fe4403e043ad0402c445fc0454bc415b84037f4037c1cb7a4036f4036b403604035fc9a5e403584034640345236444032f4031c4031a403164030e4030045fb5c9cb4454abdcfaa403a7402938188fdc68a4034740343c963e4030bc220a42eee415e4415e0415d0415c840abc415b84037f4037b4156cc5b6a410584034a4033e4033a4150323202415b440a9640a8e4103642eee415e4415e0415d0415c840ac4415c040abc415b84037f4037b4156cc5b6a418584694e40346403424033e4033a4152f4151c415192321840a00415b5cd6b440aab40aa7408a34159fcd496c458a403574035343637d5936cd02ccc624252b5251b4250ab24faa24ca724ba6212a31ef9f15396127931198f2488b2408a23c8723a861da571d9551cd531c9510ed470eb450d3430d2411893716c360b72d0a929238252372423521234200731503a0b01b0a233092310523004414abdc0a9cf0a5caf9e1529c4159bd2499cf09541593dcd91cf08d41459d58584144f4144b45f4745e43c4d3e42f3bdc13ac6b2f42e1dc3c1c42e1b42e1742e0fcaf0ecaf0842e05caf04d415916b58cac4fcac4bda147da143ce23fdce3b0722fc5f1d01a1ccf01bcf017cf013cf00fcf009cf00541583ce2824f97941575c4d6c40a694155d4f937c5e364f92d4022540221c6915c090a41509415b5cafb4433a3caba14029fc9a9dc4d9640a934158fc4d8ecaf8d22c8c41583dcd824547941575c4d6c40a6941565caf634155ddcc5cdcb5b40237c5e364632d402294022540221dca20c69154150bc0d0a4150941505ce28240579c4d6c40a6940a6140537d56364052d405294542545f21c69154150bc0d0a415094150540a0a405a140a8922950415394103640a0acf0b4414abdbea9caf9e4159b41593dcc92dcb9141459d53584144f4144b45f4745e434143fca33ecaf3d22a3ccaf3ac6b2f42e1dc391c42e1b42e1742e13caf0e2280045fb5da1b4402abcabaa454a7c4da6454a3daea242b9fd3e964029381e8f4028b45f8740359175584034740343caf4140337d4e364032d40329c9a2740321dc920c9a1fc85154030bc360a403094030545eb5da1b445fabd3e9e4029b81e9740293dca9245e8f45f8bd8c8acaf86d6d584034f40347dc946c9a45c852f4031dc361c4031b4031740313cbd0e1770042eb5cf0b4405ab42ea7caf9ecaf964158b42e8740559c5e58ca34a4033f4033bdc80342eb5cf0b44a7ab42ea7caf9ecaf964159342e8f4158bc4d8acaf864a759d5358ccf4e40347403434a73fcd93ecbd3ac6b2fc5b1cdc819c4a0022e8322d82211791ee751516c126691186522b612275d1863716a360b62d0a8292262522521071150390b0190a2240922305432a14029d40d8e40d86400824327740d6c4006b40d6414b62405364323040d1c454db454d7400c8210c6400c3400c0401bf20ebe401b4454a94009e4019d4009614a944018d4008941458454524323e4543a4003640023400154000a4000722106400044f7824f6644f75b4f7584f73644b2f4f81c4f6034f60045db442aa94a9964a08d4a88a402894025f21f5e4025844e51402364022440223402154020a4020743300401b4454a94009e4019d40096cae944018d40d8a4008941458454524323e4023a400364002440023400154000a401b5c92b4454abdb0a9401a74019fd0c9ec929d1509614994400934018f1178d4008bca68945f59dc1584545745453d945240047436434543fc9b3e45f3b21e3a40137d57364012d4012940125d0c2306f154010b0180a4010921d0740105401ee454db4a9d7400c0401bf204be454a914f944009141458454524543a400364000a40004401b5c92b4454abdb0a9454a7c9ca5cb396400934018fcb38ed118d2038c40187c928545f59dc0584545745453d93524004743643c4c3e45f3b40137d6b364012d4012940121c86154010bc3b0a40105c4104419b44a9aa42aa94a9964a08d4cf8540258402554023a4023940236402154020a4a9b5c9cb44a8abdc7aadc4a9403a74a8a3dc6a2d8aa1217a04039f42c97d438e4028b4a987d228540359215584034fcc74d4034b4033f4033b403372193640335c4c334033140325403214031dd471c403134030fc600340301c220042683d3a8242775428614265d42a37d39364282542a2142601c8100454b5dc5b4432b3432afd8aaed89ad217ac4329b43297d9296d318e4328b81887dc38545483db0824327943275da274dc473d3164432618185dc975c45437dc2364323543231d9230da22f1c82e47a254d5214541dd601c431134540f06e0381801c2a00419b444caa42aa9d39a84a9964a08d4338a4cf8540258405554333e4333d4023640224402154020a402b44339e4029d4338e4338641982427774a86449f5b44b2f4331c4330343300454b4432a14329e432954328e4328620b85202844548244a774486b43264148624485b4322f4541c06d0340c0045fee454dc454dbdaeda454d8403d7215d6454c8454c020abf201be432bc402bb214ba454b845fb7c91b645fb4454aa454a9dc2a8405a64f29e4f19d45496147941168d4328a45f85c41844545545452454511c750405454774145f3643224454232132206c1541a0a40804414b5dc1b4ca396405934058fca38eca38d2008c4548bcab8945f87dbf8541483dc08240575db874db773ca36c1466a4056940565ca363454614145ddbe5b40537185364052d4052945425dae2345f21c61154050bc040a405094a705401b4454a94018d41458454524323e4f53a400364000a4000740004400b5210b4432a3d31a14329fdbd9d40d8b40087c1886c438520d84cb38243279d317740d61c435b45437ca33643235d313040d2540821cb11c4001340001c1100 16 6 8 10 2 6) (i - 528) t
      else
        if Nat.blt i 624 then
          (dagLookupFast 0xcbd4c989c4d3c013ba57b944b7c6b48dabe3a7d09fe09bd0990b929a91848c5587547ea37b0e7a827945764c70196c8e6a0a625f5b9b590a4fe547a1415938a3360a334b2d19261c254321ce1a1f19431709140c134310ca0cd00a0b01240004 0x4ea83dce824ea81da67c401714786d505654ea61dda60da45cd6e5843c4fdde46c622f43c1dc051c43c1743c13c920eca60042e83cf082419814197dc936c43c59ce058c924acbe4242e83cf08245f8145f7d42e65ddd6441561c9460c935c43c59d5458ddc4643c4343c3fc923ec923ac682f03c1c024002515922d581e4571d0530f3470d4432743f2713b18b3716f360b82d0ac2926f2526e2107c1503b0b01e0a26d0926c05454d3454cf40ac8262c640ac3415bf415b440aa640aa5454a140a964048a40a8924588415584545140a3d41036432244542040a1540a0a40a044057740a5f4103640a0a405a140a8940551269504103640a0a454b4433a24329a4328e45458432514324e43249454364541c4540d07b0340c00415b5cd6b440aa725aa6dd6a5454a3dc5a14159f15a9640a934158f40a8b24d8ace98941559caf5845457454531cf5140a474154340a3f2683d45f37d5d364632d45f29454252672445f21079154150bc0a0a4150941505415ee454d3494cf415bf40ab8246b6454a11599440a91415584545140a3a410364542040a0a40a04415b5cd6b4454a3db0a14549fdda9dce69640a934158fdd88d41587dd586c938541559dd2584545745453da35140a47415434153bdd53a45f37d5c364632d45f29ddb2445f21c8d154150bc0a0a41505494b5ddab442ca7dc6a2dc69a217985048b4948742b59dd158dd956c454e42b3f42b3b42b01c3d00415b440aa5454a14048a40a894155845451410364322440a0a40a0440ab5262b44329bd3199432974048b40a87cd485ce682c4e7343271d316f4046140a37c4d364323543231d322f4042540a214541dc661c462134540f40a01c06004158240a6c415584103640a83ce682404814047d404754387140a6dc486440a592605840457404534384f40a4bc484240a37c4d3649135491314371dcc31c415b5dd8b440aa7dd6a5408a3dc3a14159fcd496dd792c458a25f5e41559caf588185781853cd346c453e43637cc336cc62426ab5266b4c9b9b1e199c9b97263952618ec458bc428725e852658326482c45752597425873c9b712166fc426d15864c4561c425d2503724f36c9b35c9b311ce2fc4525c4221c911d16e1ccbf13c910f07803c420101d0041583cd682419794197540a6941565ca65543c37ce03643c2d43c294150bc0a0add6044071c4040040a8940a3d25b3c4103640a0a40ab525ab45039b502974048b40a875011dcc31c501135010f40a01c030040ab5dd6b44ff9b50097c4e8e4048b40a87dd68540a5924e584034f4034b4043f40a3bdd5364ff35dd433404255001dcc31c462135000fc8c0340a01c0300dd5a941559caf58403574035340a47415432463a40137d59364012d401294150bc090a401b44ffa9400964018d41458402524023a40036400154000aca6b440dabc4caa432a3dd4a140d9bc5c8e40d8bca485400592565840357c965540353c965140d3f4003b40337ca3364033540331c963040d25408214001dcb11c400134000fc5c0340001c0b0025cb4c45ab259aa258a9c419b1578ec458b11e8524c5924b58c3f4fc3f4bc453fc423b25736c4135255331a42fc45250c91fc3e1d16d1cc3e13c3e0f07703c420101c0040aa5454a140a964048a40a8945451410364322440a1540a0a415e4415e3dd2e2415dfcd6de45fdb42ed7415d0cd6ce415cb42ec740ac4415c3ce9c242ebf45f7f45f7b4156f42e6b40a602285e4155c42e5bcaf5a418584544645f4240a3e42b3a4152f4151c415164150e4150841504415032530241981d907f4197dda17b41571d076f42e6dcf06b41561ce25f42e5ddd35b41959d5a5846b4f4194b41947dd04641943c9c424153f4ea3bc8b2f42e1dc3a1c42e1b42e17cd61642e1342e0f42e0942e05cd603415ee454d342bcf40ac8415bf415b7415b440aa640aa524ea4454a140a964048a40a8924588454554545140a454154141036432244542040a1540a0a40a04415b5cafb4454a3daea14549fdd19dc4d9640a934158fcaf8d41587caf8541583dd28245479dc27741575c4d6c40a694156540a61c4d5f4155d45f37d59364632d45f294542545f21dcf20c69154150bc090a4150941505415b440a964158d415584fd554043e40a3d4103640a1540a0a433994048e4048640a82404774046440a5b44b2f4071c4040340400415ee40ae440ae324ee240ac8415bf404bc415b7403774037340a6741563415584035541551415414043e40a3d24d3c41036403244032040a1540a0a40a04cd6b4405a31569640a9311d8d40a8b2448a23f85caf5840557ca3551a65140a47c5b4140a3f2443ec4d3d40537c5e364052d405294032540321076154150bc0d0a4150941505405554103640a0a415b440aaa40aa640a9640a86402554025140a4541036402244022040a1540a0a40a08415ee40ad840ad724ad6402d3403cf40ac840ac0415bf249be415b440aaa40aa9c4da840aa640a964158d40a864158523e84402554025140a454154141036402244022040a1540a0a40a0840a0444b2f4071c4040040aa940a8940a5f2475e44e51410364022440a0a40a0740ab44048e40a8540a82404744276f404644045c44e2f4071c4040340400404864071c40400433994048640a85c458440a824047740a5b44b2f4071c4040040ab44049e4049d43399402954048ec458c40a8240477404744046440a5b44b2f4071c404034040040a83ce98240479404754fc7140a6dc486440235402314fb1dcc31c40ab5246b44049f2449e4339b21499402972438e4048b40a87242862418440a83ce982404792457740475244744327140a6d155644046140a5d11c5b40235402311cc2f4042540a214021dcc31c462134020f0750340a01c03004147f41567418584151c 16 6 8 10 2 6) (i - 576) t
        else
          (dagLookupFast 0x36c36a0ece19961b04a5c12b48f4f6a846ce88959f0a860a2bd8f778ee919b47b2905d20b029466a58d3b406d24ba811971f8e207c2278011 0x40a37229364042540a2140a01c2d00c4c9928c4840a372283643235432314042540a214001dcc31c400134000f40a01c2d0040ab140aa9454a1c949440a91415824155845451410364512040a0a40a0440aa9479a1d3594483584793647920415e345fdbc93ce415cb415bbce6ba4158928a8842e8245f7b4185842c424543e4943a4151c4151641511289104150e40a0040aa940a964158d4048a40a89415824155844e5141036402244022040a1540a0a40a0840a072830640a044040040a6c415634155844b514103640a1540a0a40481404794327116064404611215b40a59286584024f4024b4043f40a3b40a37c4d3640235402311d42f4042540a214021dcc31c462134020f0820340a01c0300402a9432a24329a4328e496854025844e514024a44e49402364021c40203402004046440a5b40a5840a3644b2f4071c404034040040aa940a964158d4048a40a8940a5f2835e4155844e5141036402244022040a1540a0a4040040aabdd5a9454a315f9640a931208d40a8bc458add5892875f2855e41559caf5840357403531d35140a474154340337cef364632d40329403252842440321080154150bc090a41509282074150540a0124d0040a5840a3644b2f4071c4040040aa9dd5a840a9940a6f2806e415584025544e5140a3d41539407364023440a1c4041240a0040a6f415584073644b3040a1c4041240a00404674044548a365073048a1c47b0add56f27e4d40d37cc33644e3544e314522540d214151d17b1c40a1327d124150f41501c0900ddba915d8c40a59c4d5827f5227c504324f4324b4043f40a3b4011dd0c1c401134010f40a01c030045fe3401dbc92ce401cb401bbcb3ba42f8245f7c42c64454604945c401584011c401164010e40000454ab40093c4c8a42b59dc1584004743643de73e4010bc3b0a415e3401dbc93ce42e824156440a604155c41858401424013e4013a4151c40a0040aabdd6a5400a3c41a1cd49641559caf584545745453c453e40137d5c36c4124265ab264a925ca521ba321aa11f19d15e9615c9412c9312b9111f8d2525922e581e5571d2530f5470d54328b3e2883b2813a18c37170360b92d0ad2927b2427a212792007e1503d0b01f0a278052770441559ce2585065740a4741543d5c364012d4150bc0a0ac927327572c936341559ce258454574545340a4741543de23a40137ce0364012d401294150bc0a0a41583ce382419794197540a694156541559de6584195741953de55140a474154341937ce0364632d419294eb21c6a154150bc0a0a41505de40441559de358419574195348237d653648221c93892738842e83dd38245d8145d7dda77b4157142e6dde26845d59d545846b4f45d4b5054345d3fc9c3e4e33bda43ac682f42e1dc3a1c42e17ddd1642e13c93112721042e0fc930e41501ce900de17740059ce0584de574de5340d474004342e37dcd364152dde02c42e2942e0bc3a0addf0441583ce282c937c2707a454794547540a6941565c934143c37ce03643c2d43c29dde204150bc0a0addc04 15 6 8 10 2 6) (i - 624) t)
def s22Data : Nat → Nat × Nat := fun i =>
  if Nat.blt i 320 then
    if Nat.blt i 128 then
      if Nat.blt i 64 then
        decodeNode 10 23 0x18d87e00d0064a21080643c928042c3908587010a4b02192806af440d80381a99282161c0663400c869410b0e0301a005e3320864a0153d102b61c0563400a864c10bd102649604c62009863010bd1024027042036084054108024017a2804f440092860124fc02496804f440692580149401832180463f008c560119301161c02664004403808989c02310804f44035258069880027a200c92c019e880499040631000c01101867c01010c0201580401f0080100080fc00 (i - 0)
      else
        decodeNode 10 23 0x80fef450fc0223ebd103f0150f40101ea4a03ca50c3f49f87ec4a1d009c3a00a87449687ef441c92581f8040709280ca94119405036a4b4650140d692d199258338070683108ce33419869032990c3f31f87e01018a4a22f4940606270bcc38178c561f80405c92889b25016989c26b0e04d4960a492c14d2582a18805419a0a634814929c2699304d32009a92c13803826989c3f61c0966210fde882424b04831007ec38118680228cfc3f61c08634010864e1f8d0040 (i - 64)
    else
      if Nat.blt i 192 then
        decodeNode 10 23 0x61c17e33e2f80805d80a8bb0041760270064a257c940af61c95ec382bd29457b0e0b261c1669402c9264579880af1a515e01f0064a24249408401a1540102a98724230e08461c14e9322112584219288492814634a2106544249409e19e13c04827809c4201009c025108041211e8a46bd108d61c11a02825925a46b0e09449611a92c248c4c4698808d19f11af4423807c4681008461c11292c228c484480d88402610c0402180644200208400d8020402040204080c87f (i - 128)
      else
        if Nat.blt i 256 then
          decodeNode 10 23 0x201f0c383f806c7c00a8f861c1f63403e80327c0020f801f80203c3da4a26b80f0f49281aec4a35d870780cc8f06241aef543b925a6bb120ec4961ae6403a8c626bbd14e37a21c692d38d2587198d4e33101c663035d8907000c0e03101aec48374c606e8d28d701e1b7250361e886c98c0d80251ae02b0064a25dc940bb61c976c382ed2585d9928bb19b177250334678668138bb61c1960403280945dbd10c8020976f452f9e885f30e4be61c17c92d2f92585f1880be (i - 192)
        else
          decodeNode 10 23 0x61c27292c4f92989c99313932027231c4e40389c989d2e61c26692c4d929899b0e1340242666214b9e8897a4b12f01ea5e6204b867c00bd15237a224692c4a929291b15128496a4692c48cc929198812319f2460430040989080f9209281f0c493e1ea88d01611a01b2340104698727c30e0f892822cc3945929a7c5571137a22269373e2ab8883d11104999f092c3e0c947c0d38f87a22160413e1e888030e50061c20092d4012588018810061c20633e401870808cc900 (i - 256)
  else
    if Nat.blt i 512 then
      if Nat.blt i 384 then
        decodeNode 10 23 0x4a02fc3285f9264b90139720082f6c385e4068bc8129724962ee0365c9870ba0021740192e400e5c8c4200bd15627a22c494358927eb124b5627a22d692c588086b100d16801fac402b58804eb1192164009ac400f588c40008101600192bef454b8054aebd112e00e2b7250565e88aca50d2e49fa5cc4a55009caa00a954496a5cf445492589749414d7a229af44538090a6990d2e008296f45511e88a200a148496a8892c511e88a280f944320a5c63f4b9870a098ad2e (i - 320)
      else
        if Nat.blt i 448 then
          decodeNode 10 23 0x49637e0356e5258dd24b1bb3103763346e801adc8121b84a731e92c6d926cc780a1b461c36693563e4a0d83d11b032731ec386b8c9ac7bd15a87a235092d6a1258d40cf9a832631ec38694c80d299298f61c34464c688c82c7bd159c7a2338c3867125ace24b19c32031e048664018cc98818f61c32a34c654680ca80798f7a2b20f4464125ac824b19000e31e627004018c6c945729282e400c629872b90d2188008b0ec385c9258c20d21844a72e494a5c926cb925317e (i - 384)
        else
          decodeNode 10 23 0x61c3fa0287f925afe80d5f40143f692d7d9258fb8071f8310bee3347d801afa0021f40243e66430064a0f400a1f061cbd0c387a129cf42535e861c3d66367a1870f49881e831f80203c79a4a2eb4941d69283c404878989ceb3129d661cbac04e77406aeeb0e1d60143b692d759258eb30e1d80203ae031758c56008101d401e3a725163c050e8c9418f92839ec4e63d872c78139ca018b9402a729870c7a501b8496370c3870d870e224b1c40203860496e1258dcb0e1bf (i - 448)
    else
      if Nat.blt i 576 then
        decodeNode 10 23 0x7aa47a3588f40691e812e3001447604a8c18791c80ae300154603348d804f18009a30009c6031c8c801f18003a30496802f4588de89118d222c021c460348a12611480222801fc4602b88c04f11804e23007c4692c00402110c945f302043e0328740230ec941f37a2be6f447cd2590ca525f37a442e9417cd8a90981621301442692d7cd258f9c942101a53e7250834691068129f301a416c398198710380a208496c0e040818092f9bd15f47a23e802880925afa24b1f4 (i - 512)
      else
        if Nat.blt i 640 then
          decodeNode 10 23 0x4994f86359f403d3ea4c27c0154ee0279dc04d3b803e770074eef450052793a80de6c0264e401c9c80673630f270015cd80279b002736003e6c7a20032519792613480d6670154cf250979e8b2f3d125e324cbd2509886952f30e2600204be04997928600c9425501a4b725096989d2ab136554964aac38958c532aa4fc010064a72518c24a118313e30627460f5893406926b12e30625460c549246a924813e3002048f25090528320a4fa411a548204a90409120813a30 (i - 576)
        else
          decodeNode 10 23 0x18c28c01b4ee04ca240394480ce77020d04c38a180814100aa82020506011a080653b990280 (i - 640)
def s22Tags := dagTraceTags s22Mask 256 (dagTagBases s22StockWords 0x7ff03f01e0ff07ce7cc1867379807019ffde26c7a2419c7af33a6973add7d0bc780fb0c11ce0c729e2a15d82ec046015cd132091104437f531c502a18c8715b477cfecf8dcd8c6a7d378798aed1f6e67ccb3b0b6b4a4afcf44fd9a9564479580760feaf8fcfec779bb7ffdfcce1f8f6f0f23b6b53de527cf2cdff2c55715457c4dbe37b598a535cc73d1075ffbc07bdde3791f57bb5bf0b0f763d8e7dde2d7ff7d2937cbd3a5030973d13753a8bb74b6e353c96302f8b23ff3beda6cc98f7fb7 0x62d88f7074f9896a9c44f64212101029dc0220f7b2011c7e439a29530c9dd0ac5c9df3bdbedfe7bbf371dddffe3e4779fc52b2d7f25dffff79c7f2e39c87b5be748279ea051055849698428b35c3ace4009c21a23c809be254ac8c9c2463968083388210b0af826060662934ca1c121a0f61de1d0166041da95372615314497dcd17a1b2be85758451fb0d497e8b6b47a9e97714ba4bf291d461d0e7dd62977bb76b3c43ca20fa4dcf873ab9889f7cb66773dcea01b2a2afb3fedb3cc39f6fd7 256) 11 s22Data
def s22States := dagTrace s22Mask s22StockWords 11 s22Data
def s22Active : Nat → Nat := fun i => unpack 0x338ec1306c1b04c0304e3b00c138ec138ec1304c1386c1b2ec1b8ec1b0cc1b04c1b06c1306c3b07e1b00c1b04c138ee3b07c1f2ec9f65e0382e2f03c1b04c1304c138ee3b86c1b8ec1b06c1f07c138fc1b06c1b80c0f04e3b04c1365c0380e3f04c1304c1b04c1b2ec0b8ec230acbb03e0b82e3b02c1b00e0303c130ce3b06c0b0ac0f82c03c2c3b00a0b00e3b0fc3f8ee3b28c278ee0f0cc3f03dbf65c3b25c030020c80c000020b83c3b84c238ce0380c0000203000000140000095a560380c0f0ee3b0ec3b04cb38ee3b8ee3b0ee3b0ec1b82e0383c1b0ae3f28e3b08c2b0ae0382e1b02c0304c3b0cc3b04c330ac1328ca30ac2304c000000080e2300c00002020000000084a16230cc2b08ca328ca38ee3f8bca328c2b08c2b08ca508c3b0cc3b28ca328c2a08c230ac2308c33a8ebf28cab2acab0ac2b0ac2b0ac2b8ec3b0ee3b0ac13afc2b0fe230fcbb0aca328cab2aebf04c1b0cc3baeebb8ee3b8ee3b0ac3b00c2f0ec2b00c032bc330ecab0acbb2be2b00c178fc9f25c178563d27c9f07c1f8f6bd27417016bd0fc1fa5c9f0341d25cb52b4870748721cbfaf49d27485294a5294a72b4bd274952d4972dcbd25c852dc850161f07e3b0ec3b07c0f2ec0f27c0f0481b87e1b06c1b8523f87e1f0fe148fe140723f0781e8fe3f87c1b86e1b86e0b86e1a86e1b07e1f04e1d86e3b8fe1f9761d8763b87e3b07c0b03c1f06c1d06c1b83c1b03cab2ec3b0ac2b0acab2ac2b06c0b03c1f2b49d06c1b06c3306c0f86e1b82e0b8ae9d82e3b8362f84e1b86e0b82e0a82e0b82e0b82e0b0160d82e1b8ee0b0fc0f0bc0f07c3b02c0b0ec2f2740f8ee3b0ae3b8ae2b2aeabaaebd86e332ae3bab6338be3b8eeab8ea2b8ac238a8238aca3aaeabab41b8ce2b8eca3aae3baaeabaeebb8ac1505e3d07e9d07c1d000078f69d0741d8f6bda741d03407af6a505014000000140000095a5e9d2f40005008a36bda74180f0002549d010000000021287a54ad2b4932fcbda76bd2748d2360f87e1f8340fa7eafafc0d86e1b06e0b02c2b07c0fc3c0d02c1b87c0b02e0b86c130ac2b8ac1f03c8f03e3f8be3b86c0b86c0b83e1b82c0b02e3b83e3b82c2b08c2b88e2b8ac0b02c0b07c0d0548f2350f0360f82e0b02c03 10 i
def s22Check := dagGuidedNode s22Mask s22Goal 653 s22Chart s22Cuts s22States s22Links s22Active s22Sample s22Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Roots : dagCheckRoots s22Mask s22Goal s22Chart (dagKnownCloses s22Goal s22Cuts) s22Witnesses (dagRef 653 s22States #[] (dagActualLinks s22Links) 0) s22StockWords 11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block0 : treeBlock 0 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block16 : treeBlock 16 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block32 : treeBlock 32 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block48 : treeBlock 48 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block64 : treeBlock 64 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block80 : treeBlock 80 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block96 : treeBlock 96 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block112 : treeBlock 112 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block128 : treeBlock 128 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block144 : treeBlock 144 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block160 : treeBlock 160 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block176 : treeBlock 176 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block192 : treeBlock 192 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block208 : treeBlock 208 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block224 : treeBlock 224 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block240 : treeBlock 240 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block256 : treeBlock 256 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block272 : treeBlock 272 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block288 : treeBlock 288 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block304 : treeBlock 304 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block320 : treeBlock 320 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block336 : treeBlock 336 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block352 : treeBlock 352 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block368 : treeBlock 368 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block384 : treeBlock 384 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block400 : treeBlock 400 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block416 : treeBlock 416 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block432 : treeBlock 432 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block448 : treeBlock 448 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block464 : treeBlock 464 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block480 : treeBlock 480 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block496 : treeBlock 496 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block512 : treeBlock 512 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block528 : treeBlock 528 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block544 : treeBlock 544 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block560 : treeBlock 560 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block576 : treeBlock 576 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block592 : treeBlock 592 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block608 : treeBlock 608 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block624 : treeBlock 624 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block640 : treeBlock 640 13 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Blocks : treeBlock 0 653 s22Check = true := (@treeBlock_merge 0 320 333 s22Check (@treeBlock_merge 0 160 160 s22Check (@treeBlock_merge 0 80 80 s22Check (@treeBlock_merge 0 32 48 s22Check (@treeBlock_merge 0 16 16 s22Check s22Block0 s22Block16) (@treeBlock_merge 32 16 32 s22Check s22Block32 (@treeBlock_merge 48 16 16 s22Check s22Block48 s22Block64))) (@treeBlock_merge 80 32 48 s22Check (@treeBlock_merge 80 16 16 s22Check s22Block80 s22Block96) (@treeBlock_merge 112 16 32 s22Check s22Block112 (@treeBlock_merge 128 16 16 s22Check s22Block128 s22Block144)))) (@treeBlock_merge 160 80 80 s22Check (@treeBlock_merge 160 32 48 s22Check (@treeBlock_merge 160 16 16 s22Check s22Block160 s22Block176) (@treeBlock_merge 192 16 32 s22Check s22Block192 (@treeBlock_merge 208 16 16 s22Check s22Block208 s22Block224))) (@treeBlock_merge 240 32 48 s22Check (@treeBlock_merge 240 16 16 s22Check s22Block240 s22Block256) (@treeBlock_merge 272 16 32 s22Check s22Block272 (@treeBlock_merge 288 16 16 s22Check s22Block288 s22Block304))))) (@treeBlock_merge 320 160 173 s22Check (@treeBlock_merge 320 80 80 s22Check (@treeBlock_merge 320 32 48 s22Check (@treeBlock_merge 320 16 16 s22Check s22Block320 s22Block336) (@treeBlock_merge 352 16 32 s22Check s22Block352 (@treeBlock_merge 368 16 16 s22Check s22Block368 s22Block384))) (@treeBlock_merge 400 32 48 s22Check (@treeBlock_merge 400 16 16 s22Check s22Block400 s22Block416) (@treeBlock_merge 432 16 32 s22Check s22Block432 (@treeBlock_merge 448 16 16 s22Check s22Block448 s22Block464)))) (@treeBlock_merge 480 80 93 s22Check (@treeBlock_merge 480 32 48 s22Check (@treeBlock_merge 480 16 16 s22Check s22Block480 s22Block496) (@treeBlock_merge 512 16 32 s22Check s22Block512 (@treeBlock_merge 528 16 16 s22Check s22Block528 s22Block544))) (@treeBlock_merge 560 48 45 s22Check (@treeBlock_merge 560 16 32 s22Check s22Block560 (@treeBlock_merge 576 16 16 s22Check s22Block576 s22Block592)) (@treeBlock_merge 608 16 29 s22Check s22Block608 (@treeBlock_merge 624 16 13 s22Check s22Block624 s22Block640))))))
theorem s22Known : Known s22Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s17Stock) s21Stock) s20Stock) s14Stock) s8Stock) s11Stock) s7Stock) s19Stock) s18Stock) s9Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Stock : Lower s22Mask s22StockWords s22Goal 12 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s22Known _ s22Roots s22Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s22StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17908843047894970463 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  intro t h
  let raw : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
  let goal : BitVec 64 := 0xf888fdddf000f05f
  have root : Lower (fullMask 64) (raw.map BitVec.toNat) goal.toNat 12 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s22Stock
  have size := hcsLower (n := 6) raw goal 12 _ (by decide +kernel) (by decide +kernel) root t h
  exact size

open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [6, 5]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [7, 8]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [0, 10]⟩, ⟨.or, [11, 4]⟩, ⟨.not, [3]⟩, ⟨.or, [13, 10]⟩, ⟨.not, [12]⟩, ⟨.or, [15, 9]⟩, ⟨.and, [16, 14]⟩], 17⟩
end PEqualNP.Outside.V_meta_127494__k12_aux

open PEqualNP.Outside.V_meta_127494__k12_aux in
theorem PEqualNP.Outside.V_meta_127494__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17908843047894970463 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17908843047894970463 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  exact ⟨⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩, lower⟩
