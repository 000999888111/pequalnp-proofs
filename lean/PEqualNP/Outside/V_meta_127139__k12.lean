import PEqualNP.Defs

-- SPDX-License-Identifier: Apache-2.0
-- Generic checker adapted from public proof V_meta_125790__k9 in pequalnp-proofs.
-- Instance data and circuit generated independently.

namespace PEqualNP.Outside.V_meta_127139__k12_aux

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
def sGoal : Nat := 0x5540ffe040e04040

def s0Mask : Nat := 0x3030000030300000
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [0, 3, 5]
def s0Fact : Nat × List Nat × Nat × Nat := (s0Mask, s0StockWords, 6, s0Goal)
def s0Witnesses := unpackWitnesses s0StockWords [10772, 272925, 535093]
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s0Sample : Nat × Nat := (0x1e0d4781d0a8d02a1c1e0f478341e0702a350a8742a14, 10)
def s0Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x73cd552d5573c0f7c5151755d3c2755d3c3d5573c 0x0 0x0 3 1 (fun i t =>
  (dagLookupFast 0x13381b4c3801 0x6f1aa601bc629806f18a6013d1f17b5dd534bd0b129094150108007 9 4 5 3 2 4) (i - 0) t)
def s0Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 12 0xc4162901100e (i - 0)
def s0Tags := dagTraceTags s0Mask 10 (dagTagBases s0StockWords 0x338ce0c7 0x2b45ab26 10) 5 s0Data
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

def s1Mask : Nat := 0x22002200220022
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [2, 4, 5]
def s1Fact : Nat × List Nat × Nat × Nat := (s1Mask, s1StockWords, 5, s1Goal)
def s1Witnesses := unpackWitnesses s1StockWords [10769, 272901, 535093]
def s1Cuts : List (Nat × List Nat × Nat × Nat) := []
def s1Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s1Sample : Nat × Nat := (0x128c44a050a8c42a05128842a11128d42a35, 8)
def s1Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x165d550d551652d55165 0x0 0x0 2 1 (fun i t =>
  (dagLookupFast 0xd1 0x1b8ad4520d0007 4 3 5 2 2 3) (i - 0) t)
def s1Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s1Tags := dagTraceTags s1Mask 8 (dagTagBases s1StockWords 0xca35ff 0xaba753 8) 4 s1Data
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

def s2Mask : Nat := 0x30003000300030
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [0, 4, 5]
def s2Fact : Nat × List Nat × Nat × Nat := (s2Mask, s2StockWords, 5, s2Goal)
def s2Witnesses := unpackWitnesses s2StockWords [10772, 272901, 535093]
def s2Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([(0x20002000200020, 0)], [(0x10001000100010, 3)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 5 :=
  dagShiftLower (width := 64) s2Move s1Stock (by decide +kernel)

def s3Mask : Nat := 0x2020202020202020
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [3, 4, 5]
def s3Fact : Nat × List Nat × Nat × Nat := (s3Mask, s3StockWords, 5, s3Goal)
def s3Witnesses := unpackWitnesses s3StockWords [10781, 272901, 535093]
def s3Cuts : List (Nat × List Nat × Nat × Nat) := []
def s3Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s3Sample : Nat × Nat := (0x5a35168744a0d0a8144a35168342a350a8745a3d, 9)
def s3Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x165d550d651552d55165 0x0 0x0 2 1 (fun i t =>
  (dagLookupFast 0xd1 0x1b8b2452110007 4 3 5 2 2 3) (i - 0) t)
def s3Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s3Tags := dagTraceTags s3Mask 9 (dagTagBases s3StockWords 0x7644d89 0x4572ecb 9) 4 s3Data
def s3States := dagTrace s3Mask s3StockWords 4 s3Data
def s3Active : Nat → Nat := fun i => unpack 0x0 1 i
def s3Check := dagGuidedNode s3Mask s3Goal 1 s3Chart s3Cuts s3States s3Links s3Active s3Sample s3Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Roots : dagCheckRoots s3Mask s3Goal s3Chart (dagKnownCloses s3Goal s3Cuts) s3Witnesses (dagRef 1 s3States #[] (dagActualLinks s3Links) 0) s3StockWords 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block0 : treeBlock 0 1 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Blocks : treeBlock 0 1 s3Check = true := s3Block0
theorem s3Known : Known s3Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 5 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s3Known _ s3Roots s3Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s3StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s4Mask : Nat := 0x3030303030303030
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [0, 3, 4, 5]
def s4Fact : Nat × List Nat × Nat × Nat := (s4Mask, s4StockWords, 8, s4Goal)
def s4Witnesses := unpackWitnesses s4StockWords [10772, 272925, 535045, 797237]
def s4Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s2Fact, s3Fact]
def s4Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s4Sample : Nat × Nat := (0x160d0581c160344a340a8d05a0c128f44a1d0a8345a1d160f44a050a870781d128302a04168d4783512834580c160902a351e0f4781c168344a241e0d02a14128d42a05168f42a1d, 32)
def s4Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x4d65155275592509257550765d1517559250d655151d655151d559250515d651d651550d65155275592c375592c4d551653d651550165d552d651553d55165 0xd6592cd6593c755165d3cf6d 0xc501100 5 2 (fun i t =>
  (dagLookupFast 0x3e7e5745bd6c395e14661633288405c01 0x11cd630542746711924629184c29f19c624f08a62151d846e51b64e3508046df1b646a7115c0291b60a3108a636022646711924644390460181c5c4578a5a015b6548d59c58696190a6158a520113652a101c50df0b64ed42284c952a1c471213480418046df0b642b700a16dc53612b4321043440a020000f 10 4 7 5 2 4) (i - 0) t)
def s4Data : Nat → Nat × Nat := fun i =>
  decodeNode 3 15 0x92d32584cac98a101ce04e4c729933008603240208078 (i - 0)
def s4Tags := dagTraceTags s4Mask 32 (dagTagBases s4StockWords 0xf776fbea088d4735e464dba21fdba4df 0x9a20ce6adb6cc73b67ee338323f4e68f 32) 7 s4Data
def s4States := dagTrace s4Mask s4StockWords 7 s4Data
def s4Active : Nat → Nat := fun i => unpack 0xfffbe3bbf 3 i
def s4Check := dagGuidedNode s4Mask s4Goal 12 s4Chart s4Cuts s4States s4Links s4Active s4Sample s4Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Roots : dagCheckRoots s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) s4Witnesses (dagRef 12 s4States #[] (dagActualLinks s4Links) 0) s4StockWords 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block0 : treeBlock 0 12 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Blocks : treeBlock 0 12 s4Check = true := s4Block0
theorem s4Known : Known s4Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s3Stock) s2Stock) s0Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4StockWords s4Goal 8 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s4Known _ s4Roots s4Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s4StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s5Mask : Nat := 0xc000c000c000c0
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [0, 4, 5]
def s5Fact : Nat × List Nat × Nat × Nat := (s5Mask, s5StockWords, 6, s5Goal)
def s5Witnesses := unpackWitnesses s5StockWords [3079, 273927, 536119]
def s5Cuts : List (Nat × List Nat × Nat × Nat) := []
def s5Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s5Sample : Nat × Nat := (0x1301c2c07130dc2c371b0dc4e07138dc2e070b8dc0c07, 10)
def s5Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x1dd71e701e7dd72de71d70dd71e72dd71e73dd71e7 0xdd71c6dd71e6dd71d6 0x141 3 2 (fun i t =>
  (dagLookupFast 0x195a2bd43c01 0x67195629844819c6d52a49120671314a9274817d1f25b95d335bf2d42c4a42505c0d0108007 9 4 5 3 2 4) (i - 0) t)
def s5Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 12 0xc4162901100e (i - 0)
def s5Tags := dagTraceTags s5Mask 10 (dagTagBases s5StockWords 0x2b85981e 0xea3abff 10) 5 s5Data
def s5States := dagTrace s5Mask s5StockWords 5 s5Data
def s5Active : Nat → Nat := fun i => unpack 0x0 1 i
def s5Check := dagGuidedNode s5Mask s5Goal 4 s5Chart s5Cuts s5States s5Links s5Active s5Sample s5Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Roots : dagCheckRoots s5Mask s5Goal s5Chart (dagKnownCloses s5Goal s5Cuts) s5Witnesses (dagRef 4 s5States #[] (dagActualLinks s5Links) 0) s5StockWords 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Block0 : treeBlock 0 4 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Blocks : treeBlock 0 4 s5Check = true := s5Block0
theorem s5Known : Known s5Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5StockWords s5Goal 6 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s5Known _ s5Roots s5Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s5StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s6Mask : Nat := 0xf0000000f0
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [0, 1, 5]
def s6Fact : Nat × List Nat × Nat × Nat := (s6Mask, s6StockWords, 4, s6Goal)
def s6Witnesses := unpackWitnesses s6StockWords [3079, 265220, 543237]
def s6Cuts : List (Nat × List Nat × Nat × Nat) := []
def s6Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s6Sample : Nat × Nat := (0x4c071281c0c041381c4a24128140c05130900c07, 9)
def s6Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x0 0x0 0x0 1 1 (fun i t =>
  (dagLookupFast 0x9 0x7 2 1 3 1 2 1) (i - 0) t)
def s6Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s6Tags := dagTraceTags s6Mask 9 (dagTagBases s6StockWords 0x6eaceb8 0x4b43ad 9) 3 s6Data
def s6States := dagTrace s6Mask s6StockWords 3 s6Data
def s6Active : Nat → Nat := fun i => unpack 0x0 1 i
def s6Check := dagGuidedNode s6Mask s6Goal 1 s6Chart s6Cuts s6States s6Links s6Active s6Sample s6Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Roots : dagCheckRoots s6Mask s6Goal s6Chart (dagKnownCloses s6Goal s6Cuts) s6Witnesses (dagRef 1 s6States #[] (dagActualLinks s6Links) 0) s6StockWords 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block0 : treeBlock 0 1 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Blocks : treeBlock 0 1 s6Check = true := s6Block0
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

def s7Mask : Nat := 0xf000f0
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [0, 1, 4]
def s7Fact : Nat × List Nat × Nat × Nat := (s7Mask, s7StockWords, 4, s7Goal)
def s7Witnesses := unpackWitnesses s7StockWords [3079, 265220, 535045]
def s7Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([(0xf0, 0), (0xf00000, 16)], [])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7StockWords s7Goal 4 :=
  dagShiftLower (width := 64) s7Move s6Stock (by decide +kernel)

def s8Mask : Nat := 0xf000f000f000f0
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [0, 1, 4, 5]
def s8Fact : Nat × List Nat × Nat × Nat := (s8Mask, s8StockWords, 8, s8Goal)
def s8Witnesses := unpackWitnesses s8StockWords [3079, 265220, 535045, 797237]
def s8Cuts : List (Nat × List Nat × Nat × Nat) := [s5Fact, s2Fact, s7Fact]
def s8Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s8Sample : Nat × Nat := (0x6c35130d42c35030900c14130d04c070b0d02c07128dc2a37030dc4a070a81c4e350b8d40c05130dc4a05128102c370a8142a041b0dc4a241b0d00c04128d42a350a8504c240b0504e070b81c4e370b8dc0c07, 37)
def s8Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x3d651d72dd61254d651d721c65150d651d711d692521d69252dd71651dd61250dd612535151c60dd71651dd71651125dd60125dd60165dd705151c62d651d715151c601c65153dd716511c65154dd7165 0x1d7df6dd71f6515165925155dd71c6 0x936a442403020100 5 3 (fun i t =>
  (dagLookupFast 0x4f9e6c922a8754191dd8e8370233a5906bc6535a6991cc8453c3154894a4051c207b405c001 0x43553c566d9827428120a6c11ab64e9d48a5a019b7ced93ad4ea4627668538bca29a0528119d843590d267051be40ad027482900840113b6549d10a44019b7ced912d66a47a742959a1402f20a4025005221121c543998a66d93a74c2970466dc7b656b5529cc9d0a5542c48a1c0139c4e3938a4ed9527443510a441110360dc63644b5929cc9d8a5608500b10290011601236548d78d4c29608501d3b6448d10d4429108441d7365aa16205c7110d4ed959f4471116443910d4f611464d0954113012be40f43bc40d902c40a10271099024408c322408100d52d94285271111440d3b6448d11c44591034ed912b447111948df2b64cd53314a94223488521dc871013064500f040cab726db1b5c6c7125c28469f247481cc04f00f1434281020000f 13 5 7 5 2 5) (i - 0) t)
def s8Data : Nat → Nat × Nat := fun i =>
  decodeNode 5 17 0x24b4201d492c0b108403a2c40192c7004380943258b008580c84cc0c64860343014180242052201d100688020201e0 (i - 0)
def s8Tags := dagTraceTags s8Mask 37 (dagTagBases s8StockWords 0xc64a71d2a50d287a6abfe4f258fe00de6d39e 0xf57349da376b9a4ae980bf12403fc5ffda31f 37) 7 s8Data
def s8States := dagTrace s8Mask s8StockWords 7 s8Data
def s8Active : Nat → Nat := fun i => unpack 0x29b49369249a792c9 3 i
def s8Check := dagGuidedNode s8Mask s8Goal 22 s8Chart s8Cuts s8States s8Links s8Active s8Sample s8Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Roots : dagCheckRoots s8Mask s8Goal s8Chart (dagKnownCloses s8Goal s8Cuts) s8Witnesses (dagRef 22 s8States #[] (dagActualLinks s8Links) 0) s8StockWords 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Block0 : treeBlock 0 16 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Block16 : treeBlock 16 6 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Blocks : treeBlock 0 22 s8Check = true := (@treeBlock_merge 0 16 6 s8Check s8Block0 s8Block16)
theorem s8Known : Known s8Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s7Stock) s2Stock) s5Stock)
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

def s9Mask : Nat := 0xc0c0c0c0c0c0c0c0
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [0, 3, 4, 5]
def s9Fact : Nat × List Nat × Nat × Nat := (s9Mask, s9StockWords, 7, s9Goal)
def s9Witnesses := unpackWitnesses s9StockWords [3079, 273951, 536071, 798263]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 7 := by
  apply essentialLift (witnesses := s9Witnesses) (cut := s5Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s5StockWords) (by decide +kernel)
  · exact s5Stock
  · decide +kernel

def s10Mask : Nat := 0xf0f0f0f0f0f0f0f0
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [0, 1, 3, 4, 5]
def s10Fact : Nat × List Nat × Nat × Nat := (s10Mask, s10StockWords, 11, s10Goal)
def s10Witnesses := unpackWitnesses s10StockWords [3079, 265220, 535069, 797189, 1059381]
def s10Cuts : List (Nat × List Nat × Nat × Nat) := [s4Fact, s8Fact, s9Fact]
def s10Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s10Sample : Nat × Nat := (0x1f0346c1d160dc580f138d04e241287c2e3f0b8342c3d0a8901c37138344e051303c4c040b0302c040a83c7c07168905a1c1681c5814128743c350f01c2c0f0a8300c371f03c781f1e0106c1f1701c5a370b0fc2a34070100c35170344a0c0b0746c140f0500c3403070581d1e0dc5a1f178745a05138f42c350b0900c140f0dc0c1f170742a1c070f45e351387c4c3d0a8dc5835128103c0d0b0dc0c0d1e0746c24160346c3d1f0745c35128fc2c070a8344c071781c3c3d128dc5a0c160fc2a1f070fc5c1f178344c3f1283c4a07160104a341e0904c341f0d42c1f1e0507835168741c1d130d4780c138d45a350303c783f170dc6c3f0f0304a3d0b8142e0f0f0fc7c1f0a81c3c0f070142e351b0d40c240f0742c34128345a3f170f458341787c2c1c0a8105c0f130dc7c37178dc1c1c160702e1d178f44e3f0707c583d0b0500c04030300c051683c4a051f0f44e0f1b0dc2a140701c783d0f07c4a35170fc4e070a8142a35138dc6c341f0fc0c07168341c0d12890781c130902e371e0d0580c1783c3c1c0b81c5a3d0a8745824070302e1f0703c5e3f, 182)
def s10Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x4dd71e603ded651fce5155dd73651df69252df651517ce15501c65152df692511d692511c692501c692521c69255dd712c6dd71e727ce5155dd71e75de71d721ce5154d5516547de5155d571650dde1251dde12545151ce11ce5150125dde01ce51521ced1511de92501de92511ced154dd73651dd71e757de5155d151e663ce51511e6d1521e6d1523ced2513ced250dd71e547d7d2c33ce92543ce92523ded2523ced1513ced154d6d1d75d671d713ded2543de9250d6d1d721d69250de71d72d671d701d7d674fd792c2fde92541157ce1157d6533de92503de92523ce12523de12511257de073cdd701d7d6d6dd773c27ded154dd773c27de12507de12517de12513ce12513de12513ce71531c651521ce71511ce71517ded1527de92501d7f6d5dd733c192c7d7292c7d7015530e170e155270e15533ce115015570e03ce1153dd773c032cdd743ce51521d7d6505151ce11c651509251d64f6d1d737d7d3c4de71d737de51515151ce51ce5151dd71e56d651d76dd732c5dd71e50d253de4d671d73d671d73fd792c01e5dd757d792c29253de49253de07ded153d6d1d751c65150d157de3dd71e521c65151dd716501153ce1d671d71fde9254d571650d671d70d565151d5530e0fce1150d655171d5570e0517d653d553ce0df69252fde1255fde1250fde12533ce5155dd772c03c651517ce51507ce5153d653de4dd71e50dd716507ce15539253de13de92523de9253dd732c23ce92513ce9252dd71e517de92507de9256d551651517d6527d79252d5530e2d6571e1d6571e2d651d73d5530e030ed550d15d560115fce3fce1152d5590e3dd71252dd716523ce11513ce1151d655174dd712c27d7d2c49253ce5dd732c25151c655151c605151c615151c609251c645153ce35157de35153ce09257ce4d5732c4fde1251925fde0925df63de71d72125fde1fde1251125fde0125fde47ce11557ce11505153c605157ce15157ce31157ce3d653d73d651d551157ce0925fde25153ce29253ce37ce11519253ce19257de0125dd65dd773c5d5516509257de01157de1165dd70125dd711d7d6547d792c1927f7c3f6d1d727d7d3c092c7d74dd71254dd772c21153ce11153ce4dd732c5dd712521157ce23ce51525157de27de51553ce51515153ce15157de09253ce05153ce05157de11157ce19253de09253de1d651d727d792c03ce92501d7d6555153ce0d651d703ce51517de51507de51501157ce3d651d727ce1153dd716517ce11507ce1154dd71650165dd737d792c5d651d74d651d713ce5156dd71655dd7165 0xfed155fef1c67d71cefd51657ce32cfd61c67de73cde71ce1c692c75553675551615553ed6592e92c30ef6c10e7d7df6f5511edf6d3c7c612cf7cd36f65926f5510edd71eeffc755dd516c1d77def6530efe53ce755106d5510eff6d25dd61cefef1cedd51ce7d51c6fd51c6de593cd6593e755116fe73de7d71f6fef1defd71de7d51f6dd51de7d51d6fe71defe71d63659361c61153c611772c125fe5155fe71c6fe71e67d71d6f651267d71e6fe73e6fd71e6fce1c6f55536f7c71e755126f55516f55126f6c30ef55136fd51f6fd71f61c612cfe73cefed14efe5157fe514e3ce32cfe51463c611632c93692c31efd514efe534e7d51667d5146dd514e1c613c7d5136dd511efd511efd515edd515efd51163ce7577d5156fd51767d5176fd51663ce33cd36de773cd6dd3cd6dfef3e6d151657d71c6de592cf65106fd71cefe71ce7ce33c755136d5511e7c6125fe692ddd77defe6927dd71def55116fd51d6dd575efd5156dd71cef55106fd5146f6c106fef3defef3cefed34efec927fed75532c925925d55fed3557d71e73061e7706167906157d2c30e72c925fd65153c61157d516d51516dd2cf6d755167d2c31e70e7d770e75771e7d7925155d3cf6d32c927d2515751516f925157d2cf6fd251557d5167fe6925fd71d67d5165fd71c6 0x2ae4b3f999fcfd74b4ba413a020dc051a02483108009be3805407b92014f84278046c0567570042df4b13a10200101014e40a00ad550136041ac1ed87b9c0136021582138206b071fab0fd4ad6022337b3a44012801049c11009f000f63a7c393e0140a6c1c010099112d01238445a7c4c2dc0042684450588f114c8092c730e7f2f528e236444530221c021400d54446cf28401b08122c044e58973f9b8089c406639963fb02949d22bc22273e4aab4c873287f8311499fe480e021f693a86066440d200765762381cd8006c078f03c7018e00070062803c681cc80f180084033001e2c0f0607000ab3841ac207e7f5a3f979fe2844c27f603fc19fe2436ce1f890f9b28ca03e4e1f6548329e221204e900071ac8899404ca0387113008a18450a0284013388995c4b4222f11001e4013f0822390f9c840e4446c0e01102a8816840500f2f10308818041062039078003c05c00272363881361c4e200752839139ca0c01040f81078136600dc727102669b050a0e24e71002c0037000f8fa717f003e851f4defc6f7d373e81df53afa006b0a35800e4e4002e0038801c804cef8ce783a010d1ec0cf4ce2403bb01de42c046b024dbc268b4f20492780b16858b02cb690690b3b9d5d8ea5a74022c010b804e848742c3a00b38b59c58ce693a011bc08eaea067403b99d0ad1656752b3a3901dc4ea047471000a9d5c00c2a0d15038a88dbc46dc073f6230b100596daca236180254d400585e2358328119414ca706a081f8881044c2021c012017d952cca0723012d99c0818d26f02370100c0584d0c2246000974b0bace0266013284164060467590632244d978c62261112f808cc0cc4076103300009c0ebe0a5e00138316c22b6925d03ae01d6c0e58002b00000d48c0202ba2f2f2d018bc00b202002f9781ce4de006e0006168000822720400028000c0008000104170201160b6a0150402a6815580eaa06540aaa000d00c44032612930b0985670034c15150013408a6074d33930b9480ca2072203a801d300e4c904e01a7830982c9c044c019319d00f04c584d01930a130004c152602a099d2c0c945d492ea42c1180e8a07470523028a520520a3f2f22ac1100e8616290894814a45c80034003a101d040c4c03400513030a4004607390100810fc0c00aa18000601c2c0e7c073d0f1e078440c2007033b1d828e83c1a0739019c030dc1802023608140089c044c070111140889c44002202000001c003e6a1001079783c9c1e060e14049a02cbc16080933059602cc8166209300417824b810580903039681cb00e56072a051501ca40e0219280013800980000140007000688cdc46102500120008c00440009051081c0462401b170d8f8ec783c2e060c108b8787484381e0b0f060786ca0105007280d018640e300717018604c2c181a0c010f09078343c0010011d860ec2c761a3b1609008742c3a1a1d150c8a0644c462419040c8306444461e23101187864380e06390d00060002c0014060903840181c0e0c070503820180412060802038081800040000 9 8 (fun i t =>
  if Nat.blt i 624 then
    if Nat.blt i 288 then
      if Nat.blt i 144 then
        if Nat.blt i 48 then
          (dagLookupFast 0xd8b348dce23269c42efcabc1ad4eaeb6b43a99ea22a23672b982642f8d9a2c583be0837c31e8473b5bc968399a360b17a45d895ec551538e4d091eb422cece398ce223690c4b2f10b822b1894c177031600dc001 0x80682402c02015f102ac08055c4002aa001350009280036400122000490001c82f59c062c204d5d0269e8004b4029fa0b8ef0126c8003540012a0004f016248000f401c12095dd05ae680c6740031a00d610266c80c2b40341209601058f882b744002c200115000828003640015a00d67014b082a5741529a0313d0009680037c049b2000d70106680031401c12095dd02ae680c6f401ac203109000828133640615a0307100cb08073640398201cad052508071c403412031c1000de8005840026a091290008c80045014222001090006c800344001620002900d048258040abe20a1e102ae88005840026a001290006c800334001420009d00038827364138e20984500cb08073640391a01c4900e22807070128320196100e6c80359c032c20955d02aa680c4f40623a0010d0006e024364001a808cc3010388001b403412091b1018d0800644002c2001390009a800364001a2000b100014806824063c2001d1000c8800584002b2001490008a80042019ac80c960060ae02f530162780a51c04e8602e370169b00acd404c5a0222b0109480a870040368235840c91a0644500e10819074068020196100e328090440c81a01c0100d048077040f36204da1044c880033007192000450001c8210d00f062000210000e01d0641001a0196100e6c80d23400412069dd00ee88007300db9207d7103cb6806584039ea07ce900e6c8072340f2c2078d901a4681e1c40f4120498103cb681e5840da3206d0901a7a81b2b00c95206c65036148120840603a076090350081b7c40eac2068e90007281d3640d11a0688100d0481c8040bbe2071a1036c8800584071f2000f700878800394000ca0002901c1081a07404ac2024d900e0e80682403b82059b1022c08005c400198040c9000568000a4000420001c02a0c8065840385201c2100e0e8195840c9b206167004b08174740ba1a058fd000760131940005e01c29000138040800903a019610227c8070a40384201c1d00d0480768401b2203181000b8800584002320010900082010404001f2000f4008788003a4032c201c21006b38065840aaba0554d0187e8003b4001b8038d90004a0082340010a00e0901cee814734092e20096d006b08073d4091d204cd90223e80c07407c1203a01020f880e784043a203d6101c74800394079b20388d01c408001fc020f20001d00cb080719403852018d901414806584039b201ca00124c80682403b4203591018c08095c4002c2001090008200a404000c802061016b0809234038ca0244500c6c80a0a4032c201cd900e500052640390201c7d012b3805584042ba0214d00e7e8093b4049b8018d90004380420c018f80101d0090780282402c0a015f5000d201a6840232806191006c200c60400aee00571002b201c58400a3805d19002860164200a208045010027e00b3e0039e800cf1002778003a0078c803460176b20b95805a2b82c14c13c9e08f4703d9f81c4ec1546e0a53604c1a822cb40c64a0472302090824c7010a36038130400500d02403e060020127eac93cd609ccae4de532342791011c7cc7e3bc3b25c1b91e8d88b06a4342d1d4128dd08464a3e44e1c2110d8b584c828142bc0912883830c04002000001f 14 5 8 11 2 5) (i - 0) t
        else
          if Nat.blt i 96 then
            (dagLookupFast 0x8648854482ca7d177ac9784a764870196d4b6aca6907658e6406604f5e875d455bc65b42580d5647528f4e514b4c45d642cc3ed03c893a4936112e202d432aca288926492409224720871e49179b1549134812050dd10a8d074d060502cd000b 0x995846a9264d91a50991c4c8521c0d100099584c9b234c1323899584c9b234c11a508d20438fa647132148703440028e093300997c46b02657132aa99522a282653532944e48519b2349132465e22518e2005532225d10448520021320e5c06602c28d15806c862f5195a2c710c34a3194c8528d613274a336518e21c553222890a43842641d1a00a358519b2648d4638890a43842641d1a00a3592d2c2655d329e934751a1a64fd467652364c9aa00b5324a5923ca0e2006c482a99132c08a002c0c148009c38466c1d320212004cc1235dd1ae68c5f402da6561326c8d28468ca64291806998246c0235f11ae8995846a1264d91a50990a4001a8d613246a31c438aa64450e1099074cace69611aae8d5346a3afcfd327699372a1b234b49a51920a400488c0d80b0c0364397a8c8d0e24a31151ace656132ae99534ca7a311d4686a337291b264d72c619820c98e2006f102a8d73402da6561187a993646982647133048d7c4c9b234c13238a358519b2648d322287084c83a6561326c9959cbac2355d1aa68d4f5f1fa64ed326e4e36469a934c32c3880134cc1235d11ae0995846a92007d0022a359caac2655d32a6994f4623a8d0d466f94364c9ae48c32441931c400de441107048d774ab9a31bd18c883584aa8a31157a748039499b2fcc17c508c1c46052300d1800a3825eb42019d46b099524ca528cd91a48a31c400aa24291a00625930ac1815cbea6564f2823924fc90765b372b9b154d4a6604f2d2614144709636391325050d42444060701018028e091ac0995c51ac265493294a336469228c71002a890a46802e20936ee9c7359b7a317d00b6b8584e28af1150072b8364691ae07170148c034a002ee0976b099455d9b26c9176388015410526c010d04b3784dba201611a7a8036400ca00290006868243b426d9100b08042402082901727c8d3d401b200b10038800d400523c113a0680005d41e0a097102b87d5c3cae1c506d281655c309158102ba445c40ace396102ae814f40a3e41188c8b8d36409aa04b5024a4324c78e2046c422a81134085e00290202420046bb2b15136a0b7824dbbacdcd66c8b7585b9b2308d6632b70a4601a7a096cbe9e584dab26d491a7a9e364f052000d3d049b804dbe235d13cb09b424f1b278290006868259bc26dd100b0b23d401b200650014800343412cde136e880584dab20149007a86825a3a2cdc100b0804a401ea007d0d048c7846ba2016100848028400ca002900068483c1412d60480fa83791fbc205d47ce8836941b0a057502b38e5840ab8f55902a63c5240a3a04fc727a813b40968eca074338f0a40848800d3d04b45f4f2c26d3936948d3d4f1b26cd13c38868259b826db100b0b23d401b200d10038868246b62016100a480364241e0a090b02857d41bc8ddb106c2815d40ace396102ae364a409f8d4f502778d364092a15fd0af6837741b7a19ad5eb0834d4a9f214e9066c83244189200390cb38c58432ba193f0c9a864b429fab8ef146c86354212a104d621eb058549b2a4ad5238a90a42c1295bd2ad8a5674ab22018c62c485584aa9255450a6ca82b550e216092b00957f42ac2ad352a8a85365619a54ad004eaa1c 16 6 8 7 2 6) (i - 48) t
          else
            (dagLookupFast 0xa809a6c5a44aa0119d4b9b48994898c2960b92108e8e8b0e880c844f80507b9377cf754a74056b6368ca641360cd5ec85d855798554953874ed34623430c3e533c48365834482f542bce26d4230f204b1fc21c4e1ac611660cd20795040e0010 0x11e8246ddd1e5846d354a3d478e51e364348d1e1c4ee091e7c401053b3640021068246d910c60479710058469190045400d9002c400911e83c9e088e7c46de51b7546dc54a61479748c39478dc8d3646cd51a251908d0121ccc71011347a091b704d17d1e5846d591b52434f51e364d08d1e1f4d0451e8246de11b74479611a3d478d900234787d1e8246dcd335f479611b4a478d90d23430354158504d90682431e10c60479710058401151a3e400f4873c478e9002b47a0f278246e051b7d229d0887040d851e5d479673258225491a3f12cf5013b2187c3a115416731584ed5d214fc5535064b4ecfd503bcc0d906354ec972e164ec4d310f5416731584ed5d134f5412d3b3f540ef2f36400d53b25cb4590013c2c49510f5416730584ed5d3b534313d504b540df2f36484d71333400c72c1640d672e584555d15534313d0c474010d0037cb4d90035400b7112b400a72c1c4006f2059211632557c954f254fca11f2043c80dc8336c94d71c2d128af0f29208730f1b204110482531bd10645258d07604197d2f5840d151a3e4e0e903364cc91031c40c55031140c291b084401d0c004e2091c80471e11b744e1614f4d434f538364cccd15234007d381c4e0291503450010382539dd1573431bd0358534e9473944cd90c2343071005b531614c364308d4c1c40e0c7f82455e47077455d47e73431c43f6f431a47d6440d672b584555d15534313d0c471f115033bc7ce87a39414df2a3652cd54a2d45494492340c87291c40c6d0313ca02903090a40d030103001498251db1495840115473d524d9491c40055480a518011e8246e011b7c46de11b74479611b4d46d291a3d400e51e3646ccd1b2b4688d001f478711e0a4000d10004ee09126851d9d3b584794919454ecd91b244ec71001546c49020a46c013b584ecd91e234ec71071540829070846c011e58478d91a2347829070347967275846d5d1b5346d3d1b47430fd1e3b478dc773646cd4763046cb51a250488d0021c98711b1b4004f250a40024280340007240047a091e5846d591b52434f51e3646c651e0a4000d1e58478d91e1c41c351b0a4341d020047a091b6446d8d12605197d1e5846d191b4246d047340434f51e3646cb11e1c400351e0a46c110003440013b83c8e091e81479f51e79479c50369c7da07a674ed6722584795d1e4f4751c48454050d1e3f1e4f8783d1d4f13b3b110eb2136478d5012d478947424c8071011b09c551e134042f010a478047200476091b6f469b11a64475610d52474d90d23474711d0a4940d0e0047a091b7846ddd155f479611b5646d546c5446d451b4d454f51e39478d942334348d1e1c478291503440011e58435491e364348d1e1c47829070344001218247601197c469811e5c485614155505351945515092341468f91d3d484d91b244748c6e22484710015474450f0a400211d07468011e58478d91b304348d1e1c478290703440011d82435dd1b74469cc6c72509bd1a6c4357d445c4656d1d5846d491a51474d91a30468a11d1c474292803438011982436011958435350d4a435091936434cd15234647d191c464291503420012182476011e7c46981195c485611e55475491d4a474e92139484d9422448471001543c2900084741c5c06474111d8246a01437c469e10d74475614345469086640474d9422b4e481191f474290003506094280435f1427450561423a400e54136508a1410a4000d1d58474d91d8246a011a7c469e10d74475611a4d469286648474d942334e481191f474714182435f10039504d94230504711d83c7a091a811c2011a7d1bdf11a791ade11a751a9d11a71469a51561475751d591b5611a4f0f534684a4691c6542474dc6936468d46733468b4642b4048710201187f1d1c4686d0113c702901090980d010102c01197f465ed1977465bd036748d8d235846549194a434f9193a48cd90d2448c710315424290d08400112359169611957c6949194fc5d29193f48cef1936464d5062d46497151c4186f06154644d060bc142919094c4151901466090d6f435b10d64465610d52435451936434c10d2846471190a4940d0800466090d80435fd155f465610d4d435290d42464d90d334548d191f46471190a4540d0800 16 6 8 8 2 6) (i - 96) t
      else
        if Nat.blt i 192 then
          (dagLookupFast 0xb007ae47a993a0659dca989596c792528f8b8b1282e17e917c4977546f216b8e67cf650b5fd55c0f53244f4f4a54451542c93d953b0a3b003a82380a36c5340b2d1c2ac9284a25ca234a21091a1c168e138c12c30f4e0b5008ca07c4048d0012 0x11958464d90d2346471190a41c0d080041961073641c8d071c41c29070341c0131824019d1b6443181005f401610045468f9003d2f8f1003a400d900244008cbd2240071001540029070047a07367f479f7277b479e73677479c7346f40da72b674ed9723634ed64a9584795d1e4f4751c62454e90d1e3f308f93b3b304eb2136478d5042d47894c024c8071041b0cc551e134102d1e092fc2104052f0111e7f479ed03674ed8d3b58465151b3e478e91b08400133a592a1632757c9d3f1e47185170243c9cff233b25cdb2735c08b7272521073021b0c8572713c082f2709cf414ba01479614252478d94223478711e0a56c0d3b82479f11e7b46d811e5f4ed611d4546cf91e3d4ecd91b244788cb8224ec710515560211d0446c011e8246d9d1a5f4016d1e5846d491b51478d91a2347829150341a090c68471811e5c401613946465151b3e400f46c3c400e9003640091001c40054311440029000047a0cb78246dc49d6f2d9b11b6946984705f41574b55b47967365846d4f3c52ced451b4f46d1d153f478ed1e37ce4d91b3546cb51a251ac8d3821ccc711b1b4d44f250a414243003414053b8247a011e7f479713b5b4ed614155465151e3a4ece53b3646c913b1c414551b08400111b0047a091e584b0f55439478d90d2346c651e0a4b00d0582432011b7c455e1525c415611556469541254471452c4d455090536568cd1523564812a1c454291503454011e83c9e091b81cf2033b7f46dc51b69455851e5d47967325846d3f354d46d1d1a3f1a8f5383b478dcb33646cd4b23346cb515252c48d1e211107f331c46c6c4013c942905090bc0d050147a091b7446dcd1b6f4717d1d5b479611b5546d491e364688d1e1c4782915034ee091e80479ed3b5850555194546cf91e3d4ecd91b244ec710515560211e0446c011e82509f11b7846dd11b4e508f500234007d1b1947829000341a091c8045df11c6846d91005840155004d401090041468f9003d170f10039400d9002c40071001540035000a400012182469811e5c485611d45475091a3e474f4123c484d91b2448471001543c291a004ee0f3a8247a073980479f7327c479e51e71415a53b6547984af604ed74ae5c4795c9a554793c8d4d4751c69454050f0e41258d91e35404b51e252b493201c4046c2e154784d010b40424ac0848414ab044edfd3b774bdbd506b4ed9d5063541611e3e540d92f2f460691e12400393b084ec1095584ed5d064f4ed1d3b3fcc4d90635c30bd3b2d4ec95061d4186f381a5445d3b134c43d3b0b5402550054ec051859ce161175745d3d174745d0d2f3f400ef0736400d5002d400970b1c4006f0b154004f0b0d4002c0a0a400041d004ee091e80479f11b60479711d4540105000847410a9592a1633257cc93f2a47c890f323fc88ec9436cc8d70e2dcc894831cc386c2d15cc84c1c0bc3824a708cdc14a6014ed61194546cf91e3a478cd1e234ec71031555421000428d610d5447a091b80479611a3d478d8a2234787d1b19478292d035056141364348d410a41c0d5782559a1575840115553e550f4a03c478e9571c40055550047a0ca48246de49d7746dd4a17346da533610fd7d545d27d6d1e59cd9611b5746d4d1b47430fd1e3b478df323646cb51a251588d382122067250a40c242c0347a091b5f4016d1e58509491e365088d1e0a4940d1e8246ddd2c5f47961153d478e51e364348d1e0a4b00d3b82505f11b604797141454788d3b1c400550008478113b8247a011e7c505711e45401051e234ec71001540021068254d811e5c401611a4640115001c40055000047a0f278246e049d8046df49c7c46de51b75cd5d11b6952d851e5d479649b5846d1d1b3f0f4f5013b264e51e37268d91b2d46894672340487250a404242b035416495584ed5d214fc6535064b4ecfd503bcc0d90635c28bd3b254ec4d310f542093b804edf11e604ed713b55485350049540d9002f40049210e549610651418b15059255613b5744d3d504b4ecfd503bcbcd90035c24bd3b254004f07125443f215925d633357ccd4f334fca51f2143258dc9436cccd71d2d144af0d29208730d1b0a8551e8246e011e5846d351a3d478d91b334008d1e1f478714158504d94230504710682431a10067401610045491091a3e400f4913c478e90036400b11b24249cc905b47967345846d5d1b5346d3d0c3f1f0f51e3b478df323646cd51a251408d3821ccc710313 16 6 8 8 2 6) (i - 144) t
        else
          if Nat.blt i 240 then
            (dagLookupFast 0x8e4789938788831282437e507d05794f77c675c871526e8b6c4967546605638a5f905dc75cc459cc5942560d51534fc64dc84cc4490f45cd43c842073d9239123747338f32c3314630052e862c88285124ce21cc19230e6b0a8f070e048a0012 0x406824086c40058400524003a4003940036406b446d9e400924048e4038a4018640182401744016840164401630ef62401604015f0ee5e4015c40158401464013e4065846c4a40736407344071640715407124070a406824077841374413704006c40058400564004e4002c00e2a40023400204001f0241e40012400110ec104000d40658407364072b40682407784037440c704006c400584005640052400510dd504004e4004d0c94c4004a4002c0ea2a4065842942407364072b4071c400824077740774400730e8724076f4076c4076440063406584074540742407364072b4071c40358403494133640c2b46b2840c1c4035846a394133640c2340c2040c1c40c1940c0a4048240c6840a63413584584e4054a40345403424033640334403330e6324032c4031c40c1a40c19403120e510406824078040c7c400584004d4004240041400364002b400284001c4065843356433524073640733407234071f4071c4070a40682428804057c415704056c4246440058400554004640045c3e444004140036400344002c4001c4001a40019400120e2104065840736407304071c407084065840a46469424683e4073a407364072c407244071c40712406824077846774416684006440058400564004640024010224001c4001a400190e018400120df10406584294a4073640734407334072c0da2a4065840736407304071c4065846846433424293a407364072c407244071c407124070a40708407074063640a1c43737c0636433354332d4332946825407210da1c4071b407134070bc3f0a4070940c59c0658467574054f42e4b46747400430d2420dd36400354002dc3e2c4001dc0b1c4001bc3e1a0dc190db120d9104663646323462204651c4641a461074075840a45460424063640334403240d72240a194065842942407364072b40682407784037440a730d67240c7040064400584005640052400510d55040045400424001940382425774157340c6f40c6440363403584074540c42413364162740c1c40c0843058429364292c4291c4291a42919429124290a40658407364073042928407274071c40708406824077045f6b400584244a400490d24840046400450d1444004240036400344002c4071a40719400124000a40682425804157c4287841574400584004d4004a400424004140036400334002b4002840027c3e264001c400084065842942407364072c4071c407120091040682407704036c40c684006440058400524004a400490ce4840036400344002c400120081045e3645e1c45d114065840736407234071a407070cc0640658407364072840727407084065840736407304072f407204071a4065845c4a4073640734407124070a407080050640359c0658425574155340c4f4074740343400370cb36400350ca3040029c3e280c8270c91c4001b00408406824036c40c6840064400584004e4004940036400344002c4001a40019400124000a4068240c7840074403644005840056400524004240041c3e40400194000840483c0682405814057d40379400710e7704046d0e46c403690d368401650d064401590eb58401574014f0e34e4014b0e14a0de490d848401470cf460cd450c744401430c6420e936401350d4344012d0c52c00f1200d1024e8324d8224b812487d2377922d712216921b68217652086417c61170601695d1635c2455923c582355722a4f2074720346200431f0421e7411d2401603f1513e1313d1003c0fc3b0f93a23136226351cd2d1b72c0f2250f0242231c1b41b1ab1a19719180180ed130c40d41e8241b7c41b7b41b7841b7341e5841b4d41b3d4003941e364423340d2341e1c41e0a4150343b8241e7f41e7c41b6041e5f43b5841d4543b3641b2443b1c4051541a084000441b0041b7041e5841b5641b5240d3d41b234001f4031141e0a4030341e8241b6f41e6441e634126041e5b41e5841b4641e4240d3d41e3641b2c41e2741e1c41e154030d41b0a40200 16 6 8 10 2 6) (i - 192) t
          else
            (dagLookupFast 0x9d859c459811960891d18d528a8b88c7835681487f487919770871966c556a09664f6583634961c65fc85f425c0d5a86598455cf544652094c184a0843d9408d3d4d395031de2dd02c0723241f4f1d091a0c18c515cc12cc0b9d08cb01dc0007 0x82d61059b2092340e328244504ac209364104081c7d0383a0959cb8b08215d0429a084f40e7e824ed049b91e364106a474c10010e552022a3f9587100098040741304821d1043820958410a4820e9001ca001f416b396d6104aba09534129e81d1d05a1a0b37cb46c824d72a1820029ca8519449f2a106591c400368020903ba20073c06e481dbd03b620658488749e0e5039b2073040e5081c81038fa071c40e1481c1d03802095841092824d9041820828410408447d048e2090a4180e8340104ac2093641060820a104102791f4123882e0904bda096f488d09e19d05ac20952412948210908a0a083e4127482cd90412209232304482c71018ca091122e20834290480206584108481cd93b962071940e220144103802065840e6c81cc103940052640e4081c7d038e2068244b00815f103b42086442ac082571002c20055400a580d410026a004a22a90800d90016200244003880069000c903184002245041000520000416b082cd90491a0b1c40e32824450c8520800412b396161042ba08534109e8211d3b1fa093b4126e448d9041ae57304105b954a32b0e2081b40027950290004e530740002170013a2ce02584eaae9d53d03a3a11434ea7e9d0ef291b200354005a80097288e2001bc9a328004f2808a000b01414800040e802095841084820e9039ca093641068820b1048520a0740d0481de1043a20a7321ee4831c1002c20052400a380d4100212003a40072800290003a065840e6c81c7103412086c400b080149002510d4840074800e5001b2065840e6c81c8d038e2070a40e0081961039b2072840e4e4249903902071f40e14818d90505206584dcac85549039b2073340e60424b903902071f40e3881c2903822070040cb09a129039b2070a40e0881c0d031b20a1c4141482801379be06364dc6a9b8b53714a0a254d24393c71038da071340e16418290382a07010120081961039b2073040e5081c9d038e206584e6ac81cd903982072840e4e81c71038520700406b38196112aba15534189e80d0d039fa033b4006e42cd9001a90a3040052420a08393905264004240c83268fe4e1c4002641029000080800432b39316106aba0d534187e864ed0c9b81e36260b24bd6096ab92c5324a9e4811c8c9f9163b2526e498d8921a9223023e5a470a08990911202203e484708d8d90e1323414430248103807012020081a090e302005c400b0800f9001b200334004e80071048d219194001480001034120c68418c080171002c200494008c80115001b200244003880029000020b82410c08257105ac2095241294825090020a0b364104882c71000ca190a41c109141d0400206b4401348125901c92018e407148061900c120170402d8805ac7fb520168402ce3f59900ac2014e4028c804f9009b20134402663f8c900962012718c4c804490088817104020081a0938b422264400b080119001b200334003883c690e8ca0b0e4321a8002900042000703a0c81a090e3021e5c400b08e5190ca2a00004e50780a0938c0a717d4e2f29c5c50034a04654e2c39218100aee015c402b23ed6100aba014f4028f9191900a1e0041c966c804d50096a0125c004992871008de4919402268042c7d0520109c8e119181d0080e000040d0485e01003e2116040094801150019a002b40038800650006e3e0c40014800210003a075841494828f5031b20c344e05882859050520a0340d0480dd105398f772418e0801610028a004a4007a8005900052000343cb0878d90691a1b1943c1481a09063c20074400b0801590029200414007a800a100138f5264001481a09063c20874400b080109001d2003940050800650008a000a4000e81ad101d5201a6401248123901c520186403048060100be20168402c88058c7c3120160402be3cd7900ae2014a40266804ac7b152011c40234804647a0c201124021a31431034126f80404f880129001ea223940066800ad000e20019400088120f014123581846fa80de722bc20175c48e880da50030a045d402b23c56100abe4456402a78014900a3a013f40277908e50096e4128c823390447218520109c800e81a091a3a21160400b080029000420007 16 6 8 9 2 6) (i - 240) t
    else
      if Nat.blt i 432 then
        if Nat.blt i 336 then
          (dagLookupFast 0x968592128e4f8d4489508709829280497f0579967845768775066ed96cc86b4667ce6703654761115f085d865bc75b4258ca57c452954d5549503fa73a943498320a2d5328d2264a24c61f171d081b4715d6124e0e8f0d450911049202490009 0x81961039b2073340e4e81c71034120770432d8831a105b220058400a480129002494e4840074800d9001a2003327064800b100138c92640d0481da106b223e60412b8801610029200424008250d01001b2002c4004880064040c2065840e6c81c7103822068240ee0865b1063420b64400b08014900252004929690800e9001b20034400588001082012065840e7a81cd9039820d2340e3881c290381a07004010481dd100399497240ede81db1222e2195b40cb081cf5221d2073640e6081ca1038e2070a40e0681c010cac20d494326c834c106942191c432148300d0400219584326c834c106942191c43304835ed06b7a3d60432b68656106a920d4a41a8c835090c9b20d2c41a5651ca90c8e20d1928c3080c35068523d084180e82401032c2071c40e3281c350385206584127481cd93b92207190123081c29032c2073640e6081ca004932071c40d048960102be2156841ac88558104ae20058400aa80148a2282004d4009450d21001b2002c4004880071000c9421840024800371f062000a400008656106a12193641a68834b10508a190a414068196119a72073640e2281c290381a068240ef0835d1053994072418e08016100292005127ea0801090008a000a4000681961039b2071c40d04835b1002c20052400944f521001b2068240ed080d9106302005c400b0801490025200491be90801090020810404006c800b100122001c40cb081cd90391a071c40e1481c210383a070040cb081cd903942072726e4c81c29032c2073640e6081cbc6d172072040e38818d9050520658466ac85549039b2073340e604dcb9038e2070a40e008196134252073640e1480d67032c2255742aa68313d01a1a0c3f40076800dc9d1b2003527260800a49b14135271b24c4e0710009e110a400020100101c12087742ae6831bd063223d5c412b680d610aa8a0c4540e7a8f4e9099b23f3047c5085481088fa0c1c418148301d060020b82488d082d8d05ac2095241294825090020a0b364104882c71000ca190a40e109101d040020483c05049620502bea0379406e2801a4a4342046528ac880d8499b02015d264b880564a82c2015729ea48053ca62520143282840510408a014d364026a804b49f16201251e64852871008d93c1a276324d06100898ee1219a1a31c3104bfa097b412ee825bd0333a0b63416b08254904a5209424e882820f9049d20b364104882c71018ca190a4101080c1105ace5e58412af97d4904a7e5c4a40c879610b0120a093f41677978d9049aa062d4124b96c71030de0619412268182f2605209094080a8240504ac208514126c820c104142082041238824293d03a0d0041304821bd043620864410b89616c972d20958410a482145049b208304105082081128fa091c412148941d06802098241100821fd04ada09584109a8212904212083a40a72824d90419a07234123e8247104852150741a00825610429209364105082081038fa091c4121481c1d0680209584126c820c104102071f4123882e0904c02097c410c08257104aaa0952246a08253504a511e484128480104892020b36410488248c959120b1c400328244495082190a416b0824e9059b20b1c40e32824450c8520800416b082cd90491a0b1c40e3286429040020b59cbcb08255d04a7a074741686824fd059de5d364126a800b5049292823cb4388006c858ca091324e228002c0f052090102a0082609043ba087340ebe80d6d04ac2093641050820813a8fa081941822824290603a098241100821f1043a2095841084820e9001ce04384126c820a104102001f412148001d05ac209234163881c650488a0959cbeb08215d0429a084740e7e824ed049b923364105a474a10010e5720c063f95029000490a07416b39796104aba09534129e81d1d05a1a0b37cba6c824d72b1820029cac519489f2b106591c40037938650439a035b412b0824e5049b20830410409d47d048e20982410f8800e7021c209364106082081000fa091c 16 6 8 9 2 6) (i - 288) t
        else
          if Nat.blt i 384 then
            (dagLookupFast 0xd294ce51c564c111bd10b9cdb846b50dafd5ad0bab08a88aa394a18897e7948d90518c5088ce86c8809977a475c771d06f4a6d4867585da75a0e55534be6484e42973cd738d033952ed32b0f2a04255323091f8e1c8c16d7148909ac04550011 0x133c12177742cd88959d0bb1a675842c9a815150b1d200394ce6c84491338e28e194222499c351785215084180e8440101c12257742ae6831bd0632203631cac480d61061d200394266c8589d0611a0c2041838830290600204b44b1528169501d0a03964071c812340c4620482406de831a1003397f66406c880d7100ad96c5a426b08311902a1216412fc80854f9019e9333c4067480cd90196203244063880c69018c97d184062480c3469862048241efe9c5ed37bba036c424c88898d002e2315b45eb085905019b2031c4063280c2940042120745f049bddd09b621264444c69c57d102da2f5851a9a81d150921213364263884c6509852130440704939dd0ab9a0c6f418b880d6d01ac28c3d4187484cd9088fa0c1c4180ea3561291d2023951a6c8447d468e2008240ee881db1032c28c42418749e0e5039b2071f40e3881c290383a070042d049d5dd08b621164422c68957d3a2da16584229a81d1508a12053d42c6c844b10b0e2111a422325cc614588a160a4260080d614522a893d4266c85481088f9741e4183883065060520c004b86ca20ad4311a5c1c50e32970293983a850042cb08450908a0974404e67a858d94211a161c42c1484c0101c12257742ae6831bd0632203632eac48317101ada035840e7a830e9099b2162742a408447cb98f20c1c418148300101c121a77438e680d61091d247394266c8308d01c1e738242af257ddd0abae4873418e3915bd063497964406bb87d7300ada03592f6b08555d0aa9a0c4f4188e5e115061f9773d4067787ce9029b97a365066a928b50612a05212ec3f9c871018da0313ce21480c24b903a03012e2008ee090cb3a1e5f476b0879351d9b21e334144e87871090d247194441486c01034121668400ce80161001f20036400668009c69132001c412348646500092001129220800290000206824bed6831a10033a00584009280115001f2003d2d678800e9001b200244003880029000028282490d8849911131a825840082920f5411b2821c4003291c290384281075000081961039b2073040e4e81c8d038e2070a40e0081a0903b421b64418c080971002c200524348c80109002080a4041c7c800f40a9e2003a4006c800b100122001c4003480064b58c200124001a34431035a2009a43d2c97e54b7ca20392403225b24100c121d70402d8805acb73520f68402ce4c99900b220160402be5a97900ae201584029c80519009f2013640268804ccb6992012c4024e340990009200110342080401112c222364443881c650d8520904404009fe090fb827f6b4feb0809193f9b200334763881c690f8ca0b0e4041488821110396806444068ee09093424767476b0865150d9f21e3d0d878878e90d80222584446c8088d110e2071943c1482411080020259ce0b08415d0829a104f4208e81cfd011da02372ca6c840d737982102d41c4a80087018fe6e1c420368004f368520009cd80e80004360022283cd70480a05013ea0279404e2801a732b422265cd0c688964b3ac202574049e83d1d00a1e67414047f890fb009e9643c44477804eb351b202354025a8089712126691c40237924650109a010b2cc148002733046650740403890010ec121a8041af8875612126a453a43272874d90d1821a2843a38874290001a0e0040d04896010abe2287842ae8801610026a004a4008480104712020036400668009d00102001f40038800290000206b44b164816b93f55205a64012486a390ac520f8640304805dd00ba2016c402c88058c0b3120158402aa805350d23201452c4888050900a09414040274804e47e9c201364025880491008e2011a402325846100892010d19e1883e090837a0e6c41cc8839712c2da0f58410a483cd9128fa0f1c41e148941d0d002208241f00825f107302025c440b09f1553e26a0f4541e8480104892020e3e41e7a880d9081220f23cc84488071000ca0f1143a148380107c120877420e8839cf123927b6f41cd88397d072e2585b25cb483d61082920e5141e6c838c1071420e204e23e83c7107852280743400826090440209584109a8212904212083a4ea72824d90419a00234123e8247104852150741a008820907c02027c41cc082571102c2025541ea483d2907a12004141e74880e5101b27b2444038800650e852080841a0e8241107c120e804faf8839e1043a20f584fa8a83908ac2020e3a4007283cd93d95a0e2341c408007f2b8f20f0a4000e9f2093dc02087c4f6e89f1613d9ea7b3a40073810e13e1b27b284f6408007d3e052000741eb083cd9038fa070741f0483a01073e20e78410e883d610726a0e4a2b090838e9001ca0f364f6668388d07102001fcaa3c83c710003a7c82410f8800e7021c27c364f6609ec81000fa7c1c41f0483a01043e20f584f69a83cd9071820e2841c408007d078e20f0a4000e86801032c26e564dca481cd90399a072b40e4e81c8d038fa071c40e1481c0103412258042af88a1e10aba200584009a801290021200412a880800e9001ca0036400668009d0011a00204003e40c79000e2000a40000876090d4021b7c434f0835d10eac21d36472408647d07c1e638241d0257e01073ee247c41cf2575e1073a95c7441ce2839a50030a0f5d41eb2579610727e444d2b4948391caba12013bcc075800e5079b95b3641c6a564cd07169562b41c4a5548d0090e60202263e4447b310e20e1b40227984290084953074020254801034120770432d884da105b2200584009c80119001ea003640068800cc9d192002c4004e32c990011a00084000e0741900002068240ed0835911fb02095c400b0801290021200412888080071000d20019272308004900068ca0c 16 6 8 9 2 6) (i - 336) t
          else
            (dagLookupFast 0x89cd8903858e81127e4b79d275d071d06d916c066753658761905e4d5993564d54c653c451c84d134b474a44468f3d653911345330ce2d4e298f2884278425492093208020411d8b1a8c1984188414cf13c410cc0d8d0cc30bc4084e0354000d 0x40d048ce0119be23370436d880161002aa003d40072800d9001a2001c4342281961039b2192b46eb38096119aba334f4669699cfd001d9ad364006a80095000ee071c40026048450241e028240b02815f501bc9af6c406c28057500ac9b258402ae6b928d6242013f2787a804ecd89b2012540cb082919039b2071c40e1c81c3466062070a40e0881c0d03802068240ee084db109b420064400b080139002320036400408004500072000d274188002100039aa064000681a0903b82036c418d080191002c200514009c80129002499e484008c801172722200424006c81a0903b42676442cc080171002c200464007c80071000d200164002a040510009200110082081a0903b82036c418d080191002c2004e4009480124ce24200464008a4111100212003640068800b1032c2073640e4e81c8d038e2070a4010481ddd03ba2007334ae481dbd03b62075c400b6819614820a073d40e7481cd90393a072340e4081c710385203584069284cd90b13a0c234183883029024120c604beb684d6133a4a584640a8480cf5019b2032c4065668ca9018e2030a418108301d034120780418f8801610026a003a40072800d90013a0023400408007100052068245100815f10ab42056442ac080161002aa00494007c800f4819e200394006c800b1000e2000a400108001d03412077042cd884581002e200584009c800f9001b2000a400108001c02032065842c8c81cd9038e2071a40e32898d9130e28f1544c14819610b232073640e3881c69038ca071233a2099d67032c2165742c968151d1721a163f2e67c800eccf1b2002d4004a67071000598f0a4001240c200403a000140eb081d05051ea0636406688284505052065840e6c81c8d03852068240ef080dd1053999a72418e080161002b20052400a2665410020a003d40022800290241e068240b02815f501bca046d400d2691a102329a264406c25c98100aee495c402b26a56100aba014b34e928051cd0a3201433408467d04cda02013f2a67c4ecf4811e2013bc92746a0d900969982c4024b90090d30e2057f40af680ddd0235a036740cc68bd6133a4a034542a7c814e9019b203244063880c3901842000440cb264561032ba064bc0c928191f0322a064340a7e8b8ecc49b2062d4084b8b8710207a060b408128c4150180a058244ade855b12c31a255f400b6815610aa92155140a6c8a09d1411a2a1c42a14816090ac02157f40ab08ad3502a0a153d40a6c8b0cd0293a15234003e8a8710a852068240b00815f10ab02055c400aa801250022a00414006c80091000e2000e4001080011032c2063640c5081869032c2073640e4681c21032c2133e40e6c81c71038b2071504a2881c29038022f59322b084d5d09a5a134740086814fd171d988364005a80097168e2000f3201c8002d000498f084000a80004c69b2038244aee631cd01b1a0c5f400b680d61099b216274184683029034122580458f88add1002c200414007a800e5001b200274004680029032c2065140c9a818d9032c2073640e4081c4901ac98958454ae8a94d01a5a0c4740086800dcc41b200313065e800b49c15a0029c583880d61099b20c2341838812092fada13584b08c81509019ea03364065880cacc3152030a4180e81a0914402057c42ad081591002c200554007a800e5001b2002c400148001d032c2071c40e3281961039b2070d40e1099d67032c2165740a8e8b90d0b1fa003b3066c800b50012a000b304148002404039965932ab06515cc9a998b4f30a865f4fcb69d9923731c6c628d4c214981272c24a4d08c7f109871c1e826204280780a008240ee881db140ae2475b40cb0a3109039b2072340e3881c290381a0700 16 6 8 9 2 6) (i - 384) t
      else
        if Nat.blt i 528 then
          if Nat.blt i 480 then
            (dagLookupFast 0x88610846074c0457ba8f039da33aa5740adf49ba2353164aebf517072cab55dc9cf9342a5c647de8d150e61f543b5a72a0dc49a8830a45e94b16148d2710483081790201fc43b2466808ff0ed81a1c20a0384058c08180c2000c 0x29859cf2b08615d0c27a184b4ce8e8010f3c1b200354005a80077058e2001bca83584864ce022188242eee85dd112afa005b430b085d550ba12174140a7a860d90c0e2171940a1a85c293b0421507430b085d150c1b2181c42e32814350b852080841a0e81961039b2070a410108341d0c412177042ede8616119a72174642e8a771110c1b2173342e5676ca9170fa171c41224834450b852970840a0f9dc1903412178042ef885de119b2200584007a8008d000e200194001a8002900042000740d0485dd1002c2000a400108001d032c2073640e3881c69038ca065840e6c81c71038d20719430b3809610baba174b42e8e85d0d471fa003b3ae6c800b500129d61c40016750290004e53082840e80005032c2073640e3881c2903412177042ed885da10bb2200584009c80119001b2003440066750c90013a001f40024800442e081e6593cab07915cf0279dd473b4865f8fcb71d9e2363be6a764b47c129de1c3b0367546477898d80d3a61629c28a084911082020e0500500412936840ec88018ce7b12966040ebe43d7903ae20658408aca4939019f20723cec4481c71038d207193343081c35034120768406c883181002e200584007c800f40a9e2001c4003480064cc8c2000d40cb08595949272113e40e4681c71038ca070d40e14820210683a068240f00859f103bd9cf7a42cf0845810011a001c40032800350005200084000e81ad10055204a640f4a7469101d1200924091c80e2900c32018240300805f100bd9d07a402d08059100b19ce62402c08057c872f2015c4024790489008e2011a40232660610086a1b9c466e4801510da82954c44eb08988d138e2071540e10a3c0103412078043cf881dece2bd213784007a800e91d9c9cb38400568008d000e200154001081961039b20d2340e1481c0d004121b7740ee8801cce4b92945c4a8b681961039b2072340e1481c0d0f4121b7f436f686dc0dcb721b67406be8796d0f2c21b56436a4834f50f1b21b340326486cb10611a031143c1480c0d03c121b8040ef881decdf3d20a5f4148a818d9021a2702c41422828290501a3b5843cac879390395a1e234763881c55038421e58436a4834f50f1b20c2343c3886c690f052030343cb0834f50f1b20a1f43c3886c693c88a700743cb2715610daba1b534368ea4cfca01ea073b43c6f9d4d8e21a21b2d3865880c947b88e250a40e123580d0f2c21e3641a46878290381a1e824370086df10dbd9c17a43cb086ce9001ca1e3648446878290001a0682467008cdf119bc21b74400b080115001ea00394006c8688d00052000340cb099d3949232073641a4681c4503852070340d0481e01063e2077b37cf499dc10022a0036400468004500052000346eb38096119aba33534668e830fd001da0037c0e6c800b5001281223ce814800246a81a1b6a3766c879610da8a0c3d43c6c8348d0f0e21b1a43c148300d01c11ba73436d880dac0cb520c5f522b880d610da5203493729084cd93397a0c23418148300d0241e028246b02731f5003c9c878408ea71dd0e3399c272370e080da501b0a015d402b27296100ab9c056402a66fd48dea89bc504028e804fc9f1ea013b4025a3d8470785201091a80681a0903b420c644cec080171002c200464007c800d900122002302a4481a090b3a21160400b08002900042000740d688127900492048e407148061900c12017436ce4805a100b22016336ac48058100af90c5e402b88056100a32013e44eb089cd91311a070840d04879d1002c23b1f3663c80021034121e74400b080148d6a82004543cb0878d90691a1e1c43d048796d0f2c21b4e43694834f50f1b21b34436666c0c90f0e20c11 15 5 8 9 2 5) (i - 432) t
          else
            (dagLookupFast 0xbc1aba86b6cfb603b543b18fa769a05c9d8b99cf960f8d6389ce85917ca4790e73d56ed46b8d6712654761115c535ac6570f540c4f924ec34e034a4f3fab3bcf388d349031cb30462ad626d02252196414d20f560b8f0a0605d1048502490009 0x41e59c7b5841b5741b5341b4f41b4b1c44941b4740c3f41e3b41e3720f3641b3541b3141b2d41a25147234032141e1dc7a1c41b1b40c13c250a403090e6034030141e5841b4941e3640d2341e1c41e0a41e824126041e5b41e5841b4641b4240d3d41e3641b2c41b2b20d2a41e1c41b0a4120840c0743b5843b364790843b5843b364192b41e59c345841b5741b5341b4f40c3f41e3b41e3720b3641b3541a251462349f2120a1c49f1341e832168241b8141b7d41b7941b712136f40361c1f6041e5d16f5b41e592155841b5741b4f41b472124641b431f64241a3f1453d4043b2143641b3541b2d2112c2102b20e2a40425c251c41b1b20c1920918404130e40d41b0b0bf0a40309c1f081710740401406b4400b2403ae4009241a8e40c8a40f8640182401774015c4015bc005a4015840142401412024040e3e4013d1553c4013a401364012c401244011c4011a401191a1184010d41d8241b6f41a6c41a5c4005b41d5841d3641a2341d1c41d0a4070341e8241b7741b6741e5b41e5841b5541b5141b4d40c3d41e3941e3640d2341e1c41e0a40c034218241d8041e7c4215841e5541d424004141d3a4213901e38421364211c400154000841d0741d83c1e8241a812068041a7d2057c41a7941a7541a7141a6940c6141d5d41d590ab5841a4f1c04d41a474013bc463a0fa3941d372043641a3541a2d41a251622340121c4620c1d1c41a1b40113c1c0a401090e30340101406824078049e7c40058400554003a40039400364001c400194000d4000a40e0841a07406824076849d6449c604005c40058400464004240041013404003e4003d1143c4003a400364002c40024406b447eb242eae4009a42e964059242e8e4058a40186401824017f40177401704016f2026e401604015f1135e4015c4015bc005a401584014e401464013e4013640134401331a0324012b2012a4011f4010a401084010700b06438824177741c744255f4005b4385841b42438364381c41c194280d41c0a40e0841a074188241768417674185841755417464004501b44417414973e4053dc773c40039418364332c4181c417194050d4170a4080840d07406824387041e6c41c604185c400584004e4003e40036400331f332400274001c40f1a41d19400124001140008400044200340682417804177c44264400584003d400394001c400194000d4000a47b084420740682438804187c4387041e6c400584005540f4640045c56444004140036400331f232400274001c40f1a41d19406824177c40039400364000a47b084420740682438804187c4387041e6c400584005540f4640045c54444004140036400344001c40f1a41d19400044388241b77417744007301b724336f41c6c41a5f41e5b438584175241c5141c4d4153d43836415234381c4380a4150341e5841e3640d2341e1c41e0a4150341e8241b8041e584425540d3d41e3641b2c41b2b1f72a41e1c41b194050d41b0a4520841507406824337c4337841b7443370400584003d4003641b23400114000a400034068241c804177c41c68433644005840055400494003e4003dc533c40039400364002c4001c4000a400084000740658407364070840658407364072b43759c025843357433534334f49c3f4003b400371f336400354002514223400211f21c4001343883c028241c811ff8041c7d1fe7c41c7941c7141c691f86841c651f664405614015d401591fd58401571fc554014f1fa4d4013fc603e1413d1113c4013b0ff391fb36401354012d1f52c401251f91c4011b1f4191f118401130e10d4010b0ac0a40109c60081520740101406824077846774416684006440058400564005519e544004d400414001c4001a40019c561840682407784677441668400644005840056400464001c4001a40019c5418400044008240777407744075c4005b406584073d4073a40736407244071c407194070d4070a4070840707467584165149b4546b3e467364671c48e194670d42f0a4080840d0749a584113e479364790a4080840d07467824167742e674116040a5b467584164e4164d1ec4c46736416331eb3248e2b4671f4671c4581941715411124161142f0a4080840d07406824077048e6c48b604005c400584004e4003e400364003301032400304000a400084000711406406824077042f6c413604005c400584004e4003e40036400344003318f32400274001f400164001501e144000a46783c02824168141679400711ed704166d1ea6c42e694996541661176604015dc675c1ef58401574014f1ce4e401474013fc423e1ee36401351b53419f3319b324012d1e92b401250de1f4010b1e80a401091130800707003064187f418774186f4186b4676740663498584173e498364183340c274181c4091a41919417124180e46708400041e358406574064f406474183fc793640635c02334062dc0627418254061dc381c4061bc581ac4c19418134980f4060b40c0943105418014188241767417634175f4005b4185841745417334172b4181c417194670d4170a4080840d074065840655406494063640b3442333498591e358418574184f4184b4674740043c7836400351d7334002d0dd274001dc071c4001bc561ac181943058429364290a4290842907400634005b1e15a418584163d418364170a4080840d07406824347c417784004140039400234000a4080840d07 16 6 8 10 2 6) (i - 480) t
        else
          if Nat.blt i 576 then
            (dagLookupFast 0xcd98ca0ebfaabec3be42bc09b84faf25ab8ea2e39e529c8798128f638cca8b4687ce815a7e8b7c0a769674c77403718a6bd76a4666115da258164f634b8f475141d640463c8f32e72f0f291824d11ba516d312520e8f0c88094d060d01920006 0x47459c8158475574754f40747413434753f4743b23336400354002d400252251c4001b1aa194001323f0d4000bc070a4000500604c1b0340001c03004a58240f604225c4a5584023e4a536400334211c4201942016400124201140f0a40f0042f8324482413814137940071c7e704136d2156c4136917a68401651676442e614995d23258401574014f1ca4e401470f1464013f22436401351b2341a93318e324012d0eb274012540113c0e114010f1500e2410d0570c401091e8082400723e064010523d03401011bb4c18d320a30c408544771e4a96240e5e23b584004441b4023a3c402381ba2a18c184548245660454584554641b424033d4ab334552b0192a4541c455194030d4550a4560843307404b4458a9239a543392400911c8904558e4048d2388c46e8a40389c45884aa8640185c80844048240c6841b6440c604025c4135841a4641c42416411e44040e3e4033d1253c4713a403334032b1b82a4031c4031a4031918b184030d406824a97c4536841b644005840e3e4003dc043c4001c400194000d4000a4100841b07406b4458b24a8ae4a7a64009241b8e4838a402864018241b68401671c066401644016323662410604015fc445e4015c4015bc005a4015841a4640142401411fc4040e3e4013d1593c4013a4011c4011a4011918a184010d406824217840674406731e372420704066fc5e6e4066c406584065640655189544064943b234041f47f114310d4065840736407334072740b16423154070a406824077843b744137047f6c400584005640055188544004940023400204511f0521e4001240011233104a50d404832348242a8142a7d4037940071c7d704046d2146c40369c726840165c6a644015923258401574014fc1d4e4014b1fb4a1ef491e24840147c624614d451214440143c4b42c7f36401351b1341a833187324012d0e9274048240c604135841a4641b424033d4713a4033641b2c4032447c5847c3647b3047b204071f47c1c4068240768490634005842442400411e14040e3e4003d22f3c4023a400364002c41024401a54048d2308c4018522e844048240c6841b64404632136240c604035f1785e4025c4135841a4641c42416411e04040e3e4033d1203c4713a403364032c403244068240c6841b644025c4005840e3e4003dc043c400364002c400244068241b6440c604025c4005841a4640041400364002c40024406b44a6ae4009241b8e44a8a402864016322c624015b22b5a4015841a4640142401411fa4040e3e4013d1563c4013a401364012c401244068240c6841b644005841a4641b424003d47c5847c364071f4068240c7840c604025c400584004140e3e4003d2283c4023a406b446da6403a24009241b8e4038a40286401824017c41a6840164401631df6240e604015f11b5e4015c4014122940401392273840123c4122406584073640b16423154070a40704406824077843b744137047f6c40058400564004e40023400204511fc141e400164001240011225104a50d40483c7982405814057d4037940071c7c704046dc256c40369c716840165c69644015922458401574014fc1c4e4014b1f94a1ee491de4840147c614614a4511a4440143c4a42c7f3640135c0f344012dc432c1a60440682407684036440c604005c4005840046400424004100a404003e4003d0153c4003a400364002c400244001c4001a400191a5184000d401b4400a9400a6401a5222a4400a14009e4008640185c018440682403644906321a6240c604005f1775e4005c400584004640042400411ed404003e4003d1193c4003a400364002c400244001c4001a400191a4184000d400824076f4076c21d6a407674075c4005b406584073d4073a40736407234071c4070a407034068241c804177c41c7841b74400584004d400454003d40039400364003341a2341e1f4001c4000a4000341859c025841757417534174f4174740c3f4003b40037c7e36400354002d400250122340021c7d1c4001b40013c7c0a400090e80340001406584073d40736407234070a407034008240777407744007321d72407674a35c4a45b406584073d4a33a40736407234070a40703400830bc824077920677400752207421f7321e72407711c86f21c6c407694005dc655c1665b40359c0258415574155340c4f40c4740c3f17f3d4003bc653a40037c7e36400354002d400251482340021c7d1c4001b40013c7c0a400090e7034000145f824907c4907441f5c41e5b45f584903d45f364032b45f1c4a21945f0d4310a40c0840707404824047340c6841b6440c604025c4135841a4640542416411ec4040e3e4033d1183c4033a403364032c4552840c244031c4031a403191a3184030d49a824796841b6440c604025c49f5841a4649f4249f411eb4040e3e49f3d1173c49f3a49f3649f2c49f244a1b4404a14039a4909921a984038a4228645f85c68844138241a7042e6c4166b1ea6a4a06842e6440f604045f1165e4045c404584044e4044640445219444043e4043640434404331a2324042b2182a4041f4040a403084030700c0643b8241e7041e6c4196743b5841e4e41e4dc7b4c43b3641e33c34324042741e1c4121a4031941b1241e1145f0441b0343b8241e774126843b6343b5841e4e41e4d20f4c43b3641e3320b324132741e1c4121a4131941e1143b0d42f0843b8241e774126843b6343b5841e4e41e4a4194543b3641e3320a324032741e1c4121a40c1945f5b41e5840d3d41e3641b2b41b0a4520843c0741e8241b8041b7c41b7441e5841b4d41a3d4003941e3641a2341e1c41e0a4580341e8241b7041e5841b5641b5241b4e40d3d41e364332341b194031141e0a4030341e8241b7341b6f4126041e5b41e5841b4641b4240d3d41e3641e1c41b1a41b1920d184030d41b0a4120840c0743b5841e5143b3643b1c4131542f08 16 6 8 10 2 6) (i - 528) t
          else
            (dagLookupFast 0xcf0bc918c0e1bcd0b98db5cfb191aecbaa91a7cba5c8a1919f499dc69b0b990895cd9503940490108a1885d1848580907ec77b0f79c576cc6ee0699567c7629556b04c2a46d53d27389232d7292723961f51146c0f540d480c8306d701950006 0x422584025645d5242236402334b52b407274221c4021141e0a4100040682428804057c40768415604055c4005840055400494004640045400414003a4003940036400244001c4000e4000d26e0c4000a40004400034000042e83c068240581ca2804057dc8e7c8267942e6d40069c6c6842e6540561ca06042e5dc9f5c4015926f5840157c49554014bc494940147c4946c8545ca1364012d40125c4924c491c4010b1a00a4010126d00c9d584064f406474163fc8936467214061dc061c406134670fc9e0d4060bc810a49909499054160146759c9d58416534074fc964e4164b42a4742a43c99364001d19e1c4000b2620a45d37c9c364b0354b02d4b0294b42545d21c9b1c4b01bc9a154b41345d0b0cc0a4b30119d0046759c8958416574074fc944e4164b4054742e43c9936400354002d4001d19c1c4000b2610ac9808269064315845f494113e4073d40736407234071c4070a407084070740a00407592675840a4fc974a4074341637c89364113541129c95274152540521c961c40713c940a40701260004065840a4e4154645e42407364072c407234071c4070d4070a40700406584153e40736407234071c4070a407074070040682407704056842e644056042e5c40058400464003e40036400204001f2651e4001c4000e4000d2640c4065840a4e40736407284072725d264071c40716407154065840a4e407364071c40716407154075840a4a40a3a40739406364902740a1c40a0a40a0440a0340a004065845d4a40a4640736407234070a40704407034065840a4e4154645e42407364072c407234071c40716407154070d4070a407004b2364271c45d0a45e3645e1c4260a4b00045e37c933645d354b12d45e2945d2545e2125d1c4b11b45d1325c114b10b0250a4070545d01c920042f59c8158413574134b4074726046413434053f42e3b262364002d400252611c4000f25f0e25e0d25b0c4000b18f0a4000510b04c910340001c4d00c905926b58c8f57c8f4bc4d4726646c8f43c8e3fc8d3b26a36c852dc85252681c19f0b19b0a2630125a0040658407234071c4070a4070040682407804137c4077b2567a41378400584003d4003a4003925838400234001c4000e4000a400044315841356407234071c4070e4070a4070440759256584af578405340743c8b4140a3f4073bc8a3940437c0636c8c34c870a4070119a00406584071c4070e4070a4070440359c89584155741553403434073f4033b4003725436c4d0a400011990040483c0682435818267d40079c6c7840475c8874c877325572c867040465400614045d401592575840157c495640153c4952c85512535040143c49414013f4013bc853940137c4036c490a40101198002bb592ba582b8572b7532984f28f432773f2733b2b2372a1362963528c29285272702526c212591f2931c2521327e0a197011800040958409364071f4091c4090a4070740d004318241b644906340c604005f400584004140e3e4003d2503c4003a400364002440023c84224001c400194000a4100841b074070042eb142ead404a9404a14039a40699c029841e964a19521694403924049117b904228e4068dc6b8c42f8241d704386c4676b1e66a40f684046713066472644056042e5c404584044e404464043e40436404344043319632404274011241e11072104040e4040d07f0c4040842207c8306401044040324f024068324482406814067940671c1e704066dc026cc026b1e56a40669c6368c026712f6640665c026442e614995d23458406574064fc024e40647c02464a13fc793640635c0234c0633195324062dc06274a12540613c27114a10fc820d4a109c6b0743105c3d03404014ae824057c41c6841b64415604585841b46400424584100a4040e3e4583d12e3c458364582c4581c458194580d4580a40e0841a0742eb4458a14059e41a9240091206904058e4a08d24c8c40e8a4588915f884058640185c008442e824057c4057b4156841b64415604025c42e5841a4641c4247e411ff4040e3e47e3d15d3c4713a42a364352c435244051c4051a40519194184050d406824078041b7c4ad5c4005841a55400524005101b504004d4ad3a41e394003640023400204001c4000a400034058240c804107c415784525c405584155640e55015544145142c4d415424523a402394053645a33459204051fc771e42a1c4150a415074150042eb4405b2405b14159241b8e4158a4028642e824a77741a6841c6442e631fe6240e604055f15c5e4715c42e584a855415464014524a4441b4242e411f6404153e4053d2493c4023a40139c013842a361cc2c823244051c4051a40519193184050d40682471804757c414604025c40058400554004d41a4640045400414003a4003940036400244001c400194000d4000a40f0441d03400004208240e604025c4205840f424004140e3e40f3d0153c42036410244201c4001941d0a4000840f0740e00406b442eb242eae4009a41e96405924228e4058a42e864017f4017741d704016f2046e4016c4016b1fd6a40f684016715b6640164401630fb62401584014e401464013e40136401344013319232401274011240111042104010e4210d06d0c40108401072470640104420032460240682406784067040658406564065519154406494062b406284512705a2643b234ac1f4061a40619c81184a51547f114310d43b584193a43b364262043b1c407154070841b0043b5843b36407084518241d684236441d6043b5c451584414641e3e4213d2433c451364002f4412c42123242224001a42119c1b1842116400124211141d0a41d00406824716842264471604745c40058400464003e400364003340027400244001c4201642115400124000e4210dc1b0c4000a4000040658407364071640715407124070a 16 6 8 10 2 6) (i - 576) t
  else
    if Nat.blt i 960 then
      if Nat.blt i 768 then
        if Nat.blt i 672 then
          (dagLookupFast 0xb440b344b340b301b2c1afcca85ea54c9dde9a0f964f92118f0c8e048953819f7e0e7acd72e06f0f6bcd6a85670e634f5f8f5b51578f544d52874ecf4e034acd469144883e983cc73795358831512825248e22c71c1b14200fd10c4e04de0013 0x425a829ea4854884588429c0a29b6242f824136b407674136329a5f4585b42f584132b4131c4130e4130a4130440383cbc8282679cbb778267529f7340365c886340c61c6c5f4035dc885b40359ca35882657826534034340c3f4033b29d372993682629ca92740c2582621c8f1fc8611c860a4030118b0040682425804b97c4b85c400494004540041400234001c4000e4000a400044a783c068245881cbb8042b7dcba7c4357942b75cb9744a765400614a75d40159c405840143c49414013fc493d4013bc4939401372973640129c49274012540121c491fc490a4010118a0040659c9d5840653c9d514064f4064bc9d494b73f4b63b28036404214061d1891c406134040f42f59c9d58413534074f4134b4b73f4b63bcb03640021c4e204001d1881c400134000fc4e0ecb85929558cb757cb753ca74bcad47ca743cb63729436ca13128a2fca12dca12926a2727f1c1a80b1870a42f8245f67413584134e4134d2914c4131c4131542e114580d4130a4130442f58413364130a4130440359ca358415574155340c3f4033b405372913642b358263140c2540521c8f1f4031dcaa1c403134030f403011860040483cb582405814057d4037940361cac5f4045d42e59292584a75740547ca44642e43c9f424033f42e3bc8f39ca7364042dc882cc882b2902a404254040bca30a4040940405c88034040118500406824057042e6c4056042e5c400584004e4003e4001f2891e400154000a400084000440682428804057c415604055c40055400454004140036400244000d4000a4000442e83c068240581ca2804057dc9f7c8267940569ca06842e65c9f644006142e5d4015928e5840157c49554013fc493d4013bc4939ca1364012dc492c401254010b28d0a4010940105c49034010118400c9d584064f406474673f4061dc811c4061b40617c8915499134990f4060bc060a4060940c0540c59c9d5842a4f42a4b4074740c434001dc4e1c4001b40017c99154000b1830a4065840736407234b1194070a406824057042e6c4056042e5c400584004e4003e4001f2891e40019400154000a4000442f59c81584135740747413434053f42e3bc4e364002d40025cb40d4000b1820a4000510b0441659c89584115740747c9446411434053f42e3bc99364002d400254000b0100a400011aa00cb35928b58ca957c9f47cb243c6c3fca63b28a36c492dc49252880b2870ac4909c4905286031a7011810040659cb158406574064f4064bc89494053f42e3b2803640635404254061dc2e1c406134040f40682405804057c415604055c400554004d4004940036400244001c400124000e4065840736407234071c40707106064070042f59cb158413574074f4134b4053f42e3bcb03640035400254001dc2d1c400134000f2820e406584065140636403592805842a5742a534074f4034b40037cb0364003540031c992f4001dc2c1cca35928458ca057ca053c864fc6c47c88432833728136c4935c492dc49292682727f1cc491b1a60b0810a406584073640727407204071f4071c4070a407004318245f6b403644906340c604005f40058400494004240041267404003e4003d27d3c4003a400364002440023caf224001c4000a40008400074070040658407364071c4070e4070a407044070040359c0658415574155340c4f403434073f4033b4003727b364003540029c4d274002540021c4d1fc991c40013c4d0a400011a50040658407364071c4070e4070a4070740704407004008240777407744075f4075c4005b2795a4065845f494134249041407364071c4070e4070a40707407044008327c8240779c6c7740075c4d74c497327a7240771c6c6fcae6c4006540359c0658415574155340c4f40343cac414033bc863aca53940037278364003540029c6c274002540021c6c20c4d1f2661ecad1c40013c6c0a400011a40042f82413704906f4135841346413452754441336413204131c4130e4130a42e074580342f5841351413364131c4130e4130a4130440359cab58415574155340c4f4034bc8c494034340c3f4033b405372753642b358263140529ca92740c2540521c8f1f4031dcaa1c40317403134030fc860a403011a30040483ca882405814057d403794046d40369c8668ca56742e59276584a75742e4bca6494034742e43c8f414053fca43e42e3bc9f3aca7364042d40425c8824c882327422c881c4040b1a20a40401ca3004068240c604005c400584004940042400414003e4003d0043c40036400244001c4000a40008400074000040682407804137c40058400554003a4003910b38400364001c4000e4000a400074000440383c068240081c6c8040c7dc867c415794157540c7140365400614035d40159272584014fc494d4014340137271364013540129c492740121c4920c851fca11c40113c490a401011a10040682407704056842e644056042e5c40058400464003e40036400204001c400124000e4000d2640c4000a4000840007 16 6 8 10 2 6) (i - 624) t
        else
          if Nat.blt i 720 then
            (dagLookupFast 0xb686b212ae10ab4baa44a5d29f1b9c4b998b92db8fcc8d4a8aca874e83ce82c480897c9077946e65695464545c2153e14fd04bd047d0429539e3359130d32d4e2b872751244c23051f8e1e451a50170d14c910910f060ad1084a03540301000c 0x4068240974400584003d4000a4000042f83c8182413812cb74400694136542e614995dcd558401474013f2d11f2cf1e4010b1b20a40109401052ce0440483cd68242a8142a7dc6e74400694046540159cd558c4b522c3504014740143cce414010b1b10a4228240a674225840256402552ca5442236402234221f41e0a40904422584223641e0a4090440259c8358410574105340c3f402372ca36410354103140e2540521ccd1f4021dcd41c403134aa0f403011b00040283c8382410814107d4107940361cd35f402592cb58410574104fc244e4104bc244a40e3f42e3bccd39c6e3641035c2434c24332c932404254021dc831c404011af004068246f784027446e6046f5c40058400564003e4000a40008400044068246f8046f7c46e604025c400554004540036400244000a40f0446f83c028246e81cd08046e7dcd07c46e7946e71cd07046e6dc246c4006142e5d401592c75840157c00554013fc003dc4b3640135c0034401254011d2c61c401011ae00c9d58406574064746f3f40637c813646f254ba214060bc020a40609403054ba59c9d5846f5746f53407474034340037cd2364000b1ad0a4068246f7846f7446e6046f5c40058400564003e4000a400044ba59c815846f57407474134346f3f4ba3bcd2364002d400254000bc070a4000500604cd1592c458cd057cd04fcd04bc663fccf3b2c336c0035c00252c21d2c11c1b6011ac0045e5845e3645d234260a406824137440768400584001f2bf1e4000a400044000341683c028241181ccd7440069c03684116542e614995dcce58401474013f4010b1b50a401012be00ccc832d582ccb81ccb7dcca792c86cc0061cc95d2d3592cd58cc8572c54a2c048cc83fcc83b2bd392cc36cc8251b4011ab0040581cc27f4057dcc37b40379ca3774046dcb56b40369c066740465ca86342e592b1584a75742e4bcb3494034742e43c90414053fca03e42e3bcc23acb8364042d40425c8824ca31c4040fca30e4040b1960a40409c490840405ca304cc0592b058c0657c064b28b49c0647c064326b41cc33fcc73b29536c062dcc6252841ccc60fc060b1950ac0609cc605ca30142e824057c4057b415604055f42e5847e4947e414153e4053d4b7364582440523cc5224051c4580e4050a400084580441500405832b98241571cbb6fcc46c40565ca46341561c6c5f4055dca45b40559cc25841553ca052ca0518264f405434153f4053b405372b6364353540529ca2274152540521ca21fcb71c43513ca00a405011940040583cc38241581ca080ca07f8267140565415614055d405592b55842b4fcb94d40543c9f414153f4053bc8e3940537cc23682635cba3340529c9f2741525c492340521c9f1fcb71c82613ca00a405011930042e8242577405744586b40767458634055c42e5b42e584053d4053a4b7364051c4280e4050a4280442e824156042e5b42e584b95542e494004542e414153e4053d4b736857244051c4050e4050a4050440682428804057c415604585c400554004a289484004540041400364002440023cc1224000a4000440682428804057c415604585c400584005540049400454004240041264404003e4003d400364002440023cc1224001c4000a4000042e83cc082405812b6804057d2b57c29d7942e6d4006942e6540561cbf6042e5dc9f5c40157297554014b28e4940147271454014326f41cb6364012d40125cbe242831c4010f2b40e4010b1920a40109c4908401052b30442f7f42f734066f42f6b42e674996342f584133e42f3642f2842f2042f1c42f164001242f0e42e0842e04c9d584064f4064742f3fcb13640629c81284ac214061d1911c4061b40617cbd16406134ac0f4060b499094990542f0142e8229a7742e6b4076742e6342e584053a42e394b7364051c4050e4050a405044150040658407364071c4070e4070a4070440700499824056842e674b6584b8464583e42e3642e284582042e1c42e164001242e112ae104580e4050a405004068229a804057c4b85c4004940045400414002b4001c4000e4000a40004406584053a407364070a40704406824056842e64405604585c40058400464003e4003d2ab3c4001c4001a400164000e406584253a407364070a4070442f59c81584135740747413434053f4583bc4e364002d400252a9234000b1900a400094000510b0440682407704136c40768400584004e40036400204001c4000a400044000340000406584053a40736407204071c4070e4070a4070440700406824056842e64405604585c40058400464003e4003d2a63c40036400284001c4001a400194000a40000406584253a407364071c4070a4070042f59cbd58413574134b40747413434053f4583bc4e364002d400252a4232821c4000b13a0a400010040040682405804057c415604055c40045400414000a40008400042b1592b058299572924b27847276432af3f2ad3b294362572d2ac252811c2aa0f2a80e1a90b18e0a2a7092a5052a3042a20118d0a804828268029e5882641829392a03682627400238261f850118260a18c00 16 6 8 10 2 6) (i - 672) t
          else
            (dagLookupFast 0xac86a90ea29a9f4d9bce951b914f8f488b5084da818d7f0a7b4f778f7645728f71846dcf6cc4690f615f60c25d0f5cc15bc45b425711558650164e0848183d2c3a0c378a309c2c902a0a284723d21d1b14a210120ccd08520744044c0344000d 0x42258402234221c4071941e0a4090442282402804027c4027b2fe7a422584023a422392ec38402234221c4001941e0a47c0440283c708241081c24804107dc247ccf27b2ff7a410794107541069400614025d40259cff5841047402372fd364102d40121c671fc6d0a40109c4907401011c0004068246f804027c46e6046f5c400584003e4003d4001c400194000a40008400044068246f8046f7c46e604025c400584004d400454003a400394001c400194000a40f0446f83c028246e81cd08046e7dcfb7c46e79cd07846e75c247446e69400614055d401592fb5840147c67454013fc673d401372fa364012dc4a0a40109c4907401011bf0040359c02584c55785b53cfe4e40c47ce046400372f7364072dcdf0a40009c8a07400011be0040658413564924e407234071c407194070a4090440682407804137c4077b2f77a41378400584004d4003a400392ec38400234001c400194000a4000440383c028240081c038040c7dcfd7ccdd7b2f87a4357980275cf07040c69400614035d40159c415840147c6745401372f6364012dcdc0a40109c8507401011bd0040659c81584064f46f3f4ba3bce91c4061bc891946f134060bc020a40609404054068246f8046f7c46e6046f5c4004d4001c400194000a400044ba59c815846f4f407474134346f3f4ba3bce81c4001b25419400134000bc070a4000500604cfc592f458cfb57cfb53cfb47c033fcfa3b2f3372f236c672d2dd0ac6709253071d0011bc00406584071c407194090440700406824138046f68400672ee6642264400454003d40036400334000e40008400072f006422034c4584c41c40719407044c259cf9584c3574c3534c3474033b4c2372ee364c32d400254c121cf71fcf80a40009caf0745e5845d2345e1c4071945d59cf6584b0574b0534b0474073f45d3b45d372ec364b02d40021c031fcf50a40009caf0740483c0282435818237dcef7840371400694046540361c4560c415f2ed5e4015dc015c401592ef584014f4014740143c42414013fc443ec413d2eb3c4013bc003ac4123ce31c4011bc401940113402721bb0a81482836804106c8656bcf26a2e75880249802392e9368362f4bf1f8361c8270a850071ba00402722e7a44029c8358840272402724025042f8240274413732e3724be644bd632e55f42f5840252413512e15041336413204131c413194130a4130442258422364221c4131941e0a4090440259cf45841057410534104740c3f402372e33641035410314102d40e2540521ccd1f4021dcd41c4101bc6d0a40309c86074030101900422584023d42236402344221c4131941e0a4090440259cf3584105741053cf2514104740c3f402372e13641035410314102d40e2580021ccd1f4021dc831c4101bc241ac6d0a40309c8607403011b90040383cf18280079800752e87340c714036dc246ccca6b2e26a40c6940c614035dcee5cced5b40359c7358800578005340c4f4034bc244acca492e04840c4740c3f4033b2e6372e43640c3580031cf02f44a2d40c2580021ccd1f4031dcef1c4031bce20a40309c8607403011b80042259cec5840257402534bb4740743cdf4142237ceb36cea344070bc250a4ba59ce95846f5746f53407474034340037ce8364000bc740a40483ce782435818277d40079ce57840475c6d74ce4732de72ce270400694046540159ce65840157c6d5640153c4a52cdc512dd504014740143cdc4140137ce3364010bc0f0a41659c0258ce1564114fce04e85b3f85b3bcdf1c4001bc8a1940013cde114000b1cf0a400012da0040658413564924e407234071c407194070d4070a409044190345e5845d5645d2345e1c407194260a4b00040682407804137c4077b2da7a4137840768400584003a400392d938400234001c400194000d4000a400044000341683c028240081c03804117dccd7ccdd7b2db7accd784117140069c036841165802618025d40159c42584014fcdc1c4011bc851940113cdb114010b1ce0a401012d800ccc8332382cda813227dc007930f78cc97530d7430a73300722df70cca69c0061cc95d31f5931458cc8572fc56cc8532f9522f5512f150cc847cc83fcc83b2d739cd9372ea36cc82d2dc0acc809252071cd011b70040683c818240681c02742c4724066940665c026342e614995dcd658406474a13fcd81f4060bc020a406094a105422824028045d7c410604025c4025540f4540041422364102440223c642241e0a406b442eb242eae4029e4058a42e864017f401742c7724016740163401584013e4221f2d41e4010a4010840104422584093a4223641e0a47f824026845e64402604225c47f58402464023e4223d2d23c43b1c45d1a45e584093a45e364260a45e59c935845d574074745e4345d3f45e3bcd7364002d45d252d0234000b1b30a 16 6 8 10 2 6) (i - 720) t
      else
        if Nat.blt i 864 then
          if Nat.blt i 816 then
            (dagLookupFast 0xb690b488b14daf48a919a396a2849f8c999894559050889f815d7fc67bd073a1724571056e8a6b4d67ce6607621060865c1258cd50a14f454b114986470a409a3c1233e131c82e4e275c231120c91e891a51165014480e970cc708d004520011 0x4ce59c8158474574074f4cf4b474474ce4332f36400354002d4001dc0b1c4001732d16d14151aa124065840736407234071c4071a407070cc06407004065840a464093a407364072845d204071c407194070d4070a4090441903407004065840a46407364070d0cc0c4070a409044190340682407704196c4056840b64405604585c400584004e400464003e4003d32c3c400364003440033c91324002c4002732d264002332b224001c4000a4000042359d1658419574194f4cd47423434193f4233bd1536419354002d41925c1b23c141c4001bd141541913c1b114000b1120a4190105c00406584070a4070440703406824756847464475604745c400334002b3282a4001c4000e4000d1120c341593405833f5733d4f33847335433343f3323b33e3633c352d82d3312533a1c2be1b25a193301332e0d1e80b0a70a32a051260432903327011100037359372583715736c4f36547362433603f35d3b36f3636b352d72d35c253681c2bd1b2591935b13357111e70b1d20a34201326004c459d13584c24f406474cc43d11414c23f4c43bd121c4061bc06194c2134060bd100a4c201d0f0040683c818240681c70804067dc027cc027b2f47a406714066940665c02634c9618015d40659c02584064f4063fc703d4a13bc023acd83932438ce71c4061bc06194a1134060bc020a406094a105801b4800b24c5b146ea24109e8659dcf29c8009a321824107846e7480273cfb728025b8395842b5640155c00544105280051c24508004ed0e4c4013d80039823368270a826071cc00402a44007e4027a4c87645d3886c22422824028045d7c410604025c4024d40f45400414103e4023d40223c64224221c4001941e0a41000406b4435b2321ae400aa402a6407a5309a42e6a286b8a4c786402804017f2fd7e4017c4017b2fb7a4016f4016740163401584013e4013dc003c4013a422393203840123d0d224011c401194010a4010840104407a8402a42e5a04027a40238422584221c4071941e0a4090440682407804027c4077b31d7a400584001c400194000a40904406824078045d7c4077b30c7a41378400584004d400234001c400194000a4000047f824026845e64402604225c422454223d3173c47f36400334022c43b1c45d1a4020045e584093a45e3645e1c407194260a4b00045e59c935845d4f4074745e4345d3f45e3b31923d0c1c4001b2581945d134000b1cb0a45d01d0b00422584093a422364221c4071941e0a406824027c4077b3087a2e5784b85c400584005240251317504003a4223940028400274001c400194000a4000440682407804097c4077b3077a4137840058400234001c40019400114000a4000042f83c818240081310804137d30e7c30b7b3067a2e47841371400694136531e614c75d401592ef584014f4013f31c3d4013b31b3a31a393183831623ce61c4011b25719401134010b1ca0a401094010531504406584071c407194070a4090446f59c025846e5746e5346e474033b40037313364002d4002540021c031fc510a40009c4d07400011c90045e5845e1c407194260a409044b000400824075f4075c4225b3115a406584071c407194070a4070440083c418240779c247740075c0374c0073312724076946f59c025846e5746e5346e474033b40037310364002d4002540021c031fce50a40009c6c07400011c80042282402782e1764026f407674025f4225b42258402562e3544024e4023d42239402234221c4131941e0a4090440283cf48241081c247f4107dcf27bc24702e06e41069cf26740361d095f4025930e5841057c245641053c24524104740e3f8003bccd3940237c8336c24342e2324102dc242cc6d0a40409c8807404011c70045e5845d5645d4e45d2345e1c407194260a4b000400824076f4075f4075c4225b30c5a43158413564924e407234071c407194070a407044078330b8240a81cf2804077dd007ccdd7b2f87a4af798657540a6940a614075dcdd5b40759c845840a47d09454a137c0236d0a344a12dd082cce40a40709c8707407011c6004027f4027b4026f4bb674006342258402564024e4103e4023a40223d07224221c4071941e0a407084bb0442258402564024e47c3a407274221c4071941e0a47c0440b58409564094e4092340b1c40719409114190a4080042259d0658304564024f3024e4023f4223b30823cec1c4001b25619402134000b1c50a400094c6053070442259d06584024f4bb4740643c02414023f4223bceb1c4061bc061940213d050d4060bc750a40405422584023d42236402344221c4131941e0a4090440259304584105741053cf2524104f4104b410474963f8653bce13940237cd4364102d4021dcf41c4101bcf21acea0a40409c8c07404011c4004225840a4542236402344021141e0a409044025930258410534104f4104b4963f4923bce039d0436d0223492214021dd031ccf21a492011c3003095930658cf257cf253cf247d013fd003b2db39cf4373053630334cf22d3012c2de0ad0009255071d1011c20040259c70584105741053410474073f4023b402372fe364102d40021d001fcea0a40009c8b07400011c100 16 6 8 10 2 6) (i - 768) t
          else
            (dagLookupFast 0xad8ea5a09f599b8f975193ce904e8bd2880f84cd7fd47d4a7c057714740c72866f0e6d866855648f62495c585ac656135408518a4f49495840643b9335d7320f2dd12b8929492805241022081d141a0c184713150e920c0a0753035001480005 0x47459c0258475574074748b434753f4743bc52364002d400254000b1db0a40001352004ce83d2a82474814747942e714996d47469d2568d1c67d2958474578024f47447d26464743fd253ed1c3d35f3cd283649935c8d334742dd1f2b47425d1c2335e224991d1da1c4ce0b3510a4ce01d270047483c028247581d25804757dd257cd2578475714006980265475614745dd265c40159c42584014fcdc1c4011bc851940113cdb114010b1d90a401013500047483c028247581d2574400694d565475614745dcce58401474013f4010b1d80a4010134f00c9d584064f406474743fd2436c8933406314ce214061dc021c406134d40f4060bc810a4ce094ce05474014ce59c9d58474534074f48e4b474474ce43d2336c9933400314001d1d71c4000b34d0a4ce59d2458474574074f48e4b474474ce43d2336400354002d4001d1d61c4000b33b0ad225935a58d2057d204bc5047d2143d203fd1f3b35936cdb2dcdb253581c28619cdb171e90b1d50a34e0134c0040682474704ce6c474684ce6440058400554004e4004d34d4c40041400364002840027c5d2640682474704ce6c474684ce64400584004e40046400364002840027c5a264000447482475774757440767458634755c4745b474584755542e414753d4753a474364741c405194740d4170a405044cd03475004745847439474364741c405194740d4170a40904419034750040658407364070a40904419034ce82475604ce5b4ce5847546474453534446f3e4ce3642e334742b3522a4ce1f4171c40b0e4190d4740a47508475074740040682475804757c4757846f5c400234001c400194000d4000a40004400034068247574400584000a4000440003406824756847464475604745c40058400464003e40036400334001c4000e4000d3460c4065840736407334071c407164071547459c8158475574754b407474d3434753f4743b34d364002d4002533b1c1aa19400174000b1d40a4000534a04c910340001c500040682474704ce6c474684ce64400584004e40046400364002840027348264002440012328104065840736407234071c4071940716407114070a4070040682407704096c4056840b64405604585c400584004e400464003e4003dd1e3c400364003440033264324002c4002b34a2a400234001c4000a400004065840736407234071a4070740700406824cd704196c4cd6840b64400584004e400464003d400364003440033c91324002c40027348264002340011400004065840736407234071c407114070a407074070040b584083e40b3640b1c40719409114190a40708409074080040b584083e40b364092340b1c407194190a409074080040b59c5e58409574094f4cd4740b434093f40b3bc5d36409354002d4092534523c5a1c4001b3461940913344114000bc1b0a400090060740901c04004ce83c81824748147479400714996d47469354684ce653516447461d1d604ce5dd1c5c35658401574014f40147350464013fd1b3e3553640135263334012d34f2c34e2b34c2a4012534b1f4011d1d31c4010f3490e3470d3430c4747f474774066f42f6b474674ce634ce584753e4ce3642f334ce274181c40b16423154001242f0e4740a4740847404c9d58406574064f406474743fd193640635c81334062dc8127474254061dc381c40617c5e16d1615406134ac0f4060bc020a4ce094ce05474014748240767413634755f4745b4745847439475334132b4741c413194740d4170a40904419034ce59c9d58474574074f42f4b474474ce43c783640035262334002d32f274001dc071c40017c5d16d151541363d1a624745b4745841341474364170a4090441903406824347c475784004140039400234000a409044190340658407364071c40716407154ce59d1958474574074f42f4b474474ce43c7836400354002d4001dc0b1c40017c5a16c141533b0440b5840b4140b3640b1c4071940d0a40904409004008240777407744075c4005b3395a406584134249041407364072c4071c4071a40719260184070d4070a40704407034070042f584135146b464d23942f3642f1c413194cf0d42f0a40904419034110049a5849246479364790d4790a409044190342f8241377413704906f4995b42f5841346413453374442f36413334132b3362a4cf1f42f1c40b0e4190d42f0a47507458034110047482475774756c4756442e63d1862474584753a4743933338474364741c405194740d4170a405044cd03475004d15848d5548d4a4d04240b414d1364d11c4051943c0a48d004ce824747f4996b4756847467333664ce5846f464753e4ce3642e334ce274171c40b1642315407124580e4740a4740040682475804757c46f5c4004a4004240041d1740400334002b4001c400194000d4000a400044000340682475744005840027d17264000a40004400034065840736407304072f4072c 16 6 8 10 2 6) (i - 816) t
        else
          if Nat.blt i 912 then
            (dagLookupFast 0xdd99d912d0a2cccfc98dc5cfc30bc08abc51b715b310ac1ca7d1a2d49f4e9b119947951193c590cc8f078b10874f83117ed173ad6a2661245c14545f50ce4cd04bc448cc445240ce3dcc3b4a37ce35c83017285f215c1d8f14650f1506a2001a 0x46f83c028246e8146e7dcfb7c46e79cd07846e75c2474cd07046e69400618005d4015938f58401474013f40137c41364012dc4a0a40109c4907401011f50040682471684ba64471604745c40058400464003e40036400334001c400124000e4000d3460c4000a400084000747283c028247181d54804717dd207c471794716d4006942e6547161d52604725dd515c4015938d5840157d4c554014bd4c4940147d4c46cdb45d53364012d40125d4c24d4c1cc4919401174010b1f40a401013850040659c8158406574064740643c024146f3f4ba3bcd6364062d46f254060bc020a406094da054068246f8046f7c46e6046f5c40055400454004140036400244000a40008400044ba59c815846f57407474d34346f3f4ba3bc4e364002d400254000b1f30a400094000534a044ba59cd65846f5746f534074749d4340037c4e364002d4000b1f20a47459c02584074748b434753f4743b4000b0130a4000132800d505938b58d4f57d4f53d4f4fd4e3fd4d3b38a3738936d4c35d4c25d4c213871f3881cd4c13201011f10040682471804757c4146046f5c4005840055400494004640045400414003a4003940036400244001c400194000a4000440003400004208240f804097c4205847c5547c4d40e3e40f3d4203640f234201c4001940f1141d0a40f0740e00406b4472b2474ae471924728e4718a47286401824017f40177401704016f4015c4015bc005a40158401464013e40136401334012c4012b3852a4011f4011c4010e4010d3840c47282475774717440767458634715c4725b472584023a472364721c428194720d41c0a40f0441d0347100474824cd604745b47458475554d84640045474414cd3e4753d400394743646e244741c405194740d4170a40904419034750040682475804757c47c5c40058400454003a400394001c400194000d4000a47c044410340682472804747c4716842264400584005541d4e4004d40042400414003640033400274001c4201642115406824757c40039400364000a47c044410340682472804747c4716842264400584005541d4e4004d4004240041400364002c4001c4201642115400044455840d364391c4390a4390041d8241d5841a3a4003937c3841d3641a204001f41d1c41d0a4000340e0040b5840b3640b1c4071940d0a409044090040682407804d97c40058400554003a4003937a38400364001c400194000d4000a40f0441d034000040682471604005c400584003e4003640033400274001c40b164231540012400114000a4000040682472804747c471684226440058400554004e4004d4004240041400364002c4001c4001640015400124218241d804197c42158441554414d445424234141a3e41d3d4213641d234211c4001541d1140f0a41a0047283cc08247181382804717d3817c47179471714006942e6547161d4b604725dc015c401592405840157380554014f37e4d4014737b463794540143327414013bc003a3783937f36401354012d40125d4a2437d1c4011b26d19401133770d4010b0ac0a4010515e043760340101c0000d49833a782d47813a580d477d3a47cd4779d4771c0069d4865d476139460d465d3905c3a3593a058cc85739f55cc84f39d4dcc84739a463994539e36cc835cc82dcc82538e2439c1ccc81b26c19cc81338c11386102000b1f00a383013750047481d277f47479d437741671c026f4166dd376b47469d27674ce65d2a63d4458474574164f474474743fd253ed403641635c90334742dd222b474254671d1e61c41613c67124670fd330e4ce0b3410a4ce09d1c084ce05d270437058c0257c024fc0247d2d3f36a36c023526b33c022d35a2bd2d25c021d1e51cc0213d450fc810b3400ad2a09d2a05d270147483d2c824757147569c036741165ccd6347561d255f4745dd1c5b47459d27584754f41147411434753fd253d4743bd2533ccd2bd2523d2b1c4111bc8f1947513d20114160b1e40a4740133f00d415840657c9d554064fc9d4d4ce3f406371e3364062540c214061dc9d1c4d8134d80fd445937058d3057c524fd364bd3047d294336936cce3526a33cce2d3592b1ef1d1e21c3560b33e0a41858418364170a4080847459d4358475574753f4743bd30364112d475254160b36e0a47401d1a00ccd6336d62c675b47459d4358475574114741143ce1414753f4743bd30364112d475254160b1e00a4740133d0047483c0282d427cd25784006941165475614745dc6741c67394010b1df0a4010133c00d4158406574064f4ce3f40637c79364062540c214061dd191c4d8134d80f4d859d415840757467534ce4f4d84b40037c78364001dc781cd405936a58d2b57c514fd354bd2b47d284336936cdc35cdc2d1ee1d1de1c3550b33a0a40b5840b4140b3640b1c4071940d0a4070440900431824166c45f6b411604005f400584004e4003e4003dd3f3c400364003440033267324002b4001c40012400114000a40008400073670640700400833668240779c0377d3e744077141659c0258411574114f41143ccd42d34414053f42e3bc5236400354002dc032c40025c511c4001bc031ac4d192661840013c50114000b1ed0a400013380041659d37584115741153ce1514114f41147d3c46411434053fd3b3d42e3b41637d3d36411354112d411298022580221d351c4111bc8f194d513d21114160b1ec0a42e013370041659d3a584115747947d3846411434053f42e3bd393649f2d49f2549f0b1eb0a49f013360041683d37824118141179ce17741171ccd70d346f42e61d2e5f4995dd3658411574114f41147ccd46ccd45364448023fd353641135c8f334112dccd2b3632a4d525d21234161d1ea1c4160bd330a49909d2f0749905d1c0349901335004ce824747f4996b474644ce63475604745f4ce584753e4743dd323c4ce3642e334742b4181c400124580e4740a474084740747500474833618247579d2577d31744757140569c036742e65d2f6347459d275847557d25554754f4054742e43d2e414743bd253ad1c39d3036475358022d47525d2b1c42e1bc8e1947513d201142e0b1dd0a474013540047459d2d5847557475534754f4054742e434753fd253d4743b47437d2c36475354d72d4d6294752547421d2b1c42e1bc8e1947513d201142e0b1dc0a4740135300 16 6 8 10 2 6) (i - 864) t
          else
            (dagLookupFast 0x8b69430ae054cfadf7b293bc75cacee0156e0835f45aa94cb68626d30c1d8018bc4f5bc9ad6216518a9a451aca74652a408be543a91fd80ead06e5c354799e30ba54569a278f12d3c88b8418b1d8d0ce785c2c2c47134b888482ed6138f090302d6c0642000c 0x47f824227741f704316f4226447f6347f5846749402464224247f364033347f2741e1c403164101542204cd40242283c6b82402814027d4027940271d036f40369d7768c0267422654225dc015cc6b5b422593bf58402574024f40f4742e43d33414023fc243e4223bc833a3be36402354042d40225c2424d751fd781c4041bca31940213d750d4040b0bf0a40405c7304d760342201c0100d75833e582c0181c017dc0179c01713dc6fcca693da683d8673e4593df58c0157c014fd6a47d484336241c013f3d53ec683b3903a3de36c0135cc92dc01253d3243d1233ca223db1ccc91b27319c01133c6113c0102170b2080ad75013bd0042083d738240f79c707740f7140f61c705f4205dd735b42059d725840f5740f4f40643c6342c024140f3f4203bd713640f354062d40f25d6e1c4061bc061940f134060bc1e0a40f094040540f014208240e6040f5f420584004140e3e40f3d2503c420364102440f23c44224201c4001941d0a4000840f0740e0040f833ba8240e71c246fd746c40e6940f59c635840e5740e5340e4f40e474073f40f3b40f373b03640e3540e2d40e2540021c031fd701c40e1b40013c610a40009c6c07400012060040283cf48241079c2477410754107141069cf26740c61d005f4025d40259c835841057c245541053c24514104fc244d4104740c3fc003d4023bc0139402373af36410354102d40e2540521d5e1fc6e1c4101b40313c6d0a40309c86074030120500420b440fb240fae40e8a40f8640f7740f6f4205840f424014140e3e40f3d1553c4203640e244201c4011941d0a4010840f07c470640f8240e77410734106f4075f4025b40f5840e5540e454073d40f364751f40f1c40f0a40c0741a004208240e604095c4205840f5240f4a40f42400414203647b244201c4001947b1241d0a4080840d0740e00420824205840f42400414393e40d3d420364201c41d0a40e0042083d738240f8140f7d40f7940f71400694206540f613b6604205dc015c4205923d5840f5740f4f40f4740143d6042c674140f3f00b3e3b53d0033cd6f3640f354012d40f25c4424d6d1c4011b2721940f134010b0ab0a40109c00083b40740f01c4700420b440fb2402ae40faa40fa640e8a40f86420824027740f5c4205b15e5a40f5540f4d40f424014139b404203640e244201c4011941d0a4010840f07c470640f0440b5840b3640b1c407194190a4090440800420824027740f7440f5c4205b3b15a42058420364201c4071941d0a40f04422824026f407674225b422584025540045422414023d42239422364221c4131941e0a409044a58240f6840b6440f604225c4a55847c464023e4203d3173c4a5364003347c2c420234211c4091a4191940f0a40f0042082420584453a41939420364201c41d0a40e004208240f804097c4205847c554203640f234201c4001940f1141d0a40e0042083d728240f813b08040f7d3af7c40f7940f71400694206540f614205d4205923d5840f572fd5540f4f4203b3ac3a3ae3912638d6f3640f354012d40f25d6d1c4011b2711940f134010b2040a401093ad07420053ac0440f0142083d718240f81d708040f7dc6e7c40f7940f7540f71400694206542059d6f5840f4f42037d6f3640f3540129d5f28cce27d6c1c4011bca1194010bc1d0a42083d6e8240f81c618040f7dc6d7c40f7940f7540f71400694206542059d6d5840f4fc6d4d42037d6d3640f3540129c6128c4a27d6c1c4011b4010bc1c0ad6b833bb82c47813b980c477d3b87cc4779c4775c4771c4769c0061d6a5d3b7593b358c474f2fc4dc47473b2373ab36c4735c472dcc82139a203991f3aa1cc471bcc8133a90acc80927007207012030040683c818240681c027f40679c027740671c6370c026f47261d2d5f4e05dd695bcd658406574064f40647c02464723fce73640635c06334062dc022b38b2a472254061dc021c406134990f4060bcc00a4e009c6b074e005d6803472014e08242264471604725f4e0584753e4723dd323c4e03647e334722b4381c400124580e4720a472084720747100472833a68247179d6477d67744717142869c036747e65d2f6347259d4958471574714f4054742e434713f4723bc013ad63364713547e2d47125d621c47e1bca21947113d541147e0b1ff0a472013820047483d2d8247579475714056942e6547561d5b60d255f4745d47459d275847557d25554754f40547d6646c674547443d1c414753fd5b3ec673d3963c4743bd1c39d3036475358022d47525cfb24d2b1c42e1bc8e1947513d201142e0b1fe0a4740138100406b4472b2472ae471924228e4718a472864017f4017740f704016f39b6e40158401464013e40136401334012b38a2a4011c401124010e4200d3840c4010a4010840107c00064a58240f6840b644a55847c464203d4a5364003347c2c420234211c4091a4191940f0a40f0040682407704026c400584004e400364002b4001c4000a4090441903400004e083c81824728147279400714996d47269395684e0653936447261d65604e05dd1c5ccd558401574014f4014738f464013fd1b3ece6364013526f334012d38d2b3892a401254011d1fd1c40113c67124010f3490e3a20d3430c4010b2400a40109c67083a1074010147483c028247581d64804757dd257c47571400694e165475614745dd555c40159c42584014f40147c6745c4a1c4011bc491940113d4c114010b1fc0a40101380004e083cd68247281d63804727dd307c472794007142a6d47269d59684e065c6a6440159cd55840157cce554014fd5f4ecce4dd613640135ca1334012dd532b3882a4011d1fb1c4010b37f0a47483c0282d257c47579400694d565475614745dcce364012d401254010b1fa0a4010137e004e083ce78247281d62804727dd2b7c472794007142e6d47269d58684e065c696440159ce65840157c4a554014fc614ec4a4dd6136401354012dc4a2c4011d1f91c4010b37d0a420824205840f3a4203911238420364201c4001941d0a4000840f0740f83c638240e8140e7d40e7940e7540e7140e694df6140f5d40f59d605840e4f40e4740f3739b3640e3540e2dd5f1c40e1b40113c610a40109d4c074010137b004de83c028240081c03804d97dd5e7c4d9794d97140069411654d9614de5d40159c675840157c67554014fcce36401354012d40125c4a1c4011bc851940113cdb114010b2020a4010137900472824757c4717b471774dd63414604715f47258474414103e4753d4003a4723646e2447123d5d224721c405194380a4100840f044140040658407364071c407194070a409044070047559c02584cd574cd534cd4f4cd474073f4033b4003739736400354002d4002540021c031fc521c4001b40013c510a40009c4d074000101b004728246f774717440767458634075f4755c4225b47258471554dd414713d4753a472364721c405194380a40504471833988241479c247741475d5b74c00733967241471cd06fd5a6c4146941561c665f4055dd575b47159d5c584145741453d5b52c48514144fc484d414474153f4053bd56394713739536414354142d4152547121d251fd591c4141b80013d580a40509ca007405011f80047f824026047f5840246422453924447c3e47f3642e334222b41e1c40b0e4220a402084020742258422364221c4051941e0a4090440259c705841057410534104f4104b410474153f4023b402373923641035410314102d40e2547121d251f4021dcff1c4101b4db134aa0fc6d0a40509ca007405011f70042283c6b8240281c01804027d40279402714056942265422593935840257d55554024f40f4747243d1c41c6a36402358002d40225c2424c012339122c691c42e1bc9f1940213c011142e0b1f60a42201c83004068246f804027c46f7846f5c400584003d400234001c400194000a40004 17 6 8 10 2 6) (i - 912) t
    else
      if Nat.blt i 1104 then
        if Nat.blt i 1008 then
          (dagLookupFast 0xfb87f84df11decd1e756dfdedbd0d49dcba4c1a8b865b354afceae07aa8ea1659a1d98c594d08ddc869d83cb7c1f7810744f6b25680c611c5d1053284cd9481345c93f1b38d933952c9c290e2747205c1821144f110d0fc50c0f090c04d10013 0x8065844820a01c7100e328070a40382201c01001048076f403afa01d71000b63ee5a4032c228d09120828071c4038ca01c2900e08800831f8c1201de7350ee80075c9f3a66a5cc7dee480769cd433a00d67004b08155740aa9a0311d0067798e3acc51ca000dc7da6c8002d40012a0008727c3f99d0a40004e2b81d0000221c0043a2ce359610eaae8755343aa7a00d0d0006f9a7364001aa000b50005385227cd08e20006f132328000bc3e8522e96734cb086f57437a9a1bd3d0068680037c691b2000d50005a80029c2913a000950004399c1c4000de2b465000268000bc3e852000071080080083cd2c1201de72e0ee80075c293a612dcc7d6e480771cd1ae0fa969006b39a4584152ba0a94d0189e80343cc6a16625050006f8d2364001aa000b50005385227cce0e20006f15a328000bc3e8521d1671ceb08755743aa9a1d53d0068680037cd11b2000d50005a80029c2893e68471000368000bc3e0520020f3410480779c30bba001d70a2e984a731f439201dc71cadf99d6c401ace67d6102aae8155340627a00d0f31885988414001be678d90006a8002d40014e1449f338388001b40005e1f0288250640982c333c8ee5df000ea40574201b98ffdcb0cce230f6f1f6366199a70e6b240858ccdabe66d4f19e9f8cf47c651d8f68e87b0723fc371fa1b6000d70005b80025c00108d947c7d2398001bc00098f9c2b000122770711080886c010ff079988241140a089e5040e28996dc9bb5a089a71e8d087f65c35b22089850febb997584112ba2853d0448f8f446cbf228f41110447f994364509ae2a0cd0445b97e2b1e2952088951423a2161c41109e614491421f99a0d43f85e1ac290441398508c3803a088050ff68822b241157208a851cf348909940145208a19044fe8227741037a265ad004d0822671eb332089910fec63936243fac2009190448a3cf444011f21fcd905c668222b1e215207871008248200e411052008210040f999064110220880f0020483982405bba111c1120de80b5f41cac2025190168a3ce444059ea0e4d90266680b2b1e195202c8d0323880b0a40583a02c0d0120082282401382009b1004b882258401272088d905c568221c4000ca0805503c1480f04408002089610446c8221c4758ca07829012088100043fc12009a10feb087c464011f2088f47c27887f3642c19a0888d0763880b16401052008010ff079988241140a089e47baee81371cc7b80f65bd044c287f5dccb2c20895d0269e822471ea230f491479a888223fcc99b204cd44ec668222d1e4958f08a90444a8131d10a8e204c4d14a1e3e30e43f858efc29044123e20743f828f800d0440287f83ccbc1208a05044fa82279ccabba00dc731ae19896f43face65961044ae8204f41525e4d9250448f86e4643fa1e1a90b3246c80435c5399a088b70d4563c12a4020e8850710fe163be0a43fac20891503c3880b0e411052089647bab080257407a3a3a90f1c2828023f4111de654d90085a80225cc291a0102c4261482201c818021fe0f32904822814113ea089e5006e398c70cc437a1fd67326b08225741027a0b92f26a9282247c36a321fd0f0d285992364021aa088b70da598692b1e59520107704a3887f0bcbc05200e0f323048e9794743ae3f5d1018e398e6c40634a39d67320b081f57473a9a07d3d03e8e8e737cc79b239cd51ce5a8e72547390e634711ce368e713c3288e630291ce138650747380e5dc010bf048907c4482e217d610268a85f3644819a288ad0be388900e4188522420f317048788143c3ee629f10f0f398a7443c38a241647b2b08785743c27a1e11d12087934414731fa394ef3126c8783543c16a01097308479881c43c0de294650082797d11448058868290080380200411412009f1020c08025c4112c2391050207c8023d4111b204091044388581940f0520002101e088100041141200a01004f88025c4112c20095501e8a858414011d2088e50446c8221c42c0ca0782901e0880283c7a41204207049008107dc123e2041e5020eb8247440838a041a502ac28025d4012c8f5d610209f8244d40823a038ff08e7a8a03bcab9ca008dc7ac6c8103540816a03895140439871fc370e20406d1402786d0a45004e2901d1400221200411412009e1044b08023d4111ca008cd02656802234110e204c6503c148090440141e3d209021028107dc12382041a5006c2802591ea2c20415f048ac81053c12296091390208e80e3f8001de334e50046f8ff3640816e090671942386d0a40204e2201d008022110043fc12089ed044ee81f70409b7a1fd610fe6c81333401162088ac7905481e1c405872088290040e8220341141e5fa09005028027d4013ca009d730ae680271cc2b7a00da70cad1984674112c8f4961004ae8025340127a03d1d05c878cd414011fe090f9044778013a4111be618d90046a8042d44894e1a471008378881940109e0904b002223c7104020588402904403883004112ce41961004ae8025340127a03d1d05c87937414011fa088ed0446f97c364011aa010b51225280225c758e20106f156328021340205e1ec29004128040540100a08a09005008027c40139a04181004b88025540128a0093501e8a82e414111b204091004408221c4028ca078290061080f04405ac2025450166c809234058e204c65012228190a4040020896720cb080257401298c11450049e8134741121a008fd0447682237cc19b2008d50265a8912940112a08887304388131b13a8ca0084d0261620f0a40984a0801479c08802014112ce5f161004ae8025340127a0311d044868223b4111be60cd90046a80f2d41514e4f49d0044a82221cc08e200c6f154328021340185e1e8290060a80201c12002089671d6b08025740129a0093d004978ea4940623a088df3046c8023540118a03cb500a53935274110ee60471006368911740185e0942b106b23d058c122be0914f0489f8244b181a4e0911f19e7f8013b1e79b8f34db0486b82431c1216e11c97196423641fc6a0e8f3073048378ca13c40078f2c2b194122740710c808838010ff0481f7045137a1fd610048c822451e42221fcd90266681e1c405872088290040e822034112c2009450446c8221c4098ca078290120880259c7a2c20415d020a68104f40825e3c9250208680c3f4011da008dc7906c8103540818a040a501c4a80521c668fa00877300388101740189a2a83f2fe158860740182a00c0441a0082283cbf41200a05004fa8027940136a00da70cad197d674112c8f2561004ae8024b407a3a0b90f19a828023fc121f2088ef0027586a3640216a0089704849801231e39165e07311032804174020588302904403883004112ce41961004ae80f4744d21e4e9050047e8223bcbe1b2268b50044a89a0bc1a052008250080a82282401402009f1020c08025c4012aa03d1513e82822364081220782913e1080f04405ac202cd9012468190a4040020896720cb08025743ca3a0890d0047e8223bcbd9b227cb50044a89f0b10585227c250400a3c3044112ce5f161004ae8025343ca3a088df2f66c80f2d44f94e4e49d13e1620a0ac41ac8f1563048af82453c1227e5e8ff002763c4371e11b6090d708e4b979211b18f8f04732f226218011048021fe09044ee81f70418b7a089910fec687f584012321fd050fe6c8133343f93a0787105e2c81015405872088290440e82203 16 6 8 11 2 6) (i - 960) t
        else
          if Nat.blt i 1056 then
            (dagLookupFast 0xe71bdfdddc8dd8cfd50fcf18c918c64bc38bc04dbc11b7d1b05eac50a7d2a3529d979bc7971390d98d8d82ac78e773d46f9167a06294586952d64ed0491743573ed239d431a130062b14288a250e20921ad7178d0ee30c890ac7061304860012 0x208a0f1d70480281c36c061b5fd004e28156941132a08967304b08024fcdba6a03d1d0e48792b414111be5e0d90046b86d3340a96e128ad0445386927cd98e409c6d00a178250a43fc1e6fe0904503982804113ee609f1044f28007143fb6a0898737cc087f5dc34ae20895f304aa8204fcb6a6a0052f1cc939b2364009aa0889737c488011dc100e20044f094248a50fcde8766d96100cae87f4743f9fa018df0626c8062d47b94e6f0a10fe4a8ac2145684a2b415072b39bc58405aba01d3d0729680b3f41c9de6d4d90006a80b25c2d11a000770283880b01c2a0066ed64838b198257ccf27e64d2f3047f9933b20b1b6398d73044a2241d0418e63984f3741e41b0e41141e6e209004f386d774013ae1b5cd0ded38e567448b2e6e58d044b3978584012ba0094d0188e822434111be608d901e5a87229c9593e38865006178250a41141e3ae090050386d804013ee1b5f1004f280275cdbba2001a5044ca82259cdc2c20091f0da8a80143c2520a088df3046c80f2d40094e1289d002178250a456ace6d96114aae80653ca0a8a1fcfd15a7680637c181b21fc95008428ad59cdb2c201d5d15aa687f3f4569da000df05e6c8002547b90e6d483368b241758cd9abe6cd4f3389f9924bcd91b9058db2d86b961311b497e1fc7410438421592102c107d5c83ca64194f1f3a38f6d0c83a6e41a3620c1a8ea4b4738523682720a8e0b706c446160800a40041201dd1000e780372403b7a01db07e4d4807674032c2110e90f072807364038fa01c7100e1480707403802002a50014c801a5203d22002850013c3f19c4004ca0c609006c8890634063020017c2eebc8005840020a000f90007a4133c4001d2000d90004880023c4211200071000328000a4000420001f0ca0c8318247b36200d91120c68005840020a000f50006c800234000e200065000248000a4400421181d00e0080f82407402041f101cf080874407ac2041350207a800394079b21eccd0f65680e234000fa03c7101e148000740d0020c60901ac8890634063020017d000b0800414001b2000910004640d224000e200065000248000a4040420341d00e0080959c02ac20215d010a68084f40423a01cfd01276809371d89b2020d50105a8082540010e00c7f0ac388081b40009e150290001227d074000082f80100cb0807364038fa01c7100e14807074038020c609006c8890634063020017d000b0800414001f2000f481a788003a4001b2000710003280012400052000210000e80700437ace699610dcae86e5343727a1b91d00e7e8033b4001b8fecd90006a8003140016a000950004393f1f4000ee68c710003680013cd88520002715e0e8000105e80206e09036c881b634093021197d036b081b414069ea06cd90004681b1c40d85207c010090783d82402c0a015f5006f28037140034a01197322c998b63401b0803180822be801591fd2c20055d0029e80147400a18d99050027e4103e2079e9038f1002778003acd29b2004d50025a80125c209210308c816459a01c4008d89f065002268010b05e052004270481040a0740000e198010630783d8240340e18dfd00cfb8027cc013d9009e900cf380277c013a2019c5008bb8025cc412da0196735ab08065740327a0191d00c87802414029fa0b8ef3486c8063540316a0109733e388061bc030ca0104d00c178020a40304e6c01d0080b8020440180a0c609006c8890634063020017d000b0800414001f2000f44a078800364001220008f27e448001c4000ca0002900010800074038020020900eee807741f839201dbd00eb88005b1d8ad20196102684890414039b201c7100e328070a40382201c010010640782403b8e00dbf27cd83ef6a403b4e00d9d006b38025840aaba0554d0189e80c474019de3f4eb31472800372031b2000d50005a8002540010e00c7f0a4388001b40009e144290001384d074000088800100d048718043abe205181004b8800584002aa001350008a800414001d2000e50006c800244000e2000650001481008407822000010e3078028240a40e12201028fb95b7c40a3ce121e1028eb8247440a38a051a5000c28055d400ac8ff9610029f8004d400a3e19d150027f8673d4009de19ce50026e404364009ae000cd0025a80125c0011a004870003f84b1c4008da0044f0941480109c2483a0040443e0080659c40ac20195d00c9e8064740321e009050ea7e8743bc6b1b2018d500c5a87525c738e20186f00c328751340305e0082900c128040543a80a01a090eb008757c466b021d571000aa8004d40022a001050006c800244000e20006500014800084000221d167102b08755743aa7a01d1d026868753f43a1de69cd90006a8002d40012e688710003627b1940009a0002f0fc1480009400028018110000380300cd7ac9009632b6af95b53cada7e56d1f0067f8fa3b2009b9000db0ce6b8672dc3392e19c842203e3eb1cc338de19c4c7d0158670913d0388880443c0080682438c02009f1028c08755c4002c2001550008a800414039f201cf50006c800244000e20006500014800084000220820901f008097c40730200971040b087c5543e26a03d150008280e3e4079ea080d9020488201c4000ca074290001080f04407002006d100f5480fa91d8542002990034a3fea440050a0027900f1480089c33442002190410a3fd844034120160100af88e76444831a0558100ab88005540026a00115000828003640012200071000328000a4000420001100cb0807364038e201c6500e1480704418c1206db10bed6813604002fa001610007c8003d1fd9e2000d9000668001c4000b2008490362280008400038e5c19040088070040041201ddd00ee8806584039b201c7100e328070a40482201c010010480777403ba0fb9c900ede806584222122410500e6c8071c4038ca01c2900e0880700452c1203da1016c880f604112e2295610f88c8023e4529b2000cd0f8588211c4048d202c59000248200e40785203c01016b385e58404aba0253d00e8e80b434049fa02cef0ba6c8093540016a024970b4388001b13c8ca0244d000179ae0a40004a02c1400c08809011280020020900eee807744032c211109120828073640391a01c7100e328071140385201c01001063fa82403bc8c41dc7dae880771403b08fe57d000ba3f85c1fbad8fd96905eb39ad58409aba04d3d0268798f421eca0a014fd05c778d2364001aa000b50004b99e1c4000d89e065000268000bc3f052000250000a3f50440000a3d1611ea848f33a4791ca3d0d900e3e8f40a40383a3c40100cb0878394039b201c7d00e14807074038020c609156c8890634063020017c7e6bc8005840020a000f90007a3f23c4001d20008f108448001c4000ca000291e0108ab074032c23bd0500e388071940385201c111dcb380258476aba3b54d1da8e8033bcd59ca000dc7e06c8002d40012a0008727c3f9ac0a40004e6a81d0000221d00 16 6 8 11 2 6) (i - 1008) t
          else
            (dagLookupFast 0xafa5564aa25511a9fd33b26639cb499491204a30844ab8658fef1e9a3b116ff2d83da6533c86362bf3d792ad8d5894a469359a4ee480e86cd0541fa83d5072c0da598392e8e599c9cb92a71fec3ba07038b37122215781b7801b 0x22bac9159608a8ae45353222278fa51c7bc86452372279b10e4d47545a39e291b793905470598362931911885824c2b0e0f79c7634112ce72561004ae80f4743921e50d050047e8223bce41b2010b50044a8040bc1a052008250080b9ca0441141200a01004b88025540020a088d90204881e0a40804200011005078708240840e09201020e2800614012ea00964894b08104fc1226a038fd00277800394011b9130d90206b8243340092e0008d004438011fc370e20044d002020920041141204181004aa8004541120a088d90204881e0a40782208a09005008025543920a088d90204881e0a40004203c110054a44aa447ec6a08a148930882282401402009f1044c6810604012e20095501e8a872414111b20409103c14814084078221fe09004d087f58401232008f9076388201640009208039026c680b5b405ac202d050166c8092340c85202000886c64475b4112ce72561004ae81347411218f75050047e8223bcbd9b204cb50044a8130bc190521c4250400a44604c3739e7198d044b39c8584012ba0094d0188e82243ccaa0a088df2f66c80f2d43914e4c09d006178330a417c1204dc1026b08134e40123204c710e2228130e4098520081d040068048240634200971026b081c4240b208db90101c7c8023a4019b200cb10204880483ce3c120160500afa80379401b4e33da11fab24435847eaba00d1d1fa8794742c66a08db5010067f8473e47e9de004eb38c6c8042dc6516201097048488040b118052010048840044b73220ade20d6489ab182457c1229e0913f19e7f8013b1ee1c9120dc88a6d82435c2392e51c846d83e4441cc650988b40411e0180263c35ada0896738ab080257407a3a0190f004828023f4111de5f0d900c5a8022540305e09c29004128fa0540141e1c209020f38247740838a12985004ba80259c41ac20413f0489a84a3fc001ea008ef002728023721e1b2040d501c4a87121c928fe1b87114c268a60104700208ad10055c802aa401532042290050c801634012aa03d150028282236408122078290021080f044114120896d044b08025540022a089050047a8223640f052024111f9048097c4002090e1011f86c87c234208521ec01045079c58221e3e2009e5000d28226540130a0897486e8397b3640096a008950021608d0a40084a080148760882283cbe4161b9f1004f28027540034a089970968282237cbd9b203cb5002538ce2740085e0cc29016b080b3640491a06429010008068240136204da1044c88005840027200119000388000e4100690e031000148000740341206d91018c08025c4002c2069190007480036400162000911f50780282402c0a015f514cf28006947d32e091911f6c38cf6047d2ee00571002b243758400aba0051f08e8d84b3640096e000b10024b800244008588b0290020243600c41c190fe0887cf982479c123ae091c7000c38015d21a9c90f4dc8746d82435c2392e3208473a3e4391cc640988a8041160082283c834161c1f101ed280665c0131a00985044bb80241c359ca0182f04e148020945082a08a09020c08025c40020a078290001080f044115a200ac90055c802a6401512042290050c8027c2153d203d9d002c6801414111c90c8e1004478642240f0520042101e0887f82401302089710448a83b1c4100b2000490401c822824013e2009e10f8b88223940013a078290f80880b82404be2025e10008280b3940491a064290100082283c834110b1f084ef08006941132a00985044ba425412181c90bc8d002178320a40084a0801485c08822824013c20898d044b08004541120a008f5044728022340f05202411005078708240840a041f7048e0834614012ee0056d004b242c584082be09159020a7824524071fa1b4ef2847280237c419b21b4970004680221c008fa1b4041140082282401402009f10008a8224140f05203c1104504810604012e20010503c148100840002200a0f0e104810814083ea041e7048f081075c123a200185004ba802592152c2038fd00277800394011b90a4d90024b8002340110e0047d00202089004114123e58d004be82258401292078290120880283c6a412041e5020eb86f7343730a2a977388b680259c41ac20415d020a78244a4061fa008ed0046e4273640712a1c48724a3e8030104400201a09026d0822644000e200039000148220741001a01a091f0c08025c4002c20010501c7c8023a40241e00a0900b028057d40034a01195006c38cf60436aee00571002b242558400a3a0050f0ce828013fc239f2004ef002748010b114852004048480188383219c1609207048fa42b7421338600187002ba43159216ac10a14b08e7f8c83b1b59c908c7c44c020850041140e5e1fd044fb8eb7b4113ce5e1dd006e399f6f43fb6e651ad0feb39bb584112ba0813d1c097940494111fe1b4f90fe779783acda1b2010d50444b86d244020ee080710442786d1240207e70c3b37eb241c58c75abe5b93f1ce9636a49c759fe650ec82e6d8e735c7592e1e474108398eb13ce107a08a0f3050480271c36b7e705b101ed386167402b2e7018d044b39785840129e1b54b0daa28024f40aa3a0890d0446f982364011aa03cb50e45396227cd98e20d46d00a178250a 15 5 8 11 2 5) (i - 1056) t
      else
        if Nat.blt i 1200 then
          if Nat.blt i 1152 then
            (dagLookupFast 0xdf17b8af627e977cd6d8cf2fde5f62bb1f68eec46d4dea6d74d06962516ba0933a3a57ec92e8e9f0e79fdfbc3c7232d76993daf785a26aead51629284e9e8fed183a16d3f9a7268c6f151e262040dc65e097a0bba10381080010 0x208a09020c08225b4112c200115044828103e4011ea0146503c148090441041203e01004f8820584079d2080e400c708001940e85203c1d01e0880682438b42089910e2c08745c40019a000ad000388001240007208034224188000a4000420001d045079c5824014091fe01004fa47e7c40034a08995004c3999604112ee0057101e8e47d45400a191f104544328010b0530520042700010820050af0212c56495eb046c57222a78fd11c7be864ab3f2531d913cd885a6a3142d2511290687059a362a11924f8988f02c14a1449d09247029200108f602802814013ea009c5006d2822654112c91c9610049e80f4743921e4b1050047f8243e4111de790eb1a8678f12bc7f91e6e071008378bc1940109a0102c148148aa09cf00422e8173c60880281c41bfa009f70e0f680271437b4e0099d122cb9e2634112ce419610049e80f4743921e49d050047e8223bc4199e1ccaf106479781c4020de28c65004268040bc1b052008250080a9054005185208a09005008025c4112c2359050047482239401198ba4ad044382a01911d85a07829020104770440141e1c209021038248040834a20d85004ba8025923a2c20411d01c7e8713bced1ca008dc8ec6c8102d80012e0008d004438011fc378c8ba0470da150000914f8388e4041420082282408302089610008a822414081f2008f5004662e72b4110e0a786503c1480f044115a200aa900552461a840153200a948e94880091448c6a04229005139998840143208a170030882282401402009f1020c08025c40126a03d150e4828023317315a0887053a3281e0a40a04203c11044aa82f4d4111ea1fcd905e6683b1c4058b22a8491741c82208411020a70c90048829b3223885202409045048076723831a089610f8748023317295a088705343281e0a43e0221fe09004d087f3642c19a0ec710402c80012448872008010170480767409b1a0257d016b680b5840499a04cad0124680b1c4098ca0244503214808004114191ca09004e286f6918833a245948d6c680261237afa089748dcb682259c832c20093d0268e822434011fa088ec84e662e42bcc10e204c6c532328021340985e0c8290e212820052368222fa09128e08f95545ea6a245145c6888be3640999a244ad0a8388130e4488520081d122068918244a34200971122b0816414821f2008e91e4668bc2b4488e200c651221a8550a4378224100d123079e28245540a2a9f5154e280369cf0b42245648d6b08aa4f401a3c0010f19a828aa3fcf01f2244ef002759c433c7695e2008c5c4459b91c4020de2206515427880114020588e0291220246a00c7fc191e60b048f246677c123a91d5cf048d38d061187afe201748d2b78835923c2c60915f048a782447c679fe004ec8e66e46c36c1216e11c9728e423711f2130c8b7c44832158ca0914c0388dc0413c0082283cefc12009c5004d38706740332e0098d004c38705f4112ee1ad6d044b39065840127a03d1d00c87802414011fe778f5044778eb1c4030de01865004268060bc13852008252060a80283c7fc12041a5020c38245f42c2ee55d6d004b38835840829e775490208e8153f4011da008dc8c26c8102d40712a1c4872c83f86d0a42c04e2ec1d0b00209d0040141e1c209020f38247740834a0b185004bb9855b4012ce20d610208e82c3fc001ea008ef00272802372301b2040b501c4a87121c928fe1b429150138ba0745400827001045079df8240140a009f73b8f88027140034a08995004c3999604112ee005710049e80f47400a1e109071fe479b81c4008de10065004268010b04d852004270001082205c7f8221f20f3bd0487b81ceec021eda5106c287c5d43e2ce771610f68e87b3f4809de768e50f86f9db3643d96a0ac950f8439551fcdb85229c271720e8a701c1a80208ad100564802ae40155200a99021148028640133a0058d0049a80f45400a0a0088f332448221c4008ca078290021080f044114120099d0b0c68025c4112da089610f8748221c4128ca078290f8088228241131a0896d044b08004541120a008f5004468221c45c8ca0782901208822824013e21f1710048a8221c4000ca078290f8088fc8243e402025f10f8b887c4543e212001048b88087c3d43e11a3f0710003287c114208521ec01045079068240140918601004fa4607c40138a001a5044ca802614112ee555710049e8024717ea2a0050c8b68245f23cc10e20046c52e328021340085826829002128200522f02202d610124680b1c4038ca024450321480800403412405a1044c88d65c4001b2000cd000568001c400072080348b8188000a40003a01a09204f8900604012e2001610348c8003a4000e2000650001a8000a4010220780d1ff0780282480c0a405f73b4f89017140034a0b995202c39d86047faee00571002b245b58400a7a0051f3b28d84a1c4008de124650022794c114008588d8290020245a00c41c1919e0b0490246680c123e9195f3048f382475231ba6091a7000c38015dc7fac9191630488f8243f17e1ee320ec8b2724623722e9b6090b708e4b8c8211cf8f90602b190122960711a80826001045039d17f4113ee5f1ed044f39c877401b8e691bd0fedb9976b43face73161044ae8204f47025e511250447f86e3e43f9de75ceb3686c80435c5c19a088950083b8211c41109e1b8490081f8b80eccbac9145632f8af9714fc6b258dc1272f87f9973b20b9b6358d452a6797c2511a0e825c732f8279d60f4112ce75561004a79d45240127a0a91d0448682237cbd9b2008d501e5a87229c9813e6cc711fc379d31940109a3f82f066148fe0947f02a008073a40082283cbdc12009c501ed39706741532e7418f0dcb84555a4112ce74561004a786e52c3728a0093d0548e822434111be5ecd90046a80f2d43914e58c9f3663882a1bc5b8ca0a82f0661482283cbe41200a070dd0186e7f40138a0a9a5044ca82259cbdac20093d01e8e87243c9820a088df39e6c8023541516e12cad0445386a27cd98e20a86f16e3282a0bc198521fe0f32f0482281cbdc02089f72f6f88227940038a1fdb5044c39ce6043faee1a971044af97b5541027e5bd35002978d549cd91b2004d716c66822254008e8258710022784b1245287e5bc3b36cb080657c4eaaa1fd1d0fe7e8063704a9b2018b51ee539cd2843f92a2b08515a128ad0541cace73561016ae8074f41ca5a02cfd072779b5364001ae138cd0164b85d234000e8148710160385600ce62c9145632f6af8d24fccb25e5ecff32c7641636c6a9a8a50cf2f64a2321d04a0e63544f3961e4500e 15 5 8 11 2 5) (i - 1104) t
          else
            (dagLookupFast 0xbb91b90ab3d5aba1a88ca60aa1149c929422918a8e0e8b8a849c824980487c11781070206ccd6756640d62865f8c5dc75913560c51534f0947dd454a40d23d0f33282e92295525502348214820051b53180d164710580ec60d07085302d6000b 0x21fe09044c887f634013020897d0feb08023e43f9b20b8cd07638820164078921c839004148220841103a00801044b0802514049d2088d90ba408221c4028ca078290120881000452c123a5c101ed082264405ae2295610048c82045256a22294d905c668202b40e8e2034450161c8200a40103a02c11040060060240780208a0c95d0480279237bba009c50e2d23f9674103292b18d044b3906584012ba0093d00a8e822434111d92a8eb20c7397b364011a8c78b50044b9821c4170d8abc650042682e0bc190521c4250400a49c0440100e664010450487c77405b1a089612129a805454111b20887100a3281e0a40102204001045048225840022a24505004669082b4110e21606503c148090440341201dc1004d8822644002c2001390008c80036400162000ac55c548001c40008a000390401a3b10c400052000110400680000411412009f1004f6810604012fa08961004aa8024542c20a008e9044728223643d9220887100a3281e0a404822040010ff079988241140a089e505ce287f6d4113492a9a320ccf996584112ba31d3d0448e4a3464111f92a4fb3266c8993515699a088b50444a8991dc110e21c86d14a2e49b1644c8992a0490fe1e3e00e41105e00429044024a7004114120898d004be8225840022a08905044388051940f0520241100d049076841132241971000aa8004d400228c5d110006c8003340015a00071000228000a47e4121f20120c8287c3345c15a3f071170328410a43e0221ec0104507906824014091be01004fa4a57c40138a001a5044ca802614112e928d710049e8014718e22a0050c9488242f3318b15e60871002362ac1940109a0042f064148010941002926811045048025f4112c2009590446c8002b41113a078290120880682403b4208991000b0802464000e2000450001482283c8341200a04942e88006941132a00985044bb97b58400a3a008fc9404e8010bc19052004250400a49904411412009dd0bece8025f4112c2009390446c8132b4110e2000650442a8021141106a07829012088100043941e206090e30287179400388fe5c10e2da49e6c40034a04d950e2c28725dc6aac20055d0029e31c4e400a3a004ff1cc6c80135400968a9cad0024a8011d07d8e20042f01c148010524c02606c0d00203800004104121f1dd012ce80b634102c2008e90406c80f234100e20146501e2281d0a4070020e609012c080b5f24baf20e5610128c8093e4059e924cf10726c82e3340591a08c710003480b194058b2024290161080b071d883202c0d012008fc8243e402025f10f8b88094543e19a000ad0f8468fc1c4000ca1f0450821487b0047e412025d11f8b087c3d4208521ec010170480970404b6202d610129c8093d4059b2000ad0124680b1c40c85202001016b080b364058e201465032148090440400208209004ee8076741031a0097d012b88205b1d8ad208161040828093a4101c925ce10406c8201c4028ca074290120880e0041141200a01004f880278404ae208961004668002b40111a088710003281e0a452c1203da1016c880f604112e2295610f88c820424529b2000cd0f8588022441011924489042388091a40c8ca03c2901e0080b584059b202481016388051940c8520241d01208808004112ce41961004ae8025340127a01d1d044868023f4111d924ce90446f97b364011aa000b50005280225411108c6483304388001b1530ca0084d000162430a40004a080142500880201c3200208961012748223642e9020887100e3285d0e40f05202411020008a582407b4202d9101ec08225c452ac21f1190047c8203d2489e2294d900066820284108e2024690323280f0a4078020896720cb080257403a3a0890d0047e8223bcbd9b2000b50044a8000b121052000250400a12704452c1e79609041028207940038a295b5040d249c68452b2926d91040c249660452ae8f8173396b082057400a7a0811c9348c8203f24a9f1250f4924799ba364009a8a94cd0405a4992c4101292408c91e448011d1208e20046c9303581b19410058578290400215b00405bfa02ddd00cde8396b405b3a0e58d072b080b454049f20e4d905e6680b2b4118e20244905e1c8090a40584202c1339ab080b5740327a02d1f0bc8a80b3fcde1b2018d717a6680b2dc2f15a02c9500c3a05a1c40589a2b03d016178050a41c84a0e4150160280b82404bba01d9d016c680b58405a0a024e90167248a384059b20248d016388051940488a064290100080b584059b20248d016388251940488a064290100080b584059b20248d016388eb1940488a064290100080b584059b20248d032148080041cc12025a1016ce48a6641cac2025190168a485444049f202cf4912788393642c19a02cad01646488224118e2024290120080b82404c02025f1012f08095c405ac2024cd0005680b1c4000ca024450321480800405ac202cd9016388251940488a064290100080b59c2f2c20255d012a68094f403a3a02d0d0127e80b3b2429d202cdf0ba6c8093540016a000a70b4388001b1520ca0244c904228000b02c852024042560080b82404ba202d610127a8190a40400202d610127480b364058e201c650321480800405ace17961012ae8094b403a3a02d0d0127e80b3bc2e9b2000b50124a48223c2d0e042c650002e8000b02c052024042540048d592462c11b55c88c9e3f5471f1a1922cfc90e76450362171a8c54b490c4a4842320d8e0b386c54632483132408885402c0ae141290100180208a0901ece858634012e20896d044b08023d4011d20146503c1480f04 16 6 8 11 2 6) (i - 1152) t
        else
          if Nat.blt i 1248 then
            (dagLookupFast 0x80f13f44de554e9a4716db7e35b624d1e56785b22698b18c1905c32ad62d5db6ac8951b2a822d3a9a969b4a24a2b990aac7e1d3d279ce6cd4ca670d314917d34af3e5549282a130448d2c3fdb1d4a8bdb44c4a238a0fc806e402f20158808a8820940a960015 0x188383272c16092049c9004e37fc1238e091a7336c38015d26aac9349630489e4634dc1223e11cff28e763a439c419b9388db0486a4e133c1216e66c949be47801211c80f914c73048363221320f05632c2456e0e2480105800208a09004f88027b4083020097d044b0872414081f2008f50446c8102440111e74889044388051940f0520002101e088100041159208ac73a360822ae41156e716b104552822a14034ca1fe550052482291cf7c8208a390ff1b9758c4113fa089dd040de8e06b4013020897c94ebc8225c43fad92b9690feb0802464011f21fcd905c6683b1c4388d2080590042482e0e4110420881f1060c8220441101937409045039067f4113ce715dd040e39726f40336e205ad044c39065f43faee6616f32eb08225740327a0891f3d68c8223fcdf9b2018d7180668222d41112a01877074388061bc010d22945f3d02c8221344c87a1fc270d60e87f05ce281a0880504568802a14014f203e451411a8028641142e00611045048027c4013d9359e9020c08025fcccaf200971004aa8024d407a2a1c9050446c810244110e20146503c148140840782208a09004de80f6741731a00971044b6822584011ea008e9044388051940f05203c1115d0490b70438b420899105cb88585842c232160d90b0668582b42c0e2160390401a4bf0c42c0520001d0b008822034114192ca09004f24617726cba2009c501ed23b0674173293618d044bb8015c2652da089673a2b08025740127a0151d044868023f2689ea088ef0027597b364011aa0d4b50044b9821c4170d8ad8650042682e0bc1c8521c4250400a4be0440100a08a09004e88025c4112da089610207c8023d4111b20887100a3281e0a4115a200ac9005624d6b040845200a190450b801844013ba009bd01ece872634112c2009550028a822414081f2008f733278822364081220887100a3281e0a40a04203c11045048225840022a245050047a8023346415a0088d044388b91940f0520241100d04807804013e22b591000b0800554039ea000e904072006384001b200071000328000a40003a00011045079c5824013ca009c500ad28226540130e7b981044ba4cd5b4112c92d161004ae4d45540127a0151c9a68a822431c9a0a008ff3dc7c4cf3dcbd9b2008d46425a80225cf61266087105c362b51940109a0b82f06414871094100292f41100402822824013a200971044b6822584111b20887100a3281e0a4078220400104568802a64015291fa91005428009141046a08a09005008027f268bf2009f1004b88225b2662d2009550049a80f4543920a088d9020488221c4028ca0404903c148140840782208a0900ece820634112c2008e9044728051940f05203c1100507883824083ae7b9d3048e681071cccb7a041a5028c38665f407aee7b56d004b39ef584082be66555020a79ee5240827a0411d02a7e8023b4011b933cd90206a8102d40712a1c4872ca3f9ce1c4080dc1ac4f37c1480509c5f83a0140415e0087f824013420899d0feb087c4643f9b20b8cd0763880b1640105200801045048027c4013da089612129a80f454081f2008f50446c8221c4028ca078290200087fb441159208ab90455a4cdac40149208a44999208227f4113ba081bd1c0d6802604112f91fd790feb0802464011f21fcd905c668022c41d8e21c4690402c80112411072008010ff048026841133a0b8cd0763880b16400092088390040082283cbac1200a07003008027dc00bda009e5004e28056941132a08964994b080257caaaaa0093d01e8e87243c8e20a008ff0487d8013dc351b2008d518e5a80225c121261a47105c3789f1940109a0b82c15c1482e09c00042088170020880201c1200208ad100564802ae40155200a9902114802864013c117dd9004de80f67400b1a00515002828023340095a08871002328101240f0520042101e0880283cf5c1204205020fb9ec7c4083ce665e1020eb8247440834a00185004bb9994e40823a038fd0027791b3940816a004970004680121ca50fe1906721a239be0a40084e2f81d002020ad004115a200ac90055c8029e40845200a19004fe80f67400b1a089610207c8012740f0520042101e08806b4438d921c6b9001348029640a4521c619002fe80177400b62005ac8f8d480f68400b38eb599002c680158400a72004f90026c8012b40092200471002148010441001930c090e3078028240a40a051f5028f28147140034e199a1028cb8246440030a01175002b23a158400aba0053d0028780042c33a08441010027f8473e4009de19ce70966c8013540096e000b10024b84a1c4008da0044f092228010bc0005200404084008448240cac203d0901282112404071f2114f508a6c845234228e21144508a148390041141200a01004f8810604012e2009550049a80f4540020a088d902048802204110e2000650202481e0a40004203c1104504802804013e204181004b880255407a2a001050446c8102440f0520002101e088a5b4410592082b901f248208e407c5208a19040fe8207741037a081b1002d63a26a407b020817c8fabc8a558407a32008f90407a4c23c4529b2004cd01e58820232609120847100234820192618c203c01016b08093d4059b20248d0163890a1940488a06429010008208243e3ba03dd101ece80f6442c3192fd8901ebe8025c405ada0816101e7a8023a4101b203c8d040388281940788a0742901c0080b8240430202d61012aa80045405a0a020f90127a80b364041220248f3d44480b1c4028ca02445032148080041041203e01012f880e604012e2081610f8aa87c4d407a2a03d0900082345404071f203cf50406c8201c4000ca0404901e239e91040e85203801004b39eb584082ba0414f3d4a48104f40825a0411d00e7e8023b4011b8c5cd90206a8102d40712a0008723c3e8021dc370e20406d000268000fc36852000271820e800010370020820901f008097c40730200971040b087c55407a2a03d0900082344404071f203cf50406c8102440791e7a489040388001940e85203801041079e882407c092fa0101efa4bd7c407bca03dc5000d282065407b0e79d81040bb8015c4102c8eb96101eae45e55407a790ed3501e8e3ac45400a18e110869282343404079fe11cf87587b96f364079aa004b501e4b9992425e1192ec8b37a388011b1598ca03c4c974228010b03685203c04016004dc8326dc1136a049af004d57d2693e11cde4890e23fc691f23293418499cc04cb5d264ae11895c8baaa43d4f21d268ec91c7568a3a3431d0209148d88626a31f2d26412931c9083a382d31b1590c93184c48a160aa0a262849310209800a4b9044013c200915026828023d4111ca0088d044388131940f05202411045048226c41135a07da1044c682258401272088d9000568221c40108a008390441a1650c40f05202411159048d17740337a041b100ec08065f417ac21bcf905e6c82f3341791a0bc7105e2c8720841002204c010ff048226443fb1a009810feb687f584012321f0f90fe6c82e3341d8e20086905c2c80b0e40105200801044b087c3a4111b2088710b63281e0a43e022040010ff048226741132200981044be87f584011f2088f49667887f3641719a0ec710402c80012410072008290040082281c833fa089e7392ee82f71cd6b7a1fdb7330d682269c8333a1fd97330c79cc584112ba0bd3d0448e8223f25b9f66ecd905e6a2b13341116a0889505e3a0a91c4390da2945c91a2c8221325b0922b03c96a1c8220b43f8492d0210fe0a4b20440337a1fdad044ce87f6341799a0ec710162c80212417872088210440845158c832be2053f20c8f9063f20e1b6204d4560679062dc8312891074150398811bcf28b92305b20c279e60fce285e660273300a4b001 17 6 8 11 2 6) (i - 1200) t
          else
            (dagLookupFast 0xfe66f525ee9ae8d7df27d567cbe6c362bb21b4d9b052aa97a1e39e0f95248f188996831a7f107cc9785271da6d91632a59e555d04f1b4a143faa37222de5265e1f9b15690eda0a130028 0x200a0f0e1048107dc123e67d1ed020f3824784083ae7d1cd020e28106940ab0a00975004b38015840827e091350208e8103fc121ea014ef2ae72802372539b2040d73ba668102d40712a1c48724a3f86e1c4080da31c4f0da1480509c5003a014041840082283c35c1200a07106fe8027dc41be2009e5004e28056941132a00987048c18835f4112c92b961004ae8024f407a3a1c90f292839d7364011ac0e4b50044b82424cbc0e20b86f18432802134170583042901e138470843902e57011004039990040840a041f7048e081069401b0a00975004b24b7584082be09159020a78245240823a038fd0e2779253940816a040970484680421c650fe1b429008138880740200830001044b386b584012ba0093d00e8e822434011fa088ef0d46c8023540016a008970d2388001bc360ca0084d000160730a40784a0001700608822010b400200a0f0e104810814083ea041e5020e280265c00b266158d000c3865604012ee6156d004b24b6584082ba0413d0208f8244640121e0050b00282500404071fa004ef0ce7386e364081aa040b70485880125c368e20406d002278491140105e00429002020720040241e20a0900b028057d401bca00dc7394de80369c0133a011972ecc880361c333060097d05cb24b558483aba2993d0068e82e43c99a0a014ff08e7c82e3bcae1d62e0d90086a8042d40212e34093386388041bc518ca0104f146228040b03f85200c040180188381275bfe20df49caf78837923c3be20dc489adf8736920433e5d5947cac64dc59258ac620d5f1069f96b47ca4a18dcd071067e5033ecba9d9408e88ae6d88335c6616e20c94a02484211cc660d8aec671062624e0b05d85620c249fe118cc0527f02208a0f2eb0480279c383ba009c5004d38706741732e8218d044b3906584012be779550049e80f4743921e4b505044778703ac359ce5f0d90046a8c92d40112e3ac7105c378c31940109a0b82f04e148020941702a008070480087f83ccc41208a05044f28207147036e5a5ad044d387068c35b3e65d61044af0014f41123a088ff0e07d9943644c9ae31ccd0445a8222544c8ee08c71044368991741009e18c491c01f9680e41105e20c29044039ef0041141e41a0900503870804013ee1c1f1004e280f6943932e4b58d004c28225d40127a0091f0e08a8a143c4120e3ac71142378c61940109a2842f04e148020945082a08a0f20d0480281c383a203da50e4cb92d6340130a089772f8b08a1474011fe2089d142178270a40104a2841740209a07584112ba0193d0448e8223fd031b2018d7112668222d41112a0187704e388201b4030be00859044268670f43f85e418290fe1287f0541100e00401045079068240140a009e5004e38707041136e1adb30d6d64f86a407b4a01997004c6802614112ee5f161004ae8024fc382720191d0047f8eb364011aa018b700c56802254110ee1ac7100c178270a45082e800133fe0680201c120022e96740ab086f57401a3a1c90f4068286f3f45d1de810d90085a86f2540205e80829008128040544cc1e79a09207028fa7940238a265b728ad682e6944cb2a0b9870c6c08995dcb42e675961142ae8a14f450a3a284ff3fc7d9c2364509ae318cd1425ba012c45092e3188c9ec448a11dc410e22846f400359ff1940205e1cc290080217b0040140e20dfd004fb8707b401b4e0099d044cb97e634112c92c16101e8e87243c93a0a008ff0487c8223bc419d628c65008160ba0a40104e090210080b8730426dac92bd608ceae43f4f1dda38e9d0c6e4824fc3f27d9d9158d88666a3232d27d129080705aa362ba1927c8989342c172144f70927a8293d005005428029e2754e200a6501f2282e8d411412009f1004f6810604012fe66579044b0872414081f2008f704878822364081220088f3a4448221c4028ca0782900a1080f04411412009f1004f6810604012fa089610fc828223643d9220088c9e0448221c4028ca07829012088100043e2c21ed490f6a287c3642d8fa1f0710f8148150742100208a09004f88027b4083020097d044b0872414081f2008f49e078822364110e2014650202481e0a40284203c110200080259cfeac20415d020a79fc5240827a0411d02a7e8023b4011b92ccd90206a8102d40712a1c4872643e8021dc370e20406d1fc268fe0fcfd8523f82718a0e8fe0105c00208209012f880e60407afa081610b08280e3e4079ea080d90204880f23ce9112080710b03280f1140e85203801045079c58240140a009f73e6f99ef7b4013ca009c500ad28226540130e665833debe822592592c20095d0049e80f47439218e99050047f8243e2789ee5ecd90046a8c72d40112e7e8909de464ee22cc10e20b86c57232802134170582dc2905c13800084100293b411004038240041141e71609004f388377cfcba2009c501ed38636741732e7dd8d044bb8835cc35ada089673a2b08025740127a03d1d0e487949414011fe20cf5044778833ace89b2008d51925a80225cbc0e20b86f184328021341705e0d8290041282e0540100a08a09004f88027b4083020097d044b0872414081f2008f5004479d2224110e20146503c148000840782200a0c9d50481069c37b3a039872e8be8055dcfc2da009673f2b081053c37a961bd450208e8153f4011da008dc9b26c8102d40712a1c4872ce3f9c10a40284e3101d00a020b600457412015f1216d0814604012e2161610348c858414081f2160f5000748583642c122160710b0328580d42c05203c1103a068580041741e7de0900b028057dcf93e4001e500ae280569cfb3420b99500ac3848604172ee00571140b24d8584502ba2813d1408f9d94645021e4bd051407f8243e4501de000eb25e7211038ce81b2280d51405a8a025cab92670071140378a41945009e7d4451401624c0a4500093a0009e5064ec82c12389199bc9d2d982469c23b08ee57f196ba4e75bc41ac93ad63048a64e452271a8e0913f0488f99b3fc009d9368dc9ae6d82435c1216e11c9728e423a51f22a0e60906f1b42641f0ac65848ae01c496020b40041141e71609004f39de7740138a03da50e4cb92d6340130e7d181044bb86b5b4112ce1ad61004af8705540127a0151f0048a82243c35a0a008ff3e87d8703dcbe1b2008d60025a80225c758e20b86f186328021341705e09c290041282e0540100a00a0f3e70481071ceeb7e1bdb1020d280e61402aee7c96d004b38835840827a0411d02a7e8023b4011be20cd90206a8102d40a92a008870023f86e1c4080dc0004f0da1480509c5003a014070780080283cf7c12041c70ded88106940730a01575004b24d65840827a0411d01c7e8713b4011be20cd90206a8102d40a92a008870dc388101b46289e1b42900a138a00740280e0ec010450786b8240140e20e03106fe8027d4013ca009c500ad2822654112ee005732eab68225925a2c20095f3b6aa8024f407a3a1c90f24e828223bc419d65d4e739e6c8023581c96a00897048499781c4170de308650042682e0b059852008270481082e05cf8822008070480080283c38412041e5020d282c614012ea009671feb0810474161fe000f515477880394011b9350d90205a80e2543890e4947f0483390e11c368522a0271740e8a80105900201a09036c880c604012e20016100084800414071f2000f402a788003a4001b2000910003880019400052040210360e80000401c1e00a0900103866804063ee091f102af28157540638a031a5000c28035dcf82e2005649c0b080157c23aaa0054f0cea5800511cb2820053f0009a801474009b934cd90026a8012d40092a00487000418671fc258e20046d0022784a0a40084e1241d0020224a00 16 6 8 11 2 6) (i - 1248) t)
def s10Data : Nat → Nat × Nat := fun i =>
  if Nat.blt i 640 then
    if Nat.blt i 320 then
      if Nat.blt i 128 then
        if Nat.blt i 64 then
          decodeNode 11 23 0x94207327c0e64d81cc9903932607263a0e40d41c80f80263e06ac640d40d41a809802c39041870080cf018c9b82093304125a0824b01031b82062b040c40080cdc1019a02833304065608004012c96023626046652080c9c1018f82000d0040300740400ee1c00393c03668400cca00c99f00333600666400c0400a99880331d024022048cc00199801031d007258038c7001821003036006660020c900498e008035007258010c90028088040340060120080200080f800 (i - 0)
        else
          decodeNode 11 23 0xf440f927a1f0cf83e19a87c0370046821c80d83901a87292c0ecc4c1d80d0390150723300e60101c80cc01621064c3e0c80501bb0e03249e06c9420c927c1924b0323190646290c8c60198cc83219486402b0058721230e02449b8489330900501700702e00805c92d0918701600a42c00e85892c090c6e1218ac244960546260912581498802419b84832b0912581358982699304831f0906281200dc2401984802900466a1081082101f04202a08401010809c0161f839 (i - 64)
      else
        if Nat.blt i 192 then
          decodeNode 11 23 0x121780682f40a05e8070bcc390040122eb0e0010140b8f4416ac7c2d40f45ac9b80292c162c522c40a458c9980204215607c2ac0a8558090ab00e15725a00b0e45361c0a601214c01229a4b0017a209fc3814605228a4f44f81a0a003d13ec6e00b1084ce1f099c381332582640c44cb15802c3812925a2530e04ac9609462000527a2400d04881e89033700587c2324b04601888c32b00527c21a4c84332108603410e04a218c7c0161c08192c102c402040384098a002 (i - 128)
        else
          if Nat.blt i 256 then
            decodeNode 11 23 0x63c1fac503f4d007e8198c4c381f46283e80c86219e0f393c1ee6503ccc907a98e0f30401e60563130e0788150c433c1dc0803b807c6200e0ecc3818a6503aa4b062c9e0e864218ac5039407072b1f0c563618a0383898c86298e0df01c1bec623164b06c98e8d901e1b2c403680706cb180c50281af2783564c06ab150c534218ac60344cd06899f0c533618ac60338cd4628080cc92c190c4c321880641928c833418a664314ca86280c8c400900206c2f00c85e0150bc (i - 192)
          else
            decodeNode 11 23 0x93027e6544c98c09e98f13231d2652584d58989ab1013562426e64c4d4c949a98e13204226407c4c80d46261c901c382020784ba4dc80c999010282540384aa4b48081492701d24f2584058dc80b1590192c246c4c4058808099b90132b2032584758988e99310131f2026284040dc8081411701c22e0664058c08a00e1140272032584480988081290193c21e03e4058c08680990192c206c4c40d89084993103325206628418c908198a1030262060224040208081a0c4 (i - 256)
    else
      if Nat.blt i 448 then
        if Nat.blt i 384 then
          decodeNode 11 23 0x3402fa6605f4c70be8218c4c382e32585c4cf8b899a9710352e204a5c4cf0b99981740242e60225c4020b88210c46482d4c785a98a0b51a616a31c2d60805a80fc62008168c382c86285924b0b281a16403e188668584c70b081b8c4c422a587054a508a949f15292c2a4c645498a4a93181583322a46525480a4a91981540112a40105480d86261c132932264c6053a4b099319132630296c404ca4f0a49a113232828c638518cf899498142630284638508cc89949e13f (i - 320)
        else
          decodeNode 11 23 0x9323718786fa4c4dc4981b892c37727a6e58c0dcb211b832a1892786d4cf0da98f8c40243678706b24b0d63141b063e358c646b24b0d6b181ac31e1880206ab0e0cc496198631330c406624f0d29a119832834667c660cd8cc199198331331258670070ceb1019c3303312786664c0cc99519831d1898726070e0c0c9b98193330325a6070e0c780d18f01231f2586064b0c6c9e98c637302c566070e0c4496188620302650618cccc099398192c304628608c94c098e0c4 (i - 384)
      else
        if Nat.blt i 512 then
          decodeNode 11 23 0xc423e387c7c70e0f8c9a9f192c3e2c6a7c5880f89a11f13283ee67c7c4ca8f898e9f192c3e4c407c8c70f89990c4c383d12587a1908f431a1eb6283d6c7c7a0ca4f418a1e833118987274f0e0e9c9b9d3c383c725874c0f0f0b1b9d362b3a6c4074ccdce999a1db3283b666674ccace998f9d392c3acc40758c74e9b141d43153a6660313120e761e1cec3c39e678738cac6261f9b80303978706e24f0e4ca11b893e37127a6e30e0e1b151c332a3872786e30f0e0c9b1b8 (i - 448)
        else
          if Nat.blt i 576 then
            decodeNode 11 23 0x1947e0208f40351ee1c0c4c384740688eb1251c1a42389431886788da4dc627a223201c4678708ca4b0621a422e03445e0908b990c6219e22b03c456c6e310cc11381a22803044ec5631007112e1c224620189890888d0c6249f21c93d4392788724f10eb1f21c342188c98860cd10c19421833f189e888270e104c9620964141266c824ca904994a0992c41e650824ca10698ea0992c414c40828c710499f0c43371898848130f902496204336188c80804ca1009998c4 (i - 512)
          else
            decodeNode 11 23 0x6204fe6289480d13efa227892c4f72789e00f13cc962780374a58709d24b13a8142740334a58709c64b138815a52c384da0309b802136813a52c384b525896804134b1025ac384ce66c9680913200c2640094b525896d8812d99b25b01a4b603296d8812e00ea5c0184b601096809529018258c384a787095a4f129c962549304a603e9480440081a25000c49fe8a313d10621a424cc431886689240d124e1f8c401048c01891b0e4627a223d0344840509080651e808a3d (i - 576)
  else
    if Nat.blt i 960 then
      if Nat.blt i 768 then
        if Nat.blt i 704 then
          decodeNode 11 23 0x2457e010af80c55e809801c394a587094bd115cc9ba529334a5884acf0f95980d2b300e56725a94b0e55161c2a2037544038ab80cd51015aa2034556036a880a55480d2a2013544068a9803d51014aa400e544012a8a4b1294962a093d533890a7a4b54c98a29c33c536082a6a4b14cb1ba5292c52ec5694b0e14a4962946204a5870a424b1489942903334a5870a34c5146993a52c3850d258a180914498aa8631450c01aa18c952961c27f92d4fe034a0a4b13fe1c280 (i - 640)
        else
          decodeNode 11 23 0xc3c5fb878bfa4b17ec9b2d7c385f5258bea4c96be1e2f6c3c5ef258bda4c56be1c2f292d5e5258bca4c16b8082f0c385d7258bb810175c962ec0345d7258b5e4b174c9eae0c485cf25ab8010572c962e092c5c6c78b824b170b182e06425af278b764c16e98a2d7c3c5b1878b640c16c8042d80315ae03e007d115e8122d4c3957a068b4809567014ad002459c01cb3b0e15ec962bdc38593258b298a164b1f2bdc3858cc40b198c95ee1c2c192c582c42b0588160b182bd (i - 704)
      else
        if Nat.blt i 832 then
          decodeNode 11 23 0x93764f258c9d8dd93b15b2700e676c40c9c0f19c99bb2733466c650cd8ccd9381bb27340666066c9c0ad9380fb2792c65e032c9cc919581a32b02865601ec9c0359399432800964e010c9809400818324f445af87eb5fd2990018320c395ae086c570f18e81ab1503262a062c540a58c81831593062e052c540398ae1c2d792c627278c400f188c963109425af870c3a4f96b81e30cf4461727ab5f0e580814b0700e60f870c064b180e1c30462a603870c08ca980c9e2d7 (i - 768)
        else
          if Nat.blt i 896 then
            decodeNode 11 23 0x92c6ecc6add9881bb01837c3366ec060de8cd5bb018b760196ec01add8021ba813801c3964d870c9a4dd9361c37092c64c628db8cf1b6b1bb2662b64d870da64b1b4b103260106cfe88d98cdd9319a3633286c6666c9bd11b081bb260346bc050d780cd93015b2601f64d870d624b1ac31035801d64d870d0e4b1a19a13433346a4650d48cf9a199b34332a686652d0e4b1a6994343025686650d28069a199234801968663ad100a5a200eb44018686012c9b0e593e1c327 (i - 832)
          else
            decodeNode 11 23 0xc3877d258ef8021de819801f44753e88eeb109d4e1f3a9c39752084ed00d5da008bb4c3875325aea40f1d8e213acc3e758062eb0045d60073ac92c752c40ea4c51d4815801f446ebe88e9b109bae1f375c396ea032e84045d0e1c3759356eb258dd58d5bab1037592c73666cdd4cd5bafa239592c72f278e564b1ca821375c38723258e480a1c881f375c3871e054dd70e1c680eb75c3870f25ae1e4b1c3b1038702570e038dd4ca1c200c3840096eb884ddb0f9bb49ab76 (i - 896)
    else
      if Nat.blt i 1152 then
        if Nat.blt i 1024 then
          decodeNode 11 23 0x93c7cf890ff4121fec96be70347f7e88fd4105fa81f3f503d7ea078fd4039fac963e70407e4068fcbd11f6c963f093c7da078fba4b1f6b1f3e793c7d4078fa9881f3c9e3e83147ce06e007d11dee1cbbd01a7c0022f800d1f0806be0c3877b258ef70e1eeb20bbd62077a684ef70e1ec9a0bbdc387ad258f580d9dee1c3d402a77b870f480a5dee1c3cb92d79601cf3a4b1e5b103cb314796050ef70e1e3c963c802878e03aef70e1e0c96bc100e787258f05881e080e3bd (i - 960)
        else
          if Nat.blt i 1088 then
            decodeNode 11 23 0xf4486b87d0d64b61ae1f43b00e8772590d58821a80c438c3886c0110d80c61a995801f448460610cb0e611818c2e02985c01d0bb0e211e1c42c93e8478710a64b214c9942392c84ec8508f0e21200442402584663e0070e60ae1c41593782b2670564b60ae1c41b01a8372590558de0ab15c15c3882d2590598820a98a001034827e8af9c1060501b40a0358140690280d206814c0a02881402302bd11f3e1c3e7f4480d25901a4f9f3c9640493d7cf8710024b600496400 (i - 1024)
          else
            decodeNode 11 23 0xc428f987d1f0cd63e198c7c0098f7258007d1234e1c46900e8ef2591da4f634e2447492d8d3e891b4c523899ec700418da07b1b403a36c96469c388d40111a80f634b1b801f448b38851670fa2ce1c45993e8b325b16710a2f61f45e0298bc01d17a4b22c80c45cc388b40111680c62cb15801c3989f87113c0f22ac9bc4f93389f25b13f0e22800d45092c89ec400070e220c9644c93d88389112412224c96c4103d88c01d11a4b220b10441c388840111080f62099b801 (i - 1088)
      else
        if Nat.blt i 1216 then
          decodeNode 11 23 0x33c97f8852eb0fa5d014cba02897403b2e803a5cc9680103696403d2c806a590094b203496601d2cb0e63d804cb0c388f7e892b0cd25699ecac0378f668529c0da5380f4a700894e0671ef0fa51998ca303e9460571ee4fa50192ca001f8f6c7d27804e3d9a148f33e91e66d23ccaa4798f48f03092e08523c0da4781ac8f03292606923c0d248814c8f02891e01f1ef0e640e1c4810379026812200d2440144880339020572040ca42814c8101f9020532080764080747b (i - 1152)
        else
          if Nat.blt i 1280 then
            decodeNode 11 23 0x129fc01d3fb0e40081bcf40339e80573d007e7a31e4f80139e80513d803e7a004cf4c38003e8b39c0d67681a4f00299da0513b403a76fa24e7c389cfe893a98fa738044e803d9cf26e007d126fe214dfc419bf25937d8a66fe1c4e00299bf2660040326efa2cb9f449738872e64fa6c19ecd8c42973e9935b0fe5cc9acd33359a787d2e710268821cb992c99e0852e7d22661a64cc03f9738713280fa5c815cb902a97203f2e404e5c8094b931c9820693040a260807cb9 (i - 1216)
          else
            decodeNode 11 23 0x369fc0653f80aa7f198500 (i - 1280)
def s10Tags := dagTraceTags s10Mask 182 (dagTagBases s10StockWords 0x3f83c7e0fc347e09d8fe6e7feef74423e7ad0f973aee51c1e0f07bcc3886909b664402f116fdb064420b63616692c0407d8eca27c2b14ac36e2af568d89e5eb0a3a0b4f5bcddfd0766bbe2fef1d75c3c1c6aef7f2df7bceacf4ce3c3eb0ba205101e05a802ad2d02307243289c0d45e292e5 0xb5c0211074123a372561a91e4b74875c38d029678b8516b5005c55d3fedffca786f45fedd31b7cffe0b79e165974f2a926d238da1ec5ba97f8134ddd0bb47f2b1a0b476f331232377800c0c2880daf70403c7c049e1826acb04a1fcf78cbdde687f3bf7bffbfc37bf7feba79f1fbfef12e7 182) 10 s10Data
def s10States := dagTrace s10Mask s10StockWords 10 s10Data
def s10Active : Nat → Nat := fun i => unpack 0xffbfffffbffb7c02fffdfffb7ffffffdfefffcf7caefffff0ff3fb7fffff1fb7c7ebffff5ffffffff1f9046ffbe05fc1e336df6ff9fffc4fffffffff7ffffbfffedffdb6ffffffffffffffffdffffffffffffb7ffdb6db6db6db7d76c163fedfefb7ff3fbeff4ba69b6fb7fffc7fff6fffffe4ba0b2799bfbfffffffffd8fc7fcffdffffeffffb2ff0ffe4fffefffffbfffff803f6ffefb77fedb1f9fff3fffffdff17fedf67964c7fbeff2c737f1ff2c9bdb6dbfc7e177d35bf4d7ffa6fa4db6f36ffffb4dbedaeda7c60056dbadb6d7ffff7dffff6fffffffbffdf6dffdbfc769e6e30db8c0003efbffecffffeffb7f7dfc7187fccdffff6fff3f94e9cd8db26f2df0fffffffff37f2ff0dffff7ffbffffffcfffbedbffffffff92cfb7fffffffffffdf3ffb7fff9bfffdf2efef9bff379eff7f87dfed96dfedb00ffffbfdfefe1bfcf3ff64dedbffffcd3c0fc9f7fb7fffffdffdad9fffe2f8ec3ffffffefb7fbcfb6db2c717a37a5ef65b4fffdf63f5780ff4dfe5bef8bcde5b5ef093c3119bfffeff5dffffff975965b6d96d965b6db64b6592c96dbfffe07ed9effffffffffb6df0faffffff7cb6efefffddffb6fbfdffbb09f1ffeb8ffbedffdfea8e417fa6dfe5beff7ffff9fff7ff6ff6cb6db6d96c96db6db6df7dbedbffb6df6df6db 3 i
def s10Check := dagGuidedNode s10Mask s10Goal 1284 s10Chart s10Cuts s10States s10Links s10Active s10Sample s10Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Roots : dagCheckRoots s10Mask s10Goal s10Chart (dagKnownCloses s10Goal s10Cuts) s10Witnesses (dagRef 1284 s10States #[] (dagActualLinks s10Links) 0) s10StockWords 10 = true := by decide +kernel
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
theorem s10Block1040 : treeBlock 1040 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block1056 : treeBlock 1056 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block1072 : treeBlock 1072 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block1088 : treeBlock 1088 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block1104 : treeBlock 1104 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block1120 : treeBlock 1120 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block1136 : treeBlock 1136 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block1152 : treeBlock 1152 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block1168 : treeBlock 1168 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block1184 : treeBlock 1184 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block1200 : treeBlock 1200 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block1216 : treeBlock 1216 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block1232 : treeBlock 1232 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block1248 : treeBlock 1248 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block1264 : treeBlock 1264 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block1280 : treeBlock 1280 4 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Blocks : treeBlock 0 1284 s10Check = true := (@treeBlock_merge 0 640 644 s10Check (@treeBlock_merge 0 320 320 s10Check (@treeBlock_merge 0 160 160 s10Check (@treeBlock_merge 0 80 80 s10Check (@treeBlock_merge 0 32 48 s10Check (@treeBlock_merge 0 16 16 s10Check s10Block0 s10Block16) (@treeBlock_merge 32 16 32 s10Check s10Block32 (@treeBlock_merge 48 16 16 s10Check s10Block48 s10Block64))) (@treeBlock_merge 80 32 48 s10Check (@treeBlock_merge 80 16 16 s10Check s10Block80 s10Block96) (@treeBlock_merge 112 16 32 s10Check s10Block112 (@treeBlock_merge 128 16 16 s10Check s10Block128 s10Block144)))) (@treeBlock_merge 160 80 80 s10Check (@treeBlock_merge 160 32 48 s10Check (@treeBlock_merge 160 16 16 s10Check s10Block160 s10Block176) (@treeBlock_merge 192 16 32 s10Check s10Block192 (@treeBlock_merge 208 16 16 s10Check s10Block208 s10Block224))) (@treeBlock_merge 240 32 48 s10Check (@treeBlock_merge 240 16 16 s10Check s10Block240 s10Block256) (@treeBlock_merge 272 16 32 s10Check s10Block272 (@treeBlock_merge 288 16 16 s10Check s10Block288 s10Block304))))) (@treeBlock_merge 320 160 160 s10Check (@treeBlock_merge 320 80 80 s10Check (@treeBlock_merge 320 32 48 s10Check (@treeBlock_merge 320 16 16 s10Check s10Block320 s10Block336) (@treeBlock_merge 352 16 32 s10Check s10Block352 (@treeBlock_merge 368 16 16 s10Check s10Block368 s10Block384))) (@treeBlock_merge 400 32 48 s10Check (@treeBlock_merge 400 16 16 s10Check s10Block400 s10Block416) (@treeBlock_merge 432 16 32 s10Check s10Block432 (@treeBlock_merge 448 16 16 s10Check s10Block448 s10Block464)))) (@treeBlock_merge 480 80 80 s10Check (@treeBlock_merge 480 32 48 s10Check (@treeBlock_merge 480 16 16 s10Check s10Block480 s10Block496) (@treeBlock_merge 512 16 32 s10Check s10Block512 (@treeBlock_merge 528 16 16 s10Check s10Block528 s10Block544))) (@treeBlock_merge 560 32 48 s10Check (@treeBlock_merge 560 16 16 s10Check s10Block560 s10Block576) (@treeBlock_merge 592 16 32 s10Check s10Block592 (@treeBlock_merge 608 16 16 s10Check s10Block608 s10Block624)))))) (@treeBlock_merge 640 320 324 s10Check (@treeBlock_merge 640 160 160 s10Check (@treeBlock_merge 640 80 80 s10Check (@treeBlock_merge 640 32 48 s10Check (@treeBlock_merge 640 16 16 s10Check s10Block640 s10Block656) (@treeBlock_merge 672 16 32 s10Check s10Block672 (@treeBlock_merge 688 16 16 s10Check s10Block688 s10Block704))) (@treeBlock_merge 720 32 48 s10Check (@treeBlock_merge 720 16 16 s10Check s10Block720 s10Block736) (@treeBlock_merge 752 16 32 s10Check s10Block752 (@treeBlock_merge 768 16 16 s10Check s10Block768 s10Block784)))) (@treeBlock_merge 800 80 80 s10Check (@treeBlock_merge 800 32 48 s10Check (@treeBlock_merge 800 16 16 s10Check s10Block800 s10Block816) (@treeBlock_merge 832 16 32 s10Check s10Block832 (@treeBlock_merge 848 16 16 s10Check s10Block848 s10Block864))) (@treeBlock_merge 880 32 48 s10Check (@treeBlock_merge 880 16 16 s10Check s10Block880 s10Block896) (@treeBlock_merge 912 16 32 s10Check s10Block912 (@treeBlock_merge 928 16 16 s10Check s10Block928 s10Block944))))) (@treeBlock_merge 960 160 164 s10Check (@treeBlock_merge 960 80 80 s10Check (@treeBlock_merge 960 32 48 s10Check (@treeBlock_merge 960 16 16 s10Check s10Block960 s10Block976) (@treeBlock_merge 992 16 32 s10Check s10Block992 (@treeBlock_merge 1008 16 16 s10Check s10Block1008 s10Block1024))) (@treeBlock_merge 1040 32 48 s10Check (@treeBlock_merge 1040 16 16 s10Check s10Block1040 s10Block1056) (@treeBlock_merge 1072 16 32 s10Check s10Block1072 (@treeBlock_merge 1088 16 16 s10Check s10Block1088 s10Block1104)))) (@treeBlock_merge 1120 80 84 s10Check (@treeBlock_merge 1120 32 48 s10Check (@treeBlock_merge 1120 16 16 s10Check s10Block1120 s10Block1136) (@treeBlock_merge 1152 16 32 s10Check s10Block1152 (@treeBlock_merge 1168 16 16 s10Check s10Block1168 s10Block1184))) (@treeBlock_merge 1200 48 36 s10Check (@treeBlock_merge 1200 16 32 s10Check s10Block1200 (@treeBlock_merge 1216 16 16 s10Check s10Block1216 s10Block1232)) (@treeBlock_merge 1248 16 20 s10Check s10Block1248 (@treeBlock_merge 1264 16 4 s10Check s10Block1264 s10Block1280)))))))
theorem s10Known : Known s10Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s9Stock) s8Stock) s4Stock)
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
def s11Witnesses := unpackWitnesses s11StockWords [3079, 265220, 527362, 797213, 1059333, 1321525]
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

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6143191230359552064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  intro t h
  let raw : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
  let goal : BitVec 64 := 0x5540ffe040e04040
  have root : Lower (fullMask 64) (raw.map BitVec.toNat) goal.toNat 12 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s11Stock
  have size := hcsLower (n := 6) raw goal 12 _ (by decide +kernel) (by decide +kernel) root t h
  exact size

open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.not, [0]⟩, ⟨.and, [6, 2]⟩, ⟨.or, [3, 5]⟩, ⟨.and, [3, 5]⟩, ⟨.or, [8, 10]⟩, ⟨.or, [4, 5]⟩, ⟨.and, [4, 9]⟩, ⟨.not, [13]⟩, ⟨.and, [14, 12]⟩, ⟨.or, [15, 7]⟩, ⟨.and, [16, 11]⟩], 17⟩
end PEqualNP.Outside.V_meta_127139__k12_aux

open PEqualNP.Outside.V_meta_127139__k12_aux in
theorem PEqualNP.Outside.V_meta_127139__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6143191230359552064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (6143191230359552064 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  exact ⟨⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩, lower⟩
