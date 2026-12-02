import PEqualNP.Defs

-- SPDX-License-Identifier: Apache-2.0
-- Generic checker adapted from public proof V_meta_125790__k9 in pequalnp-proofs.
-- Instance data and circuit generated independently.

namespace PEqualNP.Outside.V_meta_130001__k12_aux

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
def sGoal : Nat := 0x155530303fff38b8

def s0Mask : Nat := 0xf000f000000000
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [0, 1, 4]
def s0Fact : Nat × List Nat × Nat × Nat := (s0Mask, s0StockWords, 5, s0Goal)
def s0Witnesses := unpackWitnesses s0StockWords [26677, 280614, 543285]
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s0Sample : Nat × Nat := (0x6c351b09c68261b0dc6835120986c26128d44a27, 9)
def s0Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x9b6d652d659b6 0xdf49a4df69a5 0x0 1 1 (fun i t =>
  (dagLookupFast 0xd1 0x7cba8e4a4007 4 3 5 1 2 3) (i - 0) t)
def s0Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s0Tags := dagTraceTags s0Mask 9 (dagTagBases s0StockWords 0x7d34803 0x4c9dbb3 9) 4 s0Data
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

def s1Mask : Nat := 0x50505050
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [1, 3, 4]
def s1Fact : Nat × List Nat × Nat × Nat := (s1Mask, s1StockWords, 4, s1Goal)
def s1Witnesses := unpackWitnesses s1StockWords [2054, 273438, 535558]
def s1Cuts : List (Nat × List Nat × Nat × Nat) := []
def s1Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s1Sample : Nat × Nat := (0x380e0b038180e02018381e0b0182c1e, 7)
def s1Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x0 0x0 0x0 1 1 (fun i t =>
  (dagLookupFast 0x9 0x7 2 1 3 1 2 1) (i - 0) t)
def s1Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s1Tags := dagTraceTags s1Mask 7 (dagTagBases s1StockWords 0x19ea23 0x17aff 7) 3 s1Data
def s1States := dagTrace s1Mask s1StockWords 3 s1Data
def s1Active : Nat → Nat := fun i => unpack 0x0 1 i
def s1Check := dagGuidedNode s1Mask s1Goal 1 s1Chart s1Cuts s1States s1Links s1Active s1Sample s1Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Roots : dagCheckRoots s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) s1Witnesses (dagRef 1 s1States #[] (dagActualLinks s1Links) 0) s1StockWords 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block0 : treeBlock 0 1 s1Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Blocks : treeBlock 0 1 s1Check = true := s1Block0
theorem s1Known : Known s1Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 4 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s1Known _ s1Roots s1Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s1StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s2Mask : Nat := 0xf0000000f0
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [0, 1, 5]
def s2Fact : Nat × List Nat × Nat × Nat := (s2Mask, s2StockWords, 4, s2Goal)
def s2Witnesses := unpackWitnesses s2StockWords [3590, 264198, 527911]
def s2Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([(0x50, 0), (0xa0, 15)], [(0x5000000000, 24), (0xa000000000, 9)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 4 :=
  dagShiftLower (width := 64) s2Move s1Stock (by decide +kernel)

def s3Mask : Nat := 0x55005500
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [1, 2, 4]
def s3Fact : Nat × List Nat × Nat × Nat := (s3Mask, s3StockWords, 4, s3Goal)
def s3Witnesses := unpackWitnesses s3StockWords [6158, 268296, 536584]
def s3Cuts : List (Nat × List Nat × Nat × Nat) := []
def s3Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s3Sample : Nat × Nat := (0x380e06020340e06038340a0e078341e, 7)
def s3Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x0 0x0 0x0 1 1 (fun i t =>
  (dagLookupFast 0x9 0x7 2 1 3 1 2 1) (i - 0) t)
def s3Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s3Tags := dagTraceTags s3Mask 7 (dagTagBases s3StockWords 0x15f515 0xeddf 7) 3 s3Data
def s3States := dagTrace s3Mask s3StockWords 3 s3Data
def s3Active : Nat → Nat := fun i => unpack 0x0 1 i
def s3Check := dagGuidedNode s3Mask s3Goal 1 s3Chart s3Cuts s3States s3Links s3Active s3Sample s3Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Roots : dagCheckRoots s3Mask s3Goal s3Chart (dagKnownCloses s3Goal s3Cuts) s3Witnesses (dagRef 1 s3States #[] (dagActualLinks s3Links) 0) s3StockWords 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block0 : treeBlock 0 1 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Blocks : treeBlock 0 1 s3Check = true := s3Block0
theorem s3Known : Known s3Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 4 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s3Known _ s3Roots s3Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s3StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s4Mask : Nat := 0xc000c000c000c0
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [0, 4, 5]
def s4Fact : Nat × List Nat × Nat × Nat := (s4Mask, s4StockWords, 4, s4Goal)
def s4Witnesses := unpackWitnesses s4StockWords [3590, 273414, 527911]
def s4Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([(0x400040, 2), (0x800080, 5)], [(0x40004000000000, 28), (0x80008000000000, 25)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4StockWords s4Goal 4 :=
  dagShiftLower (width := 64) s4Move s3Stock (by decide +kernel)

def s5Mask : Nat := 0xf000f000f000f0
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [0, 1, 4, 5]
def s5Fact : Nat × List Nat × Nat × Nat := (s5Mask, s5StockWords, 7, s5Goal)
def s5Witnesses := unpackWitnesses s5StockWords [3590, 264198, 535558, 790055]
def s5Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s2Fact, s4Fact]
def s5Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s5Sample : Nat × Nat := (0x6c351b09c6837120182e350b89c2c261a0982c370b0180e271a0d42a35020184a351289c6c37038186c260b8dc4826, 21)
def s5Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x187d740196d650d741872d651963d659963d65196 0x9c7196d659c7dc71a4dc7184 0xe0e49 3 2 (fun i t =>
  (dagLookupFast 0x931801 0x671ba52b1fdf35a84f2a415010800f 8 4 5 3 2 4) (i - 0) t)
def s5Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 5 0x23e (i - 0)
def s5Tags := dagTraceTags s5Mask 21 (dagTagBases s5StockWords 0xf113af7ec5b3b83c1856a 0xefbbbd44d49df97fd9772 21) 6 s5Data
def s5States := dagTrace s5Mask s5StockWords 6 s5Data
def s5Active : Nat → Nat := fun i => unpack 0xf 3 i
def s5Check := dagGuidedNode s5Mask s5Goal 2 s5Chart s5Cuts s5States s5Links s5Active s5Sample s5Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Roots : dagCheckRoots s5Mask s5Goal s5Chart (dagKnownCloses s5Goal s5Cuts) s5Witnesses (dagRef 2 s5States #[] (dagActualLinks s5Links) 0) s5StockWords 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Block0 : treeBlock 0 2 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Blocks : treeBlock 0 2 s5Check = true := s5Block0
theorem s5Known : Known s5Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s4Stock) s2Stock) s0Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5StockWords s5Goal 7 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s5Known _ s5Roots s5Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s5StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s6Mask : Nat := 0xff00ff00000000
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [0, 1, 2, 4]
def s6Fact : Nat × List Nat × Nat × Nat := (s6Mask, s6StockWords, 6, s6Goal)
def s6Witnesses := unpackWitnesses s6StockWords [24625, 280614, 542752, 805429]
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

def s7Mask : Nat := 0xaa000000aa
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [1, 2, 5]
def s7Fact : Nat × List Nat × Nat × Nat := (s7Mask, s7StockWords, 4, s7Goal)
def s7Witnesses := unpackWitnesses s7StockWords [1537, 264705, 525859]
def s7Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([(0x2, 7), (0x8, 9), (0x20, 19), (0x80, 21)], [(0x200000000, 23), (0x800000000, 21), (0x2000000000, 11), (0x8000000000, 9)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7StockWords s7Goal 4 :=
  dagShiftLower (width := 64) s7Move s3Stock (by decide +kernel)

def s8Mask : Nat := 0xff
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [0, 1, 2]
def s8Fact : Nat × List Nat × Nat × Nat := (s8Mask, s8StockWords, 4, s8Goal)
def s8Witnesses := unpackWitnesses s8StockWords [1538, 263681, 526336]
def s8Cuts : List (Nat × List Nat × Nat × Nat) := []
def s8Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s8Sample : Nat × Nat := (0xa06020000606038180802018080a01018040806, 9)
def s8Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x0 0x0 0x0 1 1 (fun i t =>
  (dagLookupFast 0x9 0x7 2 1 3 1 2 1) (i - 0) t)
def s8Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s8Tags := dagTraceTags s8Mask 9 (dagTagBases s8StockWords 0x6d4d56e 0x586f206 9) 3 s8Data
def s8States := dagTrace s8Mask s8StockWords 3 s8Data
def s8Active : Nat → Nat := fun i => unpack 0x0 1 i
def s8Check := dagGuidedNode s8Mask s8Goal 1 s8Chart s8Cuts s8States s8Links s8Active s8Sample s8Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Roots : dagCheckRoots s8Mask s8Goal s8Chart (dagKnownCloses s8Goal s8Cuts) s8Witnesses (dagRef 1 s8States #[] (dagActualLinks s8Links) 0) s8StockWords 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Block0 : treeBlock 0 1 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Blocks : treeBlock 0 1 s8Check = true := s8Block0
theorem s8Known : Known s8Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8StockWords s8Goal 4 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s8Known _ s8Roots s8Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s8StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s9Mask : Nat := 0xff000000ff
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [0, 1, 2, 5]
def s9Fact : Nat × List Nat × Nat × Nat := (s9Mask, s9StockWords, 6, s9Goal)
def s9Witnesses := unpackWitnesses s9StockWords [1538, 263681, 526336, 788003]
def s9Cuts : List (Nat × List Nat × Nat × Nat) := [s7Fact, s2Fact, s8Fact]
def s9Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s9Sample : Nat × Nat := (0x128984a23120800e260388c0a010201806060180848260188c06011289c4a21038180e27, 16)
def s9Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x43184 0x9c7185 0x0 1 1 (fun i t =>
  (dagLookupFast 0x31 0xaa20f 3 2 4 1 2 2) (i - 0) t)
def s9Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 5 0x1e (i - 0)
def s9Tags := dagTraceTags s9Mask 16 (dagTagBases s9StockWords 0xe04cfe4f19b3ddbf 0xf86d934bdbeb4c3d 16) 5 s9Data
def s9States := dagTrace s9Mask s9StockWords 5 s9Data
def s9Active : Nat → Nat := fun i => unpack 0x7 3 i
def s9Check := dagGuidedNode s9Mask s9Goal 1 s9Chart s9Cuts s9States s9Links s9Active s9Sample s9Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Roots : dagCheckRoots s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) s9Witnesses (dagRef 1 s9States #[] (dagActualLinks s9Links) 0) s9StockWords 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block0 : treeBlock 0 1 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Blocks : treeBlock 0 1 s9Check = true := s9Block0
theorem s9Known : Known s9Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s8Stock) s2Stock) s7Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 6 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s9Known _ s9Roots s9Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s9StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s10Mask : Nat := 0xff00ff00ff00ff
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [0, 1, 2, 4, 5]
def s10Fact : Nat × List Nat × Nat × Nat := (s10Mask, s10StockWords, 9, s10Goal)
def s10Witnesses := unpackWitnesses s10StockWords [1538, 263681, 526336, 794624, 1050147]
def s10Cuts : List (Nat × List Nat × Nat × Nat) := [s5Fact, s6Fact, s9Fact]
def s10Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s10Sample : Nat × Nat := (0x6c351b0cc6c27190dc6431180d44a261208428370a0982631090dc2235038980e23038080a270288408350200406001a0dc68271909848270b0982a27098dc2433028d40a06180984822120182e330b89c2a37080040e370208006061a0c42e350a8c42402080000802180884a311288c24060188c60200a0d464331908860310b0dc2806088c406021a0986c37098cc6c260200048200b0180a01088040e270b8dc4a271a0d40e06128d44a21018044826020182a35, 81)
def s10Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x53d652c7018700439e439e50435d651960196d651c701872043184404318410431843d6505130431843d6519600439e54d659965d6599629e58034184043418484339e404331840430187c70004318429e50430c701872184043118404319e50434d65196 0x184030df49a4dc71859c3092dc5043d450479c3030dc71a41879e5984011d45043dc7184 0xb452d15240444de2d05422d048e3190c4c04018080200 5 4 (fun i t =>
  (dagLookupFast 0x128a8a54121d5adc76072e113da92638899188de3c51b187b005c001 0x39ac364fe49c8d1dc0e891c4a36e05d405e70ae6b0a12d421eb416e3bb87128db717501798299ac26416c7a98ade11bb0d4c14e81f92c2b53e2a2acef51cb6371a6ce496010f020de22ac0418020585c82dcd9b1a2424602ac029c41266c5ac68d71bac364e647c807c58f2f19402a802928420046ab0d119013b31c12b0990f2a0b33bdc6c98b5912ed24d81a982f2852f09400aa1615a722464c38b8591856b58889fa9391a3e946467eb47728e251b5a2fa059689a80f50161429400870050b0ad3911f261c581c8c29441236450c615891afa35c50b0ad39123223e4c38846900b20124a1cad61528a83d4c6ca48119b282c4c159d611a1823d467798d9396832c444a802f28520094a0a3d631a1e33b0c7238db2168c2cc44a282c4056109c00a1004080001f 13 5 8 5 2 5) (i - 0) t)
def s10Data : Nat → Nat × Nat := fun i =>
  decodeNode 4 16 0xc38192c192cd32a1024b3151c38931410087031133c5009132a20352008101f0 (i - 0)
def s10Tags := dagTraceTags s10Mask 81 (dagTagBases s10StockWords 0x1fe000f038083970d41b4fcf807793c7d2ff79540f1e3fb737db962337dfdfe0dc2560caa0cd2e4c90045f906c7561a0321f79 0x1fffdcffb76e3bfaf47b5dcb8241c2a7086d30150db6e53fbad50123349f9dcb5e1fefea2dcdbe4e8dfb75ed787ce1ada61fb9 81) 8 s10Data
def s10States := dagTrace s10Mask s10StockWords 8 s10Data
def s10Active : Nat → Nat := fun i => unpack 0xfef7df75fbff 3 i
def s10Check := dagGuidedNode s10Mask s10Goal 16 s10Chart s10Cuts s10States s10Links s10Active s10Sample s10Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Roots : dagCheckRoots s10Mask s10Goal s10Chart (dagKnownCloses s10Goal s10Cuts) s10Witnesses (dagRef 16 s10States #[] (dagActualLinks s10Links) 0) s10StockWords 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block0 : treeBlock 0 16 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Blocks : treeBlock 0 16 s10Check = true := s10Block0
theorem s10Known : Known s10Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s9Stock) s6Stock) s5Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 9 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s10Known _ s10Roots s10Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s10StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s11Mask : Nat := 0xf0f0f0f000000000
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [0, 1, 3, 4]
def s11Fact : Nat × List Nat × Nat × Nat := (s11Mask, s11StockWords, 6, s11Goal)
def s11Witnesses := unpackWitnesses s11StockWords [26677, 280614, 551998, 805429]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 6 := by
  apply essentialLift (witnesses := s11Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel

def s12Mask : Nat := 0xf0f0
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [0, 1, 3]
def s12Fact : Nat × List Nat × Nat × Nat := (s12Mask, s12StockWords, 4, s12Goal)
def s12Witnesses := unpackWitnesses s12StockWords [3590, 264198, 527887]
def s12Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([(0x5050, 0), (0xa0a0, 15)], [])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12StockWords s12Goal 4 :=
  dagShiftLower (width := 64) s12Move s1Stock (by decide +kernel)

def s13Mask : Nat := 0xf0f0f0f0
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [0, 1, 3, 4]
def s13Fact : Nat × List Nat × Nat × Nat := (s13Mask, s13StockWords, 5, s13Goal)
def s13Witnesses := unpackWitnesses s13StockWords [3590, 264198, 527887, 797702]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13StockWords s13Goal 5 := by
  apply essentialLift (witnesses := s13Witnesses) (cut := s12Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s12StockWords) (by decide +kernel)
  · exact s12Stock
  · decide +kernel

def s14Mask : Nat := 0xf0f0f0f0f0f0f0f0
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14StockWords : List Nat := projectDAGStock s14Mask sBase [0, 1, 3, 4, 5]
def s14Fact : Nat × List Nat × Nat × Nat := (s14Mask, s14StockWords, 9, s14Goal)
def s14Witnesses := unpackWitnesses s14StockWords [3590, 264198, 527887, 797702, 1052199]
def s14Cuts : List (Nat × List Nat × Nat × Nat) := [s5Fact, s11Fact, s13Fact]
def s14Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s14Sample : Nat × Nat := (0x782e1e0786c2e1b078683e168b85a061283c38060b8d42c260a8782a0f060f41835038980e1f0383808351e0d4582616038383d038dc380f0b09c4a2f0e0d41a0f060185a270e8785a350e83c2e271a0d45a0f0b83c2c370a87c2e1e1b09c48260e8d42a351e0f8381e020184a350b0184a271e0f46c3e1b0982c1e0389c6c370383c0e06168f43a1f160b82e37060383a3d168bc2e1f, 67)
def s14Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x1196d655d651962d741870996d655d659964d659960df61871187d740196d650187d743d651963d659961d741870d741874d65196 0x3c71b67d7df6f453c7bc71b6f961a4bc71a4f871a47c71a4bc7196fc7194f4d3c7fc71a4fc71857961a5ba4d55f961a5f96187bc7184fc7184f96184 0x27d205b45216997ca259283301586843110442000 4 5 (fun i t =>
  (dagLookupFast 0x11ac7e7bd11adeb7049924051848c04602208f4e5b0216093c062001 0x2c59e2b0893d125cc479886b47780e2d1b5a2eb42f38571584c96990f6a0ac3b4c3bbc7130da6174426b03d305e60a96132c1502c29394c6c90016c1206c54c69961127224a427c88e90118d224032805500520084009c161129a043d88280ed61bef36925b24a5112ac21dc22802f2852009400b39676ac484f9097211c2234843907fa88d50eec1c5436a85f50b2a135417ac2b48007380ac4248839106060ab1210671b482b9023242a6804c8290f7a1ea0ba415c90b6116842c2445828308da095c120823f242a0004c8290c72d62524c146828b247238b2812401d0c2a10067584aa6810f21ea03b4e6f98d9296a529864b0c85005e50a401280147ac6253c28784ec51ce3371c6d88b711483250442302c5856109c20b8004080001f 13 5 8 5 2 5) (i - 0) t)
def s14Data : Nat → Nat × Nat := fun i =>
  decodeNode 4 16 0xc38192c1028d3151314103110289c38402860106c38503c402b10271008101f0 (i - 0)
def s14Tags := dagTraceTags s14Mask 67 (dagTagBases s14StockWords 0x7f800e114c325e4a2f8f812d177de5e8ab8d0c3d3f902c203b8c18705009b013f8883ace095f6cc50bd7 0x56339db9593e5ecb65856b311939e9a9abfa398d529b0c34bbffee737bdbf9dbfbd80a759fd7fac58ed7 67) 8 s14Data
def s14States := dagTrace s14Mask s14StockWords 8 s14Data
def s14Active : Nat → Nat := fun i => unpack 0x6cf742005fdb 3 i
def s14Check := dagGuidedNode s14Mask s14Goal 16 s14Chart s14Cuts s14States s14Links s14Active s14Sample s14Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Roots : dagCheckRoots s14Mask s14Goal s14Chart (dagKnownCloses s14Goal s14Cuts) s14Witnesses (dagRef 16 s14States #[] (dagActualLinks s14Links) 0) s14StockWords 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block0 : treeBlock 0 16 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Blocks : treeBlock 0 16 s14Check = true := s14Block0
theorem s14Known : Known s14Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s13Stock) s11Stock) s5Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14StockWords s14Goal 9 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s14Known _ s14Roots s14Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s14StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s15Mask : Nat := 0xaa00aa00
abbrev s15Goal : Nat := sGoal &&& s15Mask
abbrev s15StockWords : List Nat := projectDAGStock s15Mask sBase [1, 2, 4]
def s15Fact : Nat × List Nat × Nat × Nat := (s15Mask, s15StockWords, 5, s15Goal)
def s15Witnesses := unpackWitnesses s15StockWords [5641, 267791, 537097]
def s15Cuts : List (Nat × List Nat × Nat × Nat) := []
def s15Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s15Sample : Nat × Nat := (0x3a0f0d83c1a090c8241a0f058243a1f0583c361f, 9)
def s15Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x23cb24d03cd24b024d3cb17cb24d13cb24d 0x0 0x0 3 1 (fun i t =>
  (dagLookupFast 0xd1 0x671794c54a40007 4 3 5 3 2 3) (i - 0) t)
def s15Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s15Tags := dagTraceTags s15Mask 9 (dagTagBases s15StockWords 0x696a88b 0x172f97 9) 4 s15Data
def s15States := dagTrace s15Mask s15StockWords 4 s15Data
def s15Active : Nat → Nat := fun i => unpack 0x0 1 i
def s15Check := dagGuidedNode s15Mask s15Goal 1 s15Chart s15Cuts s15States s15Links s15Active s15Sample s15Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Roots : dagCheckRoots s15Mask s15Goal s15Chart (dagKnownCloses s15Goal s15Cuts) s15Witnesses (dagRef 1 s15States #[] (dagActualLinks s15Links) 0) s15StockWords 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block0 : treeBlock 0 1 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Blocks : treeBlock 0 1 s15Check = true := s15Block0
theorem s15Known : Known s15Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : Lower s15Mask s15StockWords s15Goal 5 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s15Known _ s15Roots s15Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s15StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s16Mask : Nat := 0xaa000000aa00
abbrev s16Goal : Nat := sGoal &&& s16Mask
abbrev s16StockWords : List Nat := projectDAGStock s16Mask sBase [1, 2, 5]
def s16Fact : Nat × List Nat × Nat × Nat := (s16Mask, s16StockWords, 5, s16Goal)
def s16Witnesses := unpackWitnesses s16StockWords [5641, 267791, 529963]
def s16Cuts : List (Nat × List Nat × Nat × Nat) := []
def s16Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s16Sample : Nat × Nat := (0x5a2b1683c1a29058245a2f0683c5a29058ac160f, 9)
def s16Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x3cd24b024d3cb23cb24d13cb24d 0x0 0x0 2 1 (fun i t =>
  (dagLookupFast 0xd1 0x178f956b290007 4 3 5 2 2 3) (i - 0) t)
def s16Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s16Tags := dagTraceTags s16Mask 9 (dagTagBases s16StockWords 0x653b823 0x559339b 9) 4 s16Data
def s16States := dagTrace s16Mask s16StockWords 4 s16Data
def s16Active : Nat → Nat := fun i => unpack 0x0 1 i
def s16Check := dagGuidedNode s16Mask s16Goal 1 s16Chart s16Cuts s16States s16Links s16Active s16Sample s16Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Roots : dagCheckRoots s16Mask s16Goal s16Chart (dagKnownCloses s16Goal s16Cuts) s16Witnesses (dagRef 1 s16States #[] (dagActualLinks s16Links) 0) s16StockWords 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block0 : treeBlock 0 1 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Blocks : treeBlock 0 1 s16Check = true := s16Block0
theorem s16Known : Known s16Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Stock : Lower s16Mask s16StockWords s16Goal 5 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s16Known _ s16Roots s16Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s16StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s17Mask : Nat := 0x2200220022002200
abbrev s17Goal : Nat := sGoal &&& s17Mask
abbrev s17StockWords : List Nat := projectDAGStock s17Mask sBase [2, 4, 5]
def s17Fact : Nat × List Nat × Nat × Nat := (s17Mask, s17StockWords, 4, s17Goal)
def s17Witnesses := unpackWitnesses s17StockWords [6665, 274953, 537145]
def s17Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([(0x2000, 11)], [(0x200000000000000, 43), (0x2000020000000000, 31), (0x200000000000, 19), (0x2000000, 13), (0x20000200, 1)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Stock : Lower s17Mask s17StockWords s17Goal 4 :=
  dagShiftLower (width := 64) s17Move s3Stock (by decide +kernel)

def s18Mask : Nat := 0xaa00aa00aa00aa00
abbrev s18Goal : Nat := sGoal &&& s18Mask
abbrev s18StockWords : List Nat := projectDAGStock s18Mask sBase [1, 2, 4, 5]
def s18Fact : Nat × List Nat × Nat × Nat := (s18Mask, s18StockWords, 7, s18Goal)
def s18Witnesses := unpackWitnesses s18StockWords [5641, 267791, 537097, 792107]
def s18Cuts : List (Nat × List Nat × Nat × Nat) := [s15Fact, s16Fact, s17Fact]
def s18Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s18Sample : Nat × Nat := (0x1683c362b0d83c16090e8e45a2f0d8ec3a1f0e83c5a3d0e8f4361f0c8245a29058ac160f, 16)
def s18Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x27cb24d024d7cb13cd24b024d3cb3f6d25913cb24d 0xecb24df4d24b 0xa0 3 1 (fun i t =>
  (dagLookupFast 0x32341 0x6f18a0c56bca929c000f 6 3 5 3 2 3) (i - 0) t)
def s18Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 6 0xede (i - 0)
def s18Tags := dagTraceTags s18Mask 16 (dagTagBases s18StockWords 0x84446bb88de47213 0x4e660b70a5f1e793 16) 6 s18Data
def s18States := dagTrace s18Mask s18StockWords 6 s18Data
def s18Active : Nat → Nat := fun i => unpack 0x2f 3 i
def s18Check := dagGuidedNode s18Mask s18Goal 2 s18Chart s18Cuts s18States s18Links s18Active s18Sample s18Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Roots : dagCheckRoots s18Mask s18Goal s18Chart (dagKnownCloses s18Goal s18Cuts) s18Witnesses (dagRef 2 s18States #[] (dagActualLinks s18Links) 0) s18StockWords 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block0 : treeBlock 0 2 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Blocks : treeBlock 0 2 s18Check = true := s18Block0
theorem s18Known : Known s18Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s17Stock) s16Stock) s15Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Stock : Lower s18Mask s18StockWords s18Goal 7 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s18Known _ s18Roots s18Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s18StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s19Mask : Nat := 0xff00
abbrev s19Goal : Nat := sGoal &&& s19Mask
abbrev s19StockWords : List Nat := projectDAGStock s19Mask sBase [0, 1, 2]
def s19Fact : Nat × List Nat × Nat × Nat := (s19Mask, s19StockWords, 5, s19Goal)
def s19Witnesses := unpackWitnesses s19StockWords [5642, 267785, 529935]
def s19Cuts : List (Nat × List Nat × Nat × Nat) := []
def s19Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s19Sample : Nat × Nat := (0x1a0e06824180805838160906038160a0683c160f, 9)
def s19Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x20c3cb13cb24c23cb20c 0x0 0x0 2 1 (fun i t =>
  (dagLookupFast 0xd1 0x1b8b2452110007 4 3 5 2 2 3) (i - 0) t)
def s19Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s19Tags := dagTraceTags s19Mask 9 (dagTagBases s19StockWords 0x7286bb7 0x4ae5e93 9) 4 s19Data
def s19States := dagTrace s19Mask s19StockWords 4 s19Data
def s19Active : Nat → Nat := fun i => unpack 0x0 1 i
def s19Check := dagGuidedNode s19Mask s19Goal 1 s19Chart s19Cuts s19States s19Links s19Active s19Sample s19Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Roots : dagCheckRoots s19Mask s19Goal s19Chart (dagKnownCloses s19Goal s19Cuts) s19Witnesses (dagRef 1 s19States #[] (dagActualLinks s19Links) 0) s19StockWords 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Block0 : treeBlock 0 1 s19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Blocks : treeBlock 0 1 s19Check = true := s19Block0
theorem s19Known : Known s19Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Stock : Lower s19Mask s19StockWords s19Goal 5 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s19Known _ s19Roots s19Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s19StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s20Mask : Nat := 0xff00ff00
abbrev s20Goal : Nat := sGoal &&& s20Mask
abbrev s20StockWords : List Nat := projectDAGStock s20Mask sBase [0, 1, 2, 4]
def s20Fact : Nat × List Nat × Nat × Nat := (s20Mask, s20StockWords, 6, s20Goal)
def s20Witnesses := unpackWitnesses s20StockWords [5642, 267785, 529935, 798728]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Stock : Lower s20Mask s20StockWords s20Goal 6 := by
  apply essentialLift (witnesses := s20Witnesses) (cut := s19Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s19StockWords) (by decide +kernel)
  · exact s19Stock
  · decide +kernel

def s21Mask : Nat := 0xff000000ff00
abbrev s21Goal : Nat := sGoal &&& s21Mask
abbrev s21StockWords : List Nat := projectDAGStock s21Mask sBase [0, 1, 2, 5]
def s21Fact : Nat × List Nat × Nat × Nat := (s21Mask, s21StockWords, 6, s21Goal)
def s21Witnesses := unpackWitnesses s21StockWords [5642, 267785, 529935, 792107]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Stock : Lower s21Mask s21StockWords s21Goal 6 := by
  apply essentialLift (witnesses := s21Witnesses) (cut := s19Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s19StockWords) (by decide +kernel)
  · exact s19Stock
  · decide +kernel

def s22Mask : Nat := 0xff00ff00ff00ff00
abbrev s22Goal : Nat := sGoal &&& s22Mask
abbrev s22StockWords : List Nat := projectDAGStock s22Mask sBase [0, 1, 2, 4, 5]
def s22Fact : Nat × List Nat × Nat × Nat := (s22Mask, s22StockWords, 9, s22Goal)
def s22Witnesses := unpackWitnesses s22StockWords [5642, 267785, 529935, 798728, 1054251]
def s22Cuts : List (Nat × List Nat × Nat × Nat) := [s18Fact, s20Fact, s21Fact]
def s22Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s22Sample : Nat × Nat := (0x1e0385a0e0e838360e0c0241a29058a8160e0d0ec341e058ec161f1e07874391d0b8702a168b85a2b160b8381e0c87c78391e0b8741e1c0a05a390d02858280d8e41a0f068243a1e0d87870390e8e4362b1d0ac32390e83c783e1683c743e05824360f058ac160f0c8245a2f1d0a8783d168a4160a0e87c5a3d0e8f4743b0d8ec361f, 58)
def s22Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x379a24d338c24b138c24b120c3cb238c24b0f5c28b0f6c28b179c24b27dba2c23ac24b024b3ac339a24d024d39a239a24d5f6d29a029af6d3f6d29a0e7828b1bac24b279a24d43cb20c33cb20c024b38c124b38c020c3cb23cb20c4f6d29a 0x3cb238ef8a2cacb21c7dbefabcb29ae5820c 0xa69777452502 5 3 (fun i t =>
  (dagLookupFast 0x502664f2098843fa5d16d2b6332c2d44e8ac3c49c10d08490195872c05a001 0x65586cae953dc9be436586ab0c530ee21c4b04e1bd2b5a1674ac6887108565586cae953dc9be336566aacc530ee11c6d04e1dd933a063548ad8d9b0e240a6d04e201b2c2a457482a4adb0e29154814e609b3c386072b0d959c1f2033405e8c71009200ec8b0895d127b63fc66c88d5b12a21dc038804d007b54d4a6c887150b210a420096090bbb26f50d6857052d2a4d4a6c887150b210a4ab094e5a19a21c522c84290802582430085ed2ac2a4d669284e841c29334438a4590852c8264f0ad6152b20364038805900aa00a62b0c4d988e300a5eb0bcd970e2d0a5904a9c143420670accad614ab294e4e8c81142222036406880cd00e200a4d0485c10b02658429c84f911b203440608091010625842ae913d09fe136486a849518ee01c4026803c8ac10571c9e251c79b0d350e5a307458e061b062e082c085001f 13 5 8 5 2 5) (i - 0) t)
def s22Data : Nat → Nat × Nat := fun i =>
  decodeNode 4 16 0xc381937192c1637162b16211620103ca3371030832b131f13404334431b13151314101f0 (i - 0)
def s22Tags := dagTraceTags s22Mask 58 (dagTagBases s22StockWords 0x3003f9f41270794b8cf1fa9ff52cbf9023d95c8e05b813f60128987c91ddcc3213edafcfb 0x1a9f9b61f5279e00fc1d49e5404ffc56aec160f5539f3fbfb259bdd99c32d13139fafdbf 58) 8 s22Data
def s22States := dagTrace s22Mask s22StockWords 8 s22Data
def s22Active : Nat → Nat := fun i => unpack 0x3ffffefdfc9fff 3 i
def s22Check := dagGuidedNode s22Mask s22Goal 18 s22Chart s22Cuts s22States s22Links s22Active s22Sample s22Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Roots : dagCheckRoots s22Mask s22Goal s22Chart (dagKnownCloses s22Goal s22Cuts) s22Witnesses (dagRef 18 s22States #[] (dagActualLinks s22Links) 0) s22StockWords 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block0 : treeBlock 0 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block16 : treeBlock 16 2 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Blocks : treeBlock 0 18 s22Check = true := (@treeBlock_merge 0 16 2 s22Check s22Block0 s22Block16)
theorem s22Known : Known s22Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s21Stock) s20Stock) s18Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Stock : Lower s22Mask s22StockWords s22Goal 9 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s22Known _ s22Roots s22Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s22StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s23Mask : Nat := 0x55555555
abbrev s23Goal : Nat := sGoal &&& s23Mask
abbrev s23StockWords : List Nat := projectDAGStock s23Mask sBase [1, 2, 3, 4]
def s23Fact : Nat × List Nat × Nat × Nat := (s23Mask, s23StockWords, 6, s23Goal)
def s23Witnesses := unpackWitnesses s23StockWords [2054, 264192, 535582, 794624]
def s23Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact, s3Fact]
def s23Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s23Sample : Nat × Nat := (0x380e0d03830080b03808000e078340a060381808020182c060d0782c1e, 13)
def s23Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x279a20c179a20c 0x0 0x0 1 1 (fun i t =>
  (dagLookupFast 0xc1 0xf658335000f 4 3 6 1 2 3) (i - 0) t)
def s23Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 5 0x1e (i - 0)
def s23Tags := dagTraceTags s23Mask 13 (dagTagBases s23StockWords 0xf63f3ca77aa47 0x41fbcf55faef 13) 5 s23Data
def s23States := dagTrace s23Mask s23StockWords 5 s23Data
def s23Active : Nat → Nat := fun i => unpack 0x3 2 i
def s23Check := dagGuidedNode s23Mask s23Goal 1 s23Chart s23Cuts s23States s23Links s23Active s23Sample s23Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Roots : dagCheckRoots s23Mask s23Goal s23Chart (dagKnownCloses s23Goal s23Cuts) s23Witnesses (dagRef 1 s23States #[] (dagActualLinks s23Links) 0) s23StockWords 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Block0 : treeBlock 0 1 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Blocks : treeBlock 0 1 s23Check = true := s23Block0
theorem s23Known : Known s23Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s3Stock) s1Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Stock : Lower s23Mask s23StockWords s23Goal 6 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s23Known _ s23Roots s23Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s23StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s24Mask : Nat := 0x5555555500000000
abbrev s24Goal : Nat := sGoal &&& s24Mask
abbrev s24StockWords : List Nat := projectDAGStock s24Mask sBase [1, 2, 3, 4]
def s24Fact : Nat × List Nat × Nat × Nat := (s24Mask, s24StockWords, 6, s24Goal)
def s24Witnesses := unpackWitnesses s24StockWords [18470, 280608, 551998, 811040]
def s24Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([], [(0x5555555500000000, 32)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Stock : Lower s24Mask s24StockWords s24Goal 6 :=
  dagShiftLower (width := 64) s24Move s23Stock (by decide +kernel)

def s25Mask : Nat := 0xffffffff00000000
abbrev s25Goal : Nat := sGoal &&& s25Mask
abbrev s25StockWords : List Nat := projectDAGStock s25Mask sBase [0, 1, 2, 3, 4]
def s25Fact : Nat × List Nat × Nat × Nat := (s25Mask, s25StockWords, 9, s25Goal)
def s25Witnesses := unpackWitnesses s25StockWords [24625, 280614, 542752, 814142, 1067573]
def s25Cuts : List (Nat × List Nat × Nat × Nat) := [s6Fact, s24Fact, s11Fact]
def s25Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s25Sample : Nat × Nat := (0x1d0e4703d1c0c4683d180a0583e160a84a39128ac48221e0e4742e1c0a8682e190a86426168845839128b848211e098742b1d08c68311a0986423180c45835120a078311289848351c0f85a35160a458261b0d46c2e1b09c5a2b1e0b87422180805a391a0f84a31190f84a291288c583d128f46c331e0d45a2e1c0e45a271c0a07433190886835190cc48201d0a85828128bc48261e0f46c261e0f8743e1d0ec5a29128d45a3d128846c3e160b86c371289c5a2f, 80)
def s25Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x5f6da380a38f6d0838f6d1830f6d1a6dfba4fbaa6d0830d6d2fb2a6d3f6d8305d6d8300a6dfba4f6d8383fbaa6d0830f6d4d6d8304f6d8304f6da382fbaa6d5f6d830 0xfe48309e4838fe5870fe4838be5d74cf082cef082cff49acdf69acd74fbae70824f74fbabe4838be4832f7cfb6df69adef0825ff69adff69a5be4830ef0824ff69acf7cfbaba4830fbcf6dfb69adfb69a5ff69a4 0x7c10cd1667b96a4b0de5a8e81714c498da3294a490e2380d06505865a14628505304e330c0328c851106310c230840200400 5 5 (fun i t =>
  (dagLookupFast 0xb81ad46aeb6b24a72e69a8fd620f7fc5fc177bddc1758dd607391b8b65c57705d817605b154b14ea130546acef63154c022d94970221c61414202f100d8001 0x45364b204a1c4a164a0a4a00453641204a1c4a164a0a4a005058413a4730432f222e4728432721264723471c4716470a47001750433c102e4306465841529b4941454636152f46274123481c0f16410a517f467ce67a8873466f456b46674664d4624d5814514d494645523e463d203c4e360e301f20461c4612400e460a460846071e06e558e051454fe0494547ce45513fe73de3364531dd308821451dd91c451b4d134f0fc80a4d09d40746014659e658864b41474943413fd33acb23e21c4917dc16490bd80a4909c7004d59e5589353464f404b4647d242e43ae1364031db30db20401dd71c401bdb0ec60a433c8882867c995f895c9358404e86498641803d191c411940154011850a81004a2298384a2e4a148f621738162215061459e05880474043803f073aca11400bc90a4009c4004e59e3584257e252484f404b4847d142e1364035df2f402dcc2b401dd61c401bc40a4d59e0588653464fde4e404b463fd03adf364031cb30401d0c1c4013cb07c5004c7a8e62473c101e0f060e59dd584257dc5280474043803f063adb36402dcb274025ca23400bda0a4009c400455846424a3e4336432043194311430a45364b204a1c4a0a4a0045584152413a4330432f0b2e4323431c4316430a43004582497c4170406c46644360465c40584051404e40490c484045403e403d0a3c4036403040204019400a40084659d9584257d852854b4147cf42433f463bd736c92f402dc92b4025d523d61c400fc90e020a400940018f58850a8e588a528c368a278d0a4659d4584157d352894b41474643d236072f412dd027d11c89170616460bcf0a4558473a433643304320431c430e4659ce5842574153cd52804b41474043403704364031ca2f402d4029cb27cc1c4017ca16400bc90a4558445241424336432f4323431c430e4659c8584257c752814b41474043c33ac636c42f402dc527c41c4017c416400b020a1d591c58c2571b52184bc147c043c13f053a1a36132fc02d1127c0250323121cc0170d16090b080ac0090100001f 14 5 8 6 2 5) (i - 0) t)
def s25Data : Nat → Nat × Nat := fun i =>
  decodeNode 6 18 0x18921324840d1e02678041ec39070e01932064b01620658cc1030540a15010570e5462505880132504090f0103f0e4e31a058c0a6242c0d0a31504c50162518c686032064b0402904c5020080407c0 (i - 0)
def s25Tags := dagTraceTags s25Mask 80 (dagTagBases s25StockWords 0xf83f0fe48eea1afa3e14e638ce14f1d04fc32f4917e4f99f7f9dfd15f9ff801306400e42106a16140180a0024115a50081e3 0xf5204135c81e7a582ed4dfbe6408a59b6683af5954152893de8a6d10fcdf06df2ec297ca956ade1ff1a0d7756b15fb58a3e7 80) 8 s25Data
def s25States := dagTrace s25Mask s25StockWords 8 s25Data
def s25Active : Nat → Nat := fun i => unpack 0x10bffc7005ff813927ffbbcff 3 i
def s25Check := dagGuidedNode s25Mask s25Goal 35 s25Chart s25Cuts s25States s25Links s25Active s25Sample s25Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Roots : dagCheckRoots s25Mask s25Goal s25Chart (dagKnownCloses s25Goal s25Cuts) s25Witnesses (dagRef 35 s25States #[] (dagActualLinks s25Links) 0) s25StockWords 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Block0 : treeBlock 0 16 s25Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Block16 : treeBlock 16 16 s25Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Block32 : treeBlock 32 3 s25Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Blocks : treeBlock 0 35 s25Check = true := (@treeBlock_merge 0 16 19 s25Check s25Block0 (@treeBlock_merge 16 16 3 s25Check s25Block16 s25Block32))
theorem s25Known : Known s25Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s11Stock) s24Stock) s6Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Stock : Lower s25Mask s25StockWords s25Goal 9 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s25Known _ s25Roots s25Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s25StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s26Mask : Nat := 0xaaaa
abbrev s26Goal : Nat := sGoal &&& s26Mask
abbrev s26StockWords : List Nat := projectDAGStock s26Mask sBase [1, 2, 3]
def s26Fact : Nat × List Nat × Nat × Nat := (s26Mask, s26StockWords, 5, s26Goal)
def s26Witnesses := unpackWitnesses s26StockWords [1537, 264705, 527887]
def s26Cuts : List (Nat × List Nat × Nat × Nat) := []
def s26Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s26Sample : Nat × Nat := (0x1a090683c16090280406010583c0e0f, 7)
def s26Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x23cb04503cd24b00453cb23cb24513cb045 0x0 0x0 3 1 (fun i t =>
  (dagLookupFast 0xd1 0x671754b54a40007 4 3 5 3 2 3) (i - 0) t)
def s26Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s26Tags := dagTraceTags s26Mask 7 (dagTagBases s26StockWords 0x1cb497 0x1cd1a3 7) 4 s26Data
def s26States := dagTrace s26Mask s26StockWords 4 s26Data
def s26Active : Nat → Nat := fun i => unpack 0x0 1 i
def s26Check := dagGuidedNode s26Mask s26Goal 1 s26Chart s26Cuts s26States s26Links s26Active s26Sample s26Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Roots : dagCheckRoots s26Mask s26Goal s26Chart (dagKnownCloses s26Goal s26Cuts) s26Witnesses (dagRef 1 s26States #[] (dagActualLinks s26Links) 0) s26StockWords 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Block0 : treeBlock 0 1 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Blocks : treeBlock 0 1 s26Check = true := s26Block0
theorem s26Known : Known s26Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Stock : Lower s26Mask s26StockWords s26Goal 5 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s26Known _ s26Roots s26Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s26StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s27Mask : Nat := 0xffff
abbrev s27Goal : Nat := sGoal &&& s27Mask
abbrev s27StockWords : List Nat := projectDAGStock s27Mask sBase [0, 1, 2, 3]
def s27Fact : Nat × List Nat × Nat × Nat := (s27Mask, s27StockWords, 7, s27Goal)
def s27Witnesses := unpackWitnesses s27StockWords [1538, 263681, 526336, 790031]
def s27Cuts : List (Nat × List Nat × Nat × Nat) := [s26Fact, s19Fact, s12Fact]
def s27Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s27Sample : Nat × Nat := (0x6838180f06024160e028240e0e0283c1808060380a01018041a090583c160a0683c1609038180e0f, 18)
def s27Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x243184104318411842432184043218424333cb04523cb045 0x3c718c3c71843c7185 0x62e40 3 2 (fun i t =>
  (dagLookupFast 0x108781 0x1d7b5cddf99f4e45749612b0200f 7 3 6 3 2 3) (i - 0) t)
def s27Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 11 0x31481e (i - 0)
def s27Tags := dagTraceTags s27Mask 18 (dagTagBases s27StockWords 0xf19f3bf4b142de79ff 0xff9f75a2bd68eda9ed 18) 6 s27Data
def s27States := dagTrace s27Mask s27StockWords 6 s27Data
def s27Active : Nat → Nat := fun i => unpack 0x1f 3 i
def s27Check := dagGuidedNode s27Mask s27Goal 2 s27Chart s27Cuts s27States s27Links s27Active s27Sample s27Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Roots : dagCheckRoots s27Mask s27Goal s27Chart (dagKnownCloses s27Goal s27Cuts) s27Witnesses (dagRef 2 s27States #[] (dagActualLinks s27Links) 0) s27StockWords 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block0 : treeBlock 0 2 s27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Blocks : treeBlock 0 2 s27Check = true := s27Block0
theorem s27Known : Known s27Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s12Stock) s19Stock) s26Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Stock : Lower s27Mask s27StockWords s27Goal 7 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s27Known _ s27Roots s27Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s27StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s28Mask : Nat := 0xaaaaaaaa
abbrev s28Goal : Nat := sGoal &&& s28Mask
abbrev s28StockWords : List Nat := projectDAGStock s28Mask sBase [1, 2, 3, 4]
def s28Fact : Nat × List Nat × Nat × Nat := (s28Mask, s28StockWords, 6, s28Goal)
def s28Witnesses := unpackWitnesses s28StockWords [1537, 264705, 527887, 795137]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Stock : Lower s28Mask s28StockWords s28Goal 6 := by
  apply essentialLift (witnesses := s28Witnesses) (cut := s26Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s26StockWords) (by decide +kernel)
  · exact s26Stock
  · decide +kernel

def s29Mask : Nat := 0xaaaa0000aaaa
abbrev s29Goal : Nat := sGoal &&& s29Mask
abbrev s29StockWords : List Nat := projectDAGStock s29Mask sBase [1, 2, 3, 5]
def s29Fact : Nat × List Nat × Nat × Nat := (s29Mask, s29StockWords, 6, s29Goal)
def s29Witnesses := unpackWitnesses s29StockWords [1537, 264705, 527887, 788003]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Stock : Lower s29Mask s29StockWords s29Goal 6 := by
  apply essentialLift (witnesses := s29Witnesses) (cut := s26Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s26StockWords) (by decide +kernel)
  · exact s26Stock
  · decide +kernel

def s30Mask : Nat := 0xffffffffffffffff
abbrev s30Goal : Nat := sGoal &&& s30Mask
abbrev s30StockWords : List Nat := projectDAGStock s30Mask sBase [0, 1, 2, 3, 4, 5]
def s30Fact : Nat × List Nat × Nat × Nat := (s30Mask, s30StockWords, 12, s30Goal)
def s30Witnesses := unpackWitnesses s30StockWords [1538, 263681, 526336, 790031, 1056768, 1312291]
def s30Cuts : List (Nat × List Nat × Nat × Nat) := [s10Fact, s14Fact, s22Fact, s25Fact, s27Fact, s5Fact, s18Fact, s28Fact, s20Fact, s29Fact, s21Fact]
def s30Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 3, 7, 37, 45, 54, 58, 4, 12, 13, 17, 22, 1, 6, 9, 15, 30, 31, 53, 61, 62, 0, 2, 8], rfl⟩
def s30Sample : Nat × Nat := (0x88841835060bc702b1b08c683d16020343e0c8ec2c3e0b03c2c020a07c261e0902820310808018290209874221c0c46827180f860210e0f836230c8f426370603c16291b0186431180d4583e1208848060d0cc342a0d07c263b1e0fc5a3f160bc3229080201a1f060780a3d0281808351c0f86c22190a830280b0cc241e0602460280e0e4320106028582a0d0382c270b0382a3d088d4163b020080801028bc3a310c02826230282470290208006000c8c42806058a80808180882631160f4482e0e07c301e060a0741e190985a21120a0243303808781e1d0b84a0f0b0982406058086c2e1209c74390289c68311609848350d8c42c1f0283c580e0d8e4060a160a4160e1c0a86423120846c350a8781a29060180a35028846c331288c2a0f038dc06061b078183d0e0d42001068f4380e0387c5a27128f4161f0389874330182416011683824020c024643e0882416081e0b8281e0a8c41a2f0887c0e0e168b85a2b0c0e478390e8e4362b1a098343b0c87c78351683c0e23128c428350183c20000b8d45a350d8785a390683c683e0588c3a1e0b8cc4a29180c42e270e03c742b190882c370d83c2e0f1808006230e8d44a2f0e0f43633088c430080b8787039190cc340a020006c271c0a006020d0781808068243a0f0a87c261f0e0784820020183239120980a01160a0743e1a0d426331e0f82c0605824742a0b0784a27160b8180e018042201058ac32091d0ec5a2f05828783d0583c6c261b0f83a1f0a8d40e270d8ec6c37128d45a29038184a210b8dc361f0383c5a3d0e8f42e1f, 256)
def s30Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x479c24b30453cb179ca4b279ca4b18453cb0a453cb4f4d0924f4d090279c243179c243124b79c5f6529a029af654f6529a31848430c70a4b379aa4d379a24c479aa4d22453cb3184a436184a431a453cb27c300413c3044000b3c512453cb125bd650c7024b0df624b0df6187319424b219424b02453c723c7245324318418431840a4318427cd01243c724533c724543c7204379224d479220c279224d4d653d9228424323842431384243178c24b179424b2384043238404b23cc20b1c7028b10043c322433843d6525b2c7028b024b79c3c7028b37db86519e524b63cb045518404343cb845379c24b5f65a9a5f4d09243cba4561842435f4d09063cb245524318453c30044d65a9a279c24b39e524b43c300447db86529e524b0a0b3cc004b7c56d65a190259d65004bf855d65a990df628b37db24d278c24b1cf228b1c7228b27dd24b17dd24b0c7228b579aa0c279a20c33cb20423cb00443cb20443cb80443cb0040cf228b33cd24b39e5243124b3cd13cd24b23cd24b29e5243024b3cd579a20c7d65a9a479aa0c579a24d579aa0d1dd71a553cb80553cba052edb1a5179dc72179dd760c701870c7028b479aa0d378b805379aa0c5d6539639e525b5d652590396d65025bd654d653965d6529b4d6529b5d6525b378b8044d448835d65b9739e5a1b5d65a1918053cb0b97d650a9bd654d65b970dd71a50a053cb1edb1a50edb1a523cba0533cba054d65a9b5d65a9b23cba4508453cb33cba45379a24d08053cb43cba0523cb80543cb8057d6529a33cb805379a20c479a20c33cb0044d6525b479a24d6d65a9a129ad6553cb0451259d6520453cb418404310453cb1184a4321848432184a4333cb845084318423cb845179c24b53cb245018424302453cb51842435184a43128bc706d65259028bc70279a24d424318422431843043184204b3c5029ad654d6525912431842043184124338400043c323c300433c30044d6529a004b3c5024338423cb245104b3c50a9ad653184043318424333cb2454184243024318410431845d65a9a118424321840432184243004318400453cb23cb045118404343cb2456d6529a5d6529a43cb04533cb045 0x9c718cf5104bfc30840927bc8c300cdf69adcc300df84011dc3098bc718c3c71bcac301cac300cec300dfc3098bc3014bc7196fc71947d7df6ecb3c7f7c79a7dbefa9c309aff69a4bc4018e70824c5000ce50005bc30987c5043ed000ce5000cf553cb7d1c787d1c70f510430430ba9c73cb2430b6c7082c8c309aacb3c7f440123c30b23c30bae7082cac309ae5104b2453c7ac30967d3cfabc309a8c303cac303c9c30baac30b6c5002cbc30bae5002cf4400bf6d3cb7ddf6d24b3c7ac3004fc3090bc3059f45053fc30b0fc5043d4504bf4d3cbfc5184dc73cde510433c3030fc30109c3018ac3014bc3018bc30127d3cf2bc3092f5479abc30309c3038ac3034bc3038bc3032f5c7b6bc30b2f547bafdc7ba7c71adf5c796f5d79af5d3c7fc4003b84003f5c3c7f5c3cbf5d3cbf5c7baf5c79adf69ac984018fc4018ecb3ddcc300c7c71acec300c7c38f2dc73dbf553dbf5c3dbf5d3fafc4030984038fc4038ecb3fccc302cec302cdc73faf543fafdc3fadc71acec3024fc71acf9cf6df871adf871a5b84012f5d3d7b84032f5c3f6dc71adec3025fc71adf5c3fa7c71a5dc718dec3005fc718dfc71a5ac3010dc718cfc71a4b84030e50024f92093b84010dc73cbe50004f9618cf961a4bc71843840307961a47961acb84018f9418cf961a5f5d3db7961a5f9618df96185fd208bed0024fd2083f440037d61a4ed0004fd618cfd61847c71a4bc3010ec3004fc718cfc7184fc7185f961841840389c73cda8306528306508306d8c305dac3045ec3065fb0c51f92091384038b8401928306dac305d790083fb0c59f96187a30c59a30c51f9a28be5104579a28b9c73db204187a04197c5104d79208bf557dbe5104dac3055b84038ec304df90083f5d7dbf4504be51047f45043792083b84011f9208bec3045f84003f92083 0x7806445c444730acde01de12c700dd1edc68446244099038901191379136dba27312da364de04d33bc01663200348d102ed9c801319630964e962e2eabac67d4cb359f35506850d330102dd14da1d901920190ac5435d83558a100311a07d7002c479e019e10d601d062000fd22c1b2cd504d511950ed42ad32c66ce82049004569dc204bd1e6629cb0ed20f8210c210d12bd004943acfa88fc7303c7703922054ac8fac53ac5168012631ac4d688dac4eac3147ce472e254e47cdc22e472d2572032e682e92cc034f207faccb0244ac2d272d689a24ca06b339c939c839a206c7069abfc620ac03c535ad35c43599be08bd4bbec3077a317a2f8d007a1506bd8e2d8d2db323c20eb123ad2306250610c199c024bc00480034079a3d061e08baac94ab94bf1bbe1a03198e048d04bf2bbe15bd0278180318bc03302048027aac2d10bb0d8d1dba22b91db223ab23781eb822b722b622b51d8e009900081f991d081e471db400b321ac1cab1cb294b1abb0ab8c19af1c081a0819ae21ad218c1408150814ac02ab2008a908a78e038d209902063d06a79901080208107109000b2da4a200aaa27a4162014d96a92a662a60098b13623b4d47603b851ea41e9a99841979973645853948394b07a81da51e080ca71da61da594a41b8514a414a391063b0601601162394d92a201a136a00d313b300a31099d099f122d182d3d9e002d5c722a602972119d11780d9c0d4d574d8c60159b41660f55064d622d627336710f2d8a9a1e470d360071112d7c2d852d847a00943677369236720f900f2e2a8e0d8d0d990d081706478b36600f440a2d82317d307d4e7d2d802e7f983e4d7e973e42124f12961246119508451232052b4744122d122b1290774d03317730772d782e7866112e7606044b0d08750675943993017739923990209135722d902d31038f204e022e0281028e018d018c1078028b39602d79014d728a6e88138956886d8713620c600c860c4d6f85434843844d790c83414d505f4354468245540c4d3b4d674d43454353014d02784154012c02510480007b442c684d2f44004e007a062c0662436045794154414d6645412e104e0178004d012d4731314931430140107210604a4910770162317601310240203135614974357335720460484004712b2e152e18315c5c602e5f4e3d2e3d5b3d70003d2f3d003d156f003d186e153d3d2c5d6d064c0160104d0c610760044d5c6c004d5b4d314d0031000c4d4c4d6a430c54685667560c4566515a546053624c604c594c4d525541554e6541644e554c63444d4c5544604e62416146604d4d4f4c415e4e5f415d465e4d5d4c5d2f4d4b4d444d414c31564a583157495648552f5400502f4900511553005207511050312d40310a4f0a2e0b4e0a2e094d0a311230124e122e114d122d0a4c431743030c4b460045010c004137444a434201490148012b0247074604450132062b0a44012d032d3f2d012d3c2b014336421140114236410f400f3f2a0d360c0f0a2a3641003b00010512003e3c003e2f04003b153a183b103a3d3d063c013b043a023a063a00390b380a37093608350a320b340a3309310130012f072d062d042d052d002e042d022c002b002b03000a04122a362912170a20111f111b0928122736263625362412173303342333003206300500002f220000151700002e03261712030902122100200f1f2c1e0f1d0f1c2a0a290a0e1b0f0b0f0a151b1100110503042017020a2600251a02051e191e0e1e0124180117011607001000020008151d141d101e091e0818131d121d111d10190f190e1b05140f1408160e140606060d060206000c090d120c110b110a0f060e090d080e070d000c050a030b020a00090608050104010302020700060005000401020000 8 8 (fun i t =>
  if Nat.blt i 336 then
    if Nat.blt i 144 then
      if Nat.blt i 48 then
        (dagLookupFast 0x82087f8a7d887a8c79067747740d72c571856fc76e076b0c68c966c86489610e5f475d8757985588530a508a4d4d4aca469140593c8f34a0320a31042e4b2b8b288c258c220e1ecd1a5218c617c4168514c7138511880f880b51069300590001 0xc0445c5f36c0c2fc0a27c0b1c426174000bc090ac4f6fc6058c5c51c3c49c573642831c63204011dc111cc4f0ec6182c5e7bc4673c5a5843a5343937011364393502c820096702958024510194902136c3931c6221c301d0101cc071bc070fc618240179c59584035343937c2a36c6182c5858420534363b43937c29364392102a82c5f7dc5f75c4a6dc605902958c5f53c4d4fc4a4b02036c3831c2f1d00f1cc5f58c0a41c04194010bc090ac5f58c0a41c04194010bc090ac5e8242871409694031dc281c4031bc4908c5e82c1767c5d394201dc271c4201b4380f02582c0c7dc49650085fc5c5902458c4b47c4943c0c3fc060b00e0ac0609c5a824357941271c5958c445143537c253643535c5b12c5a82c166fc5858c435143537c24364353543721c59824127d4367543659c5858435574365343537c233602282c0b7dc486d00767c575902158c054fc484bc0b47020360182fc2e1d00d1cc051bc4a58c4951c3b49c4836403314011dc091cc5636c552fc5327c541c426174310bc520ac51b4c50ad01dacc048940083c0082c4e744266dc4c6b40661c045fc045cc4f58c4741c4d36c4b2fc2d2701726c051c42617c37164000bc040a40009c476fc4a58c4951c3b49c4836427314011dc091cc468240479c427841169c44584035342d37c343642d2dc3b08c4682c1567c43584205340f3b42d37c333642d2d42d21c451fc44824117d40f75c146740f59c435842b57c3e5640f534114742b37c323642b2dc4282c417bc135f41059c40584264b4153fc3d3ac3f36c3e1c01a82c0a7dc0a75c3b6d0065fc3c5901958c0a53c2d4f0174ec3b4bc0a3f01836c2c31c021d0141cc0213c3ab4426af403974038fc0e8942883c398242671c37704276d42669c36684036580061c3858c2c49c06414031dc191c40313c01114030bc350a40309c0307c348240e7d40e75c126741e5d41e59c335840e5340e474103fc313e41e3bc32364022140409c08b4400af4019f40197c0996c00914018740183c30824017540071c04704016dc096c4006940061c04604015dc2f58c0651c024901448c2d3dc2e3640331c193040321c2c204011bc001940109c00080118240d7140069c2a58c2851c1f45c2536403294011bc2b12422824237b4216f4225801182c116fc2958c2751c1e45c24364202941d214011b4010b40105c2a8240d7d40d7541d6541d59c295840d534004741d43c233640229c288240e7dc106741e5d41e59c275840e4741f3f41e3bc261fc261140209c258240d7dc0f6f41d6541d59c245840d4f4074741d43c2336c1c2b4071bc225841a534194b4193b41937c2136416354193141a254192141c1dc201c418134180fc1f824177d4176d4145d41459c1e584174b4153f4143bc1d2f00c2ec1c1c4020f01282c097dc096d00567c1a5dc115901058c094bc0947c1b3fc1a3b00f3600e2f00b2300d1cc190fc1809c0001c1751c1549c1636413314011dc111cc17588034740c0bc100ac16584074fc142f4071dc0f1cc15584104fc134ec143640c314041dc121cc11584063fc102fc0f1c40c0f00958c04470082f006270071cc0e17c000b0050ac0db4c0467c0c2fc0a27c0b1c800174000bc090ac08b4c078240071c047040069c0651c0249c0241c053640331c033040329c01284011dc001c4010bc000a02f8202e7d0276d01e650045f02d5902b580264b01c4701b430033f028360232f0162701f1c015170130b00a0a0020927d822797d2676d24e6515d5d1135b27559270582634b21e47219430ed3f0db3b26a3625b2f1f3272521c1dd170cd0f1910b16b0a0bd0904a0503101001000003f 16 6 8 10 2 6) (i - 0) t
      else
        if Nat.blt i 96 then
          (dagLookupFast 0x9d0798d1949191cb8fc88ccc8ac8878d829480c77e4a7dc27c85798c73d76cdc68d063175e5354e64be448cc460b434b404c3c8f36d7350731cd30072e862c882a8827cb258922cb21071e0c1b8a184d135411c60f890d49089304900306000c 0x14558521095136530814d19534294d0850e094d7c511c1416c4c591435852d454549179214145534f5463652cc14b2050465410a504214159f7563dc529552d4447f050bdb36f64bfd62bf688fa81c52c3fd90e160294109f6021410150567d058f554a4d4bf5cbfd227f4c714b17f5c59410bf58294158539494136540bd4e2351871500e5101d4159f4163d55253d2fd436f44bfd227f4c714f17f4459410b168294158539492f42504d94c2f5388d461c530394159f4163cf529752fca3af38dbcb2ff309fcd1c52c5fcb165042c580a1bd646e581b5486a4bf211fc743f20fc513a1b0d8652f18c9c5b2319073c91717c585d0b1702bc7091641c57009520a507b9416c535a901623d0a8e8025482941ee505b1496a5c589454a53369449e5b0a8e8020c589542a5a589594a58369589e590a4c567c658f154a504bf10d8532ff089fc31c9405c52164c42fc10af020bbf7bee56c515a40167be58ef54a2c4b4191d0043ef0d8552fee89fbb1c8b05c541651c3d000bdf4290009400150001de4008a82db1f4897bda5b76965da574735c1c96c565a21d64865821548824bdb11f6943da4ec503a210d87d2f1ec9c7c1cd9c5c7716ee03c750b1d02b69050dc03b782415f50a6542977b25b42967b658ed54925474290d0a3bed0dbb32751c2f090ac0c03b1b442abd129744a3fad8d44a1d1283ec2094771449b51265429876a60eb17c4e5e44977af58eb9253c1dc2473630a448079a00eae09417150587a460e8d6faa58ea547a749e9517a8364ecc7a6304ec85431de2471431be9467a50a50c07a2b4402bd019f4065d018fc023b9c8d1323101874060fa182405d50071405b50165c01910061e6d81015de516fa058e7d479d49e78d90331c64c13f2940c879a2040477181cc00690117c00290105da413000340404bcb4da6bf969fe5a5f968f2ca38b18d28a339687e660cbb82e59d76971e59b7966527d936961235808b5f13d7b965d2e960b9512dd24b836e60c4b630e5ca7952113480b41d2cc709d1a0d82b940112c0393b44068f7392e49ef8f73e41614253e1929393710cdb7c30dbcb393b410253917be39cf8c584814f624a4e4df1136c1cc36e2ce4ad3498e0fe3391828adc74964dc981031dc40737a16d9c4b90b4d22583e94e32090779d21b37168cf9450737c3cdb0530db4b38fb4cee383d8ce3a090479e35e33b64dc1833e5840d4f3b424b4df1236deca368244e7b901c8e1f1939b440289019640249008a40ded2d73c49c9075840d493f4a40ce901300e0b9012c0cca9010dc00310107d94191db4436691e7b475610d524049d011910ed309960f2531182c25b30968401871051c3cdb093040c87180dc601f4951ced27483640cc5011dc2473001ac55ef8b73e316113534e4df1136c560a0371ddd83492b4ec77101c4ec6f490ae32090779dd9a33e5141cdf0f3641cd75b1ce2e090479e29e37560cf9613b534b4df12364b4b70a19cec2b1182dd1a10061c41470f364ec872b1c4044f89071020b00710d5803f510f5243e36e20c7871d0f073871b0c02b4951ced274836800c5011dc2473001ae1ad36282501c50a69c0da33b494fc77091c4fc6f851a4485f6316406d10182419c1006fdf5b9025141cd9083040881001ae120b837b401678258e054a3a4be00bf7f27c14710217df859000bdf42b7cb4c1e090071401a77968de19c3766de9477b49c14d90331de8c13c29d8ca1011d0e07366124042f000ad9823772fdd49f761c8dc5d000bdd02b73b40d6136c67dc8bf7027dc47232174002f090a406d10182419c10251411250736420c102204005b6fb4dba090071db1c10069d9d476b49da1076d3640cc76a3040ca7672840477691cd9839010b0cc2b6604126d0418e0ee304882d95c43a640d1804751115244636d90c4392811074421c0d8583212d25473b49d6cd93b31404772b1c0b20b5171c35a42a58095441a49088db3a31c2074121cc206c3008 16 6 8 8 2 6) (i - 48) t
        else
          (dagLookupFast 0x9a8c92618bda83627ed279177843719b6adb6517611060c15c915ac75a815984584554114f144918468a4641450540143d8a3816319a2e8c29d32903260c20961c12181014cd14c0114e114010c210c00fc40ccc090f04d104c004c003c4000f 0x3941eebc36e5a5fae89f5d8e26817e5a2c91c3d0005f290a4000381003765a72cadcd94dbb61447c22008313905c21d216b6e6a6b40cd280195002ef285ccd2b62396b95ac6694940c8f9b11734a0e6939e546c264bf9093e6d1c85a2e25c592007a000be5214800173c8024383d5705b49f226baa4171486da905a75cb272758de8a3c992763a2ed33647663bd0c13390f23204863bc9471218dec719e481490c27638424301e44019bed10057eeead4033e8065d00c7e668ee3d1a2323100c3e698640307a860b90be42d75400e2805b500b2e6664e40b199d473424e6d364066399cc11f94a3c21e3a40804778f8e6661acf01480407328020183e3505c61f218baa0071402da80597603271558e24a3c3127881b20331e0c608fca5008ef001cd08148c60f8dc17177489ada8bda518b2a315dd7eb9c716117a3eee390a271c50d84097f0b27e1e391345c3d0b2650f46217bfc291882e83000e318201403c97201b44015c8c6b78dd62008e4031a1be3118c4a107ce2cf5125cd0037a016b400c88058f5f31201580fca281125081ea35360f06022081000e2000a4000e800138d4120175402da8059741326f6630dcc5b197d00aef1358e22a3c29278c9ef0e3644063c14c11f94c49214023bbf871008ba0113d0415a081d0082a0001cd801c62090abef177b420da84195082eebd5cdeab61b569082cf165885c968551d0821a103bd7a75c2471320bf04164801e8402f7e8568100e2b04801f78a3da0175402dbaf190363120159e26b11394f5e2170d3640463c0cc1008eefc1c0d7190c6d226d6c2c8689b0a1aa1224c142e7c858b9139621724c2e411063881865010aa470d87a150e80220414505c862b1134e4299c43d0a87c001a58a3abd0685a8ea7098c5220560668c880c4200e03f917128285afa205ed0132a025ddf0b9bd16c32ad07e59e22b10b51d3121c2d3b0aa748082f7d8568000e210481df787bda076d40ecbaed9379b18646246ab3c396384a92074f40e9681d0f5da170d36e125e81c774f0e6050ae1904841f785bda0475408da811775d2e6f25b0c6b481167852c42e534209fc21390225a043bd7475c24d90118f073047e42810743b0e67f008b905181d2282e4315889a72148e2311b460278b6150f800313145cac0c118985ea2e310791ee0d050b5f43d3da5c654b8bbbe17378ad85f5a0f0b3c1563822942d474b8870b4ec2a1d70336e044e9702f808567e0040904921ed0832204630bcc481161082122b36430408402900da231ad4012c8023900c685d8c40304841f103382006c400c8805610128a04490ec90840f5039b202304044080055000520004e0104819f77fbda006d400cbbdd93783185c62400ba801677f2c6fd5287a968010f3ea12003bdf86dbecbf7d11e9e1c4802e8083f7c8767d0a4000a80005002ce8258d7aa50b12f5e1b6f82fd744faec712f0bef81640017bdc2900c1ef682deaf9135d763b220061ddcb9bd1477924ef33647663bc4c377942011dde039b1c590089eed11dd8001a540311725a06462b09294a35a4a2f454626c19cbd2413a4a234923818459178522f0049af9ba9ea2639a416f486d69059d18b26c662486b01994522a4a414549a7a958d830180712048238904652085241084620e1c01b74ac6e851dca93b4117759eee7364a863b8cc22610a431ddba3890c6f680ced00a48613b181d2080ec80049ab3ba9623025a4e4749a86938ff629d6d523dc8389645f710b24d0bdb814934276a83ecf00486b3ba5623129a4147d8885b98d92598ee1304863bb6c71218ded419d9c151320a303e44d5f8a0b9189623024c604189a7a1ac71258aa4b118aa1493c1e2e80469384b02903188349c068220ce0c19967742c44d474ae87134fc299d6d71149617b64292584ed107d96009596773ac6e45248c9e9192d2323ec342dcc6db90bf6995a461dd50389186f698cecd0a48ab3b95623029a4d4fdaa9c9152d269fec23adc86c92cc770182451d0bc389144f6908ed207d9800955ea2d310621e0c20c1816771ac6e25289a8e92d0e269f8523adc26db809f6b91a4b0bdbe1492c276f03ecb00 16 6 8 9 2 6) (i - 96) t
    else
      if Nat.blt i 240 then
        if Nat.blt i 192 then
          (dagLookupFast 0xae49ab4ca615a057999b93598c9b84227d5b7950721d6924658e60165d4b58d2550f50d14bd4479144cb40133ad537cc3589324d30482d0d279626062408204f1dca1a0f1496144113830fcf0f810ad308c8060b06000600058204c30346000d 0x3aa5a0bf94ea70480187b1a8e9e36ec46080c870c068ccb418d2832e0b34b48ca5118482324d8621869829180162f8284e82761b4403468064f764966f9111521d7e0bacbdf5b73e20b09094faca92744b4e287ac5091c9bf5436e64699f0711c85ea20aec369d4254584a75e82ebaf7d69cfae2c22053eb0a49d12d38a1eb042860768e4dfa99b66e344724381c711c85ea10aec0108e4173701f5fb44035e8e69d1ccff359615f288e63d1cc1f5e82472fa805e51cbaf356c402d3ca9a3903388466472cbc356101a9f57524e287abd091c9bea03647217a802bacda42daf4072e80e3f98c77398d15d1880e1e2241f5d8285ae289db616b28a16485ac22658333af87d5e406ba80c77a88e7311acf41480c074f80710b440f5e81e7d03cbebb96de72a2b65103c7a3583eb90481de503baa076dd76d881da736b466d670f8cc81d9786ac7095140e6fa78db369a6051c40e17a782badda204af45b4e8b67d16c7f308ee9f1a2b23116c3a2d83eb5048b5f5023cf217845aea8b597983220461e42c19a17c3daf22d5de12b080d4fab29274434e277ab8e9169b8b536e60599ec291680e9d00eb3690b6bd01cba038fe631dce63455c62038788907d620a16b8a036d85aca2819216b089760ccebe1dd7901aef5758eac9280c77aa8e7311acf41480c070c8022db44092c8b654554a22d82408d8841a1023387666420c08ad6107212023a40838810350205239ee403a0807211ce38a9c6473688028900cf2019640124806443ac82008a4730480ded16b98b572408be81d6101a923c4240674804d397992011c4021c8043734862010aea968802bd00cfa0197e3f2dd3a54544a2018f4030e8060fa9c120175402dbc7db10034f2968e3ece1d19900b2a0061402bba8163a8a8f523dd3c6c8fcc51e14e092840643d44801c0e2010fe3e1a8042f0c0520101cccbe1cd7b9aac73151e6093aecd90198f313047842804778f8e6661a4020380003a85a201a340317bb62b8f4487288e72f7d3dcf79ac27353e72a5d3529389dead3a4726fd38d91c96f1e2bcde148e4251c80e9c00e9905d2defa4b9f4a58426a7d21493821a6e37e866c9b82f558574c82486f290da76a34727670d8cdb99611da9f47524e0869b8dfa11b26e35e4e67cf471370da6e0bd5415d2e0a26b8c4d61122c1bd17c32af6f42b4763bd00711d8df3e19e74148ec251d80ea900e9504919e52334ed368da6ce1919b732c6e451da69a918df541b24635da667cf071230da460bd5015d260922bced27848ac3b4983932f8635edc8b08ed4fa3292703b4da6e2a8d93696f262be4c33cec293684a6d01d4e01d220a26b8c4d61120c1bd17c2faf74758e8c93bd1151d8ef451c47637d10679d0523b0947603a980136c124d6848ace1799926b02515841874914cd228e2451248a149bad120d124192487221764120c526e82476f69b5cc55392436f48abe919611da923b3a4866690c7121892430ae8704905a79734725670b8cc90587a12c74051e4a9bd04f7541b2672947643d0080520e2431b48627cfc492185e890a48603b1d7c2daf6f451e4c93b4cd91d98ef4304ce4290c77928e24301d4a009059c2d33243584d8a2934f5231b26c20482229042b63af8595ee4eb1cf9479324ed3364a063cf8c13390a431d14c3890c0752802416f0b0dc90d610628a4d3d48c6c83081208e724670aecdcf5639d28f3b49e786c8ecc79d18267294863a290712185ea50a16105b1dc763b088f60118be1597857ac0ae511589229d14569b7393115661ce084548e8a81ce6e3629464518573709e6c0213002162fc781c4d6350b01f968340300858bf14d6228a4c811c4d4350b01f968340100cccbfcd56050a8f3049d766d0b0c4501823c214023bc7c73330d6660711c0c8040700006c75fe68a3c9907699b203294ce4290c2f998524301d4a01ccad04f4a66e82400d280187332ff3151e60839b4d90194a3c2140217cbc290080e000040368802b900c68958c463128060900b9a006f402d68058d03302005f402b0269450224a103d46a6c260c105102001c40014800104a2d0928c4127026c8a18da44dad85b4d1361448c209a82858b90b56f96ad4445885a8a98906169cc7a0a874011f63218da44dad85b4d1361448420988285ce89a59e162e42d5be5ab51116216a2a5c4185a73138da1713c7f0a874008bd15189b0932f4904e9288d248e47e1645e14905bd20afa4358124a291525269ea56368fa60904711883896061284424c18494144d458f6151f60a303a44d458c46d1809e3e052418312b05b55d226b6ec845da86c244bf6913ed31c89a2e240592085f2e0a 16 6 8 9 2 6) (i - 144) t
        else
          (dagLookupFast 0x8b91103a1a3428683110129ff1be2e7c40f615e823c657654e3c9bd535ee6ac8d1a18cbb00c5c20afc54c9a6794a168670f4c1c90355e60d0b5613b821ae36686250b29148e252047188640f0e1b182b584c506d609a00380003 0x7c318f5451f65e3c89c7d0e79c171e0163bc28895a111ac1dd08439ac843191058cd88e4151486179012721439e6c5c7f058fc0af34b11394d1c9bf8736e6a61c80b0728ee101c85a2e2845bc9896490af34b1e6545039bf963640e63aecc336966481cf32b10b94d07a1a2d37c246c8b4a79814668241ba458ec2a40972872a5140d13a0a1739c2e6b80c6d0b0a216938a0264f849e4488740e2121551625e604200050e45a1cc791e0b9441520206512bd1e0b943952860651310391ea3c172872a50c0c805610128a0449f2e9081cd92e18286284001a8000d0000239821caf68b5cf09392045f40eb101948719d201304025fc7cb900967902a40238804450087201071c40de1d630828f863df2c6c820c60310e091cf2a228043f0c03a3189402b0a214502248de484207a81cd94398286204002c80055000520007400089217d0f1b20e0a4200fe50d94218a11214083a378710207eba0ec1401c8163c9a8e6849cd08237503369b27c31f24609f0a7c89423f214023a37c710087e660ecd21a238310085f900a4020b998133481e00001d8b03ad4474a48ea361ce63dbca4708e8e01cd2c2e27c586e0903a0af1f688fe8d0949eb792f1d05e31cd3a1bf89364e8629d0b7c01623629d6251a18711b05f780af1f69e1257c6c178b734e86fe20d93a18a742defe588d8a7581427421cc4388d82fbb8523605d6007e3ad10957a369f46d1e8da0fc6c123f7946cea849a75a34236654e86fe1cd93a16f7e2c46c53abca11b05f760af1968846bd07cfa0f8ff071a83e1d07c1f8b8247ef3e29e107baa0f65422c3acd8107aea7437c246c9d0a53a12f7c2441e43ab8831d8520f01eea008f2d11e42a3c8244ad08f1611e24a0a1643a2a91c352385247004e9dc8234141e3a74b4481448227920492408a4e9049d1cf093923f5f47e5e9f4b11f95f7b2a478508209f049323f1c47e1c8fc291f8423c071ac0c848113e81eac02f1368822bd044be09954111e8361d06c1f8882410da821a704b420865480c283577c3ac7863dc12388fc3d0405f740a47e13e141d0682e1a03f09689ca8d0945eb28af06e6a0cdf049b74d305065aa0c97bd1223621d5a41ac4291b00f73004256882ab90946a1282480de8498d02b020a5f424b084525049ea0d1c40a2491c3905056b7b4cd54daca1505418d282d6ae8a09a7beb3a0a65d58c7e09614123f8145d5873ad0db5993a400bc121490017018027db44fd1a9f609403027d584fe92a04f51f0e23e1540a24820451f05780b447d5e9f65d3ec7a7d87ef50a9f60fbfc123e71efae09f5b51f34a7d654fabbdf963be24f7c414fa3a340713e85f7b0a4fa0bde40f4280778b44155e84a5d0947f738d4250e84a0fbbc124071424da849950530f7260424bbdd963baa4a3f1dee8388fc5d0509e6a1247e1fdc4386d5a6acafedf2fdbe3c69c6f6f87ee1063660b5c38f6f6dedecbab18468b076f5d1b0b035d246a8e8d41cd2e2fa5c4c678976f0f09a1c0e42bb7008ce00ec3688066fb5bdf5b6be20b1dad492125a391dea839cc85bb0da76d7beb4d7d7163b5292204b4723bd4c73370b76bb419129db6093e34a030bec615cc413885a0c79ceb90481dc784a4a071dd3c399b4590185e100ae6809d9d25038ef641cda62c3214461a08c736ed8523042c5f8509e044f7689ee093c3027a494f2388144bb5da76a824f0e3da5c13434f6849ecc829dc74628e2030bec415d9d6101a5a2d1dc2439c983badda0c39ceb504811c790b870958ecca480d2d168ef651ce601c80ded16b5e126a40eb080d29019d24316e66288e7b860e7239b4401348022901bda2d6becad481d6101a92034a406748047f348f20116e5e2984147b21b20321 15 5 8 9 2 5) (i - 192) t
      else
        if Nat.blt i 288 then
          (dagLookupFast 0xc71f0c8c18eeaeba06e04b786d83b50ac29ab2e8b19e266c697224e78d3630287a61838129ecc7059aca63bd6935811565512528e471902d36d0d432facb642b14a2521b878718ac44f0f8c345099c1a601a8003 0x7b358f18a281cdfd91b20731e786196c73c62c23b5341e868b4dc8e1b22d29e76518ec290f2c20e1c48a228e6091dbda2d73238e48117d03ac23b524767490cc100978a42e4023890c45008721d58418728308d070e291114366c859448c2821436522a2918d88d2c1195122e7bec8d90418a3b21c56384584500879205823ea2475248f1b7b131d625246c748a8e66f171462c0c028ae4114c711dcd056960ab28945492467a54cd8a0188d3292683a4ac70588b8a216242260ec288a006b79dcdf2bbb1bfd7a8fa649d626c89cc5008ef891c21a5e4109c858e6f417200163f42bd839e6e6bf5ca3e9527d69b28e314023be9071095a2128240ac084525068e205124041daded3d84126869d6a93acd05050e90f1c40637df465050beac1540617824290605e100af5f68436b07dc279b63f5cb10b51fcda2a620bc2015d9cbd038ef641cd636842eb07d4666d6bf5ab081d3f36a6f942f40e3be587100da0f98c40304819c10037a0660402b6989450224a07364c4608288337da0f884cdd04801c736387aa6f400d39b1a334b390666f36a39a1273420e6d3644e63e6cc11394eac284023a3fc7100859090a403683de3118c4a016b51ca28112481a4235364c06080073764172c7b1ecb4801675f2c7085285a97ca0ebd617f2127cda388085fd58b2000bcfa15bb2d396568f5844010641e0b363e1067ae10e90b5b7362e7aa41f365fc849c811366d1c44e2fea4590005e7d0aece6c830c5020ee121c43d043d189242fa0e3652023ea20bd3bd8f35a420b240d63842942e4be1075e6473d35a104ac1e509acdcf3435fa5584209fe293b90a69024cf286c988c5020ee121c418a281127092420736418608308100da0f18c40304819c10037e7d6e40cc08056d3128a044940e6c820c13110201ee201cc3c2f901cea01951ff288061734c22018240ce0801bf3eb720660402b6989450224e124840e6c988c131106102fec8388303fc4da0fdac1df19825af0c2dfa45840c7fe8ce70817f961c4c41fe898fce22a620bc2015b4daf79a6f672f40e3bd907120b7a575148a92918d9461879f6fd8ece3d99bd128f2649e4c83b4cd94798fa13051e5290c74788e2430b1f21490dad4728a04491e8908d4d9301823107482b3b41636aa944d4bdae5fb489f698e24b17dae2c9042f6b05200831ef05b21f07b3d7a07489adbe7d07ce17ef5271e64dbcc71138bef11640017e7429071b28d114900e841647a2c6d5528c097e78739335ef54d1e699d9cd93118a041dc2438905bf6b372575148a92918d94610243951e328801bfceb7262514089384921039b262304c441840bfb20e2620f 14 5 8 9 2 5) (i - 240) t
        else
          (dagLookupFast 0x8148fc35e1bbb287358e31dbd4b7056b18cebd9b132a662d4bd4560d2b0851a49ac5286a38c44568234f769c93359c64b4aaf942926cc482c8558f6a1cd0361c6a10b50158827204a208e30f921b20331858707da05540528005 0x44d5fdaebd1e87201806c75f1ecbdc9d60a728f2649da66d134c4a198267214863bf58712180ea5004036a546d37ad344d9ffa93a8063f63c771e8d29b183d59beaac14f51de49252123799b44d31284609c8a5008ef901c4022fb1c5b00057d382426fa8a9b54d2cfcc5853497d252b458e7d38245703f4a03b3b822b59f96b08ad2f722522b47ece578f873c6050f46e408be839610b91a0e1c48a22a741d0241949828c0ea8119769320f344fa46ca70a7450520f5842274878d922982111ceceb08254fe8a923b4b42286844dca39b22d1dc24388b45f930b60a0a29705bc9e4a43c0f268294b1f354fc1a193d372786dd3ca4561474f2528c220f4288e80260985360d1357f6baf462588c0931fc720080144b48c14d1363a26c69438cde2cd189623024c7f1c8141484ed23fd12629a48f148ee091db9a3b67476be8ece51d9823b2fe8a5c8ecad1d8e2120e47614a5423e85a44da3285451366fe74d79c92f9f05f35cfe6b5f395f4e66fee4d93994f3928e724e2ac993992f39234e63a50471398bead154e627ed44744057b1004270487da1062920c464187a83059060520c00427691ea89314d2628a476b64e1691da2a3b3d27e788ecc11d97f402e476568ec711d88a3b0e476148ec214d5a204aa409348122915c123b7c476b89b52916a48aa4845a8a8b4ad168e26d1145a1c8b42916847cc82c24e081187e5307cb5841c968ecef0915e121cf8e228b43c8e0522d0952d3a9124900c6a006f402b0989450224fca4840e6c970c1208b2000a53104865e10cb021b584187c830e94a187c92e52856a50294a0422db442144842291dbd93a7a456b08ed491d9d24530e825c810ad020520408427051e9e10fb8296604188a830f5061820c2ff905c830ad060e20c114181484ed23d512629a52d148ee089c3d23b73476ce8ed7d1da8a3b304765fd00b91d95a3b1c47622848391d85293084dd689068920c523b7b4dae7f1dc9232c23b524767490cc392972432b4861490c211cc123b7b45ae6811bd03ac23b5252a9490ca10093f3f264024890c6900857c6b440347e4288784d2018b27715f16089f3d93d73278e44959c9caffc4584e6a7ee54941a5a733b26e748e4c4549874e2f1505c8e4b7da15e871c26c228e43f8f0711b0a472124d423e1c17c27bf78cff016106a9a1343c226dd0cad1c94fc382402d3efd611da191a1c47237f0a0b083826261f8273840afe091e101cf74228ec3c8c8523b09f8105d91e103b4fbf58ec89beed17079b6a82b40e53ec871038dfbe5842cae864fd0e1bfbd3642c5a8309506109180a52813ef2090830e1d5125ea1eecd91d909170a40813d0e0920b0fba51d506c8ec848b052430948661c94b899c10ef70c30c24c96098a89244525c7a4c0db0498fb921078384b447dc079150af70124b0050f1b20c304184084435089b92a364766a844c7db97a3b1dc2039bd05bcf28a0737ec86db4cc107ac2113a48a61e79611da9a0f4bf6e948b4df091b7262841e3a49c711dbda2d73c24e481d611da923b3a48661c94bb0828f6436476424a544932492836e726249474920e0a716473048eded16b9a045f40eb08ed49499d243304025e298b9008e243114020feda0b9cbdf4f73e9ed7bcd6139a9fb5524e697ce52941a1a39372446c8e4a79b942391df68388e45f9b8b71e1514a29a1c2bd9ac23b534726e468db9e9823b1d232388ec5f9d0b6490a 15 5 8 9 2 5) (i - 288) t
  else
    if Nat.blt i 480 then
      if Nat.blt i 384 then
        (dagLookupFast 0x8d0886d9844a82097f0c7996770a740c70106b14680c63535d19561c5543524c4a60498346cb40d83f463e833c493a8738883745344c31ca2f892b12288a25cb21521e4c1b8b1a45180916c5158512cb100b0e470c87094d0709031002040008 0xff4b1fe547f422ff83641a6280ca70d0e20117ffb69862350041f1f824c4dbf7dad0334a0065c30c7c7d610323ff739ff86dfecbff491e9e1c4802e9883ff0072000bc3614800250002a00012da01e8dbffbb3ffa58ff2a3fa117fc1b20d3154c5386871008bff682420d3fd544bc287ec364286280ca70f8e20417fed05ef1affa2897750fd66c850c51014a2121c3c388105d1087a0405feb04859f7f73a2166d42ccb8758d0e2ea1c59fe8b1fb9490b27a164b42c8687cfd0e1de1d27c4c3e87077f78e21617c3a1480817f9ac21c574328eaa8dff91b21c314045a808a7110e29417fe6b1ef925551bff13643862880b51014aaa21c4238a505d4a07a9405fe4b086d4d0da5fbd4943686aaced559bff1364366286cb50d94a1c2555643880710d8baaa0f2f0b1fb94ff6a5fed4325e83fb4eff81b97736c3a6bfb4c7f694fee25fda43fbc74bb0e61d17c4c278983c06057ed05fd904851f50a36fbb6b442ca88567f5ac2144b4568e8850f0e0e22b172f705e19f7c336f866525cc7fa177f52c97a58f0c97e190ff49ffe83b2f25e5d4b8ba0e78617fba1e02c2bee02fe782550fa809b7e0b5a0265404baa9967f32c21f4f8109687d1ff2a32a6435507ff90f9531de262bc4c4680877130e2021b4042f898590109a020ffc768aa2bd01cbfb9954071e80e1d5341fe2824c4e3019b53134fe06854ccaaa187efb02a65dfc2b05c943eea2e193d4063b86471018da0317c322c80c4d0187e1a0ec20a3e58d91d90f54b42e129e563896c675382f2ac880187b1a8e9e36ec46080c87ca81f54b44015e8067d00cbfb8954031e8061d00c1f5382402ea805b50034a0165400c386d8100aefde58fbaa3f7117ee1ee9e3647e6280ca70c9427d21c344186073ca8ca010bcd2148040419802005b40c8a818009646f5382400e3ca5c1003096d604022fc7c57000520105cd20864208c7be9886d2c0ca4ad8cbf2e98e59318b061d2c7e238e0432fa7e5f0ecc49b1832f2e6465fc706a0b9710f0841602828b78496e052d803e696101a9a3937f0e6dcd4c3901621e1c4301c82429049b969364045a824a75993a020bc2014808170600168224063b84071018bf3116cce259242bcd2c7995140e6fe58d90398ebb30cda5992071089b2092043c388405904857db3641663ad4c10114a09214123a594710205e120a4080bae813ed0079958406a683d0d169be123645a53cc0a3341216410c7614805610128a04494208a81cd90118292284001a800011cc12037b45ae7849c9022fa0758406a480ce900982012fe3e5c804b3ec152011c4022280439008396206f0eb184147c31ef96364106280c87048e795114021f8601d00ac2025140892840f5039b2023054a4080059000aa000a4000fc816333a8e6849cd0839b4d90198fd9304065399ca11f90a011d2be388042fec0520105ccc099a40f000016a582cea258d24b31b69831ede5258474b00e696171642c57848208515b822b2f652dccaaac7d053f0897f18dc999b750311606010073ebc12137d546b3f0d63a62915b82faaf255163e7a9fc5372646c2bcc3db169200a4266ff08d90998f4b30c2a38878d9061820c2c418408447108ac958584769e8452fdba4a3b1dc20388ec5f7a0b6f412c921456608a7b88fb682ae464f874988e7391715c2dce44c1f8511f00faf05f4ded1aacfc05846aa7d294b461b7d78246b028d567dfac6e65246a9fecc70aac16f3791f4e055160a52892845f886e4c0db79988ad30de65a0f8708f052a15853ca2a75252422a4936536608c4391884231001ef30806251cc11507b45ae6525c9022fa3558288a4a80e921982011c486228043950839520651d30a81694f9e29e062a1691363a26c694e8cf38cd1e872268b4030a 16 6 8 9 2 6) (i - 336) t
      else
        if Nat.blt i 432 then
          (dagLookupFast 0xa79aa606a2109d929b8893a091498e8b86a0850680927e0a77d971d870856dcb6b0b690865cd6389610a59dd5846539351c74f894e06471c3f20352831cd2f892c4d29ca25d02407218a1d511c051ac5188915cb10560c1109c9074a044c0011 0xe1fb413b85400834626d1b66b406614005dc695b1b758406471b3454063fe1e361b42f1b1271af26e1d1c46217e1c164400f4000bc1b0a400094000540001c0400401584bc514044940736406124000a40199401911ad90439824a87b42d73e1b7240467407584a8524a8424012f40024d29224011c40116403b4419a64169643b8d420824197c4ac704166c41f604bb49e1a484b9414023919b3840236402154020a402044028240c5b420584b6564684e4b81f4181c41800e19824197d494754946dded6c4946513a634945d49459e18584ac57494534194fe164e4944bded4a494434193f1a83e4943b40237e17364b729402251aa244022119b2049417df015e150a4940519604419824195b4b64d4b049419394193641a2b41b1c41a00410b4410854b06b4105b410584154541f2f1a82e42b1c43d1641500e14b4410af4049f40497d86964048f1398d4048740483e13824047541071e11704046dd866c40465410611a7604045d1ab511a950e123640331ddd3043f29403211a32040417d5215c2d0a40405195044028240c63420584b54a4683e4180a403b44029e43b954028e420824a8784627441f684a8644ac60402451a5444023d402334022f4021c4021a40216403b443b8d420824ac704b06019b504022f402154020a4ae04442ee403d0473c7403c0420b44a8a24279e462924a88e4ac8a403821a47a40373c1972403671a3664035f40351c1950403334032f4031c4031a4031647d0ee10824ac7d4026d40265138634025d4a859d5d584ac4fe0a4e4624b41f470e4434ac3f19d3e4a83b19b234021b40217e0f154020be0e0a40209402054b3824b35b4b3584b4154b200403b443b8d420824ac78468604025140227402111a0104020a41104403b443b8d420824ac78468604025840251402494023d402274020a496824b1744965b49658496364682b4891f42e00496b44b1a6496854968240a5b4965846845489394963619d2e468274681542e004028240c63420584ac4e4b03e41836418154180a41904403b443b8d420824ac704b06019b504022f402154020a4af04e0db44acaf403974038f1378d403874a883e0c824ac71e0a704276d462690e3654ac6119c604a85de0b581a15019f4919a3d19e2f4031b40317d51154030bc2c0a4030940305cac0443b7b42d73c12724075843b5243b3a439ee198c6401c0136be439b4400a24018e4008a4037b42d73d657240758403524034a4033a40130d1f2e4010319402494824945841a3e41b36418244192041916404b44048241560402511965042b36402304ae2041016401b4401824ad51404494073640016439ee401d0439c7401c0439b4400a24019e400924018e4008a439824037b42d73d657240467195664045f40758403524034247d3a401304012fd1f2e4011c401191941840100c6fb4400af4019f401974018fd1e8d4018740183c6e8240175400714016d4016540061c6c604015dd2058c6751c6849e093dc6d3640331c193043f2947d21cac204011dc181c40117c6916c000a401011dcb41daaf1d59f1ce971cd961618f1348d1b9871d8831d7821d3751ca711c7701c66d1c56c0fe690e1651b8611ae601ac5d1d6581d0511c2491bc481a63d1cf361bb311ba300d5291a221199200c01b0be190b4170b3150440b0130a19709193051920418d82d8971dfd6918b581865117b4518236d8931de3290431d0121cd541bd5417c1b3dd8736c102fd8623d961c408174a80fc090a40005da46fd1f67e0558e0251dea45dfe3640d314a629e0820c111c40117da40ed9004e0682e047bdf66fe015841d5343a4b41d3701136439354393118d821336b18a581855117a4518136d8831de229e0721c111d0101cd531bd5317e070fd530bd5305e068240171e005841d534034bc2a3643931e0682dc373dff5841d534204b4223bc293643931422214390f18b82d877dd8775d876d1326bdfa65e055918a58d8753d874bdfc47dfa4318036d8731de12900f1cdde17d8758d863dc1b11c090a40105d8758d863dc1b11c090a40105e048241e7146269de741de72b41e1dc281c4791b40317e0482dc26bde641e0339de62b41e1dc271c4791b420174230f4a605de7824ac7d4027540265dc1634025d4a859de65841f574ac5341f478084341f3f4a83bc26304022d40229c260d4020bc260a402094020518682c107dc106513163df95de025918558c1047c1043dfb3fdf93b1721f18411c100b00e0ad6309ddd05e018241d7943571e0058dec4d41d37c25364353543531e0182dc073dff58deb4d41d37c24364353543531422214370fe008241d7d41d75dbf734226d42259dff5841d534354f4224bc23364353118282d967dd966d1306bdf865dfe5918158d964fd964bc9e47df843180361742bc0f1d00d1cc9e1bc9e17 16 6 8 10 2 6) (i - 384) t
        else
          (dagLookupFast 0xbe9cb6dfb05aae09aa4fa6cea1569a5c92de900b8ec58c0b87d182957adf731f704b6e486b8b6751601d5e0859d1521f4e4f4c094a0845923ce33a0b38863649330d2f1029d524d41ddc1b0b14d9124a0f8b0e450c4808ce070703cd0303000c 0xe46b44acaf403974038f1418d403874a883e45824ac71e44704276d462690e865402611e1604a85d1e3581e2491df3de431f4031b40317d55154030bc350a4030940305cac041f2b4e40afc9897c988fc988714085e42831f182e40711eb70e416de40691e868c9865d9b610e75d1f0581ea491e7411bb1d1ba1cc9813c980f0b60d1e40b1de0ac9809c980504d03c640101500e3db4401a3dfda24019b40193e1f92e3c82e367be29731c172e1467e355844253de3524744b44243e0d4243935d543343931d542f4391dc081c4391b43917c6f164026b4005b400364182f41027e3f264071c41816406004006fe3e6e4005f1db5e401584ac5140449c12484103d407364ac304ac20400154000a4000443189400674005f401584ac51404491c0484103d435364ac30496204000a4000740004401a1e2ca040199401911b790439824a87b42d731bf7240467435584a8524a8424a83a4012f40120d1f1e4011c401164010e401041d902e3db4dc695e3b82de67be28731be72e1367e345842053de2524744b42043e0c424a63b43935d533343931d532f43921d531f4391dc301c4391b43917c6e164390f43905d5303e3cb4401af439a74399fd879e43997dc5954398f43983e3b824397d40179e1e7843975d87744396d40169e1e6843965e335840353de1524744b40343e0b4243931ca02fc2f1c43917d20164398242d6bc126a4045f40033e3a3240023e3922401154010a401044005841041e38404001f406004398242d6bc126a4045f40033d2932400231d422401154010a40104403b44029643b8d40286420824ac704626c41f604ac5c402524021f1a51e40219402154020a4020840204e10824687d40275402654025d13f5b4ac59e375841f5746853468474624341f3f0e63b1aa304022540221402094020540201e0e00e36b44acaf40397c10964038f13e8d403874a883de6824ac71e0a704276dc106c462690e565462611b4604a85d1a4391a1381d2231d1224031bd631940317d51154030bc060a4030940305c6704e35b4407af4079fd969e40797dc4954078f43583e348240779c9e7840775d9674407714076d40769e1d6840765e3358e12511bd50e124540735c9e3340731c9e2f4071dc2e1c4071b40717c6d16439824037b42d73c12724045f40758403524033a401274010a40104d8758c1051d863dd96364082940321c090a401054a1584ac5149d49e2a484483d449364ac304ac20431154310a43104401b44a18d40182406704006740660401584ac51404491c4484103d407364ac304ac2040019400154000a401ee431e71cce6401bf401b4410a64ac9d4008e4018d1cb8c401824016bd906a40067406604005f1b35e401584ac51404491c3484103d407364ac304ac2040019400154000a40004e3236e312fd8623e301c430174a80fc520a43105dfd82e2e63e2c5840647c7d454063fe1e36e0a2fe1123e2f1c447174a80fe0a0e4000bc040a4000940001dfdb4e2dad1c9acd908d40083d9082e2b744ac6dddf6b4066940065d2964d90631c862e2c5840647c7d454063fd293de1e36e0a2fe1123c9e1c440174a80fe0a0e4000bc040a400094000540001401a1d90a0439824277b42d73c12724045f40758427524273a401274001116d104010a40104d8758c1051d863dd96364082942721c1b11c090a401054048249d6340458410454153e42b364ac204100a404b4448ade2aac4048d404824ac7341064404631c46240458410454153e4103d1b23c42b364ac204100a41004e29b4404af42da742d9fc129e42d8f13d8d42d8742d83e288242d7d404791c37842d75c12744046942d65404611b16042d5de125840353c1952474434033b19f3a42d2dd652b42d290b52742d0bc020a42d0942d05c6804e278241e7140469e2168e255841e4b4034341e1dc341c42d1b42d174485f40e454103d40e3640e0a4100741e6f404671b0664235841e3a41e1c41e0e404041c002e2782dcc6be245841e4b420434233b41e1dc331c42d1b42d174230f42d05e2603e258241e7d41e6ddcb6b4236542359e245841e4f41e4b42b47e20464234341e1dc321c42b1b42b171c182c127dc1275c126513c63e1b5d1bf591be58c1253c1247c1243e223f1af3ee1b3b1bd36c1229c1921c120b0140ad6509d6505442ee403d0473bf420b44aca24279e4479a4628a4038240373c19724036b4035f4033919e384032b4032743c154030a40304de3b44acaf403974038fdb98d403874a883de2824ac71e23704036d462698066546261e1c604a85dde158ddd49ddd3dc191f4031b40317c09154030bc190a4030940305c1904439824037b42d73e1b72404674075840352403424012f4011c40116401ee401bf401b44039d4018d40182406704006fd296e4015b1ad5a401584625140449e22484103d1a73c40736462304622040019400154000a400084000449673401634005c4015848e51404491b04843536460304000a496b44968549682496581b55040241402274401f4961c40a0d42e00496824965b496584963642e00462b44628541f741b5724025b48e584624541f00400b442fad4008540082415744065c400364622f410271b2264071c45c164060a406004108244a7b4105b410584153a42b1c41500404b440485402734045b404584154e4104d1b24c42b3641f30410114100d410004103a424364240ae2182dca5b4105941f4b4153f4103b1b03642425e201c4990f49901c3100 16 6 8 10 2 6) (i - 432) t
    else
      if Nat.blt i 576 then
        if Nat.blt i 528 then
          (dagLookupFast 0xa489461a8254eeb99652f1e573c8b28d610c760d5c04b7f0cfc11e2b3b0a7410e2adbb536496824cba58a6afcc5c1cb04158428374b2a8adcfdc1d9136e26a98c86965625b844b475a0adf1390222830a04e9079209ac0a4800a 0x41037e6f3641021c3b00d213320e3242d1dc121c42d0fc0a00e6e824c881da88040f714c859e25584c84f4c84b42a1dc441ce6e82dd36b4c859e24584c84f4c84b4cf3be6d3942a1dc431c42a0f20c82d947dd9975d996514a63e645920b58d09571f856d9953d9447d9943e12371bd36d092dd0929c3e0b0180ad99584035340f3b42d37c123642d21c3b00e6c36468314ce2149d1de2a1c49d0fc530042db442d8d49d8942d8242d7340467410604045f4c8584ac524ac3a404364042b40427404114040a4040740404e6b82e695be6a584103fcba3de613646831e563043c214041d1c41c40413cba114040f40401c2d00d0cb4d0bad208accf285404832078246875e4873410614045dcba5cc685b2065ae6858e60494103fd213dd093646831e483043f214041d1c31c40413d21114040fd210d40401c2d0040483e67824ac754106940465e6364da845da83649c2949c0bc420a44883202824686d44a614485dcc55cda723e661c4cd0f4cd01c41004bd454483d4bd36417114bd0a448074108244a7b4153a42b1c404b4448ad202ac4048d448894ac734106741064404631f76240458410454153e4103d1b23c4c8364ac20410114100a41007201064100449d6349d584484544a3e4483d4cc364ac20448114480a4480740482404634485f404584c836410114100a41007419584164d4194141a3d416334cb2b41a234ab1c4ca1a41a0a41a0741482417634485f490454103d41736416301fd2e4170a4c90740482404634485f404584153e4103d4c8364c9114100ae6782149631ff5fe265840e47103454103fe3f3e1fe3de653640e294a8211fc1140e0bc400a404091fb074040540459e26584ac5340443e6242e623ae643642a29c3f0ada882e667bdd2634c859e655842b4742b43e6142e643642a2dd992b42a0bc3e0a4048249d634485f40458410454153e4103d4c8364ac20410114100a41007e6382cc57bcc25b410591f7584684be5649e623641525cbd23e611c4470f41001c3d00204822037b1485b200591fa58e484bd083fd213b1f63a1f936d8a25102231f81cd8a0fc8d0101700e6077d99584275340f3b42d37c123642d21c3b00218822157d20f752096d1635d1455b213592105820d532054f1f54e1f44b1013f0e93b20a361ea310d7211c21d1bc1c0c2130b70f0450101600e5fb44aca3e54a24ac9be509a42793e5b82e4973e496b44237de3364422d44229d59274421de461c4421b44217cb1154420bc3a0ae5fb4dd08de5a82d5d73d5d6be5e3942037de2364202d42029d582743821e5d1f4201de451c4201b42017cb01543a0fe5c0d4200bc390a83005e5bb44acaf4039f403974038fdcf8d4a883e5a824ac79e5178427754ac71e4d704036d84e6540337de13640329d57274031d1e31c40317caf15c380a4a8b41448d4ac894a8824606743d604605f4a8584ac494ac3d4a81f4a81c468124ac114280a4ac074ac04831b484d8d1438c84d8588f824c66882d6082d5fdab5e84e5882e4987f1c4c51a4ac164c41283a0a82b008506705266858588564987f1c8010ae59821ed5be585882c3f0543de5736e56274ac0be440a4c4094ac0583a01e5500e54b4e53ad142854ac831ef82e48744686182d5dd2d5c1ee5b1ec5ae525882d3fda93de5136e48274ac0be440a4c4094ac0582b01c3700e49b4468af4039f4038f40387dcd854ac83d5d8246879e48784277546869e4b68403654626182e5d40337c19364032540321d561f4030b1e20a4030940305cae0340301c2c0043cb443c8d43c824c36b44767425604475f43c5843c494473d4471c4470a40a04e50b4dce85447831e982e4e74425614475dcac5be4f58e4c414253fe4a3de4d36e4b274470be230a447094470544701c3600e49b4468af4039f40397cae9640387dcd854ac83d5d8246879e48784277546871e48704036dcae6c4626182e5d40337ddd364032540321d561f4031d1e51c40313e47114030fcae0d40301c06004028240c63420584ac564683e41827418114180a403b443b8d420824ac7841860402391e638402274020a41104442ee403c8473bf420b44aca24ac9a403964028a40382403734036b1e56a4035f4033919e384032740319403154030a40304403b443b95420824a87844768402414022f4021c41216403b443b8d420824ac784476040239402274020a41104447b444785447824256c425644476340a5b447584473644727425004bb824bb634bb584c04e4c03e4c1364ba154ba0a4b304403b443b8d420824ac704b6601e0504021f402154020a4b304 15 5 8 10 2 5) (i - 480) t
        else
          (dagLookupFast 0x9e2198579609954391508a5c88878316804b7bd27ac477cc764672506d156b866559624c5d9359cf52dc4f4e479f448c41cb3e0f3b4b380d370433cd2f522a9322a020881f451d87199016cb138d12c310c80e890c88090e06c90507014f0005 0xe95b41518d24789d538240071e786b40069107674006116d602465fca05823151207491fa482423de89364ac311ef3043f294a821241204011dd901c4011b401174010bc000a4010923f0740105c69044000140183d5382e927c4ac75e8e7340165e2c64c6e6322662e2c5ce9058e8b51e68491f948e88364ac31e523043f294011de2c1c40117e2c0ec4f0ae941c468174320f4480be2a0a448094480543201e93004108242b1c4150a404b44048d44889404824046b41067415604105f4c8364ac304da204101c4100a4100723b0641004d18b4d17ad23caccf5854108323a824686de916b41561d085f4105dcbd5cd215b22b5ae9258e77414153fd083dd091c46817e48164400f4100be2b0a410094100541001c4e00e8a364ac314d4294a11de321c4a117c560ad15b4d14ad238acdd58d40183ca0824ac75e8d7340165cbc64d206322562e9058e7649d0d364ac31e513043f294011de1e1c40117c4d0a4a0b44a08d4a082425604a0584ac494963d4a01f4d81c4960a40a04e8fb4dd485e8e8242e61e8d58e8c49e48414961d2361c42e134960fcac0d4ac0bddf0a4850982d0549601c4c004ac0be310a84d05c55004a0824a0634965f4a05842e3e4963d496234d81c46812496114960a496074d78249f5b4d6584d52f4d50a4d5004a8b41508d4ac894a88248e6b48e6741f6048e5f4a839233384ac23232224a81c4280a4ac074ac04e54b4e53ad234ac14f854ac83231824686182d5dd2d5c2295b2245ae8b58e754182d3fd9b3d4ac0be0a0a47c0982d0582b01c4b00e8a36e6c2f4491de301c44917c540ad10b4d0fad22faccf38d43583e8982d09744076940765cbb64c6d6322362e8858c6d4940747c6d45d0d36d092f1f82e4071dc9e1c4071b407174070bc050acbf3dcc436e872fcc227cc31c46817e86164d20f4310be2d0a43101c5000401b44a18d43189401824016b40067406604005f401584ac51404491f7484103d435364ac304ac204001c4000a40007e6382cc25be85584153fcbd3de611c46817e56164470f4100be2b0a410094100541001c4e00cc0b4cbfad22daccb9854008322c82cbd7422b724686dd2d6be2c58daa414063fd283dcbc36d2d2fcba271f626cbb1c46817d2d164470f4000bd290a400094000540001c0400831b484d8d14e8c84d858908282d6882d6082d5fdac5e87a1c47c1a82c1683a0a82b00c6fb4d1e8d14d8ce8385c6e8240071c6c6840061c6c60c695f1065ed205822951c6849c6d3682d311ee3043f29e842843c21cac204011dd901cc661a40117c6616401134010fc780a40101c6500cc067e8258e5951e6b49e7f364ac31e593043c294011ddfd1c4010bc510ae8158e8051e6a49d5c364ac31e583043c294011de2c1c4010bc820ae8282e7d63e815840047cbc45e7e364ac31e573043c294011de1e1c4011b401174010bc4d0ae59822225be805882c3f0553d4ac0be0a0a47c0982c0583a01c4b00e7f82cc363d5c5840747cbb45e7e36e612f4071de2f1c4071b407174070be7b0a850670536687a1c8030acb96705166e7d5822251e6949cc336850311ed304d0294a11de2e1c4a10be7c0ac5182c505fc8258406474063fe7a39c4d36c4b2fc2d27e7b1c42617e55164280f4000bc040a4000540001d2800227822215b22658d2847d283f0503d225362242f206272231cd2d171ec16e790f1cb0b1c80ac6609c6605c78012200024db424cad24bac14c852488323e8223974e406d2356bc6c61c695d22a5c2285b21f5a23d5821a41c6c3f1053d237362302f205271f52622e1ce40171eb16cb80f1ca0b1c70ac6909c6905c650101c00e7677d9a58427534364343937d873643929c4a0ae756f4271dc101c4270fc4900c6d77d9a58d995140737d963640729c480a40183e7882e777c468754015ddaa5ce7658e7551e6049c6d364273143f214011dd901c4010fc470021a6f21d5821c511f44921b36e4131d6f211c61d1c51cc960f01b0021282d0c7920478da66920c58e4953d8c43e29371c136d5b2dd5b29c8f0b01a0a40e3640e0a4100741059217584684b4103bcbd3ad991c42a0fe7400d214d2164cd943646831411214041dc121c4040fc0a00e623de733642c2943c21e720a4040541001e3f00e68771f976da567e64584ac5340f43e703a42d371bf3642d29e71202141ec3c0ae7004e6e8243a7d42a6d49a59e275849a4f49a4b42a1dc461ce6d5842c4b4713bc451c42d0f404011b0002128214b6320b58d5d53d8b43d8b3be28371be36d5a2dd5a29d5a212111fc8e0b0190ad8b05d213342d1dc121c42d0fc0a00 16 6 8 10 2 6) (i - 528) t
      else
        if Nat.blt i 624 then
          (dagLookupFast 0x879109ae0c3c00c7b66f415dd5bac7744ae599bf637076bd2d515a24332964ccc5a1805adf15916ae9d53529684fd89c99314246e4426849d0521fe63d546e64c2d170a2ada4eb87ef8d35169e254045287a80b220dc41248012 0xd2a4de99364ac31412294011dd871c40117c5f0ae9077e98584a8534364bea43a43937e053643931ea520c601cea40ee9a8243a7d4a2754a359e06584a353c613626c8215b6b25458e5a53d8d4bd8d3be3b3718a36d5e31d5e210291cd8d0f26f8226e7d269752516d16a6515a6326d5926b58266532374f21d4b0ec43253361f0310d8291d61d1891c0ba170280ad2a334391dd871c43917c5f0ad2a58d0851d214140037ea33640021c691f4000be3a0a40005c04002695820f41268191d50b1880ac960502700d2a334391dd871c43917c5f0a4015840449e6f484103d4000a40004d2a58d0851d214120e40400372653640021c691f4000bd290a40005c04002665820d41264191d30b1870ac96050260025e82e5471daf69e361d1861cd6b1bd5917c920b0250ae40454ac0bc100a82d05c0c004a81dea21c844174ac13ea1124a00fc490a41105e8b6fdae67260384a81de021c84417ea00ec5c0ae9f0443a37e043647b3543a3140f1dc5e1c4a637e0336890314a825e80244e221c5d1c40f0f25e821596325d39de61d1851cd6d1bd5d17e9e0fc910b0240ae9d05262822617d250651675d1565b25f5925c582304721c4310c3f0eb3b1d00b1830a0ca090b905047010230025782d1079cb1712555820c51e353718236d1035d1031c901d0221cc6d4de9936d942f4071dd961c40717c0b0ae8877dad6fe9858e645143537dfe3643531e8820c571cdad0ee9a82e6e7b43759e015843757437534a237c5a36257821556b2545820b51e343718136d5c35d5c31e9c21c8c1d0211ce9b0fe9a824378143759e005843753c5936e9a82dd77343759dff58437534e13bc58364a22125582e997dd9a75d9a6d1546be985925458d0d57d9a53d9a4be333718036d0d310201c25a822597d24f6d1666515363258592565822e4f21b4b10a470ea432533620a2f1cf1d17f1c0c91b0b8170460b01f0ad9a58403534364343937d873643929c4a0a4031dc101c4030fc4900d9a58d995140737d963640729c480a25158250512094924f36c9831d6f211ce1d1cd1cc960f01e00401b5e95b4d18a64ac9fe8f9d400934018fcc08ec6f8d2278ccec67d1558e5451d0c4920448d10364ac31e543043f294011ddfd1c4011b401174010bc510a431b524ab4d179e23c9c46897e979542f8b43187cbf86cee8522d84d2c3dd1436e532fd0b2720326d0f1c46817e53164650f4310be2d0a431094310543101c5000238362342f2082722f1ce5317e960f1cc0b1c90acee0501d00431674315f4a1584ac5149d49202484483d4de364ac304df204310a4310743104400b442fad400824157423b7242e6b4065cd285a4682f41027201264071c468164060a401ee431e724ae6401bf431bb410a623aa44ac9d400914008e4018d22c8c401824016b40067406604005f1b35e401584ac5140449200484103d435364ac304ac204001c4000a4000724906400044a18d4a1824a16b4316742f604315f4a1584ac5149d491ff484483d2433c4de364ac304ac204311c4310a43108431072400643104401b44018d43189401824015848e51404491fe484103d43536460304001c4000a400074060049482494634195f2445e494584ac554944941a3e4193d4ab364d524496204191c4190a4190741904419394193641b1c41a0a41a004485b448584dc2f2442e4dd1c4db1644a0a44a00404b44048d4488924388404824046b415604105f4ac51245504c8364ac30496204101c4100a41007410044a0b44a08d496894a08242e604965f4a058233504ac494963d4ac2f4d81c46812496114960a4960740a044315b43158431364dc2f448274491c4db1642f0a42f00401b44018d4318924088401824016b406604005f401584ac51404491fb484103d435364ac30496204001c4000a 15 5 8 10 2 5) (i - 576) t
        else
          (dagLookupFast 0x603ed5752c94ac4adedccf45e4a7bd0d86ae2390d24262009 0x2748224d711126926f58262512184925a361f2310da291dc1d1901c0cc1b0bc170490b02f0a401584ac5140449217484103d435364ac304ac204000a4000740004d283dcbc36d2d2fcba27cbb1c46817d2d164470f4000bea90a40001c04004008327c82d08744686de406b4005dd285cc695b27b5ad2a36e402fd212721626c6d1c46817e40164400f4000be3e0a40005c040027a4526e362612f215272591ce4017cac0f1da0b18f0ac690502e00ea45826050e7049e422f4a81de081c844174ac13e40124a00fea70ec630a41205d8204e2c6fe2c5fea558ea051e714921448e883642731ea83043f2943c21ea7204011dd1f1c40117c4f0a40105d2b044000116d00ea458e9f51e7049dad3684431d82204011dda41cd2b0e23d6f1106726d5825f512134925836e4231d7029278201d81d18e1cc99172770e02d0a2760426c8225e7b2127325758e5f53d8f4be3d3718d36d6135d6131c931d02c1cd8d8225d7ad8b73e5e514a637e0736830314a825ea6244e221e5c20c621c4360fcb00ed5e82e9e7bd5a7321172e9c5843853e5d524744b4713be5c3a43937d533643931c071c4390fc6e0e401011b700d8d82e9d7bd8b73e9b5883053cb03a43937e0736c6e202748215c6326b5825c5121049256361f1310d929273211d71d18c1c0cb1b0bb172720f0480b02b0a2710526c82d157925558e5b53d8e4be3c3718b36d5f3102a1c 13 5 8 10 2 5) (i - 624) t)
def s30Data : Nat → Nat × Nat := fun i =>
  if Nat.blt i 320 then
    if Nat.blt i 128 then
      if Nat.blt i 64 then
        decodeNode 10 23 0x49887892c0f0c621e18803c1a406433e0c864c191880371a006e31a0c80901a81083218a06601e0c8012008048307a2004c3f009872013d102c61c004f440a587014a4b00231f804633009e881230e024312804f440818701024b02031000433f009e900e8cdc02199804f4405d8700ba4b01731b02e3250086360118c01418a804f4402de8808b0e00b49601662502cc400598900c0148163140098700298940531000a3250146280281040201b8040130080100080fc00 (i - 0)
      else
        decodeNode 10 23 0x140fec391f8c4a281880501928a0c3d1e00483cb0e47818d0a06301d862a280c505001f0a003d14004c3800407061c8aec3815d2642ba4b0573100d663315c0603380a0670080cec39198c4a2b9880571928ae02418402030b0e46018d0ae63017862a2b8c50570148ae3141680222b8c50580040ae03c140c4a288c68513128a431a1480782880c85002009604013804c258d204c00409600f0064a0193d103249886492c0c8c62191884329280866200c8694193d103c (i - 64)
    else
      if Nat.blt i 192 then
        decodeNode 10 23 0x32417e3142f802600c9404b7a2096c3812d26225a4b04b31889662612d2785a98844b31009634a12c69225bd10a361c14693128d2585198c4a331314693c2a8c42519880a319a94662029863a519880a418a14634812d262501898a019f09664827863c25bd108e014136f44268c4a473d109818d11c010259e884800a093008126f44248c4a480c689002411c03c238084258d208c020896f4414187a2800988861c8a0c381412642824b05031010663314187a3f00c07f (i - 128)
      else
        if Nat.blt i 256 then
          decodeNode 10 23 0x3241fe3153b9e907e8c50ee3129de6203bc6287c8cf4ef7a21ecc3c3d866a77b0e0f431a1e63253bcc90788c54ef18a1de0483b806e00b0e0dc4989b892c370c626e1880e83139b803439987a7130f0e40191c4010388c426e1880dc3101ba6203786606e8078dc019803250339e886730e0ce31899c010358c42671880ce1a499cf44348084671880d000f19c00833803600c940be7a217c9312f92585f24c4c749618e6482f8c40629898be4a41863312f92a8608c54be (i - 192)
        else
          decodeNode 10 23 0x1a27ec3d4d527a9aa4f13502726ac3c4e80829ab0f13801926a01d4d40249a9885147a2258c384b12629624b12c49825e0354b003a9600252c31022892c4a92629224b12431024e631490c429218812401aa2892c48803e8a30e115498a2a92c454c628aa4f11c310a2ac384592628b24c11801aa2c01d458c408a80211401e8032503b9e907730e0ee31021e63d3b9e90869894ee7a42166203b8628848cf4ee7a220cc3c41866a773d210261c20663440864a774950ff (i - 256)
  else
    if Nat.blt i 448 then
      if Nat.blt i 384 then
        decodeNode 10 23 0x3102d803f5b006eb600cd6c7a22e8c385d0c4aba30e1764962ec6205d8c48ba188174014ad89305c8036b6192170009ad800f5b0084b680256c18a002c38579258b480a168498abc92c578c40b2807164318abc010588c42af18815e3102be01e57807e00bd11147a22b6c38451e88abb0e158014aae931451e88aa30e15449622801054a4a0a6c94150498a9a931538690a6990d147a228cc38519e88a4a5094649628e01d518c628a4941431a428694e504c40a0989d14 (i - 320)
      else
        decodeNode 10 23 0x61cb7ac386f5258de98c192313b24626648096c9010d9261c35e63d6bd278da9895af19ab5e6346c864ad7a4b1b019235e042648698d680fd92498b4e02a6a9260d39891a802134e035648668d2b0f1a31a0346027649260cd0071a0318b34625668c48ce81099a49833603566804cc9195198009b24930658680ca0c7194007b2400e64862a00bd116c61fad8c395b1e88c6b0e16c7a2314c38629258b618fd6c319ad8f44611870c2007584312ad8f44601870c024b180 (i - 384)
    else
      if Nat.blt i 512 then
        decodeNode 10 23 0x20bf60357ecc48fe8075fb008bf6c387d9258fb1881f661c3ee0327d8c6cfa18cdf4192803250779e88ef30e1de7a23d803d7b007af680f1ec3213bc631779e88f48d09de198bbc030798c78f28c55de61c3be63177c084efa4c1e001abbe31477863600c941920203b6f4b648018ecbd15927a2324c38649296c900a1d449fb24029744050e8a4c59249632464b648c94c94951cb1a4396643649e90e40cf1c832132463f648c7cc90cf1c44a1386631649e88de8031c0 (i - 448)
      else
        if Nat.blt i 576 then
          decodeNode 10 23 0x8c7ef4487d8710fbd223a008476f448e927d0fbd223849643e6208d8c7b0fbd22310184640288c9e891898961f7a445e62087de9115bd122b49e45603e87d2631480f61f7a2440c388812591018962031044093188807b1000222001e43e3370058710d24c61a49643464186866600bd11f461c42e63485987efa00921461cbe8f4484404b08b0e1f449fbe8628839266fa3d120b61c41692c7d0c7efa3d22067a240c03c818c6efa3d11f661ebecf4880402100b0e5f6 (i - 512)
        else
          decodeNode 10 23 0x1e8800bd127b01e4f63359e987e00809a7600d4ec00e9d987200bd1271013ce201b9c401f38b0e0017a24d6c3f9ad87335bd126c61c4d692c005871340c766831f802c38991259328c7664319802f4497187f2e00c26061ccb8f449740632eb0e25c312802f4494d87f29b0e6537a24aec3894de892a30e2544964a662000587127a4c64f49649e33f0064a10fbd261f7a443f25492402124bd161f026c7e0418fd261219892440264860358fc04d1f813240 (i - 576)
def s30Tags := dagTraceTags s30Mask 256 (dagTagBases s30StockWords 0x1e001f03f0e0384400102c79c7712f062064920d26854662419804ba583587449dff9ff38f983f73e1d33365b54c8d852d047ba3fc5a5bfebfda791f6165ec33738058ec4ef624be11928bd18929b8601b55a64fde07b0c8b54bc932ccfe49166e78648a70e7d2adcf294e9b66f723ffbbe883dda7cddd94e231eeeb3c15f7ef097610570f001b0390449066bd0cd504e09f5410512a297d12d61015e2ab9cb9808400740155801073669012488ad0dbc2fb8cfccbafbd0dda04f14493da7bff 0xfdc1fff5edf17e65735abcbca7f8af5e9a6c12cff5cd6f73f99805be58b5bf6645cd0ab1cbc7632071021b45015c8194bab411a39ccf5a10bb82391e2024ee3737ee42ac47ff2deed2b0cfc9c507f8c133b2bf7fda23d4cc674bf932ecfec91f656c26bad2e7e103e2010f61f6b711b1fbf893782e6ed19ce2127a9b3c17f6bf39fe36da7fe6bb0f9ac1a767fea75ca7e1dcd37c7b22f9fd52d67a977cbbdcb9fca94d7d8bf542b177721a1443dea75f9ef728e7dfedafddf990f14c93f67f7f 256) 11 s30Data
def s30States := dagTrace s30Mask s30StockWords 11 s30Data
def s30Active : Nat → Nat := fun i => unpack 0xf8df03e37c6fa5f4be97d0f81f4be97d2f81f0be17c2f85f0be13c2f8df1be17c2fa5f4be06c6da1b43606d0d81b01607c6fa1f03e07c2f85f09e03c2f8db1be37c2f89712e37d6f85f03e1442e80901a17c2f8084be17d2f81348217c0d8570be17c2f89300e01c2d85b12e17c0b85f03607c2d85f03e07c0f81b03e04c0b81f03e17c2fa5b4be97d2f81b23226c6da1b43606d0d81b1b686d2d81b03602c6d8938b606c2d81b02606520c5b01210600c0108206d0d81b08206c0da5b01617c2f85f03617c0901f03e16c2f85f01603c2f85f0be17c2fd4aadc17c2f85f1be37c2fa5f0be17c6f85f4be03c0785b0be37c6f8df0be17c4f81f0be97d2f8450be17c0fc1103e07c0780f0be17cef85f0be17c0185b0a21442d81103617c2865fa9616ea5c5d8bf53c0180f0be17c078230b602c0185fa9753c2f85f5be1742f8500be17c2f81f1be87c0f81f0be17c278df4be06c0d80f01607c0f84b01e37c2fa5f0be17c2505d0ba13c2604f09c03c2f85f5be17c2d85f01e17c0d85b0b617c0f85f0b607c2f85f0be17c2f8570ae15c2981b0a614c2b8570ae0602b8410a606c0f8570a614c2885302e15c2980103414c2b85700e14c2b8570ae14c2b8070ae15c2f8570ae15c298570a81582b8570ae15c290570aa1482b0570ac17c2f85f0b617c2d81d0be1740d85c0b81602f85f0ae17c2f85f0be17c2d85b0be17c2f85f0a217c2f85b0a216c2d85f0be17c2f85f0a615c280570a215c2b8510a614c288570ae15c2f85f0b617c2d8160be018298040a817c2f85f0bf1442d85f0be17d2f85f0b607c2f85f0ae07c2f85f0be17c2f85f4beb6d6f85b0be17c2fadf0b6b6c2fadf0beb7d6f85f4be17c2d85f0b613c2f85f0be07c2f81f03e06c0f81b03e1342f85f03c2400b85903e07c0d81a03e15d6fa5f0080282d80a0be0402b8000000080981702e07c2f81709e13c2b84c0be13c2584f00817c0980400806c2584f0960480001e09e1142f84f03e15c020100ae15c0985700805c0200400000c098170260000000602e1142b85702c0400b81903e05c098120260480b81f09e13c2f85f0be17c2fa5f5b6b7d6dadf0beb7c2f85f0b617c2d85f0be17d6f85f1beb7d2fa5f0beb7d6f85f0be37d2f85f0be17c2f84f1be97c2d85b09617c2f84f09e37c6ba5f4be16c2d84b4b612c2f84f0be17c0885f09e12c2784d09e13d2fa4b49e92d27a4f4beb7c2780f 11 i
def s30Check := dagGuidedNode s30Mask s30Goal 638 s30Chart s30Cuts s30States s30Links s30Active s30Sample s30Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Roots : dagCheckRoots s30Mask s30Goal s30Chart (dagKnownCloses s30Goal s30Cuts) s30Witnesses (dagRef 638 s30States #[] (dagActualLinks s30Links) 0) s30StockWords 11 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block0 : treeBlock 0 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block16 : treeBlock 16 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block32 : treeBlock 32 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block48 : treeBlock 48 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block64 : treeBlock 64 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block80 : treeBlock 80 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block96 : treeBlock 96 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block112 : treeBlock 112 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block128 : treeBlock 128 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block144 : treeBlock 144 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block160 : treeBlock 160 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block176 : treeBlock 176 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block192 : treeBlock 192 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block208 : treeBlock 208 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block224 : treeBlock 224 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block240 : treeBlock 240 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block256 : treeBlock 256 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block272 : treeBlock 272 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block288 : treeBlock 288 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block304 : treeBlock 304 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block320 : treeBlock 320 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block336 : treeBlock 336 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block352 : treeBlock 352 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block368 : treeBlock 368 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block384 : treeBlock 384 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block400 : treeBlock 400 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block416 : treeBlock 416 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block432 : treeBlock 432 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block448 : treeBlock 448 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block464 : treeBlock 464 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block480 : treeBlock 480 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block496 : treeBlock 496 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block512 : treeBlock 512 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block528 : treeBlock 528 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block544 : treeBlock 544 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block560 : treeBlock 560 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block576 : treeBlock 576 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block592 : treeBlock 592 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block608 : treeBlock 608 16 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block624 : treeBlock 624 14 s30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Blocks : treeBlock 0 638 s30Check = true := (@treeBlock_merge 0 320 318 s30Check (@treeBlock_merge 0 160 160 s30Check (@treeBlock_merge 0 80 80 s30Check (@treeBlock_merge 0 32 48 s30Check (@treeBlock_merge 0 16 16 s30Check s30Block0 s30Block16) (@treeBlock_merge 32 16 32 s30Check s30Block32 (@treeBlock_merge 48 16 16 s30Check s30Block48 s30Block64))) (@treeBlock_merge 80 32 48 s30Check (@treeBlock_merge 80 16 16 s30Check s30Block80 s30Block96) (@treeBlock_merge 112 16 32 s30Check s30Block112 (@treeBlock_merge 128 16 16 s30Check s30Block128 s30Block144)))) (@treeBlock_merge 160 80 80 s30Check (@treeBlock_merge 160 32 48 s30Check (@treeBlock_merge 160 16 16 s30Check s30Block160 s30Block176) (@treeBlock_merge 192 16 32 s30Check s30Block192 (@treeBlock_merge 208 16 16 s30Check s30Block208 s30Block224))) (@treeBlock_merge 240 32 48 s30Check (@treeBlock_merge 240 16 16 s30Check s30Block240 s30Block256) (@treeBlock_merge 272 16 32 s30Check s30Block272 (@treeBlock_merge 288 16 16 s30Check s30Block288 s30Block304))))) (@treeBlock_merge 320 160 158 s30Check (@treeBlock_merge 320 80 80 s30Check (@treeBlock_merge 320 32 48 s30Check (@treeBlock_merge 320 16 16 s30Check s30Block320 s30Block336) (@treeBlock_merge 352 16 32 s30Check s30Block352 (@treeBlock_merge 368 16 16 s30Check s30Block368 s30Block384))) (@treeBlock_merge 400 32 48 s30Check (@treeBlock_merge 400 16 16 s30Check s30Block400 s30Block416) (@treeBlock_merge 432 16 32 s30Check s30Block432 (@treeBlock_merge 448 16 16 s30Check s30Block448 s30Block464)))) (@treeBlock_merge 480 80 78 s30Check (@treeBlock_merge 480 32 48 s30Check (@treeBlock_merge 480 16 16 s30Check s30Block480 s30Block496) (@treeBlock_merge 512 16 32 s30Check s30Block512 (@treeBlock_merge 528 16 16 s30Check s30Block528 s30Block544))) (@treeBlock_merge 560 32 46 s30Check (@treeBlock_merge 560 16 16 s30Check s30Block560 s30Block576) (@treeBlock_merge 592 16 30 s30Check s30Block592 (@treeBlock_merge 608 16 14 s30Check s30Block608 s30Block624))))))
theorem s30Known : Known s30Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s21Stock) s29Stock) s20Stock) s28Stock) s18Stock) s5Stock) s27Stock) s25Stock) s22Stock) s14Stock) s10Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Stock : Lower s30Mask s30StockWords s30Goal 12 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s30Known _ s30Roots s30Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s30StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1537187831607146680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  intro t h
  let raw : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
  let goal : BitVec 64 := 0x155530303fff38b8
  have root : Lower (fullMask 64) (raw.map BitVec.toNat) goal.toNat 12 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s30Stock
  have size := hcsLower (n := 6) raw goal 12 _ (by decide +kernel) (by decide +kernel) root t h
  exact size

open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [6, 4]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [8, 5]⟩, ⟨.or, [9, 1]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 2]⟩, ⟨.and, [2, 3]⟩, ⟨.or, [9, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 7]⟩, ⟨.or, [16, 12]⟩], 17⟩
end PEqualNP.Outside.V_meta_130001__k12_aux

open PEqualNP.Outside.V_meta_130001__k12_aux in
theorem PEqualNP.Outside.V_meta_130001__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1537187831607146680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (1537187831607146680 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  exact ⟨⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩, lower⟩
