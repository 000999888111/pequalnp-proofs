import PEqualNP.Defs

-- SPDX-License-Identifier: Apache-2.0
-- Generic checker adapted from public proof V_meta_125790__k9 in pequalnp-proofs.
-- Instance data and circuit generated independently.

namespace PEqualNP.Outside.V_meta_127130__k12_aux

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
def sGoal : Nat := 0x3f3f002a5555406a

def s0Mask : Nat := 0x3030303
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [0, 3, 4]
def s0Fact : Nat × List Nat × Nat × Nat := (s0Mask, s0StockWords, 5, s0Goal)
def s0Witnesses := unpackWitnesses s0StockWords [512, 262665, 524817]
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s0Sample : Nat × Nat := (0x30110c0242008008003019080443008008440209, 9)
def s0Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x1044104500012441010 0x0 0x0 2 1 (fun i t =>
  (dagLookupFast 0xd1 0x1b8ba4520d0007 4 3 5 2 2 3) (i - 0) t)
def s0Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s0Tags := dagTraceTags s0Mask 9 (dagTagBases s0StockWords 0x7732823 0x469ab9b 9) 4 s0Data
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

def s1Mask : Nat := 0xcc000000cc
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [0, 2, 5]
def s1Fact : Nat × List Nat × Nat × Nat := (s1Mask, s1StockWords, 5, s1Goal)
def s1Witnesses := unpackWitnesses s1StockWords [1538, 263687, 527398]
def s1Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([(0x80, 10), (0x8, 13)], [(0x4000000000, 29), (0x400000000, 26), (0x8000000000, 14), (0x800000000, 11), (0x40, 5), (0x4, 2)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 5 :=
  dagShiftLower (width := 64) s1Move s0Stock (by decide +kernel)

def s2Mask : Nat := 0x3000300030003
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [0, 4, 5]
def s2Fact : Nat × List Nat × Nat × Nat := (s2Mask, s2StockWords, 5, s2Goal)
def s2Witnesses := unpackWitnesses s2StockWords [512, 262673, 549393]
def s2Cuts : List (Nat × List Nat × Nat × Nat) := []
def s2Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s2Sample : Nat × Nat := (0x6011108446211180804220080440211, 7)
def s2Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x1044124410101441010 0x0 0x0 2 1 (fun i t =>
  (dagLookupFast 0xd1 0x178b556b290007 4 3 5 2 2 3) (i - 0) t)
def s2Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s2Tags := dagTraceTags s2Mask 7 (dagTagBases s2StockWords 0x1f2d35 0x339f3 7) 4 s2Data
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

def s3Mask : Nat := 0xc000c000c000c
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [0, 4, 5]
def s3Fact : Nat × List Nat × Nat × Nat := (s3Mask, s3StockWords, 5, s3Goal)
def s3Witnesses := unpackWitnesses s3StockWords [1538, 263699, 550419]
def s3Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([], [(0xc000c000c000c, 2)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 5 :=
  dagShiftLower (width := 64) s3Move s2Stock (by decide +kernel)

def s4Mask : Nat := 0xcc000000cc0000
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [0, 2, 5]
def s4Fact : Nat × List Nat × Nat × Nat := (s4Mask, s4StockWords, 5, s4Goal)
def s4Witnesses := unpackWitnesses s4StockWords [9235, 287798, 535606]
def s4Cuts : List (Nat × List Nat × Nat × Nat) := []
def s4Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s4Sample : Nat × Nat := (0x66361985c6413190d824131984c2c360b05c6637, 9)
def s4Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x4f3d962d964f3 0xdf34d6df24d2 0x0 1 1 (fun i t =>
  (dagLookupFast 0xd1 0x7cb6924a4007 4 3 5 1 2 3) (i - 0) t)
def s4Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s4Tags := dagTraceTags s4Mask 9 (dagTagBases s4StockWords 0x7a40d89 0x4974edb 9) 4 s4Data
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

def s5Mask : Nat := 0xcc00cc00cc00cc
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [0, 2, 4, 5]
def s5Fact : Nat × List Nat × Nat × Nat := (s5Mask, s5StockWords, 9, s5Goal)
def s5Witnesses := unpackWitnesses s5StockWords [1538, 263687, 525843, 789542]
def s5Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact, s3Fact, s4Fact]
def s5Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s5Sample : Nat × Nat := (0x64171901c46361185c24260901c0c220905c0c13118dc0c36190dc0c170189c24221909c46261181c2436018886626118082c26190082c131981c66361985c46130b01c64131909806021989c2402190d84627198dc0c020b0d80c261908824130301c2c171188866130181c0613, 49)
def s5Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x14c309220924c309c308604f3d960086db221c688331c68832dc308629c308635c308631c608319c308611c608321c608301c608311c688301c688301c308610924c304d208311e308621e308614d208324d20832db20863db208641c308610865c35d964f344c309200924c331c308615c308608831c624c30924d964f318831c620831c610831c625c308620861c320865c300865c300861c310861c300831c611c308634c309221c3086 0x5c30b21c30925d69b2de31c6df31c6df24e35c69b2df31e3df31f2df31d68b29964c3096df34e3de34d2df24d29c30b2de34f24c3086df34f24c31c69c3092df34d6986092db24c3d961c3d861c3df34d21c34f3d86092d860a38b2d965d6db2db28a3986083d86083df34c3 0x1230825645828c98913e48405ee3c25c081679f1821247d12587677617aa7637276866e724d6636074844815e53c059f3d145154244058055f1112642625004c246048545f24245324140110104e1133d238124e3513022c22810022400012111d00ca18f0491441000c0080043042040041000 6 6 (fun i t =>
  if Nat.blt i 48 then
    (dagLookupFast 0x8a89888887c38703844b82c6800b7fc17e467c097753735072c2724270096f826d496911658e5d615a0d564f4e604a8f469044c74013391c3882358c340630102ccd29cc21621c1518cd180314cd13c4118910c310420c500ac6059500550001 0x51d8474540c14b3a51b6472b4b20519c450a51d842d2d050524a48ba56275195450a533655a0459c559c551a460a51b71636523115af472d51a914a0d99c4697408b038a53b653af54ab431c448a448048d84b4e544548b648b414b24b11400a400840044100539c53b713b644ad53a9538bc48a49d84746473e403a493640994091408a408051d9185852575253174e40c751c3143a51b717b616b415324a2d51a9131ecd99498b030a1284443710b6423542314429d92742254421421d029c49974213440fc38a530542014458421c44365316443710b6423542314429421dc41c4917d9844ab6430a43b7d9364ab54ab14aa54a9d021c4a930f80d8b711b6d035d031d02dd029d8a1111d101cd01bd017d88f0f0d068b018ad805010048d840cd403a48b948b640b3412c421c409a5292400a4007400441004059c058414f414b4747cac540c340370e3641354131d7af472dcaab40294021d520d49f401dd71c849bca9940174113d392400f408bd00a4089ca8840854001c9804037c3b6512d40294125d6a44021520bd00a408940854001c18048d848c941464045403a48b948b65233489f429c4112400a40044003400048d9d35840574053524f48cbd5c94047d546d4c548b7d6365235d2b348b1402d48a94025d4230d2248a1519dd01c499b49975213d212488f488bc10a48810c804059c3d8cf5284c74043413fd3be403bc78d4a0bd00a4a094c054001c90048d9d358524f48cb404748c3cf3ed2b3c7ab519dd01c4a1b4b97d212488bc10a48b650b3489f421c400a400341004037d1b64135d1334131502dd0ab41254021401d0a9c501b4113cf92400fd00a49894001c18049d9cc5846d749d340cfcace49cbcf4acec90a4840c740bfcabe49bb4a37cbb64a354a314a2dce2b4a254a21499dc71ccd8acb034981c8804f36408a40b709364eb540b1472540a14d1dcb9c4e134d8f4081cc8040b7cd36472540a14081cc8049d9cc584d5749d340c749c3cabe08bc4cb7cbb64c2d4ba90822cb19498bc08a4b5849d5404e48ca423649b449b049ac4891488d488748834000425842ce42ca42c642c2423642b442b04a9f408d4083400048d907584057405340cf48cb4047c9c648c3c142403fc83e48bbc7ba48b7ca364a35c73348b1402dc92c48a9c128402548a1499d069c499bc89a4997c0964993c712498f48b7c6b64535c5b348b1402d48a9402548a1459d029c499b49974013458f488bc38a488948854001c18048b7c6b6453548b1402d48a9459dc41c491b4917c612488bc18045b64330459c4537c5b641b1c52f41adc4a847254521049c468f038a4089408145b6462f44a0459c45d8454e403a45b6453403b2c49e40994084443643a7400a43b64300423702b642b542b142ad42a94221421dc41c429b4297420f020d428b4085c1804037c3b6412540214001c180c33705b6c1b5c1b1c22dc129c1a5c121c29d051cc21b0419c117c193c10f030b018ac089c085c00101002737263625b523b120ad1e290da50c21231d219c1d1b191918970b930b0f120b0e8a0989078506010080000f 16 6 7 7 2 6) (i - 0) t
  else
    (dagLookupFast 0x32c5e20eb3455c2a8eace4e990f2f0e42743938118f535d84b78e6996b969604aa86538699390aa1eca361e6714b0792cd20163628622898b0c1c10200e48007 0x40584b4652bd403648ac512b1caa4111400d428a410048d848c940454042413e403d48b640b3412c421c409a4092400a41004057c3d540532551524fdf4d48cb204940470e4548c3d34148b7e3b652351c3348b1402d48a9402548a1519dd89c499b499740132812518f488bc30a4889c78848852784524d404548c148b65233421c4112400a40084004d33722b6df351bb3d331c3add329c3a5d321181d119ccc1bcc17c393e60f070b058ad309d30526810100c7b94037c3b6e4b0512d402941254021520bd00a46894d054001c180524d5233402b24aa421c400a540840365199420a413724b64fb54fb1d6ac51a54121411de59c5813470fe5075301d00040592558e4d651474043e141413fd7bd403bd22bd219cf112410520bd00a498949854001c18048d9d358524f48cb404748c3519d111c4a1b4c97488bc28a533710b64f354f31e42c48a553214b1dc69c4b134b0fc38a488144b7e436512d482544a10f8a57894481c600e3b722b6e335d631d72dd629179d101ccb9bcb972212ca0b050a010051d842ca40c551b65233519c41124291450a4088408452592158514f514b473fcabd40bbce395237df3651355131e0a84725caa35221521de31c511bd2198493520f170a40894081c2004b584b561a54e2cc40191f184011488a48844037e2b6412540214001c1804036401c410e41371f364fb54fb1e22f4fad4fa9cfa7411de19c4f9b4f97410bc80a48d9205840574053e151e0ce403f48bbd5b948b7d636deb419b21faa402548a1cf071e864881c1004037c3b6502d4125e0244021d00a40894001df805259df58cf521dd0d24a5147dec284bf523bde1fd28d168a4a094a01c20053b653af54a3431c44805251524d53ca1a4840c551c151b65220519c511253911c90450a51084084dc3656a951a1dd20161c499b5213dd91498bc58a520949855201509ddd1c501bdb964093dc92508f158a49894981c50051b7dc365235db30492d51a9d99c491b490b048a4ab650a05391538a538453b71a3653b1dbaf44a553a1da9fdb1c8d0f5381c4801c371bb6d2311b2fd22d19a8caa5d2a11a9cda0f150ace09c701040048d9d358cf46403f48bbcf074881c100535851d6165413c049b34223459c49965183535851d648c249330fa2459c4916 15 6 7 7 2 6) (i - 48) t)
def s5Data : Nat → Nat × Nat := fun i =>
  if Nat.blt i 64 then
    decodeNode 7 19 0x3287b258f8041e993819307663e04071cc96b392c66c4acd8819c96343266663a04c6c0e1c2592c4ac6c958a92c962b62556c50958a148192592c4e04894039298a8192c3cc427a4b10b101e0083e03278c500c961c02b0205064020c8138101f0203605880ab181401303258480d080141000f038703588068048192c04c4009880498e826280e62a0a4b0200c843140401008020080780 (i - 0)
  else
    decodeNode 7 19 0xf4f00e9f25a040266c960162b03871224b2480e4862702c42064b2200f446200387108cac0e1c3d (i - 64)
def s5Tags := dagTraceTags s5Mask 49 (dagTagBases s5StockWords 0xf051cd7b5c46668995fbbab500aa00a100e606089b8f1980f 0x2a77ba215dc458fc105d0a957f5f7a9d57665abba81bc9877 49) 8 s5Data
def s5States := dagTrace s5Mask s5StockWords 8 s5Data
def s5Active : Nat → Nat := fun i => unpack 0x7ff8fc93ebbffcd7fdedbad9bffbfcf6fb5df6d7f3fe42e96fff17e6d14c0 3 i
def s5Check := dagGuidedNode s5Mask s5Goal 81 s5Chart s5Cuts s5States s5Links s5Active s5Sample s5Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Roots : dagCheckRoots s5Mask s5Goal s5Chart (dagKnownCloses s5Goal s5Cuts) s5Witnesses (dagRef 81 s5States #[] (dagActualLinks s5Links) 0) s5StockWords 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Block0 : treeBlock 0 16 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Block16 : treeBlock 16 16 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Block32 : treeBlock 32 16 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Block48 : treeBlock 48 16 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Block64 : treeBlock 64 16 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Block80 : treeBlock 80 1 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Blocks : treeBlock 0 81 s5Check = true := (@treeBlock_merge 0 48 33 s5Check (@treeBlock_merge 0 16 32 s5Check s5Block0 (@treeBlock_merge 16 16 16 s5Check s5Block16 s5Block32)) (@treeBlock_merge 48 16 17 s5Check s5Block48 (@treeBlock_merge 64 16 1 s5Check s5Block64 s5Block80)))
theorem s5Known : Known s5Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s4Stock) s3Stock) s1Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5StockWords s5Goal 9 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s5Known _ s5Roots s5Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s5StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s6Mask : Nat := 0x202020202020202
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [3, 4, 5]
def s6Fact : Nat × List Nat × Nat × Nat := (s6Mask, s6StockWords, 4, s6Goal)
def s6Witnesses := unpackWitnesses s6StockWords [521, 262673, 549393]
def s6Cuts : List (Nat × List Nat × Nat × Nat) := []
def s6Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s6Sample : Nat × Nat := (0x188a462191c8a462110084402091c8644229, 8)
def s6Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x0 0x0 0x0 1 1 (fun i t =>
  (dagLookupFast 0x9 0x7 2 1 3 1 2 1) (i - 0) t)
def s6Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s6Tags := dagTraceTags s6Mask 8 (dagTagBases s6StockWords 0xf3f222 0xa15ae7 8) 3 s6Data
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

def s7Mask : Nat := 0x303030303030303
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [0, 3, 4, 5]
def s7Fact : Nat × List Nat × Nat × Nat := (s7Mask, s7StockWords, 7, s7Goal)
def s7Witnesses := unpackWitnesses s7StockWords [512, 262665, 524817, 811537]
def s7Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s2Fact, s6Fact]
def s7Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s7Sample : Nat × Nat := (0x72281c06460291804442281080030280c04420200806402290088070291808020080800062190c0207229180a00200008447028188a43019008247219080446211108804229, 31)
def s7Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x458001000145014500010010441 0xa41010 0x0 2 1 (fun i t =>
  (dagLookupFast 0x1c34cc82c8681 0x2813c2352a501704715a4f71c1e84f0800f 7 3 5 3 2 3) (i - 0) t)
def s7Data : Nat → Nat × Nat := fun i =>
  decodeNode 3 13 0x8a0ccc788364082078 (i - 0)
def s7Tags := dagTraceTags s7Mask 31 (dagTagBases s7StockWords 0xfc0cb32fe79fe7730c218a8461856b7 0xaabc3306a2810973a9abcf8b8b452fd 31) 6 s7Data
def s7States := dagTrace s7Mask s7StockWords 6 s7Data
def s7Active : Nat → Nat := fun i => unpack 0x27f 3 i
def s7Check := dagGuidedNode s7Mask s7Goal 6 s7Chart s7Cuts s7States s7Links s7Active s7Sample s7Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Roots : dagCheckRoots s7Mask s7Goal s7Chart (dagKnownCloses s7Goal s7Cuts) s7Witnesses (dagRef 6 s7States #[] (dagActualLinks s7Links) 0) s7StockWords 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Block0 : treeBlock 0 6 s7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Blocks : treeBlock 0 6 s7Check = true := s7Block0
theorem s7Known : Known s7Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s6Stock) s2Stock) s0Stock)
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

def s8Mask : Nat := 0xc0c0c0c0c0c0c0c
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [0, 3, 4, 5]
def s8Fact : Nat × List Nat × Nat × Nat := (s8Mask, s8StockWords, 7, s8Goal)
def s8Witnesses := unpackWitnesses s8StockWords [1538, 263691, 525843, 812563]
def s8Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([], [(0xc0c0c0c0c0c0c0c, 2)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8StockWords s8Goal 7 :=
  dagShiftLower (width := 64) s8Move s7Stock (by decide +kernel)

def s9Mask : Nat := 0xcc000000cc000000
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [0, 2, 5]
def s9Fact : Nat × List Nat × Nat × Nat := (s9Mask, s9StockWords, 5, s9Goal)
def s9Witnesses := unpackWitnesses s9StockWords [13339, 291902, 539710]
def s9Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([], [(0xcc000000cc000000, 8)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 5 :=
  dagShiftLower (width := 64) s9Move s4Stock (by decide +kernel)

def s10Mask : Nat := 0x44004400440044
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [2, 4, 5]
def s10Fact : Nat × List Nat × Nat × Nat := (s10Mask, s10StockWords, 4, s10Goal)
def s10Witnesses := unpackWitnesses s10StockWords [3074, 271362, 527398]
def s10Cuts : List (Nat × List Nat × Nat × Nat) := []
def s10Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s10Sample : Nat × Nat := (0x6426190880c020b0986436030982c36, 7)
def s10Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x0 0x0 0x0 1 1 (fun i t =>
  (dagLookupFast 0x9 0x7 2 1 3 1 2 1) (i - 0) t)
def s10Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s10Tags := dagTraceTags s10Mask 7 (dagTagBases s10StockWords 0x19369b 0x1bc2cf 7) 3 s10Data
def s10States := dagTrace s10Mask s10StockWords 3 s10Data
def s10Active : Nat → Nat := fun i => unpack 0x0 1 i
def s10Check := dagGuidedNode s10Mask s10Goal 1 s10Chart s10Cuts s10States s10Links s10Active s10Sample s10Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Roots : dagCheckRoots s10Mask s10Goal s10Chart (dagKnownCloses s10Goal s10Cuts) s10Witnesses (dagRef 1 s10States #[] (dagActualLinks s10Links) 0) s10StockWords 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block0 : treeBlock 0 1 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Blocks : treeBlock 0 1 s10Check = true := s10Block0
theorem s10Known : Known s10Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 4 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s10Known _ s10Roots s10Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s10StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s11Mask : Nat := 0x4400440044004400
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [2, 4, 5]
def s11Fact : Nat × List Nat × Nat × Nat := (s11Mask, s11StockWords, 4, s11Goal)
def s11Witnesses := unpackWitnesses s11StockWords [7178, 275466, 531502]
def s11Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([], [(0x4400440044004400, 8)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 4 :=
  dagShiftLower (width := 64) s11Move s10Stock (by decide +kernel)

def s12Mask : Nat := 0xcc00cc00cc00cc00
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [0, 2, 4, 5]
def s12Fact : Nat × List Nat × Nat × Nat := (s12Mask, s12StockWords, 7, s12Goal)
def s12Witnesses := unpackWitnesses s12StockWords [7183, 269322, 537610, 793646]
def s12Cuts : List (Nat × List Nat × Nat × Nat) := [s9Fact, s11Fact]
def s12Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s12Sample : Nat × Nat := (0x763e1d8bc761f1d0fc742e1d06c3c2e0f03c1c1f0d06c340a1d8fc1c0f1d8ac742a070b81c0a1d86c743e0f07c3c3e, 21)
def s12Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x2fba28e028efba1fba28e0fba28e4f9e6fb 0x7defbaffb6da6da28effa6da 0x7161 3 2 (fun i t =>
  (dagLookupFast 0xb21a01 0x336594cdf5b4ad952a971220bc948242000f 8 4 6 3 2 4) (i - 0) t)
def s12Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 5 0x23e (i - 0)
def s12Tags := dagTraceTags s12Mask 21 (dagTagBases s12StockWords 0xfc1667fbb3c0e267c0288 0xda172da683fee64eebb8a 21) 6 s12Data
def s12States := dagTrace s12Mask s12StockWords 6 s12Data
def s12Active : Nat → Nat := fun i => unpack 0xf 2 i
def s12Check := dagGuidedNode s12Mask s12Goal 2 s12Chart s12Cuts s12States s12Links s12Active s12Sample s12Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Roots : dagCheckRoots s12Mask s12Goal s12Chart (dagKnownCloses s12Goal s12Cuts) s12Witnesses (dagRef 2 s12States #[] (dagActualLinks s12Links) 0) s12StockWords 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block0 : treeBlock 0 2 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Blocks : treeBlock 0 2 s12Check = true := s12Block0
theorem s12Known : Known s12Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s11Stock) s9Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12StockWords s12Goal 7 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s12Known _ s12Roots s12Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s12StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s13Mask : Nat := 0xcccccccccccccccc
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [0, 2, 3, 4, 5]
def s13Fact : Nat × List Nat × Nat × Nat := (s13Mask, s13StockWords, 11, s13Goal)
def s13Witnesses := unpackWitnesses s13StockWords [1538, 263687, 525835, 787987, 1051686]
def s13Cuts : List (Nat × List Nat × Nat × Nat) := [s5Fact, s8Fact, s12Fact]
def s13Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s13Sample : Nat × Nat := (0x74071d00866221186c46170f04c3c0a0d0882c37090b8241f0704c0c1b0304c760a1907c6417190283c2f0d05c24260905c74131903c3c260f02c1c360302c7417198f8661f0f0fc3c370d008240b018287427190fc243e030d87626030b834360d0b80c221d0dc46370f01c0c1f1d888741f0d03c2c3e0b06c1c3e0305c64070706c341f090a81c171d02c64021d81c662e190dc642f19898662a0b0b81c021d0882c131909c24221d03c2c261d0281c2a1d8d8663f0d0a8340b190f806271d8a8743f090d8762e1982c76171d0bc660f11898641b018ac2c0f1d84c7426070986636190b83c1b0707c2c070d0f866170f0d86607190ac3c2e0303c46130b07c46020702c462a1d87c76271d83c763e0906c64131181c1c071182c3c171d0ac06221d0d8662f0f03c24021d82c341319098741b03008661b1d0b8763709028642a1989c0c0a190d8762f1908866371d0f806020b0d8340a198ac0c261d8fc3c3e0301c742a0b05c2413070283c1f1d8ac1c2e0703c06131984c341b0181c761b0182c462711888462b, 175)
def s13Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x4fbf9e54e3b9e14c309205c688304d288314d28831dc308624d288359864f244d208300862c301c6a8339e328e61c308640861c35b9e4f21db2a8e2db2a8e4ae39b221c3af319a32ce35c30925f9e6f345c30922f9e6f33f9e6f30dc308619b2ae329b2ae30afb5c305c3afb44e329a14f208301ce8835b8e4f246c309220926c334c3aba10926c332c309211c6a8322c30860a8edb251c688343c308621c6a832f9e2f331c688317c30860ae39b241c688311ce88335c3afb05c308637c308600867c330861c321c628330865c3228edb26b8e4f3598e4f349860834a9a4f32dc30864dc30860086dc32dc3afa49c308659c30863dc30860db228e20869c32983086198308655c308661c608314f288344c38b216da8a30afb4c331c628341c628354c3afb14d228304d22831dba28e44c308600864c324c308634c308634c3afa2dba28e21c688331c608351c608304c3afb24da08333c308614da08324d608314d608341c608323ce0a327de0a301c628317de8a313ce8a307de8a344c3afb30924c317de0a307de0a313ce0a301c68832f9e4f311c688334d228319a34de24d228324f288334c38b224c3afa34d20834db228e26de9a316de9a322ce9a319e328e29e328e31e328e11d628311d608304d208321ce08301ce08311ce08314d208324d208311c628312831c602831c626c309236c309202834d212834d264c3092128edb234c3afb10834da11e328e21e328e00831ce10831ce21c60833db228e11c608301c608340831c620924c313c30863f9e4f345c3afb08831c623c308651c308641c308628831c648831c645c308618831c627c308630831c620863c300863c320861c310a37de108e1c3008e1c339c308609c308629c308610869c300869c319c308610863c344c329220831c610831c600831c604f3f9e31c308610924c315c308635c308625c308620865c300865c34f9e4f310861c310865c301c308621c308624c3092028edb200861c311c30861db228e2db228e20835c618835c608835c600835c610835c65f9e4f311c328621c328620834d200924c310834d254c30926f9e4f344c309234c309200834d2 0x7c39e3ff34e37d6986ff26dafe34d2ff24d2b860967c3092bc3096bc38b2ff2aa3ff2ae3ff24da7ce2ba9c309a7d69ba3ce29a7d6db37dedbafc30867d69b23c69b2bc629a1c69ba7cebbaff33deff34d6fc69b2ff21d67c69b3ff36da7ce9baae34d22c3092ff21e3ff39e3ff31e3ff31d2ff31ceffa6daffaaa33c62bafc629a7d6dba3c30bafc309aaf34da6fb2e3af31deaf34de4c308e6f39e3fce29a2c30966d228e2c30866c308e6d229eac309e6c3096be38b2ac309aff31deff31faff31f2be34d2fe31c6ae31c63c30927d69e3fc34d2f961ceac34d2fda2c3ffaae3ffa2da6da28e7d61e3fd61ceffbafafd61c6ff32daff31d6ac3096ac308eff31c67c69a3fc3092fc30b2ff34fabce2ba7c30a3ff34f2bc34d2ffb2dabe30b2f920a37c69b2fce2c3ffb6fa7d64faf964daac30b26c30866c31c6ac3092bc30b27c30b2ff32ceffb2cef8e2c3bce29a2c30b2ff34da3c30b2bc309aff3ae3b8e29aab2d96ac31c6fbaae3b860b2ae3086fd61c3fc61c37d6db2bc3092ff32e3ffa2e3ff34d26d2086ac3086f961c6fb22c3f961c37c60a33c60bafc609a7c69baffb2e3ff31c3ff34c3afb6de6d209eff22e3ff22c36d208effb6daff32c3ffa2c3ffbae3fba2c37c34f32924fbbc6092986083fb20a3ae39f3b8629af92083abad9ef860922c34f3ab29966f3ae3ffb2c3b860a3fba2e33c34f3f8609af861c36fbae3ab2d9eff28a3bc609afc60a3b86083b8609afc6083f860a3fb28a3b86092f86083 0x111f7a16203a4b21b6372b83b6172b2d202b5b21b516b4162201613ab3126c165fabb2122bdd2bdc3921b112352b3546b016ae167216af1d44464482ae17ad2d38db632a012b5fda382d4246ac121b1225828b3c457e453cab12aa128b21a9168912a62147468a3a89164255435537d5903c4ab7a82147442257540215124c21383b39165016a716a616382844164c2842124512372c47124c83115f396c2bcf36b5a5164d16a2169816a416361236172b16a3d2336c39463510a2446c8225449a1e21865021a146a06c37cf37d08b16371626179f469e6c9e4693212ca779a7943792169d2192217821203b743b9c3a204538456d1154cc1160811b4243209a9b9f9744641d22554d829a1d21872b1f996e986c976c37b8363d36864dae5f6e646e35379644356c5e6e9546376c371a26ae2caa45aa37b226b1456c2c22373f791a5537921e941e6344926e784464436444556c21ae2b3f64ac555837bf4d587859004855224d0a933b923b9189353a90436121432120436c7a0623211525468f828b46754445463543350a8a8289444b445f435f2072468e823683388221238d4643468c4342454345221a001042448d828c448b444544454345518b6c386c23442c444d6c2c6c36ae2c46236c8a20897243ba7906428c6551458c65b945524569118c6a824646127e887e8846806c0b468783638383aa7ca9124686467c828046854662147e027c06628c84016a446a02201e733b122182120b213512121e8337821f351e4b1d0b044f464f827f19468250838131638280317f3133467e197e337c337d317c194f3163317d1c7c184618631b7b1c631c4f046306334d331420282b017a215f1f6817471621a21186641e73016a013302332a33015f1d4c972296119720964c3a613b7421501b776c003776372037116c63182116217a751674167344218172214f137116701f591662136f1265122b1a6e0a643711896d0a5810228b23016201230a6a0a330a331806123812214621826c1221126b1759122185114c443a5f165f21472155462b6c4d46643a2046384623466a4633196916687a6721301666172b2145212244661265165f125544376e4d446421631962274516227d4c162b1237122b172044384422436116117b291635443521427155024e0256026004380a5f41431622774222450a470a22744c06226d116d5e1f5d165c16442142165b164c1222172b2c20125a16116e20221174111a590a580a38165812570622703c015601506c2b6e5504540a4c6c226e536c206c520243065101230250194f194e044d063f043f0a1117216649013f0135034c2d422b022b4b1e011d442042564556475622454a62490449024802380647572249114a1149225d2057225b115c46204257455741572002115b3557445a435a205811593558115811573556111011450e3a151d00534221412122212b04220a2a370050221040193f021f013e16300a00213d16003d0c040c0a024701471c163c133b173a012b2b38211f12392b382b37282b433329362c2b28351622123413211711443313114332122216311230122f162e2108212d1f2c022b0223062a1e041a290124192819271824012512262c25172515241320162316110a20041c0622111101111111122101202111021103112111041f1602250112042504341e1d012500401d2101241c12003b101603121b241a3607381a3d1425191b02370337031e003a0e250525152318251723033d02240624003c003516250b1e151f0b250c021431132512190b1c032b012103161116102b0323072c0f28032801160221062100240412002309160e2105210d1f05160302001e001a001d0c010b190a190912081207170417071202160616000a0016020205060415001100120401020b030d000c02080108020401060005000200010000 8 8 (fun i t =>
  if Nat.blt i 432 then
    if Nat.blt i 192 then
      if Nat.blt i 96 then
        if Nat.blt i 48 then
          (dagLookupFast 0xb4c3b1ccb0c4b003accda8d0a54e9c64988f9745929389a487c782177d537b8777906e656b0d6a0465925d22575751974cd34a4a451543083f4f3e053d043bc536d435072e9a2859248f220a21431e0d165f1583124d0fca0b91061600570001 0x4185841b2b41b0e41c59c35584184f4184b4183f41c3b0103302f234181341c0f4180102e004025840636430344011942f5842e4642f364048240170401604025f02c5e4195c4065840a5640a3e4193a402334022302b2203e5903d5803c570395302847026430333b03837037360343401e2d01c290302102d1f00e1902a054198241377413734025b41958413424134141936413344132c4181f4131900d184010341683c148241279c0c7741275c0c7340169c01674026541659c145841257412534014741643c32414163bc273ac323941637c2b36c0c348002dc012b4162941225c162441621c0119c0c1100c104020b0280a40209c0b0840205419824297b413704136f42a5b4195841356413464134241839413334132b0252a4130a419034195841346419364181f4270d41659c1458412574125342347416434123fc163e41637c2b364232dc262b4162941225416214240b0250a402094020542183c2a82416814167dc347b42471c286f4216d41669c2768c326742159c3358c11564244fc284d4214b41647421434163fc0c3e4213bc113ac2833c112bc1123024224251d0261c4041b4041742413c26124210f42101c310042d5842b564244d4243342b2b42a1c42b0342b59022584285742853c2c4e4234742b434283fc2e3e42b3b42b37c3036c2c344232dc2f2b42b2942b21c2f19c2c114240b01f0a402094020542182412684126042b5fc2d5e4165c421584165640a4d41642421414123e4163d40a334162b4191c40a12416084160742a584294e4294642a364293442a1f4291941982413804137c4297b01f7a41368419584134e0114c40a39419364133441328413274191f4131941683c148241281c0c804127dc0c7cc2c7b0217a4127941275800694166541261c16604165d4165902058c0c4e0164c41147c0d454034341637c2b36c0c344032dc122b4162941621c2720c111fc1219c0c114030b01e0a411094030541982413684136441958413564134e4134d41839413334132b01b2a4130a4190341958419364181f4270d41659c1458412574125342347416434123f4163b41637c13364232dc262b41629412254240b01b0a426094260542183c2a82416814167d424714216d416694216541661c0c604215dc115c42159c2958c11564244fc284d4214b41647c2746c1145c2833c112bc112301a224251d01c1c4101b4031742413c26124210f42101c130042159c2458c1456416534224fc104d4214b41647421434163f4213bc103340431421214041dc1b1c4041b40417416134040f4210942105c250342159c2458416534064f4214b41647c1846421434163f4213bc0f334063142121c231f4061dc1a1c4061b4061741613c22124200f421094210541659c14584124f4124b80047416434123fc163e4163b4161dc211c40a1bc1e19416174160f40a0b0110a4110940a054205841b4a4064641a3d4063341a1f4061c41f1241b1141a0740259c105841a5740253c20514024b40147c1f424013fc0e3e4023b40a3701536c1e3440a3140a2540a21c1e20c01190130a4020940258402514154641e3a4063641a3441a2841e204048240170401684165c4065840a5640a4e0134c4163ac1d380083240220c1c1e4021940204419584134641a1f4191c4190d41c584184e4182341b00402584154e4063641a244010041959c1b5841357413534134b4134700d46413434193b41937c1a3601134413314132d41329419210101f4020f00f0d402054195841936413274191c4131a4180d4150341259c19584174f4174b4153f4013b41237c1936417354173141729c17274152541221c151f4121dc181cc161a4171780413c0e114120fc0e07401054010100d00c145901858c0c57c0c53c0c4bc0147c1143c0c3f00c3ec113bc13370173601634c0c31c122d0142bc1129c0c25c112100a19c02170120b00e0ac0209c020540259c10584115740253401474013fc0e3e4023b41037c0f3640a2dc012b41125410210080a4048240168401604165c40658410564113e4163a4022b4021140258415464063640482401704136c4016840658414564144e4134a40233008324022b4020e4020440483c0582411814047d40271c01704046dc0c6c4026940261c0b604045d41059c0458c0d564114fc0d4e4114bc0c4a40347c02454113f4103bc023300a32c022bc02234041d0091c0070ac020340f5840e3d4062b40b59c0a5840c5740c53c09514013f40b3b40b3700536c083440a2540a21c011140859c075840957409534093f4083b40837c0636409254082140483c0582405814047d4026940465c016040759c0458c03564034740343c003e0043cc022b00322c021908259081580805707c530704706b430273f0233b07a3707636071340652d0582b0562901d250192104d1900b1103f0b0290a006090020534a5933f5833b5731f532d9472ba4314a3f1363b31137303362e13428c2d2512b24529122250f621215191950b1780a0d7090c20508301001000001f 16 6 8 10 2 6) (i - 0) t
        else
          (dagLookupFast 0x8565071e0643e547b4aefb9cd9386a6ce0d04d8d9b00d5f08b641672ac64551e9fd53b2260b485e8ab10f320c93c2c7420de519ef33445f3cb169395239c40387558e241a8e2d404c707ed0f061c1024a034a05880a080480004 0x295679ab0a44f2d252191d4a86a43f2f9ea94eca066152bdb8e2186d4827bb12e608a2825140aa5585b28a91294a38a312df08268214ab0b65152252d8f53456a51c51892904548b3c15851a9f0945469ea34be124a8d1f4c85003f521d974db3c468a21520e9707114268a0f22052282530b09b455b1ea6cad4822b759e5ac28d5d6ea7ca514f1ff24f56e76a4372d1b698d2004abe21cf88f0564c8b1a657d329989474c8e5942c09fea0ecc06e5e362d9a6489724424e190a0890c2b04129659ca2c2495d24a6923f4b1da58df566c92254b10a860f550496814b3ee31a12cc2a15d50acecd6322adc84e4b1fa84ecae559123c603a95678eb1c1565229a913f829aa24752a1a90fd4a765236c815a10a54a43ba1c420da904d4812840552acf1d6148a6a44f4323a950d487ea53be21b63cad0c52a521e30fef4710c36a413e28929025140aa459e0ac28d3d4696a347489fa90ed483bc01c4889a903c841491095a2c29555488c821a52ac9496148aea4535227a051d4a86a537e21b290d49e668a2d5294f0c910437810852ac2d8f54a6c862b5208a95616ca2a53640842916782b0a35751a9f09454696813f521da90dca06c8a25451093c730222820fe0ac955634cafa653d325e991f027fa83be01b950d8a669a631d316938af244ba821288e02847041e410ac104a95616c7a862b4d88ad2094af0a164deaa219350c6699231711218594a064c0252c1291c12cb8a5582126229152c75bf38529b290d08e649620c88f250651408a582523ba4dcd02ce82635dae295614a82bb3a529b290d10232995849a724d19326c9334498ca95616c92963a529b268ad2c41be1e528e258394b04a48049be2d9ec90f4a478523a2e9714ab0a44e2126251151482ba3a529b290d08e648a2b5293ae8833e3c8a195cac2d9396e74b9365b1a2e0b16e40821952ac2d9456c92a43a529b268ad4841be1e528e290394ab3ba58522ba914c8aa2814752a1e7ce94a6fb736221a228b514539f20098ca95614a38a559dd2c2915d48a6a44b40a3a950d4a6fbd36211a290c5145aa529040ca085d3cb3bc584ea3a790d3a7e9e3bce95e748f3e229e094f02a74077600a583dd412920548fa49704134a959722b8a55925ac129588c9c434c41a3a950f227440382099048ac0e33b9044cbfa65ed32de996b58b1ac56132ac9c41499f264e9326693124c872941162b3b858db2b2653d3296b143daa0a64fd62779b33420ba644d621eb4054cc124d9d26c6995b4cac24d4926a29936499a2647d26329958538fa6471301a995854a8a64d92658991c498d260353304938049bfaa58d32b0934e4c1ca64d926683b32499624cac745493274c8fa4c65630499804cbe24d8132b89956cd2a265353292b1414c99a4c49321ca50458acee161329e994b58a1a64fd62779a33430ba644d621eb405db822c561624e931259ac2ccd96424b2004caced96126a6934f49a5a4d1d2686993b1b1b044ad265299211a8fa64773438931b498ba643c641a8a0558c12a9ad62b09956499f264e9326693124c8724c0162b0b1364c99a4c0132b0993658c12660130f893604cae2c56132ac32544ca6a612532669923189124c49321c93004e2c270d930669b00 15 5 8 7 2 5) (i - 48) t
      else
        if Nat.blt i 144 then
          (dagLookupFast 0xd952d493d051ce87cd84ca8cc690c116bc14b98ab25da8689f259a1492208d928b8885597be677d06ea56acf6691630e5e535897578452d34d5647193fdd3f033bcd394a364c30d62f072a53251522c91dd414a510900e490a11074b01d60007 0x12159e0161224fdf535214b4591d2143458fd213b41077771c4106d04174584d040f484252105e040d2159e0161064f4852d1647c61192143458fd213bdfc7d061ddd871061b4185d1613df849200f484252105409677d584695d0253df1450147de909013fdc0f9023b428df7b36428950a21de4808b0a408250258409451546478e90636468a11e20479611f46478451f00412090170405a1165c419610a4e22d31163a228e3781e40865020446567775844d5d135344d1f6f4644d0d193b464df763644cb5132946487751fdd035020544967735845d3d174bdc509153f404ed1237c64d9173545cc7722f45497702344885121dc60722513dc045120f404076f00db9648e58d995f6653da11f3143d98fc873ecc4ef6d37234db6c2d230af3129d989731212242c880ad8c27630541209017044db1016841961145645139134a408cd020e4120f6b8244605047d409c76870411b7666c409a50261d9581045d441676a58da559114fd9d39114bd99290347d8d15113f440ef6333d8cad041d214290409d8c1f64833060b3181cc5f76371d85b731692a1a3616529993316125983615d25570bf592f960ba56d893cb84dd852f314728d1b614327d0b313f24cfb613b244e8b43323c8c86222bc74aa1cd806c9b1ad805c9716d804c8412d803d1681c51fd167dc51ed2471d05bd216dca9ad1669c519d2165ca98d21591e56314564913f414d4852d16474850d163fc30f9213bc44eb4133c50ad251d0f871041b4105d1613c3049250f484271108484175f041ed6478581d55b414f191372a4bc511f2a43c50ff2a3b154cc182bce8743d1cc146f0517c504f5e0fca8272a0545a0f148248da72667459951261c317d165dc456d1659c51611253c314b0c5148d1d1643448fd163b458df1336c30d1232dc98ad1629448951621c98670c114902c3c0a4442505054596714584493d23474590d123f458ed161dcac71231bc986516174484d160f4902c3b0a4042501054596116414a0f51636448d1432b50c65190a44967195845d5d1753cb945174f4d0fd123bc54e512371f8d9173545cc7162c454950121448775d1cc58693413d7045120fd6c1d42010e8011683c52091281c32030c7f48da51665cc98d126145977345b459672b58c31392347c99151643448fd163b458df1336c30d07f3248cb7262b458a51225c58930c231f4891621c447f2619c3045240b0e4290409410152180d5df925774e9cd216f4e9ad215f4e96d2555485353136458b1211a4845921074840d21831ee091681c4e01167dcadf12471485b51669485951661c3181215dc457313561c951244fd0135214bccd251647cad152143ca5074033c4cad251d0e071101b41c5d1613c3049250f484271108484171304495dd3a73485bd3a6b4859d3a6349555214d4c4d91d2c458912112484392108484134755c91353437ce0d92035480c5212dd68b134294849534214e86d3a174e84d3a0f4e8253a05475675a5847d3d1f4b48d1d1f3f474ef452bc888d1d1d47c4d1d0f0b82941091e5647858d593f334bcad1f3343cacff333b150cc172b12c74371cc106f0417cac4c7712d643f3309ccc147458d0535214bc51152143484ed2137d5cd92435d04cd2131458b5212945895212149477361c4406d07174584d250f4842521054955531364f0b1211a4856474584595d16534913d214b4591d2143490d75133484c5162d484a5251d0d871101b41c5f5812c44212159d5d6116534913d214b4591d2143458fd213bd00cd2131c84ad2129494771a1c4406d07174584f0c124943d21094841714591d5630c53c313f0c4bc991f1143c30ff113b1ccd8532bc44a41623c4487131d1c873261b198671117c304f110f1282c340ac342703054920f418248de7267748dd70c7340587015f40977025b49167415848d5d2353d5109013f490ef2839490df5636c98d1232dc98ae0025490872619c0444490a408252158458f5162b4596714584495d1253d4945123f458ed16371bcdb0c34448951621c30451659c516112574494d123f458ed1637cacd91225458851259c6561175745d4d174745d0d1237d54db163445cb51729c58652183caa091681459f7327bd51c11661cc97d215d485673358c455b484e165330c461b911163f484ec6d2ac448f0c071b01921584595921394d8cd162b464711603459646a584495f52564494f524e4f51d123fc5cf9163b458df5336d48d11225458874219d4844480a40825258249201247c44db123604d97f4e5e45971255849158675444d290a45495052433428ad251c448491311440210a0449561134a4d8f5253644cc11a2b49471121244c452459d0561235348d3d234bd09252347c450a003f490ef5136c44a31e2349085241d19c710a134283c470a428252483d06092381c9a01237dc31f3427b1a5e92379c99e12375c99d12369d219200614917524591a163264e14d31033fc34f5033bc48e52437d00db2634198cb482840c97122349087281fc98671211118290309495674d58d055922474890d243f494ef503ad04cf102bce871041b4904f4b114902504054e56136564d8e939394d8cd022b4e47137114f40d365918563424e4fcfd1a3b4d8dc6336d08d13d2dd28a10225d3c913621d086720111142904094e561365646d2938464f4f9363d4d8cd062b4e4711f1246c45258249201247c4d9ec617a491b123604d97f4e5e491712456171510a45429052433428ad251c48c492411c7c410a084281139584d9293633468ad391c4f4493611 16 6 8 8 2 6) (i - 96) t
        else
          (dagLookupFast 0xfca5fb45f711f05be4afdfd3d762d605d210cc57c229be10bd04b910b58eae9cad06a814a4cda24a9a6095d28ba9884d7f257b10778e6e656a8f698464d35b6656d25585528c4aa0478c448c420a3d9234262aa624d71b27174f0e640a8f002a 0x13a83ec60906794e9d52171cadc13a6dccdb12169e69a13a65e559121614e9770455c8d148d44418dfa636418d70434418c70430418b76a2c418a52125ec09120214e84f33114e83f330d4e82795074e8173303485615533448b1131c500493a82459c1216c459a1216442955164e485291646485091936428d10530440b13c2448420bd06485672a584595d165354d3d214b4591d2143458fd213b484df233654cd7af33484c51625c9c91212155074ae1c54c6faf1a4845d10134283d210bc44292183eba09167d459e51675889c5216d459a78368485971164459878b6048577845c2f163a74d4852d2143c450bac412ed03843d484ef843a484dfad3640cd7aa33484c5162de08b12129c44a11625e2c912121e1081031d2b471031be74694517c00591013da449030f482091b74419c1246c419a146644297d0655419177b44418d90634418b11d2446c8d0a11428350a074280d0483dae090a81411f7ab7b409c7a96c409a7a46841197266440987686041177885c40d64b958ea9590347e75190343c4909033fdb0f9033bdb0eb6333d8c8c8c222cc71041bce4690413d8c490258418d9013354891011a412090170491b10168519910658409550a4e491290a4651909513e408d1022c40820b7064096710585415d02534053d01474090d013f408ed4f37c3cd95035c04cd502dea0b102294409545212c8710213c2c49020bc04290483dae090a81411f50475409c50269e91a10465c99910261da181045de21710359c1163a7564114d034fd8d350347e89190343c9909033fdb0f9033be20e8b636410a70228d8c9cb526d8c8d0421d8c80b11c4106f391a4104f631241209047b405c1246c405a146644dd710658429590a4e429290a4642909373a408ac8b2a40961063653cd1011c412090170491b10168519910658451590a4e491290a46519090230408bcb22e408ad02284de091d70479b11d68479911e45229111e3d4dc8d1e11478351e074780d1d0053ad102a240a69249640a49468e48619068240e0103782cdd90370491b1036851991215c2c168b154411148944410cc9c32410ac852a41038090c41013630246561193644cb1191f44c71270d46609137044db1136844d91195844d2913492b921134544d092739464d9133444cc1132c44ca1191f534350a03472091878461d11870461b1184ddd531183d4608d1c1f460451c0d46c010482405c1016046571065853559143e464e90233408591983c6e09138144df513712a5c1136d29db11369e65a11365e1d91195d46567a6582b559134f29139134b289291347e29191343e1d09193b2b0e4902b220a9040f2ac350405e940d198244ddd137344d9113634096d19584a545134544d092a39464d9133444cb1181f44c676f184040d1683d7e091279e09dd1275c31cd0169c719d026545977945cc456d1659c516112574494f2d514051fa4454590d123fe50f5163be50e91637cacdb833487cb7a42b458a51225e24911621e9067831121c41020b2a4290209d9421020546609136844d8d195844d59134e44d29183944cad131c44c691319464352183d92091681459f52371485b7a16b45987276048577a15b485673358c4559234fc9935214b4591f0c464850f1142458fd213bc98cf112349074a71c48c6f261a4845d04134103d210bc44291609c9c230c07486091680459f11268485610a4d459092141458e92139428cd162b464711f1245821160746609138044df1136846561134244d050a39464d9133444cad13284607d131945a0fa38244a078280449f70c7c449e51275531a51665449879860459751659c4d610347e75150343458ef853ac44e51637294db823440cb7a22b458a51225e088d1621e1483a219e0845030b29029110940c15198244dc1136c46561135644d191341464e51333284c9132b44c71131a44c65190d4656119364647d270d4596714584495d125348d1d1643448fd163b458df2b3648cb7262b458a5122545885240b28429110952c152183caa091681459f52371485b51669c31a12165c45911661485752159ccd63115648d3f264d4852d163fc9cf9213be84e72633c44aca02ac448d241d28871231bc986921174404d030f4842f110a458272708c301d1659e81630c564493d124b4f51f9f45448fd163be7caf0c23458776e1c4f46d1213c58489d0a41025195844d59132b46471131a41209017044db1046b275a90168419610a5642939134a408ad020e4120f6b8242a05047d409c71c70411b70c6ce79ac9e6a409a50261e5d81045d40d670458e7559034fe7539034bc31290347ce515033f40cef392bce48d041dce4709c0a4102739074096710584015d0253404fd023b414df0436c00d14a255248701114096710584015d0253404fd023b414df0436c00d1112544087011151d679c585215d4853404fd473b51cdf9b364449547214120f058240205047dc05a09a6640985045d415670458c015b004626511103f514ec982ac088f020745a0f6e82449e76677449d76673405a7686740995165dc9d73315b459676e584495d12534051d1643cc505123fd98f5163bc9ce91637e68db8b34844b7682b458a51225e60911621da065020be64290209e5c2102054860f648245a05167de59ed4471e21bd216d459a79468485976163485679558e1159444fe2135214b4591d2143458ff663e484ef313ae20cf312351877871c4106d04175104f86124843d1609d982394074840731004ad6793584a15d2853e453943474ad0d283fe38f92b3b4acdf9236e44d1432de40ad2b294a0952b21e4065440be3c290209408151683dba091281d9a01127dd99f38d7b251e91279449d61169459951261e2581165d459678c58e2d391147d9d150343458ef273acc4e51637cacdb8b3440cb76c2b458a51225d988d1621c9c836c1940c2f8a0a40c2510054ea091668485914655485151936510b11d2445869161948439210d4842921084841d2183d92091681459f54471485b51669485951661d9981215dcc57121592496384565113f884d4852d1647e15192143d85078833cc48d461de1c71031b5145d4413e1849210f458276608e141d2101cc401198244dc1136c44da1136446561135644d39134a44d191342460e5021f4083502034860f648245a05167d459d50271485b51669e0da12165c45911661d9981215dcc5712159c8d6384564594d034fd8d35214b4591f82464850f1142458ff663e484ef313ad8ccd043141074901c4106f391a4105f02164104f63124103f630e 16 6 8 8 2 6) (i - 144) t
    else
      if Nat.blt i 288 then
        if Nat.blt i 240 then
          (dagLookupFast 0xe524de9ada90d516d110ce0cc953c493bd9cba0eb25fae50aa11a1a29e8c979c93908ed386a183cb7cdc785270606860658b61515eca5ad05595509449db470b448a40903d4d3950321d2f4b2cca28d0258d230a204b1d4c18930f260b4f002d 0x42d079ba090940e667f424fb999ed21b4e8667424c3a2583332fa165dc62b6859677b2c68b564249f999390925e664a4868fa1915091fa163bd0c5685877370e2431bd0c328484f6f092160fc621ba1c290b00e0c0047f07c2a0b84c026d79e10f08fdd7333a26d7149cda9b5a73033a6d6147ebb98115271be603649c3b9ac71270da4e13cc0249383f70056ce0349c03a78037626a2137e086c9b0d50b16f012c44252858951090ee41c42c27c1c491085ea00a4421288417832c2124bdd68a858ef421ca1637e0a6c848d50918a6e2ddd656848950b10a161de06389b86d0909f001242c1fa1c290b00e0c00442b3c116381ab26c4fdd29a8591d10a1a163f44277ba4cf718e21613442179b8291082f0203424b3c0563802b2174f42e9685d1d0ba1eff424243b998710905efe0adfab23b16075ab6664fccc97bf11c7022e663fc6276378af370e8ea1cdf8379984c74896310f1b6158c4044f0021659cdcb08495d0929a6e474247fa24f90b1da1637dec6da2cd13716efc2b4244a858877e0ce870a42c038300139c1efb8241503bea01263ee667cdf2f639de9053cc1175498d2931876eb02735d406b39b161019bef836d546880cb73615a032540643bdc7f360cedf0a40603a740110c12126042cb8885610b2b2444d42c8a858e9109ca443343238848490b052160442d079ba090940a127d424e3999c10936e666c486d2849850b2ea1659decb1a2d5921a3e86454247fbd4f50b1de8b33d0c5685874728e2431bd0c328484d0b07e310dd0e148580706002208240ce0819a10333ef466442c8819550322a063640c5e818b10315a722440c388841d0501a0259d7cb09c15d3829a0147404769c4df7a1b6f3344e05b9a0ad0512a6f21cd033bc8290100ef100409079ae090540a047d404e2809a7343420465404c39a18331af8e25e408bb8c57101ac8e358d54ac80d3f31a6a03474068680cff361f2033bc627598ccf3191ea51cd9a2a8104f318966311408178e429362cef058dd6ac9b93d3725eef4a4da7e8fced360eee91c40803a7c010241eee8241502811f755bda0271cd0e0811b743366606b1c0d48098734302045d406b3b8563552b2034fcd89c80d2f43252033f40677bb4e9020ee631c408038e401362ceec58dd6ac9b94d3727a6e4b4da7e9b0ef751b26e314084398c7d360eee91c40803a7c01012cee8584d2ae8094d00a7a024bcc692804fd011da6b37dce6c9a8d53518a69254044280877340e20201dcc008120f35c120a81408fa811d50138e6870408dba19b330358de6a404c39a181022ea0359d96b1aa9590229a034fcd89c80d2f43252033f40677b94d90210e6320cc63e37479020ee631c408038e4010cacee458d0eac84d3d09a5a13474268686477718e2130b13a148120f714120a81408fa809c76db82046dd0ed9b81ac6db520269db6d08119501acee158dbeac80d3f6fa72034bd0e9480d1d01a1a041dd4a39a9439020589c0ad4a0908a0a113a21764894b9109621ba8c374942e849a106111ec45368444f0888e238e4251a844230882a1f8020283cc70499de608baa0169404cbb799100b0edc5c404b3af96208aba0253cf8a28051d0121e8942cc682804ff341ec3537d966c364d12616edd2c82253044973411e6811404179a02b6d8066b831e9059b207303ee63711dee1981b477360ed6b1d0d598da731b08d860cc0bbb696479ac0f056cc49e3993b31258e44acc48e37d17311fe623b1b85798074708e0da0a1a207980044d8022d59db2b1b615915a3a2d434567e8b4ed1685ed70a45a128b41532c1ed482da700915c53236ec568192cc8118532ae8c544cd66693877028e24e1349c1f9901c6b0321e59dacb08751d0f21a1d3f43c768782f6a8521e0943c0a8820f6a412067140cdbb2da0673325661440ba311136599a061dc08389904d3207e95071a80c95a0f69c12577d4aef295dd50834a5665d88c03357b692c24543da082958df689b2102d48a53b109065916cf1948a17800290241e6b824c502811f50138a046dd9cd6809a50232a6359d96b1b3d593127a624b4208e9850d020eecd1c40817b30290141ebe824b6f3af5dd013ae6673402c39997d012ee635b404b3af9612dabebd55404a798d45009fe683d4047798ce52b9becb36d8868980952f90a0201c020095967612c6c1564928e9790d011fa563b40817840290204a0405440b3b09610323a06434ae7e880ed0305e040a4bc12978152bacec1584b6a696d3d2da5a4a3f4ae77b00d92490ec91f4ae3bb28712509a490f49203800035f2c8cf58d7aaf98d4f341fe633bd786e338d8669a6c825d8e4398c044d0025759d82b096d4d2da7a5b4b4227e95cef601b21021d8c3e95c775f8e211134201e84007000025783d8b0496e075ec025b7dcccf896de75ebc25b75cc6e8845852baea5759d78b1b1139089fe663d42077acce52b9bebc36d886832cc90892e672342043b0c7d0800e00004acb3b096360ab2104748a86808fd2b1da040bc2014810250202a2059d84b08191d0321a573f440768182f02052450948a0a95d6760ac25b534b69e96d2d089fa573bd806c84087538fa571dd7e388444d0807a1001c0001af96464ac6bd57cc6a79a0ff319debc371906c31cd33392eb321cc602264012d2cebb584208e9690d2c1fa5a3b40817a70292c04a04054b4b3aed610323a5a434b07e968ef5d0fa060bd3614960252282eb95918ab1ae15f5c29e683fd6c77adcdc621b66725d6c4398c044c0066b831ab05ad607303ee6369cc0ca34180662f6b4591a6b03495b59a3eb2431947c318f061910d119cc01625c291d41eb182d5d00889e735bba3a75442e3a8dc11d36e2a6c442d39b9a11d32e6464442c28e97735aae644511c88938df0d9b24e35cd668938c7029824e2dcd658938a51092a4e2147427990451d07e2a0d474139901d1d02e640344304849810b2e216564889a849190b22a163a44272910cd098e2121242c088580d0b0023ab444364886b90b4d2219642d24886390b452218644301ab5f901bba3a7342ce0885bc52b72216c474d78cda90b3422167c56cc885911d3189262406aa8851736a22193640668814c1081621624442248844709882210e4421a080311084221071800c884111081e3102 16 6 8 9 2 6) (i - 192) t
        else
          (dagLookupFast 0xea5ee1a3de4ddaced84ad258cb5cc45cbd5cb3a7af51a7de9ee49a52959391518fc68ec48e038b0c8710821480087ad575d473c86fd06666628f5c9858cf541350104b144986468c438c3fcf3c8d33652aa326121e9e175d15c60fd806270018 0x91a0f9fc124481488fbcf9ed2238f3c6c822d2919952230e866048cbba2171232cf3d58e5eac80d1f7ba2a0343d1067cbc8c879111c1c406369104f43092030bc4c14918047f0024683e770491205223ea4475488e2a11a52332a4461d0cc091977442e24659e74b1cbd592229a444fd109a80d1f9aa36f745e726c80ca75913f2f2348c43a20839c0e2031b48827a18490185e260a48c023f40141412837b488d0919911d2e2825848cac829351d1d2462b21c5489071230523a8242cd08799110a290d444427a884ac829523a2344238884491088a210a42c008860909302165c442b0859590ea2a162342c22858290900282b448d44912492347221865050491a01233c11c76502e080dbd10ae11b5ae70a89191485a22033348c56410a9120e2450e48c14884108d0121983dc70484e0509bea1371426da84da743b421365d0ec8865750cacf2758d0eac84d3f43a76874d43277c9ce7439590a2a4263a288712687a130bd0e14864179b81a1683e6d0484a05093ea1279424ea9e9a50b32a1261e64c0859750b2ce13584068e80d0d0b1be8c36e5c689e8b50b14f3519e5c22a042f43852810942c0a85807428022183e690485a050b3ea8071442da859a510b2a1661442ba8856719ac2034fdee9a80d2f7b99f2d234063ba1c71018da451740627bdc491087a210be6614884047d8021683cdd04849e7333ba1275ccce690da74333a1665424c39997d0b2ee315b42cb39b961092ba1253ccca290d1f4322a16434247e858ef189ca1637dec6da2cd12196e862b42c528489799126861948817a1c2a0884a100542c038300110c12216b456ce8597110ada215842cac911350b1d221394886684c7109092160a42c088580c3f0122183cc90485a050b3ea4471442dbcc5ad0b34e9667442ca885674aac684564889fa213510a5a1647d1067a108d230ee871c408368105d2209e86124421e8842f088522101228008860f57412168142cfa859d52238a216d42cd2885950b30e8b60442bba117110ace95584889fcbd3510a5a1647e5c8dcb517981b72f334426291877438e2031b48a2e9104f8e892210fd081c8842f0885221012040088567822c2444fe569a8852d0b23a163f4427691877718e2221b4fe2e8584d2307a210bc2814884251082a2159e08b09113d10a5a164744286858fd109da461de4e388286d3f8ba1613e58249183d1085e2b0a4421288415222cf2b58486ae90d4f9528a4347e5085088fd221da4437e526c82895051090e0a41412828071300246584d8a2884e9231b2212044814885611088a160a424009f9613f1b23c0a48d04911c10b2e246584889c439310b1d10d382183c82865120521004432b3b8d6109aba13534268e84d0d0c9da1937e4e6c84cb50c90f271fe4c1a84c2c508524d05e06b24456345abe8b53e3a8fa110f459fe843be4a6e440db8e9690f2bd0853a2c94858590a0ad5413c901742008a000442b0859593626a21394d866864710b052160342cb3c8d6390ab2124fe449a8492d3723eef454247fc84cf7795a161d210389b86d0909f201242c1fa1c290204a1601ca40091a0909b6243604d8bfbbd790b2e24658488ac9113509a520a4542c74918e52219a461c4f82a848490988a240a42008879610f24a443343a4686c710e8521d0743a0091a0922382136c4d8d7a1da90b2e24658488ac829150b1d1053848866918710b072240a420089120f8fc124381486fa90dc743382436dcccd9bbdac83b524369e38c904585222ea4459e3cb1c755921a7e864d486979992921a3e8645e388480cff7b9ef1d33d0c5691074830e203134061facc34820520309e360680c07130022182424c08597110ac2444d4248c859150b1d221394886684c7109092160a42c088580d1d5a216924431c85a2910c323a8244300919dd0b382216f442b88e96f30ad246554428a40911099b2442c4425085891108e2210e4421ba30311d412218048cee859c110b7a2164474c6919550c9b2162c4423888459108aa2107442068860909302165c442b0911350b1d22139e3470884d92219a122c42c5685881108fa131c42424858290b022160348d049b1ed1d3624360488b891961222b20a4548874918e52219a461c4862488c2905022430348d0490d81222e24658488ac911353d2320a4548874918e5231b24527488409187f8c8f2461c4862488c29050224303442b0868cd098e21a1242c148580110c1221584149a858e9109c8fc384146684c710f892160a42c088580d1d41246554427a84cd90e96244244423888459108aa161242c22884010b4121270424d885961092b2124a4249290d150f9ea432b42c38848390b06a130a4240088609093422b5f442b08595921a6a164244282848f90b1ea4333432388480110c19008242d02859f52238a216d42cd2885950b30e6660442bb8c57110ace95581feac9113c7f26a214b42c8fa15187da2a213bc62743e8e47e99a461dd0e3880c6d228ba16131f2249183d1085e110a4420ba30107c01e6483243058c60718bee8871cc2db8c5a730b2e316122ac19857489ae71859240b047d5b442791e4dcc2978c51c8ba31164523a664488c84911191d230399886f590be8813206259843f308589f0a202023dc013c2ced458e2eac9c53f8b26a22474f2869c4fd3c1debe33e2a388104d0205f140a40812810150100e680044507b520b874022279df6f0889d7373a22271ddcde889a51132a0461840bb9ad35271be6b3649c4b9b88d2710e6b20cd63e3d47b710e66b1549c269382f358524e0949c0bc4c0d1041ed48240cf3b2de1033aef674e14e63b1c90338a0669d96d0819961c30a205dd969a818dc719b20325dec4680c87890fee11cd962a80c4f88892060bc081480c250182a21584426c954cd0c8e2401242c148596781ac21257424a68493d0925a77474247e858ed0b1bf10364ee5bc3cad0912a162142c3a3c8713b8df0f19424268583f438521601c180110a0f87414227d414f3089d50538f0b70844dba2db384b58eb6a844d3089846cb04225de1ab080d2f45a56aa491e291aa915019deaa394066fc30d9019aeaa3440663a2cc10196eaa2b4064a80c85018eeaa1cdbe15b3c0d0180e9d004050798e093a3cefa774e8eb999cd012cebe584e8ae8094d00a3a013f404769d8df659b70b344e85b9a0ad0512a7521cd033b6c290100e1c00 16 6 8 9 2 6) (i - 240) t
      else
        if Nat.blt i 336 then
          (dagLookupFast 0x9f454de7265a72b5e9112c658e233f07a882463ff4df998f59d7671ba731ce16e48a6f8b36269a23cc99e60132f52d68c8aae651312698126b889293fb39da8ce13066692ed195d649c4a4a4f24049123884143c571c280c66c58aa22a70d110478411c80023 0x40504809610128a123a40472818d9089a299244020e80401025a276a94894a8066b6dcc202862ad0881209023da0170ef8dca51910231a165c2a0b481960afab15d4e2b098a15190b1d14f38ef664808676d8c2020a404085380918c122a7b432d8865ad4c31a1360432be8c5610cab2194e4388284cf90c9d219234323880855098921911404088660ca64121379d0eee84dd743b9a025def4b68656771ac21357426a7a3d4509a1e8742d0e82864efbc9ca1937e4e6da1cd10996e872c4265286487b48fa130b1521480817bc01e31832ef05999e49a3be66752e8e79a1a477b3e6365cdcb25d963332be66532e2a39a11cb5a2e3143c62764f0e89d9ce8c372e06c5b4d0b4969632bc6253998949192631212c0325342ca585663091b01198c1718808a80047507d0e0b574024679e7eee8e9d510b8a3a6d442d39b9a11d32e6464442c28e9779daaa8237dc66c938d52718a462de3e588e8a51092a82214743b990711d09e61124741f990351d05e640a47413984233203a3a83e8704919e51d3af7273442e3bd9c34ab7a2161474bbce955411bf273640c6a818c52316f1e2c4745288497bb92282214743b8cc711d09a3a0f47417d88291d04e95074740ba540d10c1eae8242cfa859e50b3aa4471442dbab1ad0b34e7368d08cfcc16397a6a214b44287ab105109de843a4426fd00d9221af2f3344262858b51094a1625d16488848742102461dd0e390886d2b0ba4413e3a248843d1085e110a44203c0c014bacf7658eeaaca593d4b25a963f52e77a34e94b8ef741c52e03dcc011d41f7282d5901dc5e0a23b22169474ca885851d2ef315cee0478c464a30c63111272208e82f508523a01cc800a0d67b7ac76e5647c8f1d90d361fa953bed874a542fb68529501ed60091a0f9fc124481488fbda9ed2238f586c288d4809a7b1b46636748cb3cf56397ab2734782286910ff431f2463bd1075a20cca08e2041b48827a18490205e260a48c03c7c012341f3b8248902911f5223af6a73488e2809a7b1b46636748cb3ce96397ab244534889fa21354223a46434887fa18f9231de883ae726c810a73193a4621d1041ce071020da4413d0c248102f130524601e3e00a0a0941bda8170404de8dd71412c246564888c919091b9d2241c48c148de090eb821e6f43cbe878f51b91a1e1c43c148781d0f01a1d0044304849a115b3a215842cac848f90b1d2161142c1484801415a246a2529348126510c32828248d00919e0a0bb2446848cc888570a02d7385440866918afb2152241c4081c91829108213f0243307b8e0909c0a137d426e3a1dc343b7a195d432b3c9d6343ab2134f4269684d1f43a321343d0e84864efb49ca131d14e388103d0985f610a4320bcdc0d0b41f6882424f2849d500b4a026542cb39b961092ba12535028fd9d150b21a1637dec6d9ccd14a16f632b42c5284897449221621ec632a502f438529409ec610858150b00e940044307986090b40a167d404e2811b510ace9558d08aca4d3f31a6a214b42c8e8850d0b1fa213bd2c7598ccd020ee871c4083798c69020ba0413cc6248843d1085e5f0a442039b8010b41e6e824250399a01093ee667c424f2849d7333a2436942cca8498744b021659d18b090d1f4322a16434247f998f50b1de313942c6fd98db459a2432dd0c56858a50912a1621c623fa18652205e870a4061295c150b00e0c0042cb3c8d6345ab2124f42496848fd0b1da161dcdc3885807060024483e3f0490e0521bea4371486db999b37e359396a486d3d95910130f6360cc6be911678f2c71d564869fa193921a5e664a4868fa1915399fa443bd0c56910778f8e204134081f98c37b20520409cc60681007130022183cc90485a050b3ea4471442db991ad0b34e9468cdcce8857718ae6645b442b3d896381ab2444fe3e9a8852d0b23a214342c7f998f9109de313ae3e6691877b08e2041b4082e8584f7f092460f44217844291082e6e04c28079920ca4c163181c62fba21c730b69456bc62d24f1a09db3f1859290b051d5b44279434dcc2978c51f30a1e313f2747d984ec899d1423327c3a4f473300de6017d10264e04b3087e610b14c15990049b8022183cc904889c77db7a226d42cc39b97d10aee645b442b38916381ab2224fdf69a8852d10a1f3642e6882858fd109defb334443bb8c71110da451742c26a343d1085ea30a4421288417b001a1683c63049d1a77d33a746542cb39b961092ba1253d1aa29d11d0b21a123f42c76858dfaf1b68b344e85bbe8ad0b14a1621df4329d82f4385292095220a85807410021683cdd04849e7333ba1275486d28599718b1a1261d12c19997d0b2ea1659cdcb08495f332aa1253ccca290d1f4322a16434247fa24fb331e9243c42c778c4e50b1bef636d166890cb74315a162942c43a18652205e870a40412808150b00e0c0044307992090b40a167d4e6e2885b50b34f4868442ca8598733302215dc62b88856719ac684564069f9b13510a5a2143c26858cd050b1fe663ec567b9b0cf1891a031d24c3880c6d228ba0313cd82480c3d1085e130a442138c4230983a2183c490485a07af402167ddecf8a41c510b6a1669e8cd0885950b30a215d442b38cd6101a7ef84d40696884efaf1d69539df06680c779b8e2031b48a2e8584faf892030f44216294291084f5e074420bd78110b2cf3658424ae8494d0927a124b51e8e8590d091fa163b42c6f84cd90516a0a2942c3bc9471478da161751c17d74294704a160542c03d70010b41f0382424fa849e745bc21275d16e8849c50936f5b6c844d2859950930e716042cbbc956334a2a164342c77cb8eb421c9303842c6fa10d90196eaa2b4065285877928e2031bd54328585d0b07f2e0ee5a1a80c2f4385203094200a85807410028d83df70482a0608bef5a7b414f3be9e146bae86744e6d3d619139b0f456051aba80d67acac20357cd8ac80d4f33a8eaa4e4067e80cefab1d755394066f9b0d90196e6c2beae519b06495852030940603a8801012cebe58516ae8094d00a7a024b4028e804fd011da8c37d966ca2cd7aa1a202315165b9a0ad0510a021dea6388084d0107f520a4041280807008028483df70482a077d4028a7dd0cf8829e5453aa8a6d498d2a29876eb02845d406b39b16101a5e6c4acc6924b52101a3e6c454066fbe0db349a203314065b9b0ad0190f3520dee3fd44710187eb30dea01480c250180ea20044504869ed3b3c2447450ad08dd71052c20a4e41484851051b9d20a36512404a879050528958512a2a1d190f1d2883643468868a143052860044504931c142b42746042cb882961052b20a4e2549882905050ca0a1141414828010f4121d8043af887da10f2c21d2346e22874290e8221f00445689dac9225724c9a50b2485a1901c120370dbedc80d7094ad20358406ac80d3895a62814240682858e8941c750324063280c29080223182432e084d810cae23158432ac865290ca4a1c414267c864f50c91a191c4262486445050221983dc70484e0743c02137dd0ef884de509baa1369d0ed084d950caea195924cb080cefa79ca1937e6e6da1cd10994e8728d0e4e86487a70fa130b1481493415092cf495842ea685d3d0ba5a823f42476848dfa69b2173142a4a80485090ef4c1cce234a084fa588a120fe940e9e807438021283e910485de50bbae8974d12e6491c90bb8a176de8ed9cc9ad3330a855d424b3d25610baba1753d12a5a25450ba7a174bd1c92998ff6e9ea123b4246fd20d93312edd2350a4284877a30e6711a84227d14450907edd0750a03a1c03374193582ccd024d203333e9337ccccf3999d7a234e3165cccc248d8318aee3159264b19891c7322e6243d186e4c4d8979a6622d25c578c4a718909172022c3e4b06493859250acc413acc1718808a30047507d0e0b574024679e7eee8e9d510b8f3670e68de885851d2ef3b55d5c8a44511411bee3364446a990c52316f1f2c47452884954110a3a1dc54388e84d1d07a3a0b200148e8273203a3a05cc8068ea0fa1c124679474ea885c51d36a2169decd08e9974ab222161474bbce9574aa2910445046fc9cd9019aa643148c5bc78b11d14a2125e8448a08851d0ee331c47427d04491d07e950d47417a54291d04f4108d2a0e8860f57412167d42cf2859d52238a216d42cd2885950b30e8b60442bba1173982c72f4d44296884dfa01b24435e5e66884c50b16f2e2ce5a5691877438e2031b48a2e9104f8e892210f442178442910808ff00 17 6 8 9 2 6) (i - 288) t
        else
          if Nat.blt i 384 then
            (dagLookupFast 0xccdeca0bc610c34bc00dba18b5d1ab6aa1a79d1292e990c88c5283e27b62798771df666e61d259e05417486f4801419a41023d4f37d62fe02d4a25de1be8190b180414cd13c4138112c311c40dd00c07090c08c108c0088108410609030c000c 0x23183f2304866079bc02197ded2f8865c50cb6a1961d0ec08c5779bae23159f20b1cdd58c02a2194fe9c9a8652f93a4f37232fe4486474180e21913d0e248c43f9b8721901d0e01e2d150e1be35364385aa98a50e12aa62143817e34295304aa605438b3e2d610c29a184f43096860fd0e1df8f3643063e38bd0c0e82f1c430268703d0c00f8c00430b3e35610da7a1b4b4368e86d0d0d8da1b17f181c86c2c170578b592fab1da53fb4a5f693ff14765f08c560e82d1ced227e283fb48097b0040907e260926c0a047d404e3de1c10236a0261ef0c0811779bae2a559f10b1e1d5926a7a4d4b49a7fe18f9529df373a4083a2ac71020088500328b264d60c92b98e532968e4f50cc09d98d373146c608d09296918292fc425e87c55058290a2f20a8860f32412168142cfba59ed0138e636f442da88597b4326616342cc39998318afa2159f06b1a115a08a7e634d442968591fa4232214342c7f998f9109de313acc6678c48d020e94c1c4083798c69020ba0413cc6248103d1085e5f0a442138c4231883a2183cc90485a07373fa167dcdcf6809c75f37a046d442bb9b973322da2159ec4b1c0d5a1027ebe4d442968591fa4a32214342c7e884ef4b1d6be334083bb8c71020debe1a4082e8584fc2892040f44217850291084e6e074420b9b81110c121680424c08597110ac216564889a849190b22a163a44272910cd0c8e2121242c14858210b022160342d079ba090940e6680424fa849e7333c21275ccce890da50b32a165d42cb3bd96345a724347d0c8a8590d091ff323edea7a858ed0b1b97536d166890cb74315a16294244ba249333119242242c438c47f430ca440bd0e14a90250802a1601c18008ad61159b228344025680465150520108458008b60915bfa2b5c45ab68b56115ab2024d4508c8ace9169ca02334543880869140922b0a456088ac0cb98122b83d2d048a20746bfa287d404d28119515ace9258d229d0ad1f3e22a2b434507fa38f9159da2b372e46da44d10116f842b456528a097471222b21d2c3f9f0650205e8f0a408139f0210202a2b01c5a008860fc1c120671d96de819b50b30ef65f442bba556d10acf625840c9fb2d3510a5a2143dec85a55050b1fe923d44277b2ccd030ef271c40c37b2c69030ba1613f04248803d1085e2b0a44212884177b01a21584426c954cd09162191c48024858290b2cf0358424ae8494d0927a124b4ee8e8590d0b1da16372de6c9dcb78795a16294244b9c4910b10a161de20389dc6f878ca161742427e04490b07a550beba14a8c250802a1601c180085a0f424121275d16e9a2dccb73921271d16de849b745b5c2269e16cf089950b2cf0358424a7a45450927a124bd22930891cb622a164342c779cceb421cf2536cd256858a50b10e841f42c3be0072110d96a1942c2e8484f38892160f2be17a1c2a11048d9084200a85807418044282494f68a1cd1435aa25c492b70896211294224288a6d088ae110fc471c844330944a3985422088620080a0f5f4120181402fb9a1ee08bca0275d1ae680585012ef7f5ccc6b68096731ac26757822a68051f342143537d966c5b0d20896e682b4984bb74920890e6819ef81480827340420201d480108a0a113a24373e1ee49d1be1135a7467844c9109621ba8c37498448a85909409d2933988a6c858a2110fc451c84a245782a1104431008236899ea93a54efaa84234d0469733d2267a24e943bea8208cf2439dd0d389d24608c74208282300849f215bdf227a822f0809d215b9e7c72822ce8e9914a2e2935b86ab10893b34a64213e4987bb74f1081cc3536844685a8c91d14421244e647d148a088fc11192ba15044220f8021e1084104a860215bdc1178486e90adcf77b9411678c8c8a4d6e26ac4224e8a87c930f4b41b4223448657044a2109220123e94448287e088c95c0a8a81100000ad8e23510884b10dd461ba4c22458f084a4ce4b31b2772b84451094923c8e425122b41508822000042282844e9089ccb2b92746f844d69d19e11324425886ea30dd261122c784250274a4ce6229b4221f88a3909448ac85422088620080a0f31c126779df4ef045d4b3b9a0169cd0cfdf991012cebe58822ae8094f3e28a0147cd08bdf509011df633acc6730d4df709b164344984bb74920890e68192b01480827340420201d4800809610128a014d40482818d90099a52244023880469008520259d7cb0a2d5d0129e7c514029e8092d00a3e68454047798ce5461bee7365166bd50d10118a8b2dcd056a28954210a021d2c4388084f32892020fea41480827340420201c020080a0f31c126779df4eea29d74339a026dcd0d998dacb0b520169cd0ce809675f2c28a57404a79f1450125a0147cd08a808efb19d663395086fb2cdb349a202318225b9a0ad4512edd2450843d4c710107e680def61480827340420201d4800956913b4c276848e6dc8ad690a2623c382bc648587a1f8c211024aae49d969159c2351e4ed50852913b502449c4ed0884de9013929c5a4289899910af192852a43c3c9b1c8aaad2822a43c3c55100a99c15b3646a3c569c93b2d1523846a3c80a093b3b95c7350cb855d69012c2025150284809050f1d1513840c6c564d1331621e2040214a256144a8a88364ec688788143052860040904805c1032c276564ec9c55d313a1f2163a404328044501052020054054550d8a9a829f582aaa2a78d8a91a29d2c53440a68294d01a9a0045b048b56115ab29c4e2a2988a119159d29b11456148ac111581a280043d048757d0f2da1e5843a84879054d1ca1d2343c22874290e83a1f00 16 6 8 9 2 6) (i - 336) t
          else
            (dagLookupFast 0xa8994b328b5d0c59f913c966794c83974f2aa2448c7888c5714a221441768016fe11ee73c0e7594e439c32b6706674c1d965f2acf4f3495c5262a2d03dfe6cf8cd6182c2cdc4fd09170fd31e0c31585e209730d6c0ee00d8000d 0x41e6f4376b41e674376341e454372b41e1c41e1241e0e41d0a41e0841e04da645da52b4371dc3c1c4371b43717437134370f41e0bda20a437094370541e8241d6741e6341e5841e4141d3a41e3941d2341e1141d0a41f0041e5841e2741e1141d0a41f004375849a4541e3d41b364443441e1141e0a41e0041e5841d2341e1141d0a41f004378249a6f41d6841e6741e4541e3d1ab3c4372b1a12a437231aa2241e1c41e1241e111a91041e0e41d0a41d004375841e2b41e1c4aa364aa2f4a91c435114350a43507435004375841e2b1a62a41e2341e1c41e1141e0a41d0041e59da65841d5341d4741e4341d3f41e3b1a73641e291a5271a01141e0bc1d0a41e0941e0541d01da40041b5846c4e4373641e3441e2c437114370a437004465846c514444e46c494443a4463641a274461c41a194240a443004375849a4541b364443441e1141e0a41e0741e00437584375141e3a41b3641e1c41e1541e0a41e0043759da55844457437531a35141e474374341e3f4373b1a13a44637d8c361a23440a2d40a291a0114370bc1f0a437094370543701da3004378241d7041e6c41d6841e3d4372341e1c41e0a41e0441e0341d0041e5841e1141d0a41f004378241d6041e5c41e4541e3d19d3c4372b41e231052241e1c41e1a41e1941d0a41d0041e8241d7841d7441f6041d5c41d3dda43c41d2b41e2743711da31041d0a41d0841d0441d59da25841f4f41f4b41f3f41d3b41f1341d0f41d01c3b001ae591ad5814f47140431ac3f1a83b1a42319f110b00b0400a19e0919c0519b0119a0047e5847e3643c1143c0a440004458241168474604165c44558445414163a445391983844536411244162041019410114100a4110040483da182410814047d4026914e684046540261c68604045d13f5c44559ce1581975641047445434103fc673e4453b11a3aca519ca5114040b0090a40401c630021483213822118120c7d2017014d6913e651bd5c20b5920958203561f14e1d14c12747119431af3a199381ca320da190af0b03f0a1960441981ce37f4197dce37b41971ce36f4196dce36b43165d916343159d9b58ce3564194f4194b43143d8b414193fd613e4313bd373a4191d03e1c4041741913c87124310fce30e48205da004d985918c5818956ce34fce34bd914317d41ce33fd913bc1b1d03d1cd8917ce313d910fd9f0541983d9e8241369c876741365c87634195dd375b41959ce35841353c8752c875141347413434193b41937d3736c87344132d4132941921d371f4130b03c0a44d0541959ce3584134f41347413434193bd5d27d261f4191dd271c4131b413174190fd690d4130b03b0a4010543158431364193441c274191141959ce35841357413534134f4193b41937190364133541331401214191dd271cc871a4190fd690d41983ce38241381c8780c877f41369c8f67413654195d41959d2758c874e41347413434193bd693941937d3736c8734191324132dc872cc872b18f2a41329c872741921d371f4130b0390a4040543183d988241981d37804197dd277c419714196d4316541961c87604315dd375cd3756187544194fd374d4194bd274943143d90414191d0381c4a51741913c87124310fd370e48205d970443137c3836420314312d4a829431254a82147a17d9d1647a0f4a8094a80548259d9d584064f4824bd8c424463fd9c3d4823b4061dc371c40a1340a0fd9b5918c58d274fd274bd9043d273fd903bca61d0371cd8817d2713d900fd9a0518b04d99584194bd964943143d95414313b43137d9836419354193143129d912741925431214191dc361c4a517419134310f4820543159d995841957419534194f4194b43143419354193143129d93274191d0361c4a51743159d9858419534194f4194b431434193f4313b41931d922f43129d94274191dc1a1c4a517419134310f48205d97044195841936413344191f4131c4a70341959d965841357413534134f4134b41347413434193b41937d923641335d5d3441921d921f4131d0ae1c44d0f4130b1860a41905d26034275842736432154320a43359d955842757427534274f4274b4273f4333b43337d943642735427314271d0351c427134330fd260e4270118400ce35918958c8753c874fc874bc8747c8743d373b18836c872918527d37211831fd371d1871cc871bc8717d370f1800d0ad0b0340ad870543183d9182419814197d41971d796f4196d43159d9058d37564194f4194b4193fc873e4313bd373a4191d0331c41913c87124310fd370e41901d610043159d9158419534194f4194b4193f4313bd933641931d922f4191d0321c419134310f41901c870041959ce3584135741353413474134341937d27364132d41329d5d154130b0310a 15 5 8 10 2 5) (i - 384) t
  else
    if Nat.blt i 624 then
      if Nat.blt i 528 then
        if Nat.blt i 480 then
          (dagLookupFast 0x8c8589cb87c886c484c883c47f5279d677c87391730271866e0e6a10664f658361515d8f5a4d559351514e8b4a90480a42d5414640053d8a3d803acb3ac03a4234d62ddc2b892a45290524d121cc1d911c451a0915d1120f0dd10bc8080f0020 0xa096141a8a464248c508947141ac23f414d874764e1419b2b22b4d840a0c71588d26c0e46c14889611fa89c23a4346c868d10d1021a1c43414aa8d958162a91c46a14919611aa91db504d892910e90d13a461c44814aa4d9550e2351a55414aa8dfdd1b2443555462764bd1a96aaa2946a4aaa885230efb91c55e36abc5d5505e3e0a55412aa8155500a4659f70b09114cefa8a444f4889677524aca3a464338274778d905149dc273b44076079230efb71c414368285cd10720a0b08814a0d613628aae4643c74a0cd9361a21e2046c1488a093b402447c434f6759e91fb9a6668558b882961051d12a384146c828d1051420a2741440828290f2d1c0384b4b0ab5452c1d25a364b04091c29114121a7b3a8d091990dfae20a58414ac829390526a0a3a4145674ca9050e20a0a3e0b27bd60f6ab9e9533c4a25611ca0a19be3a3c06e62cd8eb9a1d52d3a45267c8059858430a504b3e7563daab246534449ea092d231fa823b40863ec8bd4110a041dc74389184d0207a825844a389443941412468048cf891181232e24656f68a8919450526a82494d65e91881410f9cf1e44a3891049050728259f3ab09194d0327a824b48c7ea08ed0318fb12f50443ed87d030ee3d1c48c268283d232cfb5584889e9112d0a23a4643f664e91877da0e2141b48c2e8502c210520259f64b09a55d0129a014f404968051d0121a6b37f626c850d50a18a692df6058808a5010e8b21c40417ebc2b9c2c9d058f5cafeb94fd725f7b47e7086738dce69b1cc34f5c63d40b79c14fad173962a2c42c208523a82443008ede0e2bb21668442c88ecad108e2211a4422c8b44910c123b70456ce8856110a0a163a4426c884d0e3992122442c408ec450b052160842c088480110ac221494568a884d91093a162042638858390b0521600477048ee011dbda217846ee8a719d09ac2444e4767a8e8e91d1b2213438e648dcad1d13a3a23474408dc7cd08f23a0a4740086161232b2374248c748dc714f8929a3654040a7871230d2a000436b0911391b9ea373643c68878b14d159c42a46e148dc01232c244514889254915231b1c227488409187122072240a48600701992c152375938ab09115d1ba99c35143c8e545151ba1a4637f186c704d156169bf294884a8dc84d0902370bc3e148dc251b82a3701f58008860ce4c12168142cfbeadc10b3495067442ca885674aac1c85638c9c6f9310b23a214342c7f998f9109d9b33af56228842f088522109c6210884149f8221601dfc00886090eb3a2163442b0858e90b11a211142c14848010f2c21e2743a22874290f8021d5843a6c87c450f03aab0043d048ad9d0fb021d5f43cb087558ddaa2374e3549887d190ea29ba4443c828748d1b88a1d0a43e008ea090b342216442cc08797110a2a3a2b4423888469108b21e124421c886090b3c21674424c08597110ac221414426c884d0d8992162b4424e884450b052160842c08848011d2c2212b4423885829108423a5844256698a91091a211c44222884291083a1600442b3ea9610b29a164744286858fd109d9b636442526d49cd888a210bc2214884251082a1601f5200886090b4022b67442b0859591d271a14c42c468e8450b052160842c0fd20190b02212004430485a010ebe2126042cb8885611d271a04c43a8a88505109b2212747422858290b0421604424008856110a4a163a4426c8849d098e2160a42c008ee091dbda217846ee88e97109ac2444e4746c884d0d8992372b4744e8e8451d0523a0044307ea2090b409bc8042cfa6e5f10b34a216542cc39998110ae9b35c442b26e160dbab1b4543609c67d310b23928454428646d04d9119b01144217844291084e31084420a468110b00fa700 16 6 8 9 2 6) (i - 432) t
        else
          (dagLookupFast 0xa04e9d0d965b90198d0c8853858b82cb7e917bcb76d4701b6dc9675a62d25f8d5c4d5a8758c7549150904ad74889431641863ecb3d073b4736152d24298e264d24c6218d20c31f071cc917d416071504128a10490f050c4b088f06c702130008 0x44682444784016743a5c446584444e401454024143a3a446364443443a201aa1e4240a48182482684125c42358415464013a47a36482344822c1fc2a412201ba1edc318446b4444b2444b14449a40491416864468244478444701fb6e4165c1b95a446584445620f544444e20e4c481464024520d44446414163a1b338dae32404194240a40404482b4446b2446ae446a24218e4448a4468644680dbf7e446781fa764036f4826b421641b8621ce544033341923c87224251c44516444124030e44603d190244659dc25840647446434443fcf03d4463bd8c114060b04c0a40a0940a0548283d9d82d3d78406714826dc9564446614825d1cd54ce133d272317b224061d04b1cce116446134030fd3d0320a02482824467842164446561f654421421b64040a33184224251c445164a7584b84943c3a4a7364553443c201a61e4a71c43c0e4540a4b70448f824a7784215c48f584a7561f45448e4e4213a1b53840a334a72b2072a4541c4450e4a70a42104198024218243c7c412604165c4214142136421341f3324160a416084160447e59dc15843c5743c5343c4747e4343c3f47e3b47e37dc0361f8341d83243c2d47e2947e0bc3f0a47e0947e051980443c0144683db8824447d4447944475d647015f69446651c85c208581cc4c44643206412053a2043844637dbf361f7341f2324032d446291b7201b41ecdf194030b04a0a197044467f4197b4026f4046b43b6448258446564251c4441244683da08244479d647744475c877340169cdb6740265d7a63dab5c4465920258444574445340147d7c4544643dab3a44637d3d36d643444c2d446294020b0490a4838246c70dbe6e41a674b66343b5c4835846c4e4b54643b3a4833646c341f53241a2b4832743b201a31e4360a41959d3758c874e41347c87464134341937d2736c87344132d413294130b0480a4468247667446634215c1ee5a4465841352444514213a4463644434421204240a4465841d3a4a7271ec1e4461c41d0e4240a4825841e3a482364442c41e204231c4860e4468244480402674375c446584444e4373a44636444341fd324822c4022b1fc2a44627437201a11e4240a48282446804197c4837bd277a43a64444604465c44656db45440a4d44d4943a424251c4441240a0e4468246c7b444784447446c73dbe72444704446c4445c4465840a414443a1f8384463640a2b41427444204461c40a19446154440e1a20c4240a4b4584b45143c4e4aa4a4323647e1c4aa1947e1547e0a44682444784137446c73c8772444704446c4215c446584a7414213a1f8384463640a2b41427421204461c40a19446154210e1b10c4240a48258483514214248236421284251c483584b3414213a1d938483364b22b421204831c4b11a4210e4360a48f584b3514213a48f36421204541c4a70a4215843552421494163a421274131c4160a44659db858444534444f4444b1f54915e47446431c73a1f636446291f4271f3201d81e4461dd971c40a1b40a171b10e40a0b0470a44683dbd8244481d64804447dc877c2007b1ff7a444791fe78444751fb7415d69446651c65c44659d97581f94e1cc4c40347cdf4540343d86411b03a446371fa361f7341f2324032d12b2b4462911c271b02019f1e4030b0460a4467f4467b4026f4826b437641c5624825844656437424443e4463a4251c444124020e48259d9d58db8564224f4224bda5424463f4823bdbc3a4041dc3a1c446134040f437584375141b364443441e0a41e00446824766740a634445c1ee5a4465844452444514443a4463644434444204240a4aa364a91c4350a4465841d3a4a7271ec1e4461c41d0e4240a47a584ae5141d3a1c43842336487204821c4461a41d0e44682444804447f40267483634375c1c35a446584444e4373a44636444341eb3247a2c4012b1ea2a44627437201a11e4240a4b15848356437424833a4b1394391c46e0d4a9364aa1c4351a4aa0a483584b34141e3a1e7384833641e204831c4b11a41e0e4360a43d584863a4ae364b12c41e204ae1c4b11a41e0e1e40c49a3649e1c4831a4a0074a00041b5846c4e4373641e3441e2c49a2b1e42a437114370a437074370048359dbb581dd4e43f4741a431a33a483371e8361e6344022d1e52c483291e3204040b0450a4835846c5246c5146c3a46c3446c204360a48282446804467c4837bdbb7a44664444604835f1e15e4465c44656db75440a4d40a4944642d8c404251c40a1240a0e41a411db38483364ae2c46c204831c46c0e4360a 16 6 8 10 2 6) (i - 480) t
      else
        if Nat.blt i 576 then
          (dagLookupFast 0xde27d8d5cea9c9d3c456c050bb15b986b5cfb152a921a58ea1519f87991a95108e1c8a8e86cf834e7d97795171de6d91652261105d10591055cd51914e8c471e41573b973751309b2d0e2b862a8424d71e9918d7125a0d540a4c04d60346000d 0x44483d1f8244381c8680c867f4436dcef6b4436940261c7c5f4445d44459d1e58d1d4e4434b44347c864548a3f4443b4443724036d1d3444331c862f4432dc862b40225d6724c682323f2244421c881fdd51c4040fc630ddae0a4040940401c260044659df45844457444534444f45147446434443f4463b44435dda334102d446291cf1c4bd1b4bd0bc400a4bd094bd05dd8044440144683df48244481df3804447dd1e7c4447544471484694466544461c86604465dc885cdda562325444453d1e514444fd194d40347cf84544643d3a41d393645629dc52744621d1920df21f23d1e1ce1c4031b44413df1124030bc400a44409c860840305df004ddd584204bdce4948243def414823bd9d36420354462dded2c446254201dc471c4461b42217446134410f482094820548259def58446574ba4f4824b44647482434463f4823bdb6364ba354462ddee2c4ba1dc461c4461b464174ba134bc0fdcc0e44601dda0044459ded58443534434f4434bdec464413f4443bddc3647221dcd1f4431340a0fdeb0747201c4500dea5923b58d1e53d1e4fccb47d3a43d1e3fd3a3b22b36ccb2921d27d3a2123a1f1cd1cccb1bd1e1323912c040b0540ad1e09d1205444364432b4010d4430a401074250046c7b4446f48363446584444d4433e4443a402274461f4461c4240a4430840204443032370248259de9584465744653de8514463fd4b3d48237de7364bb354823144625d4b234021dde61cc651640213d380044483d1f82443814437dcef7b44369c8667402614445dd6a5b44459d1e584434fc864e4434bc864a44347c864548a3f4443bc631f4441d2361c40413d4a12c6311235104440fc880ddae0a4040940401c2600de24144637de5364102d446294442544621db51c4221b444134450bc410a444094450544659de5584444f41047446434443f4463bde127de41fdb41c40a1b44413de3124450bc400a444094450544558445364112c452244141c41a1a4401244559de25841057410538224f41047445434103f4453b44537de1364102dc692c4452941025d542444521db31c40a1bde01a40a13d0f124450bddf0a4450123100dde5923358d1d4fd1d4bd1d47c693fd2f3b2301fdda1d2321cc6913d2f0f1cc0acaa09ca7010530044483d1f82443814437d44371c86704436dc866c44369402614445d44459d1e5844347c86454033f4443bc631f4441ddd51c40413c63114440fc880ddae0a4040940401c26004467f4467b446774026f4826b4825844655444464443e4463a444244251c444124020e48259ddd5844657dd0554224f4824bddb464463f4823b40435446254041d0521c446134040f48259ddd58446574064f4824b4463f4823b4063544625ddc244061dc441c4461340a0f44459ddb5844357443534434f4434b443474523f4443b44437dda364522545121dd81f4441ddda1c4431bdd919411134440f4510945101c430022d5922c58dd557dd553dd54fd5347d3943d393722b36dd53522233d512dd392922a24ce51b0b60b0510a44483d1f8244379c867744375c867340161c685f4025dc635b44459d1f5844357443534434bc86494013fc683d4443b44437d1e36d1d344433144c2544421dd51c4020fc680d40201c260046c59dd758d2a4e46e4b4013fdd13e46c3b46c37dd63646e3140a2546c21dcf1c4020fd840d40201c420044483d1f8244381c86804437dc867ccef7b2277a44379c867844375c86744436d811614445d44459d19584033fc6c3d4033bc6c3944437d193644331c862f40325c6c2344421c881fdd51c4570fdc40d40301c260044659dc25842247422434443f4463bd3e3add03640429c7d2744621dd4114040bc410a444094040546c59dd35843f3f41a3b46c37dd236d2a3446e3140225dd12446c21dcf1c4040fc7c0d40401c420044659dc2584445340647446434443fcf03d4463bd393640629dcb27d29114060b0500a40a0940a0544659dd0584445744453dcf51401474464344637d393640a2d40a294020b04f0ad1f5922558c8657c865322451c864bc683fc883bd193722336c6c25c6c212221cc630f21c0dc630104e004048240274401604445c40658402524024d4013e4443a4021f4021c4021a40483c6b82457814047dc637440271402694046540261c68604045dc885c45659ccb58c63524574fc634d40347403434573fcbd3e4043bc883adad1c4041bc631a4040bc020a404012200046b59dce5846957c7d554454f4644b46947dca46404434023f46b3bdb23640435ce834404254041dc101c404134040f4040b2190a404094040542059dce58406574064f4064b40647406434693f4203bdb13640635ce73446925dcd244061dc0f1c464134640f4060bc0f0a46b0942005dcc0340259c7d5848c5740253c7c5140147402434013f4023b46937dcb3640a2d40a294020bc010a402012180048c59dca5848b5748b5348b4f48b4bdc94a48b474113f48c3b48c37dc83648b2dd0f2b411254102148c1ddc81c48b1bd5419411134100fdc70ddb00a40a0941001ca800404824016840264401604025c406584025548c46402424013e4693a40236402344021c42058402554514640236402344021c4025840251406364010a402592195848c57402534014f40147402434013f4023b46937c0f3648c35218334102d4452940125dc62446921daf1c4021bce61a4020bc010acbe5921e58dc457c6353c684fc6847c6343c683fc633bdc53721d36dc43521c33cb32dcb229dc42521b24c63211cb1cc631b0dd1ac630b0b50a21a012170024459243582425723e532344b228471603f1423b23c372383622f3422e312262d2212b12c2511d212291c21f0f2160d1ca0a0dc090b40104d00446b1446ad446a2202a040499482954218e1c98c4828244680446781f076421641ae62444604465cd38544043341923d61224251c40416444124040e44603d1f0248283d9d82db880dbd781ef76422714826dda8641ad62446614825d1d054ce233ce32344e1dc3a1cda1164461344e0fd3b034218241d7c43b70421584165643a4e1ee4c43b114160a416084160441200446b44449ad6498476914468d4168621284446824447c4447b444704165c44658444564444e1fe4c4163a1bc38dae3240a194240a4100447e5847e3647e341ec3243c0a43c0444682444704165c4a7412103844636444341fd32416201bb1e401194240a40104 16 6 8 10 2 6) (i - 528) t
        else
          (dagLookupFast 0xc3d4bfd0bf03bad1b691b1d3ac56aa09a4189e96985994ce940392c590898d0e89cd89c087c883137f4f7a93735d6f8f6ad366d0668162125a5f559351cf4e0f495343d63d993acb380b37823390304d2a1925d11c2716d50e620b8b05980016 0xdd05842243e17414463bdd23a44637dd0364222d422294442544621e1f20db81c4221b44413dd4114220bc410a4440982c05e1e3946c37dd23646e2de102883725e1d2446c2146c1de181c41a1341a0f1df0a41a0941a01c42004aa364aa2f4350a4aa37e1c36443354aa31e1b2f4352d4aa29435254aa214c5134c40f4aa0b26c0a4aa094aa054aa01c3e0044659dd0584445744453e18514444fe0f4a845474464340a2d40a291de1c40a1bdd91226b1040a0b05d0ae185843f3be163946c37e183646d25e1a2343f2146c1ddd21c46e1be101683713e191246c0f1dd0a43f0943f01c420044659dd05844453e18514444fe0f4a84547446434443fe183d4463b40a29e1527db71c40a1b44413de312dda1140a0b05c0a40a0940a054225843f5125d4a41a3641a2c41a1c41a1a4771241a0a84259e175841a5782253e16518224f25c4a82247822438223f8223b40a37e153640a2dde02c1dc1c40a1bde01a40a13d0f1240a0bc1e0a40a0126700dde5926e58d1d5326d51d1d4fd1d4b26949d1d4725b421643fd2f3b26a36caa212661fdda1d2681ccaa13caa0f1d70acaa09caa0105b0044483d1f8244379c867744375c867340161c685f4025dc635b44459d2b584435744353c86514013fc683d4443b44437d2936d1d3444c258112140201c260044659d8d58dde5643e47820434373f4463bd3e3ae14114950bc4b0a4950949505d6b0449e1c46e1a4a0004183646e3441e072620641d0041b5846c5646c3a4ab39437114370a43704437032610246c59d8c58e104e8923f8923b4953726036e133443725e122449521d6c1f49501c4a0041859d8d5841b4741b43d6f414443fcf03d4183be111141b0b05a0a4c309863058425889251877418773987c368782c8000a25d0044459dde5844353e10514434f4434be10498783f4443bd6e39e0f368782125c1f4441de0f1c878138780f82a01c2600d6b5926358e0e57d585325f51d7d3fd583b14439e0d3725e3625b34e092525721ca9010590046c59e0c5846e5746e53cef5146e47d7d424013fe0b3e46c3b46c37dd336ceb3440a21cfc191d60a4020940201c9f0047383e038240a81cfa8044c7dc867ccf97b2597a40a7981175e0a7344c69e096444c61cdd604735d40359c6c5840337d5936caa3440321ced20cf71fc6c191d50a4030940301c9d00820828927b87663864604375c8765bd6c5a8635887856864464c24587823e05228000a2540082082443778117344367811644015f40a5b820584c15181145864424c03984d368223485424811191d40a854088000045859e08584595745953e075145947e05428223f4583b45837e063640a251d30a40a0940a01e040082b5e4228241a7b2546c811604445c40a5840a5640a4640a4540a3a40a3940a3340a1c40a1a4431240a0a40a0440a0382083e038240a818117dd5a7b811712576c811698116581161256608115dc885c40359e0258caa5640347ced46cf745c6c33caa23255221d21c4031bced1a40313c86124030bc120a403012530028a59287582865728053277512644725a421633f1433b2733726f36265342582525221221191d10a0df090b8010580043a83d4382cae80e01784216943a654216143a5d24b4cc6e19c641143a0bc2a0a43a0943a0543a83d4382cf6704216943a654216143a5d24a4ccf619cf61119a1043a0bc330a43a0943a0542183cae824167d4167941675c8b68416614215dd30584213bcac3942137d4036dfc344162542121c8b0742101c110043b83e01824438143b7de007b43a7943b75dff7443a6143b5d44459c8758dfd4e4033f4033b43b37dfe36dfc3443b2543b2143b01c480041683c6e8241279c667741275c667341261c665f4165dc315b41659c6e584125741253c66514123fc663d4163b41637cf636c8b34412254162141601c0c0042159d045841647421434163f4213bc64274210bc140a421094210542159d045841647421434163f4213bdfb274210bc2b0a4210942105421584213642159c6458416574165341647421434163f4213b42137dfb364162d421294210bc110a4210124900c6e5924b58c6657c6653c663fc313bc8c3724a36c6625c31212480dc31010570041683c6e82412814127d41271c66704126dc666c41261cde604165d41659cf658c8b564124fc664e4124bc664a4123f4163bd2e3a4161dc311c41601c8200c648325082c3181c317d24c68c3161c615dd185924f5824e5624d4ec313fc613b2472a24607c61010560044481d1f7f4447dd1f7b44475d1f7344471d1f6f40269cbe6744665d3b6344659dea58dde56444534444fd1f4d48447446434443fc863e4463bc883a22d3640429cbe2744621d1920d381c4041b44413dfa124040bc410a44409c860840405cbe04df45923b5823356d1f53d1f4f2254dcfb47d3b43d1f3fd3b3b22c36c6b2921e27d3b211d01cc6b1bd1f13c6b0b0550ad1f09c6b0544483d19824436dc866b44369c866747461cfa5f4445dc885b44459d1f5844353c8652c86514434b4434748a3f4443b44437df336d1d34443314432dc862b40a2544421dd51c4570fdc40ddae0a40a0940a01c26004445846e494013d44336443344432b4431c4010d4430a401074340044682444804447f46c73402674445c4465b44658444564444d4443a446394463640227444204461fd191e4461c443124240a4430840204443032410247a59df9584155747a534824f47a434823f40137df8364be3547a3140129df7284152547a1dde71cdf61a47a1748213d4b11df50adc300 16 6 8 10 2 6) (i - 576) t
    else
      if Nat.blt i 720 then
        if Nat.blt i 672 then
          (dagLookupFast 0xe7e6e217d8a6d394ced3c956c397c04dbe87b8d7b356b205b008ac8ea7d3a05e9c5094218aa685d37d62791174146fd1699966cb644a5e585a5055544c64494c468b40983c12371434c9318d2d5128d223951f511ad211a50d51095004d20013 0x44483dde824437dd2a7b44379d1d7844375d1d74d2a7329f7244371d1d704436dd1d6c44369dfd64822614445ddda584033bcaa3944437dda3640325caa2340321ca71f4441ddda1cdfd1640313caa114440fd2f0d1f90a4030940301c2600d2558d2155412534163be4d3941637e4e3641235d21344123146e2d41225e4c24416214161dd801c41213d21114160fc870a41a0941601c520044483dde824437d44379d1d7844375c8b74d2a7329d7244371d1d704436dd1d6c44369dfc64822614445ddda58dfc424443be323944437dda3640325caa2340321ca71f4441ddda1cdfc1640313caa114440fd2f0d1f70a4030940301c2600e4b58e484a44643e47414463b44637e49364222d422294442544621e1f20db81c4221b44413cae114220bc410a444098420544659e4b584445744453e18514444fe434a845474464344637df23640a2d40a291f61c40a1bdd91226b1040a0bc510ae1858d2a4d46e4be424246c3be2a3946c37e183646d25e1a2343f2146c1de4a1c46e1be421683713e191246c0f1f50a43f0943f01c420044659e4958444534444fc874a84547446434443fe183d4463bdf236c873044629e4627d971c40a1b44413da912c871140a0b0670a40a0940a0542159e48584434f4214be42494163f4213b4441dc871c4ce134ce0f42101c11004a7584b8514214a4a7364a71c477124530a4a759e47584555745553e2a514554fe414a822474a7434553f4a73b4a737e463640a2d40a291f41c40a1b45513d0f1240a0bcaf0a4a70129600dde5929b58d1d53d1d4fd1d4b29949d1d472904216a3fd2f3b29a3629728d2f212951fdda1d2981ccaa13caa0f1f20acaa09caa010660041b3646e3442d072620641e0041b5846c5646c3a4ab394370a43704437032930246c59d8c58e104e8923f8923b4953729236e133449525e452449521d6c1f49501c4a0042159cae5841653e44514434f4214be42494163f4213bdfc39e433642121e411f4441dc871c4cd138610f42101c110043b83e408244381e3f8043b7de007b43a79dfc7843b75d5874e00732917243a6143b5dd715b44459c8758dfd4e8613f8613b43b37e3e36dfc342903243b25d582343b21d3c1f43b01c480044582460604165c445584105641146410454163a4453940a334141c4cc1a412124100a410044100344583e3d82410814107d81171410694456541061e39604455dc315c44559e3c58ca75641047e3b46d5545445434103fcb33d4453bc313ac6c33ca723d861c4031be3a1a40313c86124450bddf0a4450128e00d1f832b882c86812b780c867d2b37c2b27b2aa7ac86792a778c86752a274c866928f6416961c885dd19592a85829e4e22f4cc623f0e63dc623b28d39d19372a03629c342943224d28c622512e23c882111e1f226191f10ac6209c6201065004435743753d6b5141e3fe363d4373b44437e3836e373441e2d44329c86284ac25820214370b437094370543701c1f0044481d2b7f4447dd1f7b44471d2b6fd6b6c2636a40269cbe6744665d3f6344659e2058dde5647347820434443fc863e4463bc883ad1f331f01c4041b44413dfa12d6b1128b104040bc410a44409c860840405cbe0448359d9c58e1f564224742243d3e33d3e23dbc1c4221b46c13d3e114220bc500a82b0982b0546c01cef0044659d8d58dd4564374f4444bd2b4a43e47855434373f4463bd2b3a4951d1c51c4951b495174950bc4b0a49509e350849505d3f592725826e56e0347e0343d2b3fd3f3b2893a225331ef1ccee1bd2b1328811c6b0b0640ad2b09cee0544483d198247461cfa5f40a5dc6c5b44459d2b5844353c8652c865144347e0e428113f4443b44437e2336d1d3440a2540a21c86191ed0a40a0940a01c26004375841e424374149a3d41b36443344432841f2741e0a41e0441e004445841e42261404013d4433644334443194430a4cb074340044682444804447f4446f4376c2606a40267483634445c4465b44658444564443a44639444334461c4431243711285104240a4430840204443032840244459e34584434f44347e33424153f4443be321f4441dd291c4ca134ca0f1eb0a4010940101c260047a59df9584155747a53e0b514824f4823fd4a3de303a40137de636466358213141525e2f2047a1de311cdf61ad4a071ea0044483d1f8244381c8680c867f44369c8667d586425f6240261c7c5f4445dd6a5b44459d2958d1d4e8113f8113b4443728336d1d34282324432dc862bd582840225d6724c68232812244421c881fc86191e90a4040940401c260041b5846e4e46e4241f41e2e4041e3441e2449a2327a224370a437044370046e5846e4e46e3443728261264ae244012346e1946e0a4c907438004838246c7846c5c4835bd3e5a46c56e2b5446c4d4954a260484b54640245279444834146c334831c46e124951127f104360a46e084040446e0327e0248359d9c58dd25642247422434833bd3e3ad9c39dd2331e81c4041b46c13e14114040b0630a46c0940405e2d03e2c58d2a45e134246c3be2a3946c37dd3364c8254c72146c1de2b1c46e1be131640113e191246c0f1e60a4020940201c420049a364a02049a1f2621e49e1c4831a4b10e4c60d4a00043d58486424013a46e394ae364b1344ae204ae1f4ae194ae0a4ae0841e0727a0640259e295883657836534013fe283a4b537e2736e192c4b51d2791ce191a4b513dd111e120edd1071e500e2259276582694ee0a3fd5a3b27d3727c3627b34cef2d25f28c7c2527824d3e21224191e20acab09cab010620048359d9c58dd35646c4fd8c4a40647e27464834346c3fe263ecf03ddd333dbb1c4061b46c13d8212d8c114060b0610a40a0940a0546c59d3e5846e53e2652cef5146e47e254282b3f82b3bd2a3440a2540a21cef191e10a40a0940a01c4e0043759e14584435743753e245141e4743743d7d4241e3f4373bdd93440a2540a214370b437094370543701c1f0044683d3f8244481e23804447dd297ce227b2767a44471e0d6c835694466544461c8660e225f2755e4465dc885cdda562685440347d594540343e0241d19331e01c4031b44413df112d1911274104030b0600a40309c6c0840305df004dc255d9d36420354462dda22cd8d2b44625d8d234201dc4d1c4221b42217446134410f48209d9c084820548359d9c5846c4fcf04a8504785043cf033d9c1c40a1b46c13e2112cf01140a0b05f0a40a0940a0541859d8d5841b4f41b4bd8c4a41b4741b434443fcf03d4183b41b1dd8c1c41b1b41b1741b0bc4c0a40a0940a05e205927258d294f25e4ace147d3d43d293f2713dd3d3b2233318b1cce11bd291319a12270110b90b05e0ae0209e0205 16 6 8 10 2 6) (i - 624) t
        else
          (dagLookupFast 0xe152d960d64cd38bcf12cb8ec8cbc5ccc503c0d1bd8db5a0b24db087ad0eaa0ca553a444a0ce9d0f975792548964831981477c1577146da6652262c95cd858d0558d4fd74d4a489343943f1235e52da12acb255620d21bd413230e9205650015 0x41659d035841253d21514124f4124bd21494123f4163bd253641621c841f4161de711c412134160f41601c0c0041683c6e8241281c66804127dc667cd227b2cf7a41279c667841275c6674d2273412614165d41659c8c58c8b4e4123fc663d4163bc313941637c8c36c8b342ce3241225c662341621c311f41601c0c0042159d0458e725641647421434163f4213be5d3a4210bc140a421094210542159d045841647421434163fe733d4213b4210b06f0a421094210541659e725841253d21514124f4124bd21494123f4163bd253641621c841f4161de711c412134160f41601c0c00c6e592cc58c6657c66532ae51c663fc313bc8c372cb362ca34c6625c3121c310106e0042159d045841647421434163f4213bc64274210bc140a421094210542159d045841647421434163f4213bdfb27dfb1f4210bc2b0a421094210542158421364122442159c64584165741653416474214342137dfb364162d4212941625c8b24421214210bc110a421012c600c6e592c858c6657c6653c663fc313bc8c372c736c6625c31212c50dc310106d0041683c6e82412814127dc8d7b41271c66704126dc666cc666b1396a41261cde604165dc665cc315b1465a41659cf658c8b564124fc664e4124bc664a4123fcde3e4163bc663a4161dc311c41601c660041659e6f58e6d564124f4124b4123f4163bc8d3a4161dc6e1c412134160fcfe0e42b58428564283a42b3942b1c4280e42b0d42859e7058e6b4e42c4742c43428372c136e6b3442c2dc8e2c42c29cff274280bc8d0a41659e6f584124f4124bd01494123fe6e3d4163b4161d2bd1c412134160f41259e6d5841753e6b514174f4174be6b494174741743d0041e6c3641729d00274121de6a1c4171b417174120bc8b0a421584164542b3d4162b41659c6e584125741253c8d514123fc663d4163b416372bd36c8b344122541621c6611cfe592c258cde57cde532c051cde47cde430e941da7372bf362be34cde2dcde29c660b2bc0ac64832d882c3181c317d2d47b2d070c3161c615d1455bd18592d2582d15628f4e25a4c2cd462c944c313fc613b2c42a2c3072bb06c610106b0048359e6958e1f56422474834346c3fd3e3d4833bd3e33d3e23dbc1c4221b46c13d3e114220bc500a82b0982b0546c01cef0044683e5a82dde782337642269cfb6742265e3d6344461c6e5f4465dd3e5cd3b5b2b95a44659e5258dde5629b54e014a42247cfb4544643d3f414443fd1f3d4463bd3f39d1f33dbd1c4221b44413e40114220bc410a444098200544483d198247461cfa5f40a5de685b44459d1f584435744353c865244347e3f428113f4443b44437df336d1d3440a2544421c8619d640a40a0940a01c2600416584123d4163641234443194190a4170042182416804167f4167b4446f41667421634165c4215b42158416564163a42139444334191c412124160a4160841604416032b60241259d49584175741753c89514174f4174bc8e494823fd4a3d41237d48364173541731415254121dd4c1cc711ad4a07c870041683c6e8241279c6678c667741275d227344369c866741261d225f4165dc315b416592b55841257c665641253c6651c8b4e44347c86454123fc893ec663d2b43c4163bc313941637cf636c8b344122541621c8619c870a4020941601c0c0046c83e2282d2a7029f6e41a61d5a5f40a5de665b46c59e675846e57cef5646e53cef52d2a4e46e47e004282b3fe653e46c3b46c37e2236d2a3429932e002840a25d5a2346c21d3e1fcef192000a40a0940a01c4200412564124e4173e4123d416364123446e194190a41700416804167fe627e4167b41678e607646c6f41268416672ac664216342158416564163a42139e5d3846c334191c412124160a4160841604416032b10242159e5358e4e5641647421434213be5339dd733d371c4041b416134210b06a0a4210942105e640341659e6358d214e4123f4163b41637e6236d213441225e5e244162141601c5200e6158d214d4124bd2a454163be4d3941637e603641235d21344123146e2d41225e4c24416214161dcf61c412134160fc870a4010941601c5200416584123a416394163641234428204161f4ae194190a42c0841259e5f584174f4174b4153f412372ac3641735e5e3441731c8e2fe4c2c4b525dd1234121dd4c1ce4c1add107c87002b0592af58d22572ae56d22532ad4ecef47d223f2ab3ee5d3bc8c372a13629d34d2225e5d21227191ff0ac7c09e5d010690046c59d3e5846e53e265246e47e5c4282b3f82b3b46c37cec36d2a3440a2546c21cef19e5b0a40a0940a01c4e0044683e5a8244481e23804447dd297c44471c876c835694466544461c8660e225f2a95e4465dc315c44659d3d58dda5629854c874a40347d594544643d3d41d1933d971c4031b44413da712c87114030b0680a40309c6c0840305e590444483d198244379c867744375c667444369c8667dfc6447461cfa5f4445dc885b44459e58584435744353c6652c865144347dfc428113f4443b44437e2336d1d3440a2540a21c86191fe0a40a0940a01c26004445846e5141e42293404013d4443644334443194430a4cb0742500446824448046c7b4376c2926a402674445c4465b44658444564443a44639444334461c4431243711285104240a4430840204443032a60244459dde584434f4434bd2a4944347e33424153f4443be321f4441dd291c4ca134ca0f1fd0a4010940101c260048259e57584465744653de8514014f4824b4463fe553a48237e31364d1354d131e562c4021ddf81c40113e540ed4b071fc0044483d1f8244381c86804437dcef7b44369d58642916240261c7c5f4445d44459d2958d1d4e8113f8113b444372a536d1d342a4324432dc862bd582840425d4a24c63232a32244421c881fc86191fb0a4040940401c260042159e5358cf65646c4f41647d4c46421434163fd2c3edd633d271c4061b41613d82124210bc530a421094210544683e528244481df3804447dcf67ce227b2a17a44471e3e6c835694466544461c86604465dc885c44659d3d58dda562325440347cf84540343e3c41d19331fa1c4031b44413df112dfe11274104030bc400a44409c860840305df004e18584cf3be503946c37dd73646e35d2a3446e3146e2d4d025e192446c2146c1de511c4d013e4f1146c0fdbe0a41a094cf01c4200 16 6 8 10 2 6) (i - 672) t
      else
        if Nat.blt i 768 then
          (dagLookupFast 0x80a9be28de99ef0527782ba461c828daa66bc63532d9d32c8595f14ad0a15d2ca95551ac27c453818942046cd21a7107187c5d3c671dd18ea906e9b33ce1836cb23e51dd2707918807eb636a3173089b78432a20450f4386d342bac134a07690216806a8000d 0x41259e8f58417474823f4123b41237e8e36c71304172d417294d8254d7214120be6a0a47a09e8d074120547a01c870041683d038241271c8b6f4436941665e4d6341261c915f4165dc8439416372ff364432dd1d2b4162941225c7124c8b232fe2241621c841f4161dd801c4431bd1d1941617412134160f4440bc870a822094570541601c0c004217f4217b4467743a734216f43a6b446554163e4213a4313643c2c416244211c421124210e44657e4b5543a534214f43a4b4213f43a3b48237d99364223546531e8c2c421254822143a1d0741c43a1343a0f47e5847e3426c3243c0a43c0443c59e8c5844057440534404f4404b443474403f43c3b4432de8b2cdd92b26b2a4402543c2143c1d2fa1c4401343c0fe8a0d1840a40a0943c01c58002fc592fb58d2557d2553dda4fd304bd2547d3043dda3529a33d3031d252dd30292081d1881cd0d1bcd2172f9120bc0b0730a41683d258244369d1d674166541261c8b5f4165dc845b41659d035841253c8b514124bc8b4ac8b4944347416434123f4163bd2536d1d2b4162941621c841f4161dd251c4431bd1d1941617412134160f4440bc870a40a094570541601c0c0042158416554214942b4542136444334162b4191c443124160a416044120041658416414283d416364432b4161f4161c44319412114190a417004218241678416774216b42b674165c4215b421584444d421414163a421392f63842136444334162b416204211f4191c412124160a4160841604416032f50241259e89584174f4174b417474463f4123be883641731c712fdf623412214121dd4d1c4171b417174be134650f4120be6a0a44609e56074120548201c870041683d038241279c8b78c8b774436941665e4d6341261c915f4165dd2558d1d45416434163bc843941637d80364432dd1d2b4162941225d5b23416214161d2f41c4431bd1d194161741213c7112c8b112f3104160fc840d4440bc870a822094570541601c0c0042183e87824167d41679d257841675d8074444714216d416694216541661c8b604215dc845cdda4d4214b42143d304144435dda3342131d402f4162dd252b42129d40274461dd371c4031b4561741613e6c124460f4210bc130a42109c840842105d2504de55543a5343a4be824943a3b48237d983642235465314212de862c48229421254822143a1dc571c43a1b43a1743a1343a0f43a0943a0541659e8658412534124f4124b443474123f4163b41231da930e852fde32b41621e811f4161d412134160fc870a40a0941601c0c00e84592f058d8053e7a4fd404bd8047d4043d803fd403b23233d4031d40292e927dbf1d1871cd0c1bcd117d80132ef12e830fcad0b0720ad4009d400542183cae824167941675c8b68416614215dcac3942137d4036dfc34297324162542121c8b0742101c1100421824167c412604165c421494213942136444334122c416204131c4121242183cae82c847c4167941675444714216d416694216541661c8b604215dc845ccac4942137d403644435d2f33421314162dd2e2c4461dc871c4031b4451744413d1d124210f4210bc110a421012ec0043a59e82584a757e475543a534214fd364e4213f43a3b48f37d963642235464314a72de802c43a294212548f2143a1dc2a1c43a1343a0f43a0b2e50a43a0943a0543a59e82584a75743a534214f43a4b4214743a434213f43a3b48f37d923640a35464314a72de7f2c43a2942125e812448f2143a1dc231c43a1343a0fdfb0d43a0be7b0a43a094a7584324a4b83d4a7364553343230477244a71c4d61544012432114540a45559e805847757477534774f4774be7e4947747e7d428223f4553b45537e7f3647735d0f34477314772dd0f2be7d2840a254551d2e81c40a1340a0f2070a40a09e7c0340a01caf0043a824166842164416604215c43a584a7554164e4213a413364552c42128416244211c43a584a7554164e4193643c2c4211c43c5843c364772b43c1c4400e43c0d4320a44000421592e55841657416534554f4214b41647421434163f4213b42137e7b364553529633421314162dd5c2c421214a71d1861c40a1b44517416132e4124a70f4210bc110acae592ea58c8457c8453e324fcac4bc8447cac43c843fcac3bd30372e936e323529533cac31c842d1302c2061d1851ccaa1bcd017e32132e712cac0fcac0b0bb0a2e6012e30030259301582fd532f74f2f24b2db472d14316d3f1473b2f83622f2b2ed292eb212e21f2f11d2ee1c29c1b2941924e1712f1311f0f2030b1820a0f0090d2050ba010710044683d3b82444814447dd616c40269cbe674466544659e2058dde564444fd1f4d47347446434443fc863e4463bc313ad1f33da01c4041b44413cfe12d61114040bc410a40409c630840405cbe0444683d3b8244481d1f7f4447dc6e7b40269cbe6740465c6b6344659dea58dde564444fd2b4d47347446434443f4463bd1f332021c4041b44413e40114040bc410a44409c860840405421824168042b674165c42158416564444d4163a42139444334191c412124160a416084160441683c6e8241281c66804127d4127941275c667441261c8d5f4165d41659cf658c8b4e44347c86454123f4163b416372de36c8b344432dc862b41225c662341621c311fc8619c870a4040941601c0c0044683e208240669ccb6740665ccb6344461cf65f4465dd3a5b44659dea58e754a40647ccb45446434443f4463bd1e33d3d1c4061b44413dec124060bc560a444098380544483dde8244375c8b7344371d1d6f4436dc8b6b47461d0b5f4575de795b44459dde58443534434f4434be3f428223f16c3d4443bdda36d1d2b44421e321f4441de7a1c4431bd1d19822134440fd640a8220982201c260040483c6b82457814047d40269c6568c63674046540261c635f4045dc315c45659ccb58e79564574fc634d45f474d4434573fcbd3e4043bc313ac6333d7a1c4041be781a40413c86124040bc020a40401cbe00d1f832e082c86792b777c86752dd73c68610ef5fc635d2da5bd1f592df58c8657c86532d042c683f16b3dc883bd19372dc362db34c862d2642bd4425c8821228192010ac6309c63010700043a83d4382cae80e407826376c6e702cc6e4216943a654216143a5dd315c2c84cc6e192c218c6e1143a0bc2a0a43a0943a05c64044283642c3442d24262224280a421584165643a4e2934c428072d7064120043a824218043b7829276416704215c43a5b42b192c1184210a42104421032d60242183c9582e4d78e00702916ed2268416614215d421592d558e4d56e004ed22462cf444163fe5f3e4213bd3139c8d072c00642101c320041659e6f584124f4124b4123f4163b412134160f41601e770043a83d4382e75784216943a65d726342161e765f43a5d2c74ccf6192bf18cf6112d31043a0bc330a43a0943a0542183cae824167de4d7b4167941675e4d73e3f70416614215dcac5bd30584213bcac3942137d4036dfc3429032c8b2c2ce2a4162542121c8b072be0642101c110044483d618244379e3f774d375401614025d4d359e405843b574d3534d33f4d33b4d337e7536e3f344d3254d3214d301c540041659e7458d214e4123fe5e3e4163b41637cf636d2134412254162141601c5200 17 6 8 10 2 6) (i - 720) t
        else
          if Nat.blt i 816 then
            (dagLookupFast 0x9b2a4b0a64e2925c58fccc69562ba50c6683c9c075df2c4ef2974eab9255be2cd5676849b17ad79c8b46257aa2a95140d096e64711a1784fa4677d5373319398b84657922aa4933888abc3e1d1d668dc3c689630ce14af0924c38c217540616817640790000f 0x4218241678416774216b42b674165c4215b4444d421414213644433416204211f4191c412124160a41608416044160332f0241683d038241279c8b78c8b774436941665e4d6341261c915f4165de6158d1d45416434163bc843941637cf6364432dd1d2b4162941225416214161d32e1c4431bd1d1941617c841541213c7112c8b11325104160fc840d4440bc870a402094020541601c0c00cae4142137d623644435dde33421314162d4212941625421214461dce31c4021b40217416134460f4210bc140a42109421054215842136455334131c4401242159cae58416574554f4214b416474214342137dfb3645535e3233421314162d421294a71dd5d1c4021b4021745513d0f124210f4210bc110a4210132b00d035932c58c8b4fd1d47c8443c8b3fc843b32a1fc8c1d31a1cd1d1b2a419c8417c8b13c840f20f0b1910aea909ea905c840107f0044682444804136c402674165c44658444564444d4134a4163a44639444334461c41212413114240a402084020444483d1f82443814437dc667ccef7b2cf7a44379c867844369ea86440161d845f4445d444593285844357c865644353c6651d1d4e4013fc683d4023bc633944437d1e36d1d344432dc862bea8288112544421c861920e0a4020940201c2600416824287f4127841277416634125c4165b416584123a4163907e3841636412344822b412204161f47a194190a4170841259e89584174f4174b417474463f4123bea736df623412214121dd4d1c4171b417174de134150f4120bd4c0a44609e56074120548201c870041283d498241781c8e7f4177d41779c8978c897747a614125de5f5b41259d4d5841757417534013f4023b41237d4c36c712c47a25d4a23412214121d3261cc711a3251847a13d4a114120fd480dd670748101c870041683c6e8241281c66804127dc667c41279401694166541261c89604165dd485c41659c315841257c665541253c665140147c68454024341637cf636c8b344a42dc632b4162941225c892441621d4820c68194020bc870a40209c680840205c650441601c940041659ea658412574125340147402434123f4163b41637e9b36e893447a2de572b416294122541621df9194810bce30a412094810541659ea6584125742347416434123f4163b41637c2b36d4d344232ddf82b416294122541621df819d4d114230b1900a4020940205d495932258c8957c8953c894fd4a3fd483bd483732136c8935c8931df725c6521ea01d3191c2f31ad4a132a311d480f23f0720d0118f00c6e8333a82c6681339803387fc8669c31652d463c66611715fc315dc8c59318582f24ec86472a245c3143c663fc313b336373303632d3432932c862d3272bc3129c6625324243232332022c31211131f23e1920c0b18e0ac6009c6005c310107c00416804167f4216b42b674165c4215b416564444d4163a42139444334191c412124160a41608416044160307e0241200421b2421b1d83b0421ae421add62ac446a143a9d4219943a954169242191c6e904218e43a8dea18c42180e847e4467743a734216f43a6b416604215fe9b5e4215c43a5bd835a44655431364162c416244211c4211a42116421124210e421084210731e064210442103c8c02e87802f07e44679e527743a75d437342171c246f43a6dd436b42161d045f43a5dd435bdf45548237d983642235465314212de742c48229421254822143a1d07b1c43a1bc641a43a17ea11643a1343a0f43a09ea10743a05c640342183d628244471df36f4216d41669d5e6742165c95634215dc315cc955b42159d83584444f4214b41647421434163fd663d4213bc313adf3334461dd371c40a1b4561741613ea4124460f4210bc130a421094210542159d62584444f4214b41647421434163f4213bdfb274461dd271c4061b4061741613d82124460f4210bc2b0a421094210541659e9b58412574125348247416434123f4163b41637c2b364062d406294122541621de71947a0bd270a41209ea50847a0542183d6282444714216dc956b41669c92674216541661d2c604215dc955b42159c9558cf65631a544444fd1e4d4214b41647d4c46cf6453194442143c95414163fd2c3ecf63dd1e334461dd271c4061b4061741613d82124460f4210bc2b0a421094210541683c318241275d2c74c667341269c666744365c666441261c665f4165dc315b41659c6e5841257c665541253d2c524434741643e5d414123fc8d3d4163bc8b344432dc862b416294122541621c86194440bc870a811094570541601c0c0042183ea18241681c31804167dc317b444714216d4166942165c84564444fc884d4214b41647421434163fc663ec313dc88334461dd371c4041b4041744413c86124210f4210bc110a42109c310842105c310441601c660041683e748241281ea4804127dd827c41271c66704126dc666c44369412614165de6c562ef5444347dfe46df145274444123fd5f3d4163bd4239df12b4161d41213c66114160fc8c0dc870a4030941601c0c0042183c6482416814167d443714216d41669c666842165c3164416614215dc84564434fc864d4214b42143c3142d41414163fc663e4213bd4139c86334441dc871c4161bc661a44417403134450f4210bc310a42101c130042b59c965842857428534dc474dc434283f42b3bc91344dc2dea32b42b294282542b21ea2194db0bc8f0a40a094db0542b01c2d0042183ea182416814167d835714216d41669ea0684216541661c6660e9f5f3135e4215dc315cd25564034fdf04d4214b41647d5e4542143c8c424163fc663ed5e3ddf0334031dd371c4031b4451740313df0124450f4210b0200a41601c660031d8331c82c8c8131b80c8c7d3187cd1971d186dc8c69d1865c8c6131760d185d3165c2f1562ee54d194f2a04dd184b24f49c8c4713145d18431204123c3320b1d18d1ccda1bcb417c8c1331512e9e0f0bf0b07a0ad180931408d18053120444679dea7743a75d437342171d626f43a6dd436b42169d046743a65d4363dea5548237d9b3642035420314212de9a2c4822942125cf6244822143a1d0791c43a1b43a1743a13c951243a0fd620e43a09c950843a05d620423b55d9d3718c36cd435cd431d042d30a2ce9829d0425e9821cb11d0781cd431bd4317d4313d430fd4309d430542159d045841647421434213b4210be9d0a421094210542183d838241671cf66f4446de9c6c30e6a41669cf66742165c956342159d04584444f4214be764941647c9245421434213bd423ae7639d1e334461dd271c8381b4561741613d2c124460f4210bc2b0a421094210543a83d43824467943a754217143a6d42169d4268e7667d3a5548237d903642035420314212dd772c4822944625d1e2443a2143a1dc331c43a1b43a1743a13c951243a0fc950e42101e9b0042183d048241679cf67841675cf67444471416694216541661d2c604215dd775cd1e4d421371b8364162dcf62b42129c9527d271c4031be970d4210bc2b0a42109d770842105cf604ded4d41e3741d2d41e2941d2541e21d8d1c4721b41d1341e0bc5a0a41e0941e05e9a5930a58d824fd824bdec47d823fd773b2392b19b1dd8213d770f17b0ad1109cb0010770044659e995840647446434443f4463bce7274060bc560a444094450548283e9882420714826d4466948265d1e603083ce972b4201dc591c4461b40317ccb1243a83d43824447943a7542171cf67043a6dc956c4216943a654216143a5dd1e5544637d273642135cf634446314032d4642942125d77244462143a1d0921c43a0bc330a43a05c9504c950342d59e96584db4f4db4b42b4742d4342b3f42d3be95334d91de941c40a1b4d91742b13e92124d90f42d0be930a42d0943a83d43828387943a7542171cf67043a6d4216943a6542161cf660e915f3055e43a5dc955cd125540337d903640335464314212dcf62c4032940325d12244642143a1dc331c43a1bc951ac951942101c2b003105930f582dc4f2d24b170471484330d3f30c3b238332091d18a1c0f31b0d31730b13309123070f0be0b0760a30609304054167dd037b41679d037741675d037344471dde6f4216dcae6b41669d036742165cae632fc58dde4d4214b42143cae414213bd033a42137e843644435dde33421314162d4212941625c8b2442121c84204461dce31c8421b4561741613e6d124460f4210bc140a42109c840842105d03042fb582334dcae4bcae432ea41cae3be87372f036dde3529b33cae31d032dcae29d0325cae21db81d1891cd0e1bcd317d0313e900fcae0b0750acae09cae05416414283d4161f4161c44319412114190a41700416774216b42b6742141421394213644433416204191c412124160a41608416044160330002 17 6 8 10 2 6) (i - 768) t
          else
            (dagLookupFast 0xe2a3dc98d2a8cb1ec1e5b866aee6a71fa2539c9793658bde888d85cb8152792170a26b5562255963502547e13de8369d2f5d2ad2235e21481c54169712510c5802290008 0x4127dc667cd227b41279c667841275d22734436941665412614165d41659c315841247c6645443434123fc663d4163bc313941637e9b36c8b344432dc862b416294122541621c86194440bd610a402094020541601c0c004125741253eb5524434741643e5d414123fc8d3d4163b41637eb436c8b344432dc862b416294122541621c86194440bc870a811094100541601c0c0041681c317f4167dc317c444714216dd316b41669c96674216541661c6660c315f42159d8358c84564444fc884d4214b4164742143c8833c31234461dd371c8111b4561744413c8612c311134f104210f4210bc110a42109c310842105c310441601c6600412814127d44369e406841261d855f4165d41659cf658e6d564124fc664e4164bc314a44347eb346dfa4528b444123f4163bdfa2b4161d41213c66114160fc6e0dd610a4040941601c0c00416814167dc967b44371c866f4216d42165c3164c616341661c66604215dc615b42159c9558c84564434fc864d4214b41647c664642143c31424163f4213bc86334441dc871c4161bc661a44417404134040f4210bc310a42101c3100416814167d402714216dc646b41669c6e6742165c6e6441661c6660c6e5f42159d6258d03568204fcbe4d4214b41647d4946421434163fc663e4213bc313acbe334041dce31c4041bcbe1a4041740413cbe124040f4210bc140a41601c6600c6e8133d7fc6e7d33a7bd1f712df6fc646d2d86bc6e6917667c64651496331d593105830256d1f4f28a4dc644bc6e47c6443c6e3f3503ec643b34e3a244332141d1941cc6b1bc6b17c6e1334d12d3b0fc640b0820ac640934c08c640534b0442183ea18241671c6e6f4446d41669c6e6742165c646342159d0458d03564444fd1f4d4214b41647421434213be5d3aeb239d1f334461dce31c4041b40417416134460f4210bc140a421094210542159d04584444fd2b4d4214b41647421434163fc64274461dce31c4e01b45617416134460f4210bc140a421094210542159d0458d03564444fd2b4d4214b41647421434163fda23dd1f334461dd9e1c8201b44517416134460fd3e0e4210bc140a42109c96084210543a83d4382cae8044679d3f7743a754217143a6d42169e5d68eb267d3b55c643d3483c48237d913682035465314212d48229eb02844625d1f24c64233472243a2143a1dc2a1c43a1beae1a43a1743a13c641243a0fc640e42101c6e0042183d0482d038041679c6e7842175c647444471e4070d2b6f2886e4166942165416614215dd1f4d421371c9364162dc6e2b42129c6427ce31c44e1beaf0d4210bc140a42109ead084210544659dc258dde5642247422434443f4463bd3e3aeb1114040bc410a444094040544659e995845f47446434443f4463bcbe274040bc410a444094040548283e9882e908048d714826d4466948265eb064d1f603445e3433ceaf2b44e1dc5e1c4461b44e17c6b16c6b1243a83d4382cae8044479d2b7743a7542171c6e7043a6dc646c4216943a654216143a5deae5cd1f5544637ce33642135c6e344463144e2d44e2942125ead244462143a1dc641c43a0bc640a43a05c6404eac0343a83d4382cae8082079cee7743a7542171d607043a6d4216943a6542161c6e6043a5dc645cc6b5544e37d913644e35d133444e314212d44e29c6b2844e25c6b2444e2143a1dc2a1c43a1bc641aeac1942101c6e0031c5930f58301562b84f2874d2504b13547121433493f3463b243332131d1931c0f41b0d517345133420f0c10b0810a341093400542183c64824167de9b7ceab7b444714216d416694216541661c6660c8c5f42159d6258d25564444fd194d4214b41647421434163fc663ee9b3dd19334461dd9e1c4031b4561741613da7124460f4210bc140a42109c310842105c8c0442183c648244471d1f6f4216d41669c6e6742165c64634215dc315cc645b42159d8358d03564444fe584d4214b41647421434163fc6e3d4213bc313ad1f334461dce31c4221b45617416134460f4210bc140a421094210542183c64824167d444714216d41669d48684216541661c66604215dc315c42159c9558c84564444fc884d4214b41647d2e46421434163fc663e4213bc313ac88334461dc871c4031b4451744413c86124210f4210bc110a42101c6e00c8c8333e82c86692b767c3165c66611345fc315d33c5bc6e5933d58c66533395233851c8647c3143c663fc313bc8c3731b362f734c862d2a72bc3129c6625c3121242192110b1920ac6c09cb505c31010800042183d6282d037844471d1f6f4216d416694216541661d22604215dc645b42159ea158d035632c544444fd1f4d4214b41647d4946c6e453224442143c64414163fd223ec6e3dd1f334461dce31c44e1b44e17416134460f4210bc140a42109c96084210541683e9b8244369c866741665412614165d41659c6e5844347416434123f4163b41637d6636c8b344432dc862b4162941225c892441621c86194440bc870a44e0944e0541601c0c0041683eab82443694166541261c8d5f4165d41659d6658c8b4e44347416434123f4163b41637eaa36c8b344432d4162941225c892441621c86194440bc870a4df094570541601c0c0041682412804127f416634285f416584124e443454123432f324432b416274172441223c8922443194190a41700421b4416b2416b14219542b914168642185c318442182416784446f4165c4215bc315a4165632e544444d4214941246416453264442141444334191c412124160a41608416044160333702416584283d41636412344432b443194130a4120041682412804126c4126b4285f41658412564164a4164943a4644345285444432b4161c412114120e4160d3350c4130a41200421824216b4126842b6717366416644126042b5f4165c42158416564024d41246416424123e4163a402334191c4021a40216402124160a4120042182416804167f4216b416644216342b5f42158416564434d4164242141443334311c4121a443164120041659e64584125744347416432d6414123f1733d4163b41637cf6362f5344432d2a62b416294122541621241194430bd370a402094020541201c160042183ea18241681d6680eaa7f444714216d2d56b4166917267421654215dc315cea15b42159c95582f4564444f2a54d4214b41647421434213bc313ad8339240334461dd371c4041b4041741613334124460f4210bc130a42109c31084210533304332033310241658416414283d4432b4161c443194190a41700 16 6 8 10 2 6) (i - 816) t)
def s13Data : Nat → Nat × Nat := fun i =>
  if Nat.blt i 448 then
    if Nat.blt i 192 then
      if Nat.blt i 64 then
        decodeNode 10 22 0x31500b0e42ac380aa4dc2a6280e8ca03a9330aa4b42a92c0aa4b0350250d58a82a0330aa4d0310280c409c2a0290b80202e0250a81002b0280ac03c2a314008c5028037009880243140940a02403300b0e022c3c07b0e01ec3c07cc501e02b0098801a31406c0a01a02700b0e00c92c0318a80c92c054ca40c63404cc540c62a03c0940f01903cc500c0080340d80c01d0098a00762001d8a00831401c04c0292c0140d00302800c03c0200800407c00 (i - 0)
      else
        if Nat.blt i 128 then
          decodeNode 10 22 0x6281f64b07e0281f64cc02f441ee4b402c391df0e07701e1de4b002c381cb0e07492c1c98807262a008cdc0292c1bccd06c3281b00406c33300b0e06ac3c19b0e06662019d8a06632b00b0e05992c18e4c459c3c1864b45903517e4b05992c1718805c62a1664b05a332164ca40232815cc9c02c3813a4b04e62a13b0e05262013a4b04f62013cca44e31d0080304cc381024d8406421030f04762811d8d8409311118a8446341018a8426281000c040 (i - 64)
        else
          decodeNode 10 22 0xc392130e0840102f70e0bb3302ee4d884c382e58d4840102de4b0b53242d58a4849402c1890b29342c00f0b06212118c0ae9362ac0c4ab0192ad880843142a4d088462029ccf88492c290c50a4336211880a0314284ca0a03322118f09c63c274c509c31e210d0098334260ca09831a2101088403e2130f0940362130e092032211880900292130e08792c21cca4876342280c08a31521cc508703621c0a084314214078840090070e402c3800a4dc02 (i - 128)
    else
      if Nat.blt i 320 then
        if Nat.blt i 256 then
          decodeNode 10 22 0x9363e18d4f86293e00c0fc3353e00c4f801e3e0034f80083dc09c010243d7d10d8c38361880f26303c64d8d86423618f8d863d3630e0e99363a5880e901e3a58f0d8c3c39d8d8d86203958c8d8c38388100e26203618f0e03353618f0dd024374ca4d863c36cc50d862a364108d8013004040d6f4430c040d4c3830e4d8c331d30c108c3c383364b0cd62a334100c362832c0d8c3c3831e4b0c762a31c0d0c3c383124b0c402830c03c01f44210040c0 (i - 192)
        else
          decodeNode 10 22 0xc4fd885376204dcd09373414dc0d93763c4e4079370084dc0cc01f4448f10923c3e48f0e12392c48c0c13062a48cca5236304b4c75236344a18d12a03c4a00c12831548f0e12631448e4f12404248c0ac01f443df0e0f79363dd8d4f76293de5011a03c4680311a6213dd880f73363dccd4f70423dc0211403e3dc0a4f7c3842a4b10a3294298d10c0304300910c315428c510a0283dd8810863c41188104030414c510401e3dccd1020093dfd10f8 (i - 256)
      else
        if Nat.blt i 384 then
          decodeNode 10 22 0x285fc09d79c385ec0a57b0085ec0957900f5e4c5001f4452f0e14b92c5d64f54b00c5ce4b17293152e4b14b92c5be4f16e62a52d8a96c33552d8a16a32b52e4b16893d5924b16693c5958a96432952d8816263c584c754b9365398a15e63653a4f55992c56e4f15a62a5658d14e63455c1214e93154a4b15493054d8a9526345440f14e0305380314e31552fd114c31452c0dc01f444df0e1379364dcc714663d4dd8f1446354dd8a5379404fc0f13f (i - 320)
        else
          decodeNode 10 22 0x3276fd8d1be03e65b109b09346e8cd1bac3e6c30e1b09366c24b1b53256d64d1b003e6c00a5b06286c4075b003265b0e59ac386680dd9a0346a40a1a901c6a40cd9a92c694ca1a63256940a59a9316818a9a0032680075a001d66804d9a03467403d9a0096680219a0306580c19893665c039963150070e579c385e64dd7962863e4b19032863e4cd7992d5e70e18b00e62e4b179c3860e4b18362060cc518632560c0218402560d8a9790335e64d17f (i - 384)
  else
    if Nat.blt i 640 then
      if Nat.blt i 512 then
        decodeNode 10 22 0xc3c7ca509f26287f0ca1fc93e7ca4b1f26367c80c1f862a7ca4b1f36317ccc95f30267cd8a1f263665b0e5d2c387480f1ee937748091ec6287a8ca1ea93374a4b1e303079d8a9e332a78cca1e402678e4c5d20407864b5d29317624b1d8631760c95d893076c099d8625764091d862a74b0f1d632b748d09d332874cc9dd263465b0e1cb02473e4b5cb92c72d8a9cb31972d8a196f446fa4d9be62871d8d9bec386fcca1c49316fcc95c262a6fcd01c0 (i - 448)
      else
        if Nat.blt i 576 then
          decodeNode 10 22 0x288fe4ce160248f64b616c388e40963901e8e64b21600c8dd8823501c8d58ce16c388c1882300088c40963062a85989e16c398ab0e22a92c8a80aa2a620858cde16c3c89ccae16c3888a4c62292c889882223298580222001b85b0e21792c85d8a61702a85c02617c388618a61800885c0661631d007d1596f4465812212c436580c2109348358d20d3348370fd96c396580320ac3865b0e20432881ccc6040328100c20493665b0e20264265b0f5f2 (i - 512)
        else
          decodeNode 10 22 0x1c9f80327e92d9e24b27862a9e00427a6209e40aa7893194b0f2740409d00727492d94b0e2700359c00767092c94b0e266931998c526c01c9ae4b2666319998826600899c0966662a948cde52c3896c0426200c9864b26093196e4b25b0089740965c62a96ccca52c3c9640ae5263e94c10a5302894d8fa5400894c09e52329007d1246c3891a4da46636918d0a46c389224b24800892406648328918046463270070e616c3885a4de1600c9064b23f (i - 576)
    else
      if Nat.blt i 768 then
        if Nat.blt i 704 then
          decodeNode 10 22 0x92caf18aabc92caf4c52bc010aecccc0103cae7d128dc42a34032b6c38ad00d2b4c3ea370f68d00cac70e6abc38aae4daab636aae4b2ac036aaf0f28d040aa70e28d942a34032a692ca8d8a2a3028a8e4fa8dc3ca864b28d93ca7d8da8d93ca758aa8dc38a564b295631a5588295326a5402296025a558a28d00ca4e4b29293ca418a29033ea340228e031a34cac0101ca2f0e652032a2007688c3894a4de5201ca100328492ca058a281028a064ce52 (i - 640)
        else
          decodeNode 10 22 0x92cbf80a2fe933b8b0e6f9c38be5882fa01ebe64b2e2637b880c2f500cbd5882f301cbcd8cee2621b8b0e2ef01ebbd882e2327b88022ec027b8b0e2e392cb8d882e801eb8c026e3c38b9007ae4008b8c096e262a007d12dac38b6a4b2de93db6a4b2da62ab680f6da337007d12bb010b5c032d6c38b570f6bb01cb4f0e2bb936aed90abbc3cb398a2ce336aef0e2ca92cb298aaca334aef0e2c592cb14022c6019b14ca2bb011aef0e2bc92cb064c6bc (i - 704)
      else
        if Nat.blt i 832 then
          decodeNode 10 22 0xc38007d133cc38cf00f73c937007d1320c42c831072000ccde4b720018cd407b3100ecc40373100ccc64b32000ccbd8832e62ac830e32a008cac0972a628c830e328329c818832531cc940ab20029c830e32192cc840a3209330040431ef45c4bd1312c42c4a4d319334c670fb12042c480fb1201ec4804b12040c4c03b1292d0070e704c38c118f30e037c100cf0401fc130e30a01ec100d30801bc1004f04040c1403f0492c0070e6e2c38b8803300 (i - 768)
        else
          decodeNode 10 22 0xdb4b01cd3c0cb4b01ed2c04b4b00ed2f0e401037d000d347028d1c0cf4001fd0010343034d0c06f40013d0003f40 (i - 832)
def s13Tags := dagTraceTags s13Mask 175 (dagTagBases s13StockWords 0x7c01e18706433043fcaacb7f361657dab2ddbe290897e7e3ffcfeeb57cb7fdfdf7faeefe47e37fbf7ddbb1a18e2465d3916ae4da062ecd60e6a42f16ad304934f9401a7083c605263d201a2800024e4d4028410204b5b001c01000308412000cc00c676a41457ca5214952809bf 0x10e01452c7ff25087eb5efca9e2b0540f08dbebd0c071cbd962f8726af68408193224b70c4e242a84d19a3a024d6c2ae6ca17ce9582dedb70e8ebb8a696d49b4f9662386f6be3fdeeea7d1666ef2f7ed1e69c465b4f4b124e5edbadd603daf6b068553de1d6ebbf9b54942adbfd 175) 10 s13Data
def s13States := dagTrace s13Mask s13StockWords 10 s13Data
def s13Active : Nat → Nat := fun i => unpack 0x33db6dd2dbedb2db6cb2db64b2eda6bee96496db74b6db2db2db6df6cb3acf7fbdde43bfdf7fe4dfe9a636fbcdb6db6f37fb7dffdf6db7db6db6dbedb6f96db6df6dbfbfffff5f6df6fb6d96cb7db6dbe4b6db6d97f93f7af365b6d3cdb6f96db7dbffbedef97fbeeff9fffebfffeffffffffedbfefef36dffdb6df6ffcdb6fb6dd7dbbdb6ddedb8d92dbfdbb65ed8edffff7df25b60005bedf7dfec9edbedbe1f6192fb6dbedb6f96db6fff5f7dfedf6dbedf6dbb767d9e2e77e40c0036c000b6df6dbcdb79b6d96db6db7d9efe6db7d92dbef37db25bf6dffffe96dfedb6f92496db77e6dbedb6dfefb7df6f36db79b6fbfdbeffedb6efb9bbfe7fb77b6db6db6ed6db6df6f9ffbb6ffffb7f6cba4b6d9669b6b6fb65b3db2c92e9edbeffe7b7fb7db6db7fb6dbadb75f66b2dbedb6ed64b2dbb5db4f7eb7ddbdf6dbec9 3 i
def s13Check := dagGuidedNode s13Mask s13Goal 849 s13Chart s13Cuts s13States s13Links s13Active s13Sample s13Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Roots : dagCheckRoots s13Mask s13Goal s13Chart (dagKnownCloses s13Goal s13Cuts) s13Witnesses (dagRef 849 s13States #[] (dagActualLinks s13Links) 0) s13StockWords 10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block0 : treeBlock 0 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block16 : treeBlock 16 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block32 : treeBlock 32 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block48 : treeBlock 48 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block64 : treeBlock 64 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block80 : treeBlock 80 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block96 : treeBlock 96 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block112 : treeBlock 112 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block128 : treeBlock 128 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block144 : treeBlock 144 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block160 : treeBlock 160 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block176 : treeBlock 176 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block192 : treeBlock 192 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block208 : treeBlock 208 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block224 : treeBlock 224 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block240 : treeBlock 240 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block256 : treeBlock 256 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block272 : treeBlock 272 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block288 : treeBlock 288 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block304 : treeBlock 304 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block320 : treeBlock 320 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block336 : treeBlock 336 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block352 : treeBlock 352 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block368 : treeBlock 368 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block384 : treeBlock 384 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block400 : treeBlock 400 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block416 : treeBlock 416 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block432 : treeBlock 432 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block448 : treeBlock 448 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block464 : treeBlock 464 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block480 : treeBlock 480 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block496 : treeBlock 496 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block512 : treeBlock 512 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block528 : treeBlock 528 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block544 : treeBlock 544 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block560 : treeBlock 560 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block576 : treeBlock 576 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block592 : treeBlock 592 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block608 : treeBlock 608 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block624 : treeBlock 624 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block640 : treeBlock 640 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block656 : treeBlock 656 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block672 : treeBlock 672 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block688 : treeBlock 688 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block704 : treeBlock 704 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block720 : treeBlock 720 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block736 : treeBlock 736 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block752 : treeBlock 752 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block768 : treeBlock 768 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block784 : treeBlock 784 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block800 : treeBlock 800 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block816 : treeBlock 816 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block832 : treeBlock 832 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block848 : treeBlock 848 1 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Blocks : treeBlock 0 849 s13Check = true := (@treeBlock_merge 0 432 417 s13Check (@treeBlock_merge 0 208 224 s13Check (@treeBlock_merge 0 96 112 s13Check (@treeBlock_merge 0 48 48 s13Check (@treeBlock_merge 0 16 32 s13Check s13Block0 (@treeBlock_merge 16 16 16 s13Check s13Block16 s13Block32)) (@treeBlock_merge 48 16 32 s13Check s13Block48 (@treeBlock_merge 64 16 16 s13Check s13Block64 s13Block80))) (@treeBlock_merge 96 48 64 s13Check (@treeBlock_merge 96 16 32 s13Check s13Block96 (@treeBlock_merge 112 16 16 s13Check s13Block112 s13Block128)) (@treeBlock_merge 144 32 32 s13Check (@treeBlock_merge 144 16 16 s13Check s13Block144 s13Block160) (@treeBlock_merge 176 16 16 s13Check s13Block176 s13Block192)))) (@treeBlock_merge 208 112 112 s13Check (@treeBlock_merge 208 48 64 s13Check (@treeBlock_merge 208 16 32 s13Check s13Block208 (@treeBlock_merge 224 16 16 s13Check s13Block224 s13Block240)) (@treeBlock_merge 256 32 32 s13Check (@treeBlock_merge 256 16 16 s13Check s13Block256 s13Block272) (@treeBlock_merge 288 16 16 s13Check s13Block288 s13Block304))) (@treeBlock_merge 320 48 64 s13Check (@treeBlock_merge 320 16 32 s13Check s13Block320 (@treeBlock_merge 336 16 16 s13Check s13Block336 s13Block352)) (@treeBlock_merge 368 32 32 s13Check (@treeBlock_merge 368 16 16 s13Check s13Block368 s13Block384) (@treeBlock_merge 400 16 16 s13Check s13Block400 s13Block416))))) (@treeBlock_merge 432 208 209 s13Check (@treeBlock_merge 432 96 112 s13Check (@treeBlock_merge 432 48 48 s13Check (@treeBlock_merge 432 16 32 s13Check s13Block432 (@treeBlock_merge 448 16 16 s13Check s13Block448 s13Block464)) (@treeBlock_merge 480 16 32 s13Check s13Block480 (@treeBlock_merge 496 16 16 s13Check s13Block496 s13Block512))) (@treeBlock_merge 528 48 64 s13Check (@treeBlock_merge 528 16 32 s13Check s13Block528 (@treeBlock_merge 544 16 16 s13Check s13Block544 s13Block560)) (@treeBlock_merge 576 32 32 s13Check (@treeBlock_merge 576 16 16 s13Check s13Block576 s13Block592) (@treeBlock_merge 608 16 16 s13Check s13Block608 s13Block624)))) (@treeBlock_merge 640 112 97 s13Check (@treeBlock_merge 640 48 64 s13Check (@treeBlock_merge 640 16 32 s13Check s13Block640 (@treeBlock_merge 656 16 16 s13Check s13Block656 s13Block672)) (@treeBlock_merge 688 32 32 s13Check (@treeBlock_merge 688 16 16 s13Check s13Block688 s13Block704) (@treeBlock_merge 720 16 16 s13Check s13Block720 s13Block736))) (@treeBlock_merge 752 48 49 s13Check (@treeBlock_merge 752 16 32 s13Check s13Block752 (@treeBlock_merge 768 16 16 s13Check s13Block768 s13Block784)) (@treeBlock_merge 800 32 17 s13Check (@treeBlock_merge 800 16 16 s13Check s13Block800 s13Block816) (@treeBlock_merge 832 16 1 s13Check s13Block832 s13Block848))))))
theorem s13Known : Known s13Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s12Stock) s8Stock) s5Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13StockWords s13Goal 11 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s13Known _ s13Roots s13Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s13StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s14Mask : Nat := 0xffffffffffffffff
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14StockWords : List Nat := projectDAGStock s14Mask sBase [0, 1, 2, 3, 4, 5]
def s14Fact : Nat × List Nat × Nat × Nat := (s14Mask, s14StockWords, 12, s14Goal)
def s14Witnesses := unpackWitnesses s14StockWords [512, 264711, 525831, 786953, 1049105, 1313830]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14StockWords s14Goal 12 := by
  apply essentialLift (witnesses := s14Witnesses) (cut := s13Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s13StockWords) (by decide +kernel)
  · exact s13Stock
  · decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557361529742508138 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  intro t h
  let raw : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
  let goal : BitVec 64 := 0x3f3f002a5555406a
  have root : Lower (fullMask 64) (raw.map BitVec.toNat) goal.toNat 12 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s14Stock
  have size := hcsLower (n := 6) raw goal 12 _ (by decide +kernel) (by decide +kernel) root t h
  exact size

open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [6, 5]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [8, 4]⟩, ⟨.and, [8, 5]⟩, ⟨.not, [10]⟩, ⟨.and, [11, 9]⟩, ⟨.and, [12, 7]⟩, ⟨.or, [3, 9]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 0]⟩, ⟨.or, [16, 13]⟩], 17⟩
end PEqualNP.Outside.V_meta_127130__k12_aux

open PEqualNP.Outside.V_meta_127130__k12_aux in
theorem PEqualNP.Outside.V_meta_127130__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557361529742508138 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4557361529742508138 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  exact ⟨⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩, lower⟩
