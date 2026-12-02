import PEqualNP.Defs

-- SPDX-License-Identifier: Apache-2.0
-- Generic checker adapted from public proof V_meta_125790__k9 in pequalnp-proofs.
-- Instance data and circuit generated independently.

namespace PEqualNP.Outside.V_meta_127330__k12_aux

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
def sGoal : Nat := 0x2aaa33ff2fa03ff0

def s0Mask : Nat := 0x444400004444
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [2, 3, 5]
def s0Fact : Nat × List Nat × Nat × Nat := (s0Mask, s0StockWords, 5, s0Goal)
def s0Witnesses := unpackWitnesses s0StockWords [3074, 265230, 529450]
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s0Sample : Nat × Nat := (0x130a84c0e110081402110a8142a030080c0e130b8140e, 10)
def s0Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x8ab86238608a008a386038608a1b8608a138608a 0x0 0x0 3 1 (fun i t =>
  (dagLookupFast 0x3a381 0x12a6819c549310c16a40007 6 3 5 3 2 3) (i - 0) t)
def s0Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 6 0xe4e (i - 0)
def s0Tags := dagTraceTags s0Mask 10 (dagTagBases s0StockWords 0x3a21470e 0x232cdd07 10) 4 s0Data
def s0States := dagTrace s0Mask s0StockWords 4 s0Data
def s0Active : Nat → Nat := fun i => unpack 0x0 1 i
def s0Check := dagGuidedNode s0Mask s0Goal 2 s0Chart s0Cuts s0States s0Links s0Active s0Sample s0Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 2 s0States #[] (dagActualLinks s0Links) 0) s0StockWords 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block0 : treeBlock 0 2 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Blocks : treeBlock 0 2 s0Check = true := s0Block0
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

def s1Mask : Nat := 0x888800008888
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [2, 3, 5]
def s1Fact : Nat × List Nat × Nat × Nat := (s1Mask, s1StockWords, 5, s1Goal)
def s1Witnesses := unpackWitnesses s1StockWords [3587, 265743, 529963]
def s1Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([], [(0x888800008888, 1)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 5 :=
  dagShiftLower (width := 64) s1Move s0Stock (by decide +kernel)

def s2Mask : Nat := 0x808080808080808
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [3, 4, 5]
def s2Fact : Nat × List Nat × Nat × Nat := (s2Mask, s2StockWords, 5, s2Goal)
def s2Witnesses := unpackWitnesses s2StockWords [5635, 292395, 529963]
def s2Cuts : List (Nat × List Nat × Nat × Nat) := []
def s2Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s2Sample : Nat × Nat := (0x662b0d8ac762b1984c3613118ac162b, 7)
def s2Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0xe3acb2adb0e32acb0e3 0x0 0x0 2 1 (fun i t =>
  (dagLookupFast 0xd1 0x1b8b64520d0007 4 3 5 2 2 3) (i - 0) t)
def s2Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s2Tags := dagTraceTags s2Mask 7 (dagTagBases s2StockWords 0x16be35 0x1cc673 7) 4 s2Data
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

def s3Mask : Nat := 0x8888000088880000
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [2, 3, 5]
def s3Fact : Nat × List Nat × Nat × Nat := (s3Mask, s3StockWords, 5, s3Goal)
def s3Witnesses := unpackWitnesses s3StockWords [11795, 273951, 550419]
def s3Cuts : List (Nat × List Nat × Nat × Nat) := []
def s3Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s3Sample : Nat × Nat := (0x761f1b87c36131984c361f0b84c763f0b87c6e3f, 9)
def s3Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x27d74db07db4d704db7d71fd74db17d74db 0x0 0x0 3 1 (fun i t =>
  (dagLookupFast 0xd1 0x671794c54a40007 4 3 5 3 2 3) (i - 0) t)
def s3Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s3Tags := dagTraceTags s3Mask 9 (dagTagBases s3StockWords 0x696a88b 0x172f97 9) 4 s3Data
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

def s4Mask : Nat := 0x8888888888888888
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [2, 3, 4, 5]
def s4Fact : Nat × List Nat × Nat × Nat := (s4Mask, s4StockWords, 8, s4Goal)
def s4Witnesses := unpackWitnesses s4StockWords [3587, 265743, 554539, 792107]
def s4Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact, s2Fact, s3Fact]
def s4Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s4Sample : Nat × Nat := (0x198ac4e2b118bc36030587c1613038bc0e2b1b87c4e3f1184c363f0b8fc2e0f0b80c0e1f1d83c6e2f1383c360f198fc0e131d8bc362b1980c761f1180c361f0380c462b1b8fc160f0580c4e2f0b87c763f1984c0e0f0d84c162b1d8ac2e13, 42)
def s4Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0xe3acb4adb0e323cb0c703cb4c723cb4c710cb7c720cb3c700cb3c713cb4c73bc70cb10cbbc71bc70cb2bc70cb00cbbc703db4d713db4d733c70cb27c70cb00cb7c710cb3c714c73cb17c70cb00c73cb10c73cb03cb0c723c70cb13cb0c713c70cb4acb0e3 0xfc70e33c70f37c70f3ffbadb7c70e3ffbaf3acb0d7ffbacbffbae3 0x32e20ec660d4ceaa1a040227017a2c0e6e1511c8604018880200 5 4 (fun i t =>
  (dagLookupFast 0x1a76f5d4a9370da01b3d624a25041c43083e40f001 0x3a6dcefd55f68dd3a25c78da34dd1e0ca584f521182af7d5b39b55d29e5db1e945a17c0a764e60166fd3645aacc51da1ab74e887103794a59bf3d9ceab31472ec8da3bc9c409f11f280db66f9b8adbc6a5c5e936d9966a5c53b89db860d6dd75a2954c221ccecef44114809440b3d9938c37ddb6dc205b0290ce6c55017aca57beadb4e0bad574e8556979ca59b2cbd5c6a5c53b2ac14b8a1147b83db3609ad474e5732aa94b04563dc6ec330c96e3a70ca16316e0a5422388b0e5602408000f 11 4 6 5 2 4) (i - 0) t)
def s4Data : Nat → Nat × Nat := fun i =>
  decodeNode 4 16 0x92c162616201319192c8620831416206029101d192c23142008100f0 (i - 0)
def s4Tags := dagTraceTags s4Mask 42 (dagTagBases s4StockWords 0xe0e0eae658a427b6f48eb1c1093519390f3d902991 0xe3584b0651833e43148e9ebddfb57758ab77e94dd0 42) 7 s4Data
def s4States := dagTrace s4Mask s4StockWords 7 s4Data
def s4Active : Nat → Nat := fun i => unpack 0x3becdffe6ff 3 i
def s4Check := dagGuidedNode s4Mask s4Goal 14 s4Chart s4Cuts s4States s4Links s4Active s4Sample s4Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Roots : dagCheckRoots s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) s4Witnesses (dagRef 14 s4States #[] (dagActualLinks s4Links) 0) s4StockWords 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block0 : treeBlock 0 14 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Blocks : treeBlock 0 14 s4Check = true := s4Block0
theorem s4Known : Known s4Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s3Stock) s2Stock) s1Stock)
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

def s5Mask : Nat := 0xcccc0000
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [0, 2, 3]
def s5Fact : Nat × List Nat × Nat × Nat := (s5Mask, s5StockWords, 5, s5Goal)
def s5Witnesses := unpackWitnesses s5StockWords [11798, 273939, 536095]
def s5Cuts : List (Nat × List Nat × Nat × Nat) := []
def s5Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s5Sample : Nat × Nat := (0x361e0d84c34120b8782e130d0782e160d87c2e1f, 9)
def s5Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x49a7d717d74da27d749a 0x0 0x0 2 1 (fun i t =>
  (dagLookupFast 0xd1 0x1b8b2452110007 4 3 5 2 2 3) (i - 0) t)
def s5Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s5Tags := dagTraceTags s5Mask 9 (dagTagBases s5StockWords 0x7286bb7 0x4ae5e93 9) 4 s5Data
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

def s6Mask : Nat := 0x303000003030000
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [0, 3, 5]
def s6Fact : Nat × List Nat × Nat × Nat := (s6Mask, s6StockWords, 4, s6Goal)
def s6Witnesses := unpackWitnesses s6StockWords [25136, 274448, 536632]
def s6Cuts : List (Nat × List Nat × Nat × Nat) := []
def s6Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s6Sample : Nat × Nat := (0x6238188c032380c04072380c0c062110c8443038, 9)
def s6Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x0 0x0 0x0 1 1 (fun i t =>
  (dagLookupFast 0x9 0x7 2 1 3 1 2 1) (i - 0) t)
def s6Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s6Tags := dagTraceTags s6Mask 9 (dagTagBases s6StockWords 0x650f7d6 0x766a206 9) 3 s6Data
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

def s7Mask : Nat := 0xc0c00000c0c0000
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [0, 3, 5]
def s7Fact : Nat × List Nat × Nat × Nat := (s7Mask, s7StockWords, 4, s7Goal)
def s7Witnesses := unpackWitnesses s7StockWords [26162, 275474, 537658]
def s7Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([], [(0xc0c00000c0c0000, 2)])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7StockWords s7Goal 4 :=
  dagShiftLower (width := 64) s7Move s6Stock (by decide +kernel)

def s8Mask : Nat := 0xcccc0000cccc0000
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [0, 2, 3, 5]
def s8Fact : Nat × List Nat × Nat × Nat := (s8Mask, s8StockWords, 8, s8Goal)
def s8Witnesses := unpackWitnesses s8StockWords [11798, 273939, 536095, 799802]
def s8Cuts : List (Nat × List Nat × Nat × Nat) := [s5Fact, s3Fact, s7Fact]
def s8Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s8Sample : Nat × Nat := (0x763e1b8f86e32198d8661f0d878341f0d0586e1f0d8fc34130b8fc2e360b8786e161984876321d878663f198e8363a0d0c8763f1d87c66320d87c6e361b8fc34120d078763a0b85866130b87c2e130d84c343a, 37)
def s8Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x4f3e9a379a4d7149afd704d7e9a47d749a149a7d714d779a04d779a3fd749a049afd73e9a4d72fd749a049a7d7179a4d727d749a4e9a4f3279a4d737d749a 0xffbe9bffb79a79a4b3d974dbe9a497ffbe9a 0x807a6866045230403020100 5 3 (fun i t =>
  (dagLookupFast 0x1766d94fc92cef9ab2d85469cd291c93083a80e801 0x60dc63662d58b160a569d0c71697ce2963658706364ad75b3429529d0a71297444d10fcc2980542057b65cc149c525548a521d4b714da03580c54a1d28111dd67111bd45910f102b40304014b64ca141c4e3930a4c116d8473844c4ad9134448100a4011636407148458d94274a71436527033654d421f567429c545d10fca2900552d941c4e5930aced923546b412b427731c446d117402f28a1adb235c6b44abc27459cc46f117c23c38b062b005020000f 11 4 7 5 2 4) (i - 0) t)
def s8Data : Nat → Nat × Nat := fun i =>
  decodeNode 4 16 0x92c192cc620192ca32916348315192c46204025431413292008100f0 (i - 0)
def s8Tags := dagTraceTags s8Mask 37 (dagTagBases s8StockWords 0xf883f3b2843b067a70d827800c59f9bff7e7e 0xf058beb20e76a3dab277f798dd5015e046a1e 37) 7 s8Data
def s8States := dagTrace s8Mask s8StockWords 7 s8Data
def s8Active : Nat → Nat := fun i => unpack 0x19671e49edb 3 i
def s8Check := dagGuidedNode s8Mask s8Goal 14 s8Chart s8Cuts s8States s8Links s8Active s8Sample s8Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Roots : dagCheckRoots s8Mask s8Goal s8Chart (dagKnownCloses s8Goal s8Cuts) s8Witnesses (dagRef 14 s8States #[] (dagActualLinks s8Links) 0) s8StockWords 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Block0 : treeBlock 0 14 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Blocks : treeBlock 0 14 s8Check = true := s8Block0
theorem s8Known : Known s8Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s7Stock) s3Stock) s5Stock)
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

def s9Mask : Nat := 0x404040404040404
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [3, 4, 5]
def s9Fact : Nat × List Nat × Nat × Nat := (s9Mask, s9StockWords, 5, s9Goal)
def s9Witnesses := unpackWitnesses s9StockWords [5122, 279602, 529450]
def s9Cuts : List (Nat × List Nat × Nat × Nat) := []
def s9Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s9Sample : Nat × Nat := (0x44020d0c8342a0504844320d048142a110a8343a, 9)
def s9Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0xa2e9a2a9a0a22e9a0a2 0x0 0x0 2 1 (fun i t =>
  (dagLookupFast 0xd1 0x1b8b64521d0007 4 3 5 2 2 3) (i - 0) t)
def s9Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s9Tags := dagTraceTags s9Mask 9 (dagTagBases s9StockWords 0x44992ed 0x35d7247 9) 4 s9Data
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

def s10Mask : Nat := 0x44444444
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [2, 3, 4]
def s10Fact : Nat × List Nat × Nat × Nat := (s10Mask, s10StockWords, 5, s10Goal)
def s10Witnesses := unpackWitnesses s10StockWords [3074, 265230, 527382]
def s10Move : List (List (Nat × Nat) × List (Nat × Nat)) := [([(0x4040404, 0), (0x40404040, 28)], [])]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 5 :=
  dagShiftLower (width := 64) s10Move s9Stock (by decide +kernel)

def s11Mask : Nat := 0xcccccccc
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [0, 2, 3, 4]
def s11Fact : Nat × List Nat × Nat × Nat := (s11Mask, s11StockWords, 7, s11Goal)
def s11Witnesses := unpackWitnesses s11StockWords [11798, 265218, 527374, 789526]
def s11Cuts : List (Nat × List Nat × Nat × Nat) := [s10Fact, s5Fact]
def s11Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s11Sample : Nat × Nat := (0x361e0d84c360f0b8782e0f038580c0e0d0782e130583c0e0f0d87c2e1f0b8580c16, 15)
def s11Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x238a0c7008a3c733c708a23c708a13c70ca 0x58608a7d7586 0xb210 3 1 (fun i t =>
  (dagLookupFast 0x301 0x6a763bb720dc17c24a2f2500f 5 4 6 3 2 4) (i - 0) t)
def s11Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 5 0x1e (i - 0)
def s11Tags := dagTraceTags s11Mask 15 (dagTagBases s11StockWords 0xf99dc2a07abfe7e 0xd59f76f2fdfb47c 15) 6 s11Data
def s11States := dagTrace s11Mask s11StockWords 6 s11Data
def s11Active : Nat → Nat := fun i => unpack 0x3 2 i
def s11Check := dagGuidedNode s11Mask s11Goal 1 s11Chart s11Cuts s11States s11Links s11Active s11Sample s11Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Roots : dagCheckRoots s11Mask s11Goal s11Chart (dagKnownCloses s11Goal s11Cuts) s11Witnesses (dagRef 1 s11States #[] (dagActualLinks s11Links) 0) s11StockWords 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block0 : treeBlock 0 1 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Blocks : treeBlock 0 1 s11Check = true := s11Block0
theorem s11Known : Known s11Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s5Stock) s10Stock)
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

def s12Mask : Nat := 0xcccccccccccccccc
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [0, 2, 3, 4, 5]
def s12Fact : Nat × List Nat × Nat × Nat := (s12Mask, s12StockWords, 11, s12Goal)
def s12Witnesses := unpackWitnesses s12StockWords [11798, 265218, 527374, 789526, 1053738]
def s12Cuts : List (Nat × List Nat × Nat × Nat) := [s4Fact, s8Fact, s11Fact]
def s12Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s12Sample : Nat × Nat := (0x1d8d86e3a1b8ac4c3f1303c463f11858441211038342b0b8f81602038fc0e2e03048442b0504c0e2a0307c4e0e0d8a83402038086e0e1387c2e32130bc360e0b8bc2e0e118bc462a1183c0c0f1d8586602118083612110b844160b848141e030d80c2e110d844030300c762e038bc6e2e0d0a8143a1b83c46320503c2e030500c660f130a8161f0d04c16131d8c8363f038d8661e0d07c6e321b8780e1f198484c32138fc3603030a82e2b03838162a0b8e8661f138b8360f0b8fc142b1d838160e1184c2e0f0d87866360d0c82e1e1b85866030384c663f138ac6e2f0d0380e161d8bc4e0f0504866161b8f81402030c84c16198e8662b0d8e8763e0d0584e3613038762a1b87c362b0b8d8442a1d83c4603038ac44021d8781603030080e03050a866320d87c140e0d04844321d87c6e3f118ac4e2f0583c2e1303038763f0b87c0e0f1984c36130d078343a130b86e360b8584c361d8e80c161d8ac162b, 156)
def s12Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x33a6c9a43a6c9a23a6c9a2aa64db378608a40a2e9a308a386308a3c7208a7c7108a786108a7c724dbaa22ffb4d7238a4c6138a4c600f3e9a00a3acb00a2adb1bc70ca1a8ad874adb0a24e9b0a22afbda604c7a8a208ab8600a2e9b5a9b0a200c6a8a338a4c76adb0a23ca6afb4ca6afb638a0c75ca2afb5ca63fb538a4c7259a0c71afbda64ca2afb5aa24db1fc708a5a8a4c713fbda64a8608a108aac7108aa865a8a0c63aa659a2aa659a259aaa633a64db3aa20cb10a2acb14dbaa227fb4d737fb4d713fb4d723d70cb0bc708a33d70cb23a24db13a24db239a4d7439a4d714d739a039a4d704dbaa2238aac71adb0a21e9b0a210a2e9a1a8a0c73f8608a478608a208aac70aa24db4bc608a47c608a008a7c627c608a3fc608a37c608a3bc608a008abc64fda0a207bb4d7039b4d7139b4d700cb39733970cb23970cb04c738a14c738a10c638a00c638a04d77fb6da6afb4a8a4c75a8a0864a8a0c600c7a8a208a38630c738a5b8608a2e9a0a23e9a0a2208638a108a3c6208a787238a4875ada0a227d70cb108af8704dbfd737d7c9a2aa259a008af872f8708a008a787278708a179b4d700cb797079b4d737970cb27970cb27db4d727d74db2fd74db17db4d7478708a3f8708a378708a178708a108a787138a48717da4d71ffb4d72fd749b0e9b0a213cb49723cb4d713c708a3fd74db37d74db13cb4d737d70cb008ab86038708a008a387438708a3aa249a4586adb03c708a538608a638a0860fc708a538a486208abc74ac708a108afc703fbda64b8608a108ab866e9b0a2538a0c6338a0c6108a386108638a5e9b0a2238a0c63da63fb4da63fb138a086008638a138a0c6238708a0ac708a038608a008a386338708a3b8608a438a0865f9a0a23a8608a438a4c7438a0c6538a0865bc708a2b8608a57c708a5fc708a4fc708a4f9a0a20da63fb008ab872b8708a3b8708a1bc608a008afc72fc708a008a7c727c708a3fc708a37c708a47c708a338608a238608a338a086238a086438608a20a2e9a30a2e9a53c708a208a3c7138a4c7238a4c75adb0a20afbda6108abc73ca63fb4ca63fb538a0c7238a0c75a8a0c73ac708a5acb0a217fb4d74e9a0a21ac708a2da6afb438a0c7008aac71bc708a2ac708a038a0c7138a0c7008a3c613c608a2bc608a33c608a23c608a4aa24db6acb0a25da6afb3aa24db2aa24db3da6afb4a8a0c7338a0c72bc708a4da6afb6e9a0a200a2e9a43c708a008a3c7108a3c720c738a008abc74bc708a0e9a0a21e9a0a23bc708a00c738a10c738a23c708a33c708a5e9a0a2 0x7c7586ff738a3caaa2e9a386d860a23cbafbbcbafbff7da658608afca0a2fc70a3ffb3a2da638afd75a23c60a3c8608ad8638af86597fca0a6f865b7fc608ada6a8abc659ae9a586da6aa24f3ca2afb7d7aca386da208ae8a3a67ca0a2afb7f7afbff7ea20860cbafb4d75864d75a6aca0a6ca20a6ca2086e8a386fd74e2ffba9afc609a4f3ca3fd75a3fd759a7d75a74d75a7ca209a7d75877d74f3fd74e3ffba8bfd738bff7587f860a3ebb7f7ebbff7fd75a7fd738aacb3867c60a6fc60a23c60a2ffb386ffb39afc70a6d8609a7d75a6fca086e8a0a6ffb79bffb38bfdb38b3860a25860a24f3ca6aca086ca208affbe9bfc75a6ffb3a6ffb38ae8a086fd7587fc7586afb79aacb0e7fd75a64f35a6ffb79a7c60a2ffbe9a7860a2afbe9ad8608aff7586ffbaa27d7586ffba8afd7586b860b338659778aaa3da638bd860a35974fb58608bd977fbd8609bd974db3860a3ffb3cbffbacbd8638bffb3e75860a3bc65b7ffb3a77c60a3bc6597ffbaa37860a3ffbae7f9a597fa6aa3e8a0a7b865b7d8608bb86597ca208bebb3c7e8a387ffbae3ebb3e73865b749aebbcb34dba8a0b7ca20a7ebbae3ebbae7ca2087e8a087 0x2d00480fcd0251e395012178f6382512000a1e95c20ae0e880d8d01170b230591624341fa6108f08276410a20a006d10585c3f2e06b9014b83710124412450c11200be42222115905113e809f0d0f15869305866126d06198d5106a9900445299a95102496053b1a330ccac64c4108910c188428425c10840a4402d0016b6612b3143814dc090c05557a9b85df0283c137707330c8b0205c566e36b629931526613300a18040c0606068401807a9c5822b6628306c28aa0c550a01841641801441a602c3e123f0150c607c2f3e171e8b4f85b06018200aa80940026e02370f9b8f4ac68c4e6541ec0825401a68174b08198c4dd306801800a40000f8003c012d0ba88dd4988a238346219905fc7ea00e7c0025858ac266e0e37191b989f85466444021be90db1bc9823336f3e300c026802a2c1595a5dec00f4002d0b19858adb060c82e0b158a4ac50580037688509cad988801372d15b3cac0ed82a31153610024866643031fb6084e442681b310d98078f034141a79003c000cc54880e33139809cd16260b237581e2c0ac2a5a192b0c1585cb01e561677183b82cc41660005f063b004c410d6085f04b8815240a6e103c06ba801a028d80e4213a089cf02ae80c4a139893dcc0e6e066a0499814dc426e07720719800ac4e6ea12e0025000dd52e213370a1ba9cd01c62002b0a15841bc066ea64b0538821c01ada032d01a100cf020d80a310537811b060dc356d05a080d041682646901a1004f0069201311836025a81492036b00b5030440492a141002481d2c1c84003c13a4818f028d2003709b4000f0006e0d33161e80530161e9f30059b8a8dc8cce013416160b0dd1656793c02159e8ad145c0218090b0b17858308916440021c590ecc1216000da79953c1e123b42260317004762763108c005840276825500aa89d7022c8304c4d2d8018c02aa2a55108c23c3d22aa8e00470c0395400c4003b0aaa84d841aaa083b003002d7d0abc015d00ae0046058b62c55459d9e56802767a3b451da30640a32115502aa8456404762c1600ac0146c1644855708ab00544d2a071443219990dcd26669303c258e50872825849348c1d4c0ecaa46002b9d87d50ae5a3d3306a9804c8723c561e2b970f4787a5a392c090f0e5481aa20833211a904cc80843f401fa80d8cc7c880b330598048c0c89e014b00a7008d4027c5537041f150dca69a0535222410cd4806c304c049a8c0c04890053e0a1f040f4a07c503e2b25835081a820c4a0124820f8027c0248009f104f88e800d37008c0351c048c01400097004b4026601320419820f00a8a084418198c10c0a8405410499015000a2a053c0897014ac2256053e201f10cf89c64403c219d10cf4827e403c1f9d104e87e745e3a1e9f014c80278023b011a034f4046e053c009d804ac3e683a331d15978ac04583a370015800f0ba565c3e151a8a8c04632473e109f044c87a663d3c1e1d96cd0726639302c1e8f0dcac783d3b2b958f0ac7a6e113a2015820d80a720530049c014dc486c4030221a90cd07c6042331f99034c41a600c2f01170f0ac585a0d2c1d9583cac02560d2b1d158e4542454082906850b0a0581c2c1b09138b098124a352405878b03c162a012206070048c60440921180784c2820380520008a8343c183e020a028507c28283c001d000a0a84054381102108d838384e1e2700138a084504c34210f118c88860362e1b0f0f0b008503a141c000d0a83838001e00140a89800480014150a00880143412220509088484c40101e090a0881834381a1a0c0c0105800280406080300850000c00120508068382c18160a080404818140802000401018000800020000 9 8 (fun i t =>
  if Nat.blt i 336 then
    if Nat.blt i 144 then
      if Nat.blt i 48 then
        (dagLookupFast 0xbcccb4e0ac23a88ea649a30da08a9e499b0d95d592cc91078b96890a81dd7f0b7c4b788f74906ddb695264d2620b5e4f5a11574b544c518b4adb449940513c503a4838c6354e2f582760231121081920164b138b104d0e090a4f061100570001 0x40d82402704056f0316e4086340d584014243e4102f404013a40c3641a2c40d83c66824017d43a7940d75401710517004f6f04a6e40d6d0486440161c636040d5d0445bc655840d5340d4b0464240d3b0403a03c390323843b37c643640f3540f3143d25c622443b21c612002e03c608308e82c5d7dc5b79c5c75c5d7108a700896f07e6ec5c6d07b64c5d61075600745f06c5ec5c5d08c58c5c53c5c4b077420693dc5c3b0643ac5f3708b36c5e35c5e31c5b2506324c5a2105c20c5c1d07d1c0520102d00c5577c1f6fc575840d5340d4bc1f3a41237c4f364173541931c562040d1dc051cc1f0ec5858408534084342c37c51364382d437294080bc060a02758c4253c424bc423bc533701f36c2635c2631c5921c161d0061c02a12c420fc1767c1f41c3e33c112b42c1dc411c4181b418174010bc020a42459c505840e5740e534243b43637c0b36c582443621c575902758c5457c1553c4a4f0184dc154b0213701e36c2535c2531c151d0051c42c83c568241f75c117341469c3d6741065c0e63c5558c3e4941447c3d45c543641f3142c2942c1dc521c4101b410174100bc040ac3e77c1f67c155840d5340d4342c37c41364172d41729c111940d0bc010a40d824056f4026040d394011c401124010e40d83c428241f7940d7540171c117040d6d40169c3f6740d6542c37c413640f2d40f2940d1d0231c4011bc111940d17c1f1540d0bc010a424824128040b7c4007742c68400554005140a364002c4002841283c538242c7d42c79c527842c75c417441071c3c6f4126d42c61c3e604125d0215842c53c41524124b4123bc1f3a40f35c3b3340f31c242f40f1dc031c40f13c3c1240f0fc0e0ec505840b53435434353b40b37c0a3640e2d40e29c5124435214240543559c505840b57c475540b53412474354340b37c09364002d40029c4f5901f58c4153c414f0174dc414bc4e3fc4d3b01e36c4131c4d21c141d0041cc2413c240fc4c5840257c11554344f40137c4a3643435401314022d401294331dc4b1c4321b432174010bc020a40183c1f8240275c1174c117301c7241471c3d6f4106dc456bc1f58c17514144fc3d4dc1f49c1f41c4a364013140129c40284101dc411c4101b41617c23164010bc130ac1958408534084bc444ac3f3d4083b40e37c493640e3540e31c3a3041725417214081dc0c1c40813c3f11c3f0740559c3f584144f4104b40537c1e3643235405314112d40529c38284321dc481c4321b43217c32164050bc1b0a40859c1958431574315340037c47364003540031c39304081dc1e1c43059c495840953c48524143f4103bc473640931c1830430214091dc1d1c40013c46114000fc3f5901a58c175301952c3d4fc454b01836c3f31c3f2901428c3c1d0171cc0e1bc0e1701016c060b0090ac1f6fc155840d5340d4b41237c413640f3540f31c3e2c40d1dc011c40559c4458c385242f4f42e4b42d1dc181c42d1b40517c38164050bc1b0a40159c4358c115241f4f4014b42c1dc411c4001b400174010bc020a40d83c4282c1f7c42c7940d7540171c4070c3f6f0146e40d6d40169c1168c1f670136640d6541237c413640f3540f3142c2dc3e2c40d29c1f2840d1dc011c40d0bc0f0a41783c26824187d41079c3d7841775410714176d41069c0e6740f65c255840f53c115240f4b40f4340f37c3c3640f1dc3b1c40f17c2216c211540f0bc120a42a59c3a5842153c32524144f4104bc393642a31c322b42a29c382842b1dc2f1c42a0bc370ac320800c0641659c3658429534284f4284b41547c174540043c353640031400294001dc341c4001b4000bc330a41b5841d4641c4500d4441b364022041e1c41a0a4213642630426204211c4220e4230a42137c323642631c31304252d41429c301c421174210fc2e0e4240bc2f0a4210100d0041b59c2d5841a534204f41b4b41a4741b4341a3fc293ec283d00c3c41b3bc2c3641b3141b29c2a2841b2141f1dc2b1c4001341b0b00e0a41b01c270041983c26824187d410794177541671c2370c0e6f0106e40f6d41669c2068c0e6700f6640f65c255840f5340f4bc0e4540f43c1f4240f37c243640f35c2234c213340f1dc001c40f0bc0d0ac0e0800b0640559c0c5841153c1b524144f4104b4053bc1c39c1e364053140521c1b204001dc1d1c400134000fc1a0ec1958408534084b41237c18364073540731c171240d83c16824017d4107940d7540171c1370c066f0096e40d6dc016c40161c116040d5dc105b0085ac155840d5340d4bc014a40d3bc0f3a40f37c143640f35c123440f31c003040f25c0e2440f21c0d20c0b5840d5340d4340d3b40a37c0a3640e2d40e2940a2140d05c0c0440d59c0b584035740d534014740d43c084140a37c09364002d4002940b59c0a5840c5340c4740c43c07414033f40b3bc093640c2940b214000940005c0858408534084340a37c07364072d4062940325c0600c055900658c0253c044fc014bc023fc013b0033900536c0131c0121c031d0041cc0013c000f02b5902958028530254f0244b01b4701645015430263602231012290201d01d1c0111b00a170070b0020a2b6592b0582ab5329f4f29b4b248472124520d4311e3b2a636296311e0291112109e202851d2701c1d51b1701708f0f1420b1250a02c05001000001f 16 6 8 10 2 6) (i - 0) t
      else
        if Nat.blt i 96 then
          (dagLookupFast 0x87d1064defebd0774eae3b1bd536c76a1cd0219b2b1ae5cb6af5158328d24e9896b5282a36d412e7da4f249ccc35a065acbe696a92c0a53a499711ac21cc401c7080c8c17102b94513086e0fc81d14343054a056a052c0620006 0x2f961829cc04d2fa6308d97e38bf035f802e60978e0d66f30372f18172b6b9586ba1204e972725e386c1b2b081b23ebd1c5e872f4357a060e025cc1ff6097afaac795cbaaf5c7f4e1f96f31372e5b57ac3f660faaf9857972bbfc585ca9ae52fee85f53d5c9df74e9246ffb36479aae477f038b9012e80221610a94c045659ca24d90a1a85004441215f10ad8855c442d96d6910b0854a6022961110a84853a659c954e1126cd02c6b1433891a040850dfa06222090ac8885b442c215090a74cb392a1c224d97848ba204281b016186a4c342619d300e5803e3e1e620e348398606be5860a7301347c98bf42611b2fc0d7d04c1706037961b97ec8c16065adfcd697c725738611b2f0916640bf0365ac301298074c4366a962a8a1801ac00065ac30109886cc0036000336097ef0cb772abb2f9b17ed0cb672a332f99184b0ba465ca12f8357c00b6b440d122284b5408d9640c922244b3208d8e40c533e17e508b68246b62f99caccc8d6446ae3356ca6b48c585d232e5097a7cbb3a4686f74310304827441322097102b6815848a8b553502924940411ea14e5026c822841102fc7c763c8c1c56872080d10b08542659ca24d90a0685004441215f10ac8855c442d9416910b0854a42a1214e996723a38449b350d1a660ce2440102140d0ab09142489d214e50a6c912848903007c703c891c69072440d0ab09152489d214e498708536489424481803e391e448e3443922148536600fa24712214910042ac2454922844c40429b244a12240c01f1c0f22471221c9103488021567e2b0915327292513d20964d42429d92cebdc73f036429891ca10a4243201f8f8dc79a03bef1c6709b403fda1c310340ac2094904748139409b31c817e3e361e460e205bc92dc8d58409d2f8e46a708c364d12204690ab0915248a1244e90a72851f210f22471481c910a48822440d1b04827042b791db904c0885b469c904e1186c9a245610204690232810a40822040d0ab0915248a1214d922509120600f8f8791238a40e4881b3e0910d8886466318f58912b0bd464921214910a464522440aa20010ab0915248a1244e90a5e4226448e24439220685364894244811238910a46ac209390a9a424c461b27c917e3481194085236097ef8827042b790db902c8826046a8a352482808c364f92204810206cb586025301099682c03a621b338b14850c015180a300358000c036619430c818838c3036180311618058c02b1f1532c359614cb0066c12fde196ee3f765f362fda17cc8cc631eb1309617a8c92425f0a8bc517c1abe005fac305098274bf364919afcbc6c4cc123600fb08718206c10065ac301098074c436651a2a8c18006c000601b30c818838c30a6180300d98650c41c6188b0c0d8600c037f61b324d59262392860108e081483beb1c5209b003c6806c001f500318d98e40c81c6380319346c98c2365f8d2fc01806cc328620e248698614c3005f2c30539809a344c611b27cb17e24bf115f852fc017cb3e958562baf94d7e9e3b4e1d268dd317c9635425f9faf8ed246fe836401aa00c5584abe211981af807ce00855848a9245090a82853648943009c604c9120448e31469806cc328620e30c297cb0c14e60268c131846cbf0a 15 5 8 7 2 5) (i - 48) t
        else
          (dagLookupFast 0xd05bcad6c39dbb61b49bad5da854a687a4889f559d489c8399cb964e91d28bd886d47f1f7ad1751770536e486a5061a35dcf575a50da4d4e4a8b470e434f3e543d4438d234d0318d2ecb27dc248d214d1eca1ad0141b0d9a09510550018f0006 0xf9a09367d4d9d7be6cda59d3665e5991365d55567e4584395d0e534ed1f90465c50f7d42554ed3637f28dbec244d887ed1f4d82f660afb0213605e580d3e59da5612c574f94d3f4ffa93be94d209313e4bf9d093f3f4f8ed1237facd90035400c53f25448853e1dfa0713e0115c013683f9a093b814d9f50d79f75e3b677205d93675f01b10d69ee1a3b6671c999366555567e35843d5d0f534ed1f8f465c50f7c424d8dfc9364d82f650af94208d0642e0fe482431f50c79d91e36f77201d90c75d05b10c69d91a36f671c5990c654ed850b5df8d610c53d052b68454310f644242ced0c37f20d90f2543c850c0bd90295509f881d6405f840d0183f82090275f79d11471441b7bd64f7d6382515413fdc4df15247c40f14e7dd36404c7bd28e848d0121e5481701dd907170134f43f7a0e4040451004220fdb82415f7947c441e51775e5193b6584214d084be692b9442e80f5083be50e90f37dbcd90f35f68d10f31f64c10f25e2c916921de481081de5071080113c0084584214f9a4ae9d150843e690b9a3d420ed5d37f50d95d2d5a4a7872845c9517214202f710a42027d808e681d403650ca143205007d441c5bc35430042161054a4c0d92a284142940084141c8706415679a584513d104be09090537218d96e35414c7822844497a6234148782205b877d31c5b84d560fe0c390501138016d585b129081c52c6883184204908114201d6b36500294007500dc83365a8d56a31f58a1241df5c7143134903d40010f80108592116131574c54fd04a540dfd236540b56929e18a1080bdc02bd508208193059f51610953f4d4b184a450fd103bf48db1830dacad0929dbca130214242f6f0a54027d1075a0150559e69611153e0949144f4412fd036414c50529e08a3a62341487822059877181c5986d56175984d560fe0c39050bc5c290501134039a592216382532154bcf4ff392c7f42204db9a311e8a06b23e68846820f3474801cf304fcb0f188385a01128010d83f2a09017d575e50d75e4db10169e61a3b5671c1990d6540587c76043577c65bf25610d53e4d2b9f454350f9342434ed6337f20d95d2de24b13929de0a10f2543c87930d40567c5584094fc4524513d104bf0cd90131f088d0121f0481661dd047166135583d010112403bf6f1f1bb5d5ff01610d534352f9d3d434ef923a594df413659cd567315849788244e4850d1de4c735d1ad741c7606434044800415679a58e094a3e4f8f92d11474150f824259877181c5986d05175984d560fe1039050b1e429050111c01055844549113a4247147164442911084441d0d82409c1056f1e5b902684159c6e66430d95c2c55ca1011c40449010d4042901084041d0d83efa096179435d50171ef5c3946f1e9b90d6d405a50d65405878d60ea17c6d5e435756537d04d90f3543cc5612d434a56125e20913921ddc810d1de4c710d1bd746bbc194342c780a434044600eecd90131404a50121e5c81611dd0471621b5885d5c134f43d010be60290101c44010183eea090275e35cd5e71e39bd3d6ddd5af8d5c1d96bb958ea5455e4fe39375d49d7507b836404c50129e34813a1dd9071101b4585d010be60290883ede09057d4e9e53975ea193b6584214d084bea10b733d1a8f1083bea0e93b37dbcd90f3543cc53a25e38913921dd481081ded471080116403b4584214d084beb109083b4ecdfb336438d50e314f4953b2142077b11c4204d0859ed1613a574e54fad424ecdfb236400d5003142077b01c4c167b3584254f18424e8fd643bec8d90931c60a1302142477af1c4004d000f41567b1584454d5d4f4f52fab42414efb036414c7ab2841485631debc7100134003d0559eb96111535713d3d4beb4d90531414a50521ea481611dc6071621b5885d5c134f43d050beac290501c5c010558444e9091c444290559eb1615c4f4f52d113f414efa93a58477181c4006d00175704d050f4142fab0a4142505011b803aa591cd63a953e393f754b1bce87236ea0c7a8291b4838c1d1c4738a1be285fa80b1c0294059e9d63a6524513d104be9909501ddac7150135583fa50e50004580050167a4585793d3d4be88e93a1ddac71001b4005d400be8c293e83da6093a794f9d53f71e85c3a06f1adb93e6de75913f61e7983735f1a9793e5de75713b37da0d90f3543cc53a25e70913921e6c813e1de7c713e01158010559e696382525813d5f4be09092d1ddbc712d134143f820e41404660040567995847d3d014b4091d0143e5ce92c1dd9071001b4005d010be60290558445491142444e905394147c3e1e42471240e4440d0d82409c1056f199b90164409810d5b434e45738430d902244b081011c40439010d4040d0d83e5a092c79435d50171e55c3946f1a1b90d6de49910161e35835d5f19d790d5d448df643643cd50f314b0979124434875d2043477931c4340465004ea0f9082579f55e79e39e15e75579c55e6d441a78b674e997885ce3d615e53e35495e4b4e90f883a4e8df8c364e8778c1c43c5f8a1543c2f890a4a96787584854f83524513d104be0d0b86364a8c78428e0c8d2a21e08812d1de14712a01180013d59e05613c5347d3d3d4b4f11d3d43e00d93d314f4a77e204b0777b1c4006d3d0bdfc292a58485492142484e92a394a8d94728444812a1f17c79231c490395a0d4840c0d02500d9432850c81441c50c0d4300 16 6 8 8 2 6) (i - 96) t
    else
      if Nat.blt i 240 then
        if Nat.blt i 192 then
          (dagLookupFast 0x9f8a9ec39e819cc79c819a49955494059382910a8f088e048c868a888690860281d17d917bc778cc76c8744a72096e8e6c0a69c96885660a624f60875d4d589353554d5847d6415a3921325b2f4c279f22161ecd1bcc15d80f990dc7075a001d 0x40ab0844e9029c8bb3840a6c89ccd048e22116422148441d08b92815a1747088451029b280334123888459088521107422008454102ac21152176a02e935048e22116422148441d08802055917eb02f9485ea78bc4b4227e814ec5c9d2001dc30388006d000b8b416422269f03d0285f0b0a40a1228c1d0282a016f4186c87cb1008e20107404e49fd6907410b678400ce800d90111a7e1f4003880059000aa000a454b088549109d2231c442148842108838b20641cb084515138e2270a4226c888c111102110d412148880100ac27d3e4227a2c8f10093a0c1c4041480801074121570400de2d1b90ab420067166cc800d9001a2003340038800290004201071620c9e40d049b2111241b04809c102b7f0b6e402d880981042d8af5a4186c800d10018200244004080465008aa01084020880567852c2044f402968091d00a1a023f40277870e5018ee141c404368105d0009a000f402128041500ac2114540272804d90f99a0c1c4041480609013a0ac72404de87dad0133a0163402b084515009ca0c1c4041487d3508a2a113d4024e830713e892020a404088b1dd00b7a01674186c808b10f922011c4022c804485508201584228a808e9009b20c1c4681c9c83501052020840304809e108b3a025c404a22a141009b2022b4024e830710f872720d4041480821094127c6f43ec0848d90f962722b408389ec493c8722c0041ab08091902a28a4444186c87cd1008e2010a40206814d9089421120412388442902ac2115242284844e902938a426412388905911092110a41b04809c1013420567146cc8352452a420c364046887cc101122011c40214804110081a0558422a484515089d2091c422148441d06c12056f402c88098102af8a15e4186c9e8913c902011c402348046500800ca59192b03213c63a58c0471708a2dd0c559f8a93b18a3a310705a8d8b01714e262983c57058ad0a1441228014882c90e5821a9e4312c80a38f7451ec86384fc701d90a1d20e383d06c748b8df131b81e3982c71050db091ac0a32c044f80708824e2fa9c5d77f3627165d2cc89c575122cf075841cae8394d121da7137e046c9c4b74b1627129cfa51c24913890a710bdea149c4173e81a7183e110484a0538bea3979e08ee9c5d51cb4e80684e2ca89167832c20f5741ea69c4df809b2712ddee589c4a73e142710b122149920f83c12587d4b0f3c0ddd2c3aa5869cf6d0961950930a645de0cb09614f7ea525843cc884990ed2c1bf00364b05b990b12c14e7b2841e4a83c877086a6983e0b04959f73cbe2107942eeb9e5912b30e74604d2bb9e573822c269534d297b2d2b7e212693bd287483cdf819b20f3541e63b64c1348ee791c4d227a50493487e790ed961a188313480ef40047307c0a091ebea0479472ea8f5a73fb42396547ac28e5777fadf0158472a7bed291ca1e93424727680cdf801b20f2541e428e42f3c0523909cf00e8e4174981a758248cde96da13b1b25b244ee3e95c71008d257164ae1496c210103a7583dfd048b1e53abaa5771df8de9d5b52bb4a75654aec39f9813aaea1237dfa6c83cd50798a2c2ddf459be4ad3a8eefb1c4ea369d45d3a89e92124ea1f9dc393a858980a4ea03bcc011ec1ef282478eba35cd1e34e8d6747acb9d58f7c2c675494788f9d917401b23d3147a539f881160ee7b1c420369d05d1e85e7f0a402b3a65610fa7a014b4048f9d11500a1a2c1dcc8389cc6d398ba010bd30148360902b7a026041ab6834e5061b22c204e43e8047100892010e402068360f4b4122c7941aea805c74a37a0d6d402c3a35832eaf8955e41aba848df321b20f3541e6283477498e20d13cba248343f2e8720d01128008360f4b412017d420f2835d500b8e8d7041ada805a74a33a0d65deeb08354d06a5e5d4a41a87a48e9079be643641e53a28a1068ee5d1c41a17bd82938c12697747ad08e4d90696239284722a8e60f7ac123d7d458f28e5d51eb8ef46f472da8f5873b302395d122b08e54d1ca5ef34247277ae8e9079aa0f314723b9e0711c89e5d124721fbc83b7881ef08313b059d5f730bce5a75ceae2269bf2d36e756112cc1969744e2c65a53cb49625d0b2d1d8933adde6e26cdb2f1ae5e31cb43a264732d0989212cb41e1703b770089000 16 6 8 9 2 6) (i - 144) t
        else
          (dagLookupFast 0xc305c147bc15bb04b614ace5a756a48b9ae7974e92d28f8d8ad383dc7f52772172146dd165a15da058d35395508c4b9442a43d553a8b3888354d344430ce2d8d2b882a8426901da41b88180e154b13c612c40ed00a5208c60803064701930006 0x211364446088881048522200402b09f51908a28ee444183880829010020e8242ae0801bc78b72276040eb6800e4779c2003640068800cd00102001f40038800390006a000a4f2108041100018ed0251eb0a3915488e28e0a51eb3cb9614827a8f4b51c8ea3d0d471ff2c3d51e76a4877968e28c1b5202e8004d47858eb0a51e12a3c154780f2b0043307caa0a1dbcc3b7542ce3c9dc394b78f36e41eda859a793b4723671e4cc83d950b30a0f5d41e6f890d9079af2334e506683c950790a0f1dc003883c4d0787a0f0b1d81483c27918471a071d40c83c174901a0f01160008156789ac712528aa9f1552d08a3a0543e2484814ef0e1ca001dc3a38a2c6d028ba00134001fc98390285f0b0a40a1281417890221237c306c81cd50398a2c2d410528206d040bf1212410162bc2906c1f2582876f2835d500b8e9770e26de3a1b906b6e016c402d28359500b0e976041abbc916c73ad20f37c286c83cd7091a20f31c00609ecb50694a0f25e464883c87919020d1bd24328345f008aa0d0b15c1483427490420d05d2408828df911b2033541a62838b50714a0a2141a3bc2871068da0d1741a1e83417898220b59e44b08313d0625a0c474188781d05019fa0b3be423e830770a0e20c1b4182e80c4d0587a00094000a828df039b203354106281cb50314a03254103b87071040da081741027c4c03902c8e558c089f8052f0123e0143c047f804ec719ce031d1c8398106f008be0013c001f8042c568560109c020a8060f87c121f71df4de805b74935a0269d2ece805974931f1f5843e9fbe9350123e9745e3c728b077208e43b1b42c2e87c4d0087a010bc0414804250082a01011a801c4dbf8f33a1237c826c83cd50798a2c2ddf458834a77d1220d1dc02388346d068be9216d24248342c698522c83e3b0487de77d3c21f7543ee287db54634f1b67458ca87d85162eefa5c4586fc70d93d16f182b4f653c689d160ef1c1c41e3683c5d1607efa0ee321a9ec2f020527b09e2c108b01516008d200402b3931610fa7a014b4048fc491500a1a023f402768b077208e2001b4002e87c4d0085e020a402128041500808d10041b04815bd013020d5b41a73c3ce1061b21f2c402568b081390fa011c4022480439008520104402068360f5f4122c7941aea805c789b7a0d6d402d28359500b0e9760d24be3797906aea1237c826c83cd50798a2c2ddf459c64ad068ee011c41a368345d0689e921241a1fa483906858d00a41a023740106c1ebe82514f2835d500b8e977041ada805a789b3a0d65402c283575469be41364f66bc60d14518f173041e5a83ca53d92f162441a4283477490e20d0bd24148341749026bc0341a0233c0102acf1558e28a50653e0ca5a114740a87c5109168ee181c45a368145d1689a050fe281c8142c6705205011b00080567262c21f4f402968091f8922a01434047e804ef4b9d22c1dc82388006d000ba1f134021e8042f010520109402023340102ac2115242284844e9029ca051f0843c8247112072110a422088440d06c12027040ade361b900b22026041ab6834e4209c20c36404488b081008e2011a40232804390086a010a402088040d06c1ebe82458f2835d500b8ebd70e26de369b906b6a016941acba499100b0e9760d24be3657906aea1237c826c83cd50798a2c2d41a528b0977d1220d21d244083477008e20d1bd2435af06506858cc0a41a0235c0104412057c422d08159108b02055c4126c8a8c1459620528422489f081028e2051a40a2c81454670a2051240a23c484102872018243ede805ad0133a0163402b087d350122a023d418388082902b7a0c3643e5880891008e2011a4021c8081d164121f78516ce8b0d93d15a792743e408b07d160e2011143e1c810291004201584228a83071010520d8240ade809a100b38d1664186c80891390fa011c40234804590085202084040e836090138205674186c9e8d145182022440238804390086a010a4020e8041102ac211524227482471088b2110a422108441d00ac21145418388082906c12027040ade339b901342016719acc830d90f962012840238804490086a010a402108041d06c1e4282458f2835d500b88d56f41ada805a46a3420d651a6c88058788b020d5d4246f904d9079aa0f314585a348b106948d0284024b8a8910910f102041a3b80471068d8cf1a41a2e330590689e921241a1fc3c39163ba016f402ce82cd916102011c4021c80411091bf0d3641c6a838c50096a12294244283477850e20d1b41a2fc38490687a0d05459042d99d0031a025f458b68b1610fa48c245458728b071020521f77402ce830d9010ca021140214a25614426a862750e3884a09163c20c74400de87d81091c8c63840066800bd0615a122740638800490007201084580882d6786ac20c4fc309a8312d0623a0c434587e82cef860fa0c1dc28388306d060ba00134001e830250902a015840272804d94219a0c1c4041489de910b128338402b0a0d35089ea0c1c404148081d010020182404e830dc85b37a826b404be8097100ad8c15a402b03093500a4a01414227a804e5060e21516404148081d181b22a3040a38814650288a0507 16 6 8 9 2 6) (i - 192) t
      else
        if Nat.blt i 288 then
          (dagLookupFast 0xe54edf58d85cd060c99bc512bfd5b9d8b417af92ab51a948a29b9b5d96d293cc8fd088dc84d07e5a74e6710f6a9a659464065e185896574553504a64451542c93b5e36d2368132122cd52a8925d320561c8f18cf111f0c140714038e02060008 0x489bc922c65c53cb8964650b779b92336cbc6b978c4901265c1d242381ec588f8922459dc8b08395d0729efe4a4248fd4d191b21e9642448768d8df651b6be3046c5ba58b11b14e9628dd8488d8875f06a360bccc148d8174b01a0b83dc904831e737bba0c75c82d8831a7323420c65424c282d77ac9ca0c37d906d904c10616e642c41853990a10792a0f21eb01a8302f320522409dc40e82c17ab81a0883db705a51f21bbcc3775d28c8815873a302085dd28b883cdf379b20f3541e63d58c37e1427c25ea248820874a102081dd2839a50583d0a20813d28248203f4a0769a0d0d018820048a0020d83d9504811e506bae016c402d3a61a106b2a016141abbb196d019bec836df660810b7a79620d29d265083c950790e010d41a17a4c290684e930741a0ba4c0faab7f545f4246f904d9079aa0f31df4588b0977d1220d2141a3b80473490d20d1341a1fa483906809130040307aea090fb8e916f402db975ad0134e8d67402cb9758f8fac21f4fd229a8091f46a2a2c1dcc8388406d0b0ba010bd30148b20fa9c121f79d22f087dd50fb8a1f6d518d3d459d1632efa5c4586fd48d93d16f4e2b4f653d409d160ef521c41e3683c5f7d0727b0be9e148360f4b4128a7941aea805c746b820d6d402d3a519d06b2a8d37cc86c9ecd7a71a28a31e9a6083cb50794a0d1dcba388342f2e8565d0446d688228506cb2019241b1c80629062c2754a4588c83509009f2123a41a6c834c1069620d2841a488348104412057c40ac88458102ae2093645460918a1089227c2040a38814583c8a2051240a239d04102872466f4186c87cb101122011c40234804390103a0d83ccd048b1e506baa0171228de835b489b220161cc6c083575091be643641e6a83cc44c1420125e984884887309020d1dd26381e0590689e5d1241a1fae83b304191d82cc2f3971d72eb891b6fcb8da465932eb091860cb8bbbbcdc8e1b65e35cbc6225ca3309291724cb84224c832e0e91a1c0ee2d9704c8b0965c0f0c81c45404890074977e72dfc7d9d091be4f368bc6a864c51616a0d29e204083477900e20d1b41a2fc803906858ca0ae40088b0df289b2382d46e5287c950410a080be2614820250402a0801e1c0194cdc849b72a35e5463c74b75f14f4b21e4a3a394735f0debe1721e25af83f21058c90ad7c0a8b20fa54143b691eacf0ed9791b1a1f61df4be8b177492df4958df4930ed1c8222a1f3fdf47a8b077290e43b1b8762e87c4d1607c3b0bc0814a28251602a2c0119001be9df9bb3a2c37c826d0ecb61d94a1f2541a43a5c674b88a0d0bc0214834250682a0d0118e00a2567a42c22c57512a6a1d3fa3a6a894b50e8ea250d439fa893b4006a800c51616f452b51252a2477a30e2891b5122ea244d4487a890b18c14a24254482a1283ca7048b1e7293c22c75c82e916dc79937a126d458d2849951630efa60424bbd10e4859c20f35c766683cc71217a2c2de3856848a72093a0f1dc0638a346d090ba0f13e462483c3fa1872120b18a1484827880421205e1e09d0905059bf22364166a82cc50716a0e29ca2488d485058ef0d1c448368d45d1a87a240553cb3d096142abf335550aa6a153d42a5a124753c86a14fd4f1da8537e426ca14d54298a002d40052a14954f10a851de18388906fa08d29e1750a26a783f27ac90958c829e3e93720a5e4147c8287938ff269d9081fc283a39073208de4117c48278903f20858c40ae80139341506ac201454166ca4c91008e2010ae74b0a113d011ff3d3d4026e418d9421af3f3340262808950090e972053a3bcf8714e0da9c17508268043d0085e020a402128041500808c30082d05155fd143e2157be78f51559d09b220063e76c4a2d7d02adc3b58876a50ed291424a8a3d8767509c71098b43b0a448063080100ac201394023e83071010573a5843e9e808ff4b9ea2c1dc82389886d310ba1f134021e8042f0105201094020a80404818020183d2505a5dd082b943b711eadf0edb79c35a0261d2ebe805774bae6925b204b5ce5621da79044de6e93cc505011fe973de267316c77208e43b1b42c2fc9c594609a010f40217a5c290084a0105d7a0680404600020e37e686c838d50718f30304f85a820a62a92c55214103bc4c71040da0817e2a2a8204f8988a080b17e14820278983a080540a8a81509181b22a3052a4881471028aa051140a148156789ac4554f8aa96844ff9a9ea053be2474814dc7f9b29c35e6c66814c50892a0521e2440a7077698e29c1b5382fcbc594589a050f40a17c48290284a0505e2806814045f00455828aae9c49c945afc555c40ab7c496a2aac455528aa95155262a9ec553a83a391545a2a854190317a00a20e22ac14557c8aaf1155de2aae40f368aa57154a07e0e211198aa2c80057978a29b1140a1b1542a0c818bc00460b3cd16369a920947412878610a079fc0f3be663e824770e8e2091b4122f860550009e46114001e8242f0c05299094600a8156108a92113a40a728147d048e22116422148441d02acf1358e24a51553e2aa5a621dc30389886d310bf2f164c4268143d0285f120a40a12814178a01a05011f201c4d64802c0fe521fa9e3ed2f891ff133b1f075cc8747d0e7291be522e3cc5b8d89f130fe26163a02b8984f13051b406354045c007316f4246f904d9079aa0f31df4588b0950690a0d1dc02388344d0687e920741a022dc021dc143b74d2ee49e97e1dae2015bd2eb5185614c24c55458767b074714b8b40b0a16c0117a0f954143b791eaf10edd61db8c3b6d876d3ca59d07b2c3b6141eba83cdf919b20f25e304683c87490fa0f1dc763883c5f918b7281541e2683c3d0785e120a41e1283c1507808b500454b3cc16397a94554f8aa96884fd151df2f3a4563b8bc711589a2a0f454163c4291504f2f084540bc500d15008b40042cb38d9611427a284b42a8fc49150021a153f40076800771a0e2001b400268003d0005e330a400128001500008b300454b08854910a12213a454728a87c780f2231c4261c96835108521104442063b809441b2952852a40a58714a8524303512b0a4d3944268f04c5286ca1c71438523f03 16 6 8 9 2 6) (i - 240) t
        else
          (dagLookupFast 0xee44e819e44fe011d95bcfe6cb52c84cc219b867b3d2acdca2a99e1297d9935291098e4b8a8f83db804e79da70a56c51690d63d55c5e588f564952ce52034ecd4b0f44d941cc3d1334632be2255a228b1dd3185615ca128d0d160a8a05d30017 0x20a37f2e6c81cb50314a0559d28b08454f3a292144f42096814ef3a1d7963640a62814a7411420521e244080077378e2001b4002fe54592b07a050bce814814174101e17002a2b1b6d4f6da5edb431ce84540dca79b79435f2863c14a76d8e94e1cdb62e53448040520559d28b19d14a1ba7c374b40a879d109029da2d1dcde389585d1689a050fce81d86c290282e740441b07a5a09163ca0d75402e3a35c34a3794b6e41ada8359500b0e8d6041abb97125091be643641e6a83cc51c94a2c25d2248834872e9020d17c1e14834172e8221683f2704861f5003cf917842aebe41cd0838a176d42ad3a2d9d07b2a0f5df24b083d4f46a920f4b41e8683cef919d20f37f1e6c83ca7c71468a2741e439d47d078ef671c41e37a2865078bf8e1641e1e83c2fae8520f05c1c0083a090a3c2007728eec851a1002c2004a41884800d900162002b400408007d000e20c1640014800210003aa658552a4a9d290a1d2133642660824a1098e2091642614968211183a1059f08b08ad4fc6a92144f42097e2d295421f8a424287e840efc61b22b3145653c98a11590e74204563a51c71158be1a0a4560b9d0111580f5f0042f07e26090c3ea107942eea841c7c3b868b6f28cdc83db507b2a1061f0ec085d77c42c20f5341e9683d0f91a120f3bcba7483cdca41b20f35ebc6883cc74517a0f2941e3bd7471078ba0f13d1425d7847068520f05cba0883c07450020559d28b08454f3a292144f420979d109029de703640a63c48a10290e74204a03b9bc712809a050fce81c8360f4b412017d474f2835d500b8e8d70d28de511b906b6a0161d1ac08357732ac20d5341a97a4909069de5d3a4766f990d9079aa0f314744ba38910690e5d20cba2d9820cb74165d7df0cf3971d72eb8964702c6de56dbb2e3695a6ccb8cb97584a9b065c5d2a4b653168b5ac65c53cb8965612b2e218e642cb876528e8b41b96736cbc6a558d32f1895430cb45397894a49265e2128a419705c3e8a8070acb80a50c13bfbbeb967f02b08354d06a5f204a41a87a4ce9051bf773647262858b50b94f8520c0a388345f498765d04f04b08214d0425f134a41087a510b4a1ea083b41c6fde4d93498a0e2d41c53e10a10b92a1721c18388205f4a0b694114101e8202f4a0520501ce8004f5636529eca4b1ca95b290f651df7c3726e6dc08c7b296f6529f064201873650beca0fd9417b2814a00274f33d304680c77640e23d17430268603f010520105548b3de16138a9a0e4f41c96a90ef059b2363146c428d83fc1077815927ab1df95f64a9ec94bee48fb250c9920f7b3726c6dc04c7b216f642900a39b245d01c1f8082408eba61cd0232e7863428c3d8d7d082ef7d5befeb1d3d250a1ff7139efc6c810c50214e04284064280c77b98e20417420268403f02052630542003d3ddf64ac20d5341a8780509069da0337d906c8e4a50b92a1721d3023804290682a0d83d9504811e506baa0171d30e0835b506b2a016141abbb196d019bec8364725283c950790a0d1dee4388345f498aa0113d30228343f4986e010a41a0a82a0fbe412037d406f3dcde101baec874406da801a50532f6d63406c3de981052ef7b58406a7b214901a5e034a41486828ef499d20331e005e83cb7b395a0f29ec04f80c71500ba0a0fcf01c83c2d0784f5d0841e0bd8013bc2c20b53e44a482d2d1aa1a353bc146c82cc55294a35214163a8386d070ba350fef21c8282d5202a3559ef0b082d4d05a7a0b4bede928291d1aa1e093641662a94a5000da0017eeeb24dd636429ec84bd908fb210c98a0f763feea764d8db64188e430d9053dd484020e6c817ee81fb202fb384f6705ee6028060f5cc120275d30e689dc7b1b7a006debad68059749b1eb9584289fdc0e7b91b2013140253808a10090ec7204003bb20711e8ba00134001fd8c3b010520105d8e0880407468077177ee0cfb256106a9a0d4bc02948350d051bec83647262858b50b94f4f24c02388345d522cf6f58546a68193d5125a0a47c106c93cc4980576f58412a781d4904a5a303bc0e6c824c53410a091d40c26a883fb70520a09414028c1610413a081c260b08214d0421f13424107680cdfb71b269294704a8dc874a06e060a4100a4c9636329ec64b1c695b190fb69b93136dfe63d98b7b114f6c2500639b185f6d8592f0041b07b2a0901bca0d7541ada805a763b420d65d8cc6805874c3020d5d4146fb20d91c98a0f2d41e5280c97a79220d21d264180471068ba0d0fd261ddad6100a5a0143ed284804ed018ef6a1c47a2ea844d1387f690a4020a83a090331a1560400bf9d179002c2004a40274800d9001420027400488008d000e23d0e40014800210003a000042d07d96090c3ea0079ec6f0855d7b43992c72420e285db507b2a006142cbbd996fb22c20f53d30a483d2d07a1e004241e7683cdc959b20f29cf04e83c77b38e20f1741e1fd743bae86e000a41e0a83c07450021783ecb04861f5083ca177541eda801a7b1b421765ec4c684187b0b02175dec8b083d4d07a5e004a41e8683cef499d20f37ec06c83cc50796f5d2ceba5780071078ba0f0fd261c83c2f450520f01ec0008360f65412017d4c6f2835d500b4ec76841acbb198d00b0e986041abbb256106a9e014a41a86834ef499d2a037d906c83cb50794a6325d124883487499020559d28b19d1490a27a104bce88480077578e200134001fd7c3b654121079402e3a35c34a379276e402c3a35836dada0f37d906c83cd7af1a20f31eba6083c97451220f21d1440505649fac13e532769e4e92c90a19343f266764b8e49e1b1393123452388a096909381d26a382645c95099290f004144a0149300ef777448b3b8d6107aba0f53eb68c8d8df649b6c030dee59991df71ac20c53c829482ced061bec836c8261990b10792a0f21eb01bb881d06c1f5c82402fbafdf1083ca1775d7ec9bdd6106a9a0d4bd8a95d5509079be643641e6a83cc76c9868b2441a3bafc735f8b07c14d92b08354f00a520d3b4066fb20dba79620f2541e43a4c1f45b3f5b5843ea7a35490fa5a2c43df4748b0dfa91b20f2dd145683ca74513a2c1dea43883c6d078ba0f0be9e15bdd6106a9a0d4bcba948350fad216923a41e6f990d9079ae8a3441e63a28c10796a0f29d1450834772e8e65d0e0ec188342f2e8565d04 16 6 8 9 2 6) (i - 288) t
  else
    if Nat.blt i 528 then
      if Nat.blt i 432 then
        if Nat.blt i 384 then
          (dagLookupFast 0x83264121e060cfed17c0dbb1bdd022e3d170663743db70cd9886a0b32f85844ebc1859b1ac7195c9ca6605204a7861255c88a841ca1fa50e9ce6c62330c98744c00e5b922aac93c6491b2425a1f670ec3c67ba300f1392087542f52101e044f01a20069a000d 0x2b858438a4870e95c1b2212842240adc715b0d22116438148700d0e002213644c4088471108d2220e4461489801109b2263044238888391185226004426ff18d9131897d3044a5a850a5109097c20f8a388845d10878ee0e44817a14290e02a2101c620086d67e22c21a5343e9e86d2d0d2397f462fc8a5ed110da1a1a3f43677f0cd90d98a1b29436423b481160efc21c400368005d0d87a1b0bf821486c150d80fc00043307ef2090c3ea107942eea859c4d0b819f6f334dc83db507b2a0061f22c086574ccadf885841ea683d2d07a18ec4241e7665ce8ca1c98c3841e6feb0d9079afbf34f7c6683cc50794a0f21d14406247d078ef5d1c41e2e83c3fc7871870dc1a1483c14c282180032f40483c07450022a59eacb08854fcaa92144f42097e550bde9b22a31e5e51e548d1510f14204563ba147115009750042cb3ef16114a9ab54f56a96854ff3a1ea003bf766c800c79e14200214003bee8710009a0001ec600ac567dcac2b44f56296ac0ffdb9eab13b5663bee0710009ab101f6c008a96110a922142442748a8e5151b22128422408a87cba0f2231c4261c96835108180d024806c90ca121902441c4860690c011f2c241464808a5d111211b23f0d47e148fc01074121568400ce5d59913b02075bd50b48016100252013a400725cce1001b2002c4005680081000fa000d01c188002900022000343307e26090c3ea107942eea859a7dab468b672f0cc83d950b30fb560d14be5dd7907aee5d5cf24b083d4f91a520f43d147a5d8f1079de5d3a41e6feb0d90796e8a2ce505683c2fae8520f012e401ed20cea417b37df0cf3ec9d7d8389d07039ede711bb2f36fb069382d06fd9cdd3365e65cbcba749632f29e5e4b36e8b9790cd82165e3b1d275ec4dce89b65e3538668708cf2f10e5e1d2a8399783cd1059790a2e211978142e0180a002dab08214d0425e9a4a41087c4d0b4a1ea083b41c6febcd9071aa0e31eac609a4a50b92a17214103ba5071040be9a15c7e15a501d0402a05012d9048d9f51b3aeca7446cdbc95b11b32e966446cba83967d72c20e57ecaac8394fb2a92714b41c8fe4d190721f8942554768d8c76517edb2425e448d887650fe161c46c2fa58591b07a3605db609b280cb78126d584d8a4820bd040e208114100e8d609074020e7c41ce0839b11b28a4f3e260788d8e51b1b2363049e1c8d834b686236832d9048c6051b3ea0d79f54f1ea5dcb0bb23675d92e88d9b506b4eb86846ccbe698ca8b120f59f5ab083d5fd12b20f53ec8a49c52d07a3f924641e87e21091b18ec92fc2a388d85f328b23e584829c90134b0262423647e388fc291f81a3f0041d04855c1003795f6e44ec081d6d002c2004240274800e4b51c2003640068800cd00102001f40038800390006a000a47a088000c07012000041d68842a90653210a241f4257a8101cf2009240d1a54231084520f82418f880dd107b62126441ab883d5907aa9575441ea483d47b3a82584941e8c83d17b3a220f4241e82521013197a0f2441e47d8089079020f1f2563c83c711d8b2390e41e1083c1cb48320f0441e07a280905c1fae82418fa831e7643c6af772baec831d7643a20c6d418d3e71a10632eaf6329ec48418505aefad58418a7b21490625e144a4188799109059da0c31d905e83c97b391a0f21ece3f85071060be64164c81e83c27d603a0f05ece0683c076fac20257d30aaabd3d011ffa5394026fdc8d9579aa013140253808a1570efab1c47a2e8c84d1907e020a4020a804076fac2ac4f4048faad15011ffa539ee46c804c50094e022840242ab4770a0e2ac1b47a2e9884d3107a010bc04148040500c1e5d82404eba35d34c3996672428e3e85bd0836f7d6b402cba359349b196562dbeb19d1450a27f874dd7e93afd05011fe8d3dd2873ea8d90098a0129d2e508048746902101dd90388f45d0a89a100ff0e1d84c290082e8d04402028220f6dc12057dd28f8841e50bbaa0865d28c8821776dadfa958410a68212f4a2520843e2684820ef4a1d20f37d5e6c83cd7459a20f31d16609a4a50792e8b2441e43a2c81040be9415c0c14820174a0220559d28b08513d0825a0543ce884814efd29ca0537f4c6c8c8d50298a0529e245081485190efa71c4ac2e8c84d1907f8d0ec3614814173a0220501410b3e096118aba315341097e99290421fa8414006fdbcd93498a002d40053e30a30f0e20817ce02c900d92194243204883890c292181a4300454b08854910a12213a454728a8d91094211204543e58079118e2130e4b41a8842910822210301a048840107412327c428f0841d1313620a63428c084171002c20952400948b509029d2782f400568aca100139472640038940592b07200084560e57c19000223059ef2b08254fd3a92094bc3a948250fcba0a143f42077dbcd90498e1d30412539bca11810e1d1c4122f9bc593407a090b40013a141d0002a000140ab3a516108a9e74524289e8412d029dfa539f4c6c814c50294f122840a439d081310ee1d1c4c4369585d3109a620ff141c8142f0d852050540a03a5164a02c674532c4a5e2d3fd225e94432b885a50eca71c96136d2863a50a47414694212964057874ae8e67917d1627a2c3ca3070090ad280a510134a00ec95841aa68350f00a120d3b4066fb20dba79a2392941e4a83c874c08e010a41a0a805675fac698524089e8052d00a1e02424027680c77640e23d17400268003f01052010541b07b2a0b49be2047941aea805c74c386936f2b2dc835b506b2a0161d8ec083577632dfa3394066fb20d9021af4f3441a63a4cc11c94a0f2541e428345f498ae010a41a0a83a090a3c20663400b0831490025200364185e800a10013a00204003e8007100042000742f07d96090c3ea1079f42f085dd50838a176d41eca801850baef995bf44b083d4f4c2920f4b41e8784909079da0f37ec06c83ca74993a0f21ebc41d747d078e9571c41e2e83c4faf08a0f0febc1d848290782a0f0142cb3e816114a9aab4f556968010d139fa163bf3e6c800c50014e33284004280077cf0e20017400268003f198520005400028660fb2c12187d420f285dd50b38f9d70ebade555b907b6a0f65400c3e6d810caef665bec8b083d4faea6a0f4bd269483d0f002120f3b41e6fd9cd90794a0f25f1c4883c87ae8fa0f1deba39d7469078be781541e27e384bae88e000a41e0a83c0500c1a0275d1ae689dc7c8b7a006dd14d6805772eadeb9584289e8091f46a2eb83640262804a7639420121d2e4080077ce0e2001b4002fe6c591e87a010bd3014804176381e1100f350493df527baec67449edbc91b127b2edb6440cb3abd6103abf995640ea7d994951a5a0747f288c8190fcc212aa3f49e63b18bd0412e9424d284649c8b080e24f17db62db6c01122cf6f5840cae8194d51a5a4f31f2c598647112412097c424d882171032aa06514f092828d900162072440c4084871348776f58412a68252f0c252303b4126fe5cd90498e6f2c40c4aa88870c0e2680f 17 6 8 9 2 6) (i - 336) t
        else
          (dagLookupFast 0xb199abd7a84ea315a04b9dca9913964b93ca928590888bd382e47c5a798b72db6e526a11664f630d5b205596524d4dd24a0f47c942173ecd3bcc3a463887345132c630c82a1b2847250d20d11d8d195116ca130f0f4f0d090b4709090357000d 0x9b209153e22a64454b89b16cd7ad26c584549a6b131152522a42454749b0e4d51c22336456409687fe78f22a1a2ea308a855150522a044540669c09074121570400de57db903ada005840084800e9001c9a9384006c800d10019a00204003e8007100072000d400148001100019a602400008a96110a922142442748a8e5150f9601e4463884c392d06a210a442088840cd28120e8242ae0801bcd6372276040eb7f3969001c96a384006c800d10019a00204003e8007100072000d40014b301100019a4024d8b08a909151d22336454388a868ba0c22a15454148a80d150020e5859c9c90134b0262273644e6889c7113852270344e0083a090b3c20077354ec859c100379a96e47cd880161002b200554006c80071000d173185822a800290001a0000454b088549109d22a3644256694a91094221204463888429108020e5859a8c8711406a22273644e4089c715b0d2270a44e00884d91318226204461489801662c2cb4644e8a69511660e2271959414b2401074121570400de69db90ab42006734ccc86d91002c200453488886d09001d2003640068800cd000e2000a4000083ad10b5120fa135d4085a6907cc9ad9841f2c8022903c2fcd8441f0483dbcd5b720f6c41ec883d7107ad9a85a41eb083d5907aaa0f3a41e73a28e1079b20f2041e3fe3c79078d1721841e2a83c29078220f033460485a090aba2976f42ac8855710b2da1658442a284d350824a53414427a858e50b1b21528404408587cc98f2c81c4281cafc350a8523c0442a065fc090a802065840e84b18e5031b2c73345460818711088a070a58a06b100107412327c4c4c88597103ad9a05a400b08a92900212053a40072648e1001b20034400668a8c100102001f4003894c5500072000d4001495811000197e02400008a96110a12213a454728a8d9151a22128422408a87cc80f2231c5521c96835108522104442065f409108022a58442a4884e9151ca2a364425084481150f9911e44638a9c392d06a210a442088840cbe0122100454b0885490824a21424546c884a1089022a1f3203c88c71108522104442065f009108026c58454949b105361ca2336586509689cc59322a1c4542a8a835150522a00454b3f316110a999e524289e8412d152199d4245476670e8cd9cfcb36454628a8a4789422a21330406587cc78f22b1dd0a3894c5d1587f5f0e3141b8dc29150298604308065ec091500f950040d0481db104322066332ac48196103ab2075540c8481905031b2062840c4e800910b1195f2240e389a459030a9831440e148e00102ac2115242284844e90297a05271e04c8247108872110a422088440c770120d8247ef8809c102b79986e404c08354506a4a0d411de80830d900902011c4021c804290082201031da049b161152522a424d8828a8e9119b213284b44e8a871150b22a15304288a835150522a00488b092cd920162402b2c05492c712586a4b0a4960083a090b3c2007732cec89da11f322066332ac480161002b200554008480105001b200284004e80071608b20015302288003500052000047eb090509209d23f36424668fcbd1f93a41234803e908712085241034820092d6120212403a4886c89cd115182401c4802a9003520052400348000900d921902441c4861490c0d21802403648650910712188a430a4860690c01201bfca364926a924c52014991284804264081120ee6b1c5842e9003fe4852400531c0690007e400240364865090c81220e2430a486008f96120a72404d31c98908d91f8e23f0a47e008f96734ac22c5747ca68fd3cc9a71924d31e988f92d1f21a3f3f47c76848df341b2003540062b04a51f10a3e1dd3e388f85d1f07fc70a47c0a6340d1f00e670044c6c968c12d13a5a1c44c2a968296000226584b4a4969292d2125a4131680898d92d1825a274b438898552d052c00041d04afde1003b98a7640cc6801610025200414006c800a10013a00244004680071000aa000a400008a96110a922142454728a8d9109422a1f4463884c392d06a210a442068840107412066342ac08017cc42f200584009480105001b200284004e800910011a001c4002a80029000022a58442a488509109d22a364425084481118e24e164221c8e6091e382566f30cdc86d911e302395843684804e92c1b23d28402408f4711e8b23d0e454b08854910a122a41442748a8d9109422a273044c88481118e2131644c2a8842910802be5840a74adcd95c0e21c1a43832034615c052b8004546c884a110902231c4421490c1110802bd585769cae934c1262bc3657238ae4291f822b90041d04855c100379846e44ed086d91033198362400b086d0900209814040074800d9001a20033400508009d000e200164002a80029000021a5843a94874e90d1b2262f424568689d1311a1c1f434389f4390f0521d00 16 6 8 9 2 6) (i - 384) t
      else
        if Nat.blt i 480 then
          (dagLookupFast 0x874cc245a072cfc1e7b0c3b0a1c648da2469ecb2e858740bd985ad02aca945449a6149cda45251c1a879a4265a0d18ff9c7b913a8d1bb64d1b0615e2cef1448c963042241e4b0ef0c6fa03256164b8a24049201ca00c480533c229c100507238274805b8000b 0xb960ff84123181ffd008c5f518bca3175462e3e49bd07b6a0f6541eb3e496107a1ef74141e6fe48d90798f9230fb85e83ca5078efa21c41e2f8942bfe2c202574689e8091f3a22a0137d706c8d0d50098a022d40252804874b902331dcc8388006d000ba3d0f40217a60290082e1100ff8b09713d0123e74454047fae0d90098a012940243a5c81308ee641c400368005d2e09a3d0f40217a60290084a010540203844010841f8682856ebe1dd346b99dd72420bbe1d732ead9dc5affeb08513ffea4a1447f168bff8da1598ae429856423d481080effb1c420368405fef0b2100f42017e84290802e3d0040307ff20b46be20279d1af0809d50fb8a016d404d39d19d00b2a015d4026fae0d90090e5d1f4583b99071078ba3d0f40217a60290082e110042f07d96090c3ea107942eea841c745b7a0f6d41eca84187c3b02175df24b083d4d07a5a0f43e468483cef2e9d20f37ece6c83cd50798f6030ece5e83ca50792e8a24ece4683c77b00e20f1741e27a284bb008e3c0a41e0b974110780e8a0042f07ef2090c3ea1079ff6f085dd50838ffa6f41eda83d950830a175df24b083d4f322920f4b41e878ed09079da0f37ece6c83ca73213a0f21ff441eb07d078e9571c41e2e83c4ffd08a0f0fff41d8ec290782a0f0142f07fb2090c3efeb7c420f3e2de10bbae7474420e285db7d23620f5dfd4b9e496107a9e745241e9683d0ffca120f3be527483cdf459b20f21d283e83c77fd0e20f17d162da2c550787a0f0bd161483c176d01e0e0041b07a5a0900bea3a7941aea805c74a37a0d6dcbac88058746b020d5ddeeb08354d06a5e5d4241a77974e91d9be643641e6283477498e20d01ff001fde0cefc17b37df0cf276de3d93af8671f64dbe19a4ebb3e5e65cbcba779632f299da52cbc979790f2f1d8f43acbc6e764db2f109d61ff623a760732f0b9c3163842b9783f2f059560acbc0a04403f84120e7d41cebe25bd0736e966c41ccbca9916b2ea0e59f78b08395fc4ab7895541c86aa8ed071bf653641c53fd8916210ff51f41c3bef073c48d20e17cfa2bfd0496207ff30dc4c14b10151f2ce6958458ae8f94d1fa7ff24edd29a721311f25a3f4747c868f8ed091beeb364006ab04851f0eee81c47c1e8f82cb5056670847c0bfc40171c1ff082463028c5f50cbcfda78f24ee71dd907baa1971fb4e1e49bcde3720f6d41eca83d67c92c20f57f24adf715507a1a0f37ec86c83ca5078ef881cf243483c5f3e0af92123a621894296ac1fbc82430fab21e7ec3c7ac7738cec83dd56438fd870f58de6edb907b6a0f65420c285d77c92c20f53f589a83d2f322520f43c488483ced079bf673641e5283c97f79220f21f583e83c77d60e7ac1a41e2f9ec550789fef12f5823890290782a0f0142d07ec2090abafb574428e3f79bd0836a165df6ab9fb963caa8a144ffda9be91250aa3fb545eac83b64e7ed1b2d731f6a56858a74a9421621e4e4084077ec0e2740f42c166842bda8421605cf40788c010cc1fec82430fbfadf1083ca177541ebbfa973c92c20f5341e97d592b45a2a0f43d288483cef949d20f37f586c83cd7459a68b3341e4283c77458e20f0fdb21a83c2ccf8568b0841e0b9e40f07001ca584d8a7d59353625e9a4a4d887cc10bab1ea6c3b54c6ff94d96f94a172542e429b077e60e7561a4d82fa1c553609fe912eac238e82bab03a6c0545403e5401201b243284804e90c81220e2e2154861490c21218026c5845484b78d92d0fa2a1c454348a85515092051139a208a8291503a2100454b3d59610a27a104b45477e54e9151b9cc365c26bd58d11518a212df2a568a8a7411422a21e5e40b8477f20e2530f454166782bca8422a05d06078c801602c26c364d8689b0bd36161c92a4d8489b08d360e26c114d80e9acd9200e2401a48022900292003a40373926cb80d57018a4021fce4089077f40e2c20f480165802be40424005fcc009b164e52c23157462a69b10ff02122b37fc66cb7ca5360efcb1cf7a349b05f430afbd12390218e4296f2cfe558446a7f914911a1e2f424287e840eff19b68533446639bcc11194e2f285bc4288c77428e6851a4462fa14551589fe212fc2238bc296e82a2b01454b3d596110a9f95524289e8412ff01b22a31f2a568a8a7411422a21e5e40b7077178e2dc134a61e8a82cce8522a09f2a108a8174181a2a01c6401d5964e72c79553396a5e2d3fd225f563b38a7471cdbab189b92beac526d8a3ab108f320fbe3a718736c879ae0b334145e023ab028620302000b6e0fc4c12187d5b4f3f79e16d3aa107142edab69a74533a0f6541ebbe496107a9a0f4bd148a83d0d079df233a41e6fd80d90790a0f1dfba3883c3d0785fbf0ad141083c17110021983f1304861f56cbcad97542ce3a2dbd07b6a1669e50ce83d9507aefdc5841ea683d2f9422a0f4341e77ca0e9079bf673641e4283c77450e20f0f41e17ef82b940420f05c420085a0febc121575d1ae6851c50836f866b42ad2859974531a165dceab7f6d63eb28a144ffaa9bf65250aa3fb545d1483a28e7ed1b2d73142c528588793902101dfb0388406d0b0ba740f42c17e74290b02e2000454b3d596110a9f95524289e8412d151df953af7a6c8a8c7ca95a2a29d04508a887979022b1dd0a3894c3d150595f0af2a108a8174181e320043307ef2090c3ea107942eea859c7dab868b6f380dc83db507aef925841ea683d2f45229b84441e87a2909079df233a41e6feb0d9079ae8a34e506683c85078ef5d1c41e1e83c2cd68568a082ee0c83c174501e0e0037ab08394d0725a0e43c6c84b58ed071bfbc3641c6a838c50714ad4255a64283877d00e20e1743226b103f1b052c40542c03e4401072c20e3641c3886564deac2d4575a8a68593fcb26a004b40086800dfdd9b200354005280077cf8e20017c6a14b5567de2c229535909f9bd350025a00435a87eb4cefdd9b20031400538d0a10010a001df3c388005d0009a000fc6814800150000fd75937cb1f594feaa7fd54bf6a8e535174521e8a3b3786da28c74514e8a211e441f5074dd8e68a1bd142fa283f45059550ad140a03c01152cf5658f2aa48513d0825a2a3bf2a748ac77428e2530f454166b02bca8422a05d06078c8010b2cfbc585a49eb492d0aa3fd34540086800ed000efba1c400368003d0005f630a4000bf48010cc1f8982420f285dd50b38fb570d16de6e5b907b6a1669f6ad1a299cdc3320f65f9cc883d75079bfac3641e6ba28d39419a0f2141e3bd74710787a0f0b35615a2820bb0320f05fa2078380102ace9a58d04a49813d2fa5a053bd04748b477378e2560f40a166d02b410420505d04078e00100acfd05843e9e8052d0123a0143402768b077320e2001b47a1e8042f4c0520105c22008156108a92114242274814e5028f9601e41238890396806a110a422088440cd981211364446088881048522200402b09f51908a29b3444183880829010020d82404e0815bcda372026041ab6834e4b51c20c36458409c87d008e2010e4021a80429008220103364048360f4b4122c7941aea805c74ab86946f36cdc835b500b4e8d68cbace6d59906b2a0d5d4246f990d9079aa392141a3ba4c710687a0d0b36215974210682e5d03c3e009b1611526a2a424d87288cd9150e22a1a442228a8291501a2a00 17 6 8 9 2 6) (i - 432) t
        else
          (dagLookupFast 0xb9dab5d0af99aa55a29f9ecf989991db8d528b8785d781d07d137892778473cf6fd0691b63185f8e5e455915558e51514d5046da45c441d03f4a39d6384636c6329131842dcf2b0b28c92785250a23c51ed41cc81a4a188716880f5d0721001c 0xe1667d5b5841f53c8d5241f4b42c4342c3bcfa3a42c37d523640f2dc8a2b40f29c8a2742c21c751f42c1de171c40f1b40f17c8a1542c0f40f0bd4f0a43a05c3e0020f6f21158c5c53c5c4bc5c3b0f63acef3721036c5e35c5e3120e2cc5a21c5c1d15a1cc5c0f0150042459ce45840e5740e534124fd534e4364bc964a471434243b43637cca3643629cec2443621ced1f4361de011c43617c9615e15124360fc960dc420a43605c946f2096ecbf67c5d4dc5d451ff444ee37d3e364ed354ed314332de052c40d294392140d1dc931c40d0f40d0b1f00a40d05c1f0040b83ce482d3e7c40c79c6478c6f772037640c7540c71c6470c646f1f86e40c6d40c654126140b5d40c37cc83640c2940f2540f2140c1dcc81c40c17c641541213e141140b0fd570dc410a4640540559c9a5842f4f42e4b4053bc823a4e71dcd31c4e71b405174560f4050b1ef0a40505c380040183ce082cde744ec714eb6d4015dcbd5ccdf582095042d4fe134dcc549c9a41cc5394ea1dc641c4ea1b40117c951643d0f4010b1ee0a40105c9503c400040883cdb82c947c4e4794e9754085dc945c40f37c6f3640f35df93440f31d563040f2dc8b2c40829c9428469214081dc941c4080fc9a0d4080b1ec0a40805c9403c3f0040437e11364043540831c9a30469294e8254e8214081dcb11c40817c9a1540813e1212c9a11c440ac9a07408054054243036405304051c405154050a4050740559c9a5842f4f42e4b4053bc823a40537205364e7354053140521d14204e71dcd31c4e71b40517c82164560f4050b1eb0a40505c8203c380043059e1158cd35240943c184242f3f42e3b4091de021c40917c6f1542d13cd1114300fc180a4680540559c9a58c825242f4f42e4b4661dc181c4661b40517c8216466134560f4050b1ea0a4050940505c820340501c3800c9a592065820452e104fe0f4bc9a3b2023ae0e1d2031ce0d1bc9a171b616ccb0f1f30b1e60ac9a05068030140040b364011c4010a401074013720036434354013140121c97204331dd3e1c4321b4321743d0f4010bc980a40105c1100dfc5841f4f4023fc973d42c1dc411c4621b4621741f134010f4010bc020a401094010540101c110040183cba82c8d741ff7241f71c916f4016dc5d6b4015dc975cc5d5b1fe5acdf5841f4fc914dcbf49e0c41cbf3942c1dc641c4101b4161743d0f4010bc980a40105c110040d83e0182cbf7c42c7940d7540d5dcbf5c41237c643640f3540f3142c2de072c40d29cbf284392140d1dc931c40d0f40d0b1f20a40d05cbf03c1f0041237dae3640e3540e3143929401254122140d1dcbf1c40d1740d13c430ae0b0740d054014240b364011c4010a4010740159e09584344f4014b4013be083a401371fa36434354013140121e0a204331dd3e1c4321b4321743d0f4010bc980a40105c110040b59dae58d3e5240c43c414242c3f40b3b40c1dcc81c40c17400134000fc410a4640540159e0958e085241f4f4014b42c1dc411c4621b4621741f134010f4010bc020a401094010540101c1100cbf591fb581f952e074fcbf4bcbf3b1f73ad521d1f81cc8b1bc8b17e060fcbf0b1590acbf050130042c83d5382e057c41f79c917841f7541f7141f6d4e469c8b6742c6542c5d42c37d523642c21c751f42c1dd521c40f17e041542c0fe030d40f0bd4f0a43a05c3e0040839409364050a40500408824057c405644055c4085b1f45a40839c94384093642d34405304112442d20405154050a4050440d824017c4016440d5b40d3940c364022442c204010a40104436b440dae401a2408a11f3a04019a40d991f29840d964018a43685c5c844365bc5c5a40c5842c4e40d4a4013e4123a40d1540d0a40d044056f1ef6e4014d40c36441244010a40558411424113a405394091c4110a4018240274402644025c4015b401581ef504244d40149401414113d401394011f40c1c42d0e4020a4020440839409364050a40500408824057c405644055c4085b1ed5a40839409364003442a304112440020405154050a4050440558411424113a405391e93840536411284091c4520e4110a4110440558411524113a405394051f4091c4510e4110a4110440536411284091c4110a4110040558411521e950411424051f4091c49b0e4110a41104411004084140839409364051c4050040559cb1581eb5242f4f42e4b405431ea424053b1e83a1e7391e31f42d1de021c456174111342d0fc6d0ec1b0a40505c74044055841152411424051f4091c4240e4110a411044366340c58401464124240524401231e52240d1c40d1640d00408584054a4054240841409364432c4051c4368240178408771e3764366340c5843f4640d1c40d83e01821f07c42c7940d75401711ee701ec6f1e66e40d6d40d6540161d4c6040d5d1e45b1e23941237cc83640f3540f314392940125d4c2441221c612040d17c0f0a40d05c5d04c608320c8220b7cc6179c5c75c5d71208702076f2016ec5c6dc5d691fd681fc671f666c5c65c5c5dcef3720a36c5e35c5e31c612d1f52cc5c291b028c5a21c5c1d1581cc5c0f1f10b1e10ac5c050640301200df08240e7ddfc7c40e7540e6d40e65d2a644d65d40e59d655840e43c96414aa3be003940e37dbc3640e31d8930d892f40e294aa2140e1dd651c40e17df4124c40fc260a4c405 16 6 8 10 2 6) (i - 480) t
    else
      if Nat.blt i 624 then
        if Nat.blt i 576 then
          (dagLookupFast 0xe408e18adfc7df03ddc5db4ad519d2c9cfccc95ac2dac0c8bc91bb06b986b70ab292ae51a71d9fdd96e4911787677f60785c6d6c67d6615a5eca5c895659528f4c1a46183edd37dc35c82edc2d072892260a1fd91999131a0cd90a0b068e001a 0x40536411284301c4f81a4e2124110a4110723b064085840542430364523023e2e44324405154050a4050723a064303642a304f7204051c44012405114050a4431c4e20e4440a44036443204441c4ee1623b14408584054223c404303642a304f6204051c440124051123a104085922f5843157431534084321a42432372213643235432311cc304692940525432214081dda61c40817086154081323d11c1e0a239074080540501c7400408584303642a30495244051c40515405114050a41100405584113a405390bb38405364f533411284091c421164110a411074110040559d13588554f8554b405372373643235e2f33405314112d40529d14284321dc481c4321b43217d2f16432134050f4050bd120a4050940505d14034050123600c945924058d8b4fda44bc943b2193a23f3723836deb35c9431c742dc942920428c942123520e2a1d2201cdeb1bdeb171cb16c790fc940b1620ac94050850301900405424303642a304051c40515405114050a405074e57f4e57b4086c44f6b2186a46d5846c524313e4e53a408364082f408234081c408114080e408072330646d58404524082f4081c408114080746d5846c524083640824408234080746d5846c52408364082f4082b40824408234081c408194081140e59e275840e5740e531ca524a34b4e53f4f43b44f37d823644f310842f44f2523123c191c2301144f0f22f072325922e58dfe57dfe53cb64321742d923721f36d9235d92311c730d0429da91d1611ccb617081150180a40559c94584115741153c74524144f4104b4053bc743a40537d963640035405314112d40529c822840521d12204001dc6f1c4001b40017d95164560f4050bc740a40505c8203c170040559c945841153c74524144f4104b4113f4053bc743ad96364053140529c822840521d12204001dc6f1c4001b40017d9516400134560f4050bc740a4050940505c820340501c170041083da48283775d8b74c747322c724105dd8b5cc945b22b5a41059da45883753d8b524104bd8b4ada4494103bd8b3adfe36837314e429e1028837210fd204101ddfb1c4101b41017d8b164100f4100bd8b0a41005ccf03c3d00417824107c4147841077410644105c4175b4315842e4a0fc424053a410364103341030410204101f4101c41015410114000e4100a456044100041783e2e828377dda47c41079d8b78da4774175dda45cdfe58837538374bc944a4e943e0f428373b0fb3a41737e22364172dda42b41729da428417214171d2291c4171bc741941717da416c8b151c0144170fc790d4170bda40a41705cce03c450040883cdb82c947c837798377540571c74704086dc946c4085dc945c40f37c6f3640f2d40f29d5628469214081dd961c4051bc741940817c9a16c94151b6144080fc940d4080bc940a40805c9a03c3f0041059d845842b53d8d524144f4104be2d4a41447410434a83bd8a3ae243642b3142b29c822842b21d262042b1dde11c42b17d9516de21542b0f42b0bd5f0a42b05c8203e2c0041783e2b824187de2a7c41079dfb7841775e227440f65e1c6441061d8b604175de295cd925840f53c6f5240f4be0e4a40f43d324240f3bcaa3a40f35dfa3340f31ddf30dac2f1c62e40f29d032740f1d15e1c40f17ccd1540f13c8b12ddf112261040f0fd8f0ec3c0a40f05e28044307c4307b2227a4306c4306b2166a410674176346d58430524304a4303d4303a430364302f4102b430234301c430114300e4100841004e275843053e11524304bd344a46d43daf3d46d3b43037d793643031cd42f40e2de262b40e2943025d7923c491c4f217daf1146d0f40e0b417094170543001c6f0046d58430524304a430364302f4f32b430234301c430114090046d584304a430364302f4a92b430234301c4301140900430592225840943c48424143f4103b43037221364093540931cd33040929c482843225430214091dda71c40917cd31543213e25114320fc480a468054320146d59e27584304be1f4a431474314343037d6f3643031cd22f4002de242b40029c471c4f21741059e265842b53e25524144f4104bc6f4a4a843e1e424143f4103be233ae243642b31c6f3042b29c462842b2142b1d1471c42b17c6f15c460a42b0542b01d5f002245922358c6f5322052c6f4321542e233fe223b21f36c6f3120330c6f290fa28e2121caf1d15d1cc6f1708015dac1321e11dac0f0170ae2005dd40140883cdb824057dc947c4107941775cb658408534084bc9a4ac94424083bc943a40f37c6f3640f3540f31d5630c792840f25c8b2446921c79204081dc941cc941607f1440801c3f0021858408534084bc9a4a40843d1342c943d4083b4f137216364f1354f131d56304f12d4692941725417214081dc941c4081b40817c9a1540813c94114080bc3f0a40501c7400408584303642a304051c40515405114050a4110040559c94584144f4104b4053721a364f035405314112d40529c82284112540521d12204f01dc481c4f01b4f017d95164f0134560f4050bc740a4050940505c820340501c170046d5846c52408364082f408234081c408074085921858431574315346237e1f364623546231de0304622d469294081dda61c4081b40817cd0154080bc1e0a46d58430524304a4303d430364302f4ef2b430234301c40900430592165840953c48524143f4103be1f3640931c183040929c1828430214091dc1d1c4091b40917c181546213e1e114620f4090bc180a46209468054620140559c3f5841153c17524144f4104bc1e364053140529c382840521e1d204621dc181c4621b46217c321644e134620f4050bc1b0a40509c170740501c7400c945921b58c745321952d8b4fda44b21736c9431c942920228c94210f820e1c1d2151cdea1bdea171c516dea13c790fc940b15c0ac9409c940507f03c3f01214002475924358241532345222a4f2284b21c3b2133a22d3622731207292012811b210f7202251d21d1c1d71b1cf171c41609a0f1630b15b0a0890507e0301600cf77742459ce35840f5740f53d5b4e4714343637cc93643629c150ac6477ce35840c5340c43c414240b3b40c37cc83640c2940f2540f21e1411c410a4640540d83e1b824017de0c7c410794177540d5de0c5ccf75840d5340d4be1a4a40d3bd313a40f37c643640f3540f31e1930e162c4392140d1dc5d1c40d0fe180dc1f00 16 6 8 10 2 6) (i - 528) t
        else
          (dagLookupFast 0x82f24044deecef3ce76ccba73dc9a8e3c46f6a36a45b110d64967cdb275d892ac0125e27ad66d6224a8a2518b27365235a8adb42ab20f18fcac752539a39b074c4ce5cd62c87954409f2c4b90234a1035c6ecc2d291449091443f2618db0a29031800ab80015 0x40d83cca824017dcdf7cdfc7b2697a41079dff7741775e007340d65cdf64c966324e62cdf5c25e5840d5340d4bcdf4a40d43d3942e403a41737e36364173541931dee3043929da42040d1dcdf1c40d17cdf15cdf0ec1f0acdf0440d8243177431734016440d632526240d584315540d5140d4940d414053d40b36416304011c401154010a401074020040183c5d8241471d876f4106dd866b4015dc8d5cc5d5b2515acdf5840257e0855c74514144fd874dcbf49e0c41cbf394013726d3682b35401314022d40129cde2840121c97204101dd3e1c4101b41617db51643d0f4010bc8d0a40105cde03c110040d824026040d5140d4940d411064040d3940b364022442c204011c4010a4010740104dfc8241f71c5d49c5d41c5d39105384013726b3641f35c913340131c5d2f40121c9720c5d1f1021e42c1dc641c4181b4181743d0f4010bc980a40105c110040d59e01584335740d5340d43d3a424ee37ce4364f9354f9314392940d1dcdf1c40d17c4c0a40d82401804017f1fa7e4056f402604335540d514014d40d494014240d412644040b3640224433204011c4010a401074010440d5840b36433204011ce0158433574014f2334d4013f4ee3725536432354323143929401254ee2140d1dd721c40d17c4a0a2670740d0540101c8d0040559c94584144f4104bc743a40537233364323540531d12204321dcd31c4321b43217d95164050bc740a40d584054d4014540b36493244011c4010a4020040158402554114540139401364343340c1c4020a40200d3a5840257e0a554344f40247d12454023fc973d401372643643435e3f33401314022d401294331dc4b1c4321b43217434134010f4010bc020a4010940105401012630026958c8d571f955e054fc8d47265452683726636e0535c5d31c8d2dc5d29c5d2126220e3e1d2541ce3d1be3d17c750fc5d0b1660ac5d0501c0040583c9482c747c837718376d4055dc745cc944120940c8b334181dc6f1c4181b41817d95164560f4050bc740a40505c8203c1700436824e57f4367b436734366b4016040d5f43558419524313e4e53a40d3640d2f40d1c40d1140d0e40d0720006436824e57f4e57b40d6c4366be016a40d5c43558419524e53a40d3640d2f40d2040d1c40d0e40d8325f8243179dfe7743175dfe7340d65cbb64cf76324d6225e5843157dfe55cf751cf749cf74143137ce3364313541931dda304392940d1ddaa1c40d17cdd15c4a0a41782414784d4774106f427604d35b431584fe424013a4103641033410204101f4101c4000e4100a43d0441000e008241079d8778dd57741071db570dd56f25a6e41069da467dfe58482534824bc5d4a4e9434fe3bd383a41737e22364172de3c2b41729417214171d25c1c4171b41717c8a154170fc750d4170bd7d0a41705c450041659dbc58429534284f4284b41547400434003bdbb36400314002940021d3c204001ddba1c4001b400174000f4000bd630a40005dd20042a59e195842153e3a524144f4104b42a3be3a3adbd3642a3142a29c822842a21d3b2042b1dc851c42b1b42a17d95164530f42a0be3b0a42a05c8303e390041083e388241481d8b7f4147ddd57cdb57b25a7a82b75c747341469d8b6741065ded64e1663259624105dc795b41059d865882b53d87524144f4104bd874add5494103bd873adfe3682b314e429e132882b21104204101de371c4101b41017ded164100f4100bd870a41005cdc03c3d0040d83d5c824017dcbf7c41079dfd774177540d5dcbf5ccf75840d5340d43cc54240d3bd373a41737c64364172d41729da42843921c741940d0bcbf0a40d05cc503c1f00435824307b4307740b7340b6b4106746d6340c6040b5f4355840b5240b4a40b3d40b3a40b3640b2f4102b40b1c40b1140b0e4100841004435584305540b3640b1c40b1140c00ce45840c57d3e5540c4fcd34d4333f40b372553640c3540c3140c29c4b284332540b2140c1ddab1c40c17432134320fc4b0a464054330140b832568240c75d3e74c64732547240c65c4164c646324c6241461e235f4105de225be3658c6f51c6449c64414143fe233de2139ce33640c31c643040c29c412840b2140c1dcc81c40c17c641541013e23114d50fc410a464054100140d584054d4054540b364011c4010a40200dfc5840257e08554fc4f40247c74454023fca93d40137252364fc35401314022d401294022540121c97204fd1dc4b1c4f01b4f0174fc1343d0f4010bc980a401094010540101c110040183c5d8240275c8d74c8d732517241471d876f4106dd866bcdf58c74514144fd874dcbf49e0c414023fca93dcbf39cbb364013140129cbd2840121c97204101dc411c4101b41617db5164101343d0f4010bc8d0a4010940105cbd0340101c1100c968243a79cf75840d5340d4bc5d4240d3bc5d3a43b37c643640f3540f31c752843a25c8e2443921c752040d1dc931cc5d1640d01c1f00e015840d5340d4b40d43d3a4246537ce4364f1354f1314612d4392940d1dcdf1c40d0bc4c0ae01584615740147cad4546537e353646235462314612d4392940d1dd721c40d1b40d1740d0bc4a0ace45840c4fc184d40c47c18454613fe353640c3140c29c412840b2140c1dc141c40c1b40c17462134620f40c0bc410a46509464054610140559c9458c74524144f4104b4621dc181c4621b46217d9516462134560f4050bc740a40501c1700c4c5845c4f40247c17454023fc4a36401314012940121c2a204611dc411c4621b4621743c134610f4010bc020a40101c8d0024e58c884fc8d4724b45c8d3f06f3d24d36c5d31c5d29c5d2110220e341d24c1ce331be3317c8813c750fc5d0b1650ac5d09c5d05c1f0124a00c5d8326f82c8d7526c7426a7326172d87711db6fd866d25b6bc5d5d2505c24f5b2495a26e5826051d874f2584d2574920f411223925d36c5d31c5d2920828c5d2110120e291d2531cd861bdb0171d016c750fc5d0b1640ac5d0508a0301b004057dc947cc947b2407a41079da47741775e2e7340865c9464cdb6321b6223258408534084bc9a4a40843d1342c943d4083bc943a41737224364173541931d56304692941725da42441721da4204081dc941c40817c9a1540813c9411c3f0ac940740805c94044fb37daf364fb3541931d56304692941725417214081dc941c40817c9a1540813e3212c9411c3f0ac9407408052315840853c9a4a40843d1342c943d4083b40437d7936e3130469294172541721c9a15c3f0ac94074080523058408534084bc9a4ad1342c943d4083b4fa37daf364fa3541931d563041725417214081dc941c40813e3012c941122e58cdb53cdb4b2064acdb43100422463dcdb3be2b3722336dec35dec311ce30d0529e2e25e2e21cdb1d1401ccdb1708815cdb132451101a0a24407cdb05c940114d004057c40564408514084920548408410ff40408394303642a3041124429204051c40515405114050a405074050440583c9482837718376d4055dc745cc9449c944120440c94390fe38405372423641835c8b3340531c942f40521d1220c941f0f81e4181dc6f1c4181b41817d95164560f4050bc740a40505c8203c17004085922f584f957408534054f4084bc9a4a40843d13424f937222364f9354f931d56304692941725417214081dc941c40817c9a1540813c9411c3f0ac94074080540501c7400408824056443255408514054d4054a40849205484054240841237404303642a3041124432204051c40515405114050a4050740504 17 6 8 10 2 6) (i - 576) t
      else
        if Nat.blt i 672 then
          (dagLookupFast 0x868641e59ffbefb917aebbc255d4b2e4586eae35d619ec0c81d62e4afb71761eb4d95983ab8515228a1204d0e2419d143280673cae1bf98d6a4684c31e918330be0e5c4b2c4795630a78e4e56246b103807a9c3950194d8a78c46b41aa309ed83e44142c0028 0xd5b7fcf76f41259ce3584314f4314b47143cb8334361dcc91c43617c150a42c83e598241f7d50a69dfd675096542c5dd5b5841f5342c4342c3bcfa3a42c37e17364172d4172942c21e66195090bd4f0a43a05c3e00c747714d76e666fc7467cb85840253c8d524014b40143c95424013bc973a40137c5d3641735c8a3341731d862f40121c5d1f4171dc641c4171b41717e651643d0f4010bc8d0a40105c9503c110029d772576729e58c5c53c5c43c5c3b10c3ad523729036db22ddb229c5a2129c19c5c0b13a0ac5c050240041259ce45840e4f40e4b471434123b43637e643640d35dfc3343631c962f43629c962743621c961f4361dcca1c43617cec124360fc420a4360540183cba8240269c8d6740165c5d634015dc5d5bcb958c5d4940247c8d4542c1dc641c4101b4d71743d0f4010bc980a40105c110040d83e648242c7940d7540171d966f40d6d40d6540161c8d6040d5dcf73940f3540f314392940d1dd721c40d1740d13c5d1240d0fcba0e0230a40d05cba0440183dfc8240279c8d784027582b714016d40269c7467401654015d40137c5d3640121c5d1f40f1dc641c40f17c8a1643d0f4010be630a40105c1100c608329a82c9179c5c75c5d7129970c5c6dc5d6922767c5c65c5c5dd523728f36c5e2dc5e29c5a21cf71d2981cc5d1b29719c5c171b015c5c0f0930dc5c0b1390ac5c0502200412a9292a8417a141291e59904248240b7c4126c40d644125c417554d551464494123a27d3840a364172c4192840f204121c439164120e41204e6202e60824127dce47c424754246dc536c42465c96644245d40e57dbc5540e53dbc514244bd07494243be533940e37d7c364553140e2dd892c40e29dbc28e61244c421c531c42417c7d164240f42405e410342483e608241281e48804127dce37c43179d9277424754246d41269d5b684246540f57d925540f53d92514244bd064940f37d7b364553140f2dd922c40f29d92280211c42417c7c1640b7b4107740e734646b4125c424584124a40a364121c41283e548242c75c647341471dfb6f4106ddac6b41265c7b63292584144fe374d42c3fe173de48364123141229c5228412214101dd731c43b17410134100fc520a4120542c01c646fce35840c4b40c43c414240b3bc6433e142340c1dcc81c40c17417134170fc410a4640540b83ce48240c79c647840c7540c71c6f6f40c6d40c6542c6140b5dd573940c35c643340c31c642f40c29c642740c1dcc81c40c1740f1340f0fc410a4640543e584054d5003643f1c43f0a43f0744100e5f584415741f4f44147c744543f3728e364412d43f2943f21e5c2042c1de5e1c4321b432175060f43f0be5d0a43f05e5b00dc45841f4f41a47c744541a3fe5a3641b3141b2941b21c972042c1dc2b1c4621b4621741b0bdc10a41b0941b0541b01dc00042c8341f75c9174c8d7328d7241469d876741065c8a6342c5dc915cc755b28c5ae595841f4fc914d41447d8b45d5b3641f3142c2942c21cfa2042c1de141c4101b4101742c0f4100bd7a0a43a05c3e0040d83c9682e587c42c7940d7540171caa6f40d6d40d6540161c8d6040d5de5751e574110b4040f3540f314392940d1dc931c40d1740d13c5d1240d0fcba0ec1f0a40d05cba0441783d89824187d410794177541071d87704176d41069d8768c8b672266640f6540f5dd925840f5340f4bc5d4a40f4340f3bd233a40f37dac3640f31c8a30def2f40f2dc8a2c40f29def2740f2140f1dc8a1c40f0fc5d0d40f0bd600a40f05c3c0040559e565841153c74524144f4104b41147405434053bc743ad9636405314052940521d12204001dc6f1c4001b40017d95164560f4050bc740a40505c170041983dbc824187d410794177541671d8f6f40f6d40f6541661db560d8f5f2885e40f5dd925840f5340f4b40f43d434240f3bcba3a40f37dac3640f35dfa3340f31d8f3040f2940f25c8a24dfa2340f1d12b1c40f17c0e0a40f05cf20440f01c8a0043983c7d8243d7d42c794397543d71e286f4396de556443d61c76604395dc7c58439534394be5542cf23d4393bcba3a40f3540f31cf2284391dc781c43913c5d124390fcf20e2958329482d527dd527929178d527529074e29712256fcef6dcef65d526128b60cef5d29358d525328f52cef4bcef4310a42cef3b28a3adb1351d833db1311d12fcef2909b271681d1381cc5f17db11328912db10f2870e0200acef0528604e3677e41672805840b5340b4bc4f4a43543d573a40b37d773640b314172d4ff29e3620c4f1c4a517d570ee5404e52584094b40943c51424303b4091dd6e1c40917437135050fc510a4680527f58ce453ce44b1094ae4543e453bdae3713736ce431dbc2ddbc2928324e452101f1ce4317e450fe410be5305c6f6fd3e49e4439c6433e142340c1dcc81c40c17418134180fc410a464054357f4246f435584353a43536435204240e43559d78584355340e4f40e4be523e5033bc5036504315032142d0f2805927f58ce35721f55ce353ce34be4847e4643dad3713636ce331d922dd922901e1ce4217410774125f424584124a4123d40b3a40a3641024400204121c412114640e5025843055500365001c5001143f0a44200e5158442574424fcd34d42c3f5003727c36442354423144229e4f2842c25500214421de501c44217432134320fe4f0a5010542c01e4e00e4d5841e4fc184d41e4742c3fe4c3641e3141e29c412849f2141e1de4b1c41e1b41e17462134620f41e0bc2b0a4120949f0542c01e4a004128327d8242c75e4974c647327b7241471e236f4106ddac6b41265c4e64c7b6327a62e41584144fe234dce239e48364123141229c4e28412214101dd761c43b17410134100fc4e0a4120542c01c9100c6f4de143dce33640c3140c29c412840b2140c1de471c40c17410134100fc410a46405e2177ce267e465840b5340b4bc4d4a4354340b37d753640b314172d41729c642427822c4d1c4a51743583e4582e447c40b79e217740b7540b6d412694356540b61c64604355dd59491084840b37d753640b3140f2d40f2940b25c642443521d5720c4d1c4a5174350fd570e41783dbc824187d41079e23784177541071e2370dac6f21e6e40f6d40f65410614175dd925840f53c645240f4b40f43c244240f3b40f371483640f29c642740f1dd671c40f1740f0fdac0edac0dc240a40f0540f01c8a0043059daf5840953cd3524094fc6f4d4094b40943c18424143f4103bcb2364093140929c1828430214091dcaf1c4091740013de1114000fc180a4680540001c74004ff83dbc824187d4d579dac7740f7540f6d41069417654d561dd860dac5f2745e40f5dd925840f5340f4bc244a40f4340f3bd573a40f37d673640f3140f2ddac2cdac2bc241c40f1740f0fce10e40f0bd8f0a40f01d67004a583e43824647d46479e207746475d586c412694a56546461c7b604a55de425846453d584a4a543ce13d4a53bd573a46437d743640f2d40f2946425c64244a521ce120e418242c79e177841071dd46f42c61c916040f35dfa3340f31dac2f40f1dd731c40f13c8a1240f0fd8f0e2845928258281532534f21d4d2104b123432793f2773b27e3620a3111c2910728276211671d1351c08b17275132730f01d0a2720527101cca82c947b41079d8677d5c7340171c946fe1b6bd5c6340161c8d60c5d5f25f5840d5340d4bce04a40d43c9242c5d3d40d3bc5d3a41737256364173541931db0304392941725d862441721d862040d1dc5d1c40d17ce015c1f0ac5d0740d05c5d0440101 17 6 8 10 2 6) (i - 624) t
        else
          (dagLookupFast 0x88d4819d7a1e74966f946ad3645a60ce5a1b54d550134b144a43478b41983e4d3b0d378e3549320d2dd1261f1f9a1a5515150ca20716001c 0xe406f41237d573641835418314392942c25c912440d21c5d2040d1dc931c40d1740d13c5d1240d0fcb90ec1f0a40d05cb904c6177da46fc615f2aa5842c534124b41243d1042c613d4123bc5d3a4123727d364173541731412294171dd851c43b1741713d86124170fc8a0ec560ac610741205c750442c01c9100cdf6fcdf5f14d5ecf75840d5340d4bcb94a40d43d204240d3bcb93a40f37e363640f3540f31e6f304392940f25c8a2440f21c8a2040d1dcb91c40d17cb915c1f0a40d05cb90440101c8d00cdf6fcf75840d5340d4bcb942e6e3d40d3bcb93a41237d573640f3540f3142c25c912443921c752040d1dc931c40d13c5d1240d0fcb90e2a47726e6f2a958c6053c604bc6043110422ba3a2953728436df735db431cf0292b920c601d1411cc60172b80e02b0a2b70442459e45584d6574d6534714b4123fd533e4363bc963a43637cca364363143625c962443621c9620c421c4360fc960ee6b824127d424754246dd4b6ce6d5f4245dc965c42459e53584aa574aa534244b4aa37d8336455314aa25e00244aa21df320c591ce6d114240fc7d0e41201e59002a858cec53cec43cec3b10f3ae613728336df42ddf629d0921cdb0b12f0acec0502a00ce6824367d43675ced744366dcbe6c4365dc965c4c459e45584c4574c453df5524714b4c43fd893e4383bdf33a43637cca3643631ced2fc421c4360fc960e40d01cb900ce6824367d43675cbe6cc695f4365dc965c42459e45584c4574c4534123fd533e4713bc7d3a43637cca3643625c962443621c96202a75829a5320c4b11d4310e422b53b29437282361df351d43109d292b42116e1d13f1c08e172b3122b20f0290a2b105c8b6742c59d525840f47c8a4540f43c8a4142c3bc753942c1dd521c40f1b40f17c8a1542c0fe6c0d40f0bd4f0a43a05c3e0043f1f40c1c4020aca93d4611dc411c4621b4621745c1343d0f4010bc980a401012ae0040159c5d58c8d521ff504184fc8a4d4184bdd6494013bc8d3ac5d392ad38c5d274181dc641c4181b41817dd61643d0f4010bc8d0a40105c9503c11002606720b412af332ac2bd521d2811cdb31bdb317c750fc5d0b13e0ac5d05028004127f4e5774125f4245840a3643124400204121c412114390e4120728e0642c00e697f25e7742459280584e5574e3534714b2aa3a43637d813643631cf720c571ccf70e41259e52584374f5054b4a34344f1d1301c44f17c580ae605927f58df057df053d084be6b3b16c3713d36ce6312a824ce6210271cce60f2a9592a7582a25729e5325d4f22d4d2114b124432933727e361de351d23109c2916b1d13c1c08c170260ae418242c79e597341071e386f42c61c9160e595fe485842c534124b41243d4a424123bcba3a41237e54364173541731412294171dd801c43b1741713d86124170fd8f0ec560a41205e6a0442c0141283e418242c7ddfc7b41071dff6f4176dd896b41265c7d63c615ce695842c534124b41243d49424123729236417354173141229c61204171dd7f1c43b17c550adfc8240269c7467c5d4140137cb8364022dc8d2b40129c5d2740121c5d1f42c1dc641c40f1b40f1743d0f4010bc980a40105c110041283e488243171dfe6f4316dd926b41265c7c63e6958d5b514314fdfe4d41237e48364313543131412294311dd7e1c43b17c540ad89824107941671db570e166f2596e41669db568c8a6725a66d925840f5340f4b40f43c5d4240f3bd233a40f37dac3640f35c8a3440f3140f2d40f29c8a2840f2140f1dd5d1c40f0f40f0be680a40f05c7503c0e00c7d8243d71c796fc7c58439534394bc77424393bc5d3a41237c7b3640f3540f314391dc781cc751643913c5d124390fc750e43901e6700e62832a582c91752a373d87691db67d86652a163c615d2a05b2a45829d49d8747258452a236c9131c6129c612110d20d521d2911cd861bd8617c610fd860b13b0ac5b0502500 16 6 8 10 2 6) (i - 672) t)
def s12Data : Nat → Nat × Nat := fun i =>
  if Nat.blt i 320 then
    if Nat.blt i 128 then
      if Nat.blt i 64 then
        decodeNode 10 22 0x9400f4ca03e33c0f40c42e6360cd8d4333260e0098386340cd8d0363320cd8d03400d0cc0c02e6400bd8d0303300bc0342e0080b403c01c390080782ac3800a4cc02c3809e4b0026370098cc0262008d89c02c3808588402c3807a4b01e62000a4f01c33700b0e01793205e4b01762005ccd4023330099001334004cc9c0231f0099000b34002cc500c0080340d00c01002cc6c026400200f00831500b0e00392c00d8800303100cc500200800407c00 (i - 0)
      else
        decodeNode 10 22 0x3321fd9002d6200b59007c33e0b5900786401e4c50783320b40f0760420b41042dc381b64b06d6201b4c506d0321b40206e0261b41002d6401a81006a0350b590065040195900660081940c82d02a0b59005d0401759005e63417c0c05e0081740982d03c16e5305334c14d9005703015cd0053940150d005403c14c0242d6420b80f0506410ba4c84b33212ccc04c03212d9002e640124cf82e64011ccc82e0281140f42e6401058d0423301040c82e (i - 64)
    else
      if Nat.blt i 192 then
        decodeNode 10 22 0xc382e64c8b96372e58ccb99302e98d4ba0322e4cd4a0333282508b631f281900b13402c40d0b20102c4c6ca003c2bcc54a03142824f0ac037280070aa0332824c0a801f28006ca063028cc90a434028c04ca004028403ca000827c09801f442430e09092c24190490620240c5098332240108900402500209403224007890c382440209001b007d102d0102370e02d92c0b59082d6410b70e07f01021e4b0869321ff0e08292c20c0408292c1fd8807f (i - 128)
      else
        if Nat.blt i 256 then
          decodeNode 10 22 0x92c3fe4c8f86373e1880fc6333e1880f80083e40c8f833527cccc9f9423d4c7c9f6403a8d00ea6403b58d0f00303b4cd0ee00c3b4c50ea3143ac040ea31b27d900e703c39cc549fc3838d880e303138cc509f03727c0cc9f01f27c100dd00837406c9f01327d900d704035d900d800835c03c9f641330d08cc33e330ca8cc340344c98cc31e331900cd340334c68cc00927f0e4a0c382818dca06332800c0c6621281880a093c3058d4c103c304cdca0 (i - 192)
        else
          decodeNode 10 22 0xc3849a4cd26c384f64b1266374998cd2662749988526c384da4b1366204980dd2603349b0e12f92c4bf0e1300084bc0c52602749a4f12b92c4ac07d2601b49803d2664049c025263140070e11f92c47d9051f62047c0a91f01e47c0cc01f4444a4b1126414498811233e4481091202a448079120094499051333e44c021120270070e49f01e43f0e09f63727d8cc9f03042d8849fc384200950862027e4b10693c4098d50200840c0f10233727f0e0f8 (i - 256)
  else
    if Nat.blt i 512 then
      if Nat.blt i 384 then
        decodeNode 10 22 0x3365eccd57b6265f00997c3345ec0317a3145c4d01720405c80d1723405cccd1740305cc021720125c4c6c0100c5bfd11430185b7d116cc3850c0c16a0105a64b54392c50e4f16533c5959094364150e4c95c92c5700916001057d8855c620570cc95c64050d8f9436405658c94362055d8a9436405558994304250c0f543c385364b54d92c5358814d01e5340f14364052c0c94302a50e4b14662051d9014602650d9014400e50cc5401c3949803940 (i - 320)
      else
        if Nat.blt i 448 then
          decodeNode 10 22 0x3415c70e1bbc386f64b1bb6206ecd01716406e0d01b83355c5901b13406c5901b23346cc031b23146c4cc97103c6be531a364c68d901ac64068e501a96406a40f1a3640690d01a4334694cd1a400c68cc55716425e80f1a06415ea4c99b33266c0c99b03166d9017a03d5e9901980325ea5019533c6540c57a6366358d58d326640099906346358d18e00d6340c17a33062e5018a0255e8101880195e99018600e5e99018133c6058d1823306040357a (i - 384)
        else
          decodeNode 10 22 0x93c7f80f1fe342784d05e1c387de4b1fa9327dd881f70327dcd01e132a7840f1f494c7c9931f23157870f9e29307bd909e203c7b5905e293279ccc9e79307a40c9e703179d901e20287940f5e294078c0c5e2314784c9c01f4475b0e1d693c7700f1dc94275a4c9d692c759881d6341758095d631f007d117101c74f0e17192c5c5909716415c70e1c501c7364b1cc9327170e1c892c724071c892c715881c50327159017162a5c58a5713425c5901c0 (i - 448)
    else
      if Nat.blt i 576 then
        decodeNode 10 22 0x92d8d58923e01d8e4cc23a3188ec0723a0118e64b23592c8d8022360268d64ca130108cf0e62e0298bc0762f0118bf0e22e92c84e4f22b03c8ad8de136208a58ce1362784c0722662184f0e61ec3887b0e22192c8864ca1e92c8780761e62084c0ce13c388524b21a9328530e21892c8530e2166208500221403284ccd401c3883a4b20e641838caa0e333007d11e1c3e7864b1e1930825909e16417870e20292c8164ca026208080ca026407864b200 (i - 512)
      else
        if Nat.blt i 640 then
          decodeNode 10 22 0xc389fe4b271f449ea4b27c93c9e8cf27a0379c40a2780339c409e7101f9c41027401b9c403e710099c588001f449270e24992c9b64fa4992c9ae4f649c3898a4b66201199e4b26233598a4b26300898c09a6293c9264c649f4497b0e25e92c9258825c63d9270f25933c9658d649631927d125492c9564f2546209264b25293c9440fa4903d9270e24a92c9298824a3359280224a03c924cdc01c3984c0d64401d91004644c3884e4b24293384f0e235 (i - 576)
        else
          decodeNode 10 22 0xcab7026adc06ab700eadf0e401033ac409eb101eac406eb100fac70e001629ab0022ae030ab4ca6ac9330040caaac39a9c0aaa8c38a9e4b001f44a830e2a093da824b2a033da800f6a06370070e29c941a70c769c633007d1297642a5d8829731da5d89c01f45a1bd1286c38a1b0e292942a1a4fa86932a1a4b28e93ca300f28c042a180ca8601ea181028801aa1803a866210070e67102aa0f0e2719339c70e67f (i - 640)
def s12Tags := dagTraceTags s12Mask 156 (dagTagBases s12StockWords 0xff8111a3bb0d4c625b818a4dcd9d79d847c48dae0600d5c3481694b7a5369fd698f9e886b16f6a80508c102441329f20445ca02a43948cba2470b782e73ec40b2c9209dbaa11ad4b06a23015b0f4e63c5bdfbc81cd57dedfefdfdd8f5eed63f7c6b 0xf46d486b0239f42391b6b061c8af5720c5c41dbd72aa0c025e8141fff8322fb13bbca086f16f7c7ced79bfc251fa716cbffd91ec8f3da8b3ef38b9eac31bee379ca51ec89edd97d91ea88336f2f43c49a0aac0068bdd24d17307cc040ce523f7c03 156) 10 s12Data
def s12States := dagTrace s12Mask s12StockWords 10 s12Data
def s12Active : Nat → Nat := fun i => unpack 0x1fffffffffb7fffefffffffffffffffffe3ffffffffffef8bbfffbffbffdffffdb32fffffdbfddee6fff7f7efbfdfff93db6415fb5d94fb7dffd96dbec775b4fffffbff6f169efbbe9b4fa7ffdd3c824d7ffffeefff7ff7ff6c22d36d36fb7fb6db6fa4bf8faec36127fc6040dbe412c069300007a0024c06fb6c93dffffe3ffffff81ffffffffffffdffffbffffbffbfffedfffffffffffdfffffff7f7ffbffedf67bb6fa5b66d44d25964926966f7dbbcfeeb6e92d9ffdfefffffefb61fec241be3b697fdfffbfda7df6bfeffddfffffcffdb2cb2db4ffc9fdfbedf6db6dbeffef927f2fb7d97f96682ed7cf6ff269ae172caedb7ffffefffffeddfcb6fb7fb64b7fffdbedb 3 i
def s12Check := dagGuidedNode s12Mask s12Goal 699 s12Chart s12Cuts s12States s12Links s12Active s12Sample s12Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Roots : dagCheckRoots s12Mask s12Goal s12Chart (dagKnownCloses s12Goal s12Cuts) s12Witnesses (dagRef 699 s12States #[] (dagActualLinks s12Links) 0) s12StockWords 10 = true := by decide +kernel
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
theorem s12Block688 : treeBlock 688 11 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Blocks : treeBlock 0 699 s12Check = true := (@treeBlock_merge 0 352 347 s12Check (@treeBlock_merge 0 176 176 s12Check (@treeBlock_merge 0 80 96 s12Check (@treeBlock_merge 0 32 48 s12Check (@treeBlock_merge 0 16 16 s12Check s12Block0 s12Block16) (@treeBlock_merge 32 16 32 s12Check s12Block32 (@treeBlock_merge 48 16 16 s12Check s12Block48 s12Block64))) (@treeBlock_merge 80 48 48 s12Check (@treeBlock_merge 80 16 32 s12Check s12Block80 (@treeBlock_merge 96 16 16 s12Check s12Block96 s12Block112)) (@treeBlock_merge 128 16 32 s12Check s12Block128 (@treeBlock_merge 144 16 16 s12Check s12Block144 s12Block160)))) (@treeBlock_merge 176 80 96 s12Check (@treeBlock_merge 176 32 48 s12Check (@treeBlock_merge 176 16 16 s12Check s12Block176 s12Block192) (@treeBlock_merge 208 16 32 s12Check s12Block208 (@treeBlock_merge 224 16 16 s12Check s12Block224 s12Block240))) (@treeBlock_merge 256 48 48 s12Check (@treeBlock_merge 256 16 32 s12Check s12Block256 (@treeBlock_merge 272 16 16 s12Check s12Block272 s12Block288)) (@treeBlock_merge 304 16 32 s12Check s12Block304 (@treeBlock_merge 320 16 16 s12Check s12Block320 s12Block336))))) (@treeBlock_merge 352 176 171 s12Check (@treeBlock_merge 352 80 96 s12Check (@treeBlock_merge 352 32 48 s12Check (@treeBlock_merge 352 16 16 s12Check s12Block352 s12Block368) (@treeBlock_merge 384 16 32 s12Check s12Block384 (@treeBlock_merge 400 16 16 s12Check s12Block400 s12Block416))) (@treeBlock_merge 432 48 48 s12Check (@treeBlock_merge 432 16 32 s12Check s12Block432 (@treeBlock_merge 448 16 16 s12Check s12Block448 s12Block464)) (@treeBlock_merge 480 16 32 s12Check s12Block480 (@treeBlock_merge 496 16 16 s12Check s12Block496 s12Block512)))) (@treeBlock_merge 528 80 91 s12Check (@treeBlock_merge 528 32 48 s12Check (@treeBlock_merge 528 16 16 s12Check s12Block528 s12Block544) (@treeBlock_merge 560 16 32 s12Check s12Block560 (@treeBlock_merge 576 16 16 s12Check s12Block576 s12Block592))) (@treeBlock_merge 608 48 43 s12Check (@treeBlock_merge 608 16 32 s12Check s12Block608 (@treeBlock_merge 624 16 16 s12Check s12Block624 s12Block640)) (@treeBlock_merge 656 16 27 s12Check s12Block656 (@treeBlock_merge 672 16 11 s12Check s12Block672 s12Block688))))))
theorem s12Known : Known s12Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s11Stock) s8Stock) s4Stock)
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
def s13Witnesses := unpackWitnesses s13StockWords [10772, 268302, 526336, 789518, 1050644, 1315882]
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

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3074326866742493168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  intro t h
  let raw : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
  let goal : BitVec 64 := 0x2aaa33ff2fa03ff0
  have root : Lower (fullMask 64) (raw.map BitVec.toNat) goal.toNat 12 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s13Stock
  have size := hcsLower (n := 6) raw goal 12 _ (by decide +kernel) (by decide +kernel) root t h
  exact size

open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.not, [0]⟩, ⟨.and, [6, 4]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [2, 5]⟩, ⟨.or, [3, 9]⟩, ⟨.not, [4]⟩, ⟨.or, [11, 2]⟩, ⟨.and, [8, 12]⟩, ⟨.or, [7, 13]⟩, ⟨.and, [14, 9]⟩, ⟨.not, [15]⟩, ⟨.and, [16, 10]⟩], 17⟩
end PEqualNP.Outside.V_meta_127330__k12_aux

open PEqualNP.Outside.V_meta_127330__k12_aux in
theorem PEqualNP.Outside.V_meta_127330__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3074326866742493168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (3074326866742493168 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  exact ⟨⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩, lower⟩
