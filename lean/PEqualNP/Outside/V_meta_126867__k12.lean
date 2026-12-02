import PEqualNP.Defs

-- SPDX-License-Identifier: Apache-2.0
-- Generic checker adapted from public proof V_meta_125790__k9 in pequalnp-proofs.
-- Instance data and circuit generated independently.

namespace PEqualNP.Outside.V_meta_126867__k12_aux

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
def sGoal : Nat := 0xdd11dd11cc0fcccc

def s0Mask : Nat := 0x5000500050005
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [1, 4, 5]
def s0Fact : Nat × List Nat × Nat × Nat := (s0Mask, s0StockWords, 5, s0Goal)
def s0Witnesses := unpackWitnesses s0StockWords [1024, 270336, 525346]
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s0Sample : Nat × Nat := (0x6022100002422100882000010006032010882432, 9)
def s0Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x20c9208a00022c92020 0x0 0x0 2 1 (fun i t =>
  (dagLookupFast 0xd1 0x1b8ba4521d0007 4 3 5 2 2 3) (i - 0) t)
def s0Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s0Tags := dagTraceTags s0Mask 9 (dagTagBases s0StockWords 0x692aa4b 0x59c0b67 9) 4 s0Data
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

def s1Mask : Nat := 0x50005000500050
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [1, 4, 5]
def s1Fact : Nat × List Nat × Nat × Nat := (s1Mask, s1StockWords, 5, s1Goal)
def s1Witnesses := unpackWitnesses s1StockWords [3076, 265238, 527398]
def s1Cuts : List (Nat × List Nat × Nat × Nat) := []
def s1Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s1Sample : Nat × Nat := (0x68261a0584814030106836120986814030980c16, 9)
def s1Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x12498609a41062986124 0x0 0x0 2 1 (fun i t =>
  (dagLookupFast 0xd1 0x1b8ba4520d0007 4 3 5 2 2 3) (i - 0) t)
def s1Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s1Tags := dagTraceTags s1Mask 9 (dagTagBases s1StockWords 0x7732823 0x469ab9b 9) 4 s1Data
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

def s2Mask : Nat := 0x55000000550000
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [1, 2, 5]
def s2Fact : Nat × List Nat × Nat × Nat := (s2Mask, s2StockWords, 5, s2Goal)
def s2Witnesses := unpackWitnesses s2StockWords [24626, 270356, 533554]
def s2Cuts : List (Nat × List Nat × Nat × Nat) := []
def s2Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s2Sample : Nat × Nat := (0x68321a05860141a0d86032080506814090c82416, 9)
def s2Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x534c922c92534 0xdb0510db4512 0x0 1 1 (fun i t =>
  (dagLookupFast 0xd1 0x7cba8e4a4007 4 3 5 1 2 3) (i - 0) t)
def s2Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s2Tags := dagTraceTags s2Mask 9 (dagTagBases s2StockWords 0x7d34803 0x4c9dbb3 9) 4 s2Data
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

def s3Mask : Nat := 0x55005500550055
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [1, 2, 4, 5]
def s3Fact : Nat × List Nat × Nat × Nat := (s3Mask, s3StockWords, 8, s3Goal)
def s3Witnesses := unpackWitnesses s3StockWords [1024, 270356, 527382, 787490]
def s3Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s1Fact, s2Fact]
def s3Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s3Sample : Nat × Nat := (0x1a09860161205868321a0586036180884836120884014080104000090500c14010584814030886014120102422010000422100886032090c848261a0506836030980c04080002014090580c16, 34)
def s3Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x3d86020498602010209860586010101058630105863986020398612018a01060020c9208a01064586010001058615860103c92020258601035860104c92020 0x5820305928b0592cb0d82010da0510982010582024db0510586124882010510020986592510002510006c92586db4510 0x7ba43c1d6e31c50bb0d165107708858aa130a14c843110080200 5 4 (fun i t =>
  (dagLookupFast 0xe06bf1a6c9688496eb6074ca34c1cc02d001 0x5cd97345c7188d5c298874d5ba544d4514ee3310c54d056b652c18205c7c51e427108d422908842139b6dac14295e87b1fd673a8d4c2f40a4c25305420531de87379a4c4d30fd429301ce016b7e6db7344ab52a9e49349c4a2f30ae09d11de27379a445d213443f70a5415101ca014b7dadb62c8096021400720042df5b6d4d10b144b50a9d271017422f18a4d613564539146430913e42e92b640c1028408109c42df436ced10b1cab1125428731cc85900fc62908112dc4360ed30b10ab3125c28431c085b00f0628101020000f 12 5 7 5 2 5) (i - 0) t)
def s3Data : Nat → Nat × Nat := fun i =>
  decodeNode 4 16 0x24a92d192c162a1620132a131a131410091008100f0 (i - 0)
def s3Tags := dagTraceTags s3Mask 34 (dagTagBases s3StockWords 0xffd16370378a146ceb985a07c4003a7233 0x978097d81f53d06c7ed6f607dffe0a5f63 34) 7 s3Data
def s3States := dagTrace s3Mask s3StockWords 7 s3Data
def s3Active : Nat → Nat := fun i => unpack 0x13fff5fff 3 i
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

def s4Mask : Nat := 0x505000005050000
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [1, 3, 5]
def s4Fact : Nat × List Nat × Nat × Nat := (s4Mask, s4StockWords, 6, s4Goal)
def s4Witnesses := unpackWitnesses s4StockWords [13336, 270360, 533554]
def s4Cuts : List (Nat × List Nat × Nat × Nat) := []
def s4Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s4Sample : Nat × Nat := (0x1c0c860180d0c824181d0c870180d0606032090c82018, 10)
def s4Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x2cb061a161acb00cb061a1cb061a1610cba2610cba3c92638 0x0 0x0 3 1 (fun i t =>
  (dagLookupFast 0x13381b4c3801 0x771aa601dc6a9806f1aa6017d1f19b65d534bd6b129094150108007 9 4 5 3 2 4) (i - 0) t)
def s4Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 12 0xc4162901100e (i - 0)
def s4Tags := dagTraceTags s4Mask 10 (dagTagBases s4StockWords 0x334ae0ea 0x2a6566a6 10) 5 s4Data
def s4States := dagTrace s4Mask s4StockWords 5 s4Data
def s4Active : Nat → Nat := fun i => unpack 0x0 1 i
def s4Check := dagGuidedNode s4Mask s4Goal 4 s4Chart s4Cuts s4States s4Links s4Active s4Sample s4Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Roots : dagCheckRoots s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) s4Witnesses (dagRef 4 s4States #[] (dagActualLinks s4Links) 0) s4StockWords 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block0 : treeBlock 0 4 s4Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Blocks : treeBlock 0 4 s4Check = true := s4Block0
theorem s4Known : Known s4Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4StockWords s4Goal 6 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s4Known _ s4Roots s4Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s4StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s5Mask : Nat := 0x55550000
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [1, 2, 3]
def s5Fact : Nat × List Nat × Nat × Nat := (s5Mask, s5StockWords, 4, s5Goal)
def s5Witnesses := unpackWitnesses s5StockWords [13336, 270356, 532504]
def s5Cuts : List (Nat × List Nat × Nat × Nat) := []
def s5Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s5Sample : Nat × Nat := (0xd07034160f07034180806020140f0582416, 8)
def s5Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x0 0x0 0x0 1 1 (fun i t =>
  (dagLookupFast 0x9 0x7 2 1 3 1 2 1) (i - 0) t)
def s5Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s5Tags := dagTraceTags s5Mask 8 (dagTagBases s5StockWords 0xf222f3 0xb8e743 8) 3 s5Data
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

def s6Mask : Nat := 0x5555000055550000
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [1, 2, 3, 5]
def s6Fact : Nat × List Nat × Nat × Nat := (s6Mask, s6StockWords, 8, s6Goal)
def s6Witnesses := unpackWitnesses s6StockWords [13336, 270356, 532504, 795698]
def s6Cuts : List (Nat × List Nat × Nat × Nat) := [s4Fact, s2Fact, s5Fact]
def s6Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s6Sample : Nat × Nat := (0x7c321e0d874161c0c868320f0d824181f05870361a07060160f0c83c180f05034361a05860140d07034161d0d868141c07070181d0c8781c180c87c361a0d83c160d0603c1c090c82014080602416, 35)
def s6Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x534c92159e6102cb071e171ecb01cb071e461059e059e610161059e071ecb00cb071e261059e361059e4c92534 0x590638592cb0db051051061a71e59271a592db4510 0x6b8d16c4342d92940608080 4 3 (fun i t =>
  (dagLookupFast 0xa0f29a1bbf4786bb9599ed2b23240d801 0x31546988c56db30d1114884f1b72d1c5ab8bdc52e15b6fe36eda2cb5652b0bd8524adb3899248530cdb3890a49b8ed935bc2b552a48463899b549f447b15209480ea01a6c9a464530df96c9b5e1a26c604b02160e887102680f400e8017b094e4a3230927cb3641a20b10488b7ddb28d7558925450ec7343481329b92db36a2acc92e28483819ac09840410000f 11 4 7 4 2 4) (i - 0) t)
def s6Data : Nat → Nat × Nat := fun i =>
  decodeNode 3 15 0x125a64b0b10192ccc418ca8b10431e201240208078 (i - 0)
def s6Tags := dagTraceTags s6Mask 35 (dagTagBases s6StockWords 0xf9e19ff01eb3cef5c3357422e8538f38979 0xdc921171004908d0c9979ff2eafed998bc9 35) 7 s6Data
def s6States := dagTrace s6Mask s6StockWords 7 s6Data
def s6Active : Nat → Nat := fun i => unpack 0x1fb3735db 3 i
def s6Check := dagGuidedNode s6Mask s6Goal 11 s6Chart s6Cuts s6States s6Links s6Active s6Sample s6Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Roots : dagCheckRoots s6Mask s6Goal s6Chart (dagKnownCloses s6Goal s6Cuts) s6Witnesses (dagRef 11 s6States #[] (dagActualLinks s6Links) 0) s6StockWords 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Block0 : treeBlock 0 11 s6Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Blocks : treeBlock 0 11 s6Check = true := s6Block0
theorem s6Known : Known s6Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s5Stock) s2Stock) s4Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6StockWords s6Goal 8 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s6Known _ s6Roots s6Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s6StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s7Mask : Nat := 0x50500000505
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [1, 3, 5]
def s7Fact : Nat × List Nat × Nat × Nat := (s7Mask, s7StockWords, 5, s7Goal)
def s7Witnesses := unpackWitnesses s7StockWords [1024, 283682, 525346]
def s7Cuts : List (Nat × List Nat × Nat × Nat) := []
def s7Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s7Sample : Nat × Nat := (0x5022050885422140201408100880422, 7)
def s7Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x20882288a0202882020 0x0 0x0 2 1 (fun i t =>
  (dagLookupFast 0xd1 0x1b8b64520d0007 4 3 5 2 2 3) (i - 0) t)
def s7Data : Nat → Nat × Nat := fun i =>
  decodeNode 1 4 0xe (i - 0)
def s7Tags := dagTraceTags s7Mask 7 (dagTagBases s7StockWords 0x16be35 0x1cc673 7) 4 s7Data
def s7States := dagTrace s7Mask s7StockWords 4 s7Data
def s7Active : Nat → Nat := fun i => unpack 0x0 1 i
def s7Check := dagGuidedNode s7Mask s7Goal 1 s7Chart s7Cuts s7States s7Links s7Active s7Sample s7Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Roots : dagCheckRoots s7Mask s7Goal s7Chart (dagKnownCloses s7Goal s7Cuts) s7Witnesses (dagRef 1 s7States #[] (dagActualLinks s7Links) 0) s7StockWords 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Block0 : treeBlock 0 1 s7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Blocks : treeBlock 0 1 s7Check = true := s7Block0
theorem s7Known : Known s7Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7StockWords s7Goal 5 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s7Known _ s7Roots s7Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s7StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s8Mask : Nat := 0x505050505050505
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [1, 3, 4, 5]
def s8Fact : Nat × List Nat × Nat × Nat := (s8Mask, s8StockWords, 8, s8Goal)
def s8Witnesses := unpackWitnesses s8StockWords [1024, 270360, 532480, 787490]
def s8Cuts : List (Nat × List Nat × Nat × Nat) := [s4Fact, s7Fact, s0Fact]
def s8Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s8Sample : Nat × Nat := (0x7422140c85022100c83408180601432050886022090602008010c820321406054321008850081c0c814180908840000d0c814081508804001c06004221d0c83418180c82000080602432, 33)
def s8Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x18a061a1020c8228a061a161088a36108aa08aa61006108a808a061a161a8a00020c92061a8a016108aa26108aa3c920204c92020 0x610030610020610012 0x2d541 4 2 (fun i t =>
  (dagLookupFast 0xab33623b4527ecf85a53045e2bc170ac24908c4eb1492442a00c801 0x5d35145550561f58713924c29108441311f1e7129b5c4d28bc22950954157584ef51395cd86a3480169f4a716371ed94ad52a500b04295b845613c544d86ab468111f167948a0a2118044d948a1021180131048a10f051c55611c645145c45270392442910050992d84f391ca0af901c40012d8471914246f913a407d01c40690124ad90954cdf0b648b51a5448700d042900924dc8b620b46250c8470a0824181020000f 11 4 7 5 2 4) (i - 0) t)
def s8Data : Nat → Nat × Nat := fun i =>
  decodeNode 4 16 0x92d192c132b192cf3141329d02b1334762083149034801e702710365013100913142008100f0 (i - 0)
def s8Tags := dagTraceTags s8Mask 33 (dagTagBases s8StockWords 0xf487c95446742a2ffac1b9d6116a46f71 0xf39b5534ab2f322ec31928925e736aa69 33) 7 s8Data
def s8States := dagTrace s8Mask s8StockWords 7 s8Data
def s8Active : Nat → Nat := fun i => unpack 0x1edb65200365f6d 3 i
def s8Check := dagGuidedNode s8Mask s8Goal 19 s8Chart s8Cuts s8States s8Links s8Active s8Sample s8Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Roots : dagCheckRoots s8Mask s8Goal s8Chart (dagKnownCloses s8Goal s8Cuts) s8Witnesses (dagRef 19 s8States #[] (dagActualLinks s8Links) 0) s8StockWords 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Block0 : treeBlock 0 16 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Block16 : treeBlock 16 3 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Blocks : treeBlock 0 19 s8Check = true := (@treeBlock_merge 0 16 3 s8Check s8Block0 s8Block16)
theorem s8Known : Known s8Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s0Stock) s7Stock) s4Stock)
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

def s9Mask : Nat := 0x5555555555555555
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [1, 2, 3, 4, 5]
def s9Fact : Nat × List Nat × Nat × Nat := (s9Mask, s9StockWords, 11, s9Goal)
def s9Witnesses := unpackWitnesses s9StockWords [1024, 270356, 532504, 789526, 1049634]
def s9Cuts : List (Nat × List Nat × Nat × Nat) := [s3Fact, s6Fact, s8Fact]
def s9Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s9Sample : Nat × Nat := (0x180985832150305016100d8340408070200c1d098680c180305c1c150605414120604808100301c18030d8700c1a010581815070501410060741c1d0605c32170303c080d09824360302058140d0881c32050d8780c100702022050c80404100981c141e0606822140c850260106040080f08874221c0205c161602078141c0505036100c81426140105000120705c22050101414160d87c2610010141c120303c26070d81400070880432010987c1c1a0601c04120585804080c85416120d87c321d05804080d02048220303060221f0581c081807020161a0987036140880414180d860181609840160f03014220d0d824140f0c834321c0c81c26030503414100504814120103c180503054361a0c8681c1e0d83c1409060200405058500c140705432180585c360f0d86014140601418160706816100005426070701c160d07068141c070580c1d0d85008090880400100882008120980c040d058701801058781c1a0d80c22180c85c26150887432050207c36070300422090c80c260f05834180f0702000080602014030582416, 178)
def s9Links : Nat → Nat → Option (Nat × Nat) :=
  dagUnpackGuides 0x121058e361058e1020982161058e201058e22105861210586458e210102059225920202d920204d82020358e0103d820204982020258688a358688a558e010458e0104d8658e401058e261059a361059a2210d8e421058e521058e359e6100524c9218aa71039860100010d862d8e01049860101010d863d8e0102d8601000069821d860102d86120301058e39860203d861201d8e0100d8e01046108aa052011038a071e59820205d920202020d861020d8620209822020d920020d862d86020112098600209861020c92002059235920201020d921020c860020d920586c92261058e28a071e0510d863d865104d926381710cba2710cba361098e08a0106258e0100db471e058e2100cb471e321058e4d920204c86020221058e4d8602028a070e28a030e0120986060e5923d860105d86020698602059861205c86020459202018a071e061059e36108aa030e8a05d860104c922284c925305c922284c92220499202018a031e08a031e18a031a18a0112061a11008a011208a030e3c92020398612018a030e110659a08a071e6586010561059e3d860205010586259e610158e010058e010271e8a04c9252459860204d86010159e6101020986498602049861203d920200020c92071e8a005860102010586171e8a0161059e131a8a0130e8a0059e610261059e4c920205c920206c9202010105864010586301058615860100010586361059e461059e2586010458601035860105586010 0x586130328610d8201258203c59063c582038caadb45928b4592cb458613401053458612c58613c59e73c01053c58202cd9259e5828b05828aa5868a45869a4d82020c925b45b4510d861245820345928a051002088201071e5b45828a45828a05820305928b0592cb0d82010582028610020d86120d86102d9251051002870e59271a5929a0010586124da051098201058202471e592582020c82010586020da4510986010710034d8259270659298259251000251003a51001e1065bed8659e98659e61000251002e51000e71e586710030306592d86592d9258671a5866100346105340028ae01051e610024c9259ed9000271002471000ec9258670a00271000661000651001a98659251000a710012db0510710020710002db4510 0x2a81bb06bc07541c58381078a99159e282940132031405f00d9017c07140972dc515b206500cc81c5037c0ef80960ab20aac14f052eabbb0e520cf419e42d609782eec95786af1a5e18a405e8123157a9170940424581a6036dfed83ba23b22b680ada85b6b607aa48549ea91f74036851d879612aa02c4397b8b06e60b0782a88537036c02f815f02003bb2474470194582c8ad1141d60dd7025e155851db1801e5c04b98400cbe5c5cbac402a8ad40a2c965808a01140726044c50984d215a60548887ac5102a014ac2678e4e0f2c50003459ecd158004b01549c860a9804c076580c00594043c064802b147610ec14b853b142c0320080268043523aec257843a025c0a0069603bb0a8e04f416321be267438c416282160e16884010195830f880a0c480168b0e0c0800a97000012582f0c0018f30000632b85c01442061618fc08005b1017c2af401e053b245e12e800007b9005804e009b80800c6e04d80800200001a00b000b9206096a00b40c8000b005a18b401a012d016604c818181b0016204c0081872f060208b8116020b05001cb41d6812c015204ac1818380075400a40140300050006000828a881532049c113838503302860253092509481a8c0910a9c0244441c84790a12040147c24e810901022a343808e97080c287818e808112320870704071b0f34046454681180a2e12540448d0d17122c2c08b018b0d2a045054985100224043c0888310051e1e20484868e030a02243840089051c023410387840e081a08102878805021c08086068b0102062804086090c1004080438084020802101c08006060a0404142018101060208000810001 8 7 (fun i t =>
  if Nat.blt i 576 then
    if Nat.blt i 288 then
      if Nat.blt i 144 then
        if Nat.blt i 48 then
          (dagLookupFast 0xa484a10e9bd599c89846948f9345900d8d8a87d783d080cc7d8d79cf7885754d744470506bd268cc670766046543630962045fc95c4e590d53d54c1f459a3f9836a4330e2d96279821591f871b901598130a114710050d4b0a8b059400550001 0x1004b0802564051b207081002b202e58407a5e0f1250068e801434009be08cdb00e688013140196a004a70843880f17c20ac80d5630809603349c09a38085170267f8043bc021b80d0d80646980431c0996e04c97008420301c0178ce05c3c05a158040900300e0790707e7383e36c1a1a205cb500a4a8040940202a0716707cb183c4e407a3a03d0f03a4e80e59c1eac20591f0668a8123f4071da038df0446c8162d40912a038870443f81c0dc1e0540242502eb08183e40693a0347d01a3281359c1a2c20593f0669c80c4b8049fc024ef0363e80c1d0140e20304d0181f82507c102c80ad630669e02946c111fe080ec01a3e02a1c0138d60404d0010780282c04c02001f5004f3804784003ae005d3008d0802614002ee02161016a7811524059da000df0766c80025c0091a000870023f80111c0083e0e16102ea78345240ba1a06cef0747280037c179b2000b5000528002540010e0e47f02c328000940002a000df0026c80035c009a2000c50004a800214000ee0c871000268000fc0083a02967070b080657c042b20194d00c8e80643c1b9f2018dc03c6c8062d40314e02065002b38365840ca5e0d5250067e8013b4009be010db002688013140192a00487010388190fc0983a05d610307c80d274068fa03465026b38345840b27e0cd39018970093f8049de06c7d0183a0201c40609a0303f02a0e80a58403232024f900c6680259c17ac60c959004a68014740121a004ff0627c8023b00f1b2030a50184383020c0a0ca008250040b801590122c008d5b002a78044f010a760052f0087f8013b0111b6044c403e6181121c178e807473002278010f00583e0b563058aa8044bc14212010ef05c7382b364001aa00095000268000fc1601a000df01e6c8003540016a000a7054388001b40aac2025350126c8091c404ac2025590283280a59c16ac20195d00c9e8064b00c9f60a4d900c6a018244012ce0b1610028e802434012ce0ad63054ac80253400a7a0092f0526c80f31c1394201567050b08134f40723a0150d01c7f8263e4029de09c710183680c13c128920142500a0b80f5900dac00695b01ea78214fc10a3e03d0c02e6c01633c0c1480508002a3980f1b40041200201002e08026440031a00581004be80a584012aa0152900a74802364011a2008b1004488021c40109200829004108020740080200a0c0250480e75c0bb9a005c7008de80169c0233a0096702cb18095640129a0053d0028f813464011de07ceb0027380836c0219e088a100a438231c4010de010690042780412c108520082500403800004012ce00563002ac80253400a7a0092d0028f813464009fe090f90047780836c0219a008c704450805214010ee08c71004378041a40109a0083f042148020940100801001004b380158c00ab20094d0029e8014740121a004fd0047780836c0219a014a70445080521c118e20086f008348021340105e08429004128020540100e00c010010780982c04c02001f5004f38017740138e011c1004d381f68c00b3e02163002ab8204a40221e004f5000778013ac039b2000d7002688002d40012e004930024601022c078e20006d0002780112c0088803c41000160030a40000e00401008b381e58408abe0713900a8e804434029fe070f90087781d36c0d9a2030b50184b81b2440241e06a09020f280571c0bb82015a5008ca80561c0bb0201177002b800d48c0c9b202cd70226880b2d40592e04493030388041b40209e01849004b381658c00ab20094d0029f8134e40125a0051d004868013fc099f2008ef0106c80c31c0a982030a5018428021dc0a0e20086d0042e8021340107e048390010780282c04c02001f5004f3804784003ae005d3008e080269c0234200987008c08005dc042c202d4f022a5810424059da000b700257801190058c603c290001280a58403272024f90146c8063440412201445002b380e58401aba0153f0189c8014bc0523200cfd0027780d364029ae02cd301458803254020e8024710010780282c04c02001f5004f280271c02382001b7002d98046840130a00177010b18015540225e0192b00a92008484021de01cd90006b80134c00962000950050480368400b2200d81002b880258401a32005090067c8013a40141200571004b680258401a32004f50027480258401a3200cf9002388011a400412005c1002d0800634011180108900423803104008420041d0040080083c01410019c1004d20056840032e00591004c3800604002e800d70094b204758022ab010d4c07c9e03647016230044fc01c7603f3601e198098a0018420371c0128d807068014260130a003848008048c6b244b5821fab108d4c78a9e38047188230798fc30076407361dc198b5ca02b84239a1c15e0d8960682562621a0a08304813004002000001f 16 6 8 11 2 6) (i - 0) t
        else
          if Nat.blt i 96 then
            (dagLookupFast 0xa04aa0019fc19fc09f819f419e839e809e419e019b4b975094ca8e5a8a8f84d780917a5971e26c9563265d965acb5613530c4fcd4c8d4659434c3e153a10364f2f5c2d872b8828cb25cc238921491e0d181813140e140a8e070e05c5020f0008 0x8056101272034240e7c804d901942012740c3817439018005a3c0b47816cd82d1505d440b878164182b9b0562a402b080505019d201394026c808d103962032340c3815459018520282402d8809ad01b420258400ac8053500a5203460bc8880cf9031b058204020e1501900802008240100805e100b42016040cb08314906212022b404148020f014107180400fa809e7003c200750e0e81b9c1013486d68404c214d81002ee0858416a61bd48332120b3b4005b978ac328c85f180a4238c8290004a0282400f080dc101b420164406c080571012c202564069c80d19019f20636406339a86113da227b24054480279014d202924011c80a29004320682400fe811d100b985072408c881171002c200564009c80119001f20019cd23080567342c2035740a9f99d3900a5e65464067e804ef001b20535c0069990b10192a041dccc399901d0041e6382cc500801f5013ca0271c00e0801b72f3660368404c28017730ac65e55408979812b2fa484e4840877978d9001ae5e34cbc58800972f0390183201043fa007dbe8f7791e0e239dc06a348c26817eca2f5905a308b36015eba21d707cac0f6551c0942f10c5da10853b0e8743ccd86f1a8d7341745a2e4b03912851241aa382e06c5b0d04f1309a24855671d2c2155742a9f91d390aa3a1543cba6c854d7239a2152d40a4b810932e0e2151b40827880350a85a04094080a8140704c00467e400fb809ed013ce0177404e3811c300b78346e404d38599d0032e0963c70b18055710252044340877818eb239c84b38c0e6c800d7009a2002d4004b80493078e2001b400278044b0086a000b40013804210002e0104ca2b08555f1d2b2154f42a8e810ff2d9f62e3642a6a854b72c93a2625cb43e854750a8da071744c268983d0a85e470a40803958032bac63955408968110f2ca0e50364006a800b71c922001b4002e109601eaa82b4ac3487868ec249c83b36c046a090d30116e0225036398086f01098480dc0417808270102e0101c747381cd9001ae01344005a80097078e2001b40027804350004a0005c126e118db049ae092d064598249704908391cc123608c6b048981a0ac121280567072c203474067e804ed009be21364065b84cad0192a0121cb014804250041e0282404e2809a7023420261400ba800df009b20235c0866808b702166042b08854808970211a0021c023f81c71000de011a4002783c290004e4b58414af8e1590527e54464147f8b4d9051aa0a25cae3e8284d0a07a0559c8eb08953f1ba6a0e47caa8c838fd029da2437cac6c824d50496e442c4124a89087250e2241bc6e348904c0c8522409412b3951610d2be3756412a68211f21a32083f41276830b7299620c254184390c440c0520909c70b210963042be084f0609d8211f04218413e0706d820d4111a6082d0804805c73040da0283ca505825e1013ae0173402d384da3023382166402c38117d012ee015b404b38056304ab202534028f84d19009fa023bc0273820db199421021c0823884290104e3a39c58388006d0009e390d400128001700ac83d58c088e0bd1b021fe013b02c158042725ac63e524389688cef289ce2b364006a80097280fa00134001e888df279b22135c9c68884b51094e4d1c4423684c4f2606a1f0943e0a0e8e1001be07364006b81cd10016a0029c54388006d052ce4b5840caf909590327a064bc947d8a4d9031ae0759076b00e55b03a9e234f05a9d88d1f03a18383605461864a40a8e6071b4050792609073ae1773402e3811bd00b0e045f404bb8056d012ce0158c12ac8094d00a7a013f40477820db0219a0521c4639810690109e0407404b38b16307ab202534029e8051d012183136c4266814a50290e3d2005c388086d0109e481240416808250102a0101404b38b1610729e46514029f8113500a3a0243c706d810cd0294a0521c8e3f88c71010da021340416808250102a010141cb3919610b23a123f41c778707d070ee3d1c43c378d4650909a0e0fc781487825001be0f364005b804ad0012a00214003b80471000da00134001f91437038520009428b082519051b2082c40c488296418ac2064fc109a8191d0321a0a37c706c818d50316a0629c884990871030de4312402b388561019fa013b4026f810d90192a0121 16 6 8 9 2 6) (i - 48) t
          else
            (dagLookupFast 0x874b81d67c17794b751172c96d176328600c5b1459085708540c534351094f474bce4a07470c448a43453fce3ec43d073b86384d32972e9028d7260b21531f09199615cf14c41403130412c1124210c60e4a0b4c0a05080807c1074206050018 0x40961025640d19033e418d90133438a1011c40469010a404010082402010277405c101684018d065840955054a408f7743c408e90236408d102244088c8e2240871020a404210107408010259dcd6372564094d014f4051d0243404fd023bdc0db0333414a7712841487031c4086f031a4084d020bc50290109408070400405610136408d1032b41c91061c40c65120e40c29030840c010282409610056405350346418d90133438a1012340471011a40449011122c41010a4041d010041d61154e41cd9153440491071c41435070a418010082402010277405c102644018d01604016d065840955054a415091541225010236408d1022c4089d021c4086902154082902004020cae822b601007d409e4ac77409c4a870409a48a68401949d63dc160ab55289290443270f5003b1e4e8aa36400d49e34400b5002526490972323c8b321c4006d0013d78488d1123041000bc04290209c00208a0740004880049a090578415c1046c415a10464415810f58431590c4e431190c3e49ad105a241669049641649048e416290086219c9266bdbda90f5842d590b4e42d190b3e410d90434410b10424472090f7843da10264205410f4943cd90f2c41561123e414d93433448b1122443c713412416090e7420dc9196f44981015c41561123e404e9052743c711912471610f5643d1905584cd35123e414d90e2b44891051f43c71281245d6133564c8f90d36434910d111e0410459db96131572013905474110d053fdacf9043b204d87f34430b50c251dc9117584c1592e3e434d92f2c434910d1145e0919784b581025c431447d50431050c3643091022043044761049a090578415a1056043d610c56431190c3e410d9042440961034640471011a404290082405c10236408d102244088c7a224087102124084703104042101074080117364a0d12c1c4b02917584a159284e4a1190d361e0610d1145d612b4e434bd0d1f434710d0a45e092878409d12870465a07740430e50c36438ad0c191d8610c11430290483db6092a79415c48270415a50465415876b6041174795c1f9207b41210d90b351f0d10b2d42c947524db071041b4104f6012402090080405e10168409910160409710658431490c42430e90236408b1022840891022049ed127b240aa900a640a89029a40a49008e40a29008641a090b7c42db10b6442d71004d400cc7332400af692a40071001a400490058401590052401390046400f9002b40064641840045000a402090080405c1016840581005b419610255409490e42408d90234010c9022c408af032a4049101234082917824a1e10274465a06c40430e50c36438ad0c0a40a090078409cd016c409ac046a40da1016718d99015f40571025840159014a40925034640cf9013d178f106361aca1010a40a091e7340dc1016c40da0636640961005640d39014a40d19033e418d919304041d17584a1592846434d90e6a1a1985d3c1a1991248170f1282e16d1069581688917581a138593e4349d0d1c4a43917824a1e10e741adc06a68161810c511b1406718430450082402010178405a10160419610c52408d9022340881021a4081d0236408d1022440871020e405611a4940d09033a404d9023441c91061c15d10625815889175818538553e4349d0d1c4096716581915902534053c634e4092d01474090d013f150f9023bc20d90c31180c10c2943085021dc5071021b4085d02134083f040e 16 6 8 8 2 6) (i - 96) t
      else
        if Nat.blt i 192 then
          (dagLookupFast 0xab96a2a49dd3985693548d978855864880977d4d761d6d63691164145f5356a350594b93484d450d41103f473a1539c13807380037c137033310330032c132032d53291124d1234620ca1c131a8614d7124a10c60f460c8b0a0a08c5064a0019 0x409671658c055902534053d01474090d013f408ef0836c10cd0529c88a10521c8c71021bc106902134082f210a4042502014020f0282c2601007d409e50271c11c10261c7d81005dc256f0858c0557204ac05150043c0509043bc1cd90035c04d1002dc04b10025c3c71001bc046b01192f86100134002f010a408271f08c101d000149ad105a241669049641649008e4162904864996c7b5a43d610b5642d390b4642cf90436410d1002c410910483c6a093a79415c71770415a7176841197016441585045ddbce7193642cd7113442cb7112c42c97181c4106f011a4104d27b449ec902aa40299029a40a49008e40a29008641a090b7c42db10b6442d71004d4008c522240071001a400490083c0a0b7a80401f50279de1e10075c05d10269de1a10261c0181005dc21610b53c454b7b4242ced002dda4af6911cc829000949ed127b240a89009e40a69029240239028a402190682401fd047441191045c401610056401390046400f90011d78410082402010178409d10170419610f52408650083c0a0b7a80401f50279409c77870401b7016cde1a10261401770858de555044bc1929043b2dcd90035da4d3772c40097690740a09015c4096d0258405350636404cd0e2840471011a40449010a4040100b44169502a140a65028e40237018c402092780405c101684099cb56640991025c4016cb25a419610255415290542414e90236408d1022c40891021c40869021240a0f5e82439d76b73405c7006f405a70067409771f5cd796d0259c596362564094d014f4051f7546404ff003d408ef1f3add8db0033daca10521c0071021bc00690213c004b140a408250201c10010082409dd02644018d065840955054a408f50236408d102234087102114082901084041d0200402090080405c1016840991016040971065840955054a41509053a408d90234404b1022440881021c408690212402090080405a1026440581025c419610255415290542414e90236408d1022c40891021c4046902124083927b449ec900a940a89029a402592795c2651029240244b29041a09007f411d1046c41191005f40171005840159004e40119003e400f4b13c400d90034400b100244008cb02240849021101441000042a09007f411d1006740191155b40161005640119004525911003e400d9002c400af732a4007d001c40869021940039000d4002900084001d005840155004e4e534a94c401190041400d9003440091002325489001c400490011dc84100084001d0000402090080405c1006341960a74a408f50223408710211404210107408010082405c101684018d022326c89021c408490211c0c4101084041d0200402090080405e10170401ad065843d490245409090236408b1022bc0ca9011a40465020a474d91d33474711d11474211d07474010282439cd016f4096100562a551014d40d190241418d901334048d012040471011240444921040429030840c1d0100291b90558291350f1c4384512084481d0e0029560a4764e089381041208a777439c0a66e439a1046343cd8a3344d8910523244890511dc4410e084381d050028560a0764dc893510402090080405e101684018d065827d49023d408e90236408910223c0c890220408449a10404210107408010682401fd04744019d005f40161005640119003d400d9002b4008d001c408490211400290000402090277405c101684018d0236408d102244088c982240871021240847741040421010740801025840d19033e40471011a40429025840959034e40cf906364d4c1012b404710119404290082402010170405a10160419610255409489b4c4d9090236408b1022bc0ca90123408649a1840845020a40961034640cf9011c40469010a402090080409dd0170405a1006341961025541529023d260f1023a408d90234408710212408448e104082901084041c8b06408010a5840955054a454e50236408d1021c40835020a4080d0236408b1022440871021a40829025840d19033e40471011a40429025840959034e40d19063643cc1151f40471010d40429010040561124940d150136408d1072441871031940c290300415611246448f90f1c4d469025840959034e40cf906364d4c1012b40471010a4040102592596095564094d014f4092d014724919013f22cf9023bdc0d89433408c4912841485021d24c71021b240690113c50290209408070400 16 6 8 8 2 6) (i - 144) t
        else
          if Nat.blt i 240 then
            (dagLookupFast 0xa853a4509fd29d4a998f96cb9195882685c983c87ed47e037cc5790f7414714b6960660d61d161035fc55c0f58104fa24d0a46d93f5e3a543650330d30c92d8d2b882694260223c92381230222821f0e1ec11e421dc219d011230cd108130020 0x40209057b409dd0170409b10168409910a5840955054a415091539408d90234408b102114083502074080d0582449a10e64449810e5c414e48338414d91e33448b10e28448910e2043c711e1a47849005840135004640109003e400e90036400b1392b338a900284009100204e47ca91e40071001a40049028240da1016440d81015c40961034640509033e404e9028243dcd0370405b1036840591025840159034e40529034640509063643cc10f2840561124940d150139404d9023441c91061c40c65030a40c010282439cd016f40da1026340961005640d19013a418d901334048d012040471011240444e91040429030840c1d010040a0cef82439d4ed73405c4dc6f405a77e6840997046440587756040974e85c40964ee583b15902534053d0147335190243c1109013fdd4f9023b2a0eb08363accd0529c5ca1052120880ea1c4086f781a4084c6d1238a6116904ee3128884da10cc6629d6931381ac891c8243de10f7043db10f6843d910f41205010582389bd1268439911260439710558449190e4532d110e42448f90e3a414e4a6384147c801e43c722d1a1a848ca6e29588692a38e08c944290e1331e1a0411782389e0c86882592006028d710c391fce10c36430b10c28430910c204304467104120f1e82399e4e470415a4c768411972064415876b6041174a25c218e47e38394d8e13442cb77b2c42c946624402090080405c10160409710658408f5023a4082102074080127b449ec902aa40299029a40a49008e40a29008641a090b7c42d910b5c401610046401176944401090041c0501003e400f75e3c400e9003937ce10023194890019ddc610011d7841005840159004640109003e400e90036400b1002840091002040044641040a091e7340da1016440d81015c40961005640d19014240cf9013a418d9192846481011118c40c66e28588622a36e08c544280e1301e184411782369e0c46882592006027d710c391f4e10c36430b10c28430910c20430446010402090080405e1016040971065843149023d408e90236408b102274084502084081d02004020f028237601007d409e4dc78401d5026930da10065c05910261c0181005d27973085842d4cd95242d0f114242cec7c3a400df3236400b7772c400a70128400975e2440084d8201cc445f1042a090678419d10670419b1246041961065641939093e4020f7d82df201007d409e50271c51c1006dc3db10269c51a10065cc990d658cc955044bc61290443db10b6c3aca8d90035cc8d1002dcc8b100b44169502a140a650286402140384402092780409dd01704099100633058901604097f005e40971065840955054a41509053a408d90234408b1022440871021a408490082415ed0277409bd02644018d025c4016d0a5840955054a454e50236408d1022c40891021c4083502084081d0058401350045400e90039400d90033400b1392b338a9002340081001c400690012400290282401e103684057d015c40961013a408e50636330a1011117841010a40a09016740571025b409610346404f5013a40429028243dcd016f40591026340961005640d39014540509063643cc1011c474d91d2b474811d1c474391d0d474291d08406090380449ad036740d71015844925034540ce90139404d90034338c9032b40c8d032041871031940c290308325985d1043960c945448e90e36448810e1f438350f0a170205b18329605a0632530590641609166f43971055b41560cc4d44918cb44438f50e3a4147d0f1c32068581215c60c65815818c54c154190282431cd016f409ad015c4096d025840159034e404f5013a418d8c430404710107150190283c06090e75c5dcd0171de1bd0169de19d025d22973015b40964d3583495902534053cd14d4051ccd46404fcb53d408ec8a3ac20d8d03331ca1052133c71021b30c69021314c4b140a40825020140209025c4016d065840955054a40915053a408d90234408b102244087102194082901084041d008240201016840991016040971065840955054a41509053a408d90234408b1022440871021a40859011249ed127b240a89029a40264c19840a29008649e149d8441a09007f411d1046c4019d006441171005840159004e40119003e400d90034400b1002b300a900244002902084081f0006 16 6 8 8 2 6) (i - 192) t
          else
            (dagLookupFast 0xd519d28acdd3caccc613c1d1bfc8be85bc88b90eb64bb38bb1c7ae8da8d7a452a2489d939c0697538d298b47878f809c7a1a755373096d5767d65bb15361500d49d9464e434c3bde388d31db2d9124261fd11c4e19ca139911880d1204e10013 0x20083d050598a01003ea0279c06d0809872f2fe7058cbcab99d350025e5e4a40877978d9001ae5e34cbc5880095000e91f1ccbc34434610000e010040904839c107302025c4087283cd9061a20c2440a22814290241e6d82450f2815c735b82046dcbcd99ada102b0a045dd1a6c82cd7441a6882c4164a810748e8e20401c0c0080209004020170402c080971032c20c3a40446808450105202084040e8020f414166280400fa809e7003c20075cbce9801a10130a005dce0b082d4f442920b3b4006e46cd90000e690044f6889ec901512009e4053480a29004320682400fe811d1022e20058400ac80139001f20011cbc208016100272003e40074800d9001a20024400228020900b820160404b880845004120080402f0805a101322065841e84808ad014120e73402de80da1012da0258400ac80d1886222013d40c6c804cd008e2011a40904839c107302025c4088283cd9061a20c2440a22814210283a008240100805e1013a20170402d08196106292022c212308084500ac2024e40e7c804d9009a207244143880209004020170402c081961012aa054a4069244921029d2023640468808910041e8c8223100801f5013c90b70404d280195013091560400bb97973042c1175540886810ec8a1d1163621068800b5001291324222228020100b82026c400d682961012aa054a40a74808d9011a20224404388084501072020d404148081d010220258404ac818d90099a0e204023880449008520259d16b199d590129a014f4027f9c0db0019a0529cd65081487000e2021bc00348084d010590e0a404038100100ac2033a4026c81871018ca030a40504839cd00b7a0164404c680d8100afa015c404b080159019f2013d21878804e9031b2013341c408047100892028321f04839d735b9a0171c00de805a73ab420265c00c99798c86b120161404bba2573432da0259ce6b1989590129a014f4028f9d5190121e0342d1482804fd011de7036c0066814a7359420521c00388086f000d202134041642c290100e7800404b08095901a72063641a608047100872008240100805e100b02025c40cb083149061d20236404508089d01122022340422424410041e8282cc500801f5013ce0078400ea809a7003420065cbcc880985002ee7058416a7a214905a1e884241676800df191b20021d0e41a187d00059080a400039dc0094419278224d01a11f72f3ce5e71242e1a11b48f3610a68cbcc3a117492ac12455d0a964712b429d92336d086a468d08396684252323a440705c008b60042b04855e10ab82156c42ad0855910aac2155642a9c85519011f2153642a68854b1020fa04114081a8101d0201a075842a9c81cd90a9a2012440e38814350a8520a00401048020100b820168404ce80971002da0658404aa81529029d2153920870808d9011a2022440438808490106a020a404088080d01002008240100809dd00b820264400c680581012fa0a58404aa81529029d2023640468808b101122021c40424808290104202074020089ec87fd8227ad4015280a8900508eea0405348026469cc2009644f2b80a51014920091c2d208023913c68ae8c41504801fd023a2046c408c8811710aad9055a400b0801590027200464007c800d9001a2002c400488007d000920011c02208003900068120c400108001c81832000440006408087d416027fc3ce8899b70d3622665cdac8899771d2de7f5844eaf8095913a7e024e44e8f80919139fe7d3644e6b808d11396e632c44e4ba0c7d1389e021144e1f808351384e820744e0b8080d0000a155b400b0801590027200464006c800d100162001f40022800350003a000344eb23fd6113aba274f1d89c89d1c692322743c128489cff311f2273b15a743d0d9139a8dd3444e5b9e8b1139287124cf83889c6f3d0d22713cc42480a0901b420164406c080571012c2014d4068c80509019f2013a4023880469008920282406d080571012c2014d4028a804e9011ca011c40234804490085227b44053480a4900472028a4010c80161012aa024e4049a3f5310123202451f888801090020e01404047c808f7001e2003a400721e4e1001b200344005880091000e2001a4002482a09054020a78414e0891a1052c20a564149c850e50511a141f414228503505418fa8240d02819e7043c20671c10e0819b7043620669cecd081997383268160c84b08195f042b2064fc109c8191f04236803e1ac6c818d7041a2062dcc25880209004020170402d0819611b252023d404748088c02112021c40424808470188201084020e80801005a227aa4014a80669014c8dc984032480a473c482028e4011b8063100c520289c011080a1900428f8844010489e0100b820168404ce34599013220160404b88016c562d206581cc948e909151d202230dc4480871010d202124010780a0901388eb70404d2341a10032e0164404c380181002e8ab5cc64388006f3c8d20013cbc248896110ab2214e442948851910a12213644268884b10f8fa1f1143e1a87c1d0f818f55a400b08015900272004a4008c80109001b20034400588020f3fc10f480400fa809e4753c2027119ee0801b703b620269c00d0801945532642581caa483d2f0ca520f43108858a8d9001a8b7344005b978b1012c202564068c80cf9031b201334023880469004120080402e0805a1032c202554047a808e9011b20234404488088c791120211c0620804210083a020040168816950150a0192405239e24101472008dc0318806290144e00884050c8021478c22008244f00805a1013220160404b881961012aa054240a74808d9011a2022c40448808673c0c20211c062080209004020170404d8805a1013220a58404aa8152902a12053a4046c808d101162022440422808350103a0203 16 6 8 9 2 6) (i - 240) t
    else
      if Nat.blt i 432 then
        if Nat.blt i 336 then
          (dagLookupFast 0x87d985c881527d117b0876d1740b718a6bd7694a65ce62cc5b9d598858065608558254c35481544153c25303504b4cce47d4450b44c144814402440043c14381428440c73bd4355a328b2f0e26a220d71c1316d5138d0ed30b0f05d504070010 0x40107a0a0b31402007d404d380da10130e0060cbcbf9c1632f2aa0053cbca59ad09029da00372a26c800b72f1665e2b29e558c8290004a0001c020085e090cb821a60404b8830e5060e20212418148f60f4fc122879d32f0905d72f3a22869d36d100186002ea0b3729a6c82cb72f15e970a4161282c070880227b444f6480aa900532029a4052480a29004320682416f882db105ae2004d4004614889000e20012400b08013900232003e400748008d000e20012401048020100b82016840cb081529011ea023a4044601089010e202124042380c410104202074040085e090cb822860404b8501210620a0c234183883049060420c07401048020100b820168402c081961062520c3a40438808490041e9e8229500801f5013894370404d24d5a10032a0261c00c080174a4ae6085827e9482d0d059d9483a28e478c871000da0013cbc2480961012b2034e4067c818d90c982011c4022a8041100802008240100805e1013a20168414b0901490f1d20236404468087d0108945104041480a090f39a0360402b880961002b203464067c804e9031b219204022280a0ca24124075d3ae6805c73ab82026dc06d880585012ea0259ce6b1a71590129a014fcea9c8092f01a52013fcea7c808ef381b24031d366090085010e9431c404039e0011ed4205a427931102411fad20e3c47a71000090bac23d4e4507c8348d068420d0742f044e5c09a342286040ab8830e4a01c20c23266784ec70993313a3627c208f8e098a21306e276444ea0897a223d1e27b048a1c1093613c584509c8492a019f4033d25c784e472168014183d35048d9e74cbc40075cd6e84e1a2003092d60800ba82cdc9f9b20b01cf6008020f3ec167c80400fa809e70a3c20075c64e8809a70a3420065d30b082d4f4ba920b43d2e74800df191b2000bc641480a0900ae20258400ac80d19009ea013a40c6c4d0a10088a010a25e884c428980e13306262204c160992c23c428826c4bc2a16c1440584249500126019f12e3c2683880a0f34c140075402c2809674b2c66256404a68092f002565e494027f9d4fb381b4003125a40808749a8e20213c28005620cabc115680d08fb979e4a9bc6847529ce9979a4a13465e61258c1a1174aaac69553298a44dd0b4a9d94b3728c6da10b48d159360ad08122e8045c802157842ae8855c10aac2155642a9c808f90a9b204234083e85429004020170d28dc8099d00b02025f414b080955029d20236404688089101052010044f65a4ac113d6a00a9405448028739d02009e44f3ba0a71014d673984012289e3505412007f408e8811710aad92a5a400b08015900272003e4006c800910011e5e22400408007c948f2000a400108001348c16827f44ceb9b5d11332a265dd26b7a396113abe8256d049c89d1d139fa2737d186c89c974111a2721d043e89c2f01052270944e0a89d67492c2275744e9f9893913a5e624acc48c89cfd139de623644e6b988d331162272544e3a460711380e7a0041507a46090340a0679ce0f0819d7383a6707040cd28199748306705840caf9c15b382720647d1e7c818df041b2060bc10148020f414120271c00e0801b72f3660068404c280175000e9171c400039e4010041e8e82cc500801f5013ce0078400eb979d3003820269400cb9c16107a9e8d5241e86800dc8b1b2000b16e1480209004020170402c08097d052c2025540a74808d9011a2022440422808290104202074050648a09073ae6b73402e3801bd012ce7358cc4ac8094d00a7e7546404779c0db0019a0521c0039800690109a0201cf00081d610aa72073642a68804910a8521400401048020100b820267404b88016d032c2025540a74854e4901c202364046880891010520204 16 6 8 9 2 6) (i - 288) t
        else
          if Nat.blt i 384 then
            (dagLookupFast 0xb451ac60a658a1d29e8d9b0e93dd8e17885783d27fd07e467cc67b8577cf71d870c46cd0690f639661495cd25a8955d3520f50474d4c4b48498747c746c4430f40c93b563519324b31052d4f23e61dd819131414108e0b940a06059204450011 0x1013ba017043adfac5b90031a025c400b6854e4449c202364046880891010e202124041a808290100246a940b448128757502049944d2a816490248ea7904011c89a3741462265b2feb487161232b23d4640a7c810d90016204244083e8107102092040e4081481021000397e06408088100f30016b05bd5eb085d5f4fab2174f42e8fa7d19021feaa3644c6a898b7411622625cdc3e898770d0e2261344c1e8982f0d0522609d040e898173681a1c83d5f0483de7543c20f7141eda83da746b420f65cbcc989cd9079aa0f2dcbc5883c770c8e20f0b2ca14811610723205452e688838f9029ea1c364345886891028e2441140a148141d024120e6840ace5c9990132204392f470870d920162402440a38814290283a020340b065e6090cb8e9b6f41cd2815950730e756040abb9c57102aceae584549e8391d02a1a0e3fd4c7d9c4f4b81e2053bc0675aa071200da4013d36248142f0b85205012c80091a0f4fc122a79d36f082dd60034c0065454c3a958120aee5e5c4166fa5cd90596a0b294164b978910590e88204161784429058096300408b3ab56123aba054f408968151f52232044340a7fab0f9021de27364186a830b7181620c25c6048810770c0e20413d56228102cb10520483d5504919e502b8a046d40ad3a91a10232e32642ec7189cd9059aa0b2dd2e58810770c0e2040b2c21481209153ba0e7040ade5c5b90231a0e6040abe810e50e1b22a34450488147101092050a40410814d90711a1c1c44a24838292203a055840a3e5cc790e0e2191241c148156122a6a051f4383883829072c97258424ae8494d15a3ea9454247e838ed071b9713645a5baa0290c84a0e01c80008160cba4122d71d32de839a70033a0559d4eb08b53f52a6a0e47d4c8d9ad14b8222053bcc073a3471168dea51a80027a90290284a0501c2e0080961008e20112402148096745ac2014f4028e8090d009fe001c40437800690109a020b2dc14808250102a0201c08008020900b82025c400b6854e4821c202364046880891010e202124041a8082901022020340107a0a09013ca0271c06e0809a72f1b20035cbc68800b50012e5e24c64388006d0009e5e12cbc225b4410005e010a400025b0010bc121970434c080971061ca0c234183880849060523d83d3f048a1e74cbc24175cbce88a1a74db440061800ba82cdcb51b20b2dcbc57a5c290584a0b01c22008020900b820160404b8808d9011a2022440422808290041e8282404f2809c700382006dcbcd9801a10130a005dcbc6c800d72f1a65e2c4004a80074b40e20001c020089ad102d1205924091c8162902432265b0f6b483d6105ab20b464167c810d90216204244390483de107b42026441e8283cd9011620582432de80d81072e205584247c804e9029c9603840a3e83c710c8921782432f086981012e20c394186c8089106102045841c8c838f9079b20d2c41a4891045024120e68404c881104b11c20f36418588756121a6a431c4860080209013ba017043ade581b90031a02364046880891010e202124042380c4100842020042f04869e1013a21968418a2808ad061020c1f418148120f0d4122a7940ae2591c102b4a046540ac39ad81022e95f5cd4672594d9059a963344165a82c94af121611c408368104f2f0917d832f905a89e7303897870cc0d3a1597303096f60d0aba5ad70bd9b695352ee69a54b74a92969242ea39a146f428996712178162ec28b30095d0042b00855f10ab82156842ab085535029ea423942a38908350a852034640c6c838a100852010040100809d10039a0168402c0819610729201512b4a083909011b2022b40450808290100227b2d256089eb50155200a9d2d508029913d2e82a4405348026739cc2029240123a5a4113c6a0a8247af8505b120ae2155b2b6b4801610026a003e4007a564f1001d20039cbc708007100092000d4001480021000220003cbc05a46090bbee9f7cd34d885d950daee935b44eb3a796113a7e824d44e7fa08f5139de8239cfa3889c6d1389ea10d44e17808291384a2705d040689d67492c22757cc4ac89d4f312922747d388c89cff311f2273b44e6e528d91396e622bcf81489c251380e7a0041507a46090340e708040cfb9c1f10338e707040cd39c1a10332e906040cb3821610327e704dd30388186d0305e080a401048020100b820160404be829611ea520c3a404468087101092020a404108081d014195482450eba21cd00b4e0067404b3a5963312b202534028f9d519011de7036d32508a8870a0520209404039e00103ac2154e42a38814350a8520800401048020100b820168404ce80971002da065840a94814e90a9c9523840438808490106a020a404088080d012c2025640c6c83881008520259d16b199d590129a014f40496804ff381b21231d406083885010e9501c404268083d0100e0400 16 6 8 9 2 6) (i - 336) t
          else
            (dagLookupFast 0xa2c2a185a0069e4798d692d88e918955874883507b9f7949751170d16f856c0e6792650a5f575f405e835b0e5b005a43588753944ed34c4a4715425340c63d4e385436c634c8334631c630072e4728972706225320871c1217920da805610015 0x202584021480961012b2063641e508047102ac2123e40a4e83c710d0920e0a404b08095901a320636434608041d008020259c58b06c1590129a014f4028e8090d011d9af3635c66814a502909ac2035a388086d01099ab1240417884290102a0201c00006f564de2c1ba56cbca78013f0023e5e43c007f978ecdc1b1b733cc0526d0a330109b61ccbc366c86b2f099b10b35415978272f028c00117c008020900b820168404ce80971002da153920870808d9011a2022440438808490106a020a404088080d004120080402e0805a10133a025c400b681961012aa054a40a74854e4d31c202364046880891010e2020a404088080d01002075842a9c81cd90a9a2012440e388542905002078242af0855c10ab7a075842aac85519011f2073642a58854acd3152041f42a38854290a00227b444f6480a89014d200994010c89e144ec220682400fe811d100339a866400c8811710aad9a55a400b08015900232003e4006c800b100159a72a400488007d000e2000e4001b9783103ac2154e42a8c81cd90a9a2012440e388143503852155b346b4801610027200464008a800e9001ca00364006880091000e200124001a8002900022000341504819e103382066f40cc88198d12302065840cac81919049f2063640c588189d030e20a164142a81d610aa72071c4981a85429004120170402d08099d012e2005b42a72680e1010e202124041a80829010220203401048020100bc20170404de809910031a065841ea483d0903a098d404046c808b10113a021c4042c80855012c202564068c818d90099a0e20402388044900852010040504839cd00b7a015c404b667569012c200564068c80515009d2023940c6c804cd07102151f3183c8047100892010a402088040d008024a383366c92c79024120e7041cd08159d02ae2045b40872640e1079b19a3441c488142902822050349470660d9258f20258404ac80cf9031b24b204021480401004120080402f0805a10133a025c400b681960cba921e3a42a7262ce1011b20224404408087ccb0f2020a404088080d004120080402e0809bd01322006340cb08095502a12074131480814e9011b2022c4043880859010aa020421c0480961012b2034640c6c804cd07142011c4023480429008020282402b88096cc9ad20258400ac8094500a6a034640274808e5031b2013341c508547d008e2011a40224804290081a010040d04801fd023a21563400be80161002b200464007a800d90013a00234003880059000aa0212404228002900002045841c9c83cd9251a20e2440a14812090abe20e70404b8641210220a0f3643c6883891028e2051240a1a8142902822078242af0855c10ab7a156442ac681d610aab215464047c81cd90a96207273084c8107d0a8e2071640e2a854290a002035840eac80cd90793a071c4281481d610aa6a053940e6c81c7101892150a4140081d610aab207364903e854290500203584066c804b1038e2140a40a088096101a72034640c6c924a1008520100408b0838f9079b20e2c4904881471028520759d6ab08555d0aa798c4e42a8e8550d039d98d3642a6a62cd10a96a052531248628710a8da04133101a8542f23852040540803ad001012c2034640c6c838a10085201004010480201013a20073402e0805a100b02025f40cb08394900a89865041c84808ad0114202204043e8082901002035842a7c80cd900962152440e3885029004120080402e0809bd013220063402c081961012aa054240e8261101011b2022c4044880871010b20215401048020100b820264400c680581012fa0a58404aa8152903a0a023640468808b1010e2021540414804010041e828234500801f5013ca0271338e0809a4c9346b367400ca8017401ae1915b342b067d54cca5204434087663ce8c71c9873833c6c800d4ca9a2002d4004a61490ca0e2001b4002797848c186a000bc0214800172f02182034000397800f1c19e2823c101a11f72f3ce5e713b0e1979a4e6341cb673b8b076d54e9a5685433947ba10ecb59d1da36d086a740d34216e842538a4873c73420de8413386246fc44d4880bf0b17a1469004c0802057840ad08119f593321564438b0879590f232053e4086c854b102122041f40838810490208a040a408108101c448320403 16 6 8 9 2 6) (i - 384) t
      else
        if Nat.blt i 480 then
          (dagLookupFast 0xb6c8b1d4aadca691a0599c11949e9402914b8fc68c8d8812878284cb7d1f7757748b6f94685d619b5b985949551154c152c84c99490e43963f903e4539d231622fc62a5624d623461f111dc51952168b125111050d100b4706d202d001850006 0x821610a2b2094e4106c810cd040fa071c4281485164ef2c20a574149fad139051fec0364146bad0d12116ec32c4144bb1071020dec219414268102c820521401d820082a0cefc12068140cf39c1e10338e7070ce0dfa4183382c20657ce0ac8193d0323e7046d1e7da60d9031aa062dce0599c0acdc152061dc10388182cd0856c0083ba0c8020f414120271c06e0809a7003465e67c64388006d0009e5e12cbc226dc410005e010a4000267c010041e8e82cc500801f5013ce0378404e3801c32f37e7058d1aa483d2f2f22a0043cbc858a8d9001aa002dcbc59978acdb152001dc0e388002ccf052008240100805c10137a0a58404aa8091501212053a4046c808b101122021c40414808210103ebf064050676609073ae7173402e380dbd00b4a0265404b39cd634e2b202534029e8051f3aa360345ce06d80ccd0294e03234044380c83018e2021b4042780c490105e040a4040267000cd8524b0685d0500de20034400673ae6c93c920011ebd224184102428cd002055841c8a8147d078e24d1241c14815675bac24d4f41c7f9acf7468e24d1bd7a350004d02859d50a40a03888010241e6e82800f39c5c102b4e6b68cc0cfa34d8eb1a4002d8004a7189330089d41040817880290200999003301492c1a174140378800d10019ce91b24f2480047af48906104090a32e008020f414166280400fa809e701bc20075404d3801a32f33e7058800a67454a0021e5e3d40077978e9001be32364005a800a50012e5e24cbc466c8890010e5e204001780429000099500401079f60b3e402007d404f2809c70a386be6fd30b18c9550225e3245400878c90b361d62a364006a800b719162001dc1e388002cca052075842a6c854d10a962012442a38854650286a150a40e108141d00412025c400b682961012aa054a4048a814e90a9c9ce384046c808d101162022440438808650106a020a404108081d0141e018241cea805c500b4a025939ab1989590129e5e514029f8013500a3e7546ce06d800cf3594600234044380071010de001a404278004b0a0520209c000e80804c90020083c0504815f5013ca0271ce0b197957302520443cc085978f5001de5e364006b978d10016e5e2c4004b978935f0e2001b400279784500058c10a40003acc010041e8282404f2809c701b820269c00d19799f2f1b20035cbc68800b50012e5e24c64388006d0009e5e12cbc22700410005e010a400026a00103ac2154e4047c9388d0a8e2480d42a149201d04002008240100805c100b420267404b881960e3a521e3a42a72724e10111a021c4042480835010520204494710ba0a01b440060800be71cda00166bd2a812008020f414166280400fa809a701b420261c00c19797f382c65e55400a797948e3214003b4006e720d90016e5e2ccbc566c8ab1905200094000380401004120080402e080971032c2025540a74808d9011a20224404328084501052020440107a0a0b31402007d404f3801a10130e7058cbcaa8112f30252043bcbc6c800d72f1a65e2c4004a80074e20e65e074000380401004120080402e0809bd032c202554048a7051101212053a4046c808b101122021c4041480801012c243454023880449008520259d16b08053d00a3e754640486804ff5e1ee001c40437800690109a020b38214808250102a0201c08008020f414166280400fa809e50138e0370400da809a7003465e67ce0b1979550225e604a40887978f4e01e2003bcbc75978d9001ae5e344005a800972f122001d384388006d000ba000bc021480004d3802155842a6c854d100922151c42a1480200ddbf2007b404ee809bd0035a0267400c682961012aa054a40a74854e4df1c202364046880891010e20212404148082101021b958d16aa8112f5ba52044340877a4ce75c1b20035d1668800b50012a001dc58388006d000ba001340017858290004a000540402854e5011b2023440438808290e84200373766c800d50016a00294004baec8f338e2001bcce348004d00059b00a40012800150000e0100414b08295904a320a364143882964dcac2065740c9e8192d0323eba3ece06c818d7381a2062dd724881874d78e2061b40c2e8182f040520259d16b08051d0121a013f404166b8290104a02054040381001012ceb858cceac8094d00a7a024b4028f9c0d90798e8d3041e5280874d68e2021b4042e8082f11852055840a3e83c710d0920e0a40ab3add611427a0e4740a86838ff468e21e1bd6c348784d02859b50a40a12814150280e2200404b080959019f206364344080445008520259d16b199d590129a014fcea9c8092d009fe703643c63ad8c10f10a021d366388084d0107a0201c080080209004020170404d880971032c2025540a94814e9011b202344044880865010aa020a40408808d90e95a021c4042480829052c2093e40c6c818b104122061c 16 6 8 9 2 6) (i - 432) t
        else
          if Nat.blt i 528 then
            (dagLookupFast 0x9dda975a940d8f148c4b888f84cf7f567ad27517738671886d516464618b5d515d015b475b0159475805558a520e5143510151004fc54fc04d0b4853468742124143410140c13f853f803ccb35dc2fd827e0250b205317250e240a4f04580011 0x4275920f584274fc624d42747c624542737c923642735c62334272dc9c2cccd2b2022a42721c6220c621fc621c4271bc621a42713c6212c7c0a42709427010d20040a83ccc8240679c707740671c706f40a59c915840657c70554064fc704e40643c7042c7041cba3ec703640635c70344062dc702ccb924c981c4061b4060bc080a40082400804017040264400634025f40a581fe4a402234021c4020a402084020740283c9682c62784027540169c75684025dc005cc5e5b4025920c588005340147c70361fd2880021c140a40209402010d10040082401704026440063401604025f4021c402124020a40208402074028320a8240169c006740259c965840147c75464023bc003ac5e39c140a40209402010d0004008240080401784026c4006b401604025f40a5841c5241c3a40236402244021c4021240211402832088240f75c8d7340171c006f40259ccb58c6256402534014fc754e40243c0042c5e41c7036c8d3040f29cc61c4021b4020b0cf0a4028240e734016f4025b4025840056204544014d401424024140a364013340e204011c4011a401124010a401074028240e734016f40164403604025840056203544014d40142402414033e4013d40a364013340e204011c4011a401124010a40108401074030041d3641d1c41d1a41d1241d0a41d0741d3641d3341d2841d1c41d1a41d0a41d0841d07439372043643935439314392dcca2b4392543921cca204391d2031c4391bcca0a43909cca08439010ce00401832068240381c75804037d4126dca66b40369c7567403614015dc755c40159205584124bca64940347c754540137cc936c9c3420232401314032dc752b40121c7520c031fc701cc751940e0fc750a40109c7508401010cd004045840e4e1fa4c40e3e4053d41c3640d3440d244050a4050840507404821fe7740e701f96e405644046340e604055f404392003841c361f73482d2c428244050a40508405071f56e84082803681f4668005c4525b1fe580cc0013306405584051f41c1c1321a1fc1240e0a40e074053641c1c40e0a40e0840e07405581f54d40e424051f1fa1e41c1c8411a40e0a40e0840e0740e591fb58803471f44540e3bca63a40e371f9368032dca80a8030912e0840e010cb001f57640d38428100ca0a1f658451528033a1f5360c9001f7824286f40c6b840588034e8004d1f44c8003a800391f31c0c800405831ff8280071c996f40559cc8588004f1fd4dca6461f8444053bc6b3ac6039c8d1c1f21a8001312d12405010c70040258402564034e40636428304011c401004008240080401784026440063401604025f40a581ee5240c3a402364022440220402111f0104020a40208402071ec7640d38428100c60a4181e1ed5842d528033a1ec360c5001ee824286f40c6b840588034e8004d1eb4c8003a800391ea1c0c400402831ef8280075c887340171c006f4026dc5e6b40259c9658c6256402534014fc754e4024b4023bc003ac5e39c7036800311e930800214021dc141c402134020f402010c30040283c328240e75ca47340171c146f40259cc758c7c56402534014fc144d40243c1442cbe41c9836c143340529ca420cc61c4021bc141a4020bc140a2198321682c6b7521073c00711536fc006912167213592125820e56c5e53c004f20b4dc004720146c5e3b1cc3a1cb3920d36209331f128c60212071cc5e1b1e81ac5e1312c121e70ac5e090d4010c200403584074e4153e40336407344012c450274031c405154060a407004158241578415704156f1ce6e4155841556415464023e415364152c4152b1be2a4041f4151c4150a40308404071e506427b21e1b0427ad400a9402a2400a1c73a04029a400991cd9840a824007f4047440067400644045c4155b1e45a4005840056400464003e400364002c4002b1bd2a400244001f4001c400124000e4000dc5e0c4000a4000840007088061df82c827fc6e744266dc826742765c82644265dc935bc8e5842757c82564274f42747c82464273fc7d36427354272dc822cc822b1bc2a42725ca11f4271dc021c42713cc5124270fc820d4270bc820a42709cc508c8207400014155b400584005640046400364002c4002b1bb2a4001f4001c400124000d4000a4000840007427591e158427574274fc9c4e42747c6246c6245c623642735c62344272d42725c6224c7c1c4271b42713c6212c62111ba104270bc090a427011a20040a8240a8040a704246840a5840a4e40a4d1b94c4143940a36406244141f40a1c4081a1de184061240a11 16 6 8 10 2 6) (i - 480) t
          else
            (dagLookupFast 0x94cd9289918490848ccf8a0b874b858783c7808d7dcb7895780277c1758974067286720271046d4f6aca688966c76507624b60485e8759945590528c50c750034dc949d0464e42113e4f37da344e308f26e722521dd215230c63098b04940012 0x40a7f40a7740a734246823b6640a58409464063e40a364062440a204140d23f0ccd75840a57cdd4640a3f40a37c2d3640a2541421cde0d41536401244151c4050340955409364091c409034055923c584254fcd64d40e47405434243723b36409354092d42429cd61c4241b4240b0190a40959cdd5841a57cd65640953408474094340c2d40c294090b0180a23e5923d58c9857c984fc984b23a3e22736c9835239240d61d0171c4023e4483d44e234151c448114480340900402564033e4013d40a3641a20401114010a400804026f40a584584241e3a4153923738402234021c402124020e4020323602400804007b4026f4006b40a584584241539402234021c40212402034028323582c7c7840275c327340169c146740265c32634025923458c7c564025340147c144540243c983644629cd1204020bc210a4151c44c034010a4026f4006b41539232384021c402124020e4020323102c2e394001dc2c1c400134000fc2c032305922f58c1447c3243c320b0160a415364230d4025640a3641c204011c40080cd87e4007b402774007340a5841c4a41c3a4153922d384023640224402204020d22c0ccd75841c53cd54a4233bcdc3940037c2b364002540021cdb0d42237cda3642135421314211dc4d1c41f1341f0fcd9032293840037cd83640035400314001dc2a1c40a59cd7584065740653cd63e40637c293622b5922a5822856c2a53cc64fc2a4b22736c273122128c2a1d0151c40e4645a4521f4441c364482c459244051c4050e4123e40e3d4052741c1c41a1240e0a41200458774056f4046b40e684056721e664046340449404392253841c3643d2c40e244051c405124050e40508405044050322402cad49cad39cd536417354172dc9a2c405254041dc281c4041b40417404134040f4040940405cb70341c59cd55840f4f40f4b40f47cd44640f43c272f40f1dc271c40f1b40f17405584123e40e3d4052741c1c4281240e0a457364561c4560a4055843d4d40e3a40539405274051f21f1e41c1c40e0a40e592205842847cd3454123f40e3b40e3721e364282d4122540e21cac0dcd40a4550940e01c260043d59c9a584284fcd34e41e4b4543f4533bc301f40c1dcd21c40c1340c0f40c01c25002235922258cd14fca447c6c43ca43f21d3ec6c3b176272211cc971bc971321c12c6c0b0140ac6c09c6c0524a592475824356240532334f1e7471cf432383622e331752921b202261c1361b0d50b0130a405a5402a140299400824278040277401704026440063401604025fc005e40a58402554054a4053a40236402344022c402244021c402124020a4020840207214064048240e7040e604055f200484044141c3640c3440c244051c405124050a405084050740082400804017840170401684065840c52428424022b40223402191f018402114020a4020040083c028220f804007d4027920c7740271205704026940065c0164c026340261c0060c165fccc5820a551ff4a404434043b2183a20836400351ef344002dc692c4002521724c321c4001b40013c5e124000bc010a4000908808c010740201c000040782415774156f4045b41558415554154e41542415411ce4041536415344152c401244151c4050d4150a405074028240258400564014d403464013a40239406364013340e284151f4011c4011a401124010d4010a4010340100400b4405a5402a1402994028640085c5e8442780c927e4007b40277401704026fcc96e40264400631cd6240a58402554054a4053a415392153840236402344022c402244021c402124020d4020a4020840207214064020440083c02824057dcce7b40279c967740271c736f4005dc5e5cc825bc9158c9655cc84a404434043bcd039ccb3640035c96344002dc962c40025c9624cc71c4001b40013ccf0d4000b0d30a40009c960740005c5e04402014048240e7040e604043941c3640c3440c244051c402124050a4020840583cce8242d7140e69ca6684055d405372113640b35c883340e2dc002bc8d1c40b1bc881a40b13ca40a4050940501c170040058400554004e4394d2034c40042400414003e4003d40036400344002c400244001c400124000a4000840007 16 6 8 10 2 6) (i - 528) t
  else
    if Nat.blt i 864 then
      if Nat.blt i 720 then
        if Nat.blt i 624 then
          (dagLookupFast 0x960f291a437c7878b21077a0b1bed579def20dd95b9ac718edf9daf8344d6462bfc963e2aae516094f1169a18a3fda7d90f151c8d38466e14cf6982e2f0a5548a3392321cfc323c529088e10081a302b4844907c60b240588005 0x4175843d564283e40d2740d1140d0a40d084175840d2f40d1f40d0a4010340d00417824197840c74428604025c40c5126e5040c4140c2b40c2740c1126d1040c0a40c084020440358407564024640d274031f4060a4070040082400804017840168402644065840c5240c424074126b404022840227402244021f4020a4020040083ce682273804007d402792727840075c327440269400654026126f604005dc5e5cc985840b532715240b4340b3b26c3a4002dc322b4002925b274000bc2f0a4000926a0840005c5e04415464151c44803400802657e4007b4026f4006b4016840267261664006340a584584241e3a41539268384021c402124020e40208402044020323602ce4584174b41743c9a4241b3bce5394001dc2f1c4001b40017400134000f4000940005c7303415394021c4020340037265364002d4002940025ce224400214000bc320a400094000540a59ce4584064f4064b40647c704640643cd63e4061d01e1c4061b4061740258402564033e4013d40a3644b204010a4025845b514013a4023940a364151f4010a401592625844b4bce3494033f4013b4013726136ce234401314032540121c701c44b0f40101c310045859c9a5880b4780b4343d3fcd33e41e3bc3027c301140c0bc300a40c0940c05267592665826456c3253c1447c3243c143f2603ec323b26336c9729c972125f20c320b01d0ac3209c3205400824008040178401604025c4065840c5240c3a402364022840227402244022340211109104020a402084020740083c8282c62804007d40279c007840075c5e7440271c00704006d402614005dc705840b53c885240b4bc884a40b3b4003725d364001dc321c4000fc870ec860d40001c770040082400804016840264401604065840c4240c3a4021c402124020d4020a4020840207400824008040178401604025c4065840c5240c3a402364022c4022b402204021f4020a402044020340083c8282c62804007d40279c037840075402694006540261c00604005dc5e5cc705840b53c885240b4340b3bc883a4003725b364002dc872cc862b4000bc010a4000125a002b0592ad582a9562a45329b4f2894e2864b1e83f1d03b29e362843127430177212691d25e1c25c132590f0d70101c004157c404492254041c3640e244051c405124050e40503224024157f415774157341558415464023e415364152c407284071524e144040d424004034e40636449204010a40e3e4053d21f3c423364592c448244051c4051640e0a40e00415574154f4154b22d364153540525255244151dc5c1c404134040f25403405014061c4050e4030a402564063640e204010a401004008040170402674065840552403512525040e3a4022b40227402202511e4020a400804026f4026c401604025f40a5840255405424053a4023640234402244021c40100407364012c415244071c4090a40080cdf7e4007b402774026f4006b4145840255405424074124e404053a402364022c402244021c4021a4021640256403464063641a304011c401074010024656402534014f401474024323f362313340529405212242022c1c4021b4021324c124020bc210a4020940205245802447e4007dc7d7b402792347740271cc76f4006dc7d6b23e58230554044b223424043b2573a256392533822b364003540025250244001dc0f1c40013c32124000f24f0e24d0324b02cdc5841557415474043fce13e41537c2e364152d407294262542621ce015cad0d4040123b00cde58c2c554044b40443ce0414043bcb73acdb36400354002d40025c39244001dc2c1c4001b40017400134000f23d5822f55caa4b22242caa3b2493922a36c7d35c7d25c7d1d01b1cc7d13c7d0f2480341d2b4021c402124020a4155b23c5a400554004d4004940036400244001c400124000e4000324602c2e39cd83640035400254001dc0f1c400134000fcdf032453724436c7c35c7c2dc7c292281cc7c1bc7c0b01a0a4011c401124010a4153923c3840236402244021c402124020e402032420240083c7d82402714026940065400372413640235c14334022dc142b40029c3227c2a1c4001b4000bc0f0a4094640a364082c4062440a1c 15 5 8 10 2 5) (i - 576) t
        else
          if Nat.blt i 672 then
            (dagLookupFast 0xfb3bda9ed4f7bddb1f4efd193387c9a7032bf0edb1ae46b04a72a906a11a6eb989a5a4912e2508619f526f71a6b5ce962856915434d411cc43210634104f67382cc8c3010b842a9c92c1e3464a10c42ac0890011 0x2a3592a258c705728a56c7053c7047c704329f3ec983726336c702dc7029c080b0220a40258402564024940636419304011c40111401034010040082400804027440073401604025f40a584405241e3a402364022b4022740224402234021129d104020a40208402044028329c8242875cec7340161c005f4025dc5e5b40259c7358c6256402534024bc034ac8a494013f4023bc703642831ce93042a214021d2721c40213c00114020fc030d40201c0400419494033d40136402344061c403034030044073401674026340258400564033e4013d2703c40a36419204011129a104010a40108401044025840a36401114010a41b584283e41a3d41a2741a1141a0a41a0740258402564033e4013d40a3641920401154010a4010840259c735828f564025340147402434013fc313e2983d28c36440294402129720296114020bc360a402094020540758448394150a4028243d734015c4025b2625a4005628e5440251401454024140a36419204151f2941e4010a401084010440259c735844553cea5140147402434023bc943aceb3928b364452946221ce51f4020bc040a4020940205461584183e41a1f41a0a43d59cea588033f8033b41e1d2911c41e1341e0f41e01c35004023641d2b4022440223402114020a4153940236402204021f4020a41d084003728f3640025400214001d28e1c40013cca114000f40001c010041458409464063e40a3d40a2340a1c4145840a3a4143940a1c40a5928c58406474064340a3728b364062d40629cc3244060bc080a2995929558c9b4b29049c753fc033b293372923628d34c0331c7525c032128a1cc9b0f0dc010210040758415564153640d1f4150a40800400824008040178402774025c4005b4065840c5240c3a415392883840236402204021f2621e4020a402084020440083c8282c62804007d40279c0378c8a77402614005dc705840b53c8852c674d4004bc5e4a40b3b40037c323640025400214001d2871c40013c5e114000fc5e0d40001c0100417824197840c7440d604025c40c3940c2b40c2740c0a4020840c0443d83c9f8242879ce97840b75c887442871c997040b6dc5e6c800618005d40b372713640b25c882340b21c881f40b1d2851c40b13c5e1140b0fc880d40b01c110043d5644a5527d5444a3644a244481f44a0a40d084283e44b3d44b0a4180027c7640d4040d2643d7843d7727b76417738406782e634583928338458364282440c204581f2821e4130a2810880004ce83941737278364172d4172943d2546021ce71f4170bc340a82e0982e05458581ed454183e45b3d4581f43d110db0b4130a45f3645e0a41808418264585844b3a45d394581f27d1e4130a27c0843d5927e584283f8033b43d3727b36803251eb23803210da01c33004178243d7840c7440d6043d5c40c3926e3840c2b40c2740c0a40c0840c044174145c394171c4580344b584184a45b36418004175842c4643d3e40d2340d1c40d1640d1245859278581ea471d24340d3f2773e4583b2761f40c0b0200a40c0940c052805927f58c994f27a4ec884b1e93f1d13b2791d2751cc8813c880f0d90101f004005840056400524003e4003a4002b400274000a40008400044028241e7340167402634015c4025b40258400564033e4013d2703c4013a40636419204010a40108401044178243d784027440d6043d5c40c3926e384022b40c2740c0a40c0840c0440158401364061c403004028240c734016c4026b4015f4025b40258400564034e4014d2704c4014a4063640d30401114010d40100 14 5 8 10 2 5) (i - 624) t
          else
            (dagLookupFast 0xa1049e0c991496c992528e508c48898b86cb858582cb7d567950784474116cdd6a0b65145f185bcd57d0560751d14d914c0647d14391424540c63c5232e62e522ace2691254521501e4c1b0d1a43178b1684140a0dd909d0070b060405040014 0x407584154e4150a408004008240080401704025c4005b406584053a415392ce384020a402084020440083c8282c62804007dc0368402614005dc7058c675540053c5e524053b400372cd3640025c5e2340021c5e1f40001c0100417824197040d604025c40c3940c1940c0a402084050443d83c9f8242879c997840b75c5e74ce968800618005d40b372cb3640b25c5e2340b21c601fc880740b01c1100427b4427b2402aa400a64029a4028a400864068240b7c40b5c4004540041400194000a4000840004400584004e4003e4003a400194000a40008400044028240c734015f4025b4025840056403462c1444063640107401004178241970428604025c40c4140c2340c1940c1140c0a40c0840204403584074e402464060a4070040082400804017040168402644065840c42407412c5404020a4020040083ce6822c8804007d2c0704026940065402612c7604005dc5e5cc985840b4340b3b2c63ac32194000bc3b0a400092c40840005c5e0440080402744007340a584405241e3a402364022b4022740224402234021129d104020a402084020440158401364061c403004028241e7340167402634015c4025b40258400564033e4013d2c13c4013a40636419204010a4010840104402832c28242875cec7340161c005f4025dc5e5b40259c7358c6256402534024bc034ac8a494013f4023bc703642831ce93042a214021d2c01c40213c00114020fc030d40201c0400400824008040170401604025c406584053a402194020a402044020340083c8282c62804007dc0370402694006540261c00604005dc5e5cc7058404434043bc603ac86194000bc010a400012be002d4832d3822d280c847dc5e792cf78c84752cc742bf68c5e61c845d2d158c95532ca52c953b2c9372c336c842511a23c84212bd1f107070de01025004157c4197841e512835041e4141e3641e2440c2041e1f2821e41e0a40c0841e04415804157fce57e4157b4156f4156b415584154640742407412b64046b394151c4151a407164240043d3e4483d27d3c4481c44b1a4250a42500415572945641553415474154341537268364152d4152944225442212b91f4150bc470a442094420544801400804017840277c947640274401604025f40a5840c5240c3a402364022b402274020a4020840204401004153e4073d4071c4090a448044150040080cf07e4007b4026f4006b401604025fc945e4145846a42407412b6404583a4021c4021a40216401002ac564025340147402434013fc753ec943dcef364692946921282204020bc040a402094020540101c3100415564073640d1f4070a40600402564033e4063640d204010a4010040080401784026440063401604005b406582815240c42415412b340402364022c40228402272b2264020a402002ab802aa7e4007dc827b4027929378c73772927640075c827340269c966740065c82632a35843d5328052446434583b2bb3a2ba392b83840037267364002d4002940025c5e24400212b7202b51f2b41e4000bc010a400092b10840005c5e0441559ce5584154f4154b4154740743cf2414673f4683bcf3394151dc3a1c4151b40717467134680f467012a000cee5845d4b46643cf2414653bce73a4001dc391c4001b40017400134000f40201261002a258c9f5327f52c9f43cf13b2af39ce63726636c822dc8229c8225c82212ae1fc020b0240ac8209c82054022740224402234020a402004155b2a15a400564005528e544005140045400414003640024400204001f2ac1e4000a4000840004c933940037265364002d400294002540021cf01f4000bc010a40009400052ab372aa36c623528d34c6231c6225c62212731d2641cc6213c620f0dd01023004033e4010a4030040178415392a1384023640224402204021f2a81e4020a4020840204402584033e401114010a40159c68584033f4013b401372a636403254012140101c130040083c828240271c03704006d402614005d400372a73640235c0334c00332a53240031c5e2f40225c002340021c5e1f4001dc321c400134000f40001c010040a8040a7f28b7e40a7b40a6f40a6b424682a06640a584063e40a3a41439cef3840a1c4061240a0e40a59ce45840a4f40a4b40a3f4143bcee3940a1dc381c40a134140f41556415364481f4150a46456409364091f4090a448592a1584254fced4e4484b4253f4483b424372a03640935cc3344243140925424214241dcd61c424134240f42401c3700 16 6 8 10 2 6) (i - 672) t
      else
        if Nat.blt i 768 then
          (dagLookupFast 0xe789c627822ee87db09ac2b425e744c9958e17026de48b7176622c4255cbaa074b267a74e8397971f42323454489070241ec63b887700e819ba5b6836910c6318422f845b10aa313a6a48b43967b30b50911619241f4c2660013 0x41c56cf65441c1c40f1241c78cf67641c6f41c6b423392fe3841c1c40f1241c0ecf73941c1dc3e1c41c134230f2fd592fc582ea4ec8d47c8d430e50b02a0a40e1c4121140f0a4120043d4d4054140e2b4122440e232fa2241c1c4281240e0a40e0843d6f40e674056340e454051f2f91e41c1c4281240e0a40e0840e044053640e2b41c1c40e0a4054d40e3e4053d2f73c4233643d2c43d244051c4051640512428461fc3d4282f13e074160043d4f40e471fb45405432f61f2eb1c13d1b43d132f5124050bc3d0a405094050543d4d43d3340e2b4052741c1c4121240e0a40e0843d6f43d4d40e45405414051f2f31e41c1c4121240e0a40e0840e04458554233640e2c40e244051c4051a405164051240f1c43c1540e0a40e0046c3540e2d40529cf61c43e1b40e134050bc220a405092f0084050540f1c40e0a40e002e24d40e4240541405272ee2640f1c43c1540e0a40e0043d4f2e14d40e47405432f11f2ef1ecf61c13c1b40e134050bc220a405092ed084050541c4d4231f41c1c41c592eb5840f4740f4341c37cf63640f2dca82b40f2940f0bc3c0a2f8592f458cf5472e045ca63fc713b2f2372ec36cf52dca6251f823c71212ea0a138090e4010290043d5644a3644a244481f44a0a40d084283e44b3d44b0a418002e27640d4040d2643d7843d772e176417738406782e63458392e838458364282440c204581f2e71e4130a2e60880004ce839417372dc364172d4172943d2546021ce71f4170bc340a82e0982e05458581f6454183e45b3d4581f43d110e30b4130a4585844b3a45d394581f4130a2e20843d592e3584283f8033b43d372e136803251f423803210e201c33004173642c0a42c004175843d564283e40d2740d112df1040d0a40d084178243d7840c7440d6043d5c40c392de3840c2b40c2740c0a40c0840c044174145c394171c4580344b584184a45b36418004175842c4643d3e40d23cf42240d1c40d1640d12458592dc581f3471d74340d3f2db3e4583b2da1f40c0b0280a40c0940c052e5592e458c994f2e04ec884b1f23f1d63b2dd1d2d91cc8813c880f0e1010270030759305582ff4f2e9461f13f1d33b2fb1c2d81a137130e00102600415804157c415704155841545415414053d4423941519442114150a4008040170c946e401604025f40a5840c3a402194020a402084020440100427b2c92b0427ad402aa400a9c73a8400a6427a5c82a44029ac7398400914278d40a8243d7c4415c4155b2d65a4005840045400414003e4003dc5e3c4003a400392d5384001940011c5e104000a4000840004c91824177dc9f7c4176541b5dc935b42759ce65842747c824542743c82414273fc823d4273bc8239c8219c82114270bc020a427094270542759c925842757c625642753c6252c62464273f4273b427372c83642725c622342721c621fc620742701c090040a83c918240681c70804067dc707cc70704066940665c906040659c985840647c704540643c7041c70194060bc080a4008240080401604025f40a5841e3a4022340219402114020a4020840204402832d08242875cec7340161c005f4025dc5e5b40259c7358c6256402534013f4023bc703642a21c000740201c0400 15 6 8 10 2 6) (i - 720) t
        else
          if Nat.blt i 816 then
            (dagLookupFast 0x88c9858d82cb7c5a7ac678c8784276487409718a6f0a6dc56a4e69c2664e62ce62035f8a5e845d845990568c53cb4fd04a9546cf3f9d3b5136542e212896254d240521c91e0f1d041b081947158f10550d0d0ac90a4208480648060104080010 0x401584024e401494033d4013640234403234061c40300402824007840273401674026340258400564014540a3643d204011132e104010a400784027340167402634025843d5140a364151f401114010a401084018332f82c9c704016dc036b40361c755f4015dc035b4015932d584284bcf5494033f4013b4013732c36c9c344013140325c752340121c701c42a0f40101c13004016740263402584010a401084010440259c2c5840147402434020bc210a4020940205407584150a4028240145402414151f3281e4010a401084010440259c2c584014740243ce51f4020bc040a402094020532a5932958c753fc033b3273732636c7525c03210eb0102f0041c734016f4026b402584005640a3641c204011c401124010e4235840f3e41c3d41c2f41c1c40259cdb5831c56402534014f4024bcfe3641c3142321323204021d02e1c402134020f407584151c4028241c7340056cd854402514014d4024940a3641c204151f3211e4011c401124010e40259cdb5841c53cd5514014f4024bcfd3641c3142321cdc1f4021dc231c402134020f423584231f41c1c41c59cd55840f4740f4341c1d31e1c40f1b40f1740f0bc3c0a31b404023641d334021c4503646f334221c458044223731b364212d4212943d2545821cff1f4221dcda1c4211bd0019421174210bc4e0a830098300531a384003731c364002d400294001dcd81c4001bcca19400174000bc070a40a59cfe584064f4064b40a37cfd364063540631cc3244061dc421c3245932258ca84b31d49c7547c03433203731f3631934c0331c752dc03293181cca8170ea0b02d0a4028240e734016f4016440263403604015f40258400564033e4013d10c3c40a364013340e204011c401124010a4010840107403004028240e734016f4015c4025b402584005640a364013340e204011c401124010a401074010440183316824126dca66b40369c756740159315584124bca64940347c75454013bcfc3acfb3940137c9436c9c34401314032d4032540121c701cc751940e0fc750a4010940101c7e004008240080401704026440a5840255405424053a402364022c402244021c402124020d4020a40208402074028240e734016f40368401674015c4025b4025840056403464013a406364013340e204011c401124010a401044010340100402833138240e75c717340171c036f40169cfc68cfb6740259c7358c9c56402534014f40147c7546402434013f4023bc033ac7036c03334052940521c7120c031c4021b40213c03124020bc040a402013120037959369583584b34d4933147289453143f3113b35e3735b36346343423132b2d201251d8213341c325191780f3170a142090e70102c004587f405782f1764046f4266b4235845856405464053e4041c4041a40416404124044e412464053640e2340e0040e4e2f04c40e3e40f3640d3440e2c43c274050a4050043d572f34e2ef4c40547404432fe362e83443f2d4052530e244040bc200a4040930d084040540e464051c40e1140500426704126840e5f4055130b5040e234051f40e0040e4e2ee4c40f3640d3440e244050a405003017740e702ed6e405644046340e604045b404413094040f362e63440e2c43c274050a4050043d79300772f2702ec6e40569cc86740465c6e6330f3930c382fd362e5341412d4052530a244040bc200a404093080840405c6004cf758ce85645c4f404474043fcfa3e4261dc3f1c4261b4261742613cf9124260f306392fc362e434c9a2dcb725c1e0b02b0ac6e09c6e054282c42c0043d4e4283e44a3d40f2344a0a40d0844a073040643d7084067458393033840f234130a4360843d042e26e43d702e16e43d6746d6345839426234130a3010843d8330282cf5682e06642861c995f8005dcf85b43d5930058cf5468003f1fd3d8003b0e601c3300 16 6 8 10 2 6) (i - 768) t
          else
            (dagLookupFast 0x89a3845582877d557a8b780a71d970466d4c69ce678964cb628961c35e4e5d055a8a56cf544a53054f8e4c8c4a49468f42903fcb3ec43bcc3617334b31c62e0f2acd274e25c6248523451e151d431bc61a85161211d10e4e0b4c04da0307000c 0x4028324d8240e7535673401712936f4016940265349563475440253c73514014f32c4d40147cc94540243c734133e36327334052940521368203671f3651e3201c4021b40213362124020bc040a4020935f0840205c030440759ce05841557ce5554154f4154bcdc36415354152d40525d03244151dc471c4151b40717404134040f4150b33b0a4050133a0040145402414151f33b1e4010a4010840104c735924858d025335551c944f2924dc9447c734333d3632633cae29cae2135d1f31f1cc731bc73130ee0b0340ac7309c730535c01405824053935438440334012b4052741c1c4401240e0a40e0840e044196f40e6740563405584051f41c1c4191240e0a4010840e0440e8335a8241969c9b6741261ca65f40e5dc715b40e59d0258428474123f40e3b40e1d3591c4401bc9b1941213c751140e0fc710dca80a4400940e01c40004053641a3341c1c4121240e0a40e0843d6f40e674056340539357384053643d3341c1c4121240e0a40e0840e04cb73940537c283646135cea3340e2d40529cd51c4611b40e134050bc460a4050940505405584123e40e3d41a334052741c1c41a1240e0a40e0840582405393543841e3340e2b4052741c1c41e1240e0a40e0840e044045840e3e4053d4233641a2c41a244051c40516405124615841a2f41a0040559c285843d4f40e47405433521f31e1c41e1b41e13351124050bc3d0a4050940505461584183e41a1f41a1141a0a43d59cea588033f8033b41e3734f3641e2541e2141e01c35003565935558cf547ca63fc713b3531d3501cc9d1b34e19ca613c710f31d0ac9d090ed01033004004d4004540041400364392b4001c400124000a4000840004402364022c41d23402074020040037cdf36400354002d2042b4002931c1c4001b4001334b124000bc0f0a40009400054155b33b5a400584004d400334002b400274001c400124000a40008400044744141d3641d3341d2841d2741d1c41d1541d0a41d00ce53940037cdf364003528e334002d40029cd81c4001b400134000bc010a40009348084000534c3734a36c9c2d28d2bc9c25c9c213491d3471cc9c1bc9c1320211c9c0f3190ac9c090ec01032004008240236401334012b402274022440223cbf224021c402124020a4011c401124010a40100402824016f4015c4025b3445a4151f33b1e4011c401124010a4010840104402833458240169c0367401614025d40259c7358401474013f4023b4021d3431c4011bc751940113c75114020fc030dc030a4020940201c040040a7740a6f40a6b414584094640a364082c4062440a1c4061240a0e40a584064e4093e40619338104060a41459cde5840a5740a4f40a4b33c46cfe3640a353372c40a253402440a1d0311c40a134140f4148240a7740a5540a4d40a494094633a4440a364082c4062440a1c4061240a0e41459cde5840a5728b5540a4f40a4bcfd3640a353362c40a2540a1dc381c40a134140f407584094d409364091c409124090a407584154d4151c403124150a409584084d409334081c4080a4095933c5840847cc3454083f4093b40e3733b364732dcba2b4122540e214091d33a1c4081b408134090fcc30a4090940901c4400408364083441400409584095641a2440811338104080a40958461554061f472114080a408593375842b4fd014d4194b4143f4083b408373363642b35cba34408314142540821419134190f40801c43003415933f58c704f28a4dc7047c704333e3733d36c7035c702dc7029339243181cc701b33512c080b0300a44073401674026340258400564033e4013d2c13c40a3641920401114010a4010840104440734016740263402584005640a36419204011129a104010a401084010440183333824196dc9b6b40361c755f4015dc035b40159332584194bc9b494033fc753d4013bc033940137c9436c9c34401314032540121c701c4190f40101c130041558401244702344e114150a47007409004028243d73400564014540a36419204151f3301e401114010a4010840104 16 6 8 10 2 6) (i - 816) t
    else
      if Nat.blt i 1008 then
        if Nat.blt i 912 then
          (dagLookupFast 0x97d5264e434c72a89690daa124bfb57e0af5b5e343a13705ed4658ed31255e9eb6396632b4c516a93f923222cd4488859cfa89dcc3a4a6cc0d3318ec2d2655a4a1511b4220a39d46858b8c15ca21d03d307240a9e10281840018 0x404824043941c3641e3441e2440519405114050a402084050440583cce824287140e614055d4053738e3644135cec3340e25c002340521c601fc8d1ccec1a44113c6b0740501c17004394540036400344002440019400114000a40008400044155b400554004540041400364003440019400114000a439084275938c584274fc624d4273fc623d4273bc62394273738b364273542725ccd2342721c621cc621a42713c620742701c09004246840a5840a56409464063e40a3340a2340a1c4061240a0e40a7f40a6f40a6b40a5840a564094640a3340a2340a1c40a833898240679c707740669c706740665c706340a5938858406574064740643cba3ec7036c70344062dcb924c70194060bc080a40219402114020a4020840204402833868240161c005f4025dc5e5b40259c73584013f4023bc000740201c04004008040a5841c3a40233402234021c402124020e402833848240f75c8d7340169c006740265c5e6340259cdb58c6256402534014740243c703640f29c00194020bc230a400824008040170401684025c40658402554053a402364023440224402194020a402044020340083c8282c62804007d40279c037040269c0068c7058c5e55404434043bc603ac5e36c5e344002d40025c5e24c8619c5e1110d104000bc010a40001382003998339282c6b7538d73c00712cf6fc00611215fc5e5d3815b3905938f5838a56c5e53c004fc003fc5e3b3873638533c60213831c2bf1ac5e1310a070f0010360047c4a40e3647c0d40f0a4120040e74354724196f40e6740563405584123e40e3d37f3c4052741c1c4191240e0a40e0840104440734036829a664015f4025b4025840056403464063641930401114010d4010740100443364122f47b1c47a164760a47600407584154d4154140539407364012440e2337c224071c403124070a406004028240e734016f4016440263403604025b4025840056401424033e406364013340e284152737b264011c4011a401154010a4010040e7535a73401713326f4016931567402653136340259c735834c56402534014f40147402433413632a33405294052137e203241c4021b4021337d124020bc410a4020937a0840205c0304405584792741c1c40e0a4048240e604055f3785e40449423364402c440244051c4051a40516405124020e405584052741c1c40e0a461584284e4284641a1f41a1c41a0741a0040559cb75843d4f40e474054340e3fd043e3763d17a273231c41e1b41e13375124050bc3d0a405094050540082400804017040a58440524403a4022b40227402194020a4020840204461584284641a1f41a0a41a0040259c395834b564025332e464013f4023b34036440313723044021402134020f1450740201c4800478364773040e204431c4430a4760040358402464054537044403364012c415244031c4070e40a0a405044150040082400804026c4016840a58402554054a4074936f484053a40236402344022f402244021c4020a402044020340100402584025640a36401334011c401124010a4750740300402584025640a364013340e204011c401124010a40108403004008240080401604025f36d5e4145840255405424023d4023a402364022c402244022336c224021c4021a402194010a4010040167402634010a401084010424d592485834a563455332d4f206471d94333f36329331792937721374203221c1441b37313371120ef0b0350a36e0936b0536a014058240e74357724196f415524052741c1c4121240e0a40e0840e044078241577415554154d41549415364152c401244151c4151a407164090040158449494072c4061c403004075924e584154f2944d415474154341537ce536415354152d415293211c4151b40e13366124150bc470a405094050540e01402564034e4063640e284010a4010040358405414060a4070040282412734016c4026b3646a40056403464013d4063640e304072f3632e401114010d4010040258402564033e406364013340e284011c4011a4010a40100407584154d40539407364071c403124070a406004028240e734016f4016440263361624025840056348544014d40142402414033e40239406364013340e2841527360264011c4011a401154010a40100 15 5 8 10 2 5) (i - 864) t
        else
          if Nat.blt i 960 then
            (dagLookupFast 0x8ecb17b21aac1cc824b0025f653d8a779cec95cc6b9236edcdb15a4930de5e1cb821636aaae52d49f35316a509469c87ad064a0823e947350d969a2833486490b9815cb27de47448358f0b1cca33345f38a0f0e3017a417c0017 0x4154e4071c44c0d4070a40600401704026440063401604005b415413be404021c4021a402154020a402004027132770c736f3266e40269c966740065c82633c4393c1382301c4001b40013c5e123bf0d4000bc010a400093bd0840005c5e04c2e36415354152dcf22748025d141f4151dc3a1c4151b40717480134800fcf2414001dc391c4001b400173bb3922f1cc821bc82133ba0dc020b03d0ac8209c82053bc593b95838547325462093f1db3b22e0a124090f60103c004157c41c782fe5041c4941c3640f244231f41c1c40f1241c0e415804157fcdc7e41577415734155841546407413b34047f39415364152c407284240041c3ecf63c4233641c2c41c0a41557321564154f4154b22d364153541c253b51f4151dc5d1c41c134230f41c014153e407364090a40080d0e7e4007b402774007340160d135e4145842342407413b340402364022c40228407564033640f274031c40a0a40080401784026c4006b40168400634065840f5240f4a407493b14840236402344022f4021c4020e0930c4020a3ab803aa7e4007dc8e7b4027932078cdb7731f7640271ccb6f4006dc8e6b3a0582fd5241c4b4233b3b73a3b6393b43822b364003540025c5e243b21f4001dc071c400133b0124000fc5e0ecdc584155741547d11414233fd123941537c51364152d407294232547f214230139d00d06584235347f43d114140037c50364002d4002939f582fc52caf4bd103b3ae3922a36c8e35c8e253ad1fc7f1d03b1cc8e13c8e0f3a9624155b39e5a4005640055cd8544004d4004940036400244001f4001c400124000e3a840d0f39cd8364003540025d0e1f4001dc071c400134000f4225642255cda544224d422494223646b27421244501f4221c421124220e45804cda36422354582dd0c2742225d0d1f4221dc4f1c47e1b47e17422134500f46b0546b37d0c3647d3547d31d0b2441f1dc4c1c41f1b41f173a9373a836d0a3531a34d0a2dd0a292291cd0a1bd09133a70d0f50b03a0ad0809d08053a6383ab373aa36c623531934c622dc62292281cc621b0f40b0390a401784153939e3840236402244021f4021c402124020e402584011c40159d07584034740143401373a3364032d401294010bc580a40083c8e8240271c03704026940065400373a43640235c0334c00333a2324022dc002b40029c5e27c2a1c4001b4000bc070a40a8040a7fcfd7e40a7740a734246839d6640a584063e4143940a364062440a20cd75840a5740a3fd063940a37c4b3640a254142141556415364231f4151c41c56409364091f4091c41c5939e5840f4fd054e40f4740f434243739d3640935cc3344092d42429cd61c4241b4240bc4a0a3a05939f58c705731856c704fc704b39c3e22736c7035c421d0381c3af593ac583a5563a1533834f3174e207471da4339b362fb3017b292261c1231b0f30b0370a405a5402a1402914008d4278040a58402554053a4023640234402244021940211c00104020a402084020440e604055f4044141c3641e3441e2440519405114050a405084020440080401704065841e524022c402234021f29d1840211402074020040136401344072440a1c4030a4008040a58402554054a40349396484053a40236402344022440219402154020a4154e4023e4073641534401244070a4060040080401704026440160406584025540542415413944040236402344022c402274020a4020038c804007d4027936a7040269400653895838655404434043b3983a384362c2344002d400253972410f19395114000bc490a400093930840005c5e0441577415674156341536415344012441519405114150a405a5402a1402914008d4278038b7e4007b40277402674006340a58402554053a41539391384023640234402244021940211c00104020a40208402044057dcce7b40279c737740269c736740065c826338858c7355404434043bce539cdb36c73344002d40025c7319c73114000bc010a4000940005 15 5 8 10 2 5) (i - 912) t
          else
            (dagLookupFast 0x961925b62fe4507869d06b60543f2c7b58e9e9c85b8656dd8d15598532a362d4bbd16c5ac2b532aa12936625a9491289c4fbc1d5138ce6bb0d22986f2f4c5b98ac5923b22cc3cc87238c1211f215741d6836205c805b00910009 0x40ab82055bc528dc8156740ab1a0553902a8a826231f7912054710b01a8150a4003c221dcd006d080056401a32004f500c6c8032f413142004590021a8010a40080209ea90014a8019a4014c8a4e61005228008d413c00f6df9000f680170401378cb1b9004ce800634052c20f52907a74815391f71c20088c7da448021c40109200835004148020840102200d390146c881304008e200435002148890840abc2055df1caec8156f40ab5a0551504c7a3eb3c40a9b201c9d0d63e8151c40a8d202401001008887b400b8202961002a28264a40a9ca008c10044e8021c40106a008290041080256443a8a009050146c8151f4008e20042900210800804003da009bd000d680160c4a2f20516100e828022b1f4112008710043480080400b8200991000c68005b4032c0c052902a828021c4010aa00829004003e2804003ee209ed004e23cf70c39b78a49b9004d38966740032e2098c7b0b03004a42321a160ec7d4723e92311a0e20006d000263e70d40005e00429000123e60840002a0556c7aeb48004e40022a0008d000388001240006a00029000108000440aa722188d02a388480d40a8520556c7c6b48004e400268f35310008a8004140011a000710001a8000a40004209d647c8b082747c4e23618914798888273fc311ea09cef0c472827371f11b209cb71385882725c3111a09c870f8148270941380e02401001048017040a9c8f5ce1004388021240106a0082900410802044012c200cf90021480159c342c200cfd00276801371ef9b200c950024280101c098020020f1050480269c01b4200985000ba800371f01b2008b7006598002b1ef152008970004680021c2f0fe0c8290001280001c008020556c7aeb48004e40022a0008d000388001240006a00029000108000440aada001390009a28e4c40022a00105000468001c40006a0002900010827591ee2c209d1f1388d86245146a2209cff0c47a8273bc311ca09cdc7b66c8272dc4e16209c970c44682721c3e05209c2504e03809004053c2029bd048d080a3d4051b2018910283e80a1c40309202839014f080a77145bb2029bd014d6824681eb332028f50146c8141f4050e20184902ab08154e4011f2120f509c468151c42406a054290900e81558432272191090c8748063944291a024710121a8090a4242c8f5d6104a8f8ed464129fa120ef22c74824371eb1b2090b7174588242541210e358290481282401c1b80202a0c7b30480671c383861c1bc514dc80669c3833a019970e0c7890601eaaf2029647b0b08064fc382720191f0e08a80643c5d1f62607100c368060bc0405200a09000f03ce7640139a0059d004c6802584002b2005150067c8013dc189e2028d907a40801111970820042900eb08012443811a1c04502a148700740400200a0907ae680056400a2a028d9032408151f1e90f2004450021480108400822009590146c8011140085200c010050483d73400ae20096c7a0b4800561e6aa2009450028a802414051b20547d002228010a400842008d903a568022440111a0084500414815394011b2008810043e8020a40e842000dc79c6c8002540010a0007479a3880013c6508a0003d0000380100400c18f4e09050db8f56b401b0a00575002b23d158c4e270f313100297803494019fe1d4f500277803394009b8f3cdb138688013140192e1d48d002438701c41507a0040702600802584012b200cf900c6c8842040085200967116b18675640129a0051f0ea8c802434009fe1c0d9106539152844190a0082c794148020940102a00807008008075840aa72008f900e388480d40a852028010010480080400b82005a1004ce8025c4002da019610769481e3a40a9c8f20e1004388021240106a00829004088020340041e20a0b0c5008007d40138e00dc1004d380068c2f33e1c1631f09486d43c2f1ea000ef0bc758321c4000da0004f0bc2585e111e48820002f00214800011e38010160c7e1043e178c2f3a8f75cf000d23cb68167b38a259b000c21535fc2f2e8f196c7d8b23e5581ed2b61794f0008e32b46c001f882cf70bc763d43617f946288844661585e0907b8080f80102af081577c72bb2055bd02ad68153640a96201c9c7804c8811f40a8e20546900e2c8490a441042124f87867884c1c4260d20553c6509c8154740aa188c87102a36881131e106a0542f08e148810944082a054f900e388026f40035a00583128bc807411e0202008710043480216 15 5 8 11 2 5) (i - 960) t
      else
        if Nat.blt i 1104 then
          if Nat.blt i 1056 then
            (dagLookupFast 0x8c5311ba13841c58289019df09bbf1768ae3cdc32372a6cccd52594b2fb75d12af594e82982514e994d218a2113fe273e0e131a4f32ce5c4cad594c7280c4aac9311203219439cc6858b4e1490261843486cd0bce10b807d0007 0x320cb081457c902720511f24e7c81437c2b9b2050b50105239f58c48ab8a895b1229e40c46c489f88f4db1226b8912520f0f83e8740843989113c9307a121dd01ce08056f2093720159d008c680e4e40e1b2120d101c488051c4028920143500a148050840282200d390068c849284008520040100a6c81c1c4070520382101c7c41a3c4119b2038b1090488051c4028d20555d02a9e33b4e40aa3a0550c73c6c815351509a2054b500a4a41b2411e0e20546d008264190d40a85e11c2900812804054123ba039c1012aa8094e404a68ce9310128a824414121b2090d1048488241c4120920903504814824084120220255501c7c80936404922024710c8ae3d655402a790453900a8e804431ce9b2090d4540688242d4121288ec71048368241320b06a0902f0ac148240941202a15cd90ac388560a42b0020156104a9a805414029b20489101c464142240e0e20944901c1480558412a6a0707112c2480e0a407022015610c89a80e3a4029ce494e10c8668052740e0e20382901cb241358431a3e3b5150247e80e3b4071b9048d90c65b8ed2b40912a038872483e80e1d2088e20a06d0242680e0fc828520942501c038550020e2c90616323c9e3d54dc922390411b2487f8c23b20b9b9054db1746b8ba2d19c9662e8971204239c1cc480d8a7c6b1202623a0ac4804e204040820088556442a8a255190e47a8282c4390b21c8350e41487200412402185fc7acfc8247b404382025bc66cdc8096741231a0f5390107c83d3a4031ce48ce110a4640e224048e2024490121a8090a4048420241102e9f91f4e40ba3a05d0d0127e8583bc911ce4848f1ba388241b41209e48035048178540a41204a090151286c8930040bac2095590507c80d2740688902c4101a1483d59c8fac20695f202ac8285340d27e479390509702f3f8179da030dc8146c80c2540610a0304d0181f91d0d40600e14c0081ab240c58c8e2b8f555b11ea78b94719aa362e4ff11e7791b2d20496646c97236422390ac4784e200040800041f5920eac0f515c70e9e3344e106a387710c81e7c39b361689a8a78d02aa5a4082411c0e04946c1f21603f0a40ab82055bc7a4dc8156740ab1a0553902a8a8023e41e9ee468f107a463ef2240a8e21603502a1483d0741200209ea87c950800a5400cd200a647a3308029140046a09e01002e0802674052c20f52907a74815392031c20088c7da448021c4010920083500414802084010220ad186084c80d1f4068520340d01a008157c40cb820a18103cbe3034840f20a03c8d03c3881e1240f06a078290181081e07202032078110069c889454051b2138c1002388010d400852055e102ade8006042c2fe4657902a8a3f84442c1e9008f102a6c8152c403938fd8990d63e8151c40a8d201c590b02282400427272248f90907a84e364271820849d09c388480d4270521201d102008913642f08a178290301085e071fe0322400111a48825234108e20842904a0e8720041ea321211507a7c3ff3c424158ff8890903884b1a4240c8fec6104a1485b1c4478020a0907f8448180a4382720a0f90907a848234240e2120550901a3fb0c4240520940102a9e3304e40aa3a0550d07a7f8673ec8b9e90008c46e388151b421098ff43502a179180a421048fe81d0840a84801c5d002085390428a8873e41e9ea084c10424e8211c42c06a0842907a0e88500400402005c1004ce80a58400a8a03d2901e74815391fc1c2008c10044e8021c40106a008290048c88e4540a9f2238ac7ea448071c4470ca0242911a4888c234108e2084291180e872004012b2005150146c88b2040a8f8fd479002388010a40082200201004de80160c4a2f2051610d484807411fb202008ac7e8448021c4010d20085902a9c8023e4038e20343500e1480d0740300200201002e080264400b020196106c9480c4240aa08fc901004388021a4010aa00829004003dc804003ea009c465ee080269c4b33a001947b2b03024a42321a160ec80674401391fc9c0fdc8c46a388001b40009e178487e61a8000bc29052000247e21080005c2f02201d1900e5888a234030e2204590061480300 15 5 8 11 2 5) (i - 1008) t
          else
            (dagLookupFast 0xa37f431e7874c9494a5261a415c7858dcb1536179bf5d79e6ef25d07382f6aaec961856ae72599ab095565aa2552129d3922c22eb40e87da0f249b7734925fccba295cc281c4ba4951110d1e5e363456b077b0c1616101e7001e 0xc93416209ff0dce88266d41332e4ad8d04cbb86d5cc472c209d5f104ac8274fc4127209d1d04e7f8823ec3e9b209cd504e5b8a12741392e2089104e3b8021c4138de2086b104328000bc2f0520000702c008014740121e3947d004178040a40104a008146b8e044d6e40134e2599d000cb882632251c9060e1000178010a400048220210000b85e0420eac0ee55460a9417c432311d9170e47586c2d3351569a055cb48b24a2471c0938d91584c8a41a1000b02385113c2489c0a44c0140abfa055e102aef8e57640ab7a055ad02ab08155640aa32008f902a6c8152c40393911c990083e8151c40a8d201c590069c803464031b2038a10021480100400b99125c90009c800464001ea000ad00050800234000fa00029000008153e4039b2004b102a488071c40a9ca008cd004388020a40e84201d8c88ec48005540026a001250007c4463c4001b2000b1000488001c4000d20005900ec61e5624002aa001390729a3484c400212001050007c800394001b2000d100058800274000e2000690002a8000a4000011296c830b4827571edaaa09d3c6929c38b4d1a3a6209d1f1248a827430f0a08eacd904e6a2ab3441396a09c94890482451c4138da09c4f0c4244450d41385e0242904e124440841382e1881321eb081557c49ab20553d02a8e8043fc951f60b8d902a6a8152dc7913a0989715a3e8151dc1d0e20546d00e2e8261341307e3c90721c6c8003540016e3c0910003b8011c4000da0005c884723aa36c491a8aa8d31245b892251220e62486f124264410d07f8581182b12413892052219b9100d87b46a38a2d1a3160838943c0423a51c1690d8aa4682ac262430a0930483f80408a00800a14014d2002670e73080091413c6a0556c878b48025540127200934856988024540020a000d900068800244000e2000490001a8000a40004200013252b680057c45aaa0013f1169d88b4d2152620011f1168a82743c4120e238d904e6b8823441396a09c970fa388271b41389e2843504e178020a41384a09c1502ae08155540aa7205534858988154540aa0a054d902a688012440a8e20143502a148029a40aad90f169004aa8024e4012690c1310048a800414001b2000d1000488001c400092000350001480008400022055e102ab08155640aa32008f902a6c8152c40a9390dc990083e8151c40a8d20545900e8c8061c4028b200c29006008027440039a005a1006a24395040115a008a1004468021f4010520080102a8c8153640a9620049102a388016040aa090dd010046c8022c401122008710043480216400b8200991000c681541044a02008d9004688022c40113a00871004348021540105200801004f2802711a1b82009a5000ca43a3920c1c0e90d90006a2a73440016a00094870482411c4000da0004f0bc244360d40005e00429000124350840002e17811001048017040a9c8f5ce1004468021c40109200835004148020840102200a0f1170480169c3ab4200585004ba80259219ac20051f0ea8d80045152a22004ff0007a8023bc2f1ce050290041280201c02002002090046c8013340095a0089d0043880212401052009610029a8151f2160f200471002248010a400842004110050788b82400b4a00585004ba80259218ac20051f0068a8013f4011da00874860388011bc3a8ca0044f0ea228020fc0186e00c290041280201c02002002090046c8023440112200865004228020a401042008110050788b82400b8a00585004ba802592172c20053f0009a8013fc001ea008ef0bc738001cc000d20084f0000e80201c02002054d902a668151c40189205429002de8016740131a009610029a8151f2160f200471002248010a40084200411004b382c58400a7e1a1350028e80243c948fe41c71004368021340105e038290041280205401412005350028a802414008e2004490021480108400822009610020080259c162c20053d0028e802431d18e20086d004264281240105e084290041280205215ac90a9630ea8f8753fc019d90a4dc84e6d8752d15295e1d497006423a20ac018483f4040880080082400b8200991002c0802364011a2008b1004488021c40109200829004108020740141e22e09002e280169c3ab4200977000b880259212ac20053f0009a80147c0022e00071004378001a40109e0004b02814802094010083f00087d0643d82c2f38e179a4684d185e61c422e90ecdc8686d85e3521919e178b485e5842d2b2131561789484847884210b58f8e8473108362a41ac420989002b108120fb01021802019e100ce0806674123020193500c94806454032090388900c388060a4052aa028d90105880a1c40a3fa051dd028e68247020b37202980842bc81458404a72029190147c81436405162050a1015023d87f4053c8cf9e0710ee33d7640538e245bd014da1df6b20bb4105598740b080a57151ab20293c81a8c80a3f2111f08f8d90146a80a25c381210807d0143b8381c40509e1c0490281f9280e 15 5 8 11 2 5) (i - 1056) t
        else
          if Nat.blt i 1152 then
            (dagLookupFast 0xca43c78bc606c153b9deb807b218ad53abc6a7529da79a4d951593c591c88bd88a85865184c683c47f13756770546c8f67d35ee456234c6746584505418e3dcf3c463811325731442dce2799264522ce1d17198e184514ce118d0f4908da0023 0x4039f2028710061480080400b820099d002c080a58402a9200d448fca08022b40113a0082902aac8154e40a9b21207d02a14809004004063c1f9000f6801784013be251d9002e03e86e40133a0018d014b083d524351d2054e48f87080236401052008210040844580220bf2001f7142f6802791f3bba009c719ede8006dc50b58d718089abc420581dfaaa0112d0088648242240a091fd007646c800354001691f4b08f6488001dc008e20006c8ea34800172338b20553902a6c815344009220547100a1a8150a403bfa01de100eef93e76403b7a01dad006c680358403ab20091902a7c8033640213a054910063e4761e4018e20544900e1c80a0a40a8420101102a064790240ac12055fd02af08156c40ab5a055a102ac68155840aab20553902a928023e40a9b2054d102a5e8041f40a8e205429048008153e4019b2004b102a488031c40505200201004ee8026c40035a005a1000c6801604052c20095500a948074923b242008d9004688022f4011220087100414827b2c4958209eb500152802a240050e1ce810012c82795c414a200a490012389690413c6a02a09000fe8047440236201dac8f0d48045c40aad91dd69000b080056400272001250007c800364001a2000bd000488001f23a8f20007100014800044000191980902af880e704012e0c25210088280f364061a20389100a388051240286a0142900a008078240abfa055e102ad88156b40ab420558d00eb08155640aa7201d248dc908023e4039b2054d100e5e46c2e4020fa01c7100e1480600401a32018d9092508010a400802038f85dc7880f364071620349100a388051a40285201d67256b08155740aa78d813902a8e815434039d8ec4d902a6a2b33440a96a014948e24993d1c40a8da0104c8e01a8070bc9e052010250080a80401c3800201d590066c812274018e2018290010080178401362001ad002d0800634032c20f1490789480749237242008d9004688022f23597200871004148153e4019b2004b102a488031c403052009590067c806364008e200201004ee8026c40035a005a1000c6801604032c20095500a9480749236242008d9004688022f23597200891004388020a40041e20a08889008007d4013c8f99dd004e235f7040032e1799318ac68026110a3020017718ab7870581deaa8c212900886473422392091bd01008763b0364001a8ac4d10005a1592c23693a00097064388001bc2f0d11a855000268000b001852000070020080782403bc201dbd00ed881560403afa01d6100eac8074e401232054f900e6c8042740a92201c71008328240a4020420101102a008008040137a009b1002d0801604012fa05161004aa8053a4011b2008d100458802244010e2004010010480080400b8200991000c6801604012fa02961004aa8054a403a0a008d9004688022c40113a008710042a8020a40080209ecb12560827ad40054a00a8900143873a04004ca0025904f2b882944014520022712d10814824003fa011d1008c88076323431201171000b080056400272001190007c800364001620009c8ce4c800244000e20006900032466184010020020f10505862804003ea009e5004e38037040134e1799d000cb85e6440130e001830bcbf92858c2f2ae18129008868043bc301d6178d90006b85e3440016e178b10004b85e241278e20006d0002785e12400058048290040380000221c01101f887cfa43d7b1f63c8f95dc720e235e701c7b78d6db8426d2212670f1b287898c83eb03bc55183a505f50c94a764a03a24e9c9248e075e6c2d4351581a0560b491e4a488241250e04a06c90a264831223d0684042c0941447409234841194148c80830672c5835e44161036af8f15640da7a0111d0087f8ce3ec551b2098d504c5b86e2741312e1b4930dc3e8261dc0d0e20986d04c2e82613c368920983f0da1c881454051b2204ad0283e80a1c440ac9185610989f93b4a42623a2050f1c2388001b40009e4c8350001785b0a40004a00017224b08685740227a0111f2728d93a3e4131be168d904c6a8263141316e2b4b104c528040b22f05219d5500a9a80e3e4119b21909100a388677f402bc2011df272ec8046f41335a08d610ceac8053e4021b20109d008488041f22f0f201071008248040e1d72c624d5c55ead8934fc49a3e3e4fc8c07c24936c499ae24cb48aa4f8b02522f8fe0e874092398931bc958be2c04f1601e44a0b20c0511740482a0080a3640215a0507d014388263722d9b2010d715a608042d41314e4e0710043680213c9b06a0082f26e148020940102e24609008fb86d7cc9abd9169eb16ed8804654022ee24d6d04e9f8824dc50a5209d1f1048a82743c4120e1f47104e3682713c5086a09c2f0041482709c4104209c15028b080a56404a32014ad0143993458c99ab20113f2549c803474019fa098748b0388261b4130ba0042f25a148010940082e2460b104fe82675c36ba64cdcc8aee4826654132ee24d6f11cb082757c412b62093904e8e8273f41396e208ad04e538822741385e0082904e1282705c88ac201d5d00e9e80447c992364c0f900e6f859364039aa00cc504c5a8262940205905829014b085b4240a9ca00871004079275842da9e4c5490b6868973bc981ca000dc8a86c8002d40014a0002f072148000940002907960774ab86e4bc372191550475a6d8a135c5096914c931063a0481cc508de2845d028b080a56404a32050d9008568141f40a0e201c2900c0192f58403abe4ad5900e9e80447c9523201cff25c6c8073541316e2b49d00e4b92c1f4018ee4b47104c368261740389a00c3d04c164510a40384a0981712606807010448062460b104ff86e7441336e1b5b3256d64506a41332a09977126b788e58413abe2095904e9f8824ec4724a09d1d04e7f8823ec3e9b209cd7104698a12f41396a09c971423e8271d0570e209c2f0041482705c410262080d0000208800 16 6 8 11 2 6) (i - 1104) t
          else
            (dagLookupFast 0x8699838c82457fca7bd0759971906e0e6524614f60055c4f598b584556c6529150494b93471241963e0e3b4b341d314b2e4c2d4429ce2903264b1fda1c8d1a491419104f0a58080904cd03c4000f 0x2056bb25358858a9402d120128715d40804994134a8c3dc904cd68235842c2b20151900a7c804364021620109c9044c804244020fa01071008348041640209201039002f882670409340c390100a728053640715a038a101c468051f4070520380101ca48052740e0e20382901c108057c40730128d7900892823364071620789100a388051a4028b2039c1004c880e60186a420110411280804394079b2030d101c5883c274028e20146900a2a8050a4028010f1f107af2805711b4382015a5008ca30c480bfa08edcd90826a2bb3442096a01494948482571c4020da0104f0c0244a20d40205e01829008124a10840202e18011002f03eb76400b82009bf206dc8026740031a02961098948021c40109200834900188020a401042008110d6fe8047741339a015805e2bc87f58402a72015190b07c804364021a2010c1008588050a40ac08fa9fd02af236778c72bb8d75d902ae38d06f40ab6e24dac76cb08155715d2b20553d02a8e490464021f927cf84ac6c8153540a969218b09024e47f264131292787d02a3b8471c40a8d91dc6900e2e4681641309a0983d00802417004133c2039c1008b08054d402a5201515008828051c44c09201434930188050a44c0420141101c008814e44ca32130d909246849001f7a720051c6cc8c8013f4011da130df2806c8492d24d94212495098422550a40104a00807008008057040e2c2015590849c8983e4021b2010ad02a4e8040a402022014010089c8123e4029b2038ad01c1483d5641ea72120d90901484b084128021615d00a9e8044b1799f0bbcf076a6c84235402969260b092e488041dc100e20106c92a348041740285e4902901c8c80e3e1781e2070d901c688122f4259220147100a1482682402bc2055b100ad081c584212b201539024928983e4021b2010d10085e8041f24a8f201071008148040440201a0140104d0480578402b020117f164bc823584212b2015190847c804364021620109d02a488041c4020d20106500a14805002252c9109607dcae3914f1b2a708551c3c8863b43616b1a8ae0d02b65a49c2524d12094c70254364991324b0684142c096144940924982907005006e08016fca0b720059d004c680a3640218200471002248010d23f06200429002108010440abc2055c102ace8154d40aa520551502a828151c40286a0542904800827b2c4958209eb5005443e9a04014d2002670e73080091413c6a02a09008f88017b248bd2015b100ab88155b2482d200135000948004540020a00071000248000d23e862000290001080004401be2039a061680804394028e20386500a2c80e1140286a0142900a0080378403b4200d7d0068a8034224520200cf5002728061c4028b200c290060080e464028e20384500a00803471b1a3200cfd002768041dca00e20146c9182c80513402078948290021280101c0980201d1900c3880300400402005c1002d08025f4032c201549006a248a5040111a0087d00400448804003e8fb5c1004d23626840130e2597d000ba42258402a992394891aa248b50185212014ed0005b85e2b244942000942b24680021c2f0f8940290001280001c0080200dfd006f193f76401b3a0058d002b08035640127201cf9014388030a40184200c1102ae08155840aab2055390047c8152b40a93a0542904800827b2c4958209eb5001528029ac39cc20024504f1a80a824003fa011d1006e6487724022e20556c90cb4800584002b2001390007c8002b40013a000290001080004403abe1913900e7e8033bc2f9b6190d100a5b8002c40392a0102f0cc148040940202a00c0727801862804003ea009e7000d0802614002ee1c1630bcaa8044bc3025619124908908043bc2f1b2000d70bc6985e2c40012a0004f0bc228000fc2f06a00007002008077c407302011250466c80e2c4351220147100a3480516403bfa01ddd00ee681560c72af201d6100e9c8024640a9f201cd900e688033041205200d390067c80a3640085201d5d00e9e8074b19d9f0eccd900e6a8052d2401611f09100e3b93c1c4020da0105d00a178ba0a 16 6 8 11 2 6) (i - 1152) t)
def s9Data : Nat → Nat × Nat := fun i =>
  if Nat.blt i 576 then
    if Nat.blt i 256 then
      if Nat.blt i 128 then
        if Nat.blt i 64 then
          decodeNode 11 23 0x92c004c6e00b0e01eb14802c380700600ea4d81c49603862000466e00b0e016c9602d63105ac540b70e018b1002d31d05b8700b8c501699b002c3804ec4009ccd813b1002831e04e64c008c7c0161c01d93603b2580758d80eb1002062603b2580798800e98f002c3802926c0500d80c01501892c028c520518800a013014314005e880480dc0101400f01c01e0660098c00681380231c01603e00988004b18008013004c8400cd080181400403e0060120080200080f800 (i - 0)
        else
          decodeNode 11 23 0x62a0fec601d64c03eb150753310ea0501e80f83a98e0783300ec6381d80a83a81904d6280e60561371082949f0529320a4c84148d08294980676420ce68419f0e034b1b06831c0ce664148c742949b0606360c18701898d830b1306031c0a4668150cd02c81a05992c0b66501680402c81305492c0ae650158c682a8080540420a403a1480a826c9e05001f09ac60138078268048010300978720080c42400c848c3800525811a4d8011940449330058701000d820015040 (i - 64)
      else
        if Nat.blt i 192 then
          decodeNode 11 23 0x33f09a6382f8cf82699984d33209a656134ca82698f84d92c16e63c134d005a82184d04209a6982c00d0580140b003f09be88223108444a08889351112582224d054b21088941146c8028f0e052ca00a462a146c642230e050ca00a093213ec54220cf44401a8886341346382680a84401a0980291118702424d84831489062012066c240c984818f0900281100502380744400e08801c116022220cc04480408803e09b2782180cc26c9607593c106c841d64b03fb1b07f (i - 128)
        else
          decodeNode 11 23 0xc381ff8841358d07e19a0fcc3f09be883eb0e0268240f894309b26a1340f07ae210f492c09a0503c812078b2184df441d18703a24f47449b0e86291d0c403a00707481f0e864209b2863864b070b210e1f441c72843898a870b1904d0301bec561371086c4a10d8f441b728436a4c86c0130d862a09b870359880269a184dc3818726c30d8d461b148c3620186c50338cd861b1a8c83341918703298d06498f0c83261878703198d062b130c431e186684135930601940c0 (i - 192)
    else
      if Nat.blt i 384 then
        if Nat.blt i 320 then
          decodeNode 11 23 0x92c2700384fbd109ce1c139028277e884e98809c9a11383322586284b188096b1012e0102678704bc07098e1c13031425e0684b80989682112c01f0020784a409094fa2907f4420f88441f0e083c9a90792c20fe884899088381812062023ec7c41d8808eb1910792c236c5441d88483e211119352232584441088881911102a222c6044807488b10107f44216628438cf08581a10c31421668441c0708498a10832a20e0260040f08101810401020401840bd1426fa204d (i - 256)
        else
          decodeNode 11 23 0x3c2fc0205fbd14aefa215d92c2ba0605ebd10bcb2115d62a2ba0605d9880aefa21700242e78705c64b0b899a1700422ba6285b8070b600416c03e2bb2585a80a8aeb1016801e2ba0125764b0af32115e62a2bc060589880af32016003e2bc054578020ae81380103c2b32605680d0acfa292cf442598844b30e0967a215494225806054a4b0a7b1015032829f27c4b24b0a6c9912c92d25988451c0f8a381914702928f2584b0070a2fa21436202866844b3d149c018140 (i - 320)
      else
        if Nat.blt i 448 then
          decodeNode 11 23 0x1d3020606fb0e4d561c1aa92c37726c6ab0e0dcc961aa629354c406a8c50da9931aa62036663c6a8c54d549b1ab92c356c526ad880d58131ab01e3566286a8070c09a01a532834a6506980f0d280498103c34788460b0e0c10181a09353052586080f0ceb2118292c336c546698c8c149619893232c0486598a8c131018203c3266846080f4c131819003230406260a4b0c431b18862a310c406200a8c400c9880303052606180a8c119818401930401a608020c0819801 (i - 384)
        else
          if Nat.blt i 512 then
            decodeNode 11 23 0xf443e58707f98d4f900f1fcc383f20487ea4b0fc99a1f2f443e78707d64b0fab1a1f36203e663c7c8c98f380e1f0f443d3e887ab0e0f64961ec6343d4c407a9898f498f1e73143ce06e004040f281e1e4f45303e886070e0f0e21181f443bb870778040eee1c181935303258607d10ecb2118192c3aec54750c50ea80e1d463230325874a4c8e8b1518162030206073b0e0e69a118134130206a6040c0e4c961c692c38e6647180a8c0b101c401e302c40700c50e081a1c0 (i - 448)
          else
            decodeNode 11 23 0x1847f8728e70e11ce1c23b92c47606c8e40a91cc9621b03046c0188dbd111a61c2346374360608c403118e1ca2fc3845ec5286c0c11600c22cc3944f87089c0c114c9b22792c44ec4086c0c112006224c394398708718810e61c21e02443f2588780d90e00f21c026436628007d14f381921702a42fe8879c0c10a008214c393cf87079e4b108c9e9e7c3841f26c79e4b0f3e1c20c6353cfe888298a4f3fa22086203cfe8880b0e101496203620406c50808cd8f3818200 (i - 512)
  else
    if Nat.blt i 896 then
      if Nat.blt i 704 then
        if Nat.blt i 640 then
          decodeNode 11 23 0xc384eb8709ec0913e00927c92c4f6c6c9d58853ae1c2760364ec04a9d98813ab13259c424d52849aa4c93531a2700424d52609b40713681926a3304d60249a98852c818268c394bf87097e4b132c9b25f92c4bf8709864b13081b25f0264bec409664b12e80fa5992c4b401096806d2c98f00103249606292c0a92a006a540304972609440912881524b01a4966609380352580f24c00c49787286c0c524006a48c3843601891a4b52249624493643601890a4b120c99a1b (i - 576)
        else
          decodeNode 11 23 0x34257a010af80955e98f801032562062ac40955c8182b1026562660ad8095588122b1330564648ac804958e1ca5903155c04aabb0e12c8122ac92d555258aaa4d92c8122a892c54b258a998a152c99a59c3953f870a7f0e1504962a003653f2589640714efa229c6374b2038a6b0e54501aa9602652c03aa5b0e14501229492d515258a2988148b18a8a92c51cc40a398a94561c28b92c516c40a298d92c81828862050ec6696588142b13a59030502048a0404940e1ca75 (i - 640)
      else
        if Nat.blt i 768 then
          decodeNode 11 23 0x6375b0060bfb0e57e61c2fc6205b0050be80917ce1caea0345ee04abd40797ae1c2ea0245e725aba8095768092f00245da648bb804976c962eac385d6628ba8cd96c0182e60245cc024b9b0e56ce1c2d9c385c2024b8a4b170b1b2d901c5be060b798856ce1c2da0365b404ab698816c98f2d8326002078b540c16afa2abdf4457b884af70e15efa22d094257a060b3a4b166c9f2bd92c597264af64b55ee212c4042588064b10cc1628092c492c57be88b000d160b102c0 (i - 704)
        else
          if Nat.blt i 832 then
            decodeNode 11 23 0xc3866b25acd64b19ae1c33a92c674c40ce80a99a80e338c3866d258cd80799ab10311f44665870cc8cdd88812330f44658038cbb0e19649632c32b623872c9b0e19301232892d64d258c98c7588e1cb18026647870c6009190c96b1892c630c40c798c58c49631a92c636060c698a98c310318314623e88c570e18a81bb11f44624010c480cd8899b001031610054c3404986818308930616054c20cc184809308c395b0062c1b0e16c008304030607e88c0004980e1c300 (i - 768)
          else
            decodeNode 11 23 0x346fe04cde8079bd01437c3246f6024deb0e5888203780276d406add4079ba81336a01f6d4c4cdc8079b519a3706306de026da8101b601436c00f6d4012dab0e18881335f0256be03cd98091afb1e3636246c603cd7ccf1b01923600126bf25ac44095ae004b5c92c623e88d65881acb19b110306af872d3b0e1a701835462169c04ad44079a8b1034e92c69e63ad398c588c96b4701e697258d1d885a380934862068ec54c47d11a181e344620686c4ec470e59a815340 (i - 832)
    else
      if Nat.blt i 1024 then
        if Nat.blt i 960 then
          decodeNode 11 23 0x1977a660ef8049dee1cbb9031774032eeb0e1dcb14801032760062ec0095da8183b033076604aec18c1d880f3b0c39736062eb4095d6e1c39b92d74d258e9a4b5d3c963a701974e060e9a4d9cdc963a292c746c50e8a4cdcde1cb9cc38739870e764b1ce81b39c92c736c40007d15c081939302a726c60e58075c9998394012727e88e040c1c8e1cb81c38703258e3a4f5c0e1c38b92c71726ce07d11c461c38892c703e88e198a5c0fa2384620702010e080f5c099b801 (i - 896)
        else
          decodeNode 11 23 0x347fc050ff8065fd0143fc0187f6022fe80c1f88183f80297e2660fd0091fa8143f40197e2660fc8049f8fa23c60287de060fb40a1f6e1cbc60347d6062f980a5f30143e80197cc024f9b0e1e361c3e203c7c7258f8a509e34963de92c7be650f7a4f5e361c3db92c7b726cf1bd11eae1c3d5c387ad258f58101eac963c6f44798048f4b0e1e601e3d092c799258f35881e6b1a3cc34278c628f28071e38183c800878e07af198dc00818bbd034786032f080c1de9983c0 (i - 960)
      else
        if Nat.blt i 1088 then
          decodeNode 11 23 0x936003e8b093d121201e43c92d8480630d64c21c81543533086e0330d404a1ac96424c38866c530930e21831043032a8498710b8ca61201242cc3984f87109e4b61380f42892c84e6510930e212814c2493300206d08010210812c20c3981004b07b0e20461cc1002a8320690680660ce1c41092d82003305a4b208014414c388232590458820899b41003681005103b0e604e1c40901c817259028caa0481540892c00206101bd15e30084040327e20690080c5f8814bfa (i - 1024)
        else
          if Nat.blt i 1152 then
            decodeNode 11 23 0x3308f72611f8caa3d81847c02a8f60331900323cb1e47503c8eac611d80923a809c643328d46631a80aa3800cc703308d4c611b8c963531846b6248d66331a804a3219e4663248cc63919803e32007464c390020671330e23081b45d0258ba0491780262e818c4c92c8b78791680ae2631045893c8ae03f130cc629c9645402a8a6033130c5228b1e45001389801f13190226804c4cc3800207b1124f22481544433c88c0691180662200944492d88006310406620c96440 (i - 1088)
          else
            decodeNode 11 23 0xce320154a104094603328404a5081946403693c04b2780c632015c9332693605524c07e4999549702a92e03324c0924a809c9300f9260611930f24801e49002b8c92652264c64498d48c930913261228c9a4481546493c90c07921807e3231848401e8c86651eccc63d995480 (i - 1152)
def s9Tags := dagTraceTags s9Mask 178 (dagTagBases s9StockWords 0x3e3fe7fe118bd7fbce81b796bbc08e787dbc7ca5bd00087e01867250c39801106269bccbe44fc2c43a93694bf5d2715df9f26cff77d7955a318bbd1ccf6e7bc0d1f8e040536c1cd41c270333a7cc6c82899cf018cd40c746688927189fee342d04757f45eb043f71c696478b1a5ffe3 0x32200804ce69cc1c4c6e0b143a9bc06816040aa0fd7005a1e67f15a9a85e26496be0b5d3ef5faffcfa03e94bbc8def5bb21823280818180698120019260e2b44502868bff4bb4b4e7105daff8dda2bdbb1fb77bcdfe0ee4669f6200804ce69cd1c4c6e2f967adbc0689e150aaafd783 178) 10 s9Data
def s9States := dagTrace s9Mask s9StockWords 10 s9Data
def s9Active : Nat → Nat := fun i => unpack 0x3ffffffffff7fffffffffffffffffffb7d7fbffdeefebffe3ffddbbd77ebed7d5ffffcfdbffffffffdfdfffff7fefffeffffffff6b7fb8d99aed34dfffe69269b69349e7f3cf3c9e7f7ff6fffff26ff796db65bffffffefffffffffdff7fffffffeffeddffffbcfffffffffffffff6f81fae9bef89e4fffef96e27ffffbffbfbf6dfffaefa6ffffedd9b4b7dde7f7fffdf7fffdfedb6fbffbfffff7ffdfcffffeb75bfffdfb7edb65b61b2ff7fbfffffffffffffeffcf7ff6db6db65b2db6db6db6db2cb65965b6db6db6db6db6cb6d86db6dbff96db2fffffe4b7dbfdbffefeffbdfeffbffbfffffefb7ffffffdfffff26de4db7ffff9fffff9fffffedfee38cb70036fd6006dbfd7fffeffffb4f7e9beaffcf9ffff37bffffff72fefeabfffbf5fbfe303805f106fda7deefee3ffffebb7ff5b7fbffffffb7bafffefffffefdffffff3cf6f7e12003fc80000ffffffffffeffffffffff27f3deef7faffffdffffff7f3ffdb6c76fb0dffdb0df7fffcfff9e03e037effffffffcfe3fff9fd30805c04cf77ac52031e1f017fff4fa7dbeb9ffffffe5f000fff203e4000000127fffffefffbffdfffffffff6fb75bfdf7fb6db7fbfedffbffeffffe5efffff 3 i
def s9Check := dagGuidedNode s9Mask s9Goal 1190 s9Chart s9Cuts s9States s9Links s9Active s9Sample s9Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Roots : dagCheckRoots s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) s9Witnesses (dagRef 1190 s9States #[] (dagActualLinks s9Links) 0) s9StockWords 10 = true := by decide +kernel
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
theorem s9Block80 : treeBlock 80 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block96 : treeBlock 96 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block112 : treeBlock 112 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block128 : treeBlock 128 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block144 : treeBlock 144 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block160 : treeBlock 160 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block176 : treeBlock 176 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block192 : treeBlock 192 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block208 : treeBlock 208 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block224 : treeBlock 224 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block240 : treeBlock 240 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block256 : treeBlock 256 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block272 : treeBlock 272 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block288 : treeBlock 288 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block304 : treeBlock 304 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block320 : treeBlock 320 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block336 : treeBlock 336 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block352 : treeBlock 352 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block368 : treeBlock 368 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block384 : treeBlock 384 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block400 : treeBlock 400 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block416 : treeBlock 416 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block432 : treeBlock 432 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block448 : treeBlock 448 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block464 : treeBlock 464 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block480 : treeBlock 480 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block496 : treeBlock 496 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block512 : treeBlock 512 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block528 : treeBlock 528 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block544 : treeBlock 544 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block560 : treeBlock 560 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block576 : treeBlock 576 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block592 : treeBlock 592 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block608 : treeBlock 608 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block624 : treeBlock 624 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block640 : treeBlock 640 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block656 : treeBlock 656 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block672 : treeBlock 672 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block688 : treeBlock 688 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block704 : treeBlock 704 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block720 : treeBlock 720 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block736 : treeBlock 736 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block752 : treeBlock 752 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block768 : treeBlock 768 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block784 : treeBlock 784 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block800 : treeBlock 800 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block816 : treeBlock 816 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block832 : treeBlock 832 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block848 : treeBlock 848 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block864 : treeBlock 864 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block880 : treeBlock 880 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block896 : treeBlock 896 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block912 : treeBlock 912 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block928 : treeBlock 928 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block944 : treeBlock 944 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block960 : treeBlock 960 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block976 : treeBlock 976 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block992 : treeBlock 992 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block1008 : treeBlock 1008 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block1024 : treeBlock 1024 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block1040 : treeBlock 1040 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block1056 : treeBlock 1056 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block1072 : treeBlock 1072 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block1088 : treeBlock 1088 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block1104 : treeBlock 1104 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block1120 : treeBlock 1120 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block1136 : treeBlock 1136 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block1152 : treeBlock 1152 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block1168 : treeBlock 1168 16 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block1184 : treeBlock 1184 6 s9Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Blocks : treeBlock 0 1190 s9Check = true := (@treeBlock_merge 0 592 598 s9Check (@treeBlock_merge 0 288 304 s9Check (@treeBlock_merge 0 144 144 s9Check (@treeBlock_merge 0 64 80 s9Check (@treeBlock_merge 0 32 32 s9Check (@treeBlock_merge 0 16 16 s9Check s9Block0 s9Block16) (@treeBlock_merge 32 16 16 s9Check s9Block32 s9Block48)) (@treeBlock_merge 64 32 48 s9Check (@treeBlock_merge 64 16 16 s9Check s9Block64 s9Block80) (@treeBlock_merge 96 16 32 s9Check s9Block96 (@treeBlock_merge 112 16 16 s9Check s9Block112 s9Block128)))) (@treeBlock_merge 144 64 80 s9Check (@treeBlock_merge 144 32 32 s9Check (@treeBlock_merge 144 16 16 s9Check s9Block144 s9Block160) (@treeBlock_merge 176 16 16 s9Check s9Block176 s9Block192)) (@treeBlock_merge 208 32 48 s9Check (@treeBlock_merge 208 16 16 s9Check s9Block208 s9Block224) (@treeBlock_merge 240 16 32 s9Check s9Block240 (@treeBlock_merge 256 16 16 s9Check s9Block256 s9Block272))))) (@treeBlock_merge 288 144 160 s9Check (@treeBlock_merge 288 64 80 s9Check (@treeBlock_merge 288 32 32 s9Check (@treeBlock_merge 288 16 16 s9Check s9Block288 s9Block304) (@treeBlock_merge 320 16 16 s9Check s9Block320 s9Block336)) (@treeBlock_merge 352 32 48 s9Check (@treeBlock_merge 352 16 16 s9Check s9Block352 s9Block368) (@treeBlock_merge 384 16 32 s9Check s9Block384 (@treeBlock_merge 400 16 16 s9Check s9Block400 s9Block416)))) (@treeBlock_merge 432 80 80 s9Check (@treeBlock_merge 432 32 48 s9Check (@treeBlock_merge 432 16 16 s9Check s9Block432 s9Block448) (@treeBlock_merge 464 16 32 s9Check s9Block464 (@treeBlock_merge 480 16 16 s9Check s9Block480 s9Block496))) (@treeBlock_merge 512 32 48 s9Check (@treeBlock_merge 512 16 16 s9Check s9Block512 s9Block528) (@treeBlock_merge 544 16 32 s9Check s9Block544 (@treeBlock_merge 560 16 16 s9Check s9Block560 s9Block576)))))) (@treeBlock_merge 592 304 294 s9Check (@treeBlock_merge 592 144 160 s9Check (@treeBlock_merge 592 64 80 s9Check (@treeBlock_merge 592 32 32 s9Check (@treeBlock_merge 592 16 16 s9Check s9Block592 s9Block608) (@treeBlock_merge 624 16 16 s9Check s9Block624 s9Block640)) (@treeBlock_merge 656 32 48 s9Check (@treeBlock_merge 656 16 16 s9Check s9Block656 s9Block672) (@treeBlock_merge 688 16 32 s9Check s9Block688 (@treeBlock_merge 704 16 16 s9Check s9Block704 s9Block720)))) (@treeBlock_merge 736 80 80 s9Check (@treeBlock_merge 736 32 48 s9Check (@treeBlock_merge 736 16 16 s9Check s9Block736 s9Block752) (@treeBlock_merge 768 16 32 s9Check s9Block768 (@treeBlock_merge 784 16 16 s9Check s9Block784 s9Block800))) (@treeBlock_merge 816 32 48 s9Check (@treeBlock_merge 816 16 16 s9Check s9Block816 s9Block832) (@treeBlock_merge 848 16 32 s9Check s9Block848 (@treeBlock_merge 864 16 16 s9Check s9Block864 s9Block880))))) (@treeBlock_merge 896 144 150 s9Check (@treeBlock_merge 896 64 80 s9Check (@treeBlock_merge 896 32 32 s9Check (@treeBlock_merge 896 16 16 s9Check s9Block896 s9Block912) (@treeBlock_merge 928 16 16 s9Check s9Block928 s9Block944)) (@treeBlock_merge 960 32 48 s9Check (@treeBlock_merge 960 16 16 s9Check s9Block960 s9Block976) (@treeBlock_merge 992 16 32 s9Check s9Block992 (@treeBlock_merge 1008 16 16 s9Check s9Block1008 s9Block1024)))) (@treeBlock_merge 1040 80 70 s9Check (@treeBlock_merge 1040 32 48 s9Check (@treeBlock_merge 1040 16 16 s9Check s9Block1040 s9Block1056) (@treeBlock_merge 1072 16 32 s9Check s9Block1072 (@treeBlock_merge 1088 16 16 s9Check s9Block1088 s9Block1104))) (@treeBlock_merge 1120 32 38 s9Check (@treeBlock_merge 1120 16 16 s9Check s9Block1120 s9Block1136) (@treeBlock_merge 1152 16 22 s9Check s9Block1152 (@treeBlock_merge 1168 16 6 s9Check s9Block1168 s9Block1184)))))))
theorem s9Known : Known s9Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s8Stock) s6Stock) s3Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 11 := by
  apply lowerGuided (width := 64) _ _ _ _ _ _ _ s9Known _ s9Roots s9Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s9StockWords; decide +kernel
  · decide +kernel
  · exact dagCutsSubset (by decide +kernel)

def s10Mask : Nat := 0xffffffffffffffff
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [0, 1, 2, 3, 4, 5]
def s10Fact : Nat × List Nat × Nat × Nat := (s10Mask, s10StockWords, 12, s10Goal)
def s10Witnesses := unpackWitnesses s10StockWords [16417, 263168, 532500, 794648, 1051670, 1311778]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 12 := by
  apply essentialLift (witnesses := s10Witnesses) (cut := s9Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s9StockWords) (by decide +kernel)
  · exact s9Stock
  · decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15929756425493925068 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  intro t h
  let raw : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
  let goal : BitVec 64 := 0xdd11dd11cc0fcccc
  have root : Lower (fullMask 64) (raw.map BitVec.toNat) goal.toNat 12 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s10Stock
  have size := hcsLower (n := 6) raw goal 12 _ (by decide +kernel) (by decide +kernel) root t h
  exact size

open PEqualNP.CircuitLowerBounds
def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.and, [1, 3]⟩, ⟨.or, [1, 4]⟩, ⟨.and, [6, 5]⟩, ⟨.not, [9]⟩, ⟨.or, [2, 3]⟩, ⟨.and, [11, 4]⟩, ⟨.not, [12]⟩, ⟨.and, [13, 8]⟩, ⟨.or, [14, 5]⟩, ⟨.and, [10, 15]⟩, ⟨.or, [16, 7]⟩], 17⟩
end PEqualNP.Outside.V_meta_126867__k12_aux

open PEqualNP.Outside.V_meta_126867__k12_aux in
theorem PEqualNP.Outside.V_meta_126867__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15929756425493925068 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (15929756425493925068 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  exact ⟨⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩, lower⟩
