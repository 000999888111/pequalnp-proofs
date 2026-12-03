import PEqualNP.Defs
/- SPDX-License-Identifier: Apache-2.0
   Signed checker adapted from the Reihenhuesli live-dag-v2, value-6x6-aon and
   FAST-AON checkers. The packed lanes and exact-size adapter use six inputs. -/

namespace PEqualNP.Outside.V_meta_132878__k12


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

def avOK1Cov (as : List ℕ) : Bool :=
  Nat.beq (Nat.land (orL as) full) full && avOK1 as

theorem orL_tb (q : ℕ) : ∀ as : List ℕ, (orL as).testBit q = true ↔ ∃ a ∈ as, a.testBit q = true
  | [] => by simp [orL]
  | a :: l => by
    simp only [orL, tb_lor, Bool.or_eq_true, List.mem_cons, exists_eq_or_imp, orL_tb q l]

theorem avOK1Cov_sound {zs : List ((ℕ → Prop) × ℕ)} (hP : Part zs) :
    avOK1Cov (zs.map Prod.snd) = true := by
  unfold avOK1Cov
  rw [Bool.and_eq_true]
  refine ⟨?_, avOK1_sound hP⟩
  rw [Nat.beq_eq]
  apply Nat.eq_of_testBit_eq
  intro q
  rw [tb_land, full_tb]
  by_cases hq : q < 144
  · obtain ⟨z, hz, hzq⟩ := hP.cov q hq
    have h1 : (orL (zs.map Prod.snd)).testBit q = true :=
      (orL_tb q _).mpr ⟨z.2, List.mem_map_of_mem hz, hP.sub z hz q hzq⟩
    simp [hq, h1]
  · simp [hq]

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

def ChartOK (mask goal : Nat) (chart : ({ rows : List Nat // rows.length = 24 })) : Prop :=
  (∀ i : Fin 12, mask.testBit (chartRow chart i.val) = true ∧ goal.testBit (chartRow chart i.val) = true) ∧
  (∀ i : Fin 12, mask.testBit (chartRow chart (12 + i.val)) = true ∧ goal.testBit (chartRow chart (12 + i.val)) = false)

def chartCheck (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) : Bool :=
  chart.all fun c => @decide (ChartOK mask goal c) (by unfold ChartOK; infer_instance)

theorem chartOfCheck {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    (ok : chartCheck mask goal chart = true) (c : ({ rows : List Nat // rows.length = 24 })) (eq : chart = some c) :
    ChartOK mask goal c := by
  subst chart
  unfold ChartOK
  exact of_decide_eq_true ok

theorem chartWordBit (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) {i : Nat} (hi : i < 24) :
    (chartWord chart w).testBit i = w.testBit (chartRow chart i) := by
  exact chartBitsBit w chart.val i (by rw [chart.property]; exact hi)

theorem chartPosMask {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : ChartOK mask goal chart) {i : Nat} (hi : i < 12) :
    mask.testBit (chartRow chart i) = true := (ok.1 ⟨i, hi⟩).1

theorem chartPos {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : ChartOK mask goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart i) = true := (ok.1 ⟨i, hi⟩).2

theorem chartNegMask {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : ChartOK mask goal chart) {i : Nat} (hi : i < 12) :
    mask.testBit (chartRow chart (12 + i)) = true := (ok.2 ⟨i, hi⟩).1

theorem chartNeg {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    (ok : ChartOK mask goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart (12 + i)) = false := (ok.2 ⟨i, hi⟩).2

theorem chartRectangles {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat}
    (ok : ChartOK mask goal chart) (nd : ws.Nodup) (kw : KWPartition goal ws.toFinset) :
    PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (chartRow chart p) (chartRow chart (12 + n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q / 12) (q % 12) = w),
    PackedRect.rectW (chartWord chart w))
  have partition : PackedRect.Part (ws.map part) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      intro p n p' n' hp hn hp' hn' h h'
      have divmod (a b : Nat) (lt : b < 12) : (12 * a + b) / 12 = a ∧ (12 * a + b) % 12 = b := by omega
      have h1 := h.2
      have h2 := h'.2
      rw [(divmod p n hn).1, (divmod p n hn).2] at h1
      rw [(divmod p' n' hn').1, (divmod p' n' hn').2] at h2
      refine ⟨by omega, ?_⟩
      rw [(divmod p n' hn').1, (divmod p n' hn').2]
      exact (rectangle _ _ _ _ (chartPos ok hp) (chartPos ok hp') (chartNeg ok hn)
        (chartNeg ok hn') (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have member := (good _ _ (chartPos ok (show q / 12 < 12 by omega))
        (chartNeg ok (Nat.mod_lt q (by decide : 0 < 12)))).1
      exact ⟨_, List.mem_map.mpr ⟨_, List.mem_toFinset.mp member, rfl⟩, hq, rfl⟩
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q / 12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have h := (good _ _ (chartPos ok hp) (chartNeg ok hn)).2
      change (label (q / 12) (q % 12)).testBit (chartRow chart (q / 12)) = true ∧
        (label (q / 12) (q % 12)).testBit (chartRow chart (12 + q % 12)) = false at h
      rw [same] at h
      have bit := PackedRect.rectW_tb (chartWord chart w) (q / 12) (q % 12) hp hn
        ((chartWordBit chart w (by omega)).trans h.1)
        ((chartWordBit chart w (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1_sound partition
  simpa only [PackedRect.rectOK1, List.map_map, Function.comp_def, part] using hw

theorem tightChart {goal mask : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat} {fuel : Nat}
    (ok : ChartOK mask goal chart) (tight : ws.length = fuel + 1)
    (viable : WordViable mask goal (fuel, ws, [])) : PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨nd, k, t, cap, live⟩ := viable
  change k ≤ fuel at cap
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + t ≤ k + 1 at card
  have ht0 : t = 0 := by omega
  subst ht0
  have hk : ws.toFinset.card = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  exact chartRectangles ok nd (kwFromLive live hk)

def signedWord (mask : Nat) (sign : Nat → Bool) (w : Nat) : Nat :=
  if sign w then mask ^^^ w else w

def SignedKWPartition (mask goal : Nat) (ws : Finset Nat) (sign : Nat → Bool) : Prop :=
  ∃ f : Nat → Nat → Nat,
    (∀ e i, mask.testBit e = true → goal.testBit e = true →
      mask.testBit i = true → goal.testBit i = false →
      f e i ∈ ws ∧ (signedWord mask sign (f e i)).testBit e = true ∧
        (signedWord mask sign (f e i)).testBit i = false) ∧
    (∀ e i e' i', mask.testBit e = true → goal.testBit e = true →
      mask.testBit e' = true → goal.testBit e' = true →
      mask.testBit i = true → goal.testBit i = false →
      mask.testBit i' = true → goal.testBit i' = false →
      f e i = f e' i' → f e i' = f e i)

theorem signed_kw_step (mask goal : Nat) (D D' : Finset Nat) (sign sign' : Nat → Bool)
    (u v w : Nat) (c : Nat → Nat → Bool) (f : Nat → Nat → Nat)
    (hu : u ∈ D) (hv : v ∈ D) (huv : u ≠ v) (huD : u ∉ D') (hvD : v ∉ D')
    (hsub : ∀ x ∈ D', x ≠ w → x ∈ D ∧ sign x = sign' x)
    (hf : ∀ e i, mask.testBit e = true → goal.testBit e = true →
      mask.testBit i = true → goal.testBit i = false →
      f e i ∈ D' ∧ (signedWord mask sign' (f e i)).testBit e = true ∧
        (signedWord mask sign' (f e i)).testBit i = false)
    (hr : ∀ e i e' i', mask.testBit e = true → goal.testBit e = true →
      mask.testBit e' = true → goal.testBit e' = true →
      mask.testBit i = true → goal.testBit i = false →
      mask.testBit i' = true → goal.testBit i' = false →
      f e i = f e' i' → f e i' = f e i)
    (hcu : ∀ e i, mask.testBit e = true → mask.testBit i = true →
      (signedWord mask sign' w).testBit e = true → (signedWord mask sign' w).testBit i = false →
      c e i = true → (signedWord mask sign u).testBit e = true ∧ (signedWord mask sign u).testBit i = false)
    (hcv : ∀ e i, mask.testBit e = true → mask.testBit i = true →
      (signedWord mask sign' w).testBit e = true → (signedWord mask sign' w).testBit i = false →
      c e i = false → (signedWord mask sign v).testBit e = true ∧ (signedWord mask sign v).testBit i = false)
    (hc : ∀ e i e' i', c e i = c e' i' → c e i' = c e i) :
    SignedKWPartition mask goal D sign := by
  have hg : ∀ e i, f e i = w →
      ((if f e i = w then (cond (c e i) u v) else f e i) = u ∧ c e i = true) ∨
      ((if f e i = w then (cond (c e i) u v) else f e i) = v ∧ c e i = false) := by
    intro e i h
    rw [ite_eq_left h]
    cases c e i
    · exact Or.inr ⟨rfl, rfl⟩
    · exact Or.inl ⟨rfl, rfl⟩
  refine ⟨fun e i => if f e i = w then (cond (c e i) u v) else f e i, ?_, ?_⟩
  · intro e i hme he hmi hi
    dsimp only
    obtain ⟨h1, h2, h3⟩ := hf e i hme he hmi hi
    by_cases hw : f e i = w
    · rw [hw] at h2 h3
      rcases hg e i hw with ⟨hx, hcc⟩ | ⟨hx, hcc⟩
      · rw [hx]; exact ⟨hu, hcu e i hme hmi h2 h3 hcc⟩
      · rw [hx]; exact ⟨hv, hcv e i hme hmi h2 h3 hcc⟩
    · rw [ite_eq_right hw]
      obtain ⟨hmem, hsg⟩ := hsub _ h1 hw
      exact ⟨hmem, by simpa [signedWord, hsg] using h2, by simpa [signedWord, hsg] using h3⟩
  · intro e i e' i' hme he hme' he' hmi hi hmi' hi' heq
    dsimp only at heq ⊢
    have heq' : (if f e i = w then (cond (c e i) u v) else f e i) =
        (if f e' i' = w then (cond (c e' i') u v) else f e' i') := heq
    by_cases h1 : f e i = w
    · by_cases h2 : f e' i' = w
      · have h3 : f e i' = w := (hr e i e' i' hme he hme' he' hmi hi hmi' hi' (h1.trans h2.symm)).trans h1
        have hcc : c e i = c e' i' := by
          rcases hg e i h1 with ⟨hx, hx'⟩ | ⟨hx, hx'⟩ <;>
            rcases hg e' i' h2 with ⟨hy, hy'⟩ | ⟨hy, hy'⟩
          · rw [hx', hy']
          · exact absurd (hx.symm.trans (heq'.trans hy)) huv
          · exact absurd (hy.symm.trans (heq'.symm.trans hx)) huv
          · rw [hx', hy']
        rw [ite_eq_left h3, ite_eq_left h1, hc e i e' i' hcc]
      · exfalso
        rw [ite_eq_right h2] at heq'
        have hm := (hf e' i' hme' he' hmi' hi').1
        rcases hg e i h1 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, heq']; exact hm)
        · exact hvD (by rw [← hx, heq']; exact hm)
    · by_cases h2 : f e' i' = w
      · exfalso
        rw [ite_eq_right h1] at heq'
        have hm := (hf e i hme he hmi hi).1
        rcases hg e' i' h2 with ⟨hx, _⟩ | ⟨hx, _⟩
        · exact huD (by rw [← hx, ← heq']; exact hm)
        · exact hvD (by rw [← hx, ← heq']; exact hm)
      · have h1n : (if f e i = w then (cond (c e i) u v) else f e i) = f e i := ite_eq_right h1
        have h2n : (if f e' i' = w then (cond (c e' i') u v) else f e' i') = f e' i' := ite_eq_right h2
        rw [h1n, h2n] at heq'
        have h3 := hr e i e' i' hme he hme' he' hmi hi hmi' hi' heq'
        have h3n : ¬ f e i' = w := by rw [h3]; exact h1
        rw [h1n, ite_eq_right h3n]
        exact h3

theorem nand_cu (mask a b e i : Nat) (hme : mask.testBit e = true) (hmi : mask.testBit i = true)
    (h1 : (mask ^^^ (a &&& b)).testBit e = true) (h2 : (mask ^^^ (a &&& b)).testBit i = false)
    (h3 : (mask ^^^ a).testBit e = true) :
    (mask ^^^ a).testBit e = true ∧ (mask ^^^ a).testBit i = false := by
  simp only [Nat.testBit_xor, Nat.testBit_and, hme, hmi] at h1 h2 h3 ⊢
  cases hai : a.testBit i <;> cases hbi : b.testBit i <;> simp_all

theorem nand_cv (mask a b e i : Nat) (hme : mask.testBit e = true) (hmi : mask.testBit i = true)
    (h1 : (mask ^^^ (a &&& b)).testBit e = true) (h2 : (mask ^^^ (a &&& b)).testBit i = false)
    (h3 : (mask ^^^ a).testBit e = false) :
    (mask ^^^ b).testBit e = true ∧ (mask ^^^ b).testBit i = false := by
  simp only [Nat.testBit_xor, Nat.testBit_and, hme, hmi] at h1 h2 h3 ⊢
  cases hae : a.testBit e <;> cases hai : a.testBit i <;> cases hbe : b.testBit e <;> cases hbi : b.testBit i <;> simp_all

theorem nor_cu (mask a b e i : Nat) (hme : mask.testBit e = true) (hmi : mask.testBit i = true)
    (h1 : (mask ^^^ (a ||| b)).testBit e = true) (h2 : (mask ^^^ (a ||| b)).testBit i = false)
    (h3 : (!(mask ^^^ a).testBit i) = true) :
    (mask ^^^ a).testBit e = true ∧ (mask ^^^ a).testBit i = false := by
  simp only [Nat.testBit_xor, Nat.testBit_or, hme, hmi] at h1 h2 h3 ⊢
  cases hae : a.testBit e <;> cases hai : a.testBit i <;> cases hbe : b.testBit e <;> simp_all

theorem nor_cv (mask a b e i : Nat) (hme : mask.testBit e = true) (hmi : mask.testBit i = true)
    (h1 : (mask ^^^ (a ||| b)).testBit e = true) (h2 : (mask ^^^ (a ||| b)).testBit i = false)
    (h3 : (!(mask ^^^ a).testBit i) = false) :
    (mask ^^^ b).testBit e = true ∧ (mask ^^^ b).testBit i = false := by
  simp only [Nat.testBit_xor, Nat.testBit_or, hme, hmi] at h1 h2 h3 ⊢
  cases hae : a.testBit e <;> cases hai : a.testBit i <;> cases hbe : b.testBit e <;> cases hbi : b.testBit i <;> simp_all

theorem signedKWFromLive {mask goal : Nat} {k t : Nat} {S : Finset Nat}
    (live : LiveWord mask goal k t S) (tight : S.card + t = k + 1) :
    ∃ sign : Nat → Bool, SignedKWPartition mask goal S sign := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl, rfl, _⟩ := live
    refine ⟨fun _ => false, fun _ _ => goal, ?_, fun _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl⟩
    intro e i _ he _ hi
    exact ⟨by simp, by simpa [signedWord] using he, by simpa [signedWord] using hi⟩
  | succ k ih =>
    rcases live with ⟨u, U, a, rfl, rfl, pa, fresh, tail⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · let v := mask ^^^ a
      have vU : v ∉ U := fun h => fresh (Finset.mem_insert_of_mem h)
      have vA : v ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
      have tailSize := (liveWordSize tail).2
      change (insert v U).card + u ≤ k + 1 at tailSize
      rw [Finset.card_insert_of_notMem vU] at tailSize
      have paCard := Finset.card_insert_le a U
      have aU : a ∉ U := by
        intro h
        rw [Finset.insert_eq_of_mem h] at tight
        omega
      rw [Finset.card_insert_of_notMem aU] at tight
      obtain ⟨sign', f', hf', hr'⟩ := ih tail (by
        change (insert v U).card + u = k + 1
        rw [Finset.card_insert_of_notMem vU]
        omega)
      let sign : Nat → Bool := fun x => if x = a then !sign' v else sign' x
      have aNotIn : a ∉ insert v U := by simp [vA.symm, aU]
      have flipBit (r : Nat) (mr : mask.testBit r = true) :
          (signedWord mask sign a).testBit r = (signedWord mask sign' v).testBit r := by
        simp only [signedWord, sign, ite_true, v]
        cases sign' v <;> simp [Nat.testBit_xor, mr]
      refine ⟨sign, fun e i => if f' e i = v then a else f' e i, ?_, ?_⟩
      · intro e i hme he hmi hi
        dsimp only
        obtain ⟨h1, h2, h3⟩ := hf' e i hme he hmi hi
        by_cases hv : f' e i = v
        · rw [hv] at h2 h3
          rw [ite_eq_left hv]
          exact ⟨Finset.mem_insert_self .., by rwa [flipBit e hme], by rwa [flipBit i hmi]⟩
        · rw [ite_eq_right hv]
          have hmem : f' e i ∈ U := (Finset.mem_insert.mp h1).resolve_left hv
          have hne : f' e i ≠ a := fun eq => aU (eq ▸ hmem)
          exact ⟨Finset.mem_insert_of_mem hmem,
            by simpa [signedWord, sign, hne] using h2,
            by simpa [signedWord, sign, hne] using h3⟩
      · intro e i e' i' hme he hme' he' hmi hi hmi' hi' heq
        dsimp only at heq ⊢
        have hInj : ∀ x ∈ insert v U, ∀ y ∈ insert v U,
            (if x = v then a else x) = (if y = v then a else y) → x = y := by
          intro x hx y hy hxy
          by_cases hxv : x = v <;> by_cases hyv : y = v
          · exact hxv.trans hyv.symm
          · rw [ite_eq_left hxv, ite_eq_right hyv] at hxy
            exact absurd (hxy ▸ hy) aNotIn
          · rw [ite_eq_right hxv, ite_eq_left hyv] at hxy
            exact absurd (hxy.symm ▸ hx) aNotIn
          · simpa [hxv, hyv] using hxy
        have eqf := hInj _ (hf' e i hme he hmi hi).1 _ (hf' e' i' hme' he' hmi' hi').1 heq
        have hstep := hr' e i e' i' hme he hme' he' hmi hi hmi' hi' eqf
        rw [hstep]
    · let v := binWord op a b
      have vU : v ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
      have vA : v ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
      have vB : v ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
      have tailSize := (liveWordSize tail).2
      change (insert v U).card + t ≤ k + 1 at tailSize
      rw [Finset.card_insert_of_notMem vU] at tailSize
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
      have aNotIn : a ∉ insert v U := by simp [vA.symm, aU]
      have bNotIn : b ∉ insert v U := by simp [vB.symm, bU]
      obtain ⟨sign', f', hf', hr'⟩ := ih tail (by
        change (insert v U).card + t = k + 1
        rw [Finset.card_insert_of_notMem vU]
        omega)
      let s := sign' v
      let sign : Nat → Bool := fun x => if x = a ∨ x = b then s else sign' x
      have hsub : ∀ x ∈ insert v U, x ≠ v → x ∈ insert a (insert b U) ∧ sign x = sign' x := by
        intro x hx hnv
        have hxU : x ∈ U := (Finset.mem_insert.mp hx).resolve_left hnv
        have hxa : x ≠ a := fun eq => aU (eq ▸ hxU)
        have hxb : x ≠ b := fun eq => bU (eq ▸ hxU)
        exact ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hxU), by simp [sign, hxa, hxb]⟩
      have ha : a ∈ insert a (insert b U) := Finset.mem_insert_self ..
      have hb : b ∈ insert a (insert b U) := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
      have hsa : sign a = s := by simp [sign]
      have hsb : sign b = s := by simp [sign]
      refine ⟨sign, ?_⟩
      cases hs : s with
      | false =>
        have hwa : signedWord mask sign a = a := by simp [signedWord, hsa, hs]
        have hwb : signedWord mask sign b = b := by simp [signedWord, hsb, hs]
        have hwv : signedWord mask sign' v = binWord op a b := by simp [signedWord, s, hs, v]
        cases op
        · exact signed_kw_step mask goal _ _ sign sign' a b v (fun _ i => !(a.testBit i)) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i _ _ h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact and_cu a b e i h1 h2 h3)
            (fun e i _ _ h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact and_cv a b e i h1 h2 h3)
            (fun _ _ _ _ h => h.symm)
        · exact signed_kw_step mask goal _ _ sign sign' a b v (fun e _ => a.testBit e) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i _ _ h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact or_cu a b e i h1 h2 h3)
            (fun e i _ _ h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact or_cv a b e i h1 h2 h3)
            (fun _ _ _ _ _ => rfl)
      | true =>
        have hwa : signedWord mask sign a = mask ^^^ a := by simp [signedWord, hsa, hs]
        have hwb : signedWord mask sign b = mask ^^^ b := by simp [signedWord, hsb, hs]
        have hwv : signedWord mask sign' v = mask ^^^ binWord op a b := by simp [signedWord, s, hs, v]
        cases op
        · exact signed_kw_step mask goal _ _ sign sign' a b v (fun e _ => (mask ^^^ a).testBit e) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact nand_cu mask a b e i hme hmi h1 h2 h3)
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact nand_cv mask a b e i hme hmi h1 h2 h3)
            (fun _ _ _ _ _ => rfl)
        · exact signed_kw_step mask goal _ _ sign sign' a b v (fun _ i => !((mask ^^^ a).testBit i)) f'
            ha hb ab aNotIn bNotIn hsub hf' hr'
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwa]; rw [hwv] at h1 h2; exact nor_cu mask a b e i hme hmi h1 h2 h3)
            (fun e i hme hmi h1 h2 h3 => by
              rw [hwb]; rw [hwv] at h1 h2; exact nor_cv mask a b e i hme hmi h1 h2 h3)
            (fun _ _ _ _ h => h.symm)

theorem signedChartRectangles {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    {ws : List Nat} {sign : Nat → Bool}
    (ok : ChartOK mask goal chart) (nd : ws.Nodup) (kw : SignedKWPartition mask goal ws.toFinset sign) :
    PackedRect.avOK1Cov (ws.map (fun w => PackedRect.rectW (chartWord chart (signedWord mask sign w)))) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (chartRow chart p) (chartRow chart (12 + n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q / 12) (q % 12) = w),
    PackedRect.rectW (chartWord chart (signedWord mask sign w)))
  have partition : PackedRect.Part (ws.map part) := by
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro z hz
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      intro p n p' n' hp hn hp' hn' h h'
      have divmod (a b : Nat) (lt : b < 12) : (12 * a + b) / 12 = a ∧ (12 * a + b) % 12 = b := by omega
      have h1 := h.2
      have h2 := h'.2
      rw [(divmod p n hn).1, (divmod p n hn).2] at h1
      rw [(divmod p' n' hn').1, (divmod p' n' hn').2] at h2
      refine ⟨by omega, ?_⟩
      rw [(divmod p n' hn').1, (divmod p n' hn').2]
      exact (rectangle _ _ _ _ (chartPosMask ok hp) (chartPos ok hp) (chartPosMask ok hp') (chartPos ok hp')
        (chartNegMask ok hn) (chartNeg ok hn) (chartNegMask ok hn') (chartNeg ok hn')
        (h1.trans h2.symm)).trans h1
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      exact hq.1
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun hne q h1 h2 => hne (h1.2.symm.trans h2.2)) nd
    · intro q hq
      have hp : q / 12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt q (by decide)
      have member := (good _ _ (chartPosMask ok hp) (chartPos ok hp) (chartNegMask ok hn) (chartNeg ok hn)).1
      exact ⟨_, List.mem_map.mpr ⟨_, List.mem_toFinset.mp member, rfl⟩, hq, rfl⟩
    · intro z hz q hq
      obtain ⟨w, _, rfl⟩ := List.mem_map.mp hz
      obtain ⟨bound, same⟩ := hq
      have hp : q / 12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have h := (good _ _ (chartPosMask ok hp) (chartPos ok hp) (chartNegMask ok hn) (chartNeg ok hn)).2
      change (signedWord mask sign (label (q / 12) (q % 12))).testBit (chartRow chart (q / 12)) = true ∧
        (signedWord mask sign (label (q / 12) (q % 12))).testBit (chartRow chart (12 + q % 12)) = false at h
      rw [same] at h
      have bit := PackedRect.rectW_tb (chartWord chart (signedWord mask sign w)) (q / 12) (q % 12) hp hn
        ((chartWordBit chart _ (by omega)).trans h.1)
        ((chartWordBit chart _ (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1Cov_sound partition
  simpa only [List.map_map, Function.comp_def, part] using hw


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
    (masked : Masked mask goal) (chartOK : ∀ c, chart = some c → ChartOK mask goal c)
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
    (chartOK : ∀ c, chart = some c → ChartOK mask goal c)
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
    (chartOK : ∀ c, chart = some c → ChartOK mask goal c)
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


                                                                                
                                                                               
                                                                           
                                                                            
                                                                              
                                                                
                                                                                

abbrev FSt := Nat × List Nat × List (Nat × Nat × Nat)
abbrev FBnd := Nat × List Nat × Nat × Nat
abbrev FPCut := Nat × List Nat × Nat × Nat × Nat × List (Nat × Nat)
abbrev FC24 := { rows : List Nat // rows.length = 24 }
abbrev FMv := List (List (Nat × Nat) × List (Nat × Nat))


theorem natBeq_eq_beq (a b : Nat) : Nat.beq a b = (a == b) := rfl

theorem natBeq_false {a b : Nat} (h : a ≠ b) : Nat.beq a b = false :=
  beq_eq_false_iff_ne.mpr h

def natMem (v : Nat) (l : List Nat) : Bool :=
  List.rec false (fun x _ next => if Nat.beq x v then true else next) l

theorem natMem_eq (v : Nat) (l : List Nat) : natMem v l = l.contains v := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    change (if Nat.beq x v then true else natMem v xs) = (x :: xs).contains v
    rw [ih, List.contains_cons, natBeq_eq_beq]
    by_cases h : x = v
    · subst h; simp
    · have h1 : (x == v) = false := beq_eq_false_iff_ne.mpr h
      have h2 : (v == x) = false := beq_eq_false_iff_ne.mpr (Ne.symm h)
      simp [h1, h2]

theorem natMem_iff {v : Nat} {l : List Nat} : natMem v l = true ↔ v ∈ l := by
  rw [natMem_eq, List.contains_iff_mem]

                                                                    
def fOrS (x s : Nat) : Nat :=
  dagForceWord x fun v => Nat.lor v (Nat.shiftRight v s)

def fOrSL (x s : Nat) : Nat :=
  dagForceWord x fun v => Nat.lor v (Nat.shiftLeft v s)

def fRowsOf (p : Nat) : Nat :=
  Nat.land (fOrS (fOrS (fOrS (fOrS p 6) 3) 1) 1) PackedRect.rowM

def fColsOf (p : Nat) : Nat :=
  Nat.land (fOrS (fOrS (fOrS (fOrS p 96) 48) 24) 12) 4095

def fHull (p : Nat) : Nat :=
  dagForceWord (Nat.land p PackedRect.full) fun pf =>
    dagForceWord (fRowsOf pf) fun rp =>
      dagForceWord (fColsOf pf) fun cp =>
        Nat.land (fOrSL (fOrSL (fOrSL (fOrSL rp 6) 3) 1) 1)
                 (fOrSL (fOrSL (fOrSL (fOrSL cp 96) 48) 24) 12)

def fTw (as : List Nat) (o t : Nat) (k : Nat → Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => Nat → Nat → (Nat → Nat → Bool) → Bool)
    (fun o t cont => cont o t)
    (fun a _ ih o t cont =>
      dagForceWord (Nat.lor o a) fun o' =>
        dagForceWord (Nat.lor t (Nat.land o a)) fun t' =>
          ih o' t' cont)
    as) o t k

def fHullsOK (invT : Nat) (as : List Nat) (acc : Nat) : Bool :=
  (List.rec (motive := fun _ => Nat → Bool)
    (fun _ => true)
    (fun a _ ih acc =>
      dagForceWord (fHull (Nat.land a invT)) fun p =>
        Nat.beq (Nat.land p a) p &&
        Nat.beq (Nat.land acc p) 0 &&
        dagForceWord (Nat.lor acc p) fun acc' => ih acc')
    as) acc

def fAvOK1Cov (as : List Nat) : Bool :=
  fTw as 0 0 fun o t =>
    Nat.beq (Nat.land o PackedRect.full) PackedRect.full &&
    dagForceWord (Nat.xor t PackedRect.full) fun invT =>
      fHullsOK invT as 0

def fRect (x J : Nat) : Nat → Nat
  | 0 => 0
  | e + 1 =>
    dagForceWord (fRect x J e) fun r =>
      if PackedRect.tb x e then Nat.lor (Nat.shiftLeft J (Nat.mul 12 e)) r else r

def fRectW (x : Nat) : Nat :=
  dagForceWord x fun v =>
    dagForceWord (Nat.xor (Nat.shiftRight v 12) 4095) fun J =>
      fRect v J 12

theorem fOrS_eq (x s : Nat) : fOrS x s = PackedRect.orS x s := by
  simp [fOrS, PackedRect.orS, dagForceWordEq]

theorem fOrSL_eq (x s : Nat) : fOrSL x s = PackedRect.orSL x s := by
  simp [fOrSL, PackedRect.orSL, dagForceWordEq]

theorem fHull_eq (p : Nat) : fHull p = PackedRect.hull p := by
  simp [fHull, fRowsOf, fColsOf, PackedRect.hull, PackedRect.hullC, PackedRect.rowsOf,
    PackedRect.colsOf, dagForceWordEq, fOrS_eq, fOrSL_eq]

theorem fTw_eq (as : List Nat) (o t : Nat) (k : Nat → Nat → Bool) :
    fTw as o t k = k (Nat.lor o (PackedRect.orL as)) (PackedRect.tw as o t) := by
  induction as generalizing o t with
  | nil =>
    change k o t = k (o ||| 0) t
    simp
  | cons a l ih =>
    change dagForceWord (Nat.lor o a) (fun o' =>
      dagForceWord (Nat.lor t (Nat.land o a)) (fun t' => fTw l o' t' k)) = _
    rw [dagForceWordEq, dagForceWordEq, ih]
    change k ((o ||| a) ||| PackedRect.orL l) _ =
      k (o ||| (a ||| PackedRect.orL l)) _
    rw [Nat.lor_assoc]; rfl

theorem fHullsOK_eq (t : Nat) (as : List Nat) (acc : Nat) :
    fHullsOK (Nat.xor t PackedRect.full) as acc = PackedRect.hullsOK t as acc := by
  induction as generalizing acc with
  | nil => rfl
  | cons a l ih =>
    change dagForceWord (fHull (Nat.land a (Nat.xor t PackedRect.full))) (fun p =>
      Nat.beq (Nat.land p a) p && Nat.beq (Nat.land acc p) 0 &&
      dagForceWord (Nat.lor acc p) (fun acc' => fHullsOK (Nat.xor t PackedRect.full) l acc')) = _
    simp only [dagForceWordEq, fHull_eq, ih, PackedRect.hullsOK, PackedRect.priv, Bool.and_assoc]

theorem fAvOK1Cov_eq (as : List Nat) : fAvOK1Cov as = PackedRect.avOK1Cov as := by
  unfold fAvOK1Cov PackedRect.avOK1Cov PackedRect.avOK1
  rw [fTw_eq, dagForceWordEq, fHullsOK_eq]
  have h0 : Nat.lor 0 (PackedRect.orL as) = PackedRect.orL as := Nat.zero_or _
  rw [h0]

def fAvOK1 (as : List Nat) : Bool :=
  fTw as 0 0 fun _ t =>
    dagForceWord (Nat.xor t PackedRect.full) fun invT => fHullsOK invT as 0

theorem fAvOK1_eq (as : List Nat) : fAvOK1 as = PackedRect.avOK1 as := by
  unfold fAvOK1 PackedRect.avOK1
  rw [fTw_eq, dagForceWordEq, fHullsOK_eq]

theorem fRect_eq (x J : Nat) : ∀ n, fRect x J n = PackedRect.rect x J n
  | 0 => rfl
  | n + 1 => by
    unfold fRect PackedRect.rect
    rw [dagForceWordEq, fRect_eq x J n]
    cases PackedRect.tb x n <;> simp

theorem fRectW_eq (x : Nat) : fRectW x = PackedRect.rectW x := by
  simp [fRectW, PackedRect.rectW, dagForceWordEq, fRect_eq]

theorem chartBits_lt (w : Nat) (rows : List Nat) : chartBits w rows < 2 ^ rows.length := by
  induction rows with
  | nil => simp [chartBits]
  | cons r rs ih =>
    change (((w >>> r) &&& 1) ||| (chartBits w rs <<< 1)) < 2 ^ (rs.length + 1)
    have hb : ((w >>> r) &&& 1) < 2 := by
      have : ((w >>> r) &&& 1) ≤ 1 := Nat.and_le_right
      omega
    have hlo : (((w >>> r) &&& 1) ||| (chartBits w rs <<< 1)) =
        (chartBits w rs) * 2 + ((w >>> r) &&& 1) := by
      apply Nat.eq_of_testBit_eq
      intro i
      rw [Nat.testBit_or, Nat.testBit_shiftLeft]
      cases i with
      | zero =>
        simp only [Nat.not_le.mpr (by decide : 0 < 1), decide_false, Bool.false_and, Bool.or_false]
        have hm : (chartBits w rs * 2 + ((w >>> r) &&& 1)) % 2 = ((w >>> r) &&& 1) % 2 := by omega
        simp [Nat.testBit_zero, hm]
      | succ i =>
        have hgt : 1 ≤ i + 1 := by omega
        have hsub : i + 1 - 1 = i := by omega
        have hzero : ((w >>> r) &&& 1).testBit (i + 1) = false := by
          apply Nat.testBit_lt_two_pow
          have : 2 ≤ 2 ^ (i + 1) := by
            calc 2 = 2 ^ 1 := by rfl
            _ ≤ 2 ^ (i + 1) := Nat.pow_le_pow_right (by decide) (by omega)
          omega
        have hge : decide (i + 1 ≥ 1) = true := decide_eq_true (by omega)
        rw [hzero, Bool.false_or, hge, Bool.true_and, hsub]
        have hdiv : (chartBits w rs * 2 + ((w >>> r) &&& 1)) / 2 = chartBits w rs := by omega
        rw [Nat.testBit_succ, hdiv]
    rw [hlo, Nat.pow_succ]
    omega

theorem chartWord_xor {mask goal : Nat} {c : FC24}
    (ok : ChartOK mask goal c) (w : Nat) :
    chartWord c (mask ^^^ w) = 16777215 ^^^ chartWord c w := by
  have h16 : (16777215 : Nat) = 2 ^ 24 - 1 := by decide
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor, h16, Nat.testBit_two_pow_sub_one]
  by_cases hi : i < 24
  · rw [chartWordBit c (mask ^^^ w) hi, chartWordBit c w hi, Nat.testBit_xor, decide_eq_true hi]
    have hm : mask.testBit (chartRow c i) = true := by
      by_cases h12 : i < 12
      · exact chartPosMask ok h12
      · have hsub : 12 + (i - 12) = i := by omega
        rw [← hsub]
        exact chartNegMask ok (by omega)
    rw [hm]
  · have hge : 24 ≤ i := Nat.le_of_not_lt hi
    have hlt1 : chartWord c (mask ^^^ w) < 2 ^ i := by
      calc chartWord c (mask ^^^ w) < 2 ^ c.val.length := chartBits_lt _ _
      _ = 2 ^ 24 := by rw [c.property]
      _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge
    have hlt2 : chartWord c w < 2 ^ i := by
      calc chartWord c w < 2 ^ c.val.length := chartBits_lt _ _
      _ = 2 ^ 24 := by rw [c.property]
      _ ≤ 2 ^ i := Nat.pow_le_pow_right (by decide) hge
    rw [Nat.testBit_lt_two_pow hlt1, Nat.testBit_lt_two_pow hlt2, decide_eq_false hi]
    rfl

                                                                         
def dagUniqueFast2 (ws : List Nat) (bit p n accP accN : Nat)
    (k : Nat → Nat → Bool) : Bool :=
  (List.rec
    (motive := fun _ => Nat → Nat → Nat → Nat → Nat → (Nat → Nat → Bool) → Bool)
    (fun _ _ _ ap an cont => cont ap an)
    (fun w rest ih b p n ap an cont =>
      if Nat.beq p 0 || Nat.beq n 0 then cont ap an
      else
        dagForceWord (p &&& w) fun p1 =>
          dagForceWord (n &&& w) fun n1 =>
            dagForceWord (p ^^^ p1) fun p0 =>
              dagForceWord (n ^^^ n1) fun n0 =>
                match dagPartition false rest p1 n0 with
                | false =>
                  match dagPartition false rest p0 n1 with
                  | false => true
                  | true =>
                    dagForceWord (ap ||| b) fun ap1 =>
                      if !Nat.beq (ap1 &&& an) 0 then true
                      else dagForceWord (b + b) fun b2 =>
                        ih b2 p1 n1 ap1 an (fun ap2 an2 =>
                          if !Nat.beq (ap2 &&& an2) 0 then true
                          else ih b2 p0 n0 ap2 an2 cont)
                | true =>
                  match dagPartition false rest p0 n1 with
                  | false =>
                    dagForceWord (an ||| b) fun an1 =>
                      if !Nat.beq (ap &&& an1) 0 then true
                      else dagForceWord (b + b) fun b2 =>
                        ih b2 p1 n1 ap an1 (fun ap2 an2 =>
                          if !Nat.beq (ap2 &&& an2) 0 then true
                          else ih b2 p0 n0 ap2 an2 cont)
                  | true =>
                    dagForceWord (b + b) fun b2 =>
                      ih b2 p1 n1 ap an (fun ap2 an2 =>
                        if !Nat.beq (ap2 &&& an2) 0 then true
                        else ih b2 p0 n0 ap2 an2 cont))
    ws) bit p n accP accN k

theorem dagUniqueFast2Sound {mask : Nat} {all : List Nat} {sign : Nat → Bool} {f : Nat → Nat → Nat}
    {ws : List Nat} {idx bit p n ap an : Nat} {cont : Nat → Nat → Bool}
    (hDrop : all.drop idx = ws) (hBit : bit = 1 <<< idx)
    (hAcc : (∀ j, ap.testBit j = true → sign (all.getD j 0) = false) ∧
            (∀ j, an.testBit j = true → sign (all.getD j 0) = true))
    (hAct : ∀ p' n', p.testBit p' = true → n.testBit n' = true →
      f p' n' ∈ ws ∧ mask.testBit p' = true ∧ mask.testBit n' = true ∧
      (signedWord mask sign (f p' n')).testBit p' = true ∧
      (signedWord mask sign (f p' n')).testBit n' = false)
    (hCont : ∀ fp fn,
      (∀ j, fp.testBit j = true → sign (all.getD j 0) = false) →
      (∀ j, fn.testBit j = true → sign (all.getD j 0) = true) →
      cont fp fn = false) :
    dagUniqueFast2 ws bit p n ap an cont = false := by
  have sepNe {u : Nat} {p' n' : Nat} (hmp : mask.testBit p' = true) (hmn : mask.testBit n' = true)
      (h1 : (signedWord mask sign u).testBit p' = true)
      (h2 : (signedWord mask sign u).testBit n' = false)
      (heq : u.testBit p' = u.testBit n') : False := by
    cases hs : sign u <;> simp only [signedWord, hs, Bool.false_eq_true, ite_false, ite_true,
      Nat.testBit_xor, hmp, hmn, heq] at h1 h2
    · exact Bool.noConfusion (h1.symm.trans h2)
    · exact Bool.noConfusion (h1.symm.trans h2)
  have noConflict {x y : Nat}
      (hx : ∀ j, x.testBit j = true → sign (all.getD j 0) = false)
      (hy : ∀ j, y.testBit j = true → sign (all.getD j 0) = true) :
      (!Nat.beq (x &&& y) 0) = false := by
    have hz : x &&& y = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and, Nat.zero_testBit]
      cases hxj : x.testBit j
      · rfl
      · cases hyj : y.testBit j
        · rfl
        · exact False.elim (Bool.noConfusion ((hx j hxj).symm.trans (hy j hyj)))
    simp [hz]
  induction ws generalizing idx bit p n ap an cont with
  | nil => exact hCont ap an hAcc.1 hAcc.2
  | cons w rest ih =>
    change (if Nat.beq p 0 || Nat.beq n 0 then cont ap an
      else dagForceWord (p &&& w) fun p1 =>
        dagForceWord (n &&& w) fun n1 =>
          dagForceWord (p ^^^ p1) fun p0 =>
            dagForceWord (n ^^^ n1) fun n0 =>
              match dagPartition false rest p1 n0 with
              | false =>
                match dagPartition false rest p0 n1 with
                | false => true
                | true =>
                  dagForceWord (ap ||| bit) fun ap1 =>
                    if !Nat.beq (ap1 &&& an) 0 then true
                    else dagForceWord (bit + bit) fun b2 =>
                      dagUniqueFast2 rest b2 p1 n1 ap1 an (fun ap2 an2 =>
                        if !Nat.beq (ap2 &&& an2) 0 then true
                        else dagUniqueFast2 rest b2 p0 n0 ap2 an2 cont)
              | true =>
                match dagPartition false rest p0 n1 with
                | false =>
                  dagForceWord (an ||| bit) fun an1 =>
                    if !Nat.beq (ap &&& an1) 0 then true
                    else dagForceWord (bit + bit) fun b2 =>
                      dagUniqueFast2 rest b2 p1 n1 ap an1 (fun ap2 an2 =>
                        if !Nat.beq (ap2 &&& an2) 0 then true
                        else dagUniqueFast2 rest b2 p0 n0 ap2 an2 cont)
                | true =>
                  dagForceWord (bit + bit) fun b2 =>
                    dagUniqueFast2 rest b2 p1 n1 ap an (fun ap2 an2 =>
                      if !Nat.beq (ap2 &&& an2) 0 then true
                      else dagUniqueFast2 rest b2 p0 n0 ap2 an2 cont)) = false
    by_cases h0 : (Nat.beq p 0 || Nat.beq n 0) = true
    · simp only [h0, ite_true]; exact hCont ap an hAcc.1 hAcc.2
    · simp only [h0, Bool.false_eq_true, ite_false, dagForceWordEq]
      have hidxLt : idx < all.length := by
        by_contra hge
        have : all.drop idx = [] := List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)
        rw [this] at hDrop; cases hDrop
      have hwEq : all.getD idx 0 = w := by
        have hcons := List.drop_eq_getElem_cons hidxLt
        rw [hDrop] at hcons
        have := (List.cons.inj hcons).1
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidxLt] using this.symm
      have hDrop' : all.drop (idx + 1) = rest := by
        have hcons := List.drop_eq_getElem_cons hidxLt
        rw [hDrop] at hcons
        exact (List.cons.inj hcons).2.symm
      have hBit2 : bit + bit = 1 <<< (idx + 1) := by
        rw [hBit, Nat.shiftLeft_eq, Nat.shiftLeft_eq, Nat.one_mul, Nat.one_mul, Nat.pow_succ]
        omega
      have bitTest (j : Nat) : bit.testBit j = true → j = idx := by
        intro h
        rw [hBit, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow] at h
        exact (decide_eq_true_eq.mp h).symm
      have hAct1 : ∀ p' n', (p &&& w).testBit p' = true → (n &&& w).testBit n' = true →
          f p' n' ∈ rest ∧ mask.testBit p' = true ∧ mask.testBit n' = true ∧
          (signedWord mask sign (f p' n')).testBit p' = true ∧
          (signedWord mask sign (f p' n')).testBit n' = false := by
        intro p' n' hp' hn'
        rw [Nat.testBit_and, Bool.and_eq_true] at hp' hn'
        obtain ⟨hmem, hmp, hmn, h1, h2⟩ := hAct p' n' hp'.1 hn'.1
        rcases List.mem_cons.mp hmem with heq | hrest
        · rw [heq] at h1 h2
          exact False.elim (sepNe hmp hmn h1 h2 (hp'.2.trans hn'.2.symm))
        · exact ⟨hrest, hmp, hmn, h1, h2⟩
      have hAct0 : ∀ p' n', (p ^^^ (p &&& w)).testBit p' = true → (n ^^^ (n &&& w)).testBit n' = true →
          f p' n' ∈ rest ∧ mask.testBit p' = true ∧ mask.testBit n' = true ∧
          (signedWord mask sign (f p' n')).testBit p' = true ∧
          (signedWord mask sign (f p' n')).testBit n' = false := by
        intro p' n' hp' hn'
        have hp0 := dagOffBits hp'
        have hn0 := dagOffBits hn'
        obtain ⟨hmem, hmp, hmn, h1, h2⟩ := hAct p' n' hp0.1 hn0.1
        rcases List.mem_cons.mp hmem with heq | hrest
        · rw [heq] at h1 h2
          exact False.elim (sepNe hmp hmn h1 h2 (hp0.2.trans hn0.2.symm))
        · exact ⟨hrest, hmp, hmn, h1, h2⟩
      have hSignF (hP : dagPartition false rest (p &&& w) (n ^^^ (n &&& w)) = false) :
          sign w = false := by
        obtain ⟨p', n', hp', hn', hall⟩ := dagPartitionSound hP
        rw [Nat.testBit_and, Bool.and_eq_true] at hp'
        have hn0 := dagOffBits hn'
        obtain ⟨hmem, hmp, hmn, h1, h2⟩ := hAct p' n' hp'.1 hn0.1
        have hfw : f p' n' = w := by
          rcases List.mem_cons.mp hmem with heq | hrest
          · exact heq
          · exact False.elim (sepNe hmp hmn h1 h2 (by simpa using hall _ hrest))
        rw [hfw] at h1
        cases hs : sign w with
        | false => rfl
        | true =>
          simp only [signedWord, hs, ite_true, Nat.testBit_xor, hmp, hp'.2] at h1
          simp at h1
      have hSignT (hN : dagPartition false rest (p ^^^ (p &&& w)) (n &&& w) = false) :
          sign w = true := by
        obtain ⟨p', n', hp', hn', hall⟩ := dagPartitionSound hN
        have hp0 := dagOffBits hp'
        rw [Nat.testBit_and, Bool.and_eq_true] at hn'
        obtain ⟨hmem, hmp, hmn, h1, h2⟩ := hAct p' n' hp0.1 hn'.1
        have hfw : f p' n' = w := by
          rcases List.mem_cons.mp hmem with heq | hrest
          · exact heq
          · exact False.elim (sepNe hmp hmn h1 h2 (by simpa using hall _ hrest))
        rw [hfw] at h1
        cases hs : sign w with
        | true => rfl
        | false =>
          simp only [signedWord, hs, Bool.false_eq_true, ite_false] at h1
          rw [hp0.2] at h1; simp at h1
      have runTail {ap1 an1 : Nat}
          (h1 : (∀ j, ap1.testBit j = true → sign (all.getD j 0) = false) ∧
                (∀ j, an1.testBit j = true → sign (all.getD j 0) = true)) :
          dagUniqueFast2 rest (bit + bit) (p &&& w) (n &&& w) ap1 an1
            (fun ap2 an2 => if !Nat.beq (ap2 &&& an2) 0 then true
              else dagUniqueFast2 rest (bit + bit) (p ^^^ (p &&& w)) (n ^^^ (n &&& w)) ap2 an2 cont) = false := by
        apply ih hDrop' hBit2 h1 hAct1
        intro ap2 an2 hap2 han2
        rw [noConflict hap2 han2]
        exact ih hDrop' hBit2 ⟨hap2, han2⟩ hAct0 hCont
      cases hP : dagPartition false rest (p &&& w) (n ^^^ (n &&& w)) <;>
        cases hN : dagPartition false rest (p ^^^ (p &&& w)) (n &&& w)
      · exact False.elim (Bool.noConfusion ((hSignF hP).symm.trans (hSignT hN)))
      · have hsw := hSignF hP
        have hAp1 : ∀ j, (ap ||| bit).testBit j = true → sign (all.getD j 0) = false := by
          intro j hj
          rw [Nat.testBit_or, Bool.or_eq_true] at hj
          rcases hj with hj | hj
          · exact hAcc.1 j hj
          · rw [bitTest j hj, hwEq]; exact hsw
        dsimp only
        rw [noConflict hAp1 hAcc.2]
        exact runTail ⟨hAp1, hAcc.2⟩
      · have hsw := hSignT hN
        have hAn1 : ∀ j, (an ||| bit).testBit j = true → sign (all.getD j 0) = true := by
          intro j hj
          rw [Nat.testBit_or, Bool.or_eq_true] at hj
          rcases hj with hj | hj
          · exact hAcc.2 j hj
          · rw [bitTest j hj, hwEq]; exact hsw
        dsimp only
        rw [noConflict hAcc.1 hAn1]
        exact runTail ⟨hAcc.1, hAn1⟩
      · exact runTail hAcc

def fSignedExpandIdx (c : FC24)
    (fpMask fnMask : Nat) : List Nat → Nat → Nat → (List Nat → Bool) → Bool
  | [], _, _, k => k []
  | w :: rest, idx, ambig, k =>
    if fpMask.testBit idx then
      dagForceWord (fRectW (chartWord c w)) fun rw =>
        fSignedExpandIdx c fpMask fnMask rest (idx + 1) ambig (fun tl => k (rw :: tl))
    else if fnMask.testBit idx then
      dagForceWord (fRectW (16777215 ^^^ chartWord c w)) fun rw =>
        fSignedExpandIdx c fpMask fnMask rest (idx + 1) ambig (fun tl => k (rw :: tl))
    else if Nat.beq ambig 0 then false
    else
      dagForceWord (chartWord c w) fun cw =>
        dagForceWord (fRectW cw) fun rwP =>
          dagForceWord (fRectW (16777215 ^^^ cw)) fun rwN =>
            fSignedExpandIdx c fpMask fnMask rest (idx + 1) (ambig - 1) (fun tl => k (rwP :: tl) && k (rwN :: tl))

theorem fSignedExpandIdxSound {mask goal : Nat} {c : FC24}
    (ok : ChartOK mask goal c)
    {all xs : List Nat} {idx fpMask fnMask ambig : Nat} {sign : Nat → Bool} {k : List Nat → Bool}
    (hDrop : all.drop idx = xs)
    (hMask : (∀ j, fpMask.testBit j = true → sign (all.getD j 0) = false) ∧
      (∀ j, fnMask.testBit j = true → sign (all.getD j 0) = true))
    (hok : fSignedExpandIdx c fpMask fnMask xs idx ambig k = true) :
    k (xs.map (fun w => PackedRect.rectW (chartWord c (signedWord mask sign w)))) = true := by
  induction xs generalizing idx ambig k with
  | nil => exact hok
  | cons w rest ih =>
    have hidxLt : idx < all.length := by
      by_contra hge
      have : all.drop idx = [] := List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)
      rw [this] at hDrop; cases hDrop
    have hwEq : all.getD idx 0 = w := by
      have hcons := List.drop_eq_getElem_cons hidxLt
      rw [hDrop] at hcons
      have := (List.cons.inj hcons).1
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hidxLt] using this.symm
    have hDrop' : all.drop (idx + 1) = rest := by
      have hcons := List.drop_eq_getElem_cons hidxLt
      rw [hDrop] at hcons
      exact (List.cons.inj hcons).2.symm
    unfold fSignedExpandIdx at hok
    cases hfp : fpMask.testBit idx
    · cases hfn : fnMask.testBit idx
      · simp only [hfp, hfn, Bool.false_eq_true, ite_false] at hok
        cases ambig with
        | zero => simp at hok
        | succ ambig =>
          have hnz : Nat.beq (ambig + 1) 0 = false := natBeq_false (Nat.succ_ne_zero ambig)
          simp only [hnz, Bool.false_eq_true, ite_false, dagForceWordEq, fRectW_eq] at hok
          have r := ih hDrop' hok
          rcases Bool.and_eq_true_iff.mp r with ⟨rP, rN⟩
          cases hs : sign w
          · simpa [signedWord, hs] using rP
          · simpa [signedWord, hs, chartWord_xor ok w] using rN
      · simp only [hfp, hfn, Bool.false_eq_true, ite_false, ite_true, dagForceWordEq, fRectW_eq] at hok
        have hs : sign w = true := by rw [← hwEq]; exact hMask.2 idx hfn
        simpa [signedWord, hs, chartWord_xor ok w] using ih hDrop' hok
    · simp only [hfp, ite_true, dagForceWordEq, fRectW_eq] at hok
      have hs : sign w = false := by rw [← hwEq]; exact hMask.1 idx hfp
      simpa [signedWord, hs] using ih hDrop' hok

def dagSignedCheckFast2 (mask goal : Nat) (c : FC24) (ws : List Nat) : Bool :=
  dagUniqueFast2 ws 1 goal (mask ^^^ goal) 0 0 (fun fp fn =>
    if !Nat.beq (fp &&& fn) 0 then true
    else fSignedExpandIdx c fp fn ws 0 4 (fun rws => !fAvOK1Cov rws))


theorem dagSignedTightOpen {mask goal k t : Nat} {c : FC24} {ws : List Nat}
    (goalMask : Masked mask goal) (ok : ChartOK mask goal c) (nd : ws.Nodup)
    (live : LiveWord mask goal k t ws.toFinset) (hk : ws.toFinset.card + t = k+1) :
    dagSignedCheckFast2 mask goal c ws = false := by
  obtain ⟨sign, skw⟩ := signedKWFromLive live hk
  have rectTrue := signedChartRectangles ok nd skw
  obtain ⟨f, hf, _⟩ := skw
  have negInfo {x : Nat} (hx : (mask ^^^ goal).testBit x = true) :
      mask.testBit x = true ∧ goal.testBit x = false := by
    rw [Nat.testBit_xor] at hx
    have imp := fun ht : goal.testBit x = true => positiveInMask goalMask ht
    cases hm : mask.testBit x <;> cases ht : goal.testBit x <;> simp_all
  unfold dagSignedCheckFast2
  apply dagUniqueFast2Sound (all := ws) (sign := sign) (f := f) (idx := 0) (by simp) (by rfl)
    ⟨fun j h => by simp at h, fun j h => by simp at h⟩
  · intro p' n' hp' hn'
    have pm := positiveInMask goalMask hp'
    have nm := negInfo hn'
    have fspec := hf p' n' pm hp' nm.1 nm.2
    exact ⟨List.mem_toFinset.mp fspec.1, pm, nm.1, fspec.2.1, fspec.2.2⟩
  · intro fp fn hfp hfn
    have hz : fp &&& fn = 0 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [Nat.testBit_and, Nat.zero_testBit]
      cases h1 : fp.testBit j
      · rfl
      · cases h2 : fn.testBit j
        · rfl
        · exact False.elim (Bool.noConfusion ((hfp j h1).symm.trans (hfn j h2)))
    simp only [hz, Nat.beq_refl, Bool.not_true, Bool.false_eq_true, ite_false]
    apply Bool.eq_false_iff.mpr
    intro hbad
    have contra := fSignedExpandIdxSound ok (all := ws) (idx := 0) (by simp) ⟨hfp, hfn⟩ hbad
    simp [fAvOK1Cov_eq, rectTrue] at contra

                                                                                   
theorem dagSignedOpenFast2 {mask goal fuel : Nat} {c : FC24} {ws : List Nat}
    (goalMask : Masked mask goal) (ok : ChartOK mask goal c) (tight : ws.length = fuel)
    {k : Nat} (nd : ws.Nodup) (hkLe : k ≤ fuel) (live : LiveWord mask goal k 1 ws.toFinset) :
    dagSignedCheckFast2 mask goal c ws = false := by
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + 1 ≤ k + 1 at card
  have hk : ws.toFinset.card + 1 = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  exact dagSignedTightOpen goalMask ok nd live hk

def eraseAt : Nat → List Nat → List Nat
  | _, [] => []
  | 0, _ :: xs => xs
  | k + 1, x :: xs => x :: eraseAt k xs

theorem eraseAt_eq_erase {ws : List Nat} {k : Nat} (nd : ws.Nodup) (hk : k < ws.length) :
    eraseAt k ws = ws.erase (ws.getD k 0) := by
  induction ws generalizing k with
  | nil => simp at hk
  | cons w ws ih =>
    obtain ⟨hnotin, nd'⟩ := List.nodup_cons.mp nd
    cases k with
    | zero => simp [eraseAt, List.erase_cons_head]
    | succ k =>
      have hk' : k < ws.length := by simpa using hk
      have hmem : ws.getD k 0 ∈ ws := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk']
        exact List.getElem_mem hk'
      have hne : w ≠ ws.getD k 0 := fun h => hnotin (h ▸ hmem)
      have hne_beq : (w == ws.getD k 0) = false := beq_eq_false_iff_ne.mpr hne
      simp only [eraseAt, List.getD_cons_succ, List.erase_cons, hne_beq, Bool.false_eq_true, ite_false]
      rw [ih nd' hk']

theorem eraseAt_getD_lt {ws : List Nat} {a b : Nat} (hab : a < b) :
    (eraseAt b ws).getD a 0 = ws.getD a 0 := by
  induction ws generalizing a b with
  | nil => simp [eraseAt]
  | cons w ws ih =>
    cases b with
    | zero => omega
    | succ b =>
      cases a with
      | zero => rfl
      | succ a =>
        simp only [eraseAt, List.getD_cons_succ]
        exact ih (by omega)

theorem eraseAt_length {ws : List Nat} {k : Nat} (hk : k < ws.length) :
    (eraseAt k ws).length + 1 = ws.length := by
  induction ws generalizing k with
  | nil => simp at hk
  | cons w ws ih =>
    cases k with
    | zero => simp [eraseAt]
    | succ k =>
      simp only [eraseAt, List.length_cons]
      have := ih (by simpa using hk)
      omega

theorem eraseAt_nodup {ws : List Nat} {k : Nat} (nd : ws.Nodup) (hk : k < ws.length) :
    (eraseAt k ws).Nodup := by
  rw [eraseAt_eq_erase nd hk]
  exact nd.erase _

def dagKeptFast (ws : List Nat) (a b : Nat) (kl kr : Bool) : List Nat :=
  if kl then
    if kr then ws else eraseAt b ws
  else
    if kr then eraseAt a ws else eraseAt a (eraseAt b ws)

theorem dagKeptFast_eq {ws : List Nat} {a b op keep : Nat} (nd : ws.Nodup)
    (ha : a < ws.length) (hb : b < ws.length)
    (hlegal : (a = b ∧ op = 2) ∨ (a < b ∧ op < 2)) :
    dagKeptFast ws a b (keep.testBit 0) (op == 2 || keep.testBit 1) =
      dagKept ws op keep (ws.getD a 0) (ws.getD b 0) := by
  unfold dagKeptFast dagKept
  rcases hlegal with ⟨rfl, rfl⟩ | ⟨hab, hop⟩
  · simp only [beq_self_eq_true, Bool.true_or, ite_true, keepWord]
    cases keep.testBit 0
    · exact eraseAt_eq_erase nd ha
    · rfl
  · have hop2 : (op == 2) = false := natBeq_false (by omega)
    simp only [hop2, Bool.false_or]
    cases keep.testBit 0 <;> cases keep.testBit 1
    · simp only [Bool.false_eq_true, ite_false, keepWord]
      have hlen : a < (eraseAt b ws).length := by
        have := eraseAt_length hb; omega
      have hndB := eraseAt_nodup nd hb
      rw [eraseAt_eq_erase hndB hlen, eraseAt_getD_lt hab, eraseAt_eq_erase nd hb]
      exact List.erase_comm (ws.getD b 0) (ws.getD a 0)
    · simp only [Bool.false_eq_true, ite_false, ite_true, keepWord]
      exact eraseAt_eq_erase nd ha
    · simp only [Bool.false_eq_true, ite_false, ite_true, keepWord]
      exact eraseAt_eq_erase nd hb
    · simp only [ite_true, keepWord]

theorem flatCount_eraseAt {cm : Nat} {ws : List Nat} {k : Nat} (hk : k < ws.length) :
    flatCount cm (eraseAt k ws) + (if maskFlat cm (ws.getD k 0) then 1 else 0) = flatCount cm ws := by
  induction ws generalizing k with
  | nil => simp at hk
  | cons w ws ih =>
    cases k with
    | zero =>
      change flatCount cm ws + (if maskFlat cm w then 1 else 0) =
        if maskFlat cm w then flatCount cm ws + 1 else flatCount cm ws
      cases maskFlat cm w <;> simp
    | succ k =>
      have hk' : k < ws.length := by simpa using hk
      have := ih hk'
      change (if maskFlat cm w then flatCount cm (eraseAt k ws) + 1 else flatCount cm (eraseAt k ws)) +
        (if maskFlat cm (ws.getD k 0) then 1 else 0) =
        if maskFlat cm w then flatCount cm ws + 1 else flatCount cm ws
      cases maskFlat cm w <;> simp only [Bool.false_eq_true, ite_true, ite_false] <;> omega

def fStockWord (mask : Nat) (stock needed : List Nat) (word : Nat) : List Nat :=
  dagForceWord (word &&& mask) fun v =>
    if Nat.beq v 0 || Nat.beq v mask || natMem v stock || natMem v needed then needed
    else v :: needed

theorem fStockWord_eq (mask : Nat) (stock needed : List Nat) (word : Nat) :
    fStockWord mask stock needed word = stockWord mask stock needed word := by
  simp [fStockWord, stockWord, dagForceWordEq, natMem_eq, BEq.beq]

def fRecipeClosure (mask : Nat) (stock : List Nat) (history : List (Nat × Nat × Nat))
    (start : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) id
    (fun (out, a, b) _ next seen =>
      dagForceWord (out &&& mask) fun v =>
        next (if natMem v seen then fStockWord mask stock (fStockWord mask stock seen a) b else seen))
    history start

def fAvailB (mask : Nat) (bank : List Nat) (v : Nat) : Bool :=
  Nat.beq v 0 || Nat.beq v mask || natMem v bank

theorem fAvailB_eq (mask : Nat) (bank : List Nat) (v : Nat) :
    fAvailB mask bank v = availableB mask bank v := by
  simp [fAvailB, availableB, natMem_eq, natBeq_eq_beq]


def fReplayCPS (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) (k : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => List Nat → (List Nat → Bool) → Bool)
    (fun _ cont => cont [])
    (fun (w, a, b) _ next bank cont =>
      dagForceWord (w &&& mask) fun v =>
        if natMem v needed && !fAvailB mask bank v then
          dagForceWord (a &&& mask) fun am =>
            dagForceWord (b &&& mask) fun bm =>
              if fAvailB mask bank am &&
                 (Nat.beq v (mask ^^^ am) ||
                  (fAvailB mask bank bm && (Nat.beq v (am &&& bm) || Nat.beq v (am ||| bm)))) then
                next (v :: bank) (fun rl => cont (v :: rl))
              else next bank cont
        else next bank cont)
    recipes) bank k

theorem fReplayCPS_eq (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) (k : List Nat → Bool) :
    fReplayCPS mask needed recipes bank k =
      k (replayRecipes mask needed recipes bank) := by
  induction recipes generalizing bank k with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨w, a, b⟩ := r
    change dagForceWord (w &&& mask) (fun v =>
      if natMem v needed && !fAvailB mask bank v then
        dagForceWord (a &&& mask) fun am =>
          dagForceWord (b &&& mask) fun bm =>
            if fAvailB mask bank am &&
               (Nat.beq v (mask ^^^ am) ||
                (fAvailB mask bank bm && (Nat.beq v (am &&& bm) || Nat.beq v (am ||| bm)))) then
              fReplayCPS mask needed rs (v :: bank) (fun rl => k (v :: rl))
            else fReplayCPS mask needed rs bank k
      else fReplayCPS mask needed rs bank k) = _
    simp only [dagForceWordEq, natMem_eq, fAvailB_eq, ih]
    change (if needed.contains (w &&& mask) && !availableB mask bank (w &&& mask) then
      if recipeGate mask bank (w &&& mask) (a &&& mask) (b &&& mask) then _
      else _ else _) = _
    unfold replayRecipes
    dsimp only
    cases h1 : (needed.contains (w &&& mask) && !availableB mask bank (w &&& mask))
    · simp [h1]
    · cases h2 : recipeGate mask bank (w &&& mask) (a &&& mask) (b &&& mask) <;> simp [h1, h2]

                                      
def preprojectGo (cm : Nat) (cstock : List Nat) :
    Nat → Nat → Nat → List (Nat × Nat) → List Nat →
    (Nat → Nat → List (Nat × Nat) → Bool) → Bool
  | _, fc, fmask, ns, [], cont => cont fc fmask ns
  | j, fc, fmask, ns, w :: rest, cont =>
    dagForceWord (w &&& cm) fun v =>
      if Nat.beq v 0 || Nat.beq v cm then
        dagForceWord (fc + 1) fun fc' =>
          dagForceWord (fmask ||| (1 <<< j)) fun fm' =>
            preprojectGo cm cstock (j + 1) fc' fm' ns rest cont
      else if natMem v cstock then
        preprojectGo cm cstock (j + 1) fc fmask ns rest cont
      else
        preprojectGo cm cstock (j + 1) fc fmask ((j, v) :: ns) rest cont


def forcePreCuts (ws : List Nat) (cuts : List FBnd)
    (k : List FPCut → Bool) : Bool :=
  (List.rec (motive := fun _ => (List FPCut → Bool) → Bool)
    (fun c => c [])
    (fun bound _ next c =>
      let (cm, cstock, lower, _goal) := bound
      preprojectGo cm cstock 0 0 0 [] ws fun fc fmask ns =>
        next fun tl => c ((cm, cstock, lower, fc, fmask, ns) :: tl))
    cuts) k

def preCutValid (mask target : Nat) (ws : List Nat)
    (pc : FPCut) : Prop :=
  let (cm, cstock, lower, pfc, pfmask, pns) := pc
  Lower cm cstock (target &&& cm) lower ∧
  mask &&& cm = cm ∧
  (target &&& cm) ≠ 0 ∧ (target &&& cm) ≠ cm ∧
  pfc = flatCount cm ws ∧
  (∀ j, j < ws.length → pfmask.testBit j = maskFlat cm (ws.getD j 0)) ∧
  (∀ j, j < ws.length → availableB cm cstock (ws.getD j 0 &&& cm) = false →
    (j, ws.getD j 0 &&& cm) ∈ pns)

theorem preprojectGoElim {cm : Nat} {cstock all rest : List Nat}
    {j fc fmask : Nat} {ns : List (Nat × Nat)}
    {cont : Nat → Nat → List (Nat × Nat) → Bool}
    (hDrop : all.drop j = rest)
    (hFc : fc + flatCount cm rest = flatCount cm all)
    (hFmLt : ∀ i, i < j → fmask.testBit i = maskFlat cm (all.getD i 0))
    (hFmGe : ∀ i, j ≤ i → fmask.testBit i = false)
    (hNs : ∀ i, i < j → availableB cm cstock (all.getD i 0 &&& cm) = false →
      (i, all.getD i 0 &&& cm) ∈ ns)
    (hRun : preprojectGo cm cstock j fc fmask ns rest cont = true) :
    ∃ fc' fmask' ns',
      fc' = flatCount cm all ∧
      (∀ i, i < all.length → fmask'.testBit i = maskFlat cm (all.getD i 0)) ∧
      (∀ i, i < all.length → availableB cm cstock (all.getD i 0 &&& cm) = false →
        (i, all.getD i 0 &&& cm) ∈ ns') ∧
      cont fc' fmask' ns' = true := by
  induction rest generalizing j fc fmask ns with
  | nil =>
    have hjGe : all.length ≤ j := List.drop_eq_nil_iff.mp hDrop
    exact ⟨fc, fmask, ns, by simpa [flatCount] using hFc,
      fun i hi => hFmLt i (by omega), fun i hi => hNs i (by omega), hRun⟩
  | cons w tail ih =>
    have hjLt : j < all.length := by
      by_contra hge
      have : all.drop j = [] := List.drop_eq_nil_of_le (Nat.le_of_not_lt hge)
      rw [this] at hDrop; cases hDrop
    have hwEq : all.getD j 0 = w := by
      have hcons := List.drop_eq_getElem_cons hjLt
      rw [hDrop] at hcons
      have := (List.cons.inj hcons).1
      simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjLt] using this.symm
    have hDrop' : all.drop (j + 1) = tail := by
      have hcons := List.drop_eq_getElem_cons hjLt
      rw [hDrop] at hcons
      exact (List.cons.inj hcons).2.symm
    unfold preprojectGo at hRun
    rw [dagForceWordEq] at hRun
    have hFlEq : (Nat.beq (w &&& cm) 0 || Nat.beq (w &&& cm) cm) = maskFlat cm w := by
      simp [maskFlat, natBeq_eq_beq]
    cases hfl : (Nat.beq (w &&& cm) 0 || Nat.beq (w &&& cm) cm)
    · have hmf : maskFlat cm w = false := hFlEq.symm.trans hfl
      have hFc' : fc + flatCount cm tail = flatCount cm all := by
        change fc + (if maskFlat cm w then flatCount cm tail + 1 else flatCount cm tail) = flatCount cm all at hFc
        simpa [hmf] using hFc
      have hFmLt' : ∀ i, i < j + 1 → fmask.testBit i = maskFlat cm (all.getD i 0) := by
        intro i hi
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
        · exact hFmLt i hlt
        · subst heq; rw [hwEq, hmf]; exact hFmGe i (Nat.le_refl _)
      have hFmGe' : ∀ i, j + 1 ≤ i → fmask.testBit i = false := fun i hi => hFmGe i (by omega)
      simp only [hfl, Bool.false_eq_true, ite_false] at hRun
      cases hmem : natMem (w &&& cm) cstock
      · simp only [hmem, Bool.false_eq_true, ite_false] at hRun
        apply ih hDrop' hFc' hFmLt' hFmGe' _ hRun
        intro i hi hav
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | rfl
        · exact List.mem_cons_of_mem _ (hNs i hlt hav)
        · rw [hwEq]; exact List.mem_cons_self
      · simp only [hmem, ite_true] at hRun
        apply ih hDrop' hFc' hFmLt' hFmGe' _ hRun
        intro i hi hav
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
        · exact hNs i hlt hav
        · subst heq
          rw [hwEq] at hav
          have hmem' : cstock.contains (w &&& cm) = true := by rw [← natMem_eq]; exact hmem
          simp only [availableB, hmem', Bool.or_true] at hav
          cases hav
    · have hmf : maskFlat cm w = true := hFlEq.symm.trans hfl
      have hFc' : (fc + 1) + flatCount cm tail = flatCount cm all := by
        change fc + (if maskFlat cm w then flatCount cm tail + 1 else flatCount cm tail) = flatCount cm all at hFc
        simp only [hmf, ite_true] at hFc
        omega
      have hFmLt' : ∀ i, i < j + 1 → (fmask ||| (1 <<< j)).testBit i = maskFlat cm (all.getD i 0) := by
        intro i hi
        rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
        rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
        · have hne : j ≠ i := by omega
          simp [hne, hFmLt i hlt]
        · subst heq; rw [hwEq, hmf]; simp
      have hFmGe' : ∀ i, j + 1 ≤ i → (fmask ||| (1 <<< j)).testBit i = false := by
        intro i hi
        rw [Nat.testBit_or, Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow]
        have hne : j ≠ i := by omega
        simp [hne, hFmGe i (by omega)]
      simp only [hfl, ite_true, dagForceWordEq] at hRun
      apply ih hDrop' hFc' hFmLt' hFmGe' _ hRun
      intro i hi hav
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
      · exact hNs i hlt hav
      · subst heq
        rw [hwEq] at hav
        have hv : ((w &&& cm) == 0 || (w &&& cm) == cm) = true := by simpa [maskFlat] using hmf
        simp only [availableB, hv, Bool.true_or] at hav
        contradiction


theorem forcePreCutsElim {mask target : Nat} {ws : List Nat}
    {cuts : List FBnd}
    {k : List FPCut → Bool}
    (hKnown : Known cuts)
    (hValid : ∀ b ∈ cuts, mask &&& b.1 = b.1 ∧ target &&& b.1 = b.2.2.2 ∧
      b.2.2.2 ≠ 0 ∧ b.2.2.2 ≠ b.1)
    (hRun : forcePreCuts ws cuts k = true) :
    ∃ pcs, (∀ pc ∈ pcs, preCutValid mask target ws pc) ∧ k pcs = true := by
  induction cuts generalizing k with
  | nil => exact ⟨[], fun _ h => False.elim (List.not_mem_nil h), hRun⟩
  | cons b bs ih =>
    obtain ⟨cm, cstock, lower, goal⟩ := b
    change preprojectGo cm cstock 0 0 0 [] ws (fun fc fmask ns =>
      forcePreCuts ws bs (fun tl => k ((cm, cstock, lower, fc, fmask, ns) :: tl))) = true at hRun
    obtain ⟨fc', fmask', ns', hfc, hfm, hns, htail⟩ :=
      preprojectGoElim (all := ws) (by simp) (by simp) (fun _ h => by omega) (fun _ _ => by simp)
        (fun _ h => by omega) hRun
    obtain ⟨pcs, hpcs, hk⟩ := ih (fun x hx => hKnown x (List.mem_cons_of_mem _ hx))
      (fun x hx => hValid x (List.mem_cons_of_mem _ hx)) htail
    have hbK := hKnown _ List.mem_cons_self
    have hbV := hValid _ List.mem_cons_self
    obtain ⟨hsm, hge, hnz, hnf⟩ := hbV
    refine ⟨(cm, cstock, lower, fc', fmask', ns') :: pcs, ?_, hk⟩
    intro pc hpc
    rcases List.mem_cons.mp hpc with rfl | hmem
    · refine ⟨by simpa [hge] using hbK, hsm, ?_, ?_, hfc, hfm, hns⟩
      · simpa [hge] using hnz
      · simpa [hge] using hnf
    · exact hpcs pc hmem

def collectStartBudget (a b : Nat) (kl kr : Bool) (ns : List (Nat × Nat)) (init : List Nat)
    (initLen maxLen : Nat) (k : List Nat → Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => List Nat → Nat → (List Nat → Nat → Bool) → Bool)
    (fun acc len c => c acc len)
    (fun p _ next acc len c =>
      if (!kl && Nat.beq p.1 a) || (!kr && Nat.beq p.1 b) then next acc len c
      else if natMem p.2 acc then next acc len c
      else
        dagForceWord (len + 1) fun len' =>
          if Nat.ble maxLen len' then false
          else next (p.2 :: acc) len' c)
    ns) init initLen k

theorem collectStartBudgetElim {a b : Nat} {kl kr : Bool} {ns : List (Nat × Nat)}
    {init : List Nat} {initLen maxLen : Nat} {k : List Nat → Nat → Bool}
    (hRun : collectStartBudget a b kl kr ns init initLen maxLen k = true) :
    ∃ start len,
      (∀ v ∈ init, v ∈ start) ∧
      (∀ p ∈ ns, (kl = true ∨ p.1 ≠ a) → (kr = true ∨ p.1 ≠ b) → p.2 ∈ start) ∧
      k start len = true := by
  induction ns generalizing init initLen with
  | nil => exact ⟨init, initLen, fun _ h => h, fun _ h => False.elim (List.not_mem_nil h), hRun⟩
  | cons p ps ih =>
    change (if (!kl && Nat.beq p.1 a) || (!kr && Nat.beq p.1 b) then
        collectStartBudget a b kl kr ps init initLen maxLen k
      else if natMem p.2 init then
        collectStartBudget a b kl kr ps init initLen maxLen k
      else
        dagForceWord (initLen + 1) fun len' =>
          if Nat.ble maxLen len' then false
          else collectStartBudget a b kl kr ps (p.2 :: init) len' maxLen k) = true at hRun
    by_cases hskip : ((!kl && Nat.beq p.1 a) || (!kr && Nat.beq p.1 b)) = true
    · simp only [hskip, ite_true] at hRun
      obtain ⟨st, ln, hinit, hps, hk⟩ := ih hRun
      refine ⟨st, ln, hinit, ?_, hk⟩
      intro q hq hka hkb
      rcases List.mem_cons.mp hq with rfl | htl
      · simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', Nat.beq_eq] at hskip
        rcases hskip with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rcases hka with h | h <;> simp_all
        · rcases hkb with h | h <;> simp_all
      · exact hps q htl hka hkb
    · simp only [hskip, Bool.false_eq_true, ite_false] at hRun
      cases hmem : natMem p.2 init
      · simp only [hmem, Bool.false_eq_true, ite_false, dagForceWordEq] at hRun
        cases hcap : Nat.ble maxLen (initLen + 1)
        · simp only [hcap, Bool.false_eq_true, ite_false] at hRun
          obtain ⟨st, ln, hinit, hps, hk⟩ := ih hRun
          refine ⟨st, ln, fun v hv => hinit v (List.mem_cons_of_mem _ hv), ?_, hk⟩
          intro q hq hka hkb
          rcases List.mem_cons.mp hq with rfl | htl
          · exact hinit q.2 List.mem_cons_self
          · exact hps q htl hka hkb
        · simp [hcap] at hRun
      · simp only [hmem, ite_true] at hRun
        obtain ⟨st, ln, hinit, hps, hk⟩ := ih hRun
        refine ⟨st, ln, hinit, ?_, hk⟩
        intro q hq hka hkb
        rcases List.mem_cons.mp hq with rfl | htl
        · exact hinit q.2 (natMem_iff.mp hmem)
        · exact hps q htl hka hkb


def dagPreCutClosesV3D (cfuel a b : Nat) (kl kr : Bool) (out x y : Nat)
    (chist revHist : List (Nat × Nat × Nat))
    (pc : FPCut) : Bool :=
  let (cm, cstock, lower, pfc, pfmask, pns) := pc
  dagForceWord (out &&& cm) fun ov =>
    let outFlat := Nat.beq ov 0 || Nat.beq ov cm
    let dropA := if !kl && pfmask.testBit a then 1 else 0
    let dropB := if !kr && pfmask.testBit b then 1 else 0
    let childFc := pfc + (if outFlat then 1 else 0) - dropA - dropB
    dagForceWord (cfuel - childFc) fun remaining =>
      if Nat.blt remaining lower then
        dagForceWord (lower - remaining) fun maxStart =>
          let outInStock := outFlat || natMem ov cstock
          let initStart := if outInStock then [] else [ov]
          let initLen := if outInStock then 0 else 1
          if Nat.ble maxStart initLen then false
          else
            collectStartBudget a b kl kr pns initStart initLen maxStart fun start _ =>
              match start with
              | [] => true
              | _ =>
                dagForceWords (fRecipeClosure cm cstock chist start) fun needed =>
                  if Nat.blt (needed.length + remaining) lower then
                    fReplayCPS cm needed (revHist ++ [(out, x, y)]) cstock fun replay =>
                      Nat.blt (replay.length + remaining) lower &&
                        start.all (fun v => natMem v replay)
                  else false
      else false

theorem dagPreCutClosesV3DSound {mask target cfuel a b : Nat} {kl kr : Bool}
    {out x y : Nat} {ws : List Nat} {history : List (Nat × Nat × Nat)}
    {pc : FPCut}
    (hNd : ws.Nodup) (ha : a < ws.length) (hb : b < ws.length)
    (hDistinct : (a = b ∧ kr = true) ∨ a < b)
    (hValid : preCutValid mask target ws pc)
    (hViable : WordViable mask target (cfuel, out :: dagKeptFast ws a b kl kr, (out, x, y) :: history)) :
    dagPreCutClosesV3D cfuel a b kl kr out x y ((out, x, y) :: history) history.reverse pc = false := by
  obtain ⟨cm, cstock, lower, pfc, pfmask, pns⟩ := pc
  obtain ⟨hKnown, hSub, hNz, hNf, hPfc, hPfmask, hPns⟩ := hValid
  let rest := dagKeptFast ws a b kl kr
  let cws := out :: rest
  let chist := (out, x, y) :: history
  obtain ⟨cNd, k, t, hkFuel, hLive⟩ := hViable
  change k ≤ cfuel at hkFuel
  change LiveWord mask target k t cws.toFinset at hLive
  apply Bool.eq_false_iff.mpr
  intro hc
  unfold dagPreCutClosesV3D at hc
  simp only [dagForceWordEq] at hc
  have hChildFc : pfc + (if (Nat.beq (out &&& cm) 0 || Nat.beq (out &&& cm) cm) then 1 else 0) -
      (if !kl && pfmask.testBit a then 1 else 0) - (if !kr && pfmask.testBit b then 1 else 0) =
      flatCount cm cws := by
    have hFlOut : (Nat.beq (out &&& cm) 0 || Nat.beq (out &&& cm) cm) = maskFlat cm out := by
      simp [maskFlat, natBeq_eq_beq]
    have hCwsFc : flatCount cm cws = flatCount cm rest + (if maskFlat cm out then 1 else 0) := by
      change (if maskFlat cm out then flatCount cm rest + 1 else flatCount cm rest) = _
      cases maskFlat cm out <;> simp
    rw [hFlOut, hCwsFc, hPfc, hPfmask a ha, hPfmask b hb]
    have hRestFc : flatCount cm rest + (if !kl && maskFlat cm (ws.getD a 0) then 1 else 0) +
        (if !kr && maskFlat cm (ws.getD b 0) then 1 else 0) = flatCount cm ws := by
      unfold rest dagKeptFast
      rcases hDistinct with ⟨rfl, rfl⟩ | hab
      · cases kl
        · simp only [Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true,
            Bool.true_and, Bool.false_and, Nat.add_zero]
          exact flatCount_eraseAt ha
        · simp
      · cases kl <;> cases kr
        · simp only [Bool.false_eq_true, ite_false, Bool.not_false, Bool.true_and]
          have ha' : a < (eraseAt b ws).length := by have := eraseAt_length hb; omega
          have h1 := flatCount_eraseAt (cm := cm) ha'
          rw [eraseAt_getD_lt hab] at h1
          have h2 := flatCount_eraseAt (cm := cm) hb
          omega
        · simp only [Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true,
            Bool.true_and, Bool.false_and, Nat.add_zero]
          exact flatCount_eraseAt ha
        · simp only [Bool.false_eq_true, ite_false, ite_true, Bool.not_false, Bool.not_true,
            Bool.true_and, Bool.false_and, Nat.add_zero]
          exact flatCount_eraseAt hb
        · simp
    omega
  rw [hChildFc] at hc
  split at hc <;> try contradiction
  rename_i hRemLt
  have hRemLt' : cfuel - flatCount cm cws < lower := Nat.blt_eq.mp hRemLt
  by_cases hCapOut : Nat.ble (lower - (cfuel - flatCount cm cws))
      (if (Nat.beq (out &&& cm) 0 || Nat.beq (out &&& cm) cm || natMem (out &&& cm) cstock) = true then 0 else 1) = true
  · simp only [hCapOut, ite_true] at hc
    cases hc
  simp only [hCapOut, ite_false] at hc
  obtain ⟨start, _, hInitSub, hNsSub, hStartOK⟩ := collectStartBudgetElim hc
  have hPn : ¬maskedFlat cm target := fun h => h.elim hNz hNf
  obtain ⟨n, hn, hBuild⟩ := maskedBuild hLive cm hSub hPn
  rw [← flatCountCard cm cNd] at hn
  change n + flatCount cm cws ≤ k at hn
  have hMemOrStart : ∀ w ∈ cws, AvailableWord cm cstock (w &&& cm) ∨ (w &&& cm) ∈ start := by
    intro w hw
    rcases List.mem_cons.mp hw with heq | hwRest
    · subst heq
      have hOutEq : (Nat.beq (w &&& cm) 0 || Nat.beq (w &&& cm) cm || natMem (w &&& cm) cstock) =
          availableB cm cstock (w &&& cm) := by
        simp [availableB, natMem_eq, natBeq_eq_beq, Bool.or_assoc]
      cases hav : availableB cm cstock (w &&& cm)
      · right
        apply hInitSub
        have hfalse : (Nat.beq (w &&& cm) 0 || Nat.beq (w &&& cm) cm || natMem (w &&& cm) cstock) = false :=
          hOutEq.trans hav
        simp [hfalse]
      · exact Or.inl (availableB_spec.mp hav)
    · have hRestEq : rest = keepWord kr (ws.getD b 0) (keepWord kl (ws.getD a 0) ws) := by
        unfold rest dagKeptFast
        rcases hDistinct with ⟨rfl, rfl⟩ | hab
        · cases kl <;> simp [keepWord, eraseAt_eq_erase hNd ha]
        · cases kl <;> cases kr
          · simp only [Bool.false_eq_true, ite_false, keepWord]
            have ha' : a < (eraseAt b ws).length := by have := eraseAt_length hb; omega
            rw [eraseAt_eq_erase (eraseAt_nodup hNd hb) ha', eraseAt_getD_lt hab, eraseAt_eq_erase hNd hb]
            exact List.erase_comm (ws.getD b 0) (ws.getD a 0)
          · simp [keepWord, eraseAt_eq_erase hNd ha]
          · simp [keepWord, eraseAt_eq_erase hNd hb]
          · simp [keepWord]
      rw [hRestEq] at hwRest
      have hRight := dagKeepMem (dagKeepNodup hNd kl (ws.getD a 0)) hwRest
      have hLeft := dagKeepMem hNd hRight.1
      obtain ⟨j, hjLt, hjEq⟩ := List.mem_iff_getElem.mp hLeft.1
      have hAt : ws.getD j 0 = w := by
        simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hjLt] using hjEq
      have hKa : kl = true ∨ j ≠ a := hLeft.2.imp id (fun hne heq => hne (heq ▸ hAt).symm)
      have hKb : kr = true ∨ j ≠ b := hRight.2.imp id (fun hne heq => hne (heq ▸ hAt).symm)
      cases hav : availableB cm cstock (w &&& cm)
      · right
        have hInNs := hPns j hjLt (by rwa [hAt])
        have hInSt := hNsSub (j, ws.getD j 0 &&& cm) hInNs hKa hKb
        rw [← hAt]; exact hInSt
      · exact Or.inl (availableB_spec.mp hav)
  cases start with
  | nil =>
    have hSupply : ∀ w ∈ projectedStock cm cws.toFinset, AvailableWord cm cstock w := by
      intro w hw
      simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image, List.mem_toFinset] at hw
      rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact (hMemOrStart v hv).resolve_right (List.not_mem_nil)
    obtain ⟨ys, hy, hBuilt, hAvail⟩ := buildableWords hBuild hSupply
    have hEnough := hKnown ys hBuilt hAvail
    omega
  | cons s0 ss =>
    simp only [dagForceWordsEq] at hStartOK
    split at hStartOK <;> try contradiction
    rw [fReplayCPS_eq] at hStartOK
    simp only [Bool.and_eq_true, Nat.blt_eq, List.all_eq_true, natMem_iff] at hStartOK
    obtain ⟨hRlenLt, hStartRep⟩ := hStartOK
    let needed := fRecipeClosure cm cstock chist (s0 :: ss)
    let r := replayRecipes cm needed (history.reverse ++ [(out, x, y)]) cstock
    have hSupply : ∀ w ∈ projectedStock cm cws.toFinset, AvailableWord cm (r ++ cstock) w := by
      intro w hw
      simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image, List.mem_toFinset] at hw
      rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · rcases hMemOrStart v hv with hav | hst
        · exact availableWeaken (fun u hu => Or.inr (Or.inr (List.mem_append_right _ hu))) hav
        · exact Or.inr (Or.inr (List.mem_append_left _ (hStartRep _ hst)))
    obtain ⟨ys, hy, hBuilt, hAvail⟩ := buildableWords hBuild hSupply
    have hRBuilt : WordBuilds cm cstock r :=
      replayRecipesBuilds cm needed (history.reverse ++ [(out, x, y)]) cstock
    have hBoth := buildsAppend hRBuilt hBuilt
    have hHit : AvailableWord cm ((r ++ ys) ++ cstock) (target &&& cm) :=
      availableWeaken (fun v hv => Or.inr (Or.inr (by
        simpa [List.mem_append, or_assoc, or_left_comm, or_comm] using hv))) hAvail
    have hEnough := hKnown (r ++ ys) hBoth hHit
    simp only [List.length_append] at hEnough
    dsimp only [r, needed, chist] at hEnough
    omega

def listGetOpt {α : Type} : List α → Nat → Option α
  | [], _ => none
  | a :: _, 0 => some a
  | _ :: tl, n + 1 => listGetOpt tl n

theorem listGetOpt_mem {α : Type} {xs : List α} {n : Nat} {a : α}
    (h : listGetOpt xs n = some a) : a ∈ xs := by
  induction xs generalizing n with
  | nil => cases h
  | cons x tl ih =>
    cases n with
    | zero => cases h; exact List.mem_cons_self
    | succ n => exact List.mem_cons_of_mem _ (ih h)

                                                             
def decodeCutListGo (cuts : Array FBnd)
    (entryBits emask : Nat) : Nat → Nat → List FBnd
  | 0, _ => []
  | k + 1, r =>
    let code := r &&& emask
    if Nat.beq code 0 then []
    else match cuts[code - 1]? with
         | none => decodeCutListGo cuts entryBits emask k (r >>> entryBits)
         | some b => b :: decodeCutListGo cuts entryBits emask k (r >>> entryBits)

def decodeCutList (cuts : Array FBnd)
    (packed nodeW entryBits maxK i : Nat) : List FBnd :=
  decodeCutListGo cuts entryBits (fullMask entryBits) maxK (unpack packed nodeW i)

theorem decodeCutListGo_mem {cuts : Array FBnd}
    {entryBits emask maxK r : Nat} {b : FBnd}
    (hb : b ∈ decodeCutListGo cuts entryBits emask maxK r) :
    b ∈ cuts.toList := by
  induction maxK generalizing r with
  | zero => cases hb
  | succ k ih =>
    unfold decodeCutListGo at hb
    dsimp only at hb
    split at hb
    · cases hb
    · split at hb
      · exact ih hb
      next b' hget =>
        rcases List.mem_cons.mp hb with rfl | htl
        · exact Array.mem_toList_iff.mpr (Array.mem_of_getElem? hget)
        · exact ih htl

theorem decodeCutList_mem {cuts : Array FBnd}
    {packed nodeW entryBits maxK i : Nat} {b : FBnd}
    (hb : b ∈ decodeCutList cuts packed nodeW entryBits maxK i) :
    b ∈ cuts.toList :=
  decodeCutListGo_mem hb

                                                  
def dagPackWords64 (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ tail => (w &&& fullMask 64) ||| (tail <<< 64)) ws

def dagLaneMarks64 (n : Nat) : Nat :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 64)) n

theorem dagPackBits64 {ws : List Nat} {i row : Nat} (inside : i < ws.length) (width : row < 64) :
    (dagPackWords64 ws).testBit (64 * i + row) = (ws.getD i 0).testBit row := by
  induction ws generalizing i with
  | nil => simp at inside
  | cons w ws ih =>
    change ((w &&& fullMask 64) ||| (dagPackWords64 ws <<< 64)).testBit (64 * i + row) = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    cases i with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, fullMask, Nat.testBit_two_pow_sub_one, ge_iff_le,
        decide_eq_true width, Bool.and_true, decide_eq_false (Nat.not_le.mpr width), Bool.false_and,
        Bool.or_false]
      rfl
    | succ i =>
      have hi : i < ws.length := by simpa using inside
      have crossed : 64 ≤ 64 * i.succ + row := by omega
      have offset : 64 * i.succ + row - 64 = 64 * i + row := by omega
      have past : ¬ 64 * i.succ + row < 64 := by omega
      simp only [fullMask, Nat.testBit_two_pow_sub_one, ge_iff_le, decide_eq_false past,
        Bool.and_false, Bool.false_or, decide_eq_true crossed, Bool.true_and, offset, ih hi]
      rfl

theorem dagMarkBits64 {length i : Nat} (inside : i < length) :
    (dagLaneMarks64 length).testBit (64 * i) = true := by
  induction length generalizing i with
  | zero => omega
  | succ length ih =>
    change (1 ||| (dagLaneMarks64 length <<< 64)).testBit (64 * i) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < length := by omega
      have crossed : 64 ≤ 64 * i.succ := by omega
      have offset : 64 * i.succ - 64 = 64 * i := by omega
      simp [crossed, offset, ih hi]

def dagSampleOK (mask goal : Nat) (sample : Nat × Nat) : Bool :=
  treeBlock 0 sample.2 fun idx =>
    let code := unpack sample.1 18 idx
    let p := code &&& 511
    let n := code >>> 9
    goal.testBit p && mask.testBit n && !goal.testBit n && Nat.blt p 64 && Nat.blt n 64

def dagPackedPair64Pre (sampleTable sampleSize packed marks erased out : Nat)
    (directed : Bool) (idx : Nat) : Bool :=
  Nat.blt idx sampleSize &&
  dagForceWord (unpack sampleTable 18 idx) fun code =>
    dagForceWord (code &&& 511) fun p =>
      dagForceWord (code >>> 9) fun n =>
        let gateOK := if directed then !out.testBit p || out.testBit n else out.testBit p == out.testBit n
        gateOK &&
          let up := (packed >>> p) &&& marks
          let down := (packed >>> n) &&& marks
          let contrast := if directed then up &&& (down ^^^ marks) else up ^^^ down
          Nat.beq (contrast &&& (marks ^^^ erased)) 0

theorem dagPackedPair64PreSound {mask goal out : Nat} {sample : Nat × Nat} {ws : List Nat}
    {directed : Bool} {a b idx : Nat} {left right : Bool}
    (nd : ws.Nodup) (hSamp : dagSampleOK mask goal sample = true)
    (checked : dagPackedPair64Pre sample.1 sample.2 (dagPackWords64 ws) (dagLaneMarks64 ws.length)
      ((if left then 0 else 1 <<< (64 * a)) ||| (if right then 0 else 1 <<< (64 * b)))
      out directed idx = true) :
    dagPairReject mask goal directed
      (out :: keepWord right (ws.getD b 0) (keepWord left (ws.getD a 0) ws))
      [unpack sample.1 18 idx] = true := by
  unfold dagPackedPair64Pre at checked
  simp only [dagForceWordEq, Bool.and_eq_true, Nat.blt_eq] at checked
  obtain ⟨hIdxLt, output, closure⟩ := checked
  have hAt := treeBlock_at hSamp (i := idx) (Nat.zero_le _) (by simpa using hIdxLt)
  simp only [Bool.and_eq_true, Nat.blt_eq] at hAt
  obtain ⟨⟨⟨⟨hp, hn⟩, neg⟩, wp⟩, wn⟩ := hAt
  apply List.any_eq_true.mpr
  refine ⟨unpack sample.1 18 idx, List.mem_cons_self, ?_⟩
  refine Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨
    Bool.and_eq_true_iff.mpr ⟨hp, hn⟩, neg⟩, List.all_eq_true.mpr ?_⟩
  intro w hw
  rcases List.mem_cons.mp hw with rfl | later
  · exact output
  have rightMem := dagKeepMem (dagKeepNodup nd left (ws.getD a 0)) later
  have leftMem := dagKeepMem nd rightMem.1
  obtain ⟨i, inside, eq⟩ := List.mem_iff_getElem.mp leftMem.1
  have atIndex : ws.getD i 0 = w := by
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inside] using eq
  let erased := (if left then 0 else 1 <<< (64 * a)) ||| (if right then 0 else 1 <<< (64 * b))
  have omitted : erased.testBit (64 * i) = false := by
    have cleared (j : Nat) (keep : Bool) (h : keep = true ∨ w ≠ ws.getD j 0) :
        (if keep then 0 else 1 <<< (64 * j)).testBit (64 * i) = false := by
      rcases h with yes | diff
      · simp [yes]
      · have ne : i ≠ j := fun same => diff (same ▸ atIndex).symm
        cases keep <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, show 64 * j ≠ 64 * i by omega]
    simp [erased, Nat.testBit_or, cleared a left leftMem.2, cleared b right rightMem.2]
  let code := unpack sample.1 18 idx
  let p := code &&& 511
  let n := code >>> 9
  let marks := dagLaneMarks64 ws.length
  let signal := dagPackWords64 ws
  have mark : marks.testBit (64 * i) = true := dagMarkBits64 inside
  have test {j : Nat} (within : j < 64) :
      ((signal >>> j) &&& marks).testBit (64 * i) = w.testBit j := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mark, Bool.and_true,
      Nat.add_comm j, dagPackBits64 inside within, atIndex]
  have h := congrArg (fun word => Nat.testBit word (64 * i)) (Nat.beq_eq.mp closure)
  simp only [Nat.zero_testBit] at h
  change (((if directed then (signal >>> p &&& marks) &&& ((signal >>> n &&& marks) ^^^ marks)
      else (signal >>> p &&& marks) ^^^ (signal >>> n &&& marks)) &&&
    (marks ^^^ erased)).testBit (64 * i)) = false at h
  have pt := test (j := p) wp
  have nt := test (j := n) wn
  cases directed <;> cases px : w.testBit p <;> cases nx : w.testBit n <;>
    simp [px, nx, pt, nt, Nat.testBit_and, Nat.testBit_xor, mark, omitted, p, n, code] at h ⊢


theorem dagEarlyOpen64 {mask goal a b op keep out idx : Nat} {sample : Nat × Nat}
    {state child : FSt} {directed : Bool}
    (masked : Masked mask goal) (hSamp : dagSampleOK mask goal sample = true)
    (viable : WordViable mask goal child) (parent : state.2.1.Nodup)
    (eval : dagDirectChild mask state a b op keep
      (state.2.1.getD a 0) (state.2.1.getD b 0) out = some child)
    (hDir : directed = true → child.2.1.length = child.1 + 1) :
    dagPackedPair64Pre sample.1 sample.2 (dagPackWords64 state.2.1) (dagLaneMarks64 state.2.1.length)
      ((if keep.testBit 0 then 0 else 1 <<< (64 * a)) |||
       (if op == 2 || keep.testBit 1 then 0 else 1 <<< (64 * b)))
      out directed idx = false := by
  obtain ⟨fuel, ws, history⟩ := state
  let x := ws.getD a 0
  let y := ws.getD b 0
  apply Bool.eq_false_iff.mpr
  intro closed
  have closed := dagPackedPair64PreSound parent hSamp closed
  let bad : Bool := fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)
  let stale : Bool := out == 0 || out == mask || ws.contains out
  let bank := dagKept ws op keep x y
  change (if bad then none else if stale then none else
    some (fuel - 1, insertWord out bank, (out, x, y) :: history)) = some child at eval
  by_cases h : bad = true
  · simp [h] at eval
  by_cases h' : stale = true
  · simp [h, h'] at eval
  have eq : (fuel - 1, insertWord out bank, (out, x, y) :: history) = child := by simpa [h, h'] using eval
  subst child
  obtain ⟨nd, k, t, cap, live⟩ := viable
  have same : (out :: bank).toFinset = (insertWord out bank).toFinset := by
    ext w
    simp only [List.mem_toFinset, List.mem_cons, insertWordMem]
  have openBank := dagPairsOpen (pairs := [unpack sample.1 18 idx]) (directed := directed) masked
    (show LiveWord mask goal k t (out :: bank).toFinset by rwa [same])
    (fun hd => by
      have hlen := hDir hd
      have hcard := (liveWordSize live).2
      rw [List.toFinset_card_of_nodup nd] at hcard
      change k ≤ fuel - 1 at cap
      change (insertWord out bank).length + t ≤ k + 1 at hcard
      change (insertWord out bank).length = fuel - 1 + 1 at hlen
      omega)
  exact Bool.noConfusion (closed.symm.trans openBank)

def dagLocalLegacy (mask goal : Nat) (chart : Option FC24)
    (cut : Bool) (state : FSt) : Bool :=
  let (fuel, ws, _) := state
  ws.length > fuel + 1 ||
    (!natMem goal ws &&
      (Nat.beq fuel 0 ||
        cut ||
        (if Nat.beq ws.length (fuel + 1) then
           chart.any (fun c => !fAvOK1 (ws.map (fun w => fRectW (chartWord c w)))) ||
           !dagPartition true ws goal (mask ^^^ goal)
         else
           (if Nat.beq ws.length fuel then
              !dagPartition true ws goal (mask ^^^ goal) &&
              chart.any (fun c => dagSignedCheckFast2 mask goal c ws)
            else false) ||
           !dagPartition false ws goal (mask ^^^ goal))))

theorem dagLocalLegacyOpen {mask goal : Nat} {chart : Option FC24}
    {cut : Bool} {state : FSt}
    (masked : Masked mask goal) (chartOK : ∀ c, chart = some c → ChartOK mask goal c)
    (viable : WordViable mask goal state) (noCut : cut = false) :
    dagLocalLegacy mask goal chart cut state = false := by
  obtain ⟨fuel, ws, history⟩ := state
  have ⟨nd, k, t, cap, live⟩ := viable
  change k ≤ fuel at cap
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + t ≤ k + 1 at card
  have fit : ¬ ws.length > fuel + 1 := by omega
  unfold dagLocalLegacy
  dsimp only
  simp only [fit, decide_false, noCut, Bool.false_or]
  by_cases hz : fuel = 0
  · have kz : k = 0 := by omega
    subst k
    obtain ⟨_, eq, _⟩ := live
    have hm : natMem goal ws = true := natMem_iff.mpr (List.mem_toFinset.mp (by rw [eq]; simp))
    simp [hm]
  · have hz' : Nat.beq fuel 0 = false := natBeq_false hz
    simp only [hz', Bool.false_or]
    have hinner :
        (if Nat.beq ws.length (fuel + 1) then
           chart.any (fun c => !fAvOK1 (ws.map (fun w => fRectW (chartWord c w)))) ||
           !dagPartition true ws goal (mask ^^^ goal)
         else
           (if Nat.beq ws.length fuel then
              !dagPartition true ws goal (mask ^^^ goal) &&
              chart.any (fun c => dagSignedCheckFast2 mask goal c ws)
            else false) ||
           !dagPartition false ws goal (mask ^^^ goal)) = false := by
      cases htight : Nat.beq ws.length (fuel + 1)
      · simp only [Bool.false_eq_true, ite_false]
        have sep := dagPartitionLive (directed := false) masked live (fun h => by cases h)
        simp only [sep, Bool.not_true, Bool.or_false]
        cases hEq : Nat.beq ws.length fuel
        · rfl
        · simp only [ite_true]
          have hwf : ws.length = fuel := Nat.beq_eq.mp hEq
          cases hdir : dagPartition true ws goal (mask ^^^ goal)
          · simp only [Bool.not_false, Bool.true_and]
            have ht1 : t = 1 := by
              by_cases ht0 : t = 0
              · have hd := dagPartitionLive (directed := true) masked live (fun _ => ht0)
                rw [hd] at hdir; cases hdir
              · omega
            subst ht1
            cases hc : chart with
            | none => rfl
            | some c =>
              simp only [Option.any_some]
              exact dagSignedOpenFast2 masked (chartOK c hc) hwf nd cap live
          · simp
      · simp only [ite_true]
        have hwf : ws.length = fuel + 1 := Nat.beq_eq.mp htight
        have ht0 : t = 0 := by omega
        have hk : k = fuel := by omega
        have dir := dagPartitionLive (directed := true) masked live (fun _ => ht0)
        simp only [dir, Bool.not_true, Bool.or_false]
        cases hc : chart with
        | none => rfl
        | some c =>
          simp only [Option.any_some, Bool.not_eq_false']
          have htightChart := tightChart (chartOK c hc) hwf ⟨nd, k, t, cap, live⟩
          simpa [fAvOK1_eq, fRectW_eq, PackedRect.rectOK1, List.map_map, Function.comp_def] using htightChart
    rw [hinner]
    simp


def chainTable : Array Nat := #[0x580000026000000000000000000000000000f0001591000003f0000047000001d00000000000000000005c0000000000001d0002bd5,0x2d0000000000000000000000000000000004f000000000000000000011000001200000420000000000000c,0xf000000000022910000000000002d00000010000057000004f00000440000000000001b000000000000000001f9f0000057,0x180000d91000000400000000000000000000c0000000006c68c0000000000002d0000000000169d000002b0000881,0x3e000000000000320000000000000000000000000000000000000000000000011000002b0000000000000700000000000000000004f,0xa0000000000003d0000032000005700000000000000000000000000000000000000000f00008840000000000000f0000000,0x110002f230000000000000000000000002f0f00447850000000000001b000220d000000000000320000011,0x2b000000000000000000000000000000000000000011000000000000000000000000002b000000000000000000000,0xc000000000000000000044000000d00000110000001000000000000000000000000000b00000000002e1100000000000000000001b,0x44000000000000000000881000088c0000000000000000000290002f0c0000000000000d0000000000005f000000000000000000011,0xd9100000000000000000000000000000000000000000000000000000011000000000000000000000000000000000010000000,0xd000000000000000000000000001b0000011000004f0000000000000a000002600000570000000000000000000110000000000005f,0x2d0002c57000001b00000000000000000000000000000000000000000000000000000000000000000000000000000,0x1100000000000044015e2010000000000000600000000000025000001d00008810000000000001100000000000011,0xc0000011000004900b4d8d0000000000158f0000000000005100000580002c2d000003b000000000000000000011000002d,0x57000000000000000000a0d0001f9100000000000000000005f0000000000000000000000000000000000000000000000018,0x168a0000000000001100000000000000000003f0000000000001b0002b81000000f000000000000110000000000004800000000000000,0x400000000000000000000000000000000000000000000000000002211000001b,0x1d00000000000000000000f00000000000011000003f0000000000000000000000000032,0x3f0000000000000000000000000000000000000000000000000000000f0001f84000005700000000000000000000000000000000000,0x42000001d000000f0000045000000000000000000023000000000000000002211000000000006850000000000000000000420000000,0x110000000000002d000000000000000002bcf0002b8c00000000000058000000000000160000000000002d00000000000000,0x260002b9b0000000000000d0000011000000000000110000000000002d000000000000000000000000001e,0x52000000000000000000000000000f0002bb2000000000000000000026000000000000000000044000000000000110000e960000011,0x150000058017cd810000000000283c0000000000000c000000000000110000000015e21b0000000000005f000002d,0x1d00000000000000000004a000002d0000000000000000000000000000000000c000001b0002fb6000004f0000000,0x44000000000000000000000000000000000000000000000000000000100000000000002d0000f110000044,0x5f00000000000000000000000000000000000000000000000440000000000000f000000d00000000000000000168c0000000,0x2c1d0002c1d0000044000090f000000c000000000000000000000000000000000000000000,0x1e0002b900000000000001b00000110000000000159b000004400000000000000000048100000000000000000000000000000000000,0x11000001100000320000000000000000000000000000000001c00000000000d910000000000001d0000057,0xd00000110000d8800000040000000000001d000003f000000000000000000000000000000000000000000,0x1100000000000000000000100000000000000000001b0000000000001100000000001f0f00000000000057000000000000110000000,0x88f00000180000017000003f0002d110000026000003f000003700000320000000000001b0000000000002b00000000000000,0x57000000f0000000000000000000000000000000000000000000000000000000000000190000000000001d000000000016910000000,0x32000000000000000000000000088100000000000000000001b0000000000000000000110000000000000f0000000,0x4000000000000000002fd700000000000000013d91000000000000000000001e00000000000042,0x11013470a,0x58000211e0000057000002b000000000000000000000000005700000000000057000000000000010000000000000000000000000000,0x110000d810000000000002b0002e1d0000000000060a000000000000000000000000000000000000000000000001b,0x570000000000221100000440000c1100000000002c9100000000000000000004800000000000000,0xe8f1100000000000000000005700000000000000000005f000000000000000000011000000000000440000000000000000000000000000,0x1d00000000000000000000000000000002b92000000000000000000011,0x440002e91000000d000000000000570000000000005a000001b0000000000000000000000000057000002b00000000002b910000011,0x26000000000000000000008000001e00000260000000000000000000000000000000003d0000057000000000000000002ba30000000,0x110000000000005c00000170000000000000000000000000044000001d000000000000000000000000000000000320000011,0x110000044000000000000570172b810000032000000000000000000000000119d000000000000000000044000229d000000d0000000,0x4f0002c440000011000002d000212d00000000000000,0x2aa6000000000000570000057000003d0000006000005e000001d00000000000000000130f00000000000000000000000000000000011,0xf0000000000000000000000000000000001d00000000000044000000000000040000000000000000000320000000000000c0000000,0xf000001f000000000000000000000000000000000000000000000001d000005700000000000000000000000000000000044,0x2d000000000000000000000000000000000010000000000169b000000000000040000e9b0000d91000005800000000000000,0x11000001b0002b8d00000040000058000000000000000002b91000001b0000000000000d000000100000000000000,0xc0000000000000000000000000011000001100000000001a08000005e00016a20000011,0x320000000000000000000180000000000000000000000000000aeb488c0000000000000000000000000000000000000000000000042,0x110000e810000010000003f000000000000000000000000001100000050002b9b00000000000000000000000000010000000,0x5700000110000000000002b000000000000000000000000000000000000000000000000000000000000000000000000000000000000,0x17000000c0000000000000000000000001691000001b00000000002c32000001100000000000e910002b91011888d00000000000011,0x1d00000000000044000000000000000000011000003f000000000016910000000a444804,0xd0000000000000000000110000011000000d000000000000000000000000000000000010000000000001900000000002e910000011,0x1d1100000000000000000000000000110000000000000000000250000000000004f000000d0000000000000000008810000000,0x2f910000000000002d00000000000018000002d000000000000000000011000000000000000000000000000000000110000043,0x110000000000000000000000000000000000000008860000000000088c000001d00000000000000000000000000000000057,0x1f0000000000000f0000000000140d0000011000000000748840000057000004f00000000001d9b00016ab000000000000570000034,0xf0000e0c000005700000000000000000001100000000002e11000001d0000011000002000000570002bc4000001d00000000000018,0x2000003f0000000000001e000060196b078a000000000000000000000000240c00000000000000,0x1000001c00000000000011000001100000000000000000000c000000000000000000000000003f000000000000000000000,0x44000000d00000000000000000000000000000000057000151100000440000000000000000000110000000000000000000130000000,0x5800000000000000000158c00000520000000000000b0000000000003f00000000000000000000000000000000000,0x16910000000000000000000000000000000000000000110000000000005300000110000d8500000000000000000118c0000000,0x4000001b000000000000000000000000000000000000000000000000000000000000000000005700000570000000,0x5700000570000011000000f0000000000000000000000000000000000000000000000000,0xd8d000001d000002d000000000000000000000000004400000000000000000000000000000000000000000000000190000000,0x2d000002b000000000000000000057000000f00000000000000000002b0000001000001b000000c0000000,0x4a00000000000000000004f000000f0000045000000f000000000000000000026000000a,0x440000000000000000000210000000000000c000000000000000000011000000000000000000000000005c000000000000460000000,0x570000011000000000000000000000000000000000000000011000000000000000000011000001100000000000000,0x1100000000000f910000000000000000000000000000000002d0000d810000040000000000000000000000000000000000000000000,0x5700016910000000000002d0000000000000c00000000000000000005b0000f8c0000000000000000000000002b8c00000110000000,0x110000000000000000000000000000000220d000000000000000000000000001e00000000000000000000000000000000000,0x1100000390000000000209b00000110000000000000000000000000000000003f000000000000000000000000000000000000000000,0x110000057000002d0000011000279d0000000000005700000320000030000005700000000000000000001e000000000000000000058,0x1d000001800b4d91000003f000001100000420000000000000000000000000000000000000000320002d1e00000440000000,0x1e9d0000000000000000000000000000000004f00000000000000000000c000000000000000000000000001d000000000000000000000,0x58000002d000000000000000002684000001100017010000000000002b000000000000000000000000168d000005700016910000000,0xe000199e00000000000000000118400000320000000000000000000110154c0c000000f0000000000000d000000000000000000001,0x1d000000000000520000000000000d000000000000440000000000000000000000000000000001d,0x11000228400000000000057000000d00000510000000000000000000000000057000000000000000000000000002b000001b0000000,0x1d000000000000000000000000000000000000000000000001100000000002b8d0002c570000000,0xd0000000000000000000110000000000000000000000000057000088c0000000000000000000000000004000004800000110000000,0xf0000000000088c00000000000000000000000000110000000000000000000000000011000002b00000000000000000005f,0x2f2d000005e000000000000420000000000005400016a30000000000000000000000000000000000000000000000011,0x200000026000001b00000110000000000000000000320000000000001c00000110000000000001b0000011000000000000000000058,0x22340000011000000800024b400000110000000000088c0000000000000000000000000000000000b000002d018169100000000000000,0x2d0000000000000000fc68c0001f910000004000003f000002b00000000000000000004f0000000000000000000000000000,0x4400000000000000015c881000003f000000000000000002b8c000002d000005f0000011000000c000000000000000000000,0x110000044000001e000000000000000000000000003f0000000000000c0000000000002f00016910000000000004201116910000057,0x58000000d0000000000001e000000000000000000000000078c000002d000000000fc88d00000000000000000001100000000000000,0x1f9700000570000011000000000000000000e840000000000000000000110000781000000000000440000000000001f00000000000000,0xe91000000000000000000000000000000000230000000000001a00000000000011000000000000000000000000000c0000000,0x110000000000001600000000000011000000c00000000000000000002d0000052000000000000000000000000001b0000000,0x310000000000000000000110002b8c000000d00000000000000000000d000000400000000000000000000000000000000000,0x5a000000000000000000057000000000022110000000000000000fce8c000001100000080000000000000d0000000,0xc000001b00000180000d81000001100000000000000000000f00000000000000000000000000000000d8c0000000000088f,0x78181000001e0000000000001d00000000001a1e0000058000000000000000000000000000000000570000000000000f0000000000003f,0x6100000100000000000000000016ab000000000000000002bab000000000000000000000000000000000000000f9100013110000000,0x1e000004500000000000057000000000000000000000000005200000000000000000000000000000002b9100000000000000,0x44000002b017860100016910000000000000000000000000011000002d0000057,0xaf48e910002118000000000000000000011000001100000000000000000000000000010000000000005f00000000002b340000011,0x400000000000000000000000000000000042000000e0000054000000000000100000000000000d0000011000004400000000000000,0xd000000d00016960000d98000000000000000000000000002d000000c000000000000440000000000001b0000000,0x5700000000000000000000000000000000000000000000000000000016000000c000004500000000000000000000000000110000000,0x2d000000c00000110000057000001100000000000000007488400000000000000000000000000000000000000003f00000000000057,0x570000000000000f00000000000000000000000000000000057000279d0000017000002600000000000000000001100000000000000,0x470000044000000000000000000000000190d0000000000001d0000000000000f000001100000000000000000274800000170000000,0x110001312000000100000000000000000000000000320000000000002dae4480f000229100000000000004000002d00000000000000,0xd0000058000000000000570000000000000000000110000000000000000000000000044000000000000000000000,0x2d0000000000000000000000000000000000000000000000000000088f0000000000001a00000000000000000000000016910000000,0x3f000001b000000000027c40000001000004c00000260001c110000000000000000000000000000000001b0000000,0xc00000000000011000000000000000002b8c00000580000023000000000000000000011000000000000000000000,0xf0000000000000c000001d0000000000000000000000000000000000000000110000000000002c00000000000000000003f0000044,0xd91000001d000002d000000000000000000000000003900000000000000000004500000000000000000000000000000000011,0x11000001b00000000000000000000c000000000000000002b91000000000000000000000000000100000110000000000000c,0x2c1100000000000031000000000000000000000000003f000000001119110000000000000000000000000000,0x10000000000000110000000000000000000110000000000000000000000000020000000000000000001681000001d00000000000011,0x24000000000000000000000000000000000000111691000002d0000000000000000000000000000000000000000000002b8c000001b,0x191d0000000000002b0000026000000c000001b0000000000001d00000000000000c24468c0001aa70000000000001f0000000,0x110000000000001b0000f0c00000000000786000000000000000000000000190f000000000000000000000000000000000000000000]
def chainCodes : Array Nat := #[0x704001,0x8e1641,0xfa6641,0xef9641,0xfb9641,0xff9641,0xee6881,0xfa6881,0x7878c1,0x7c78c1,0xfe58c1,0xee68c1,0xfa68c1,0x7e78c1,0xee78c1,0xfa78c1,0xfe78c1,0x786083,0xacb6c3,0xcd36c3,0x7458c3,0x8218c3,0xee68c3,0xfa68c3,0xee78c3,0xfa78c3,0xfe78c3,0x601004,0x641004,0x8c1004,0xef9644,0xfa6704,0xef9704,0xefc704,0xfbc704,0xffd744,0x8c3086,0x70c209,0xef8609,0x6cb649,0xcd1649,0xae9649,0xef9649,0x7efac9,0xfefac9,0x78e28b,0x8c36cb,0xcd36cb,0xa29acb,0xfefacb,0xfae70c,0xfbc70c,0xac9651,0x8c36d3,0x28b6d3,0xacb6d3,0xff7cd3,0xfa4821,0x638821,0x6418e1,0x838e1,0x6838e1,0x6c38e1,0x7c38e1,0xee68e1,0xfa68e1,0xfa78e1,0xfe78e1,0x8e1824,0xefa8a6,0x679ee6,0x73cfa6,0x18e7,0x8218e7,0xfaca29,0x209ae9,0x649ae9,0x28bae9,0x6cbae9,0xfaeae9,0x7efae9,0xfefae9,0xfb4c31,0xff7cf1,0x641038,0xac9238,0x8e1838,0xae9a38,0xcf1c38,0x1679,0x209679,0x8baef9,0xabaef9,0xfbaef9,0x679efa,0x473c,0x8a6fbc]
def chainSlot (m : Nat) (ws : List Nat) : Nat :=
  let total := ws.foldl (fun h w => h + (w ^^^ (w >>> 29))*(w+2654435761)) m
  let i := ((total*11400714819323198485) &&& 18446744073709551615) >>> 53
  ((chainTable.getD (i >>> 4) 0) >>> ((i &&& 15)*28)) &&& 268435455
def chainChoices := 4
def chainWidth := 7
def risesAt (w i j : Nat) : Prop := w.testBit i = true → w.testBit j = true

theorem risesBinary {i j a b : Nat} (ha : risesAt a i j) (hb : risesAt b i j)
    (d : Bool) : risesAt (binWord d a b) i j := by
  cases d <;> simp_all [risesAt, binWord, Nat.testBit_and, Nat.testBit_or, Bool.and_eq_true, Bool.or_eq_true] <;> tauto

theorem chainNotCount {m g k t a b c d : Nat} {S : Finset Nat} (run : LiveWord m g k t S)
    (ma : m.testBit a = true) (mb : m.testBit b = true)
    (mc : m.testBit c = true) (md : m.testBit d = true)
    (ga : g.testBit a = true) (gb : g.testBit b = false)
    (gc : g.testBit c = true) (gd : g.testBit d = false)
    (ordered : ∀ w ∈ S, risesAt w a b ∧ risesAt w b c ∧ risesAt w c d) : 2 ≤ t := by
  induction run using LiveWord.ind with
  | stop =>
    have h := (ordered g (Finset.mem_singleton_self _)).1 ga
    simp_all
  | @unary k t U w hw fresh tail ih =>
    by_contra small
    have tz : t = 0 := by omega
    subst t
    have hwOrd := ordered w (Finset.mem_insert_self ..)
    have blocked {i j : Nat} (gi : g.testBit i = true) (gj : g.testBit j = false)
        (all : ∀ v ∈ insert (m ^^^ w) U, risesAt v i j) : False := by
      obtain ⟨v,hv,v0,v1⟩ := liveDirected tail gi gj
      exact Bool.noConfusion ((all v hv v0).symm.trans v1)
    by_cases wb : w.testBit b = true
    · have wc := hwOrd.2.1 wb
      apply blocked gc gd
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl|hin
      · simp [risesAt, Nat.testBit_xor, mc, wc]
      · exact (ordered _ (Finset.mem_insert_of_mem hin)).2.2
    · apply blocked ga gb
      intro v hv
      rcases Finset.mem_insert.mp hv with rfl|hin
      · simp_all [risesAt, Nat.testBit_xor]
      · exact (ordered _ (Finset.mem_insert_of_mem hin)).1
  | @binary k t U x y op px py ne fresh tail ih =>
    apply ih
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl|hu
    · have ox := ordered x (Finset.mem_insert_self ..)
      have oy := ordered y (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
      exact ⟨risesBinary ox.1 oy.1 op,risesBinary ox.2.1 oy.2.1 op,risesBinary ox.2.2 oy.2.2 op⟩
    · exact ordered _ (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hu))

def chainWitnessOK (m g : Nat) (ws : List Nat) (code : Nat) : Bool :=
  let a := code &&& 63
  let b := (code >>> 6) &&& 63
  let c := (code >>> 12) &&& 63
  let d := (code >>> 18) &&& 63
  m.testBit a && m.testBit b && m.testBit c && m.testBit d &&
  g.testBit a && !g.testBit b && g.testBit c && !g.testBit d &&
  ws.all (fun w => (!w.testBit a || w.testBit b) &&
    (!w.testBit b || w.testBit c) && (!w.testBit c || w.testBit d))

theorem chainWitnessSound {m g k t code : Nat} {ws : List Nat}
    (ok : chainWitnessOK m g ws code = true)
    (live : LiveWord m g k t ws.toFinset) : 2 ≤ t := by
  simp only [chainWitnessOK, Bool.and_eq_true, Bool.not_eq_true'] at ok
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ma,mb⟩,mc⟩,md⟩,ga⟩,gb⟩,gc⟩,gd⟩,h⟩ := ok
  apply chainNotCount live ma mb mc md ga gb gc gd
  intro w hw
  have ord := List.all_eq_true.mp h w (List.mem_toFinset.mp hw)
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true'] at ord
  obtain ⟨⟨u,v⟩,z⟩ := ord
  unfold risesAt
  constructor
  · rcases u with u|u <;> simp_all
  constructor
  · rcases v with v|v <;> simp_all
  · rcases z with z|z <;> simp_all

def chainAny (m g : Nat) (ws : List Nat) : Nat → Nat → Bool
  | 0, _ => false
  | n+1, s =>
    let code := s &&& ((1 <<< chainWidth)-1)
    code != 0 && (chainWitnessOK m g ws (chainCodes.getD (code-1) 0) ||
      chainAny m g ws n (s >>> chainWidth))

theorem chainAnySound {m g k t n s : Nat} {ws : List Nat}
    (ok : chainAny m g ws n s = true) (live : LiveWord m g k t ws.toFinset) : 2 ≤ t := by
  induction n generalizing s with
  | zero => simp [chainAny] at ok
  | succ n ih =>
    simp only [chainAny, Bool.and_eq_true, Bool.or_eq_true] at ok
    rcases ok.2 with h|h
    · exact chainWitnessSound h live
    · exact ih h

def dagLocalChildFast2 (mask goal : Nat) (chart : Option FC24) (cut : Bool) (state : FSt) : Bool :=
  dagLocalLegacy mask goal chart cut state ||
  let (fuel,ws,_) := state
  (Nat.beq ws.length fuel || Nat.beq (ws.length+1) fuel) &&
    chainAny mask goal ws chainChoices (chainSlot mask ws) &&
    (Nat.beq ws.length fuel || chart.any (fun c => dagSignedCheckFast2 mask goal c ws))

theorem dagLocalChildFast2Open {mask goal : Nat} {chart : Option FC24} {cut : Bool} {state : FSt}
    (masked : Masked mask goal) (chartOK : ∀ c, chart = some c → ChartOK mask goal c)
    (viable : WordViable mask goal state) (noCut : cut = false) :
    dagLocalChildFast2 mask goal chart cut state = false := by
  have old := dagLocalLegacyOpen masked chartOK viable noCut
  obtain ⟨fuel,ws,hist⟩ := state
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  unfold dagLocalChildFast2
  simp only [old,Bool.false_or]
  apply Bool.eq_false_iff.mpr
  intro yes
  simp only [Bool.and_eq_true, Bool.or_eq_true, Nat.beq_eq] at yes
  obtain ⟨⟨hlen,ch⟩,endCase⟩ := yes
  change ws.Nodup at nd
  change LiveWord mask goal k t ws.toFinset at live
  have two : 2 ≤ t := chainAnySound ch live
  have eq : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
  have card : ws.length + t ≤ k+1 := by
    rw [← eq]
    exact (liveWordSize live).2
  rcases endCase with he|chartHit
  · omega
  · cases he : chart with
    | none => simp [he] at chartHit
    | some c =>
      have chk : dagSignedCheckFast2 mask goal c ws = true := by simpa [he] using chartHit
      have tight : ws.toFinset.card + t = k+1 := by rw [eq]; omega
      exact Bool.noConfusion (chk.symm.trans (dagSignedTightOpen masked (chartOK c he) nd live tight))


def dagExtractBucket2 (index data indexWidth sizeBits tokenBits destBits autoBits : Nat)
    (parent : Nat) : List (Nat × Nat × Nat) :=
  let entry := unpack index indexWidth parent
  let size := entry &&& fullMask sizeBits
  if Nat.beq size 0 then []
  else
    let offset := entry >>> sizeBits
    let width := tokenBits + destBits + autoBits
    let tokMask := fullMask tokenBits
    let dstMask := fullMask destBits
    let slice := (data >>> (width * offset)) &&& fullMask (width * size)
    (Nat.rec (motive := fun _ => Nat → List (Nat × Nat × Nat)) (fun _ => [])
      (fun _ next s =>
        dagForceWord (s &&& tokMask) fun tok =>
          dagForceWord ((s >>> tokenBits) &&& dstMask) fun dst =>
            dagForceWord ((s >>> (tokenBits + destBits)) &&& fullMask autoBits) fun auto =>
              (tok, dst, auto) :: next (s >>> width))
      size) slice

def dagBucketLookup2 (tok : Nat) (bucket : List (Nat × Nat × Nat)) : Option (Nat × Nat) :=
  List.rec none (fun e _ next => if Nat.beq e.1 tok then some (e.2.1, e.2.2) else next) bucket

def dagRefBucket2 (count : Nat) (states : Nat → Option FSt)
    (moves : Array FMv)
    (bucket : List (Nat × Nat × Nat)) (token : Nat)
    (cfuel : Nat) (sortedWs : List Nat) : Bool :=
  match dagBucketLookup2 token bucket with
  | none => false
  | some (destination, auto) =>
    Nat.blt destination count &&
      match states destination with
      | none => false
      | some saved =>
        Nat.beq saved.1 cfuel &&
          if Nat.beq auto 0 then saved.2.1 == sortedWs
          else match moves[auto - 1]? with
               | none => false
               | some m => saved.2.1 == dagMoveWords m sortedWs

theorem dagLinkedBucket {mask goal : Nat} {width count : Nat}
    {states : Nat → Option FSt}
    {moves : Array FMv}
    {bucket : List (Nat × Nat × Nat)} {token cfuel : Nat} {sortedWs : List Nat}
    (bounds : Masked (fullMask width) mask)
    (valid : DagMovesOK mask goal width moves)
    (masked : ∀ w ∈ sortedWs, Masked mask w)
    (ok : dagRefBucket2 count states moves bucket token cfuel sortedWs = true)
    {k t : Nat} (live : LiveWord mask goal k t sortedWs.toFinset) :
    ∃ i saved, i < count ∧ states i = some saved ∧ saved.1 = cfuel ∧
      LiveWord mask goal k t saved.2.1.toFinset := by
  unfold dagRefBucket2 at ok
  split at ok
  · contradiction
  next destination auto _ =>
    have hd := Nat.blt_eq.mp (Bool.and_eq_true_iff.mp ok).1
    have finish := (Bool.and_eq_true_iff.mp ok).2
    cases eq : states destination with
    | none => simp [eq] at finish
    | some saved =>
      simp only [eq, Bool.and_eq_true, Nat.beq_eq] at finish
      obtain ⟨hf, last⟩ := finish
      refine ⟨destination, saved, hd, eq, hf, ?_⟩
      split at last
      · have same : saved.2.1 = sortedWs := beq_iff_eq.mp last
        rwa [same]
      · split at last
        · contradiction
        next m hm =>
          obtain ⟨select, auto, agree⟩ := valid _ _ hm
          have same : saved.2.1 = dagMoveWords m sortedWs := beq_iff_eq.mp last
          rw [same, dagMoveSet (fun w hw => agree w (masked w hw))]
          exact liveMaskedImage auto bounds live (fun w hw => masked _ (List.mem_toFinset.mp hw))

def forceBucket (b : List (Nat × Nat × Nat)) (k : List (Nat × Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => (List (Nat × Nat × Nat) → Bool) → Bool) (fun c => c [])
    (fun e _ next c => dagForceWord e.1 fun a => dagForceWord e.2.1 fun b => dagForceWord e.2.2 fun d =>
      next fun tl => c ((a, b, d) :: tl)) b) k

theorem forceBucketEq (b : List (Nat × Nat × Nat)) (k : List (Nat × Nat × Nat) → Bool) :
    forceBucket b k = k b := by
  induction b generalizing k with
  | nil => rfl
  | cons e es ih =>
    obtain ⟨a, b, d⟩ := e
    change dagForceWord a (fun a => dagForceWord b (fun b => dagForceWord d (fun d =>
      forceBucket es (fun tl => k ((a, b, d) :: tl))))) = _
    simp only [dagForceWordEq, ih]

def forceRevHistGo (acc : List (Nat × Nat × Nat)) :
    List (Nat × Nat × Nat) → (List (Nat × Nat × Nat) → Bool) → Bool
  | [], c => c acc
  | x :: xs, c => forceRevHistGo (x :: acc) xs c

theorem forceRevHistGoEq (acc h : List (Nat × Nat × Nat)) (k : List (Nat × Nat × Nat) → Bool) :
    forceRevHistGo acc h k = k (h.reverse ++ acc) := by
  induction h generalizing acc with
  | nil => simp [forceRevHistGo]
  | cons x xs ih =>
    unfold forceRevHistGo
    rw [ih, List.reverse_cons, List.append_assoc]
    rfl

def forceRevHist (h : List (Nat × Nat × Nat)) (k : List (Nat × Nat × Nat) → Bool) : Bool :=
  forceRevHistGo [] h k

theorem forceRevHistEq (h : List (Nat × Nat × Nat)) (k : List (Nat × Nat × Nat) → Bool) :
    forceRevHist h k = k h.reverse := by
  unfold forceRevHist
  rw [forceRevHistGoEq, List.append_nil]


def forceEntries (full : Nat) :
    List Nat → List (Nat × Nat) → (List (Nat × (Nat × Nat) × Nat × Nat) → Bool) → Bool
  | [], _, c => c []
  | w :: wr, t :: tr, c =>
    dagForceWord (dagSignalContrast false full t) fun cn =>
      dagForceWord (dagSignalContrast true full t) fun ct =>
        forceEntries full wr tr fun tl => c ((w, t, cn, ct) :: tl)
  | w :: wr, [], c => forceEntries full wr [] fun tl => c ((w, (0, 0), 0, 0) :: tl)

theorem forceEntriesElim {full : Nat} {ws : List Nat} {tags : List (Nat × Nat)}
    {k : List (Nat × (Nat × Nat) × Nat × Nat) → Bool}
    (hRun : forceEntries full ws tags k = true) :
    ∃ entries, entries.map Prod.fst = ws ∧ k entries = true := by
  induction ws generalizing tags k with
  | nil => exact ⟨[], rfl, hRun⟩
  | cons w wr ih =>
    cases tags with
    | nil =>
      unfold forceEntries at hRun
      obtain ⟨tl, htl, hk⟩ := ih hRun
      exact ⟨(w, (0, 0), 0, 0) :: tl, by simp [htl], hk⟩
    | cons t tr =>
      unfold forceEntries at hRun
      simp only [dagForceWordEq] at hRun
      obtain ⟨tl, htl, hk⟩ := ih hRun
      exact ⟨(w, t, dagSignalContrast false full t, dagSignalContrast true full t) :: tl, by simp [htl], hk⟩

abbrev FDoGate :=
  Nat → Nat → Nat → Nat → Nat → Nat → (Nat × Nat) → (Nat × Nat) →
  Nat → Nat → Nat → Nat → Nat → Nat → Nat → Option Nat

def dagLoopB (doGate : FDoGate)
    (a omitA x : Nat) (xs : Nat × Nat) (cxN cxT binRet : Nat) :
    Nat → Nat → List (Nat × (Nat × Nat) × Nat × Nat) → Nat → Option Nat
  | _, _, [], s => some s
  | b, omitB, (y, ys, cyN, cyT) :: rest, s =>
    match doGate a b omitA omitB x y xs ys cxN cxT cyN cyT 0 binRet s with
    | none => none
    | some s1 =>
      match doGate a b omitA omitB x y xs ys cxN cxT cyN cyT 1 binRet s1 with
      | none => none
      | some s2 =>
        dagForceWord (omitB <<< 64) fun omitB' =>
          dagLoopB doGate a omitA x xs cxN cxT binRet (b + 1) omitB' rest s2

def dagLoopA (doGate : FDoGate) (unRet binRet : Nat) :
    Nat → Nat → List (Nat × (Nat × Nat) × Nat × Nat) → Nat → Option Nat
  | _, _, [], s => some s
  | a, omitA, (x, xs, cxN, cxT) :: rest, s =>
    match (if Nat.beq unRet 0 then some s else doGate a a omitA omitA x x xs xs cxN cxT cxN cxT 2 unRet s) with
    | none => none
    | some s1 =>
      dagForceWord (omitA <<< 64) fun omitA' =>
        match dagLoopB doGate a omitA x xs cxN cxT binRet (a + 1) omitA' rest s1 with
        | none => none
        | some s2 => dagLoopA doGate unRet binRet (a + 1) omitA' rest s2

theorem dagLoopB_at {doGate : FDoGate}
    {a omitA x : Nat} {xs : Nat × Nat} {cxN cxT binRet startB startOmitB s0 sEnd : Nat}
    {entries : List (Nat × (Nat × Nat) × Nat × Nat)} {off : Nat}
    (hOmit : startOmitB = 1 <<< (64 * startB))
    (hLoop : dagLoopB doGate a omitA x xs cxN cxT binRet startB startOmitB entries s0 = some sEnd)
    (hOff : off < entries.length) :
    ∃ ys cyN cyT sA sB sC,
      let y := (entries.map Prod.fst).getD off 0
      doGate a (startB + off) omitA (1 <<< (64 * (startB + off))) x y xs ys cxN cxT cyN cyT 0 binRet sA = some sB ∧
      doGate a (startB + off) omitA (1 <<< (64 * (startB + off))) x y xs ys cxN cxT cyN cyT 1 binRet sB = some sC := by
  induction entries generalizing startB startOmitB s0 off with
  | nil => simp at hOff
  | cons e rest ih =>
    obtain ⟨y, ys, cyN, cyT⟩ := e
    unfold dagLoopB at hLoop
    split at hLoop
    · cases hLoop
    · rename_i s1 h0
      split at hLoop
      · cases hLoop
      · rename_i s2 h1
        simp only [dagForceWordEq] at hLoop
        cases off with
        | zero =>
          refine ⟨ys, cyN, cyT, s0, s1, s2, ?_, ?_⟩
          · simpa [hOmit] using h0
          · simpa [hOmit] using h1
        | succ off =>
          have hOmit' : startOmitB <<< 64 = 1 <<< (64 * (startB + 1)) := by
            rw [hOmit, ← Nat.shiftLeft_add, show 64 * startB + 64 = 64 * (startB + 1) by omega]
          obtain ⟨ys', cyN', cyT', sA, sB, sC, hg0, hg1⟩ := ih hOmit' hLoop (by simpa using hOff)
          refine ⟨ys', cyN', cyT', sA, sB, sC, ?_, ?_⟩
          · simpa [show startB + 1 + off = startB + (off + 1) by omega] using hg0
          · simpa [show startB + 1 + off = startB + (off + 1) by omega] using hg1

theorem dagLoopA_at {doGate : FDoGate}
    {unRet binRet startA startOmitA s0 sEnd : Nat}
    {entries : List (Nat × (Nat × Nat) × Nat × Nat)}
    (hOmit : startOmitA = 1 <<< (64 * startA))
    (hLoop : dagLoopA doGate unRet binRet startA startOmitA entries s0 = some sEnd) :
    (∀ a, a < entries.length → unRet ≠ 0 →
      ∃ xs cxN cxT sA sB,
        let x := (entries.map Prod.fst).getD a 0
        doGate (startA + a) (startA + a) (1 <<< (64 * (startA + a))) (1 <<< (64 * (startA + a)))
          x x xs xs cxN cxT cxN cxT 2 unRet sA = some sB) ∧
    (∀ a b, a < b → b < entries.length →
      ∃ xs ys cxN cxT cyN cyT sA sB sC,
        let x := (entries.map Prod.fst).getD a 0
        let y := (entries.map Prod.fst).getD b 0
        doGate (startA + a) (startA + b) (1 <<< (64 * (startA + a))) (1 <<< (64 * (startA + b)))
          x y xs ys cxN cxT cyN cyT 0 binRet sA = some sB ∧
        doGate (startA + a) (startA + b) (1 <<< (64 * (startA + a))) (1 <<< (64 * (startA + b)))
          x y xs ys cxN cxT cyN cyT 1 binRet sB = some sC) := by
  induction entries generalizing startA startOmitA s0 with
  | nil => constructor <;> (intro a; simp)
  | cons e rest ih =>
    obtain ⟨x, xs, cxN, cxT⟩ := e
    unfold dagLoopA at hLoop
    split at hLoop
    · cases hLoop
    · rename_i s1 hu
      simp only [dagForceWordEq] at hLoop
      have hOmit' : startOmitA <<< 64 = 1 <<< (64 * (startA + 1)) := by
        rw [hOmit, ← Nat.shiftLeft_add, show 64 * startA + 64 = 64 * (startA + 1) by omega]
      split at hLoop
      · cases hLoop
      · rename_i s2 hbLoop
        obtain ⟨ihU, ihB⟩ := ih hOmit' hLoop
        constructor
        · intro a ha hun
          cases a with
          | zero =>
            have hnz : Nat.beq unRet 0 = false := natBeq_false hun
            refine ⟨xs, cxN, cxT, s0, s1, ?_⟩
            simpa [hOmit, hnz] using hu
          | succ a =>
            obtain ⟨xs', cxN', cxT', sA, sB, h⟩ := ihU a (by simpa using ha) hun
            exact ⟨xs', cxN', cxT', sA, sB, by simpa [show startA + 1 + a = startA + (a + 1) by omega] using h⟩
        · intro a b hab hb
          cases a with
          | zero =>
            cases b with
            | zero => omega
            | succ b =>
              obtain ⟨ys, cyN, cyT, sA, sB, sC, h0, h1⟩ := dagLoopB_at hOmit' hbLoop (off := b) (by simpa using hb)
              refine ⟨xs, ys, cxN, cxT, cyN, cyT, sA, sB, sC, ?_, ?_⟩
              · simpa [hOmit, show startA + 1 + b = startA + (b + 1) by omega] using h0
              · simpa [hOmit, show startA + 1 + b = startA + (b + 1) by omega] using h1
          | succ a =>
            cases b with
            | zero => omega
            | succ b =>
              obtain ⟨xs', ys', cxN', cxT', cyN', cyT', sA, sB, sC, h0, h1⟩ := ihB a b (by omega) (by simpa using hb)
              refine ⟨xs', ys', cxN', cxT', cyN', cyT', sA, sB, sC, ?_, ?_⟩
              · simpa [show startA + 1 + a = startA + (a + 1) by omega,
                       show startA + 1 + b = startA + (b + 1) by omega] using h0
              · simpa [show startA + 1 + a = startA + (a + 1) by omega,
                       show startA + 1 + b = startA + (b + 1) by omega] using h1

def dagCheckOneFast (mask goal : Nat) (chart : Option FC24)
    (sample : Nat × Nat) (packed marks full : Nat)
    (ws : List Nat) (history revHist : List (Nat × Nat × Nat))
    (pc0 pc1 : Option FPCut) (restCuts : List FPCut)
    (extBits extMask : Nat)
    (bucket : List (Nat × Nat × Nat)) (hasLinks : Bool)
    (refFn : List (Nat × Nat × Nat) → Nat → Nat → List Nat → Bool)
    (cfuel a b op x y out : Nat) (directed : Bool)
    (keep : Nat) (kl kr : Bool) (erased restMask s : Nat) : Option Nat :=
  dagForceWord (restMask ^^^ full) fun missing =>
    if !Nat.beq missing 0 &&
       dagPackedPair64Pre sample.1 sample.2 packed marks erased out directed (dagHighest missing) then
      some s
    else
      let rest := dagKeptFast ws a b kl kr
      if hasLinks && refFn bucket (gateToken a b op keep) cfuel (insertWord out rest) then
        some s
      else
        match pc0 with
        | none =>
          if dagLocalChildFast2 mask goal chart false (cfuel, out :: rest, (out, x, y) :: history)
          then some s else none
        | some c0 =>
          if Nat.beq (s &&& 1) 0 then
            if dagPreCutClosesV3D cfuel a b kl kr out x y ((out, x, y) :: history) revHist c0
            then dagForceWord (s >>> 1) some else none
          else if Nat.beq (s &&& 2) 0 then
            match pc1 with
            | none => none
            | some c1 =>
              if dagPreCutClosesV3D cfuel a b kl kr out x y ((out, x, y) :: history) revHist c1
              then dagForceWord (s >>> 2) some else none
          else
            dagForceWord (s >>> 2) fun s2 =>
              let h := s2 &&& extMask
              let ok :=
                if Nat.beq h 0 then
                  dagLocalChildFast2 mask goal chart false (cfuel, out :: rest, (out, x, y) :: history)
                else
                  match listGetOpt restCuts (h - 1) with
                  | none => false
                  | some pc => dagPreCutClosesV3D cfuel a b kl kr out x y ((out, x, y) :: history) revHist pc
              if ok then dagForceWord (s2 >>> extBits) some else none

def dagDoGateFast (mask goal : Nat) (chart : Option FC24)
    (sample : Nat × Nat) (packed marks full : Nat)
    (ws : List Nat) (history revHist : List (Nat × Nat × Nat))
    (pc0 pc1 : Option FPCut) (restCuts : List FPCut)
    (extBits extMask : Nat)
    (bucket : List (Nat × Nat × Nat)) (hasLinks : Bool)
    (refFn : List (Nat × Nat × Nat) → Nat → Nat → List Nat → Bool)
    (cfuel nc1 nc2 nc3 tc1 tc2 tc3 : Nat)
    (dM1 d0 dP1 : Bool)
    (a b omitA omitB x y : Nat) (xs ys : Nat × Nat) (cxN cxT cyN cyT op retains s : Nat) : Option Nat :=
  dagForceWord (dagGateWord mask op x y) fun out =>
    if Nat.beq out 0 || Nat.beq out mask || natMem out ws then some s
    else
      dagForceWord (dagGateWord full op xs.1 ys.1) fun up =>
        dagForceWord (dagGateWord full op xs.2 ys.2) fun down =>
          dagForceWord (nc3 ||| dagSignalContrast false full (up, down)) fun brN =>
            dagForceWord (tc3 ||| dagSignalContrast true full (up, down)) fun brT =>
              let chk := dagCheckOneFast mask goal chart sample packed marks full ws history revHist
                pc0 pc1 restCuts extBits extMask bucket hasLinks refFn cfuel a b op x y out
              if Nat.beq op 2 then
                let r0 := if d0 then brT ||| tc2 ||| (tc1 ^^^ (tc1 &&& cxT)) else brN ||| nc2 ||| (nc1 ^^^ (nc1 &&& cxN))
                match chk d0 0 false true omitA r0 s with
                | none => none
                | some s1 =>
                  if Nat.blt 1 retains then
                    let r1 := if dP1 then brT ||| tc2 ||| tc1 else brN ||| nc2 ||| nc1
                    chk dP1 1 true true 0 r1 s1
                  else some s1
              else
                let r0 := if dM1 then brT ||| (tc2 ^^^ (tc2 &&& cxT &&& cyT)) ||| (tc1 ^^^ (tc1 &&& (cxT ||| cyT)))
                          else brN ||| (nc2 ^^^ (nc2 &&& cxN &&& cyN)) ||| (nc1 ^^^ (nc1 &&& (cxN ||| cyN)))
                match chk dM1 0 false false (omitA ||| omitB) r0 s with
                | none => none
                | some s1 =>
                  if Nat.blt 1 retains then
                    let r1 := if d0 then brT ||| tc2 ||| (tc1 ^^^ (tc1 &&& cyT)) else brN ||| nc2 ||| (nc1 ^^^ (nc1 &&& cyN))
                    match chk d0 1 true false omitB r1 s1 with
                    | none => none
                    | some s2 =>
                      if Nat.blt 2 retains then
                        let r2 := if d0 then brT ||| tc2 ||| (tc1 ^^^ (tc1 &&& cxT)) else brN ||| nc2 ||| (nc1 ^^^ (nc1 &&& cxN))
                        match chk d0 2 false true omitA r2 s2 with
                        | none => none
                        | some s3 =>
                          if Nat.blt 3 retains then
                            let r3 := if dP1 then brT ||| tc2 ||| tc1 else brN ||| nc2 ||| nc1
                            chk dP1 3 true true 0 r3 s3
                          else some s3
                      else some s2
                  else some s1

def unpackPreCuts (pcs : List FPCut)
    (k : Option FPCut → Option FPCut → List FPCut → Bool) : Bool :=
  match pcs with
  | [] => k none none []
  | [c0] => k (some c0) none []
  | c0 :: c1 :: rc => k (some c0) (some c1) rc

theorem unpackPreCutsElim {mask target : Nat} {ws : List Nat} {pcs : List FPCut}
    {k : Option FPCut → Option FPCut → List FPCut → Bool}
    (hValid : ∀ pc ∈ pcs, preCutValid mask target ws pc)
    (hRun : unpackPreCuts pcs k = true) :
    ∃ pc0 pc1 rc,
      (∀ c, pc0 = some c → preCutValid mask target ws c) ∧
      (∀ c, pc1 = some c → preCutValid mask target ws c) ∧
      (∀ c ∈ rc, preCutValid mask target ws c) ∧
      k pc0 pc1 rc = true := by
  cases pcs with
  | nil =>
    exact ⟨none, none, [], (fun _ h => by cases h), (fun _ h => by cases h), (fun _ h => by cases h), hRun⟩
  | cons c0 tl =>
    cases tl with
    | nil =>
      exact ⟨some c0, none, [],
        (fun _ h => by cases h; exact hValid c0 List.mem_cons_self),
        (fun _ h => by cases h), (fun _ h => by cases h), hRun⟩
    | cons c1 rc =>
      exact ⟨some c0, some c1, rc,
        (fun _ h => by cases h; exact hValid c0 List.mem_cons_self),
        (fun _ h => by cases h; exact hValid c1 (List.mem_cons_of_mem _ List.mem_cons_self)),
        (fun _ hc => hValid _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hc))), hRun⟩

def dagCheckChildrenFast2 (mask goal : Nat) (chart : Option FC24)
    (cuts : List FBnd) (extBits extMask stream : Nat)
    (bucket : List (Nat × Nat × Nat))
    (refFn : List (Nat × Nat × Nat) → Nat → Nat → List Nat → Bool)
    (state : FSt) (sample : (Nat × Nat))
    (tags : List (Nat × Nat)) : Bool :=
  let (fuel, ws, history) := state
  let n := ws.length
  Nat.ble n 64 && !natMem goal ws &&
  dagForceWord (dagPackWords64 ws) fun packed =>
    dagForceWord (dagLaneMarks64 n) fun marks =>
      dagForceCache tags fun tags =>
        dagForceWord (fullMask sample.2) fun full =>
          dagCountSigns false full tags fun normal =>
            dagCountSigns true full tags fun tight =>
              dagForceWord (fuel - 1) fun cfuel =>
                forceEntries full ws tags fun entries =>
                  forceBucket bucket fun bucket =>
                    forceRevHist history fun revHist =>
                      forcePreCuts ws cuts fun preCuts =>
                        unpackPreCuts preCuts fun pc0 pc1 restCuts =>
                          let dM1 := Nat.beq (n - 1) fuel
                          let d0 := Nat.beq n fuel
                          let dP1 := Nat.beq (n + 1) fuel
                          let doGate := dagDoGateFast mask goal chart sample packed marks full
                            ws history revHist pc0 pc1 restCuts extBits extMask
                            bucket (!bucket.isEmpty) refFn
                            cfuel normal.1 normal.2.1 normal.2.2 tight.1 tight.2.1 tight.2.2 dM1 d0 dP1
                          let unRet := if n > fuel then 0 else if d0 then 1 else 2
                          let binRet := if n > fuel then 1 else if d0 then 3 else 4
                          (dagLoopA doGate unRet binRet 0 1 entries stream).isSome

def dagCheckNodeFast (mask goal : Nat) (chart : Option FC24)
    (nodeCuts : Nat → List FBnd) (extBits extMask : Nat) (streams : Array Nat)
    (count : Nat) (states : Nat → Option FSt)
    (moves : Array FMv)
    (buckets : Nat → List (Nat × Nat × Nat))
    (sample : (Nat × Nat)) (tags : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, history) => dagForceWords ws fun forced =>
      dagStateOK mask forced &&
      dagCheckChildrenFast2 mask goal chart (nodeCuts i) extBits extMask (streams.getD i 0)
        (buckets (i + 1)) (dagRefBucket2 count states moves)
        (fuel, forced, history) sample (tags i)

theorem childLen_of_dagKeptFast {ws : List Nat} {a b op keep out : Nat}
    (nd : ws.Nodup) (ha : a < ws.length) (hb : b < ws.length)
    (hLegal : (a = b ∧ op = 2 ∧ keep < 2) ∨ (a < b ∧ op < 2 ∧ keep < 4))
    (hOut : out ∉ ws) :
    (insertWord out (dagKept ws op keep (ws.getD a 0) (ws.getD b 0))).length =
      dagSizeFloor ws.length op keep := by
  have hlenIns : (insertWord out (dagKept ws op keep (ws.getD a 0) (ws.getD b 0))).length =
      (dagKept ws op keep (ws.getD a 0) (ws.getD b 0)).length + 1 := by
    have hnd : (dagKept ws op keep (ws.getD a 0) (ws.getD b 0)).Nodup :=
      dagKeepNodup (dagKeepNodup nd _ _) _ _
    have hnot : out ∉ dagKept ws op keep (ws.getD a 0) (ws.getD b 0) := fun hm =>
      hOut (dagKeepMem nd (dagKeepMem (dagKeepNodup nd _ _) hm).1).1
    have hcard := List.toFinset_card_of_nodup (insertWordNodup hnd hnot)
    rw [insertWordSet, Finset.card_insert_of_notMem (by simpa [List.mem_toFinset] using hnot),
        List.toFinset_card_of_nodup hnd] at hcard
    exact hcard.symm
  rw [hlenIns]
  have hKeptEq := dagKeptFast_eq (keep := keep) nd ha hb
    (hLegal.imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩))
  rw [← hKeptEq]
  unfold dagKeptFast dagSizeFloor
  have tbSmall : (0 : Nat).testBit 0 = false ∧ (0 : Nat).testBit 1 = false ∧
      (1 : Nat).testBit 0 = true ∧ (1 : Nat).testBit 1 = false ∧
      (2 : Nat).testBit 0 = false ∧ (2 : Nat).testBit 1 = true ∧
      (3 : Nat).testBit 0 = true ∧ (3 : Nat).testBit 1 = true := by decide
  rcases hLegal with ⟨rfl, rfl, hk⟩ | ⟨hab, hop, hk⟩
  · rcases (show keep = 0 ∨ keep = 1 by omega) with rfl | rfl
    · simp only [tbSmall, beq_self_eq_true, Bool.true_or, Bool.false_eq_true, ite_true, ite_false, eraseAt_length ha]
      omega
    · simp only [tbSmall, beq_self_eq_true, Bool.true_or, ite_true]
      omega
  · have hop2 : (op == 2) = false := natBeq_false (by omega)
    rcases (show keep = 0 ∨ keep = 1 ∨ keep = 2 ∨ keep = 3 by omega) with rfl | rfl | rfl | rfl
    · have hbl := eraseAt_length hb
      have ha' : a < (eraseAt b ws).length := by omega
      simp only [tbSmall, hop2, Bool.false_or, Bool.false_eq_true, ite_false, eraseAt_length ha']
      omega
    · simp only [tbSmall, hop2, Bool.false_or, Bool.false_eq_true, ite_true, ite_false, eraseAt_length hb]
      omega
    · simp only [tbSmall, hop2, Bool.false_or, Bool.false_eq_true, ite_true, ite_false, eraseAt_length ha]
      omega
    · simp only [tbSmall, hop2, Bool.false_or, ite_true]
      omega

theorem dagCheckOneFast_sound {mask goal : Nat} {chart : Option FC24}
    {sample : Nat × Nat} {full : Nat}
    {ws : List Nat} {history : List (Nat × Nat × Nat)}
    {pc0 pc1 : Option FPCut} {restCuts : List FPCut}
    {extBits extMask : Nat}
    {bucket : List (Nat × Nat × Nat)}
    {refFn : List (Nat × Nat × Nat) → Nat → Nat → List Nat → Bool}
    {fuel a b op keep : Nat} {directed : Bool} {child : FSt}
    {erased restMask s s' : Nat}
    (nd : ws.Nodup) (ha : a < ws.length) (hb : b < ws.length)
    (hLegal : (a = b ∧ op = 2 ∧ keep < 2) ∨ (a < b ∧ op < 2 ∧ keep < 4))
    (hFuelPos : 0 < fuel)
    (hDir : directed = true → dagSizeFloor ws.length op keep = fuel)
    (masked : Masked mask goal) (chartOK : ∀ c, chart = some c → ChartOK mask goal c)
    (hSamp : dagSampleOK mask goal sample = true)
    (hPc0 : ∀ c, pc0 = some c → preCutValid mask goal ws c)
    (hPc1 : ∀ c, pc1 = some c → preCutValid mask goal ws c)
    (hRestCuts : ∀ c ∈ restCuts, preCutValid mask goal ws c)
    (viable : WordViable mask goal child)
    (direct : dagDirectChild mask (fuel, ws, history) a b op keep
      (ws.getD a 0) (ws.getD b 0) (dagGateWord mask op (ws.getD a 0) (ws.getD b 0)) = some child)
    (hNotStale : (dagGateWord mask op (ws.getD a 0) (ws.getD b 0) == 0 ||
      dagGateWord mask op (ws.getD a 0) (ws.getD b 0) == mask ||
      ws.contains (dagGateWord mask op (ws.getD a 0) (ws.getD b 0))) = false)
    (hChildForm : child = (fuel - 1,
      insertWord (dagGateWord mask op (ws.getD a 0) (ws.getD b 0)) (dagKept ws op keep (ws.getD a 0) (ws.getD b 0)),
      (dagGateWord mask op (ws.getD a 0) (ws.getD b 0), ws.getD a 0, ws.getD b 0) :: history))
    (hChk : dagCheckOneFast mask goal chart sample (dagPackWords64 ws) (dagLaneMarks64 ws.length) full
      ws history history.reverse pc0 pc1 restCuts extBits extMask bucket (!bucket.isEmpty) refFn
      (fuel - 1) a b op
      (ws.getD a 0) (ws.getD b 0) (dagGateWord mask op (ws.getD a 0) (ws.getD b 0))
      directed keep (keep.testBit 0) (op == 2 || keep.testBit 1) erased restMask s = some s')
    (hErased : erased = (if keep.testBit 0 then 0 else 1 <<< (64 * a)) |||
      (if op == 2 || keep.testBit 1 then 0 else 1 <<< (64 * b))) :
    refFn bucket (gateToken a b op keep) child.1 child.2.1 = true := by
  let x := ws.getD a 0
  let y := ws.getD b 0
  let out := dagGateWord mask op x y
  let rest := dagKeptFast ws a b (keep.testBit 0) (op == 2 || keep.testBit 1)
  have hLegalShort : (a = b ∧ op = 2) ∨ (a < b ∧ op < 2) :=
    hLegal.imp (fun h => ⟨h.1, h.2.1⟩) (fun h => ⟨h.1, h.2.1⟩)
  have hKeptEq : rest = dagKept ws op keep x y :=
    dagKeptFast_eq (keep := keep) nd ha hb hLegalShort
  have hDistinct : (a = b ∧ (op == 2 || keep.testBit 1) = true) ∨ a < b := by
    rcases hLegalShort with ⟨rfl, rfl⟩ | ⟨hab, _⟩
    · exact Or.inl ⟨rfl, by simp⟩
    · exact Or.inr hab
  have hOutNotInWs : out ∉ ws := by
    intro hmem
    have hc : ws.contains out = true := List.contains_iff_mem.mpr hmem
    change (out == 0 || out == mask || ws.contains out) = false at hNotStale
    rw [hc] at hNotStale
    simp at hNotStale
  have hUnsortedViable : WordViable mask goal (fuel - 1, out :: rest, (out, x, y) :: history) := by
    rw [hChildForm] at viable
    obtain ⟨cnd, ck, ct, ccap, clive⟩ := viable
    have hSameSet : (out :: rest).toFinset = (insertWord out (dagKept ws op keep x y)).toFinset := by
      rw [hKeptEq]; ext w; simp only [List.mem_toFinset, List.mem_cons, insertWordMem]
    have hRestNd : rest.Nodup := by
      rw [hKeptEq]; exact dagKeepNodup (dagKeepNodup nd _ _) _ _
    have hOutNotRest : out ∉ rest := by
      intro hmem
      rw [hKeptEq] at hmem
      exact hOutNotInWs (dagKeepMem nd (dagKeepMem (dagKeepNodup nd _ _) hmem).1).1
    exact ⟨List.nodup_cons.mpr ⟨hOutNotRest, hRestNd⟩, ck, ct, ccap, by rwa [hSameSet]⟩
  unfold dagCheckOneFast at hChk
  simp only [dagForceWordEq] at hChk
  rw [hErased] at hChk
  have hEarly : dagPackedPair64Pre sample.1 sample.2 (dagPackWords64 ws) (dagLaneMarks64 ws.length)
      ((if keep.testBit 0 then 0 else 1 <<< (64 * a)) |||
       (if op == 2 || keep.testBit 1 then 0 else 1 <<< (64 * b)))
      out directed (dagHighest (restMask ^^^ full)) = false := by
    apply dagEarlyOpen64 (sample := sample) (idx := dagHighest (restMask ^^^ full))
      masked hSamp viable nd direct
    intro hd
    rw [hChildForm]
    change (insertWord out (dagKept ws op keep x y)).length = fuel - 1 + 1
    rw [childLen_of_dagKeptFast nd ha hb hLegal hOutNotInWs, hDir hd]
    omega
  have hLocOff : dagLocalChildFast2 mask goal chart false
      (fuel - 1, out :: rest, (out, x, y) :: history) = false :=
    dagLocalChildFast2Open masked chartOK hUnsortedViable rfl
  dsimp only [out, x, y, rest] at hEarly hLocOff
  rw [hEarly, Bool.and_false] at hChk
  simp only [Bool.false_eq_true, ite_false] at hChk
  cases href : (!bucket.isEmpty && refFn bucket (gateToken a b op keep) (fuel - 1)
      (insertWord (dagGateWord mask op (ws.getD a 0) (ws.getD b 0))
        (dagKeptFast ws a b (keep.testBit 0) (op == 2 || keep.testBit 1))))
  · rw [href] at hChk
    simp only [Bool.false_eq_true, ite_false] at hChk
    cases pc0 with
    | none =>
      rw [hLocOff] at hChk
      cases hChk
    | some c0 =>
      dsimp only at hChk
      split at hChk
      · have h0 := dagPreCutClosesV3DSound nd ha hb hDistinct (hPc0 c0 rfl) hUnsortedViable
        dsimp only [out, x, y] at h0
        rw [h0] at hChk
        cases hChk
      · split at hChk
        · cases pc1 with
          | none => cases hChk
          | some c1 =>
            have h1 := dagPreCutClosesV3DSound nd ha hb hDistinct (hPc1 c1 rfl) hUnsortedViable
            dsimp only [out, x, y] at h1
            dsimp only at hChk
            rw [h1] at hChk
            cases hChk
        · split at hChk
          · rw [hLocOff] at hChk
            cases hChk
          · cases hget : listGetOpt restCuts (((s >>> 2) &&& extMask) - 1) with
            | none => simp [hget] at hChk
            | some pc =>
              have hpc := dagPreCutClosesV3DSound nd ha hb hDistinct (hRestCuts pc (listGetOpt_mem hget)) hUnsortedViable
              dsimp only [out, x, y] at hpc
              simp only [hget, hpc] at hChk
              cases hChk
  · have hr := (Bool.and_eq_true _ _).mp href
    have hr2 := hr.2
    rw [hChildForm]
    dsimp only [out, x, y, rest] at hKeptEq
    change refFn bucket (gateToken a b op keep) (fuel - 1)
      (insertWord (dagGateWord mask op (ws.getD a 0) (ws.getD b 0))
        (dagKept ws op keep (ws.getD a 0) (ws.getD b 0))) = true
    rwa [hKeptEq] at hr2

theorem dagDoGateFast_sound {mask goal : Nat} {chart : Option FC24}
    {sample : Nat × Nat} {full : Nat}
    {ws : List Nat} {history : List (Nat × Nat × Nat)}
    {pc0 pc1 : Option FPCut} {restCuts : List FPCut}
    {extBits extMask : Nat}
    {bucket : List (Nat × Nat × Nat)}
    {refFn : List (Nat × Nat × Nat) → Nat → Nat → List Nat → Bool}
    {fuel nc1 nc2 nc3 tc1 tc2 tc3 a b op keep retains s sEnd : Nat}
    {xs ys : Nat × Nat} {cxN cxT cyN cyT : Nat}
    {child : FSt}
    (nd : ws.Nodup) (ha : a < ws.length) (hb : b < ws.length)
    (hLegal : (a = b ∧ op = 2 ∧ keep < 2) ∨ (a < b ∧ op < 2 ∧ keep < 4))
    (hFuelPos : 0 < fuel)
    (hkRet : keep < retains)
    (masked : Masked mask goal) (chartOK : ∀ c, chart = some c → ChartOK mask goal c)
    (hSamp : dagSampleOK mask goal sample = true)
    (hPc0 : ∀ c, pc0 = some c → preCutValid mask goal ws c)
    (hPc1 : ∀ c, pc1 = some c → preCutValid mask goal ws c)
    (hRestCuts : ∀ c ∈ restCuts, preCutValid mask goal ws c)
    (viable : WordViable mask goal child)
    (direct : dagDirectChild mask (fuel, ws, history) a b op keep
      (ws.getD a 0) (ws.getD b 0) (dagGateWord mask op (ws.getD a 0) (ws.getD b 0)) = some child)
    (hNotStale : (dagGateWord mask op (ws.getD a 0) (ws.getD b 0) == 0 ||
      dagGateWord mask op (ws.getD a 0) (ws.getD b 0) == mask ||
      ws.contains (dagGateWord mask op (ws.getD a 0) (ws.getD b 0))) = false)
    (hChildForm : child = (fuel - 1,
      insertWord (dagGateWord mask op (ws.getD a 0) (ws.getD b 0)) (dagKept ws op keep (ws.getD a 0) (ws.getD b 0)),
      (dagGateWord mask op (ws.getD a 0) (ws.getD b 0), ws.getD a 0, ws.getD b 0) :: history))
    (hGate : dagDoGateFast mask goal chart sample (dagPackWords64 ws) (dagLaneMarks64 ws.length) full
      ws history history.reverse pc0 pc1 restCuts extBits extMask bucket (!bucket.isEmpty) refFn
      (fuel - 1) nc1 nc2 nc3 tc1 tc2 tc3
      (Nat.beq (ws.length - 1) fuel) (Nat.beq ws.length fuel) (Nat.beq (ws.length + 1) fuel)
      a b (1 <<< (64 * a)) (1 <<< (64 * b)) (ws.getD a 0) (ws.getD b 0) xs ys cxN cxT cyN cyT op retains s = some sEnd) :
    refFn bucket (gateToken a b op keep) child.1 child.2.1 = true := by
  have tbSmall : (0 : Nat).testBit 0 = false ∧ (0 : Nat).testBit 1 = false ∧
      (1 : Nat).testBit 0 = true ∧ (1 : Nat).testBit 1 = false ∧
      (2 : Nat).testBit 0 = false ∧ (2 : Nat).testBit 1 = true ∧
      (3 : Nat).testBit 0 = true ∧ (3 : Nat).testBit 1 = true := by decide
  have hNotStaleNat : (Nat.beq (dagGateWord mask op (ws.getD a 0) (ws.getD b 0)) 0 ||
      Nat.beq (dagGateWord mask op (ws.getD a 0) (ws.getD b 0)) mask ||
      natMem (dagGateWord mask op (ws.getD a 0) (ws.getD b 0)) ws) = false := by
    rw [natMem_eq, natBeq_eq_beq, natBeq_eq_beq]
    exact hNotStale
  unfold dagDoGateFast at hGate
  simp only [dagForceWordEq, hNotStaleNat, Bool.false_eq_true, ite_false] at hGate
  rcases hLegal with ⟨rfl, rfl, hk⟩ | ⟨hab, hop, hk⟩
  · simp only [Nat.beq_refl, ite_true] at hGate
    split at hGate
    · cases hGate
    · rename_i s1 h0
      rcases (show keep = 0 ∨ keep = 1 by omega) with rfl | rfl
      · exact dagCheckOneFast_sound (directed := Nat.beq ws.length fuel)
          nd ha hb (Or.inl ⟨rfl, rfl, hk⟩) hFuelPos
          (fun hd => by
            have heq := Nat.beq_eq.mp hd
            simp only [dagSizeFloor, beq_self_eq_true, Bool.true_or, Bool.false_eq_true, tbSmall, ite_true, ite_false]
            omega)
          masked chartOK hSamp hPc0 hPc1 hRestCuts viable direct hNotStale hChildForm
          (by simpa only [beq_self_eq_true, Bool.true_or, tbSmall] using h0)
          (by simp [tbSmall, Nat.or_zero, Nat.zero_or])
      · have hlt1 : Nat.blt 1 retains = true := Nat.blt_eq.mpr hkRet
        rw [hlt1] at hGate; simp only [ite_true] at hGate
        exact dagCheckOneFast_sound (directed := Nat.beq (ws.length + 1) fuel)
          nd ha hb (Or.inl ⟨rfl, rfl, hk⟩) hFuelPos
          (fun hd => by
            have heq := Nat.beq_eq.mp hd
            simp only [dagSizeFloor, beq_self_eq_true, Bool.true_or, tbSmall, ite_true]
            omega)
          masked chartOK hSamp hPc0 hPc1 hRestCuts viable direct hNotStale hChildForm
          (by simpa only [beq_self_eq_true, Bool.true_or, tbSmall] using hGate)
          (by simp [tbSmall, Nat.or_zero, Nat.zero_or])
  · have hop2 : Nat.beq op 2 = false := natBeq_false (by omega)
    have hop2b : (op == 2) = false := hop2
    simp only [hop2, Bool.false_eq_true, ite_false] at hGate
    split at hGate
    · cases hGate
    · rename_i s1 h0
      rcases (show keep = 0 ∨ keep = 1 ∨ keep = 2 ∨ keep = 3 by omega) with rfl | rfl | rfl | rfl
      · exact dagCheckOneFast_sound (directed := Nat.beq (ws.length - 1) fuel)
          nd ha hb (Or.inr ⟨hab, hop, hk⟩) hFuelPos
          (fun hd => by
            have heq := Nat.beq_eq.mp hd
            simp only [dagSizeFloor, hop2b, Bool.false_or, Bool.false_eq_true, tbSmall, ite_false]
            omega)
          masked chartOK hSamp hPc0 hPc1 hRestCuts viable direct hNotStale hChildForm
          (by simpa only [hop2b, Bool.false_or, tbSmall] using h0)
          (by simp [tbSmall, hop2b, Nat.or_zero, Nat.zero_or])
      · have hlt1 : Nat.blt 1 retains = true := Nat.blt_eq.mpr (by omega)
        rw [hlt1] at hGate; simp only [ite_true] at hGate
        split at hGate
        · cases hGate
        · rename_i s2 h1
          exact dagCheckOneFast_sound (directed := Nat.beq ws.length fuel)
            nd ha hb (Or.inr ⟨hab, hop, hk⟩) hFuelPos
            (fun hd => by
              have heq := Nat.beq_eq.mp hd
              simp only [dagSizeFloor, hop2b, Bool.false_or, Bool.false_eq_true, tbSmall, ite_true, ite_false]
              omega)
            masked chartOK hSamp hPc0 hPc1 hRestCuts viable direct hNotStale hChildForm
            (by simpa only [hop2b, Bool.false_or, tbSmall] using h1)
            (by simp [tbSmall, hop2b, Nat.or_zero, Nat.zero_or])
      · have hlt1 : Nat.blt 1 retains = true := Nat.blt_eq.mpr (by omega)
        have hlt2 : Nat.blt 2 retains = true := Nat.blt_eq.mpr (by omega)
        rw [hlt1] at hGate; simp only [ite_true] at hGate
        split at hGate
        · cases hGate
        · rw [hlt2] at hGate; simp only [ite_true] at hGate
          split at hGate
          · cases hGate
          · rename_i s3 h2
            exact dagCheckOneFast_sound (directed := Nat.beq ws.length fuel)
              nd ha hb (Or.inr ⟨hab, hop, hk⟩) hFuelPos
              (fun hd => by
                have heq := Nat.beq_eq.mp hd
                simp only [dagSizeFloor, hop2b, Bool.false_or, Bool.false_eq_true, tbSmall, ite_true, ite_false]
                omega)
              masked chartOK hSamp hPc0 hPc1 hRestCuts viable direct hNotStale hChildForm
              (by simpa only [hop2b, Bool.false_or, tbSmall] using h2)
              (by simp [tbSmall, hop2b, Nat.or_zero, Nat.zero_or])
      · have hlt1 : Nat.blt 1 retains = true := Nat.blt_eq.mpr (by omega)
        have hlt2 : Nat.blt 2 retains = true := Nat.blt_eq.mpr (by omega)
        have hlt3 : Nat.blt 3 retains = true := Nat.blt_eq.mpr (by omega)
        rw [hlt1] at hGate; simp only [ite_true] at hGate
        split at hGate
        · cases hGate
        · rw [hlt2] at hGate; simp only [ite_true] at hGate
          split at hGate
          · cases hGate
          · rw [hlt3] at hGate; simp only [ite_true] at hGate
            exact dagCheckOneFast_sound (directed := Nat.beq (ws.length + 1) fuel)
              nd ha hb (Or.inr ⟨hab, hop, hk⟩) hFuelPos
              (fun hd => by
                have heq := Nat.beq_eq.mp hd
                simp only [dagSizeFloor, hop2b, Bool.false_or, tbSmall, ite_true]
                omega)
              masked chartOK hSamp hPc0 hPc1 hRestCuts viable direct hNotStale hChildForm
              (by simpa only [hop2b, Bool.false_or, tbSmall] using hGate)
              (by simp [tbSmall, hop2b, Nat.or_zero, Nat.zero_or])

theorem dagChildAtFast {mask goal : Nat} {chart : Option FC24}
    {cuts : List FBnd} {extBits extMask stream : Nat}
    {bucket : List (Nat × Nat × Nat)}
    {refFn : List (Nat × Nat × Nat) → Nat → Nat → List Nat → Bool}
    {state child : FSt}
    {sample : (Nat × Nat)} {tags : List (Nat × Nat)} {a b op keep : Nat}
    (checked : dagCheckChildrenFast2 mask goal chart cuts extBits extMask stream bucket refFn state sample tags = true)
    (ha : a < state.2.1.length)
    (legal : (a = b ∧ op = 2 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4))
    (eval : childState mask (gateToken a b op keep) state = some child)
    (masked : Masked mask goal) (chartOK : ∀ c, chart = some c → ChartOK mask goal c)
    (hSamp : dagSampleOK mask goal sample = true)
    (hKnown : Known cuts)
    (hCutsValid : ∀ c ∈ cuts, mask &&& c.1 = c.1 ∧ goal &&& c.1 = c.2.2.2 ∧
      c.2.2.2 ≠ 0 ∧ c.2.2.2 ≠ c.1)
    (viable : WordViable mask goal child) (nd : state.2.1.Nodup) :
    refFn bucket (gateToken a b op keep) child.1 child.2.1 = true := by
  have fuelPos : 0 < state.1 := by
    obtain ⟨f, w, h⟩ := state
    change 0 < f
    by_contra hf
    have hf0 : f = 0 := by omega
    simp [childState, hf0] at eval
  obtain ⟨fuel, ws, history⟩ := state
  dsimp only at ha legal eval nd fuelPos
  have hbLt : b < ws.length := by
    rcases legal with ⟨rfl, _, _⟩ | ⟨_, hb, _, _⟩ <;> omega
  have hopLt : op < 3 := by
    rcases legal with ⟨_, rfl, _⟩ | ⟨_, _, hop, _⟩ <;> omega
  have hkLt : keep < 4 := by
    rcases legal with ⟨_, _, hk⟩ | ⟨_, _, _, hk⟩ <;> omega
  have narrow : dagTooWide ws.length fuel (gateToken a b op keep) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have tooMany := dagWideChild eval h
    obtain ⟨cnd, ck, ct, ccap, clive⟩ := viable
    have card := (liveWordSize clive).2
    rw [List.toFinset_card_of_nodup cnd] at card
    omega
  have tbSmall : (0 : Nat).testBit 0 = false ∧ (0 : Nat).testBit 1 = false ∧
      (1 : Nat).testBit 0 = true ∧ (1 : Nat).testBit 1 = false ∧
      (2 : Nat).testBit 0 = false ∧ (2 : Nat).testBit 1 = true ∧
      (3 : Nat).testBit 0 = true ∧ (3 : Nat).testBit 1 = true := by decide
  unfold dagCheckChildrenFast2 at checked
  simp only [dagForceWordEq, dagForceCacheEq, dagCountSignsEq, forceBucketEq, forceRevHistEq,
    Bool.and_eq_true, Nat.ble_eq] at checked
  obtain ⟨⟨hWidth, _⟩, hEntriesRun⟩ := checked
  obtain ⟨entries, hEntMap, hPreRun⟩ := forceEntriesElim hEntriesRun
  obtain ⟨preCuts, hPreValid, hUnpackRun⟩ := forcePreCutsElim hKnown hCutsValid hPreRun
  obtain ⟨pc0, pc1, restCuts, hPc0, hPc1, hRestCuts, hLoop⟩ := unpackPreCutsElim hPreValid hUnpackRun
  have hEntLen : entries.length = ws.length := by rw [← List.length_map Prod.fst, hEntMap]
  have fields := dagDirectChildEq (mask := mask) (state := (fuel, ws, history))
    (a := a) (b := b) (op := op) (keep := keep) (by omega) hopLt hkLt
  have direct := fields.trans eval
  have hChildEq :
      let x := ws.getD a 0
      let y := ws.getD b 0
      let out := dagGateWord mask op x y
      (out == 0 || out == mask || ws.contains out) = false ∧
      child = (fuel - 1, insertWord out (dagKept ws op keep x y), (out, x, y) :: history) := by
    dsimp only
    unfold dagDirectChild at direct
    dsimp only at direct
    have hbad : (fuel == 0 || b ≥ ws.length ||
        (if op == 2 then a != b || keep ≥ 2 else a ≥ b)) = false := by
      rcases legal with ⟨rfl, rfl, hk⟩ | ⟨hab, hb, hop, _⟩
      · have : fuel ≠ 0 := by omega
        have : ¬a ≥ ws.length := by omega
        have : ¬keep ≥ 2 := by omega
        simp_all
      · have : fuel ≠ 0 := by omega
        have : ¬b ≥ ws.length := by omega
        have : op ≠ 2 := by omega
        have : ¬a ≥ b := by omega
        simp_all
    simp only [hbad, Bool.false_eq_true, ite_false] at direct
    cases hst : (dagGateWord mask op (ws.getD a 0) (ws.getD b 0) == 0 ||
        dagGateWord mask op (ws.getD a 0) (ws.getD b 0) == mask ||
        ws.contains (dagGateWord mask op (ws.getD a 0) (ws.getD b 0)))
    · simp only [hst, Bool.false_eq_true, ite_false, Option.some.injEq] at direct
      exact ⟨rfl, direct.symm⟩
    · simp only [hst, ite_true] at direct
      cases direct
  obtain ⟨hNotStale, hChildForm⟩ := hChildEq
  obtain ⟨sEnd, hLoopSome⟩ := Option.isSome_iff_exists.mp hLoop
  obtain ⟨hLoopU, hLoopB⟩ := dagLoopA_at (startA := 0) (by rfl) hLoopSome
  rcases legal with ⟨rfl, rfl, hk⟩ | ⟨hab, hb, hop, hk⟩
  · have hfit : dagSizeFloor ws.length 2 keep ≤ fuel := by
      obtain ⟨ke, oe, _, _⟩ := gateTokenFields (a := a) (by omega : a < 64) (by decide : 2 < 3) hkLt
      have h : dagSizeFloor ws.length 2 keep ≤ fuel - 1 + 1 := by
        simpa [dagTooWide, ke, oe] using narrow
      omega
    have hkRet : keep < (if ws.length > fuel then 0 else if Nat.beq ws.length fuel then 1 else 2) := by
      simp only [dagSizeFloor, beq_self_eq_true, Bool.true_or, ite_true, Nat.sub_zero] at hfit
      have hlen : 1 ≤ ws.length := by omega
      split
      · rcases (show keep = 0 ∨ keep = 1 by omega) with rfl | rfl <;> simp [tbSmall] at hfit <;> omega
      · split
        · have hwf : ws.length = fuel := Nat.beq_eq.mp ‹_›
          rcases (show keep = 0 ∨ keep = 1 by omega) with rfl | rfl <;> simp [tbSmall] at hfit <;> omega
        · exact hk
    obtain ⟨xs, cxN, cxT, sA, sB, hg⟩ := hLoopU a (by omega) (by omega)
    simp only [Nat.zero_add, hEntMap] at hg
    exact dagDoGateFast_sound nd ha ha (Or.inl ⟨rfl, rfl, hk⟩) fuelPos hkRet masked chartOK hSamp
      hPc0 hPc1 hRestCuts viable direct hNotStale hChildForm hg
  · have hfit : dagSizeFloor ws.length op keep ≤ fuel := by
      obtain ⟨ke, oe, _, _⟩ := gateTokenFields (a := a) (by omega : b < 64) hopLt hkLt
      have hop2 : (op == 2) = false := natBeq_false (by omega)
      have h : dagSizeFloor ws.length op keep ≤ fuel - 1 + 1 := by
        simpa [dagTooWide, ke, oe, hop2] using narrow
      omega
    have hkRet : keep < (if ws.length > fuel then 1 else if Nat.beq ws.length fuel then 3 else 4) := by
      have hop2 : (op == 2) = false := natBeq_false (by omega)
      simp only [dagSizeFloor, hop2, Bool.false_or] at hfit
      have hlen : 2 ≤ ws.length := by omega
      split
      · rcases (show keep = 0 ∨ keep = 1 ∨ keep = 2 ∨ keep = 3 by omega) with rfl | rfl | rfl | rfl <;>
          simp [tbSmall] at hfit <;> omega
      · split
        · have hwf : ws.length = fuel := Nat.beq_eq.mp ‹_›
          rcases (show keep = 0 ∨ keep = 1 ∨ keep = 2 ∨ keep = 3 by omega) with rfl | rfl | rfl | rfl <;>
            simp [tbSmall] at hfit <;> omega
        · exact hk
    obtain ⟨xs, ys, cxN, cxT, cyN, cyT, sA, sB, sC, hg0, hg1⟩ := hLoopB a b hab (by omega)
    cases op with
    | zero =>
      simp only [Nat.zero_add, hEntMap] at hg0
      exact dagDoGateFast_sound nd ha hb (Or.inr ⟨hab, hop, hk⟩) fuelPos hkRet masked chartOK hSamp
        hPc0 hPc1 hRestCuts viable direct hNotStale hChildForm hg0
    | succ o =>
      cases o with
      | zero =>
        simp only [Nat.zero_add, hEntMap] at hg1
        exact dagDoGateFast_sound nd ha hb (Or.inr ⟨hab, hop, hk⟩) fuelPos hkRet masked chartOK hSamp
          hPc0 hPc1 hRestCuts viable direct hNotStale hChildForm hg1
      | succ _ => omega

theorem dagAllNodesFast {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option FC24}
    {nodeCuts : Nat → List FBnd} {extBits extMask : Nat} {streams : Array Nat}
    {forest : (Nat → Nat × Nat)} {moves : Array FMv}
    {buckets : Nat → List (Nat × Nat × Nat)} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK mask goal c)
    (hSamp : dagSampleOK mask goal sample = true)
    (hNodeKnown : ∀ i, Known (nodeCuts i))
    (hNodeCutsValid : ∀ i, ∀ c ∈ nodeCuts i, mask &&& c.1 = c.1 ∧
      goal &&& c.1 = c.2.2.2 ∧ c.2.2.2 ≠ 0 ∧ c.2.2.2 ≠ c.1)
    (autos : DagMovesOK mask goal width moves)
    (verified : treeBlock 0 count (dagCheckNodeFast mask goal chart nodeCuts extBits extMask streams count
      (dagTrace mask stock fuel forest) moves buckets sample tags) = true) :
    ∀ cap i saved, i < count → dagTrace mask stock fuel forest i = some saved →
      saved.1 = cap → ∀ k t, k ≤ cap → ¬LiveWord mask goal k t saved.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k t kBound live
    rcases s with ⟨remaining, words, history⟩
    let s : FSt := (remaining, words, history)
    let states := dagTrace mask stock fuel forest
    change states i = some s at stateEq
    have checked := treeBlock_at verified (Nat.zero_le i) (by simpa using iBound)
    change dagCheckNodeFast mask goal chart nodeCuts extBits extMask streams count states moves buckets sample tags i = true at checked
    simp only [dagCheckNodeFast, stateEq, dagForceWordsEq, Bool.and_eq_true] at checked
    obtain ⟨nd, masked⟩ := dagStateOKSpec checked.1
    have ok := checked.2
    have viable : WordViable mask goal s := ⟨nd, k, t, sFuel ▸ kBound, live⟩
    have scanned := ok
    unfold dagCheckChildrenFast2 at scanned
    simp only [Bool.and_eq_true, Nat.ble_eq] at scanned
    have wide : words.length ≤ 64 := scanned.1.1
    have absent := scanned.1.2
    rcases wordProgress wide viable with hit | ⟨child, possible, cv⟩
    · have hmem : natMem goal words = true := natMem_iff.mpr hit
      change (!natMem goal words) = true at absent
      rw [hmem] at absent
      simp at absent
    obtain ⟨a, b, op, keep, ha, legal, eval⟩ := possible
    have r := dagChildAtFast ok ha legal eval goalMask chartOK hSamp (hNodeKnown i) (hNodeCutsValid i) cv nd
    have ⟨less, cm⟩ := childStateData eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_, k', t', fits, clive⟩ := cv
    obtain ⟨j, dest, bound, restore, fuelEq, tail⟩ :=
      dagLinkedBucket maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' t' fits tail

                                                                                            
def rootFlatMask (cm : Nat) : List Nat → Nat
  | [] => 0
  | w :: ws => (if maskFlat cm w then 1 else 0) + 2 * rootFlatMask cm ws

def popN : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => (x &&& 1) + popN n (x >>> 1)

def pop4 (x : Nat) : Nat := (0x4332322132212110 >>> (x <<< 2)) &&& 7

theorem pop4_eq : ∀ x < 16, pop4 x = popN 4 x := by decide

def pop12 (x : Nat) : Nat :=
  pop4 (x &&& 15) + pop4 ((x >>> 4) &&& 15) + pop4 ((x >>> 8) &&& 15)

theorem popN_add (a b x : Nat) : popN (a + b) x = popN a x + popN b (x >>> a) := by
  induction a generalizing x with
  | zero => simp [popN]
  | succ a ih =>
    rw [Nat.succ_add]
    change (x &&& 1) + popN (a + b) (x >>> 1) = (x &&& 1) + popN a (x >>> 1) + popN b (x >>> (a + 1))
    rw [ih (x >>> 1)]
    have hsh : (x >>> 1) >>> a = x >>> (a + 1) := by
      rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
          Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_comm]
    rw [hsh]
    omega

theorem testBit_one_succ (i : Nat) : (1 : Nat).testBit (i + 1) = false := by
  rw [Nat.testBit_succ]; simp

theorem popN_land_mask (n x : Nat) : popN n (x &&& fullMask n) = popN n x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih =>
    change ((x &&& fullMask (n + 1)) &&& 1) + popN n ((x &&& fullMask (n + 1)) >>> 1) =
      (x &&& 1) + popN n (x >>> 1)
    have h1 : (x &&& fullMask (n + 1)) &&& 1 = x &&& 1 := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_and]
      cases i with
      | zero => simp [fullMask, Nat.testBit_two_pow_sub_one]
      | succ i => simp [testBit_one_succ]
    have h2 : (x &&& fullMask (n + 1)) >>> 1 = (x >>> 1) &&& fullMask n := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_shiftRight, Nat.testBit_and, fullMask, Nat.testBit_two_pow_sub_one]
      have : (1 + i < n + 1) ↔ (i < n) := by omega
      simp [this]
    rw [h1, h2, ih]

theorem popN_zero (n : Nat) : popN n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => change (0 &&& 1) + popN n (0 >>> 1) = 0; simpa using ih

theorem popN_ge {n m x : Nat} (hnm : n ≤ m) (hx : x < 2 ^ n) : popN m x = popN n x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnm
  rw [popN_add]
  have hz : x >>> n = 0 := by rw [Nat.shiftRight_eq_div_pow]; exact Nat.div_eq_of_lt hx
  rw [hz, popN_zero, Nat.add_zero]

theorem pop12_eq {x : Nat} (hx : x < 4096) : pop12 x = popN 12 x := by
  unfold pop12
  have h0 : x &&& 15 < 16 := Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
  have h1 : (x >>> 4) &&& 15 < 16 := Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
  have h2 : (x >>> 8) &&& 15 < 16 := Nat.lt_of_le_of_lt Nat.and_le_right (by omega)
  rw [pop4_eq _ h0, pop4_eq _ h1, pop4_eq _ h2]
  have hf4 : fullMask 4 = 15 := by decide
  rw [← hf4, popN_land_mask, popN_land_mask, popN_land_mask]
  have h12 : popN 12 x = popN 4 x + popN 8 (x >>> 4) := popN_add 4 8 x
  have h8 : popN 8 (x >>> 4) = popN 4 (x >>> 4) + popN 4 ((x >>> 4) >>> 4) := popN_add 4 4 (x >>> 4)
  have hsh : (x >>> 4) >>> 4 = x >>> 8 := by
    rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow,
        Nat.div_div_eq_div_mul]
  rw [h12, h8, hsh]
  omega

theorem rootFlatMask_lt (cm : Nat) (stock : List Nat) : rootFlatMask cm stock < 2 ^ stock.length := by
  induction stock with
  | nil => simp [rootFlatMask]
  | cons w ws ih =>
    change (if maskFlat cm w then 1 else 0) + 2 * rootFlatMask cm ws < 2 ^ (ws.length + 1)
    rw [Nat.pow_succ]
    cases maskFlat cm w <;> simp <;> omega

theorem flatCount_rootWords (cm : Nat) (stock : List Nat) (token : Nat) :
    flatCount cm (rootWords stock token) = popN stock.length (token &&& rootFlatMask cm stock) := by
  induction stock generalizing token with
  | nil => rfl
  | cons w ws ih =>
    have hbit0 : (token &&& rootFlatMask cm (w :: ws)) &&& 1 =
        if (token &&& 1 == 0) then 0 else if maskFlat cm w then 1 else 0 := by
      have hm : rootFlatMask cm (w :: ws) % 2 = if maskFlat cm w then 1 else 0 := by
        change ((if maskFlat cm w then 1 else 0) + 2 * rootFlatMask cm ws) % 2 = _
        cases maskFlat cm w <;> simp <;> omega
      rw [Nat.and_one_is_mod, Nat.and_one_is_mod]
      have htb : (token &&& rootFlatMask cm (w :: ws)) % 2 = (token % 2) &&& (rootFlatMask cm (w :: ws) % 2) := by
        rw [← Nat.and_one_is_mod, ← Nat.and_one_is_mod, ← Nat.and_one_is_mod]
        apply Nat.eq_of_testBit_eq; intro i
        simp only [Nat.testBit_and]
        cases i with
        | zero => simp
        | succ i => simp [testBit_one_succ]
      rw [htb, hm]
      have ht2 : token % 2 = 0 ∨ token % 2 = 1 := by omega
      rcases ht2 with h0 | h1
      · rw [h0]; simp
      · rw [h1]; cases maskFlat cm w <;> decide
    have hshr : (token &&& rootFlatMask cm (w :: ws)) >>> 1 = (token >>> 1) &&& rootFlatMask cm ws := by
      apply Nat.eq_of_testBit_eq; intro i
      simp only [Nat.testBit_shiftRight, Nat.testBit_and]
      have hm : (rootFlatMask cm (w :: ws)).testBit (1 + i) = (rootFlatMask cm ws).testBit i := by
        change ((if maskFlat cm w then 1 else 0) + 2 * rootFlatMask cm ws).testBit (1 + i) = _
        rw [Nat.add_comm 1 i, Nat.testBit_succ]
        have hdiv : ((if maskFlat cm w then 1 else 0) + 2 * rootFlatMask cm ws) / 2 = rootFlatMask cm ws := by
          cases maskFlat cm w <;> simp <;> omega
        rw [hdiv]
      rw [hm]
    change flatCount cm (if token &&& 1 == 0 then rootWords ws (token >>> 1) else w :: rootWords ws (token >>> 1)) =
      ((token &&& rootFlatMask cm (w :: ws)) &&& 1) + popN ws.length ((token &&& rootFlatMask cm (w :: ws)) >>> 1)
    rw [hbit0, hshr, ← ih (token >>> 1)]
    cases (token &&& 1 == 0)
    · simp only [Bool.false_eq_true, ite_false]
      change (if maskFlat cm w then flatCount cm (rootWords ws (token >>> 1)) + 1 else flatCount cm (rootWords ws (token >>> 1))) = _
      cases maskFlat cm w <;> simp <;> omega
    · simp


def forceRootMasks (stock : List Nat) :
    List FBnd → (List (Nat × Nat) → Bool) → Bool
  | [], k => k []
  | b :: bs, k =>
    dagForceWord (rootFlatMask b.1 stock) fun fm =>
      forceRootMasks stock bs fun rest => k ((fm, b.2.2.1) :: rest)

def dagRootMasksClose (fuel token : Nat) (rmasks : List (Nat × Nat)) : Bool :=
  List.rec false (fun rm _ later =>
    Nat.blt (fuel - pop12 (token &&& rm.1)) rm.2 || later) rmasks

theorem forceRootMasksElim {mask goal : Nat} {stock : List Nat}
    {bounds : List FBnd} {k : List (Nat × Nat) → Bool}
    (hKnown : Known bounds)
    (hValid : ∀ b ∈ bounds, mask &&& b.1 = b.1 ∧ goal &&& b.1 = b.2.2.2 ∧
      b.2.2.2 ≠ 0 ∧ b.2.2.2 ≠ b.1)
    (hAvail : ∀ b ∈ bounds, ∀ w ∈ stock, AvailableWord b.1 b.2.1 (w &&& b.1))
    (hRun : forceRootMasks stock bounds k = true) :
    ∃ rmasks,
      (∀ rm ∈ rmasks, ∃ b ∈ bounds, rm.1 = rootFlatMask b.1 stock ∧ rm.2 = b.2.2.1) ∧
      k rmasks = true := by
  induction bounds generalizing k with
  | nil => exact ⟨[], (fun _ h => by cases h), hRun⟩
  | cons b bs ih =>
    unfold forceRootMasks at hRun
    simp only [dagForceWordEq] at hRun
    have hKn' : Known bs := fun x hx => hKnown x (List.mem_cons_of_mem _ hx)
    have hVal' : ∀ c ∈ bs, mask &&& c.1 = c.1 ∧ goal &&& c.1 = c.2.2.2 ∧
        c.2.2.2 ≠ 0 ∧ c.2.2.2 ≠ c.1 := fun c hc => hValid c (List.mem_cons_of_mem _ hc)
    have hAv' : ∀ c ∈ bs, ∀ w ∈ stock, AvailableWord c.1 c.2.1 (w &&& c.1) :=
      fun c hc => hAvail c (List.mem_cons_of_mem _ hc)
    obtain ⟨rms, hrms, hk⟩ := ih hKn' hVal' hAv' hRun
    refine ⟨(rootFlatMask b.1 stock, b.2.2.1) :: rms, ?_, hk⟩
    intro rm hrm
    rcases List.mem_cons.mp hrm with rfl | htl
    · exact ⟨b, List.mem_cons_self, rfl, rfl⟩
    · obtain ⟨c, hc, h1, h2⟩ := hrms rm htl
      exact ⟨c, List.mem_cons_of_mem _ hc, h1, h2⟩

theorem dagRootMasksCloseSound {mask goal fuel token : Nat}
    {stock : List Nat} {bounds : List FBnd} {rmasks : List (Nat × Nat)}
    (hLen : stock.length ≤ 12) (hNd : stock.Nodup)
    (hKnown : Known bounds)
    (hValid : ∀ b ∈ bounds, mask &&& b.1 = b.1 ∧ goal &&& b.1 = b.2.2.2 ∧
      b.2.2.2 ≠ 0 ∧ b.2.2.2 ≠ b.1)
    (hAvail : ∀ b ∈ bounds, ∀ w ∈ stock, AvailableWord b.1 b.2.1 (w &&& b.1))
    (hRms : ∀ rm ∈ rmasks, ∃ b ∈ bounds, rm.1 = rootFlatMask b.1 stock ∧ rm.2 = b.2.2.1)
    (hViable : WordViable mask goal (rootState stock fuel token)) :
    dagRootMasksClose fuel token rmasks = false := by
  induction rmasks with
  | nil => rfl
  | cons rm rms ih =>
    change (Nat.blt (fuel - pop12 (token &&& rm.1)) rm.2 || dagRootMasksClose fuel token rms) = false
    rw [ih (fun x hx => hRms x (List.mem_cons_of_mem _ hx)), Bool.or_false]
    apply Bool.eq_false_iff.mpr
    intro hlt
    have hlt' : fuel - pop12 (token &&& rm.1) < rm.2 := Nat.blt_eq.mp hlt
    obtain ⟨b, hb, hfm, hlo⟩ := hRms rm List.mem_cons_self
    obtain ⟨cm, cstock, lower, cgoal⟩ := b
    dsimp only at hfm hlo
    have hValB := hValid _ hb
    dsimp only at hValB
    obtain ⟨hSub, hGoalEq, hNz, hNf⟩ := hValB
    obtain ⟨cNd, k, t, hkFuel, hLive⟩ := hViable
    change (rootWords stock token).Nodup at cNd
    change k ≤ fuel at hkFuel
    change LiveWord mask goal k t (rootWords stock token).toFinset at hLive
    have hPn : ¬maskedFlat cm goal := by
      unfold maskedFlat; rw [hGoalEq]; exact fun h => h.elim hNz hNf
    obtain ⟨n, hn, hBuild⟩ := maskedBuild hLive cm hSub hPn
    rw [← flatCountCard cm cNd] at hn
    change n + flatCount cm (rootWords stock token) ≤ k at hn
    have hSupply : ∀ w ∈ projectedStock cm (rootWords stock token).toFinset, AvailableWord cm cstock w := by
      intro w hw
      simp only [projectedStock, visibleWords, Finset.mem_insert, Finset.mem_image, List.mem_toFinset] at hw
      rcases hw with rfl | rfl | ⟨v, hv, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact hAvail _ hb v ((rootWordSublist stock token).subset hv)
    obtain ⟨ys, hy, hBuilt, hAvGoal⟩ := buildableWords hBuild hSupply
    rw [hGoalEq] at hAvGoal
    have hEnough : lower ≤ ys.length := hKnown _ hb ys hBuilt hAvGoal
    have hXlt : token &&& rootFlatMask cm stock < 2 ^ stock.length :=
      Nat.lt_of_le_of_lt Nat.and_le_right (rootFlatMask_lt cm stock)
    have hPow : 2 ^ stock.length ≤ 4096 := by
      have : 2 ^ stock.length ≤ 2 ^ 12 := Nat.pow_le_pow_right (by omega) hLen
      omega
    have hPop : pop12 (token &&& rootFlatMask cm stock) = flatCount cm (rootWords stock token) := by
      rw [pop12_eq (by omega), popN_ge hLen hXlt, flatCount_rootWords]
    rw [hfm, hlo, hPop] at hlt'
    omega

def dagCheckRootsFast (mask goal : Nat) (chart : Option FC24)
    (bounds : List FBnd) (witnesses : List (Nat × Nat × Nat))
    (reference : Nat → FSt → Bool) (stock : List Nat) (fuel : Nat) : Bool :=
  forceRootMasks stock bounds fun rmasks =>
    treeBlock 0 (2 ^ stock.length) fun token =>
      dagRootMasksClose fuel token rmasks ||
      (let state := rootState stock fuel token
       !dagAllowedRoot witnesses state.2.1 || dagLocalChildFast2 mask goal chart false state || reference token state)

theorem lowerDagFast {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option FC24}
    {nodeCuts : Nat → List FBnd} {extBits extMask : Nat} {streams : Array Nat}
    {forest : (Nat → Nat × Nat)} {moves : Array FMv}
    {buckets : Nat → List (Nat × Nat × Nat)} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List FBnd} {witnesses : List (Nat × Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal) (proper : properWord mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK mask goal c)
    (hSamp : dagSampleOK mask goal sample = true)
    (autos : DagMovesOK mask goal width moves)
    (stockMasked : ∀ w ∈ stock, Masked mask w) (stockNd : stock.Nodup)
    (hStockLen : stock.length ≤ 12)
    (essential : witnesses.all (essentialB mask goal stock) = true)
    (known : Known bounds)
    (cutsValid : ∀ b ∈ bounds, mask &&& b.1 = b.1 ∧
      goal &&& b.1 = b.2.2.2 ∧ b.2.2.2 ≠ 0 ∧ b.2.2.2 ≠ b.1)
    (cutsAvail : ∀ b ∈ bounds, ∀ w ∈ stock, AvailableWord b.1 b.2.1 (w &&& b.1))
    (hNodeSub : ∀ i, ∀ b ∈ nodeCuts i, b ∈ bounds)
    (rootCheck : dagCheckRootsFast mask goal chart bounds witnesses
      (fun t s => dagRefBucket2 count (dagTrace mask stock fuel forest) moves (buckets 0) t s.1 s.2.1)
      stock fuel = true)
    (nodeCheck : treeBlock 0 count (dagCheckNodeFast mask goal chart nodeCuts extBits extMask streams
      count (dagTrace mask stock fuel forest) moves buckets sample tags) = true) :
    Lower mask stock goal (fuel + 1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k, t, S, hk, live, sub⟩ := extractWordLive stockMasked build hit proper
  have included : S ⊆ stock.toFinset := fun w hw => List.mem_toFinset.mpr (sub w hw)
  obtain ⟨token, tokenBound, eq⟩ := rootToken stock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := rootState stock fuel token
  have eq' : state.2.1.toFinset = S := eq
  have fits : k ≤ fuel := by omega
  have v : WordViable mask goal state := ⟨(rootWordSublist stock token).nodup stockNd, k, t, fits, by rwa [eq']⟩
  unfold dagCheckRootsFast at rootCheck
  obtain ⟨rmasks, hRms, hRootTree⟩ := forceRootMasksElim known cutsValid cutsAvail rootCheck
  have hCutOff := dagRootMasksCloseSound hStockLen stockNd known cutsValid cutsAvail hRms v
  have openRoot := dagLocalChildFast2Open goalMask chartOK v rfl
  have allowed : dagAllowedRoot witnesses state.2.1 = true := by
    apply List.all_eq_true.mpr
    intro entry mem
    apply List.contains_iff_mem.mpr
    rw [← List.mem_toFinset, eq']
    exact essentialRequired (List.all_eq_true.mp essential entry mem) sub live
  have checked := treeBlock_at hRootTree (Nat.zero_le token) (by simpa using tokenBound)
  change (dagRootMasksClose fuel token rmasks ||
    (!dagAllowedRoot witnesses state.2.1 || dagLocalChildFast2 mask goal chart false state ||
    dagRefBucket2 count (dagTrace mask stock fuel forest) moves (buckets 0) token state.1 state.2.1)) = true at checked
  simp only [hCutOff, allowed, openRoot, Bool.not_true, Bool.false_or] at checked
  have finish := dagAllNodesFast maskBounds goalMask chartOK hSamp
    (fun i b hb => known b (hNodeSub i b hb))
    (fun i b hb => cutsValid b (hNodeSub i b hb)) autos nodeCheck
  have still : LiveWord mask goal k t state.2.1.toFinset := by rwa [eq']
  have stateMask : ∀ w ∈ state.2.1, Masked mask w := by
    intro w hw
    exact stockMasked _ ((rootWordSublist stock token).subset hw)
  obtain ⟨i, s, hi, restore, cap, plan⟩ := dagLinkedBucket maskBounds autos stateMask checked still
  exact finish fuel i s hi restore cap k t fits plan

theorem aonCutsValid {m g : Nat} {bs : List FBnd}
    (h : bs.all (fun b => (m &&& b.1 == b.1) && (g &&& b.1 == b.2.2.2) && (b.2.2.2 != 0) && (b.2.2.2 != b.1)) = true) :
    ∀ b ∈ bs, m &&& b.1 = b.1 ∧ g &&& b.1 = b.2.2.2 ∧ b.2.2.2 ≠ 0 ∧ b.2.2.2 ≠ b.1 := by
  intro b hb
  have h1 := List.all_eq_true.mp h b hb
  simp only [Bool.and_eq_true, beq_iff_eq, bne_iff_ne] at h1
  exact ⟨h1.1.1.1, h1.1.1.2, h1.1.2, h1.2⟩

theorem aonCutsAvail {st : List Nat} {bs : List FBnd}
    (h : bs.all (fun b => st.all (fun w => availableB b.1 b.2.1 (w &&& b.1))) = true) :
    ∀ b ∈ bs, ∀ w ∈ st, AvailableWord b.1 b.2.1 (w &&& b.1) := by
  intro b hb w hw
  exact availableB_spec.mp (List.all_eq_true.mp (List.all_eq_true.mp h b hb) w hw)

theorem aonDecodeSub {bs : List FBnd} {packed nodeW entryBits maxK : Nat} :
    ∀ i, ∀ b ∈ decodeCutList bs.toArray packed nodeW entryBits maxK i, b ∈ bs := by
  intro i b hb
  simpa using decodeCutList_mem hb

theorem stockNodupOfCheck {stock : List Nat} (h : (stock.dedup.length == stock.length) = true) : stock.Nodup :=
  List.nodup_iff_length_dedup_eq.mpr (beq_iff_eq.mp h)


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


def rowGoal : (Fin 6 → Bool) → Bool := fun x => (4031551737662470906 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rowWord : BitVec 64 := 0x37f2f2f200fafafa
def rowInputs : List (BitVec 64) :=
  [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,
   0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem rowInputOK :
    hcsCheckPow (fun r => (rowInputs.map fun v => v.getLsbD r) ==
      List.ofFn fun j : Fin 6 => r.testBit j.val) 6 0 = true := by
  decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem rowWordOK :
    hcsCheckPow (fun r => rowWord.getLsbD r ==
      rowGoal (fun j : Fin 6 => r.testBit j.val)) 6 0 = true := by
  decide +kernel

def moveStage0 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xff0000ffff0000ff, 0), (0xff000000ff00, 8)], [(0xff000000ff0000, 8)])
def moveStages : Array (List (Nat × Nat) × List (Nat × Nat)) := #[moveStage0]
theorem aonMovesNil {m g w : Nat} : DagMovesOK m g w #[] := fun _ _ h => by simp at h
theorem aonKnNil : Known [] := fun _ h => False.elim (List.not_mem_nil h)
theorem aonProper {m t : Nat} (h : (!(t == 0) && !(t == m)) = true) : properWord m t := by
  have ⟨h1, h2⟩ := (Bool.and_eq_true _ _).mp h
  exact ⟨fun e => by simp [e] at h1, fun e => by simp [e] at h2⟩
theorem aonShift {w m g om og min : Nat} {st old : List Nat}
    (mv : List (List (Nat × Nat) × List (Nat × Nat))) (o : Lower om old og min)
    (h : dagShiftCheck w m g om og st old mv = true := by decide +kernel) : Lower m st g min :=
  dagShiftLower (width := w) mv o h
theorem aonRen {r om nm src dst min : Nat} {bank roots : List Nat}
    (f : Fin r → Fin r) (o : Lower om bank src min)
    (h : ((relabel f nm == om) && (relabel f dst == src) && roots.all (fun w => availableB om bank (relabel f w))) = true := by decide +kernel) :
    Lower nm roots dst min := by
  have ⟨h1, h3⟩ := (Bool.and_eq_true _ _).mp h
  have ⟨h0, h2⟩ := (Bool.and_eq_true _ _).mp h1
  exact lowerRelabelMasked f o (beq_iff_eq.mp h0) (beq_iff_eq.mp h2) (suppliesOfCheck h3)
theorem aonBase {m t min : Nat} {st : List Nat} (w : List (Nat × Nat × Nat))
    (h : ((!(t == 0) && !(t == m)) && st.all (fun x => x &&& m == x) && w.all (essentialB m t st)) = true := by decide +kernel)
    (hb : min ≤ (w.map witnessWord).toFinset.card - 1 := by decide +kernel) :
    Lower m st t min := by
  have ⟨h1, h3⟩ := (Bool.and_eq_true _ _).mp h
  have ⟨h0, h2⟩ := (Bool.and_eq_true _ _).mp h1
  exact essentialLower (witnesses := w) (aonProper h0) (stockMaskedOfCheck h2) h3 hb
theorem aonLift {m t min cut cg prior : Nat} {st cs : List Nat} (w : List (Nat × Nat × Nat))
    (kn : Lower cut cs cg prior)
    (h : ((!(t == 0) && !(t == m)) && st.all (fun x => x &&& m == x) && w.all (essentialB m t st) && (m &&& cut == cut) && (!((t &&& cut) == 0) && !((t &&& cut) == cut)) && st.all (fun x => availableB cut cs (x &&& cut)) && (t &&& cut == cg)) = true := by decide +kernel)
    (hb : min ≤ prior + (flatSet cut (w.map witnessWord).toFinset).card := by decide +kernel) :
    Lower m st t min := by
  have ⟨h0, hcg⟩ := (Bool.and_eq_true _ _).mp h
  have ⟨h1, h6⟩ := (Bool.and_eq_true _ _).mp h0
  have ⟨h2, h5⟩ := (Bool.and_eq_true _ _).mp h1
  have ⟨h3, h4⟩ := (Bool.and_eq_true _ _).mp h2
  have ⟨h7, h8⟩ := (Bool.and_eq_true _ _).mp h3
  have ⟨h9, h10⟩ := (Bool.and_eq_true _ _).mp h7
  have e : cg = t &&& cut := (beq_iff_eq.mp hcg).symm
  exact essentialLift (witnesses := w) (cut := cut) (aonProper h9) (stockMaskedOfCheck h10) h8 (beq_iff_eq.mp h4) (aonProper h5) (suppliesOfCheck (old := cs) h6) (e ▸ kn) hb
theorem aonDag {m g width fuel count : Nat} {st : List Nat}
    {chart : Option FC24}
    {nodeCuts : Nat → List FBnd}
    {extBits extMask : Nat} {streams : Array Nat}
    {forest : Nat → Nat × Nat} {moves : Array FMv}
    {buckets : Nat → List (Nat × Nat × Nat)} {sample : Nat × Nat}
    {tags : Nat → List (Nat × Nat)}
    {bs : List FBnd} {w : List (Nat × Nat × Nat)}
    (autos : DagMovesOK m g width moves) (kn : Known bs)
    (hSub : ∀ i, ∀ b ∈ nodeCuts i, b ∈ bs)
    (rc : dagCheckRootsFast m g chart bs w (fun t s => dagRefBucket2 count (dagTrace m st fuel forest) moves (buckets 0) t s.1 s.2.1) st fuel = true)
    (nc : treeBlock 0 count (dagCheckNodeFast m g chart nodeCuts extBits extMask streams count (dagTrace m st fuel forest) moves buckets sample tags) = true)
    (h : ((m &&& fullMask width == m) && (g &&& m == g) && (!(g == 0) && !(g == m)) && chartCheck m g chart && dagSampleOK m g sample && st.all (fun x => x &&& m == x) && (st.dedup.length == st.length) && decide (st.length ≤ 12) && w.all (essentialB m g st) && bs.all (fun b => (m &&& b.1 == b.1) && (g &&& b.1 == b.2.2.2) && (b.2.2.2 != 0) && (b.2.2.2 != b.1)) && bs.all (fun b => st.all (fun x => availableB b.1 b.2.1 (x &&& b.1)))) = true := by decide +kernel) :
    Lower m st g (fuel + 1) := by
  have ⟨ha0, hAv⟩ := (Bool.and_eq_true _ _).mp h
  have ⟨h1, h8⟩ := (Bool.and_eq_true _ _).mp ha0
  have ⟨h2, h7⟩ := (Bool.and_eq_true _ _).mp h1
  have ⟨hl0, hLen⟩ := (Bool.and_eq_true _ _).mp h2
  have ⟨h3, h6⟩ := (Bool.and_eq_true _ _).mp hl0
  have ⟨h4, h5⟩ := (Bool.and_eq_true _ _).mp h3
  have ⟨h9, h10⟩ := (Bool.and_eq_true _ _).mp h4
  have ⟨h11, h12⟩ := (Bool.and_eq_true _ _).mp h9
  have ⟨h13, h14⟩ := (Bool.and_eq_true _ _).mp h11
  have ⟨h15, h16⟩ := (Bool.and_eq_true _ _).mp h13
  exact lowerDagFast (beq_iff_eq.mp h15) (beq_iff_eq.mp h16) (aonProper h14) (chartOfCheck h12) h10 autos (stockMaskedOfCheck h5) (stockNodupOfCheck h6) (of_decide_eq_true hLen) h7 kn (aonCutsValid h8) (aonCutsAvail hAv) hSub rc nc
def rbBase := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def rbGoal := 0x37f2f2f200fafafa
def rb0Mask := 0xc0c0c0c0c0c0c0c
abbrev rb0Goal := rbGoal &&& rb0Mask
abbrev rb0StockWords := projectDAGStock rb0Mask rbBase [0,3,4,5]
def rb0Fact := (rb0Mask,rb0StockWords,7,rb0Goal)
def rb0Cuts : List FBnd := []
def rb0Chart : Option FC24 := some ⟨[3,58,11,19,3,3,3,3,3,3,3,3,59,27,2,35,26,42,50,10,18,43,51,34],rfl⟩
def rb0Sample := (0x1d8e8643a150e8343a0d84c360b1180c0403,8)
def rb0Witnesses := unpackWitnesses rb0StockWords [29755,816154,554026,291890]
def rb0Buckets := dagExtractBucket2 0x2880000003b00c4681 0x15890ac404314100408c611258731a318c8cc602010000f 7 3 12 4 1
def rb0Data := decodeNode 4 16 0x92c131a131916204314431813182008100f0
def rb0Tags := dagTraceTags rb0Mask 8 (dagTagBases rb0StockWords 0xf0f8f40f 0xe2dcbc8e 8) 6 rb0Data
def rb0States := dagTrace rb0Mask rb0StockWords 6 rb0Data
def rb0Check := dagCheckNodeFast rb0Mask rb0Goal rb0Chart (fun _ => []) 0 0 #[] 9 rb0States #[] rb0Buckets rb0Sample rb0Tags
set_option maxHeartbeats 0 in
theorem rb0Roots : dagCheckRootsFast rb0Mask rb0Goal rb0Chart rb0Cuts rb0Witnesses (fun t s => dagRefBucket2 9 rb0States #[] (rb0Buckets 0) t s.1 s.2.1) rb0StockWords 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb0Block0 : treeBlock 0 9 rb0Check = true := by decide +kernel
theorem rb0Blocks : treeBlock 0 9 rb0Check = true := rb0Block0
theorem rb0Known : Known rb0Cuts := aonKnNil
set_option maxHeartbeats 0 in
theorem rb0Stock : Lower rb0Mask rb0StockWords rb0Goal 7 := aonDag (aonMovesNil (m:=rb0Mask) (g:=rb0Goal) (w:=64)) rb0Known (fun _ _ h => False.elim (List.not_mem_nil h)) rb0Roots rb0Blocks
def rb1Mask := 0xf000f000f000f00
abbrev rb1Goal := rbGoal &&& rb1Mask
abbrev rb1StockWords := projectDAGStock rb1Mask rbBase [0,1,4,5]
def rb1Fact := (rb1Mask,rb1StockWords,8,rb1Goal)
def rb1Cuts : List FBnd := []
def rb1Chart : Option FC24 := some ⟨[9,56,58,11,41,57,9,9,9,9,9,9,59,40,25,43,8,26,42,24,27,10,59,59],rfl⟩
def rb1Sample := (0x763a150e8343a1d8e43239140e03038158a45429140a4560b0d82c140b0c8241009,15)
def rb1Witnesses := unpackWitnesses rb1StockWords [29755,554026,816154,291387]
def rb1Buckets := dagExtractBucket2 0x112000020200003880000000016600508003201 0xb6304007076202e4b0a3141d88060261403830083e4b4e92c35884c62024c98831510c50200d04020000f 9 4 12 5 1
def rb1Data := decodeNode 5 17 0x39092d0c96058842c40192c518a28c98262a1620281314038a6281008180684020201e0
def rb1Tags := dagTraceTags rb1Mask 15 (dagTagBases rb1StockWords 0xffc1fc0380e0cff 0xd5e1742bc6e4c9a 15) 7 rb1Data
def rb1States := dagTrace rb1Mask rb1StockWords 7 rb1Data
def rb1Check := dagCheckNodeFast rb1Mask rb1Goal rb1Chart (fun _ => []) 0 0 #[] 17 rb1States #[] rb1Buckets rb1Sample rb1Tags
set_option maxHeartbeats 0 in
theorem rb1Roots : dagCheckRootsFast rb1Mask rb1Goal rb1Chart rb1Cuts rb1Witnesses (fun t s => dagRefBucket2 17 rb1States #[] (rb1Buckets 0) t s.1 s.2.1) rb1StockWords 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb1Block0 : treeBlock 0 16 rb1Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb1Block16 : treeBlock 16 1 rb1Check = true := by decide +kernel
theorem rb1Verified : treeBlock 0 17 rb1Check = true := (@treeBlock_merge 0 16 1 rb1Check rb1Block0 rb1Block16)
theorem rb1Blocks : treeBlock 0 17 rb1Check = true := rb1Verified
theorem rb1Known : Known rb1Cuts := aonKnNil
set_option maxHeartbeats 0 in
theorem rb1Stock : Lower rb1Mask rb1StockWords rb1Goal 8 := aonDag (aonMovesNil (m:=rb1Mask) (g:=rb1Goal) (w:=64)) rb1Known (fun _ _ h => False.elim (List.not_mem_nil h)) rb1Roots rb1Blocks
def rb2Mask := 0xf0f00000f0f0000
abbrev rb2Goal := rbGoal &&& rb2Mask
abbrev rb2StockWords := projectDAGStock rb2Mask rbBase [0,1,3,5]
theorem rb2Stock : Lower rb2Mask rb2StockWords rb2Goal 8 := aonShift (w:=64) (moveSchedule moveStages [0]) rb1Stock
def rb3Mask := 0x5500550055005500
abbrev rb3Goal := rbGoal &&& rb3Mask
abbrev rb3StockWords := projectDAGStock rb3Mask rbBase [1,2,4,5]
def rb3Fact := (rb3Mask,rb3StockWords,7,rb3Goal)
def rb3Cuts : List FBnd := []
def rb3Chart : Option FC24 := some ⟨[12,56,58,60,14,44,46,12,12,12,12,12,62,40,28,10,24,42,30,8,26,62,62,62],rfl⟩
def rb3Sample := (0x7c3c0e0f07c3a150e8343a0e030100c,7)
def rb3Witnesses := unpackWitnesses rb3StockWords [291902,554026,817180,30782]
def rb3Buckets := dagExtractBucket2 0xe1 0x72589880804000f 5 2 12 2 1
def rb3Data := decodeNode 3 15 0x92c2c4040208078
def rb3Tags := dagTraceTags rb3Mask 7 (dagTagBases rb3StockWords 0xf9f319c 0xb1db95c 7) 6 rb3Data
def rb3States := dagTrace rb3Mask rb3StockWords 6 rb3Data
def rb3Check := dagCheckNodeFast rb3Mask rb3Goal rb3Chart (fun _ => []) 0 0 #[] 4 rb3States #[] rb3Buckets rb3Sample rb3Tags
set_option maxHeartbeats 0 in
theorem rb3Roots : dagCheckRootsFast rb3Mask rb3Goal rb3Chart rb3Cuts rb3Witnesses (fun t s => dagRefBucket2 4 rb3States #[] (rb3Buckets 0) t s.1 s.2.1) rb3StockWords 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb3Block0 : treeBlock 0 4 rb3Check = true := by decide +kernel
theorem rb3Blocks : treeBlock 0 4 rb3Check = true := rb3Block0
theorem rb3Known : Known rb3Cuts := aonKnNil
set_option maxHeartbeats 0 in
theorem rb3Stock : Lower rb3Mask rb3StockWords rb3Goal 7 := aonDag (aonMovesNil (m:=rb3Mask) (g:=rb3Goal) (w:=64)) rb3Known (fun _ _ h => False.elim (List.not_mem_nil h)) rb3Roots rb3Blocks
def rb4Mask := 0x5555000055550000
abbrev rb4Goal := rbGoal &&& rb4Mask
abbrev rb4StockWords := projectDAGStock rb4Mask rbBase [1,2,3,5]
theorem rb4Stock : Lower rb4Mask rb4StockWords rb4Goal 7 := aonShift (w:=64) (moveSchedule moveStages [0]) rb3Stock
def rb5Mask := 0x5555555500000000
abbrev rb5Goal := rbGoal &&& rb5Mask
abbrev rb5StockWords := projectDAGStock rb5Mask rbBase [1,2,3,4]
def rb5Fact := (rb5Mask,rb5StockWords,6,rb5Goal)
def rb5Cuts : List FBnd := []
def rb5Chart : Option FC24 := some ⟨[36,56,54,58,46,60,38,44,52,36,36,36,62,40,48,34,42,50,32,62,62,62,62,62],rfl⟩
def rb5Sample := (0x7c3c1f0e86038140e07c361f0b84024,7)
def rb5Witnesses := unpackWitnesses rb5StockWords [291902,816170,554034,30782]
def rb5Buckets := dagExtractBucket2 0x19 0x1c4800f 3 1 11 1 1
def rb5Data := decodeNode 2 13 0x312203c
def rb5Tags := dagTraceTags rb5Mask 7 (dagTagBases rb5StockWords 0xf9ea3a6 0xedbb366 7) 5 rb5Data
def rb5States := dagTrace rb5Mask rb5StockWords 5 rb5Data
def rb5Check := dagCheckNodeFast rb5Mask rb5Goal rb5Chart (fun _ => []) 0 0 #[] 2 rb5States #[] rb5Buckets rb5Sample rb5Tags
set_option maxHeartbeats 0 in
theorem rb5Roots : dagCheckRootsFast rb5Mask rb5Goal rb5Chart rb5Cuts rb5Witnesses (fun t s => dagRefBucket2 2 rb5States #[] (rb5Buckets 0) t s.1 s.2.1) rb5StockWords 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb5Block0 : treeBlock 0 2 rb5Check = true := by decide +kernel
theorem rb5Blocks : treeBlock 0 2 rb5Check = true := rb5Block0
theorem rb5Known : Known rb5Cuts := aonKnNil
set_option maxHeartbeats 0 in
theorem rb5Stock : Lower rb5Mask rb5StockWords rb5Goal 6 := aonDag (aonMovesNil (m:=rb5Mask) (g:=rb5Goal) (w:=64)) rb5Known (fun _ _ h => False.elim (List.not_mem_nil h)) rb5Roots rb5Blocks
def rb6Mask := 0xf0f0f0f0f0f0f0f
abbrev rb6Goal := rbGoal &&& rb6Mask
abbrev rb6StockWords := projectDAGStock rb6Mask rbBase [0,1,3,4,5]
def rb6Fact := (rb6Mask,rb6StockWords,9,rb6Goal)
def rb6Witnesses := unpackWitnesses rb6StockWords [29755,1078298,816170,554034,291387]
theorem rb6Stock : Lower rb6Mask rb6StockWords rb6Goal 9 := aonLift rb6Witnesses rb2Stock
def rb7Mask := 0x5555555555555555
abbrev rb7Goal := rbGoal &&& rb7Mask
abbrev rb7StockWords := projectDAGStock rb7Mask rbBase [1,2,3,4,5]
def rb7Fact := (rb7Mask,rb7StockWords,8,rb7Goal)
def rb7Witnesses := unpackWitnesses rb7StockWords [291902,816170,554034,1079324,30782]
theorem rb7Stock : Lower rb7Mask rb7StockWords rb7Goal 8 := aonLift rb7Witnesses rb4Stock
def rb8Mask := 0xaaaaaaaaaaaaaaaa
abbrev rb8Goal := rbGoal &&& rb8Mask
abbrev rb8StockWords := projectDAGStock rb8Mask rbBase [1,2,3,4,5]
def rb8Fact := (rb8Mask,rb8StockWords,8,rb8Goal)
def rb8Cuts : List FBnd := []
def rb8Chart : Option FC24 := some ⟨[1,57,11,55,19,47,61,33,7,13,21,15,63,35,25,29,31,43,51,27,59,63,63,63],rfl⟩
def rb8Sample := (0x1f8f43a3d1f8dc66371f8bc562f1188432110c8244603,10)
def rb8Witnesses := unpackWitnesses rb8StockWords [1079837,810559,552511,31295,290355]
def rb8Buckets := dagExtractBucket2 0x159 0x1620389001f 3 1 11 2 1
def rb8Data := decodeNode 2 13 0x620b12207c
def rb8Tags := dagTraceTags rb8Mask 10 (dagTagBases rb8StockWords 0x3f8f1332fc0f1 0x2f9f9bb6e82f9 10) 7 rb8Data
def rb8States := dagTrace rb8Mask rb8StockWords 7 rb8Data
def rb8Check := dagCheckNodeFast rb8Mask rb8Goal rb8Chart (fun _ => []) 0 0 #[] 3 rb8States #[] rb8Buckets rb8Sample rb8Tags
set_option maxHeartbeats 0 in
theorem rb8Roots : dagCheckRootsFast rb8Mask rb8Goal rb8Chart rb8Cuts rb8Witnesses (fun t s => dagRefBucket2 3 rb8States #[] (rb8Buckets 0) t s.1 s.2.1) rb8StockWords 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb8Block0 : treeBlock 0 3 rb8Check = true := by decide +kernel
theorem rb8Blocks : treeBlock 0 3 rb8Check = true := rb8Block0
theorem rb8Known : Known rb8Cuts := aonKnNil
set_option maxHeartbeats 0 in
theorem rb8Stock : Lower rb8Mask rb8StockWords rb8Goal 8 := aonDag (aonMovesNil (m:=rb8Mask) (g:=rb8Goal) (w:=64)) rb8Known (fun _ _ h => False.elim (List.not_mem_nil h)) rb8Roots rb8Blocks
def rb9Mask := 0xcccccccccccccccc
abbrev rb9Goal := rbGoal &&& rb9Mask
abbrev rb9StockWords := projectDAGStock rb9Mask rbBase [0,2,3,4,5]
def rb9Fact := (rb9Mask,rb9StockWords,9,rb9Goal)
def rb9Cuts : List FBnd := [rb0Fact]
def rb9NodeCuts := decodeCutList rb9Cuts.toArray 0x555555555555 2 2 1
def rb9Streams : Array Nat := #[0x3fffc01ffe3,0x3ffffffc01ffe0,0x3ff01fe0,0x60,0x3fc07f8ffff3c,0x18de,0x18f,0x19f8,0xf01fe3,0xc1e3f3c,0x18,0x7e1efcf,0x30f1fe3c,0x3f1efcf,0x3ffffc007fff8f,0xff0f7e,0xf1efc,0x3ffffc007fff8f,0xff0f7e,0xf1efc,0x3fc07f8ffff3c,0x19f8,0x3fc0ff1ffe3c,0xffff1effcf]
def rb9Chart : Option FC24 := some ⟨[3,6,58,54,47,11,19,14,55,22,46,15,63,2,35,26,42,50,62,59,31,30,10,18],rfl⟩
def rb9Sample := (0x7c3a1d8e8643a150e8343a1f8dc66371f8bc3e170f83c04061180c0403,13)
def rb9Witnesses := unpackWitnesses rb9StockWords [29755,1078298,291902,816170,554034]
def rb9Buckets := dagExtractBucket2 0x2117140068800001820000058800544000013239400000d12c8002849106001 0x364c15c384e4c90931324c0792c570e0592c4f0e12620430e0f6202a4b0a92c0cc50d92d324b0b621258802008180407c38164b03620098917c395b0e1492c45898e62521890462004020001f 10 4 12 5 1
def rb9Data := decodeNode 5 17 0xc390e1c070e2b2581c389310498983870f6207b12864b5325896214c96298812c481c3828081a4b0ac4016201b1208020203e0
def rb9Tags := dagTraceTags rb9Mask 13 (dagTagBases rb9StockWords 0x1fe0fe87ca01f80fb 0x1ee2efc6ee21708fa 13) 8 rb9Data
def rb9States := dagTrace rb9Mask rb9StockWords 8 rb9Data
def rb9Check := dagCheckNodeFast rb9Mask rb9Goal rb9Chart rb9NodeCuts 0 0 rb9Streams 24 rb9States #[] rb9Buckets rb9Sample rb9Tags
set_option maxHeartbeats 0 in
theorem rb9Roots : dagCheckRootsFast rb9Mask rb9Goal rb9Chart rb9Cuts rb9Witnesses (fun t s => dagRefBucket2 24 rb9States #[] (rb9Buckets 0) t s.1 s.2.1) rb9StockWords 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block0 : treeBlock 0 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block16 : treeBlock 16 8 rb9Check = true := by decide +kernel
theorem rb9Verified : treeBlock 0 24 rb9Check = true := (@treeBlock_merge 0 16 8 rb9Check rb9Block0 rb9Block16)
theorem rb9Blocks : treeBlock 0 24 rb9Check = true := rb9Verified
theorem rb9Known : Known rb9Cuts := extendKnown (aonKnNil) rb0Stock
set_option maxHeartbeats 0 in
theorem rb9Stock : Lower rb9Mask rb9StockWords rb9Goal 9 := aonDag (aonMovesNil (m:=rb9Mask) (g:=rb9Goal) (w:=64)) rb9Known aonDecodeSub rb9Roots rb9Blocks
def rb10Mask := 0xff00ff00ff00ff00
abbrev rb10Goal := rbGoal &&& rb10Mask
abbrev rb10StockWords := projectDAGStock rb10Mask rbBase [0,1,2,4,5]
def rb10Fact := (rb10Mask,rb10StockWords,10,rb10Goal)
def rb10Cuts : List FBnd := [rb1Fact,rb3Fact]
def rb10NodeCuts := decodeCutList rb10Cuts.toArray 0x99991999999999999919199911199191999999919999119969996999999969 4 2 2
def rb10Streams : Array Nat := #[0x285,0x1feaabfeb800,0x3ffc05507fe29,0x7ffe079eaa14,0x3c3f3d429e7a9,0x3c3cf50a79fa9,0x1ffe07fff87ffe7aaa555,0x7fffff801ffffe7aaaa555,0xfff03f53d4855,0x3fcafff90c,0x6f2,0x3d703ff3d4855,0x7fffff801ffffe7aaa955,0x7ffaaa8f5f020,0x781ba1ff34,0xff01ba1fcdf,0x31e,0x33de,0x78687f34f37c,0x1f8d7fbcdf,0x1e1a1fcd3cdfc,0x7e35fef37f,0x3cff,0x1fe07fff86e8f57ffff0f5,0x6f1bf9bfe,0x6f1bf9bfe,0xfff03ffc7ff87ba35f57,0x3dfb3ff9fa,0x7fffff801ffe7efae8d7,0x1ff8fd7fe,0x1bde,0x3fc0fde7ee8d7,0x1bde,0x7e079ba35,0x7fe06e87ff34,0xccf,0x33f6,0x1e7e,0xfde37ffcd,0x1e07a35ff3f4,0x3fc7faffcfd,0x1bdfe,0x1e07ff9ee8d7,0x1bdfe,0x1e1e7e8d7fcff4,0x7ffe07ffe1ffe1ee8f5f57,0x3f7bcdbff9fa,0x3fffffc007fe7faee8d7,0x1879a35f3f4,0x1e35cfd0ff7c,0x7f807fe7ba8d7ff0fff5,0xf0ffdd7fe,0x3fd67effe,0xfffc007ffff9faefa8d7,0xff3f5ff9fa,0x1ffff801ffffe7faee8d7,0xf7f81ff9ee8d7,0x1f9e,0x79a35f3f4,0xf0f3d1afe34,0x7ff807ffe7eba35ffc3fff5,0x3fc07fe7ee8d7]
def rb10Chart : Option FC24 := some ⟨[9,12,56,58,11,61,46,57,15,60,14,41,63,40,28,43,62,59,8,29,26,24,42,10],rfl⟩
def rb10Sample := (0x7e3d1f0f43a3d1f0f03a3c0e0f07c3a1d8e8563a150e8343a1d8e456390d8e43239140e07e2f158bc3c2e140b05629140a43c0e0e834100c1582c140b0c8241009,29)
def rb10Witnesses := unpackWitnesses rb10StockWords [29755,816170,1079837,554046,293439]
def rb10Buckets := dagExtractBucket2 0xb03ae1a26000a019e19c19630009418860007e50000007c10000007630007417210000000000006c35e70005a20005815420005210000004e20004a20000004810000004423860003613410003210002c3000000000000000244031001 0xb18f0ab103d01c22c40d30e58e1c1962128c4014c51d80eb931470678ad8f19e1c3692c54678a58f1a7a233c3e50c7c758d49b1009335638709d8c8c3109262008628b8c514e1c2b92c4a628a70f1231025931492588c0c5661c2a9315125a9e4b1318aa231406010830e0f4961ec3c3f878764b0d98a19f443187044cf0b0081033223870424b0ae1c94c382725a4a4b0118a0f0321a6782a4b0561e0bc3c1325820cc02e1c0492c0666408c51e61cbac386f26ed64cd9496b092c5e66eb4ccd09991c32b3464e5cc54718a0c0370e0561804c08040001f 12 5 12 6 1
def rb10Data := decodeNode 6 18 0x1cf70e4101def0e01314e4cf38937064b3693307d133c3ece4b41c38c64b0133704c52e333070e2292cae4c62c3ca64b6292c88c5629318e4b230318cc522332070e20c3c770f1e92c74cac13146cc9c1f44630e18315040416c393f0e0f92d3e4b0fc38424b100323cc50133c340dc1c3c230f0a92c20cc0802b0404c1c380a4b0233208c5020080407c0
def rb10Tags := dagTraceTags rb10Mask 29 (dagTagBases rb10StockWords 0x1fffff80ffff0007e0079c00f83899c03d9af 0x1a7b3b88ff36a317f0051834ff3a99533d92a 29) 9 rb10Data
def rb10States := dagTrace rb10Mask rb10StockWords 9 rb10Data
def rb10Check := dagCheckNodeFast rb10Mask rb10Goal rb10Chart rb10NodeCuts 0 0 rb10Streams 62 rb10States #[] rb10Buckets rb10Sample rb10Tags
set_option maxHeartbeats 0 in
theorem rb10Roots : dagCheckRootsFast rb10Mask rb10Goal rb10Chart rb10Cuts rb10Witnesses (fun t s => dagRefBucket2 62 rb10States #[] (rb10Buckets 0) t s.1 s.2.1) rb10StockWords 9 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb10Block0 : treeBlock 0 16 rb10Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb10Block16 : treeBlock 16 16 rb10Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb10Block32 : treeBlock 32 16 rb10Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb10Block48 : treeBlock 48 14 rb10Check = true := by decide +kernel
theorem rb10Verified : treeBlock 0 62 rb10Check = true := (@treeBlock_merge 0 32 30 rb10Check (@treeBlock_merge 0 16 16 rb10Check rb10Block0 rb10Block16) (@treeBlock_merge 32 16 14 rb10Check rb10Block32 rb10Block48))
theorem rb10Blocks : treeBlock 0 62 rb10Check = true := rb10Verified
theorem rb10Known : Known rb10Cuts := extendKnown (extendKnown (aonKnNil) rb3Stock) rb1Stock
set_option maxHeartbeats 0 in
theorem rb10Stock : Lower rb10Mask rb10StockWords rb10Goal 10 := aonDag (aonMovesNil (m:=rb10Mask) (g:=rb10Goal) (w:=64)) rb10Known aonDecodeSub rb10Roots rb10Blocks
def rb11Mask := 0xffff0000ffff0000
abbrev rb11Goal := rbGoal &&& rb11Mask
abbrev rb11StockWords := projectDAGStock rb11Mask rbBase [0,1,2,3,5]
def rb11Fact := (rb11Mask,rb11StockWords,10,rb11Goal)
theorem rb11Stock : Lower rb11Mask rb11StockWords rb11Goal 10 := aonShift (w:=64) (moveSchedule moveStages [0]) rb10Stock
def rb12Mask := 0xffffffff00000000
abbrev rb12Goal := rbGoal &&& rb12Mask
abbrev rb12StockWords := projectDAGStock rb12Mask rbBase [0,1,2,3,4]
def rb12Fact := (rb12Mask,rb12StockWords,9,rb12Goal)
def rb12Cuts : List FBnd := [rb5Fact]
def rb12NodeCuts := decodeCutList rb12Cuts.toArray 0x15555555554551555 2 2 1
def rb12Streams : Array Nat := #[0x1fffffffb6c,0x7fffffffff800,0x1ff8,0x78,0x3ff6,0xf6,0x1ffffe00,0,0x1fffe,0x1ffe,0x7ffe6,0x7fe6,0,0xfffffdb3fff6,0x3fde,0x7ffb3ff6,0x1fb,0x3ffdfe,0x3ffdfe,0x3fde,0xffffffdfffe,0x3fffdffe,0x3fffffff6cfffde,0x7ffecffde,0x7fffffeffff6,0x1fffefff6,0x3fffffdecfffff6,0x3fff6c,0xfffd9ffef,0x3fff7ffe,0x3fffffffffff37b3,0x3fffffffffff37b3,0x3fffffdecfffff6]
def rb12Chart : Option FC24 := some ⟨[33,36,56,58,54,47,57,38,46,53,41,49,63,40,48,62,59,35,32,43,51,34,42,50],rfl⟩
def rb12Sample := (0x7e3d1f0f07c3a1d8e8643a150e86038140e07e37198dc7e2f158bc4024118844021,15)
def rb12Witnesses := unpackWitnesses rb12StockWords [29755,293439,554046,1078314,816178]
def rb12Buckets := dagExtractBucket2 0xdc761d4400d06c8ac6a1a0a7194800904000000000213001a7608005c4005853344800404003c4c306c01 0x26c4048c50898a106203b25a724b0cb10976202a62a3cc50600f060081cc402cca0ce1e0a3280a6285e4c0218a15c3c2125824c78198a13c3825264464c47c980e92c1063c08c50598a0900817260264c064980a3141001015880198a05930072601a4c0231002314418707e4c8f4989b9303525861884b310143151a6281c07808040001f 10 4 12 6 1
def rb12Data := decodeNode 6 18 0x30e01932064c4192d724b1c930064b01c3c6588419305d8801c3c54c541c383a4c8e9313a4b109303a4b0e314064c089302cc50893024020801e064c029301588029300cc5020080407c0
def rb12Tags := dagTraceTags rb12Mask 15 (dagTagBases rb12StockWords 0x7fe0ff3181f0f3c407b 0x7d70f5b1c143f3d487a 15) 8 rb12Data
def rb12States := dagTrace rb12Mask rb12StockWords 8 rb12Data
def rb12Check := dagCheckNodeFast rb12Mask rb12Goal rb12Chart rb12NodeCuts 0 0 rb12Streams 33 rb12States #[] rb12Buckets rb12Sample rb12Tags
set_option maxHeartbeats 0 in
theorem rb12Roots : dagCheckRootsFast rb12Mask rb12Goal rb12Chart rb12Cuts rb12Witnesses (fun t s => dagRefBucket2 33 rb12States #[] (rb12Buckets 0) t s.1 s.2.1) rb12StockWords 8 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb12Block0 : treeBlock 0 16 rb12Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb12Block16 : treeBlock 16 16 rb12Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb12Block32 : treeBlock 32 1 rb12Check = true := by decide +kernel
theorem rb12Verified : treeBlock 0 33 rb12Check = true := (@treeBlock_merge 0 16 17 rb12Check rb12Block0 (@treeBlock_merge 16 16 1 rb12Check rb12Block16 rb12Block32))
theorem rb12Blocks : treeBlock 0 33 rb12Check = true := rb12Verified
theorem rb12Known : Known rb12Cuts := extendKnown (aonKnNil) rb5Stock
set_option maxHeartbeats 0 in
theorem rb12Stock : Lower rb12Mask rb12StockWords rb12Goal 9 := aonDag (aonMovesNil (m:=rb12Mask) (g:=rb12Goal) (w:=64)) rb12Known aonDecodeSub rb12Roots rb12Blocks
def rb13Mask := 0xffffffffffffffff
abbrev rb13Goal := rbGoal &&& rb13Mask
abbrev rb13StockWords := projectDAGStock rb13Mask rbBase [0,1,2,3,4,5]
def rb13Cuts : List FBnd := [rb10Fact,rb11Fact,rb6Fact,rb9Fact,rb12Fact,rb7Fact,rb8Fact,rb0Fact]
def rb13NodeCuts := decodeCutList rb13Cuts.toArray 0x432150000143500076435000000650007643500076453000764350007643500437685000764530007643500000065000764350007643500076543000765430007653400076354000765340006543700073546000765430000043500076435000765430007653400005437000053460000154300076435000764350007638500076453000765430007654300076453000764530000007300076543000076580000765800076543000763540007653400076534000076580007653400076354000763540000006400076534000764580000435700004375000654370000004700000037000004370006543700065437000063570006437500000007000000570006543700065437000053740000035700064537000645370000000700064537000005370000543700003456000735460007534600000076000543760000546300000465000735460007354600073546000000670000054700000546000053460000054300045321000004530007645300076543000004530000054300007658000004730000057300005437000035860000154300058213000063540000063400006354000763540007635400073645000076350007634500076345000763450007635400076354000763540000765800765218000076580076521800076534876352140000653400076354000078650007635407653214763852140007643500000435000000430007643500000435000076350000003500000543000000430000054300007653000076530000763500000001000000010000005300076435000764350000005400007635000076350000053700000057000063570000007500000357000003570000005600000356000000350000004300000053000000530003852100007653764385210000763400076435000000010007634500075364000764350007654307658213876435210000014300000045000764350000043500000043000764530000057400000457000043570000056400000456000000050000004500000465000764350000000100000045000005470007634500000435000004350000043500085321000765380765328100004357000000470000472100435217000043560000046500064521004352160004352100000357000643570643521708435217000003560007534607534216008532160000352100048521000004850007634500076354000763450007634500076534000004850007634500007658000003470000054600000534000076580000765800007658000003470000004700006347000045870000754600000046000005640000354600001534000052180000005800000058000000580000521800058214000000560000743600000756000034560000345600000657000437650000786500000065000003650007436500003456000038560008521600000456000034560048521600000063000000000000065300000000000005370000465300000653000003650003652100065213074521630034215600453217000045370000063700064357000000670000547300065437000054370000037500000000000054370006547300000637000065470005476300005437000037850638521700000000000004370000000000006537000000370000000000000000000067530000000600000657000005370000000000000000000000000000000000000063000000060000435700000375004753210038521700385217000005780005721800075213000007530000657300000573000000730000005700000573000005730000037500073521000753210000074300004573004573210053821700000078000005780005217800045673083271560058213700745321000074350000743500006745000074530000745300000635000074350000000000005473000075430000745300007543000003750000000000005473000054730000074500000035000007450000065300067538000037580000005300000035000000370000753800000547000000750000000000000007000005470000000800000754000007540000675400000758000007580000754300003785008572130045732100004753000054730000547300000073000005470000547306542173000037580000753800753218003752180000045300000473000004530000000000000053000007530000075300000037000000000000000300000573000000010000003700000001000000530000000700000000000000000000005700000075000007530000057300857321000057430057832100000043000004350000000000000000000000000000000000000001000000000000000000000000000000000000004500004735000057430057432100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000037500837521000005380005321800738521007385210000357800357218000735210000073500000873000005730000057300000073000000370000005700000573000005730000037500037521000753210000074300004573008573210058372100075218000007580000075800000758000000680000000800000754000007580000057800057218000752180058721300354216000035460000534600005346000003460000753600003467000537640000006400000346000000640007536400075364000053460000056800052168000003560007534608574216007582160003576803527168000035680735621803582146043752160004375600054376000005760005437600054376000537860536821700000576000037560000547600542176083752160000047600053746000007680002187607854216054327160764352100076435000764350006754300076435006175430006754300076534001675430074532100067453000765430006754300067543005743210007635407653421000047630000763500007635000076530876532100000045000476350746352100763521000685210007468500076534000765340000675800075218076534210046532100004653000054630000546300000653008653210000056800056218005432610543762100054321 32 4 8
def rb13Streams : Array Nat := #[0x1eaa0879d43ad459d6f50eb,0x1755045dea3e6a4df33aceb3aceb3ace,0x26739ce070aaaab59ce2d6f19ce2ad6f,0x78ce739d54eaad673a800000b,0x719c631aa80000,0x16b554085ad43cce750e751ef39c63,0xaa318d4e70018ce7063,0x2d631aa801c671a87,0x2c6a01c6350e358d438c,0x18ce7016339c58d5454,0x1442873a873a8f79cf31a8b59ceb5acf,0x1eaa087ad45beea4d639ce750e739d3,0x2c6739ceaa7556f39d4000000,0x234631a759c00000,0x39c633a353bd6f5a000,0x38cea33bd634001c6356f0,0xc63519de71a2d53a000,0xa21458d478d628b5bd628739ce739c,0xe75540839d45a8358ce751eb7cc7,0x39d55020e7516339d478d61cf3506b7dc,0x18c1a8c3ace341e318d3ac,0x3188,0xb5aaa042831ad6a3e6b9cea1ce739c,0x5518c6318c6a759d6000,0x306a318d18759d3ac,0x8c68c38d3ac034633ac,0x18c631860c6318d6318634e9d193a,0x7bd55021eb516339ceaa0739d673aa80c6b58c6f7a931ace73de73bdc7,0xaa318d46738c01838318c6319ce31aadeb19c3d6b7bc,0x26aa0858d45cdea2de39cea1ce739cf,0x1ce3468d3adeb56000,0x38d18d19d6ac001c68deb0,0x19c634635bc071a35bc,0xc6719c6f59d60015550,0xa21478d47cc50e739ce28b5ad6b39c,0xe738549d6f5bcad73,0x1c6718c6746a30600738c631a8c677adeb1a16b7bc,0x38ce718c6338c6300463518d184675bdeb5bd60ac,0x39c4693ae656b1c63239adef,0x4674e358d3bc1a71ade000,0x719ce319c318463518d233adef5ade32b58e718c6314637bd6b,0xc63181a31aa30338ce718ce9c616f5adef58d3bc,0x18d4e33a75bd69de000,0x14428b51eb7a935bee3a8739ce739d3,0xbad6b5aaad5bbd6b57cc6b5acdf31c1c1c1c1c0707070707,0xf19ce73aa9d57cce7599e0e11705c1c226b5ace755acb02c,0x37bd6b49124e8723a,0x319d3a9d3800,0x78de31bd635ac7070701c1c1d555204,0x31a449d122,0xb59ce739d553aab59ceb319cea398cb070878785960e1170f,0x135aceb39c6924492f7a2,0x2c631a489273a2,0xaa31a8d6b18c6358c83838381070707,0x718d24493a2,0x1719ce73aa9d558c673aac3c1c21e783842c5cce755ac3cb0,0xf1bc631a31a34707080e0e0ead5a901c,0x3de379c673ac6b1aceb2108408421,0x1ef39c6b1aceb21081085e319d63204,0x31a44a23a2,0x6f18ce31ac63490910925e319d632805,0x31ad6378deb78c7070701c1c1d555204,0xe753aa73acc673ade7718e10f0f01c21e1e73aad6b5acb02c,0x26b5ad6739ceb39cf37ade77bd556a75ba80109858380,0x3c6739ceaa755ef18ce739d546300030e226b80b5ad6b580016b,0x38ce318ce718c6318c63018060c2cb0151a0005,0x131bdef79ce73bce73ad6b5ad6b580018f0e161719aaf54ea05,0xb1ac6319ce739ce7018060c1c1e2b546a05,0x3de739ce7554eabd675ab58ce73aa35ac6006b0e60f03840d6b3e6f0,0x59ce9d4634c390c5acedde7bcb,0x46318c65830c519c3c,0x5518c6a339c6318c6738c0c183020303090,0x3c6b5ad6739ceb39ce0c58715542af556a9d540000,0x38ce318c183151a153aa3550000,0xb58d6719ceaaa750082c00,0x2c6b58c6318d631ace319ce339c60c0cf060502a345,0x358c68ce3186781aa2,0x318c34,0xc18ce339c6a351aa8060,0x318c34,0x1e339ce73bc637ace738d6b18307062c54a8d5,0x30318b3a349c6,0x1c6718c6746a338c6351818306003030658,0xd18c60c30d4e0,0x58d6738d46a75031058182c633aa030,0x1ac6338c68d19d18345860316319d540318,0x18c6b58d46ab50c1880c0c0e739d5070,0x73a9d539d66339ceaad735ac03160708181ceaf7ad6b0f3c,0x4ce739d54eaad675ab003de77ab0f,0xb39ce7553aab19ceaf000000,0x1e339ce7553aa00000b5ace751658,0xe338c630180015448,0x28d19c6700000,0x468c6346346718ce319c6000,0x31863006,0x618c0c4,0x468ce30000467180,0x346718c3002338c0,0xc6719c6180015488,0x1cea754e7578c000039d56b2c58,0x9aa820e739ce739d6f5af3deb98d45bd63,0xf1aa8216b516b39cea1cef18d45ce6719cb,0xe338c6aaa80c1c6318d5618,0x6706a30c,0xb5aaa042d6a3de739d439d439ce3,0x1d48b3bce358c6,0x318d433868c6,0x1ce738c6355540606303,0x39c6aaa8038c6303,0x468c631a318002318c6318c63,0x31a0631a86,0xc618d,0x38d540718c0ce351818c,0x19c6aa8606318671a8c063,0x18c183186a1d,0x6339ce73a354635463000,0x14428f7a8b5a8b5ac6350e739ce739cf,0x1e339ce7553aab5ad6b5ad60003070804c7bc6339ce7550063,0x1c6718c6aaa80c0181802c39c6318c630063,0x39d55020e7526759d596b7a931bd6f,0x73aaa041cea4ce73a8b79d6b52637acb,0xf39d3a8c0d60e8d,0xe318c0c6818d,0x3a90e9677cc6b,0x6470d,0,0,0,0,0,0,0,0,0,0,0,0x9a90e75ac63bde,0x58c619461ce,0x30e70aa2c6338d4,0xc6318c646,0,0,0,0,0x18c6,0,0,0,0,0x3238c62,0xc6318c346,0x9a90673a8f19ce73ad6b51e338c6b,0xb18c6186338c1518ce30c6,0x3deaa810739d439d439ce35ad439d6b5ad3,0x739ce318c060630355154,0x55539c00c6718,0x318c18c463468c6318c68c63,0xa318,0,0,0x30,0xa30c6318d06,0x6318c6,0x1a8c30c318c630c63,0x6318c6,0x1ce31aa738618628c6,0,0,0x3031a0d,0xaa7180e3181aa71818c,0x2a338c61818c61aa9c063,0x31a,0,0x4631c61a86,0x31a3468c30606318ce346303,0x8c630c61a8e,0x16b39ce73aaa7556b39d5e3000070818261ce73aabde31803,0x73a75182390c2c1ceb318631e,0x318c30861840c6b18630e,0xaa318d4e338c06001818160c6319ce31803,0x26b5ad6739ceb39ce0078d6b39c3d555baaa,0x16b18038ce30755154,0x719c6318ce31a31a31a346000,0x18c318d42,0x58c0718c1c6a2a8b1838d4,0xd630c0ce30d4a58c0e35,0x18c30b1858ce70e739c52554,0x510a1cea1ce798d439d6b5ac50ef3bdef5acb,0xf79ce739d553aab5ad6b5ad6b39ce75518c0001ef79ceab5ae7318c6263,0xc630739ce718c6318c163405611a73a8c6355a3,0x1ce75ac02a1,0x11a318d19c67180c0300c0518ce718c183,0xc30c30611871806,0x468c63463031a338ce359c60c00c,0x1463468ce338ce186186,0x8d18c68ce338c1806231838c63,0x30c6186186,0xe338c6300e31a34611a3,0x63063186,0,0x6a81a3,0xe338c6300718c0c68c68c231a3,0xe71a9c6b18d618630c71858c35,0x634630c31a,0x6318c318c6346,0x6318c60ca,0x635a319c6318c318d1838c3,0x1ce3538d631ac618c30c638c616378635,0x6318c38ca,0x180306718ce338c0d18d1a31a3,0xc6318631868c6,0x18ce319c6338d18d1a31a3000,0x16358c6355556b18c6030301c671aa738c60e3,0x3550c4358d5181c6,0,0xd5400ce319c34e3,0x39c6b02346138d6308c,0xb18718c1c6b1838c52554,0x39ce338d6b18d60046a31a309ce31ad6301463,0xc34686230d635038d,0,0x1ac6306a86718d1862,0x18ce30c6346,0xb18c60e3186b181c6aaa,0x5546351ac6b58c6b18060c0a8ce339c6338c60e3,0x18c030671ace319c6118d1a31a3,0xc63068634618b1aa9c6,0x1635aa9c671aa7000,0x14429350e751e339cef516b3aceb5ac7,0x135ad6b39ce759ce70160e2aaaaf1bd6f382af0160e40,0x155ef7a9ce779ce75ab5ad6b5ad57bce79cd57bce75ad739cee33c1c2170,0xb5ad6318d4aa80c2d6b78d50f19c67380ef39ce7,0x1e35ad6b39ce759ce7546aad53a80151aab54e1400000,0x38ce31aa3546a030a8d518500000,0x1a34462004646,0x26739ceaa755eb3ad5adf319ceaf58c000,0x1e355041cea1ceb5a81d6b78c6a1ce75ccb,0xe338c6061550a718c630ac,0xc38d06,0xb5aaa041cea1cea1ce35ad40e739def,0x7522cf38c6,0x6318ce90c6,0x1ce738c63030318355405,0x39c601c6318355405,0x234631a31a318c6318c6000,0x30c6906,0x38c0e31835014e3031a8c,0x338c606318d544e3018d46b,0x630c0c60c6739c039d4554,0xe753aa01cea0c673a80f79cea2d6b5acf,0x78ce739d54ea8001838407bc6339ce755018d6b5ad6b00b016b,0xe338c63030060601ce318c63180c6aa80405,0x16b39ce73aaa754b2c1c22deb3bd7be673a80e6f98c2c1c2f780c,0x2ce74ea58e4b9963978f783186f,0x16a439d68f98cef,0xc6386435,0x8c89c8671583186,0x6,0x2,0,0,0,0,0x39ce71838155518c06a8c1c0c80c,0x28c631a31c60c3190c186,0xc3,0x518d461960c67380e7,0,0,0x1863460,0xc619c34b,0,0xc1863467063430d06,0,0x5ace739ceaa9d539ce75518d6b59ceabbad6f9ad6b39d5ef18c6f7bc600000,0x318c6318c630b1a0ac23518c6a8c0e738029ce7,0x16b005554e338c1538040,0x1e378c6339ce71ce030b18d6339ce1635ea22b55,0x38ce318c6718c1832c18468c68c0d1818180c0c,0x634631c30c61860ca06,0xb1ac631ad6318c0c0cf038ce339c630e35540055,0x186a3058c54e306,0,0x600ce319c31aa9,0x2c6062aa718c06a9c0c80c58c0d538c0c,0x358606191aa71834618186832c6035538c06f,0x3180c31a30d58d438c1,0x618c6323,0x5486180c328c6719ce8d6306338c861819e706,0x6318c347,0x630311aab180d558c0c80c39c1d3a739c1c,0x39d4ea838439d56b39d406b5ae6307096030e750f5bd6f7bc3c,0x2aad6b539ceb39ceab59cf3556b39df37900058380f0,0xf7ad6b5ace739ceb39ce2eb5ad6739ce31801ef7ad673ce6318c4c6bd5542a555,0xb59ce739d553aa00073a8358e7501ef,0x7523ceb38d6,0x6318ce321a,0xaa318c0c00c60d1c6700e7,0x15460318c63180c2ab1ad6318c2c6a39c0039ce7,0x703031a0d38631a3,0,0xc631918c7,0,0x18c6318c318c318c1,0x5ace739ceaa9d55ace7578cb006070819e2d6b39d5ef133c,0x1546351ad6320c180c0c1539ce7070,0x11a1862710c,0x5ace739ceaa9d55ad673abc65800708782d673abde0f0,0x2a8c6354e338c830060e0a759ce070,0x15546b5aa719d672000070,0xde31818c18ce719ce7185ac631ac6359d6300a8d55,0x318c19ce30a338c28d55,0x18c634,0x35a338c718c63068a71a,0x1ce70630e738d6b1839cef1bd6f195555,0x2034339d1c6,0x2aac6a9d6720c018382a359c6030,0x1518d634e31a1830c071546b38c0318,0x8c630c31c50,0x631a3519c6719d38c3060600c0cb00,0x8c6318618a0,0xf39ce7553aaf59d6ad6f39d56000,0x59ce73aa9d558ce75000000,0x28c68c6300000,0x23463180002318c0,0x318c63180005520,0x1cea754e7518c00001ceab5960,0x1ce754e800b,0x1c6718ceb1ad630306070302aaa10,0x1c6718ce318c6354646a800,0x318c8,0x318c70c2816,0x7181838c6742351830c03ab055aa0,0x61838c622858,0x18c4,0x6318c6338ce718015550,0x8d4631a3180231ac6718c18630000,0x68c2ce18c00c,0x1803184606b38,0x73a9d001d0,0x31865063864,0x630c70906,0x3462ce180,0x318c033bd6a,0x2318d18d4e834633a000,0x1c6738ce8d519c6318d18c000738c6351bc6b0,0x618c6033bd6a,0x19c637ac631418,0x15518d519c6339ce3518c6378d6319c630000,0x18c6301833bd6a,0xc6a318d19d53a000,0x14428b506b1a8b5bd63a8739ce739cb,0x739cea9ce1073a8b51673a8b,0x7bce739ceaa9d57ace7558ce73aa35ac60060c0e1034c,0x99ce9d4631c862d675e2e,0x2c6318c618628ce1e,0xaa318d46738c6318ce7181830603030,0x5ace739ceaa9d55ace7578cb4c1c22e1cea378c5871018,0x1673a75196393cb3a2e6b8,0x118c6431c8c5678,0x154631a8ce71840c1c18c671883018,0x39d55020e751673a8b3bdea2c7,0x59ce9d46065ccebc32c7218,0x7520ce86f3ad0c6,0xc63234718c6,0x118c60cac670c8618,0x59ce9d46b0e4f0b986,0x5068673ac6,0xc631846,0x118c6831c1586,0x79ce38a9ce2d779ac6354e56,0x38c606346bd68c6065,0x5ad550216b50635bdea0c679cea1ce739c,0xc60c6318718c6305554,0x31c8,0x28874,0x6318c646318c28c6778d63,0x718c614,0x6318c632,0x18c6318c60c63,0x6318c68de358c638c6,0x18c6351c6,0x318c8c6,0x30c63186,0x2318c6190c270c,0x718c631a2,0x120c638d18560c,0x4631a3138c,0xce31a8,0xa8c63183d61a718c6,0x61831a,0x1068c38d18c0346318c,0x31a318c631c6300d7ac63,0x631a06,0x6318c306318c618c631a8c319d,0x73aaa041cea2c6aa035ace7506b18c633bdef55018d7b1dc73,0x79ce9d439d45e61ad6b3ab0d6b,0xe3183187ac35460c,0x306a318c6a0c6346318c39c6318c6351bc6b,0x16318c6718de8c18c631a,0x68c318ce37ac632318c6,0x18c6318c6,0x6346318c738d7ac318c6,0x6318c631831a318c6318c6303567,0xe75540839cf355018ceb3ab2d6f542d6f19cea0f63bbdeb18c63,0x5518c60318c6318018c606a318d633818c63,0xe75540850673a8318d675ab2deb7bd67,0x5518c63518c631800,0x51a8c631801518c630,0x18c6318c6346318c6318c631800,0x151,0xaa318d46738c6319c6060c18206030,0xaa318d46318c6318c6060c18,0x28428c6a0e339c60318c67188600c,0x2a8c63519ce318c671800,0x631a86,0x241c60c6343258,0x63062,0x18ce738c68d460318d1800,0xc6306a318c631a318d460c631a318c6b19c63,0x6318c6318c630c631a31ace,0xc6318c631,0x338c0c60c6a3518c631a306f1ac6318d18c63,0xce31a31bd6318318c6,0x318c3068c618c6318c618c63,0x18c6318c6,0x6318c6318c6,0x6318c6318c0631a31ace,0x55518c6a31800c6318c606a358ce31818c63,0xa8c0c61ace1a0c,0x64618ce,0x18180346318318c630618c63,0x618633a,0x46834630346318c,0x6a8c6318d18318d18c630063518c631ac67,0x6a319c634631a318c6068c6318c,0x68c6338c6318c0d18deb,0x30c18c68c618c630c63,0x6a318c68c631a318c6069ce318c,0x68c6318c6318c0d38deb,0xb5ad6739d6b54eaad677af78070898739ceaa37bd6b39d46f03d8ee3,0x39ce73aaa755eb39d563041c2163de73a8d60630739ceaa31ad67bc771cc,0x146a339c60807146319c0c606318c6339c46f1ac,0x318c0ce31ad18e318c632,0x311c30c60ce5eb218c6,0x318c306430c6318c31d6,0xe74ea307278e751bc618c63073a8f6b5aef3,0xc6303218c68c318c60631a39deb,0x16b39ce73aaa7540e739d5463000438859602d673a8e6378063,0x2a8c63018c6318c00418480a318d6338063,0xb59ce739d553aa01c21ce73aa8c6b59cea06398de3180000,0x2a8c630060c6318c6a31818d6338c60000,0x55519ce0038318ce7518c670378d63,0x5431a8ce718800c6738d46318ce0c6f1ac63,0x46340c6346318ce1bd6,0x51818c18ce719ce30011aaa0de358c6319d463,0x518ce302f58c60c6a,0x63186a31818c6753d6,0xc6306a318c618d1806350060c631a319c6b19c63,0x68c6318c6718351ac31bce,0xaa7180706339c6a319c0c6f1ac6354670318c6318c,0xa8c67180618e18c6318ce318c61bd635519c06318c6318deb,0x460c7018c61ac6a18c6,0x631a3518180c20c63006346318c631a06319c63,0x4618e18c63186b1a8186,0x79ce73aa9d55aceb56f39d56000,0xe754e800b,0x1c6718c68c68d181807082b56a050,0x2c60616318ce3180ce338c18606285544,0x1c6718c6718c6318d4aa800,0xc6318c6718ce338d4aa800,0x11a318c18146318d18c60c6b19c630000,0x3a34e3463001c68c630,0x1c6718c600e318c15514,0x38ce718d18d46346718c631a318000e718d4631bc6b0,0x5546318d519c6738c671a8c631bc6b38c630000,0x19c6718ce318015550,0x28851ea3c6350e739ce5a8b5ad6b39c7,0x1ce70a939,0x5ac6b38ce7468d3a0016010,0x738ce318c68d1a3400,0x1c6038c671806346308d1a3,0x1818c32,0x719c631a31a34606038d6f460,0x38ce318d18d1a06038deb460,0xce318c634631831c6f5a30,0x18c6318ce338ce34646aa800,0xb1ac631ad63180c658181c6338ce718c70e354600455,0x1e3555e31bcea8ce71ac63556359d630180,0x6918d18602,0x58d6738d18d3a0602c0c1058c674603c,0x6718d631a318c31c310e31ad181ef,0x18c6b58ce33ace30c18030382aaa10,0xb01635a11a9c60719d3800,0xe719d1a9c6318d1800,0x1c6718ce8d460038c6f58d0,0xc60c,0x1c67519c631a3001c6356f0,0x19c6346318c60718d5bc,0xc6339c6318ce318015550,0x16358c6359c6738c0c0c1c5ac63018ce718d4aa105,0x1602d0a338c0674e0058c78d38c0,0x31a8ce33a7002de34e30,0x18c62,0xc606,0x18e338c1ac6318c8a19e,0x718318c316054,0x30c58c8d18c19c6318c19633de34e30,0x18c6346338c60b78d38c,0x6318d1a9c6719d3800,0x18c6318c68d46318d1800,0xc6318a,0xc6a338ce9c6007ac69c630,0x318180c1c6339c6738c06b58c6358d6758c205555,0x60e339c60358d6758c300602aaaa0,0x28d0c1c70e1d463118c630e378d63,0x39c61d1a8c001c6318d06339c6063506f1ac,0x186318c0c1a,0x1191a08c63433837ad,0xc063183386f58a,0xc3181c6346318c67181a18deb,0x234631a8c603180030008c631ac6706063,0x1c67518301ce318c6a1c631a0c6f1ac6338c681818c,0x19c6346301c634318c6f58ce31a0c61eb,0x6319ce30018ce718c6319c18de358c6aa1554,0xe738c671802351a309c6378d6318463,0x11a318c00600a31800d18c60c0c6b19c63,0xc180c634601ace,0xe738c023518c2718de35846319c602318c,0x1860318d18,0x4608ce318deb0c634,0x1c61bd618c18aa,0x338c718068d186f58c618ce3018c8deb,0x738c00231a309c631832318ce718c03518c6f1ac,0x618c0ce37acaa,0x3003005381a8c68d51831bc6b18ce71a8c63,0x3218c68c61a471bd6,0xc6aa9ce319c6a9c6378d631a8d38c630000,0x738a4e4e56b,0xb1ace71a31a740602c633a306160610,0x2c6b519c633a70308180058c69c60c,0x719d460c0e318d06338c6818c39c6318d46f1ac,0x38ce718c0463518c4e31bc6b08c6338c2318c,0x460e9c18d38c63034e318c18d4e718c6f1ac,0x274e34e31a718c6000,0x739ce0aa4e4e715eb,0x19c6358c68c6018718d68c319cf3c64,0x6b18d18ce3186f3c8601631a71863,0x39c61d1a8c18181c6318c68319ce31818d46f1ac,0xc30c60cef58a,0x6718d18c30c318c6718d0319c606bd6,0x719c61ce31800c118d1a8c62338c631bc6b08c63,0x338ce30181a346318deb0ce308c63,0xc06a30719d38318c69c631818d4e718c6f1ac,0x634638c6318c6069c63181a71bd6,0xc6318031a,0x6a8c1ce319d38378d69c6318034e318c,0x20c4e30deb0c686,0x1bc68c398d18c631ace3183181a8d67,0x3546738c674e318c634e318c63539c6378d60000,0xd1aa0e339c674e0c6378d69c63,0xa031a01802a738c671838d46f1ac630638c63,0x6a30719d3831a718c6018d4e718c6f1ac,0x6318c031a,0xd186718c6318c618c0d38deb,0x29ce9d3800b,0xe753aa73aace757ade73aade000]
def rb13Chart : Option FC24 := some ⟨[1,4,56,11,58,54,41,19,14,21,49,47,63,40,35,29,48,62,59,8,18,31,43,51],rfl⟩
def rb13Sample := (0x7e3d1f0f4763d0e8f47e3c1f0f0603c0e0f07c3a1d8e8663a190e8603a150e8363a0d0e8243a1f8e47639198e460390d8e43239180e050380d0e030381f8dc7c371d8dc66370f8dc6636180d06431180c47e2f158bc502c140a446210f85c34170d0583a150d84c24130c844140b0c82438040001046030c0040001,55)
def rb13Witnesses := unpackWitnesses rb13StockWords [29755,1341981,554046,1078314,816178,293439]
def rb13Buckets := dagExtractBucket2 0x96c8952d95010000942793e2922e91a491819161906800009041902190010000000000008fe1000000008c5d8ba58b818b6100008b418b21893088c38882880487e1878387618741870200008627860185c2846b84410000000084210000000084010000834681cc818281238101000080c2800600007fa300007f81000000007f237e280000000000007e0100007de17d267b8d7b617b227ae27ac17a827a6100007a417a21000000007a01790877ca7592752374c374a174810000740400000000000073c20000720e70e90000708300007042702170016fc2000000006f8200006f616dcd00006da100006d8100006d610000000000006cc56c636b6800006b0369ab0000694368486786676166e466c1666365c565a1000000006543000064c4000064a16462642200006401000063e163646341630260d2000060a160245fc35fa15f625f41000000005f2100005e2800005e015d655ce400005cc15c635c415be3000000005ba200005b81000000005b615b220000000000005ac358d0000058a15881586158225801000057e157a25781000057615722560955e1000055c15582556100005541550253ab532452a4000052620000000051a600000000000000000000504b502150014fa34f8100004f614f224f0100004ee14ea24d0d4ce1000000004c644be44ae800004a834a6149e449c149a14962000000004941490247e9000047c1000047a14781476100004722000047014684466100004641460245c2452544e244c144a14424440100004365432242e242c14282422341e2418341613fae3f813f4200003ec400003e823e423e213de23d8300003d423c863c613c4100003c213be200003b6400003b413b023aa300003a813a6100003a413a2100003a01394639210000390138c2000038a138813804000037e137c1000037a13689360435463521350134653441000033e333c133443229000031853142312130c330252fe22fc12f4400002f02000000002ee12ec12de700002da22d812d422ce300002cc12b4c000000002b02294e292128e228c1000028a100000000288127c6274427210000270126c20000264426210000260125a325812542252124c32444000023c4000023a123622341230222a32224210920e120a2000020812042000020021fe11f831f041ec21e821e611e221dc31d631c8700001c611c411c2100001be21b831b611b4100001b211ae21aa21a431a2100001a01198418e5000018c118a100001881184218210000180117e117261701000016e116a200001681166115e415c1000015a1000000000000156214c5000014a1144313291301000012c20000000012a100001281000012420000122111e210aa00001081106100001041100200000fe100000fc10f060ee10ec1000000000e630da60d810d4200000d0200000ce10ca200000c6200000c410c020b650ae40a640a410a210000098500000000082b0801000000000000076506e4000006c1000006a10605000005e1000005c105a1052405010000000004840000046103e403c10000000003440000032100000301028401a7002c0001 0x46ac3c3ba92c2be62024632b1c832a0ae31b07c31505631445ec39440c384329373b892c4186332bc6204043373d833324432b1c632a0ac31b07a31505431436e6483a063d36c63c2ba62028033d24232b1c432a46603d45a92c1c201c45cc39458c3846892d46492c4626293b662039e33d36a33c38a3252b831427e03d24001f1c001e052008426c413f46411be63644a3263686481bc32845a93539c63d36663c2b662027c33d23e32b1ba32a45603d456f482b462042294044af4445ef4445cc3f458c3e4289374209353b492c39a63f36463e4166334146312b262027a33f3f63373ea3353d63333d433123a32b1b432a0aa31b07831505031445403f45203e45002b44e02a44c01b44801a44601344400f3b2c382b092c1b263607662104e6202ae92c2ac6202aa92c2a892c440c383b092c3986333626322a662027833323832b1b032a0a831b07431504c31443e03343c02b43a01b43801343600f42cf44426c381a632836063c1a4328430c3842492c35e33c1a201c1a063442cf442a462019e32819c32819a63435c63c198328426f44424c3e35a63e2a262022e32919432842202918832841e314186028432f4442ec3e42ac3842892d42092c35833e41c3312a031422c01d18401c04a00840e62018201c34a63c40ef4439663e18032a0a631940c03e40a019418f44416c39414c383ae92c39463e38a33e41232a41031540831417e02a0a40190480083f4c383e663c3f292c34433c33c3303f0c383ee92c3fe314400c383f892d3ec92c3ac6203fc33229e3143f8f483e463c3d233034263c3f0c383ee63229c6203f4f443f2c3e3ecc3c34063e3e263029a62027633e0a231a3e06203e092c3e6c383e492d3e292c3aa62033c3323de314404f44402c3e3fac3c3f692d3ea92c3a862033a33e3e83313dc33029831427403e3d00260a000e3cc3343d26403ca33429692c3c83343c43283d292c3c201c19201c3c43342946203c46203ccc383ca92d3c892c3c66203383322923143c202a19201e3d8f443d6c393d4c383a692c33663e2906203d033622a32a3ce02a3c002846ac3846093344292d43492c41a62b3a462038833333433240632728e31426a0333da02b3be02722801f17c01e09400f0720090460083b8c3c28c92c0446203b2c3828a92c04262033263c0406203b2c3833093228892c03e6203acc3c3aa6303b8c383b69333b492d3b092c38663332e6323ae6272866202683333a832b3a632709231b07031503c3143baf443a493038463f32c63e28462026633f09031b06e31503a31439cf443a0c3837a31439cf4839064037862034a03c376620396314392c3839092c38c31439ec3d39ac39398c3838692c39463238e33638a33238232a37e31537431416602a08e019038008386c3c382c3c37ef4837ac3d378c3837663216432a08c319374c3c16232a08a319388c3c38492c38032a37c31537231416002a08801903600835263522232b15e32a368c39366c3836e92d36c92c33262035033532631531431422001f15c01e03400831262021e32b15a32a368c3d366c3c35a93534e63531062034033521c32b15432a33092c32462130e62015232a06c315032314148328360c3835c92c30c31414601c14432835cc3c21232914232835ec3c35a92c30a31421001d13801c354c3c354c3835292c322314356c3835093c34e92c32031434a03c31e62034831434292c308314342c3c33e314344c3c34092c33c33030431430231430062033802836a93136492d36292c35862b32e62034c32b34632732a31f31c3152ee31433a02b33602720e01f13601e2d00132c800f06a0090300082ec92c33293133092c2ea62002e31432e9302e862002c31431a31432ac3c31831432264032293c326c3d324c3832063631e63231a62a13032a2ce31d2c631931ac3c31cc3c31862a12e32a2cc31d2c4319312c3820c31f12c31e2f6031312c3c2ec92c12a62a02a62012031c30cc3c20231d11631c308c3c3060303023282fc31c2fec3c2fa3302f6c3c2f40282f201c31493131092d30e92c30a62b2ea62030432b30032720031f11431e0683150283142f802b2f00272e601f2e20132da00f2ec92c2ea9300f431c2e6c3c0f231c2e063c2e0c3c2e2c3c2de6482d80282d89302dac3c2d60282ee9302e86201fa31f0f031e0663150263142e401f2dc0132d400f2ce3142cec3c2d0c3c2cc3142c66202c6c3c2c8c3c2c462033493032c62032831f3163152d23141f801f0ee01e2ca0132c200f0640090240082bcc3c28c92c0c662a0226202b0c3828a92c0c462a0206202b6c382ba92c2b6c3e2a293529a6352966310c262a2b403e2b0c3828892c2646331d462b0c062a06262101e6202ae0332ac02b2aa01f2a801b0be6280bc6282a4c382a292c0ba31c29c92c29cc3c29ec3c29a92c29463429492c296c382923282bcc382b89332b292d2a692c2a062b28662026233329832b2903271d231f0b831e06031501c31428ac3c28ac3828892c05e62101a62028cf4428693005c6210186202bef4428e93028462026033f1d031f0b231e05a31501631427cf44280c3825e02a25c33627cf4827664027234025a33626492c25832a27692c25601e27031427292c26e33027ec3d27ac39278c3826892c2626202743361ce32a26c03625402a268c3c264c38262c3c25cf4425cf4825834025892c25ec3d25ac3925232425603625031425093025293024e314254c3c24c32426ac3c26692c2606201cc32a24a02a244f481f26301f063022264823ef44242c3823693c22034821e64823ef4a22e94021c64a1ee63023c0301ec6301d462023492c21a33c21863c234c3e21663e236c3e23292c21433e21263e1ea62422e92c21033e1e831819201c244f44240c3f23ac39238c3822693e23093222c63620e33e1f63251e63241d23141ce03e22a03208600e1e4324226c3c1de32421ef44222c3821a93c20c31421ef4821294021892c20a314208620218c3c20662021ac3c21692c20431421292c202314220c3d21cc392149322106361e432420031420a93c20892c208c3c20ac3c20692c20cc3d2049322026361fe0241fe930200c3c1fc02420ec3c1de3241fa3141f6c3c1f0c3c1ea9341dc6201ea6201f0c381ee92d1ec92c1e862a1e43321da3141e23141e29301e49301e03141dc92c1da9301f2f441e69301de33e1d83141d4c381d2c3c1cec3c247250228c3c22494a1f834a1f43251d63241d03141cc04a08400e1c6c3c17692c0e83260c63141bec391b2c3817492c1a66360e63260c431415e33c1bc6201bac381c492c1ae6311c232815c03c19a9401bc63415a33c1b802615833c1b8c3e19663415633e0e43241bef441bac3e17292c19c63619463415433e0e23260c23141b60261b2c3817092c1523320e03260c03141ac62015003c14e33c1acc3e18c63414c33e1aec3e1aa62018a33419231c14a03e1a0c3819a92c1483301a492c1986201903191460301a0c380be3141443300de31819ac3819893216e6201423320dc31a0bc31419601a18e31414003013e33018e93213c33219093218c31413a0321880081a6c381a293219e92c19c62119462019232518a31916c3141380321860250da00e0ba00818201c1800081c6c381c09331b492d1b092c17a6331a862716a62018432a16603313603217e0270ec01b0d801a0b80080d601817ac3c0d0018174c3c16e93416e620174c3817292d17092c16c62a1343320b6314176f4416a93013233e0b4314164008164c3c166c3c16200815ac3815e92c15063112c008158026158c3c15ac3c14263415602612a31414e62012800812631414ec3c13c634124314150c3c14c62013a33412200814892c14462014031912000814493013e31411e00811c31413e93011a31414093013c31411800814693014262013a31911600815c93115492d15292c14a62713462013832a0d601a130009114008112314134930110314130c3c12863110e01a12662010c02410a324126c3c11a634108324128c3c12462011833410602411e31910400e11c31410201810031811c9300fe31811e93011a3140fc0181209301183190fa00e12c93112a92c12262711262011632a0f801a0f401111293010c63010a62010a9300fe62810c9301086200fc3281023181003141006241026240fe3141049300fc31810e9311066260fa32a0f89300f49301149301106200f601a0f20111369301326200d001a12e0090f00080ecc3c0e6c3c0de6280dc6340e40240ce3140de0180dc6200e6c380e292d0e092c0da32a0d60320cc0080d40080d49300d69300d20080ce92c0cc9300e8f440d89300d003e0ca0080c4c3c0bc6340be92c0bc6200c4c380c292d0c092c0b66200ba32a0b69300c6f440b89300b46201c8f4417c93017863f16862016003f0ee03e0ea01b0c801a0b20080acf480a26400983400a66200a292c09ec3809a92c09ac3c09cc3c09892c0acf440aac390a8c3809292c08e63e0a46320a033608632a09603608202a092c3c08c62008cc3c08ec3c08a620086c3c082c3c0af250094c3c09092c08864a08432a08002a07af48076f44076f4406c93e06292c07af44078c39074c3807092c06a63e06062005e92c070c3c05c92c06cc38068620068c3c06ac3c066620062c3805e92c05ec3c060c3c05c92c07d250072c3c06e92c06464a05a620054c3c04492c02262001432a04ec3804292c02062001232a03433c04092c04ec3803e92c03263201e62001032a054c3805293305092d04c92c04a62b03c62003833303033204832701c31400e01e042c3c042c3804092d03e92c02e63201a620044f4403c93002c63e018620038c3c02a62003493103292c02e62002831400c01e02e93002a92c02893003093002c62002631400a01e020c3c020c3801e92c01a62000831e01a930022f4401c93001862000631e012c3c012c3801092c00c03200800800c930008930014f4400e93000a03e006008056f4404693003a62003633f02433e01631400401e46cf443bc9303a262037033f2c033e28231424803f1ca01f0b001e07e00f05800900200800003f 16 5 13 10 1
def rb13Data := decodeNode 10 23 0xf44005870efa4b63101ec6692c8c4c5318a4cddf7a2444c3f88926b16b0fa227a445603f88807d1100ae2201544401b889e8912806a22009c4400f88925aefb0e21b019c3602b86c0370d804e1b007c3692c77de890730e21861f41cf448598710724b60e7a2422c3e84405308a4b20e18a41e331838c56efbd120461cc08c38810655020c56047a240a03e814033028c5204193bbef447b987cf730e1fe18a3fe3327f9878f73d21fc496bdcf447d987cfb30e1f73193eec3c7d9258f70cc5ee61c3de92d7bd258f7a4b1f018a3de3307b8056efbd11e061cbc0c38781258f48cd9e00153c0c3878525af0a4b1e13103c2620788054f080a1e0013bbe930005e88e930e1d3499ba692d74d870eca4b1d3313ba6c3c754c60ea8cadd3193ba6930748c4000b0e1d061eb8af48739872e2b0e1c518a396632715870e424b1c819b38a314718664e2b0f1b961e38692c6e5878e08ca9b97a437e3156e587addb0e1bb319376c3c6e8628dc8cfc01496b6c92c6d9262cdb0f5b361e36692d66d258cdb0e1b061e35ac3c6b9258d698ad9b61c34ec386a5258d4a4f1a749634e32b66c078d28c51a4193b36c3c679878d0a4b19e18a33e330678056cd80a19c013b36930585262cc24b19849832e620585878ca8c7d6161eb1ec3863d278c898d98f31931ec3c631878c698a98c18aac29315e1878c4a4b5784962f0c3c618c56bc30f18301830632b5e0650c08c9d7861e2fa31c5f8660be80ad7861e2f20285e4038bc809d784982d492c5d9260ba98816a61e2e601f5a9878b7b0f1703242de0135a9878b5a4c16c0142d600f5a8628b0b0f16661e2ce314598026b0b0f16261e2c662058801eb08cf8017a2284c38521258aea4cd4861f2b403e56925aa430e154019aa802b55003eaa006d54496290c38545258a898ad4861e29ac3c539258a68cad4861c29292c528650a48c9d48498284f4450d870a224b14449828662050862800b0e14061ea6cf484f98729b30e1364962763364d92589b8c513819826e0364d987892b0f13449624ac384c98789898812561ea56f484b987295a4b12c01b256c3c49926093a4c12818a24e3244980549280fc019281ccf4445587090b0fd157a523c0304798728ab0e11561f232c3e4692588ca4c91549622e6364540648ab0f0e661e22694a39987088b0f5087a421ec3942187885b0f10c4962169324212588498d90861e1fac3d40587881b0f104496206932404c6c80b0f0fe4981fe0243f86287e8d28e661e1f6325399e887630e0f44969e892c3d0c407a98a8f44981d89303c1260788c50f019f1d892c3b9260768c50ec1921ccc383a9878748c50e661e1ce04a39803e00bd105961c17e92c38465070a4ccbf7a21b663437987c6db0f8dc0131b692d2fd8706ca4b0bf61f1aac3e358c406a989cbf61c18692c34926461b0e0d049618662130d87065a4c8cb00d19662030c64a61a4c8c649918e314318632618020c401298632a2fc038600020c001397e9301658785e98fc597a216ac382d925a5b24b0b631016e62a2d92605a98805961e162c3c2c80105880fc5949615e93127187855b0f0ac01315692d2712584e30f0a661e14e620298c4e4e24b0a449813a930288c404ea4c09e49813e3142786324e8ca89c4980f0930268c403c30f0980048f093122d25845b0f09261e126620248c4e45a4c08c49811a930238628468c648c1951169301e5260449880794988fa930211260429880843130fa9301f8c483f98908018a0fe3181f86543ea4c07c00d0f29301e80223c80207801f0b2c3c1d80362cbd106561c0da0241c925a36a4b06d00c0de6201b865436a4c0654980d29301a80103480f8654960ce930198010328068597a20b4c3817525a2ea4b05d4960bc6201786542ea4c05a4980b66201680102c807801928080f4412d87225b0e04b3100a663212d258288cd84b61c09ec3c13187826a4b04c01b096c3c10187824a4b04061e08ac3c118c402299284061e08632a1018782080a8400078032500b5e881d30e43a7a2076c380e987816b0f03849605ac380d987819b0f03431006664a0b587018b0f02e61e05e92c0b8c40168024017a2004c380912661224b42461c04e92c090c56120c9c24498004f440798700fa4b41f49603e930078c400130f01c19f8049310652580ca4c01349802e62004d2580aa4c01418a02633e009e880630e00f49601e9300312600698800c18a004f4400d8700424b00849800693001807c01a4c00400400601e0080100080fc00
def rb13Tags := dagTraceTags rb13Mask 55 (dagTagBases rb13StockWords 0x3fffffffffe0007ffffffff83f80ffffffe00f00c1fe00003f9cf06003fe007e31da278003f0f9ef7e7 0x3bbf1e67bfe0027ffdffbffc3fb2fdc766fd0f7de5bb008032109043b3dfd17eb3da25c313b0bc666a4 55) 11 rb13Data
def rb13States := dagTrace rb13Mask rb13StockWords 11 rb13Data
def rb13Check := dagCheckNodeFast rb13Mask rb13Goal rb13Chart rb13NodeCuts 3 7 rb13Streams 567 rb13States #[] rb13Buckets rb13Sample rb13Tags
set_option maxHeartbeats 0 in
theorem rb13Roots : dagCheckRootsFast rb13Mask rb13Goal rb13Chart rb13Cuts rb13Witnesses (fun t s => dagRefBucket2 567 rb13States #[] (rb13Buckets 0) t s.1 s.2.1) rb13StockWords 11 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb13Block0 : treeBlock 0 16 rb13Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb13Block16 : treeBlock 16 16 rb13Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb13Block32 : treeBlock 32 16 rb13Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb13Block48 : treeBlock 48 16 rb13Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb13Block64 : treeBlock 64 16 rb13Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb13Block80 : treeBlock 80 16 rb13Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb13Block96 : treeBlock 96 16 rb13Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb13Block112 : treeBlock 112 16 rb13Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb13Block128 : treeBlock 128 16 rb13Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb13Block144 : treeBlock 144 16 rb13Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb13Block160 : treeBlock 160 16 rb13Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb13Block176 : treeBlock 176 16 rb13Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb13Block192 : treeBlock 192 16 rb13Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb13Block208 : treeBlock 208 16 rb13Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb13Block224 : treeBlock 224 16 rb13Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb13Block240 : treeBlock 240 16 rb13Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb13Block256 : treeBlock 256 16 rb13Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb13Block272 : treeBlock 272 16 rb13Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb13Block288 : treeBlock 288 16 rb13Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb13Block304 : treeBlock 304 16 rb13Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb13Block320 : treeBlock 320 16 rb13Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb13Block336 : treeBlock 336 16 rb13Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb13Block352 : treeBlock 352 16 rb13Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb13Block368 : treeBlock 368 14 rb13Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb13Block382 : treeBlock 382 16 rb13Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb13Block398 : treeBlock 398 16 rb13Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb13Block414 : treeBlock 414 16 rb13Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb13Block430 : treeBlock 430 16 rb13Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb13Block446 : treeBlock 446 16 rb13Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb13Block462 : treeBlock 462 16 rb13Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb13Block478 : treeBlock 478 16 rb13Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb13Block494 : treeBlock 494 16 rb13Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb13Block510 : treeBlock 510 16 rb13Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb13Block526 : treeBlock 526 16 rb13Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb13Block542 : treeBlock 542 16 rb13Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb13Block558 : treeBlock 558 9 rb13Check = true := by decide +kernel
theorem rb13Verified : treeBlock 0 567 rb13Check = true := (@treeBlock_merge 0 288 279 rb13Check (@treeBlock_merge 0 144 144 rb13Check (@treeBlock_merge 0 64 80 rb13Check (@treeBlock_merge 0 32 32 rb13Check (@treeBlock_merge 0 16 16 rb13Check rb13Block0 rb13Block16) (@treeBlock_merge 32 16 16 rb13Check rb13Block32 rb13Block48)) (@treeBlock_merge 64 32 48 rb13Check (@treeBlock_merge 64 16 16 rb13Check rb13Block64 rb13Block80) (@treeBlock_merge 96 16 32 rb13Check rb13Block96 (@treeBlock_merge 112 16 16 rb13Check rb13Block112 rb13Block128)))) (@treeBlock_merge 144 64 80 rb13Check (@treeBlock_merge 144 32 32 rb13Check (@treeBlock_merge 144 16 16 rb13Check rb13Block144 rb13Block160) (@treeBlock_merge 176 16 16 rb13Check rb13Block176 rb13Block192)) (@treeBlock_merge 208 32 48 rb13Check (@treeBlock_merge 208 16 16 rb13Check rb13Block208 rb13Block224) (@treeBlock_merge 240 16 32 rb13Check rb13Block240 (@treeBlock_merge 256 16 16 rb13Check rb13Block256 rb13Block272))))) (@treeBlock_merge 288 142 137 rb13Check (@treeBlock_merge 288 64 78 rb13Check (@treeBlock_merge 288 32 32 rb13Check (@treeBlock_merge 288 16 16 rb13Check rb13Block288 rb13Block304) (@treeBlock_merge 320 16 16 rb13Check rb13Block320 rb13Block336)) (@treeBlock_merge 352 30 48 rb13Check (@treeBlock_merge 352 16 14 rb13Check rb13Block352 rb13Block368) (@treeBlock_merge 382 16 32 rb13Check rb13Block382 (@treeBlock_merge 398 16 16 rb13Check rb13Block398 rb13Block414)))) (@treeBlock_merge 430 64 73 rb13Check (@treeBlock_merge 430 32 32 rb13Check (@treeBlock_merge 430 16 16 rb13Check rb13Block430 rb13Block446) (@treeBlock_merge 462 16 16 rb13Check rb13Block462 rb13Block478)) (@treeBlock_merge 494 32 41 rb13Check (@treeBlock_merge 494 16 16 rb13Check rb13Block494 rb13Block510) (@treeBlock_merge 526 16 25 rb13Check rb13Block526 (@treeBlock_merge 542 16 9 rb13Check rb13Block542 rb13Block558))))))
theorem rb13Blocks : treeBlock 0 567 rb13Check = true := rb13Verified
theorem rb13Known : Known rb13Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (aonKnNil) rb0Stock) rb8Stock) rb7Stock) rb12Stock) rb9Stock) rb6Stock) rb11Stock) rb10Stock
set_option maxHeartbeats 0 in
theorem rb13Stock : Lower rb13Mask rb13StockWords rb13Goal 12 := aonDag (aonMovesNil (m:=rb13Mask) (g:=rb13Goal) (w:=64)) rb13Known aonDecodeSub rb13Roots rb13Blocks

def rowWitness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 2]⟩, ⟨.and, [1, 6]⟩, ⟨.not, [5]⟩, ⟨.or, [8, 7]⟩, ⟨.not, [2]⟩, ⟨.and, [5, 10]⟩, ⟨.and, [3, 4]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [13, 9]⟩, ⟨.or, [6, 12]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 16]⟩], 17⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem rowUpper : PEqualNP.MetaComplexity.HasCircuitSize 6 rowGoal 12 := by
  refine ⟨rowWitness, ?_, by decide, ?_⟩
  · simp [PEqualNP.MetaComplexity.FanInTwo, rowWitness]
  · decide +kernel

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem rowLower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 6 rowGoal t) : 12 ≤ t := by
  apply @hcsLower 6 rowInputs rowWord 12 rowGoal rowInputOK rowWordOK _ t h
  exact hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) rb13Stock

end PEqualNP.Outside.V_meta_132878__k12

theorem PEqualNP.Outside.V_meta_132878__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4031551737662470906 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (4031551737662470906 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_132878__k12.rowUpper, PEqualNP.Outside.V_meta_132878__k12.rowLower⟩
