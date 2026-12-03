import PEqualNP.Defs
/- SPDX-License-Identifier: Apache-2.0
   Signed checker adapted from the Reihenhuesli live-dag-v2, value-6x6-aon and
   FAST-AON checkers. The packed lanes and exact-size adapter use six inputs. -/

namespace PEqualNP.Outside.V_meta_132920__k12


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


def chainTable : Array Nat := #[0xb00000000000000000000000000390000000000000000000000000022000003f00000000000000000000800000000000000,0x220000000000000b00000000000000000178b0000000000001600000000000000000000b,0x2200000000000f0b0000000000000b000000000000000000000000000000000000000008000000b000003d0001108000178b0000000,0x178b000000000000000000000000178b000000000000000000016000000b0000016000002f00000160000020000000b00000000000000,0x2f000000b000004300015080000000000000000000000000000000178b0000000000000700000000000000000001600000000000000,0x80000000000002f000000a000000a0000039000002f000000000000000000000000002f000000b,0xb00000000000000000000000000000000016000000100000160000000000000b00000000001788000002f00000000000022,0xc000000000000000000022000000b000000000000390000b0b000000b00000000000000000000b0000000000000000000000000000,0x988000000c0000000000000b0000016000000800000000000022000000b000000000bc588000002f,0xb00bcb0b00000000000000000000000000000000b0b000001600000000000008000000b0000000000001f0000000,0x1f0b0000000000000000000000000000000002f000000000000000000000000000b0000000000000800000160000000000002f0000000,0x16000000b000000a000000000000000000016000000000017a200000000000000000000000000180001116000058800000130000031,0xb000000b000000000000000001781000178b0000000000000b000000000000000000000000110b0000000000003f00bc581,0x2f000000000000000000000000000000000000000000000000b0000000000002f00000000000000000002f000000000000000000008,0xb0b0000000000178a000110c0000000000000b000002f000000a00000000088588000000000000160000026000000000000000000000,0xb000000b00000220000000000000100000000000022000000000000000000000000000000000000000000000110b,0x1000000b00000000000008000110b000000b000000000000000000000000002f0000000000000b0000022000000000000000000000,0x1b0000000000002200000000000000000002f000000000000000000000000000b000002f,0x800000000000000000002200017a30000000000000c0000000000000b0000b0800000000000000,0xb080000000000002f000000b000000000000220000000000000b000002f000000b000000b00000000000001000000000000220001ca5,0x10000000000000000000000000000000000b0000000000000000000160000000000000000000010000001000000000bd10c0000001,0x17000000b0000000000000000000000000000000000000000000001116000000000000000000016000178b0000000000002f,0x2f000002f000002f000000000000005e6c581000000b000002f00000220000000000002f00000000000000000000b000000b0000000,0x110b0000000000000b0000000000058100000000000000000000b0000000000000b0000000000002f000000000005080000000000002f,0x8000000b000000000000000000000000000b000000b00000080001c8b0000000000000b0000039000000000000000000022,0xb000000000000000000006000000000000000000000000000000000000000000000000000bd10b0000000000000b000000b,0x110b00000000001796000000000000000001106000000000000000000000000002f,0x15000000000000000000000000000000000000000000000002200000000000000000000800bd10b00bd4080000b0b,0x1000000000000160000000000000000000000000000000002f000000000000000000000000000c0000008000002f,0x800000160000000000000b000000000e5796000002f00000000000000000000000000000000000000000b0000b0b00000000000000,0xb00bc90b00000000000000000000000000080000012000000000000000000000000000b0000000000000b000000000000000000000,0x178b000000000000360000000000000800000000000016000178b00000000000000000000000000000000000000000b0000000,0x17000000b000000b00000000000000000002d0000000000000b0000000000000b0000000000000000000000000041002c50800017a2,0xb0000000000000000000000000000000002200000000000000000000000000000000000,0xb0000000000060b000000000000000000000000000b000002f0000b0b00000000000000000178b000000b0000000000000b0000000,0x2f0000000000000000000000000000000179b000000000000220000b0b000000000000000000000000002d000000b000178b000000b,0xc000000000000000000000000000000000000000000000002d0000000000002f000002f000000000000000000000,0x2200000000000b0b000000000000000000000000000b000002d00000000000000000000b00000000000583000003900000000000000,0x2f000002f000000000000000000000000000000bca0b0000a08000000000000000000000000000b0000000000000000000000000008,0x17880000d8b000002200000000000025000000b000002f000000000020130000000000000000000000000000000000000000000000b0b,0xb000000b00000000000000000000000017a200000000000016000002f00000220000000,0x2f0001416000002f00000000000000000000c00000000000022000003500000000000000,0x2f0000016000178b0000000000000b0000b010000000000000000000000000000000110a00000000000000000000000000000000000,0xb0000000000000000000160000001000002f000000b00000160001796000178b00000000000000000000b00000080000000,0x150000000000000b00000000000008000000100000000000b080000022000000b000000b00000000000025,0xb00000000000601000000b00000000000000000000000000000000000000000000bcd88000000800000000000000000000b000000b,0x390000022000000000000000000000000000000000000000016000000b00000250000022000002f000003a000000800000000000016,0x2f000000000000160000000000000000000000000000000002f00000000000000000000b000002f00000000000016000000a0000022,0x2f00000000000000000000b0000000000058100000000000000000000000000000000000000002f00000000000000000002f,0xb0000000000000000000000000008000000b000000b000110b00000000000000000000000000040000000000000000000220000022,0x4000002f0000000000178b000000000000000000000000178800000000000000000000000e458a0000000000002f000000000bd108,0xb00000000000f0b000110b00000000000000000002f00000000000022000002f0000000000000000000170000000,0x80000000000000000017a200000000000000000001600005880000016000002f000002f000000000017a7,0x2f00000000000000000000b000000000000000000000000128a000002f0000000000002f00000000000000000000a00000000000000,0x2f0000000000179b000002f000000b0000000000110b000000b0000022000000b0000039000000b00000000000000000001b0000000,0x178b000000000000160000a8b0000000000000b000000000000160000000000000b000000b00000000000000000000000005080000000,0xb000002f000002f000178600000000000000000002f0000000000000000000000000000000002f00000000000000,0x1f000000b00000000000000000000800000000000000000000000017a2000000800000000000000000179b0000000000000b0000000,0x2200e5c2f000000b00000000000000000002f000002f0000000000000b000000000000000000000000000000000000000000000002f,0xb000002d0000000000000000000220000000000000000000000000000000000000000000000000,0x2f00000000000000000002d0000000000000000000000000000000002f000000b00000000000000000000b0000016000000b000000b,0x1d000002f000000000000000000000000002f000058200000000000023000000b0000000000002f000001b,0x221900000000000588000002200000000000a8a00000000000000000000000000000000000000178b000000e000002f000002f,0x22000000b00000000000000000000b0000022000002f00000000000b0b000000000000000001caf000000800000000000008,0xc0000000000002f000000000c0581000000000000000000000000178b000002f0088681000000000000000000000,0x2f0000000000000b00000080000000000110b000000b00000000000000000000b00000000000000000000000000000000000,0x8000002f0000042000000b000078b000110b0000b0b0000000000002f000002a0000000000002200000220000008000000b,0x160000016000001b0000b060000000000000b000000000000000000000000002c0000000000000b000000a000000b000002f000000b,0xb000000b000000000000000000000000000a0001516000002f,0x2f00000000000008000000000000160000000000000000000010000004000000b000001600000000000581000000b000000b,0x2f0000000000002f000000000000000000000000002f0058981000002f0000039000002f00000000000008,0x1796000002f00000000000000000000000000000000000000000000000000001c8b0000008000000b0000000000000000000000000008,0xb0000000000002a0000000000000000000000000000000000000000000000008000000000000220001c810000000000000b,0x22000000000000000000022000000000000000000000000000a00000220000000000110b00000000000016000000b000002f,0x15000000000000000000000000000b0000000000002d000002f00bd10b000178b00000000000000000000b0000000000002f000000b,0x178800000000000000000178b0000000000000000000000000000000002f000002f0000000000003900000000000000,0xb0000008000000000000000000025000002f000000000017a200000000000000000000b0000015000000000000000000022,0x198b0000000000000000000000001b8b000000b0000000000000b000000b00000000000000000000b000000000000000000000000002f,0x16000000b0000000000002f0000000000178a000000000000040000008,0xb0000000000002200000000000000000000000000000000000000000000000000001788000000000000000000000000002f000002f,0x160000000000000b000002d000000000000000000000000000000000000000000000002f000111b0000000,0x58800000340000000000000000000000000000000002f000000b00000000000035000178a000000b000002f0000000000000b0000000,0x8000000000000000000000000002f000002f0000000000000b000002f0000005000178b00000000000001000000000000000000000,0x2f00005880000000000000b00000000000000000002f0000000000000000000000000016000000000000120000000000178b0000000,0x141700000000000000000000000000000000000000000000000430000008000002f0000000000000000000000000000,0xb000000000000000000000000000000000000000000000002f000000000000000001788000000b0000000000000b0001788000000b,0xa000000b00000000001788000000000000000000000000002f0000b04000111b000000b0000000000001600000080000000,0x2f000000c000002200bd29a0058588000002f0000588000000b00015220000000000178a0000000000000000000000000000,0x2f0000000000179c000000b00000000000000000000000000000000000000002f0000000000000000000000000000,0xb00000000000043000000000000000000000000000b00bcb0b000000b00000000000000000002f00000000000000000002f,0x80000000000000000000000000000000000b000000b00bcb0400000000000000000110c000002f000000b,0xb0000000000000000000000000000000000b000000b0000008000000000000000000008000002f000178b00000000000000000002f,0xb00000250000000000002f00000000000000000001600000000000000000000000000220000000000002f000000000000000000000,0x2f000002f00004880000000000228b000000000000000000000000001600017880000000000000a00000000000000000001b0000022,0x2f0000016000058800000000000000000000000000000000000000002f000000b000000000000000000008,0x21af0000000000002f00000160000000000002f00000160000000000002f00000000000000000000000000080000000000000b000000b,0xb0000008000178a000000b000000000000220000000000000000000000000000000000b0000015000000000000000000039000002e,0x16000000b00000000000000000000000000000001e0b00000000000000000000b000002f0000000000000000000000001108,0x178b000002f0000000000000000000000000000000000b00000000000000000000b,0x108b00000000000008000000b0000000000000b0000000000110b000000b000000b0000016000110b0000000000002d,0x22000000000000000000583000000000000000000000000000b00000000000000000000000000000000b08000000000000000001795,0x1b000002f000000100000000000000000001d0000000000000000000000001f880000000000170b000179b00000000000000000001b,0x2f000000000000000000b1500000000000001000002f000000b000000b0000000000000000017860000000000000b00000000000000,0x2f000000000000000000000000000000000000000000000000000000000001108000058a00000000000000,0x330000b0b000000b0000000000000a0000000000002f00000000000000000000000000000000000000000100000000000000,0x58588000000b00000000000b88000000b0088d9600000000000022000000000000220000000000002f000000b000002f00000000000000,0xb00000000000000000000000000000000f1600000000000039000000000000000000000000000a,0xb00000010000501000178b000000000000000000000000179b0000000000000b00000160000001000178b0000000000002f000000b,0x1300017a200000000000b0b000000c000000b00000000000000000000b000060b00000000000000000002f00005880000008000000b,0x220000000000178b0000000000000000000000000000000000000000000000000000000000000000000000000000000000080000000,0x168b000002200000000000000000000b00000290000000000000000000000000000000000b0000000000003b00000000000000,0xb000000b000000b000000000000000000000000000c00000000000000000000b000088b000178b0000000,0xc0000000000002f000002f000000000005880000000,0xbd581000000000000000000000000000b0000000000000b000002f00000000000000000000000000000000000000000800000000001108,0x1600000000000001000000b00005080000022000000000000000000000000058800000000000000000002f000000c0000008,0x2f0000000000000b0000008000000000bc5880000000000003400000150000022000000800000000000000000000000000000000000,0xccc01000002f0000000000000000000330000022000003200000000000000000002f000000b00000080000000000000b0000000,0x2f0000000000000000000000000000000000b000179600000000000000000178b000000b000000000000220000000,0x588000000b00000010000000000000b0000000000000c0000000000000b000000b000000000000000000000000002200000000000000,0xa0000000000000000000160000000000000b000178a0000000000002f0000000000000b000158b000000000000220000000,0xb00000220000039000000000000000000039000002f00000240000000000000000000430000000000000800005840000022000002f,0x2f00000000000000000218b0000000000000b000002f000000000021af000000000000000000021,0x30000000800000000000000000178a0000000000000000000000000000000110b000000000000000000000,0xb000000000000000000022000000b00000000000016000000b000002f0000000000000000000000000000000002200000160000022,0x2f00000000000008000000a00000250000000000000b00005880000000000000000000160000000000000000000000000000000080b,0x588000000000000010000000000002f00000000000000000002f000000c000002f000000000000160000000000218c000002f0000008,0x178b0000000000000b000002f00000000000016000002f00000000000402000000b000000000000010000000000000b00000160000000,0xc0000000000058a0000000000000000000000000016000000b0000000000002f000000b000002f000000c0000588000002f0000000]
def chainCodes : Array Nat := #[0x450004,0xa61004,0xa4d044,0xb4d044,0xa61044,0xb4c144,0x4d144,0x24d144,0x64d144,0xa4d144,0xb4d144,0xb65144,0x14db44,0x65820c,0x14d24c,0x55d64c,0x4db4c,0x14db4c,0x414d,0x824b4d,0xa2cb4d,0x144010,0xb44010,0x55d450,0x571450,0x554650,0x55d650,0xa79650,0xb4c218,0x14d258,0x14d658,0x55c658,0x15d658,0x55d658,0xa79658,0xa7965d,0x144021,0x544021,0xb44021,0xb64821,0x258a61,0x658a61,0x471a61,0x678a61,0x279a61,0x479a61,0x679a61,0x144024,0x450024,0x4db64,0x4165,0x24d165,0x20cb65,0xa2cb65,0x14da6c,0x4db6c,0x14db6c,0x24db6c,0x165b6c,0x61830,0xa61830,0xb64830,0x10471,0x55d678,0x14d279,0x450679,0x55d679,0x21a79,0x821a79]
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


def rowGoal : (Fin 6 → Bool) → Bool := fun x => (18446481285885063184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rowWord : BitVec 64 := 0xffff10fef111f010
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

def moveStage0 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0x9999999999999999, 0), (0x2222222222222222, 1)], [(0x4444444444444444, 1)])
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
def rbGoal := 0xffff10fef111f010
def rb0Mask := 0x202000002020
abbrev rb0Goal := rbGoal &&& rb0Mask
abbrev rb0StockWords := projectDAGStock rb0Mask rbBase [3,5]
def rb0Fact := (rb0Mask,rb0StockWords,4,rb0Goal)
def rb0Cuts : List FBnd := []
def rb0Chart : Option FC24 := some ⟨[37,13,37,37,37,37,37,37,37,37,37,37,45,5,45,45,45,45,45,45,45,45,45,45],rfl⟩
def rb0Sample := (0x168940a25168340a0d,4)
def rb0Witnesses := unpackWitnesses rb0StockWords [18989,281093]
def rb0Buckets := dagExtractBucket2 0x1 0x3 2 1 2 1 1
def rb0Data := decodeNode 1 3 0x6
def rb0Tags := dagTraceTags rb0Mask 4 (dagTagBases rb0StockWords 0xc3 0xaa 4) 3 rb0Data
def rb0States := dagTrace rb0Mask rb0StockWords 3 rb0Data
def rb0Check := dagCheckNodeFast rb0Mask rb0Goal rb0Chart (fun _ => []) 0 0 #[] 1 rb0States #[] rb0Buckets rb0Sample rb0Tags
set_option maxHeartbeats 0 in
theorem rb0Roots : dagCheckRootsFast rb0Mask rb0Goal rb0Chart rb0Cuts rb0Witnesses (fun t s => dagRefBucket2 1 rb0States #[] (rb0Buckets 0) t s.1 s.2.1) rb0StockWords 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb0Block0 : treeBlock 0 1 rb0Check = true := by decide +kernel
theorem rb0Blocks : treeBlock 0 1 rb0Check = true := rb0Block0
theorem rb0Known : Known rb0Cuts := aonKnNil
set_option maxHeartbeats 0 in
theorem rb0Stock : Lower rb0Mask rb0StockWords rb0Goal 4 := aonDag (aonMovesNil (m:=rb0Mask) (g:=rb0Goal) (w:=64)) rb0Known (fun _ _ h => False.elim (List.not_mem_nil h)) rb0Roots rb0Blocks
def rb1Mask := 0x222200002222
abbrev rb1Goal := rbGoal &&& rb1Mask
abbrev rb1StockWords := projectDAGStock rb1Mask rbBase [2,3,5]
def rb1Fact := (rb1Mask,rb1StockWords,5,rb1Goal)
def rb1Witnesses := unpackWitnesses rb1StockWords [6665,281133,543237]
theorem rb1Stock : Lower rb1Mask rb1StockWords rb1Goal 5 := aonLift rb1Witnesses rb0Stock
def rb2Mask := 0x303000003030
abbrev rb2Goal := rbGoal &&& rb2Mask
abbrev rb2StockWords := projectDAGStock rb2Mask rbBase [0,3,5]
def rb2Fact := (rb2Mask,rb2StockWords,6,rb2Goal)
def rb2Cuts : List FBnd := [rb0Fact]
def rb2NodeCuts := decodeCutList rb2Cuts.toArray 0x15 2 2 1
def rb2Streams : Array Nat := #[0xff00,0x30,0x30]
def rb2Chart : Option FC24 := some ⟨[37,13,4,12,36,44,37,37,37,37,37,37,45,5,45,45,45,45,45,45,45,45,45,45],rfl⟩
def rb2Sample := (0x168b05a25028945a0d028340a04,6)
def rb2Witnesses := unpackWitnesses rb2StockWords [22573,281133,543237]
def rb2Buckets := dagExtractBucket2 0x61 0x16202c50007 4 2 11 2 1
def rb2Data := decodeNode 2 13 0x62058a201c
def rb2Tags := dagTraceTags rb2Mask 6 (dagTagBases rb2StockWords 0x3899e 0x34d3f 6) 5 rb2Data
def rb2States := dagTrace rb2Mask rb2StockWords 5 rb2Data
def rb2Check := dagCheckNodeFast rb2Mask rb2Goal rb2Chart rb2NodeCuts 0 0 rb2Streams 3 rb2States #[] rb2Buckets rb2Sample rb2Tags
set_option maxHeartbeats 0 in
theorem rb2Roots : dagCheckRootsFast rb2Mask rb2Goal rb2Chart rb2Cuts rb2Witnesses (fun t s => dagRefBucket2 3 rb2States #[] (rb2Buckets 0) t s.1 s.2.1) rb2StockWords 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb2Block0 : treeBlock 0 3 rb2Check = true := by decide +kernel
theorem rb2Blocks : treeBlock 0 3 rb2Check = true := rb2Block0
theorem rb2Known : Known rb2Cuts := extendKnown (aonKnNil) rb0Stock
set_option maxHeartbeats 0 in
theorem rb2Stock : Lower rb2Mask rb2StockWords rb2Goal 6 := aonDag (aonMovesNil (m:=rb2Mask) (g:=rb2Goal) (w:=64)) rb2Known aonDecodeSub rb2Roots rb2Blocks
def rb3Mask := 0x2020202020202020
abbrev rb3Goal := rbGoal &&& rb3Mask
abbrev rb3StockWords := projectDAGStock rb3Mask rbBase [3,4,5]
def rb3Fact := (rb3Mask,rb3StockWords,5,rb3Goal)
def rb3Witnesses := unpackWitnesses rb3StockWords [18989,551445,293421]
theorem rb3Stock : Lower rb3Mask rb3StockWords rb3Goal 5 := aonLift rb3Witnesses rb0Stock
def rb4Mask := 0x333300003333
abbrev rb4Goal := rbGoal &&& rb4Mask
abbrev rb4StockWords := projectDAGStock rb4Mask rbBase [0,2,3,5]
def rb4Fact := (rb4Mask,rb4StockWords,8,rb4Goal)
def rb4Cuts : List FBnd := [rb2Fact,rb1Fact]
def rb4NodeCuts := decodeCutList rb4Cuts.toArray 0x96999999696666669 4 2 2
def rb4Streams : Array Nat := #[0x3c0771,0x3fd55400,0xd0,0xd0,0x6aa03d7,0x346,0x2c,0xc1554be3,0x68b6,0x2dd,0x19,0xf071f1c,0x1b49,0x7e37fc7,0xf071f1c,0x68,0x7e1ffc7]
def rb4Chart : Option FC24 := some ⟨[33,13,4,36,12,37,44,33,33,33,33,33,45,32,5,8,9,40,0,41,1,45,45,45],rfl⟩
def rb4Sample := (0x168b0502c148844021008845a0d048340a0d028100004,10)
def rb4Witnesses := unpackWitnesses rb4StockWords [22573,284712,543277,805381]
def rb4Buckets := dagExtractBucket2 0x9b00917b007100620000520000420f01 0x18c9433143c038a32424c94231430038a018264b080081a4b050080e4b02620424b4e92c35884b6201c094401904020000f 8 3 12 5 1
def rb4Data := decodeNode 5 17 0x125a100e7c9605884201cc620080c2a4b1001080250c9614020a032192c131008020201e0
def rb4Tags := dagTraceTags rb4Mask 10 (dagTagBases rb4StockWords 0xf831cc7cfc 0xf439885abe 10) 7 rb4Data
def rb4States := dagTrace rb4Mask rb4StockWords 7 rb4Data
def rb4Check := dagCheckNodeFast rb4Mask rb4Goal rb4Chart rb4NodeCuts 0 0 rb4Streams 17 rb4States #[] rb4Buckets rb4Sample rb4Tags
set_option maxHeartbeats 0 in
theorem rb4Roots : dagCheckRootsFast rb4Mask rb4Goal rb4Chart rb4Cuts rb4Witnesses (fun t s => dagRefBucket2 17 rb4States #[] (rb4Buckets 0) t s.1 s.2.1) rb4StockWords 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb4Block0 : treeBlock 0 16 rb4Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb4Block16 : treeBlock 16 1 rb4Check = true := by decide +kernel
theorem rb4Verified : treeBlock 0 17 rb4Check = true := (@treeBlock_merge 0 16 1 rb4Check rb4Block0 rb4Block16)
theorem rb4Blocks : treeBlock 0 17 rb4Check = true := rb4Verified
theorem rb4Known : Known rb4Cuts := extendKnown (extendKnown (aonKnNil) rb1Stock) rb2Stock
set_option maxHeartbeats 0 in
theorem rb4Stock : Lower rb4Mask rb4StockWords rb4Goal 8 := aonDag (aonMovesNil (m:=rb4Mask) (g:=rb4Goal) (w:=64)) rb4Known aonDecodeSub rb4Roots rb4Blocks
def rb5Mask := 0x303030303030303
abbrev rb5Goal := rbGoal &&& rb5Mask
abbrev rb5StockWords := projectDAGStock rb5Mask rbBase [0,3,4,5]
def rb5Fact := (rb5Mask,rb5StockWords,6,rb5Goal)
def rb5Cuts : List FBnd := []
def rb5Chart : Option FC24 := some ⟨[33,24,57,48,16,49,56,33,33,33,33,33,17,32,41,25,0,40,9,1,8,17,17,17],rfl⟩
def rb5Sample := (0x148e43239148844021008843218088400010,8)
def rb5Witnesses := unpackWitnesses rb5StockWords [16928,553513,279081,815641]
def rb5Buckets := dagExtractBucket2 0x1 0xf 2 1 4 1 1
def rb5Data := decodeNode 1 5 0x1e
def rb5Tags := dagTraceTags rb5Mask 8 (dagTagBases rb5StockWords 0xf8c7c4f8 0xb046e4ee 8) 5 rb5Data
def rb5States := dagTrace rb5Mask rb5StockWords 5 rb5Data
def rb5Check := dagCheckNodeFast rb5Mask rb5Goal rb5Chart (fun _ => []) 0 0 #[] 1 rb5States #[] rb5Buckets rb5Sample rb5Tags
set_option maxHeartbeats 0 in
theorem rb5Roots : dagCheckRootsFast rb5Mask rb5Goal rb5Chart rb5Cuts rb5Witnesses (fun t s => dagRefBucket2 1 rb5States #[] (rb5Buckets 0) t s.1 s.2.1) rb5StockWords 5 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb5Block0 : treeBlock 0 1 rb5Check = true := by decide +kernel
theorem rb5Blocks : treeBlock 0 1 rb5Check = true := rb5Block0
theorem rb5Known : Known rb5Cuts := aonKnNil
set_option maxHeartbeats 0 in
theorem rb5Stock : Lower rb5Mask rb5StockWords rb5Goal 6 := aonDag (aonMovesNil (m:=rb5Mask) (g:=rb5Goal) (w:=64)) rb5Known (fun _ _ h => False.elim (List.not_mem_nil h)) rb5Roots rb5Blocks
def rb6Mask := 0x2222222222222222
abbrev rb6Goal := rbGoal &&& rb6Mask
abbrev rb6StockWords := projectDAGStock rb6Mask rbBase [2,3,4,5]
def rb6Fact := (rb6Mask,rb6StockWords,6,rb6Goal)
def rb6Witnesses := unpackWitnesses rb6StockWords [14873,281133,815641,555565]
theorem rb6Stock : Lower rb6Mask rb6StockWords rb6Goal 6 := aonLift rb6Witnesses rb3Stock
def rb7Mask := 0x3030303030303030
abbrev rb7Goal := rbGoal &&& rb7Mask
abbrev rb7StockWords := projectDAGStock rb7Mask rbBase [0,3,4,5]
def rb7Fact := (rb7Mask,rb7StockWords,7,rb7Goal)
def rb7Witnesses := unpackWitnesses rb7StockWords [22573,281133,813589,555565]
theorem rb7Stock : Lower rb7Mask rb7StockWords rb7Goal 7 := aonLift rb7Witnesses rb2Stock
def rb8Mask := 0x3300330033003300
abbrev rb8Goal := rbGoal &&& rb8Mask
abbrev rb8StockWords := projectDAGStock rb8Mask rbBase [0,2,4,5]
def rb8Fact := (rb8Mask,rb8StockWords,7,rb8Goal)
def rb8Cuts : List FBnd := []
def rb8Chart : Option FC24 := some ⟨[57,13,24,44,12,56,61,29,28,60,57,57,25,45,40,8,41,9,25,25,25,25,25,25],rfl⟩
def rb8Sample := (0x5a3d0c8e43238168b0502c0c8743218040605a0d,9)
def rb8Witnesses := unpackWitnesses rb8StockWords [284712,815641,22573,555565]
def rb8Buckets := dagExtractBucket2 0x301 0x492c302720251008000f 6 3 12 3 1
def rb8Data := decodeNode 3 15 0x4961027204a40208078
def rb8Tags := dagTraceTags rb8Mask 9 (dagTagBases rb8StockWords 0xf873a7389 0x98b3243ed 9) 6 rb8Data
def rb8States := dagTrace rb8Mask rb8StockWords 6 rb8Data
def rb8Check := dagCheckNodeFast rb8Mask rb8Goal rb8Chart (fun _ => []) 0 0 #[] 5 rb8States #[] rb8Buckets rb8Sample rb8Tags
set_option maxHeartbeats 0 in
theorem rb8Roots : dagCheckRootsFast rb8Mask rb8Goal rb8Chart rb8Cuts rb8Witnesses (fun t s => dagRefBucket2 5 rb8States #[] (rb8Buckets 0) t s.1 s.2.1) rb8StockWords 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb8Block0 : treeBlock 0 5 rb8Check = true := by decide +kernel
theorem rb8Blocks : treeBlock 0 5 rb8Check = true := rb8Block0
theorem rb8Known : Known rb8Cuts := aonKnNil
set_option maxHeartbeats 0 in
theorem rb8Stock : Lower rb8Mask rb8StockWords rb8Goal 7 := aonDag (aonMovesNil (m:=rb8Mask) (g:=rb8Goal) (w:=64)) rb8Known (fun _ _ h => False.elim (List.not_mem_nil h)) rb8Roots rb8Blocks
def rb9Mask := 0x3333333333333333
abbrev rb9Goal := rbGoal &&& rb9Mask
abbrev rb9StockWords := projectDAGStock rb9Mask rbBase [0,2,3,4,5]
def rb9Cuts : List FBnd := [rb4Fact,rb7Fact,rb8Fact,rb2Fact,rb5Fact,rb6Fact,rb1Fact,rb3Fact,rb0Fact]
def rb9NodeCuts := decodeCutList rb9Cuts.toArray 0x341053916534100013000130021305813000840005400054005340635400045063450000900349000090000900006000010032105391000010000105381003210034100013002310008400025003540000900349000000032100000000010581325319653210000107341053196534100021073410034105381653410395405391053190031407341000190004100041002130001307413061350059305213000130014300003000390021307314000230001305381653410021300003000030058100003000000059305813000390023107413004130581305813654130935405813051390041300593002130018300593002130581307413071430021300593058130583105931651430003900039002130023100031000310013400341004310059300213004130083400039004390001300139000130003103854000590058405384058340038405384000090008405384000090008400084008340853400834000090052900029000840853400354035940854300534008540058406354003940035900045000390000900029003540635400054000540538400084006340635400384006540038400634005340753400834000090008406534058340083400634065340083400039008340835400534035940003200023000540953400043000040054300034000340358400395063450000500003000540075306354063150065400394000350053400054000590034500039003290053408354003840853400039005340083403845038450035400854000090000900519003848531400019000140039400094000940854308534009340854300034003940003900034008540835400059000090054900014000390043900349000090003900009005390053900039000090000900039000390000900539004930003900439000590000900009003490231905319000950329500001023910531900319043190091300593009130291300231000090000900009000950325900095053190000900009000060000900009000090539105319000390000900384000840083400384000390008400539005810001600319000390000900059000060000603519000010001500001053810032100019001390073105139009130013900139000310000900009000390003900085003950003900539000390003900009000390005900019053910031900913000390008500006005930093100009000090000900009000090009300039000090000900009000090000900058000950035900009000430000900009000390000900009005910007105319000950039500001000050085100009000070531900000000010000100008000000006100391000190018300031000190000100001000090001800391000010000105381000210008102381000190001903219000090000952319035195321900009000810006100391000190000900009000190003900009000390000900009053190531900019000190039100319000190091305193000430281300319023190005900009000090000900019000090000903219005930019300039001930003900593005930053900039000390003900039005390003900039000390019302913002310031900713000930053900091001390064300519028130000900395002590053900093000390000900009005390003900009005430581300534003540523105391053190019305193000130053905713005390003900539000390003900519000390003905813002310051900095000950000700539000910000900519000010059100019000190001900009000090000900009000090053800095000090005900009000090001900009000190000900009000090000900085005390000900009000090000900009000080000900038000390000900009000090000900539000910002100009000090000500003000590009105391000190000900058000950005900231000390003900009000340039100009000390007100519000950039500031009310031900031003190031900009000090003900009000090031900009000090003900009000390000900039000090000300021000390000100021000390000900000000340009300003000390019300013009310003100001000040635400054053640006400064065340063400634063540036400634003640005400364000640006400634006340036400064000640036400364000640003403584000090000900009000090000900009000090006404359034590000904593054390000900059000090003900009000090005900009000090000900009003950000900835003950035900059034590035902319000090321900039000390003900039005930219300063005390213900039000390059302193000390000900039005930003902139003590053900059005390003900039000390000900009000390000900039001390003900039000930000000039000390003900059000390003900009000090000900009003190003900039000390000900039000930000900039000590000900009000090003900093000000000600039000090000900059000390000900018003190001900039000090000900009000090000900039000090003900039000390003900039000390009300039000390009300039000390053900539000090003900039000390000900039000390031900319000390003900039000390013900319000390003900139003190003900039000090000900009000090000900009000090003900359000590000900000000060003900039000070053905139000090003900093000390513900039000090000900009000390003905319000000000600039000390003900009000090000700039000090000900039000090000900009000030006300093000390003900093000090003900039000090000900009000390000600009000060000900009000090000900009000090000900039000090003900009000090003900009000390003900039005390003900039000730003900039000390003900039000000003900039000390003900039000390000900039000390003900009000090003900039000930003900039000390003900039000390003900039000090003900039000390000900039000390003900009000590053903219053910059300095003950008500539003910000905319000010539100591003590031900319000190001900193005930091300093003910000300591005930000000000005390091305193003590013900213001930009300593051390059300913008310003100391001390009300831000390009300009000310000900039000090000900009000390000900039000390000900039000950003900359000390000900039000090003900039000090003800039000390000900001003590007500009003950003900539000390035900059000590003900019000090003900219000070053900139000090003900009000390053900093000390013900359000390031900007000060003900009000390000900009000090000900009000030009300039000390009300009000090003900039000090000900009000090000900009000390003900039000090000900009000090003900039000390000300593000930035900039000830059300039000730003900039001390003900039000390009300039000030009300039000390003900039000390003900039000000008300039000390000900039000390003900039000390003900039000090003900039000390003900009000090000900009005390003900009000090000900059000090003900039000390003900039000090003900039000090003900039000090000900039000390000100001 20 4 5
def rb9Streams : Array Nat := #[0,0,0xcc13100000000240,0x19813100000,0x6183,0x3060,0xcc0269980c30,0x198006606008,0x60,0x19310660924,0x1004c19800,0x330,0x61330260660c,0xc180c014a,0x60a,0x6606618000000020,0x33051404000,0x330330c00000,0xc63344,0x600,0xcc0cc300000,0xc0,0xcc09999800,0xc63371c092,0xc01800c,0xc0,0x330330c00000000,0x18c6661800,0xc626600,0x30c004,0x66098800080000,0xcc13100000,0xc0,0x3302699800,0x606002,0x52001,0x3302610000,0x61898,0x6022,0xcc02698c00,0x33,0x660984c0000,0x6662a9533319831,0x19999a666,0,0x334c4,0x331,0x18c460330c0,0x61861330,0x1998306602aa2aa,0xc08,0x19aa802000,0x33034c69999a,0x333,0x19a6800000,0x30aa,0x1984c6180,0xd1a60cc604c98ccc6,0xc699a63333264c66,0xccc5545d5551460a23041,0x3130531200,0x61918,0x4634633,0x631119860,0x3335043734399aa26a,0x19999a666,0x33460,0x63390468080,0x33034c69999a,0x6669851733334,0x633,0xd35348010,0x3501,0xcc006640c000000,0x66001981800,0x180,0x330003330,0xcc01818,0xcc4cc0,0x660661800000200,0xcc14500000,0x19830,0x61800c,0xc0,0,0x660330cc0000,0x186330330c0,0x186184cc0,0x66618c180d3132,0x180,0x300,0x66632333231a8d,0x69a2200,0x6666998cc666663,0xc533308ccc,0x33330cc,0x33333000000,0x3303,0x300c,0x30cc180000,0x300c6,0x1984cc0,0xc660c631981998cc66666,0xcc6666333333326333,0x19999866,0x1833333,0x3331306e666630c306300,0x6182660,0xc6201d40,0xcccce6318ccc6669a6,0x6666998cc666663,0x14c99984cc4c,0x66698c98cce66663,0x66999980060,0x6603,0xc0c26600,0x19833331800,0x33339a66333330c98ccc,0xcc666633331998664ce66,0xc33333,0x661998cc18e60c1,0x3330ccc130134c6632,0xcccccc000000,0x198cc3310c1319998c6,0xcc0cc30000000040,0x2604cd100,0xc63344048,0x18c75024,0x18601808c,0x3331349c21b98e61061,0x18c6660183200,0xcccccdc3306505,0x199980c00,0x1998d199a,0x1998cdcc333329998ccd,0x666666666,0x1830330c0,0x3333333199994c86,0x6680c60,0x66666633330ccccd,0xccc199800,0x66000514080000,0x60d5400,0x33000cc030000000,0x31800098,0x631998600,0xcc0d33000,0x3330ccc60461ba983061,0x318099800,0x66661991185,0xc3131800,0xc318,0x333198ccc9a6,0x6613300,0x3000330c000000,0x1830014,0x30330c00000,0x300,0x180,0x31986686000,0x330030,0x52a,0x19986306666198c0,0xcccccd4c63190,0xc30024,0xccc73333372626,0xccd34ccd3066,0x3318ccc1349991c09,0xcc266698dcd,0x198ccc66631a66a3199999a6,0x31999998d319ccdcd,0xcd404ccd06666683300e707,0xcc64333335574c2,0x3333a2566666675,0x3334cc317334c,0x199a69999a3186,0x631999191a74,0x323318ce30ccc,0x33555c754546211994141,0xce0d040,0x66eeb851b33334,0x19a846b9999a3373333334666e666,0x198c98c6698667333333333,0,0,0x1998cccccc1a66b9a,0xd18686b9999a6,0xccccccc66,0x66e66699999a4,0x199a669999a186,0xcc39a8038ccd0cc3999a0cc,0xccc3339a697339a,0x33133262ee,0x2481,0xcc63330481331998a,0xccc66634ae6331,0x333226e6668c318319860c1,0x6300ea0,0x631a266b9999a,0x199990dcdb35,0xc63333199998c666666,0x12e663331a9cd66,0xcc660c663319983303,0xcc19998ccccc66666666333331937334ccd,0xcc6666330c99cc6633,0x666661,0x3330c66232e35,0x34c66,0x198cccccc1ab9a,0x931ccdb333346,0x80d8e,0x1981986601c000000480,0xcc0cc33008000,0xcc0cc3300000,0xcc09999800,0x3304c40000030000,0xcc13100000,0xc0,0xc0c0492,0x54a82828,0xcc14280800,0x19800003303,0xa080802833,0x6148820503,0x660a1404000,0xc442990,0x19aa82020040,0xcc2910c4,0x18513,0x34a8518a60cca319a,0x34c131a633344d3,0x66098400000000,0x3302610000c0,0xc0c60c3,0x3,0x30c4c46,0x18304,0x33009a63018618,0x33,0x19304866098c0,0xc66234,0x80260cc00,0x99998c,0x18622,0x184c604c0cc0c,0,0xc62608606,0x60c06022,0xc98298901841000,0xc4c14c481888c,0xc32330,0x463463333,0x4482698c0c,0x233330cc,0x6323182398246,0x19800cc81980000000,0x19899830,0x330330cc0000004800,0,0x6604c40000,0x180,0x66000003303,0x18302,0x1803333,0x186618301303,0x66003300c00,0x19806,0x660318,0x33000019833,0xcc333318c18cc6633,0x61833,0x6306,0x6666666,0x18c603,0x19999998,0x180ccc0301303,0x1980cc3180000,0x30c0,0x30c660661980,0x30c3099980,0x199863066034c4a,0x60c0,0x33319199998c6352,0xd34440c0,0x6666998cc66666633,0xc533308cc66666,0x66661a66,0x1999866666,0xcccccc01800600,0xc330600000,0x1806,0x661330630,0x6183,0xcc660c630cc1998cc66,0xcc6666333333333263,0x183333333,0x66030c00000000,0x66000cc0c018,0x1866184c0c8c4,0x180ccc0981860,0x1830008c,0xcc666,0,0x33313066e6666630ec3063330c18,0x660134cc00,0x3300030c13333,0x3330c006618,0x660c,0xcccc666633333,0xc304ccc0,0xcccce6358cccc666669a6,0x6666998cc66666633,0x532666133466666,0xc0c2660630,0x3306666300c30,0x33339a66b3333330c98c66,0xcc666633199998664ce,0xc33333,0xcc02666030303000,0x330004cccc0c,0xcc666,0,0x330330c000000000,0xc6306884,0x18c1d44,0xc0c004,0xcc0cc30000000000,0x63180cc0,0xcc0cc300000,0xc0,0x31986661800,0x18666600000,0xc0,0x60ccc4cc000,0x18600028,0x39,0xcccccc33330cd57,0x1830666188c6,0x3333018304,0x6666666618ccdccccd,0x1998c6666668d37,0x1981986602000,0x6019998c64,0x1981986602000,0x66019984,0x306619981b9930ccccc6,0x318cccccce6986666,0x33000000cc0c0009,0x306028c0,0x18c,0x330333008,0x18001999999864,0xccc4d11818ccc0ccc2a0a9,0xcccc300c00,0x199a666619cccccd,0x1998d30cccce68cd,0x6330ccc32480,0x3066198030c64,0xcccccd4c60c6a469,0x1a681884,0x1998c66666199999995,0x32699999898,0x66660cc32480,0xc66181801981982409,0x183318199a464,0x330001450000000,0xcc5500000,0xc06aa800,0x19800330060000000,0xc600c014c,0x1830,0xcc0cc300000,0xc0,0x31986661800,0x198198600000,0x33019a6600c30,0x1,0xccccc66333398ccccd,0x666666698,0xc18,0x18313318c,0x683,0x300199800,0x660,0x1999a666618ccccccd,0x6666666333,0,0xc84cc666466,0x326300c0c,0x661999806000,0x3198c,0x60198ccc30c,0x190c663,0x198666064c4d32,0x660,0x646633332663518d,0x8413460c,0xc0cc19806000,0x180000198330200,0x30308c,0x32,0x33066630c18c3730ccc0c19,0x30330c00000,0x300,0x180,0xc1998066660c,0x18184c60c0,0x60ccc4ccc61818,0x3188,0x309980630c,0x3318ccc3333319a69a6,0x1998cc669a1999998cd,0,0x4c4cc666466,0x199984c0cc6180,0x64cc060c,0x3333326333333732630c6,0x306660030260660206,0x1980019860000000,0x300014,0xcc0cc300000,0xc0,0xc6619a1800,0x330330c00060080000,0x618c300098cc,0xc630330c60601c6090730,0xc633301064618d0,0xc604cc606038c1030,0x6301cd030c68,0x6660c0c70c633ac669894ca,0x66618c18c06661aa6,0x19998ccd5c18c90,0x1830092,0x30,0x61831811980,0xccc64666666e06666666e0d998d49064,0x33190ccc3199aab8,0x1a691018208312048,0x6486600894,0xccd33198cccccdd3330ccccccdd34ccccb3,0x198c98c6698667333333333333,0xccccc66666334cccd,0x326613328ccccdc33305333370b3,0x1998334d349ab8cc0,0x33330000060800000,0x618c460018cc,0xcc2660186060c0c10,0x61804c3310c,0x3198318c8cccc63193b319c663318ccccccc66,0xcc660c60cc198cc666666,0xc666663331999a66666666335cceccce6318cccc6,0x3319998ccc66619cc9a66,0x18666210c19c475a,0x198198600000080400,0x601002e,0x199a9b99b9ae0c04cd533191830,0x1998cccc626eba,0xcc18033060cc0000000,0x199a9999a66004cd53311870,0x60006661980000000,0x30330c00000,0x300,0x180,0x660054,0x330330cc0000000c,0xcc0000066030600c,0x30030632,0x1980000198330060c,0x330330cc0008040000,0x19800cc066000000c,0x3330d630c661cc3b319c698931aa,0x663267331d99999d83998d5d25c,0x333333000003060000,0x198cc6230667318ceb4c66332331a66,0x18cccc998cecccc699db9999cc8c64d,0x1980000013131,0x3300600000033033,0x618001986,0x1806,0x6600000cc3,0x3300600c00019833,0x6000019833,0xc6,0x1985998b0003371cd331335cd,0xc0c6668a2,0x330013131,0xcc004c13304dc,0xc66034cccc17,0xcc0133130cc4cc,0x19984ccc3313,0xcc1cccc1ccccc0c0004cc5335371,0x63300dccccc0ba,0x18cc11a99a03a,0x198004d31,0xcc0133130cc34cc,0x1866034cc730d3,0xc668,0x198013310dc5cc,0x4cc13330d1d,0x60199986606e66600005331335331,0xccc2cccc1cc9a6,0x189806e662606e6,0x3300600039981b9a02874c,0x3260c250434c66680a1ed,0x3300600c1330d30cc0c34cc,0xcc01331318cc4cc,0xccc1818064cc663981acd3,0xcc0cccaa,0x6662cccc19cca6,0x6333,0,0x1,0xc6666639999dcd5,0x333533334ccccd33000,0xccccccdccc666a63188,0x300a,0x3333331998,0x33335306,0x6666666663333333313,0,0x186000c6,0x301a,0x19989999999998666,0x319998c,0x666666666666193,0x33330d333333333333,0x666666663,0x318000cc6,0xc032,0x3006,0x183018666619a666,0x186,0xcc63331986666699a,0x6006,0x60180cc6,0x66618cc19998dccc6031,0x6180318c06,0xc60001986,0xccc663331999a6,0x1806,0x183000ccc6,0x198c633066633734409,0x3348cc66666e6,0x198ccc666663334cccc66666666,0x6999999999b99986333,0x19866663333319999986666666737335,0x333333199998cd49,0x1998c666198cae9,0x698c63,0x6664e6666666618d,0xc66699a,0x19999999998ccc698,0x61800306,0x19984ccc19a34dcd,0x3333330cccccd3333,0x1806,0x6663198cccccccd33,0xcccccc33330d34d,0x19998ccce69a66666,0x199864618cc18666660cccd3331,0xccc6666633190c9,0x3334ccccc,0xcc01800000033033,0x66666669230cc18cc5106662333,0x30cc6618cc6dae9,0xcc33331999998ccccccc6666664d3333,0x33333333333331333333,0x666666663,0xccccc,0x3000006603,0xc,0x333333266666666,0x333332619a666663334cccccc66666666333,0x66666666666639333,0x660c00000006603,0x66000003303,0x30cc333,0x60c0661999866666666,0xcccc3333330cccd3,0xccc666662,0x66,0x199998,0x18c6,0x60333,0x330cccc060,0x330cccc00,0x6660c3306300cc0ccccccccc333333,0xcc633319999863999a6,0x333331,0xc000006603,0x186,0x33330ccccccc319866,0x33000006003303,0x33060ccc66031,0x1980cccc0000,0x30663303130ccccc6,0x6600c0001980cc6000c,0x660c00000003306033,0x199863033311980c98ccc4cd33,0x33000003303,0x3330ccd1130d,0x66732,0xc00600000066603,0xc000006603,0x300c6,0xc,0xc630,0x31860cc66409,0xc18ccc0918cccca,0x66644331830cc660333333433,0xcccd0d74ccd,0x63319998ccc666666,0x48cc666668e333,0x60c618661999986666,0x660ccccc66666633333331999934cd33333,0xcc633199999998663a6,0xc3333,0x19863333346519,0x1a333,0x1064e6663333333,0x31344ccc9999994ccccc373,0xcd4c65199a3333334333333333537373b06,0x604600,0x302,0x6664c19cccccccd3,0x6180066a,0x30a,0x3318cd199999983a9a,0x19999998cccc666630a,0x30c006ea,0xc6466646eed8,0xccc633331999999d5,0xc98cc6619998,0x19b99998cccd4db066666,0x3333373333319999b99999a9a98,0xccccccd25ccd55517318760cc63317128,0x30c33330ccc62d9d,0x19869a6933332666666664ccccccc37373b3,0xccdccccccccccc664d333,0x199999986734cccd,0xccccd4d4c3331998d1b9d999a3333731999a33333,0x6669ae61980c,0xcc0cc300000,0x182,0x333333333333326393,0x6600c0000003303,0x1980000cc3,0x34c40cc6103266633333303333333,0xcccccd4c33520c9,0xccc34ccd31319843333330ccc2606e1,0x1998646199a6662330619319999834dcdd33,0x66633333198cb9329,0x6600c0000006603,0xcd4cccd333334cccccccd4eccc60387038,0x6664e666333330633,0x1999a99993870cccc,0x66a9ab8e3130633170199b8333,0x330ccc99998d3333333319a6666666666333333333,0xcccccccccd4c7198cd,0x669a666999999998666,0x198735306666998333334ccccccccd333,0x3373337318663199c0cccc33332280a7,0x698993333332999999986e66664ccccccccccccd,0xd331999a66666666333333336cccdc63337373333333,0xd4038026a053515,0x28000802833,0x6600c028a020000,0xcc5500000,0x19828a00070080000,0x32550640c8,0x1a508c260cca319a,0x332a3319999463,0xcd54000000,0xccc19986aa955433037230cc0cc98,0x34c266999868ba6,0x6682e69999a09a6,0x660c2a800080000,0x4c380a0c4d4354cd03134cc,0x1a508c260cca319a,0x69831c1319a633340c4d3,0x34c266999868ba6,0x32499acd2338186518,0x60cc0000019833,0x33000019833,0x660860000cc033000,0x33060066060cc000000,0xcc0cc3300000,0x19819866000600,0x330330cc0010080000,0xcc66663491ac60c666506e373774c739a,0xcd119832a0374739a,0x66666a30626cc6666a33339c25ce,0xcccc21a933333333,0x37330db330ccea49,0x68c98cd46665dce,0x899a1830c28,0x334460c66033431ba,0xc66266619994d7,0x28cc18c283466319a,0x12666331a68cc63,0xcd1733351ccccd431819876319828b8,0x699a3199933342ce,0x330600660cc000000,0x330330cc00000,0x1980cc19800000004800,0x1980cc3300000,0x66009999800,0x2266860c5418,0x30019866000,0x60c6,0x28cc18c198346633199a,0x6666998199734cd33,0x6668d,0x30cd4d,0x19800ccc198000000,0x335142666676668cc3319cfc18c65254198,0x693331999331599cdc66,0x6973335f9a5331398c66,0x19800ccc33000000,0xcc0cc3300000,0x65666693338c18ca330633334c663199a,0x323349980c698cc66,0xa330630660d3198ca6,0x34cccc066e6634ecccd330cd34cc6734d33,0x4ccc0ccc699a99,0x666198ccd3333333,0x3334cd333519cdb1,0,0x318cccc66666633333,0x666639a665cd3333,0x266698,0x180c6,0x331998cccccc6666666633333,0x331998cccccc66666666333333,0x3319833198cccccc18319,0x66333199998ccccccccc69a66a,0x67198cc66663246,0x198c6330666333334409,0xcc666333331999999866666664dcccd33,0xcc66633333319999998ccccd33,0,0x199999998,0x33331999998cccccc63,0x666666666633,0,0x1999a666666633199999cd6,0x6666633,0x3060c,0xcc6663333199998d34dcd3,0x3333330c,0xccccc66633333333,0xccc6198c66332e49,0x13066333,0x5ccc76666666618d,0x6666635,0x6e99a,0x6633063060c6666666,0x180c6,0x3333333199933333,0x306030030cc6,0x600c6,0x1999999a9998cccc3,0xc0c6,0xcc661183306330ccccc374d,0xcc6633230c9,0x334cc,0x303030633,0x330019998018,0x6000333,0x18c6,0xcc,0x60c0633313266a,0x19198cc666a46,0xcc000cccc00,0xcc01800600000cc33,0x3000001983,0xcc6,0xcc,0x69332666664cccccca66666667373333,0x1999998cccd335cccc3,0x6666666663,0x333332,0x980000983,0x4c38034e30ccd38c333334333333,0x64dccd266198318a23302663333,0xcc66186e6da69,0x18c18c6661831,0xcc668d34198c63333,0xc198cc0cc4c4cd32,0x1980cccc06000,0x18030001983330200c,0x198188c,0xd32310ccc706630ce6326637337333,0x4c00009833,0x333370cccccca130d,0x1999866699,0x33331998cccccccc8a,0xa1000001a833,0x183301800000c19833,0xcc00cc19800,0x631998cccc69a6a,0x1831c6186666a2aa,0xc0cccc933501c9,0x984d066683333419998e70e0c,0x38959998cccccccd33,0x666699a37,0xa71513098c4c2615372a3333,0x31860cc66409,0xc1998ccc66666333330dccd3,0x3333066666333333199999998cccccd330dcccd3b333,0x663333333333333333,0x333533334ccccd333000,0xcc666666666666333333333,0x60d998ddcccd33333,0x19999999866,0x6666,0xcc00d346,0x300c6,0xccc66333319a6a3333,0x334cccccccccccd3333318ce63333,0x6699999999998cc63,0xcc6666666663333734d3,0x66333319998ccc32666e66,0xcc0013131,0x130000133,0x3300099826e05cc,0x64c0533341d,0x33002621984c,0x33304ccc7313,0x3330666666330cc198c60660cc33333,0x66666663333263198,0x33555348999b99a4cc61d8318d451198,0x303330cc46e6d8d,0xc330000019833,0x33000019833,0x18618ccccc660c18ccc66333,0x19999999998,0x318330c,0xc63,0x333306666663318198cc373333330306761,0x333533334cc004cd5331,0xcc6611998769a0cc19318cc34dcdd333,0xcc6633231329,0x6198000003303,0x1800001983,0xc6,0x199983333331999998ccccc373333333531a6999aa,0x19a60c64cc666633340ceccccc60ddce318,0x4c8ccd7334666e666668cccdccccccd0ccc6333333,0x3333331999a66ba668,0x74c0719a199c668666668333333,0xcccccccc3318c619837330eccccc52029,0x64dccd198660c6283308663333,0x1333319a6e6b18,0x198ccc6666633333330dccecccccc9b999a6699a66,0x33333331999999983,0xccc66637333649,0x2633333,0x5ccd666333330633,0x6999999999999ae7666667318cc6,0x987333310c18c18,0xcc000ccc331800000,0xcc0cc3300000,0x660661980010080000,0xcc6730ce3183333180d3534c49a,0xc3018032,0x199b9830cb98ccccc66906352,0x66a633999334c12,0x186661830c18,0xccc31831980ccc31a6,0xccccc333199a619,0xcccccc000000,0x198cc18c19833198c666,0x319998cc66664c63,0xccc34ccd313334cc3181986e319819868,0x6666631998ccd3072,0xcc00cc30001800,0xc03034,0xcc0ccccc001800000,0x6323399998cc8c18c619833333198c6666,0xcdcc699999b98cccccccccc98c63,0xcc0cc300000004800,0x1,0x66066198301060003800,0xcc0cc3300000,0x330cccc00020,0xcc153015dcc3bd998a9db9d9800,0x53300153330cd537331ccdcc008,0x1986663062698d32,0x199863306602aa52,0xcd334c0375cc000,0x198cc3131a664633331a6,0xccd4c184cccd06666a84d060cac39,0x3354d4150ae66ee98e9b98000,0x3330d3526661999999333b33333098dc31,0xcc26a630163333343333935434,0x33334d340000,0xcd334c000334cc0,0x666603733330cd4cd331334c000,0x3198ccc31898ccccc6,0x33198c331860998ccc6,0xcc1999998ccccccc66666660631330dcccfcccec,0x330004c4c200e0,0x660661980701808300000,0xcc0033033000,0x198019833000,0xa66002a666190402a6e6639987,0x98111331ae6,0x3355b3356cc610733573338e0000,0x33553353322c1ccd5ccce38000,0x1980307301b8018681744,0x30637315cd457,0x18601812a,0xc98302334c666120c681d7b5d72,0xcc01899834c0e0c0cc1a6630,0x33306307666333181c61cc26d9a68,0x189a4e10dcc733326737,0xcc1cc73060090000300c0,0x26266600000,0x199a9b9bae0703335cc63061200,0xcccccd4cccccd333301a,0xc180c334a26,0x198066370a6,0x1999998666608d,0x33333330398073000266a661331,0x6018cccd42e6,0xccd4dcdd7300181999ae662c3,0xcccc330ddccc73337338a51a533b3333333998d3,0x33373313373333019,0x330ccc6462333331998d3,0x666666666666,0x66666666666,0x669b9a99a33b33330ccc6,0x66666663333330d73526,0x19802ccc02ccdc1d3301335cd,0x60c1866922,0x18d186333,0x19a9aea99b999ab999ab99b980840,0x1983061866633,0x1999a666666906666,0x19a9a80003370f666a60b73b,0x330ccc646191999a63314cccc66634d33,0x199999999999869a66,0x66666330ccccd4ccd,0x33b33b30066e6e699a6615cd0000,0x1a64621998e664cc6e66e66664cce66e66666,0x31b99999371999a6633333333339b993334db3,0x28a04398147,0x33051400000030080,0xc00d515540007331dccd4c7,0xa0ccc14f66,0x541cccc46,0x50801a98e60351ccc,0x3054473199806ab73,0x50ccc14f66,0xcc000130131,0x660661980060000600c0,0xcc18000733060373423074c,0x63099480218c9999a0a41ed,0x31ba9406e863333,0xc66446e6682,0xcc1ccc39999818001331335331,0xc606666682e6,0x660033337330cc0001335331331,0x3306662732766,0x133039998466,0x60cc06030998698318cc34cc,0x600cc6300c98c66606339acd3,0x60661994a,0x1346634c63333,0x6619989a73366,0x186660230dd4ccc664d,0x198198661200c0000300c0,0xcc0cc300000,0x182,0x199a9999a663003334cc3208300,0xccd4ccccd306732,0x66060333733066000266a661331,0xc18cc573366,0x300198660ddcc4c4cd5d,0x61b9a8,0xccc3181998e66666399b999a6266a69a,0x198c9a73341cccc6666635731b96,0x66666600edcdcd334cc5734000,0x3319846661ba6998ccc99a6666331306666,0x3199998cc9999999999339b8b3,0x6600026261,0x60661980000000c00c10,0xc0030818e,0x6018,0x66003001b9981c14d074c,0x18294c300cd31829a1ed,0x650237319a03a,0xcc0026261,0x330009813304c,0xc180c,0x31980698edc13,0x33002610cc4c,0x300c,0x6660998c7b13,0x307333073337030000998a66a661,0x18cc01b98ed02e6,0xc30134c666f66,0x66000984e619874c,0x33001332,0x33333037331a6966173,0x2aa,0xcd4ccd3334cc00,0x198c6330a547029,0x4cd3334cccc00d333330,0x19986306333319ce30cc0aaaaa,0x60cc333029152a,0x1980300039980c3aaaaaa,0x666666aaae6ee669ae666666669ae663000,0x33333535337333334cccccccccd3330300,0xccccc303574c6,0x1b9b99b99ae9a001,0x134ccd73730013333370,0xcccce38663066666666e1999a9ae269a,0x18cc666634d46333334d,0x663333199998d34d198ccd3,0x19833333319999998ccccd4c69a68cc37333333335,0x14050800e0,0x660a280030100000,0x1401433000,0x3333375d5c1044d4ed44cccfcdd133,0x190ccccc699999aa47b7,0x11ecccdccccccccd,0xccccd4d4c6060373b3334333733333343333,0xd330b9a66606,0x199a999a99999a6e6666666699999998c0600,0x33069834cccc1a66308b170eab90,0x19aa0c32e6333331998c195d6,0x340deccdcccd30,0x4c268333419983830d0666660,0x18ccccd1ae9866,0x338ccc66648c663,0x34c18c998cccc666606718d03733318,0x60cccccc346ba6,0x2a821cc28e661473,0xcdc7551461318cce2b8333377155dc3b3,0x69199a466a3bd8,0x660ee3b8009a802d998ee61b5b,0x335555400073773b50dcccccfccd43733,0x50666666286f6e6,0xa81eccdcccc466,0x2900d437306a1b9998350dccccc,0x3150473199998ccc0cd43373b3,0x18a930ccc99b99999933333,0xcc02404c034c000300c0,0x33530c8cccd199999a33306a666e766e66,0xccc66666666668668cd73,0,0x3333330ccc333,0xccc33335ccccd33333,0x333333331866,0x666666,0x33319a66666666660d3337333,0x330e607300734d4ec4cd33333f331ccd33,0x186333333338c6da6,0x30d4ccd30ccccd33330ccccd333333,0x198ccccc626,0x33737733318cc331999b999d998cc91427,0x4c8ccd4cd19b99999a3333333343066666,0x6663319998ccd3333,0x666666198333,0x6e66334cccd33333333346661333,0x26a00199a18333433,0x666a618066686666666833333333333503373b3,0xccc1998c669a2b8,0xccddcd4d551862060c206666ea632c3,0x331838dcc7358cccc3733254554,0xa600668660cd0ccccc3340ccccc,0x4d3303333199998ccd07333,0x15400,0x34d334c00cd3330,0x66318cc104998ca6,0xcccccd4cd34cccccccd3300037335333b330,0x44dcccd0630633334663,0x3342668cc60c63521998655550dccc3b3,0xc3330cccc4736ccd,0x330330cc00006d55ccc7331757,0x198398387034c4cd4ed33331cccfccd33,0xc633333333866da6,0xdccc33533134ccccc3334ccc0c334cccc,0x39999a699999999819cd3b3,0xd33333,0x6619a6269998669980cdccd4ecfcc,0x24ccccc4dcd6,0x3334ccccccc0dcd3b3,0,0x7731cd4cc4d33331cd330773353b3f3,0x133334e63fb34e6b198,0x4a37b33733186,0x318cccc6666663333,0,0x663331999998ccccccccc3333333333333330dcccd333,0,0x33198318c9cccc8c60cc198cc66666,0x18301986333330c66666,0x33198c4663331a666330ccccd3330dd3334d3,0xcccccd2199999a33333346666,0xcc018009983130cc34cc,0xd32664cccc999999994cccccccccc373333333,0x984034186666830cccccd0cccccc,0x1b99866a66326999998c6669998334cccc,0x1d,0x3333066666333333199999998cccccd330dcccd3b3,0xccc3333333333333333333333333,0x6633333333333333333333,0x8983998db3198633,0x633333333333333199999999999cd33,0x63333333333333333333,0x199999999986,0x1981986600300300000,0xcc0000198033,0x6333319999ae669998ccccc66333,0xc633199999986333,0x333533334cc003334cc32038b0,0x33534cccccc00cccccc3,0x63998caa766633,0xc666637333333333198ccc1993333,0xcccc999999999933,0xd13186,0xcccc60c04cc66198d3,0x333530cc68ccd1999999a33333066a6e766e666,0x1a63333333333334666660d73333,0x4cc1999866,0x69988066333331999a33333,0xccdccc334d4ec4d3333f30cd33,0x199998ccd06736d,0x31866e669a66666666660cd333]
def rb9Chart : Option FC24 := some ⟨[33,13,16,57,4,28,56,44,12,53,49,24,45,21,32,25,8,40,0,17,5,41,9,1],rfl⟩
def rb9Sample := (0x168f4323d0a8f45a3c0a8f05a39148e450390c8e42239048e45038100e03238048e05a350a8d432310a8c42231100c03230168b0522c140b0402c168945225100942a25028945a24140904024028900024168845221140844021048840a210088400210c8742a1d028745a1c0c8702a1c0287032180486010180a8502210000405a0d04834100d028345a0c14030100c0a8100a04008100004,68)
def rb9Witnesses := unpackWitnesses rb9StockWords [22573,284712,543277,1077785,817709]
def rb9Buckets := dagExtractBucket2 0x8720a1ac78690800008670a19428640400000000218820000217c38581c00008550c00008530a14810000213c300002138184b0e0fcc814ac00000000204c100000000081204000081106040180d0e030180228000080105ff057e269f8417e005f70400001f6c10000000007d80df5c100001f5427c63df1417c405ef867ac49eac100001ea817a90400007a511e68b79904000000001e48779104000078e0c000078c08000000001e2c100000000078a05e18477c29dec176a45da4100000000000001d98376504000076309d60b00001d54300000000074f18000074e05d34174c04000074a08000074809d00800001cf827275dc98172505c80571f04000071918000071709c58171505c5017110c000071005c2476f359bc426ef09ba460000000006e510000000001b88300001b8416de0db5c700001b5816d50400006d309b4036c52db10100001b0c100001b08100001b00200001af826bc09ae0400001adc16b509a95000000000000001a84400000000000001a78300001a6c300001a6816970da58169505a24c00001a1c200000000000001a103683059f0767a099e41678040000677059c8567008000066f0599890000199416620d98410000000000000197830000196456580400006560800000000000006540993080000192826374c0000000000000000000000632158c4163004000062e080000000018b026203000000000186c50000000006161400000000000000000000000000000006101800000000000000000183825f9557d445f20d7c025ef0400005ee0400005eb0c0000000000000000017a815e12400005e00577825dc0800000000176c15ca4571c35c60400005c50400005bb2800005b9096e015b7056d425b20d6c415af096b815ac096a825a90569c25a60569020000168825a10567830000167410000166c259a0565c30000165030000164c15920562c70000000000000162030000000005870400005860400000000160c3000015e0b5615d56c655a0400005590554c655205544154920000054804000000000000054704000054310000054204000000001500253a180000538094dc1536040000000014cc352f10000052e054b0252a080000000014a41000014a0152608000051d24000051b0946420000146010000145c151508000051014000000001438200001434150b0800005080d41c1000014103000000000502080000000013fc34f2340000000000000000013c414ef080000000013b034e12d32194c70531814c50530050000000004bd0c00004bc052ec1000012e034b7040000000012d030000000004b3052ac80000000004a90800004a80400004a50c00000000000004a40527470000000000000126834990525c2000000000000012542000000000494052092000012002000011fc147e040000000011ec3000000000000011d070000000004730400004692919c246509190146208000046105170545a08000045905148745105140144d0d1301000011243448051182000000000445040000441100000000010f83000010f02000000000000000000000000000000000000000010ec100000000043a050b4d41950000000001060100001058240e2000000000101c700001010300000ffc53fe04000000000ff023f90c00003f804fdc13f310fc813f104000000000fb053eb04fa423e804f98200000f9413e014000000000f7823dd04000000000f7013d90c00003d120f4013ce0800003cb0cf28100000f2020000000003c608f04500000ef833bd0400003bc04ee430000000000000000003b804000000000000000000edc100000ed8100000eacb0000000000000000000000000003aa0400000000000000000000003a90400003a60c000000000e90200000e8c10000000003a20400003a10400003a004000000000000039d0c000000000e0da36b60000036a04da4136510000036308d80335e08d74100000d68300000d64100000d60100000d44700000000034e0c000000000000034c08d14700000d0c200000d08134104d00100000cfc133d08cc0d32f04000000000cb8132c08000000000000000000cac100000ca8100000000032808c98232504000000000c8c200000c88131240000030c18000030714c1422ff18bf812f620bd412f110bb832ed04b98700000b88400000b7452db0800002da0400002d808b1922c504afc62be04ae062b704ac070000000002af0400002ac0caa042a704000000000000000000a9422a308a88100000a8412a004a7c100000000029d08a25400000a183280189fc1000000000000009e85000009e41000009e012770400000000000002750800002720c0000271040000000009b8325c4896c125908000000000960100000958224f1c00000000093420000092c200000000000000000000000000000000000000000000023d388f0123a080000238088cc50000000000000000000000000000000000000000000000000088d022204000000000884100000000022004000021a1800000000000002170c000021604000021018000020e08000020d04830120b04000020a040000000000000209048201000007e10000007dc11f40c7cc1000007c811ea2000001e70c00000000079810000078c30000000000000078420000000000000000001db1800000000000001da0476410000000000000000000000074c60000000000000074420000000000000073c20000073811ba500000000006e411b60c00001b5040000000006d011ae186ac31a61469411a30800001a20467c300000678119d0466c20000066810000066411960c638800000000000000634100000000000000000000000630100000608a18008000017f045f42000000000000005e8315690000000000000015504000015308524a0000000001421c000000000000013b1c0000000004b8d00000000012a100000000000000000000000000004a4112804474b00000000011910000000000000000000000000000440900000000000000000000000000000000000010e083e550f80400000000000000f60800000f11400000000000000000000000000039ca0000000000000038c40000038810000038410000000000000000000e004000000000000000000348e0000000000000000000ce1000000000000000c91400000c80431c10000000000000031810000000000000000000000000000b5440000000002c830b1040000000002bc20000000000ad0800000ac0400000000000000000000000a81000000000000000974400000960400000000024c30000024810000000000910423440000022c20000022810890400000000000000860c0000000000000085041f48000000000000001f010790c1e01076080000000001cc3000000000000001c81000001c4106d100000000001b0100000000006a08174d05b0800000000016810570c00000000000000540c00000510c140100000000004f0400000000013420000011c600000110304304000004108000000000100103f040000000000f420361c071a0016c0001 0x2f233c13d03443e9423c932935a03d46a0312d502926b0190d1008445c48467024429c484673343f792c0d031446301846332846204035903126a0190cf0083c863635833d2693251fb31d0ce31446003645f03444464845d63045900c10c33c45b32411233c35764845931c4580402e433c2ea03126801907700842893d3ec64133433e2e933d2e333c2d433626732507631445603645503545403400600843dc4343cc41435c3843194343094142a93f42793d41793740d92d3fd92c3ed6433eb6413d963f3d863d3c76373b962b3b262739362138562037034336f34135b33f35633d2d33372a732b2973272663251fa31f1da31b1c23150cb31446b03746903646802b46602746502646401f46101b45e01a45c01345a01245700f45300e40500844d04044b63013d00813c31444904013b008127008434c3840c92d3fc92c3846202d133626532506631444703512600900300811201844593d44433d2643250c931413c00e433c3841693740a92d3fb92c3c66373b862b3b16273926213836202d03372a532b2963272633251f831f1d931b1c03150c831445103745002b44f02744e01f44c01b44a01344800f44600e44300943e03413d03435533d2623250c731444000e43e03440992c43b6200c60080c50081bf314438008441f4543ff4443dc3943cc3843a63d4086213fa62043933d3823142ce04143703d3540312610191be0090c40080c36200626203f9c3838192c2606311bd6210c262043401a435c39433c3842f93742693340792d3f892c3d76333b062738062036e3373533333273312a432b29532725f3251d831b1bc3150c131442593c0c03140bf0081bb31410c03c0dd02442d008431c39430c3842f92c42463242e33d37f31442c03d3520312940191ba0090be008425c4c40b92c3af63129333127f3250bd31442903142800e0bc314425c3841f6200bb008423c380ba00842003c0b800830c33c2373240b731441c03440bf4441f9423ae62535133d2923251b93150b931441e03641d02541b00e28262442af45427f44426c3842494240692c42263642162141a6203ad32539e31937e31435003d29102541901d27d0191b70090b5008415f48415f44414c380b40080b30081b6314411008417f45416f44413c3e4123313ac31937d31432603d4100312900191b50090b200840534c3f703040e0103ab93128f6310b162040334240c01a40b0114099480b06200af314405c380ae00832533c226324403f443bf3293aa31932403d4020312b402928e0190ad00840033c0dd32440df4540af44408c43407c3840693e3df6433d663f3be6373a962539162137c62036234334f33f32333d2b333728d3251f731f1d731b1b33150ab3144040424010363ff0120aa6200050083f9c3837b92c0a96203f131a3fc01a0a83143f9c3837a92c3226311b26210a76203f031a3f7f440a63140a53140a43141b13143f363c0da6201b03140326203f1c383f092c3906213796203213310f73150313143fdc393fbc383fa9373f892c3de6373d56333bd62b38e62137862036033734e3333203312b132b1f631f1d631b1ad3150a13143f60373f502b3f401f3f20133ef00e3e79483d463c3e693c3dd33c3ea93d3e593c3dc33d25e3250a03143ec00e3eaf443e092c3e962009f00825d32509e3143e600e30933034d33109d3143e300e3e7c393e5c383e46213e262034c03125b01909c0083e094809b31425d3303dd0183dcf4410c03c25b0243edc393ebc383e863d3e163c3df6213de6203d33323db03d34b03125a01909a0083d494c0993140983143d4c380970083d2c380960082fd33c25932434a33d2583250953143d000e3ce6203cd6242570243d9f453d8f443d7c383d692d3d592c3d364238d6203d133639e3263cf31434903d2560253cc0111ca00d1ab0090930083c5f483ca03c3c90343c80183c5f443c4c380920083c092c3c26200910083a83183c093c3a76243bf03409031431f33c3c7f453c6f443c3c3e3c16313be6213bd6203a631a31e03d3bc0312550191d500d08f0083b7c483ba0303b7f443b692c08e0080dd0243b9f453b8f443b593e31d03d3b402528c01908d0083afc483a464c3abc3808c3143a26403aff443ae92c3a134039b31408b00839a31408a0083a86283abf443a79363a064238f62031c33d1e43291c83190893143aa0363a80283a76203993140880083a393c3a3c383a26200870083a5f443a4c383a16303a062008600808500839dc3808400831b33c23132439b93e39a93638f92c39963631a33d28b32508331439800e39663c31903c3b2f453b1f443b0c383ad93e3ac9363a992c3a663638c62039f34239e33e39c33639731431803d28a0251e301d3950111c700d1a900908100831763d08062038b34239001a38f01107f31407e31438b62007d00838933c388324393f45392f4439192d38e92c38d63e38c62631633d2543251d431907c31438a042387012381c3837b92c25362507b62038401a381c3837a92c31563125262507a62037bc3837a92c3146311a862107962037901a37563c374624385c39383c3838293738092c37f63737e63337d62b37c62137862035d3373473333123312ad32b29a31f28931b2513191a731507831437703737601f37301336192c34533e00604200304036994834433c13c04836893c12503c36793c36d62036392c36b6201a60081a5314369c39368c3836792c36662136562035e3143420310dd0191a4008363948005040283010361f441a331435e63c371f44370c3936fc382ce94136e92c36c63e36a63d36463c36262136062035f33d35d3143430323410312ac02a2500191a200834464c33c3283340182f233c35904024f6311a062027f33233e32933b32835a0423580262e901a3570192e3018355f4419f31419e62019d31419c62030c01835192c19b31433200833a32819a62033932830901834d92c33100834c93c3300082fd01834a62019931419800819762034801000404034601011203c345f44344c3832e00834293c340c381960082e501833ef4419531433600824e3251943142eb00e1933142db00833cc3933bc3833a62133962033803124d01919200833632833502433401833193c32f03c2da33124c3190cd31433293d33064132e3422d933d24b3250cc31432d03632c01932b01813c00e32a00d35bf45356f44354c41353c3835294135093d34f92d34e92c34b64134963d34762034334234134124a3251a131519131433f03627d02633d01d33701c1ca01a333009329008322c3831592c24963118d6203053292e131418c31432533c31c93128863118b6203043292e031432404218a92c0f3620322c3831792d31492c18f6211896203033292df31432101a31f33c31b01831cc3831a62031931c187314317c382da620186314315c3831492c2486251856202de314313012311f441843141833142fa00818262030d02430c0181806202f931430e02830b00830901830892c2f80083079302f700817f6203020183016202f5008305c3830492d30392c3006252ff62024732517e3142f60092f40082da0242fd01817c6202fc0082fa3282f89302da0242e50182f562524632517b3142eb00e2e800d2f363c2f233c2f00402e73242db01c24562517a6202ed0352443242436302eb3282ea0402e86282e73242e531d2e40350040082426311796202f93322f732a2f63292f43282f10422ef0262ee0252ec0242e901a2e60192e30182da3141123140680082db3282da0241120182e1c382e092d2df92c2de6202413250ca3142dd01912500e2dc00d2d900910c008327c3832693732392d32092c31e63731d62b3186273166213126202aa33729932b2873272403251e031f1d331b18e31517831431003730f02b30a02730601f2fe01d2fb01b2e20092d800813d03413d9302c8c3c2cdf482bb93c2d603c2d50342d400c2ba93c2d203c2d100c2cf63c2c800c2cdf442ccc381770082bf63c2c56402c90182c800c2c592c2c7c392c6c382b66212b26202c43362af31423f0191760082c20422c10402bfc3c2b592c2bd6201750081743142bbc392bac382b96212b86202ae3142ab0311730082b6f482b593c2b40341723142b2c3c1713142afc3c2ae6302ab93c2d3f452d0f442cec422cbc3e2cac3d2c3c3c2c0c382be6322bc6312b76302b36212b16202b03312ad3142ac0422aa03d23e0191700082a3c482a80302a60302a0c3c2a3f442a292c16f0082a0c3829f92d29e92c29b31410c02528601916e00829b93c2a7f452a5f442a4c382a193e29d93c29c32529a31429903d28501916d008293c4827f34828fc3827931416a620169314278008237018293f4429292c16831428202827700816731427600822633028ff4428863d1666202813421c83261af31428e03627500823101828b620165314274008164620288c3816c62027300827200828693c271008283620284f4428263c28162016300827ff4416231427e00827cc3816100827293c26f040279f4427894227793e2769361af92c27562927462527333d2713292003250ac31427003626e025297f45296f44295c3829494229193e29093628d92c28c62928a62528962028733d28532916b31516031428004227d03e27b0361c701a27a00926d00826a03424363c26803425e94124f63d15a62023b33d22031426b03626902626701a260c3825392c15962022e31521f31426501a264009262f4415831421e008260c3825292c24963115762021d31425d33c25dc3825c00825ec3825b03c21c00825901821b00825862025731c15631421a008219008218314253c3825292c24863115562021731421600824e63424302424401824ec3821500824c02424ff4415f62024d32824b314214008246314213008244018244628246634245030243024249c3824892c15e62024732924231524131422d00921200821100823fc3c20f00823df4415431422c00823a33423ac3822b00823802423701823bf4415362022a314239028236008234c3815231422900822800823101815162022731423000822b32822633022403422ef4422d63d15062022c34222a33e22933622832a22732622503622302622201921b31c21532815d620213329205019211c3c21003020e33c20b33020932420703420563c204034203028220c3921fc3821e93721d92c21c63721a63321962b21862121762021633721433321233120f32b1dd31f1d231b15c3150a231420d03720c03320a02b20801f20601b20200f20100d2000090dd008266c39263c3826193725f92c25a63725663325562b25462125162025033724a33324033123e32b1dc31f1d131b15b31514f31423c03723503323302b23201f22f01b2210091ff0081fd0341f063c1f59481e99301fc0241fb0181e89301f90241f29481ec9301e46301f193c14e3141f00181f5f441f462014d00814c3141f00181f292d1f192c1ef6211ee6201df02510c01914b0081ec92c1eb62014a0081e23311493141e9c391e8c381e76211e66201e10310dd0191480081e492c1470081e292c1e19301de0081de93c1df93c1dd0081faf451f8f441f792d1f692c1f363e1ed63c1ea6261e56241e33261e003d1dc0251d000d1460081cf34c1c83301456201c63141d23141ce93c1cec381cd6201cfc381cc63c1443141c892c1433141c692c1daf451d9f441d8c381d792d1d692c1d56361d46201d333d1d13251d031d1423141cb0421ca03e1c90361c70261c50081a064815a63013b34c0e63340760181c30101bdf441596300e53340660181c10101240400e40281bf34819f33c15832410004c1390400e30280620241bdf441b2c3819e63e18d63c16a6321576301203400e233411e0401bb34819d33c16932413804019c64814134d0b701818103c1b992c19b34816833016232414004d13704c1b802818c3481b633c16732411b04c18b64816663011a34c0da3301b401018a93c0323241b163c1903310083141b2c381a892c1a364219a63e18f63d18963c17163614e62a14562613634212c3411183401b001d0f701a03101815c0121af0111ae01017d03c19934815633014431813504c0e10341ac01c18803c18734816533014732814331811604c1aa01c1156401a892c19763e18563c1646261556241143400e03281a56201a663d1a463c1a362015f63011304c0df03400601019462819c92c18102819362811034017d01c19801c10f04010e040194c381936201a0f4419fc4119ec3819d94119b93d19a92c19963d19762019633616232619531d19231c14431a0cc31413404212b04110d0400f402913401213001100531c0f302419001018fc3816c63215e6300de03411301200301018ac3818ac3817f62911031e10431d15d01218801c18601e10f01018231418101017f92c17b31410e01217d01017b62817a32406801c18dc3818c93718b92d18992c18762718562018433718332b18032717e31d17c31b1793150ca3140fc02b0f102912b01310d012103011133040172620133036174620172c3c10a340177c3e176c3c17563117363017162013204210904016f93e16e93c16c64810804c16ac3816994216893e16793616692c16562516462016334216233e16133614331a0ac31412a0410ef02910704015d31410701e15d63c10604015f63e15e63c15c31413104210504015ac39159c3815893715792c15663315562015433715333315232b15131b1503150a231413f0371290350ef0130dc01114c93c14c92c14962014e92c14d63e14b63c14a62614862414732614592c14433e14332614192c14093d00c34812b33c13f3240fb02a0ed02811233c13d03411103012403c11e03c11033013393010733013cf4413bc3810094113a93e13993513863513763113662013533113403e13403211303110d03013202a13101913000812e92c00b63c0260181060100e902805931412d93f12c92c12b33e00a33c12a3261293240f902a0e8028122c3c11233c12703412403c122c3811962011103211f33c11e03c11993211562011033210a32a1043140ec00e115620107324112c3811193211062010f02a10e01106800810b93210a314107332106008104620126c39125c3812393712193212092c11d63711c63311b62b11a62111862011733311631b11431411303310d03210c03110902a10801b105019103008100c420fd33c0f03240fa0400fd6300fa3240fe6300fc3480093300ef3240fb04e0f904c0f363c0ec34000e0100f533e0f233c0f03240ee0420eb0400ea0400f56260e90400ea0120f392c0f26260e90120f06240ea0300ee31a0e90300ea0320ea31a0ec6200eb31a0e90320f792c0f66260f433e0f133c0ef3260073240ed0420e80400e403c00e0080e6c390e5c380e39370e292c0e13330e03140df0330de0310dd0190dc0080d934000e0100d96200da92c0d80400d60420d50400d40341c2f451c0f441bec431bcc381ba9431b793f1b59371b392d1ad92c1ab63f1a96271a76201a23421a133f19133e18e33d17833c17033616d32a16b32716032615b32514f32414631e14231a13e04312f04212804110204010103e0ff0360f802b0e70290db0280d70260d301a0cf0340cd3180680400c3c380bd93d0aa92c0a064107534103a3290d10360d00260ce01a0cc0120c2c380b192d0a992c07b6200393290ca0120c90090c7f440c663d0a86200c533d04e04107303503801d0c3c390c2c380c09370bc9330b092d0a792c09963308c62707a62007133706033504732b0363290c092c0bb6320bf33d06f0350b80340b792c0bdf440bcc380bb9420af92c0ba6360b962008b32508531906e0410440290b601d0b4c3e0b333108a31905c0410b1f440b0c380af93e08962505b3410223250ae0420ad0360ac01205903500e0080aac390a9c380a89370a792c09b63709863309062b08062107962006d33705833505233304d32b01d31f01831b00d3150a60370a502b0a401f0a30130a201209e93c09ec3809d6200a0c3809f63d09c63c09b620097332099c3809892c09764207f62009633608532609531406b041030029094011092c3e09163109062008831a08e93e08734008763008cc3808b93e08a93608992c08863607e62008634208533e08433608331405604103f02901701908201108092c07f63e07e62607d04207bc3807a92c07962005533502931d07703406801007203c076f44075c3804e94107493e07393507192c07063d06f63506e63106d62006c33d06b33105103204c02a03e01f02701d006008064c3c069034068010062c38064c3805a620062c3806103205f33c05a93204b32a005314059012067c39066c3806593706393206092c05e63705d63305c62b05b62105862005733305631b05531404a02a03c01f02401d00300805301005292c05134205002804b34004b31404ec4204d62004c04204a04004263004803004692c04132404292c04163203d03503d324047c3804593e04463e04332504032403f31903e04303c04102e62403292c02d62603702602c62403562002b32403292c02633500801202e02402c62002d92c02b63202803702503502831a02662002531a03ac39039c3803893703692c03463303362503162003033302f31b02a31a02931402703702403502034000801002062002292c02104201f04001d92c01c63e01b62601534001333401901001203401562001362001231a01892c01762601604201404001103401002800b63c00534000e01000404000b92c00401200831400403000562000403200d92c00c33e00a33c0093260073240060420030400cbc390c8c380c49370c192c0be6370b56330b262b0ab6210a162009a33709333308f32b08d31f08131b07c31507831406a03705403504f03304902b03b01f02301d01e01b01a01300f00f002009452c39442c3843693743292c42b63741863340f62b3fe6213ee6203da3373cb3333bb32b3b331f39431b38631537231435c0373280332d70312a902b29801f26c01b1fe0191db0131c400f0d200900100800001f 18 6 12 11 1
def rb9Data := decodeNode 11 23 0x378a60631a80da29815c533348ce04f14c09a2980fc533288c408118806e2981b45f0348be03514d8c22e809c533248b602514cc722c02045800f8a606d1500d62a01a45400e8a78720040de21815c4302788603f10c1022680dc4363089602710c10224807c4303588e01d10e4f62219ec44009887870007d161b807440f4486e0690fb0e61be1c437620876c7b0dccf61b80443803d86f26e0070e61980d434c388672580070e61661c42c92c85867b0b00221681ec2c637003e8b0640c614007428f448338710670e212ca1419c38846c6d0658860c81e42094283606d06c0960d81a41c00e836c410640760cb19801f45821e89043d120a61c414c3e82066304002208818c1062b00202103bd15ff80d40b011817e88ffe52204e21bffc387ff27cfff0e2028213fff448040630080d9ff99e4000127fec420070e5f780d3fcc387df26efbf0e1fcc963eff447ee06efbc0adf780fbef63c7e6026fbf0e1f84963f000e7dec400070e5ed8073ecc387b7e88fa5881f4b1ebdbc397c401cf9b0e1f1310be200e7c6c40f898f1edca43e06217b6c40f6c061eefa23dc03d7b666e007d15e67a23ccc3879925af324b1e661c3d4642799870f48cd9e60073d0314798c40f39891e6808bcc333002078f200d1e400c3c8f45779e88ef3d11e261c3c4c3e778c40f098c5de49e3bf03477ec42ef1881de018bbc32b002060eebd15da7a23b4f4476d258eda4f9da012bb431f003e8ae57d11cae1c395f4475d258eba4f9cac9b395f4475406ceaa4b1ca8143a862074ec6ce57d11d061c3a0c38744c40e898c1d03103a034272a67ce570e1ce99b39593e73126ce618d9cc00739831472ac78e58045ca98d801f4570fe88e1e4b5c380d38f01171f258e1d8f9c3b13387620716084e1ccf1c419238801270e62a0070e5b980d384c386e726edcf0e1c0c963736376e6c66dcd8adb9b10b73c386f3258de4069bcb103730376e603edcd8f1ba3123740136e6628007d11aee1cb5dc386bb258d75881b6b1f35d6206d6c7ad770e5b2e1c36592c6cac42d95881b2b1e35d9486c6c42d77d11b0b1035d33d6bac78d78c51ae81b801f45652084d5c101ac8133570196afe88ca7d11aae20b29c38653282ca64b1a8c9eb2992d653258ca64b1a6c9e34c641652c40d298f594808348620652020d1bd11a261c344342653278d08d0594e1c340036653e88cf807594e1cb38c38670c42ce18819c018b3801c652650cd00919a00c33400965327acaa4f198b20b2a03c65e684ca80d99500cb2a01865401aca802194819801c385b126eb60cf19282132492d5b1870c8406990c962d833c63ec6eb618ad6c61c319018636c40c64c718cb13ad8c3862ec42b630e189c96313012626c40b63d118881bad802b5b0050c2c0918600c30c00861604eb6006184c9630893060e03eb630e17fc96aff92c5fe030c0988180b12aff6205fe03ab600617e8042fc01b5b0650be8cc971c982f832a5c6652b8d8957a9942e363c5e4678bc8109718202f00265c604ab8c0d5768122e33285d4080ba806971b142e73245ce032b8cc757201aae40185c6012b630e16cc96ad992c5b2c40b640656c806ad93285b4048b680256c8042d8031002078b500d16a0062d4f45554078b4403168fa22aa63c59f884aabd116661c2ccc3e55587aaa8061640062c8c39589870b124b16299b2c4c3c554084b0410160e1c2aac3c57ec64aa98815eb18aaac39571870ae18855c3102b8630555e90ad24f15a01a2b4621555878ac988155198aaac3c55cc60ab8c51550212aa93c55607aaa80ac008182a8f45532060a9bd114ce1c299f44545258a8a4f94ce1c29e92d53d258a7a4f14c992a9993c536628a640f54c80f801f454dbe889b70e136ca126df44525258a4a4f936c9b26df4451c06ca3a4b136b14a6d620516c4a9b588136e1c28833d4db278a18ca536fa2281620506c78a058814082126df444fc0109f80f936e1c27c0364da0129b7d11374a126e93e4dd26c9b98a537312a6e33d4dd2789c8ca53701b26e0404de04a9b80213680d8010364ce0689a80993381a26801a4cf8727fc06932004a64c383ffe8898a4dcffe1c26092c3ff87096f0e12e00425c03c4b6c6e7fc0612cb1025731c4aec667fd8acffb109ffc384a5258949880ff99b9fff44497870938ca12581224c3144966667ff0e120c96241329482c6890c0c121b1424402448662a904c51209989ffc3c47e6567ffd111e81b9fff4446d8708e80a11b01223701846e0108d80ccffe1c23402b3fe03e7fc0611880423001b3ffe888898f5111a122232845667c888cd9111952223264446608980d91101a224026444032888024ffe1ca00c3840126e8024b10031ba0031c436c668018ad00310a0062040066e800ca10a999a003294266628030f10801821032b4006788380dd00019a00330416056800c910480fa0003440e0368018f10181a20302840601e80003500004a000083fe0320040d0fe8121fb0183f7e8a770090fcfa21dc92d3b9258773d10fa3101f463e3b925a7ba4b0f700c1f06213dcc407b98f0ee4961eb6203d6c4c7730e4f361c1e66213ccc40799890ee4961e43263b925878a4c0f081e9dc93c3bb278778020ee8129dc013003e8a717d10e2e1c1c592d38b2587158d8e2b101c533d38a628748c94e298e9c5c38399870735880e6b1e1cc04238a07c7140d8e2c961c802638b258718020e2807801010387e8a34c040e0fa20d334837f88634fd10dee1c0d334837728634e4b0dc0141b893f1a66786da4dc698081b492d1a78706b98f0d880e9ae01135c0206ba4b06980e1ac63f1a60386a989c69c961a86201a6c7a68d880d2b1e1a362034668434ccfc69fa2192c4132587064a504c949619c93d3252586498f4c900e19862032466c648c74c961c193620326638648cf869808190c3831e67a34f0e0bcc9b97992d2f387062a4b0bc80e1886272f203c619880bc99b97932b2f2628604040c099397992c2fe63a5e4040be98d9796282f46485e8c54bc99e0d3c3e2e38785c58c4b8b101746302e38785c9880b899b0d393e2dd2785b8ca869b2416c3271a7870586508b0c9f1619362c3258585894b0b101613422c267c584cd8b09930d363e2b8c785718f0ae98a15c3251a78725430e0a849b95092c2a0c66541880a819b9503332a0656540c6ca818a9503241a725851d8f8a3c9614c63c28ec4c51d880a4b1214732628e63c34e4b0a199f14332628663434e4b0a0c9e93f32427e08634c0d09efa2130c3826127c4c24d49831a930631260c404c0cc4980191309302660544c0064980041300421a72584ba4fc94c9612933e25264c4a4c90948208d303424f87240f0e08181e12493720787048a4c881c9610333c23c0784798dc81b1990362b206c4240e4c88cb1010333320663640d8808a98a10303320787043a4c88731010e02a21c0224380c8818189039322146284280a88180d90333220c01041806481b1010400820608034c0f869e211000361a6c603e58c07e9a40f904e1f26483e81307c8158d392c1d0c4c3a18987a99f0e892c1e4c4c3c8cf0743120f03261d06343b8108743100e931a1d26343a80c8748200e80291a78723730e06e01e0e49371b9258370ccc6e18a0dc0331b80623700646e0040dc0281a72583618806c8200d80261a60843501006a01a0d401a1a60120040d8660130cc03419e034330c60668090ccc3900402432402464e1c002f4418ac7a314cf462c9b802c3918587030a4b0014960bf33d17ec6e00bd105b61c0b694216cc6c2d98805b01a0b892c16e03a2d98cc0161f0b3331166c5600bd105661c0ac93e1580842b00d8560090ac62100587228b0e05149b8a292c14406e2880ac5100f8a20131440242898800161c09b63d1378702758804eb1e09b62013666e00b0e04a49609464212866c250c504a00889433300587c2418c44831009032b00527c238c7c0161c08293e10526c20a4b04131b08263010e684208cf84119b082314104022208c6c0149607d63e0fac4c1f41083e98a802c380f32581e58803c98a0020340efe881af0e035c9f06b9350d60781ca4b035b1e86b6350d6c621ad8803599e86b3310d606e0080d034008068c390ab8701564dc2ae1c0649320ab8701840c830c9605533c0bec6e1558cc2ab158556210ab2641640482cb100553330aa636154c502a81a8020100a7258140d08280140500330058841298802502104a3140960801280ac01018048c3807925811a4f81e31f03c3250792581058c82099203c3190780860f0c901e82083c01f0058720930e01249b82402606f2580918801ab198246250492580c98801219982431b0480480ba4b015b1002c632056634090c501218d028037048c40094c681281a82401d00525807c1080fb1002004003e03600a4b00db1f01b6260360260080400cc960106260200840418800a8200106200246340480d00801401000f00402003a4b00199f00392c01667800cc980198a00832400608400d880020190040400060120080200080f800
def rb9Tags := dagTraceTags rb9Mask 68 (dagTagBases rb9StockWords 0xfffffffffff000000fffffc00000fff800fffe03c0000ffc7f0f80183fff00fe27ffe7e1f03e0ffe00780 0x97190bf9cf010046068c4f404000cd3008d7b747b18e899c770bc01a2272847624ccfee7f7372ceffb6ce 68) 10 rb9Data
def rb9States := dagTrace rb9Mask rb9StockWords 10 rb9Data
def rb9Check := dagCheckNodeFast rb9Mask rb9Goal rb9Chart rb9NodeCuts 2 3 rb9Streams 1132 rb9States #[] rb9Buckets rb9Sample rb9Tags
set_option maxHeartbeats 0 in
theorem rb9Roots : dagCheckRootsFast rb9Mask rb9Goal rb9Chart rb9Cuts rb9Witnesses (fun t s => dagRefBucket2 1132 rb9States #[] (rb9Buckets 0) t s.1 s.2.1) rb9StockWords 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block0 : treeBlock 0 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block16 : treeBlock 16 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block32 : treeBlock 32 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block48 : treeBlock 48 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block64 : treeBlock 64 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block80 : treeBlock 80 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block96 : treeBlock 96 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block112 : treeBlock 112 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block128 : treeBlock 128 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block144 : treeBlock 144 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block160 : treeBlock 160 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block176 : treeBlock 176 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block192 : treeBlock 192 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block208 : treeBlock 208 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block224 : treeBlock 224 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block240 : treeBlock 240 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block256 : treeBlock 256 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block272 : treeBlock 272 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block288 : treeBlock 288 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block304 : treeBlock 304 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block320 : treeBlock 320 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block336 : treeBlock 336 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block352 : treeBlock 352 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block368 : treeBlock 368 7 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block375 : treeBlock 375 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block391 : treeBlock 391 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block407 : treeBlock 407 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block423 : treeBlock 423 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block439 : treeBlock 439 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block455 : treeBlock 455 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block471 : treeBlock 471 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block487 : treeBlock 487 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block503 : treeBlock 503 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block519 : treeBlock 519 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block535 : treeBlock 535 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block551 : treeBlock 551 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block567 : treeBlock 567 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block583 : treeBlock 583 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block599 : treeBlock 599 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block615 : treeBlock 615 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block631 : treeBlock 631 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block647 : treeBlock 647 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block663 : treeBlock 663 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block679 : treeBlock 679 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block695 : treeBlock 695 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block711 : treeBlock 711 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block727 : treeBlock 727 12 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block739 : treeBlock 739 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block755 : treeBlock 755 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block771 : treeBlock 771 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block787 : treeBlock 787 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block803 : treeBlock 803 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block819 : treeBlock 819 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block835 : treeBlock 835 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block851 : treeBlock 851 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block867 : treeBlock 867 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block883 : treeBlock 883 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block899 : treeBlock 899 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block915 : treeBlock 915 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block931 : treeBlock 931 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block947 : treeBlock 947 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block963 : treeBlock 963 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block979 : treeBlock 979 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block995 : treeBlock 995 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block1011 : treeBlock 1011 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block1027 : treeBlock 1027 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block1043 : treeBlock 1043 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block1059 : treeBlock 1059 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block1075 : treeBlock 1075 12 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block1087 : treeBlock 1087 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block1103 : treeBlock 1103 16 rb9Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb9Block1119 : treeBlock 1119 13 rb9Check = true := by decide +kernel
theorem rb9Verified : treeBlock 0 1132 rb9Check = true := (@treeBlock_merge 0 567 565 rb9Check (@treeBlock_merge 0 288 279 rb9Check (@treeBlock_merge 0 144 144 rb9Check (@treeBlock_merge 0 64 80 rb9Check (@treeBlock_merge 0 32 32 rb9Check (@treeBlock_merge 0 16 16 rb9Check rb9Block0 rb9Block16) (@treeBlock_merge 32 16 16 rb9Check rb9Block32 rb9Block48)) (@treeBlock_merge 64 32 48 rb9Check (@treeBlock_merge 64 16 16 rb9Check rb9Block64 rb9Block80) (@treeBlock_merge 96 16 32 rb9Check rb9Block96 (@treeBlock_merge 112 16 16 rb9Check rb9Block112 rb9Block128)))) (@treeBlock_merge 144 64 80 rb9Check (@treeBlock_merge 144 32 32 rb9Check (@treeBlock_merge 144 16 16 rb9Check rb9Block144 rb9Block160) (@treeBlock_merge 176 16 16 rb9Check rb9Block176 rb9Block192)) (@treeBlock_merge 208 32 48 rb9Check (@treeBlock_merge 208 16 16 rb9Check rb9Block208 rb9Block224) (@treeBlock_merge 240 16 32 rb9Check rb9Block240 (@treeBlock_merge 256 16 16 rb9Check rb9Block256 rb9Block272))))) (@treeBlock_merge 288 135 144 rb9Check (@treeBlock_merge 288 64 71 rb9Check (@treeBlock_merge 288 32 32 rb9Check (@treeBlock_merge 288 16 16 rb9Check rb9Block288 rb9Block304) (@treeBlock_merge 320 16 16 rb9Check rb9Block320 rb9Block336)) (@treeBlock_merge 352 23 48 rb9Check (@treeBlock_merge 352 16 7 rb9Check rb9Block352 rb9Block368) (@treeBlock_merge 375 16 32 rb9Check rb9Block375 (@treeBlock_merge 391 16 16 rb9Check rb9Block391 rb9Block407)))) (@treeBlock_merge 423 64 80 rb9Check (@treeBlock_merge 423 32 32 rb9Check (@treeBlock_merge 423 16 16 rb9Check rb9Block423 rb9Block439) (@treeBlock_merge 455 16 16 rb9Check rb9Block455 rb9Block471)) (@treeBlock_merge 487 32 48 rb9Check (@treeBlock_merge 487 16 16 rb9Check rb9Block487 rb9Block503) (@treeBlock_merge 519 16 32 rb9Check rb9Block519 (@treeBlock_merge 535 16 16 rb9Check rb9Block535 rb9Block551)))))) (@treeBlock_merge 567 284 281 rb9Check (@treeBlock_merge 567 144 140 rb9Check (@treeBlock_merge 567 64 80 rb9Check (@treeBlock_merge 567 32 32 rb9Check (@treeBlock_merge 567 16 16 rb9Check rb9Block567 rb9Block583) (@treeBlock_merge 599 16 16 rb9Check rb9Block599 rb9Block615)) (@treeBlock_merge 631 32 48 rb9Check (@treeBlock_merge 631 16 16 rb9Check rb9Block631 rb9Block647) (@treeBlock_merge 663 16 32 rb9Check rb9Block663 (@treeBlock_merge 679 16 16 rb9Check rb9Block679 rb9Block695)))) (@treeBlock_merge 711 60 80 rb9Check (@treeBlock_merge 711 28 32 rb9Check (@treeBlock_merge 711 16 12 rb9Check rb9Block711 rb9Block727) (@treeBlock_merge 739 16 16 rb9Check rb9Block739 rb9Block755)) (@treeBlock_merge 771 32 48 rb9Check (@treeBlock_merge 771 16 16 rb9Check rb9Block771 rb9Block787) (@treeBlock_merge 803 16 32 rb9Check rb9Block803 (@treeBlock_merge 819 16 16 rb9Check rb9Block819 rb9Block835))))) (@treeBlock_merge 851 144 137 rb9Check (@treeBlock_merge 851 64 80 rb9Check (@treeBlock_merge 851 32 32 rb9Check (@treeBlock_merge 851 16 16 rb9Check rb9Block851 rb9Block867) (@treeBlock_merge 883 16 16 rb9Check rb9Block883 rb9Block899)) (@treeBlock_merge 915 32 48 rb9Check (@treeBlock_merge 915 16 16 rb9Check rb9Block915 rb9Block931) (@treeBlock_merge 947 16 32 rb9Check rb9Block947 (@treeBlock_merge 963 16 16 rb9Check rb9Block963 rb9Block979)))) (@treeBlock_merge 995 64 73 rb9Check (@treeBlock_merge 995 32 32 rb9Check (@treeBlock_merge 995 16 16 rb9Check rb9Block995 rb9Block1011) (@treeBlock_merge 1027 16 16 rb9Check rb9Block1027 rb9Block1043)) (@treeBlock_merge 1059 28 45 rb9Check (@treeBlock_merge 1059 16 12 rb9Check rb9Block1059 rb9Block1075) (@treeBlock_merge 1087 16 29 rb9Check rb9Block1087 (@treeBlock_merge 1103 16 13 rb9Check rb9Block1103 rb9Block1119)))))))
theorem rb9Blocks : treeBlock 0 1132 rb9Check = true := rb9Verified
theorem rb9Known : Known rb9Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (aonKnNil) rb0Stock) rb3Stock) rb1Stock) rb6Stock) rb5Stock) rb2Stock) rb8Stock) rb7Stock) rb4Stock
set_option maxHeartbeats 0 in
theorem rb9Stock : Lower rb9Mask rb9StockWords rb9Goal 11 := aonDag (aonMovesNil (m:=rb9Mask) (g:=rb9Goal) (w:=64)) rb9Known aonDecodeSub rb9Roots rb9Blocks
def rb10Mask := 0x5555555555555555
abbrev rb10Goal := rbGoal &&& rb10Mask
abbrev rb10StockWords := projectDAGStock rb10Mask rbBase [1,2,3,4,5]
theorem rb10Stock : Lower rb10Mask rb10StockWords rb10Goal 11 := aonShift (w:=64) (moveSchedule moveStages [0]) rb9Stock
def rb11Mask := 0xffffffffffffffff
abbrev rb11Goal := rbGoal &&& rb11Mask
abbrev rb11StockWords := projectDAGStock rb11Mask rbBase [0,1,2,3,4,5]
def rb11Witnesses := unpackWitnesses rb11StockWords [22573,284718,546856,806447,1340955,1080879]
theorem rb11Stock : Lower rb11Mask rb11StockWords rb11Goal 12 := aonLift rb11Witnesses rb10Stock

def rowWitness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.not, [3]⟩, ⟨.and, [6, 7]⟩, ⟨.or, [8, 4]⟩, ⟨.not, [6]⟩, ⟨.or, [10, 5]⟩, ⟨.and, [9, 11]⟩, ⟨.or, [7, 5]⟩, ⟨.and, [6, 13]⟩, ⟨.not, [14]⟩, ⟨.and, [2, 15]⟩, ⟨.or, [16, 12]⟩], 17⟩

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
  exact hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) rb11Stock

end PEqualNP.Outside.V_meta_132920__k12

theorem PEqualNP.Outside.V_meta_132920__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446481285885063184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (18446481285885063184 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_132920__k12.rowUpper, PEqualNP.Outside.V_meta_132920__k12.rowLower⟩
