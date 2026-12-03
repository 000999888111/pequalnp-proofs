import PEqualNP.Defs
/- SPDX-License-Identifier: Apache-2.0
   Signed checker adapted from the Reihenhuesli live-dag-v2, value-6x6-aon and
   FAST-AON checkers. The packed lanes and exact-size adapter use six inputs. -/

namespace PEqualNP.Outside.V_meta_130963__k12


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


def chainTable : Array Nat := #[0x19000118500000050000000000000000000450000000000000500000480000047000000300000450001d850000005000003a0000000,0x20a5000000000000000000000000000500000000000005000129d0000005000000300000450000003000004b000000000000050000023,0xb000000000000000000005000000500000050000000000002d000098b0000000000000500000050128283000002500025050000027,0x13000000000000000000000000000b00000000000601000000300000000000000000000000000000001385000003600000000000000,0x270000f83000000000000030000005000000000000000001b050000f8500000000000585000000b00000050000000,0x5000000500000050000000000000000000050000000000002200000003e4428300000050000000000000000000000000000,0x50000005000001f0000000000000000000360000000000000000000000000000000000000002830000005000000500000000000000,0xb00000000000003000000500000000001f830000005000001f008c283000000000000050000005000000500000000000000,0x130000000000000500000000000005000000000025b500000000000000263c60500000000000000000000000000000000005,0x27000000000000000000005000000500002830000000000000600005850000005000000000000000000000,0x27000000500000050000005000000300000360000005000003c000000500000000000005000000376e4305000000000011850000005,0x5000028300000450000005000002c000000b000058500000000000000000003600945850001285000000500022850000000,0x140500000000000005000004000000000000036000002300000450001c050000000000000500000000000000000000000000000000001,0x50000b8b000000000022850001185009c28300000050001b0500000000000000000000500016050000003000000000000050000000,0x3000000000000000000585000000300000050000005000004d000028300000050000000000001c000001300000130000000000118a,0x50000000000000000005830000005000000b00000360000000000000b0000023000002b0000000000058500000000000000,0x1005000000c000000500000000000005000000500000030000000000000000000000000000000000000000000001105,0x1d850000000000000000000050040283000000500000000001e0500000000000023000000500000000000005000000000000250000000,0x6030000003000000000000050000000000001300000030000005000000000000000000000000000000023850000035,0x505000000000000020000003000000d0000005000000b0000000000000a00d86030000000000003f000000000002830000000,0x5000000d0000005000000000000000000000000000000000000001b2e0000000000000500000000001305000004500000000000033,0x50000000000000000d858500011850001685000003a000000500000250000005000000000000000000000000000500000000000003,0x30000000000000300002830000000000000000000000000005000000000000000000003000000b0000000000000500002830000003,0x3b00000220000000000002600000270000006000000c000028300000000001b050000005000000300000000001184,0x5000000000d028300000050000005000002c0001f0300000050000005000001f000000300000130000005,0x30000304002c283000000500011850000005000002c000001a00000000000005000188300011050000005000002500000000000021,0x500000050000000000000b00000050000000000000000000050000585000003600000050000005000000b00005050000014,0x21360000000000000e0000005000003f0000283000002c000000000000000000000000000300000000000023000000000000050000000,0x500000000000000000000000b11850000009000000000000000001b0500000030000000000000b000003b000250500000000000027,0x1b05000002c0000023000000000000000001da2000000000000000000000000000500000050000f030000000000000000000000000005,0x5000000000000250000283000000400000050000005000000000005850000986000000000000030001105000000000000000000005,0x7c28300002830001e050000003000000500002830001b03000000500000040000000009118500000000000005000000000000000000000,0x500000000000000000000b000004a0000000000000000000050114585000001c00000000000035000000600000000001b030000000,0x30000000008c58300000000000000000000500000050000005000000000000000000000000000b0000000000000600000000000000,0x50000000000000000000000000021000000000000030000000000000500019830001185000000000000000000000,0x5000000300000000001a85000000000000030000000000000500000220000005000000500000050000f83000002800000000000000,0x5000000500000000000000000003a0000005000004700000000000000000002100000050000000000000000000030000000,0xb000003f008cf85000000000d8283000002700000130000005000000600000000000005000003b0000024000000300000000000000,0x500011850000000000000b000000500000060000000000000500000056c8cf8500000000000000000000c00000030000000000000b,0x50001984008828300009850000283000000000000000000005000000000000050000003000001300000030002385000000c0000005,0x15000000000000000000005000000000000000000585000000000000056cb4c03000000500000050001185000000000000000000000,0x30000023012228300000050000000000000500000050000000000000500009830000000000238b000000000000270000000,0x190500000000001b030000000000028300000050000000000198500000000000005000000500000000000000000004300000000001b05,0x50000005000000600000000000000000001f0000000000002300005830000006000000000000000000005000000500000050001605,0x50000000000000b000003c00000220000000000000000000000000000000110500ec585000003d0000005000000500000050000000,0x2293000002c00000000000024000000b00000000000f85000000500000130000022000000000000000000000000000000000000000000,0x47000000500000000001b230000585000000000002830000003000002c000000c00000000000003000000000000000000000000000c,0x138500000130000000000000000000040000283000000000011850000283000000500000000000005000000000000000000000,0x50000000000058500012850000000000002300000050000000000000000000230001b85000000b000000b000000000000000000045,0x5000002900000030000000000003a00000000000000000003b00000010000005000028300000000000000000000000000000000000,0xb0001605000000000000270000003000000000000000000000000004b000028300000000000000000000400000050002283,0x501306050000000000120500000000000000000118500002830000000000000500000000000048000001f000002500000000000005,0x500002830000027000000000015050000000000000000000000000010000118500000050000000000002c0000000000001b0000000,0x50000305000000b0000000000000000000050000000000000500003050000000000000500000050000003000000000000000000000,0x30000000000004900000000000000000000c00000000000000000000600000230094283000000000000000000000000000d,0x300000000000005000000500000050000000000000000000000000003000000b0001385000003b0000000000000500000060000003,0x1e0500000000000585000000c0000000000070700000000000005000000000000030000000000000000000050000000,0x50000000000000300000050030283000000600000000000000000160500000000000046004c585000000000000000000000,0x27000000500000050000000000001300000000001d9f000118600000000000005000000500000000000005000000000000350000000,0x138500000050000000000000500000050001803000000000000120001605000003b00000360000000000000000000050000b080002385,0x30000000000000b000000500000000000000000002200013050000005000000000000000000005000000500000000000005000002f,0x230000005000058500000000000000000000000000000000000000002c0000000000000500000050000005000028300000220000003,0x5000000000000000000005000110300000000000036000000000000050000003000000500000000000000000000c0000044,0x4700000000000000000000300000000001283000138b000000300000230000005000000000000220000000000004700000050000000]
def chainCodes : Array Nat := #[0x38b0c2,0x48b0c2,0x4cb0c2,0x68b0c2,0x6cb0c2,0x1cf182,0x1d7182,0x1cf382,0xcb34c2,0xcb38a,0x1cf38a,0x1820cb,0x4820cb,0x8820cb,0x9a30cb,0xca30cb,0xcab4cb,0x4b34cb,0xcb34cb,0xebb68b,0xa9e6cb,0xb9e6cb,0xc9e6cb,0xe9e6cb,0xb9f6cb,0xc9f6cb,0xe9f6cb,0xaab6cb,0xeab6cb,0x4b36cb,0xcb36cb,0x4bb6cb,0x6bb6cb,0xcbb6cb,0xebb6cb,0x48218f,0x4d71cf,0x48a38f,0x68a38f,0xa8a38f,0x69e38f,0xc9e38f,0xe9e38f,0xc2196,0x882196,0x38f1d6,0x88a396,0x1d74d6,0x1e7996,0x39ec96,0x8820d7,0x38b0d7,0x18f1d7,0x38f1d7,0x98f1d7,0xb8f1d7,0x9a71d7,0xcb34d7,0x1820e3,0x4820e3,0x38b0e3,0x68b0e3,0x6cb0e3,0x68a8a3,0xcb69a7,0xcb4f3,0x1d64f3,0xd74f3,0x1d74f3,0x996cb3,0x9b6cb3,0xbb6cb3,0xbbeeb3,0x1e79b6,0x4f3cb6,0xcb6fb,0x9b6cbb]
def chainSlot (m : Nat) (ws : List Nat) : Nat :=
  let total := ws.foldl (fun h w => h + (w ^^^ (w >>> 29))*(w+2654435761)) m
  let i := ((total*11400714819323198485) &&& 18446744073709551615) >>> 54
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


def rowGoal : (Fin 6 → Bool) → Bool := fun x => (16927529800367714053 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)

def rowWord : BitVec 64 := 0xeaeaaaaae3c1af05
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

def moveStage0 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xff00ff00ff00ff, 8)], [(0xff00ff00ff00ff00, 8)])
def moveStage1 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0x9999999999999999, 0), (0x2222222222222222, 1)], [(0x4444444444444444, 1)])
def moveStage2 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xc3c3c3c3c3c3c3c3, 0), (0xc0c0c0c0c0c0c0c, 2)], [(0x3030303030303030, 2)])
def moveStage3 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xffff00000000ffff, 0), (0xffff0000, 16)], [(0xffff00000000, 16)])
def moveStage4 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0x5555555555555555, 1)], [(0xaaaaaaaaaaaaaaaa, 1)])
def moveStage5 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0x3333333333333333, 2)], [(0xcccccccccccccccc, 2)])
def moveStage6 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xa5a5a5a5a5a5a5a5, 0), (0xa0a0a0a0a0a0a0a, 3)], [(0x5050505050505050, 3)])
def moveStage7 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xaa55aa55aa55aa55, 0), (0xaa00aa00aa00aa, 7)], [(0x5500550055005500, 7)])
def moveStage8 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xf00ff00ff00ff00f, 0), (0xf000f000f000f0, 4)], [(0xf000f000f000f00, 4)])
def moveStage9 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xaaaa5555aaaa5555, 0), (0xaaaa0000aaaa, 15)], [(0x5555000055550000, 15)])
def moveStage10 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xf0f00f0ff0f00f0f, 0), (0xf0f00000f0f0, 12)], [(0xf0f00000f0f0000, 12)])
def moveStage11 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xff0000ffff0000ff, 0), (0xff000000ff00, 8)], [(0xff000000ff0000, 8)])
def moveStage12 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xaaaaaaaa55555555, 0), (0xaaaaaaaa, 31)], [(0x5555555500000000, 31)])
def moveStage13 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xcccccccc33333333, 0), (0xcccccccc, 30)], [(0x3333333300000000, 30)])
def moveStage14 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xff00ff0000ff00ff, 0), (0xff00ff00, 24)], [(0xff00ff00000000, 24)])
def moveStage15 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xffffffff, 32)], [(0xffffffff00000000, 32)])
def moveStage16 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xf0f0f0f00f0f0f0f, 0), (0xf0f0f0f0, 28)], [(0xf0f0f0f00000000, 28)])
def moveStage17 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xcccc3333cccc3333, 0), (0xcccc0000cccc, 14)], [(0x3333000033330000, 14)])
def moveStages : Array (List (Nat × Nat) × List (Nat × Nat)) := #[moveStage0,moveStage1,moveStage2,moveStage3,moveStage4,moveStage5,moveStage6,moveStage7,moveStage8,moveStage9,moveStage10,moveStage11,moveStage12,moveStage13,moveStage14,moveStage15,moveStage16,moveStage17]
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
def rbGoal := 0xeaeaaaaae3c1af05
def rb0Mask := 0x440044
abbrev rb0Goal := rbGoal &&& rb0Mask
abbrev rb0StockWords := projectDAGStock rb0Mask rbBase [2,4]
def rb0Fact := (rb0Mask,rb0StockWords,4,rb0Goal)
def rb0Cuts : List FBnd := []
def rb0Chart : Option FC24 := some ⟨[2,22,2,2,2,2,2,2,2,2,2,2,6,18,6,6,6,6,6,6,6,6,6,6],rfl⟩
def rb0Sample := (0x90580c16090080c02,4)
def rb0Witnesses := unpackWitnesses rb0StockWords [11282,273414]
def rb0Buckets := dagExtractBucket2 0x1 0x3 2 1 2 1 1
def rb0Data := decodeNode 1 3 0x6
def rb0Tags := dagTraceTags rb0Mask 4 (dagTagBases rb0StockWords 0xcc 0xa5 4) 3 rb0Data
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
def rb1Mask := 0x44004400
abbrev rb1Goal := rbGoal &&& rb1Mask
abbrev rb1StockWords := projectDAGStock rb1Mask rbBase [2,4]
def rb1Fact := (rb1Mask,rb1StockWords,4,rb1Goal)
theorem rb1Stock : Lower rb1Mask rb1StockWords rb1Goal 4 := aonShift (w:=64) (moveSchedule moveStages [0]) rb0Stock
def rb2Mask := 0x300000003
abbrev rb2Goal := rbGoal &&& rb2Mask
abbrev rb2StockWords := projectDAGStock rb2Mask rbBase [0,5]
def rb2Cuts : List FBnd := []
def rb2Chart : Option FC24 := some ⟨[0,33,0,0,0,0,0,0,0,0,0,0,1,32,1,1,1,1,1,1,1,1,1,1],rfl⟩
def rb2Sample := (0x100840221100000200,4)
def rb2Witnesses := unpackWitnesses rb2StockWords [16928,279041]
def rb2Buckets := dagExtractBucket2 0x1 0x3 2 1 2 1 1
def rb2Data := decodeNode 1 3 0x6
def rb2Tags := dagTraceTags rb2Mask 4 (dagTagBases rb2StockWords 0xcc 0xa5 4) 3 rb2Data
def rb2States := dagTrace rb2Mask rb2StockWords 3 rb2Data
def rb2Check := dagCheckNodeFast rb2Mask rb2Goal rb2Chart (fun _ => []) 0 0 #[] 1 rb2States #[] rb2Buckets rb2Sample rb2Tags
set_option maxHeartbeats 0 in
theorem rb2Roots : dagCheckRootsFast rb2Mask rb2Goal rb2Chart rb2Cuts rb2Witnesses (fun t s => dagRefBucket2 1 rb2States #[] (rb2Buckets 0) t s.1 s.2.1) rb2StockWords 3 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb2Block0 : treeBlock 0 1 rb2Check = true := by decide +kernel
theorem rb2Blocks : treeBlock 0 1 rb2Check = true := rb2Block0
theorem rb2Known : Known rb2Cuts := aonKnNil
set_option maxHeartbeats 0 in
theorem rb2Stock : Lower rb2Mask rb2StockWords rb2Goal 4 := aonDag (aonMovesNil (m:=rb2Mask) (g:=rb2Goal) (w:=64)) rb2Known (fun _ _ h => False.elim (List.not_mem_nil h)) rb2Roots rb2Blocks
def rb3Mask := 0xc0000000c
abbrev rb3Goal := rbGoal &&& rb3Mask
abbrev rb3StockWords := projectDAGStock rb3Mask rbBase [0,5]
def rb3Fact := (rb3Mask,rb3StockWords,4,rb3Goal)
theorem rb3Stock : Lower rb3Mask rb3StockWords rb3Goal 4 := aonShift (w:=64) (moveSchedule moveStages [1, 2, 3, 4, 5]) rb0Stock
def rb4Mask := 0xcc00cc
abbrev rb4Goal := rbGoal &&& rb4Mask
abbrev rb4StockWords := projectDAGStock rb4Mask rbBase [0,2,4]
def rb4Fact := (rb4Mask,rb4StockWords,5,rb4Goal)
def rb4Witnesses := unpackWitnesses rb4StockWords [1027,273939,536071]
theorem rb4Stock : Lower rb4Mask rb4StockWords rb4Goal 5 := aonLift rb4Witnesses rb0Stock
def rb5Mask := 0xcc00cc00
abbrev rb5Goal := rbGoal &&& rb5Mask
abbrev rb5StockWords := projectDAGStock rb5Mask rbBase [0,2,4]
def rb5Fact := (rb5Mask,rb5StockWords,5,rb5Goal)
def rb5Witnesses := unpackWitnesses rb5StockWords [278043,539662,7694]
theorem rb5Stock : Lower rb5Mask rb5StockWords rb5Goal 5 := aonLift rb5Witnesses rb1Stock
def rb6Mask := 0xcc000000cc
abbrev rb6Goal := rbGoal &&& rb6Mask
abbrev rb6StockWords := projectDAGStock rb6Mask rbBase [0,2,5]
def rb6Fact := (rb6Mask,rb6StockWords,5,rb6Goal)
theorem rb6Stock : Lower rb6Mask rb6StockWords rb6Goal 5 := aonShift (w:=64) (moveSchedule moveStages [6, 3]) rb4Stock
def rb7Mask := 0x30300000303
abbrev rb7Goal := rbGoal &&& rb7Mask
abbrev rb7StockWords := projectDAGStock rb7Mask rbBase [0,3,5]
def rb7Witnesses := unpackWitnesses rb7StockWords [21032,541185,266753]
theorem rb7Stock : Lower rb7Mask rb7StockWords rb7Goal 5 := aonLift rb7Witnesses rb2Stock
def rb8Mask := 0xc0c00000c0c
abbrev rb8Goal := rbGoal &&& rb8Mask
abbrev rb8StockWords := projectDAGStock rb8Mask rbBase [0,3,5]
def rb8Fact := (rb8Mask,rb8StockWords,5,rb8Goal)
theorem rb8Stock : Lower rb8Mask rb8StockWords rb8Goal 5 := aonShift (w:=64) (moveSchedule moveStages [7, 8, 3, 0]) rb5Stock
def rb9Mask := 0xc000c000c000c
abbrev rb9Goal := rbGoal &&& rb9Mask
abbrev rb9StockWords := projectDAGStock rb9Mask rbBase [0,4,5]
def rb9Fact := (rb9Mask,rb9StockWords,5,rb9Goal)
theorem rb9Stock : Lower rb9Mask rb9StockWords rb9Goal 5 := aonShift (w:=64) (moveSchedule moveStages [9, 10, 11, 3]) rb4Stock
def rb10Mask := 0x44004400440044
abbrev rb10Goal := rbGoal &&& rb10Mask
abbrev rb10StockWords := projectDAGStock rb10Mask rbBase [2,4,5]
def rb10Fact := (rb10Mask,rb10StockWords,5,rb10Goal)
theorem rb10Stock : Lower rb10Mask rb10StockWords rb10Goal 5 := aonShift (w:=64) (moveSchedule moveStages [12, 13, 14, 5, 0]) rb4Stock
def rb11Mask := 0x4400440044004400
abbrev rb11Goal := rbGoal &&& rb11Mask
abbrev rb11StockWords := projectDAGStock rb11Mask rbBase [2,4,5]
def rb11Fact := (rb11Mask,rb11StockWords,5,rb11Goal)
theorem rb11Stock : Lower rb11Mask rb11StockWords rb11Goal 5 := aonShift (w:=64) (moveSchedule moveStages [12, 13, 14, 5, 0, 15]) rb4Stock
def rb12Mask := 0xcccccccc
abbrev rb12Goal := rbGoal &&& rb12Mask
abbrev rb12StockWords := projectDAGStock rb12Mask rbBase [0,2,3,4]
def rb12Fact := (rb12Mask,rb12StockWords,8,rb12Goal)
def rb12Cuts : List FBnd := [rb4Fact,rb5Fact,rb1Fact]
def rb12NodeCuts := decodeCutList rb12Cuts.toArray 0xb0432cb0cb2c30cb0c30cb 6 3 2
def rb12Streams : Array Nat := #[0xbcf8c,0x1e0f3c00,0xffd9860,0x1e0,0xf3b5ff9f,0x1fe6,0x1fe6,0x1ed7e37e76,0x7ffb0100,0x67f860,0x314,0x33e667f6,0xf0,0x1f8,0x67ffde77f6]
def rb12Chart : Option FC24 := some ⟨[2,23,15,11,22,10,31,30,2,2,2,2,27,7,14,3,26,6,18,19,27,27,27,27],rfl⟩
def rb12Sample := (0x361f070780e170703c0e0f0d82c060b070282402030080602,11)
def rb12Witnesses := unpackWitnesses rb12StockWords [7694,278043,801806,531975]
def rb12Buckets := dagExtractBucket2 0x8100000d3003040000000014400488003001 0x1526853341992b4095801aa6203496158807258e92d5c96258a90c4073142015080642010000f 9 4 12 4 1
def rb12Data := decodeNode 4 16 0x92d1025c00dc92c1620a62a16201314192c5620502a192c30191008100f0
def rb12Tags := dagTraceTags rb12Mask 11 (dagTagBases rb12StockWords 0xe01be3e05f0 0x849aa1e5571 11) 7 rb12Data
def rb12States := dagTrace rb12Mask rb12StockWords 7 rb12Data
def rb12Check := dagCheckNodeFast rb12Mask rb12Goal rb12Chart rb12NodeCuts 0 0 rb12Streams 15 rb12States #[] rb12Buckets rb12Sample rb12Tags
set_option maxHeartbeats 0 in
theorem rb12Roots : dagCheckRootsFast rb12Mask rb12Goal rb12Chart rb12Cuts rb12Witnesses (fun t s => dagRefBucket2 15 rb12States #[] (rb12Buckets 0) t s.1 s.2.1) rb12StockWords 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb12Block0 : treeBlock 0 15 rb12Check = true := by decide +kernel
theorem rb12Blocks : treeBlock 0 15 rb12Check = true := rb12Block0
theorem rb12Known : Known rb12Cuts := extendKnown (extendKnown (extendKnown (aonKnNil) rb1Stock) rb5Stock) rb4Stock
set_option maxHeartbeats 0 in
theorem rb12Stock : Lower rb12Mask rb12StockWords rb12Goal 8 := aonDag (aonMovesNil (m:=rb12Mask) (g:=rb12Goal) (w:=64)) rb12Known aonDecodeSub rb12Roots rb12Blocks
def rb13Mask := 0x333300003333
abbrev rb13Goal := rbGoal &&& rb13Mask
abbrev rb13StockWords := projectDAGStock rb13Mask rbBase [0,2,3,5]
def rb13Witnesses := unpackWitnesses rb13StockWords [23084,266252,805381,530949]
theorem rb13Stock : Lower rb13Mask rb13StockWords rb13Goal 6 := aonLift rb13Witnesses rb7Stock
def rb14Mask := 0xcccc0000cccc
abbrev rb14Goal := rbGoal &&& rb14Mask
abbrev rb14StockWords := projectDAGStock rb14Mask rbBase [0,2,3,5]
def rb14Fact := (rb14Mask,rb14StockWords,6,rb14Goal)
theorem rb14Stock : Lower rb14Mask rb14StockWords rb14Goal 6 := aonShift (w:=64) (moveSchedule moveStages [5]) rb13Stock
def rb15Mask := 0xcc00cc00cc00cc
abbrev rb15Goal := rbGoal &&& rb15Mask
abbrev rb15StockWords := projectDAGStock rb15Mask rbBase [0,2,4,5]
def rb15Fact := (rb15Mask,rb15StockWords,8,rb15Goal)
def rb15Cuts : List FBnd := [rb4Fact,rb6Fact,rb9Fact,rb10Fact,rb0Fact,rb3Fact]
def rb15NodeCuts := decodeCutList rb15Cuts.toArray 0x35d75 6 3 2
def rb15Streams : Array Nat := #[0x12a0,0x1c5700,0x8b948]
def rb15Chart : Option FC24 := some ⟨[2,35,22,55,54,39,23,51,2,2,2,2,7,19,38,50,18,34,3,6,7,7,7,7],rfl⟩
def rb15Sample := (0x6436130d86433098cc4c270389c4c230985c0e17110082402030080602,13)
def rb15Witnesses := unpackWitnesses rb15StockWords [26162,289842,551974,812563]
def rb15Buckets := dagExtractBucket2 0x1801 0x1992cb315b588246569314300f8804c2010000f 8 4 12 2 3
def rb15Data := decodeNode 2 7 0x1350bc
def rb15Tags := dagTraceTags rb15Mask 13 (dagTagBases rb15StockWords 0xfe078c33607f0 0xea458913a42b1 13) 7 rb15Data
def rb15States := dagTrace rb15Mask rb15StockWords 7 rb15Data
def rb15Move0Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 4, 3, 2, 5] 0 i.val)
def rb15Move0Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 4, 3, 2, 5] 0 i.val)
def rb15Move1Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [2, 1, 0, 3, 5, 4] 0 i.val)
def rb15Move1Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [2, 1, 0, 3, 5, 4] 0 i.val)
def rb15Move2Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [4, 1, 0, 3, 5, 2] 0 i.val)
def rb15Move2Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [2, 1, 5, 3, 0, 4] 0 i.val)
def rb15Move3Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [2, 1, 5, 3, 0, 4] 0 i.val)
def rb15Move3Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [4, 1, 0, 3, 5, 2] 0 i.val)
def rb15Move4Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [4, 1, 5, 3, 0, 2] 0 i.val)
def rb15Move4Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [4, 1, 5, 3, 0, 2] 0 i.val)
def rb15Move5Map (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [5, 1, 2, 3, 4, 0] 0 i.val)
def rb15Move5Inverse (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [5, 1, 2, 3, 4, 0] 0 i.val)
def rb15MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := [((moveSchedule moveStages [10]),rb15Move0Map,rb15Move0Inverse),((moveSchedule moveStages [6, 3]),rb15Move1Map,rb15Move1Inverse),((moveSchedule moveStages [9, 10, 3]),rb15Move2Map,rb15Move2Inverse),((moveSchedule moveStages [6, 16, 3]),rb15Move3Map,rb15Move3Inverse),((moveSchedule moveStages [9, 16]),rb15Move4Map,rb15Move4Inverse),((moveSchedule moveStages [12]),rb15Move5Map,rb15Move5Inverse)]
def rb15Moves := dagMoves rb15MoveCert
set_option maxHeartbeats 0 in
theorem rb15Autos : DagMovesOK rb15Mask rb15Goal 64 rb15Moves := dagMovesOfCheck (by decide +kernel)
def rb15Check := dagCheckNodeFast rb15Mask rb15Goal rb15Chart rb15NodeCuts 0 0 rb15Streams 3 rb15States rb15Moves rb15Buckets rb15Sample rb15Tags
set_option maxHeartbeats 0 in
theorem rb15Roots : dagCheckRootsFast rb15Mask rb15Goal rb15Chart rb15Cuts rb15Witnesses (fun t s => dagRefBucket2 3 rb15States rb15Moves (rb15Buckets 0) t s.1 s.2.1) rb15StockWords 7 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb15Block0 : treeBlock 0 3 rb15Check = true := by decide +kernel
theorem rb15Blocks : treeBlock 0 3 rb15Check = true := rb15Block0
theorem rb15Known : Known rb15Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (aonKnNil) rb3Stock) rb0Stock) rb10Stock) rb9Stock) rb6Stock) rb4Stock
set_option maxHeartbeats 0 in
theorem rb15Stock : Lower rb15Mask rb15StockWords rb15Goal 8 := aonDag rb15Autos rb15Known aonDecodeSub rb15Roots rb15Blocks
def rb16Mask := 0xc0c0c0c0c0c0c0c
abbrev rb16Goal := rbGoal &&& rb16Mask
abbrev rb16StockWords := projectDAGStock rb16Mask rbBase [0,3,4,5]
def rb16Fact := (rb16Mask,rb16StockWords,7,rb16Goal)
def rb16Cuts : List FBnd := [rb8Fact,rb9Fact]
def rb16NodeCuts := decodeCutList rb16Cuts.toArray 0x9 4 2 2
def rb16Streams : Array Nat := #[0x7b0e85f15f]
def rb16Chart : Option FC24 := some ⟨[2,51,11,43,10,59,35,2,2,2,2,2,27,58,3,34,18,42,26,19,50,27,27,27],rfl⟩
def rb16Sample := (0x743b0d8ec360b0182c4402090080602,7)
def rb16Witnesses := unpackWitnesses rb16StockWords [30266,529947,816667,267779]
def rb16Buckets := dagExtractBucket2 0x1 0xf 2 1 4 1 1
def rb16Data := decodeNode 1 5 0x1e
def rb16Tags := dagTraceTags rb16Mask 7 (dagTagBases rb16StockWords 0xc183c78 0x89cb839 7) 6 rb16Data
def rb16States := dagTrace rb16Mask rb16StockWords 6 rb16Data
def rb16Check := dagCheckNodeFast rb16Mask rb16Goal rb16Chart rb16NodeCuts 0 0 rb16Streams 1 rb16States #[] rb16Buckets rb16Sample rb16Tags
set_option maxHeartbeats 0 in
theorem rb16Roots : dagCheckRootsFast rb16Mask rb16Goal rb16Chart rb16Cuts rb16Witnesses (fun t s => dagRefBucket2 1 rb16States #[] (rb16Buckets 0) t s.1 s.2.1) rb16StockWords 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb16Block0 : treeBlock 0 1 rb16Check = true := by decide +kernel
theorem rb16Blocks : treeBlock 0 1 rb16Check = true := rb16Block0
theorem rb16Known : Known rb16Cuts := extendKnown (extendKnown (aonKnNil) rb9Stock) rb8Stock
set_option maxHeartbeats 0 in
theorem rb16Stock : Lower rb16Mask rb16StockWords rb16Goal 7 := aonDag (aonMovesNil (m:=rb16Mask) (g:=rb16Goal) (w:=64)) rb16Known aonDecodeSub rb16Roots rb16Blocks
def rb17Mask := 0xcc00cc00cc00cc00
abbrev rb17Goal := rbGoal &&& rb17Mask
abbrev rb17StockWords := projectDAGStock rb17Mask rbBase [0,2,4,5]
def rb17Fact := (rb17Mask,rb17StockWords,7,rb17Goal)
def rb17Cuts : List FBnd := [rb5Fact]
def rb17NodeCuts := decodeCutList rb17Cuts.toArray 0x45 2 2 1
def rb17Streams : Array Nat := #[0xcfcfff,0x3c,0,0x7e]
def rb17Chart : Option FC24 := some ⟨[10,62,59,30,11,47,43,15,31,63,10,10,27,46,58,14,42,26,27,27,27,27,27,27],rfl⟩
def rb17Sample := (0x743e170f8743b0d8ec361f0703c360b150281c0a,9)
def rb17Witnesses := unpackWitnesses rb17StockWords [293946,556078,816667,30266]
def rb17Buckets := dagExtractBucket2 0xe1 0x78813292c5000f 5 2 11 2 1
def rb17Data := decodeNode 3 14 0xc4059496284078
def rb17Tags := dagTraceTags rb17Mask 9 (dagTagBases rb17StockWords 0xf07c3307c 0xe15d11234 9) 6 rb17Data
def rb17States := dagTrace rb17Mask rb17StockWords 6 rb17Data
def rb17Check := dagCheckNodeFast rb17Mask rb17Goal rb17Chart rb17NodeCuts 0 0 rb17Streams 4 rb17States #[] rb17Buckets rb17Sample rb17Tags
set_option maxHeartbeats 0 in
theorem rb17Roots : dagCheckRootsFast rb17Mask rb17Goal rb17Chart rb17Cuts rb17Witnesses (fun t s => dagRefBucket2 4 rb17States #[] (rb17Buckets 0) t s.1 s.2.1) rb17StockWords 6 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb17Block0 : treeBlock 0 4 rb17Check = true := by decide +kernel
theorem rb17Blocks : treeBlock 0 4 rb17Check = true := rb17Block0
theorem rb17Known : Known rb17Cuts := extendKnown (aonKnNil) rb5Stock
set_option maxHeartbeats 0 in
theorem rb17Stock : Lower rb17Mask rb17StockWords rb17Goal 7 := aonDag (aonMovesNil (m:=rb17Mask) (g:=rb17Goal) (w:=64)) rb17Known aonDecodeSub rb17Roots rb17Blocks
def rb18Mask := 0xcccccccccccccccc
abbrev rb18Goal := rbGoal &&& rb18Mask
abbrev rb18StockWords := projectDAGStock rb18Mask rbBase [0,2,3,4,5]
def rb18Cuts : List FBnd := [rb12Fact,rb15Fact,rb16Fact,rb17Fact,rb14Fact,rb4Fact,rb5Fact,rb6Fact,rb8Fact,rb9Fact,rb10Fact,rb11Fact,rb0Fact,rb1Fact,rb3Fact]
def rb18NodeCuts := decodeCutList rb18Cuts.toArray 0x410000e13c20000006bc0000001780000002600000021c0001af104000306f0800062441000e27b420000000b800000817000020c4101c6d105e0001a20bc001bcc170000011ed00004185e0000004b80002c4178000038cf000000b5e00008d0bc000002678000205af00000685e0000e16bc0002c41780000082f00000035e00000d0bc0000009680000312d00000125c0010620bc000000208000001af00000035e0000006bc0000161780000082f00000035e00008173c000044f680000010d000000bda00000113c000000d780000082f00000585e0000000bc0000001780000082f00000035e0000007b4000000f68000001af00000005e000000034000000f68000001ed00000001a0000006bc000000f68000001ee000820b5e00000c0bc0000161780005882f0000000820000014b400105a478000005af00182091e0000047b40000044680036082400000001a000041234000008f68000001af0000d205e0000817b4000002d780036902f00008091a0000047b4000002f68000001ed00000685e00000003c000008178000001af00000685e000000434000000068000001ed0000001020000026bc001106f6800003c8d00000011a0001030b40000000680000000d00000001a0000004340000001680000202b0000040560000000b40000008680000000d00000105a0000002040000c4f70000019ee00002711e0000826bc030bc4e200000082e00000001a0000040b800000cf70000001cf0000223dc00004d784000102f70000005af000040b5e00000e0bc00009c178006105ee00000021a0000007b4003102f70000001cf00000039e0000820bc000008e78000011cf00000039e0000027b4000000d78000001ed0000003da0000007b4000004d780000008100007105a001c417b400209a178000005ed00000239e0000020bc000000068000011ed00000001a0000027b400000046800000022000ac18820000830bc0000dc1480000106f00000005e0000000bc000344178000031e100000585e00000003c0000161780000002f00000205e00000023c033888f6800408ced00000204c000043204000000f68000000cf00000235e0000007840000000780000182f00002091e0000007b40000000300000000d0000000da000002190000008f700000188f00000605e0000817b800009cf08002385ed000000bda0000030b80001062080071b42f00003605e00006c0bc0001c2d7800002c2f00000585e0000000bc000002d780000102f0006d205e0000000bc000000178000001af00083105e001da808c00000a1180000046f00000005e0000000bc00000817800d205e300000005e0000020bc0000009180000006f00000005e00000003c000188f1800000c2f00000005e0001640bc0000000780020906f00164185e0000011bc0000000780000000f0000020de00000003c0000000780000006f0000028dc00000073c000008e78000001ed0000520dc0000000bc000046e780041046f00000185e0000032840000061780000002f00000005e0000830bc0000001780000002f00000005e00000003c0000103200002046f0000008de0000000240000003780000002f00000001e0000037900000001780000046f000040a060000027b8000008e78000011cf00000135e00044f710003b5e1180000002f00141234600008d0bc006902f180000382f000070b5e00000d23c00001a1780000002f00144184c0000060bc0031023780000342f00004185e0000000bc000008e780000102f00000035e0000091b8000082f1800000c410000363c20000830bc000000178000001af00000105e0000000bc00000017800000c2f00182091e0028640b4000000f680002342f00000205e0000035840000064080000388f000000bdc0000817b8000008e780000002f00000035e0000040bc000082f680000002f0000023da00006113c000008e780000002f000811b5e0000021840000089700000112e0106e0bda0000047b4000000068000001ed00000001a000000434000000f680000000f0104e785a0000007b4000000068000001ed000006bdc000000038000000468000011c300000039003110e08c000008f7388278c2d0106e105a000c4e0b4000014e080031382d00000021c0030414b400001ee080000000e00000105c00000073c00000017800b49041000051b420000096840000dc168000105af000007b8200000d0bc000000d78000005af00082585e00000003400019e1700000010d00004785a000000584000000b080000002d00003605a0005827b4000002d78000089ed000000bdc00000173c000000b78000001af000020bdc00102f1340c0904f680005902f00000585e0000820bc0001062080000012e00000035e0000046bc000008f700000012e0000013da0000006bc0000000780000016f00000035e0000000380000005700000012d00000235e0000814b80000009700000012e00000235e0000046bc000008f6800000daf00000125c020c417b4000000d700000b48f00000035e00044d23c0000089680020b48f000620b4800000113400035e208000105af000000b5e00000d0bc00009a178000089af0000003da0000006bc00000227800002c2f00001135e0000000bc0000000780000000f00000005e0000000bc0000001780000342f000020b5e0000000bc000004178000005ed00000005a00000002c000044f68000005af000020b5e0000007b40000000680000342f00000021a0000006bc000002f680000010d00000585e0000227b400001af080000002d000000bda0000016a0000002f68000005af00000205e00000b0a0000016178000005af000000b5e00000d0bc0000161780000002f00000005e0000006bc000000f680000002f0000000440009c30b4000000d780000016f00000025a0000416bc0000001780000002f00000035e0000005bc0000001780041882f000067b020000004340000003680000016100000001a0000030b40000d81680000002f00000039e0000007b80c1904f680000202e0000000000000006a000001c8080a21b82d0000001de0000000bc00010417800020c2f00000005e0000027b4000304f680000014e031220b4600008173c000000b0800678c2e0000003dc00008f134000002f70000001ee0000010dc0000001b80b29041180000352100000785a0000000340000000680000002d00000705a000000034000006f680004ac6100000705a00000003c000000000000000000000000000000001840000000180000000f00000000600000003c0000023780000056f0104b08de00000b0a400001617800000c2f00000005e0000000ac000044f68000105af0000408c40000091b8000000d78000001af000001bdc0000004b8000000f68000001ed00000001c0000001b8000018968000001af0000003da0000617b80000123700000012e00000035e00008f68c0000003700001852e000000bdc020d817b4000000868000009ed000040b9e0209817b4000008f680000000d00000001a0000041b8000116f70000001ed0000013da0000044b8000000f70000009ed00000001a0000837b8000242370184185af0000000c200000440c0c2050d181640a1c300000438605902f70c00000006800020dee0000023dc00008f70d8413c23680000004e0000c1a5a0010414b4031142c680000012d00000025c0000004b80000009700000016e0000023da0000047b4000000f68000001ed0000023da000000034000000368000001af0000013da000000434000000d780000000f0000002de0000006bc000000d78000009ed00000001a0000005bc000000f680000104d0000003da00000c4b4000018a6800002dee00000025c00000b73c000000f680000394d0000070da00000000c000000b18009209a30000260da0000091b8000000570000011ed0000020dc0000047b8000008970000011ed00000001c0000047b80000189680000106e0000003da0000007b40000009700000246e00000035e0000046bc00000026800000c4d0000000da0000000340000003680000004d00000001a0000001b40000004580001a1a40000059100000082340000004680001bda40000000080000081900000103200006a0830000d51060001432340000068680000014d0000000da000002234000000f6800000dee0000028dc0000007b4000000f680000006d00000035e0000001b40000123700000246e0106c105a00000e0b4000306d080001b82d0000c0b5e0000006bc000018d781831342f00000705a0000027b4000302d780000004100000031a0000000340040d81680000102d00000605a0000627b80000000700000000e000005bdc00000c6bc0002c4f700000004e00000001a0000027b400001826800c28da10000170da00006e0b4000018d7800c185af0000002de0000001bc00000a3700000146e001816a060000027b800605af1800070c2d00000005e0000830b4000000f70000009ed0000010c20000001b80000123700000006e00000725a0000004b8000018d780001b12d000001b1a0000000340000004580000106d00000011a0000000340000000680000000d0000020da0000002340000003700007246d0000048dc00012c1b4000104f68004189ee0000c28da0014821b800000020800000041 35 5 7
def rb18Streams : Array Nat := #[0x149,0x292,0x6000d100c01c0078581,0x19606704a22,0x300c0e11ea56,0xc0718169246,0xc658c31c60d1953942c3114688d4e745,0x71800a2800,0xc6339c6b196306aaaca18e189,0x18c0000c00688c008,0xc0618630c60619,0x18c31860c61818e91861a,0x318318c6000300,0xc6018c6300,0xc60618c6300,0x618318318c0c8c18c630c6,0x318630c6318c619c60c6343,0x318c63230,0x6300c60c60000,0x31801804018c1c831800,0x631918638c18ca7230306246318738c46ad,0x31860947489186,0x8c00511800,0x631a8ce31c60c6a9c8c32189,0xc60000118c18c0600,0x71801285000,0x30c31800021863063000,0xc3186738c318cea469d1a,0x319184a50d0e1d1c47,0x30c18c8c0c4a2a1a,0x1958c8630c064e49c61a,0x2318c18d18c3103241861,0xc6b1830c3138ce0d1109,0x2c63518c6a3518606060d6346343007033c71c3,0x46006000a1d18000,0xb18c6a31a8d461830061cf0e0d634634070,0xe300000a05,0x71800a2800,0xc6306318306808c630c64a,0x3186186060c4600,0xe318c860c631e4306306b0319c68630c6186,0x18601887446,0x32318c68c319ce118e3062358ce58c18c30618b19,0x19c18ce30c6319c1a3461830c8cb,0x630c631830c630e35bd48d,0x618c318c0c3244e391,0x3191848e23874a191a,0x318c6318000000,0x1860c63180619,0x30c18c5181894acea1a,0x318603385223,0x8c546000700,0x63030c631800,0x18c18c6300000,0x8c07005a83a30000,0x1391c863180619,0xc9c8c318603270d0c61a,0x34e3190c6318c379c321ac3,0x630c318c600000,0x203182040c3190630000,0x191868c61a31861a318c6,0x1ce3830218ad223,0x319184a50d064187,0x670c6183270c630d0909,0x118c6460cb0c60c0634630c6186274c758f1c63,0xc3087486068c,0x18c1088c60c6,0x1390b29c043186,0x322319c6708e306318d68c318ce18c18c30630c19,0xc6318c631834b468ce8d,0x338319c30c0c9121,0x16161070931cf,0xc1418201c021a05,0x31851860831c1,0x31850,0x3032a,0x1828421a5,0x94804a5,0x2528,0x300007001a206000,0x602518872,0x146208c,0x452209c,0x18c001a2300,0xc03194618c60,0x30c90671806,0xc618c8a418ac338e3272,0x63538c324e30b0d4b,0x18c6a9c6065a44e30d6,0x318c38e8d,0x6307238d,0xc3,0x18d18c0e358c68e3,0xc318c6080600,0x3223118c27183188c632,0xc6318ce8c,0x6340718c634718d06358d,0x31a318630,0x606003463180,0x31806306300000,0x6000c60c0302000,0xc0c60186863,0x31818,0x6018c3186322,0x300c206706,0xc1180c6306,0x46180c000500230c038018,0xc601800034023,0x18183006001c300d0c63,0x6303186030641,0x1a8d0,0x2900948d,0xc038001463060000,0x30e1431463,0x8c1d0410c,0x180,0x107428c43062,0x20c1c000831830000,0x231874008c,0xd21861c23180,0xe84630118,0x691180c3180,0x38c0051403000000,0xc618c38318c18c6738b18c61a72062a29,0xc6318c68deb4670c60349,0x18c6318c631860630a,0x18c6318c318,0x618c61c0186184,0x19c6063064,0x60d1860c642,0x630c1a93864064,0xc063460c622,0x4748,0x7180318c318c22,0x18e0630186306002121,0x1834618c3088,0x122039,0x631918c646546a30449,0x18c445,0x180c60618c63000,0x319186461c238ca541a,0x1860608310a3,0x630c0c8608506,0x630d0c2,0xc1806,0xc680641906,0x61a3183180c600,0x31918643847194a8e1a,0xc603041884a3,0xc0c68c631860c300,0x318c63186000000,0xc18c60000002107,0x186318303030109,0x30c68c3110,0xc183043a46,0xc18087446,0x318040006308318000,0x200288c0000000,0x1028940,0x8c00511800,0x80c8112,0xc6306318c30ca19e8c18c318e631a18c38d6306b0c18c7,0xc618de32c63467518d1832,0x30c0b0ce300184841,0x603181000c0630630000,0xc618cb830c718c30cf0e1ad32d234a191a,0xc6318c63064346746b38,0x6018c074a46,0x18061608e46,0x186006,0xc6318c6190d6338ce30c0d633bc672086cc2506,0xc6318c60c6068ce8d3a8,0x18c6318c60ca661ac6719c618328d633bc67028,0x18c6318c6a79a34341ac6778ce0,0xc6318c318d1a30c318d38d0,0x63186318d,0x31a318e68c6358c6718c6518618c338d430cf186,0x30c631800c61807180c030c1609,0x61863030c30583247,0x6318c600,0x60c631806060042000070,0x60c1019448c,0x180c6300060007021,0x8a8c0e0000,0x412,0xc0302d273a46,0xc0631800300380061,0x60c630180000,0x18c006,0x318060e08646,0x60658630c70cf18c30e990d19618c630c8c6,0xc6319c6318c646351ac30,0xc1829180e2,0xc486,0x31863586318c6718d0d18d19c646cc68d196186f1a18863,0xc6318c633a18c630191aa,0x181801ac6318c300e30c06030c10c1,0x3180630630c006018020000,0x11a753a8028d5100b0,0x4618060300000050c0023,0xa0aa008,0xc0c70001028a0000,0x1072ab000,0x942,0x144054a0,0x23038068180000,0x300286,0xc0,0x28aa040200100,0x5154080200000,0xa0aa0080020,0x83953801c00030,0xa25480,0x11800a01a3000000,0x7181450101800000,0x1c671860ce718c6b03468d46718c65,0x118c18d46306318186a718c2a3060b,0x18c631ac686319c61a29c6,0x318c6318c83,0x18d18c83180,0x231a318c18c30c3063518c6738c18c318c630c30303,0x18c6203181c0c,0xc6318c686318c6338c60c,0x38c60c60c18c6738c60e60de319c630c319418ad159,0x630ce030c880,0x38c63063060c6718c30c68d1119c630c3523,0x6318318306318c30c6318c61863,0x18c6318c618,0x630618,0xc6318c63031818c618,0x30c31aa1a3,0,0,0,0x18c18c0180,0x18c8c634619c4638c1aaa88c6338634308c606,0xc318c318c670c6338658d5,0x6318c6318c6314e,0xc6318c6,0x3386338c318ce0d518c630634318c,0x6318c6a318c618c,0xc630c,0x318c6,0xc61a318c6319c6,0x306300c63386343467,0x8c68c68ce718618346318ce30631a8c6f1ad6738e606,0x3018602,0x318c6318c633a18c318a,0x18c8c63188c61a318d0c63,0x71a318c4e318318d0c63,0x6318c6338630ce1ce51a2d,0xc6318c6318c686306468a,0x68c68c6318c670c33d0d62ce,0x30c6318c3518d,0x318c6318631a8d6460631867,0x318c6319c631ac6318c630c6346f98d468,0x6018ca30c630,0x318c6718c633a18c356358a,0x18c8c60c6a30c8c38c651a460c60e4,0xc68c6180c0,0x8c301801816018000d0601ce03,0x4631a8c60c61ac31c306303031a30c31863,0xc68c600630,0x318c6318c631a31a34318,0x32318e68e70cf238c1a1ace58c460683,0x18e350c618d18c67,0x3061a3,0,0x11a318d18d18ce18e0c6,0x18c8c63063518c651a3063106387498d6b20cf,0x1860c64630518c6a318c46a3460318c4,0x1180600601401,0x318680c60180,0x327190ce706a0c6318ce5186b1ac60c60c62c,0x14350c631a8c338ce30630c,0x18630c630c,0x618c6318d,0x3018061a230300,0x20c60,0x32b1830c6319d18ce318d,0x231831a8de1c6301a30318c80c0cb,0x3190c600c3,0x318618304618,0x5064,0x318180340303,0xc68c6060180,0x630c0e18018c030190b0302,0x24432a0,0x61830304823,0x3186018634300d03,0xc6b18318c635ac1bc6319c6b1c631818e0c88a507,0x5500,0x460c180346186,0x28aa0008,0x1400502900,0x230c06068031800,0x118600001a0063,0x2000d00c001c,0x343a338,0x1a28e,0x69ce1c0c638c0635538c323,0x341d18,0x218c68c0ce,0x4000d00c6001c,0xd28e,0x639ca34e32a3181c6183,0x386319c62a,0x1551a8c60c183272721,0x11923218c62230c,0x38c18d2a30069c69d153a7,0x18ce06a31938a3463058c3183,0x61874630,0x68c6300,0x1c69d461c38d0d2952,0x45015,0x63120d,0x68c4028c31c70707,0x306318c00000,0x5154200200800,0x8c63518c60c31806a7118ca3060b,0x63460e18c44,0xc631ad0c6319c606a9c6,0x6318c318,0x301860318c6100060,0xd18708,0x23068c70390307,0x4634630c00000,0x3191862c214a8e3a,0x8c0300681830c00070070,0x8c3018018068181830c000,0x118603003001a003,0x8c303418600300,0xc618606,0xc6000c60618600,0x230c0000d0c0186000,0x31ab18c58c20618c6aab18632738ace0c387,0x340ce8c6200,0x70e411c09,0x12501481,0x30aa,0x31918384394a8e5a,0x200068060001c01c0b,0x5019d18c470e0,0x61804944e,0x1a720c61c60618c6aa718c32b1ac4e0d60b,0x318c3186a73ac338d6aa7,0x6318c312238e09,0x8d070000d18c3c1a8d1635,0x38c60d55a8aa22738c3ce31c11839,0x280080e029050000,0xe355eaa232806738b18e31c45839,0x2841401,0x632b2851003031c1c70707,0x318400c61063000000,0x3220ca9060c0e9969e,0x14005142000201c20,0x11806006000180280381,0x323938719520c0c,0x8c0701408c00,0x8c7002811800,0x8c0a2300000,0x500145080010,0x1c08580018194460000,0x2a3902a40,0x6000d1180000,0x60286,0x30,0x231a300c0000000,0x61805186,0x18606,0x8c0301418461800000,0x145508008000070,0x5055010010,0x1032a30060070030,0x28a8e400,0x11800a040000000,0x8c0a230c000180000,0x1830c35aa35186338c63463063463,0x118c6a318c18c35863860c6a0c618c6418c0319,0x6346302180e0e,0x318c631a18c6346ac6719c06,0x18c60c6323186355463c863063898d6b1d20c7,0x6318d670c6a34606739c9e,0x1860c63051ac6319188c6a8d461c4643183,0x231a300000,0xc286,0xc61a030701842,0x318c6318ce8d0c630641aa,0x318c18c643230e30c6aa918b20e3183,0xc68c6070642,0x318c6338de8e318c2c6b1aa,0xc9ce0d419c650ce4618c6b18c6306310c3183,0xa86a1a30c6318c6306183,0x18c63195,0x6318ca318d,0x1ab0d0c6338c634631a1c,0x218c30,0xd1a318c634618c32d0339c6,0x1861818c630018,0x463518c378b0c61806a30c323380339,0x18d1838642180,0x14441409,0x11d1901ce83,0xc8ce70c671831a8d,0x6338c618000e01948581,0xcaaa88ce311c30c634618d670c68615063183,0xc30c631a0631a186738d,0x186319c60631ac64635,0x630c61a8c318d18c18c68c6318c1bc673a8c6b1ac63,0x31861200c6,0xc6318c6a418c63063,0xc6318c634638c630318c6,0xc0606,0x48631a9c318ce319c1863,0x18ce318c6358c6318ce318c631833c61a8d,0x18648318c06,0x194339c32c8e306318de86338631503183,0xc318c18c35469c6718d,0x318c6738659c60c631bc6338630c0c6306294491,0x8c931ce4b067a1ac328c0c,0x118cb431a61ade5718328c0c339c34719c72,0x300087446,0x11ad78d6b463188c186710d38f328c618ce3,0x61a3,0x34672,0x6031860318c60002000,0x6030c018c63000,0x5068c11ce,0x1282a800,0x6030180c063063000,0x34608,0x531de418c74b0c65060c67258632,0x6,0x3461050,0x50c60,0xc60,0x60049192,0x60,0xc003a446,0x6718ca74c6a71ac346339c618c6a18e5861bc6,0xa0000e029050000,0x18003060000107020,0x738e94ea,0x23183460c1a8c64346380e28d58c62f1,0x8c030068063000060030,0x8c0701408c00,0xe306718638192910b,0xc6a306869520c71a87,0x231a3180018000,0x118c1aa45a0c8e41c39,0x1383069c3100c7,0x230508c30000,0x230c0d03180000,0x8c1446000070,0x58e751830686ad1d52,0x3460c60caa41c839,0x1c64008039c810e30000,0x44623063460e338c,0x18c0c6a06351838ce8ce9,0x38d4e31a8c61943218c861,0x1ab0c8630c0711c,0x928,0x2863060d2b1ac8f38670e39,0x14e750e0c712caa339c652de3118e709679,0x460d18640c90307,0x4634630000300,0x318631819061852a4a,0x4600034018c00020380,0x12288a401,0x28c3218d0c110,0x6a418d628306318c6a8c618631831947019,0x18c318cb287468ce8d,0x18d4631a338ce9c60007,0x71a8d5400338d1a01c058,0x7001450300003008,0x50950a0,0x11806006001a00c3186038030,0x4603800e02838118000,0x118600180034300318000,0x5518c460d628c18318c6a8c30c633a70e830739,0x280ce8ce1c006,0x2d539d630c58c6318c3197a741947,0xc8c6740,0x118c19c1acf,0x14418d0d100,0x1000340c18c1c01c0000,0x30c0c31c1c645,0x1861035649ce,0x11860030006803063070007,0x2ce758d3a968724696319ce343431ab3d0e3a468f,0x356418c31c91c0,0x58d60c30c90cbce3474ef,0x118001a00c61000000,0x38ce339c30306719c61831819e585aaa4524,0x11a70f0000d39c59d4681635,0x5020001400a4001c0,0x8c30180e00700002860c023,0x46380e0028e0118000,0x46060143a30000000,0x1c6a3550002c071a340,0x38c180ce30c811,0xc6a328c19460c18c6a8c30c63,0x18e31868d4318c63463,0x6318c,0xd4430,0xd46318c306318c630c63,0x6318c6,0x1c6318318c1834602338c3192,0x318c6318ce30c31a46719632,0x318c38e8d,0xc618306,0x8c303418600600,0x8c303418c3000030,0x230c060680630c00,0x58d56328b18d4618ce538387,0x1a31a0,0x2301a06300000,0x6a319418c6a8c318ce538387,0x618c73a8d,0xc30630c318c0e1d2954a,0xe318c18c18318ce718c1bc1ac68c0a118ce718c18c1a83,0x18c6318c671ac618671c6a4690,0x18c340630340180,0xcb1c39c74a54184,0xa2a80020,0x47002811800,0x24,0x3814500000,0x18c18202318c32,0x6300063030c6000c,0xc61800018c01863,0x38c6338c31282718c63191863,0x318318c,0x18c0018c031800,0x30c1811861a30c670c3431a,0x18d54460635ac5181833a1ce00e318de8d4618671863,0xe355e319c6589582718c63191863,0xc18318c,0xd18e4006b1a18c0,0x8c30180c000034300063,0x63518c6518328c18339c8e1c63546186738c3,0x1c60c671a31a8ad1c6318c683463,0x63030c60,0x350106300,0x1a8c631860c88c6318c351863,0x31830c630d,0x8c3018018068181831800380c,0x46180c0600180680303063,0xb19ceb1a73a91ca322cb5e393a58c6738d0d06bc63,0x350e3903186180,0x40000080060000,0xc31860052,0x339c631ce0d1a4e82a39118ce738c34651863,0x51a023186339c6067,0x39c6738c301e2c19c671860658c6aaa0514,0x8c860c78e062c0d186186,0xa04000500290000,0x1186000068600c60000c,0x8c301800000340606063,0x71a9ce5a91c6439183786718d4632c61863,0x34e40630c0,0x19c018c902,0x23000003400630000,0x34419d0c60,0x2000001a00610001c,0x316844e,0x35419c5060d035818c633aa30c31863,0x11a318d6346318319c318ce,0xcf1c3061ac0c631c618630c6a5252a,0x306306b50350338ce718c0c63467,0x30c0019c38c0600c0030090,0x6062271d04,0x18e31a9c6462a3463038c318316b1c73d20c7,0x63060c62c651a70ce9d,0x18c714758318d4e32246a3463181c18c3183,0xd1006743180,0x860c6338,0x1c738c6352751a30630c3183,0x19c618c646a18c6318d,0x18c6318d1a318c318631830c618c,0x6318c63180,0x18c6318c6318c6,0x6306a30000,0x468d63432318c618c30c0c7,0x319c86186,0x30c60c63,0xc618c63191,0x619c1803186320c1,0x18c240c3,0xd510,0x518c69c6338c46318c6338c6ad631818c,0xc68c60639,0xc6318c6719c618630621a23cb,0xef26b18de70d5e72c9cb1de2a34e5a30630c3963183,0x206800d0c60,0x6a338a0c80c6a8c30c60ca019,0x1a8940d0630,0x340ce8c6010,0x30c18c630,0x510c0050ce3,0x3180c630c653a0ce8d,0x1a30410003460c6061920e0b,0x6821280683,0x206300c618d060,0x18c63518c618319c3060c6181a06318c6318c618631863,0xc64631ac6318c6314e318e,0xa4071c08058000140c01863,0x1860c31a80ce31a018c68c6338c738c6378d6a0631ac,0x55000,0x30c618c186091,0x18c618c64630d51a30e1c183,0x6063018c63000,0xc6a3068618e8e9523a,0x6318c630030000,0x460d18741c90307,0x118288c0001c,0x118c19063aa23440e39,0x461800343018c0580301c01c0f,0xc638a318d4e328d18c60718c306596f78e2d20c7,0x18c630c1d65849047,0x489,0x8c1828c32870,0xa2a840000,0xc1032a3000,0x50a,0x8c1440000,0x2354618070000,0xa4000051029000,0x8c700180030028030623,0x631c0000680323,0xac05611ce07,0xa2081409,0x14190,0x58e4ea301a1ade952,0x524,0xc6190,0x328c18c1af5aa41c839,0x200001a003070b007,0xa9200ce8670e0,0xb39c03186921,0x186908e4e,0x31c72d47218a31a9c62a3463181c18c6183,0x606318631a9d5a70d19d,0x3232a0c3056741c7,0x500001505,0x8d5180380000,0x3943a18c6030c,0x30c318c603060060,0x318c60c304907,0x10f06ac1c70344d6b075a81a0e35,0x2810000140829002c1c0,0x39020000739081c6002c0,0x2501d1d381,0x47016a0e8c0000000,0x4444,0x5218c6430c1c30c,0x60c63180c0000,0x3186406,0x150d434618c6318c60c183183,0x4e318c31a0c,0x518c630c670,0xa18c8610c4318c32,0x18c624,0xc6018,0x318,0x630,0x14318c68c618d63186867186186,0x20320618c6300306003030,0x10c60606721c,0x2c22c3953878180000,0xa90c8e290,0x11110,0xc60610032,0xc60,0x243180,0x1a0e240c61c,0x4150,0x3418c0720c,0x618318,0xd1c4831c630,0x8a2,0xe75183434e54870d03,0x746304068,0x39c618c183386319169129,0x71a9ce5272071a8c30c71aca8f0c6b,0xce1241c06463,0x4e2a000b00,0x500c32c2c39c63,0xa80a40,0x1c2001943118000,0x39c3386306185a489,0x630c0c631800,0x50a40e07a8c60e30a35838d6b,0xc080618c83180c00c006041c30,0x19c30190748d1c4,0x29ce38a8712c354e752c678c4725879,0xa024013815,0x2b485811e0046321838e388707,0x1400407014828000,0x492,0x148400005001840700b,0xa8d00418e0e,0x148014071800,0x4683180d4e8646403153af1631,0xca3188c611834a8d2,0x615,0x4684,0x18,0x306104,0x305,0x18,0x18c340630030c0,0x1242928,0x24a12,0x503462820,0x12421481,0x46000480e00d00c60018,0x2300100c6000000,0x18c1a00c180,0x344019d0c0,0x230080e00340063000,0xa22a8120,0xe1c382849,0xc71a75180d0d1d1d52,0x6306480,0x118c1aa4838e42c39,0x11838580014011800,0x1442a020,0x501c8000140319000,0x5200501c6000,0x28320,0x14501502400,0x28310,0x468c68c631a318c6000,0x241c020a78e716,0x800a200000601c0,0x10380681800,0x90a031440,0x18c3008c031c1c034300c3,0x318603063064219,0x46180c000090038034003,0x100010038000d00583,0x1690118c9c,0x1000340307007000,0xce32c700631864921,0x3860c6348,0xa033a3387032c8,0x1861049c,0x3a4,0x1400039000000b5003,0x4a0028a000,0xaa358a0c62031aa30c31aa281c319,0x31841d1a04,0x351ac6318c8ce338b3c6,0x503100063460d21070b,0x70c3018c618c30c699671e18d6a5294aa,0x35a81a8c670631a318c0c63463,0x1800618c18c060002407030,0xc644618c631a30c6318c18c608c6183,0x180c631863569c68671af,0xd460c63460631a318c7035aa319c631ac,0xc689d68d4338c31ac63,0x318c319ceb0ce359c8d5,0xc62a,0xc8c6318c0c6,0x31864,0x618d4,0xc670c6318c6318c318d1a168ce346b,0x2a800]
def rb18Chart : Option FC24 := some ⟨[2,22,51,11,62,47,10,35,15,54,30,23,27,46,58,7,34,3,14,18,26,42,19,50],rfl⟩
def rb18Sample := (0x743f170fc4c3f038fc743e170f8543e130f81c3e1d0ec643b0d8ec343b1d0dc5c371d0d86436170d84c361d0cc64330d8cc2633170bc742b170ac542b0d8ac5c271309c0e271d08c0e230188c361f0707c0e1f1d0785c1e0d0781c1e0985c0e170185c7416098580e161703c360f0703c0e0f0d82c260b0382c060b15028340a07028060a110082402030080602,63)
def rb18Witnesses := unpackWitnesses rb18StockWords [30266,293946,818222,1078811,531975]
def rb18Buckets := dagExtractBucket2 0xbab2ba810000ba6100000000ba220000b8ea0000b8a2b881b652b567b52200000000b4090000b3a30000b381b3610000b341b2860000b1e5b1c1b1a1b1430000b102b065acfcac450000ac210000ac01abc20000aba10000ab81ab23aa09a9e1a964a9410000a8c4a8a1a881a861a841a80200000000a7e1a7c10000a7a10000a724a5ea00000000a583a2b7000000000000a2430000a221a1470000a086a06100000000a022a0019e4e000000009e0200009dc200009da100009d819d619d419cc49ab100009a6200009a419a020000000099c2000099060000000098c200009863974994f394c1000094a1000094059346932192660000000091c50000918200000000000090e50000000000009083000090618f0b00008ee1000000008ea200008e8100008da78b158a65000000000000000089a6000000000000898188a786918604000085e18564854185218447842100000000840183e1828b000082618222000081e200000000816400000000000080a60000808180617fe47e6c7e4100007e217de200007da200007d817b527b2100007ae200007a8300007a230000000079e2000000000000782e77c377827723770175ab754374c474827442742173e27383736173227266000072410000722171e2000071a20000718100000000706970410000702100006fa400006f816f0400006ee16ea26e626e416e02000000006de1000000006da2000000006d816d6100006d416ce36baa6972000000000000000068a66881680467e167c16763000000000000670366e10000000066a20000664300000000000000006621646e63c5000063630000000062c500000000620600000000000061e1000061c160e700000000000000000000000060070000000000005f8400005f615f415d125ca300005c24000000005c0100005be15bc100005ae700005ac1000000005a82000000005a615a03000059e1584d000000005802000057c20000000000000000000055ef0000000055a25581000000005561000053ec53c153a10000536200000000532252a4000000005262524100000000522151c3000051a10000000051624f134ee14e6400004e41000000004e2100004e014de100004dc14da100004d8100000000000000004ce54cc100004aef0000000000004ac1000000004a064965494148a54881486147a60000000047814669464145e345a2458100004561454144c444a10000000043e6000043c1000043a100004343430242c242a10000000042430000000042020000412740e2000040a200004062000000004022000000003fc300000000000000003e6b3c3200000000000000003b2800003b0100003ae10000398b39230000390138e138c1384437860000376136e436c1368236613622000035a40000000035623541000034e30000000034a200003481344200000000000000000000000032ad32813261000000003203318400003161314130c4308230610000304130022fe1000000002f832ee500002e83000000002e42000000002e212dc32b5400002b022ae12aa22a810000000000002a612a412a2100002a0129c2000029a1286a282227c3000026c8000026a10000256a2541000024e32445242100002401238400002342000023022246220221e12183216120a60000200500001fe1000000001ec900001e8200001e610000000000001e03000000000000000000001d65000000001d41000000000000000000001d0200000000000000001ce11b2e00001ae21ac100001aa10000000000001a8100001a61000019490000000000000000000018c40000000018a1000018431821000017e21783000017610000000017410000172116850000000000001661000016411621000000000000000015c300000000000000000000144c000000001402000013c213a100000000136212e40f3e0e8500000e420000000000000d480000000000000c4800000000000000000b670000000000000000000000000a87000000000a230000000009e2000009c1000000000000000009440000000000000000000000000000086708410000080200000000000007a300000000000007810000000000000000000006a700000000000006620000000000000603033700380001 0x5e6c395bac3851a9375109364d692c4706374546333e462b3da6213b06203443372f03332c232b2b432524431f1ac31b18a31508c3145ee94c5fc33c5f80405f60345049364ba6414526313ae62032e3352b232508a3145fa0415f40255f201e5eec385e26205e0c385fef455f0f445e492d5de92c5ec64250c64050262a4d462046c3414b83354503253ac3143400415ea03d32a0292b0019188009088008500c42518c414f8c4044e93d2ae6315d63315cc32a4fe94c4fc9345e29424f29404666414b66353aa6203263415e033d2ac3255d40255dc03c3240290860085d83405d20345d29345d6f445d4c423206350846205d004257c0345ccf4455a9424b434224001108200802a0084f09344eec4057a0405c602823692c0e6314322c383a862023e31e5c201e5c001c5e6f445e4c435dec425729435589424fa9365169354ec9344d292c4b264346463544c6313a662036e34332833731e3352ee3312c032b2aa32523c31f1843150803145da0425ce0255ca01e5c80125c400f5be00e4d0c383a492c2a863107e6205aa3315b83285b431d5b633d5b233c5ae3313666344ac6295a83313643295aac384aa9373a292c36263723a62b18062107c62059631b5a603623632854ec424a86425a232523431d54c93454ac4236064359e04259c01e546c4258203454493458c02858a33459204058c03458a0305866345429365846252a6325582025540c422a463123262a59633159404259003158e02a5880295800280e800857c93457a33507a3145bac3856e93753e9364cc92c4a66373e262b3d86213a062035e3372bc32b2a232523031f1aa31b17c3150783145b00375ac02b5a40255a001f59a01b59801357e00f5780094a463556c33d57003d56cc3857493d57292d56e92c4a233539e31456a03d07600855692c4a06353d662139c62007431456602a56092c49a63539a6204983344fe9414f294056093e49663546062944a62539862053433d3163292ec32507231455e03d55c03c55a01e49293552c01a55093c49063454c03454863c53233053033052e63c52c03c544034542028556c3853c63348e6293d462139662053833352a33122e31f1a831b17a31507031455403355203154e01f54a01b54601354000f53c92c48c63453892c31263452633453203453002848a93522862a17862052231452e01952c00d52892c52662052292c48863522631e53492d52a92c48663539462031032a22431e17631452402a520008564c3850c63556263355862153e62053a33348432945e31f44831b3d231539231453603351e03130e01f2ea01b2220131a600f17400906e008518c38518f4451af4451692c39031451403106c00850ac3850092d4f892c38e6204e433106a3144f692c4fe6214f262048232938c31450e03106800850ac384ce92c38a620066314508036504f444fc620500f444fec424fc9423043290643144806294f63314f40314f00284f8c384f29364ce92c47e6373886203563374e232522031f1723150623144ee00f4ea3401706204e03364e06204e4c384e292c38662030032a16e3144de0364dc008510c3850c93650692c5026374fa6214ec62047c3374e832745c31f44631b3d03153843143540374e60274da0252fe01f2e801b21c0131a400f16c0090600084d0c383ce92d38292c05e6204ca31a4d0c3838092c16a62105c6204c831a4ce00d0c292c4cac384c892c3cc62137e6200183144c60364c402a4d6c384d49374d292d4cc92c47863745a62b4446273ca62137c6203523372fa32b2e632721a31f1a231b16831505a3144c200e4b0c3849c94047a92c0583144426304baf444b692c482640440324480940498634466c4c4b6c4049694047e93443e63021434d4b401c494c404ac0344909344b0f444a493548e9343c862021234147633d2a03251e831d4ae03d4aa0254a801d4a492c49ec383c662049ec3849492c48094043c62449a03c49801c49492c3c462048a3311e631d49203149001d1e46281e231c48a92c1e031c1663144880084a0c3849c92c48263549662148e62048c33243a31a3c23144860311de01116400905600848062048093448293447e62047af443c0620476c384bef4446c9414bc93d4b89354b292d4a692c4a263548463447c62a4786204383263be31421004147403d29e0191d601116200905400846af4446ef4446692c46af44462942052314466c4246094220c33546292c460620470f4446cc42468c3846492c45e64245c62a45a6204363263bc31420a03545803129c01916000905000844ef4441e63440e31c44294040c31c452f4444063440a01041c94044ef4444ac4243e94243464242a64041a63434e3431d432941431d40831c04e31443c93443263440631c44a92c43a63443033440401042434040201042264040031c3f431c442c383f201043c9341ce3413f031c3ee31c43c6203ec01044093443e92c43a6341cc0413ea01015e00943293443262043492c4306344289361c831d42862042cc3842a92c42663642462a42262029a0191c401115c00904c00841cc3841cc3841ec3841a92c41801904a008298324414c3841262029602415a0083f433440cc383f20284069363f03363ee3284066203ec0283fc6203fc6243fa0283f492c3ee6283ee3143f26283f06203ec32840ec3840a93640892c40463640262a4006203fe3193f83153f63143ea036454f44450c4244cc3844894244693644492c43864243663642e34242034041632834c0432920251c201d4100113e80101580090460083e4f443e2c383e09323ba3143de0250440083cec383d4c423c89421c06293b631a3c69403c49343d6f443d492c3c26343cef443c09423cc01a3c49343c6c383c46203c892c3c26343c06203b6c383daf443d8c383d29423d09363ca92c3be6423bc6363ba62a2903251be31d1543150423143b80323b400e3a4c3838e93638292c28e6250406203aef443aa92c38c6403aac423989423889342f66353a801a3a4c3839693638092c28c62503e6203a202539a03c15262039cc3838c63539862139662039433115031503c31438ec3838c93638a92c38862038632514e31503a314382c3838092c03862037e01a37a0280a00083b0c383ac9373a692d3a092c39e63739263639062b38462a37c6203483372f432b2e43272b831f28a31914a31503631437802737600f36cc3835063334a620326c4c35693421464d34e63136a02836632436403436cf4435c93e21264128832536803d36202536001b35c92c35893c3566201ce94c35125034ec381cc64c34af44372f4434094137093d36e92d35e92c35a63e35462a35262021034134c327348314286019148008342f4432692c30c93c33e02832cc4217ec3831a9423069362fc92c2f86202e03322da3312823251bc31e33a04233803533602933401e33201132ef4432c92c304934236028326c4217ec3831694230a93220c6352f66202803251ba31e14431432404232203132002531862031433c31893c31233c31492c31262031c93c31a92c31662031003c30cc3830a92c30233030292c30692c3046203000302fcc382f8c382f692c344f44340c4233cc39330c3832a94232892d31e92c30e6423086322fe62a2fa62020a3352f43142de0262d802527e0191b80121460091420082d03342ecc421406202d63422ce3342ec92c2cc3282e20102e0c382dc0102dac382d692c2d0c382ce92c2cc31424c01913e00813c0082f0f442eec382ea9422e89362e692c2e46202de3362d833527c32513a3142d40422d20292ca0282c801e2c60082be0312c2f442c0c392bcc382ba9322b83141380082aec392a8c3828e92c12c62026633625c3342b2f442ac92c12a3142620402580282566402543402aef442acc422806351286202783422523342a60342a8c382a093728c92c2886371b662b1366211266202723362a401b26e3342a092c12431426c03412231425002812031429862011e00829a64029631c11c31429401c11a62028ec3828c92c13462111862026a33624e32a28892c284010282c3828092c13231424a03424c01027692c270635254940276c3826e62927403127092c26e62027ac3826263527862127262026c32926a314116008260c3825692c264c38254620260c3825a93625cc3825a620256c38254936114314266c3826293625e92c25863625262025031d24e31424c02524a0191300091120082b4c382b09372aa92d2a292c29e63729c62b29262729062128a62028633727e32b27c3271b031f1a031b12e31511031426803624802a220c4021494e20c9401d463c1ba34024202424001c23e00c23602823662422ec422129422069311fc92c1e86421c06201b633123a03123802523401d23200d22c93c1e663422833c22c92c1e46341e233422892c1fa6201e033422600822e92c22a63c1f86201de33422403c10a00810800822092c21e6301f66201060081f492c216c391d26321d093c2172501ce630218f4421492d21292c1cc32620ec3820c92c104008206c3820292c1020082029302000341dc6341da6341fa33c1fcc381f89421f69361f492c1d86421ca63214c6201b232519c3191f20421f00361ee0291ec01d1e69341e43301e46201dc3141e20081e66201da3141e00301000081dc3301da6341e892c1de6341d83140fe0081ce9421c86401d0c381d0f441d2f441ce92c1c66401c892c1c63140fc0081d4c381cc6421ca6201c43400fa0081c0c3814c6200f83141bcc381ba92c1b40101b6c381b292c10e314244f4423cc39230c3822294221c93621a92c21064220a6362086322046251fe6211ea6201d63421c23321be3141b80361b002519a00d10c0090f60081a8c421983421963341a892c19403419002819e01019c62019693419662019892c1946341906281acf441aac381a69421a49361a292c1a032519a31d0f431419204218e03612c6300c633412a3240f20400c4028172c4014464014063c1286300e83400c033402a01c18600c18201c17ac4216ac381366311266300f03420d23350bc3340a232a18003117e00d17863c17892c16663515262017a92c16463515062017633c10a31e17063017092c17292c14e62016e33010631e16ac3801801816633c10031c16494015e6321243240fe31c0ee0400ba0281223240b80280b60281203240fc31c0b40280b202815e94e15c64c11c3300fa32815a31c0b003411a6300f86280ae3340a032815600c15263c15094214e9361346251186240ec3420e43360d03290ac32814c00d1323240aa02814492c140c3813e32813c31e136c3813492c13263610e62a13033611463412064011e31c11462012cc3812a93712892d12692c12463712262b11c62711a62111862011633611232a0de02709a01b0a601110e3300a80341003341086301006340fc34010a9421069361046321026250fe3420fa3320f83140e20360ce0290f29350f092c0ee3350ec3140e60300e892c0e43140e20120dc0400dc3240cc0280de6300ca3340da04c0d604009c6240cc0400d2c380d06200ce31e0ca03209801a0c20240be0250b63260b66420b43400b20100c6c380c49370c092d0bc92c0ba3370b832b0b03270ae3150ac3140aa02b0a80130a60080a2c380a031409604009c01c09404009632409402809a63009833409204c00601c18af44188c43184c3917cc3817494216c93616892c16264316063715863315462114a62014834214633714233613a33213832a12e32511032410c31f0f631e0f431a0ea0420e00360d80330d40320c80290a402809e01e09001b07ec3806a93605e92c04062002432908af4406864007294206493606293404e63102032908604208402508201e07ec3807093605c92c03e62001e32900a31507c02507a009074c3806863507262107062005632903c31401c03506ac3806893606692c06462106262003a31401a02905ec3805c92c038620058f44056634052c3804ec3804c34004a328048010040c3803e92c03c63603a62a03862001631d00831501c64001a63403233002e04002c02802a008022024024c3802092d01e92c01c63601a62a01862001631401004000e02800ac3800862000631e08cc3808893708092d07892c07663706e63606c62b06062a05a62005433705032b04632704431f04231503631403403703002b02802702601f01401d01201300c00f004009600c385e89375bc92d57692c56863751c63651262b4d862a4c062047233745632b3e63273dc31f3b23153743143460372f202b2c40272b601f2460191ae01318c00f08e00900200800001f 16 5 13 10 1
def rb18Data := decodeNode 10 23 0x30e0017a2dea33cbf80837c8102fb01a5f6025be403d7cbd12f561c5ee642bd407b7aa4dc017a25bec43b7d285780cf6f06215be03cbb80856f8d02ec7a25d0c42ba126974810ae8012dbef44b9803d6f804adf0145c600fb7c03d700072e00075be92d0058715e0ca2dc19edb231db686796c80debc198dae02baf1871698cc6d401b5a6025af064b68807ebc02159c01eb380375e004ebc198d80042b000816480c6c0015580034b180616280a6c031a586625b0404b6080a2c0007d78934af466b5e8026bc49600293dad525b5a80f6b849656ac38ad807b5a98dc01015566c38a3cc6747a4faad01ed5a03cab403d5698868f61c540033a800635024f2a800fd40034a980375018f2a4009d40034a8405150803ea031051e92ca7866747a4b29c019d1e92da400694c00a29800cd2c00da592594824b29331052602aa4125948802290018d1e636005e89453d128c496514031a28c5600b0e26d018d0e9369b58714200da844964daf44a08c6f36bd127e6214fc9429f8c4336b0e277198cf40319e926d3b80a278007cee6209b46813a8c9e6d013cdac389b92593718827001b4dc0089b804b3698a80161c4c293798525b30b0e267006cce92c9858713124b26201b4c402a98801d309880017a247493d8e9e892ea4d63a6204b401c96925b1d3d125401eca803495804b2a00765449647492c948c6b1d30e24361c49e92c90c0792600724c310c8692c9200632400764831048633290d25922002244018c866348e92691fa4d24031047e62a8e9e891e98823a61c47603d8e866e00bd122c7a246ec428b1e891ab0e22c62146692c8b12591818823032145862a8b0c411600c62c195802f447d1e8914b109f47a244ec387d125912a509f449b3e892c7d187110a4d21d49643a620878c690e9909f431b3e892c860c410c98d2181a13e8c388452590898821431b42262a844c41088d01f461c418c388392590600660c1943e8c38824c41048045f461c3eac3881926cfaa4b1f53104066367d4c54fa9881f518cbea6247f4050fe8c55f518a3ea92c7e8c50fb1881f618a3ee3287d806cfa8041f4193802f447bd870f7a4c9ef012bde31f005e88ed30e1da7a23d492c7a9284ed24d9da7a23cc01a799258ed24b1e061c3c4620788c68f01881e03213b4636768c54ed00c9da61c3b600e76862a00b0e1bb7a23ae9376ed884ea0069d4496b76c3874404ae8a4b1bb31bb76c38728078e69885ca310394331728c6cdd98adbb61c38693670d258e19881c3192b8662a6ed870dfa4b1bf00d37e6206ec050de809dbb007b76314005e88d224f5a4496b48f446c0050da80f5b01923660346c804ad8006db049634892c6b8c7cd224f1ab31035662a690c40d24941a761c34e327691e88d28c51a401b802f445e9e88d0b1097a01433ec395e8084cc80d599014b3201e664022ccb0e17a7a232c92c659284bd24b57a621320042640062c80095904962f493c621258c424f18c31031092c624c40c480f1883212f4c38615258c298c97a496300620601258c080c1803152f4c385f8c40bd30e17b4962f63145e805600bd116361c2c692c5d9284b1a4d9634962c662058c020b8b0e17019b2c60105b9870b68cd5634962d604258c052b1b0e1664962cc314598050b18079630042c6027005e88ae30e55c018abec38571264ae0c515c00f802c38491e88aca4dd247a22acc4255925a9230e15201a2a601b5492589224b15031ba4862b490c80a518814c18e29401c528c4e9218852461c28c92c518c409224b14419ba48010509870a024b140195a483274918709a98853561c2740314e8c409aa4b13731026e3294d46289a80d92461c24ac384c926c92b0e13049624ac384b4c409698d92561c2549364a8c40928c752518a24a0254940329280a92400c802f443600488f80711f00623ec393600628c80951931223601d46401a8cb0e0d849622492c458c788924b11300422603c4492846c24b10f31821e9363612586c3d110992821692d425258849908d861c20c92c418c6c6c18c8d861c2066253612608000d1003109b0c383d86787ea508f649b1ec92c3d80847b00d8f60149ec01d3d8c406c24b0ec3101e06203c40107880c0f031a1d83303b8c68768c50ec1a11b0c38389e8873bd10e84961ce642388c407124b0e318a1c63403886646c30e0e018a1b0c383752586e80d8d861c1b20103692586c8094d8009802f4431d87063a4b0d44a118e93631d258638c94c700819e62033863a63a4b0ca3101966343280846398a0c801b18e00f005e8824310c48006186c391200386080c4bf00697ec381212585da4b0bc19e1769421212585ba4b0b819816e9361218705aa4b04819e1669402c8c862418dc484a715a64c2b46385698cc48006156621120c7854a508a649b14c00d298c40240d084819b89092c28866c2430e09e19413c31e278664240ca84861c13092c260c6c4c0cd898192890c3822526e44a4b489496112637224c564499008f18e11e627224c424498808919b112620228654448c904819810e31f1212843e18c08449b0f86321f0c4a3e18d0801a10f83401f86643e0c507c18f09031a12126a3b24b07619a8ec3141d80842424b0710180e63141c40243880d8483180da3241b80983680cc480200d60321218703298806518f0ca0401980643280a44861c0a693714c04830a4b4530128be92c14c66e298cac533210b23401640202c8c9c5318a8a631414c05629804c530040a6028121870280c505000f09001c138c60248cd04919209402812809824806c48004802c38009e8822a4dc0202108202510403c20a4b40261c07a0250f40121ea4b00231b804c380e0c421c18803831b00462b00987018a4d8314960626210c4c401898a80261c05c92c0b8c40013d102b31a056337009870148cac0261c0483400906501200402419380431f00862a0130e01c496038636070c540e18801c18a0040370086600c80ac0202002a0280540100a809c0200f804c3802c04808a4b40b49601663602cc540598800b18a01601d0080260101000701400e00f0098700198800318f00600900801000807c00
def rb18Tags := dagTraceTags rb18Mask 63 (dagTagBases rb18StockWords 0x7fffffffe0000000fffffe003ffe0001fff003e07f03ffc3fe1f8438ffff800783f0ffffc38ff00 0x77b3fcf683048088887d9e91254c98899dbeabf26f13a381d609853a6a8d91108080309743b5f11 63) 10 rb18Data
def rb18States := dagTrace rb18Mask rb18StockWords 10 rb18Data
def rb18Check := dagCheckNodeFast rb18Mask rb18Goal rb18Chart rb18NodeCuts 3 7 rb18Streams 769 rb18States #[] rb18Buckets rb18Sample rb18Tags
set_option maxHeartbeats 0 in
theorem rb18Roots : dagCheckRootsFast rb18Mask rb18Goal rb18Chart rb18Cuts rb18Witnesses (fun t s => dagRefBucket2 769 rb18States #[] (rb18Buckets 0) t s.1 s.2.1) rb18StockWords 10 = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block0 : treeBlock 0 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block16 : treeBlock 16 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block32 : treeBlock 32 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block48 : treeBlock 48 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block64 : treeBlock 64 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block80 : treeBlock 80 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block96 : treeBlock 96 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block112 : treeBlock 112 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block128 : treeBlock 128 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block144 : treeBlock 144 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block160 : treeBlock 160 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block176 : treeBlock 176 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block192 : treeBlock 192 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block208 : treeBlock 208 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block224 : treeBlock 224 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block240 : treeBlock 240 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block256 : treeBlock 256 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block272 : treeBlock 272 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block288 : treeBlock 288 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block304 : treeBlock 304 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block320 : treeBlock 320 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block336 : treeBlock 336 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block352 : treeBlock 352 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block368 : treeBlock 368 8 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block376 : treeBlock 376 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block392 : treeBlock 392 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block408 : treeBlock 408 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block424 : treeBlock 424 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block440 : treeBlock 440 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block456 : treeBlock 456 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block472 : treeBlock 472 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block488 : treeBlock 488 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block504 : treeBlock 504 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block520 : treeBlock 520 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block536 : treeBlock 536 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block552 : treeBlock 552 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block568 : treeBlock 568 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block584 : treeBlock 584 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block600 : treeBlock 600 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block616 : treeBlock 616 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block632 : treeBlock 632 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block648 : treeBlock 648 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block664 : treeBlock 664 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block680 : treeBlock 680 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block696 : treeBlock 696 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block712 : treeBlock 712 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block728 : treeBlock 728 16 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block744 : treeBlock 744 10 rb18Check = true := by decide +kernel
set_option maxHeartbeats 0 in
theorem rb18Block754 : treeBlock 754 15 rb18Check = true := by decide +kernel
theorem rb18Verified : treeBlock 0 769 rb18Check = true := (@treeBlock_merge 0 376 393 rb18Check (@treeBlock_merge 0 192 184 rb18Check (@treeBlock_merge 0 96 96 rb18Check (@treeBlock_merge 0 48 48 rb18Check (@treeBlock_merge 0 16 32 rb18Check rb18Block0 (@treeBlock_merge 16 16 16 rb18Check rb18Block16 rb18Block32)) (@treeBlock_merge 48 16 32 rb18Check rb18Block48 (@treeBlock_merge 64 16 16 rb18Check rb18Block64 rb18Block80))) (@treeBlock_merge 96 48 48 rb18Check (@treeBlock_merge 96 16 32 rb18Check rb18Block96 (@treeBlock_merge 112 16 16 rb18Check rb18Block112 rb18Block128)) (@treeBlock_merge 144 16 32 rb18Check rb18Block144 (@treeBlock_merge 160 16 16 rb18Check rb18Block160 rb18Block176)))) (@treeBlock_merge 192 96 88 rb18Check (@treeBlock_merge 192 48 48 rb18Check (@treeBlock_merge 192 16 32 rb18Check rb18Block192 (@treeBlock_merge 208 16 16 rb18Check rb18Block208 rb18Block224)) (@treeBlock_merge 240 16 32 rb18Check rb18Block240 (@treeBlock_merge 256 16 16 rb18Check rb18Block256 rb18Block272))) (@treeBlock_merge 288 48 40 rb18Check (@treeBlock_merge 288 16 32 rb18Check rb18Block288 (@treeBlock_merge 304 16 16 rb18Check rb18Block304 rb18Block320)) (@treeBlock_merge 336 16 24 rb18Check rb18Block336 (@treeBlock_merge 352 16 8 rb18Check rb18Block352 rb18Block368))))) (@treeBlock_merge 376 192 201 rb18Check (@treeBlock_merge 376 96 96 rb18Check (@treeBlock_merge 376 48 48 rb18Check (@treeBlock_merge 376 16 32 rb18Check rb18Block376 (@treeBlock_merge 392 16 16 rb18Check rb18Block392 rb18Block408)) (@treeBlock_merge 424 16 32 rb18Check rb18Block424 (@treeBlock_merge 440 16 16 rb18Check rb18Block440 rb18Block456))) (@treeBlock_merge 472 48 48 rb18Check (@treeBlock_merge 472 16 32 rb18Check rb18Block472 (@treeBlock_merge 488 16 16 rb18Check rb18Block488 rb18Block504)) (@treeBlock_merge 520 16 32 rb18Check rb18Block520 (@treeBlock_merge 536 16 16 rb18Check rb18Block536 rb18Block552)))) (@treeBlock_merge 568 96 105 rb18Check (@treeBlock_merge 568 48 48 rb18Check (@treeBlock_merge 568 16 32 rb18Check rb18Block568 (@treeBlock_merge 584 16 16 rb18Check rb18Block584 rb18Block600)) (@treeBlock_merge 616 16 32 rb18Check rb18Block616 (@treeBlock_merge 632 16 16 rb18Check rb18Block632 rb18Block648))) (@treeBlock_merge 664 48 57 rb18Check (@treeBlock_merge 664 16 32 rb18Check rb18Block664 (@treeBlock_merge 680 16 16 rb18Check rb18Block680 rb18Block696)) (@treeBlock_merge 712 32 25 rb18Check (@treeBlock_merge 712 16 16 rb18Check rb18Block712 rb18Block728) (@treeBlock_merge 744 10 15 rb18Check rb18Block744 rb18Block754))))))
theorem rb18Blocks : treeBlock 0 769 rb18Check = true := rb18Verified
theorem rb18Known : Known rb18Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (aonKnNil) rb3Stock) rb1Stock) rb0Stock) rb11Stock) rb10Stock) rb9Stock) rb8Stock) rb6Stock) rb5Stock) rb4Stock) rb14Stock) rb17Stock) rb16Stock) rb15Stock) rb12Stock
set_option maxHeartbeats 0 in
theorem rb18Stock : Lower rb18Mask rb18StockWords rb18Goal 11 := aonDag (aonMovesNil (m:=rb18Mask) (g:=rb18Goal) (w:=64)) rb18Known aonDecodeSub rb18Roots rb18Blocks
def rb19Mask := 0xffff0000ffff0000
abbrev rb19Goal := rbGoal &&& rb19Mask
abbrev rb19StockWords := projectDAGStock rb19Mask rbBase [0,1,2,3,5]
theorem rb19Stock : Lower rb19Mask rb19StockWords rb19Goal 11 := aonShift (w:=64) (moveSchedule moveStages [17]) rb18Stock
def rb20Mask := 0xffffffffffffffff
abbrev rb20Goal := rbGoal &&& rb20Mask
abbrev rb20StockWords := projectDAGStock rb20Mask rbBase [0,1,2,3,4,5]
def rb20Witnesses := unpackWitnesses rb20StockWords [31292,556090,1340955,1080366,801301,293948]
theorem rb20Stock : Lower rb20Mask rb20StockWords rb20Goal 12 := aonLift rb20Witnesses rb19Stock

def rowWitness : PEqualNP.CircuitLowerBounds.Circuit := ⟨[⟨.not, [0]⟩, ⟨.or, [6, 3]⟩, ⟨.and, [1, 4]⟩, ⟨.not, [8]⟩, ⟨.and, [7, 9]⟩, ⟨.and, [8, 2]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [13, 6]⟩, ⟨.not, [14]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [16, 11]⟩], 17⟩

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
  exact hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) rb20Stock

end PEqualNP.Outside.V_meta_130963__k12

theorem PEqualNP.Outside.V_meta_130963__k12 : PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927529800367714053 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927529800367714053 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨PEqualNP.Outside.V_meta_130963__k12.rowUpper, PEqualNP.Outside.V_meta_130963__k12.rowLower⟩
