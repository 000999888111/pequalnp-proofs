import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.V_meta_124182__k14

abbrev Forest := Nat → Nat × Nat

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

abbrev Word := Nat
abbrev RowState := Nat × List Word × List (Word × Word × Word)
abbrev CutCheck := RowState → Bool

def rootWords (base : List Word) (token : Nat) : List Word :=
  List.rec (motive := fun _ => Nat → List Word) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token

def rootState (base : List Word) (fuel token : Nat) : RowState :=
  (fuel, rootWords base token, [])

def insertWord (w : Word) (ws : List Word) : List Word :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws

def childState (mask token : Nat) (state : RowState) : Option RowState :=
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

abbrev Bound := Nat × List Word × Nat × Word

def stockWord (mask : Nat) (stock : List Word) (needed : List Word) (word : Word) : List Word :=
  let v := word &&& mask
  if v == 0 || v == mask || stock.contains v || needed.contains v then needed
  else v :: needed

def recipeStart (mask : Nat) (stock words : List Word) : List Word :=
  (List.rec (motive := fun _ => List Word → List Word) id
    (fun word _ next seen => next (stockWord mask stock seen word)) words) []

def recipeClosure (mask : Nat) (stock : List Word) (history : List (Word × Word × Word))
    (start : List Word) : List Word :=
  List.rec (motive := fun _ => List Word → List Word) id
    (fun (out, a, b) _ next seen =>
      next (if seen.contains (out &&& mask) then stockWord mask stock (stockWord mask stock seen a) b else seen))
    history start

def recipeNeeded (mask : Nat) (stock words : List Word) (history : List (Word × Word × Word)) :
    List Word :=
  recipeClosure mask stock history (recipeStart mask stock words)

def maskFlat (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask

def flatCount (mask : Nat) (words : List Word) : Nat :=
  List.rec 0 (fun word _ count => if maskFlat mask word then count + 1 else count) words

def availableB (mask : Nat) (bank : List Word) (w : Word) : Bool :=
  w == 0 || w == mask || bank.contains w

def recipeGate (mask : Nat) (bank : List Word) (w a b : Word) : Bool :=
  availableB mask bank a &&
    (availableB mask bank b && (w == a &&& b || w == a ||| b))

def replayRecipes (mask : Nat) (needed : List Word) (recipes : List (Word × Word × Word))
    (bank : List Word) : List Word :=
  List.rec (motive := fun _ => List Word → List Word) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := w &&& mask
      if needed.contains v && !availableB mask bank v &&
          recipeGate mask bank v (a &&& mask) (b &&& mask) then
        v :: next (v :: bank)
      else next bank) recipes bank

def boundCloses (target : Word) (state : RowState) (bound : Bound) : Bool :=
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

def knownCloses (target : Word) (bounds : List Bound) (state : RowState) : Bool :=
  List.rec false (fun bound _ later => boundCloses target state bound || later) bounds

def AvailableWord (mask : Nat) (bank : List Word) (word : Word) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank

def GateWord (mask : Nat) (bank : List Word) (out : Word) : Prop :=
  (∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b))

def WordBuilds (mask : Nat) (roots : List Word) : List Word → Prop
  | [] => True
  | w :: ws => GateWord mask roots w ∧ WordBuilds mask (w :: roots) ws

def Lower (mask : Nat) (roots : List Word) (target : Word) (minimum : Nat) : Prop :=
  ∀ values, WordBuilds mask roots values →
    AvailableWord mask (values ++ roots) target → minimum ≤ values.length

def Known (bounds : List Bound) : Prop :=
  ∀ bound ∈ bounds, Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1

theorem restrictWord (mask : Nat) (word : Word) : word &&& mask &&& mask = word &&& mask := by
  simp

theorem projectGate {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots : List Word} {out : Word} (gate : GateWord mask roots out) :
    GateWord cut (roots.map (· &&& cut)) (out &&& cut) := by
  have av {word : Word} (ha : AvailableWord mask roots word) :
      AvailableWord cut (roots.map (· &&& cut)) (word &&& cut) := by
    rcases ha with rfl | rfl | hm
    · exact Or.inl (by simp)
    · exact Or.inr (Or.inl submask)
    · exact Or.inr (Or.inr (List.mem_map_of_mem hm))
  rcases gate with ⟨a, b, ha, hb, eq | eq⟩
  · subst out
    refine ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inl ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and]
    cases cut.testBit i <;> simp
  · subst out
    refine ⟨a &&& cut, b &&& cut, av ha, av hb, Or.inr ?_⟩
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_and, Nat.testBit_or]
    cases cut.testBit i <;> simp

theorem projectBuilds {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots values : List Word} (builds : WordBuilds mask roots values) :
    WordBuilds cut (roots.map (· &&& cut)) (values.map (· &&& cut)) := by
  induction values generalizing roots with
  | nil => trivial
  | cons w ws ih =>
    exact ⟨projectGate submask builds.1, ih builds.2⟩

theorem availableWeaken {mask : Nat} {small big : List Word} {w : Word}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (av : AvailableWord mask small w) : AvailableWord mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h

theorem gateWeaken {mask : Nat} {small big : List Word} {out : Word}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (gate : GateWord mask small out) : GateWord mask big out := by
  rcases gate with ⟨a, b, ha, hb, eq⟩
  exact ⟨a, b, availableWeaken sub ha, availableWeaken sub hb, eq⟩

theorem extendKnown {bound : Bound} {bounds : List Bound}
    (old : Known bounds)
    (new : Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1) :
    Known (bound :: bounds) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact new
  · exact old _ h

def AgreesAt (i j : Nat) (word : Word) : Prop :=
  word.testBit i = word.testBit j

theorem agreesAvailable {i j mask : Nat} {bank : List Word} {word : Word}
    (m : AgreesAt i j mask) (all : ∀ w ∈ bank, AgreesAt i j w)
    (av : AvailableWord mask bank word) : AgreesAt i j word := by
  rcases av with rfl | rfl | h
  · simp [AgreesAt]
  · exact m
  · exact all _ h

theorem agreesGate {i j mask : Nat} {bank : List Word} {word : Word}
    (m : AgreesAt i j mask) (all : ∀ w ∈ bank, AgreesAt i j w)
    (gate : GateWord mask bank word) : AgreesAt i j word := by
  rcases gate with ⟨a, b, ha, hb, eq | eq⟩
  · subst word
    simp only [AgreesAt, Nat.testBit_and]
    rw [show a.testBit i = a.testBit j from agreesAvailable m all ha,
      show b.testBit i = b.testBit j from agreesAvailable m all hb]
  · subst word
    simp only [AgreesAt, Nat.testBit_or]
    rw [show a.testBit i = a.testBit j from agreesAvailable m all ha,
      show b.testBit i = b.testBit j from agreesAvailable m all hb]

theorem agreesBuilds {i j mask : Nat} {roots values : List Word} {word : Word}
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

theorem buildsMap {m n : Nat} (f : Word → Word)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots : List Word} {bank : List Word}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    {values : List Word} (h : WordBuilds m roots values) :
    WordBuilds n bank (values.map f) := by
  have av {bank roots : List Word} {v : Word}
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
    · rcases h.1 with ⟨a, b, ha, hb, eq | eq⟩
      · exact ⟨f a, f b, av supply ha, av supply hb, Or.inl (eq ▸ meet a b)⟩
      · exact ⟨f a, f b, av supply ha, av supply hb, Or.inr (eq ▸ join a b)⟩
    · intro w hw
      rcases List.mem_cons.mp hw with rfl | hw
      · exact Or.inr (Or.inr List.mem_cons_self)
      · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_cons_of_mem _ hx))) (supply _ hw)

theorem lowerMap {m n : Nat} (f : Word → Word)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Word} {goal : Word} {minimum : Nat}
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

theorem buildsWeaken {mask : Nat} {small big values : List Word}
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

theorem gateBuildsIndex {mask : Nat} (bank values : List Word)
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

theorem lowerWeaken {mask goal minimum : Nat} {old new : List Word}
    (lower : Lower mask old goal minimum) (supply : ∀ w ∈ new, AvailableWord mask old w) :
    Lower mask new goal minimum := by
  apply lowerMap id rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) supply
  exact lower

def properWord (mask word : Word) : Prop := word ≠ 0 ∧ word ≠ mask

def binWord (isOr : Bool) (a b : Word) : Word :=
  if isOr then a ||| b else a &&& b

theorem binWord_comm (d : Bool) (a b : Word) : binWord d a b = binWord d b a := by
  cases d <;> simp [binWord, Nat.land_comm, Nat.lor_comm]

variable {mask : Nat} {target : Word}

def LiveWord (mask : Nat) (target : Word) : Nat → Nat → Finset (Word) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ properWord mask target
  | k+1,t,S =>
    (∃ (U : Finset (Word)) (a b : Word) (d : Bool), S=insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (binWord d a b) U))
theorem LiveWord.stop {target : Word} (hp : properWord mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.binary {target : Word} {k t : Nat} {U : Finset (Word)} {a b : Word} {d : Bool}
    (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
    (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Word} {motive : ∀ (k t : Nat) (S : Finset (Word)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : properWord mask target), motive 0 0 {target} (LiveWord.stop hp))
    (binary : ∀ {k t : Nat} {U : Finset (Word)} {a b : Word} {d : Bool}
      (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
      (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)),
      motive k t (insert (binWord d a b) U) tail →
      motive (k+1) t (insert a (insert b U)) (LiveWord.binary ha hb hab hfresh tail))
    {k t : Nat} {S : Finset (Word)} (h : LiveWord mask target k t S) : motive k t S h := by
  induction k generalizing t S with
  | zero =>
    obtain ⟨rfl,rfl,hp⟩ := h
    exact stop hp
  | succ k ih =>
    rcases h with ⟨U,a,b,d,rfl,ha,hb,hab,hf,tail⟩
    · exact binary ha hb hab hf tail (ih tail)

theorem liveWordProper {k t S} (h : LiveWord mask target k t S) : ∀ a ∈ S, properWord mask a := by
  induction h using LiveWord.ind with
  | stop hp => simpa using hp
  | binary ha hb hab hf _ ih =>
    simp only [Finset.forall_mem_insert]
    exact ⟨ha,hb,fun a h => ih a (Finset.mem_insert_of_mem h)⟩

theorem liveZero {k t S} (h : LiveWord mask target k t S) : t = 0 := by
  induction h using LiveWord.ind with
  | stop hp => rfl
  | binary ha hb hab hf _ ih => exact ih

theorem liveWordSize {k t S} (h : LiveWord mask target k t S) : t ≤ k ∧ S.card+t ≤ k+1 := by
  induction h using LiveWord.ind with
  | stop hp => simp
  | @binary k t U a b d ha hb hab hf _ ih =>
    have hu : binWord d a b ∉ U := fun hm => hf (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hm))
    rw [Finset.card_insert_of_notMem hu] at ih
    have h1 := Finset.card_insert_le (a := a) (s := insert b U)
    have h2 := Finset.card_insert_le (a := b) (s := U)
    exact ⟨by omega,by omega⟩

def wordRep (mask : Nat) (ws : List Word) (w : Word) : Prop :=
  w ∈ ws ∨ ¬properWord mask w

def wordWitness (mask : Nat) (ws : List Word) (w : Word) : Prop :=
  ∃ d a b, a ∈ ws ∧ b ∈ ws ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ w = binWord d a b

theorem pullWord {w : List (Word)} {z : Word} {k t S} (h : LiveWord mask target k t S)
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
      rcases hz with hr | ⟨d,a,b,ha,hb,pa,pb,hab,eq⟩
      · exact False.elim ((hr.resolve_left hw) hp)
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

theorem maskedAvailable {bank : List Word} {word : Word}
    (all : ∀ w ∈ bank, Masked mask w) (aw : AvailableWord mask bank word) :
    Masked mask word := by
  rcases aw with rfl | rfl | hw
  · simp [Masked]
  · simp [Masked]
  · exact all _ hw

theorem maskedGate {bank : List Word} {out : Word}
    (all : ∀ w ∈ bank, Masked mask w) (g : GateWord mask bank out) :
    Masked mask out := by
  rcases g with ⟨a, b, ha, hb, ea | ea⟩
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

def binaryWitness (mask : Nat) (bank : List Word) (out : Word) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ out = binWord d a b

theorem classifyBinary {bank : List Word}
    (all : ∀ w ∈ bank, Masked mask w) (d : Bool) {a b : Word}
    (ha : AvailableWord mask bank a) (hb : AvailableWord mask bank b) :
    wordRep mask bank (binWord d a b) ∨ binaryWitness mask bank (binWord d a b) := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Word} (hw : AvailableWord mask bank w) :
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

theorem classifyWord {bank : List Word} {out : Word}
    (all : ∀ w ∈ bank, Masked mask w) (gate : GateWord mask bank out) :
    wordRep mask bank out ∨ wordWitness mask bank out := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Word} (hw : AvailableWord mask bank w) :
      w = 0 ∨ w = mask ∨ w ∈ bank ∧ properWord mask w := by
    by_cases zh : w = 0
    · exact Or.inl zh
    by_cases mh : w = mask
    · exact Or.inr (Or.inl mh)
    exact Or.inr (Or.inr ⟨(hw.resolve_left zh).resolve_left mh, zh, mh⟩)
  rcases gate with ⟨a, b, ha, hb, h | h⟩
  · subst out; exact classifyBinary all false ha hb
  · subst out; exact classifyBinary all true ha hb

theorem extractWordLive {roots values : List Word}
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

theorem insertWordMem {x w : Word} {ws : List Word} :
    x ∈ insertWord w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: insertWord w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]

theorem insertWordNodup {w : Word} {ws : List Word} (nd : ws.Nodup) (fresh : w ∉ ws) :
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

theorem insertWordSet (w : Word) (ws : List Word) :
    (insertWord w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [insertWordMem]

theorem eraseWordSet {ws : List Word} (nd : ws.Nodup) (w : Word) :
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

def keepWord (save : Bool) (w : Word) (ws : List Word) : List Word :=
  if save then ws else ws.erase w

theorem keepNodup {ws : List Word} (nd : ws.Nodup) (save : Bool) (w : Word) :
    (keepWord save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd

theorem keepSubset (save : Bool) (w : Word) (ws : List Word) :
    ∀ v ∈ keepWord save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h

theorem keepSet {ws : List Word} (nd : ws.Nodup) {w : Word} {U : Finset Word}
    (eq : ws.toFinset = insert w U) :
    (keepWord (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [keepWord, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [keepWord, hw, eraseWordSet nd, eq]

theorem keepPairSet {ws : List Word} (nd : ws.Nodup) {a b : Word} {U : Finset Word}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (keepWord (decide (b ∈ U)) b (keepWord (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := keepSet nd eq
  rw [x] at h
  exact keepSet (keepNodup nd _ _) h

theorem getWord {ws : List Word} {x : Word} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb

theorem unaryChild {mask fuel a : Nat} {ws : List Word}
    {history : List (Word × Word × Word)} {x : Word} {keep : Nat}
    (ha : a < ws.length) (ha64 : a < 64) (hf : fuel ≠ 0) (hk : keep < 2)
    (hx : ws.getD a 0 = x) (p : properWord mask (mask ^^^ x)) (fresh : mask ^^^ x ∉ ws) :
    childState mask (gateToken a a 2 keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (mask ^^^ x) (keepWord (keep.testBit 0) x ws),
        (mask ^^^ x, x, x) :: history) := by
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) ha64 (by decide : 2 < 3) (by omega : keep < 4)
  simp only [childState, ke, op, aa, bb, hx]
  simp [hf, Nat.not_le_of_lt ha, Nat.not_le_of_lt hk, p.1, p.2, fresh, keepWord]

theorem binaryChild {mask fuel a b : Nat} {ws : List Word}
    {history : List (Word × Word × Word)} {x y : Word} {keep : Nat}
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

def WordViable (mask : Nat) (target : Word) (state : RowState) : Prop :=
  state.2.1.Nodup ∧ ∃ k t, k ≤ state.1 ∧ LiveWord mask target k t state.2.1.toFinset

def HasChild (mask : Nat) (state child : RowState) : Prop :=
  ∃ a b op keep, a < state.2.1.length ∧
    (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4) ∧
    childState mask (gateToken a b op keep) state = some child

theorem binaryProgress {mask fuel k t : Nat} {x y target : Word} {d : Bool} {U : Finset Word}
    {ws : List Word} {history : List (Word × Word × Word)}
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
  let child : RowState := (fuel - 1, insertWord v rest, (v, x, y) :: history)
  refine ⟨child, ⟨a, b, if d then 1 else 0, keep, ha, ⟨hab, hb, ?_, keepLt⟩, ?_⟩, ?_⟩
  · cases d <;> decide
  · have eq := binaryChild (fuel := fuel) (history := history) d hab hb (by omega) (by omega) keepLt hx hy p fn
    rw [bx, by'] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup (keepNodup nd saveX x) saveY y)
      (fun h => fn (keepSubset saveX x ws _ (keepSubset saveY y _ _ h))), k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord v rest).toFinset
    rw [insertWordSet, keepPairSet nd xy he]
    exact tail

theorem wordProgress {mask : Nat} {target : Word} {state : RowState}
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
    rcases live with ⟨U,x,y,d,eq,px,py,xy,fresh,tail⟩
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

theorem rootWordSublist (base : List Word) (token : Nat) : (rootWords base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then rootWords ws (token >>> 1)
      else w :: rootWords ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _

theorem rootToken (base : List Word) (S : Finset Word) :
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

theorem liveAgrees {i j k t : Nat} {S : Finset Word}
    (h : LiveWord mask target k t S) (m : AgreesAt i j mask)
    (all : ∀ w ∈ S, AgreesAt i j w) : AgreesAt i j target := by
  induction h using LiveWord.ind with
  | stop => exact all _ (Finset.mem_singleton_self _)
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

theorem gateOfAvailable {bank : List Word} {w : Word}
    (av : AvailableWord mask bank w) : GateWord mask bank w :=
  ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩

theorem toNatAvailable (bank : List (BitVec rows)) (i : Nat) :
    AvailableWord (fullMask rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))

def buildable (m g : Word) : Nat → Finset (Word) → Prop
  | 0, s => g ∈ s
  | n+1, s => buildable m g n s ∨
    (∃ a ∈ s, ∃ b ∈ s, ∃ d, buildable m g n (insert (binWord d a b) s))

theorem supplyPool {m g : Word} {n s q} (sub : s ⊆ q) (h : buildable m g n s) : buildable m g n q := by
  induction n generalizing s q with
  | zero => exact sub h
  | succ n ih =>
    rcases h with h | ⟨a,ha,b,hb,d,h⟩
    · exact Or.inl (ih sub h)
    · exact Or.inr ⟨a,sub ha,b,sub hb,d,ih (Finset.insert_subset_insert _ sub) h⟩

theorem supplyMore {m g : Word} {n l s} (le : n ≤ l) (h : buildable m g n s) : buildable m g l s := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

abbrev maskedFlat (m a : Word) : Prop := a &&& m = 0 ∨ a &&& m = m


def flatSet (m : Word) (s : Finset (Word)) := s.filter (maskedFlat m)
def visibleWords (m : Word) (s : Finset (Word)) := s.image fun w => w &&& m

theorem flIns {m a : Word} {s : Finset (Word)} (ha : a ∉ s) :
    (flatSet m (insert a s)).card = (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases f : maskedFlat m a <;> simp [flatSet,Finset.filter_insert,f,ha]

theorem flLe (m a : Word) (s : Finset (Word)) :
    (flatSet m (insert a s)).card ≤ (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [flIns old]

theorem prIns (m a : Word) (s : Finset (Word)) :
    visibleWords m (insert a s) = insert (a &&& m) (visibleWords m s) := Finset.image_insert ..

theorem cofNot {mask m : Nat} (sub : mask &&& m = m) (a : Word) :
    (mask ^^^ a) &&& m = m ^^^ (a &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun w : Nat => w.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at h ⊢
  cases he : m.testBit i
  · simp
  · have hm : mask.testBit i = true := by simpa [he] using h
    simp [hm]

theorem cofBinary (m a b : Word) (d : Bool) :
    binWord d a b &&& m = binWord d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [binWord, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp

theorem flNot {mask m : Nat} (sub : mask &&& m = m) (a : Word) :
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

theorem flBoth {m a b : Word} {d : Bool} (ha : maskedFlat m a) (hb : maskedFlat m b) :
    maskedFlat m (binWord d a b) := by
  unfold maskedFlat at *
  rw [cofBinary]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases d <;>
    simp [binWord, ha, hb]

theorem simpleBin {m a b : Word} {d : Bool} (h : maskedFlat m a ∨ maskedFlat m b) :
    binWord d a b &&& m = 0 ∨ binWord d a b &&& m = m ∨
      binWord d a b &&& m = a &&& m ∨ binWord d a b &&& m = b &&& m := by
  rw [cofBinary]
  have top1 (x : Word) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]
    simp
  have top2 (x : Word) : m ||| (x &&& m) = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    cases x.testBit i <;> cases m.testBit i <;> rfl
  have right1 (x : Word) : (x &&& m) &&& m = x &&& m := restrictWord m x
  have right2 (x : Word) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  rcases h with (ha|ha)|(hb|hb) <;> cases d <;>
    simp [binWord, *, top1, top2, right1, right2]

def projectedStock (m : Word) (s : Finset (Word)) := insert 0 (insert m (visibleWords m s))

theorem maskedBuild {goal : Word} {k t s} (run : LiveWord mask goal k t s) (m : Word) (submask : mask &&& m = m) (properGoal : ¬ maskedFlat m goal) :
    ∃ n, n+(flatSet m s).card ≤ k ∧ buildable m (goal &&& m) n (projectedStock m s) := by
  induction run using LiveWord.ind with
  | stop =>
    refine ⟨0,?_,?_⟩
    · simp only [flatSet, Finset.filter_singleton, properGoal, ite_false, Finset.card_empty,
        Nat.add_zero, Nat.le_refl]
    · change goal &&& m ∈ projectedStock m {goal}
      simp [projectedStock,visibleWords]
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
      refine ⟨n+1,by omega,Or.inr ⟨a &&& m,?_,b &&& m,?_,d,supplyPool ?_ built⟩⟩
      · simp [projectedStock,prIns]
      · simp [projectedStock,prIns]
      · intro w hw
        simp only [projectedStock,prIns,Finset.mem_insert] at hw ⊢
        rw [cofBinary] at hw
        tauto

theorem availableB_spec {mask : Nat} {bank : List Word} {v : Word} :
    availableB mask bank v = true ↔ AvailableWord mask bank v := by
  simp [availableB, AvailableWord, or_assoc]

theorem recipeGate_spec {mask : Nat} {bank : List Word} {v a b : Word}
    (h : recipeGate mask bank v a b = true) : GateWord mask bank v := by
  simp only [recipeGate, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, availableB_spec] at h
  exact ⟨a, b, h.1, h.2.1, h.2.2⟩

theorem replayRecipesBuilds (mask : Nat) (needed : List Word) (recipes : List (Word × Word × Word))
    (bank : List Word) : WordBuilds mask bank (replayRecipes mask needed recipes bank) := by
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

theorem flatCountCard (mask : Nat) {words : List Word} (nodup : words.Nodup) :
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

theorem buildsAppend {mask : Nat} {roots first second : List Word}
    (left : WordBuilds mask roots first)
    (right : WordBuilds mask (first ++ roots) second) :
    WordBuilds mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact right
  | cons w ws ih =>
    refine ⟨left.1, ih left.2 ?_⟩
    have same (bank other vals : List Word) (perm : bank.Perm other)
        (h : WordBuilds mask bank vals) : WordBuilds mask other vals := by
      induction vals generalizing bank other with
      | nil => trivial
      | cons v vs ih =>
        exact ⟨gateWeaken (fun x hx => Or.inr (Or.inr (perm.mem_iff.mp hx))) h.1,
          ih _ _ (perm.cons v) h.2⟩
    exact same _ _ _ (List.perm_middle (a := w) (l₁ := ws) (l₂ := roots)).symm right

theorem buildableWords {mask goal n : Nat} {pool : Finset Word} {bank : List Word}
    (h : buildable mask goal n pool) (supply : ∀ w ∈ pool, AvailableWord mask bank w) :
    ∃ values, values.length ≤ n ∧ WordBuilds mask bank values ∧
      AvailableWord mask (values ++ bank) goal := by
  induction n generalizing pool bank with
  | zero => exact ⟨[], Nat.le_refl _, trivial, supply _ h⟩
  | succ n ih =>
    have add {w : Word} (g : GateWord mask bank w)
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
    rcases h with h | ⟨a, ha, b, hb, d, h⟩
    · obtain ⟨values, cap, build, hit⟩ := ih h supply
      exact ⟨values, by omega, build, hit⟩
    · apply add (w := binWord d a b) ?_ h
      exact ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [binWord]⟩

theorem boundClosesSound {state : RowState} {bound : Bound}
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

theorem knownClosesSound {bounds : List Bound} {state : RowState}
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

abbrev PointWire (rows : Nat) := Fin rows → Bool

def encodePoint (f : PointWire rows) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

theorem encodeBit (f : PointWire rows) (i : Fin rows) :
    (encodePoint f).getLsbD i.val = f i := by
  simp only [encodePoint, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

theorem encodeNot (f : PointWire rows) : encodePoint (fun j => !f j) = ~~~encodePoint f := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_not, encodeBit f ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
  simp [hi]

theorem encodeAnd (a b : PointWire rows) :
    encodePoint (fun i => a i && b i) = encodePoint a &&& encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

theorem encodeOr (a b : PointWire rows) :
    encodePoint (fun i => a i || b i) = encodePoint a ||| encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

def pointWord (f : PointWire rows) : Word := (encodePoint f).toNat

def relabel (sourceIndex : Fin rows → Fin rows) (word : Word) : Word :=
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

theorem relabelNot (sourceIndex : Fin rows → Fin rows) (a : Word) :
    relabel sourceIndex (fullMask rows ^^^ a) = fullMask rows ^^^ relabel sourceIndex a := by
  have eq : (fun i => (fullMask rows ^^^ a).testBit (sourceIndex i).val) =
      fun i => !a.testBit (sourceIndex i).val := by
    funext i
    simp [Nat.testBit_xor, maskBit (sourceIndex i).isLt]
  simp only [relabel, eq, pointWord, encodeNot, notNat]

theorem relabelAnd (sourceIndex : Fin rows → Fin rows) (a b : Word) :
    relabel sourceIndex (a &&& b) = relabel sourceIndex a &&& relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_and, pointWord, encodeAnd, BitVec.toNat_and]

theorem relabelOr (sourceIndex : Fin rows → Fin rows) (a b : Word) :
    relabel sourceIndex (a ||| b) = relabel sourceIndex a ||| relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_or, pointWord, encodeOr, BitVec.toNat_or]

theorem lowerRelabel (sourceIndex : Fin rows → Fin rows) {bank roots : List Word}
    {src dst : Word} {minimum : Nat}
    (old : Lower (fullMask rows) bank src minimum)
    (goal : relabel sourceIndex dst = src)
    (supply : ∀ w ∈ roots, AvailableWord (fullMask rows) bank (relabel sourceIndex w)) :
    Lower (fullMask rows) roots dst minimum := by
  apply lowerMap (relabel sourceIndex) (relabelZero sourceIndex) (relabelMask sourceIndex)
    (relabelNot sourceIndex) (relabelAnd sourceIndex) (relabelOr sourceIndex) supply
  rw [goal]
  exact old

theorem relabelXor (sourceIndex : Fin rows → Fin rows) (a b : Word) :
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
    {oldMask newMask : Nat} {bank roots : List Word} {src dst : Word} {minimum : Nat}
    (old : Lower oldMask bank src minimum)
    (masks : relabel sourceIndex newMask = oldMask)
    (goal : relabel sourceIndex dst = src)
    (supply : ∀ w ∈ roots, AvailableWord oldMask bank (relabel sourceIndex w)) :
    Lower newMask roots dst minimum := by
  apply lowerMap (relabel sourceIndex) (relabelZero sourceIndex) masks
    (fun w => by rw [relabelXor, masks]) (relabelAnd sourceIndex) (relabelOr sourceIndex) supply
  rwa [goal]

theorem extendKnownRelabel (sourceIndex : Fin rows → Fin rows) {bounds : List Bound}
    {source destination : Bound} (old : Known bounds) (mem : source ∈ bounds)
    (budget : destination.2.2.1 = source.2.2.1)
    (masks : relabel sourceIndex destination.1 = source.1)
    (goal : relabel sourceIndex destination.2.2.2 = source.2.2.2)
    (supply : ∀ w ∈ destination.2.1,
      AvailableWord source.1 source.2.1 (relabel sourceIndex w)) :
    Known (destination :: bounds) := by
  apply extendKnown old
  rw [budget]
  exact lowerRelabelMasked sourceIndex (old _ mem) masks goal supply

theorem relabelToNatBound (sourceIndex : Fin rows → Fin rows) (word : Word) :
    Masked (fullMask rows) (relabel sourceIndex word) := toNatMasked _

theorem relabelBit (sourceIndex : Fin rows → Fin rows) (word : Word) (i : Fin rows) :
    (relabel sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  encodeBit _ i

theorem relabelOutside (sourceIndex : Fin rows → Fin rows) (word i : Word) (h : rows ≤ i) :
    (relabel sourceIndex word).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show (encodePoint _).toNat < 2 ^ rows from BitVec.isLt _)
    (Nat.pow_le_pow_right (by decide) h)

theorem relabelInj (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Word} (ba : Masked (fullMask rows) a) (bb : Masked (fullMask rows) b)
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

theorem kw_step (goal : Word) (D D' : Finset Word) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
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

def KWPartition (goal : Word) (ws : Finset Word) : Prop :=
  ∃ f : Nat → Nat → Word,
    (∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ ws ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
    (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true →
      goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)

theorem kwFromLive {mask goal : Word} {k : Nat} {S : Finset Word}
    (live : LiveWord mask goal k 0 S) (tight : S.card = k + 1) : KWPartition goal S := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_, eq, _⟩ := live
    subst S
    exact ⟨fun _ _ => goal, fun _ _ hp hn => ⟨by simp, hp, hn⟩, fun _ _ _ _ _ _ _ _ _ => rfl⟩
  | succ k ih =>
    rcases live with ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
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

theorem liveDirected {mask goal : Word} {k : Nat} {S : Finset Word}
    (live : LiveWord mask goal k 0 S) {p n : Nat}
    (hp : goal.testBit p = true) (hn : goal.testBit n = false) :
    ∃ w ∈ S, w.testBit p = true ∧ w.testBit n = false := by
  induction k generalizing S with
  | zero =>
    obtain ⟨_,rfl,_⟩ := live
    exact ⟨goal, by simp, hp, hn⟩
  | succ k ih =>
    rcases live with ⟨U,a,b,op,rfl,pa,pb,ab,fresh,tail⟩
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

abbrev Witness := Word × Nat × Nat

def witnessWord (w : Witness) : Word := w.1

def essentialB (mask target : Word) (stock : List Word) (entry : Witness) : Bool :=
  let (w,p,n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p != w.testBit n) &&
    stock.all (fun x => x == w || x.testBit p == x.testBit n)

theorem essentialRequired {stock : List Word} {entry : Witness} {S : Finset Word} {k t : Nat}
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

theorem essentialWordsIn {stock : List Word} {witnesses : List Witness} {S : Finset Word} {k t : Nat}
    (ok : witnesses.all (essentialB mask target stock) = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    (witnesses.map witnessWord).toFinset ⊆ S := by
  intro w hw
  obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  exact essentialRequired (List.all_eq_true.mp ok entry mem) sub live

theorem essentialLower {stock : List Word} {witnesses : List Witness} {minimum : Nat}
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

theorem essentialLift {stock cutStock : List Word} {witnesses : List Witness} {minimum cut prior : Nat}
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

def unpackWitnesses (stock : List Word) (codes : List Nat) : List Witness :=
  List.rec [] (fun code _ rest =>
    (stock.getD (code >>> 18) 0, (code >>> 9) &&& 511, code &&& 511) :: rest) codes

def DagAuto (mask goal : Word) (select : Fin rows → Fin rows) : Prop :=
  Function.Surjective select ∧ relabel select mask = mask ∧ relabel select goal = goal

abbrev WordMoveStep := List (Word × Nat) × List (Word × Nat)
abbrev WordMove := List WordMoveStep

def mixStep (m : WordMoveStep) (w : Word) : Word :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right

def BitLinear (f : Word → Word) : Prop :=
  ∀ w i, (f w).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (2 ^ j)).testBit i = true

theorem bitLinearZero : BitLinear (fun _ => 0) := by
  simp [BitLinear]

theorem bitLinearOr {f g : Word → Word} (hf : BitLinear f) (hg : BitLinear g) :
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

theorem mixStepLinear (move : WordMoveStep) : BitLinear (mixStep move) := by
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

def mixMove (move : WordMove) (w : Word) : Word :=
  (List.rec (motive := fun _ => Word → Word) id
    (fun step _ next w => next (mixStep step w)) move) w

theorem bitLinearId : BitLinear id := by
  intro w i
  change w.testBit i = true ↔ ∃ j, w.testBit j = true ∧ (2 ^ j).testBit i = true
  simp [Nat.testBit_two_pow]

theorem bitLinearComp {f g : Word → Word} (hf : BitLinear f) (hg : BitLinear g) :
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

theorem mixMoveLinear (move : WordMove) : BitLinear (mixMove move) := by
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

theorem wordMoveAgreement {select : Fin rows → Fin rows} {mask : Word} {move : WordMove}
    (bounded : Masked (fullMask rows) mask)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = relabel select (2 ^ i.val))
    {w : Word} (masked : Masked mask w) : mixMove move w = relabel select w := by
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

theorem dagAutoFromMove {select inverse : Fin rows → Fin rows} {mask goal : Word} {move : WordMove}
    (left : ∀ i, inverse (select i) = i)
    (right : ∀ i, select (inverse i) = i)
    (bm : Masked (fullMask rows) mask)
    (gm : Masked mask goal)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val)
    (sameMask : mixMove move mask = mask) (sameGoal : mixMove move goal = goal) :
    DagAuto mask goal select ∧ ∀ w, Masked mask w → mixMove move w = relabel select w := by
  have agree {w : Word} (hw : Masked mask w) : mixMove move w = relabel select w :=
    wordMoveAgreement bm (fun i h => (basis i h).trans (relabelBasis left i (right i)).symm) hw
  exact ⟨⟨fun i => ⟨inverse i,right i⟩,(agree (by simp [Masked])).symm.trans sameMask,
    (agree gm).symm.trans sameGoal⟩,fun _ h => agree h⟩

theorem maskedBelow {mask w : Word} (bm : Masked (fullMask rows) mask)
    (bw : Masked mask w) : Masked (fullMask rows) w := by
  unfold Masked at *
  rw [← bw, Nat.land_assoc, bm, bw]

theorem maskedTransfer {mask w : Word} {select : Fin rows → Fin rows}
    (same : relabel select mask = mask) (hw : Masked mask w) :
    Masked mask (relabel select w) := by
  unfold Masked at *
  rw [← same, ← relabelAnd, hw]

theorem liveMaskedImage {mask goal : Word} {select : Fin rows → Fin rows}
    (auto : DagAuto mask goal select) (maskBounds : Masked (fullMask rows) mask)
    {k t : Nat} {S : Finset Word} (live : LiveWord mask goal k t S)
    (masked : ∀ w ∈ S, Masked mask w) :
    LiveWord mask goal k t (S.image (relabel select)) := by
  let f := relabel select
  have hmask : f mask = mask := auto.2.1
  have inj {a b : Word} (ma : Masked mask a) (mb : Masked mask b) :
      f a = f b → a = b :=
    relabelInj select auto.1 (maskedBelow maskBounds ma) (maskedBelow maskBounds mb)
  have proper {a : Word} (ma : Masked mask a) (ha : properWord mask a) :
      properWord mask (f a) := by
    exact ⟨fun eq => ha.1 (inj ma (by simp [Masked]) (eq.trans (relabelZero select).symm)),
      fun eq => ha.2 (inj ma (by simp [Masked]) (eq.trans hmask.symm))⟩
  have freshImage {S : Finset Word} {v : Word} (hv : v ∉ S) (mv : Masked mask v)
      (ms : ∀ w ∈ S, Masked mask w) : f v ∉ S.image f := by
    intro hw
    obtain ⟨w,hs,eq⟩ := Finset.mem_image.mp hw
    exact hv (inj (ms w hs) mv eq ▸ hs)
  induction live using LiveWord.ind with
  | stop hp =>
    rw [Finset.image_singleton, auto.2.2]
    exact LiveWord.stop hp
  | @binary k t U a b op pa pb ab fresh tail ih =>
    let v := binWord op a b
    have ma := masked a (Finset.mem_insert_self ..)
    have mb := masked b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
    have mv : Masked mask v := by
      apply maskedGate (bank := [a,b]) (by simpa using And.intro ma mb)
      exact ⟨a,b,Or.inr (Or.inr (by simp)),Or.inr (Or.inr (by simp)),by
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

def dagMoveWords (m : WordMove) (ws : List Word) : List Word :=
  List.rec [] (fun w _ next => insertWord (mixMove m w) next) ws

theorem dagMoveSet {m : WordMove} {ws : List Word} {select : Fin rows → Fin rows}
    (agree : ∀ w ∈ ws, mixMove m w = relabel select w) :
    (dagMoveWords m ws).toFinset = ws.toFinset.image (relabel select) := by
  induction ws with
  | nil => simp [dagMoveWords]
  | cons w ws ih =>
    change (insertWord (mixMove m w) (dagMoveWords m ws)).toFinset = _
    rw [insertWordSet, ih (fun w hw => agree _ (List.mem_cons_of_mem _ hw)),
      agree _ List.mem_cons_self, List.toFinset_cons, Finset.image_insert]

abbrev RowChart := { rows : List Nat // rows.length = 24 }

def chartRow (chart : RowChart) (i : Nat) : Nat :=
  chart.val.getD i 0

def chartBits (w : Word) (rows : List Nat) : Word :=
  List.rec 0 (fun r _ packed => ((w >>> r) &&& 1) ||| (packed <<< 1)) rows

theorem chartBitsBit (w : Word) (rows : List Nat) (i : Nat) (hi : i < rows.length) :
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

def chartWord (chart : RowChart) (w : Word) : Word := chartBits w chart.val

def ChartOK (goal : Word) (chart : RowChart) : Prop :=
  (∀ i : Fin 12, goal.testBit (chartRow chart i.val) = true) ∧
  (∀ i : Fin 12, goal.testBit (chartRow chart (12+i.val)) = false)

def chartCheck (goal : Word) (chart : Option RowChart) : Bool :=
  chart.all fun c => @decide (ChartOK goal c) (by unfold ChartOK; infer_instance)

theorem chartOfCheck {goal : Word} {chart : Option RowChart}
    (ok : chartCheck goal chart = true) (c : RowChart) (eq : chart = some c) :
    ChartOK goal c := by
  subst chart
  unfold ChartOK
  exact of_decide_eq_true ok

theorem chartWordBit (chart : RowChart) (w : Word) {i : Nat} (hi : i < 24) :
    (chartWord chart w).testBit i = w.testBit (chartRow chart i) := by
  exact chartBitsBit w chart.val i (by rw [chart.property]; exact hi)

theorem chartPos {goal : Word} {chart : RowChart} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart i) = true := ok.1 ⟨i,hi⟩

theorem chartNeg {goal : Word} {chart : RowChart} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart (12+i)) = false := ok.2 ⟨i,hi⟩

theorem chartRectangles {goal : Word} {chart : RowChart} {ws : List Word}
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

theorem tightChart {goal mask : Word} {chart : RowChart} {ws : List Word} {fuel : Nat}
    (ok : ChartOK goal chart) (tight : ws.length = fuel + 1)
    (viable : WordViable mask goal (fuel,ws,[])) : PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change (ws : List Word).length + t ≤ k + 1 at card
  have ht : t = 0 := by omega
  have hk : ws.toFinset.card = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  subst t
  exact chartRectangles ok nd (kwFromLive live hk)

def dagForceWord {α : Type} (word : Word) (cont : Word → α) : α :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word

theorem dagForceWordEq {α : Type} (word : Word) (cont : Word → α) :
    dagForceWord word cont = cont word := by cases word <;> rfl

def dagForceWords (words : List Word) (cont : List Word → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Word → Bool) → Bool) (fun k => k [])
    (fun w _ next k => dagForceWord w (fun v => next (fun rest => k (v :: rest)))) words) cont

theorem dagForceWordsEq (words : List Word) (cont : List Word → Bool) :
    dagForceWords words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change dagForceWord w (fun v => dagForceWords ws (fun rest => cont (v :: rest))) = _
    rw [dagForceWordEq, ih]

def dagBoundCloses (target : Word) (state : RowState) (bound : Bound) : Bool :=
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

theorem dagBoundClosesEq (target : Word) (state : RowState) (bound : Bound) :
    dagBoundCloses target state bound = boundCloses target state bound := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨mask, stock, lower, goal⟩ := bound
  simp [dagBoundCloses, boundCloses, dagForceWordsEq, dagForceWordEq, Nat.blt_eq]

def dagKnownCloses (target : Word) (bounds : List Bound) (state : RowState) : Bool :=
  List.rec false (fun bound _ later => dagBoundCloses target state bound || later) bounds

theorem dagKnownClosesEq (target : Word) (bounds : List Bound) (state : RowState) :
    dagKnownCloses target bounds state = knownCloses target bounds state := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (dagBoundCloses target state bound || dagKnownCloses target bounds state) =
      (boundCloses target state bound || knownCloses target bounds state)
    rw [dagBoundClosesEq, ih]

abbrev DagLink := Nat × Nat
abbrev DagLinks := Nat → Nat → Option DagLink

def dagAllowedRoot (witnesses : List Witness) (ws : List Word) : Bool :=
  witnesses.all (fun entry => ws.contains (witnessWord entry))

def dagTrace (mask : Word) (stock : List Word) (fuel : Nat) (forest : Forest)
    (i : Nat) : Option RowState :=
  (Nat.rec (motive := fun _ => Nat → Option RowState) (fun _ => none)
    (fun _ previous j =>
      let (parent, token) := forest j
      if parent == 0 then
        if token < 2 ^ stock.length then some (rootState stock fuel token) else none
      else (previous (parent - 1)).bind (childState mask token)) (fuel + 1)) i

def dagRef (count : Nat) (states : Nat → Option RowState)
    (moves : Array WordMove) (links : DagLinks) (parent token : Nat) (state : RowState) : Bool :=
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

def dagPartition (directed : Bool) (ws : List Word) : Word → Word → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      Nat.beq p 0 || Nat.beq n 0 ||
      dagForceWord (p &&& w) (fun up =>
        dagForceWord (n &&& w) (fun down =>
          rest up down &&
            dagForceWord (p ^^^ up) (fun offP =>
              dagForceWord (if directed then n else n ^^^ down) (rest offP))))) ws

theorem dagOffBits {v w : Word} {i : Nat} (bit : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at bit
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at bit ⊢

theorem dagPartitionSound {directed : Bool} {ws : List Word} {positive negative : Word}
    (fail : dagPartition directed ws positive negative = false) :
    ∃ p n, positive.testBit p = true ∧ negative.testBit n = true ∧
      ∀ w ∈ ws, if directed then w.testBit p = true → w.testBit n = true
                  else w.testBit p = w.testBit n := by
  have nonempty {w : Word} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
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

theorem dagPartitionLive {mask goal : Word} {ws : List Word} {k t : Nat} {directed : Bool}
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

abbrev DagSample := Nat × Nat
abbrev DagSignals := Word × Word
abbrev DagCounts := Word × Word × Word

def dagForceCache (tags : List DagSignals) (use : List DagSignals → Bool) : Bool :=
  (List.rec (motive := fun _ => (List DagSignals → Bool) → Bool) (fun k => k [])
    (fun tag _ next k =>
      dagForceWord tag.1 (fun up => dagForceWord tag.2 (fun down =>
        next (fun tail => k ((up,down)::tail))))) tags) use

theorem dagForceCacheEq (tags : List DagSignals) (use : List DagSignals → Bool) :
    dagForceCache tags use = use tags := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag rest ih =>
    obtain ⟨a,b⟩ := tag
    change dagForceWord a (fun up => dagForceWord b (fun down =>
      dagForceCache rest (fun tail => use ((up,down)::tail)))) = _
    simp only [dagForceWordEq, ih]

def dagSignalContrast (directed : Bool) (full : Word) (tag : DagSignals) : Word :=
  if directed then tag.1 &&& (tag.2 ^^^ full) else tag.1 ^^^ tag.2

def dagCountStep (acc : DagCounts) (column : Word) : DagCounts :=
  (acc.1 ||| column, acc.2.1 ||| (acc.1 &&& column), acc.2.2 ||| (acc.2.1 &&& column))

def dagCountSigns (directed : Bool) (full : Word) (tags : List DagSignals)
    (use : DagCounts → Bool) : Bool :=
  (List.rec (motive := fun _ => (DagCounts → Bool) → Bool) (fun k => k (0,0,0))
    (fun tag _ more k =>
      dagForceWord (dagSignalContrast directed full tag) (fun column =>
        more (fun acc =>
          dagForceWord (acc.1 ||| column) (fun once =>
            dagForceWord (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
              dagForceWord (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => k (once,twice,thrice)))))))
    tags) use

theorem dagCountSignsEq (directed : Bool) (full : Word) (tags : List DagSignals)
    (use : DagCounts → Bool) : dagCountSigns directed full tags use =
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

def dagHighest (value : Word) : Nat :=
  (Nat.rec (motive := fun _ => Word → Nat → Nat) (fun _ offset => offset)
    (fun i next w offset =>
      let shift := 1 <<< i
      dagForceWord (w >>> shift) (fun upper =>
        if Nat.beq upper 0 then next w offset else next upper (offset+shift))) 8) value 0

def dagSampleMiss (sample : DagSample) (full : Word) (normal tight : DagCounts)
    (x y out : DagSignals) (directed : Bool) (op keep : Nat) : List Nat :=
  let counts := if directed then tight else normal
  let dx := if keep.testBit 0 then 0 else dagSignalContrast directed full x
  let dy := if op == 2 || keep.testBit 1 then 0 else dagSignalContrast directed full y
  let rest := counts.2.2 ||| (counts.2.1 ^^^ (counts.2.1 &&& dx &&& dy)) |||
    (counts.1 ^^^ (counts.1 &&& (dx ||| dy)))
  dagForceWord ((rest ||| dagSignalContrast directed full out) ^^^ full) (fun missing =>
    if Nat.beq missing 0 then [] else [unpack sample.1 18 (dagHighest missing)])

def dagPairReject (mask goal : Word) (directed : Bool) (ws : List Word) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    let p := code &&& 511
    let n := code >>> 9
    goal.testBit p && mask.testBit n && !goal.testBit n &&
      ws.all (fun w => if directed then !(w.testBit p) || w.testBit n
                       else w.testBit p == w.testBit n)

theorem dagPairsOpen {mask goal : Word} {ws : List Word} {pairs : List Nat} {k t : Nat} {directed : Bool}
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

def dagLocal (mask goal : Word) (chart : Option RowChart)
    (cut : CutCheck) (state : RowState) : Bool :=
  let (fuel,ws,_) := state
  ws.length > fuel + 1 ||
    (!ws.contains goal &&
      (fuel == 0 ||
        (if ws.length == fuel + 1 then
           chart.any (fun c => !PackedRect.rectOK1 (ws.map (chartWord c)))
         else false) ||
        cut state ||
        !dagPartition true ws goal (mask ^^^ goal)))

def dagSizeFloor (n op keep : Nat) : Nat :=
  (n - (if keep.testBit 0 then 0 else 1) -
    (if op == 2 || keep.testBit 1 then 0 else 1)) + 1

def dagTooWide (n fuel token : Nat) : Bool :=
  dagSizeFloor n (token / 4 % 3) (token % 4) > (fuel-1) + 1

def dagKept (ws : List Word) (op keep x y : Nat) : List Word :=
  keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)

def dagGateWord (mask op x y : Word) : Word :=
  if Nat.beq op 0 then x &&& y else if Nat.beq op 1 then x ||| y else mask ^^^ x

def dagDirectChild (mask : Word) (state : RowState) (a b op keep x y out : Nat) : Option RowState :=
  let (fuel, ws, history) := state
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else if out == 0 || out == mask || ws.contains out then none
  else
    some (fuel-1, insertWord out (dagKept ws op keep x y), (out,x,y) :: history)

theorem dagDirectChildEq {mask a b op keep : Nat} {state : RowState}
    (hb : b < 64) (hop : op < 3) (hk : keep < 4) :
    let x := state.2.1.getD a 0
    let y := state.2.1.getD b 0
    dagDirectChild mask state a b op keep x y (dagGateWord mask op x y) =
      childState mask (gateToken a b op keep) state := by
  obtain ⟨fuel,ws,history⟩ := state
  obtain ⟨keepEq,opEq,aEq,bEq⟩ := gateTokenFields (a := a) hb hop hk
  simp only [childState, keepEq, opEq, aEq, bEq]
  rfl

abbrev DagTagged := Word × DagSignals

def dagTagBases (stock : List Word) (positive negative width : Nat) : List DagTagged :=
  (List.rec (motive := fun _ => Nat → List DagTagged) (fun _ => [])
    (fun w _ next i => (w, unpack positive width i, unpack negative width i) :: next (i+1)) stock) 0

def dagTagRoot (bank : List DagTagged) (token : Nat) : List DagTagged :=
  (List.rec (motive := fun _ => Nat → List DagTagged) (fun _ => [])
    (fun tag _ next k =>
      if Nat.beq (k &&& 1) 0 then next (k >>> 1) else tag :: next (k >>> 1)) bank) token

def dagTagKeep (keep : Bool) (w : Word) (bank : List DagTagged) : List DagTagged :=
  if keep then bank
  else List.rec [] (fun tag tail next => if Nat.beq tag.1 w then tail else tag :: next) bank

def dagTagInsert (tag : DagTagged) (bank : List DagTagged) : List DagTagged :=
  List.rec [tag] (fun old tail next => if Nat.ble tag.1 old.1 then tag :: old :: tail else old :: next) bank

def dagTagStep (mask full token : Word) (bank : List DagTagged) : List DagTagged :=
  let keep := token % 4
  let op := token / 4 % 3
  let x := bank.getD (token / (4*3*64)) (0,0,0)
  let y := bank.getD (token / (4*3) % 64) (0,0,0)
  let tag := (dagGateWord mask op x.1 y.1, dagGateWord full op x.2.1 y.2.1, dagGateWord full op x.2.2 y.2.2)
  dagTagInsert tag (dagTagKeep (op == 2 || keep.testBit 1) y.1 (dagTagKeep (keep.testBit 0) x.1 bank))

def dagTraceTags (mask width : Word) (root : List DagTagged) (fuel : Nat) (forest : Forest)
    (i : Nat) : List DagSignals :=
  let tags := (Nat.rec (motive := fun _ => Nat → List DagTagged) (fun _ => [])
    (fun _ previous j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then dagTagRoot root token
      else dagTagStep mask (fullMask width) token (previous (parent-1))) (fuel+1)) i
  List.rec [] (fun tag _ rest => tag.2 :: rest) tags

def dagPackWords (ws : List Word) : Word :=
  List.rec 0 (fun w _ tail => (w &&& fullMask 512) ||| (tail <<< 512)) ws

def dagLaneMarks (n : Nat) : Word :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 512)) n

def dagOmitted (a b : Nat) (left right : Bool) : Word :=
  (if left then 0 else 1 <<< (512*a)) ||| (if right then 0 else 1 <<< (512*b))

def dagPackedPair (mask goal packed marks erased out : Word) (directed : Bool) (pairs : List Nat) : Bool :=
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

theorem dagPackBits {ws : List Word} {i row : Nat} (inside : i < ws.length) (width : row < 512) :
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

def dagCheckChildren (mask goal : Word) (chart : Option RowChart) (cut : CutCheck)
    (reference : Nat → RowState → Bool) (state : RowState) (sample : DagSample) (tags : List DagSignals) : Bool :=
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
                          let directed := true
                          let pairs := dagSampleMiss sample full normal tight xs ys (up,down) directed op keep
                          let erased := dagOmitted a b (keep.testBit 0) (op == 2 || keep.testBit 1)
                          if dagPackedPair mask goal packed marks erased out directed pairs then true
                          else match dagDirectChild mask state a b op keep x y out with
                          | none => true
                          | some (fuel, ws, history) => dagForceWords ws (fun forced =>
                            let child := (fuel, forced, history)
                            reference token child || dagLocal mask goal chart cut child)))))))
          treeBlock 0 n (fun a =>
            treeBlock (a+1) (n-(a+1)) (fun b =>
              treeBlock 0 2 (fun op => visit a b op 4)))))))))

def dagStateOK (mask : Word) (ws : List Word) : Bool :=
  (ws.dedup.length == ws.length) && ws.all (fun w => w &&& mask == w)

theorem dagStateOKSpec {mask : Word} {ws : List Word} (ok : dagStateOK mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, Masked mask w := by
  simp only [dagStateOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1, ok.2⟩

def dagCheckNode (mask goal : Word) (chart : Option RowChart) (cut : CutCheck)
    (count : Nat) (states : Nat → Option RowState) (moves : Array WordMove) (links : DagLinks)
    (sample : DagSample) (tags : Nat → List DagSignals) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, history) => dagForceWords ws (fun forced =>
      dagStateOK mask forced && dagCheckChildren mask goal chart cut
        (dagRef count states moves links (i+1)) (fuel, forced, history) sample (tags i))

def dagCheckRoots (mask goal : Word) (chart : Option RowChart) (cut : CutCheck)
    (witnesses : List Witness) (reference : Nat → RowState → Bool) (stock : List Word)
    (fuel : Nat) : Bool :=
  treeBlock 0 (2^stock.length) fun token =>
    let state := rootState stock fuel token
    !dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart cut state || reference token state

theorem dagLocalOpen {mask goal : Word} {chart : Option RowChart}
    {cut : CutCheck} {state : RowState}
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
  · have dir := dagPartitionLive (directed := true) masked live (fun _ => liveZero live)
    simp [dagLocal, fit, hz, tight, dir, noCut]

theorem dagInsertLength (w : Word) (ws : List Word) :
    (insertWord w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change (if w ≤ a then w :: a :: ws else a :: insertWord w ws).length = _
    split <;> simp [ih]

theorem dagKeepLength (keep : Bool) (w : Word) (ws : List Word) :
    ws.length - (if keep then 0 else 1) ≤ (keepWord keep w ws).length := by
  cases keep
  · exact List.le_length_erase
  · simp [keepWord]

theorem dagWideChild {mask token : Nat} {state child : RowState}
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

theorem dagKeepMem {ws : List Word} {x w : Word} {keep : Bool}
    (nd : ws.Nodup) (h : w ∈ keepWord keep x ws) : w ∈ ws ∧ (keep = true ∨ w ≠ x) := by
  cases keep
  · simpa [keepWord, nd.mem_erase_iff, and_comm] using h
  · simpa [keepWord] using h

theorem dagKeepNodup {ws : List Word} (nd : ws.Nodup) (keep : Bool) (x : Word) :
    (keepWord keep x ws).Nodup := by
  cases keep
  · exact nd.erase x
  · exact nd

theorem dagPackedPairSound {mask goal out : Word} {ws : List Word} {directed : Bool}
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

theorem dagEarlyOpen {mask goal a b op keep out : Nat} {state child : RowState}
    (masked : Masked mask goal) (viable : WordViable mask goal child)
    (parent : state.2.1.Nodup) (eval : dagDirectChild mask state a b op keep
      (state.2.1.getD a 0) (state.2.1.getD b 0) out = some child) (pairs : List Nat) :
    dagPackedPair mask goal (dagPackWords state.2.1) (dagLaneMarks state.2.1.length)
      (dagOmitted a b (keep.testBit 0) (op == 2 || keep.testBit 1)) out
      true pairs = false := by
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
  change (insertWord out bank : List Word).toFinset.card + t ≤ k+1 at size
  rw [List.toFinset_card_of_nodup nd, dagInsertLength] at size
  have same : (out::bank).toFinset = (insertWord out bank).toFinset := by
    ext w
    simp only [List.mem_toFinset, List.mem_cons, insertWordMem]
  have openBank := dagPairsOpen (pairs := pairs)
    (directed := true) masked (show LiveWord mask goal k t (out::bank).toFinset by rwa [same])
  have refuses := openBank (fun _ => liveZero live)
  exact Bool.noConfusion (closed.symm.trans refuses)

theorem dagChildAt {mask goal : Word} {chart : Option RowChart}
    {cut : CutCheck} {ref : Nat → RowState → Bool} {state child : RowState} {sample : DagSample} {tags : List DagSignals} {a b op keep : Nat}
    (checked : dagCheckChildren mask goal chart cut ref state sample tags = true)
    (ha : a < state.2.1.length)
    (legal : a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4)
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
  obtain ⟨ab,hb,hop,hk⟩ := legal
  · have atB := treeBlock_at atA (i := b) (by omega) (by omega)
    have atOp := treeBlock_at atB (i := op) (Nat.zero_le _) (by simpa using hop)
    have atKeep := treeBlock_at atOp (i := keep) (Nat.zero_le _) (by simpa using hk)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := b) (op := op)
      (keep := keep) (by omega) (by omega) hk
    have direct := fields.trans eval
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,Bool.or_false] using atKeep

theorem readWordMasked {mask : Word} {ws : List Word}
    (all : ∀ w ∈ ws, Masked mask w) (i : Nat) : Masked mask (ws.getD i 0) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : ws[i]? with
  | none => simp [Masked]
  | some w => exact all w (List.mem_of_getElem? h)

theorem childStateData {mask token : Nat} {state child : RowState}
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
  have mx : Masked mask x := maskedAvailable masked (read _)
  have my : Masked mask y := maskedAvailable masked (read _)
  have hm : Masked mask z := by
    unfold z
    unfold Masked at mx my ⊢
    split
    · rw [Nat.land_assoc, my]
    split <;>
    · apply Nat.eq_of_testBit_eq
      intro i
      have bitA := congrArg (fun n : Nat => n.testBit i) mx
      have bitB := congrArg (fun n : Nat => n.testBit i) my
      simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] at bitA bitB ⊢
      cases hm : mask.testBit i <;> simp_all
  intro w hw
  rcases insertWordMem.mp hw with rfl | other
  · exact hm
  · apply masked w
    apply keepSubset (keep.testBit 0) x ws w
    exact keepSubset (op == 2 || keep.testBit 1) y _ w other

def DagMovesOK (mask goal : Word) (width : Nat) (moves : Array WordMove) : Prop :=
  ∀ (i : Nat) (m : WordMove), moves[i]? = some m →
    ∃ select : Fin width → Fin width, DagAuto mask goal select ∧
      ∀ w, Masked mask w → mixMove m w = relabel select w

abbrev DagMoveRecord (width : Nat) := WordMove × (Fin width → Fin width) × (Fin width → Fin width)

def dagMoves (cert : List (DagMoveRecord width)) : Array WordMove := (cert.map Prod.fst).toArray

def dagMoveRecordProps {width : Nat} (mask goal : Word) (entry : DagMoveRecord width) : Prop :=
  let (move, select, inverse) := entry
  (∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal

def dagMoveRecordOK {width : Nat} (mask goal : Word) (entry : DagMoveRecord width) : Bool :=
  let (move, select, inverse) := entry
  decide ((∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal)

theorem dagMoveRecordSpec {width : Nat} {mask goal : Word} {entry : DagMoveRecord width}
    (ok : dagMoveRecordOK mask goal entry = true) : dagMoveRecordProps mask goal entry := by
  rcases entry with ⟨move,select,inverse⟩
  unfold dagMoveRecordProps
  exact of_decide_eq_true ok

theorem dagMovesOfCheck {width : Nat} {mask goal : Word} {cert : List (DagMoveRecord width)}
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

theorem dagLinked {mask goal : Word} {width count : Nat} {states : Nat → Option RowState}
    {moves : Array WordMove} {links : DagLinks} {parent token : Nat} {state : RowState}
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

theorem dagAllNodes {mask goal : Word} {width fuel count : Nat}
    {stock : List Word} {chart : Option RowChart}
    {cut : CutCheck} {forest : Forest} {moves : Array WordMove} {links : DagLinks} {sample : DagSample}
    {tags : Nat → List DagSignals}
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
    let s : RowState := (remaining, words, history)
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

theorem lowerDag {mask goal : Word} {width fuel count : Nat}
    {stock : List Word} {chart : Option RowChart}
    {forest : Forest} {moves : Array WordMove} {links : DagLinks} {sample : DagSample}
    {tags : Nat → List DagSignals}
    {bounds : List Bound} {witnesses : List Witness}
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
  have cutOpen (s : RowState) (h : WordViable mask goal s) : dagKnownCloses goal bounds s = false := by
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
    DagLinks := fun parent token =>
  let entry := unpack index indexWidth parent
  let size := entry &&& ((1 <<< sizeBits) - 1)
  let offset := entry >>> sizeBits
  let width := tokenBits + destinationBits + autoBits
  (Nat.rec (motive := fun _ => Nat → Nat → Option DagLink) (fun _ _ => none)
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

def projectDAGStock (mask : Word) (source : List Word) (indices : List Nat) : List Word :=
  List.rec [] (fun i _ rest => (mask &&& source.getD i 0) :: rest) indices

theorem stockMaskedOfCheck {mask : Word} {stock : List Word}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, Masked mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)

theorem suppliesOfCheck {oldMask : Word} {old new : List Word} {rename : Word → Word}
    (h : new.all (fun w => availableB oldMask old (rename w)) = true) :
    ∀ w ∈ new, AvailableWord oldMask old (rename w) := by
  intro w hw
  exact availableB_spec.mp (List.all_eq_true.mp h w hw)

def dagShift (mask : Word) (move : WordMove) (word : Word) : Word :=
  mixMove move (word &&& mask)

def dagShiftUnique (mask : Word) (move : WordMove) : Nat → Word → Bool :=
  Nat.rec (fun _ => true) (fun i next occupied =>
    if mask.testBit i then
      dagForceWord (mixMove move (2^i)) (fun col =>
        Nat.beq (col &&& occupied) 0 && dagForceWord (occupied ||| col) next)
    else next occupied)

theorem dagShiftLinear (mask : Word) (move : WordMove) : BitLinear (dagShift mask move) := by
  apply bitLinearComp (mixMoveLinear move)
  simpa using bitLinearRight mask 0

theorem dagShiftBasis (mask : Word) (move : WordMove) (i : Nat) :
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

theorem dagShiftUniqueSpec {mask : Word} {move : WordMove} {n : Nat} {occupied : Word}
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

def moveSchedule (stages : Array WordMoveStep) (indices : List Nat) : WordMove :=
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
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp))
    (hlen : g.inputs.length ≤ 2) :
    GateWord (fullMask rows) (bank.map BitVec.toNat) (hcsGateVal bank g).toNat := by
  obtain ⟨op, ins⟩ := g
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hop
  have zeroAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) 0 := Or.inl rfl
  have maskAv : AvailableWord (fullMask rows) (bank.map BitVec.toNat) (fullMask rows) :=
    Or.inr (Or.inl rfl)
  rcases hop with rfl | rfl
  · cases ins with
    | nil => exact gateOfAvailable (by simpa [hcsGateVal, fullMask] using maskAv)
    | cons a t =>
      cases t with
      | nil => exact gateOfAvailable (by simpa [hcsGateVal] using toNatAvailable bank a)
      | cons b t =>
        cases t with
        | nil =>
          exact ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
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
          exact ⟨_, _, toNatAvailable bank a, toNatAvailable bank b,
            Or.inr (by simp [hcsGateVal, BitVec.toNat_or])⟩
        | cons c t => simp at hlen

theorem hcsBuilds {rows : Nat} (bank : List (BitVec rows))
    (gs : List PEqualNP.CircuitLowerBounds.Gate)
    (hfan : ∀ g ∈ gs, g.op ∈ ({PEqualNP.CircuitLowerBounds.GateOp.and,
      PEqualNP.CircuitLowerBounds.GateOp.or} : Set PEqualNP.CircuitLowerBounds.GateOp) ∧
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

theorem hcsLowerEq {m1 m2 g1 g2 min : Nat} {b1 b2 : List Word}
    (hm : m1 = m2) (hb : b1 = b2) (hg : g1 = g2)
    (h : Lower m1 b1 g1 min) : Lower m2 b2 g2 min := by
  subst hm; subst hb; subst hg; exact h



def sBase : List Word := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820]
def targetWord : Word := 0x1030f985e

def p13_7Mask : Word := 0x1c7007
abbrev p13_7Goal : Word := targetWord &&& p13_7Mask
def p13_7Stock := projectDAGStock p13_7Mask sBase [0, 2, 3, 6, 7, 8]
def p13_7Fact : Bound := (p13_7Mask,p13_7Stock,7,p13_7Goal)
def p13_7Witnesses := unpackWitnesses p13_7Stock []
def p13_7Cuts : List Bound := []
def p13_7Links : DagLinks := dagLookupLinks 0x5882c41620b105882c41620b00d786b835c0ad0d606ac3560ab05582a83521a80d4029854c0a6053029814c0a60520a901480a2150868033e19e0ce866c5341990cc065852a1940c9864832028d1c58a2450e2860c2860c50037e13e09e84f217903c81e40f20780bb09d42e436f1b591a82d21661b18d882be35d12c91548a624f224991c48a24029e10e846862f2959098a4441e208b4060001 0x59010b203960042d80e5b010b405168072d80e5a028ba05170072d8145a01cb005164072c18e59628b0c515ccd27808533309c02134041f0064901c8e0695c062300e45028880690c0a2101a57018a866958ca1f00e5431c7a051558d1e0145493476021000729b1a533307e02104cd290145001ca0639300d289944b01ca0669280a1f00c410308e0691407278144003486050fc07270154d01e7c01d04cd2601a4b02894021258d2201a4532a8063d200363c9a466348a669100d21b14c23298204b024d1f9943e6347a068f00a1d80e3434064638740d1d00c3933438038a8d01819a2831c36050e0cd9b9952e31a6c03c80074d00e3564030050c4d00b81a323365463c880a8f8149602869880cd90191a01502862680500d1831aaf3354e062840a8f014930285cc80b4d01619a2b31c22050ab1014b1e28334240389d900c99a260404a050900711b2022040420684409104a01f3403c668640f0ec9a9c63636c6a698d0c998980362e06a580d0a815140292605048078880710c411ec84399046b200c3421668228d00499b083350e66818c98298f0403d06054080a408140003f 13 5 12 7 0 6
def p13_7Data : Forest := fun i => decodeNode 7 19 0xa2480e4902884039098a1eb143c01860650bd8d16c9a2c33052050a0ca1319a250283a0546c078d81a1a02834020698d0c806979342cc6858cd0b01a156292865250094a49a1332826c68480d090141201c2403044cd0819b0e32a1c03c399006e200a6401468028d004b1a8833510c801cd00399a0731c0f880198f0319a066400a080140a0280e0564008080100d024a003340066680e4d4131b0263504c6808cc4101b0203504068080a81014820280403c0803816208164202c820590009a1013410268004cd8099a813340264c04c78081e8102a02052040a0081f80 i
def p13_7States := dagTrace p13_7Mask p13_7Stock 6 p13_7Data
def p13_7MoveCert : List (DagMoveRecord 256) := []
def p13_7Moves := dagMoves p13_7MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_7Autos : DagMovesOK p13_7Mask p13_7Goal 256 p13_7Moves := dagMovesOfCheck (by decide +kernel)
def p13_7Sample : DagSample := (0x1c130a008000c0000428120684c00020683000120a04c1a01,11)
def p13_7Tags := dagTraceTags p13_7Mask 11 (dagTagBases p13_7Stock 0x1084a329919884291 0x32102932890a14994 11) 6 p13_7Data
def p13_7Check := dagCheckNode p13_7Mask p13_7Goal none (dagKnownCloses p13_7Goal p13_7Cuts) 94 p13_7States p13_7Moves p13_7Links p13_7Sample p13_7Tags
def p13_7RootAt (token : Nat) : Bool :=
  let s := rootState p13_7Stock 6 token
  !dagAllowedRoot p13_7Witnesses s.2.1 || dagLocal p13_7Mask p13_7Goal none (dagKnownCloses p13_7Goal p13_7Cuts) s ||
  dagRef 94 p13_7States p13_7Moves p13_7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_7RootAll_0 : treeBlock 0 64 p13_7RootAt = true := by decide +kernel
theorem p13_7RootAll : treeBlock 0 64 p13_7RootAt = true := p13_7RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_7NodeAll_0 : treeBlock 0 16 p13_7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_7NodeAll_16 : treeBlock 16 16 p13_7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_7NodeAll_32 : treeBlock 32 16 p13_7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_7NodeAll_48 : treeBlock 48 16 p13_7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_7NodeAll_64 : treeBlock 64 16 p13_7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_7NodeAll_80 : treeBlock 80 14 p13_7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_7NodeAll_m1_0 : treeBlock 0 32 p13_7Check = true := @treeBlock_merge 0 16 16 p13_7Check p13_7NodeAll_0 p13_7NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_7NodeAll_m1_32 : treeBlock 32 32 p13_7Check = true := @treeBlock_merge 32 16 16 p13_7Check p13_7NodeAll_32 p13_7NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_7NodeAll_m1_64 : treeBlock 64 30 p13_7Check = true := @treeBlock_merge 64 16 14 p13_7Check p13_7NodeAll_64 p13_7NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_7NodeAll_m2_0 : treeBlock 0 64 p13_7Check = true := @treeBlock_merge 0 32 32 p13_7Check p13_7NodeAll_m1_0 p13_7NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_7NodeAll_m3_0 : treeBlock 0 94 p13_7Check = true := @treeBlock_merge 0 64 30 p13_7Check p13_7NodeAll_m2_0 p13_7NodeAll_m1_64
theorem p13_7NodeAll : treeBlock 0 94 p13_7Check = true := p13_7NodeAll_m3_0
theorem p13_7Roots : dagCheckRoots p13_7Mask p13_7Goal none (dagKnownCloses p13_7Goal p13_7Cuts) p13_7Witnesses (dagRef 94 p13_7States p13_7Moves p13_7Links 0) p13_7Stock 6 = true := p13_7RootAll
theorem p13_7Known : Known p13_7Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_7Lower : Lower p13_7Mask p13_7Stock p13_7Goal 7 := by
  apply lowerDag _ _ _ _ p13_7Autos _ _ _ p13_7Known _ p13_7Roots p13_7NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p45_7Mask : Word := 0x1c01c7007
abbrev p45_7Goal : Word := targetWord &&& p45_7Mask
def p45_7Stock := projectDAGStock p45_7Mask sBase [0, 2, 3, 5, 6, 7, 8]
def p45_7Fact : Bound := (p45_7Mask,p45_7Stock,8,p45_7Goal)
def p45_7Witnesses := unpackWitnesses p45_7Stock []
def p45_7Cuts : List Bound := [p13_7Fact]
def p45_7Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p45_7Data : Forest := fun _ => (0,0)
def p45_7States := dagTrace p45_7Mask p45_7Stock 7 p45_7Data
def p45_7MoveCert : List (DagMoveRecord 256) := []
def p45_7Moves := dagMoves p45_7MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_7Autos : DagMovesOK p45_7Mask p45_7Goal 256 p45_7Moves := dagMovesOfCheck (by decide +kernel)
def p45_7Sample : DagSample := (0,0)
def p45_7Tags : Nat → List DagSignals := fun _ => []
def p45_7Check := dagCheckNode p45_7Mask p45_7Goal none (dagKnownCloses p45_7Goal p45_7Cuts) 0 p45_7States p45_7Moves p45_7Links p45_7Sample p45_7Tags
def p45_7RootAt (token : Nat) : Bool :=
  let s := rootState p45_7Stock 7 token
  !dagAllowedRoot p45_7Witnesses s.2.1 || dagLocal p45_7Mask p45_7Goal none (dagKnownCloses p45_7Goal p45_7Cuts) s ||
  dagRef 0 p45_7States p45_7Moves p45_7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_7RootAll_0 : treeBlock 0 64 p45_7RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_7RootAll_64 : treeBlock 64 64 p45_7RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_7RootAll_m1_0 : treeBlock 0 128 p45_7RootAt = true := @treeBlock_merge 0 64 64 p45_7RootAt p45_7RootAll_0 p45_7RootAll_64
theorem p45_7RootAll : treeBlock 0 128 p45_7RootAt = true := p45_7RootAll_m1_0
theorem p45_7NodeAll : treeBlock 0 0 p45_7Check = true := rfl
theorem p45_7Roots : dagCheckRoots p45_7Mask p45_7Goal none (dagKnownCloses p45_7Goal p45_7Cuts) p45_7Witnesses (dagRef 0 p45_7States p45_7Moves p45_7Links 0) p45_7Stock 7 = true := p45_7RootAll
theorem p45_7Known : Known p45_7Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p13_7Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_7Lower : Lower p45_7Mask p45_7Stock p45_7Goal 8 := by
  apply lowerDag _ _ _ _ p45_7Autos _ _ _ p45_7Known _ p45_7Roots p45_7NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p45_7Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p13_13Mask : Word := 0x34d00d
abbrev p13_13Goal : Word := targetWord &&& p13_13Mask
def p13_13Stock := projectDAGStock p13_13Mask sBase [0, 2, 3, 6, 8, 9]
def p13_13Fact : Bound := (p13_13Mask,p13_13Stock,7,p13_13Goal)
def p13_13Witnesses := unpackWitnesses p13_13Stock []
def p13_13Cuts : List Bound := []
def p13_13Links : DagLinks := dagLookupLinks 0x16e0b705b82dc16e0b705b82d836a1b40da02cc3641b205902c81640b01570ab43581ab0d506a43501a805402a01500a615302981482a30d08a8033c29d0ce827033619a0cd026052c2931c88a4031e18d146062470e2860c2860c50037e13e09e84f407a03c85e02f007803b09cc6e416f1b705b42d436623111842bc35b1ac89548a244f124991c48a24029d94e446a42f3159098a4441e208b4060001 0x16c042d80e5a010ba03970072f9945e010ba05170042eb145d628b8c516c072d00e5a31cb605168072901459018b2c6964092900e44010b206144072280e46010a00393c072c1944901cac65120072c19a5632884039598a238084601c8a051558c2000e4401cae66958c721014556308603904072a994553308002134ca2a01a5301ca8c51300d2a49a4b01ca6c69280a213124d024a52693d8a27b1a5262888039418a28b154d3198a03b1807283144f6299c64b040a66c9a4c0349605128042499a48328840511c04233144593482c51000a223154331d84033058d2000e3f9406cc50740d1f00c369407b268f0ca0e00e3763436050ee4d9d194a70257203c80074d00e3832832038dd8d0c014369355466ad4078f80e9701c68c80cd8d1919a3131c2a050c18d0a0142f94054c50b8ca0981a2d63658c4cacc7508151e02924050aa5014b1e28328220389e500b19a260404a050900711b20226342ac48840d104a01f9343c668580c0ec9b1c63636c6a698d0cb15186292ec5058c94a98c9402a26052480a0880e90c421ec84399046b200c63616c6a298d04b13083360e66a18cd0298e8403106054080a408140003f 13 5 12 7 0 6
def p13_13Data : Forest := fun i => decodeNode 7 19 0x3289e0213d8a263144b028860390c0c1e19a333345a638b4cc14c9a266344ac50758a8db14196293064a624d0b81a170282e0205ccd0b194160102cc50564d0a3151331d260324d8d0900e1294022030464d08194109361c6523807871940d6341926a2c0785b200a6341466828c70531a0994010650218d83b130731d0f280198f03194069400a080140a0280e0564008c68100d024a003934066680e4d8131b0263504c68098a81314826280464a08c64101502029040500807416210164202c82059000b1b0163502c6805898099b013350266804c7408188102a02052040a0081f80 i
def p13_13States := dagTrace p13_13Mask p13_13Stock 6 p13_13Data
def p13_13MoveCert : List (DagMoveRecord 256) := []
def p13_13Moves := dagMoves p13_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_13Autos : DagMovesOK p13_13Mask p13_13Goal 256 p13_13Moves := dagMovesOfCheck (by decide +kernel)
def p13_13Sample : DagSample := (0x280f0700800120000c1c0c0a83c2a1200008000c0703c2a03,11)
def p13_13Tags := dagTraceTags p13_13Mask 11 (dagTagBases p13_13Stock 0x251a082a844233289 0x18e423190c52118c 11) 6 p13_13Data
def p13_13Check := dagCheckNode p13_13Mask p13_13Goal none (dagKnownCloses p13_13Goal p13_13Cuts) 96 p13_13States p13_13Moves p13_13Links p13_13Sample p13_13Tags
def p13_13RootAt (token : Nat) : Bool :=
  let s := rootState p13_13Stock 6 token
  !dagAllowedRoot p13_13Witnesses s.2.1 || dagLocal p13_13Mask p13_13Goal none (dagKnownCloses p13_13Goal p13_13Cuts) s ||
  dagRef 96 p13_13States p13_13Moves p13_13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_13RootAll_0 : treeBlock 0 64 p13_13RootAt = true := by decide +kernel
theorem p13_13RootAll : treeBlock 0 64 p13_13RootAt = true := p13_13RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_13NodeAll_0 : treeBlock 0 16 p13_13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_13NodeAll_16 : treeBlock 16 16 p13_13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_13NodeAll_32 : treeBlock 32 16 p13_13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_13NodeAll_48 : treeBlock 48 16 p13_13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_13NodeAll_64 : treeBlock 64 16 p13_13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_13NodeAll_80 : treeBlock 80 16 p13_13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_13NodeAll_m1_0 : treeBlock 0 32 p13_13Check = true := @treeBlock_merge 0 16 16 p13_13Check p13_13NodeAll_0 p13_13NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_13NodeAll_m1_32 : treeBlock 32 32 p13_13Check = true := @treeBlock_merge 32 16 16 p13_13Check p13_13NodeAll_32 p13_13NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_13NodeAll_m1_64 : treeBlock 64 32 p13_13Check = true := @treeBlock_merge 64 16 16 p13_13Check p13_13NodeAll_64 p13_13NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_13NodeAll_m2_0 : treeBlock 0 64 p13_13Check = true := @treeBlock_merge 0 32 32 p13_13Check p13_13NodeAll_m1_0 p13_13NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_13NodeAll_m3_0 : treeBlock 0 96 p13_13Check = true := @treeBlock_merge 0 64 32 p13_13Check p13_13NodeAll_m2_0 p13_13NodeAll_m1_64
theorem p13_13NodeAll : treeBlock 0 96 p13_13Check = true := p13_13NodeAll_m3_0
theorem p13_13Roots : dagCheckRoots p13_13Mask p13_13Goal none (dagKnownCloses p13_13Goal p13_13Cuts) p13_13Witnesses (dagRef 96 p13_13States p13_13Moves p13_13Links 0) p13_13Stock 6 = true := p13_13RootAll
theorem p13_13Known : Known p13_13Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_13Lower : Lower p13_13Mask p13_13Stock p13_13Goal 7 := by
  apply lowerDag _ _ _ _ p13_13Autos _ _ _ p13_13Known _ p13_13Roots p13_13NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p45_13Mask : Word := 0x34034d00d
abbrev p45_13Goal : Word := targetWord &&& p45_13Mask
def p45_13Stock := projectDAGStock p45_13Mask sBase [0, 2, 3, 5, 6, 8, 9]
def p45_13Fact : Bound := (p45_13Mask,p45_13Stock,8,p45_13Goal)
def p45_13Witnesses := unpackWitnesses p45_13Stock []
def p45_13Cuts : List Bound := [p13_13Fact]
def p45_13Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p45_13Data : Forest := fun _ => (0,0)
def p45_13States := dagTrace p45_13Mask p45_13Stock 7 p45_13Data
def p45_13MoveCert : List (DagMoveRecord 256) := []
def p45_13Moves := dagMoves p45_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_13Autos : DagMovesOK p45_13Mask p45_13Goal 256 p45_13Moves := dagMovesOfCheck (by decide +kernel)
def p45_13Sample : DagSample := (0,0)
def p45_13Tags : Nat → List DagSignals := fun _ => []
def p45_13Check := dagCheckNode p45_13Mask p45_13Goal none (dagKnownCloses p45_13Goal p45_13Cuts) 0 p45_13States p45_13Moves p45_13Links p45_13Sample p45_13Tags
def p45_13RootAt (token : Nat) : Bool :=
  let s := rootState p45_13Stock 7 token
  !dagAllowedRoot p45_13Witnesses s.2.1 || dagLocal p45_13Mask p45_13Goal none (dagKnownCloses p45_13Goal p45_13Cuts) s ||
  dagRef 0 p45_13States p45_13Moves p45_13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_13RootAll_0 : treeBlock 0 64 p45_13RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_13RootAll_64 : treeBlock 64 64 p45_13RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_13RootAll_m1_0 : treeBlock 0 128 p45_13RootAt = true := @treeBlock_merge 0 64 64 p45_13RootAt p45_13RootAll_0 p45_13RootAll_64
theorem p45_13RootAll : treeBlock 0 128 p45_13RootAt = true := p45_13RootAll_m1_0
theorem p45_13NodeAll : treeBlock 0 0 p45_13Check = true := rfl
theorem p45_13Roots : dagCheckRoots p45_13Mask p45_13Goal none (dagKnownCloses p45_13Goal p45_13Cuts) p45_13Witnesses (dagRef 0 p45_13States p45_13Moves p45_13Links 0) p45_13Stock 7 = true := p45_13RootAll
theorem p45_13Known : Known p45_13Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p13_13Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_13Lower : Lower p45_13Mask p45_13Stock p45_13Goal 8 := by
  apply lowerDag _ _ _ _ p45_13Autos _ _ _ p45_13Known _ p45_13Roots p45_13NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p45_13Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p13_15Mask : Word := 0x3cf00f
abbrev p13_15Goal : Word := targetWord &&& p13_15Mask
def p13_15Stock := projectDAGStock p13_15Mask sBase [0, 2, 3, 6, 7, 8, 9]
def p13_15Fact : Bound := (p13_15Mask,p13_15Stock,8,p13_15Goal)
def p13_15Witnesses := unpackWitnesses p13_15Stock []
def p13_15Cuts : List Bound := [p13_7Fact]
def p13_15Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p13_15Data : Forest := fun _ => (0,0)
def p13_15States := dagTrace p13_15Mask p13_15Stock 7 p13_15Data
def p13_15MoveCert : List (DagMoveRecord 256) := []
def p13_15Moves := dagMoves p13_15MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_15Autos : DagMovesOK p13_15Mask p13_15Goal 256 p13_15Moves := dagMovesOfCheck (by decide +kernel)
def p13_15Sample : DagSample := (0,0)
def p13_15Tags : Nat → List DagSignals := fun _ => []
def p13_15Check := dagCheckNode p13_15Mask p13_15Goal none (dagKnownCloses p13_15Goal p13_15Cuts) 0 p13_15States p13_15Moves p13_15Links p13_15Sample p13_15Tags
def p13_15RootAt (token : Nat) : Bool :=
  let s := rootState p13_15Stock 7 token
  !dagAllowedRoot p13_15Witnesses s.2.1 || dagLocal p13_15Mask p13_15Goal none (dagKnownCloses p13_15Goal p13_15Cuts) s ||
  dagRef 0 p13_15States p13_15Moves p13_15Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_15RootAll_0 : treeBlock 0 64 p13_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_15RootAll_64 : treeBlock 64 64 p13_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_15RootAll_m1_0 : treeBlock 0 128 p13_15RootAt = true := @treeBlock_merge 0 64 64 p13_15RootAt p13_15RootAll_0 p13_15RootAll_64
theorem p13_15RootAll : treeBlock 0 128 p13_15RootAt = true := p13_15RootAll_m1_0
theorem p13_15NodeAll : treeBlock 0 0 p13_15Check = true := rfl
theorem p13_15Roots : dagCheckRoots p13_15Mask p13_15Goal none (dagKnownCloses p13_15Goal p13_15Cuts) p13_15Witnesses (dagRef 0 p13_15States p13_15Moves p13_15Links 0) p13_15Stock 7 = true := p13_15RootAll
theorem p13_15Known : Known p13_15Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p13_7Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_15Lower : Lower p13_15Mask p13_15Stock p13_15Goal 8 := by
  apply lowerDag _ _ _ _ p13_15Autos _ _ _ p13_15Known _ p13_15Roots p13_15NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p13_15Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p13_11Mask : Word := 0x2cb00b
abbrev p13_11Goal : Word := targetWord &&& p13_11Mask
def p13_11Stock := projectDAGStock p13_11Mask sBase [0, 2, 3, 6, 7, 9]
def p13_11Fact : Bound := (p13_11Mask,p13_11Stock,7,p13_11Goal)
def p13_11Witnesses := unpackWitnesses p13_11Stock []
def p13_11Cuts : List Bound := []
def p13_11Links : DagLinks := dagLookupLinks 0x44088110220440881102204408810c610c117c6f45e0bb1742e45b1b51682cc590b11602b4d60ab1506989211e6384688a31222042980c801 0x80042301084072701290045e0109c0a2201c840a2001c7c0a2501e90075e01c980a2563490ca2493480071f0288c07a101d780722634864d2062a7d8a5e62874ca0f01c54cd0e02870ca9b32968ca1901e44074d01c61900c0285e500b034598d95635518d1202a400a4a0284d90120344650103343d8d8e635358d0c02a2c0a4a0282590886411d900633614cd443340c0a82029040a0003f 11 4 12 6 0 5
def p13_11Data : Forest := fun i => decodeNode 5 17 0x28d014518d27269101e731a364d18c54b6295b142cca1465483294194200790c807940331b158d4ac685640201a1250066683636131a898d0405420291014099082c821640099b04cd42668102a0814840a0207e0 i
def p13_11States := dagTrace p13_11Mask p13_11Stock 6 p13_11Data
def p13_11MoveCert : List (DagMoveRecord 256) := []
def p13_11Moves := dagMoves p13_11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_11Autos : DagMovesOK p13_11Mask p13_11Goal 256 p13_11Moves := dagMovesOfCheck (by decide +kernel)
def p13_11Sample : DagSample := (0x684c000c0a8481a0f0a80c00010000c2a0f068301a010a84c0012,12)
def p13_11Tags := dagTraceTags p13_11Mask 12 (dagTagBases p13_11Stock 0x1b0846609a035180e4 0x29290c46129290c461 12) 6 p13_11Data
def p13_11Check := dagCheckNode p13_11Mask p13_11Goal none (dagKnownCloses p13_11Goal p13_11Cuts) 40 p13_11States p13_11Moves p13_11Links p13_11Sample p13_11Tags
def p13_11RootAt (token : Nat) : Bool :=
  let s := rootState p13_11Stock 6 token
  !dagAllowedRoot p13_11Witnesses s.2.1 || dagLocal p13_11Mask p13_11Goal none (dagKnownCloses p13_11Goal p13_11Cuts) s ||
  dagRef 40 p13_11States p13_11Moves p13_11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_11RootAll_0 : treeBlock 0 64 p13_11RootAt = true := by decide +kernel
theorem p13_11RootAll : treeBlock 0 64 p13_11RootAt = true := p13_11RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_11NodeAll_0 : treeBlock 0 16 p13_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_11NodeAll_16 : treeBlock 16 16 p13_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_11NodeAll_32 : treeBlock 32 8 p13_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_11NodeAll_m1_0 : treeBlock 0 32 p13_11Check = true := @treeBlock_merge 0 16 16 p13_11Check p13_11NodeAll_0 p13_11NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_11NodeAll_m2_0 : treeBlock 0 40 p13_11Check = true := @treeBlock_merge 0 32 8 p13_11Check p13_11NodeAll_m1_0 p13_11NodeAll_32
theorem p13_11NodeAll : treeBlock 0 40 p13_11Check = true := p13_11NodeAll_m2_0
theorem p13_11Roots : dagCheckRoots p13_11Mask p13_11Goal none (dagKnownCloses p13_11Goal p13_11Cuts) p13_11Witnesses (dagRef 40 p13_11States p13_11Moves p13_11Links 0) p13_11Stock 6 = true := p13_11RootAll
theorem p13_11Known : Known p13_11Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_11Lower : Lower p13_11Mask p13_11Stock p13_11Goal 7 := by
  apply lowerDag _ _ _ _ p13_11Autos _ _ _ p13_11Known _ p13_11Roots p13_11NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p41_7Mask : Word := 0x1c01c0007
abbrev p41_7Goal : Word := targetWord &&& p41_7Mask
def p41_7Stock := projectDAGStock p41_7Mask sBase [0, 3, 5, 6, 7, 8]
def p41_7Fact : Bound := (p41_7Mask,p41_7Stock,7,p41_7Goal)
def p41_7Witnesses := unpackWitnesses p41_7Stock []
def p41_7Cuts : List Bound := []
def p41_7Links : DagLinks := dagLookupLinks 0xc5062831418a0c5062831418a0c40e187083840c016003001800c006002f857a1bc0dd86e45701b70db06d43681b30d982cc1660b305982c83621af15782bc15e0ad15682b415a0ad05606a85502a42510a8053a39b14d826832e3960ca86503280940488e441220900c8023851638a0c38e1830a1821bf11f04f237523989c44de26e0b685b02d23661b2858c4c416202f8d782ba15b12c89548a054c2250910c8424011d94dc866426690947c43641530890060001 0x68010d2051a4073698e6e01cda651b0043400e67028ce039acca350086b628d6651acc7359946a31cd4c51a0073480e6831cd2039a0ca3380863628cc6513007329944b034ccc5194ca320144a01096651900d3019463318c266980c72480863330be63960c62f9955831a9e02344042f18e61328c4c4b84ca62014d8324c126974ca2eb1a606288e039798a2fb15583199e03b40072f3145d629b864b380a6d99a5a3288c05164042731a4d01cb0c5154cd2980858934ac6695cca2900855628ac669558d2a19453628a4669440a283144f3289f26938ca268144c62896651280d248144393090051198c23b15463198a03b0c072219444334840210e4c210143c93468c50b0d02098c409347ec68f8d01e81a1a01c68c80f18a1d99a1901c6ac50a8cd1d31b3932a70652dcca1198c9c01d6c66878071ab142733468c6accca99194b13282606a958f1831a2f6282e050ba5016c9a223302c068b24d95b1b2a63552c68a18a93b14a66284464a94c64e8151b0292a050900751c9a226404266880ca0f8081e6283a080724d09b141b34022050698c8cb151831d2e06c580d4a81a14c3c26c8048cd0880e109361ec7c398d86b1a8c63416c54298a44b14083420e68218d0029928402a06052080a0080e8003f 13 5 12 7 0 6
def p41_7Data : Forest := fun i => decodeNode 7 19 0x398cca2e8085d328aac514c0725994470108ec50fcca1f81a3e33076c4ac8ca593142c62a54c50a18a53992a73344c65098041349a2332846668898d109942162840668800a0fb141e93438650700a0e3141b328360686c0a0d0141962a2c63258074b19a139302405048c608c9a1063420680400d083140f3341ec6c34ca869948d3281a668318a05b1a8a32a1465228ca0531a0962813280224d0449b076360ec6a1d8d03b15076290ec501cc64380e879340cc8018cd03194060100cc50141002c9a0434008c640d8a8198e830360606a0c0d01e1e026400466808070149b0163e02c6c058d40b1a0162a02c52058a009a1013410268004c940815010290205004074081f80 i
def p41_7States := dagTrace p41_7Mask p41_7Stock 6 p41_7Data
def p41_7MoveCert : List (DagMoveRecord 256) := []
def p41_7Moves := dagMoves p41_7MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p41_7Autos : DagMovesOK p41_7Mask p41_7Goal 256 p41_7Moves := dagMovesOfCheck (by decide +kernel)
def p41_7Sample : DagSample := (0x3e20000483c010a0483e130a00828200000428130f8040002,11)
def p41_7Tags := dagTraceTags p41_7Mask 11 (dagTagBases p41_7Stock 0x21894e5010416212b 0x5a4426135085a209 11) 6 p41_7Data
def p41_7Check := dagCheckNode p41_7Mask p41_7Goal none (dagKnownCloses p41_7Goal p41_7Cuts) 111 p41_7States p41_7Moves p41_7Links p41_7Sample p41_7Tags
def p41_7RootAt (token : Nat) : Bool :=
  let s := rootState p41_7Stock 6 token
  !dagAllowedRoot p41_7Witnesses s.2.1 || dagLocal p41_7Mask p41_7Goal none (dagKnownCloses p41_7Goal p41_7Cuts) s ||
  dagRef 111 p41_7States p41_7Moves p41_7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p41_7RootAll_0 : treeBlock 0 64 p41_7RootAt = true := by decide +kernel
theorem p41_7RootAll : treeBlock 0 64 p41_7RootAt = true := p41_7RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p41_7NodeAll_0 : treeBlock 0 16 p41_7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p41_7NodeAll_16 : treeBlock 16 16 p41_7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p41_7NodeAll_32 : treeBlock 32 16 p41_7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p41_7NodeAll_48 : treeBlock 48 16 p41_7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p41_7NodeAll_64 : treeBlock 64 16 p41_7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p41_7NodeAll_80 : treeBlock 80 16 p41_7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p41_7NodeAll_96 : treeBlock 96 15 p41_7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p41_7NodeAll_m1_0 : treeBlock 0 32 p41_7Check = true := @treeBlock_merge 0 16 16 p41_7Check p41_7NodeAll_0 p41_7NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p41_7NodeAll_m1_32 : treeBlock 32 32 p41_7Check = true := @treeBlock_merge 32 16 16 p41_7Check p41_7NodeAll_32 p41_7NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p41_7NodeAll_m1_64 : treeBlock 64 32 p41_7Check = true := @treeBlock_merge 64 16 16 p41_7Check p41_7NodeAll_64 p41_7NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p41_7NodeAll_m2_0 : treeBlock 0 64 p41_7Check = true := @treeBlock_merge 0 32 32 p41_7Check p41_7NodeAll_m1_0 p41_7NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p41_7NodeAll_m2_64 : treeBlock 64 47 p41_7Check = true := @treeBlock_merge 64 32 15 p41_7Check p41_7NodeAll_m1_64 p41_7NodeAll_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p41_7NodeAll_m3_0 : treeBlock 0 111 p41_7Check = true := @treeBlock_merge 0 64 47 p41_7Check p41_7NodeAll_m2_0 p41_7NodeAll_m2_64
theorem p41_7NodeAll : treeBlock 0 111 p41_7Check = true := p41_7NodeAll_m3_0
theorem p41_7Roots : dagCheckRoots p41_7Mask p41_7Goal none (dagKnownCloses p41_7Goal p41_7Cuts) p41_7Witnesses (dagRef 111 p41_7States p41_7Moves p41_7Links 0) p41_7Stock 6 = true := p41_7RootAll
theorem p41_7Known : Known p41_7Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p41_7Lower : Lower p41_7Mask p41_7Stock p41_7Goal 7 := by
  apply lowerDag _ _ _ _ p41_7Autos _ _ _ p41_7Known _ p41_7Roots p41_7NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p41_15Mask : Word := 0x3c03c000f
abbrev p41_15Goal : Word := targetWord &&& p41_15Mask
def p41_15Stock := projectDAGStock p41_15Mask sBase [0, 3, 5, 6, 7, 8, 9]
def p41_15Fact : Bound := (p41_15Mask,p41_15Stock,8,p41_15Goal)
def p41_15Witnesses := unpackWitnesses p41_15Stock []
def p41_15Cuts : List Bound := [p41_7Fact]
def p41_15Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p41_15Data : Forest := fun _ => (0,0)
def p41_15States := dagTrace p41_15Mask p41_15Stock 7 p41_15Data
def p41_15MoveCert : List (DagMoveRecord 256) := []
def p41_15Moves := dagMoves p41_15MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p41_15Autos : DagMovesOK p41_15Mask p41_15Goal 256 p41_15Moves := dagMovesOfCheck (by decide +kernel)
def p41_15Sample : DagSample := (0,0)
def p41_15Tags : Nat → List DagSignals := fun _ => []
def p41_15Check := dagCheckNode p41_15Mask p41_15Goal none (dagKnownCloses p41_15Goal p41_15Cuts) 0 p41_15States p41_15Moves p41_15Links p41_15Sample p41_15Tags
def p41_15RootAt (token : Nat) : Bool :=
  let s := rootState p41_15Stock 7 token
  !dagAllowedRoot p41_15Witnesses s.2.1 || dagLocal p41_15Mask p41_15Goal none (dagKnownCloses p41_15Goal p41_15Cuts) s ||
  dagRef 0 p41_15States p41_15Moves p41_15Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p41_15RootAll_0 : treeBlock 0 64 p41_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p41_15RootAll_64 : treeBlock 64 64 p41_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p41_15RootAll_m1_0 : treeBlock 0 128 p41_15RootAt = true := @treeBlock_merge 0 64 64 p41_15RootAt p41_15RootAll_0 p41_15RootAll_64
theorem p41_15RootAll : treeBlock 0 128 p41_15RootAt = true := p41_15RootAll_m1_0
theorem p41_15NodeAll : treeBlock 0 0 p41_15Check = true := rfl
theorem p41_15Roots : dagCheckRoots p41_15Mask p41_15Goal none (dagKnownCloses p41_15Goal p41_15Cuts) p41_15Witnesses (dagRef 0 p41_15States p41_15Moves p41_15Links 0) p41_15Stock 7 = true := p41_15RootAll
theorem p41_15Known : Known p41_15Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p41_7Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p41_15Lower : Lower p41_15Mask p41_15Stock p41_15Goal 8 := by
  apply lowerDag _ _ _ _ p41_15Autos _ _ _ p41_15Known _ p41_15Roots p41_15NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p41_15Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p37_13Mask : Word := 0x34000d00d
abbrev p37_13Goal : Word := targetWord &&& p37_13Mask
def p37_13Stock := projectDAGStock p37_13Mask sBase [0, 2, 5, 6, 8, 9]
def p37_13Fact : Bound := (p37_13Mask,p37_13Stock,7,p37_13Goal)
def p37_13Witnesses := unpackWitnesses p37_13Stock []
def p37_13Cuts : List Bound := []
def p37_13Links : DagLinks := dagLookupLinks 0x5f02f817c0be05f02f817c0bd0de06f01780bc05e02e85721b80db86d45681b30d906c43601b005802bc35c1ae0560ab01580ac05602a85521a71520e885440a10cf0e7053429624a0a4c3241910c882441220900c8023851638a0c38e1830a1821bf11f04f237523989c44de26e0b685b02d23680b28d8c4c416202f8d782ba15b12c89548a244f1249910a8424011d94dc866426690947c43641530890060001 0x2e8085c010c265180042e80e5c01cb80397cca2f0085f628be6397d8a2f18e5e628ba03970042e9945c010b06516cc62db1a5b324b063954cd2c19446010b66615cc72818c5732aa063524046d1944801ca46391c0a2d31a5231cb203914042398e590289402158c72a98e50324b1269558a2ab1a586288c039598a2bb15503199203b28072b31455629a864b0c0a6999a523288a051440421b1a4101ca0c5138cd26008509349e66934ca258084e6289e6693a4d2698e4c6349665128072531449328932690cca208144601c90c691cc7228144263088039158923315453198803b08072198e4333482021098c2080e4094064c50b0cd1f98c326407cc68f4ca0d00e3362854668f18d9d9953a329726508cc64e00eb89406ec50d8cd1a8141901c68650780719b1a273286526ac4c79698ea631c2606ac19012b182f6282e050ba5016c9a223302c068b24d95b1b2a63552c68a18a93b14a66284464a94c64e8151b0292a050900751ca0226344268080ca0f8081e6283a068725009b141b33422050698d8cb131831d2e054580a4a8141493c26c8048ca0880e109421ec84399046b200c63216c54298a44b14083360e66a18cd029928402a06052080a0080e8003f 13 5 12 7 0 6
def p37_13Data : Forest := fun i => decodeNode 7 19 0xca2a808556289cc5130ca23008463307ac68dc0a1b3142c62a54c50a18a53992a73344c65098041349a233344526884c710b1a2032840c507a4d0e31a1a31c34c5458c64b00e9633426c604807094a01131822c6840ca0831b0e32a1c65238ca074a00d6281a668340a069940c6341726a28c7853200962813280224d0449b076360ec6a1d8d03b15076290ec501cc64380e879400cc6818d003194060100cc50140d02ca00433408c6c0d898198e8302a060520c0a01c9e02640046500807014a10164202c82059000b190162a02c52058a0099b013350266804c940815010290205004074081f80 i
def p37_13States := dagTrace p37_13Mask p37_13Stock 6 p37_13Data
def p37_13MoveCert : List (DagMoveRecord 256) := []
def p37_13Moves := dagMoves p37_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_13Autos : DagMovesOK p37_13Mask p37_13Goal 256 p37_13Moves := dagMovesOfCheck (by decide +kernel)
def p37_13Sample : DagSample := (0x3c03000301c200703c0002108804203070301c021083c0003,11)
def p37_13Tags := dagTraceTags p37_13Mask 11 (dagTagBases p37_13Stock 0x24996441048145455 0x1918cc830c8c6241 11) 6 p37_13Data
def p37_13Check := dagCheckNode p37_13Mask p37_13Goal none (dagKnownCloses p37_13Goal p37_13Cuts) 98 p37_13States p37_13Moves p37_13Links p37_13Sample p37_13Tags
def p37_13RootAt (token : Nat) : Bool :=
  let s := rootState p37_13Stock 6 token
  !dagAllowedRoot p37_13Witnesses s.2.1 || dagLocal p37_13Mask p37_13Goal none (dagKnownCloses p37_13Goal p37_13Cuts) s ||
  dagRef 98 p37_13States p37_13Moves p37_13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_13RootAll_0 : treeBlock 0 64 p37_13RootAt = true := by decide +kernel
theorem p37_13RootAll : treeBlock 0 64 p37_13RootAt = true := p37_13RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_13NodeAll_0 : treeBlock 0 16 p37_13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_13NodeAll_16 : treeBlock 16 16 p37_13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_13NodeAll_32 : treeBlock 32 16 p37_13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_13NodeAll_48 : treeBlock 48 16 p37_13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_13NodeAll_64 : treeBlock 64 16 p37_13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_13NodeAll_80 : treeBlock 80 16 p37_13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_13NodeAll_96 : treeBlock 96 2 p37_13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_13NodeAll_m1_0 : treeBlock 0 32 p37_13Check = true := @treeBlock_merge 0 16 16 p37_13Check p37_13NodeAll_0 p37_13NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_13NodeAll_m1_32 : treeBlock 32 32 p37_13Check = true := @treeBlock_merge 32 16 16 p37_13Check p37_13NodeAll_32 p37_13NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_13NodeAll_m1_64 : treeBlock 64 32 p37_13Check = true := @treeBlock_merge 64 16 16 p37_13Check p37_13NodeAll_64 p37_13NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_13NodeAll_m2_0 : treeBlock 0 64 p37_13Check = true := @treeBlock_merge 0 32 32 p37_13Check p37_13NodeAll_m1_0 p37_13NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_13NodeAll_m2_64 : treeBlock 64 34 p37_13Check = true := @treeBlock_merge 64 32 2 p37_13Check p37_13NodeAll_m1_64 p37_13NodeAll_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_13NodeAll_m3_0 : treeBlock 0 98 p37_13Check = true := @treeBlock_merge 0 64 34 p37_13Check p37_13NodeAll_m2_0 p37_13NodeAll_m2_64
theorem p37_13NodeAll : treeBlock 0 98 p37_13Check = true := p37_13NodeAll_m3_0
theorem p37_13Roots : dagCheckRoots p37_13Mask p37_13Goal none (dagKnownCloses p37_13Goal p37_13Cuts) p37_13Witnesses (dagRef 98 p37_13States p37_13Moves p37_13Links 0) p37_13Stock 6 = true := p37_13RootAll
theorem p37_13Known : Known p37_13Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_13Lower : Lower p37_13Mask p37_13Stock p37_13Goal 7 := by
  apply lowerDag _ _ _ _ p37_13Autos _ _ _ p37_13Known _ p37_13Roots p37_13NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p37_15Mask : Word := 0x3c000f00f
abbrev p37_15Goal : Word := targetWord &&& p37_15Mask
def p37_15Stock := projectDAGStock p37_15Mask sBase [0, 2, 5, 6, 7, 8, 9]
def p37_15Fact : Bound := (p37_15Mask,p37_15Stock,8,p37_15Goal)
def p37_15Witnesses := unpackWitnesses p37_15Stock []
def p37_15Cuts : List Bound := [p37_13Fact]
def p37_15Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p37_15Data : Forest := fun _ => (0,0)
def p37_15States := dagTrace p37_15Mask p37_15Stock 7 p37_15Data
def p37_15MoveCert : List (DagMoveRecord 256) := []
def p37_15Moves := dagMoves p37_15MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_15Autos : DagMovesOK p37_15Mask p37_15Goal 256 p37_15Moves := dagMovesOfCheck (by decide +kernel)
def p37_15Sample : DagSample := (0,0)
def p37_15Tags : Nat → List DagSignals := fun _ => []
def p37_15Check := dagCheckNode p37_15Mask p37_15Goal none (dagKnownCloses p37_15Goal p37_15Cuts) 0 p37_15States p37_15Moves p37_15Links p37_15Sample p37_15Tags
def p37_15RootAt (token : Nat) : Bool :=
  let s := rootState p37_15Stock 7 token
  !dagAllowedRoot p37_15Witnesses s.2.1 || dagLocal p37_15Mask p37_15Goal none (dagKnownCloses p37_15Goal p37_15Cuts) s ||
  dagRef 0 p37_15States p37_15Moves p37_15Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_15RootAll_0 : treeBlock 0 64 p37_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_15RootAll_64 : treeBlock 64 64 p37_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_15RootAll_m1_0 : treeBlock 0 128 p37_15RootAt = true := @treeBlock_merge 0 64 64 p37_15RootAt p37_15RootAll_0 p37_15RootAll_64
theorem p37_15RootAll : treeBlock 0 128 p37_15RootAt = true := p37_15RootAll_m1_0
theorem p37_15NodeAll : treeBlock 0 0 p37_15Check = true := rfl
theorem p37_15Roots : dagCheckRoots p37_15Mask p37_15Goal none (dagKnownCloses p37_15Goal p37_15Cuts) p37_15Witnesses (dagRef 0 p37_15States p37_15Moves p37_15Links 0) p37_15Stock 7 = true := p37_15RootAll
theorem p37_15Known : Known p37_15Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p37_13Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_15Lower : Lower p37_15Mask p37_15Stock p37_15Goal 8 := by
  apply lowerDag _ _ _ _ p37_15Autos _ _ _ p37_15Known _ p37_15Roots p37_15NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p37_15Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p44_7Mask : Word := 0x1c01c7000
abbrev p44_7Goal : Word := targetWord &&& p44_7Mask
def p44_7Stock := projectDAGStock p44_7Mask sBase [2, 3, 5, 6, 7, 8]
def p44_7Fact : Bound := (p44_7Mask,p44_7Stock,6,p44_7Goal)
def p44_7Witnesses := unpackWitnesses p44_7Stock []
def p44_7Cuts : List Bound := []
def p44_7Links : DagLinks := dagLookupLinks 0xf1e3c78f1e3c78e3a6d4a82e4701 0x1c0a35946328b05158d271446287c60d8f171a26283680410041a003f 7 3 11 4 0 4
def p44_7Data : Forest := fun i => decodeNode 3 14 0x147651994505171a4c513143c60b1e1c687141680420106841f8 i
def p44_7States := dagTrace p44_7Mask p44_7Stock 5 p44_7Data
def p44_7MoveCert : List (DagMoveRecord 256) := []
def p44_7Moves := dagMoves p44_7MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p44_7Autos : DagMovesOK p44_7Mask p44_7Goal 256 p44_7Moves := dagMovesOfCheck (by decide +kernel)
def p44_7Sample : DagSample := (0xf0301c130a0801a200f8303c20070801a130a04828130f0481a0c,12)
def p44_7Tags := dagTraceTags p44_7Mask 12 (dagTagBases p44_7Stock 0x36041488b36041e881 0x62c1918428c220c531 12) 5 p44_7Data
def p44_7Check := dagCheckNode p44_7Mask p44_7Goal none (dagKnownCloses p44_7Goal p44_7Cuts) 15 p44_7States p44_7Moves p44_7Links p44_7Sample p44_7Tags
def p44_7RootAt (token : Nat) : Bool :=
  let s := rootState p44_7Stock 5 token
  !dagAllowedRoot p44_7Witnesses s.2.1 || dagLocal p44_7Mask p44_7Goal none (dagKnownCloses p44_7Goal p44_7Cuts) s ||
  dagRef 15 p44_7States p44_7Moves p44_7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p44_7RootAll_0 : treeBlock 0 64 p44_7RootAt = true := by decide +kernel
theorem p44_7RootAll : treeBlock 0 64 p44_7RootAt = true := p44_7RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p44_7NodeAll_0 : treeBlock 0 15 p44_7Check = true := by decide +kernel
theorem p44_7NodeAll : treeBlock 0 15 p44_7Check = true := p44_7NodeAll_0
theorem p44_7Roots : dagCheckRoots p44_7Mask p44_7Goal none (dagKnownCloses p44_7Goal p44_7Cuts) p44_7Witnesses (dagRef 15 p44_7States p44_7Moves p44_7Links 0) p44_7Stock 5 = true := p44_7RootAll
theorem p44_7Known : Known p44_7Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p44_7Lower : Lower p44_7Mask p44_7Stock p44_7Goal 6 := by
  apply lowerDag _ _ _ _ p44_7Autos _ _ _ p44_7Known _ p44_7Roots p44_7NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p44_15Mask : Word := 0x3c03cf000
abbrev p44_15Goal : Word := targetWord &&& p44_15Mask
def p44_15Stock := projectDAGStock p44_15Mask sBase [2, 3, 5, 6, 7, 8, 9]
def p44_15Fact : Bound := (p44_15Mask,p44_15Stock,7,p44_15Goal)
def p44_15Witnesses := unpackWitnesses p44_15Stock []
def p44_15Cuts : List Bound := [p44_7Fact]
def p44_15Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p44_15Data : Forest := fun _ => (0,0)
def p44_15States := dagTrace p44_15Mask p44_15Stock 6 p44_15Data
def p44_15MoveCert : List (DagMoveRecord 256) := []
def p44_15Moves := dagMoves p44_15MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p44_15Autos : DagMovesOK p44_15Mask p44_15Goal 256 p44_15Moves := dagMovesOfCheck (by decide +kernel)
def p44_15Sample : DagSample := (0,0)
def p44_15Tags : Nat → List DagSignals := fun _ => []
def p44_15Check := dagCheckNode p44_15Mask p44_15Goal none (dagKnownCloses p44_15Goal p44_15Cuts) 0 p44_15States p44_15Moves p44_15Links p44_15Sample p44_15Tags
def p44_15RootAt (token : Nat) : Bool :=
  let s := rootState p44_15Stock 6 token
  !dagAllowedRoot p44_15Witnesses s.2.1 || dagLocal p44_15Mask p44_15Goal none (dagKnownCloses p44_15Goal p44_15Cuts) s ||
  dagRef 0 p44_15States p44_15Moves p44_15Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p44_15RootAll_0 : treeBlock 0 64 p44_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p44_15RootAll_64 : treeBlock 64 64 p44_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p44_15RootAll_m1_0 : treeBlock 0 128 p44_15RootAt = true := @treeBlock_merge 0 64 64 p44_15RootAt p44_15RootAll_0 p44_15RootAll_64
theorem p44_15RootAll : treeBlock 0 128 p44_15RootAt = true := p44_15RootAll_m1_0
theorem p44_15NodeAll : treeBlock 0 0 p44_15Check = true := rfl
theorem p44_15Roots : dagCheckRoots p44_15Mask p44_15Goal none (dagKnownCloses p44_15Goal p44_15Cuts) p44_15Witnesses (dagRef 0 p44_15States p44_15Moves p44_15Links 0) p44_15Stock 6 = true := p44_15RootAll
theorem p44_15Known : Known p44_15Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p44_7Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p44_15Lower : Lower p44_15Mask p44_15Stock p44_15Goal 7 := by
  apply lowerDag _ _ _ _ p44_15Autos _ _ _ p44_15Known _ p44_15Roots p44_15NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p44_15Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p37_7Mask : Word := 0x1c0007007
abbrev p37_7Goal : Word := targetWord &&& p37_7Mask
def p37_7Stock := projectDAGStock p37_7Mask sBase [0, 2, 5, 6, 7, 8]
def p37_7Fact : Bound := (p37_7Mask,p37_7Stock,6,p37_7Goal)
def p37_7Witnesses := unpackWitnesses p37_7Stock []
def p37_7Cuts : List Bound := []
def p37_7Links : DagLinks := dagLookupLinks 0x78f1e3c78e3a6d5192e8701 0x12c62d9456288050e0a271440347050d8d1714234036684c90414003f 7 3 11 4 0 4
def p37_7Data : Forest := fun i => decodeNode 3 14 0x651b145c50c1a2050b1a1c505a01668592105041f8 i
def p37_7States := dagTrace p37_7Mask p37_7Stock 5 p37_7Data
def p37_7MoveCert : List (DagMoveRecord 256) := []
def p37_7Moves := dagMoves p37_7MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_7Autos : DagMovesOK p37_7Mask p37_7Goal 256 p37_7Moves := dagMovesOfCheck (by decide +kernel)
def p37_7Sample : DagSample := (0x1a20070303c01000303e0c0f8800001070081c20000083e01,11)
def p37_7Tags := dagTraceTags p37_7Mask 11 (dagTagBases p37_7Stock 0x2171115810916011b 0x10646132458706092 11) 5 p37_7Data
def p37_7Check := dagCheckNode p37_7Mask p37_7Goal none (dagKnownCloses p37_7Goal p37_7Cuts) 12 p37_7States p37_7Moves p37_7Links p37_7Sample p37_7Tags
def p37_7RootAt (token : Nat) : Bool :=
  let s := rootState p37_7Stock 5 token
  !dagAllowedRoot p37_7Witnesses s.2.1 || dagLocal p37_7Mask p37_7Goal none (dagKnownCloses p37_7Goal p37_7Cuts) s ||
  dagRef 12 p37_7States p37_7Moves p37_7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_7RootAll_0 : treeBlock 0 64 p37_7RootAt = true := by decide +kernel
theorem p37_7RootAll : treeBlock 0 64 p37_7RootAt = true := p37_7RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_7NodeAll_0 : treeBlock 0 12 p37_7Check = true := by decide +kernel
theorem p37_7NodeAll : treeBlock 0 12 p37_7Check = true := p37_7NodeAll_0
theorem p37_7Roots : dagCheckRoots p37_7Mask p37_7Goal none (dagKnownCloses p37_7Goal p37_7Cuts) p37_7Witnesses (dagRef 12 p37_7States p37_7Moves p37_7Links 0) p37_7Stock 5 = true := p37_7RootAll
theorem p37_7Known : Known p37_7Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_7Lower : Lower p37_7Mask p37_7Stock p37_7Goal 6 := by
  apply lowerDag _ _ _ _ p37_7Autos _ _ _ p37_7Known _ p37_7Roots p37_7NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p37_11Mask : Word := 0x2c000b00b
abbrev p37_11Goal : Word := targetWord &&& p37_11Mask
def p37_11Stock := projectDAGStock p37_11Mask sBase [0, 2, 5, 6, 7, 9]
def p37_11Fact : Bound := (p37_11Mask,p37_11Stock,5,p37_11Goal)
def p37_11Witnesses := unpackWitnesses p37_11Stock []
def p37_11Cuts : List Bound := []
def p37_11Links : DagLinks := dagLookupLinks 0x148b4c1 0xc1060e2ca083803b 5 2 10 3 0 3
def p37_11Data : Forest := fun i => decodeNode 2 12 0x72ca10710ec i
def p37_11States := dagTrace p37_11Mask p37_11Stock 4 p37_11Data
def p37_11MoveCert : List (DagMoveRecord 256) := []
def p37_11Moves := dagMoves p37_11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_11Autos : DagMovesOK p37_11Mask p37_11Goal 256 p37_11Moves := dagMovesOfCheck (by decide +kernel)
def p37_11Sample : DagSample := (0x1080c1a0f06830420f0000c1a01,6)
def p37_11Tags := dagTraceTags p37_11Mask 6 (dagTagBases p37_11Stock 0xd81200723 0x9190a4642 6) 4 p37_11Data
def p37_11Check := dagCheckNode p37_11Mask p37_11Goal none (dagKnownCloses p37_11Goal p37_11Cuts) 4 p37_11States p37_11Moves p37_11Links p37_11Sample p37_11Tags
def p37_11RootAt (token : Nat) : Bool :=
  let s := rootState p37_11Stock 4 token
  !dagAllowedRoot p37_11Witnesses s.2.1 || dagLocal p37_11Mask p37_11Goal none (dagKnownCloses p37_11Goal p37_11Cuts) s ||
  dagRef 4 p37_11States p37_11Moves p37_11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_11RootAll_0 : treeBlock 0 64 p37_11RootAt = true := by decide +kernel
theorem p37_11RootAll : treeBlock 0 64 p37_11RootAt = true := p37_11RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_11NodeAll_0 : treeBlock 0 4 p37_11Check = true := by decide +kernel
theorem p37_11NodeAll : treeBlock 0 4 p37_11Check = true := p37_11NodeAll_0
theorem p37_11Roots : dagCheckRoots p37_11Mask p37_11Goal none (dagKnownCloses p37_11Goal p37_11Cuts) p37_11Witnesses (dagRef 4 p37_11States p37_11Moves p37_11Links 0) p37_11Stock 4 = true := p37_11RootAll
theorem p37_11Known : Known p37_11Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_11Lower : Lower p37_11Mask p37_11Stock p37_11Goal 5 := by
  apply lowerDag _ _ _ _ p37_11Autos _ _ _ p37_11Known _ p37_11Roots p37_11NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p41_11Mask : Word := 0x2c02c000b
abbrev p41_11Goal : Word := targetWord &&& p41_11Mask
def p41_11Stock := projectDAGStock p41_11Mask sBase [0, 3, 5, 6, 7, 9]
def p41_11Fact : Bound := (p41_11Mask,p41_11Stock,5,p41_11Goal)
def p41_11Witnesses := unpackWitnesses p41_11Stock []
def p41_11Cuts : List Bound := []
def p41_11Links : DagLinks := dagLookupLinks 0x148b4c1 0xc106142cd083803b 5 2 10 3 0 3
def p41_11Data : Forest := fun i => decodeNode 2 12 0xa2cd10710ec i
def p41_11States := dagTrace p41_11Mask p41_11Stock 4 p41_11Data
def p41_11MoveCert : List (DagMoveRecord 256) := []
def p41_11Moves := dagMoves p41_11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p41_11Autos : DagMovesOK p41_11Mask p41_11Goal 256 p41_11Moves := dagMovesOfCheck (by decide +kernel)
def p41_11Sample : DagSample := (0xf8042a130a8483e13000042a03,6)
def p41_11Tags := dagTraceTags p41_11Mask 6 (dagTagBases p41_11Stock 0x76200723 0x6640a4642 6) 4 p41_11Data
def p41_11Check := dagCheckNode p41_11Mask p41_11Goal none (dagKnownCloses p41_11Goal p41_11Cuts) 4 p41_11States p41_11Moves p41_11Links p41_11Sample p41_11Tags
def p41_11RootAt (token : Nat) : Bool :=
  let s := rootState p41_11Stock 4 token
  !dagAllowedRoot p41_11Witnesses s.2.1 || dagLocal p41_11Mask p41_11Goal none (dagKnownCloses p41_11Goal p41_11Cuts) s ||
  dagRef 4 p41_11States p41_11Moves p41_11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p41_11RootAll_0 : treeBlock 0 64 p41_11RootAt = true := by decide +kernel
theorem p41_11RootAll : treeBlock 0 64 p41_11RootAt = true := p41_11RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p41_11NodeAll_0 : treeBlock 0 4 p41_11Check = true := by decide +kernel
theorem p41_11NodeAll : treeBlock 0 4 p41_11Check = true := p41_11NodeAll_0
theorem p41_11Roots : dagCheckRoots p41_11Mask p41_11Goal none (dagKnownCloses p41_11Goal p41_11Cuts) p41_11Witnesses (dagRef 4 p41_11States p41_11Moves p41_11Links 0) p41_11Stock 4 = true := p41_11RootAll
theorem p41_11Known : Known p41_11Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p41_11Lower : Lower p41_11Mask p41_11Stock p41_11Goal 5 := by
  apply lowerDag _ _ _ _ p41_11Autos _ _ _ p41_11Known _ p41_11Roots p41_11NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p41_13Mask : Word := 0x34034000d
abbrev p41_13Goal : Word := targetWord &&& p41_13Mask
def p41_13Stock := projectDAGStock p41_13Mask sBase [0, 3, 5, 6, 8, 9]
def p41_13Fact : Bound := (p41_13Mask,p41_13Stock,6,p41_13Goal)
def p41_13Witnesses := unpackWitnesses p41_13Stock []
def p41_13Cuts : List Bound := []
def p41_13Links : DagLinks := dagLookupLinks 0xf1e3c78e3a70d292e8701 0x12c6298e4028ac50e0a271a40347050d901714234036684c90414003f 7 3 11 4 0 4
def p41_13Data : Forest := fun i => decodeNode 3 14 0x3144c68c1a2050b201c505a01668592105041f8 i
def p41_13States := dagTrace p41_13Mask p41_13Stock 5 p41_13Data
def p41_13MoveCert : List (DagMoveRecord 256) := []
def p41_13Moves := dagMoves p41_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p41_13Autos : DagMovesOK p41_13Mask p41_13Goal 256 p41_13Moves := dagMovesOfCheck (by decide +kernel)
def p41_13Sample : DagSample := (0x2a200a0483c030004842121088000030a0082820000084203,11)
def p41_13Tags := dagTraceTags p41_13Mask 11 (dagTagBases p41_13Stock 0x88c2e5810916011b 0x230a0c32458706092 11) 5 p41_13Data
def p41_13Check := dagCheckNode p41_13Mask p41_13Goal none (dagKnownCloses p41_13Goal p41_13Cuts) 11 p41_13States p41_13Moves p41_13Links p41_13Sample p41_13Tags
def p41_13RootAt (token : Nat) : Bool :=
  let s := rootState p41_13Stock 5 token
  !dagAllowedRoot p41_13Witnesses s.2.1 || dagLocal p41_13Mask p41_13Goal none (dagKnownCloses p41_13Goal p41_13Cuts) s ||
  dagRef 11 p41_13States p41_13Moves p41_13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p41_13RootAll_0 : treeBlock 0 64 p41_13RootAt = true := by decide +kernel
theorem p41_13RootAll : treeBlock 0 64 p41_13RootAt = true := p41_13RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p41_13NodeAll_0 : treeBlock 0 11 p41_13Check = true := by decide +kernel
theorem p41_13NodeAll : treeBlock 0 11 p41_13Check = true := p41_13NodeAll_0
theorem p41_13Roots : dagCheckRoots p41_13Mask p41_13Goal none (dagKnownCloses p41_13Goal p41_13Cuts) p41_13Witnesses (dagRef 11 p41_13States p41_13Moves p41_13Links 0) p41_13Stock 5 = true := p41_13RootAll
theorem p41_13Known : Known p41_13Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p41_13Lower : Lower p41_13Mask p41_13Stock p41_13Goal 6 := by
  apply lowerDag _ _ _ _ p41_13Autos _ _ _ p41_13Known _ p41_13Roots p41_13NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p45_15Mask : Word := 0x3c03cf00f
abbrev p45_15Goal : Word := targetWord &&& p45_15Mask
def p45_15Stock := projectDAGStock p45_15Mask sBase [0, 2, 3, 5, 6, 7, 8, 9]
def p45_15Fact : Bound := (p45_15Mask,p45_15Stock,10,p45_15Goal)
def p45_15Witnesses := unpackWitnesses p45_15Stock []
def p45_15Cuts : List Bound := [p45_7Fact, p45_13Fact, p13_15Fact, p13_11Fact, p41_15Fact, p37_15Fact, p44_15Fact, p13_7Fact, p13_13Fact, p37_7Fact, p37_11Fact, p41_11Fact, p41_13Fact]
def p45_15Links : DagLinks := dagLookupLinks 0x82820a082820a082820a082820a082820a082820a082820a082820a082460908242090824209082420908242090824209082420908242090824209082420908242090824209082420908242090824209082420908242090824209082420908242090824209082420908242090824209082420908242090824209082420908206080820207181c207081c2034808602080820118041fd47f05fc07e11f717dc1f707dc1f617d81f607c91f207c45f107c41f107c05ef17b85ed17b41ec17b01ec07a11e8079c5e7079c1e707985e517905e3177d1db47685d9175c9d4374c5d0373c5cf073c1ce17381ce07345cc172c5cb072c1cb072c1cb072c1cb072c1ca17245c637145c417101c4070c5c217081c207045c017001c006fc5bf06fc1be16f45bc16ec5ba16e81ba06e81ba06e81ba06e81ba06e45b816dc5b616c55b016bc5af06bc1ae16b45ac16ac5ab06a85aa06a09a7169c1a616981a4268c59f467859d167059b16685991660597164d192164458d463058b161d186161818606145841610184060c582160457e35f457d05f417c15ec57b05ec17a15d917515c517015ad566558555c5561153553954c251d545250513f24ed13654c552e34a1924448111b54595133435909441150223decf343c48f013bc4eb439d0e3437d0db435d0d3433d0cb43194c242f90b952e04b712cd0af42a94a5528509d4268c973250c91323c88b422488541fd87961d507141b506a319cc5f816d052912283ea0d642c9095c1c905d40e90074001 0x2780211a01c8c00e3e0106760252b011908084ec0a2760813a94099b144e4ca270050fa04c9bca04bd8a26c651350287c8264600a268c81336349918e4c4072320991964c8c01a45c1322f29916028983204bd8d25c6392d01c8a826455932280691304c89ca64a81064403d2b01d9080e4a01063e055290298f014474102380812c93c7f0204a25064e05510028878204a99064c03cf601c870204acca252669283349381a4acd025468129c409419a49c0d24c08125028928204900a2480812101c9181448c1023e0691e0288e82046c0d244081210348e0264801023f26d1e9348eb1ac70cd6360531a03689194444cd2200510f0408c01546407a31881173348b01545407a2989913334891a0444cd6200690f02a8700f438131fe0390d32a861953f40a1f80810b31e8519a424d32106810733483008414c7a086690304c810204040d200020ff0347d8263f8c7dfa052fc01f7d809be0ca1f4054fa34c7c8153e4d31f0680f83417b8093d8041ee050f70407b00e3d80d1eac6ef40377980fa1c075e6698f262b78815bc007d0003af064076994194135d803cb901d4f80e3bd8d8c609aeb01e5c00ea78071dcc6c5f04d7500f2dc0753a038ed3402e026ba40795603a8b01c761a63acd01d4080e9034744a1b9e4fdc40866204173015b9650dc927ee10432f020b8c0adc4c68e13346199a2d413530054b60294b814308d312c080b594d5f99a2d00a904050be34c408203818ad66056800296f80fb798a56209a9402a59014a4c0a1bac86dc63f6d8219f8105b403ed9c4c6c620248101af29cb194d3f4a62c00a8fa050d601e6ae26353100f8080d303469315abc0acf6052d101f68314ab413520054ae0294781433d90d9cc7ecd0433c820b3007d978b0cac40470203265395b29a7994c560151e00a19003cc7c58636201dc1018a068c434055026a300a9560528b028609ac2281018726cc26376099bb00c7d5206e880363a81a9980d17e052be01f5e009aaa5357a680a802a298142f0d60e8080bb34c5d3202e593170c80b73405599a2db1016ac68a934c5a01a2cf13165880b16345801a2bf1615d880ad6345601a2af10154c68a93585401a29cd314c680a50405201a28cd3144680a10405001a27cd013c6689d03445814270d31366809a0404c81a2624d92f268966354a994a201012926c939344931aa44ca52126c8f9344731aa34ca51926c8b9344531aa24ca510098873404031a2199310ac80843403b19a20d8d4ea6808203440815203100fec6a7e6343e81a1f00a8f78987a6353cb1a1e00d0ee054766353a9a614c0d0e8054733403919a1c40d0d0050703293798f9980d0dc6526d31f3618d9acca4d463e6931b3419499cc7ccc080646343019a195930c6c805f3402e19a1898d0bc6686564d2d994168078ac0386464e31b26989930c206c5901e2a80e181938bec9a5e64c2e81b160078a80385c64d2d9a015c078a60385a34c2c9a0160100ae068563402a99a1500d0a605052340288158880a4a0c684f02b108149399309ac804c3402599a054164940542f029140141258d0906684704f0a02691a4d88ac6e343401701b8980d83e06a1a0342201490c07c85280419362049a0fd8dc5a06e250360f01a8640d07c0523d01f1e4a60ee4d875268396371601b8900d83a06a180341c0148dc07c6d26c356371a1a60ac0dc4606c1c0350b81a0cc0a46403e31c64186260bf1002b2682e66416b2c0b0d60566982a03414c9b0a24d04ec5226358129a60901304608022c5810e200824d4292681f6580f326074d30386800e0340db14868d3032680180400b81a05a5682b2b21495809b260499002268010334078150380a01b2b00c94005c9b02a4d012cb00864c039a6018d000a06e040360181a8080d002052000ff 14 4 12 9 0 5
def p45_15Data : Forest := fun i => decodeNode 9 21 0x212d040754a03a0ca1d0050e8940729943940a1cac80dd6346e98e374071bac80cf6346798e33c0719f278c1340561a02af10154668aa034550202a41014a080a10404d0202340d1180808a93644c9a2258d51266a890294481b220078ff8807d3343e8151f0078f5898783343c1a01dccd4ec0687602a3b0261d4ca8e66547231e3799a1b8d30da6806d334368081b4c78d86686b04c350201a80d0d40206a0343498f99c0a4ce03e67013339a6188d30bc6825c0402c01a1518dca606e5334c293159440aca2c80506362731b134d00986984b3402582012c0d0972864a93f2501592a50c9327e4902b24b1a120cd090c564301f21b1490990c82c7e410432080f907130818804094e1f80f0ff1307d8803e0341f3158f407c7ac523c6431db1f8ec10c7603e3bc581d6200ea5387203c39c581c6200e00d070680379361ab1b8d4cdc6a63e350291a80f8d4d00686b03334c193200c593060c8030340186200bd8d05e0682fc4c176200b98d05c0682ec5816e200b58d05a0682dc401631a0b0d60580682c34c159a00ac100560682b34c151a00a8100540682a3401499a0a40d05269828340140200a00d05126c2793413b1a89cca44f26c269341331a898ca44d26c2593412b1a894ca44b26c249341231a890ca4480982434011b2608590042680216351001a0800a8418801f6350fb1a07c0d03e0541fc4c0f31a8798d03c0681e02a0f31a874d303a0541d3400e19a0700d0386521b31f0d994868c7c346361a3290c98f864c6c326521831f0c02006193428c9c1364d09b2604c0d826c9c1264d093260480d824c9a11340089a6040d002008010034081a003ccd01e0680f028079a00380ac1cc680d02b06b26031900186800c334060150318d0166680b04f05c9b0298dc140520a01f054a00264d813268096370481482407c13298089360449a0218dc100520801f0449b01d8dc0e698070290380f81f1900d89806c40033320199600c6b00634c0301a01a4d80b26805629029ac014d300a0980504002e2c0131000926a0465802326010d300868004629019a600cd00060800303401cad00a564052b00264c01320008d00046680202a0101400a560032800193600c9a00596002c980134c009a00040dc0206c010350081a0040a4021fe00 i
def p45_15States := dagTrace p45_15Mask p45_15Stock 9 p45_15Data
def p45_15MoveCert : List (DagMoveRecord 256) := []
def p45_15Moves := dagMoves p45_15MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15Autos : DagMovesOK p45_15Mask p45_15Goal 256 p45_15Moves := dagMovesOfCheck (by decide +kernel)
def p45_15Sample : DagSample := (0x28021084c3e0f0f0302a200f0481a200a80c42120a8483c030f0042a130f8304220070082820068301c130a03c42030f8801a0f0a0481a130a83c00010000c0002070803e010004828130703c000c,35)
def p45_15Tags := dagTraceTags p45_15Mask 35 (dagTagBases p45_15Stock 0x21201a5051407081810060828a0a62208090a0284040899043030c0114901c098841d0 0x49ca0840100036209888111a080a18001c974b60c02112912281008058a110000001c9 35) 9 p45_15Data
def p45_15Check := dagCheckNode p45_15Mask p45_15Goal none (dagKnownCloses p45_15Goal p45_15Cuts) 317 p45_15States p45_15Moves p45_15Links p45_15Sample p45_15Tags
def p45_15RootAt (token : Nat) : Bool :=
  let s := rootState p45_15Stock 9 token
  !dagAllowedRoot p45_15Witnesses s.2.1 || dagLocal p45_15Mask p45_15Goal none (dagKnownCloses p45_15Goal p45_15Cuts) s ||
  dagRef 317 p45_15States p45_15Moves p45_15Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15RootAll_0 : treeBlock 0 64 p45_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15RootAll_64 : treeBlock 64 64 p45_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15RootAll_128 : treeBlock 128 64 p45_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15RootAll_192 : treeBlock 192 64 p45_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15RootAll_m1_0 : treeBlock 0 128 p45_15RootAt = true := @treeBlock_merge 0 64 64 p45_15RootAt p45_15RootAll_0 p45_15RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15RootAll_m1_128 : treeBlock 128 128 p45_15RootAt = true := @treeBlock_merge 128 64 64 p45_15RootAt p45_15RootAll_128 p45_15RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15RootAll_m2_0 : treeBlock 0 256 p45_15RootAt = true := @treeBlock_merge 0 128 128 p45_15RootAt p45_15RootAll_m1_0 p45_15RootAll_m1_128
theorem p45_15RootAll : treeBlock 0 256 p45_15RootAt = true := p45_15RootAll_m2_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15NodeAll_0 : treeBlock 0 16 p45_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15NodeAll_16 : treeBlock 16 16 p45_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15NodeAll_32 : treeBlock 32 16 p45_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15NodeAll_48 : treeBlock 48 16 p45_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15NodeAll_64 : treeBlock 64 16 p45_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15NodeAll_80 : treeBlock 80 16 p45_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15NodeAll_96 : treeBlock 96 16 p45_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15NodeAll_112 : treeBlock 112 16 p45_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15NodeAll_128 : treeBlock 128 16 p45_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15NodeAll_144 : treeBlock 144 16 p45_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15NodeAll_160 : treeBlock 160 16 p45_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15NodeAll_176 : treeBlock 176 16 p45_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15NodeAll_192 : treeBlock 192 16 p45_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15NodeAll_208 : treeBlock 208 16 p45_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15NodeAll_224 : treeBlock 224 16 p45_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15NodeAll_240 : treeBlock 240 16 p45_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15NodeAll_256 : treeBlock 256 16 p45_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15NodeAll_272 : treeBlock 272 16 p45_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15NodeAll_288 : treeBlock 288 16 p45_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15NodeAll_304 : treeBlock 304 13 p45_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15NodeAll_m1_0 : treeBlock 0 32 p45_15Check = true := @treeBlock_merge 0 16 16 p45_15Check p45_15NodeAll_0 p45_15NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15NodeAll_m1_32 : treeBlock 32 32 p45_15Check = true := @treeBlock_merge 32 16 16 p45_15Check p45_15NodeAll_32 p45_15NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15NodeAll_m1_64 : treeBlock 64 32 p45_15Check = true := @treeBlock_merge 64 16 16 p45_15Check p45_15NodeAll_64 p45_15NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15NodeAll_m1_96 : treeBlock 96 32 p45_15Check = true := @treeBlock_merge 96 16 16 p45_15Check p45_15NodeAll_96 p45_15NodeAll_112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15NodeAll_m1_128 : treeBlock 128 32 p45_15Check = true := @treeBlock_merge 128 16 16 p45_15Check p45_15NodeAll_128 p45_15NodeAll_144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15NodeAll_m1_160 : treeBlock 160 32 p45_15Check = true := @treeBlock_merge 160 16 16 p45_15Check p45_15NodeAll_160 p45_15NodeAll_176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15NodeAll_m1_192 : treeBlock 192 32 p45_15Check = true := @treeBlock_merge 192 16 16 p45_15Check p45_15NodeAll_192 p45_15NodeAll_208
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15NodeAll_m1_224 : treeBlock 224 32 p45_15Check = true := @treeBlock_merge 224 16 16 p45_15Check p45_15NodeAll_224 p45_15NodeAll_240
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15NodeAll_m1_256 : treeBlock 256 32 p45_15Check = true := @treeBlock_merge 256 16 16 p45_15Check p45_15NodeAll_256 p45_15NodeAll_272
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15NodeAll_m1_288 : treeBlock 288 29 p45_15Check = true := @treeBlock_merge 288 16 13 p45_15Check p45_15NodeAll_288 p45_15NodeAll_304
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15NodeAll_m2_0 : treeBlock 0 64 p45_15Check = true := @treeBlock_merge 0 32 32 p45_15Check p45_15NodeAll_m1_0 p45_15NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15NodeAll_m2_64 : treeBlock 64 64 p45_15Check = true := @treeBlock_merge 64 32 32 p45_15Check p45_15NodeAll_m1_64 p45_15NodeAll_m1_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15NodeAll_m2_128 : treeBlock 128 64 p45_15Check = true := @treeBlock_merge 128 32 32 p45_15Check p45_15NodeAll_m1_128 p45_15NodeAll_m1_160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15NodeAll_m2_192 : treeBlock 192 64 p45_15Check = true := @treeBlock_merge 192 32 32 p45_15Check p45_15NodeAll_m1_192 p45_15NodeAll_m1_224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15NodeAll_m2_256 : treeBlock 256 61 p45_15Check = true := @treeBlock_merge 256 32 29 p45_15Check p45_15NodeAll_m1_256 p45_15NodeAll_m1_288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15NodeAll_m3_0 : treeBlock 0 128 p45_15Check = true := @treeBlock_merge 0 64 64 p45_15Check p45_15NodeAll_m2_0 p45_15NodeAll_m2_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15NodeAll_m3_128 : treeBlock 128 128 p45_15Check = true := @treeBlock_merge 128 64 64 p45_15Check p45_15NodeAll_m2_128 p45_15NodeAll_m2_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15NodeAll_m4_0 : treeBlock 0 256 p45_15Check = true := @treeBlock_merge 0 128 128 p45_15Check p45_15NodeAll_m3_0 p45_15NodeAll_m3_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15NodeAll_m5_0 : treeBlock 0 317 p45_15Check = true := @treeBlock_merge 0 256 61 p45_15Check p45_15NodeAll_m4_0 p45_15NodeAll_m2_256
theorem p45_15NodeAll : treeBlock 0 317 p45_15Check = true := p45_15NodeAll_m5_0
theorem p45_15Roots : dagCheckRoots p45_15Mask p45_15Goal none (dagKnownCloses p45_15Goal p45_15Cuts) p45_15Witnesses (dagRef 317 p45_15States p45_15Moves p45_15Links 0) p45_15Stock 9 = true := p45_15RootAll
theorem p45_15Known : Known p45_15Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p41_13Lower) p41_11Lower) p37_11Lower) p37_7Lower) p13_13Lower) p13_7Lower) p44_15Lower) p37_15Lower) p41_15Lower) p13_11Lower) p13_15Lower) p45_13Lower) p45_7Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p45_15Lower : Lower p45_15Mask p45_15Stock p45_15Goal 10 := by
  apply lowerDag _ _ _ _ p45_15Autos _ _ _ p45_15Known _ p45_15Roots p45_15NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p45_15Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p47_15Mask : Word := 0x3c03cf3cf
abbrev p47_15Goal : Word := targetWord &&& p47_15Mask
def p47_15Stock := projectDAGStock p47_15Mask sBase [0, 1, 2, 3, 5, 6, 7, 8, 9]
def p47_15Fact : Bound := (p47_15Mask,p47_15Stock,11,p47_15Goal)
def p47_15Witnesses := unpackWitnesses p47_15Stock []
def p47_15Cuts : List Bound := [p45_15Fact]
def p47_15Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p47_15Data : Forest := fun _ => (0,0)
def p47_15States := dagTrace p47_15Mask p47_15Stock 10 p47_15Data
def p47_15MoveCert : List (DagMoveRecord 256) := []
def p47_15Moves := dagMoves p47_15MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_15Autos : DagMovesOK p47_15Mask p47_15Goal 256 p47_15Moves := dagMovesOfCheck (by decide +kernel)
def p47_15Sample : DagSample := (0,0)
def p47_15Tags : Nat → List DagSignals := fun _ => []
def p47_15Check := dagCheckNode p47_15Mask p47_15Goal none (dagKnownCloses p47_15Goal p47_15Cuts) 0 p47_15States p47_15Moves p47_15Links p47_15Sample p47_15Tags
def p47_15RootAt (token : Nat) : Bool :=
  let s := rootState p47_15Stock 10 token
  !dagAllowedRoot p47_15Witnesses s.2.1 || dagLocal p47_15Mask p47_15Goal none (dagKnownCloses p47_15Goal p47_15Cuts) s ||
  dagRef 0 p47_15States p47_15Moves p47_15Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_15RootAll_0 : treeBlock 0 64 p47_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_15RootAll_64 : treeBlock 64 64 p47_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_15RootAll_128 : treeBlock 128 64 p47_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_15RootAll_192 : treeBlock 192 64 p47_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_15RootAll_256 : treeBlock 256 64 p47_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_15RootAll_320 : treeBlock 320 64 p47_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_15RootAll_384 : treeBlock 384 64 p47_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_15RootAll_448 : treeBlock 448 64 p47_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_15RootAll_m1_0 : treeBlock 0 128 p47_15RootAt = true := @treeBlock_merge 0 64 64 p47_15RootAt p47_15RootAll_0 p47_15RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_15RootAll_m1_128 : treeBlock 128 128 p47_15RootAt = true := @treeBlock_merge 128 64 64 p47_15RootAt p47_15RootAll_128 p47_15RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_15RootAll_m1_256 : treeBlock 256 128 p47_15RootAt = true := @treeBlock_merge 256 64 64 p47_15RootAt p47_15RootAll_256 p47_15RootAll_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_15RootAll_m1_384 : treeBlock 384 128 p47_15RootAt = true := @treeBlock_merge 384 64 64 p47_15RootAt p47_15RootAll_384 p47_15RootAll_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_15RootAll_m2_0 : treeBlock 0 256 p47_15RootAt = true := @treeBlock_merge 0 128 128 p47_15RootAt p47_15RootAll_m1_0 p47_15RootAll_m1_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_15RootAll_m2_256 : treeBlock 256 256 p47_15RootAt = true := @treeBlock_merge 256 128 128 p47_15RootAt p47_15RootAll_m1_256 p47_15RootAll_m1_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_15RootAll_m3_0 : treeBlock 0 512 p47_15RootAt = true := @treeBlock_merge 0 256 256 p47_15RootAt p47_15RootAll_m2_0 p47_15RootAll_m2_256
theorem p47_15RootAll : treeBlock 0 512 p47_15RootAt = true := p47_15RootAll_m3_0
theorem p47_15NodeAll : treeBlock 0 0 p47_15Check = true := rfl
theorem p47_15Roots : dagCheckRoots p47_15Mask p47_15Goal none (dagKnownCloses p47_15Goal p47_15Cuts) p47_15Witnesses (dagRef 0 p47_15States p47_15Moves p47_15Links 0) p47_15Stock 10 = true := p47_15RootAll
theorem p47_15Known : Known p47_15Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p45_15Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_15Lower : Lower p47_15Mask p47_15Stock p47_15Goal 11 := by
  apply lowerDag _ _ _ _ p47_15Autos _ _ _ p47_15Known _ p47_15Roots p47_15NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p47_15Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p63_15Mask : Word := 0x3cf3cf3cf
abbrev p63_15Goal : Word := targetWord &&& p63_15Mask
def p63_15Stock := projectDAGStock p63_15Mask sBase [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
def p63_15Fact : Bound := (p63_15Mask,p63_15Stock,12,p63_15Goal)
def p63_15Witnesses := unpackWitnesses p63_15Stock []
def p63_15Cuts : List Bound := [p47_15Fact]
def p63_15Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p63_15Data : Forest := fun _ => (0,0)
def p63_15States := dagTrace p63_15Mask p63_15Stock 11 p63_15Data
def p63_15MoveCert : List (DagMoveRecord 256) := []
def p63_15Moves := dagMoves p63_15MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_15Autos : DagMovesOK p63_15Mask p63_15Goal 256 p63_15Moves := dagMovesOfCheck (by decide +kernel)
def p63_15Sample : DagSample := (0,0)
def p63_15Tags : Nat → List DagSignals := fun _ => []
def p63_15Check := dagCheckNode p63_15Mask p63_15Goal none (dagKnownCloses p63_15Goal p63_15Cuts) 0 p63_15States p63_15Moves p63_15Links p63_15Sample p63_15Tags
def p63_15RootAt (token : Nat) : Bool :=
  let s := rootState p63_15Stock 11 token
  !dagAllowedRoot p63_15Witnesses s.2.1 || dagLocal p63_15Mask p63_15Goal none (dagKnownCloses p63_15Goal p63_15Cuts) s ||
  dagRef 0 p63_15States p63_15Moves p63_15Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_15RootAll_0 : treeBlock 0 64 p63_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_15RootAll_64 : treeBlock 64 64 p63_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_15RootAll_128 : treeBlock 128 64 p63_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_15RootAll_192 : treeBlock 192 64 p63_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_15RootAll_256 : treeBlock 256 64 p63_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_15RootAll_320 : treeBlock 320 64 p63_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_15RootAll_384 : treeBlock 384 64 p63_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_15RootAll_448 : treeBlock 448 64 p63_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_15RootAll_512 : treeBlock 512 64 p63_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_15RootAll_576 : treeBlock 576 64 p63_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_15RootAll_640 : treeBlock 640 64 p63_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_15RootAll_704 : treeBlock 704 64 p63_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_15RootAll_768 : treeBlock 768 64 p63_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_15RootAll_832 : treeBlock 832 64 p63_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_15RootAll_896 : treeBlock 896 64 p63_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_15RootAll_960 : treeBlock 960 64 p63_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_15RootAll_m1_0 : treeBlock 0 128 p63_15RootAt = true := @treeBlock_merge 0 64 64 p63_15RootAt p63_15RootAll_0 p63_15RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_15RootAll_m1_128 : treeBlock 128 128 p63_15RootAt = true := @treeBlock_merge 128 64 64 p63_15RootAt p63_15RootAll_128 p63_15RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_15RootAll_m1_256 : treeBlock 256 128 p63_15RootAt = true := @treeBlock_merge 256 64 64 p63_15RootAt p63_15RootAll_256 p63_15RootAll_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_15RootAll_m1_384 : treeBlock 384 128 p63_15RootAt = true := @treeBlock_merge 384 64 64 p63_15RootAt p63_15RootAll_384 p63_15RootAll_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_15RootAll_m1_512 : treeBlock 512 128 p63_15RootAt = true := @treeBlock_merge 512 64 64 p63_15RootAt p63_15RootAll_512 p63_15RootAll_576
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_15RootAll_m1_640 : treeBlock 640 128 p63_15RootAt = true := @treeBlock_merge 640 64 64 p63_15RootAt p63_15RootAll_640 p63_15RootAll_704
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_15RootAll_m1_768 : treeBlock 768 128 p63_15RootAt = true := @treeBlock_merge 768 64 64 p63_15RootAt p63_15RootAll_768 p63_15RootAll_832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_15RootAll_m1_896 : treeBlock 896 128 p63_15RootAt = true := @treeBlock_merge 896 64 64 p63_15RootAt p63_15RootAll_896 p63_15RootAll_960
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_15RootAll_m2_0 : treeBlock 0 256 p63_15RootAt = true := @treeBlock_merge 0 128 128 p63_15RootAt p63_15RootAll_m1_0 p63_15RootAll_m1_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_15RootAll_m2_256 : treeBlock 256 256 p63_15RootAt = true := @treeBlock_merge 256 128 128 p63_15RootAt p63_15RootAll_m1_256 p63_15RootAll_m1_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_15RootAll_m2_512 : treeBlock 512 256 p63_15RootAt = true := @treeBlock_merge 512 128 128 p63_15RootAt p63_15RootAll_m1_512 p63_15RootAll_m1_640
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_15RootAll_m2_768 : treeBlock 768 256 p63_15RootAt = true := @treeBlock_merge 768 128 128 p63_15RootAt p63_15RootAll_m1_768 p63_15RootAll_m1_896
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_15RootAll_m3_0 : treeBlock 0 512 p63_15RootAt = true := @treeBlock_merge 0 256 256 p63_15RootAt p63_15RootAll_m2_0 p63_15RootAll_m2_256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_15RootAll_m3_512 : treeBlock 512 512 p63_15RootAt = true := @treeBlock_merge 512 256 256 p63_15RootAt p63_15RootAll_m2_512 p63_15RootAll_m2_768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_15RootAll_m4_0 : treeBlock 0 1024 p63_15RootAt = true := @treeBlock_merge 0 512 512 p63_15RootAt p63_15RootAll_m3_0 p63_15RootAll_m3_512
theorem p63_15RootAll : treeBlock 0 1024 p63_15RootAt = true := p63_15RootAll_m4_0
theorem p63_15NodeAll : treeBlock 0 0 p63_15Check = true := rfl
theorem p63_15Roots : dagCheckRoots p63_15Mask p63_15Goal none (dagKnownCloses p63_15Goal p63_15Cuts) p63_15Witnesses (dagRef 0 p63_15States p63_15Moves p63_15Links 0) p63_15Stock 11 = true := p63_15RootAll
theorem p63_15Known : Known p63_15Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p47_15Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_15Lower : Lower p63_15Mask p63_15Stock p63_15Goal 12 := by
  apply lowerDag _ _ _ _ p63_15Autos _ _ _ p63_15Known _ p63_15Roots p63_15NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p63_15Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p63_31Mask : Word := 0x7df7df7df
abbrev p63_31Goal : Word := targetWord &&& p63_31Mask
def p63_31Stock := projectDAGStock p63_31Mask sBase [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
def p63_31Fact : Bound := (p63_31Mask,p63_31Stock,13,p63_31Goal)
def p63_31Witnesses := unpackWitnesses p63_31Stock []
def p63_31Cuts : List Bound := [p63_15Fact]
def p63_31Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p63_31Data : Forest := fun _ => (0,0)
def p63_31States := dagTrace p63_31Mask p63_31Stock 12 p63_31Data
def p63_31MoveCert : List (DagMoveRecord 256) := []
def p63_31Moves := dagMoves p63_31MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31Autos : DagMovesOK p63_31Mask p63_31Goal 256 p63_31Moves := dagMovesOfCheck (by decide +kernel)
def p63_31Sample : DagSample := (0,0)
def p63_31Tags : Nat → List DagSignals := fun _ => []
def p63_31Check := dagCheckNode p63_31Mask p63_31Goal none (dagKnownCloses p63_31Goal p63_31Cuts) 0 p63_31States p63_31Moves p63_31Links p63_31Sample p63_31Tags
def p63_31RootAt (token : Nat) : Bool :=
  let s := rootState p63_31Stock 12 token
  !dagAllowedRoot p63_31Witnesses s.2.1 || dagLocal p63_31Mask p63_31Goal none (dagKnownCloses p63_31Goal p63_31Cuts) s ||
  dagRef 0 p63_31States p63_31Moves p63_31Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_0 : treeBlock 0 64 p63_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_64 : treeBlock 64 64 p63_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_128 : treeBlock 128 64 p63_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_192 : treeBlock 192 64 p63_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_256 : treeBlock 256 64 p63_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_320 : treeBlock 320 64 p63_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_384 : treeBlock 384 64 p63_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_448 : treeBlock 448 64 p63_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_512 : treeBlock 512 64 p63_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_576 : treeBlock 576 64 p63_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_640 : treeBlock 640 64 p63_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_704 : treeBlock 704 64 p63_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_768 : treeBlock 768 64 p63_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_832 : treeBlock 832 64 p63_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_896 : treeBlock 896 64 p63_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_960 : treeBlock 960 64 p63_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_1024 : treeBlock 1024 64 p63_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_1088 : treeBlock 1088 64 p63_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_1152 : treeBlock 1152 64 p63_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_1216 : treeBlock 1216 64 p63_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_1280 : treeBlock 1280 64 p63_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_1344 : treeBlock 1344 64 p63_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_1408 : treeBlock 1408 64 p63_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_1472 : treeBlock 1472 64 p63_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_1536 : treeBlock 1536 64 p63_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_1600 : treeBlock 1600 64 p63_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_1664 : treeBlock 1664 64 p63_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_1728 : treeBlock 1728 64 p63_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_1792 : treeBlock 1792 64 p63_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_1856 : treeBlock 1856 64 p63_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_1920 : treeBlock 1920 64 p63_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_1984 : treeBlock 1984 64 p63_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_m1_0 : treeBlock 0 128 p63_31RootAt = true := @treeBlock_merge 0 64 64 p63_31RootAt p63_31RootAll_0 p63_31RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_m1_128 : treeBlock 128 128 p63_31RootAt = true := @treeBlock_merge 128 64 64 p63_31RootAt p63_31RootAll_128 p63_31RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_m1_256 : treeBlock 256 128 p63_31RootAt = true := @treeBlock_merge 256 64 64 p63_31RootAt p63_31RootAll_256 p63_31RootAll_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_m1_384 : treeBlock 384 128 p63_31RootAt = true := @treeBlock_merge 384 64 64 p63_31RootAt p63_31RootAll_384 p63_31RootAll_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_m1_512 : treeBlock 512 128 p63_31RootAt = true := @treeBlock_merge 512 64 64 p63_31RootAt p63_31RootAll_512 p63_31RootAll_576
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_m1_640 : treeBlock 640 128 p63_31RootAt = true := @treeBlock_merge 640 64 64 p63_31RootAt p63_31RootAll_640 p63_31RootAll_704
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_m1_768 : treeBlock 768 128 p63_31RootAt = true := @treeBlock_merge 768 64 64 p63_31RootAt p63_31RootAll_768 p63_31RootAll_832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_m1_896 : treeBlock 896 128 p63_31RootAt = true := @treeBlock_merge 896 64 64 p63_31RootAt p63_31RootAll_896 p63_31RootAll_960
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_m1_1024 : treeBlock 1024 128 p63_31RootAt = true := @treeBlock_merge 1024 64 64 p63_31RootAt p63_31RootAll_1024 p63_31RootAll_1088
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_m1_1152 : treeBlock 1152 128 p63_31RootAt = true := @treeBlock_merge 1152 64 64 p63_31RootAt p63_31RootAll_1152 p63_31RootAll_1216
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_m1_1280 : treeBlock 1280 128 p63_31RootAt = true := @treeBlock_merge 1280 64 64 p63_31RootAt p63_31RootAll_1280 p63_31RootAll_1344
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_m1_1408 : treeBlock 1408 128 p63_31RootAt = true := @treeBlock_merge 1408 64 64 p63_31RootAt p63_31RootAll_1408 p63_31RootAll_1472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_m1_1536 : treeBlock 1536 128 p63_31RootAt = true := @treeBlock_merge 1536 64 64 p63_31RootAt p63_31RootAll_1536 p63_31RootAll_1600
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_m1_1664 : treeBlock 1664 128 p63_31RootAt = true := @treeBlock_merge 1664 64 64 p63_31RootAt p63_31RootAll_1664 p63_31RootAll_1728
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_m1_1792 : treeBlock 1792 128 p63_31RootAt = true := @treeBlock_merge 1792 64 64 p63_31RootAt p63_31RootAll_1792 p63_31RootAll_1856
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_m1_1920 : treeBlock 1920 128 p63_31RootAt = true := @treeBlock_merge 1920 64 64 p63_31RootAt p63_31RootAll_1920 p63_31RootAll_1984
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_m2_0 : treeBlock 0 256 p63_31RootAt = true := @treeBlock_merge 0 128 128 p63_31RootAt p63_31RootAll_m1_0 p63_31RootAll_m1_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_m2_256 : treeBlock 256 256 p63_31RootAt = true := @treeBlock_merge 256 128 128 p63_31RootAt p63_31RootAll_m1_256 p63_31RootAll_m1_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_m2_512 : treeBlock 512 256 p63_31RootAt = true := @treeBlock_merge 512 128 128 p63_31RootAt p63_31RootAll_m1_512 p63_31RootAll_m1_640
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_m2_768 : treeBlock 768 256 p63_31RootAt = true := @treeBlock_merge 768 128 128 p63_31RootAt p63_31RootAll_m1_768 p63_31RootAll_m1_896
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_m2_1024 : treeBlock 1024 256 p63_31RootAt = true := @treeBlock_merge 1024 128 128 p63_31RootAt p63_31RootAll_m1_1024 p63_31RootAll_m1_1152
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_m2_1280 : treeBlock 1280 256 p63_31RootAt = true := @treeBlock_merge 1280 128 128 p63_31RootAt p63_31RootAll_m1_1280 p63_31RootAll_m1_1408
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_m2_1536 : treeBlock 1536 256 p63_31RootAt = true := @treeBlock_merge 1536 128 128 p63_31RootAt p63_31RootAll_m1_1536 p63_31RootAll_m1_1664
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_m2_1792 : treeBlock 1792 256 p63_31RootAt = true := @treeBlock_merge 1792 128 128 p63_31RootAt p63_31RootAll_m1_1792 p63_31RootAll_m1_1920
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_m3_0 : treeBlock 0 512 p63_31RootAt = true := @treeBlock_merge 0 256 256 p63_31RootAt p63_31RootAll_m2_0 p63_31RootAll_m2_256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_m3_512 : treeBlock 512 512 p63_31RootAt = true := @treeBlock_merge 512 256 256 p63_31RootAt p63_31RootAll_m2_512 p63_31RootAll_m2_768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_m3_1024 : treeBlock 1024 512 p63_31RootAt = true := @treeBlock_merge 1024 256 256 p63_31RootAt p63_31RootAll_m2_1024 p63_31RootAll_m2_1280
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_m3_1536 : treeBlock 1536 512 p63_31RootAt = true := @treeBlock_merge 1536 256 256 p63_31RootAt p63_31RootAll_m2_1536 p63_31RootAll_m2_1792
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_m4_0 : treeBlock 0 1024 p63_31RootAt = true := @treeBlock_merge 0 512 512 p63_31RootAt p63_31RootAll_m3_0 p63_31RootAll_m3_512
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_m4_1024 : treeBlock 1024 1024 p63_31RootAt = true := @treeBlock_merge 1024 512 512 p63_31RootAt p63_31RootAll_m3_1024 p63_31RootAll_m3_1536
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31RootAll_m5_0 : treeBlock 0 2048 p63_31RootAt = true := @treeBlock_merge 0 1024 1024 p63_31RootAt p63_31RootAll_m4_0 p63_31RootAll_m4_1024
theorem p63_31RootAll : treeBlock 0 2048 p63_31RootAt = true := p63_31RootAll_m5_0
theorem p63_31NodeAll : treeBlock 0 0 p63_31Check = true := rfl
theorem p63_31Roots : dagCheckRoots p63_31Mask p63_31Goal none (dagKnownCloses p63_31Goal p63_31Cuts) p63_31Witnesses (dagRef 0 p63_31States p63_31Moves p63_31Links 0) p63_31Stock 12 = true := p63_31RootAll
theorem p63_31Known : Known p63_31Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p63_15Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_31Lower : Lower p63_31Mask p63_31Stock p63_31Goal 13 := by
  apply lowerDag _ _ _ _ p63_31Autos _ _ _ p63_31Known _ p63_31Roots p63_31NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p63_31Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def prootMask : Word := 0xfffffffff
abbrev prootGoal : Word := targetWord &&& prootMask
def prootStock := projectDAGStock prootMask sBase [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
def prootFact : Bound := (prootMask,prootStock,14,prootGoal)
def prootWitnesses := unpackWitnesses prootStock []
def prootCuts : List Bound := [p63_31Fact]
def prootLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def prootData : Forest := fun _ => (0,0)
def prootStates := dagTrace prootMask prootStock 13 prootData
def prootMoveCert : List (DagMoveRecord 256) := []
def prootMoves := dagMoves prootMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootAutos : DagMovesOK prootMask prootGoal 256 prootMoves := dagMovesOfCheck (by decide +kernel)
def prootSample : DagSample := (0,0)
def prootTags : Nat → List DagSignals := fun _ => []
def prootCheck := dagCheckNode prootMask prootGoal none (dagKnownCloses prootGoal prootCuts) 0 prootStates prootMoves prootLinks prootSample prootTags
def prootRootAt (token : Nat) : Bool :=
  let s := rootState prootStock 13 token
  !dagAllowedRoot prootWitnesses s.2.1 || dagLocal prootMask prootGoal none (dagKnownCloses prootGoal prootCuts) s ||
  dagRef 0 prootStates prootMoves prootLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_0 : treeBlock 0 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_64 : treeBlock 64 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_128 : treeBlock 128 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_192 : treeBlock 192 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_256 : treeBlock 256 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_320 : treeBlock 320 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_384 : treeBlock 384 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_448 : treeBlock 448 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_512 : treeBlock 512 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_576 : treeBlock 576 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_640 : treeBlock 640 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_704 : treeBlock 704 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_768 : treeBlock 768 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_832 : treeBlock 832 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_896 : treeBlock 896 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_960 : treeBlock 960 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_1024 : treeBlock 1024 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_1088 : treeBlock 1088 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_1152 : treeBlock 1152 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_1216 : treeBlock 1216 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_1280 : treeBlock 1280 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_1344 : treeBlock 1344 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_1408 : treeBlock 1408 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_1472 : treeBlock 1472 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_1536 : treeBlock 1536 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_1600 : treeBlock 1600 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_1664 : treeBlock 1664 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_1728 : treeBlock 1728 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_1792 : treeBlock 1792 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_1856 : treeBlock 1856 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_1920 : treeBlock 1920 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_1984 : treeBlock 1984 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_2048 : treeBlock 2048 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_2112 : treeBlock 2112 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_2176 : treeBlock 2176 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_2240 : treeBlock 2240 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_2304 : treeBlock 2304 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_2368 : treeBlock 2368 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_2432 : treeBlock 2432 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_2496 : treeBlock 2496 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_2560 : treeBlock 2560 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_2624 : treeBlock 2624 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_2688 : treeBlock 2688 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_2752 : treeBlock 2752 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_2816 : treeBlock 2816 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_2880 : treeBlock 2880 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_2944 : treeBlock 2944 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_3008 : treeBlock 3008 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_3072 : treeBlock 3072 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_3136 : treeBlock 3136 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_3200 : treeBlock 3200 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_3264 : treeBlock 3264 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_3328 : treeBlock 3328 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_3392 : treeBlock 3392 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_3456 : treeBlock 3456 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_3520 : treeBlock 3520 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_3584 : treeBlock 3584 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_3648 : treeBlock 3648 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_3712 : treeBlock 3712 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_3776 : treeBlock 3776 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_3840 : treeBlock 3840 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_3904 : treeBlock 3904 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_3968 : treeBlock 3968 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_4032 : treeBlock 4032 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m1_0 : treeBlock 0 128 prootRootAt = true := @treeBlock_merge 0 64 64 prootRootAt prootRootAll_0 prootRootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m1_128 : treeBlock 128 128 prootRootAt = true := @treeBlock_merge 128 64 64 prootRootAt prootRootAll_128 prootRootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m1_256 : treeBlock 256 128 prootRootAt = true := @treeBlock_merge 256 64 64 prootRootAt prootRootAll_256 prootRootAll_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m1_384 : treeBlock 384 128 prootRootAt = true := @treeBlock_merge 384 64 64 prootRootAt prootRootAll_384 prootRootAll_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m1_512 : treeBlock 512 128 prootRootAt = true := @treeBlock_merge 512 64 64 prootRootAt prootRootAll_512 prootRootAll_576
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m1_640 : treeBlock 640 128 prootRootAt = true := @treeBlock_merge 640 64 64 prootRootAt prootRootAll_640 prootRootAll_704
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m1_768 : treeBlock 768 128 prootRootAt = true := @treeBlock_merge 768 64 64 prootRootAt prootRootAll_768 prootRootAll_832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m1_896 : treeBlock 896 128 prootRootAt = true := @treeBlock_merge 896 64 64 prootRootAt prootRootAll_896 prootRootAll_960
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m1_1024 : treeBlock 1024 128 prootRootAt = true := @treeBlock_merge 1024 64 64 prootRootAt prootRootAll_1024 prootRootAll_1088
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m1_1152 : treeBlock 1152 128 prootRootAt = true := @treeBlock_merge 1152 64 64 prootRootAt prootRootAll_1152 prootRootAll_1216
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m1_1280 : treeBlock 1280 128 prootRootAt = true := @treeBlock_merge 1280 64 64 prootRootAt prootRootAll_1280 prootRootAll_1344
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m1_1408 : treeBlock 1408 128 prootRootAt = true := @treeBlock_merge 1408 64 64 prootRootAt prootRootAll_1408 prootRootAll_1472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m1_1536 : treeBlock 1536 128 prootRootAt = true := @treeBlock_merge 1536 64 64 prootRootAt prootRootAll_1536 prootRootAll_1600
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m1_1664 : treeBlock 1664 128 prootRootAt = true := @treeBlock_merge 1664 64 64 prootRootAt prootRootAll_1664 prootRootAll_1728
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m1_1792 : treeBlock 1792 128 prootRootAt = true := @treeBlock_merge 1792 64 64 prootRootAt prootRootAll_1792 prootRootAll_1856
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m1_1920 : treeBlock 1920 128 prootRootAt = true := @treeBlock_merge 1920 64 64 prootRootAt prootRootAll_1920 prootRootAll_1984
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m1_2048 : treeBlock 2048 128 prootRootAt = true := @treeBlock_merge 2048 64 64 prootRootAt prootRootAll_2048 prootRootAll_2112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m1_2176 : treeBlock 2176 128 prootRootAt = true := @treeBlock_merge 2176 64 64 prootRootAt prootRootAll_2176 prootRootAll_2240
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m1_2304 : treeBlock 2304 128 prootRootAt = true := @treeBlock_merge 2304 64 64 prootRootAt prootRootAll_2304 prootRootAll_2368
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m1_2432 : treeBlock 2432 128 prootRootAt = true := @treeBlock_merge 2432 64 64 prootRootAt prootRootAll_2432 prootRootAll_2496
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m1_2560 : treeBlock 2560 128 prootRootAt = true := @treeBlock_merge 2560 64 64 prootRootAt prootRootAll_2560 prootRootAll_2624
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m1_2688 : treeBlock 2688 128 prootRootAt = true := @treeBlock_merge 2688 64 64 prootRootAt prootRootAll_2688 prootRootAll_2752
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m1_2816 : treeBlock 2816 128 prootRootAt = true := @treeBlock_merge 2816 64 64 prootRootAt prootRootAll_2816 prootRootAll_2880
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m1_2944 : treeBlock 2944 128 prootRootAt = true := @treeBlock_merge 2944 64 64 prootRootAt prootRootAll_2944 prootRootAll_3008
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m1_3072 : treeBlock 3072 128 prootRootAt = true := @treeBlock_merge 3072 64 64 prootRootAt prootRootAll_3072 prootRootAll_3136
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m1_3200 : treeBlock 3200 128 prootRootAt = true := @treeBlock_merge 3200 64 64 prootRootAt prootRootAll_3200 prootRootAll_3264
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m1_3328 : treeBlock 3328 128 prootRootAt = true := @treeBlock_merge 3328 64 64 prootRootAt prootRootAll_3328 prootRootAll_3392
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m1_3456 : treeBlock 3456 128 prootRootAt = true := @treeBlock_merge 3456 64 64 prootRootAt prootRootAll_3456 prootRootAll_3520
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m1_3584 : treeBlock 3584 128 prootRootAt = true := @treeBlock_merge 3584 64 64 prootRootAt prootRootAll_3584 prootRootAll_3648
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m1_3712 : treeBlock 3712 128 prootRootAt = true := @treeBlock_merge 3712 64 64 prootRootAt prootRootAll_3712 prootRootAll_3776
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m1_3840 : treeBlock 3840 128 prootRootAt = true := @treeBlock_merge 3840 64 64 prootRootAt prootRootAll_3840 prootRootAll_3904
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m1_3968 : treeBlock 3968 128 prootRootAt = true := @treeBlock_merge 3968 64 64 prootRootAt prootRootAll_3968 prootRootAll_4032
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m2_0 : treeBlock 0 256 prootRootAt = true := @treeBlock_merge 0 128 128 prootRootAt prootRootAll_m1_0 prootRootAll_m1_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m2_256 : treeBlock 256 256 prootRootAt = true := @treeBlock_merge 256 128 128 prootRootAt prootRootAll_m1_256 prootRootAll_m1_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m2_512 : treeBlock 512 256 prootRootAt = true := @treeBlock_merge 512 128 128 prootRootAt prootRootAll_m1_512 prootRootAll_m1_640
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m2_768 : treeBlock 768 256 prootRootAt = true := @treeBlock_merge 768 128 128 prootRootAt prootRootAll_m1_768 prootRootAll_m1_896
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m2_1024 : treeBlock 1024 256 prootRootAt = true := @treeBlock_merge 1024 128 128 prootRootAt prootRootAll_m1_1024 prootRootAll_m1_1152
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m2_1280 : treeBlock 1280 256 prootRootAt = true := @treeBlock_merge 1280 128 128 prootRootAt prootRootAll_m1_1280 prootRootAll_m1_1408
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m2_1536 : treeBlock 1536 256 prootRootAt = true := @treeBlock_merge 1536 128 128 prootRootAt prootRootAll_m1_1536 prootRootAll_m1_1664
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m2_1792 : treeBlock 1792 256 prootRootAt = true := @treeBlock_merge 1792 128 128 prootRootAt prootRootAll_m1_1792 prootRootAll_m1_1920
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m2_2048 : treeBlock 2048 256 prootRootAt = true := @treeBlock_merge 2048 128 128 prootRootAt prootRootAll_m1_2048 prootRootAll_m1_2176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m2_2304 : treeBlock 2304 256 prootRootAt = true := @treeBlock_merge 2304 128 128 prootRootAt prootRootAll_m1_2304 prootRootAll_m1_2432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m2_2560 : treeBlock 2560 256 prootRootAt = true := @treeBlock_merge 2560 128 128 prootRootAt prootRootAll_m1_2560 prootRootAll_m1_2688
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m2_2816 : treeBlock 2816 256 prootRootAt = true := @treeBlock_merge 2816 128 128 prootRootAt prootRootAll_m1_2816 prootRootAll_m1_2944
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m2_3072 : treeBlock 3072 256 prootRootAt = true := @treeBlock_merge 3072 128 128 prootRootAt prootRootAll_m1_3072 prootRootAll_m1_3200
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m2_3328 : treeBlock 3328 256 prootRootAt = true := @treeBlock_merge 3328 128 128 prootRootAt prootRootAll_m1_3328 prootRootAll_m1_3456
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m2_3584 : treeBlock 3584 256 prootRootAt = true := @treeBlock_merge 3584 128 128 prootRootAt prootRootAll_m1_3584 prootRootAll_m1_3712
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m2_3840 : treeBlock 3840 256 prootRootAt = true := @treeBlock_merge 3840 128 128 prootRootAt prootRootAll_m1_3840 prootRootAll_m1_3968
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m3_0 : treeBlock 0 512 prootRootAt = true := @treeBlock_merge 0 256 256 prootRootAt prootRootAll_m2_0 prootRootAll_m2_256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m3_512 : treeBlock 512 512 prootRootAt = true := @treeBlock_merge 512 256 256 prootRootAt prootRootAll_m2_512 prootRootAll_m2_768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m3_1024 : treeBlock 1024 512 prootRootAt = true := @treeBlock_merge 1024 256 256 prootRootAt prootRootAll_m2_1024 prootRootAll_m2_1280
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m3_1536 : treeBlock 1536 512 prootRootAt = true := @treeBlock_merge 1536 256 256 prootRootAt prootRootAll_m2_1536 prootRootAll_m2_1792
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m3_2048 : treeBlock 2048 512 prootRootAt = true := @treeBlock_merge 2048 256 256 prootRootAt prootRootAll_m2_2048 prootRootAll_m2_2304
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m3_2560 : treeBlock 2560 512 prootRootAt = true := @treeBlock_merge 2560 256 256 prootRootAt prootRootAll_m2_2560 prootRootAll_m2_2816
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m3_3072 : treeBlock 3072 512 prootRootAt = true := @treeBlock_merge 3072 256 256 prootRootAt prootRootAll_m2_3072 prootRootAll_m2_3328
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m3_3584 : treeBlock 3584 512 prootRootAt = true := @treeBlock_merge 3584 256 256 prootRootAt prootRootAll_m2_3584 prootRootAll_m2_3840
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m4_0 : treeBlock 0 1024 prootRootAt = true := @treeBlock_merge 0 512 512 prootRootAt prootRootAll_m3_0 prootRootAll_m3_512
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m4_1024 : treeBlock 1024 1024 prootRootAt = true := @treeBlock_merge 1024 512 512 prootRootAt prootRootAll_m3_1024 prootRootAll_m3_1536
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m4_2048 : treeBlock 2048 1024 prootRootAt = true := @treeBlock_merge 2048 512 512 prootRootAt prootRootAll_m3_2048 prootRootAll_m3_2560
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m4_3072 : treeBlock 3072 1024 prootRootAt = true := @treeBlock_merge 3072 512 512 prootRootAt prootRootAll_m3_3072 prootRootAll_m3_3584
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m5_0 : treeBlock 0 2048 prootRootAt = true := @treeBlock_merge 0 1024 1024 prootRootAt prootRootAll_m4_0 prootRootAll_m4_1024
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m5_2048 : treeBlock 2048 2048 prootRootAt = true := @treeBlock_merge 2048 1024 1024 prootRootAt prootRootAll_m4_2048 prootRootAll_m4_3072
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m6_0 : treeBlock 0 4096 prootRootAt = true := @treeBlock_merge 0 2048 2048 prootRootAt prootRootAll_m5_0 prootRootAll_m5_2048
theorem prootRootAll : treeBlock 0 4096 prootRootAt = true := prootRootAll_m6_0
theorem prootNodeAll : treeBlock 0 0 prootCheck = true := rfl
theorem prootRoots : dagCheckRoots prootMask prootGoal none (dagKnownCloses prootGoal prootCuts) prootWitnesses (dagRef 0 prootStates prootMoves prootLinks 0) prootStock 13 = true := prootRootAll
theorem prootKnown : Known prootCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p63_31Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootLower : Lower prootMask prootStock prootGoal 14 := by
  apply lowerDag _ _ _ _ prootAutos _ _ _ prootKnown _ prootRoots prootNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [prootCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

theorem promLower (raw : List (BitVec 36)) (goal : BitVec 36) (min : Nat) (A : Fin 6 → Fin 6 → Bool)
    (hRaw : ∀ u v : Fin 6, raw.map (fun w => w.getLsbD (6 * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ u v : Fin 6, goal.getLsbD (6 * u.val + v.val) = A u v)
    (claim : Lower (fullMask 36) (raw.map BitVec.toNat) goal.toNat min)
    (C : PEqualNP.CircuitLowerBounds.Circuit) (hfan : PEqualNP.MetaComplexity.FanInTwo C) (hm : PEqualNP.MetaComplexity.Monotone2 C)
    (hrep : PEqualNP.Represents.Represents A C) : min ≤ C.size := by
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates hm
  let eb := C.gates.foldl hcsStep raw
  have same : eb.getD C.output 0 = goal := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let u : Fin 6 := ⟨j / 6, by omega⟩
    let v : Fin 6 := ⟨j % 6, by omega⟩
    have e : 6 * u.val + v.val = j := by
      show 6 * (j / 6) + j % 6 = j
      omega
    have hbank := hRaw u v
    rw [e] at hbank
    have hfg := hGoal u v
    rw [e] at hfg
    have hbits := hcsFoldBits raw ⟨j, hj⟩ C.gates hfan
    have hevj : (C.wires (PEqualNP.Represents.oneEach u v)).getD C.output false = A u v := hrep u v
    change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
      (PEqualNP.Represents.oneEach u v)).getD C.output false = A u v at hevj
    rw [← hbank, ← hbits] at hevj
    rw [hfg, ← hevj, ← hcsGetDBit]
  have av : AvailableWord (fullMask 36) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length = C.size := rfl
  omega

open PEqualNP.CircuitLowerBounds

def exampleCircuit : Circuit := ⟨[⟨.or, [0, 5]⟩, ⟨.or, [0, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [1, 14]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [16, 9]⟩, ⟨.or, [13, 14]⟩, ⟨.or, [13, 11]⟩, ⟨.and, [15, 19]⟩, ⟨.and, [8, 12]⟩, ⟨.or, [20, 21]⟩, ⟨.or, [17, 10]⟩, ⟨.and, [18, 23]⟩, ⟨.or, [24, 22]⟩], 25⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exactLower (C : PEqualNP.CircuitLowerBounds.Circuit) (hf : PEqualNP.MetaComplexity.Monotone2 C)
    (hr : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4346320990 (6 * i.val + j.val)) C) : 14 ≤ C.size := by
  let raw : List (BitVec 36) := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820]
  let target : BitVec 36 := 0x1030f985e
  have lower : Lower (fullMask 36) (raw.map BitVec.toNat) target.toNat 14 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) prootLower
  have hf2 : PEqualNP.MetaComplexity.FanInTwo C := by
    intro g hg
    have h := hf g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
    exact ⟨by tauto, h.2⟩
  exact promLower raw target 14 _ (by decide +kernel) (by decide +kernel) lower C hf2 hf hr

end PEqualNP.Outside.V_meta_124182__k14

open PEqualNP.Outside.V_meta_124182__k14 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124182__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4346320990 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 4346320990 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨exampleCircuit, ?_, ?_, ?_, ?_⟩, fun C hf _ hr => exactLower C hf hr⟩
  · simp [exampleCircuit, PEqualNP.MetaComplexity.Monotone2]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
