import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.V_meta_124396__k14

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
def targetWord : Word := 0x2cf875e4f

def p7_28Mask : Word := 0x1c71c
abbrev p7_28Goal : Word := targetWord &&& p7_28Mask
def p7_28Stock := projectDAGStock p7_28Mask sBase [0, 1, 2, 8, 9, 10]
def p7_28Fact : Bound := (p7_28Mask,p7_28Stock,7,p7_28Goal)
def p7_28Witnesses := unpackWitnesses p7_28Stock []
def p7_28Cuts : List Bound := []
def p7_28Links : DagLinks := dagLookupLinks 0x22044088110220440881102204408810c610c11802f4de0bb1742e45b1b51682cc590b11602b4d60ab1506989211e6384688a31222042980c801 0x98042802894042331ca004a1011780427028840a260287c0a2501e8c075e01c9007246288cca2393480071f0288807a101d780722634864d2062a7d8a5e62858c71d03454ca0e03470c79731d50c71b02a680a59028618d0c0405e4d0b040598a95629518a12036400d4a0344d8d120284650103343d8d8e635358d0c02a2c0a4a028258d886351d8d0632a14ca443280c108204104100003f 11 4 12 6 0 5
def p7_28Data : Forest := fun i => decodeNode 5 17 0x25a028c8145c07aac5139348b1a364d18c54b6295b142c0d1463c802a4014a00a10c6879343315158a4ac50563420141250066683636131a898d0405420291014098d82c6a1634099504ca426501042082084100207e0 i
def p7_28States := dagTrace p7_28Mask p7_28Stock 6 p7_28Data
def p7_28MoveCert : List (DagMoveRecord 256) := []
def p7_28Moves := dagMoves p7_28MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_28Autos : DagMovesOK p7_28Mask p7_28Goal 256 p7_28Moves := dagMovesOfCheck (by decide +kernel)
def p7_28Sample : DagSample := (0x2040100a078380803078241002040241e0302008080a07840100e,12)
def p7_28Tags := dagTraceTags p7_28Mask 12 (dagTagBases p7_28Stock 0xc061b0249a034a4158 0x90c29246129246190c 12) 6 p7_28Data
def p7_28Check := dagCheckNode p7_28Mask p7_28Goal none (dagKnownCloses p7_28Goal p7_28Cuts) 41 p7_28States p7_28Moves p7_28Links p7_28Sample p7_28Tags
def p7_28RootAt (token : Nat) : Bool :=
  let s := rootState p7_28Stock 6 token
  !dagAllowedRoot p7_28Witnesses s.2.1 || dagLocal p7_28Mask p7_28Goal none (dagKnownCloses p7_28Goal p7_28Cuts) s ||
  dagRef 41 p7_28States p7_28Moves p7_28Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_28RootAll_0 : treeBlock 0 64 p7_28RootAt = true := by decide +kernel
theorem p7_28RootAll : treeBlock 0 64 p7_28RootAt = true := p7_28RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_28NodeAll_0 : treeBlock 0 16 p7_28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_28NodeAll_16 : treeBlock 16 16 p7_28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_28NodeAll_32 : treeBlock 32 9 p7_28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_28NodeAll_m1_0 : treeBlock 0 32 p7_28Check = true := @treeBlock_merge 0 16 16 p7_28Check p7_28NodeAll_0 p7_28NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_28NodeAll_m2_0 : treeBlock 0 41 p7_28Check = true := @treeBlock_merge 0 32 9 p7_28Check p7_28NodeAll_m1_0 p7_28NodeAll_32
theorem p7_28NodeAll : treeBlock 0 41 p7_28Check = true := p7_28NodeAll_m2_0
theorem p7_28Roots : dagCheckRoots p7_28Mask p7_28Goal none (dagKnownCloses p7_28Goal p7_28Cuts) p7_28Witnesses (dagRef 41 p7_28States p7_28Moves p7_28Links 0) p7_28Stock 6 = true := p7_28RootAll
theorem p7_28Known : Known p7_28Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_28Lower : Lower p7_28Mask p7_28Stock p7_28Goal 7 := by
  apply lowerDag _ _ _ _ p7_28Autos _ _ _ p7_28Known _ p7_28Roots p7_28NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p7_60Mask : Word := 0x3cf3c
abbrev p7_60Goal : Word := targetWord &&& p7_60Mask
def p7_60Stock := projectDAGStock p7_60Mask sBase [0, 1, 2, 8, 9, 10, 11]
def p7_60Fact : Bound := (p7_60Mask,p7_60Stock,8,p7_60Goal)
def p7_60Witnesses := unpackWitnesses p7_60Stock []
def p7_60Cuts : List Bound := [p7_28Fact]
def p7_60Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p7_60Data : Forest := fun _ => (0,0)
def p7_60States := dagTrace p7_60Mask p7_60Stock 7 p7_60Data
def p7_60MoveCert : List (DagMoveRecord 256) := []
def p7_60Moves := dagMoves p7_60MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_60Autos : DagMovesOK p7_60Mask p7_60Goal 256 p7_60Moves := dagMovesOfCheck (by decide +kernel)
def p7_60Sample : DagSample := (0,0)
def p7_60Tags : Nat → List DagSignals := fun _ => []
def p7_60Check := dagCheckNode p7_60Mask p7_60Goal none (dagKnownCloses p7_60Goal p7_60Cuts) 0 p7_60States p7_60Moves p7_60Links p7_60Sample p7_60Tags
def p7_60RootAt (token : Nat) : Bool :=
  let s := rootState p7_60Stock 7 token
  !dagAllowedRoot p7_60Witnesses s.2.1 || dagLocal p7_60Mask p7_60Goal none (dagKnownCloses p7_60Goal p7_60Cuts) s ||
  dagRef 0 p7_60States p7_60Moves p7_60Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_60RootAll_0 : treeBlock 0 64 p7_60RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_60RootAll_64 : treeBlock 64 64 p7_60RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_60RootAll_m1_0 : treeBlock 0 128 p7_60RootAt = true := @treeBlock_merge 0 64 64 p7_60RootAt p7_60RootAll_0 p7_60RootAll_64
theorem p7_60RootAll : treeBlock 0 128 p7_60RootAt = true := p7_60RootAll_m1_0
theorem p7_60NodeAll : treeBlock 0 0 p7_60Check = true := rfl
theorem p7_60Roots : dagCheckRoots p7_60Mask p7_60Goal none (dagKnownCloses p7_60Goal p7_60Cuts) p7_60Witnesses (dagRef 0 p7_60States p7_60Moves p7_60Links 0) p7_60Stock 7 = true := p7_60RootAll
theorem p7_60Known : Known p7_60Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p7_28Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_60Lower : Lower p7_60Mask p7_60Stock p7_60Goal 8 := by
  apply lowerDag _ _ _ _ p7_60Autos _ _ _ p7_60Known _ p7_60Roots p7_60NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p7_60Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p11_44Mask : Word := 0xb00b2c
abbrev p11_44Goal : Word := targetWord &&& p11_44Mask
def p11_44Stock := projectDAGStock p11_44Mask sBase [0, 1, 3, 8, 9, 11]
def p11_44Fact : Bound := (p11_44Mask,p11_44Stock,7,p11_44Goal)
def p11_44Witnesses := unpackWitnesses p11_44Stock []
def p11_44Cuts : List Bound := []
def p11_44Links : DagLinks := dagLookupLinks 0xc5062831418a0c5062831418a0c40e187083840c0160030017e1be0de0af01780bc05e02f01780bc05e02f01742b90dc06dc36e0b705b82d456a0b505a82cc5641b10d806bc35c1ad0d606a85502a6151128053a39b14d826832e3960ca86503280940488e4031e18c1c586245101870c28a0c506083041060430208103f89f06f61781bb85d82e636f23705ac6d03661318d7c8ba25b12c89548a054c2250910c8424011d94e446a42f315909c84641668894060001 0x6a010da051b40a3618e6e01cd4039b4073518e6d01cd8651ac043500e69028d2651a8ca3480868028ce021a18a341946801cd06519c0733b1463628be639980a2f19a65028bc669900a3331465328c805174042b81463018c26695cc72e00863030ac03920062b1954831a9c02380042a80e61028c4c4b84ca6c814e00289c0517d8a2f1945d034b80516a4c2d8145a31cb20516a4c2c01459334b0021318c2401257934a8651518d2bb144d01caac51598aa418cce01d9e039558a2a314d33259405348cd289944c028a00213d8a2749a4a32892051358aa618ccb01d94c692407241944503486039224d2301a4702884021158a2301a45634880510d8a2101a3c93468c5084102080c409347ec68f8cd1718e3d04068c80f18a1698e3b0346ac507c0d1d31b2f31d72054e00a5b8141501960638d80d1ab141c03468c6aa8cd598153202962050c18a0c8202f93454c50a4ca0c0202e6325ac54b0c75281b220352e068af0f153202931c50068698f13b1a266284a050925011c9a2233428060864d9031b1f6353cc68758a8e3149b6282864a68c64c815180292e05058074ac9a1434026068480a0880e109361ec7c398d86b1a8c63416c54298a44b140832a0e65218ca0298e84042060820810008128003f 13 5 12 7 0 6
def p11_44Data : Forest := fun i => decodeNode 7 19 0x398c072f19454010a86513404269944562886c50f8ca1f0143e03076c4ac8ca59014316285e650bc0d178142e0285b260a8cd148082962842c547d8a0eb149c325386686cca0d8081b62835268658a8c18c9801d30c685c070bc9a150282a068518d098141362824068480608c9a10634206684010083140f0341ec6c340a868148d0281a068318a05b1a8a02a14052280a053140993410c641d8a8398e87c3c0cc8018c70301a066340ac50140a02ca00493408668124d81b1b0363506c680d8a81b1483628066320c0a81814830280603a0e4d011a0020340405008070149b0163e02c6c058d40b1a0162a02c52058a00995013290265004c740821010410208004094081f80 i
def p11_44States := dagTrace p11_44Mask p11_44Stock 6 p11_44Data
def p11_44MoveCert : List (DagMoveRecord 256) := []
def p11_44Moves := dagMoves p11_44MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_44Autos : DagMovesOK p11_44Mask p11_44Goal 256 p11_44Moves := dagMovesOfCheck (by decide +kernel)
def p11_44Sample : DagSample := (0x28090a85c0a020282c2a03040080a17040240a030a824100b,11)
def p11_44Tags := dagTraceTags p11_44Mask 11 (dagTagBases p11_44Stock 0x148c4e24084245964 0xca24285390814994 11) 6 p11_44Data
def p11_44Check := dagCheckNode p11_44Mask p11_44Goal none (dagKnownCloses p11_44Goal p11_44Cuts) 111 p11_44States p11_44Moves p11_44Links p11_44Sample p11_44Tags
def p11_44RootAt (token : Nat) : Bool :=
  let s := rootState p11_44Stock 6 token
  !dagAllowedRoot p11_44Witnesses s.2.1 || dagLocal p11_44Mask p11_44Goal none (dagKnownCloses p11_44Goal p11_44Cuts) s ||
  dagRef 111 p11_44States p11_44Moves p11_44Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_44RootAll_0 : treeBlock 0 64 p11_44RootAt = true := by decide +kernel
theorem p11_44RootAll : treeBlock 0 64 p11_44RootAt = true := p11_44RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_44NodeAll_0 : treeBlock 0 16 p11_44Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_44NodeAll_16 : treeBlock 16 16 p11_44Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_44NodeAll_32 : treeBlock 32 16 p11_44Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_44NodeAll_48 : treeBlock 48 16 p11_44Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_44NodeAll_64 : treeBlock 64 16 p11_44Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_44NodeAll_80 : treeBlock 80 16 p11_44Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_44NodeAll_96 : treeBlock 96 15 p11_44Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_44NodeAll_m1_0 : treeBlock 0 32 p11_44Check = true := @treeBlock_merge 0 16 16 p11_44Check p11_44NodeAll_0 p11_44NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_44NodeAll_m1_32 : treeBlock 32 32 p11_44Check = true := @treeBlock_merge 32 16 16 p11_44Check p11_44NodeAll_32 p11_44NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_44NodeAll_m1_64 : treeBlock 64 32 p11_44Check = true := @treeBlock_merge 64 16 16 p11_44Check p11_44NodeAll_64 p11_44NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_44NodeAll_m2_0 : treeBlock 0 64 p11_44Check = true := @treeBlock_merge 0 32 32 p11_44Check p11_44NodeAll_m1_0 p11_44NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_44NodeAll_m2_64 : treeBlock 64 47 p11_44Check = true := @treeBlock_merge 64 32 15 p11_44Check p11_44NodeAll_m1_64 p11_44NodeAll_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_44NodeAll_m3_0 : treeBlock 0 111 p11_44Check = true := @treeBlock_merge 0 64 47 p11_44Check p11_44NodeAll_m2_0 p11_44NodeAll_m2_64
theorem p11_44NodeAll : treeBlock 0 111 p11_44Check = true := p11_44NodeAll_m3_0
theorem p11_44Roots : dagCheckRoots p11_44Mask p11_44Goal none (dagKnownCloses p11_44Goal p11_44Cuts) p11_44Witnesses (dagRef 111 p11_44States p11_44Moves p11_44Links 0) p11_44Stock 6 = true := p11_44RootAll
theorem p11_44Known : Known p11_44Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_44Lower : Lower p11_44Mask p11_44Stock p11_44Goal 7 := by
  apply lowerDag _ _ _ _ p11_44Autos _ _ _ p11_44Known _ p11_44Roots p11_44NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p11_60Mask : Word := 0xf00f3c
abbrev p11_60Goal : Word := targetWord &&& p11_60Mask
def p11_60Stock := projectDAGStock p11_60Mask sBase [0, 1, 3, 8, 9, 10, 11]
def p11_60Fact : Bound := (p11_60Mask,p11_60Stock,8,p11_60Goal)
def p11_60Witnesses := unpackWitnesses p11_60Stock []
def p11_60Cuts : List Bound := [p11_44Fact]
def p11_60Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p11_60Data : Forest := fun _ => (0,0)
def p11_60States := dagTrace p11_60Mask p11_60Stock 7 p11_60Data
def p11_60MoveCert : List (DagMoveRecord 256) := []
def p11_60Moves := dagMoves p11_60MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_60Autos : DagMovesOK p11_60Mask p11_60Goal 256 p11_60Moves := dagMovesOfCheck (by decide +kernel)
def p11_60Sample : DagSample := (0,0)
def p11_60Tags : Nat → List DagSignals := fun _ => []
def p11_60Check := dagCheckNode p11_60Mask p11_60Goal none (dagKnownCloses p11_60Goal p11_60Cuts) 0 p11_60States p11_60Moves p11_60Links p11_60Sample p11_60Tags
def p11_60RootAt (token : Nat) : Bool :=
  let s := rootState p11_60Stock 7 token
  !dagAllowedRoot p11_60Witnesses s.2.1 || dagLocal p11_60Mask p11_60Goal none (dagKnownCloses p11_60Goal p11_60Cuts) s ||
  dagRef 0 p11_60States p11_60Moves p11_60Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_60RootAll_0 : treeBlock 0 64 p11_60RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_60RootAll_64 : treeBlock 64 64 p11_60RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_60RootAll_m1_0 : treeBlock 0 128 p11_60RootAt = true := @treeBlock_merge 0 64 64 p11_60RootAt p11_60RootAll_0 p11_60RootAll_64
theorem p11_60RootAll : treeBlock 0 128 p11_60RootAt = true := p11_60RootAll_m1_0
theorem p11_60NodeAll : treeBlock 0 0 p11_60Check = true := rfl
theorem p11_60Roots : dagCheckRoots p11_60Mask p11_60Goal none (dagKnownCloses p11_60Goal p11_60Cuts) p11_60Witnesses (dagRef 0 p11_60States p11_60Moves p11_60Links 0) p11_60Stock 7 = true := p11_60RootAll
theorem p11_60Known : Known p11_60Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p11_44Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_60Lower : Lower p11_60Mask p11_60Stock p11_60Goal 8 := by
  apply lowerDag _ _ _ _ p11_60Autos _ _ _ p11_60Known _ p11_60Roots p11_60NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p11_60Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p13_44Mask : Word := 0xb2c02c
abbrev p13_44Goal : Word := targetWord &&& p13_44Mask
def p13_44Stock := projectDAGStock p13_44Mask sBase [0, 2, 3, 8, 9, 11]
def p13_44Fact : Bound := (p13_44Mask,p13_44Stock,7,p13_44Goal)
def p13_44Witnesses := unpackWitnesses p13_44Stock []
def p13_44Cuts : List Bound := []
def p13_44Links : DagLinks := dagLookupLinks 0x19c0ce067033819c0ce067033819a1cc0e587245920c7163831c18e0c7063831838a1c3161830c1860c3061830c1822c106083041820c00df86f837c0be05f02f05780bc05e02e85721b80db86d836a1b40d986c455e2ad1550e9894a1a40d202901423a00cf0a743343990cb8a5c12c1931c9064431e28c1c586245101870c28a0c506083041060810218103f89f82fa17a1bb8dd82e636f23705ac6d03661318d7c8ba25b12c89548a054e126091ca8644111d98e446a42f315909c84641668894060001 0x3b01473010ec651d8c73980e7531cee039cc073b00e7331cec039d4ca3a00872028e6039c98a3999472010e2051c00438b1471328e2039c4ca3800e70628cec518ccd378146431cdc0518d8d3681463628c8651b00d37b146e328da051b007358146b01cd4c4ba4ca6e814e9028b20519c063401469634b2639a0072c00e67030ae03930062b9954c31aa4023980a2901460930ca051918a3199462034c2051824c2f8145e328ba0517a4c2e0145d634b8039418c2601259934b46514c0a2c3145a629b664b380a6d49a59628a2051618a2bb154c319a403b58cd2a99450034a80214d8d2949a4e3289a051458aa818ccf01d9d269340a26194490348e039324d2501a4b0288c021258a2501a49634900511d8a2301a3993474c5084102280c4493486c6908cd20994400407e650f80d1b3141f03474c6aa8cd5e8153c02976050ea501cb14383286e068d98a0e01a356366063ad00a99814b20282a032c58d0c8203093454c50bcca0c0202e6325ac54b0c75281b220352e068af0f154a02932850068698f13b1a266284a068925011c9a2234028078864d5031b1f6353cc68758a8e3149b6282866268c64c81b180352e06858074ac9a1434026068480a0880e109351ec7c398d86b1a8c63416c54298a44b14083360e66a18cd0298e84042060820810008188003f 13 5 12 7 0 6
def p13_44Data : Forest := fun i => decodeNode 7 19 0x1cd60398cca2e0085c328a202144ca24b144762882651040a2080e4101c7ec4af18d1c00e380306c050c80a183142f3285e068bc0a174982d0285b260a98d1480e293253f268798a0f3141d62a386686cca0d8081b63435268658a8c18c9801d312685c0a0bc9a150282a068518d098141362824068480608c9a106342066840ca08020103281e0683c0a868148d0281b280318a061940c03418c502d8d850150a02914050298d04c9a0832810c641d8a8398e87c3c0d28018ca0301a066340ac50140d02ca00493408680124d41b1b0363506c680d8a81b1483628066320c0d8181a830340603a0e4d011a0020340405008070149a8163e02c6c058d40b1a0162a02c52058a0099b013350266804c7408210104102080040c4081f80 i
def p13_44States := dagTrace p13_44Mask p13_44Stock 6 p13_44Data
def p13_44MoveCert : List (DagMoveRecord 256) := []
def p13_44Moves := dagMoves p13_44MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_44Autos : DagMovesOK p13_44Mask p13_44Goal 256 p13_44Moves := dagMovesOfCheck (by decide +kernel)
def p13_44Sample : DagSample := (0x2a0e0a05c0a030284428020780c1e0e0285c0a0207844280e,11)
def p13_44Tags := dagTraceTags p13_44Mask 11 (dagTagBases p13_44Stock 0x1451208aa82249964 0xc64324839041918c 11) 6 p13_44Data
def p13_44Check := dagCheckNode p13_44Mask p13_44Goal none (dagKnownCloses p13_44Goal p13_44Cuts) 120 p13_44States p13_44Moves p13_44Links p13_44Sample p13_44Tags
def p13_44RootAt (token : Nat) : Bool :=
  let s := rootState p13_44Stock 6 token
  !dagAllowedRoot p13_44Witnesses s.2.1 || dagLocal p13_44Mask p13_44Goal none (dagKnownCloses p13_44Goal p13_44Cuts) s ||
  dagRef 120 p13_44States p13_44Moves p13_44Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_44RootAll_0 : treeBlock 0 64 p13_44RootAt = true := by decide +kernel
theorem p13_44RootAll : treeBlock 0 64 p13_44RootAt = true := p13_44RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_44NodeAll_0 : treeBlock 0 16 p13_44Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_44NodeAll_16 : treeBlock 16 16 p13_44Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_44NodeAll_32 : treeBlock 32 16 p13_44Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_44NodeAll_48 : treeBlock 48 16 p13_44Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_44NodeAll_64 : treeBlock 64 16 p13_44Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_44NodeAll_80 : treeBlock 80 16 p13_44Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_44NodeAll_96 : treeBlock 96 16 p13_44Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_44NodeAll_112 : treeBlock 112 8 p13_44Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_44NodeAll_m1_0 : treeBlock 0 32 p13_44Check = true := @treeBlock_merge 0 16 16 p13_44Check p13_44NodeAll_0 p13_44NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_44NodeAll_m1_32 : treeBlock 32 32 p13_44Check = true := @treeBlock_merge 32 16 16 p13_44Check p13_44NodeAll_32 p13_44NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_44NodeAll_m1_64 : treeBlock 64 32 p13_44Check = true := @treeBlock_merge 64 16 16 p13_44Check p13_44NodeAll_64 p13_44NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_44NodeAll_m1_96 : treeBlock 96 24 p13_44Check = true := @treeBlock_merge 96 16 8 p13_44Check p13_44NodeAll_96 p13_44NodeAll_112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_44NodeAll_m2_0 : treeBlock 0 64 p13_44Check = true := @treeBlock_merge 0 32 32 p13_44Check p13_44NodeAll_m1_0 p13_44NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_44NodeAll_m2_64 : treeBlock 64 56 p13_44Check = true := @treeBlock_merge 64 32 24 p13_44Check p13_44NodeAll_m1_64 p13_44NodeAll_m1_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_44NodeAll_m3_0 : treeBlock 0 120 p13_44Check = true := @treeBlock_merge 0 64 56 p13_44Check p13_44NodeAll_m2_0 p13_44NodeAll_m2_64
theorem p13_44NodeAll : treeBlock 0 120 p13_44Check = true := p13_44NodeAll_m3_0
theorem p13_44Roots : dagCheckRoots p13_44Mask p13_44Goal none (dagKnownCloses p13_44Goal p13_44Cuts) p13_44Witnesses (dagRef 120 p13_44States p13_44Moves p13_44Links 0) p13_44Stock 6 = true := p13_44RootAll
theorem p13_44Known : Known p13_44Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_44Lower : Lower p13_44Mask p13_44Stock p13_44Goal 7 := by
  apply lowerDag _ _ _ _ p13_44Autos _ _ _ p13_44Known _ p13_44Roots p13_44NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p13_60Mask : Word := 0xf3c03c
abbrev p13_60Goal : Word := targetWord &&& p13_60Mask
def p13_60Stock := projectDAGStock p13_60Mask sBase [0, 2, 3, 8, 9, 10, 11]
def p13_60Fact : Bound := (p13_60Mask,p13_60Stock,8,p13_60Goal)
def p13_60Witnesses := unpackWitnesses p13_60Stock []
def p13_60Cuts : List Bound := [p13_44Fact]
def p13_60Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p13_60Data : Forest := fun _ => (0,0)
def p13_60States := dagTrace p13_60Mask p13_60Stock 7 p13_60Data
def p13_60MoveCert : List (DagMoveRecord 256) := []
def p13_60Moves := dagMoves p13_60MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_60Autos : DagMovesOK p13_60Mask p13_60Goal 256 p13_60Moves := dagMovesOfCheck (by decide +kernel)
def p13_60Sample : DagSample := (0,0)
def p13_60Tags : Nat → List DagSignals := fun _ => []
def p13_60Check := dagCheckNode p13_60Mask p13_60Goal none (dagKnownCloses p13_60Goal p13_60Cuts) 0 p13_60States p13_60Moves p13_60Links p13_60Sample p13_60Tags
def p13_60RootAt (token : Nat) : Bool :=
  let s := rootState p13_60Stock 7 token
  !dagAllowedRoot p13_60Witnesses s.2.1 || dagLocal p13_60Mask p13_60Goal none (dagKnownCloses p13_60Goal p13_60Cuts) s ||
  dagRef 0 p13_60States p13_60Moves p13_60Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_60RootAll_0 : treeBlock 0 64 p13_60RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_60RootAll_64 : treeBlock 64 64 p13_60RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_60RootAll_m1_0 : treeBlock 0 128 p13_60RootAt = true := @treeBlock_merge 0 64 64 p13_60RootAt p13_60RootAll_0 p13_60RootAll_64
theorem p13_60RootAll : treeBlock 0 128 p13_60RootAt = true := p13_60RootAll_m1_0
theorem p13_60NodeAll : treeBlock 0 0 p13_60Check = true := rfl
theorem p13_60Roots : dagCheckRoots p13_60Mask p13_60Goal none (dagKnownCloses p13_60Goal p13_60Cuts) p13_60Witnesses (dagRef 0 p13_60States p13_60Moves p13_60Links 0) p13_60Stock 7 = true := p13_60RootAll
theorem p13_60Known : Known p13_60Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p13_44Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_60Lower : Lower p13_60Mask p13_60Stock p13_60Goal 8 := by
  apply lowerDag _ _ _ _ p13_60Autos _ _ _ p13_60Known _ p13_60Roots p13_60NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p13_60Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p7_44Mask : Word := 0x2cb2c
abbrev p7_44Goal : Word := targetWord &&& p7_44Mask
def p7_44Stock := projectDAGStock p7_44Mask sBase [0, 1, 2, 8, 9, 11]
def p7_44Fact : Bound := (p7_44Mask,p7_44Stock,7,p7_44Goal)
def p7_44Witnesses := unpackWitnesses p7_44Stock []
def p7_44Cuts : List Bound := []
def p7_44Links : DagLinks := dagLookupLinks 0x22044088110220440881102204408810c610c11802f4de0bb1742e45b1b51682cc590b11602b4d60ab1506989211e6384688a31222042980c801 0x98042802894042331ca004a1011780427028840a260287c0a2501e8c075e01c9007246288cca2393480071f0288807a101d780722634864d2062a7d8a5e62858c71d03454ca0e03470c79731d50c71b02a680a59028618d0c0405e4d0b040598a95629518a12036400d4a0344d8d120284650103343d8d8e635358d0c02a2c0a4a028258d886351d8d0632a14ca443280c108204104100003f 11 4 12 6 0 5
def p7_44Data : Forest := fun i => decodeNode 5 17 0x25a028c8145c07aac5139348b1a364d18c54b6295b142c0d1463c802a4014a00a10c6879343315158a4ac50563420141250066683636131a898d0405420291014098d82c6a1634099504ca426501042082084100207e0 i
def p7_44States := dagTrace p7_44Mask p7_44Stock 6 p7_44Data
def p7_44MoveCert : List (DagMoveRecord 256) := []
def p7_44Moves := dagMoves p7_44MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_44Autos : DagMovesOK p7_44Mask p7_44Goal 256 p7_44Moves := dagMovesOfCheck (by decide +kernel)
def p7_44Sample : DagSample := (0x2844100b078380a03078241002040241e03028080a0b07844100e,12)
def p7_44Tags := dagTraceTags p7_44Mask 12 (dagTagBases p7_44Stock 0xc061b0249a034a4158 0x90c29246129246190c 12) 6 p7_44Data
def p7_44Check := dagCheckNode p7_44Mask p7_44Goal none (dagKnownCloses p7_44Goal p7_44Cuts) 41 p7_44States p7_44Moves p7_44Links p7_44Sample p7_44Tags
def p7_44RootAt (token : Nat) : Bool :=
  let s := rootState p7_44Stock 6 token
  !dagAllowedRoot p7_44Witnesses s.2.1 || dagLocal p7_44Mask p7_44Goal none (dagKnownCloses p7_44Goal p7_44Cuts) s ||
  dagRef 41 p7_44States p7_44Moves p7_44Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_44RootAll_0 : treeBlock 0 64 p7_44RootAt = true := by decide +kernel
theorem p7_44RootAll : treeBlock 0 64 p7_44RootAt = true := p7_44RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_44NodeAll_0 : treeBlock 0 16 p7_44Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_44NodeAll_16 : treeBlock 16 16 p7_44Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_44NodeAll_32 : treeBlock 32 9 p7_44Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_44NodeAll_m1_0 : treeBlock 0 32 p7_44Check = true := @treeBlock_merge 0 16 16 p7_44Check p7_44NodeAll_0 p7_44NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_44NodeAll_m2_0 : treeBlock 0 41 p7_44Check = true := @treeBlock_merge 0 32 9 p7_44Check p7_44NodeAll_m1_0 p7_44NodeAll_32
theorem p7_44NodeAll : treeBlock 0 41 p7_44Check = true := p7_44NodeAll_m2_0
theorem p7_44Roots : dagCheckRoots p7_44Mask p7_44Goal none (dagKnownCloses p7_44Goal p7_44Cuts) p7_44Witnesses (dagRef 41 p7_44States p7_44Moves p7_44Links 0) p7_44Stock 6 = true := p7_44RootAll
theorem p7_44Known : Known p7_44Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_44Lower : Lower p7_44Mask p7_44Stock p7_44Goal 7 := by
  apply lowerDag _ _ _ _ p7_44Autos _ _ _ p7_44Known _ p7_44Roots p7_44NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p15_44Mask : Word := 0xb2cb2c
abbrev p15_44Goal : Word := targetWord &&& p15_44Mask
def p15_44Stock := projectDAGStock p15_44Mask sBase [0, 1, 2, 3, 8, 9, 11]
def p15_44Fact : Bound := (p15_44Mask,p15_44Stock,8,p15_44Goal)
def p15_44Witnesses := unpackWitnesses p15_44Stock []
def p15_44Cuts : List Bound := [p7_44Fact]
def p15_44Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p15_44Data : Forest := fun _ => (0,0)
def p15_44States := dagTrace p15_44Mask p15_44Stock 7 p15_44Data
def p15_44MoveCert : List (DagMoveRecord 256) := []
def p15_44Moves := dagMoves p15_44MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_44Autos : DagMovesOK p15_44Mask p15_44Goal 256 p15_44Moves := dagMovesOfCheck (by decide +kernel)
def p15_44Sample : DagSample := (0,0)
def p15_44Tags : Nat → List DagSignals := fun _ => []
def p15_44Check := dagCheckNode p15_44Mask p15_44Goal none (dagKnownCloses p15_44Goal p15_44Cuts) 0 p15_44States p15_44Moves p15_44Links p15_44Sample p15_44Tags
def p15_44RootAt (token : Nat) : Bool :=
  let s := rootState p15_44Stock 7 token
  !dagAllowedRoot p15_44Witnesses s.2.1 || dagLocal p15_44Mask p15_44Goal none (dagKnownCloses p15_44Goal p15_44Cuts) s ||
  dagRef 0 p15_44States p15_44Moves p15_44Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_44RootAll_0 : treeBlock 0 64 p15_44RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_44RootAll_64 : treeBlock 64 64 p15_44RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_44RootAll_m1_0 : treeBlock 0 128 p15_44RootAt = true := @treeBlock_merge 0 64 64 p15_44RootAt p15_44RootAll_0 p15_44RootAll_64
theorem p15_44RootAll : treeBlock 0 128 p15_44RootAt = true := p15_44RootAll_m1_0
theorem p15_44NodeAll : treeBlock 0 0 p15_44Check = true := rfl
theorem p15_44Roots : dagCheckRoots p15_44Mask p15_44Goal none (dagKnownCloses p15_44Goal p15_44Cuts) p15_44Witnesses (dagRef 0 p15_44States p15_44Moves p15_44Links 0) p15_44Stock 7 = true := p15_44RootAll
theorem p15_44Known : Known p15_44Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p7_44Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_44Lower : Lower p15_44Mask p15_44Stock p15_44Goal 8 := by
  apply lowerDag _ _ _ _ p15_44Autos _ _ _ p15_44Known _ p15_44Roots p15_44NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p15_44Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p13_56Mask : Word := 0xe38038
abbrev p13_56Goal : Word := targetWord &&& p13_56Mask
def p13_56Stock := projectDAGStock p13_56Mask sBase [0, 2, 3, 9, 10, 11]
def p13_56Fact : Bound := (p13_56Mask,p13_56Stock,6,p13_56Goal)
def p13_56Witnesses := unpackWitnesses p13_56Stock []
def p13_56Cuts : List Bound := []
def p13_56Links : DagLinks := dagLookupLinks 0x78f1e3c78e3a6d4a82e4701 0xe062c144834805158a241440287c50d8d17142328308040d0412003f 7 3 11 4 0 4
def p13_56Data : Forest := fun i => decodeNode 3 14 0x51b1440510143c50b1a1c50594108041a104841f8 i
def p13_56States := dagTrace p13_56Mask p13_56Stock 5 p13_56Data
def p13_56MoveCert : List (DagMoveRecord 256) := []
def p13_56Moves := dagMoves p13_56MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_56Autos : DagMovesOK p13_56Mask p13_56Goal 256 p13_56Moves := dagMovesOfCheck (by decide +kernel)
def p13_56Sample : DagSample := (0x784008170280c2a100b00c1e030b05c0a110200c0a17078442c10,12)
def p13_56Tags := dagTraceTags p13_56Mask 12 (dagTagBases p13_56Stock 0x4369012c84249132c8 0x2144a99421a184261c 12) 5 p13_56Data
def p13_56Check := dagCheckNode p13_56Mask p13_56Goal none (dagKnownCloses p13_56Goal p13_56Cuts) 12 p13_56States p13_56Moves p13_56Links p13_56Sample p13_56Tags
def p13_56RootAt (token : Nat) : Bool :=
  let s := rootState p13_56Stock 5 token
  !dagAllowedRoot p13_56Witnesses s.2.1 || dagLocal p13_56Mask p13_56Goal none (dagKnownCloses p13_56Goal p13_56Cuts) s ||
  dagRef 12 p13_56States p13_56Moves p13_56Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_56RootAll_0 : treeBlock 0 64 p13_56RootAt = true := by decide +kernel
theorem p13_56RootAll : treeBlock 0 64 p13_56RootAt = true := p13_56RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_56NodeAll_0 : treeBlock 0 12 p13_56Check = true := by decide +kernel
theorem p13_56NodeAll : treeBlock 0 12 p13_56Check = true := p13_56NodeAll_0
theorem p13_56Roots : dagCheckRoots p13_56Mask p13_56Goal none (dagKnownCloses p13_56Goal p13_56Cuts) p13_56Witnesses (dagRef 12 p13_56States p13_56Moves p13_56Links 0) p13_56Stock 5 = true := p13_56RootAll
theorem p13_56Known : Known p13_56Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_56Lower : Lower p13_56Mask p13_56Stock p13_56Goal 6 := by
  apply lowerDag _ _ _ _ p13_56Autos _ _ _ p13_56Known _ p13_56Roots p13_56NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p15_56Mask : Word := 0xe38e38
abbrev p15_56Goal : Word := targetWord &&& p15_56Mask
def p15_56Stock := projectDAGStock p15_56Mask sBase [0, 1, 2, 3, 9, 10, 11]
def p15_56Fact : Bound := (p15_56Mask,p15_56Stock,7,p15_56Goal)
def p15_56Witnesses := unpackWitnesses p15_56Stock []
def p15_56Cuts : List Bound := [p13_56Fact]
def p15_56Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p15_56Data : Forest := fun _ => (0,0)
def p15_56States := dagTrace p15_56Mask p15_56Stock 6 p15_56Data
def p15_56MoveCert : List (DagMoveRecord 256) := []
def p15_56Moves := dagMoves p15_56MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_56Autos : DagMovesOK p15_56Mask p15_56Goal 256 p15_56Moves := dagMovesOfCheck (by decide +kernel)
def p15_56Sample : DagSample := (0,0)
def p15_56Tags : Nat → List DagSignals := fun _ => []
def p15_56Check := dagCheckNode p15_56Mask p15_56Goal none (dagKnownCloses p15_56Goal p15_56Cuts) 0 p15_56States p15_56Moves p15_56Links p15_56Sample p15_56Tags
def p15_56RootAt (token : Nat) : Bool :=
  let s := rootState p15_56Stock 6 token
  !dagAllowedRoot p15_56Witnesses s.2.1 || dagLocal p15_56Mask p15_56Goal none (dagKnownCloses p15_56Goal p15_56Cuts) s ||
  dagRef 0 p15_56States p15_56Moves p15_56Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_56RootAll_0 : treeBlock 0 64 p15_56RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_56RootAll_64 : treeBlock 64 64 p15_56RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_56RootAll_m1_0 : treeBlock 0 128 p15_56RootAt = true := @treeBlock_merge 0 64 64 p15_56RootAt p15_56RootAll_0 p15_56RootAll_64
theorem p15_56RootAll : treeBlock 0 128 p15_56RootAt = true := p15_56RootAll_m1_0
theorem p15_56NodeAll : treeBlock 0 0 p15_56Check = true := rfl
theorem p15_56Roots : dagCheckRoots p15_56Mask p15_56Goal none (dagKnownCloses p15_56Goal p15_56Cuts) p15_56Witnesses (dagRef 0 p15_56States p15_56Moves p15_56Links 0) p15_56Stock 6 = true := p15_56RootAll
theorem p15_56Known : Known p15_56Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p13_56Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_56Lower : Lower p15_56Mask p15_56Stock p15_56Goal 7 := by
  apply lowerDag _ _ _ _ p15_56Autos _ _ _ p15_56Known _ p15_56Roots p15_56NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p15_56Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p11_52Mask : Word := 0xd00d34
abbrev p11_52Goal : Word := targetWord &&& p11_52Mask
def p11_52Stock := projectDAGStock p11_52Mask sBase [0, 1, 3, 8, 10, 11]
def p11_52Fact : Bound := (p11_52Mask,p11_52Stock,6,p11_52Goal)
def p11_52Witnesses := unpackWitnesses p11_52Stock []
def p11_52Cuts : List Bound := []
def p11_52Links : DagLinks := dagLookupLinks 0x78f1e3c78e3a6d4a82e4701 0xe062c144834805158a241440287c50d8d17142328308040d0412003f 7 3 11 4 0 4
def p11_52Data : Forest := fun i => decodeNode 3 14 0x51b1440510143c50b1a1c50594108041a104841f8 i
def p11_52States := dagTrace p11_52Mask p11_52Stock 5 p11_52Data
def p11_52MoveCert : List (DagMoveRecord 256) := []
def p11_52Moves := dagMoves p11_52MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_52Autos : DagMovesOK p11_52Mask p11_52Goal 256 p11_52Moves := dagMovesOfCheck (by decide +kernel)
def p11_52Sample : DagSample := (0x4028081702808280a0b00810020b05c0a0b020080a170402c2c0a,12)
def p11_52Tags := dagTraceTags p11_52Mask 12 (dagTagBases p11_52Stock 0x4369012c84249132c8 0x2144a99421a184261c 12) 5 p11_52Data
def p11_52Check := dagCheckNode p11_52Mask p11_52Goal none (dagKnownCloses p11_52Goal p11_52Cuts) 12 p11_52States p11_52Moves p11_52Links p11_52Sample p11_52Tags
def p11_52RootAt (token : Nat) : Bool :=
  let s := rootState p11_52Stock 5 token
  !dagAllowedRoot p11_52Witnesses s.2.1 || dagLocal p11_52Mask p11_52Goal none (dagKnownCloses p11_52Goal p11_52Cuts) s ||
  dagRef 12 p11_52States p11_52Moves p11_52Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_52RootAll_0 : treeBlock 0 64 p11_52RootAt = true := by decide +kernel
theorem p11_52RootAll : treeBlock 0 64 p11_52RootAt = true := p11_52RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_52NodeAll_0 : treeBlock 0 12 p11_52Check = true := by decide +kernel
theorem p11_52NodeAll : treeBlock 0 12 p11_52Check = true := p11_52NodeAll_0
theorem p11_52Roots : dagCheckRoots p11_52Mask p11_52Goal none (dagKnownCloses p11_52Goal p11_52Cuts) p11_52Witnesses (dagRef 12 p11_52States p11_52Moves p11_52Links 0) p11_52Stock 5 = true := p11_52RootAll
theorem p11_52Known : Known p11_52Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_52Lower : Lower p11_52Mask p11_52Stock p11_52Goal 6 := by
  apply lowerDag _ _ _ _ p11_52Autos _ _ _ p11_52Known _ p11_52Roots p11_52NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p15_52Mask : Word := 0xd34d34
abbrev p15_52Goal : Word := targetWord &&& p15_52Mask
def p15_52Stock := projectDAGStock p15_52Mask sBase [0, 1, 2, 3, 8, 10, 11]
def p15_52Fact : Bound := (p15_52Mask,p15_52Stock,7,p15_52Goal)
def p15_52Witnesses := unpackWitnesses p15_52Stock []
def p15_52Cuts : List Bound := [p11_52Fact]
def p15_52Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p15_52Data : Forest := fun _ => (0,0)
def p15_52States := dagTrace p15_52Mask p15_52Stock 6 p15_52Data
def p15_52MoveCert : List (DagMoveRecord 256) := []
def p15_52Moves := dagMoves p15_52MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_52Autos : DagMovesOK p15_52Mask p15_52Goal 256 p15_52Moves := dagMovesOfCheck (by decide +kernel)
def p15_52Sample : DagSample := (0,0)
def p15_52Tags : Nat → List DagSignals := fun _ => []
def p15_52Check := dagCheckNode p15_52Mask p15_52Goal none (dagKnownCloses p15_52Goal p15_52Cuts) 0 p15_52States p15_52Moves p15_52Links p15_52Sample p15_52Tags
def p15_52RootAt (token : Nat) : Bool :=
  let s := rootState p15_52Stock 6 token
  !dagAllowedRoot p15_52Witnesses s.2.1 || dagLocal p15_52Mask p15_52Goal none (dagKnownCloses p15_52Goal p15_52Cuts) s ||
  dagRef 0 p15_52States p15_52Moves p15_52Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_52RootAll_0 : treeBlock 0 64 p15_52RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_52RootAll_64 : treeBlock 64 64 p15_52RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_52RootAll_m1_0 : treeBlock 0 128 p15_52RootAt = true := @treeBlock_merge 0 64 64 p15_52RootAt p15_52RootAll_0 p15_52RootAll_64
theorem p15_52RootAll : treeBlock 0 128 p15_52RootAt = true := p15_52RootAll_m1_0
theorem p15_52NodeAll : treeBlock 0 0 p15_52Check = true := rfl
theorem p15_52Roots : dagCheckRoots p15_52Mask p15_52Goal none (dagKnownCloses p15_52Goal p15_52Cuts) p15_52Witnesses (dagRef 0 p15_52States p15_52Moves p15_52Links 0) p15_52Stock 6 = true := p15_52RootAll
theorem p15_52Known : Known p15_52Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p11_52Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_52Lower : Lower p15_52Mask p15_52Stock p15_52Goal 7 := by
  apply lowerDag _ _ _ _ p15_52Autos _ _ _ p15_52Known _ p15_52Roots p15_52NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p15_52Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p14_28Mask : Word := 0x71c700
abbrev p14_28Goal : Word := targetWord &&& p14_28Mask
def p14_28Stock := projectDAGStock p14_28Mask sBase [1, 2, 3, 8, 9, 10]
def p14_28Fact : Bound := (p14_28Mask,p14_28Stock,5,p14_28Goal)
def p14_28Witnesses := unpackWitnesses p14_28Stock []
def p14_28Cuts : List Bound := []
def p14_28Links : DagLinks := dagLookupLinks 0x148b4c1 0xc1060e2ca083803b 5 2 10 3 0 3
def p14_28Data : Forest := fun i => decodeNode 2 12 0x72ca10710ec i
def p14_28States := dagTrace p14_28Mask p14_28Stock 4 p14_28Data
def p14_28MoveCert : List (DagMoveRecord 256) := []
def p14_28Moves := dagMoves p14_28MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_28Autos : DagMovesOK p14_28Mask p14_28Goal 256 p14_28Moves := dagMovesOfCheck (by decide +kernel)
def p14_28Sample : DagSample := (0xb0281e10078382c10040281e09,6)
def p14_28Tags := dagTraceTags p14_28Mask 6 (dagTagBases p14_28Stock 0xd81200723 0x9190a4642 6) 4 p14_28Data
def p14_28Check := dagCheckNode p14_28Mask p14_28Goal none (dagKnownCloses p14_28Goal p14_28Cuts) 4 p14_28States p14_28Moves p14_28Links p14_28Sample p14_28Tags
def p14_28RootAt (token : Nat) : Bool :=
  let s := rootState p14_28Stock 4 token
  !dagAllowedRoot p14_28Witnesses s.2.1 || dagLocal p14_28Mask p14_28Goal none (dagKnownCloses p14_28Goal p14_28Cuts) s ||
  dagRef 4 p14_28States p14_28Moves p14_28Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_28RootAll_0 : treeBlock 0 64 p14_28RootAt = true := by decide +kernel
theorem p14_28RootAll : treeBlock 0 64 p14_28RootAt = true := p14_28RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_28NodeAll_0 : treeBlock 0 4 p14_28Check = true := by decide +kernel
theorem p14_28NodeAll : treeBlock 0 4 p14_28Check = true := p14_28NodeAll_0
theorem p14_28Roots : dagCheckRoots p14_28Mask p14_28Goal none (dagKnownCloses p14_28Goal p14_28Cuts) p14_28Witnesses (dagRef 4 p14_28States p14_28Moves p14_28Links 0) p14_28Stock 4 = true := p14_28RootAll
theorem p14_28Known : Known p14_28Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_28Lower : Lower p14_28Mask p14_28Stock p14_28Goal 5 := by
  apply lowerDag _ _ _ _ p14_28Autos _ _ _ p14_28Known _ p14_28Roots p14_28NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p14_60Mask : Word := 0xf3cf00
abbrev p14_60Goal : Word := targetWord &&& p14_60Mask
def p14_60Stock := projectDAGStock p14_60Mask sBase [1, 2, 3, 8, 9, 10, 11]
def p14_60Fact : Bound := (p14_60Mask,p14_60Stock,6,p14_60Goal)
def p14_60Witnesses := unpackWitnesses p14_60Stock []
def p14_60Cuts : List Bound := [p14_28Fact]
def p14_60Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p14_60Data : Forest := fun _ => (0,0)
def p14_60States := dagTrace p14_60Mask p14_60Stock 5 p14_60Data
def p14_60MoveCert : List (DagMoveRecord 256) := []
def p14_60Moves := dagMoves p14_60MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_60Autos : DagMovesOK p14_60Mask p14_60Goal 256 p14_60Moves := dagMovesOfCheck (by decide +kernel)
def p14_60Sample : DagSample := (0,0)
def p14_60Tags : Nat → List DagSignals := fun _ => []
def p14_60Check := dagCheckNode p14_60Mask p14_60Goal none (dagKnownCloses p14_60Goal p14_60Cuts) 0 p14_60States p14_60Moves p14_60Links p14_60Sample p14_60Tags
def p14_60RootAt (token : Nat) : Bool :=
  let s := rootState p14_60Stock 5 token
  !dagAllowedRoot p14_60Witnesses s.2.1 || dagLocal p14_60Mask p14_60Goal none (dagKnownCloses p14_60Goal p14_60Cuts) s ||
  dagRef 0 p14_60States p14_60Moves p14_60Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_60RootAll_0 : treeBlock 0 64 p14_60RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_60RootAll_64 : treeBlock 64 64 p14_60RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_60RootAll_m1_0 : treeBlock 0 128 p14_60RootAt = true := @treeBlock_merge 0 64 64 p14_60RootAt p14_60RootAll_0 p14_60RootAll_64
theorem p14_60RootAll : treeBlock 0 128 p14_60RootAt = true := p14_60RootAll_m1_0
theorem p14_60NodeAll : treeBlock 0 0 p14_60Check = true := rfl
theorem p14_60Roots : dagCheckRoots p14_60Mask p14_60Goal none (dagKnownCloses p14_60Goal p14_60Cuts) p14_60Witnesses (dagRef 0 p14_60States p14_60Moves p14_60Links 0) p14_60Stock 5 = true := p14_60RootAll
theorem p14_60Known : Known p14_60Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p14_28Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_60Lower : Lower p14_60Mask p14_60Stock p14_60Goal 6 := by
  apply lowerDag _ _ _ _ p14_60Autos _ _ _ p14_60Known _ p14_60Roots p14_60NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p14_60Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p15_60Mask : Word := 0xf3cf3c
abbrev p15_60Goal : Word := targetWord &&& p15_60Mask
def p15_60Stock := projectDAGStock p15_60Mask sBase [0, 1, 2, 3, 8, 9, 10, 11]
def p15_60Fact : Bound := (p15_60Mask,p15_60Stock,10,p15_60Goal)
def p15_60Witnesses := unpackWitnesses p15_60Stock []
def p15_60Cuts : List Bound := [p7_60Fact, p11_60Fact, p13_60Fact, p15_44Fact, p7_28Fact, p15_56Fact, p15_52Fact, p14_28Fact, p11_52Fact, p14_60Fact, p13_56Fact, p7_44Fact]
def p15_60Links : DagLinks := dagLookupLinks 0xbb60bb60bb60bb60bb60bb60bb41bb21bb20bb20bb20bb20bb20bb20bb20bb20bb20bb20bb20bb20bb20bb20bb20bb20bb20bb20bb20bb01bae1bac1bac0bac0bac0bac0bac0baa1ba81ba61ba60ba60ba60ba41ba21ba01b9e1b9c1b9a1b981b961b960b960b960b960b960b960b960b960b960b941b940b940b940b940b921b901b8e1b8c1b8c0b8c0b8a1b881b861b841b802b7e1b7c1b7a1b781b780b780b761b741b721b701b6e1b6c1b6a1b662b641b621b601b5e1b5a2b581b542b521b501b4e1b4c1b4a1b481b461b441b421b401b3e1b3c1b3a1b381b361b341b302b2e1b2c1b2a1b262b222b201b1e1b1a2b181b161b141b121b0e2b0c1b082b061b041b021b001afe1afa2af62af41af21aee2aea2ae62ae22ade2ada2ad81ad61ad22ad01ace1acc1acc0ac82ac42ac21ac01abe1abc1ab63ab60ab41ab21ab01aaa3aaa0aa81aa23aa20aa01a9e1a9c1a963a960a903a8a3a881a880a861a860a860a841a840a821a801a7e1a7c1a7a1a762a741a702a6c2a6a1a662a641a602a5c2a582a542a521a501a4e1a4c1a4a1a481a461a422a3e2a3c1a3a1a381a342a321a2e2a2a2a281a242a221a1e2a1a2a162a122a0e2a0a2a081a061a0419fc49f829f429f029ec29ec09ea19e819e619e419e219e019de19dc19da19d629d229d019ce19cc19cc09ca19c819c619c419c219c019be19bc19b829b619b419b219b019ae19ac19aa19aa09a819a619a419a219a209a0199e199e099e099e099e099c199c099c099c099c099c099c099c099c099c099c099c099c099c099c0992598e298c19863982297c397829780970496c296829642964095e395a295819561954195409540954094a5946294609441944094409440944093e39383932392c392829242924092029184912390e290a290a09062902290019000900090008f658f228f208f018f008f008f008f008ec28e448e028da38d438d028cc28c638be48b838b428ae38a838a238985892388c38863880387a38762872286c38663862285a4856285038484842383c3832582a4824381e38164810380c2806380037fa37f437ea57e437de37d457cc47c637bc57b257ac37a637a0379a379a079a079a079a079a079a07962790378e178837842780277a37743772176c3766375877542754074e374a274a074a0740573c273a173627360730372c272c072c0722571e271c17163712270c37082704270216fa46f816f426ec46e826e046dc26d636d226ca46be66b836b426aa56a436a0269c2694468e368a2684367a567246666660365c2652564c36425636663226320632062e262e062e062a2624361e361a26162610360a360435fe35f265ee25ee05ee05ec15ea15e625e605e225e205de25d645d225ca45ca05c625c605c225bc35b825b615b225b015ac25a635a415a0259c25963594158e358645822580157c25763574156c45625560155e155e055e055a2556255415540552154e254c154c054a15462546054605441542153e253a253a05381534253215320530152c252a15281522351c350e750c150c050c050634f874f044e844da74d244c854c234be24bc14b254a854a2349e249644903488447a74724464745c4452544e244c144254385432342e24245416740e440073f653e683de43d453cc43be73b453a48396738c537c836c835a9352434a43405338432e5326431e430c930442f292e852da72d052c272b852a4a29a52905282727282647254824c4246323e42383230422082184208820041f081e651dc51d251ce21ca21be61b071a4619671960190318c2186317e4176416e416e016a2164315c4156314e41464134912e311aa10e60faa0ee60daa0c4b0b0a09ab080d068c050c03e90307022700300001 0x2a231ca84c72a2010a880a2a201ca84042a1028a84072a231ca88c72a2334a88ca2a101ca84c72a1034a84ca2a00349f00429f0409b80426b040a398a293628a498d29f010a20ca283010a780426f0109ac0426a010a2d8a290628a3d8d27c01c9b80729f01c9ac07288628a0c072886289bc0729a034a640d2873289e40729e01ca1d8a29c0109b40726a01ca6004271010a600727101ca7cd026b340a0c0729f01ca7cd026f01c9ac0726b340a7d9026b640a7c0d26b028a7d9026b6409bc0a28362aa78cd69e0349a80a29e6409a9902806289f0072806289b80729a034a640d27f3289d40729d01c9fd8a29b010a74d026c01c9a4072693409b80a27c62aa740d69d0349a40a29d6409a59026d028a600727962aa70caa6c028a5c0427562aa6c0aa9a040a640d2980349c40a29701c9c0072970349c00a2960289bc0d26e0349b40d29601c9b00d295010a58cd295028a540d28001ca398a29331ca480728e628a4cca294634a398a293328a480a28831ca2d8a29031ca3c0728b628a40ca291634a2d8a290328a3c0a28e634a34c728c01ca2d8d28a31ca2407280028a000d288328a20cd27c028a100a27c0349ec10288628a0c0a288628a218d283034a18c7279034a218d288c40a0810281028a1cc7279028a1cca27801ca18cd277040a14cd276028a100a283028a0c0d282040a118d284940a1250283629a04cd683c40a0990282640a058d281940a018a27c028a018a2806349f00d27e31c9d40d280634a031027b0409e80a27f31c9d40a27f3289d00727e3349cc1027d3349c80a27c6299e80d67cc409ed9027b6409e98d27a9409e4cd67731d9d40d67301d9e58a67831e9dd902763349d58a67401e9cd902720349b80a26f0289b40a2710289bc0a26f0349b80a26c0289b80d26d0349c40726c0349c0042713349c00a2700349b80d26f0349b40d26f0349bf1026e0349b00d26ec409b4cd66c0359ac0a26a0289ac0a26b6349ae5026b9409a8cd66a6349aa502690289a40d6696349a65026862499e532669409964d2483408a00d24734089c0d2640408ccd32620409800d21f31c9840d20893498cca22b01c8224d22a01c98e4da5a34198804a1e0108e8d32620286d4c7261040984ca22901c958d06600126680423734c9800a19101c6380725f04080a5025e9349758d25c33496c0d20293e8058a6019348ccc725a0409580d22e31c960102550348c0c725703463007200634964ca23b01c968ca23a01c8024d24a31c969932390109664da58641928cda2f0106e0c7257040624072573288e0072563288dc0725664c8d80425564167c042540407ea502539349498d2513349400d1fa93e7e58a5f993487cca24e03493e4da4d6418d407a1e01c6d4ca24e0409319063401e668072333289341024c0349365323201c9325323101c8c0ca2490346300a24b9369298da453418bc071b832892410189028908d059f01c858cd24804c91c1022e32891410242034868ca24303490407246936915906443368b407a1901c6d0ca243040900072426418b00799601c854c72410409000d2153288fc1023e0348cd9323d0408f00d23a64c8f40a23764c8f00a2333288e8102370348cd932390408d80d2303288e00d23b9368e99063901e8bc071b83288e0102376418d80799f01c8ce4d1db04c688102160248ce532350408d00d23394c8c8102310348b9906300358bc0d1b802967c0a22e9347541319d0408580922e94c8b41022c03487cca2290346440a22b9368a98da25341878071b53288a41018e028884d059a01c858cd22804c89c1021d32889410221034875932230408800d2183288880d21401c89a4da25641890cda2301e85c071b33288881021301c8859062001e6500721d34187c0d61e0346d40a59a0288764d1c504c660102160248765321c04086c0d21a0358640d1b40296580a21501d8600d6170346cc0a594028848045be04c648102160248558d20b04c6c81021232885010213034848cd20904c6c01020f3346b8102103346b41018b034838d320d3346b01021101c844cd20b040840cd1ab040843101aa04c6281020f3346a410190034838d320c3346a01020a01c83f101a704c63c1020e9418358d60c3356bc105a604082c07a09012828cd2090408218d1ee33474c0a2086347480a20794081990205634810c720301c8098fa0162a8058d1ed33477c0a2006287a8cd1de0288018d1e93287fe501fe6407f58d1fc31c7ec071fa63e7e58a9f96347d1901ec3407440d1f863e7c18d9ef6347a0d01dd0347dd8f9f36367d9901cf0347d5901f4c4c7cf101eb34c738101f26407c5901e63347c3131efc40794d31dc0407b58d1db0407b6505ee6357680a9c80287b7131d90287b3131eb64c71c101eb64c718101ea6357a58a5e43417600a1e8c42795909e7335784c75d704270c101e6c40795931d60407918d1d5040792505e3635788c79d402a7080a1e164c780cd1c104077d8d1db04077e531da03477e505de6357640a9d8028777101dc64075c131dc64c758101dbc4076a501d99347624d1d76417598d5d5335750ca5d36357498a5cd3417200a1d1c42739909d0335728c75c704270c101cfc40739931c60407358d1c5040736505cc63572cc79c402a7000a1ca64c724cd1bf0407224d1c76417198d5c50357100a5c3635708ca5c131f7000a5bf01f6f804dbd3346dc0a1bc3346e40a1b53346f4101b83346f0101890346d0cd1bb0406e8071ba3346c8101b83346e4101b8c406a8131880406d4cd1b70406380d1b33346d8101b101c6d7101a704c634101b46356cccd5af041698101b201e6c0049b13346c0101af34c6bcd31ae3406a40d1ad3406ac0d1aec4c69c101adc426b0cd5aa042698101abc406a8131a9c426a0cd5a7042698101a533468c0a1a5634688101a59416840a99a028697131a0028664101a434167c0a19e0406918d19d0406925059c02a6580a19504068d8d1a204068e531a103468e505a002a67c0a19e04068b101a19406824d19f9346798d59d335670ca59b3416680a19904066d8d19804066e5059702a6500a19304066a4d1996356600d597029658ca59531f6500a59301f64804d910286380a1910406380d18f04c6341019003463c10190c4063c1018e0346341018ec406341018c328624ca18c0406240d18a04c6201018b33462f1018a04062810189334627101880406201018102461c131860405c80918504c610101570246065317294055e4d140640494cd1830586081318103c5f0131770405c80c16664d600c791e31c5fc1057b0405e40d5760344d5961803345e8131750405fd8d1293285e0101740345fb1097d9425899357c6295ecca17a01e4a00717963449cca17804c5cc0d15b64d5dd8a5763285d40792601c24cca17404c5cc101720545b0101700405c71097004e5a80d5690345a00a96fc435bb0fd6d9365b190d6b6375a81056904059c0a96804c59c101666344d4ca16204c56c1016004c5681015703059a5613431c57c131590405965352c31c5901055e0405740d558034214075646344ccca15c04021c0a163c4258a535616425818a95f32a578ca13201c5758d1313285701308602856e5355a62a564ca9583284c0071570545441015504055b1095504e53c0d54e0345340a954c4354f0fd5293654590d5063753c1054e0405300a94d04c530101479344bcd00e70582b41314002451e5352e32a478ca14b041528101490355200d147c584b4ca14604c5141013f64d4b0ca14404150c101420355040d0850294fe4d12b34037c160a704c5000913f94d4a8ca91b3284f81053d0404f00d53b0344e807539634460d010b058310131359344bcd00dc058290131250244d6561383344dc131360404d65353432a4b0ca1330414c8101310354c00d12fc404ba5012d93435c160a004c4b24d12b6354a98a50904d358130c204127c100840354919351e3284a41052804049c0d52603424c0a524934474d00d2058270131250244925352332a468ca1220414841012003547c0d11701d47a4d11d335470ca50504d33c130bf0412641009203546d8a51a329464c7d04041338100be0352600d11801f45804d17634458d01030582f41310f640420cd0b804c24410115941450138bc0412dc100830364399010a3342d81308203444e5051204e2ec104b50402400d911f58443d310d65841cd310fc4c414d00b405823c1310ec424365350c635424d09043402e8134b304c2041090b01e42b1010934c2c8160800404231090794d4198d505342410d00b904d2c41308e04240c07902c4c3e7100fa63439cd30dc0403ea5350293540590500635398cd0db02a3540a0ff9433f990cfd63f3f18d4fb62b3eb134f99363e1904f7629394cd8e23343680a0f69433d590cf463f3cd8d4f262b3c7138f0c4c3bf108eec403ad938e8642390d38e134c364108d40403b7130ecc403ad960e334c34c100eac4c3a7100e8658380d30d804039f104e69403964d8e464d38d904d703633c0d0e2936385904e063737ccdcde329374c7cd60363380d0dcc4236e508da934365934d863535c108d60403564d8d464134d8dcd2337344ca4d031f33c0d8ce03431d900c13343341308d040330104cb0401fc0d8c664030ccd0ca04c1f80d0c90413201008c03631f130bf3402d01608b04c31b108c5635308d08be3402e8134b304c1f4108c401e30f100c234c2c81607c040307108c06352fcd08be3402e4134b104c228108bd01e2f3d60bbf4c2e9960b934c2e3138b7c4c2db108b5c402d0d38b334c2c8108b10402c3130aec402bd8d0ad34c290100af94d2c24d4ac33428c0a89e0282bf134ae9362accd8a93342880a0aa34c274100a834c284100adc412b2500ab9362a9904a00362640d0a99362a18dca7337298ca4a531f27c0d898034293108a394228a4d0a16352801089f04027a4d89d637270cdc9b329268c7c990362600d09333425c1309604025413094040248d008f05822c13093c40248d008e05822813091c4c2431008f34c2381008dc4c2331008b34c2281008904c2201008563421c13086040217100843402041607d04c210d00800581f013083c4c20b1008134c2001007fc4c1fb1007d34c1f01007bc581eb13079c4019a4d05864c144d003d06409c160780241de4dc760371d40ac669591d24d4736341c8ca84c3281c41347004c1bc1046e0401b40d46c94f1ac13c6a0411a41006803519c0ac66c591964d86463618d8d04f3281881346104c1801045f0400540a45e94f17413c5c04116c1005a0351640ac58c4115e50056936138cd849334104164350580b41342204c06c104559361518dc53629134cd8483341001343404c0b0104210400500dc5201f1471085094213e4d04e342134d003f0590cc1602b04d080130130351324d84b6371298a449336120cd03e04d0c81302a04107c1001a03711c07c46c4e11713044c4210f100429591059384064c0fcd083e3400a416428058064138120420f710c3c9420ee5003a9360e64d03864d0dd90c366370d4d08343400cc0d8320340c713830c4c0bf1082ec400b59382c64c0acd082a3400a4164280580601381104209f10c269420964d82464308d8dc22342084d002003607c0d01ec580771301cc4006d9301a3400641901805805f16016c4c0571001464c04cd001206404416010c4303e5300e9420365000c93602e4d00a6420259000833601ccd0060590141600404d00c130020430040dc000ff 16 5 12 10 0 6
def p15_60Data : Forest := fun i => decodeNode 10 22 0xca2773289cc0d2696408cd9022e640874caa1a02a8601021703485c0d21603484ccd20c0348298d20432880c0a2036347f0ca1fb0287ed8d1f931c7e4071f96347e0c71f801c7e3101e632878ccd1e2334786501dac40761901d7940757101cf328730cd1cb33472b101c864071e501c562970cc79c3640708cd1c2629704079c16407000d1c03346cc0d1b1c406af101a833569c0d5a79406865019d9406618919394c61250184934610101829365f00a17b3285e40a1760405ce4d16f6345bccd16f0345bd9316093657d9055f3285759315a641564101589345518d1543345500d15493652c1014a94c51e531469365118d94404050c131410405064d93e6414f8cd93e0404f59053c0404ec0d13b0404e80d13a0284e00a1379364cd9053301e4cc101326414c4079310404bc0d12f94c4b81012e0344b80d52d0344b65312b0404ac0d12b9364a58d9290404a01312604049a4d922641488cd92201e488101216414800792003547c0d11f94c4741011d0344740d51c0344700d51b03446c0911a63446410118034460cd1173344331010ac4041a50505635414cd50501e414cd1040404118d1019403f9900fe6343f8c70fe01c3f98f8fd6343f18d0f89403d5900f56343d4c70f501c3d58f8f46343cd8f8f163e3bd900ee6403b7130ecc403b1900eb6403ab130e9c403a58d4e7c4c39b130e564c3918d4e362938f108e233538b100e164c386504df63537cc78df64c378cd0de94136d8d4dbc40369930d9c40362500d89343624d0d764135d8d4d733535cca4d76353598a4d6c42354cd4d5c40351930d49413498d4d231e349930d13343464d0d06413418d4d00353400a4d063533cca4cf31f33c0a4cf01f33c04ccf040320100c7040318cd0c5040313100c3040308100c1c403018d4bf3352fc078bf3342f8100be34c2eb130b5c422d0cd4b4c402cc130b3c422c8cd4b20422c8100b2c4c2b2504a794128f100a19402864d0a19342818d4a0335280ca4a09412724d09a6352680d49a029268ca49931f2640a49901f26404c990402531008f04023f1008b04022c10086c4020810081c401f81007d04c1ec1007b04c1e81007a0581e41307903c1e0cd0736341cb108719421c58a4713281c4078716341c0130706291bcca06f01e1bc1306e0401b81506dc421ac1386bc431ab0fc6a9361a990c6a6371a8104690401a4130680401a25606594d1918d063c4218a534626421898a86232a188ca0626341841306194d1818a86032a180ca06005417f1085d04e17710c5cc3f1724d85c6431718dc5c04116c1005b04c1681005a041160100580351600d058c5815c1305704015c104560401580d4560341580905594d150104540401500d4540341500745463414ccd05104c1441005194d140ca850041140100500351400d050c4013e5004f93413e4d04e6351398a44e0411341004d0351340d04d0241325344b32a12c1044b04012c0d44b03412e4d04a335128ca44a629124ca44931f12407c49634120d00489411181384694111013844f5810fd3043c4c10b1084194d1058d44101e1071004034c1031083f94d0fd8d43f3420fcd003f01e0fe4d43d6410f58d43d9430f190c3c63f0f18d43c62b0f31343b9360ed9043b6290ee50c3a6430e98fc3a6350e98ac3ac4e0e713039c420e710039c4c0e3100386580e313037c400dd96037c410da500369360d9934366410da4d8356410d58dc353370d4ca43531f0d7108349420d24d03464d0d18d4340420d0100349360cd904336370cccdc333290ccc7c330360cc0d03304c0c8104310400c4130300410bc1002fc4c0bb1082d6350b40782dc400b0d302cc420ad8d42b3420acd002b01e0afd602af4c0a99602a34c0ab13829c4c0a710829c400a4d382934c0a4108290400a64d427c4d09a4d826c4108e5002393608d904239360898dc22337088ca42231f08b108219420864d021635084108210400864d820637080cdc20329080c7c200360800d02004c0781001e04c0741001dc4006cd001bc4c06b1001a34c0681001ac4c0671001934c0641001904c05c1001704c05810016c40054d0014c4c04f1001334c04c10013c4c04b1001234c04810012c5804713011c40044090119370400dc1002b0424d40f63403cca80f04d03c1300f04103c1000f03503e53c0e04f0381040e0400380d40e02b03b1640d9360358d80d6340341340d04c0341040d04003653c0c04f0301040c0400300d40c02b0331040b94002e4d80b9360298dc0a62902807c0ac4202650809934024d08093400264d8086370218a408336020cd00801f02313807c4c01f10807c4001e5640764e01d9300734201cd0007c4301a5080694001a4d806934019934066430198dc06342018d00060360180d006c4e01713005c420171000564e01593005342014d000505901416005c430125080493601190c04637010d08043400100d80403401316003c4c00f1000364c00cd000306400c16003c5800b13002c40009930023400081900205800b10c0194c006508019400064d80193400590801640004cd801334004164010580041340104c00410c010370043fc00 i
def p15_60States := dagTrace p15_60Mask p15_60Stock 9 p15_60Data
def p15_60MoveCert : List (DagMoveRecord 256) := []
def p15_60Moves := dagMoves p15_60MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60Autos : DagMovesOK p15_60Mask p15_60Goal 256 p15_60Moves := dagMovesOfCheck (by decide +kernel)
def p15_60Sample : DagSample := (0xa00c2a0202028280e0b00808100780c0a030a0282c03028081e090a8402c0a0205c10020a83808030a0242a03020080a1104024100b040381e100b05c1e0e0282c1e110285c2a09040282c10,34)
def p15_60Tags := dagTraceTags p15_60Mask 34 (dagTagBases p15_60Stock 0x2052e092300103835072011608622400002002205022135120942309b2d856000 0x120040a0b119208142189055242048e02d8ccb02140840015000010380894893028 34) 9 p15_60Data
def p15_60Check := dagCheckNode p15_60Mask p15_60Goal none (dagKnownCloses p15_60Goal p15_60Cuts) 675 p15_60States p15_60Moves p15_60Links p15_60Sample p15_60Tags
def p15_60RootAt (token : Nat) : Bool :=
  let s := rootState p15_60Stock 9 token
  !dagAllowedRoot p15_60Witnesses s.2.1 || dagLocal p15_60Mask p15_60Goal none (dagKnownCloses p15_60Goal p15_60Cuts) s ||
  dagRef 675 p15_60States p15_60Moves p15_60Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60RootAll_0 : treeBlock 0 64 p15_60RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60RootAll_64 : treeBlock 64 64 p15_60RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60RootAll_128 : treeBlock 128 64 p15_60RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60RootAll_192 : treeBlock 192 64 p15_60RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60RootAll_m1_0 : treeBlock 0 128 p15_60RootAt = true := @treeBlock_merge 0 64 64 p15_60RootAt p15_60RootAll_0 p15_60RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60RootAll_m1_128 : treeBlock 128 128 p15_60RootAt = true := @treeBlock_merge 128 64 64 p15_60RootAt p15_60RootAll_128 p15_60RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60RootAll_m2_0 : treeBlock 0 256 p15_60RootAt = true := @treeBlock_merge 0 128 128 p15_60RootAt p15_60RootAll_m1_0 p15_60RootAll_m1_128
theorem p15_60RootAll : treeBlock 0 256 p15_60RootAt = true := p15_60RootAll_m2_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_0 : treeBlock 0 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_16 : treeBlock 16 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_32 : treeBlock 32 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_48 : treeBlock 48 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_64 : treeBlock 64 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_80 : treeBlock 80 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_96 : treeBlock 96 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_112 : treeBlock 112 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_128 : treeBlock 128 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_144 : treeBlock 144 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_160 : treeBlock 160 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_176 : treeBlock 176 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_192 : treeBlock 192 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_208 : treeBlock 208 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_224 : treeBlock 224 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_240 : treeBlock 240 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_256 : treeBlock 256 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_272 : treeBlock 272 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_288 : treeBlock 288 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_304 : treeBlock 304 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_320 : treeBlock 320 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_336 : treeBlock 336 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_352 : treeBlock 352 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_368 : treeBlock 368 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_384 : treeBlock 384 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_400 : treeBlock 400 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_416 : treeBlock 416 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_432 : treeBlock 432 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_448 : treeBlock 448 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_464 : treeBlock 464 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_480 : treeBlock 480 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_496 : treeBlock 496 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_512 : treeBlock 512 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_528 : treeBlock 528 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_544 : treeBlock 544 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_560 : treeBlock 560 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_576 : treeBlock 576 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_592 : treeBlock 592 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_608 : treeBlock 608 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_624 : treeBlock 624 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_640 : treeBlock 640 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_656 : treeBlock 656 16 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_672 : treeBlock 672 3 p15_60Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m1_0 : treeBlock 0 32 p15_60Check = true := @treeBlock_merge 0 16 16 p15_60Check p15_60NodeAll_0 p15_60NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m1_32 : treeBlock 32 32 p15_60Check = true := @treeBlock_merge 32 16 16 p15_60Check p15_60NodeAll_32 p15_60NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m1_64 : treeBlock 64 32 p15_60Check = true := @treeBlock_merge 64 16 16 p15_60Check p15_60NodeAll_64 p15_60NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m1_96 : treeBlock 96 32 p15_60Check = true := @treeBlock_merge 96 16 16 p15_60Check p15_60NodeAll_96 p15_60NodeAll_112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m1_128 : treeBlock 128 32 p15_60Check = true := @treeBlock_merge 128 16 16 p15_60Check p15_60NodeAll_128 p15_60NodeAll_144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m1_160 : treeBlock 160 32 p15_60Check = true := @treeBlock_merge 160 16 16 p15_60Check p15_60NodeAll_160 p15_60NodeAll_176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m1_192 : treeBlock 192 32 p15_60Check = true := @treeBlock_merge 192 16 16 p15_60Check p15_60NodeAll_192 p15_60NodeAll_208
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m1_224 : treeBlock 224 32 p15_60Check = true := @treeBlock_merge 224 16 16 p15_60Check p15_60NodeAll_224 p15_60NodeAll_240
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m1_256 : treeBlock 256 32 p15_60Check = true := @treeBlock_merge 256 16 16 p15_60Check p15_60NodeAll_256 p15_60NodeAll_272
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m1_288 : treeBlock 288 32 p15_60Check = true := @treeBlock_merge 288 16 16 p15_60Check p15_60NodeAll_288 p15_60NodeAll_304
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m1_320 : treeBlock 320 32 p15_60Check = true := @treeBlock_merge 320 16 16 p15_60Check p15_60NodeAll_320 p15_60NodeAll_336
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m1_352 : treeBlock 352 32 p15_60Check = true := @treeBlock_merge 352 16 16 p15_60Check p15_60NodeAll_352 p15_60NodeAll_368
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m1_384 : treeBlock 384 32 p15_60Check = true := @treeBlock_merge 384 16 16 p15_60Check p15_60NodeAll_384 p15_60NodeAll_400
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m1_416 : treeBlock 416 32 p15_60Check = true := @treeBlock_merge 416 16 16 p15_60Check p15_60NodeAll_416 p15_60NodeAll_432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m1_448 : treeBlock 448 32 p15_60Check = true := @treeBlock_merge 448 16 16 p15_60Check p15_60NodeAll_448 p15_60NodeAll_464
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m1_480 : treeBlock 480 32 p15_60Check = true := @treeBlock_merge 480 16 16 p15_60Check p15_60NodeAll_480 p15_60NodeAll_496
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m1_512 : treeBlock 512 32 p15_60Check = true := @treeBlock_merge 512 16 16 p15_60Check p15_60NodeAll_512 p15_60NodeAll_528
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m1_544 : treeBlock 544 32 p15_60Check = true := @treeBlock_merge 544 16 16 p15_60Check p15_60NodeAll_544 p15_60NodeAll_560
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m1_576 : treeBlock 576 32 p15_60Check = true := @treeBlock_merge 576 16 16 p15_60Check p15_60NodeAll_576 p15_60NodeAll_592
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m1_608 : treeBlock 608 32 p15_60Check = true := @treeBlock_merge 608 16 16 p15_60Check p15_60NodeAll_608 p15_60NodeAll_624
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m1_640 : treeBlock 640 32 p15_60Check = true := @treeBlock_merge 640 16 16 p15_60Check p15_60NodeAll_640 p15_60NodeAll_656
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m2_0 : treeBlock 0 64 p15_60Check = true := @treeBlock_merge 0 32 32 p15_60Check p15_60NodeAll_m1_0 p15_60NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m2_64 : treeBlock 64 64 p15_60Check = true := @treeBlock_merge 64 32 32 p15_60Check p15_60NodeAll_m1_64 p15_60NodeAll_m1_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m2_128 : treeBlock 128 64 p15_60Check = true := @treeBlock_merge 128 32 32 p15_60Check p15_60NodeAll_m1_128 p15_60NodeAll_m1_160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m2_192 : treeBlock 192 64 p15_60Check = true := @treeBlock_merge 192 32 32 p15_60Check p15_60NodeAll_m1_192 p15_60NodeAll_m1_224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m2_256 : treeBlock 256 64 p15_60Check = true := @treeBlock_merge 256 32 32 p15_60Check p15_60NodeAll_m1_256 p15_60NodeAll_m1_288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m2_320 : treeBlock 320 64 p15_60Check = true := @treeBlock_merge 320 32 32 p15_60Check p15_60NodeAll_m1_320 p15_60NodeAll_m1_352
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m2_384 : treeBlock 384 64 p15_60Check = true := @treeBlock_merge 384 32 32 p15_60Check p15_60NodeAll_m1_384 p15_60NodeAll_m1_416
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m2_448 : treeBlock 448 64 p15_60Check = true := @treeBlock_merge 448 32 32 p15_60Check p15_60NodeAll_m1_448 p15_60NodeAll_m1_480
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m2_512 : treeBlock 512 64 p15_60Check = true := @treeBlock_merge 512 32 32 p15_60Check p15_60NodeAll_m1_512 p15_60NodeAll_m1_544
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m2_576 : treeBlock 576 64 p15_60Check = true := @treeBlock_merge 576 32 32 p15_60Check p15_60NodeAll_m1_576 p15_60NodeAll_m1_608
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m2_640 : treeBlock 640 35 p15_60Check = true := @treeBlock_merge 640 32 3 p15_60Check p15_60NodeAll_m1_640 p15_60NodeAll_672
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m3_0 : treeBlock 0 128 p15_60Check = true := @treeBlock_merge 0 64 64 p15_60Check p15_60NodeAll_m2_0 p15_60NodeAll_m2_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m3_128 : treeBlock 128 128 p15_60Check = true := @treeBlock_merge 128 64 64 p15_60Check p15_60NodeAll_m2_128 p15_60NodeAll_m2_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m3_256 : treeBlock 256 128 p15_60Check = true := @treeBlock_merge 256 64 64 p15_60Check p15_60NodeAll_m2_256 p15_60NodeAll_m2_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m3_384 : treeBlock 384 128 p15_60Check = true := @treeBlock_merge 384 64 64 p15_60Check p15_60NodeAll_m2_384 p15_60NodeAll_m2_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m3_512 : treeBlock 512 128 p15_60Check = true := @treeBlock_merge 512 64 64 p15_60Check p15_60NodeAll_m2_512 p15_60NodeAll_m2_576
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m4_0 : treeBlock 0 256 p15_60Check = true := @treeBlock_merge 0 128 128 p15_60Check p15_60NodeAll_m3_0 p15_60NodeAll_m3_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m4_256 : treeBlock 256 256 p15_60Check = true := @treeBlock_merge 256 128 128 p15_60Check p15_60NodeAll_m3_256 p15_60NodeAll_m3_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m4_512 : treeBlock 512 163 p15_60Check = true := @treeBlock_merge 512 128 35 p15_60Check p15_60NodeAll_m3_512 p15_60NodeAll_m2_640
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m5_0 : treeBlock 0 512 p15_60Check = true := @treeBlock_merge 0 256 256 p15_60Check p15_60NodeAll_m4_0 p15_60NodeAll_m4_256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60NodeAll_m6_0 : treeBlock 0 675 p15_60Check = true := @treeBlock_merge 0 512 163 p15_60Check p15_60NodeAll_m5_0 p15_60NodeAll_m4_512
theorem p15_60NodeAll : treeBlock 0 675 p15_60Check = true := p15_60NodeAll_m6_0
theorem p15_60Roots : dagCheckRoots p15_60Mask p15_60Goal none (dagKnownCloses p15_60Goal p15_60Cuts) p15_60Witnesses (dagRef 675 p15_60States p15_60Moves p15_60Links 0) p15_60Stock 9 = true := p15_60RootAll
theorem p15_60Known : Known p15_60Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p7_44Lower) p13_56Lower) p14_60Lower) p11_52Lower) p14_28Lower) p15_52Lower) p15_56Lower) p7_28Lower) p15_44Lower) p13_60Lower) p11_60Lower) p7_60Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_60Lower : Lower p15_60Mask p15_60Stock p15_60Goal 10 := by
  apply lowerDag _ _ _ _ p15_60Autos _ _ _ p15_60Known _ p15_60Roots p15_60NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p15_60Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p31_60Mask : Word := 0x3cf3cf3c
abbrev p31_60Goal : Word := targetWord &&& p31_60Mask
def p31_60Stock := projectDAGStock p31_60Mask sBase [0, 1, 2, 3, 4, 8, 9, 10, 11]
def p31_60Fact : Bound := (p31_60Mask,p31_60Stock,11,p31_60Goal)
def p31_60Witnesses := unpackWitnesses p31_60Stock []
def p31_60Cuts : List Bound := [p15_60Fact]
def p31_60Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p31_60Data : Forest := fun _ => (0,0)
def p31_60States := dagTrace p31_60Mask p31_60Stock 10 p31_60Data
def p31_60MoveCert : List (DagMoveRecord 256) := []
def p31_60Moves := dagMoves p31_60MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_60Autos : DagMovesOK p31_60Mask p31_60Goal 256 p31_60Moves := dagMovesOfCheck (by decide +kernel)
def p31_60Sample : DagSample := (0,0)
def p31_60Tags : Nat → List DagSignals := fun _ => []
def p31_60Check := dagCheckNode p31_60Mask p31_60Goal none (dagKnownCloses p31_60Goal p31_60Cuts) 0 p31_60States p31_60Moves p31_60Links p31_60Sample p31_60Tags
def p31_60RootAt (token : Nat) : Bool :=
  let s := rootState p31_60Stock 10 token
  !dagAllowedRoot p31_60Witnesses s.2.1 || dagLocal p31_60Mask p31_60Goal none (dagKnownCloses p31_60Goal p31_60Cuts) s ||
  dagRef 0 p31_60States p31_60Moves p31_60Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_60RootAll_0 : treeBlock 0 64 p31_60RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_60RootAll_64 : treeBlock 64 64 p31_60RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_60RootAll_128 : treeBlock 128 64 p31_60RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_60RootAll_192 : treeBlock 192 64 p31_60RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_60RootAll_256 : treeBlock 256 64 p31_60RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_60RootAll_320 : treeBlock 320 64 p31_60RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_60RootAll_384 : treeBlock 384 64 p31_60RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_60RootAll_448 : treeBlock 448 64 p31_60RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_60RootAll_m1_0 : treeBlock 0 128 p31_60RootAt = true := @treeBlock_merge 0 64 64 p31_60RootAt p31_60RootAll_0 p31_60RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_60RootAll_m1_128 : treeBlock 128 128 p31_60RootAt = true := @treeBlock_merge 128 64 64 p31_60RootAt p31_60RootAll_128 p31_60RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_60RootAll_m1_256 : treeBlock 256 128 p31_60RootAt = true := @treeBlock_merge 256 64 64 p31_60RootAt p31_60RootAll_256 p31_60RootAll_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_60RootAll_m1_384 : treeBlock 384 128 p31_60RootAt = true := @treeBlock_merge 384 64 64 p31_60RootAt p31_60RootAll_384 p31_60RootAll_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_60RootAll_m2_0 : treeBlock 0 256 p31_60RootAt = true := @treeBlock_merge 0 128 128 p31_60RootAt p31_60RootAll_m1_0 p31_60RootAll_m1_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_60RootAll_m2_256 : treeBlock 256 256 p31_60RootAt = true := @treeBlock_merge 256 128 128 p31_60RootAt p31_60RootAll_m1_256 p31_60RootAll_m1_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_60RootAll_m3_0 : treeBlock 0 512 p31_60RootAt = true := @treeBlock_merge 0 256 256 p31_60RootAt p31_60RootAll_m2_0 p31_60RootAll_m2_256
theorem p31_60RootAll : treeBlock 0 512 p31_60RootAt = true := p31_60RootAll_m3_0
theorem p31_60NodeAll : treeBlock 0 0 p31_60Check = true := rfl
theorem p31_60Roots : dagCheckRoots p31_60Mask p31_60Goal none (dagKnownCloses p31_60Goal p31_60Cuts) p31_60Witnesses (dagRef 0 p31_60States p31_60Moves p31_60Links 0) p31_60Stock 10 = true := p31_60RootAll
theorem p31_60Known : Known p31_60Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p15_60Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_60Lower : Lower p31_60Mask p31_60Stock p31_60Goal 11 := by
  apply lowerDag _ _ _ _ p31_60Autos _ _ _ p31_60Known _ p31_60Roots p31_60NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p31_60Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p63_60Mask : Word := 0xf3cf3cf3c
abbrev p63_60Goal : Word := targetWord &&& p63_60Mask
def p63_60Stock := projectDAGStock p63_60Mask sBase [0, 1, 2, 3, 4, 5, 8, 9, 10, 11]
def p63_60Fact : Bound := (p63_60Mask,p63_60Stock,12,p63_60Goal)
def p63_60Witnesses := unpackWitnesses p63_60Stock []
def p63_60Cuts : List Bound := [p31_60Fact]
def p63_60Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p63_60Data : Forest := fun _ => (0,0)
def p63_60States := dagTrace p63_60Mask p63_60Stock 11 p63_60Data
def p63_60MoveCert : List (DagMoveRecord 256) := []
def p63_60Moves := dagMoves p63_60MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_60Autos : DagMovesOK p63_60Mask p63_60Goal 256 p63_60Moves := dagMovesOfCheck (by decide +kernel)
def p63_60Sample : DagSample := (0,0)
def p63_60Tags : Nat → List DagSignals := fun _ => []
def p63_60Check := dagCheckNode p63_60Mask p63_60Goal none (dagKnownCloses p63_60Goal p63_60Cuts) 0 p63_60States p63_60Moves p63_60Links p63_60Sample p63_60Tags
def p63_60RootAt (token : Nat) : Bool :=
  let s := rootState p63_60Stock 11 token
  !dagAllowedRoot p63_60Witnesses s.2.1 || dagLocal p63_60Mask p63_60Goal none (dagKnownCloses p63_60Goal p63_60Cuts) s ||
  dagRef 0 p63_60States p63_60Moves p63_60Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_60RootAll_0 : treeBlock 0 64 p63_60RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_60RootAll_64 : treeBlock 64 64 p63_60RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_60RootAll_128 : treeBlock 128 64 p63_60RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_60RootAll_192 : treeBlock 192 64 p63_60RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_60RootAll_256 : treeBlock 256 64 p63_60RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_60RootAll_320 : treeBlock 320 64 p63_60RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_60RootAll_384 : treeBlock 384 64 p63_60RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_60RootAll_448 : treeBlock 448 64 p63_60RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_60RootAll_512 : treeBlock 512 64 p63_60RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_60RootAll_576 : treeBlock 576 64 p63_60RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_60RootAll_640 : treeBlock 640 64 p63_60RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_60RootAll_704 : treeBlock 704 64 p63_60RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_60RootAll_768 : treeBlock 768 64 p63_60RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_60RootAll_832 : treeBlock 832 64 p63_60RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_60RootAll_896 : treeBlock 896 64 p63_60RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_60RootAll_960 : treeBlock 960 64 p63_60RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_60RootAll_m1_0 : treeBlock 0 128 p63_60RootAt = true := @treeBlock_merge 0 64 64 p63_60RootAt p63_60RootAll_0 p63_60RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_60RootAll_m1_128 : treeBlock 128 128 p63_60RootAt = true := @treeBlock_merge 128 64 64 p63_60RootAt p63_60RootAll_128 p63_60RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_60RootAll_m1_256 : treeBlock 256 128 p63_60RootAt = true := @treeBlock_merge 256 64 64 p63_60RootAt p63_60RootAll_256 p63_60RootAll_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_60RootAll_m1_384 : treeBlock 384 128 p63_60RootAt = true := @treeBlock_merge 384 64 64 p63_60RootAt p63_60RootAll_384 p63_60RootAll_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_60RootAll_m1_512 : treeBlock 512 128 p63_60RootAt = true := @treeBlock_merge 512 64 64 p63_60RootAt p63_60RootAll_512 p63_60RootAll_576
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_60RootAll_m1_640 : treeBlock 640 128 p63_60RootAt = true := @treeBlock_merge 640 64 64 p63_60RootAt p63_60RootAll_640 p63_60RootAll_704
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_60RootAll_m1_768 : treeBlock 768 128 p63_60RootAt = true := @treeBlock_merge 768 64 64 p63_60RootAt p63_60RootAll_768 p63_60RootAll_832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_60RootAll_m1_896 : treeBlock 896 128 p63_60RootAt = true := @treeBlock_merge 896 64 64 p63_60RootAt p63_60RootAll_896 p63_60RootAll_960
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_60RootAll_m2_0 : treeBlock 0 256 p63_60RootAt = true := @treeBlock_merge 0 128 128 p63_60RootAt p63_60RootAll_m1_0 p63_60RootAll_m1_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_60RootAll_m2_256 : treeBlock 256 256 p63_60RootAt = true := @treeBlock_merge 256 128 128 p63_60RootAt p63_60RootAll_m1_256 p63_60RootAll_m1_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_60RootAll_m2_512 : treeBlock 512 256 p63_60RootAt = true := @treeBlock_merge 512 128 128 p63_60RootAt p63_60RootAll_m1_512 p63_60RootAll_m1_640
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_60RootAll_m2_768 : treeBlock 768 256 p63_60RootAt = true := @treeBlock_merge 768 128 128 p63_60RootAt p63_60RootAll_m1_768 p63_60RootAll_m1_896
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_60RootAll_m3_0 : treeBlock 0 512 p63_60RootAt = true := @treeBlock_merge 0 256 256 p63_60RootAt p63_60RootAll_m2_0 p63_60RootAll_m2_256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_60RootAll_m3_512 : treeBlock 512 512 p63_60RootAt = true := @treeBlock_merge 512 256 256 p63_60RootAt p63_60RootAll_m2_512 p63_60RootAll_m2_768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_60RootAll_m4_0 : treeBlock 0 1024 p63_60RootAt = true := @treeBlock_merge 0 512 512 p63_60RootAt p63_60RootAll_m3_0 p63_60RootAll_m3_512
theorem p63_60RootAll : treeBlock 0 1024 p63_60RootAt = true := p63_60RootAll_m4_0
theorem p63_60NodeAll : treeBlock 0 0 p63_60Check = true := rfl
theorem p63_60Roots : dagCheckRoots p63_60Mask p63_60Goal none (dagKnownCloses p63_60Goal p63_60Cuts) p63_60Witnesses (dagRef 0 p63_60States p63_60Moves p63_60Links 0) p63_60Stock 11 = true := p63_60RootAll
theorem p63_60Known : Known p63_60Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p31_60Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_60Lower : Lower p63_60Mask p63_60Stock p63_60Goal 12 := by
  apply lowerDag _ _ _ _ p63_60Autos _ _ _ p63_60Known _ p63_60Roots p63_60NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p63_60Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p63_61Mask : Word := 0xf7df7df7d
abbrev p63_61Goal : Word := targetWord &&& p63_61Mask
def p63_61Stock := projectDAGStock p63_61Mask sBase [0, 1, 2, 3, 4, 5, 6, 8, 9, 10, 11]
def p63_61Fact : Bound := (p63_61Mask,p63_61Stock,13,p63_61Goal)
def p63_61Witnesses := unpackWitnesses p63_61Stock []
def p63_61Cuts : List Bound := [p63_60Fact]
def p63_61Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p63_61Data : Forest := fun _ => (0,0)
def p63_61States := dagTrace p63_61Mask p63_61Stock 12 p63_61Data
def p63_61MoveCert : List (DagMoveRecord 256) := []
def p63_61Moves := dagMoves p63_61MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61Autos : DagMovesOK p63_61Mask p63_61Goal 256 p63_61Moves := dagMovesOfCheck (by decide +kernel)
def p63_61Sample : DagSample := (0,0)
def p63_61Tags : Nat → List DagSignals := fun _ => []
def p63_61Check := dagCheckNode p63_61Mask p63_61Goal none (dagKnownCloses p63_61Goal p63_61Cuts) 0 p63_61States p63_61Moves p63_61Links p63_61Sample p63_61Tags
def p63_61RootAt (token : Nat) : Bool :=
  let s := rootState p63_61Stock 12 token
  !dagAllowedRoot p63_61Witnesses s.2.1 || dagLocal p63_61Mask p63_61Goal none (dagKnownCloses p63_61Goal p63_61Cuts) s ||
  dagRef 0 p63_61States p63_61Moves p63_61Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_0 : treeBlock 0 64 p63_61RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_64 : treeBlock 64 64 p63_61RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_128 : treeBlock 128 64 p63_61RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_192 : treeBlock 192 64 p63_61RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_256 : treeBlock 256 64 p63_61RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_320 : treeBlock 320 64 p63_61RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_384 : treeBlock 384 64 p63_61RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_448 : treeBlock 448 64 p63_61RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_512 : treeBlock 512 64 p63_61RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_576 : treeBlock 576 64 p63_61RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_640 : treeBlock 640 64 p63_61RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_704 : treeBlock 704 64 p63_61RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_768 : treeBlock 768 64 p63_61RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_832 : treeBlock 832 64 p63_61RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_896 : treeBlock 896 64 p63_61RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_960 : treeBlock 960 64 p63_61RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_1024 : treeBlock 1024 64 p63_61RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_1088 : treeBlock 1088 64 p63_61RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_1152 : treeBlock 1152 64 p63_61RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_1216 : treeBlock 1216 64 p63_61RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_1280 : treeBlock 1280 64 p63_61RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_1344 : treeBlock 1344 64 p63_61RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_1408 : treeBlock 1408 64 p63_61RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_1472 : treeBlock 1472 64 p63_61RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_1536 : treeBlock 1536 64 p63_61RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_1600 : treeBlock 1600 64 p63_61RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_1664 : treeBlock 1664 64 p63_61RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_1728 : treeBlock 1728 64 p63_61RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_1792 : treeBlock 1792 64 p63_61RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_1856 : treeBlock 1856 64 p63_61RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_1920 : treeBlock 1920 64 p63_61RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_1984 : treeBlock 1984 64 p63_61RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_m1_0 : treeBlock 0 128 p63_61RootAt = true := @treeBlock_merge 0 64 64 p63_61RootAt p63_61RootAll_0 p63_61RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_m1_128 : treeBlock 128 128 p63_61RootAt = true := @treeBlock_merge 128 64 64 p63_61RootAt p63_61RootAll_128 p63_61RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_m1_256 : treeBlock 256 128 p63_61RootAt = true := @treeBlock_merge 256 64 64 p63_61RootAt p63_61RootAll_256 p63_61RootAll_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_m1_384 : treeBlock 384 128 p63_61RootAt = true := @treeBlock_merge 384 64 64 p63_61RootAt p63_61RootAll_384 p63_61RootAll_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_m1_512 : treeBlock 512 128 p63_61RootAt = true := @treeBlock_merge 512 64 64 p63_61RootAt p63_61RootAll_512 p63_61RootAll_576
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_m1_640 : treeBlock 640 128 p63_61RootAt = true := @treeBlock_merge 640 64 64 p63_61RootAt p63_61RootAll_640 p63_61RootAll_704
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_m1_768 : treeBlock 768 128 p63_61RootAt = true := @treeBlock_merge 768 64 64 p63_61RootAt p63_61RootAll_768 p63_61RootAll_832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_m1_896 : treeBlock 896 128 p63_61RootAt = true := @treeBlock_merge 896 64 64 p63_61RootAt p63_61RootAll_896 p63_61RootAll_960
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_m1_1024 : treeBlock 1024 128 p63_61RootAt = true := @treeBlock_merge 1024 64 64 p63_61RootAt p63_61RootAll_1024 p63_61RootAll_1088
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_m1_1152 : treeBlock 1152 128 p63_61RootAt = true := @treeBlock_merge 1152 64 64 p63_61RootAt p63_61RootAll_1152 p63_61RootAll_1216
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_m1_1280 : treeBlock 1280 128 p63_61RootAt = true := @treeBlock_merge 1280 64 64 p63_61RootAt p63_61RootAll_1280 p63_61RootAll_1344
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_m1_1408 : treeBlock 1408 128 p63_61RootAt = true := @treeBlock_merge 1408 64 64 p63_61RootAt p63_61RootAll_1408 p63_61RootAll_1472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_m1_1536 : treeBlock 1536 128 p63_61RootAt = true := @treeBlock_merge 1536 64 64 p63_61RootAt p63_61RootAll_1536 p63_61RootAll_1600
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_m1_1664 : treeBlock 1664 128 p63_61RootAt = true := @treeBlock_merge 1664 64 64 p63_61RootAt p63_61RootAll_1664 p63_61RootAll_1728
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_m1_1792 : treeBlock 1792 128 p63_61RootAt = true := @treeBlock_merge 1792 64 64 p63_61RootAt p63_61RootAll_1792 p63_61RootAll_1856
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_m1_1920 : treeBlock 1920 128 p63_61RootAt = true := @treeBlock_merge 1920 64 64 p63_61RootAt p63_61RootAll_1920 p63_61RootAll_1984
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_m2_0 : treeBlock 0 256 p63_61RootAt = true := @treeBlock_merge 0 128 128 p63_61RootAt p63_61RootAll_m1_0 p63_61RootAll_m1_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_m2_256 : treeBlock 256 256 p63_61RootAt = true := @treeBlock_merge 256 128 128 p63_61RootAt p63_61RootAll_m1_256 p63_61RootAll_m1_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_m2_512 : treeBlock 512 256 p63_61RootAt = true := @treeBlock_merge 512 128 128 p63_61RootAt p63_61RootAll_m1_512 p63_61RootAll_m1_640
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_m2_768 : treeBlock 768 256 p63_61RootAt = true := @treeBlock_merge 768 128 128 p63_61RootAt p63_61RootAll_m1_768 p63_61RootAll_m1_896
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_m2_1024 : treeBlock 1024 256 p63_61RootAt = true := @treeBlock_merge 1024 128 128 p63_61RootAt p63_61RootAll_m1_1024 p63_61RootAll_m1_1152
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_m2_1280 : treeBlock 1280 256 p63_61RootAt = true := @treeBlock_merge 1280 128 128 p63_61RootAt p63_61RootAll_m1_1280 p63_61RootAll_m1_1408
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_m2_1536 : treeBlock 1536 256 p63_61RootAt = true := @treeBlock_merge 1536 128 128 p63_61RootAt p63_61RootAll_m1_1536 p63_61RootAll_m1_1664
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_m2_1792 : treeBlock 1792 256 p63_61RootAt = true := @treeBlock_merge 1792 128 128 p63_61RootAt p63_61RootAll_m1_1792 p63_61RootAll_m1_1920
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_m3_0 : treeBlock 0 512 p63_61RootAt = true := @treeBlock_merge 0 256 256 p63_61RootAt p63_61RootAll_m2_0 p63_61RootAll_m2_256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_m3_512 : treeBlock 512 512 p63_61RootAt = true := @treeBlock_merge 512 256 256 p63_61RootAt p63_61RootAll_m2_512 p63_61RootAll_m2_768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_m3_1024 : treeBlock 1024 512 p63_61RootAt = true := @treeBlock_merge 1024 256 256 p63_61RootAt p63_61RootAll_m2_1024 p63_61RootAll_m2_1280
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_m3_1536 : treeBlock 1536 512 p63_61RootAt = true := @treeBlock_merge 1536 256 256 p63_61RootAt p63_61RootAll_m2_1536 p63_61RootAll_m2_1792
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_m4_0 : treeBlock 0 1024 p63_61RootAt = true := @treeBlock_merge 0 512 512 p63_61RootAt p63_61RootAll_m3_0 p63_61RootAll_m3_512
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_m4_1024 : treeBlock 1024 1024 p63_61RootAt = true := @treeBlock_merge 1024 512 512 p63_61RootAt p63_61RootAll_m3_1024 p63_61RootAll_m3_1536
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61RootAll_m5_0 : treeBlock 0 2048 p63_61RootAt = true := @treeBlock_merge 0 1024 1024 p63_61RootAt p63_61RootAll_m4_0 p63_61RootAll_m4_1024
theorem p63_61RootAll : treeBlock 0 2048 p63_61RootAt = true := p63_61RootAll_m5_0
theorem p63_61NodeAll : treeBlock 0 0 p63_61Check = true := rfl
theorem p63_61Roots : dagCheckRoots p63_61Mask p63_61Goal none (dagKnownCloses p63_61Goal p63_61Cuts) p63_61Witnesses (dagRef 0 p63_61States p63_61Moves p63_61Links 0) p63_61Stock 12 = true := p63_61RootAll
theorem p63_61Known : Known p63_61Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p63_60Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_61Lower : Lower p63_61Mask p63_61Stock p63_61Goal 13 := by
  apply lowerDag _ _ _ _ p63_61Autos _ _ _ p63_61Known _ p63_61Roots p63_61NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p63_61Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def prootMask : Word := 0xfffffffff
abbrev prootGoal : Word := targetWord &&& prootMask
def prootStock := projectDAGStock prootMask sBase [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
def prootFact : Bound := (prootMask,prootStock,14,prootGoal)
def prootWitnesses := unpackWitnesses prootStock []
def prootCuts : List Bound := [p63_61Fact]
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
theorem prootKnown : Known prootCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p63_61Lower)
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

def exampleCircuit : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [2, 9]⟩, ⟨.and, [3, 11]⟩, ⟨.or, [15, 13]⟩, ⟨.or, [12, 10]⟩, ⟨.or, [14, 7]⟩, ⟨.or, [17, 11]⟩, ⟨.or, [14, 19]⟩, ⟨.and, [16, 20]⟩, ⟨.or, [21, 6]⟩, ⟨.or, [19, 5]⟩, ⟨.and, [18, 23]⟩, ⟨.or, [22, 24]⟩], 25⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exactLower (C : PEqualNP.CircuitLowerBounds.Circuit) (hf : PEqualNP.MetaComplexity.Monotone2 C)
    (hr : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12071689807 (6 * i.val + j.val)) C) : 14 ≤ C.size := by
  let raw : List (BitVec 36) := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820]
  let target : BitVec 36 := 0x2cf875e4f
  have lower : Lower (fullMask 36) (raw.map BitVec.toNat) target.toNat 14 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) prootLower
  have hf2 : PEqualNP.MetaComplexity.FanInTwo C := by
    intro g hg
    have h := hf g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
    exact ⟨by tauto, h.2⟩
  exact promLower raw target 14 _ (by decide +kernel) (by decide +kernel) lower C hf2 hf hr

end PEqualNP.Outside.V_meta_124396__k14

open PEqualNP.Outside.V_meta_124396__k14 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124396__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12071689807 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 12071689807 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨exampleCircuit, ?_, ?_, ?_, ?_⟩, fun C hf _ hr => exactLower C hf hr⟩
  · simp [exampleCircuit, PEqualNP.MetaComplexity.Monotone2]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
