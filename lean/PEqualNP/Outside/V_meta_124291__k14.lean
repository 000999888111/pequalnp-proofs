import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.V_meta_124291__k14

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
def targetWord : Word := 0x1e46082b0

def p42_14Mask : Word := 0x380380380
abbrev p42_14Goal : Word := targetWord &&& p42_14Mask
def p42_14Stock := projectDAGStock p42_14Mask sBase [1, 3, 5, 7, 8, 9]
def p42_14Fact : Bound := (p42_14Mask,p42_14Stock,7,p42_14Goal)
def p42_14Witnesses := unpackWitnesses p42_14Stock []
def p42_14Cuts : List Bound := []
def p42_14Links : DagLinks := dagLookupLinks 0x18e0c7063831c18e0c7063831c18e0c706307143881c30e1070437e2be0de86f03742ba05d02e81740ba05c0adc36c1b605b02d816c0b605b02d05661b20d902c81640b205902c81640b015786bc15c1aa2540a9c34c1a31d00e7c3383991ca924c52228f145922450e285142060c3060830400df84f637a0bc85e02f00770ba0dc46de26e0b685a86d21680b401946c43610af89744b815b0ac89548a244d22034eca6c53411908b4a52427110987c43641530890060001 0x1b4c7360086d31cda639b0073580e6b01cd4021ac043500e6b01cde639b8073698e6c01cdac51b18a3500e6b010d4c51a4ca2d1945931ca26397c0931b1465328aa639900a2c9945a31cd003958c72db135931d8e03b658a2d19466028d00391cca2718e46010be04d9c07b300963628aa65194c73200e63934a8639898d2a19461634a605180ca2e98e5f028b8021798d250085d6349605170cd250144f028ac6516cc9ac98f47011b526945892d31459328b00515d8d2b19456934aac495589a918ece01dab26950c72980e52934a2c49400a27b1a4e3288e63910042749a4c0249804d2407a68094c63496051280424b1a48634866611cca23014430348ac69118d218184294082c48a0cd1318e31330806508cc71f8143e6305466888ca0c81a3e9327ac52c4cc9e1953b32974650e4c79298ea131c70054dc0a5b014140116b280d18d1019a3331c64038c5901819a2f3282e068b80416b201d0345928090cd15b1b2a63552c6898ca89008a89344ec8098cd0b01a25940486688d8d9131aa163440c4a7cca4d8149e6403a06872500d99a1231c22020698d8cb1a986342e064580a8a809146402667848cd0881a109351ec84399046b200c6311667c28cd8499a883340e65418ca42994040360606a080d008088003f 13 5 12 7 0 6
def p42_14Data : Forest := fun i => decodeNode 7 19 0x31cb8039718a2ab14540109ac5130ca2580e3901e6e024dcc71b00e369346ac68d18d199943202864c68c58d1819a2f32654c50a0ca14014286344f268964d1098e2101c432688189100141f6343d26870048cb1a1802830020618d0bb1a163282a050558d09b1a12030252804589089941002821264398a471950e3291c65038c7870150e0291c0503a5006b1a0d31c1a03835900619a0c32818020319005ca00a63612c6a258d04c9a086401066822500399a076360cc6a198d03312863290cc80140d02ca00433408c6c0d8d41b1a03032060540c0481b200233c04668080d0149a8164202c82059000b188133e0266c04cd4099a0132a0265204ca0081b010350206804044081f80 i
def p42_14States := dagTrace p42_14Mask p42_14Stock 6 p42_14Data
def p42_14MoveCert : List (DagMoveRecord 256) := []
def p42_14Moves := dagMoves p42_14MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_14Autos : DagMovesOK p42_14Mask p42_14Goal 256 p42_14Moves := dagMovesOfCheck (by decide +kernel)
def p42_14Sample : DagSample := (0x102009854280710854421f0402442200981c42090401c261f,11)
def p42_14Tags := dagTraceTags p42_14Mask 11 (dagTagBases p42_14Stock 0x1524102971454012e 0x6a52241235184c22 11) 6 p42_14Data
def p42_14Check := dagCheckNode p42_14Mask p42_14Goal none (dagKnownCloses p42_14Goal p42_14Cuts) 112 p42_14States p42_14Moves p42_14Links p42_14Sample p42_14Tags
def p42_14RootAt (token : Nat) : Bool :=
  let s := rootState p42_14Stock 6 token
  !dagAllowedRoot p42_14Witnesses s.2.1 || dagLocal p42_14Mask p42_14Goal none (dagKnownCloses p42_14Goal p42_14Cuts) s ||
  dagRef 112 p42_14States p42_14Moves p42_14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_14RootAll_0 : treeBlock 0 64 p42_14RootAt = true := by decide +kernel
theorem p42_14RootAll : treeBlock 0 64 p42_14RootAt = true := p42_14RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_14NodeAll_0 : treeBlock 0 16 p42_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_14NodeAll_16 : treeBlock 16 16 p42_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_14NodeAll_32 : treeBlock 32 16 p42_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_14NodeAll_48 : treeBlock 48 16 p42_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_14NodeAll_64 : treeBlock 64 16 p42_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_14NodeAll_80 : treeBlock 80 16 p42_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_14NodeAll_96 : treeBlock 96 16 p42_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_14NodeAll_m1_0 : treeBlock 0 32 p42_14Check = true := @treeBlock_merge 0 16 16 p42_14Check p42_14NodeAll_0 p42_14NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_14NodeAll_m1_32 : treeBlock 32 32 p42_14Check = true := @treeBlock_merge 32 16 16 p42_14Check p42_14NodeAll_32 p42_14NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_14NodeAll_m1_64 : treeBlock 64 32 p42_14Check = true := @treeBlock_merge 64 16 16 p42_14Check p42_14NodeAll_64 p42_14NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_14NodeAll_m2_0 : treeBlock 0 64 p42_14Check = true := @treeBlock_merge 0 32 32 p42_14Check p42_14NodeAll_m1_0 p42_14NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_14NodeAll_m2_64 : treeBlock 64 48 p42_14Check = true := @treeBlock_merge 64 32 16 p42_14Check p42_14NodeAll_m1_64 p42_14NodeAll_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_14NodeAll_m3_0 : treeBlock 0 112 p42_14Check = true := @treeBlock_merge 0 64 48 p42_14Check p42_14NodeAll_m2_0 p42_14NodeAll_m2_64
theorem p42_14NodeAll : treeBlock 0 112 p42_14Check = true := p42_14NodeAll_m3_0
theorem p42_14Roots : dagCheckRoots p42_14Mask p42_14Goal none (dagKnownCloses p42_14Goal p42_14Cuts) p42_14Witnesses (dagRef 112 p42_14States p42_14Moves p42_14Links 0) p42_14Stock 6 = true := p42_14RootAll
theorem p42_14Known : Known p42_14Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_14Lower : Lower p42_14Mask p42_14Stock p42_14Goal 7 := by
  apply lowerDag _ _ _ _ p42_14Autos _ _ _ p42_14Known _ p42_14Roots p42_14NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p58_14Mask : Word := 0x38e380380
abbrev p58_14Goal : Word := targetWord &&& p58_14Mask
def p58_14Stock := projectDAGStock p58_14Mask sBase [1, 3, 4, 5, 7, 8, 9]
def p58_14Fact : Bound := (p58_14Mask,p58_14Stock,8,p58_14Goal)
def p58_14Witnesses := unpackWitnesses p58_14Stock []
def p58_14Cuts : List Bound := [p42_14Fact]
def p58_14Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p58_14Data : Forest := fun _ => (0,0)
def p58_14States := dagTrace p58_14Mask p58_14Stock 7 p58_14Data
def p58_14MoveCert : List (DagMoveRecord 256) := []
def p58_14Moves := dagMoves p58_14MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_14Autos : DagMovesOK p58_14Mask p58_14Goal 256 p58_14Moves := dagMovesOfCheck (by decide +kernel)
def p58_14Sample : DagSample := (0,0)
def p58_14Tags : Nat → List DagSignals := fun _ => []
def p58_14Check := dagCheckNode p58_14Mask p58_14Goal none (dagKnownCloses p58_14Goal p58_14Cuts) 0 p58_14States p58_14Moves p58_14Links p58_14Sample p58_14Tags
def p58_14RootAt (token : Nat) : Bool :=
  let s := rootState p58_14Stock 7 token
  !dagAllowedRoot p58_14Witnesses s.2.1 || dagLocal p58_14Mask p58_14Goal none (dagKnownCloses p58_14Goal p58_14Cuts) s ||
  dagRef 0 p58_14States p58_14Moves p58_14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_14RootAll_0 : treeBlock 0 64 p58_14RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_14RootAll_64 : treeBlock 64 64 p58_14RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_14RootAll_m1_0 : treeBlock 0 128 p58_14RootAt = true := @treeBlock_merge 0 64 64 p58_14RootAt p58_14RootAll_0 p58_14RootAll_64
theorem p58_14RootAll : treeBlock 0 128 p58_14RootAt = true := p58_14RootAll_m1_0
theorem p58_14NodeAll : treeBlock 0 0 p58_14Check = true := rfl
theorem p58_14Roots : dagCheckRoots p58_14Mask p58_14Goal none (dagKnownCloses p58_14Goal p58_14Cuts) p58_14Witnesses (dagRef 0 p58_14States p58_14Moves p58_14Links 0) p58_14Stock 7 = true := p58_14RootAll
theorem p58_14Known : Known p58_14Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p42_14Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_14Lower : Lower p58_14Mask p58_14Stock p58_14Goal 8 := by
  apply lowerDag _ _ _ _ p58_14Autos _ _ _ p58_14Known _ p58_14Roots p58_14NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p58_14Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p58_30Mask : Word := 0x79e780780
abbrev p58_30Goal : Word := targetWord &&& p58_30Mask
def p58_30Stock := projectDAGStock p58_30Mask sBase [1, 3, 4, 5, 7, 8, 9, 10]
def p58_30Fact : Bound := (p58_30Mask,p58_30Stock,9,p58_30Goal)
def p58_30Witnesses := unpackWitnesses p58_30Stock []
def p58_30Cuts : List Bound := [p58_14Fact]
def p58_30Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p58_30Data : Forest := fun _ => (0,0)
def p58_30States := dagTrace p58_30Mask p58_30Stock 8 p58_30Data
def p58_30MoveCert : List (DagMoveRecord 256) := []
def p58_30Moves := dagMoves p58_30MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_30Autos : DagMovesOK p58_30Mask p58_30Goal 256 p58_30Moves := dagMovesOfCheck (by decide +kernel)
def p58_30Sample : DagSample := (0,0)
def p58_30Tags : Nat → List DagSignals := fun _ => []
def p58_30Check := dagCheckNode p58_30Mask p58_30Goal none (dagKnownCloses p58_30Goal p58_30Cuts) 0 p58_30States p58_30Moves p58_30Links p58_30Sample p58_30Tags
def p58_30RootAt (token : Nat) : Bool :=
  let s := rootState p58_30Stock 8 token
  !dagAllowedRoot p58_30Witnesses s.2.1 || dagLocal p58_30Mask p58_30Goal none (dagKnownCloses p58_30Goal p58_30Cuts) s ||
  dagRef 0 p58_30States p58_30Moves p58_30Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_30RootAll_0 : treeBlock 0 64 p58_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_30RootAll_64 : treeBlock 64 64 p58_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_30RootAll_128 : treeBlock 128 64 p58_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_30RootAll_192 : treeBlock 192 64 p58_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_30RootAll_m1_0 : treeBlock 0 128 p58_30RootAt = true := @treeBlock_merge 0 64 64 p58_30RootAt p58_30RootAll_0 p58_30RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_30RootAll_m1_128 : treeBlock 128 128 p58_30RootAt = true := @treeBlock_merge 128 64 64 p58_30RootAt p58_30RootAll_128 p58_30RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_30RootAll_m2_0 : treeBlock 0 256 p58_30RootAt = true := @treeBlock_merge 0 128 128 p58_30RootAt p58_30RootAll_m1_0 p58_30RootAll_m1_128
theorem p58_30RootAll : treeBlock 0 256 p58_30RootAt = true := p58_30RootAll_m2_0
theorem p58_30NodeAll : treeBlock 0 0 p58_30Check = true := rfl
theorem p58_30Roots : dagCheckRoots p58_30Mask p58_30Goal none (dagKnownCloses p58_30Goal p58_30Cuts) p58_30Witnesses (dagRef 0 p58_30States p58_30Moves p58_30Links 0) p58_30Stock 8 = true := p58_30RootAll
theorem p58_30Known : Known p58_30Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p58_14Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_30Lower : Lower p58_30Mask p58_30Stock p58_30Goal 9 := by
  apply lowerDag _ _ _ _ p58_30Autos _ _ _ p58_30Known _ p58_30Roots p58_30NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p58_30Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p11_26Mask : Word := 0x68069a
abbrev p11_26Goal : Word := targetWord &&& p11_26Mask
def p11_26Stock := projectDAGStock p11_26Mask sBase [0, 1, 3, 7, 9, 10]
def p11_26Fact : Bound := (p11_26Mask,p11_26Stock,7,p11_26Goal)
def p11_26Witnesses := unpackWitnesses p11_26Stock []
def p11_26Cuts : List Bound := []
def p11_26Links : DagLinks := dagLookupLinks 0x5b02d816c0b605b02d816c0b605b02d816a1b40d986c83602ae15686b03561aa0d486a03500a805402a01500a80530a943481a405202901480a215102881440a2051028434019f0cf82707342990cc066012c2950c90e3c7164891438a1450437e23e09e84f027613a85c86e21700b709b80da16a1b38d982ca1640b185882c406202f8d782ba15b12c89548a624f224991488243469794a8a4c42410f187043421528890060001 0x3100e61010c4021840a3181465010c80519407321946501ccac5190073180e63028c405184043100e61028c00517c072601446010ae031780aab80d5d01280c6178072e814560249c0690c042280e3e03496050f4072e0154d01eac01d68cd2d99449034b002168cd2380e593289003960cd2381457328a206950072b31453034a405154072a31453034a2639480d2899a500289c0693006278144e9349ac510c0a2201a4b028940693006248184b6299264b280a6499a480288e039180a22b1444034880690c0d218153e01e8401d058a1f014406247e038f98d1e98e3334078630980d0c00e3b33438038c4cd098202202824038e8ca9c994b83286e06cac099b00f3562854078800d0b814349345e6607c100b01a3393664c54c58a583142f3254806c8c0d4f01a1b02a34052540a0880f2a00e5ec80b8cd169941d03458020ad8a151a029034500509c071349a25628306509010119a01903444c5284ca5001b1f0353c06874094e3141b04034680640d0c1951331e2e06c580d4a81a14c3c26c8048c70881a109361ec54398a46b140c3421668228d0049928803e0e06c180d4281a0402a06052080a0080f0003f 13 5 12 7 0 6
def p11_26Data : Forest := fun i => decodeNode 7 19 0x18a2a00e53028a2039240a240144301c86038e00a1b8153132860668bcca1719a2d32858c50ac0715b142a03454068a4cd14014280284d268958a1280c226293e0527ccd0f0141e01c3c050758a0e01a1a02a2c01c598a0ab121301c26c6848c70918c113342065438ca471940e0361c03c398a06c9a0c93616c542d8a45b140b6401466828ca050080a62812680240d048140901c13268218a04020083400ec5218ca4301b060350c068180943314050400a680100d02195030360606a0c0d01e1e0264004638080d0149b0162a02c52058a009a1013410268004c94081f010360206a040d00815010290205004078081f80 i
def p11_26States := dagTrace p11_26Mask p11_26Stock 6 p11_26Data
def p11_26MoveCert : List (DagMoveRecord 256) := []
def p11_26Moves := dagMoves p11_26MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_26Autos : DagMovesOK p11_26Mask p11_26Goal 256 p11_26Moves := dagMovesOfCheck (by decide +kernel)
def p11_26Sample : DagSample := (0x2150181014070505806090981c2615050101409098580615,11)
def p11_26Tags := dagTraceTags p11_26Mask 11 (dagTagBases p11_26Stock 0x14545524124cb2208 0xc62418640c8c6641 11) 6 p11_26Data
def p11_26Check := dagCheckNode p11_26Mask p11_26Goal none (dagKnownCloses p11_26Goal p11_26Cuts) 102 p11_26States p11_26Moves p11_26Links p11_26Sample p11_26Tags
def p11_26RootAt (token : Nat) : Bool :=
  let s := rootState p11_26Stock 6 token
  !dagAllowedRoot p11_26Witnesses s.2.1 || dagLocal p11_26Mask p11_26Goal none (dagKnownCloses p11_26Goal p11_26Cuts) s ||
  dagRef 102 p11_26States p11_26Moves p11_26Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_26RootAll_0 : treeBlock 0 64 p11_26RootAt = true := by decide +kernel
theorem p11_26RootAll : treeBlock 0 64 p11_26RootAt = true := p11_26RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_26NodeAll_0 : treeBlock 0 16 p11_26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_26NodeAll_16 : treeBlock 16 16 p11_26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_26NodeAll_32 : treeBlock 32 16 p11_26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_26NodeAll_48 : treeBlock 48 16 p11_26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_26NodeAll_64 : treeBlock 64 16 p11_26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_26NodeAll_80 : treeBlock 80 16 p11_26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_26NodeAll_96 : treeBlock 96 6 p11_26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_26NodeAll_m1_0 : treeBlock 0 32 p11_26Check = true := @treeBlock_merge 0 16 16 p11_26Check p11_26NodeAll_0 p11_26NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_26NodeAll_m1_32 : treeBlock 32 32 p11_26Check = true := @treeBlock_merge 32 16 16 p11_26Check p11_26NodeAll_32 p11_26NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_26NodeAll_m1_64 : treeBlock 64 32 p11_26Check = true := @treeBlock_merge 64 16 16 p11_26Check p11_26NodeAll_64 p11_26NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_26NodeAll_m2_0 : treeBlock 0 64 p11_26Check = true := @treeBlock_merge 0 32 32 p11_26Check p11_26NodeAll_m1_0 p11_26NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_26NodeAll_m2_64 : treeBlock 64 38 p11_26Check = true := @treeBlock_merge 64 32 6 p11_26Check p11_26NodeAll_m1_64 p11_26NodeAll_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_26NodeAll_m3_0 : treeBlock 0 102 p11_26Check = true := @treeBlock_merge 0 64 38 p11_26Check p11_26NodeAll_m2_0 p11_26NodeAll_m2_64
theorem p11_26NodeAll : treeBlock 0 102 p11_26Check = true := p11_26NodeAll_m3_0
theorem p11_26Roots : dagCheckRoots p11_26Mask p11_26Goal none (dagKnownCloses p11_26Goal p11_26Cuts) p11_26Witnesses (dagRef 102 p11_26States p11_26Moves p11_26Links 0) p11_26Stock 6 = true := p11_26RootAll
theorem p11_26Known : Known p11_26Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_26Lower : Lower p11_26Mask p11_26Stock p11_26Goal 7 := by
  apply lowerDag _ _ _ _ p11_26Autos _ _ _ p11_26Known _ p11_26Roots p11_26NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p43_26Mask : Word := 0x68068069a
abbrev p43_26Goal : Word := targetWord &&& p43_26Mask
def p43_26Stock := projectDAGStock p43_26Mask sBase [0, 1, 3, 5, 7, 9, 10]
def p43_26Fact : Bound := (p43_26Mask,p43_26Stock,8,p43_26Goal)
def p43_26Witnesses := unpackWitnesses p43_26Stock []
def p43_26Cuts : List Bound := [p11_26Fact]
def p43_26Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p43_26Data : Forest := fun _ => (0,0)
def p43_26States := dagTrace p43_26Mask p43_26Stock 7 p43_26Data
def p43_26MoveCert : List (DagMoveRecord 256) := []
def p43_26Moves := dagMoves p43_26MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p43_26Autos : DagMovesOK p43_26Mask p43_26Goal 256 p43_26Moves := dagMovesOfCheck (by decide +kernel)
def p43_26Sample : DagSample := (0,0)
def p43_26Tags : Nat → List DagSignals := fun _ => []
def p43_26Check := dagCheckNode p43_26Mask p43_26Goal none (dagKnownCloses p43_26Goal p43_26Cuts) 0 p43_26States p43_26Moves p43_26Links p43_26Sample p43_26Tags
def p43_26RootAt (token : Nat) : Bool :=
  let s := rootState p43_26Stock 7 token
  !dagAllowedRoot p43_26Witnesses s.2.1 || dagLocal p43_26Mask p43_26Goal none (dagKnownCloses p43_26Goal p43_26Cuts) s ||
  dagRef 0 p43_26States p43_26Moves p43_26Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p43_26RootAll_0 : treeBlock 0 64 p43_26RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p43_26RootAll_64 : treeBlock 64 64 p43_26RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p43_26RootAll_m1_0 : treeBlock 0 128 p43_26RootAt = true := @treeBlock_merge 0 64 64 p43_26RootAt p43_26RootAll_0 p43_26RootAll_64
theorem p43_26RootAll : treeBlock 0 128 p43_26RootAt = true := p43_26RootAll_m1_0
theorem p43_26NodeAll : treeBlock 0 0 p43_26Check = true := rfl
theorem p43_26Roots : dagCheckRoots p43_26Mask p43_26Goal none (dagKnownCloses p43_26Goal p43_26Cuts) p43_26Witnesses (dagRef 0 p43_26States p43_26Moves p43_26Links 0) p43_26Stock 7 = true := p43_26RootAll
theorem p43_26Known : Known p43_26Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p11_26Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p43_26Lower : Lower p43_26Mask p43_26Stock p43_26Goal 8 := by
  apply lowerDag _ _ _ _ p43_26Autos _ _ _ p43_26Known _ p43_26Roots p43_26NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p43_26Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p43_30Mask : Word := 0x78078079e
abbrev p43_30Goal : Word := targetWord &&& p43_30Mask
def p43_30Stock := projectDAGStock p43_30Mask sBase [0, 1, 3, 5, 7, 8, 9, 10]
def p43_30Fact : Bound := (p43_30Mask,p43_30Stock,9,p43_30Goal)
def p43_30Witnesses := unpackWitnesses p43_30Stock []
def p43_30Cuts : List Bound := [p43_26Fact]
def p43_30Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p43_30Data : Forest := fun _ => (0,0)
def p43_30States := dagTrace p43_30Mask p43_30Stock 8 p43_30Data
def p43_30MoveCert : List (DagMoveRecord 256) := []
def p43_30Moves := dagMoves p43_30MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p43_30Autos : DagMovesOK p43_30Mask p43_30Goal 256 p43_30Moves := dagMovesOfCheck (by decide +kernel)
def p43_30Sample : DagSample := (0,0)
def p43_30Tags : Nat → List DagSignals := fun _ => []
def p43_30Check := dagCheckNode p43_30Mask p43_30Goal none (dagKnownCloses p43_30Goal p43_30Cuts) 0 p43_30States p43_30Moves p43_30Links p43_30Sample p43_30Tags
def p43_30RootAt (token : Nat) : Bool :=
  let s := rootState p43_30Stock 8 token
  !dagAllowedRoot p43_30Witnesses s.2.1 || dagLocal p43_30Mask p43_30Goal none (dagKnownCloses p43_30Goal p43_30Cuts) s ||
  dagRef 0 p43_30States p43_30Moves p43_30Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p43_30RootAll_0 : treeBlock 0 64 p43_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p43_30RootAll_64 : treeBlock 64 64 p43_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p43_30RootAll_128 : treeBlock 128 64 p43_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p43_30RootAll_192 : treeBlock 192 64 p43_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p43_30RootAll_m1_0 : treeBlock 0 128 p43_30RootAt = true := @treeBlock_merge 0 64 64 p43_30RootAt p43_30RootAll_0 p43_30RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p43_30RootAll_m1_128 : treeBlock 128 128 p43_30RootAt = true := @treeBlock_merge 128 64 64 p43_30RootAt p43_30RootAll_128 p43_30RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p43_30RootAll_m2_0 : treeBlock 0 256 p43_30RootAt = true := @treeBlock_merge 0 128 128 p43_30RootAt p43_30RootAll_m1_0 p43_30RootAll_m1_128
theorem p43_30RootAll : treeBlock 0 256 p43_30RootAt = true := p43_30RootAll_m2_0
theorem p43_30NodeAll : treeBlock 0 0 p43_30Check = true := rfl
theorem p43_30Roots : dagCheckRoots p43_30Mask p43_30Goal none (dagKnownCloses p43_30Goal p43_30Cuts) p43_30Witnesses (dagRef 0 p43_30States p43_30Moves p43_30Links 0) p43_30Stock 8 = true := p43_30RootAll
theorem p43_30Known : Known p43_30Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p43_26Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p43_30Lower : Lower p43_30Mask p43_30Stock p43_30Goal 9 := by
  apply lowerDag _ _ _ _ p43_30Autos _ _ _ p43_30Known _ p43_30Roots p43_30NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p43_30Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p50_14Mask : Word := 0x38e000380
abbrev p50_14Goal : Word := targetWord &&& p50_14Mask
def p50_14Stock := projectDAGStock p50_14Mask sBase [1, 4, 5, 7, 8, 9]
def p50_14Fact : Bound := (p50_14Mask,p50_14Stock,7,p50_14Goal)
def p50_14Witnesses := unpackWitnesses p50_14Stock []
def p50_14Cuts : List Bound := []
def p50_14Links : DagLinks := dagLookupLinks 0x16e0b705b82dc16e0b705b82dc16e0b705a8ad03661b20d902c81640b205902c43601af0d782bc15c1ad0d606b01542aa05502a81540aa0540aa01500a80530a943481a30d1068434019e14e86703380991cc06547262911478a3451818b0c5062430e2860c2860c50037e13e09e84f217903c81e40f20780bb09d42e436f1b591a82d21661b18d882be35d12c91548a624f224991c48a24029d94dc86a22f3159098a4441e208b4060001 0x19c0a310086201cce0399d8a3200e64010c60518c043200e63028cc05194073201463010c205188073098e62628c2c5160ca3000e60028acc617c072f0145d018be0557406af0094c028b666970c72e8145b31c80069718d1f8145b934b4039280d2c00c59028900691c0d2301444034b00310c0a2bb1a56630aa03914cd2a0145201ca46393c0d2a18e53028a4651340d208124503094069200728814430348c0510807280154901e8201d14cd2781a4e0289a021318d2381a4832a8663d2c036549a49634900691c0d23314c5325880530e4d211944163480068fc0a1f00e303345c63874101e80c3c33476050a8d0161942831c36068e8cd9a1933931e70054dc0a5b0143564030068b4cd0b8202e32a5463c880d8f81a9603468c80ccd0191943131c22068c25017b202e3402a068b4d00a01a2c6355666a9c0c508151e02926050ab1014c9e28334240509d8d0c9a0260344a050900711b202204022060840a104a01f3403c668640f0ec9a9c63636c6a698d0c998980362e06a580d0a8151402926050480788807109411ec84399046b200c3421668228d0049990832a0e65218ca0298f0403d0606c080d4081a0003f 13 5 12 7 0 6
def p50_14Data : Forest := fun i => decodeNode 7 19 0x628b6051300726014460108cc51018a1f8143c02a6e024dc0a1ab1a3393464038c80a1800c2c63454c60a4071498e260284c650940a0e8151b0343405068040d31a1900d2f268598d0b01a160342ac5250c94a01494934266504d8d0901a120282403848060899a100282066c38c7870150e0291c050399006b200a3401465028c7054a0096401268024d00431a873350f8801a4f0319a066340a068140a0280e0564008080100a024a003340066680e4d4131b0263504c6808cc4101b0203504068080a81014820280403c0803814a08164202c820590009a1013410268004cc80995013290265004c78081e810360206a040d0081f80 i
def p50_14States := dagTrace p50_14Mask p50_14Stock 6 p50_14Data
def p50_14MoveCert : List (DagMoveRecord 256) := []
def p50_14Moves := dagMoves p50_14MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_14Autos : DagMovesOK p50_14Mask p50_14Goal 256 p50_14Moves := dagMovesOfCheck (by decide +kernel)
def p50_14Sample : DagSample := (0x361f0c868100904080320710824421f04068100710880321f,11)
def p50_14Tags := dagTraceTags p50_14Mask 11 (dagTagBases p50_14Stock 0x9028a8ab24d04164 0x21918c4820cb2098c 11) 6 p50_14Data
def p50_14Check := dagCheckNode p50_14Mask p50_14Goal none (dagKnownCloses p50_14Goal p50_14Cuts) 104 p50_14States p50_14Moves p50_14Links p50_14Sample p50_14Tags
def p50_14RootAt (token : Nat) : Bool :=
  let s := rootState p50_14Stock 6 token
  !dagAllowedRoot p50_14Witnesses s.2.1 || dagLocal p50_14Mask p50_14Goal none (dagKnownCloses p50_14Goal p50_14Cuts) s ||
  dagRef 104 p50_14States p50_14Moves p50_14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_14RootAll_0 : treeBlock 0 64 p50_14RootAt = true := by decide +kernel
theorem p50_14RootAll : treeBlock 0 64 p50_14RootAt = true := p50_14RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_14NodeAll_0 : treeBlock 0 16 p50_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_14NodeAll_16 : treeBlock 16 16 p50_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_14NodeAll_32 : treeBlock 32 16 p50_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_14NodeAll_48 : treeBlock 48 16 p50_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_14NodeAll_64 : treeBlock 64 16 p50_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_14NodeAll_80 : treeBlock 80 16 p50_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_14NodeAll_96 : treeBlock 96 8 p50_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_14NodeAll_m1_0 : treeBlock 0 32 p50_14Check = true := @treeBlock_merge 0 16 16 p50_14Check p50_14NodeAll_0 p50_14NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_14NodeAll_m1_32 : treeBlock 32 32 p50_14Check = true := @treeBlock_merge 32 16 16 p50_14Check p50_14NodeAll_32 p50_14NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_14NodeAll_m1_64 : treeBlock 64 32 p50_14Check = true := @treeBlock_merge 64 16 16 p50_14Check p50_14NodeAll_64 p50_14NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_14NodeAll_m2_0 : treeBlock 0 64 p50_14Check = true := @treeBlock_merge 0 32 32 p50_14Check p50_14NodeAll_m1_0 p50_14NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_14NodeAll_m2_64 : treeBlock 64 40 p50_14Check = true := @treeBlock_merge 64 32 8 p50_14Check p50_14NodeAll_m1_64 p50_14NodeAll_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_14NodeAll_m3_0 : treeBlock 0 104 p50_14Check = true := @treeBlock_merge 0 64 40 p50_14Check p50_14NodeAll_m2_0 p50_14NodeAll_m2_64
theorem p50_14NodeAll : treeBlock 0 104 p50_14Check = true := p50_14NodeAll_m3_0
theorem p50_14Roots : dagCheckRoots p50_14Mask p50_14Goal none (dagKnownCloses p50_14Goal p50_14Cuts) p50_14Witnesses (dagRef 104 p50_14States p50_14Moves p50_14Links 0) p50_14Stock 6 = true := p50_14RootAll
theorem p50_14Known : Known p50_14Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_14Lower : Lower p50_14Mask p50_14Stock p50_14Goal 7 := by
  apply lowerDag _ _ _ _ p50_14Autos _ _ _ p50_14Known _ p50_14Roots p50_14NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p51_30Mask : Word := 0x79e00079e
abbrev p51_30Goal : Word := targetWord &&& p51_30Mask
def p51_30Stock := projectDAGStock p51_30Mask sBase [0, 1, 4, 5, 7, 8, 9, 10]
def p51_30Fact : Bound := (p51_30Mask,p51_30Stock,9,p51_30Goal)
def p51_30Witnesses := unpackWitnesses p51_30Stock []
def p51_30Cuts : List Bound := [p50_14Fact]
def p51_30Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p51_30Data : Forest := fun _ => (0,0)
def p51_30States := dagTrace p51_30Mask p51_30Stock 8 p51_30Data
def p51_30MoveCert : List (DagMoveRecord 256) := []
def p51_30Moves := dagMoves p51_30MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p51_30Autos : DagMovesOK p51_30Mask p51_30Goal 256 p51_30Moves := dagMovesOfCheck (by decide +kernel)
def p51_30Sample : DagSample := (0,0)
def p51_30Tags : Nat → List DagSignals := fun _ => []
def p51_30Check := dagCheckNode p51_30Mask p51_30Goal none (dagKnownCloses p51_30Goal p51_30Cuts) 0 p51_30States p51_30Moves p51_30Links p51_30Sample p51_30Tags
def p51_30RootAt (token : Nat) : Bool :=
  let s := rootState p51_30Stock 8 token
  !dagAllowedRoot p51_30Witnesses s.2.1 || dagLocal p51_30Mask p51_30Goal none (dagKnownCloses p51_30Goal p51_30Cuts) s ||
  dagRef 0 p51_30States p51_30Moves p51_30Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p51_30RootAll_0 : treeBlock 0 64 p51_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p51_30RootAll_64 : treeBlock 64 64 p51_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p51_30RootAll_128 : treeBlock 128 64 p51_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p51_30RootAll_192 : treeBlock 192 64 p51_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p51_30RootAll_m1_0 : treeBlock 0 128 p51_30RootAt = true := @treeBlock_merge 0 64 64 p51_30RootAt p51_30RootAll_0 p51_30RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p51_30RootAll_m1_128 : treeBlock 128 128 p51_30RootAt = true := @treeBlock_merge 128 64 64 p51_30RootAt p51_30RootAll_128 p51_30RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p51_30RootAll_m2_0 : treeBlock 0 256 p51_30RootAt = true := @treeBlock_merge 0 128 128 p51_30RootAt p51_30RootAll_m1_0 p51_30RootAll_m1_128
theorem p51_30RootAll : treeBlock 0 256 p51_30RootAt = true := p51_30RootAll_m2_0
theorem p51_30NodeAll : treeBlock 0 0 p51_30Check = true := rfl
theorem p51_30Roots : dagCheckRoots p51_30Mask p51_30Goal none (dagKnownCloses p51_30Goal p51_30Cuts) p51_30Witnesses (dagRef 0 p51_30States p51_30Moves p51_30Links 0) p51_30Stock 8 = true := p51_30RootAll
theorem p51_30Known : Known p51_30Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p50_14Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p51_30Lower : Lower p51_30Mask p51_30Stock p51_30Goal 9 := by
  apply lowerDag _ _ _ _ p51_30Autos _ _ _ p51_30Known _ p51_30Roots p51_30NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p51_30Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p27_30Mask : Word := 0x1e78079e
abbrev p27_30Goal : Word := targetWord &&& p27_30Mask
def p27_30Stock := projectDAGStock p27_30Mask sBase [0, 1, 3, 4, 7, 8, 9, 10]
def p27_30Fact : Bound := (p27_30Mask,p27_30Stock,9,p27_30Goal)
def p27_30Witnesses := unpackWitnesses p27_30Stock []
def p27_30Cuts : List Bound := [p11_26Fact]
def p27_30Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p27_30Data : Forest := fun _ => (0,0)
def p27_30States := dagTrace p27_30Mask p27_30Stock 8 p27_30Data
def p27_30MoveCert : List (DagMoveRecord 256) := []
def p27_30Moves := dagMoves p27_30MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30Autos : DagMovesOK p27_30Mask p27_30Goal 256 p27_30Moves := dagMovesOfCheck (by decide +kernel)
def p27_30Sample : DagSample := (0,0)
def p27_30Tags : Nat → List DagSignals := fun _ => []
def p27_30Check := dagCheckNode p27_30Mask p27_30Goal none (dagKnownCloses p27_30Goal p27_30Cuts) 0 p27_30States p27_30Moves p27_30Links p27_30Sample p27_30Tags
def p27_30RootAt (token : Nat) : Bool :=
  let s := rootState p27_30Stock 8 token
  !dagAllowedRoot p27_30Witnesses s.2.1 || dagLocal p27_30Mask p27_30Goal none (dagKnownCloses p27_30Goal p27_30Cuts) s ||
  dagRef 0 p27_30States p27_30Moves p27_30Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30RootAll_0 : treeBlock 0 64 p27_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30RootAll_64 : treeBlock 64 64 p27_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30RootAll_128 : treeBlock 128 64 p27_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30RootAll_192 : treeBlock 192 64 p27_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30RootAll_m1_0 : treeBlock 0 128 p27_30RootAt = true := @treeBlock_merge 0 64 64 p27_30RootAt p27_30RootAll_0 p27_30RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30RootAll_m1_128 : treeBlock 128 128 p27_30RootAt = true := @treeBlock_merge 128 64 64 p27_30RootAt p27_30RootAll_128 p27_30RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30RootAll_m2_0 : treeBlock 0 256 p27_30RootAt = true := @treeBlock_merge 0 128 128 p27_30RootAt p27_30RootAll_m1_0 p27_30RootAll_m1_128
theorem p27_30RootAll : treeBlock 0 256 p27_30RootAt = true := p27_30RootAll_m2_0
theorem p27_30NodeAll : treeBlock 0 0 p27_30Check = true := rfl
theorem p27_30Roots : dagCheckRoots p27_30Mask p27_30Goal none (dagKnownCloses p27_30Goal p27_30Cuts) p27_30Witnesses (dagRef 0 p27_30States p27_30Moves p27_30Links 0) p27_30Stock 8 = true := p27_30RootAll
theorem p27_30Known : Known p27_30Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p11_26Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30Lower : Lower p27_30Mask p27_30Stock p27_30Goal 9 := by
  apply lowerDag _ _ _ _ p27_30Autos _ _ _ p27_30Known _ p27_30Roots p27_30NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p27_30Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p25_28Mask : Word := 0x1c70001c
abbrev p25_28Goal : Word := targetWord &&& p25_28Mask
def p25_28Stock := projectDAGStock p25_28Mask sBase [0, 3, 4, 8, 9, 10]
def p25_28Fact : Bound := (p25_28Mask,p25_28Stock,6,p25_28Goal)
def p25_28Witnesses := unpackWitnesses p25_28Stock []
def p25_28Cuts : List Bound := []
def p25_28Links : DagLinks := dagLookupLinks 0xf1e3c78d586cca82e4701 0x14c71c0e4b1c805158d271446247c68d90171a2624365040d0414003f 7 3 11 4 0 4
def p25_28Data : Forest := fun i => decodeNode 3 14 0x31a4c513123c68b201c68712165041a105041f8 i
def p25_28States := dagTrace p25_28Mask p25_28Stock 5 p25_28Data
def p25_28MoveCert : List (DagMoveRecord 256) := []
def p25_28Moves := dagMoves p25_28MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_28Autos : DagMovesOK p25_28Mask p25_28Goal 256 p25_28Moves := dagMovesOfCheck (by decide +kernel)
def p25_28Sample : DagSample := (0x381a0105436040a068061a0185438040a05828150e0580604,11)
def p25_28Tags := dagTraceTags p25_28Mask 11 (dagTagBases p25_28Stock 0x8da2498130117111 0x20916151944846261 11) 5 p25_28Data
def p25_28Check := dagCheckNode p25_28Mask p25_28Goal none (dagKnownCloses p25_28Goal p25_28Cuts) 11 p25_28States p25_28Moves p25_28Links p25_28Sample p25_28Tags
def p25_28RootAt (token : Nat) : Bool :=
  let s := rootState p25_28Stock 5 token
  !dagAllowedRoot p25_28Witnesses s.2.1 || dagLocal p25_28Mask p25_28Goal none (dagKnownCloses p25_28Goal p25_28Cuts) s ||
  dagRef 11 p25_28States p25_28Moves p25_28Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_28RootAll_0 : treeBlock 0 64 p25_28RootAt = true := by decide +kernel
theorem p25_28RootAll : treeBlock 0 64 p25_28RootAt = true := p25_28RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_28NodeAll_0 : treeBlock 0 11 p25_28Check = true := by decide +kernel
theorem p25_28NodeAll : treeBlock 0 11 p25_28Check = true := p25_28NodeAll_0
theorem p25_28Roots : dagCheckRoots p25_28Mask p25_28Goal none (dagKnownCloses p25_28Goal p25_28Cuts) p25_28Witnesses (dagRef 11 p25_28States p25_28Moves p25_28Links 0) p25_28Stock 5 = true := p25_28RootAll
theorem p25_28Known : Known p25_28Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_28Lower : Lower p25_28Mask p25_28Stock p25_28Goal 6 := by
  apply lowerDag _ _ _ _ p25_28Autos _ _ _ p25_28Known _ p25_28Roots p25_28NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p27_28Mask : Word := 0x1c70071c
abbrev p27_28Goal : Word := targetWord &&& p27_28Mask
def p27_28Stock := projectDAGStock p27_28Mask sBase [0, 1, 3, 4, 8, 9, 10]
def p27_28Fact : Bound := (p27_28Mask,p27_28Stock,7,p27_28Goal)
def p27_28Witnesses := unpackWitnesses p27_28Stock []
def p27_28Cuts : List Bound := [p25_28Fact]
def p27_28Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p27_28Data : Forest := fun _ => (0,0)
def p27_28States := dagTrace p27_28Mask p27_28Stock 6 p27_28Data
def p27_28MoveCert : List (DagMoveRecord 256) := []
def p27_28Moves := dagMoves p27_28MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_28Autos : DagMovesOK p27_28Mask p27_28Goal 256 p27_28Moves := dagMovesOfCheck (by decide +kernel)
def p27_28Sample : DagSample := (0,0)
def p27_28Tags : Nat → List DagSignals := fun _ => []
def p27_28Check := dagCheckNode p27_28Mask p27_28Goal none (dagKnownCloses p27_28Goal p27_28Cuts) 0 p27_28States p27_28Moves p27_28Links p27_28Sample p27_28Tags
def p27_28RootAt (token : Nat) : Bool :=
  let s := rootState p27_28Stock 6 token
  !dagAllowedRoot p27_28Witnesses s.2.1 || dagLocal p27_28Mask p27_28Goal none (dagKnownCloses p27_28Goal p27_28Cuts) s ||
  dagRef 0 p27_28States p27_28Moves p27_28Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_28RootAll_0 : treeBlock 0 64 p27_28RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_28RootAll_64 : treeBlock 64 64 p27_28RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_28RootAll_m1_0 : treeBlock 0 128 p27_28RootAt = true := @treeBlock_merge 0 64 64 p27_28RootAt p27_28RootAll_0 p27_28RootAll_64
theorem p27_28RootAll : treeBlock 0 128 p27_28RootAt = true := p27_28RootAll_m1_0
theorem p27_28NodeAll : treeBlock 0 0 p27_28Check = true := rfl
theorem p27_28Roots : dagCheckRoots p27_28Mask p27_28Goal none (dagKnownCloses p27_28Goal p27_28Cuts) p27_28Witnesses (dagRef 0 p27_28States p27_28Moves p27_28Links 0) p27_28Stock 6 = true := p27_28RootAll
theorem p27_28Known : Known p27_28Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p25_28Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_28Lower : Lower p27_28Mask p27_28Stock p27_28Goal 7 := by
  apply lowerDag _ _ _ _ p27_28Autos _ _ _ p27_28Known _ p27_28Roots p27_28NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p27_28Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p59_28Mask : Word := 0x71c70071c
abbrev p59_28Goal : Word := targetWord &&& p59_28Mask
def p59_28Stock := projectDAGStock p59_28Mask sBase [0, 1, 3, 4, 5, 8, 9, 10]
def p59_28Fact : Bound := (p59_28Mask,p59_28Stock,8,p59_28Goal)
def p59_28Witnesses := unpackWitnesses p59_28Stock []
def p59_28Cuts : List Bound := [p27_28Fact]
def p59_28Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p59_28Data : Forest := fun _ => (0,0)
def p59_28States := dagTrace p59_28Mask p59_28Stock 7 p59_28Data
def p59_28MoveCert : List (DagMoveRecord 256) := []
def p59_28Moves := dagMoves p59_28MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_28Autos : DagMovesOK p59_28Mask p59_28Goal 256 p59_28Moves := dagMovesOfCheck (by decide +kernel)
def p59_28Sample : DagSample := (0,0)
def p59_28Tags : Nat → List DagSignals := fun _ => []
def p59_28Check := dagCheckNode p59_28Mask p59_28Goal none (dagKnownCloses p59_28Goal p59_28Cuts) 0 p59_28States p59_28Moves p59_28Links p59_28Sample p59_28Tags
def p59_28RootAt (token : Nat) : Bool :=
  let s := rootState p59_28Stock 7 token
  !dagAllowedRoot p59_28Witnesses s.2.1 || dagLocal p59_28Mask p59_28Goal none (dagKnownCloses p59_28Goal p59_28Cuts) s ||
  dagRef 0 p59_28States p59_28Moves p59_28Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_28RootAll_0 : treeBlock 0 64 p59_28RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_28RootAll_64 : treeBlock 64 64 p59_28RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_28RootAll_128 : treeBlock 128 64 p59_28RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_28RootAll_192 : treeBlock 192 64 p59_28RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_28RootAll_m1_0 : treeBlock 0 128 p59_28RootAt = true := @treeBlock_merge 0 64 64 p59_28RootAt p59_28RootAll_0 p59_28RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_28RootAll_m1_128 : treeBlock 128 128 p59_28RootAt = true := @treeBlock_merge 128 64 64 p59_28RootAt p59_28RootAll_128 p59_28RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_28RootAll_m2_0 : treeBlock 0 256 p59_28RootAt = true := @treeBlock_merge 0 128 128 p59_28RootAt p59_28RootAll_m1_0 p59_28RootAll_m1_128
theorem p59_28RootAll : treeBlock 0 256 p59_28RootAt = true := p59_28RootAll_m2_0
theorem p59_28NodeAll : treeBlock 0 0 p59_28Check = true := rfl
theorem p59_28Roots : dagCheckRoots p59_28Mask p59_28Goal none (dagKnownCloses p59_28Goal p59_28Cuts) p59_28Witnesses (dagRef 0 p59_28States p59_28Moves p59_28Links 0) p59_28Stock 7 = true := p59_28RootAll
theorem p59_28Known : Known p59_28Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p27_28Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_28Lower : Lower p59_28Mask p59_28Stock p59_28Goal 8 := by
  apply lowerDag _ _ _ _ p59_28Autos _ _ _ p59_28Known _ p59_28Roots p59_28NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p59_28Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p35_22Mask : Word := 0x580000596
abbrev p35_22Goal : Word := targetWord &&& p35_22Mask
def p35_22Stock := projectDAGStock p35_22Mask sBase [0, 1, 5, 7, 8, 10]
def p35_22Fact : Bound := (p35_22Mask,p35_22Stock,6,p35_22Goal)
def p35_22Witnesses := unpackWitnesses p35_22Stock []
def p35_22Cuts : List Bound := []
def p35_22Links : DagLinks := dagLookupLinks 0x78f1e3c78d586cd192e8701 0x160a200e3828a0614cd271a46347068d9015a02334307840d0414003f 7 3 11 4 0 4
def p35_22Data : Forest := fun i => decodeNode 3 14 0x51d9a4c68f1a2068b20168059a107841a105041f8 i
def p35_22States := dagTrace p35_22Mask p35_22Stock 5 p35_22Data
def p35_22MoveCert : List (DagMoveRecord 256) := []
def p35_22Moves := dagMoves p35_22MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_22Autos : DagMovesOK p35_22Mask p35_22Goal 256 p35_22Moves := dagMovesOfCheck (by decide +kernel)
def p35_22Sample : DagSample := (0x81c142011010040704010020404080441f0501044200087c1007,12)
def p35_22Tags := dagTraceTags p35_22Mask 12 (dagTagBases p35_22Stock 0x2c84249134369012c8 0x61c1a18422144a9942 12) 5 p35_22Data
def p35_22Check := dagCheckNode p35_22Mask p35_22Goal none (dagKnownCloses p35_22Goal p35_22Cuts) 12 p35_22States p35_22Moves p35_22Links p35_22Sample p35_22Tags
def p35_22RootAt (token : Nat) : Bool :=
  let s := rootState p35_22Stock 5 token
  !dagAllowedRoot p35_22Witnesses s.2.1 || dagLocal p35_22Mask p35_22Goal none (dagKnownCloses p35_22Goal p35_22Cuts) s ||
  dagRef 12 p35_22States p35_22Moves p35_22Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_22RootAll_0 : treeBlock 0 64 p35_22RootAt = true := by decide +kernel
theorem p35_22RootAll : treeBlock 0 64 p35_22RootAt = true := p35_22RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_22NodeAll_0 : treeBlock 0 12 p35_22Check = true := by decide +kernel
theorem p35_22NodeAll : treeBlock 0 12 p35_22Check = true := p35_22NodeAll_0
theorem p35_22Roots : dagCheckRoots p35_22Mask p35_22Goal none (dagKnownCloses p35_22Goal p35_22Cuts) p35_22Witnesses (dagRef 12 p35_22States p35_22Moves p35_22Links 0) p35_22Stock 5 = true := p35_22RootAll
theorem p35_22Known : Known p35_22Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_22Lower : Lower p35_22Mask p35_22Stock p35_22Goal 6 := by
  apply lowerDag _ _ _ _ p35_22Autos _ _ _ p35_22Known _ p35_22Roots p35_22NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p43_22Mask : Word := 0x580580596
abbrev p43_22Goal : Word := targetWord &&& p43_22Mask
def p43_22Stock := projectDAGStock p43_22Mask sBase [0, 1, 3, 5, 7, 8, 10]
def p43_22Fact : Bound := (p43_22Mask,p43_22Stock,7,p43_22Goal)
def p43_22Witnesses := unpackWitnesses p43_22Stock []
def p43_22Cuts : List Bound := [p35_22Fact]
def p43_22Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p43_22Data : Forest := fun _ => (0,0)
def p43_22States := dagTrace p43_22Mask p43_22Stock 6 p43_22Data
def p43_22MoveCert : List (DagMoveRecord 256) := []
def p43_22Moves := dagMoves p43_22MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p43_22Autos : DagMovesOK p43_22Mask p43_22Goal 256 p43_22Moves := dagMovesOfCheck (by decide +kernel)
def p43_22Sample : DagSample := (0,0)
def p43_22Tags : Nat → List DagSignals := fun _ => []
def p43_22Check := dagCheckNode p43_22Mask p43_22Goal none (dagKnownCloses p43_22Goal p43_22Cuts) 0 p43_22States p43_22Moves p43_22Links p43_22Sample p43_22Tags
def p43_22RootAt (token : Nat) : Bool :=
  let s := rootState p43_22Stock 6 token
  !dagAllowedRoot p43_22Witnesses s.2.1 || dagLocal p43_22Mask p43_22Goal none (dagKnownCloses p43_22Goal p43_22Cuts) s ||
  dagRef 0 p43_22States p43_22Moves p43_22Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p43_22RootAll_0 : treeBlock 0 64 p43_22RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p43_22RootAll_64 : treeBlock 64 64 p43_22RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p43_22RootAll_m1_0 : treeBlock 0 128 p43_22RootAt = true := @treeBlock_merge 0 64 64 p43_22RootAt p43_22RootAll_0 p43_22RootAll_64
theorem p43_22RootAll : treeBlock 0 128 p43_22RootAt = true := p43_22RootAll_m1_0
theorem p43_22NodeAll : treeBlock 0 0 p43_22Check = true := rfl
theorem p43_22Roots : dagCheckRoots p43_22Mask p43_22Goal none (dagKnownCloses p43_22Goal p43_22Cuts) p43_22Witnesses (dagRef 0 p43_22States p43_22Moves p43_22Links 0) p43_22Stock 6 = true := p43_22RootAll
theorem p43_22Known : Known p43_22Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p35_22Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p43_22Lower : Lower p43_22Mask p43_22Stock p43_22Goal 7 := by
  apply lowerDag _ _ _ _ p43_22Autos _ _ _ p43_22Known _ p43_22Roots p43_22NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p43_22Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p59_22Mask : Word := 0x596580596
abbrev p59_22Goal : Word := targetWord &&& p59_22Mask
def p59_22Stock := projectDAGStock p59_22Mask sBase [0, 1, 3, 4, 5, 7, 8, 10]
def p59_22Fact : Bound := (p59_22Mask,p59_22Stock,8,p59_22Goal)
def p59_22Witnesses := unpackWitnesses p59_22Stock []
def p59_22Cuts : List Bound := [p43_22Fact]
def p59_22Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p59_22Data : Forest := fun _ => (0,0)
def p59_22States := dagTrace p59_22Mask p59_22Stock 7 p59_22Data
def p59_22MoveCert : List (DagMoveRecord 256) := []
def p59_22Moves := dagMoves p59_22MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_22Autos : DagMovesOK p59_22Mask p59_22Goal 256 p59_22Moves := dagMovesOfCheck (by decide +kernel)
def p59_22Sample : DagSample := (0,0)
def p59_22Tags : Nat → List DagSignals := fun _ => []
def p59_22Check := dagCheckNode p59_22Mask p59_22Goal none (dagKnownCloses p59_22Goal p59_22Cuts) 0 p59_22States p59_22Moves p59_22Links p59_22Sample p59_22Tags
def p59_22RootAt (token : Nat) : Bool :=
  let s := rootState p59_22Stock 7 token
  !dagAllowedRoot p59_22Witnesses s.2.1 || dagLocal p59_22Mask p59_22Goal none (dagKnownCloses p59_22Goal p59_22Cuts) s ||
  dagRef 0 p59_22States p59_22Moves p59_22Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_22RootAll_0 : treeBlock 0 64 p59_22RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_22RootAll_64 : treeBlock 64 64 p59_22RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_22RootAll_128 : treeBlock 128 64 p59_22RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_22RootAll_192 : treeBlock 192 64 p59_22RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_22RootAll_m1_0 : treeBlock 0 128 p59_22RootAt = true := @treeBlock_merge 0 64 64 p59_22RootAt p59_22RootAll_0 p59_22RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_22RootAll_m1_128 : treeBlock 128 128 p59_22RootAt = true := @treeBlock_merge 128 64 64 p59_22RootAt p59_22RootAll_128 p59_22RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_22RootAll_m2_0 : treeBlock 0 256 p59_22RootAt = true := @treeBlock_merge 0 128 128 p59_22RootAt p59_22RootAll_m1_0 p59_22RootAll_m1_128
theorem p59_22RootAll : treeBlock 0 256 p59_22RootAt = true := p59_22RootAll_m2_0
theorem p59_22NodeAll : treeBlock 0 0 p59_22Check = true := rfl
theorem p59_22Roots : dagCheckRoots p59_22Mask p59_22Goal none (dagKnownCloses p59_22Goal p59_22Cuts) p59_22Witnesses (dagRef 0 p59_22States p59_22Moves p59_22Links 0) p59_22Stock 7 = true := p59_22RootAll
theorem p59_22Known : Known p59_22Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p43_22Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_22Lower : Lower p59_22Mask p59_22Stock p59_22Goal 8 := by
  apply lowerDag _ _ _ _ p59_22Autos _ _ _ p59_22Known _ p59_22Roots p59_22NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p59_22Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p57_28Mask : Word := 0x71c70001c
abbrev p57_28Goal : Word := targetWord &&& p57_28Mask
def p57_28Stock := projectDAGStock p57_28Mask sBase [0, 3, 4, 5, 8, 9, 10]
def p57_28Fact : Bound := (p57_28Mask,p57_28Stock,7,p57_28Goal)
def p57_28Witnesses := unpackWitnesses p57_28Stock []
def p57_28Cuts : List Bound := [p25_28Fact]
def p57_28Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p57_28Data : Forest := fun _ => (0,0)
def p57_28States := dagTrace p57_28Mask p57_28Stock 6 p57_28Data
def p57_28MoveCert : List (DagMoveRecord 256) := []
def p57_28Moves := dagMoves p57_28MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p57_28Autos : DagMovesOK p57_28Mask p57_28Goal 256 p57_28Moves := dagMovesOfCheck (by decide +kernel)
def p57_28Sample : DagSample := (0,0)
def p57_28Tags : Nat → List DagSignals := fun _ => []
def p57_28Check := dagCheckNode p57_28Mask p57_28Goal none (dagKnownCloses p57_28Goal p57_28Cuts) 0 p57_28States p57_28Moves p57_28Links p57_28Sample p57_28Tags
def p57_28RootAt (token : Nat) : Bool :=
  let s := rootState p57_28Stock 6 token
  !dagAllowedRoot p57_28Witnesses s.2.1 || dagLocal p57_28Mask p57_28Goal none (dagKnownCloses p57_28Goal p57_28Cuts) s ||
  dagRef 0 p57_28States p57_28Moves p57_28Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p57_28RootAll_0 : treeBlock 0 64 p57_28RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p57_28RootAll_64 : treeBlock 64 64 p57_28RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p57_28RootAll_m1_0 : treeBlock 0 128 p57_28RootAt = true := @treeBlock_merge 0 64 64 p57_28RootAt p57_28RootAll_0 p57_28RootAll_64
theorem p57_28RootAll : treeBlock 0 128 p57_28RootAt = true := p57_28RootAll_m1_0
theorem p57_28NodeAll : treeBlock 0 0 p57_28Check = true := rfl
theorem p57_28Roots : dagCheckRoots p57_28Mask p57_28Goal none (dagKnownCloses p57_28Goal p57_28Cuts) p57_28Witnesses (dagRef 0 p57_28States p57_28Moves p57_28Links 0) p57_28Stock 6 = true := p57_28RootAll
theorem p57_28Known : Known p57_28Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p25_28Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p57_28Lower : Lower p57_28Mask p57_28Stock p57_28Goal 7 := by
  apply lowerDag _ _ _ _ p57_28Autos _ _ _ p57_28Known _ p57_28Roots p57_28NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p57_28Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p49_22Mask : Word := 0x596000016
abbrev p49_22Goal : Word := targetWord &&& p49_22Mask
def p49_22Stock := projectDAGStock p49_22Mask sBase [0, 4, 5, 7, 8, 10]
def p49_22Fact : Bound := (p49_22Mask,p49_22Stock,6,p49_22Goal)
def p49_22Witnesses := unpackWitnesses p49_22Stock []
def p49_22Cuts : List Bound := []
def p49_22Links : DagLinks := dagLookupLinks 0x78f1e3c78d586cd184e4701 0x160a1c0e4034a0614ca271a40347c68d9015a02328307840d0414003f 7 3 11 4 0 4
def p49_22Data : Forest := fun i => decodeNode 3 14 0x51d944c68c1a3c68b201680594107841a105041f8 i
def p49_22States := dagTrace p49_22Mask p49_22Stock 5 p49_22Data
def p49_22MoveCert : List (DagMoveRecord 256) := []
def p49_22Moves := dagMoves p49_22MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p49_22Autos : DagMovesOK p49_22Mask p49_22Goal 256 p49_22Moves := dagMovesOfCheck (by decide +kernel)
def p49_22Sample : DagSample := (0x1068381f11010320400868040411080321f0e010441f01080321a,12)
def p49_22Tags := dagTraceTags p49_22Mask 12 (dagTagBases p49_22Stock 0x3488a3414436881348 0x62c8421912245198c2 12) 5 p49_22Data
def p49_22Check := dagCheckNode p49_22Mask p49_22Goal none (dagKnownCloses p49_22Goal p49_22Cuts) 12 p49_22States p49_22Moves p49_22Links p49_22Sample p49_22Tags
def p49_22RootAt (token : Nat) : Bool :=
  let s := rootState p49_22Stock 5 token
  !dagAllowedRoot p49_22Witnesses s.2.1 || dagLocal p49_22Mask p49_22Goal none (dagKnownCloses p49_22Goal p49_22Cuts) s ||
  dagRef 12 p49_22States p49_22Moves p49_22Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p49_22RootAll_0 : treeBlock 0 64 p49_22RootAt = true := by decide +kernel
theorem p49_22RootAll : treeBlock 0 64 p49_22RootAt = true := p49_22RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p49_22NodeAll_0 : treeBlock 0 12 p49_22Check = true := by decide +kernel
theorem p49_22NodeAll : treeBlock 0 12 p49_22Check = true := p49_22NodeAll_0
theorem p49_22Roots : dagCheckRoots p49_22Mask p49_22Goal none (dagKnownCloses p49_22Goal p49_22Cuts) p49_22Witnesses (dagRef 12 p49_22States p49_22Moves p49_22Links 0) p49_22Stock 5 = true := p49_22RootAll
theorem p49_22Known : Known p49_22Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p49_22Lower : Lower p49_22Mask p49_22Stock p49_22Goal 6 := by
  apply lowerDag _ _ _ _ p49_22Autos _ _ _ p49_22Known _ p49_22Roots p49_22NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p57_22Mask : Word := 0x596580016
abbrev p57_22Goal : Word := targetWord &&& p57_22Mask
def p57_22Stock := projectDAGStock p57_22Mask sBase [0, 3, 4, 5, 7, 8, 10]
def p57_22Fact : Bound := (p57_22Mask,p57_22Stock,7,p57_22Goal)
def p57_22Witnesses := unpackWitnesses p57_22Stock []
def p57_22Cuts : List Bound := [p49_22Fact]
def p57_22Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p57_22Data : Forest := fun _ => (0,0)
def p57_22States := dagTrace p57_22Mask p57_22Stock 6 p57_22Data
def p57_22MoveCert : List (DagMoveRecord 256) := []
def p57_22Moves := dagMoves p57_22MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p57_22Autos : DagMovesOK p57_22Mask p57_22Goal 256 p57_22Moves := dagMovesOfCheck (by decide +kernel)
def p57_22Sample : DagSample := (0,0)
def p57_22Tags : Nat → List DagSignals := fun _ => []
def p57_22Check := dagCheckNode p57_22Mask p57_22Goal none (dagKnownCloses p57_22Goal p57_22Cuts) 0 p57_22States p57_22Moves p57_22Links p57_22Sample p57_22Tags
def p57_22RootAt (token : Nat) : Bool :=
  let s := rootState p57_22Stock 6 token
  !dagAllowedRoot p57_22Witnesses s.2.1 || dagLocal p57_22Mask p57_22Goal none (dagKnownCloses p57_22Goal p57_22Cuts) s ||
  dagRef 0 p57_22States p57_22Moves p57_22Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p57_22RootAll_0 : treeBlock 0 64 p57_22RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p57_22RootAll_64 : treeBlock 64 64 p57_22RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p57_22RootAll_m1_0 : treeBlock 0 128 p57_22RootAt = true := @treeBlock_merge 0 64 64 p57_22RootAt p57_22RootAll_0 p57_22RootAll_64
theorem p57_22RootAll : treeBlock 0 128 p57_22RootAt = true := p57_22RootAll_m1_0
theorem p57_22NodeAll : treeBlock 0 0 p57_22Check = true := rfl
theorem p57_22Roots : dagCheckRoots p57_22Mask p57_22Goal none (dagKnownCloses p57_22Goal p57_22Cuts) p57_22Witnesses (dagRef 0 p57_22States p57_22Moves p57_22Links 0) p57_22Stock 6 = true := p57_22RootAll
theorem p57_22Known : Known p57_22Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p49_22Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p57_22Lower : Lower p57_22Mask p57_22Stock p57_22Goal 7 := by
  apply lowerDag _ _ _ _ p57_22Autos _ _ _ p57_22Known _ p57_22Roots p57_22NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p57_22Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p57_30Mask : Word := 0x79e78001e
abbrev p57_30Goal : Word := targetWord &&& p57_30Mask
def p57_30Stock := projectDAGStock p57_30Mask sBase [0, 3, 4, 5, 7, 8, 9, 10]
def p57_30Fact : Bound := (p57_30Mask,p57_30Stock,8,p57_30Goal)
def p57_30Witnesses := unpackWitnesses p57_30Stock []
def p57_30Cuts : List Bound := [p57_22Fact]
def p57_30Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p57_30Data : Forest := fun _ => (0,0)
def p57_30States := dagTrace p57_30Mask p57_30Stock 7 p57_30Data
def p57_30MoveCert : List (DagMoveRecord 256) := []
def p57_30Moves := dagMoves p57_30MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p57_30Autos : DagMovesOK p57_30Mask p57_30Goal 256 p57_30Moves := dagMovesOfCheck (by decide +kernel)
def p57_30Sample : DagSample := (0,0)
def p57_30Tags : Nat → List DagSignals := fun _ => []
def p57_30Check := dagCheckNode p57_30Mask p57_30Goal none (dagKnownCloses p57_30Goal p57_30Cuts) 0 p57_30States p57_30Moves p57_30Links p57_30Sample p57_30Tags
def p57_30RootAt (token : Nat) : Bool :=
  let s := rootState p57_30Stock 7 token
  !dagAllowedRoot p57_30Witnesses s.2.1 || dagLocal p57_30Mask p57_30Goal none (dagKnownCloses p57_30Goal p57_30Cuts) s ||
  dagRef 0 p57_30States p57_30Moves p57_30Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p57_30RootAll_0 : treeBlock 0 64 p57_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p57_30RootAll_64 : treeBlock 64 64 p57_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p57_30RootAll_128 : treeBlock 128 64 p57_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p57_30RootAll_192 : treeBlock 192 64 p57_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p57_30RootAll_m1_0 : treeBlock 0 128 p57_30RootAt = true := @treeBlock_merge 0 64 64 p57_30RootAt p57_30RootAll_0 p57_30RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p57_30RootAll_m1_128 : treeBlock 128 128 p57_30RootAt = true := @treeBlock_merge 128 64 64 p57_30RootAt p57_30RootAll_128 p57_30RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p57_30RootAll_m2_0 : treeBlock 0 256 p57_30RootAt = true := @treeBlock_merge 0 128 128 p57_30RootAt p57_30RootAll_m1_0 p57_30RootAll_m1_128
theorem p57_30RootAll : treeBlock 0 256 p57_30RootAt = true := p57_30RootAll_m2_0
theorem p57_30NodeAll : treeBlock 0 0 p57_30Check = true := rfl
theorem p57_30Roots : dagCheckRoots p57_30Mask p57_30Goal none (dagKnownCloses p57_30Goal p57_30Cuts) p57_30Witnesses (dagRef 0 p57_30States p57_30Moves p57_30Links 0) p57_30Stock 7 = true := p57_30RootAll
theorem p57_30Known : Known p57_30Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p57_22Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p57_30Lower : Lower p57_30Mask p57_30Stock p57_30Goal 8 := by
  apply lowerDag _ _ _ _ p57_30Autos _ _ _ p57_30Known _ p57_30Roots p57_30NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p57_30Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p42_26Mask : Word := 0x680680680
abbrev p42_26Goal : Word := targetWord &&& p42_26Mask
def p42_26Stock := projectDAGStock p42_26Mask sBase [1, 3, 5, 7, 9, 10]
def p42_26Fact : Bound := (p42_26Mask,p42_26Stock,7,p42_26Goal)
def p42_26Witnesses := unpackWitnesses p42_26Stock []
def p42_26Cuts : List Bound := []
def p42_26Links : DagLinks := dagLookupLinks 0x2e41720b905c82e41720b905c06dc36c1b605a0ad01680b405a02d01642b10d806bc35c1ad0d58aa83540aa05502a43501a805402a014c2a605302981482a30d1068814219f14f067433629b04d066052c2931c88a3871828a1440a2011008804386145081830c00df46f81791ba91c48e016f0b705ac6d22680b28d8c4c416202f8d782ba15b12c89548a6251126152088c24031d94d8a6442e210b47c43641530890060001 0x60010c463984c73219463010c465184043131462628c2c517c0a300145f028c00397c0a300145f010c00517c072b9945e318bcc6968042c18e5e324ae63958042a98e5e330a863928c72798e470349c639740d2399a5d3289a0391ccd2600e53628b86696c042e31452334b926944c72db1a50328a66495e4d2c3145a028aac51618a6c992c2029b12695d8a2b01455628a8c554cc66500ed3934a466944ca280084f3349c651340d260084b01c96c6928ca2549a4262892051198c2480e4501c906691cc72181446630880390d8922b154431d8603308c72081a429348005104cc200083f94076c50a0cd1f18c2731c7a068e18d131943b9357863ca8c75298e1403577880ea4d1218e3903470c688cca1bc9b303256c63ca4c75118e3502968c80cd8d101943204062038c25010b1a2f3405c650b404163202b63440c485c10154a0299344267858101449aa76364cc6a958d123152362944c5084cc5018c9e0363806a540d0900e9f6403c05076500a3141c33436050698d8cb131831d2e054580a4a81414c4026c7848c70881a10c411ec84399046b200c63616c6a298d04b130833d0e65418ca42994040420608208100080e8003f 13 5 12 7 0 6
def p42_26Data : Forest := fun i => decodeNode 7 19 0x1945a010b4c51498a288144401c88660e0ca19c9a2f6345c050a0c95349a256284a050958a12315239344466888ca110082233442650840d10808216343f26874070e19a1a31c34c60658a8b18e960192d2684ccc090081294022630440d0818f0ec401b268340d06b1a0c9361663c2c0a45b200a634140802807054a00934012650240404b2008634112801e4d03c9a866360cc6a198d03315066290cc5018cc4318c866400a05016500219a0402808c6c0d898198e8302a060520c0a01e200263c04638080d016208164202c82059000b1b0163502c6805898099e8132a0265204ca00821010410208004074081f80 i
def p42_26States := dagTrace p42_26Mask p42_26Stock 6 p42_26Data
def p42_26MoveCert : List (DagMoveRecord 256) := []
def p42_26Moves := dagMoves p42_26MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_26Autos : DagMovesOK p42_26Mask p42_26Goal 256 p42_26Moves := dagMovesOfCheck (by decide +kernel)
def p42_26Sample : DagSample := (0x505844091087c261610854260705024261f1105826150501c4209,12)
def p42_26Tags := dagTraceTags p42_26Mask 12 (dagTagBases p42_26Stock 0x9084a525221098c463 0xc2a281154689154822 12) 6 p42_26Data
def p42_26Check := dagCheckNode p42_26Mask p42_26Goal none (dagKnownCloses p42_26Goal p42_26Cuts) 101 p42_26States p42_26Moves p42_26Links p42_26Sample p42_26Tags
def p42_26RootAt (token : Nat) : Bool :=
  let s := rootState p42_26Stock 6 token
  !dagAllowedRoot p42_26Witnesses s.2.1 || dagLocal p42_26Mask p42_26Goal none (dagKnownCloses p42_26Goal p42_26Cuts) s ||
  dagRef 101 p42_26States p42_26Moves p42_26Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_26RootAll_0 : treeBlock 0 64 p42_26RootAt = true := by decide +kernel
theorem p42_26RootAll : treeBlock 0 64 p42_26RootAt = true := p42_26RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_26NodeAll_0 : treeBlock 0 16 p42_26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_26NodeAll_16 : treeBlock 16 16 p42_26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_26NodeAll_32 : treeBlock 32 16 p42_26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_26NodeAll_48 : treeBlock 48 16 p42_26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_26NodeAll_64 : treeBlock 64 16 p42_26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_26NodeAll_80 : treeBlock 80 16 p42_26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_26NodeAll_96 : treeBlock 96 5 p42_26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_26NodeAll_m1_0 : treeBlock 0 32 p42_26Check = true := @treeBlock_merge 0 16 16 p42_26Check p42_26NodeAll_0 p42_26NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_26NodeAll_m1_32 : treeBlock 32 32 p42_26Check = true := @treeBlock_merge 32 16 16 p42_26Check p42_26NodeAll_32 p42_26NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_26NodeAll_m1_64 : treeBlock 64 32 p42_26Check = true := @treeBlock_merge 64 16 16 p42_26Check p42_26NodeAll_64 p42_26NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_26NodeAll_m2_0 : treeBlock 0 64 p42_26Check = true := @treeBlock_merge 0 32 32 p42_26Check p42_26NodeAll_m1_0 p42_26NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_26NodeAll_m2_64 : treeBlock 64 37 p42_26Check = true := @treeBlock_merge 64 32 5 p42_26Check p42_26NodeAll_m1_64 p42_26NodeAll_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_26NodeAll_m3_0 : treeBlock 0 101 p42_26Check = true := @treeBlock_merge 0 64 37 p42_26Check p42_26NodeAll_m2_0 p42_26NodeAll_m2_64
theorem p42_26NodeAll : treeBlock 0 101 p42_26Check = true := p42_26NodeAll_m3_0
theorem p42_26Roots : dagCheckRoots p42_26Mask p42_26Goal none (dagKnownCloses p42_26Goal p42_26Cuts) p42_26Witnesses (dagRef 101 p42_26States p42_26Moves p42_26Links 0) p42_26Stock 6 = true := p42_26RootAll
theorem p42_26Known : Known p42_26Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_26Lower : Lower p42_26Mask p42_26Stock p42_26Goal 7 := by
  apply lowerDag _ _ _ _ p42_26Autos _ _ _ p42_26Known _ p42_26Roots p42_26NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p26_28Mask : Word := 0x1c700700
abbrev p26_28Goal : Word := targetWord &&& p26_28Mask
def p26_28Stock := projectDAGStock p26_28Mask sBase [1, 3, 4, 8, 9, 10]
def p26_28Fact : Bound := (p26_28Mask,p26_28Stock,6,p26_28Goal)
def p26_28Witnesses := unpackWitnesses p26_28Stock []
def p26_28Cuts : List Bound := []
def p26_28Links : DagLinks := dagLookupLinks 0x78f1e3c78e38acca82e4701 0x14c7258e381cb06958d271446247c50d90171a262436504100414003f 7 3 11 4 0 4
def p26_28Data : Forest := fun i => decodeNode 3 14 0x6971a4c513123c50b201c687121650420105041f8 i
def p26_28States := dagTrace p26_28Mask p26_28Stock 5 p26_28Data
def p26_28MoveCert : List (DagMoveRecord 256) := []
def p26_28Moves := dagMoves p26_28MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_28Autos : DagMovesOK p26_28Mask p26_28Goal 256 p26_28Moves := dagMovesOfCheck (by decide +kernel)
def p26_28Sample : DagSample := (0xd82410160a068141a0e024361a0505828150406828160d8541409,12)
def p26_28Tags := dagTraceTags p26_28Mask 12 (dagTagBases p26_28Stock 0x424893348348436881 0x1a184261c8c2214529 12) 5 p26_28Data
def p26_28Check := dagCheckNode p26_28Mask p26_28Goal none (dagKnownCloses p26_28Goal p26_28Cuts) 12 p26_28States p26_28Moves p26_28Links p26_28Sample p26_28Tags
def p26_28RootAt (token : Nat) : Bool :=
  let s := rootState p26_28Stock 5 token
  !dagAllowedRoot p26_28Witnesses s.2.1 || dagLocal p26_28Mask p26_28Goal none (dagKnownCloses p26_28Goal p26_28Cuts) s ||
  dagRef 12 p26_28States p26_28Moves p26_28Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_28RootAll_0 : treeBlock 0 64 p26_28RootAt = true := by decide +kernel
theorem p26_28RootAll : treeBlock 0 64 p26_28RootAt = true := p26_28RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_28NodeAll_0 : treeBlock 0 12 p26_28Check = true := by decide +kernel
theorem p26_28NodeAll : treeBlock 0 12 p26_28Check = true := p26_28NodeAll_0
theorem p26_28Roots : dagCheckRoots p26_28Mask p26_28Goal none (dagKnownCloses p26_28Goal p26_28Cuts) p26_28Witnesses (dagRef 12 p26_28States p26_28Moves p26_28Links 0) p26_28Stock 5 = true := p26_28RootAll
theorem p26_28Known : Known p26_28Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_28Lower : Lower p26_28Mask p26_28Stock p26_28Goal 6 := by
  apply lowerDag _ _ _ _ p26_28Autos _ _ _ p26_28Known _ p26_28Roots p26_28NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p58_28Mask : Word := 0x71c700700
abbrev p58_28Goal : Word := targetWord &&& p58_28Mask
def p58_28Stock := projectDAGStock p58_28Mask sBase [1, 3, 4, 5, 8, 9, 10]
def p58_28Fact : Bound := (p58_28Mask,p58_28Stock,7,p58_28Goal)
def p58_28Witnesses := unpackWitnesses p58_28Stock []
def p58_28Cuts : List Bound := [p26_28Fact]
def p58_28Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p58_28Data : Forest := fun _ => (0,0)
def p58_28States := dagTrace p58_28Mask p58_28Stock 6 p58_28Data
def p58_28MoveCert : List (DagMoveRecord 256) := []
def p58_28Moves := dagMoves p58_28MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_28Autos : DagMovesOK p58_28Mask p58_28Goal 256 p58_28Moves := dagMovesOfCheck (by decide +kernel)
def p58_28Sample : DagSample := (0,0)
def p58_28Tags : Nat → List DagSignals := fun _ => []
def p58_28Check := dagCheckNode p58_28Mask p58_28Goal none (dagKnownCloses p58_28Goal p58_28Cuts) 0 p58_28States p58_28Moves p58_28Links p58_28Sample p58_28Tags
def p58_28RootAt (token : Nat) : Bool :=
  let s := rootState p58_28Stock 6 token
  !dagAllowedRoot p58_28Witnesses s.2.1 || dagLocal p58_28Mask p58_28Goal none (dagKnownCloses p58_28Goal p58_28Cuts) s ||
  dagRef 0 p58_28States p58_28Moves p58_28Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_28RootAll_0 : treeBlock 0 64 p58_28RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_28RootAll_64 : treeBlock 64 64 p58_28RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_28RootAll_m1_0 : treeBlock 0 128 p58_28RootAt = true := @treeBlock_merge 0 64 64 p58_28RootAt p58_28RootAll_0 p58_28RootAll_64
theorem p58_28RootAll : treeBlock 0 128 p58_28RootAt = true := p58_28RootAll_m1_0
theorem p58_28NodeAll : treeBlock 0 0 p58_28Check = true := rfl
theorem p58_28Roots : dagCheckRoots p58_28Mask p58_28Goal none (dagKnownCloses p58_28Goal p58_28Cuts) p58_28Witnesses (dagRef 0 p58_28States p58_28Moves p58_28Links 0) p58_28Stock 6 = true := p58_28RootAll
theorem p58_28Known : Known p58_28Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p26_28Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_28Lower : Lower p58_28Mask p58_28Stock p58_28Goal 7 := by
  apply lowerDag _ _ _ _ p58_28Autos _ _ _ p58_28Known _ p58_28Roots p58_28NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p58_28Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p26_14Mask : Word := 0xe380380
abbrev p26_14Goal : Word := targetWord &&& p26_14Mask
def p26_14Stock := projectDAGStock p26_14Mask sBase [1, 3, 4, 7, 8, 9]
def p26_14Fact : Bound := (p26_14Mask,p26_14Stock,6,p26_14Goal)
def p26_14Witnesses := unpackWitnesses p26_14Stock []
def p26_14Cuts : List Bound := []
def p26_14Links : DagLinks := dagLookupLinks 0x3c78f1e3c78d586cd192e8701 0x18ca2c144b1c703958d271246347c50d901718262836684ca041a003f 7 3 11 4 0 4
def p26_14Data : Forest := fun i => decodeNode 3 14 0x1947051f1a4c48f1a2c50b201c607141668594106841f8 i
def p26_14States := dagTrace p26_14Mask p26_14Stock 5 p26_14Data
def p26_14MoveCert : List (DagMoveRecord 256) := []
def p26_14Moves := dagMoves p26_14MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_14Autos : DagMovesOK p26_14Mask p26_14Goal 256 p26_14Moves := dagMovesOfCheck (by decide +kernel)
def p26_14Sample : DagSample := (0x361a0c854101a0a01c261a0985410070d8243615040242607,11)
def p26_14Tags := dagTraceTags p26_14Mask 11 (dagTagBases p26_14Stock 0x1175401235011209b 0x2061924c383070912 11) 5 p26_14Data
def p26_14Check := dagCheckNode p26_14Mask p26_14Goal none (dagKnownCloses p26_14Goal p26_14Cuts) 13 p26_14States p26_14Moves p26_14Links p26_14Sample p26_14Tags
def p26_14RootAt (token : Nat) : Bool :=
  let s := rootState p26_14Stock 5 token
  !dagAllowedRoot p26_14Witnesses s.2.1 || dagLocal p26_14Mask p26_14Goal none (dagKnownCloses p26_14Goal p26_14Cuts) s ||
  dagRef 13 p26_14States p26_14Moves p26_14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_14RootAll_0 : treeBlock 0 64 p26_14RootAt = true := by decide +kernel
theorem p26_14RootAll : treeBlock 0 64 p26_14RootAt = true := p26_14RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_14NodeAll_0 : treeBlock 0 13 p26_14Check = true := by decide +kernel
theorem p26_14NodeAll : treeBlock 0 13 p26_14Check = true := p26_14NodeAll_0
theorem p26_14Roots : dagCheckRoots p26_14Mask p26_14Goal none (dagKnownCloses p26_14Goal p26_14Cuts) p26_14Witnesses (dagRef 13 p26_14States p26_14Moves p26_14Links 0) p26_14Stock 5 = true := p26_14RootAll
theorem p26_14Known : Known p26_14Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_14Lower : Lower p26_14Mask p26_14Stock p26_14Goal 6 := by
  apply lowerDag _ _ _ _ p26_14Autos _ _ _ p26_14Known _ p26_14Roots p26_14NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p35_26Mask : Word := 0x68000069a
abbrev p35_26Goal : Word := targetWord &&& p35_26Mask
def p35_26Stock := projectDAGStock p35_26Mask sBase [0, 1, 5, 7, 9, 10]
def p35_26Fact : Bound := (p35_26Mask,p35_26Stock,6,p35_26Goal)
def p35_26Witnesses := unpackWitnesses p35_26Stock []
def p35_26Cuts : List Bound := []
def p35_26Links : DagLinks := dagLookupLinks 0xf1e3c78e3a6d5192e8701 0x100728124834705158d241a46347068d90171a2340307840d0414003f 7 3 11 4 0 4
def p35_26Data : Forest := fun i => decodeNode 3 14 0x31a4068f1a2068b201c685a0107841a105041f8 i
def p35_26States := dagTrace p35_26Mask p35_26Stock 5 p35_26Data
def p35_26MoveCert : List (DagMoveRecord 256) := []
def p35_26Moves := dagMoves p35_26MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_26Autos : DagMovesOK p35_26Mask p35_26Goal 256 p35_26Moves := dagMovesOfCheck (by decide +kernel)
def p35_26Sample : DagSample := (0x5024061f0081044091081014041087c020701810021f0501c4209,12)
def p35_26Tags := dagTraceTags p35_26Mask 12 (dagTagBases p35_26Stock 0x2c89014364249132c8 0x9424a92141a184261c 12) 5 p35_26Data
def p35_26Check := dagCheckNode p35_26Mask p35_26Goal none (dagKnownCloses p35_26Goal p35_26Cuts) 11 p35_26States p35_26Moves p35_26Links p35_26Sample p35_26Tags
def p35_26RootAt (token : Nat) : Bool :=
  let s := rootState p35_26Stock 5 token
  !dagAllowedRoot p35_26Witnesses s.2.1 || dagLocal p35_26Mask p35_26Goal none (dagKnownCloses p35_26Goal p35_26Cuts) s ||
  dagRef 11 p35_26States p35_26Moves p35_26Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_26RootAll_0 : treeBlock 0 64 p35_26RootAt = true := by decide +kernel
theorem p35_26RootAll : treeBlock 0 64 p35_26RootAt = true := p35_26RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_26NodeAll_0 : treeBlock 0 11 p35_26Check = true := by decide +kernel
theorem p35_26NodeAll : treeBlock 0 11 p35_26Check = true := p35_26NodeAll_0
theorem p35_26Roots : dagCheckRoots p35_26Mask p35_26Goal none (dagKnownCloses p35_26Goal p35_26Cuts) p35_26Witnesses (dagRef 11 p35_26States p35_26Moves p35_26Links 0) p35_26Stock 5 = true := p35_26RootAll
theorem p35_26Known : Known p35_26Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_26Lower : Lower p35_26Mask p35_26Stock p35_26Goal 6 := by
  apply lowerDag _ _ _ _ p35_26Autos _ _ _ p35_26Known _ p35_26Roots p35_26NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p41_26Mask : Word := 0x68068001a
abbrev p41_26Goal : Word := targetWord &&& p41_26Mask
def p41_26Stock := projectDAGStock p41_26Mask sBase [0, 3, 5, 7, 9, 10]
def p41_26Fact : Bound := (p41_26Mask,p41_26Stock,6,p41_26Goal)
def p41_26Witnesses := unpackWitnesses p41_26Stock []
def p41_26Cuts : List Bound := []
def p41_26Links : DagLinks := dagLookupLinks 0xf1e3c78d586cca82e4701 0x14c71c0e4b1c805158d271446247c68d90171a2624365040d0414003f 7 3 11 4 0 4
def p41_26Data : Forest := fun i => decodeNode 3 14 0x31a4c513123c68b201c68712165041a105041f8 i
def p41_26States := dagTrace p41_26Mask p41_26Stock 5 p41_26Data
def p41_26MoveCert : List (DagMoveRecord 256) := []
def p41_26Moves := dagMoves p41_26MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p41_26Autos : DagMovesOK p41_26Mask p41_26Goal 256 p41_26Moves := dagMovesOfCheck (by decide +kernel)
def p41_26Sample : DagSample := (0x441f0085442040987c061f018544404098582615110580604,11)
def p41_26Tags := dagTraceTags p41_26Mask 11 (dagTagBases p41_26Stock 0x8da2498130117111 0x20916151944846261 11) 5 p41_26Data
def p41_26Check := dagCheckNode p41_26Mask p41_26Goal none (dagKnownCloses p41_26Goal p41_26Cuts) 11 p41_26States p41_26Moves p41_26Links p41_26Sample p41_26Tags
def p41_26RootAt (token : Nat) : Bool :=
  let s := rootState p41_26Stock 5 token
  !dagAllowedRoot p41_26Witnesses s.2.1 || dagLocal p41_26Mask p41_26Goal none (dagKnownCloses p41_26Goal p41_26Cuts) s ||
  dagRef 11 p41_26States p41_26Moves p41_26Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p41_26RootAll_0 : treeBlock 0 64 p41_26RootAt = true := by decide +kernel
theorem p41_26RootAll : treeBlock 0 64 p41_26RootAt = true := p41_26RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p41_26NodeAll_0 : treeBlock 0 11 p41_26Check = true := by decide +kernel
theorem p41_26NodeAll : treeBlock 0 11 p41_26Check = true := p41_26NodeAll_0
theorem p41_26Roots : dagCheckRoots p41_26Mask p41_26Goal none (dagKnownCloses p41_26Goal p41_26Cuts) p41_26Witnesses (dagRef 11 p41_26States p41_26Moves p41_26Links 0) p41_26Stock 5 = true := p41_26RootAll
theorem p41_26Known : Known p41_26Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p41_26Lower : Lower p41_26Mask p41_26Stock p41_26Goal 6 := by
  apply lowerDag _ _ _ _ p41_26Autos _ _ _ p41_26Known _ p41_26Roots p41_26NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p56_14Mask : Word := 0x38e380000
abbrev p56_14Goal : Word := targetWord &&& p56_14Mask
def p56_14Stock := projectDAGStock p56_14Mask sBase [3, 4, 5, 7, 8, 9]
def p56_14Fact : Bound := (p56_14Mask,p56_14Stock,6,p56_14Goal)
def p56_14Witnesses := unpackWitnesses p56_14Stock []
def p56_14Cuts : List Bound := []
def p56_14Links : DagLinks := dagLookupLinks 0x78f1e3c78d586cd184e4701 0x160a1c0e4034a0614ca271a40347c68d9015a02328307840d0414003f 7 3 11 4 0 4
def p56_14Data : Forest := fun i => decodeNode 3 14 0x51d944c68c1a3c68b201680594107841a105041f8 i
def p56_14States := dagTrace p56_14Mask p56_14Stock 5 p56_14Data
def p56_14MoveCert : List (DagMoveRecord 256) := []
def p56_14Moves := dagMoves p56_14MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p56_14Autos : DagMovesOK p56_14Mask p56_14Goal 256 p56_14Moves := dagMovesOfCheck (by decide +kernel)
def p56_14Sample : DagSample := (0xa068361f10854321509868281510880321f0d854421f0a080321a,12)
def p56_14Tags := dagTraceTags p56_14Mask 12 (dagTagBases p56_14Stock 0x3488a3414436881348 0x62c8421912245198c2 12) 5 p56_14Data
def p56_14Check := dagCheckNode p56_14Mask p56_14Goal none (dagKnownCloses p56_14Goal p56_14Cuts) 12 p56_14States p56_14Moves p56_14Links p56_14Sample p56_14Tags
def p56_14RootAt (token : Nat) : Bool :=
  let s := rootState p56_14Stock 5 token
  !dagAllowedRoot p56_14Witnesses s.2.1 || dagLocal p56_14Mask p56_14Goal none (dagKnownCloses p56_14Goal p56_14Cuts) s ||
  dagRef 12 p56_14States p56_14Moves p56_14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p56_14RootAll_0 : treeBlock 0 64 p56_14RootAt = true := by decide +kernel
theorem p56_14RootAll : treeBlock 0 64 p56_14RootAt = true := p56_14RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p56_14NodeAll_0 : treeBlock 0 12 p56_14Check = true := by decide +kernel
theorem p56_14NodeAll : treeBlock 0 12 p56_14Check = true := p56_14NodeAll_0
theorem p56_14Roots : dagCheckRoots p56_14Mask p56_14Goal none (dagKnownCloses p56_14Goal p56_14Cuts) p56_14Witnesses (dagRef 12 p56_14States p56_14Moves p56_14Links 0) p56_14Stock 5 = true := p56_14RootAll
theorem p56_14Known : Known p56_14Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p56_14Lower : Lower p56_14Mask p56_14Stock p56_14Goal 6 := by
  apply lowerDag _ _ _ _ p56_14Autos _ _ _ p56_14Known _ p56_14Roots p56_14NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p42_22Mask : Word := 0x580580580
abbrev p42_22Goal : Word := targetWord &&& p42_22Mask
def p42_22Stock := projectDAGStock p42_22Mask sBase [1, 3, 5, 7, 8, 10]
def p42_22Fact : Bound := (p42_22Mask,p42_22Stock,6,p42_22Goal)
def p42_22Witnesses := unpackWitnesses p42_22Stock []
def p42_22Cuts : List Bound := []
def p42_22Links : DagLinks := dagLookupLinks 0x78f1e3c78d586cca82e4701 0x16ca258e3834ac6938d201a40287060d90159e23343650410041a003f 7 3 11 4 0 4
def p42_22Data : Forest := fun i => decodeNode 3 14 0x651f1a5c690143060b20167859a1650420106841f8 i
def p42_22States := dagTrace p42_22Mask p42_22Stock 5 p42_22Data
def p42_22MoveCert : List (DagMoveRecord 256) := []
def p42_22Moves := dagMoves p42_22MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_22Autos : DagMovesOK p42_22Mask p42_22Goal 256 p42_22Moves := dagMovesOfCheck (by decide +kernel)
def p42_22Sample : DagSample := (0x981c14201105810160a01c261604080441f0505844200987c1007,12)
def p42_22Tags := dagTraceTags p42_22Mask 12 (dagTagBases p42_22Stock 0x348424893436348881 0x61c1a18422148c2529 12) 5 p42_22Data
def p42_22Check := dagCheckNode p42_22Mask p42_22Goal none (dagKnownCloses p42_22Goal p42_22Cuts) 12 p42_22States p42_22Moves p42_22Links p42_22Sample p42_22Tags
def p42_22RootAt (token : Nat) : Bool :=
  let s := rootState p42_22Stock 5 token
  !dagAllowedRoot p42_22Witnesses s.2.1 || dagLocal p42_22Mask p42_22Goal none (dagKnownCloses p42_22Goal p42_22Cuts) s ||
  dagRef 12 p42_22States p42_22Moves p42_22Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_22RootAll_0 : treeBlock 0 64 p42_22RootAt = true := by decide +kernel
theorem p42_22RootAll : treeBlock 0 64 p42_22RootAt = true := p42_22RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_22NodeAll_0 : treeBlock 0 12 p42_22Check = true := by decide +kernel
theorem p42_22NodeAll : treeBlock 0 12 p42_22Check = true := p42_22NodeAll_0
theorem p42_22Roots : dagCheckRoots p42_22Mask p42_22Goal none (dagKnownCloses p42_22Goal p42_22Cuts) p42_22Witnesses (dagRef 12 p42_22States p42_22Moves p42_22Links 0) p42_22Stock 5 = true := p42_22RootAll
theorem p42_22Known : Known p42_22Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_22Lower : Lower p42_22Mask p42_22Stock p42_22Goal 6 := by
  apply lowerDag _ _ _ _ p42_22Autos _ _ _ p42_22Known _ p42_22Roots p42_22NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p58_22Mask : Word := 0x596580580
abbrev p58_22Goal : Word := targetWord &&& p58_22Mask
def p58_22Stock := projectDAGStock p58_22Mask sBase [1, 3, 4, 5, 7, 8, 10]
def p58_22Fact : Bound := (p58_22Mask,p58_22Stock,7,p58_22Goal)
def p58_22Witnesses := unpackWitnesses p58_22Stock []
def p58_22Cuts : List Bound := [p42_22Fact]
def p58_22Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p58_22Data : Forest := fun _ => (0,0)
def p58_22States := dagTrace p58_22Mask p58_22Stock 6 p58_22Data
def p58_22MoveCert : List (DagMoveRecord 256) := []
def p58_22Moves := dagMoves p58_22MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_22Autos : DagMovesOK p58_22Mask p58_22Goal 256 p58_22Moves := dagMovesOfCheck (by decide +kernel)
def p58_22Sample : DagSample := (0,0)
def p58_22Tags : Nat → List DagSignals := fun _ => []
def p58_22Check := dagCheckNode p58_22Mask p58_22Goal none (dagKnownCloses p58_22Goal p58_22Cuts) 0 p58_22States p58_22Moves p58_22Links p58_22Sample p58_22Tags
def p58_22RootAt (token : Nat) : Bool :=
  let s := rootState p58_22Stock 6 token
  !dagAllowedRoot p58_22Witnesses s.2.1 || dagLocal p58_22Mask p58_22Goal none (dagKnownCloses p58_22Goal p58_22Cuts) s ||
  dagRef 0 p58_22States p58_22Moves p58_22Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_22RootAll_0 : treeBlock 0 64 p58_22RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_22RootAll_64 : treeBlock 64 64 p58_22RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_22RootAll_m1_0 : treeBlock 0 128 p58_22RootAt = true := @treeBlock_merge 0 64 64 p58_22RootAt p58_22RootAll_0 p58_22RootAll_64
theorem p58_22RootAll : treeBlock 0 128 p58_22RootAt = true := p58_22RootAll_m1_0
theorem p58_22NodeAll : treeBlock 0 0 p58_22Check = true := rfl
theorem p58_22Roots : dagCheckRoots p58_22Mask p58_22Goal none (dagKnownCloses p58_22Goal p58_22Cuts) p58_22Witnesses (dagRef 0 p58_22States p58_22Moves p58_22Links 0) p58_22Stock 6 = true := p58_22RootAll
theorem p58_22Known : Known p58_22Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p42_22Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_22Lower : Lower p58_22Mask p58_22Stock p58_22Goal 7 := by
  apply lowerDag _ _ _ _ p58_22Autos _ _ _ p58_22Known _ p58_22Roots p58_22NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p58_22Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p41_28Mask : Word := 0x70070001c
abbrev p41_28Goal : Word := targetWord &&& p41_28Mask
def p41_28Stock := projectDAGStock p41_28Mask sBase [0, 3, 5, 8, 9, 10]
def p41_28Fact : Bound := (p41_28Mask,p41_28Stock,6,p41_28Goal)
def p41_28Witnesses := unpackWitnesses p41_28Stock []
def p41_28Cuts : List Bound := []
def p41_28Links : DagLinks := dagLookupLinks 0xf1e3c78d586cca82e4701 0x14c71c0e4b1c805158d271446247c68d90171a2624365040d0414003f 7 3 11 4 0 4
def p41_28Data : Forest := fun i => decodeNode 3 14 0x31a4c513123c68b201c68712165041a105041f8 i
def p41_28States := dagTrace p41_28Mask p41_28Stock 5 p41_28Data
def p41_28MoveCert : List (DagMoveRecord 256) := []
def p41_28Moves := dagMoves p41_28MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p41_28Autos : DagMovesOK p41_28Mask p41_28Goal 256 p41_28Moves := dagMovesOfCheck (by decide +kernel)
def p41_28Sample : DagSample := (0x44200105442040a08006200185444040a0582815110580604,11)
def p41_28Tags := dagTraceTags p41_28Mask 11 (dagTagBases p41_28Stock 0x8da2498130117111 0x20916151944846261 11) 5 p41_28Data
def p41_28Check := dagCheckNode p41_28Mask p41_28Goal none (dagKnownCloses p41_28Goal p41_28Cuts) 11 p41_28States p41_28Moves p41_28Links p41_28Sample p41_28Tags
def p41_28RootAt (token : Nat) : Bool :=
  let s := rootState p41_28Stock 5 token
  !dagAllowedRoot p41_28Witnesses s.2.1 || dagLocal p41_28Mask p41_28Goal none (dagKnownCloses p41_28Goal p41_28Cuts) s ||
  dagRef 11 p41_28States p41_28Moves p41_28Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p41_28RootAll_0 : treeBlock 0 64 p41_28RootAt = true := by decide +kernel
theorem p41_28RootAll : treeBlock 0 64 p41_28RootAt = true := p41_28RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p41_28NodeAll_0 : treeBlock 0 11 p41_28Check = true := by decide +kernel
theorem p41_28NodeAll : treeBlock 0 11 p41_28Check = true := p41_28NodeAll_0
theorem p41_28Roots : dagCheckRoots p41_28Mask p41_28Goal none (dagKnownCloses p41_28Goal p41_28Cuts) p41_28Witnesses (dagRef 11 p41_28States p41_28Moves p41_28Links 0) p41_28Stock 5 = true := p41_28RootAll
theorem p41_28Known : Known p41_28Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p41_28Lower : Lower p41_28Mask p41_28Stock p41_28Goal 6 := by
  apply lowerDag _ _ _ _ p41_28Autos _ _ _ p41_28Known _ p41_28Roots p41_28NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p43_28Mask : Word := 0x70070071c
abbrev p43_28Goal : Word := targetWord &&& p43_28Mask
def p43_28Stock := projectDAGStock p43_28Mask sBase [0, 1, 3, 5, 8, 9, 10]
def p43_28Fact : Bound := (p43_28Mask,p43_28Stock,7,p43_28Goal)
def p43_28Witnesses := unpackWitnesses p43_28Stock []
def p43_28Cuts : List Bound := [p41_28Fact]
def p43_28Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p43_28Data : Forest := fun _ => (0,0)
def p43_28States := dagTrace p43_28Mask p43_28Stock 6 p43_28Data
def p43_28MoveCert : List (DagMoveRecord 256) := []
def p43_28Moves := dagMoves p43_28MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p43_28Autos : DagMovesOK p43_28Mask p43_28Goal 256 p43_28Moves := dagMovesOfCheck (by decide +kernel)
def p43_28Sample : DagSample := (0,0)
def p43_28Tags : Nat → List DagSignals := fun _ => []
def p43_28Check := dagCheckNode p43_28Mask p43_28Goal none (dagKnownCloses p43_28Goal p43_28Cuts) 0 p43_28States p43_28Moves p43_28Links p43_28Sample p43_28Tags
def p43_28RootAt (token : Nat) : Bool :=
  let s := rootState p43_28Stock 6 token
  !dagAllowedRoot p43_28Witnesses s.2.1 || dagLocal p43_28Mask p43_28Goal none (dagKnownCloses p43_28Goal p43_28Cuts) s ||
  dagRef 0 p43_28States p43_28Moves p43_28Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p43_28RootAll_0 : treeBlock 0 64 p43_28RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p43_28RootAll_64 : treeBlock 64 64 p43_28RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p43_28RootAll_m1_0 : treeBlock 0 128 p43_28RootAt = true := @treeBlock_merge 0 64 64 p43_28RootAt p43_28RootAll_0 p43_28RootAll_64
theorem p43_28RootAll : treeBlock 0 128 p43_28RootAt = true := p43_28RootAll_m1_0
theorem p43_28NodeAll : treeBlock 0 0 p43_28Check = true := rfl
theorem p43_28Roots : dagCheckRoots p43_28Mask p43_28Goal none (dagKnownCloses p43_28Goal p43_28Cuts) p43_28Witnesses (dagRef 0 p43_28States p43_28Moves p43_28Links 0) p43_28Stock 6 = true := p43_28RootAll
theorem p43_28Known : Known p43_28Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p41_28Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p43_28Lower : Lower p43_28Mask p43_28Stock p43_28Goal 7 := by
  apply lowerDag _ _ _ _ p43_28Autos _ _ _ p43_28Known _ p43_28Roots p43_28NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p43_28Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p42_30Mask : Word := 0x780780780
abbrev p42_30Goal : Word := targetWord &&& p42_30Mask
def p42_30Stock := projectDAGStock p42_30Mask sBase [1, 3, 5, 7, 8, 9, 10]
def p42_30Fact : Bound := (p42_30Mask,p42_30Stock,8,p42_30Goal)
def p42_30Witnesses := unpackWitnesses p42_30Stock []
def p42_30Cuts : List Bound := [p42_14Fact]
def p42_30Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p42_30Data : Forest := fun _ => (0,0)
def p42_30States := dagTrace p42_30Mask p42_30Stock 7 p42_30Data
def p42_30MoveCert : List (DagMoveRecord 256) := []
def p42_30Moves := dagMoves p42_30MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_30Autos : DagMovesOK p42_30Mask p42_30Goal 256 p42_30Moves := dagMovesOfCheck (by decide +kernel)
def p42_30Sample : DagSample := (0,0)
def p42_30Tags : Nat → List DagSignals := fun _ => []
def p42_30Check := dagCheckNode p42_30Mask p42_30Goal none (dagKnownCloses p42_30Goal p42_30Cuts) 0 p42_30States p42_30Moves p42_30Links p42_30Sample p42_30Tags
def p42_30RootAt (token : Nat) : Bool :=
  let s := rootState p42_30Stock 7 token
  !dagAllowedRoot p42_30Witnesses s.2.1 || dagLocal p42_30Mask p42_30Goal none (dagKnownCloses p42_30Goal p42_30Cuts) s ||
  dagRef 0 p42_30States p42_30Moves p42_30Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_30RootAll_0 : treeBlock 0 64 p42_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_30RootAll_64 : treeBlock 64 64 p42_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_30RootAll_m1_0 : treeBlock 0 128 p42_30RootAt = true := @treeBlock_merge 0 64 64 p42_30RootAt p42_30RootAll_0 p42_30RootAll_64
theorem p42_30RootAll : treeBlock 0 128 p42_30RootAt = true := p42_30RootAll_m1_0
theorem p42_30NodeAll : treeBlock 0 0 p42_30Check = true := rfl
theorem p42_30Roots : dagCheckRoots p42_30Mask p42_30Goal none (dagKnownCloses p42_30Goal p42_30Cuts) p42_30Witnesses (dagRef 0 p42_30States p42_30Moves p42_30Links 0) p42_30Stock 7 = true := p42_30RootAll
theorem p42_30Known : Known p42_30Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p42_14Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p42_30Lower : Lower p42_30Mask p42_30Stock p42_30Goal 8 := by
  apply lowerDag _ _ _ _ p42_30Autos _ _ _ p42_30Known _ p42_30Roots p42_30NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p42_30Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p56_22Mask : Word := 0x596580000
abbrev p56_22Goal : Word := targetWord &&& p56_22Mask
def p56_22Stock := projectDAGStock p56_22Mask sBase [3, 4, 5, 7, 8, 10]
def p56_22Fact : Bound := (p56_22Mask,p56_22Stock,6,p56_22Goal)
def p56_22Witnesses := unpackWitnesses p56_22Stock []
def p56_22Cuts : List Bound := []
def p56_22Links : DagLinks := dagLookupLinks 0x78f1e3c78d586cd184e4701 0x160a1c0e4034a0614ca271a40347c68d9015a02328307840d0414003f 7 3 11 4 0 4
def p56_22Data : Forest := fun i => decodeNode 3 14 0x51d944c68c1a3c68b201680594107841a105041f8 i
def p56_22States := dagTrace p56_22Mask p56_22Stock 5 p56_22Data
def p56_22MoveCert : List (DagMoveRecord 256) := []
def p56_22Moves := dagMoves p56_22MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p56_22Autos : DagMovesOK p56_22Mask p56_22Goal 256 p56_22Moves := dagMovesOfCheck (by decide +kernel)
def p56_22Sample : DagSample := (0xa068381f11058321609868281611080321f0e058441f0a080321a,12)
def p56_22Tags := dagTraceTags p56_22Mask 12 (dagTagBases p56_22Stock 0x3488a3414436881348 0x62c8421912245198c2 12) 5 p56_22Data
def p56_22Check := dagCheckNode p56_22Mask p56_22Goal none (dagKnownCloses p56_22Goal p56_22Cuts) 12 p56_22States p56_22Moves p56_22Links p56_22Sample p56_22Tags
def p56_22RootAt (token : Nat) : Bool :=
  let s := rootState p56_22Stock 5 token
  !dagAllowedRoot p56_22Witnesses s.2.1 || dagLocal p56_22Mask p56_22Goal none (dagKnownCloses p56_22Goal p56_22Cuts) s ||
  dagRef 12 p56_22States p56_22Moves p56_22Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p56_22RootAll_0 : treeBlock 0 64 p56_22RootAt = true := by decide +kernel
theorem p56_22RootAll : treeBlock 0 64 p56_22RootAt = true := p56_22RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p56_22NodeAll_0 : treeBlock 0 12 p56_22Check = true := by decide +kernel
theorem p56_22NodeAll : treeBlock 0 12 p56_22Check = true := p56_22NodeAll_0
theorem p56_22Roots : dagCheckRoots p56_22Mask p56_22Goal none (dagKnownCloses p56_22Goal p56_22Cuts) p56_22Witnesses (dagRef 12 p56_22States p56_22Moves p56_22Links 0) p56_22Stock 5 = true := p56_22RootAll
theorem p56_22Known : Known p56_22Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p56_22Lower : Lower p56_22Mask p56_22Stock p56_22Goal 6 := by
  apply lowerDag _ _ _ _ p56_22Autos _ _ _ p56_22Known _ p56_22Roots p56_22NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p59_30Mask : Word := 0x79e78079e
abbrev p59_30Goal : Word := targetWord &&& p59_30Mask
def p59_30Stock := projectDAGStock p59_30Mask sBase [0, 1, 3, 4, 5, 7, 8, 9, 10]
def p59_30Fact : Bound := (p59_30Mask,p59_30Stock,11,p59_30Goal)
def p59_30Witnesses := unpackWitnesses p59_30Stock []
def p59_30Cuts : List Bound := [p58_30Fact, p43_30Fact, p51_30Fact, p27_30Fact, p58_14Fact, p43_26Fact, p59_28Fact, p59_22Fact, p57_28Fact, p57_30Fact, p57_22Fact, p42_14Fact, p43_22Fact, p42_26Fact, p58_28Fact, p26_14Fact, p35_26Fact, p41_26Fact, p56_14Fact, p58_22Fact, p43_28Fact, p42_30Fact, p50_14Fact, p56_22Fact, p41_28Fact]
def p59_30Links : DagLinks := dagLookupLinks 0x15d60aeb057582bac15d60aeb057582bac15d60aeb057582bac15d60aeb057582bac15d60aeb057582bac15d60aeb057582bac15d60aeb057582bac15d60aeb057506ba435d01ae8057402b9c35cc1ae6057286b8875c40ae2057102b8815c40ae2057102b8815c40ae2057102b8815c40ae2057102b8815c40ae2057102b8815c40ae2057102b8815c40ae2057102b8815c40ae2057102b8815c40ae2057102b8815c40ae2057102b8815c40ae2057102b8815c40ae2057102b8815c40ae2057102b8815c40ae2057102b8435be2ade0d6e86b7035b61ad9156c06b5c35ac1ad31d6906b40559c2ace056512b2435901ac70d6382b18358c0ac50d6092b0415820ac1056082afc557a2abd055e82af035761ab9155c82ae0356c2ab6055a86ad035680ab4055a02acc35641ab205580aac015600aaf0d5706ab815582aab0d5582aa835521aa80d5386a98354a1aa40d5186a8c15441aa0154f86a78353a1a9c0d4d86a6835302a970d4a0ea4c35241a910d478aa3455181a8a154502a18950a1a85054282a14150a0a85054282a14150a0a840d4202a1015061a820d4102a0054fe1a7f053e0e9ec34f60a7b053d829ec14f60a7a0d3c869e034ee1a760d3a869d034e61a720d38869bc54dc1a6d0d36069ac34d03a670d330699054c61a620d300a97854ba1a5b152d8295c94ac1a56052b0295434aa0a5315290694434a01a5005270a934349a0a4d052492920348e1a460d228691034842a4205200a8f854782a3a151c0a8d8546a1a331519828cc14622a2f15168a8b034580a2a1514868a414501a270d1382898344a1a240d118688834402a1e150e0a86c34322a180d099684834221a100d0802840141e1a0e0d0702838141c0a0d0d058a818b40a1a0315018280834040a010d00067fc33fa29fc0cfd867e453ee29f514fa067d013e619f20cf8867bc53de09ee0cf6867b033d429e90cf40679c33ca29e40cf20279013c619e20cf08678413c019de14ee0a76853b219d714ea8a74c53a229d00ce786738339a19cc0ce602730139809cc04e50a720538e19c60ce20a70c338419c204e086704137e29bf04df066f0537809bb0cdd826ec137609ba0cdd026e8137029b804db866dc136e09b60cda866d4136a09b504da826d0336809b404d90a6c4336209b104d8066bc335c19ad0cd6826b0335049a804d40269c334c19a50cd206690134809a30cd1066843340199f0ccf066743338199c04ce026701338099b0ccd066643330199804cb8664c9326099304c98264c1324199204c902644332209900cc78663c131e098b24c5066243310198804c4026185308298214c0865fc52fe097d14be065f012f6197b04bd825ec12f6097914bc065dc32ec19750cba065cc32e609720cb9025c812e4097204b9025c812e0296f0cb7065b432d8196b0cb5065a432d019670cb30659432c819630cb10658432c0195f0caf0657432b8195b0cad0656432ac395414a98654832a2194d24a49251c528c19450ca206500927e193e0c9a2a4cc326419310c98064bc325c192e0497024b8125a192c0c95864a8325409290c930e488923e391d148d8a464522e29151488924349216290914838a40c91f878f53c74b239871be78dc1c6d0a36431aa48d314680e338519a18cc0c6412314718628c01c5e122e4716478b10c578a2b4515818a91c538a2907140489d1c4d8a25c9126488e2c470222c711418871c41921f8b0f448771c3a0e1c090d6586724319218450ba4859242c0615850aa185124269211cd08a28402c1e8e0ec507038370c1a8a0cc5060382e14160a0ac305228280c1212080903658181c0a8e048702218100c07860345014380814028e0048ffe27fd13fd89fe44fee27f513f989fcc0fe607f113f789fb06fd047e423f08df7c4fb647d913eb0df504fa427ce23e609f284f8c47c413e011ee4ef6477a663d18de806f32779713ca89e502f22378f13c60de246f10178613c111df88ef0677613ba09dbcaeda276b13b391d8c8ec4175f1bac99d602eac27531ba61dd284e8e373b639c89cd48e66273113970dcb04e5427271b901dc746e305714238811c346e124705238189bfc8dfa26fb137c0dbd84de636f20b7711ba88dca56e02b6e11b684dae36d22b6809b384d9446c71b6191b006d7846bb0b5c89ad48d6246af135705aa4ad4c36a4135109a804d3c26992b4b0da580d1e768a2b4409a108d061681133f0d9f04cf42678133a119c46cd856691b330d9904cc0465e132d8d9606cac26541328119384c94464623218d8f8ac7c063a231b118d42c60562f0b16898b02c52362523110d8804c3c261d0b0c9185c4c2a26140b09858444c1c360b1b05818282c0e36032300898002bfe15fb22fd817e82bf025f51afa817d02be805f402f9097b88bd445e90af2917940bc815e402f08d770abae55d322e7157304b9045c32ae0896f86b7825bb0add816e06b6c25b412d8116b84b5635a81ad3096942b46259e2ace856648b28559022c6116284b0c45831abf155f42af245780abc015dc2aee05760abb015d42ae815730ab9055c04ade156e0ab5115a04ad005670ab20d578caba155c0aac8d5586aa635501aa6115246a84753e229d114e04a68453022968d4a86a4e3523228f9146c8a2e45141a888d4386a18250a1284854186a082502127d9d3e449ec34f31a78893b869d444e622720938089bc24db1a6b9135449a244d1026691320a98a34c21a60092f0897234b52258152bc295644a7225191284493e249b224b91240e91a348b12439121068fa747b123c0d1b188d4246812330918c68b8745a122c0916008ae1457022b0515048a6145112270d130489614443a1e9d0d8e86064293a0fa9059281c840929fdb8fcd07da63e639ef20f5ce7a453d011e49cf0cc77683b439d620e910738839539c814e1d2708338021bba4dc4c6d8536919b290d78e6b2535619aa08d4466966342499d9cccd065e432b219314c84a636631721881cc38460e72f97178a0ba125c462db396a1cb31058692bd3159a8ab0e548829d394b98a40e5108283293d249d0c4d88267293114974a4a8925119278893444924241411ca08d86466322b41121c871042a721121070c8304412320330fda07cd03d871e918f30c77ce3b641d340e79071d038451ba40d99c6b0e35421a528cf9866c8326818c38c508620430a318310bf905f442f4317338b9045c042da316730afa0560e2a6514c38a1a44fc8270712f48941c484e2328110488610420820270f9407b0c3c881e020ec206f38341c188c0b860599429d813c90935846981fdc0e6c06760301c151809a7041601b2c0c0c056501f600b24006a0001 0x8ce01c8cc01c8ca01c8ce3408cc3408ca0408ce3348cc3288ca01083201c8c602883001c82c01c82801c84e01c82401c8c402882201c81c01c84c01c84a01c8540348c202884801c81601c8c002881401c8c89488c66408c46428543298c231d8c001d82e01c81e01c85831c85631c84e33485462a84c34284a33684832a89a33484201086c33483401089401089801084433489801085a01083633485a0108420108340108be0288bc0288be31d8bc01d87431c87231c86e34c83801086a01083801082a01c89a31c86c31c89801c85a01c86e31c8963288320288300288c601c82c02884e02882802882402884c02884a0288220288c401c81c0288520348480288c201c81602882e02881e0288140288c001c8c63408c43348c23408ba9488c63408526298c43428c231e8c00118c03408be01c8bc01c8be3408be31e8bc0118bc3408480348520288ac01c8aa01c8a801c84e04082c03484e03482a02882803482804084c03482403484a0348220348a601c81c03481e03481603484a0408480408460288a401c81c0408160408140348a201c8a001c89e01c81404089c01c8b83408b63348b43408ba6488b834085262a8b63428b432a8b20118b23408b03408b032a8ae0118ae3408ac3408aa3408a833689e0118a8c4c8466368a63428a433689c0118a4c4c8a23408a034089ec4c89cc4c89a32884402889a33484403489a63484201c86c63483401c84463489801c83663485a01c86e64c83801c86a01c89a62883e02889a34086c32889a63489803489804085a02886e32889634086c33486a02886a03485802885602886603489402888a01289403486632989404289264c88802889064c88602888401c88e34c88202888c34c89264089063488e31c88002888c01c87432887232886602887e01287c01c88a04086663488a03488864088663488034c88431c88201c88033c87003487c01c87e04087c04087233487a01c87004087a01c87ac4c87833487832883c02887863483a034878640860040878c4c85e03485c02887601285c640876040876c4c87432887232887434087233487434087004087233487234287001e870f4c86c32885a02886e32886c33486c33483603486c93483402883693485a02886e34c86e94c83802886c93483403486c63485a03486e64286a01286cc4086a03486ac4086401c86802884462886802886804085a03486604086403486631d86404286204085e02886003483c634860034860c4c85c31d85e04285cc4c85a03483693485a03485ac4085832885632885834085893585603585634084e32884c32884a32885434084e63484c64284a63684862a85432a84401c84201c83601c83401c83801c84002884e34084e33483e02884c33484a33484a34084e34084c33484e33485234084e93484c94284a93684862985231e84834085034084ef4c84ec4084cc4284a93584863584631e84af4c848f4c846c4c84404083602884204083402884433484203483802884004083603483e04083403483c03483a03483c34083a04083cc4c83ac4c836028834028838028836034834034836334834034838042836c40834c4083232882c32882632882432882032881a32881632882e32881e32882c33482a32882633482634082433482033481a33481e33481633481a34081634082a34c83234082c33483034082233482833482033482633482a94183293583063582e03582ac4282c94282862982632982e34081e33482834082634081834082cc4282a942828635826335828f4c826f4c82493782263781c62b82033781a32b81831f81e03781602b81401f81201381cf4c81af4c818f4c816f4c814340814f4c812334812340812340812f4c79064079c6286d63345a80288106346ac6287ec03450e02880c6346aa62850c0288086345ba0288066345080288006345b80287fe6345b60287fa63450202879e65881064c80c6404e602880e64c8046407700344e402880a6404e20288006405820288086405800287fc64c5b404076e03456e02879ec4d810c4180e9417f03417f602a7e601e4dc01c79ef4e80cc4e80a9358086357f402a7e401e4da01c806c438049438029378006437fe6377fc62b7ee3437fa3377f832b7f202a7e201e4ca01c7f864c7660344c002877094e5b463576e6297f634e7f43427f23407660296c26587ea03455401c6c064c55201c6b031c7f06346a86287e80345000287ee6344fe0287f064c7ee6404d80287ec64c5c83285ce3285cc3287ecc417ea31e5c231c7e80415ce64e5cc6427ea34e7e864c5c032858c6587e633455431c58a64c5ba6407e433455231c5b864e5b66427e23345b493658264e58064256e6367e634e7e43427e23407de6347e064c7d40407de64c5ac0407d20347e09357de6357dc02a7da02a7c401e7d4c407dc34c7da3406be6407d834c7d633454e01c79c6406d23285a80406a431c7d003479c6357d831e6a231c7c201e79c9406bc31c7ce04058801c6d26407d83406bc31c7cc04054c01c79a64062c3285a40407ca03479a6357d631e7c001e79a94062031c7c804051e01c62c6407d634062031c7c604051601c7d23286a031c7d00407ca0286ba31c7ce04c7c80347d49355ac6357d234e5506406ba31c7cc04c7c60345a86357d034e7ce31e7cc01e69e01c5a46357ca34e7c831e7c601e7c433454e31c7c204c7c00345ac9407c43405a89407c234058831c54c01c5a49407c034051e31c51601c7ba6347be64c7bc6407ba6407b864c5a004074c03456c0287be9417b03417b402a7a201e7bc9437ba6437b862b7ae3437b632b7b202a7b664c7460345a063574c6297b434e7b23407460296b86587a633454a01c6ae31c7a40407b06346906287ac3347ae6347b064c7ae64068e6287aa3346466287ac34c7aa3407ac64c6443287aa64e63e3287a864c7946586263286306287a894179464d7a631e7a001e79494e63063661e31c51c01c62664e7a634e61e31c7a402a51401c7a233454a31c7a00345a093656c6367a234e7a034e51c31c51401c73e64c73c64073864073264c59804073064068a6344fc03472e64059603479e6346886284fa02879c62a6c432a68632859402a7266405920347246404f403472264059003471c6404ee03471a6404ec03471864c58e04071264c4e80406c262858c0286c062858a0286be62879c34c79a33479c6406bc32879804058802879a64062032879604051e0286ba32879804c7960346b862879433463093679464e61e32851c0286b66345860346b463479234c62e34073264c58404079064c57603472c65878e64c78a6404e603478264058203478864058003478c64c77e6404e40347700287866404e203477a64c57e04056e03476e02872cc4d78ec4178c64177634157c02a4dc02876c01e72cf4e78ac4e78893578663557a02a4da02876a01e784c4378294378093777e64377c63777a62b77434377833777231f57802a4ca02876801e77664c7746404d803477264c4c003476602857e93577064e76e62a76c34e76a34276834076601d76464c57604076264c61204076003476493576263575e01e57402a75c01e57693561263576034e612c4075e34c75c34075864075a64c75664075464c57204056c03474c02875a64175234157002a74a01e75894375664375462b75034374e31f74801e75264c75064074e64c74602857293574c62a74a34e74834074601d72864c4d604074464c61203474264c56e04057e0346f002874064c56c0405720346ee02873ef5873ec417366416ec01e73cc4373a64373463773834370c31f6ea01e736f58734f586e801c732f5856404c55e034730f4e72ec4172c94e72a6415620364d00346e601e5600366e401e728f584ce04c60c034726c4372494372293772064371663771e62b71c34371a32b70a31f55c0364ca0346e201e718f5855a04c716f5855804c5560286e001c714f584c804c712f584c204c71064c4c00406de02870e64c6dc02870cf586da01c70af584be04c6d801c57e93670864e70663670434e7023427003406fe01d6129406fc34c6fa3405729366f86366f634e6f43406f201d6f0c586eec4c6e83586e034c6ecc4e6eac4c6e83426da0116e6c586e4c4c60c64c6e2c4c5566426e03426d80116dec586dcc4c6da3586d834c6c06345d00406be6346d634c62c3405500346c26585ce0346c064c5cc0346c29586d40345540286c094c5520285ce94e5cc9426d434e6b03286be6406d234c62c3345500406be9406d034c6ce33454e0286d29406d03406bc3286cc04054c02862c9406ce3406203286ca0405160285509406ba3286cc04c6ca0346b86586263346b89586c833454a02862694e6c834e61e3285140286c601e6ae3286c60406c09345460346be9346c434c6223405440346c294e6c09426b001e6be9406bc34c6203346ba0406b894e61e3346ae01e6b6c586b4c4c65a35861c3406b03346ae3346b20406b0c586aec4c6580586180406886586ac64c6aa6405c80345c60346820285c4034688c4d6acc416a83415c202868001e688f4e6aac4e67e01e6a864c5c00346a634c6060406a43406a00346a234067c01e6a66356a434e6a233469e03467a01e6066356a034e69e04069c94c69a94069265869862869632867803469402869263d69034168e33564632967601e69064c64433468e64e63e33468432a67402a5be04068c34c60603468af4e68894e67201e68634067001e5bc04066e02868434c66c02868264e68034e67e34266e01d60694067c34067a04c67864a67634e67404164203566c01d672c58670c4c64c05866ec5866cc4c66405866a63464034066a64e63e34066832a66602a668f5866401c666f5863c04c66401c6626286603405420286563285fe04054004c53c02866263665e33665233453e0365fc05853602866264c65c3345fa04c53a034662c5865a3405f8058538040660f5865a328532028660c4c65e34c65c3345f604c53403465ec5865a6405f405853004065cc4e65a64e5f204e65801265804065464165634e6523405f004065001e5ee058654f585ec02864e01c652c4c5ea04c64c012650c4e5ec64e64e32a64c04e64663464a34c64834064a64c64433464864e63e3344ba04c64664e64434e63e34064202a642f4c63c05864064e63e3404b804c5d604c63ef4c63c01e63663462c34052e03463664062c33452e04063a03463693562a32a52c02a52e93563a34e63432a62802a63265862633463864c63063463294d63864162432a52a02a63064052604c52203463693662233652403652004c5e604c51803463664062033463404051e03463093563264e61e33451c034630f4c62ec4c61c3405e204c51a0405e004c62cf4c61c33451203462cc4062a340620334628040516034626c4e62434e61e33451403461a01e622c4c61c9405dc04c510040620c4261ec4061c6425da04261801261ac4c6180406103346043286160405e80345a862a61634e61432a60a02a6020285fc0585e604c60833461404c5e40405f80585e204c5e004c57693661262961034e60ec4c60c34c55e64260c31d55093460833460a04c5de0405f40585dc04c608c4c5f20585da04060662960434e602040600c4c5ec0585ea04c5fc34c5f83285426365fe34e5fa3365f60365f00345ee04c5f864253c3425f40425ea0405fcf585fac585366405f83585f20405f6c585326405f40585f20405f0c4c5ee94d5ec31d5ea04c5e634c5e233452e9365e834e5e43365de0365e29425226425dc0425e6f4c5e4c4c5189405e234c5da0405e03415dec4c5129405dc04c5da0405d80585d604c5d834c5d86415d604c5d634c5d03405d464c5c83345ce3345cc3345d4c415ca32a5c23285d20415d264c5c03345d0f585cec4e5ccc425ca34e5c8c435c66435c46375c23425c00435bc01f5bef585bcf5859864c58a63458434058c6585b864058233458a64c5ba64058033458c9585b233455432858a94c5ba9405b03345523285b894e5b69425ae33458294e58094256e9365b46365b234e5b03425ae3405ac3345503285a804c5a40345aa33454e3285a604c5a20345ac6405aa3405a86405a634058832854c0285a46405a234051e32851602859e33454a32859c03456c9365a063659e34e59c34e51c32851402856a34054833459a04c528040598f5856434c54005852604c596c4c58a93456234054633456034054433459404c52404055e34c53c05852204c592c4e59093555c34058ef5855a34c52004c58c94e58a94258804c51e03451c034586c5853805851a040536058518040584f5856434c582c4e580c4256e93557e62a57c34e57a34257834057664057434056c93557262a57034e56ef5856cf4c55834c56ac4c55e34c568c58566c4c55634c564f4c562c58560c4c55e34c55cc4c55a94155864155631e55434e55234255064054e34054c04c51603454a34e514034548c4c532058512040546c58544c4c53005851004054035853832854264c53e34c53a334534034542c5853c358536340532040540f5853ec5853864053c35853004053ac4e53864e53634e534c4e53234e53004e52634c51a33452e64052c34051e33451603452a34e51c334514034528c4c52234c518340512040526f4c524c4c51a94052234c51004052094151ec4251cc4051a642518342516c42514c405123425100424fa65850e64c50c6404e63345066404e033450a6404de3344fac4d50ec414dc3285000414faf4e50cc4e50a6354da328508c435066435046374ca3284fe0435020374b601f50064c4fe6404d83344f664c4d43404fcf4e4fa94e4f86414d03344f6f584cc34c4bc0584f49434f26434f062b4ca3344ee0434ec02b4b401f4eaf584c634c4e8f584c234c4ba04c4e6c434e49434e29374e06434de6374d262b4dc3424da3364ca3344d80434c002b4b201f4d6f584ce34c4d4f584cc34c4d2f584c434c4d0c4c4ce6414cc3414cac404c862b4c632b4c431f4c202b4be01f4b00134c0f584be34c4b804c4ae01e4bc3584bc34d4b804c4ba0364b834c4b664c4b23404b4f584b034c4ae0584b2f584b034c4ae3583f09583d89403d29343c064c34a64021204c1fa0404ac9583d09343be64c3486404aa35829e34c1ec0343ea9644a89584a694c49a64031663447804018a0343d49644a094c4946403466344760401f80343d29584a494c3d69344926403446344740401f60343eaf594a8f4d3d495948e63448462a31062847e34d47203446c02a1840283eb25a4a6f5a3d294d4a494148c63448262a30e62846a02a1820284a2f4f4a094f49e94348a63447c34f49c34346802a1800283d4c5a3d2c4e3d694e3246281ce02849af4f498c4f496c4349494f49294349093748e64e48c64248a64047a34f48833748603646602a17002834695a34494e48465a48264e3246284700404800361b202847e95847c94c47a64030c63446e04017e034478f4f47694f47494347264e47032a20032846e04f1f895a1f694e46c65a46a64e46864c1ce6284663401b23284649583d094c46064033a6344543584483401ec04c45e63430862845234c44633443e04046494145c6343d094145a63445662a30662845034c44433443202a3d0c4c32262844e35844234043c04c1cc028462c4146094145e65a45c64c45a64043a04045803643002a33a94c45664c32262844c35844034043804c1b002845494145265a45064044e62a44c32a30432843604042e02a44ac4144894144665a44464044262a44032a43404042c02a1ec94143e65a43c62a43a33443832a30232843604c4340341ecc4c43264c1cc6284303401b032842e05842c0403c896442a94c4266403306344063403c895942263441a62a2fc62841634d41034140e3354023343fc02a42a94f42063441434f3c8c5a3206284003401ca028428c4f42694f42493742264e42064041234f41e33741c0363fa02a33095a41a65a3206283fe3404180361ae02841695841494c4126402fa63440c34041095a2f863440a34040e95a2aa63440c35a40a34c408c4f40694f40493740264e40062a3fe32a3f802a3fc65a1ca6283fa3401ae3283f80403f6f6437e6582060583f6c4d37c6403f4c4f37a6403f234f3f0f643746582d43642863581da04c1d40343ef25a3ecc4d3ea95a3d29363726403286362f26341d803617a0343d09363706403266362f06343e834c2843401d60363e6c4f3e494f3e293736c6403e034f3de32b1d20361760343dcf6436a6582803581d004c3daf643646582ac35817204c3d8f642d036427a34c25a0581c60343d6c4e3d495a3d294e3246341ce0343d094c3226343ce3583cc3403ca04c1cc0343c895a3206343c63401ca0343c4c643c2c5831e6402cc36427234c2560581c804026e34c2540583c0f643bef5837e6643746582520581c404c1ba0343bcf4f3bac4f3b8c433b694f3b49433b29373b064e3ae6423ac6403aa34f3a832b1c20361700343a602a3a4c413a29413a065a39e64c39c64039a0401c003639802a396c4f39494f39293739064e38e64038c34f38a32b1be03638802a386f64384f5837866436e65816e04c24e034382f64380f583766643686581bc04c1b803435402837ef4f37cc4e37ac4c37864f37664335e31f35201e374f4d372c58370c4c36e64d24c04c1b604216804035001e36cc4c36a94336864336662b36432b35c31f1b404216604034e01e362f64360f5835e66435c65816404c34c02835ac58358c4e356c4c24e94e1b894235464235235835034e34e34c34c01d34af64348f5831e6342ca36426a34c20404c1ac034346c5a344c4e34265a34064e32463433e0401b203433c02a33ac4c33864c32263433635833434033204c1b0034330c5a32e65a32063432c3401ae03432a02a328c64326c5831e9402c436426434c2480581aa040324c58322c4e320c4c31e94e2c235826234024604e31801e31cc6431ac583183402c006426004c316f4f31494f31294331064e30e64230c34f2ee32b2000342ea02a30a94130865a30664030434c3020402e802a30094f2fe94b2fc64e2fa34f2f83412aa3352ec32b2e602a2f6f642f4f582ba3641fe04c2420342f2c582f0c4c2b635824004c2e401e2eef642ecf582dc3641fc04c2e20282eac582e8c4e2e6c4c24294e2e434e2da0592b40582a80412e201d2e095a2de6402a634c2a435816204c2a234c2200582def582a034c2dc32a2da02a2d8f642d46642d064c2cc6282ca34c23e0641a804c1a20282d8c4d2d665a2d264c2ce6362c83362be33423c04c1a60362bc34c23a06416004c2c634c21e0641a404c2d4f592d2c582cc6422c43422b63402380581a004215a0402d0f5a2cec5a2cc65a2c234023605a21805819e0402caf5a2c8c5a2c69412c435a2c234023405a19c0402c001e2bec4e2bc94f2ba64f2b862b2b634e23204e2b401e2b295a2aa6402b035a2ae34c2a43582ac33615804c2a235821604c2aaf4c2a03582a802a2a6f582a46582a264c2a034c21405815604c29ef5828665827a64c27263426a34c23005819a04c19403429cc4129a94129865a296640278636268336294040198036292c4f29094f28e93728c64e27663626633619603628af5828265827064c288f5827e65827464c286f4d284c4c27294228264d26434222c04c19204228094327e64327c62b19004227af4e278c4e276c4c27494127264e26234022a04e18e04027094326e64326c62b22804226af4e268c4e266c4c26434e26234022604e18c04026001e25a64c25663425235823e0642300581ec93625e65a25863625034024a33624433425c04c22e0402569421d464224c34c24834224034023805822c04c25af58258c581c694025665824634023606422a04c25464d228040252f4d250c4c1ba94224e62924c34c24ac581ac94024835824634023406422604c244c4c24262924034c23205823ef5923cc5823a9591a2642238358236342234042232040230f4d22ec4c19494222c34c22a34222834022604222464c21c06422494121805822262b22004d21604122064c21405821e94321c64321a62b21834221664c214058212f6420666420434c210f4f20ec4f20cc4320a64e20233620033420804f206f4f204f4e202c58200c4c1fe6431fc01f1faf641da6581c86341c434c1a806419a04c1f8c5a1f6c4e1f465a1f264e1f064c1ce6341ee3401b23341ec94c1ea64c1cc6341e83401b03341e60581e40401e265a1ca6341e03401ae3341de0401dcc581d46581c66401ba34c1ac3401a206419404c1daf581d8c641d6c581c89401d46581b634c1aa3401a006419204c1d2c581d09411b434c19004c1cec581ccc4e1cac4c1c894e1c664e19e05818e0401c4f4e1c2c581c0c4e1bec4c1bc9411ba64e1b862a1b634e1b434c1b2c581b0c4e1aec4c1ac64e1aa34e19c05818c0401a8f5a1a6c5a1a49411a265a1a035a19e34019c04019af4e198c4e196c4c19464e19234e19034c18e34018c04018af4f18894f18694318464e18264218064017033417e04f15402b17cf6417865816c34c15e06417ac5817864d16834015a058176c4c17462b16634016204d15804117202b15201f170c4c16e94316c64316a62b16834216634016402b15001f16265815604c14e02a16094f15e64f15c62b15a34e15864c156058154f6415265815034c14e06414cf7014af641049700fe9640f294c0ea9340e66580d064c0ac37009235807e06405e05805404c04c03414925b146c5b144c4f14295a14094e13e94c13c93613a6401386360c263413635b13404013203603c034130c4d12e96612c95812a94c1289361266401246360c063412235812034011e04c11c03611ac5b11895a11694c1149361126401106360be63410e35b10c34d10a341108340106036104f5b102c5a100c580da64c05a04c0fef590fcc640fac580ea9420d864c0c86420ba6400a436408834c07a05804a0420380400f8c580f69430d664c0b235909a34d08634c0f432b0480420360400f2f5a0f0c640eec5a0ecc580ea95a0c66400a236408434c07805a0680580460400e894f0b035909834108234007604e06604c0e6f4f0e4c580e2c4e0e0c4c0de94f0dc9430da6580d864e0d664c0d432b07404e0440420340400d202a0d0f5a0cec640ccc5a0cac580c865a0c66400a036408034c07205a05804c0420400c402a0c2c580c0c4e0bec4c0bc94f0ba64e0ae35909e3580963410b832b07004e0560400b602a0b4f640b29640b094c0ae64c09435806406403204c0acf5b0aac5a0a895b0a69430a465a0a26420a034209e34006e05a06205804004203004009cf5809a95809894c09664c09436406005802e04c092f4f090c4e08ec4c08c94f08a94308864e08664c08464208264008034206c04e03e04207ef5907cc5804c94207a65807864207664007434c07234207034006e06406c04c06a94306864206664006405906205806004d05ef4f05cc5805a658058342056340054f5a052c64050c5a04ec5804c95a04a65a04865804664004434c04234004006403e04c03cc5803a94f03864e03664c03434003205903005802e04102c02b02af5b028c64026c5a024c5802296402095a01e95801c94201a94001864c01664201464001236501036400e34d00c34c00a05a00805800604c0040420020400001ff 17 5 13 11 0 6
def p59_30Data : Forest := fun i => decodeNode 11 24 0x19a4411944410084414a43fc1a03b71a13b518f3b51a03b418f3a51a03a43243831a03831a13811953811a038019537b1a037a1a03791a03786263751a13726263711a03701a036f62636e62636d31a35f02035e1a035b02135032034a31a34a18e34a00e34a01a33e32033d31a33d18e33d00e33d19e33c02033902033762633362632e6263271a03231a13207a631f32131062030f62030d02030518eb020213020203016262fa0212f96262f76202ee49aae21a02e11952d818f2bd1a02b56202b26212af7a62ae7a62ad6262ac19a2a701a2a70202a50202a362629a62629902128b62028a62028949aa6f31aa6f1a026d6212694a12697a62687a626749ba6631ba6619ba6601ba667a62657a62647a62637a62627a62607a6259620a484a0a4862724749aa4731aa47621a464a1a4649ba46321a4631ba46315a4619ba463262451a72441a12441a024432623e32023e620a3a1a72393262381a72341a12341a023449aa2f31aa2f1a622d1a022d1a02271a022149aa1e1a721e1a721c18f21c00f21c1a721b18f21b00f21b1a02191a02181a02174a0a124a1a11321a11315a113262101a720f1a020f32620a32020a3262073272064a0a021a72000152001a71fe1a71fd31a1f63201e83201e70261e601a1e63271e41a61e23261e06209d93209d96271d849a9d831a9d86219d74a19d749b9d73219d731b9d73159d719b9d73261d63201d63261d53271d43151d41a71d41a11d41a01d400e9d449a9d031a9d01a71ce1a61cd1a01cd3209c94a19c83219c83159c83261c73201c73261c63151c51a71c51a01c500e9c53261c33261c23261c16209bf6219be3219be1a19be7ac1bd7ac1bc7ac1bb7a71ba6209ba4a71ba3209ba7ac1b86219b74a19b749b9b73219b73159b71a19b71959b77ac1b67ac1b57ac1b47ac1b33261b23261b17ac1b07ac1af3271ae31b1ae1a71ae1a11ae1a01ae00e9ae1a61ad1a01ad31b1ac1a71ac1a01ac00e9ac62c1ab6261ab6271aa6261aa1a11aa62c1a96261a96261a81a11a862c1a76261a71ac1a71a61a71a61a51a71a04a019c1a019c1a019b02619a01a19a1a71970201961a61944a71934a11934a01921a61920201924a719162c19062619002018e62c18d62618d62098962718832618731a9831a718319a1831a71820201824a61804a018031418019418001418031e97f32617e32717d1a617b7a717a4a717a1a01791a61773271761a71761a11761a01750261753251741a717402097462c17362617362c1726261723271707ac16f7ac16e00e16e62c16762616562c1636271623271620201611a71607ac15e62615c62715b19515b02715b3261593271583271561a71567a61553271547a615100f1511a714b32094732013d02013d32713c7a613b62613a6201351a01350201356271341a71346261336211326201323211326261310201311a712f02612d3149291a712962612818e9270261266261243149231a71230201236261221a711f7ac11c62c11c1ac11c62c11b02c11b02011b62611a4a691a18e91a02611a1a71187a61166261161a61161a091562611402611402011432090d1a610b6209063261057ac1036271026211021a710262190132190131b9011a11010219017ac1007ac0ff4a00fa4a70f94a10f931b0f81a70f81a10f81a00f83200f51a00f53200f41a00f43200f31a00f331b0f11a70f11a70f00260ef7ac0ee6260ed0260ec6270ea49a8ea7ac0e94a70e84a10e80260e762c0e57ac0e36270e26210e23150e21a70e21a10e21a00e23200e11a00e13150e01a70e07ac0df7a60df6260de62c0dd6260dd7a60dc62c0dc6260dc1a60dc6260db4a08db3208db18f0db1a70da1a10da3200d91a00d90260d91a70d86260d762c0d66260d662c0d27ac0d162c0d11ac0d16270d03270d01a70d06270cf1a70cf0270cf3200cd1a00cd1a70cc6260cb7a60ca6260ca1a60ca4a08c96210c86200c83210c81a10c86210c76200c71a10c70210c76208c36270c231a8c26218c13218c131b8c101b8c13260c03200c07a70be4a70be3208be7ac0bd4a18bc3218bc3158bc0218bc0158bc7ac0bb7ac0ba6218b94a18b949b8b93218b931b8b91a10b919b0b90218b97ac0b87ac0b77ac0b66260b53208b51a08b56200b43158b41958b418f8b40158b47ac0b31a60b31a68ae01b0ad1a60ac3260ab7ac0aa7ac0a91a60a91ac0a84ac0a61ac0a67a68a27ad0a14a08a17a78a04a78a04a18a01a18a07a789e62789e62189e4a789e4a189e49b89e32709e32109e32009e19b89e01b09e32d09d32709d01b09d4ac09c4a609c32009c7a789b4a789b4a189b32709b19509b02789b32d09a32709a32609a1a009a4a08976208944a089432d09432609432009401b0943260934a089232d0923200923150921950926208914a089132d09132009131509119509132d09031509019a09019509002609001a09032608f1a008f02c08f02008f4a788c62788a4a788a49b88a32708a32008a19b88a01b08a32d08901b0894ac0884a60883200884ad0874ad0861ad0861a60866278854a788549b88532708531508519508532d0841a00840200846268826278811a78817b208092d07f62687f4ad07f1a607e62787d4a787d49b87d1a787d19587d7b207c7b207b7b207a6270794ad0794a70794a60781ac0781a00780260784ad0771a007763207662c0767b20747ac0747a78736278736218734a78734a187349b8733270733210733200731a78731958730150736208724a087232d0723260723200720200720150726278714a787149b8713270713200711a78711958710150717b20707ac0707b206f7ac06f7a786e62706e62606e32786e32186e7a686d62c06d62606d32686d62606c4a186c32186c31586c19586c7b206b7ac06b33206b32c06b62c06a62706a62606a32106a1ac06a1a706a1a606a00e86a7b20697ac06962d06862706832d0683270680200680150686260673260671ac0671a006702606762d06632d0661a006601506663206562c06562c0646270646260644a706463206362c0631a00637a78624a78624a18623270623210621a78624a086132d0613200611a60610200614a78604a58603270601a78601a08607b205f7ac05f62c05e62605e7b205d7ac05d62c05c62705c62605c1a705c00e85c4ad05b7ac05819505801505862685632d0567ac85362c0537ad05262d05232d0527ad05162d0514a08511ad0511a005100f0516270504a78503278503158501a705000f0504ad04f1ad04f1a604f19b04e7a604c01504c7ac04b32c04b32604b1a604b7ac04a6208494a084932d0493200490200496278484a784849b8483270487ac0477ac0467a68456260453268454a18443218443158447a70436270436260434a08433270434a18423218423158427a70416270416260411a70411a004100f04132d03f02603f7ac03d62c03d32c03d32683c7a683b62603b31483b1a603b62c03a1ac03a1a003a6260393148391a60397ac83862c0384ac8381ac0381a10380210380200387a68376260371a60371a10371a00370210374a08353158343260334a18323218323158321a103232603102c0317b20307a782f62782f62182f32702f02782f7a782e7a702d62c02d62602c32182c00f82c7b202b62d02a62702a32d02a32702a32602a1a002a4a60293260291a002902c02902002932d0281a002802002862c0277ac02663202662c02632c02662c0254a082562c0246270246260244a70243270247a702362c0236270236260234a08233270233150231a70231a602362c0226270226260223270221a70227ad02162d0214a082132d0211ad0211a00210200217a70206270206260203270201a70201a60201a00200200207a781f4a781f4a181f32701f32101f32001f02781f7b201e62c01d32681d62601c31581c01581c62601b4a181b32181b31581b1a101b1a001b01581b32c01a4a78193278193158191a701932601802c0187b201732c0171a60170320177b80167b201692d81562d8156278154ad0154a70154a601549b01532001531b0151ad81502001501b0156268144b30144ac0144a601449b01432001431b0141ac0141a001402601401b01462d8134ad0134a601349b01332001331b0131ad8131a68131a08131a001301b0137ad81262d01262c0127ac81163201162c01162c0104a18101958107ad00f63200f62d00f62c00f4ad00f4a780e7a780d62c00d62700d62600d4a780d4a180d32c00d32700d32600d19580d01500d7ad00c63200c62d00c62c00c32d00c32000c01500c62c00b62700b62600b4a780b32700b19580b01500b7b200a4b200a4a600a32600a7ad80962d0094ad8094a180932d0093210091a10091a00097ac0084ac0084a60083260081b20087a78076270076260074a78074a18073270073260073210073200071a10077ac80662c00632c0063210063200061a60061a10061a00060320060260064a180532100532000502c80502c0050268057a780462c00432c0041a10041a00047ad00363200362d00362c0034ad00332d00332c0033200031a60031a000303200302600362c0024a78023270023260021a000202c80202c0020208020158027ad80163200162d00162c0014b20014ad0014ac0014a10014a00013260013210013200011b28011b20011a68011a600102d00102c0010260010210010200010ff800 i
def p59_30States := dagTrace p59_30Mask p59_30Stock 10 p59_30Data
def p59_30MoveCert : List (DagMoveRecord 256) := []
def p59_30Moves := dagMoves p59_30MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30Autos : DagMovesOK p59_30Mask p59_30Goal 256 p59_30Moves := dagMovesOfCheck (by decide +kernel)
def p59_30Sample : DagSample := (0x28150e01c04070e07c04150086810040402404090c858441f0e02402070186802151102432041105832070087c36040d87c040405068280701880041a0c854281a05080101610810061f09868261f05058361a1101014090e01010070985442090e05844200c87c26161087c26070185410200406814040c8680604,55)
def p59_30Tags := dagTraceTags p59_30Mask 55 (dagTagBases p59_30Stock 0x12065018a890589930010026040080802d8901069c0a0d2028216008100a22500690040401284800151084802420a481866482000a82001004500828005 0x2818a0820b8c0400040c4188214357000554010060112ac041811a10010a0008214805050ac1009140500000110c085000c0004184a00e16470930400021 55) 10 p59_30Data
def p59_30Check := dagCheckNode p59_30Mask p59_30Goal none (dagKnownCloses p59_30Goal p59_30Cuts) 1128 p59_30States p59_30Moves p59_30Links p59_30Sample p59_30Tags
def p59_30RootAt (token : Nat) : Bool :=
  let s := rootState p59_30Stock 10 token
  !dagAllowedRoot p59_30Witnesses s.2.1 || dagLocal p59_30Mask p59_30Goal none (dagKnownCloses p59_30Goal p59_30Cuts) s ||
  dagRef 1128 p59_30States p59_30Moves p59_30Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30RootAll_0 : treeBlock 0 64 p59_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30RootAll_64 : treeBlock 64 64 p59_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30RootAll_128 : treeBlock 128 64 p59_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30RootAll_192 : treeBlock 192 64 p59_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30RootAll_256 : treeBlock 256 64 p59_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30RootAll_320 : treeBlock 320 64 p59_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30RootAll_384 : treeBlock 384 64 p59_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30RootAll_448 : treeBlock 448 64 p59_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30RootAll_m1_0 : treeBlock 0 128 p59_30RootAt = true := @treeBlock_merge 0 64 64 p59_30RootAt p59_30RootAll_0 p59_30RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30RootAll_m1_128 : treeBlock 128 128 p59_30RootAt = true := @treeBlock_merge 128 64 64 p59_30RootAt p59_30RootAll_128 p59_30RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30RootAll_m1_256 : treeBlock 256 128 p59_30RootAt = true := @treeBlock_merge 256 64 64 p59_30RootAt p59_30RootAll_256 p59_30RootAll_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30RootAll_m1_384 : treeBlock 384 128 p59_30RootAt = true := @treeBlock_merge 384 64 64 p59_30RootAt p59_30RootAll_384 p59_30RootAll_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30RootAll_m2_0 : treeBlock 0 256 p59_30RootAt = true := @treeBlock_merge 0 128 128 p59_30RootAt p59_30RootAll_m1_0 p59_30RootAll_m1_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30RootAll_m2_256 : treeBlock 256 256 p59_30RootAt = true := @treeBlock_merge 256 128 128 p59_30RootAt p59_30RootAll_m1_256 p59_30RootAll_m1_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30RootAll_m3_0 : treeBlock 0 512 p59_30RootAt = true := @treeBlock_merge 0 256 256 p59_30RootAt p59_30RootAll_m2_0 p59_30RootAll_m2_256
theorem p59_30RootAll : treeBlock 0 512 p59_30RootAt = true := p59_30RootAll_m3_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_0 : treeBlock 0 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_16 : treeBlock 16 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_32 : treeBlock 32 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_48 : treeBlock 48 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_64 : treeBlock 64 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_80 : treeBlock 80 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_96 : treeBlock 96 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_112 : treeBlock 112 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_128 : treeBlock 128 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_144 : treeBlock 144 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_160 : treeBlock 160 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_176 : treeBlock 176 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_192 : treeBlock 192 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_208 : treeBlock 208 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_224 : treeBlock 224 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_240 : treeBlock 240 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_256 : treeBlock 256 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_272 : treeBlock 272 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_288 : treeBlock 288 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_304 : treeBlock 304 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_320 : treeBlock 320 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_336 : treeBlock 336 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_352 : treeBlock 352 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_368 : treeBlock 368 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_384 : treeBlock 384 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_400 : treeBlock 400 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_416 : treeBlock 416 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_432 : treeBlock 432 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_448 : treeBlock 448 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_464 : treeBlock 464 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_480 : treeBlock 480 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_496 : treeBlock 496 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_512 : treeBlock 512 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_528 : treeBlock 528 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_544 : treeBlock 544 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_560 : treeBlock 560 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_576 : treeBlock 576 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_592 : treeBlock 592 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_608 : treeBlock 608 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_624 : treeBlock 624 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_640 : treeBlock 640 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_656 : treeBlock 656 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_672 : treeBlock 672 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_688 : treeBlock 688 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_704 : treeBlock 704 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_720 : treeBlock 720 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_736 : treeBlock 736 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_752 : treeBlock 752 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_768 : treeBlock 768 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_784 : treeBlock 784 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_800 : treeBlock 800 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_816 : treeBlock 816 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_832 : treeBlock 832 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_848 : treeBlock 848 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_864 : treeBlock 864 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_880 : treeBlock 880 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_896 : treeBlock 896 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_912 : treeBlock 912 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_928 : treeBlock 928 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_944 : treeBlock 944 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_960 : treeBlock 960 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_976 : treeBlock 976 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_992 : treeBlock 992 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_1008 : treeBlock 1008 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_1024 : treeBlock 1024 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_1040 : treeBlock 1040 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_1056 : treeBlock 1056 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_1072 : treeBlock 1072 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_1088 : treeBlock 1088 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_1104 : treeBlock 1104 16 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_1120 : treeBlock 1120 8 p59_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m1_0 : treeBlock 0 32 p59_30Check = true := @treeBlock_merge 0 16 16 p59_30Check p59_30NodeAll_0 p59_30NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m1_32 : treeBlock 32 32 p59_30Check = true := @treeBlock_merge 32 16 16 p59_30Check p59_30NodeAll_32 p59_30NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m1_64 : treeBlock 64 32 p59_30Check = true := @treeBlock_merge 64 16 16 p59_30Check p59_30NodeAll_64 p59_30NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m1_96 : treeBlock 96 32 p59_30Check = true := @treeBlock_merge 96 16 16 p59_30Check p59_30NodeAll_96 p59_30NodeAll_112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m1_128 : treeBlock 128 32 p59_30Check = true := @treeBlock_merge 128 16 16 p59_30Check p59_30NodeAll_128 p59_30NodeAll_144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m1_160 : treeBlock 160 32 p59_30Check = true := @treeBlock_merge 160 16 16 p59_30Check p59_30NodeAll_160 p59_30NodeAll_176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m1_192 : treeBlock 192 32 p59_30Check = true := @treeBlock_merge 192 16 16 p59_30Check p59_30NodeAll_192 p59_30NodeAll_208
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m1_224 : treeBlock 224 32 p59_30Check = true := @treeBlock_merge 224 16 16 p59_30Check p59_30NodeAll_224 p59_30NodeAll_240
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m1_256 : treeBlock 256 32 p59_30Check = true := @treeBlock_merge 256 16 16 p59_30Check p59_30NodeAll_256 p59_30NodeAll_272
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m1_288 : treeBlock 288 32 p59_30Check = true := @treeBlock_merge 288 16 16 p59_30Check p59_30NodeAll_288 p59_30NodeAll_304
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m1_320 : treeBlock 320 32 p59_30Check = true := @treeBlock_merge 320 16 16 p59_30Check p59_30NodeAll_320 p59_30NodeAll_336
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m1_352 : treeBlock 352 32 p59_30Check = true := @treeBlock_merge 352 16 16 p59_30Check p59_30NodeAll_352 p59_30NodeAll_368
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m1_384 : treeBlock 384 32 p59_30Check = true := @treeBlock_merge 384 16 16 p59_30Check p59_30NodeAll_384 p59_30NodeAll_400
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m1_416 : treeBlock 416 32 p59_30Check = true := @treeBlock_merge 416 16 16 p59_30Check p59_30NodeAll_416 p59_30NodeAll_432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m1_448 : treeBlock 448 32 p59_30Check = true := @treeBlock_merge 448 16 16 p59_30Check p59_30NodeAll_448 p59_30NodeAll_464
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m1_480 : treeBlock 480 32 p59_30Check = true := @treeBlock_merge 480 16 16 p59_30Check p59_30NodeAll_480 p59_30NodeAll_496
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m1_512 : treeBlock 512 32 p59_30Check = true := @treeBlock_merge 512 16 16 p59_30Check p59_30NodeAll_512 p59_30NodeAll_528
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m1_544 : treeBlock 544 32 p59_30Check = true := @treeBlock_merge 544 16 16 p59_30Check p59_30NodeAll_544 p59_30NodeAll_560
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m1_576 : treeBlock 576 32 p59_30Check = true := @treeBlock_merge 576 16 16 p59_30Check p59_30NodeAll_576 p59_30NodeAll_592
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m1_608 : treeBlock 608 32 p59_30Check = true := @treeBlock_merge 608 16 16 p59_30Check p59_30NodeAll_608 p59_30NodeAll_624
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m1_640 : treeBlock 640 32 p59_30Check = true := @treeBlock_merge 640 16 16 p59_30Check p59_30NodeAll_640 p59_30NodeAll_656
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m1_672 : treeBlock 672 32 p59_30Check = true := @treeBlock_merge 672 16 16 p59_30Check p59_30NodeAll_672 p59_30NodeAll_688
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m1_704 : treeBlock 704 32 p59_30Check = true := @treeBlock_merge 704 16 16 p59_30Check p59_30NodeAll_704 p59_30NodeAll_720
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m1_736 : treeBlock 736 32 p59_30Check = true := @treeBlock_merge 736 16 16 p59_30Check p59_30NodeAll_736 p59_30NodeAll_752
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m1_768 : treeBlock 768 32 p59_30Check = true := @treeBlock_merge 768 16 16 p59_30Check p59_30NodeAll_768 p59_30NodeAll_784
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m1_800 : treeBlock 800 32 p59_30Check = true := @treeBlock_merge 800 16 16 p59_30Check p59_30NodeAll_800 p59_30NodeAll_816
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m1_832 : treeBlock 832 32 p59_30Check = true := @treeBlock_merge 832 16 16 p59_30Check p59_30NodeAll_832 p59_30NodeAll_848
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m1_864 : treeBlock 864 32 p59_30Check = true := @treeBlock_merge 864 16 16 p59_30Check p59_30NodeAll_864 p59_30NodeAll_880
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m1_896 : treeBlock 896 32 p59_30Check = true := @treeBlock_merge 896 16 16 p59_30Check p59_30NodeAll_896 p59_30NodeAll_912
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m1_928 : treeBlock 928 32 p59_30Check = true := @treeBlock_merge 928 16 16 p59_30Check p59_30NodeAll_928 p59_30NodeAll_944
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m1_960 : treeBlock 960 32 p59_30Check = true := @treeBlock_merge 960 16 16 p59_30Check p59_30NodeAll_960 p59_30NodeAll_976
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m1_992 : treeBlock 992 32 p59_30Check = true := @treeBlock_merge 992 16 16 p59_30Check p59_30NodeAll_992 p59_30NodeAll_1008
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m1_1024 : treeBlock 1024 32 p59_30Check = true := @treeBlock_merge 1024 16 16 p59_30Check p59_30NodeAll_1024 p59_30NodeAll_1040
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m1_1056 : treeBlock 1056 32 p59_30Check = true := @treeBlock_merge 1056 16 16 p59_30Check p59_30NodeAll_1056 p59_30NodeAll_1072
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m1_1088 : treeBlock 1088 32 p59_30Check = true := @treeBlock_merge 1088 16 16 p59_30Check p59_30NodeAll_1088 p59_30NodeAll_1104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m2_0 : treeBlock 0 64 p59_30Check = true := @treeBlock_merge 0 32 32 p59_30Check p59_30NodeAll_m1_0 p59_30NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m2_64 : treeBlock 64 64 p59_30Check = true := @treeBlock_merge 64 32 32 p59_30Check p59_30NodeAll_m1_64 p59_30NodeAll_m1_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m2_128 : treeBlock 128 64 p59_30Check = true := @treeBlock_merge 128 32 32 p59_30Check p59_30NodeAll_m1_128 p59_30NodeAll_m1_160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m2_192 : treeBlock 192 64 p59_30Check = true := @treeBlock_merge 192 32 32 p59_30Check p59_30NodeAll_m1_192 p59_30NodeAll_m1_224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m2_256 : treeBlock 256 64 p59_30Check = true := @treeBlock_merge 256 32 32 p59_30Check p59_30NodeAll_m1_256 p59_30NodeAll_m1_288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m2_320 : treeBlock 320 64 p59_30Check = true := @treeBlock_merge 320 32 32 p59_30Check p59_30NodeAll_m1_320 p59_30NodeAll_m1_352
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m2_384 : treeBlock 384 64 p59_30Check = true := @treeBlock_merge 384 32 32 p59_30Check p59_30NodeAll_m1_384 p59_30NodeAll_m1_416
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m2_448 : treeBlock 448 64 p59_30Check = true := @treeBlock_merge 448 32 32 p59_30Check p59_30NodeAll_m1_448 p59_30NodeAll_m1_480
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m2_512 : treeBlock 512 64 p59_30Check = true := @treeBlock_merge 512 32 32 p59_30Check p59_30NodeAll_m1_512 p59_30NodeAll_m1_544
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m2_576 : treeBlock 576 64 p59_30Check = true := @treeBlock_merge 576 32 32 p59_30Check p59_30NodeAll_m1_576 p59_30NodeAll_m1_608
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m2_640 : treeBlock 640 64 p59_30Check = true := @treeBlock_merge 640 32 32 p59_30Check p59_30NodeAll_m1_640 p59_30NodeAll_m1_672
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m2_704 : treeBlock 704 64 p59_30Check = true := @treeBlock_merge 704 32 32 p59_30Check p59_30NodeAll_m1_704 p59_30NodeAll_m1_736
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m2_768 : treeBlock 768 64 p59_30Check = true := @treeBlock_merge 768 32 32 p59_30Check p59_30NodeAll_m1_768 p59_30NodeAll_m1_800
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m2_832 : treeBlock 832 64 p59_30Check = true := @treeBlock_merge 832 32 32 p59_30Check p59_30NodeAll_m1_832 p59_30NodeAll_m1_864
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m2_896 : treeBlock 896 64 p59_30Check = true := @treeBlock_merge 896 32 32 p59_30Check p59_30NodeAll_m1_896 p59_30NodeAll_m1_928
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m2_960 : treeBlock 960 64 p59_30Check = true := @treeBlock_merge 960 32 32 p59_30Check p59_30NodeAll_m1_960 p59_30NodeAll_m1_992
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m2_1024 : treeBlock 1024 64 p59_30Check = true := @treeBlock_merge 1024 32 32 p59_30Check p59_30NodeAll_m1_1024 p59_30NodeAll_m1_1056
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m2_1088 : treeBlock 1088 40 p59_30Check = true := @treeBlock_merge 1088 32 8 p59_30Check p59_30NodeAll_m1_1088 p59_30NodeAll_1120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m3_0 : treeBlock 0 128 p59_30Check = true := @treeBlock_merge 0 64 64 p59_30Check p59_30NodeAll_m2_0 p59_30NodeAll_m2_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m3_128 : treeBlock 128 128 p59_30Check = true := @treeBlock_merge 128 64 64 p59_30Check p59_30NodeAll_m2_128 p59_30NodeAll_m2_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m3_256 : treeBlock 256 128 p59_30Check = true := @treeBlock_merge 256 64 64 p59_30Check p59_30NodeAll_m2_256 p59_30NodeAll_m2_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m3_384 : treeBlock 384 128 p59_30Check = true := @treeBlock_merge 384 64 64 p59_30Check p59_30NodeAll_m2_384 p59_30NodeAll_m2_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m3_512 : treeBlock 512 128 p59_30Check = true := @treeBlock_merge 512 64 64 p59_30Check p59_30NodeAll_m2_512 p59_30NodeAll_m2_576
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m3_640 : treeBlock 640 128 p59_30Check = true := @treeBlock_merge 640 64 64 p59_30Check p59_30NodeAll_m2_640 p59_30NodeAll_m2_704
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m3_768 : treeBlock 768 128 p59_30Check = true := @treeBlock_merge 768 64 64 p59_30Check p59_30NodeAll_m2_768 p59_30NodeAll_m2_832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m3_896 : treeBlock 896 128 p59_30Check = true := @treeBlock_merge 896 64 64 p59_30Check p59_30NodeAll_m2_896 p59_30NodeAll_m2_960
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m3_1024 : treeBlock 1024 104 p59_30Check = true := @treeBlock_merge 1024 64 40 p59_30Check p59_30NodeAll_m2_1024 p59_30NodeAll_m2_1088
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m4_0 : treeBlock 0 256 p59_30Check = true := @treeBlock_merge 0 128 128 p59_30Check p59_30NodeAll_m3_0 p59_30NodeAll_m3_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m4_256 : treeBlock 256 256 p59_30Check = true := @treeBlock_merge 256 128 128 p59_30Check p59_30NodeAll_m3_256 p59_30NodeAll_m3_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m4_512 : treeBlock 512 256 p59_30Check = true := @treeBlock_merge 512 128 128 p59_30Check p59_30NodeAll_m3_512 p59_30NodeAll_m3_640
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m4_768 : treeBlock 768 256 p59_30Check = true := @treeBlock_merge 768 128 128 p59_30Check p59_30NodeAll_m3_768 p59_30NodeAll_m3_896
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m5_0 : treeBlock 0 512 p59_30Check = true := @treeBlock_merge 0 256 256 p59_30Check p59_30NodeAll_m4_0 p59_30NodeAll_m4_256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m5_512 : treeBlock 512 512 p59_30Check = true := @treeBlock_merge 512 256 256 p59_30Check p59_30NodeAll_m4_512 p59_30NodeAll_m4_768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m6_0 : treeBlock 0 1024 p59_30Check = true := @treeBlock_merge 0 512 512 p59_30Check p59_30NodeAll_m5_0 p59_30NodeAll_m5_512
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30NodeAll_m7_0 : treeBlock 0 1128 p59_30Check = true := @treeBlock_merge 0 1024 104 p59_30Check p59_30NodeAll_m6_0 p59_30NodeAll_m3_1024
theorem p59_30NodeAll : treeBlock 0 1128 p59_30Check = true := p59_30NodeAll_m7_0
theorem p59_30Roots : dagCheckRoots p59_30Mask p59_30Goal none (dagKnownCloses p59_30Goal p59_30Cuts) p59_30Witnesses (dagRef 1128 p59_30States p59_30Moves p59_30Links 0) p59_30Stock 10 = true := p59_30RootAll
theorem p59_30Known : Known p59_30Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p41_28Lower) p56_22Lower) p50_14Lower) p42_30Lower) p43_28Lower) p58_22Lower) p56_14Lower) p41_26Lower) p35_26Lower) p26_14Lower) p58_28Lower) p42_26Lower) p43_22Lower) p42_14Lower) p57_22Lower) p57_30Lower) p57_28Lower) p59_22Lower) p59_28Lower) p43_26Lower) p58_14Lower) p27_30Lower) p51_30Lower) p43_30Lower) p58_30Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_30Lower : Lower p59_30Mask p59_30Stock p59_30Goal 11 := by
  apply lowerDag _ _ _ _ p59_30Autos _ _ _ p59_30Known _ p59_30Roots p59_30NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p59_30Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p63_30Mask : Word := 0x79e79e79e
abbrev p63_30Goal : Word := targetWord &&& p63_30Mask
def p63_30Stock := projectDAGStock p63_30Mask sBase [0, 1, 2, 3, 4, 5, 7, 8, 9, 10]
def p63_30Fact : Bound := (p63_30Mask,p63_30Stock,12,p63_30Goal)
def p63_30Witnesses := unpackWitnesses p63_30Stock []
def p63_30Cuts : List Bound := [p59_30Fact]
def p63_30Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p63_30Data : Forest := fun _ => (0,0)
def p63_30States := dagTrace p63_30Mask p63_30Stock 11 p63_30Data
def p63_30MoveCert : List (DagMoveRecord 256) := []
def p63_30Moves := dagMoves p63_30MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_30Autos : DagMovesOK p63_30Mask p63_30Goal 256 p63_30Moves := dagMovesOfCheck (by decide +kernel)
def p63_30Sample : DagSample := (0,0)
def p63_30Tags : Nat → List DagSignals := fun _ => []
def p63_30Check := dagCheckNode p63_30Mask p63_30Goal none (dagKnownCloses p63_30Goal p63_30Cuts) 0 p63_30States p63_30Moves p63_30Links p63_30Sample p63_30Tags
def p63_30RootAt (token : Nat) : Bool :=
  let s := rootState p63_30Stock 11 token
  !dagAllowedRoot p63_30Witnesses s.2.1 || dagLocal p63_30Mask p63_30Goal none (dagKnownCloses p63_30Goal p63_30Cuts) s ||
  dagRef 0 p63_30States p63_30Moves p63_30Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_30RootAll_0 : treeBlock 0 64 p63_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_30RootAll_64 : treeBlock 64 64 p63_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_30RootAll_128 : treeBlock 128 64 p63_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_30RootAll_192 : treeBlock 192 64 p63_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_30RootAll_256 : treeBlock 256 64 p63_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_30RootAll_320 : treeBlock 320 64 p63_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_30RootAll_384 : treeBlock 384 64 p63_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_30RootAll_448 : treeBlock 448 64 p63_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_30RootAll_512 : treeBlock 512 64 p63_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_30RootAll_576 : treeBlock 576 64 p63_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_30RootAll_640 : treeBlock 640 64 p63_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_30RootAll_704 : treeBlock 704 64 p63_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_30RootAll_768 : treeBlock 768 64 p63_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_30RootAll_832 : treeBlock 832 64 p63_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_30RootAll_896 : treeBlock 896 64 p63_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_30RootAll_960 : treeBlock 960 64 p63_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_30RootAll_m1_0 : treeBlock 0 128 p63_30RootAt = true := @treeBlock_merge 0 64 64 p63_30RootAt p63_30RootAll_0 p63_30RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_30RootAll_m1_128 : treeBlock 128 128 p63_30RootAt = true := @treeBlock_merge 128 64 64 p63_30RootAt p63_30RootAll_128 p63_30RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_30RootAll_m1_256 : treeBlock 256 128 p63_30RootAt = true := @treeBlock_merge 256 64 64 p63_30RootAt p63_30RootAll_256 p63_30RootAll_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_30RootAll_m1_384 : treeBlock 384 128 p63_30RootAt = true := @treeBlock_merge 384 64 64 p63_30RootAt p63_30RootAll_384 p63_30RootAll_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_30RootAll_m1_512 : treeBlock 512 128 p63_30RootAt = true := @treeBlock_merge 512 64 64 p63_30RootAt p63_30RootAll_512 p63_30RootAll_576
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_30RootAll_m1_640 : treeBlock 640 128 p63_30RootAt = true := @treeBlock_merge 640 64 64 p63_30RootAt p63_30RootAll_640 p63_30RootAll_704
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_30RootAll_m1_768 : treeBlock 768 128 p63_30RootAt = true := @treeBlock_merge 768 64 64 p63_30RootAt p63_30RootAll_768 p63_30RootAll_832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_30RootAll_m1_896 : treeBlock 896 128 p63_30RootAt = true := @treeBlock_merge 896 64 64 p63_30RootAt p63_30RootAll_896 p63_30RootAll_960
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_30RootAll_m2_0 : treeBlock 0 256 p63_30RootAt = true := @treeBlock_merge 0 128 128 p63_30RootAt p63_30RootAll_m1_0 p63_30RootAll_m1_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_30RootAll_m2_256 : treeBlock 256 256 p63_30RootAt = true := @treeBlock_merge 256 128 128 p63_30RootAt p63_30RootAll_m1_256 p63_30RootAll_m1_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_30RootAll_m2_512 : treeBlock 512 256 p63_30RootAt = true := @treeBlock_merge 512 128 128 p63_30RootAt p63_30RootAll_m1_512 p63_30RootAll_m1_640
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_30RootAll_m2_768 : treeBlock 768 256 p63_30RootAt = true := @treeBlock_merge 768 128 128 p63_30RootAt p63_30RootAll_m1_768 p63_30RootAll_m1_896
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_30RootAll_m3_0 : treeBlock 0 512 p63_30RootAt = true := @treeBlock_merge 0 256 256 p63_30RootAt p63_30RootAll_m2_0 p63_30RootAll_m2_256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_30RootAll_m3_512 : treeBlock 512 512 p63_30RootAt = true := @treeBlock_merge 512 256 256 p63_30RootAt p63_30RootAll_m2_512 p63_30RootAll_m2_768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_30RootAll_m4_0 : treeBlock 0 1024 p63_30RootAt = true := @treeBlock_merge 0 512 512 p63_30RootAt p63_30RootAll_m3_0 p63_30RootAll_m3_512
theorem p63_30RootAll : treeBlock 0 1024 p63_30RootAt = true := p63_30RootAll_m4_0
theorem p63_30NodeAll : treeBlock 0 0 p63_30Check = true := rfl
theorem p63_30Roots : dagCheckRoots p63_30Mask p63_30Goal none (dagKnownCloses p63_30Goal p63_30Cuts) p63_30Witnesses (dagRef 0 p63_30States p63_30Moves p63_30Links 0) p63_30Stock 11 = true := p63_30RootAll
theorem p63_30Known : Known p63_30Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p59_30Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_30Lower : Lower p63_30Mask p63_30Stock p63_30Goal 12 := by
  apply lowerDag _ _ _ _ p63_30Autos _ _ _ p63_30Known _ p63_30Roots p63_30NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p63_30Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p63_31Mask : Word := 0x7df7df7df
abbrev p63_31Goal : Word := targetWord &&& p63_31Mask
def p63_31Stock := projectDAGStock p63_31Mask sBase [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
def p63_31Fact : Bound := (p63_31Mask,p63_31Stock,13,p63_31Goal)
def p63_31Witnesses := unpackWitnesses p63_31Stock []
def p63_31Cuts : List Bound := [p63_30Fact]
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
theorem p63_31Known : Known p63_31Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p63_30Lower)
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

def exampleCircuit : Circuit := ⟨[⟨.or, [0, 7]⟩, ⟨.or, [1, 11]⟩, ⟨.or, [2, 13]⟩, ⟨.or, [3, 8]⟩, ⟨.or, [4, 9]⟩, ⟨.or, [12, 15]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [18, 16]⟩, ⟨.or, [15, 14]⟩, ⟨.or, [17, 6]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [5, 10]⟩, ⟨.and, [21, 23]⟩, ⟨.or, [22, 24]⟩], 25⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exactLower (C : PEqualNP.CircuitLowerBounds.Circuit) (hf : PEqualNP.MetaComplexity.Monotone2 C)
    (hr : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8126497456 (6 * i.val + j.val)) C) : 14 ≤ C.size := by
  let raw : List (BitVec 36) := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820]
  let target : BitVec 36 := 0x1e46082b0
  have lower : Lower (fullMask 36) (raw.map BitVec.toNat) target.toNat 14 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) prootLower
  have hf2 : PEqualNP.MetaComplexity.FanInTwo C := by
    intro g hg
    have h := hf g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
    exact ⟨by tauto, h.2⟩
  exact promLower raw target 14 _ (by decide +kernel) (by decide +kernel) lower C hf2 hf hr

end PEqualNP.Outside.V_meta_124291__k14

open PEqualNP.Outside.V_meta_124291__k14 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124291__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8126497456 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8126497456 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨exampleCircuit, ?_, ?_, ?_, ?_⟩, fun C hf _ hr => exactLower C hf hr⟩
  · simp [exampleCircuit, PEqualNP.MetaComplexity.Monotone2]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
