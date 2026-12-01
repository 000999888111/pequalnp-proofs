import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.V_meta_124283__k14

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
def targetWord : Word := 0x1d2b2cad2

def p38_13Mask : Word := 0x34000d340
abbrev p38_13Goal : Word := targetWord &&& p38_13Mask
def p38_13Stock := projectDAGStock p38_13Mask sBase [1, 2, 5, 6, 8, 9]
def p38_13Fact : Bound := (p38_13Mask,p38_13Stock,7,p38_13Goal)
def p38_13Witnesses := unpackWitnesses p38_13Stock []
def p38_13Cuts : List Bound := []
def p38_13Links : DagLinks := dagLookupLinks 0x44088110220440881102204408810c610c11802f4de0bb1742e45b1b51682cc590b11602b4d60ab1506989211e6384688a31222042980c801 0x80042702894042331c9c04a1011780426028840a2001c7c0a2501e8c075e01c9007246348cca2393480071f0288807a101d780722634864d2062a7d8a5e62858c71d02854ca0e03470c79731d50c71b02a680a5902861900c0345e500b034598d95635518d1202a400a4a0284d90120284650103343d8d8e635358d0c02a2c0a4a0282590886411d900632a14ca443280c0d82035040d0003f 11 4 12 6 0 5
def p38_13Data : Forest := fun i => decodeNode 5 17 0x12d0146407aac6939348b1a364d18c54b6295b142c0a1463c802a4014a00a10c807940331b158d4ac68564020141250066683636131a898d0405420291014099082c821640099504ca426501036081a840d0207e0 i
def p38_13States := dagTrace p38_13Mask p38_13Stock 6 p38_13Data
def p38_13MoveCert : List (DagMoveRecord 256) := []
def p38_13Moves := dagMoves p38_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_13Autos : DagMovesOK p38_13Mask p38_13Goal 256 p38_13Moves := dagMovesOfCheck (by decide +kernel)
def p38_13Sample : DagSample := (0x4080180e10878420f0402418060603c420904018100e10880181e,12)
def p38_13Tags := dagTraceTags p38_13Mask 12 (dagTagBases p38_13Stock 0x1b0c06249a035240d8 0x31288c46131246188c 12) 6 p38_13Data
def p38_13Check := dagCheckNode p38_13Mask p38_13Goal none (dagKnownCloses p38_13Goal p38_13Cuts) 40 p38_13States p38_13Moves p38_13Links p38_13Sample p38_13Tags
def p38_13RootAt (token : Nat) : Bool :=
  let s := rootState p38_13Stock 6 token
  !dagAllowedRoot p38_13Witnesses s.2.1 || dagLocal p38_13Mask p38_13Goal none (dagKnownCloses p38_13Goal p38_13Cuts) s ||
  dagRef 40 p38_13States p38_13Moves p38_13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_13RootAll_0 : treeBlock 0 64 p38_13RootAt = true := by decide +kernel
theorem p38_13RootAll : treeBlock 0 64 p38_13RootAt = true := p38_13RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_13NodeAll_0 : treeBlock 0 16 p38_13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_13NodeAll_16 : treeBlock 16 16 p38_13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_13NodeAll_32 : treeBlock 32 8 p38_13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_13NodeAll_m1_0 : treeBlock 0 32 p38_13Check = true := @treeBlock_merge 0 16 16 p38_13Check p38_13NodeAll_0 p38_13NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_13NodeAll_m2_0 : treeBlock 0 40 p38_13Check = true := @treeBlock_merge 0 32 8 p38_13Check p38_13NodeAll_m1_0 p38_13NodeAll_32
theorem p38_13NodeAll : treeBlock 0 40 p38_13Check = true := p38_13NodeAll_m2_0
theorem p38_13Roots : dagCheckRoots p38_13Mask p38_13Goal none (dagKnownCloses p38_13Goal p38_13Cuts) p38_13Witnesses (dagRef 40 p38_13States p38_13Moves p38_13Links 0) p38_13Stock 6 = true := p38_13RootAll
theorem p38_13Known : Known p38_13Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_13Lower : Lower p38_13Mask p38_13Stock p38_13Goal 7 := by
  apply lowerDag _ _ _ _ p38_13Autos _ _ _ p38_13Known _ p38_13Roots p38_13NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p38_15Mask : Word := 0x3c000f3c0
abbrev p38_15Goal : Word := targetWord &&& p38_15Mask
def p38_15Stock := projectDAGStock p38_15Mask sBase [1, 2, 5, 6, 7, 8, 9]
def p38_15Fact : Bound := (p38_15Mask,p38_15Stock,8,p38_15Goal)
def p38_15Witnesses := unpackWitnesses p38_15Stock []
def p38_15Cuts : List Bound := [p38_13Fact]
def p38_15Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p38_15Data : Forest := fun _ => (0,0)
def p38_15States := dagTrace p38_15Mask p38_15Stock 7 p38_15Data
def p38_15MoveCert : List (DagMoveRecord 256) := []
def p38_15Moves := dagMoves p38_15MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_15Autos : DagMovesOK p38_15Mask p38_15Goal 256 p38_15Moves := dagMovesOfCheck (by decide +kernel)
def p38_15Sample : DagSample := (0,0)
def p38_15Tags : Nat → List DagSignals := fun _ => []
def p38_15Check := dagCheckNode p38_15Mask p38_15Goal none (dagKnownCloses p38_15Goal p38_15Cuts) 0 p38_15States p38_15Moves p38_15Links p38_15Sample p38_15Tags
def p38_15RootAt (token : Nat) : Bool :=
  let s := rootState p38_15Stock 7 token
  !dagAllowedRoot p38_15Witnesses s.2.1 || dagLocal p38_15Mask p38_15Goal none (dagKnownCloses p38_15Goal p38_15Cuts) s ||
  dagRef 0 p38_15States p38_15Moves p38_15Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_15RootAll_0 : treeBlock 0 64 p38_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_15RootAll_64 : treeBlock 64 64 p38_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_15RootAll_m1_0 : treeBlock 0 128 p38_15RootAt = true := @treeBlock_merge 0 64 64 p38_15RootAt p38_15RootAll_0 p38_15RootAll_64
theorem p38_15RootAll : treeBlock 0 128 p38_15RootAt = true := p38_15RootAll_m1_0
theorem p38_15NodeAll : treeBlock 0 0 p38_15Check = true := rfl
theorem p38_15Roots : dagCheckRoots p38_15Mask p38_15Goal none (dagKnownCloses p38_15Goal p38_15Cuts) p38_15Witnesses (dagRef 0 p38_15States p38_15Moves p38_15Links 0) p38_15Stock 7 = true := p38_15RootAll
theorem p38_15Known : Known p38_15Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p38_13Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_15Lower : Lower p38_15Mask p38_15Stock p38_15Goal 8 := by
  apply lowerDag _ _ _ _ p38_15Autos _ _ _ p38_15Known _ p38_15Roots p38_15NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p38_15Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p7_14Mask : Word := 0xe38e
abbrev p7_14Goal : Word := targetWord &&& p7_14Mask
def p7_14Stock := projectDAGStock p7_14Mask sBase [0, 1, 2, 7, 8, 9]
def p7_14Fact : Bound := (p7_14Mask,p7_14Stock,7,p7_14Goal)
def p7_14Witnesses := unpackWitnesses p7_14Stock []
def p7_14Cuts : List Bound := []
def p7_14Links : DagLinks := dagLookupLinks 0x1720b905c82e41720b905c82e036e1b60db02d816c0b605a86d03642b205902c81640b20580ac01600af0d68ab03561aa0d486a03500a8054029854a1a31508a7c53c19e04f02689302970ca0e4c32038f0c7062c71418a0438e145062801bf85f82f637b03d05dc6ea2740b985c82e21700b801c00da36c0b411946c626112f89744b815b0ac89548a054c22410eda7223521798ac852223310887c43451528890060001 0x6301cc40398cc731b1462628c663988043098e60010be0217c072f0085f01cbec5178042f0085e31cae05130072e8145c934aa0396d8a2a01a5a628aa66924032e3145b31ca60516807260145701c9e02130ca2b98e590109c0394cc9a918f500119e0213c07280144301c840212406248135901eb0025618a2099257934a2c495d8a2618e5601cacc51380a29c9a5531ca80214d8929b135231da003b4a4d28b12509349e0393d8a270144e9349a64d30c7a1808cb62892639280a2300e4501092c511c0d22008486288e069198a220084531c880510cc72100e4362882651098a20812409347ec48ac100d00e389347cc80f4c7138203c01c76650e80d1c8141901870c48b8ca1281a1c02870c64dd8a9b18f3031d5a638640c9a8153402966050c8078f80e9b01c28024c58a1001a30934440804c07088082f62a5cc52b58a1481b1802658024af10153141a33452068a24d0f020276314cc54958a52314233354406a858a1001a1f9343c080758a8e3149b6283466c4c044cb14183342e080580d0a808146282666848c90881a10c421ec62398a86b148c6281666c28cd4499a080420e08218100281b04035060680809808090003f 13 5 12 7 0 6
def p7_14Data : Forest := fun i => decodeNode 7 19 0x31ca802150c7270084e62890639140a203143931c72038e407973142d62856c50a8c714008286264b26891891249a23628432687cc98e18f1c62836050698a0cb141803430c505cc70b0141662828c5048090949a1162422c8040c70800e103281e0683c0a07b190d62a1a63c340a868148d0281a03c358a0649a0b62a14c52298a050090ac4012c50240d04c9a086310ec541d8a43b14073350e06a1d8a0301a069340a080158a82314846280866c118a0199a03040060680c0401b140233404648080d016210163102c54058a40b14013360266a04cd008210104102080040d8081a810340204c04048081f80 i
def p7_14States := dagTrace p7_14Mask p7_14Stock 6 p7_14Data
def p7_14MoveCert : List (DagMoveRecord 256) := []
def p7_14Moves := dagMoves p7_14MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_14Autos : DagMovesOK p7_14Mask p7_14Goal 256 p7_14Moves := dagMovesOfCheck (by decide +kernel)
def p7_14Sample : DagSample := (0x60104038040906838060f0681c1009068041a0f0401c0609,11)
def p7_14Tags := dagTraceTags p7_14Mask 11 (dagTagBases p7_14Stock 0xaaa80854b1099c08 0x220b121582b109541 11) 6 p7_14Data
def p7_14Check := dagCheckNode p7_14Mask p7_14Goal none (dagKnownCloses p7_14Goal p7_14Cuts) 100 p7_14States p7_14Moves p7_14Links p7_14Sample p7_14Tags
def p7_14RootAt (token : Nat) : Bool :=
  let s := rootState p7_14Stock 6 token
  !dagAllowedRoot p7_14Witnesses s.2.1 || dagLocal p7_14Mask p7_14Goal none (dagKnownCloses p7_14Goal p7_14Cuts) s ||
  dagRef 100 p7_14States p7_14Moves p7_14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_14RootAll_0 : treeBlock 0 64 p7_14RootAt = true := by decide +kernel
theorem p7_14RootAll : treeBlock 0 64 p7_14RootAt = true := p7_14RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_14NodeAll_0 : treeBlock 0 16 p7_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_14NodeAll_16 : treeBlock 16 16 p7_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_14NodeAll_32 : treeBlock 32 16 p7_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_14NodeAll_48 : treeBlock 48 16 p7_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_14NodeAll_64 : treeBlock 64 16 p7_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_14NodeAll_80 : treeBlock 80 16 p7_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_14NodeAll_96 : treeBlock 96 4 p7_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_14NodeAll_m1_0 : treeBlock 0 32 p7_14Check = true := @treeBlock_merge 0 16 16 p7_14Check p7_14NodeAll_0 p7_14NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_14NodeAll_m1_32 : treeBlock 32 32 p7_14Check = true := @treeBlock_merge 32 16 16 p7_14Check p7_14NodeAll_32 p7_14NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_14NodeAll_m1_64 : treeBlock 64 32 p7_14Check = true := @treeBlock_merge 64 16 16 p7_14Check p7_14NodeAll_64 p7_14NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_14NodeAll_m2_0 : treeBlock 0 64 p7_14Check = true := @treeBlock_merge 0 32 32 p7_14Check p7_14NodeAll_m1_0 p7_14NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_14NodeAll_m2_64 : treeBlock 64 36 p7_14Check = true := @treeBlock_merge 64 32 4 p7_14Check p7_14NodeAll_m1_64 p7_14NodeAll_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_14NodeAll_m3_0 : treeBlock 0 100 p7_14Check = true := @treeBlock_merge 0 64 36 p7_14Check p7_14NodeAll_m2_0 p7_14NodeAll_m2_64
theorem p7_14NodeAll : treeBlock 0 100 p7_14Check = true := p7_14NodeAll_m3_0
theorem p7_14Roots : dagCheckRoots p7_14Mask p7_14Goal none (dagKnownCloses p7_14Goal p7_14Cuts) p7_14Witnesses (dagRef 100 p7_14States p7_14Moves p7_14Links 0) p7_14Stock 6 = true := p7_14RootAll
theorem p7_14Known : Known p7_14Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_14Lower : Lower p7_14Mask p7_14Stock p7_14Goal 7 := by
  apply lowerDag _ _ _ _ p7_14Autos _ _ _ p7_14Known _ p7_14Roots p7_14NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p39_14Mask : Word := 0x38000e38e
abbrev p39_14Goal : Word := targetWord &&& p39_14Mask
def p39_14Stock := projectDAGStock p39_14Mask sBase [0, 1, 2, 5, 7, 8, 9]
def p39_14Fact : Bound := (p39_14Mask,p39_14Stock,8,p39_14Goal)
def p39_14Witnesses := unpackWitnesses p39_14Stock []
def p39_14Cuts : List Bound := [p7_14Fact]
def p39_14Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p39_14Data : Forest := fun _ => (0,0)
def p39_14States := dagTrace p39_14Mask p39_14Stock 7 p39_14Data
def p39_14MoveCert : List (DagMoveRecord 256) := []
def p39_14Moves := dagMoves p39_14MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_14Autos : DagMovesOK p39_14Mask p39_14Goal 256 p39_14Moves := dagMovesOfCheck (by decide +kernel)
def p39_14Sample : DagSample := (0,0)
def p39_14Tags : Nat → List DagSignals := fun _ => []
def p39_14Check := dagCheckNode p39_14Mask p39_14Goal none (dagKnownCloses p39_14Goal p39_14Cuts) 0 p39_14States p39_14Moves p39_14Links p39_14Sample p39_14Tags
def p39_14RootAt (token : Nat) : Bool :=
  let s := rootState p39_14Stock 7 token
  !dagAllowedRoot p39_14Witnesses s.2.1 || dagLocal p39_14Mask p39_14Goal none (dagKnownCloses p39_14Goal p39_14Cuts) s ||
  dagRef 0 p39_14States p39_14Moves p39_14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_14RootAll_0 : treeBlock 0 64 p39_14RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_14RootAll_64 : treeBlock 64 64 p39_14RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_14RootAll_m1_0 : treeBlock 0 128 p39_14RootAt = true := @treeBlock_merge 0 64 64 p39_14RootAt p39_14RootAll_0 p39_14RootAll_64
theorem p39_14RootAll : treeBlock 0 128 p39_14RootAt = true := p39_14RootAll_m1_0
theorem p39_14NodeAll : treeBlock 0 0 p39_14Check = true := rfl
theorem p39_14Roots : dagCheckRoots p39_14Mask p39_14Goal none (dagKnownCloses p39_14Goal p39_14Cuts) p39_14Witnesses (dagRef 0 p39_14States p39_14Moves p39_14Links 0) p39_14Stock 7 = true := p39_14RootAll
theorem p39_14Known : Known p39_14Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p7_14Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_14Lower : Lower p39_14Mask p39_14Stock p39_14Goal 8 := by
  apply lowerDag _ _ _ _ p39_14Autos _ _ _ p39_14Known _ p39_14Roots p39_14NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p39_14Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p37_14Mask : Word := 0x38000e00e
abbrev p37_14Goal : Word := targetWord &&& p37_14Mask
def p37_14Stock := projectDAGStock p37_14Mask sBase [0, 2, 5, 7, 8, 9]
def p37_14Fact : Bound := (p37_14Mask,p37_14Stock,7,p37_14Goal)
def p37_14Witnesses := unpackWitnesses p37_14Stock []
def p37_14Cuts : List Bound := []
def p37_14Links : DagLinks := dagLookupLinks 0x5882c41620b105882c41601b005802c015e1ae0d686b41562ab05582ac1560ab05506a43520a90538a983482a30d1068434019f0cf827c13e09e0ce86703342990cb8a545262920c9024051e18c1c48e149081830c1060810407f1be89f02f61781bb85d82ea1731380dc00de16c1b48d948c626112f89782ba15b12c89548a624f2249910a8043c217b4b4456226291108043461528890060001 0x5b010b40396c072d0145d028b80396c072d0145b028b403964042c0145901cb063964072cb1458010b0c51280d2b0084300c7a66154042a008533349003948c72b81451328900690c062701a4c01cac050f00d238143b01caa0555007a180753334a4651140d288085001ca0c692c0d261953c31e9e01b380d2500c4d01c980513a4d26b1a4c334960692c0d23814460349403114cd248144801c8a0611d8a63194c502586638fc0d220144363484069000a1f00e3f31c84051058d200143f9347c020f0071eb1a3d32476020f24d1d994303347463094101180e2f31c72068b8ca0a0201f03424038e0c79898ead31c6e06cd80a8c80d2c6346a680d0ca0e8203301064c80a0100e01a1802463280b0cf138201b0346126abd8d9731aad63458662a80d9481aa603444054840a4d0141101e3001cad901501429334400808ccd8a18f2802a4e052980a12e202464046680880a1099a200403ec6a78cd4e8189c02a36052680a0cb20183282e080580d0a80e14c4026c7848cd0880e10c411ec84399046b200c33d1665428ca44994080420e08218100281b040350606808098080f0003f 13 5 12 7 0 6
def p37_14Data : Forest := fun i => decodeNode 7 19 0xa2800e500288c039198a20b143f0286a050c00a9700f2e3345a650b40416b1a2b00d4f2688d8d1199a23034420307c0a0f00e1e629366526c094d8141a63432050618d0b814179342c02058c909c9a1232824630440d0818f0e0361c05438d0069940d0101ac80325005c9a8a63614c6a298d051988a6401205024cd04015070290e0501f1003320063400c05018cd02820056350866a100c42015040290805011900199403040060680c0701e200263c046680807016208164202c8205900099e8132a0265204ca008210104102080040d8081a810340204c04078081f80 i
def p37_14States := dagTrace p37_14Mask p37_14Stock 6 p37_14Data
def p37_14MoveCert : List (DagMoveRecord 256) := []
def p37_14Moves := dagMoves p37_14MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_14Autos : DagMovesOK p37_14Mask p37_14Goal 256 p37_14Moves := dagMovesOfCheck (by decide +kernel)
def p37_14Sample : DagSample := (0x6201083c1a0106838421f010801a0f010041a1f10880040e,11)
def p37_14Tags := dagTraceTags p37_14Mask 11 (dagTagBases p37_14Stock 0x1084a329919948908 0x321029328908ca429 11) 6 p37_14Data
def p37_14Check := dagCheckNode p37_14Mask p37_14Goal none (dagKnownCloses p37_14Goal p37_14Cuts) 94 p37_14States p37_14Moves p37_14Links p37_14Sample p37_14Tags
def p37_14RootAt (token : Nat) : Bool :=
  let s := rootState p37_14Stock 6 token
  !dagAllowedRoot p37_14Witnesses s.2.1 || dagLocal p37_14Mask p37_14Goal none (dagKnownCloses p37_14Goal p37_14Cuts) s ||
  dagRef 94 p37_14States p37_14Moves p37_14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_14RootAll_0 : treeBlock 0 64 p37_14RootAt = true := by decide +kernel
theorem p37_14RootAll : treeBlock 0 64 p37_14RootAt = true := p37_14RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_14NodeAll_0 : treeBlock 0 16 p37_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_14NodeAll_16 : treeBlock 16 16 p37_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_14NodeAll_32 : treeBlock 32 16 p37_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_14NodeAll_48 : treeBlock 48 16 p37_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_14NodeAll_64 : treeBlock 64 16 p37_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_14NodeAll_80 : treeBlock 80 14 p37_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_14NodeAll_m1_0 : treeBlock 0 32 p37_14Check = true := @treeBlock_merge 0 16 16 p37_14Check p37_14NodeAll_0 p37_14NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_14NodeAll_m1_32 : treeBlock 32 32 p37_14Check = true := @treeBlock_merge 32 16 16 p37_14Check p37_14NodeAll_32 p37_14NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_14NodeAll_m1_64 : treeBlock 64 30 p37_14Check = true := @treeBlock_merge 64 16 14 p37_14Check p37_14NodeAll_64 p37_14NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_14NodeAll_m2_0 : treeBlock 0 64 p37_14Check = true := @treeBlock_merge 0 32 32 p37_14Check p37_14NodeAll_m1_0 p37_14NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_14NodeAll_m3_0 : treeBlock 0 94 p37_14Check = true := @treeBlock_merge 0 64 30 p37_14Check p37_14NodeAll_m2_0 p37_14NodeAll_m1_64
theorem p37_14NodeAll : treeBlock 0 94 p37_14Check = true := p37_14NodeAll_m3_0
theorem p37_14Roots : dagCheckRoots p37_14Mask p37_14Goal none (dagKnownCloses p37_14Goal p37_14Cuts) p37_14Witnesses (dagRef 94 p37_14States p37_14Moves p37_14Links 0) p37_14Stock 6 = true := p37_14RootAll
theorem p37_14Known : Known p37_14Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_14Lower : Lower p37_14Mask p37_14Stock p37_14Goal 7 := by
  apply lowerDag _ _ _ _ p37_14Autos _ _ _ p37_14Known _ p37_14Roots p37_14NodeAll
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
def p37_15Cuts : List Bound := [p37_14Fact]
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
theorem p37_15Known : Known p37_15Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p37_14Lower)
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

def p7_15Mask : Word := 0xf3cf
abbrev p7_15Goal : Word := targetWord &&& p7_15Mask
def p7_15Stock := projectDAGStock p7_15Mask sBase [0, 1, 2, 6, 7, 8, 9]
def p7_15Fact : Bound := (p7_15Mask,p7_15Stock,8,p7_15Goal)
def p7_15Witnesses := unpackWitnesses p7_15Stock []
def p7_15Cuts : List Bound := [p7_14Fact]
def p7_15Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p7_15Data : Forest := fun _ => (0,0)
def p7_15States := dagTrace p7_15Mask p7_15Stock 7 p7_15Data
def p7_15MoveCert : List (DagMoveRecord 256) := []
def p7_15Moves := dagMoves p7_15MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_15Autos : DagMovesOK p7_15Mask p7_15Goal 256 p7_15Moves := dagMovesOfCheck (by decide +kernel)
def p7_15Sample : DagSample := (0,0)
def p7_15Tags : Nat → List DagSignals := fun _ => []
def p7_15Check := dagCheckNode p7_15Mask p7_15Goal none (dagKnownCloses p7_15Goal p7_15Cuts) 0 p7_15States p7_15Moves p7_15Links p7_15Sample p7_15Tags
def p7_15RootAt (token : Nat) : Bool :=
  let s := rootState p7_15Stock 7 token
  !dagAllowedRoot p7_15Witnesses s.2.1 || dagLocal p7_15Mask p7_15Goal none (dagKnownCloses p7_15Goal p7_15Cuts) s ||
  dagRef 0 p7_15States p7_15Moves p7_15Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_15RootAll_0 : treeBlock 0 64 p7_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_15RootAll_64 : treeBlock 64 64 p7_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_15RootAll_m1_0 : treeBlock 0 128 p7_15RootAt = true := @treeBlock_merge 0 64 64 p7_15RootAt p7_15RootAll_0 p7_15RootAll_64
theorem p7_15RootAll : treeBlock 0 128 p7_15RootAt = true := p7_15RootAll_m1_0
theorem p7_15NodeAll : treeBlock 0 0 p7_15Check = true := rfl
theorem p7_15Roots : dagCheckRoots p7_15Mask p7_15Goal none (dagKnownCloses p7_15Goal p7_15Cuts) p7_15Witnesses (dagRef 0 p7_15States p7_15Moves p7_15Links 0) p7_15Stock 7 = true := p7_15RootAll
theorem p7_15Known : Known p7_15Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p7_14Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_15Lower : Lower p7_15Mask p7_15Stock p7_15Goal 8 := by
  apply lowerDag _ _ _ _ p7_15Autos _ _ _ p7_15Known _ p7_15Roots p7_15NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p7_15Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p37_11Mask : Word := 0x2c000b00b
abbrev p37_11Goal : Word := targetWord &&& p37_11Mask
def p37_11Stock := projectDAGStock p37_11Mask sBase [0, 2, 5, 6, 7, 9]
def p37_11Fact : Bound := (p37_11Mask,p37_11Stock,6,p37_11Goal)
def p37_11Witnesses := unpackWitnesses p37_11Stock []
def p37_11Cuts : List Bound := []
def p37_11Links : DagLinks := dagLookupLinks 0x78f1e3c78d58694982e4701 0x16ca258e3828ac6900d271a40347060d90159e233436504100414003f 7 3 11 4 0 4
def p37_11Data : Forest := fun i => decodeNode 3 14 0x651f1a5c6901a3060b20167859a1650420105041f8 i
def p37_11States := dagTrace p37_11Mask p37_11Stock 5 p37_11Data
def p37_11MoveCert : List (DagMoveRecord 256) := []
def p37_11Moves := dagMoves p37_11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_11Autos : DagMovesOK p37_11Mask p37_11Goal 256 p37_11Moves := dagMovesOfCheck (by decide +kernel)
def p37_11Sample : DagSample := (0x6804061e1083c1a0f0003c18011087c001e0183c421e0687c0001,12)
def p37_11Tags := dagTraceTags p37_11Mask 12 (dagTagBases p37_11Stock 0x388863414436388841 0x62c9020d1224942499 12) 5 p37_11Data
def p37_11Check := dagCheckNode p37_11Mask p37_11Goal none (dagKnownCloses p37_11Goal p37_11Cuts) 12 p37_11States p37_11Moves p37_11Links p37_11Sample p37_11Tags
def p37_11RootAt (token : Nat) : Bool :=
  let s := rootState p37_11Stock 5 token
  !dagAllowedRoot p37_11Witnesses s.2.1 || dagLocal p37_11Mask p37_11Goal none (dagKnownCloses p37_11Goal p37_11Cuts) s ||
  dagRef 12 p37_11States p37_11Moves p37_11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_11RootAll_0 : treeBlock 0 64 p37_11RootAt = true := by decide +kernel
theorem p37_11RootAll : treeBlock 0 64 p37_11RootAt = true := p37_11RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_11NodeAll_0 : treeBlock 0 12 p37_11Check = true := by decide +kernel
theorem p37_11NodeAll : treeBlock 0 12 p37_11Check = true := p37_11NodeAll_0
theorem p37_11Roots : dagCheckRoots p37_11Mask p37_11Goal none (dagKnownCloses p37_11Goal p37_11Cuts) p37_11Witnesses (dagRef 12 p37_11States p37_11Moves p37_11Links 0) p37_11Stock 5 = true := p37_11RootAll
theorem p37_11Known : Known p37_11Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p37_11Lower : Lower p37_11Mask p37_11Stock p37_11Goal 6 := by
  apply lowerDag _ _ _ _ p37_11Autos _ _ _ p37_11Known _ p37_11Roots p37_11NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p39_11Mask : Word := 0x2c000b2cb
abbrev p39_11Goal : Word := targetWord &&& p39_11Mask
def p39_11Stock := projectDAGStock p39_11Mask sBase [0, 1, 2, 5, 6, 7, 9]
def p39_11Fact : Bound := (p39_11Mask,p39_11Stock,7,p39_11Goal)
def p39_11Witnesses := unpackWitnesses p39_11Stock []
def p39_11Cuts : List Bound := [p37_11Fact]
def p39_11Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p39_11Data : Forest := fun _ => (0,0)
def p39_11States := dagTrace p39_11Mask p39_11Stock 6 p39_11Data
def p39_11MoveCert : List (DagMoveRecord 256) := []
def p39_11Moves := dagMoves p39_11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_11Autos : DagMovesOK p39_11Mask p39_11Goal 256 p39_11Moves := dagMovesOfCheck (by decide +kernel)
def p39_11Sample : DagSample := (0,0)
def p39_11Tags : Nat → List DagSignals := fun _ => []
def p39_11Check := dagCheckNode p39_11Mask p39_11Goal none (dagKnownCloses p39_11Goal p39_11Cuts) 0 p39_11States p39_11Moves p39_11Links p39_11Sample p39_11Tags
def p39_11RootAt (token : Nat) : Bool :=
  let s := rootState p39_11Stock 6 token
  !dagAllowedRoot p39_11Witnesses s.2.1 || dagLocal p39_11Mask p39_11Goal none (dagKnownCloses p39_11Goal p39_11Cuts) s ||
  dagRef 0 p39_11States p39_11Moves p39_11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_11RootAll_0 : treeBlock 0 64 p39_11RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_11RootAll_64 : treeBlock 64 64 p39_11RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_11RootAll_m1_0 : treeBlock 0 128 p39_11RootAt = true := @treeBlock_merge 0 64 64 p39_11RootAt p39_11RootAll_0 p39_11RootAll_64
theorem p39_11RootAll : treeBlock 0 128 p39_11RootAt = true := p39_11RootAll_m1_0
theorem p39_11NodeAll : treeBlock 0 0 p39_11Check = true := rfl
theorem p39_11Roots : dagCheckRoots p39_11Mask p39_11Goal none (dagKnownCloses p39_11Goal p39_11Cuts) p39_11Witnesses (dagRef 0 p39_11States p39_11Moves p39_11Links 0) p39_11Stock 6 = true := p39_11RootAll
theorem p39_11Known : Known p39_11Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p37_11Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_11Lower : Lower p39_11Mask p39_11Stock p39_11Goal 7 := by
  apply lowerDag _ _ _ _ p39_11Autos _ _ _ p39_11Known _ p39_11Roots p39_11NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p39_11Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p7_7Mask : Word := 0x71c7
abbrev p7_7Goal : Word := targetWord &&& p7_7Mask
def p7_7Stock := projectDAGStock p7_7Mask sBase [0, 1, 2, 6, 7, 8]
def p7_7Fact : Bound := (p7_7Mask,p7_7Stock,6,p7_7Goal)
def p7_7Witnesses := unpackWitnesses p7_7Stock []
def p7_7Cuts : List Bound := []
def p7_7Links : DagLinks := dagLookupLinks 0x1e3c78f1e3c78e38acca82e4701 0xe0735946028b65158d271446347c60d8f171a262836804100414003f 7 3 11 4 0 4
def p7_7Data : Forest := fun i => decodeNode 3 14 0x651814665171a4c5131a3c60b1e1c687141680420105041f8 i
def p7_7States := dagTrace p7_7Mask p7_7Stock 5 p7_7Data
def p7_7MoveCert : List (DagMoveRecord 256) := []
def p7_7Moves := dagMoves p7_7MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_7Autos : DagMovesOK p7_7Mask p7_7Goal 256 p7_7Moves := dagMovesOfCheck (by decide +kernel)
def p7_7Sample : DagSample := (0x1a0e01018100e06004000e0680400060401c10060681c0001,11)
def p7_7Tags := dagTraceTags p7_7Mask 11 (dagTagBases p7_7Stock 0x2a00ab4295010f0a1 0x1864221a328886251 11) 5 p7_7Data
def p7_7Check := dagCheckNode p7_7Mask p7_7Goal none (dagKnownCloses p7_7Goal p7_7Cuts) 14 p7_7States p7_7Moves p7_7Links p7_7Sample p7_7Tags
def p7_7RootAt (token : Nat) : Bool :=
  let s := rootState p7_7Stock 5 token
  !dagAllowedRoot p7_7Witnesses s.2.1 || dagLocal p7_7Mask p7_7Goal none (dagKnownCloses p7_7Goal p7_7Cuts) s ||
  dagRef 14 p7_7States p7_7Moves p7_7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_7RootAll_0 : treeBlock 0 64 p7_7RootAt = true := by decide +kernel
theorem p7_7RootAll : treeBlock 0 64 p7_7RootAt = true := p7_7RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_7NodeAll_0 : treeBlock 0 14 p7_7Check = true := by decide +kernel
theorem p7_7NodeAll : treeBlock 0 14 p7_7Check = true := p7_7NodeAll_0
theorem p7_7Roots : dagCheckRoots p7_7Mask p7_7Goal none (dagKnownCloses p7_7Goal p7_7Cuts) p7_7Witnesses (dagRef 14 p7_7States p7_7Moves p7_7Links 0) p7_7Stock 5 = true := p7_7RootAll
theorem p7_7Known : Known p7_7Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_7Lower : Lower p7_7Mask p7_7Stock p7_7Goal 6 := by
  apply lowerDag _ _ _ _ p7_7Autos _ _ _ p7_7Known _ p7_7Roots p7_7NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p39_7Mask : Word := 0x1c00071c7
abbrev p39_7Goal : Word := targetWord &&& p39_7Mask
def p39_7Stock := projectDAGStock p39_7Mask sBase [0, 1, 2, 5, 6, 7, 8]
def p39_7Fact : Bound := (p39_7Mask,p39_7Stock,7,p39_7Goal)
def p39_7Witnesses := unpackWitnesses p39_7Stock []
def p39_7Cuts : List Bound := [p7_7Fact]
def p39_7Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p39_7Data : Forest := fun _ => (0,0)
def p39_7States := dagTrace p39_7Mask p39_7Stock 6 p39_7Data
def p39_7MoveCert : List (DagMoveRecord 256) := []
def p39_7Moves := dagMoves p39_7MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_7Autos : DagMovesOK p39_7Mask p39_7Goal 256 p39_7Moves := dagMovesOfCheck (by decide +kernel)
def p39_7Sample : DagSample := (0,0)
def p39_7Tags : Nat → List DagSignals := fun _ => []
def p39_7Check := dagCheckNode p39_7Mask p39_7Goal none (dagKnownCloses p39_7Goal p39_7Cuts) 0 p39_7States p39_7Moves p39_7Links p39_7Sample p39_7Tags
def p39_7RootAt (token : Nat) : Bool :=
  let s := rootState p39_7Stock 6 token
  !dagAllowedRoot p39_7Witnesses s.2.1 || dagLocal p39_7Mask p39_7Goal none (dagKnownCloses p39_7Goal p39_7Cuts) s ||
  dagRef 0 p39_7States p39_7Moves p39_7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_7RootAll_0 : treeBlock 0 64 p39_7RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_7RootAll_64 : treeBlock 64 64 p39_7RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_7RootAll_m1_0 : treeBlock 0 128 p39_7RootAt = true := @treeBlock_merge 0 64 64 p39_7RootAt p39_7RootAll_0 p39_7RootAll_64
theorem p39_7RootAll : treeBlock 0 128 p39_7RootAt = true := p39_7RootAll_m1_0
theorem p39_7NodeAll : treeBlock 0 0 p39_7Check = true := rfl
theorem p39_7Roots : dagCheckRoots p39_7Mask p39_7Goal none (dagKnownCloses p39_7Goal p39_7Cuts) p39_7Witnesses (dagRef 0 p39_7States p39_7Moves p39_7Links 0) p39_7Stock 6 = true := p39_7RootAll
theorem p39_7Known : Known p39_7Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p7_7Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_7Lower : Lower p39_7Mask p39_7Stock p39_7Goal 7 := by
  apply lowerDag _ _ _ _ p39_7Autos _ _ _ p39_7Known _ p39_7Roots p39_7NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p39_7Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p35_13Mask : Word := 0x34000034d
abbrev p35_13Goal : Word := targetWord &&& p35_13Mask
def p35_13Stock := projectDAGStock p35_13Mask sBase [0, 1, 5, 6, 8, 9]
def p35_13Fact : Bound := (p35_13Mask,p35_13Stock,5,p35_13Goal)
def p35_13Witnesses := unpackWitnesses p35_13Stock []
def p35_13Cuts : List Bound := []
def p35_13Links : DagLinks := dagLookupLinks 0x2948b4c1 0x101c7942cd085003e 5 2 10 3 0 3
def p35_13Data : Forest := fun i => decodeNode 2 12 0x73ca2cd10a10f8 i
def p35_13States := dagTrace p35_13Mask p35_13Stock 4 p35_13Data
def p35_13MoveCert : List (DagMoveRecord 256) := []
def p35_13Moves := dagMoves p35_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_13Autos : DagMovesOK p35_13Mask p35_13Goal 256 p35_13Moves := dagMovesOfCheck (by decide +kernel)
def p35_13Sample : DagSample := (0x18421e10880001e040184209,6)
def p35_13Tags := dagTraceTags p35_13Mask 6 (dagTagBases p35_13Stock 0x48d9c8c0 0x6429190a4 6) 4 p35_13Data
def p35_13Check := dagCheckNode p35_13Mask p35_13Goal none (dagKnownCloses p35_13Goal p35_13Cuts) 5 p35_13States p35_13Moves p35_13Links p35_13Sample p35_13Tags
def p35_13RootAt (token : Nat) : Bool :=
  let s := rootState p35_13Stock 4 token
  !dagAllowedRoot p35_13Witnesses s.2.1 || dagLocal p35_13Mask p35_13Goal none (dagKnownCloses p35_13Goal p35_13Cuts) s ||
  dagRef 5 p35_13States p35_13Moves p35_13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_13RootAll_0 : treeBlock 0 64 p35_13RootAt = true := by decide +kernel
theorem p35_13RootAll : treeBlock 0 64 p35_13RootAt = true := p35_13RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_13NodeAll_0 : treeBlock 0 5 p35_13Check = true := by decide +kernel
theorem p35_13NodeAll : treeBlock 0 5 p35_13Check = true := p35_13NodeAll_0
theorem p35_13Roots : dagCheckRoots p35_13Mask p35_13Goal none (dagKnownCloses p35_13Goal p35_13Cuts) p35_13Witnesses (dagRef 5 p35_13States p35_13Moves p35_13Links 0) p35_13Stock 4 = true := p35_13RootAll
theorem p35_13Known : Known p35_13Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_13Lower : Lower p35_13Mask p35_13Stock p35_13Goal 5 := by
  apply lowerDag _ _ _ _ p35_13Autos _ _ _ p35_13Known _ p35_13Roots p35_13NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p35_15Mask : Word := 0x3c00003cf
abbrev p35_15Goal : Word := targetWord &&& p35_15Mask
def p35_15Stock := projectDAGStock p35_15Mask sBase [0, 1, 5, 6, 7, 8, 9]
def p35_15Fact : Bound := (p35_15Mask,p35_15Stock,6,p35_15Goal)
def p35_15Witnesses := unpackWitnesses p35_15Stock []
def p35_15Cuts : List Bound := [p35_13Fact]
def p35_15Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p35_15Data : Forest := fun _ => (0,0)
def p35_15States := dagTrace p35_15Mask p35_15Stock 5 p35_15Data
def p35_15MoveCert : List (DagMoveRecord 256) := []
def p35_15Moves := dagMoves p35_15MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_15Autos : DagMovesOK p35_15Mask p35_15Goal 256 p35_15Moves := dagMovesOfCheck (by decide +kernel)
def p35_15Sample : DagSample := (0,0)
def p35_15Tags : Nat → List DagSignals := fun _ => []
def p35_15Check := dagCheckNode p35_15Mask p35_15Goal none (dagKnownCloses p35_15Goal p35_15Cuts) 0 p35_15States p35_15Moves p35_15Links p35_15Sample p35_15Tags
def p35_15RootAt (token : Nat) : Bool :=
  let s := rootState p35_15Stock 5 token
  !dagAllowedRoot p35_15Witnesses s.2.1 || dagLocal p35_15Mask p35_15Goal none (dagKnownCloses p35_15Goal p35_15Cuts) s ||
  dagRef 0 p35_15States p35_15Moves p35_15Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_15RootAll_0 : treeBlock 0 64 p35_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_15RootAll_64 : treeBlock 64 64 p35_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_15RootAll_m1_0 : treeBlock 0 128 p35_15RootAt = true := @treeBlock_merge 0 64 64 p35_15RootAt p35_15RootAll_0 p35_15RootAll_64
theorem p35_15RootAll : treeBlock 0 128 p35_15RootAt = true := p35_15RootAll_m1_0
theorem p35_15NodeAll : treeBlock 0 0 p35_15Check = true := rfl
theorem p35_15Roots : dagCheckRoots p35_15Mask p35_15Goal none (dagKnownCloses p35_15Goal p35_15Cuts) p35_15Witnesses (dagRef 0 p35_15States p35_15Moves p35_15Links 0) p35_15Stock 5 = true := p35_15RootAll
theorem p35_15Known : Known p35_15Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p35_13Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_15Lower : Lower p35_15Mask p35_15Stock p35_15Goal 6 := by
  apply lowerDag _ _ _ _ p35_15Autos _ _ _ p35_15Known _ p35_15Roots p35_15NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p35_15Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p38_14Mask : Word := 0x38000e380
abbrev p38_14Goal : Word := targetWord &&& p38_14Mask
def p38_14Stock := projectDAGStock p38_14Mask sBase [1, 2, 5, 7, 8, 9]
def p38_14Fact : Bound := (p38_14Mask,p38_14Stock,7,p38_14Goal)
def p38_14Witnesses := unpackWitnesses p38_14Stock []
def p38_14Cuts : List Bound := []
def p38_14Links : DagLinks := dagLookupLinks 0x44088110220440881102204408810c610c11802f4de0bb1742e45b1b51682cc590b11602b4d60ab1506989211e6384688a31222042980c801 0x80042702894042331c9c04a1011780426028840a2001c7c0a2501e8c075e01c9007246348cca2393480071f0288807a101d780722634864d2062a7d8a5e62858c71d02854ca0e03470c79731d50c71b02a680a5902861900c0345e500b034598d95635518d1202a400a4a0284d90120284650103343d8d8e635358d0c02a2c0a4a0282590886411d900632a14ca443280c0d82035040d0003f 11 4 12 6 0 5
def p38_14Data : Forest := fun i => decodeNode 5 17 0x12d0146407aac6939348b1a364d18c54b6295b142c0a1463c802a4014a00a10c807940331b158d4ac68564020141250066683636131a898d0405420291014099082c821640099504ca426501036081a840d0207e0 i
def p38_14States := dagTrace p38_14Mask p38_14Stock 6 p38_14Data
def p38_14MoveCert : List (DagMoveRecord 256) := []
def p38_14Moves := dagMoves p38_14MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_14Autos : DagMovesOK p38_14Mask p38_14Goal 256 p38_14Moves := dagMovesOfCheck (by decide +kernel)
def p38_14Sample : DagSample := (0x40801a0e1087c420f040241a070683c42090401c100e108801a1f,12)
def p38_14Tags := dagTraceTags p38_14Mask 12 (dagTagBases p38_14Stock 0x1b0c06249a035240d8 0x31288c46131246188c 12) 6 p38_14Data
def p38_14Check := dagCheckNode p38_14Mask p38_14Goal none (dagKnownCloses p38_14Goal p38_14Cuts) 40 p38_14States p38_14Moves p38_14Links p38_14Sample p38_14Tags
def p38_14RootAt (token : Nat) : Bool :=
  let s := rootState p38_14Stock 6 token
  !dagAllowedRoot p38_14Witnesses s.2.1 || dagLocal p38_14Mask p38_14Goal none (dagKnownCloses p38_14Goal p38_14Cuts) s ||
  dagRef 40 p38_14States p38_14Moves p38_14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_14RootAll_0 : treeBlock 0 64 p38_14RootAt = true := by decide +kernel
theorem p38_14RootAll : treeBlock 0 64 p38_14RootAt = true := p38_14RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_14NodeAll_0 : treeBlock 0 16 p38_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_14NodeAll_16 : treeBlock 16 16 p38_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_14NodeAll_32 : treeBlock 32 8 p38_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_14NodeAll_m1_0 : treeBlock 0 32 p38_14Check = true := @treeBlock_merge 0 16 16 p38_14Check p38_14NodeAll_0 p38_14NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_14NodeAll_m2_0 : treeBlock 0 40 p38_14Check = true := @treeBlock_merge 0 32 8 p38_14Check p38_14NodeAll_m1_0 p38_14NodeAll_32
theorem p38_14NodeAll : treeBlock 0 40 p38_14Check = true := p38_14NodeAll_m2_0
theorem p38_14Roots : dagCheckRoots p38_14Mask p38_14Goal none (dagKnownCloses p38_14Goal p38_14Cuts) p38_14Witnesses (dagRef 40 p38_14States p38_14Moves p38_14Links 0) p38_14Stock 6 = true := p38_14RootAll
theorem p38_14Known : Known p38_14Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_14Lower : Lower p38_14Mask p38_14Stock p38_14Goal 7 := by
  apply lowerDag _ _ _ _ p38_14Autos _ _ _ p38_14Known _ p38_14Roots p38_14NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p39_15Mask : Word := 0x3c000f3cf
abbrev p39_15Goal : Word := targetWord &&& p39_15Mask
def p39_15Stock := projectDAGStock p39_15Mask sBase [0, 1, 2, 5, 6, 7, 8, 9]
def p39_15Fact : Bound := (p39_15Mask,p39_15Stock,10,p39_15Goal)
def p39_15Witnesses := unpackWitnesses p39_15Stock []
def p39_15Cuts : List Bound := [p38_15Fact, p39_14Fact, p37_15Fact, p7_15Fact, p38_13Fact, p39_11Fact, p39_7Fact, p35_13Fact, p7_7Fact, p35_15Fact, p37_11Fact, p38_14Fact]
def p39_15Links : DagLinks := dagLookupLinks 0xc7a0c7a0c7a0c7a0c7a0c7a0c7a0c781c780c761c760c760c741c721c720c720c701c700c700c700c700c700c700c6e1c6c1c6a1c681c680c661c660c660c660c641c640c621c601c5e1c5c1c5c0c5c0c5c0c5c0c5c0c5c0c5c0c5c0c5c0c5c0c5c0c5c0c5c0c5c0c5c0c5c0c5c0c5c0c5c0c5c0c5c0c5c0c5c0c5c0c5c0c5c0c5c0c5c0c5c0c5c0c5c0c5c0c5a1c581c580c561c541c521c501c4c2c4a1c462c441c421c401c400c3e1c3c1c382c361c341c340c302c2c2c282c242c221c1e2c1c1c182c142c102c100c0e1c0c1c082c080c061c060c041c021bfe2bfc1bf82bf80bf61bf41bf21bf01bee1bec1be82be61be41be21be20bde2bda2bd62bd22bd01bcc2bca1bc62bc41bc21bbe2bba2bb62bb22bae2bac1ba82ba80ba61ba60ba41ba21b9e2b9c1b982b980b961b941b921b901b8e1b8c1b8a1b8a0b881b861b841b821b801b800b7e1b7e0b7e0b7e0b7c1b7c0b7a1b7a0b7a0b781b761b741b721b701b6e1b6c1b682b661b660b660b641b621b601b5e1b5c1b5c0b5a1b5a0b562b522b4e2b4c1b4a1b4a0b481b461b441b402b3c2b3c0b3c0b3a1b381b342b321b320b2e2b2a2b262b222b201b1e1b1a2b124b0e2b0a2b062b060b041b021b001afc2af82af80af80af61af22af01af00aee1aec1aea1aea0aea0aea0aea0ae81ae80ae80ae61ae41ae02adc2ada1ad62ad22ace2aca2ac81ac61ac60ac22ac01abe1abc1aba1ab81ab61ab41ab02aac2aaa1aaa0aa62aa41aa21a9e2a9c1a9c0a9a1a981a961a960a960a903a8e1a8e0a8c1a8a1a881a842a821a7e2a7e0a7c1a7c0a7a1a781a761a741a702a6e1a6c1a682a661a660a641a640a621a601a5e1a5c1a5a1a581a542a502a4c2a4a1a481a442a421a401a3e1a3c1a3a1a381a361a360a360a303a2e1a2e0a2c1a2a1a2a0a205a1c2a1a1a162a122a0a4a0439fc49f829f239e859e239de29d649d039c659c229bc39b639b229ae29aa29a4399e39964992298c3982597c3976397039627956694c594639403936593039265922291c3914490a5908190238fe28fa28f628f038e278dc38d638d418d218ce28ca28c628c228bc38b258aa48a628a2289c3896388c58806876586e486a2864385e3852684a48424840183a38362832282e2828381c68163810380e180a2808180427fc47f827f427f217ec37e447de37da27d627d417d217ca47c057ba37b627b417b217aa47a2479c37944790278a37862780377e177a2774376a57662760375a375817542750274a3742474017384734272a5724371e37183712370856fe56f646f036ec26e636d876d616d226c856bc66b826b236a666a0369a368e668a268816804678466e566a266816661660365c265826523648564236385632362c362636222620162006184614260e360a26081604260405fe35f835f425f025e655e035dc25d635ce45c835c425c215c205c205c205c015bc25bc05b255b205b205b205b205ac35a635a0359c2592558c3588258235801580057c25744570256c25663560355e155a255a05562552254e2548353e55383534252c452825223520152005200520051e151a251a05105510051005100510050e150454f674ec54e634de44d074c654b684a874a04496548e4486447494648454844294328424741e3416440e43fc93f443ec43e443da53cc73bc83b253a85394a38c437c8374436c43644354834a533e6330732c2328231e5314530482fe32f642e872e042d462c482b292a852a0428e927e826e82607258424882423234722e322642187210420651fe41f071ec21e821de51d451ce31cc11c631be41b071a841a2319a418c7184417a516c71682164215a5150514a314811461146014601349120a10ab0fc70ee70d4d0bcc0a4c092907ea068b054a0486034a0286022300300001 0x552010aac021558042ab00e55431caac039548042ab014556028aa4039550ca2a900e55201caa405154a4d2a819a4ee034a9c069480c72a749a4ee634a9c0394e00427d00854e6299fc0253b98d2a619a54a3349d80814d0c72a619454a31ca8c0694c80a29218e544034a3c6395200a299014508010a9063b44004aa301453c31ca880513b1902a300e53a010a8c069460042a2194d220129cc6393600427631b4da0129f40395080d29501452a028a100395080a2a101a51801c9b00393a80d2a001a52031ca812693a98d2a0314cfe0119d4c693a01029a18e52431ca7c069478c729301452601da200234f0c729f0144e8640a7c0534880467318e4e86369b4023480ca27f014524328a780694d0ca2730145343289b40514f0cd2910144e63289b4051480cd29a19a4e60349f40394e80d28d01451a028a100394e80a29d01a51801c9b00393e80a26c0145180289b00513900d29c01a5389349c8c694e18a67231a4e2040a6c6793899027131b4e00289c00693824d26f0205343289bd2814d0cd29a19a4da034a698813600d26b0144d60349ad2693501026a4a052c028a380394c80728d008530334a5c6514c2502974a04fa028a580694a80729601a518028a100514a80728101a520328a046533f80768149a524328a50069478ca29300e528029a4403b44007693008d02028a40669480cd27f01a524336a3c6554880da88015520c409f8081478cd28700e51ec40a180393e80a28e01a51a01ca380694600a28401451a01c9f40694600da840154f80349f06533e24d28b19e4f8028a0c0394100728a01450a01ca100694500728131a510029a240234431028600e50e940a180694200d28500e508c409f0c694180d282014506940a092813f80d27e0204fa0349c0c693598d2810144f801ca000693d80a27d01a50231d9fc0534025027e0204fec409f80813e80d27d6204f831d9ed2813d0d027919a4f00109e86813c8ca27819a4ee0289dc039390042760144ec01c9c40213600a2750144ea3349d0051398ca27419b4da01d9b8069398cd27319a4da0349cd8813600a26c01a4e40289c86693880a27119b4d20349c00513580726f0144d401c9b80693480a26c01a4e03349bc66d3680a66e4a04dac409b00693631026b19a4d43369a5281340d026719a4cc0109a0681338ca26619a4ca94c7a0680cb81316a0202c6034965298f38d026319a4c83346400811398a26119a4aa33c990651080c718f0204c894097c0812d80a25519e4c432883c6392f01026319443c31c98c680e30c725d0204c4935984c6ae98c7a5c01a4c002a9798813000720d00842831c974068c824d62618f4be02a970050c7a5025f00e41801097926b2e80765c00e43a01182c020c831025b01431e94096c0390500425a31a4b26289546812a0cd24d0204b033491c0692b8cd18e02644a628944669260102243144ac3349180692a8d225719441231c6340992c0ca21c18e4b033484c6392280d2574a14ac62988c63d25810a440144aa348948651038c725419443631c928081298ca21a18e3d4034780c552a0d0a5319b38e31d71463924810a4f01b4a4937944c6f2818add218f490036938054f500a64f00ec9c01c8640230200424d19443031c928069268d021218e4920346392832618d62218f49602a920050c6a5324b00e40601092806b2480764800e42e011808021238ca21618e48e3348446392280d18e62148c62988463d2200a18d4a148a01d9100390a80460100848633490c680e30ca242020428328908069200cd23d0204823348ec069208cd213194474034780c53200d0a3f19b38e3297146511e010a3e01b47a3408486511e00d23b19a4223288e8068f00d01df1a03fe340628080ff0d01890144723346240811398a23719a4729408d40811980a23849ac6e33574c63b1a00d23601531293589863b1a80aa34014312c408cc051190cd18702644a6288bc669160102243144623348a406919250a31194c4631d8ac0851400a23049bc5e3378b8656e90c762a01b45a02a61d283160cd62218ec5602a8a8050c3b10a29194c4231d8a00511018d1d41a043e6347e0680c18102273203a633489808112990a2431b44633674866911010a2101b440c4c744680d401316902043ec4c7d8680cb01318102043c334878680e30ca21d0204283288740690d8cd2180204383348580690e0cd21319442a03486c6850d0cd9c7194b8a32885c0850c80da181a042432885c0690b0cd21119442a034720680fa0d017e02038e3407186690a01021319b38a3348480850880d9f21a02f8028840668be01020e19a4209408300810500a20f49ac1c33582c0690680a97c49ac1802a82c050be31020a0144123345e8099030cd20819a41294282065301810a0101440e93781866f028cae0201b40802a5e92830180aa020142f4c42804050dd0d01ec1a03fc3407c8668f48c91770143d233c7f4668f88ca1770202eec407f0050f80071e91a43f63347bc650bb01320019a3ea3285d9898fc80a1ed00e3fe3407d0669000d01f319a2e80407fd898ff3131710143fac407f0080b980d1fb6213f43357dc652fc81097201a3f0c4c7d8680fbb131f61a02e00407d4680f98cd16f0203e8c4c7cd898b70101f26262d60287c5880f801016d01a3dec427b866af681096c01a3d8c4c7a4678ef0cd1c4194348040798668e70ca1a419abca029770050e68075c200e348c4076c050e08071e91a43b4334700650f20cd1cc1943d604078c668e58ca1ea00e3d6035788052eb80a1ca00eb7a01c784052eb00a1c900eb7801c7a8022ea8d01bb19a3d2324690050f4a531e81a03ce33477c680e40cd1e61a038c334794080f018d5e41a138e335714668f18ca9e20213c202a781e98efb131a10263bc63577466ae98ca5dc01a3b601e768c6eec8cddd2194bb031f75c06ceb0079d562633e028751898e88d019e0263a6c42749880e88d09cf19533a0426c8054e83131cf1a036201c738680e30cd1cd02039834271c66ae28cd1cb195394042724054e431319b02638ef4c719884e2b1019a02135e02a710c6ae18cd5c201a38201e700c6edf8cddbe18fb7a0366f003cddb13198014374c4c6e5898dc0d01b719a35801c6e1898d58071b762635401c690c80da00d1ae01436a0356cc068d800a5ad01436c0116d5898d78101ab00e3689426cd280cf9909b201ab620116c1898d78101aa00e35c9426b5280cc1909ac4a63560406a8068d38cd1a202034204c624c6cd48ca5a601b3400346a0680cf0131a962635034c674080d38cd19c02033604c69d898cd01017c31b34a036664068bb9901a601a34a028699298b89901a54a62d664069063ad100d5a001a338029664050d1a5319f020330034684098cd8101a262634204c668080d025019f18eb3c04167406ace31319b026334040665280cc0c75971a032c340658684ca8c999532032834c64c680c90cd1910083203285f0638c780d18f1a03100285ec038c70ca17a18e31a034630668c00ca18d1a1316029614050bf80757900e3083345e0650ba81018a1a02fc334630680be8cd18b020314c4c624c80c400d18732130c335608652c280d1844a62e204060d898c08d01826263023405c0080c00d017d19a2fe0405f9898beb1316e0202f86405ec068bd19097901a2f094c5ac080bb8d017301a2da0285d8684ba00d57201a2de0295b0050baa531710202d60345d1898b70101734a12e49405c4684b800d56f6262dc0405b5284b625016b1a12d43405a4680b48d09681932d064059c698b30d016519a2c801058c6689599010931a2a06243e46984c80a1504ac2c4640584c686d0d30a502c0f804c1c0068a819215f31a2106285746804c81316031a22e628568680b019310b3142b2340558098afb1055e4a0a3662a57066cac0cd1550202a4036575898ae0ca10618e2a804c544068adb1055a1a0ab23295606508b0c750518e2a604055c06c4cb10556194aaa32845463a820c715401b2a6034265e98a90ca10318e2a2034540ca8a698d10231429434025c0b0a798d11431428a340500098a718d1133142923404ec0809724d94f32729c642430c528518a1481a12863404fc09c9d01094d621a9894352d26e8d18a94719b2843344f80849c80d94a627292335520652a38ca11218e9fe31c4f409c9c00d146621a8a34351066ea18ca54219422231d3f86389e01094101b12ec4d5006829f8ca53e19422031d3f46389e80d93c01a12ef4e4ec66a9d0ca53919421e31d3f06389c00d12d32021c6343646989619010d31a1e634c24c0989b99310b31a26c3404d40989724d534327266642430c6a8518d1321a12623404c009c9781092e7ac1ac34c2900b03d81312d62c1aa34c2e40b03d01312c62c1e234c28c0b04881312b62c1e034c2e00b04801308d014254c414a4c828d98a52819b24e3344980809280d924621a46643488c6e8d18a52119b24033447c0848f00d91d62c2326403446985b016078026238c58460c80768d30a102c11804c46d89c8d3131193272306423b0684680d00b502714004c22c0843b8101173262166344586808a813114327226642430c6a8518d1121a122234044009c8781090e62c19834c2cc0b03a01310d62c1d434c2740b04481310c7ac19634c2700b03981310b627214c4c3a4684650d00b202713604c2200843901010962c1d034c2c40b043813084014210c4141cc82830cd90519a20804040c06c81310d01321a006373fc66c7f0cd0fd0211f80363ed8b0630d30fa62c1ca34c3e58b0780d30e81a01b43242040507c3d30ef19a1ce3283dc098418100f67a71ea3413c866a770cd0eb1949cc3283d009c410100f362c1e234c3a8680793160f11a61d2340200098783d38ef4a71dc94c3b4682760cd4ae0270fe0403ad8b0750d30e91a00fc04c3a1e9c73a538e64a61ca3412b409c3e8100e43209c634136066a6a0cd0ce194992328388080708078e03219be34335c66a698cd0cd19499032837863e6e8108dc00f1b6c58348698638d00da1921560283658b06a8d30cc1a015405836189c6bb130d63209aa34e32c682650d00c319515204e2fc0546a2508d34a01a4643344686680cd4cf18f9500422f803c673138cd62619834e32c682650d00c219514e04e2f405464a508c84a018e643318686628c7ca602117801e3118b0618d30c21a017601c30529c602530ab32717e0412f80805e80d4bc01a1760112e0698588d00a51921326422e866a5b8cd0b41949603282bc084560100b91a61663402a80b05d3160b91ac1643402a40985c3d34b74a611a6422d869a5a8cd4ae0211500402d18b0598d60b21a014e04c2c5e9a5825308432115a04229808057a5608132615c0402b4068562530ab18e95404d2a4082540100a701a94c034288698528c90a31a613a340290c82518d389c1a093634026865451190ca11a194033527c63e4f0c6c9d1a713834126c6804d0d30901a610e3401f06484c99308f19a10c3282600804b9938961a0924335238668450ca48519412a0402512b0468d008419a10204c24d8b0488d30891a0124c58244698440d0080026120f4e23d29c4725308d32711834122c66a3f81008a62c11234c2206803f0130877a710c94e2152984219387d02010694e209298408d38800208fe0401f806a3e80d0791a60f83241e86983a0d007b3208f434e1cc682390d00711950f26431e06863b8cd47618f8ea31b1d069c398d04721a00e234c1c064837b190553260926401b8c48220d603203204605804c0801000a06d7a68d864d1acc6a3518d04f3148906281a4684340d00670260cc042195e9e32193c633218c4635184c682718a4473140c034217c6802f01385d0210b8c6415cc98269900391ac0600640600b00901005b6320ac64c130c80208d602803203e0580440802d31685962c0b094115ccb42b19384b32089464010069c1c0d302f02d04e05807809c0b8130557a78a894e14d29829193c513218a06350fc6841b8d002e02704c04c0740840b01004f62d09cc58134cb42619384b3208946400f869c1b0d302d02d04a05807009c0a8130497a789094e11d29823193c4532187a3420d46801601381b02108925a10d2b4212560411a68803410fc6801f0cd43d19a05605a0680981e25383b4a607464f0e469e1c0d04371a006c3350d46681a0c7c2a02706601e0ca4b218a560203270603590bc682170d002d19a8583340ac09c1501302932785034f09c682130d002519a84831f08e4b4112568214ac04065a07c69a0f0d041d1a003833506c6680d01301932783034f05c6820b0d001519a82831f04de9e090d3c111a182125b03d2b40725600d32d81864f02cc820519000931a81063401c69c030d300502d00805800c09c0101300101a0000ff 16 5 13 10 0 6
def p39_15Data : Forest := fun i => decodeNode 10 23 0x14524328a31269438cd266314cba3289586392b0c764f01a4943299240691e98a635014c5633488c0690c18a60c19e410c407dc038f5a501e94a03d003478c038f100a5d8008bae33674c06ce9b101d26203a003472c038e500d9c619e38201c6d8022da3101b34a03640346c8038d8b101b04a03589406ac63ad0a501a062033c040679880cd8c759a4a0332340654650c98cd19200e32001c638668c48cd9866203043345f066cbd0cd17419b2e69405c9880b8b1016f19a2dc3365b5280b60d01681942cc334595298b1a5015d1a02b4935564c6aac80715800e2aa93555003aaa00715400e2a4634544c50a88cd1494a1290629520690a38d094419b28893750cc6ea198ad4300ea8401c508680a018d53f00e27c0354f403a9e80713d19a2766294e803a9c8071391a026e0344d8668998d093219b2640364c86809880d13119a2600344c128094a4d52819aa5002a4a00549380a12701424c9424886529124dd2119ba4232b484054908cd5200152400284806528f80a11f320238040470c848d98d91b19b23604246c06c8db1311a62623234045c0688b0cd1131a122433644806c890d011101a2223344400688801010c19b21604242c06c85a5010749aa0c3354180548300a90501420a028411284800ca50049b9fe3373fc6567f80a8ff0151fc0283f80507e8d00f36261e4c4c3c5880780100f06211de3353bc08477b130ee6261da3403b4680763130eb6261d4c4c3a5880740100e86211ce33539c08473b130e601a9bc0113752986d8d00db19a1b63403640806c8d08d81951b00423600546c3d30d76261ac63535466a6a80d0d500f1aa63735066e6a0c7cd401b1a801e35189869b130d26211a2c4034468468b130d01a01a034033c080678d08ce19519c042338054673130cd7a6198c4232d8806598d4ca19a99403432803c6518dcc919b99231f32406c648078c9626190c4c31d898633130c4626186011305898602508bf4a017e0352fc0225fb130be02017c9422f52805ea530bc0201780342f18985b0d30b662616694c2bd298570c74ad4a6158c4c2a8098552500a918e9520412a406a54b130a80261500402a1280538c74a71a014c342284c804f8d309f1a013e33427c0204f8ca09a1a01323282606844b0d0093020126c4c248c804800d09032111e33523c06847a5308e62611ac4c230680460d008b020116c4c2298984499008701a10e642218068432530851a010834220d298413130814a11009402006844000d4806260fe0401fd2843f25007e1a10fc3401f46843c1900761a60ec3401d86683b00407619a0e26401bcc683799306c6208d69411ad898350ca06a6208d23411a4652348ca06901b0d23291a06503400d86801a0d032819c068339950663270c664218d88631250c6249b8c4c4e18466a308ca4611940c2c43180686300cdc601948c032818006c300d045f1948be32817c06c2f80d05f19a8bc3291786502f00d05e3260b634016c0982d99385a3210b43421686802d01385a0210b4f581658b02c31605762c0acc41154c822a8cd85519a0aa04015406c2ab10c543218a863715066c2a0cd0540210a80361518b029b160526270a2c4c144c9c289908513260a03401400982819384f32109e34213c6802781384f02109ec581398b026bd604c627096c4c12d8b0253104493208923361246682481004901b092c43120c862418dc4819b0903341200842400d84862c08ec581198b022bd3044026088f4e10c6822181384362c084c5810469820bd38404a708094c100682200cd44062c07e34c0fc6801fbd383e4a707c94c0f86821f19043d1a087a0400f403c1e990c3c1a187831f0f00841e00783c62c0763240ed8b01d3138396260726410e469c1ca508384a00706430e06861c0cd43818f870c4e0dd8981b8d38371a086e3400dd2841b25003632186c3430d863e1b3160351a606a3400d529c1a2530340208680400d006a1a00d034008868c580c06b0183d342f4a605e34d0bc66a17b1602e1ac05c3400b9e9a16a5302d4ac0580400b00681625302b18e85604d0ac0821581002b01a8560340ac648151904281a705064309c686138cd42718f84e31b09c69c130d04261a004c34c094c98118100233270443410880801125602162c040c5807c6980fbd381e4a703c94c078c9c0f0d041e19a83cc580746980e8d001d7a703894e0712980e19381c4a703694c06c69c0d81041b02003603506c0680d8c901a32083034e060c860b8d0c1719a82e31f05c6360b8d38161a082c3400586980a8c9014632022624045e9a0819341031a820634040684080d0010026020042041e9e07993c0f32181e63503cc68078d080f1a001e04e03c08407b1900e63201ac5a0318b00625040c32d01864e031e9e05a5380b4a601664f02cc860598d40b62d014c58028cb40519380a320814640029e9e04a538094a601264f024c8604c968084ad01095802069a040d04081a0010335020668042538074a600e64f01c69e038d04071a000e33501c668038c7c0700f00f2590192b0030d64061a080c34001866a030cd00602700c04c018c9e028d3c051a080a34001466a028c7c0592d00895a0112b0021968041a6808341010680020cd40419a00804c010c9e018d3c031a080634000c66a018c7c037a780434f00868601496c014ad002958004cb600993c01320802640004c6a0098d0011a700234c0040b40081600102700204c0040680083fc00 i
def p39_15States := dagTrace p39_15Mask p39_15Stock 9 p39_15Data
def p39_15MoveCert : List (DagMoveRecord 256) := []
def p39_15Moves := dagMoves p39_15MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15Autos : DagMovesOK p39_15Mask p39_15Goal 256 p39_15Moves := dagMovesOfCheck (by decide +kernel)
def p39_15Sample : DagSample := (0x60e01004060900038180f0003c1a0e0403804060007810200687c180101024061e0683c180e1083c062004024040e10880100710824100600004181e00018421e0681c421f010801a01,33)
def p39_15Tags := dagTraceTags p39_15Mask 33 (dagTagBases p39_15Stock 0x2c0551004990560090060091a018401700072242b4f80e400082104e5080100081 0xa002650a20d20d40808440012389100e00000450a050cc012404804a01e98c50a2 33) 9 p39_15Data
def p39_15Check := dagCheckNode p39_15Mask p39_15Goal none (dagKnownCloses p39_15Goal p39_15Cuts) 684 p39_15States p39_15Moves p39_15Links p39_15Sample p39_15Tags
def p39_15RootAt (token : Nat) : Bool :=
  let s := rootState p39_15Stock 9 token
  !dagAllowedRoot p39_15Witnesses s.2.1 || dagLocal p39_15Mask p39_15Goal none (dagKnownCloses p39_15Goal p39_15Cuts) s ||
  dagRef 684 p39_15States p39_15Moves p39_15Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15RootAll_0 : treeBlock 0 64 p39_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15RootAll_64 : treeBlock 64 64 p39_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15RootAll_128 : treeBlock 128 64 p39_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15RootAll_192 : treeBlock 192 64 p39_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15RootAll_m1_0 : treeBlock 0 128 p39_15RootAt = true := @treeBlock_merge 0 64 64 p39_15RootAt p39_15RootAll_0 p39_15RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15RootAll_m1_128 : treeBlock 128 128 p39_15RootAt = true := @treeBlock_merge 128 64 64 p39_15RootAt p39_15RootAll_128 p39_15RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15RootAll_m2_0 : treeBlock 0 256 p39_15RootAt = true := @treeBlock_merge 0 128 128 p39_15RootAt p39_15RootAll_m1_0 p39_15RootAll_m1_128
theorem p39_15RootAll : treeBlock 0 256 p39_15RootAt = true := p39_15RootAll_m2_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_0 : treeBlock 0 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_16 : treeBlock 16 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_32 : treeBlock 32 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_48 : treeBlock 48 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_64 : treeBlock 64 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_80 : treeBlock 80 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_96 : treeBlock 96 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_112 : treeBlock 112 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_128 : treeBlock 128 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_144 : treeBlock 144 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_160 : treeBlock 160 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_176 : treeBlock 176 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_192 : treeBlock 192 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_208 : treeBlock 208 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_224 : treeBlock 224 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_240 : treeBlock 240 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_256 : treeBlock 256 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_272 : treeBlock 272 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_288 : treeBlock 288 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_304 : treeBlock 304 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_320 : treeBlock 320 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_336 : treeBlock 336 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_352 : treeBlock 352 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_368 : treeBlock 368 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_384 : treeBlock 384 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_400 : treeBlock 400 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_416 : treeBlock 416 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_432 : treeBlock 432 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_448 : treeBlock 448 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_464 : treeBlock 464 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_480 : treeBlock 480 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_496 : treeBlock 496 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_512 : treeBlock 512 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_528 : treeBlock 528 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_544 : treeBlock 544 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_560 : treeBlock 560 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_576 : treeBlock 576 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_592 : treeBlock 592 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_608 : treeBlock 608 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_624 : treeBlock 624 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_640 : treeBlock 640 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_656 : treeBlock 656 16 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_672 : treeBlock 672 12 p39_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m1_0 : treeBlock 0 32 p39_15Check = true := @treeBlock_merge 0 16 16 p39_15Check p39_15NodeAll_0 p39_15NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m1_32 : treeBlock 32 32 p39_15Check = true := @treeBlock_merge 32 16 16 p39_15Check p39_15NodeAll_32 p39_15NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m1_64 : treeBlock 64 32 p39_15Check = true := @treeBlock_merge 64 16 16 p39_15Check p39_15NodeAll_64 p39_15NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m1_96 : treeBlock 96 32 p39_15Check = true := @treeBlock_merge 96 16 16 p39_15Check p39_15NodeAll_96 p39_15NodeAll_112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m1_128 : treeBlock 128 32 p39_15Check = true := @treeBlock_merge 128 16 16 p39_15Check p39_15NodeAll_128 p39_15NodeAll_144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m1_160 : treeBlock 160 32 p39_15Check = true := @treeBlock_merge 160 16 16 p39_15Check p39_15NodeAll_160 p39_15NodeAll_176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m1_192 : treeBlock 192 32 p39_15Check = true := @treeBlock_merge 192 16 16 p39_15Check p39_15NodeAll_192 p39_15NodeAll_208
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m1_224 : treeBlock 224 32 p39_15Check = true := @treeBlock_merge 224 16 16 p39_15Check p39_15NodeAll_224 p39_15NodeAll_240
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m1_256 : treeBlock 256 32 p39_15Check = true := @treeBlock_merge 256 16 16 p39_15Check p39_15NodeAll_256 p39_15NodeAll_272
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m1_288 : treeBlock 288 32 p39_15Check = true := @treeBlock_merge 288 16 16 p39_15Check p39_15NodeAll_288 p39_15NodeAll_304
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m1_320 : treeBlock 320 32 p39_15Check = true := @treeBlock_merge 320 16 16 p39_15Check p39_15NodeAll_320 p39_15NodeAll_336
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m1_352 : treeBlock 352 32 p39_15Check = true := @treeBlock_merge 352 16 16 p39_15Check p39_15NodeAll_352 p39_15NodeAll_368
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m1_384 : treeBlock 384 32 p39_15Check = true := @treeBlock_merge 384 16 16 p39_15Check p39_15NodeAll_384 p39_15NodeAll_400
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m1_416 : treeBlock 416 32 p39_15Check = true := @treeBlock_merge 416 16 16 p39_15Check p39_15NodeAll_416 p39_15NodeAll_432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m1_448 : treeBlock 448 32 p39_15Check = true := @treeBlock_merge 448 16 16 p39_15Check p39_15NodeAll_448 p39_15NodeAll_464
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m1_480 : treeBlock 480 32 p39_15Check = true := @treeBlock_merge 480 16 16 p39_15Check p39_15NodeAll_480 p39_15NodeAll_496
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m1_512 : treeBlock 512 32 p39_15Check = true := @treeBlock_merge 512 16 16 p39_15Check p39_15NodeAll_512 p39_15NodeAll_528
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m1_544 : treeBlock 544 32 p39_15Check = true := @treeBlock_merge 544 16 16 p39_15Check p39_15NodeAll_544 p39_15NodeAll_560
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m1_576 : treeBlock 576 32 p39_15Check = true := @treeBlock_merge 576 16 16 p39_15Check p39_15NodeAll_576 p39_15NodeAll_592
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m1_608 : treeBlock 608 32 p39_15Check = true := @treeBlock_merge 608 16 16 p39_15Check p39_15NodeAll_608 p39_15NodeAll_624
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m1_640 : treeBlock 640 32 p39_15Check = true := @treeBlock_merge 640 16 16 p39_15Check p39_15NodeAll_640 p39_15NodeAll_656
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m2_0 : treeBlock 0 64 p39_15Check = true := @treeBlock_merge 0 32 32 p39_15Check p39_15NodeAll_m1_0 p39_15NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m2_64 : treeBlock 64 64 p39_15Check = true := @treeBlock_merge 64 32 32 p39_15Check p39_15NodeAll_m1_64 p39_15NodeAll_m1_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m2_128 : treeBlock 128 64 p39_15Check = true := @treeBlock_merge 128 32 32 p39_15Check p39_15NodeAll_m1_128 p39_15NodeAll_m1_160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m2_192 : treeBlock 192 64 p39_15Check = true := @treeBlock_merge 192 32 32 p39_15Check p39_15NodeAll_m1_192 p39_15NodeAll_m1_224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m2_256 : treeBlock 256 64 p39_15Check = true := @treeBlock_merge 256 32 32 p39_15Check p39_15NodeAll_m1_256 p39_15NodeAll_m1_288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m2_320 : treeBlock 320 64 p39_15Check = true := @treeBlock_merge 320 32 32 p39_15Check p39_15NodeAll_m1_320 p39_15NodeAll_m1_352
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m2_384 : treeBlock 384 64 p39_15Check = true := @treeBlock_merge 384 32 32 p39_15Check p39_15NodeAll_m1_384 p39_15NodeAll_m1_416
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m2_448 : treeBlock 448 64 p39_15Check = true := @treeBlock_merge 448 32 32 p39_15Check p39_15NodeAll_m1_448 p39_15NodeAll_m1_480
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m2_512 : treeBlock 512 64 p39_15Check = true := @treeBlock_merge 512 32 32 p39_15Check p39_15NodeAll_m1_512 p39_15NodeAll_m1_544
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m2_576 : treeBlock 576 64 p39_15Check = true := @treeBlock_merge 576 32 32 p39_15Check p39_15NodeAll_m1_576 p39_15NodeAll_m1_608
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m2_640 : treeBlock 640 44 p39_15Check = true := @treeBlock_merge 640 32 12 p39_15Check p39_15NodeAll_m1_640 p39_15NodeAll_672
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m3_0 : treeBlock 0 128 p39_15Check = true := @treeBlock_merge 0 64 64 p39_15Check p39_15NodeAll_m2_0 p39_15NodeAll_m2_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m3_128 : treeBlock 128 128 p39_15Check = true := @treeBlock_merge 128 64 64 p39_15Check p39_15NodeAll_m2_128 p39_15NodeAll_m2_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m3_256 : treeBlock 256 128 p39_15Check = true := @treeBlock_merge 256 64 64 p39_15Check p39_15NodeAll_m2_256 p39_15NodeAll_m2_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m3_384 : treeBlock 384 128 p39_15Check = true := @treeBlock_merge 384 64 64 p39_15Check p39_15NodeAll_m2_384 p39_15NodeAll_m2_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m3_512 : treeBlock 512 128 p39_15Check = true := @treeBlock_merge 512 64 64 p39_15Check p39_15NodeAll_m2_512 p39_15NodeAll_m2_576
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m4_0 : treeBlock 0 256 p39_15Check = true := @treeBlock_merge 0 128 128 p39_15Check p39_15NodeAll_m3_0 p39_15NodeAll_m3_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m4_256 : treeBlock 256 256 p39_15Check = true := @treeBlock_merge 256 128 128 p39_15Check p39_15NodeAll_m3_256 p39_15NodeAll_m3_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m4_512 : treeBlock 512 172 p39_15Check = true := @treeBlock_merge 512 128 44 p39_15Check p39_15NodeAll_m3_512 p39_15NodeAll_m2_640
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m5_0 : treeBlock 0 512 p39_15Check = true := @treeBlock_merge 0 256 256 p39_15Check p39_15NodeAll_m4_0 p39_15NodeAll_m4_256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15NodeAll_m6_0 : treeBlock 0 684 p39_15Check = true := @treeBlock_merge 0 512 172 p39_15Check p39_15NodeAll_m5_0 p39_15NodeAll_m4_512
theorem p39_15NodeAll : treeBlock 0 684 p39_15Check = true := p39_15NodeAll_m6_0
theorem p39_15Roots : dagCheckRoots p39_15Mask p39_15Goal none (dagKnownCloses p39_15Goal p39_15Cuts) p39_15Witnesses (dagRef 684 p39_15States p39_15Moves p39_15Links 0) p39_15Stock 9 = true := p39_15RootAll
theorem p39_15Known : Known p39_15Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p38_14Lower) p37_11Lower) p35_15Lower) p7_7Lower) p35_13Lower) p39_7Lower) p39_11Lower) p38_13Lower) p7_15Lower) p37_15Lower) p39_14Lower) p38_15Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_15Lower : Lower p39_15Mask p39_15Stock p39_15Goal 10 := by
  apply lowerDag _ _ _ _ p39_15Autos _ _ _ p39_15Known _ p39_15Roots p39_15NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p39_15Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p47_15Mask : Word := 0x3c03cf3cf
abbrev p47_15Goal : Word := targetWord &&& p47_15Mask
def p47_15Stock := projectDAGStock p47_15Mask sBase [0, 1, 2, 3, 5, 6, 7, 8, 9]
def p47_15Fact : Bound := (p47_15Mask,p47_15Stock,11,p47_15Goal)
def p47_15Witnesses := unpackWitnesses p47_15Stock []
def p47_15Cuts : List Bound := [p39_15Fact]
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
theorem p47_15Known : Known p47_15Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p39_15Lower)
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

def exampleCircuit : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.or, [1, 8]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [14, 6]⟩, ⟨.or, [15, 7]⟩, ⟨.and, [16, 13]⟩, ⟨.or, [17, 5]⟩, ⟨.or, [16, 13]⟩, ⟨.or, [7, 10]⟩, ⟨.and, [12, 20]⟩, ⟨.or, [9, 11]⟩, ⟨.or, [22, 18]⟩, ⟨.and, [19, 23]⟩, ⟨.or, [21, 24]⟩], 25⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exactLower (C : PEqualNP.CircuitLowerBounds.Circuit) (hf : PEqualNP.MetaComplexity.Monotone2 C)
    (hr : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7829899986 (6 * i.val + j.val)) C) : 14 ≤ C.size := by
  let raw : List (BitVec 36) := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820]
  let target : BitVec 36 := 0x1d2b2cad2
  have lower : Lower (fullMask 36) (raw.map BitVec.toNat) target.toNat 14 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) prootLower
  have hf2 : PEqualNP.MetaComplexity.FanInTwo C := by
    intro g hg
    have h := hf g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
    exact ⟨by tauto, h.2⟩
  exact promLower raw target 14 _ (by decide +kernel) (by decide +kernel) lower C hf2 hf hr

end PEqualNP.Outside.V_meta_124283__k14

open PEqualNP.Outside.V_meta_124283__k14 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124283__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7829899986 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 7829899986 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨exampleCircuit, ?_, ?_, ?_, ?_⟩, fun C hf _ hr => exactLower C hf hr⟩
  · simp [exampleCircuit, PEqualNP.MetaComplexity.Monotone2]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
