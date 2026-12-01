import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.V_meta_124566__k14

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
def targetWord : Word := 0x4584b55bc

def p11_14Mask : Word := 0x38038e
abbrev p11_14Goal : Word := targetWord &&& p11_14Mask
def p11_14Stock := projectDAGStock p11_14Mask sBase [0, 1, 3, 7, 8, 9]
def p11_14Fact : Bound := (p11_14Mask,p11_14Stock,7,p11_14Goal)
def p11_14Witnesses := unpackWitnesses p11_14Stock []
def p11_14Cuts : List Bound := []
def p11_14Links : DagLinks := dagLookupLinks 0x2e41720b905c82e41720b905c06dc36c1b605b02d43681b40590ac81640b205902c81602af0d706b43581ab0d48aa03500a805402a01500a615302981482a30d1068814219f14f067433629a0cd026052c2931c88a4031e18d146062470e2860c2860c50037e13e09e84f407a03c85e40f017803b09d42e81711b70db42d436623111842bc35b1ac89548a6251126152088c24031d94e446a42f3159098a4441e208b4060001 0x60010c00517c043100e6101cc86518c043101461010c4c51898a30b145f028c00517c0a3000e5f328c00517c07298145e018bcc6958042a00e5e024a603948042880e5e030a003918072d99a4b01cba66928072d99a5d328920396d8d240084701c8c051698c2280e4401cb86696cc7210145a6308603904072c99a59330800213cca2c01a5701cb0c51380d2c49a4d01caec69300a213124f024a7269518a2b01451628a8c5354c960814d4934a6c51480a28b145062a9e633180767c9a4e0349a05130042599a4a32892069200423b1a4693482c51140a223154331d84033064d200143f94076c50740d1f00c3d33438038e18d0d8143b9355466af0079000e9a01c77880ea4d1c99a1901c70c68600a1bc9b363294e04ad4078f80e9701c68c80cd8d191a03131c2a050c1900a0142f94054c50b8ca0981a2d63658c4cacc7508151e02924050ab1014b1e28334220389e500b19a260404a050900711b20226342ac488410104a01f9343c680580f0ec9a9c63636c6a698d0cb15186292ec5058cc4a98c940362606a480d0880e90c411ec84399046b200c63616c6a298d04b13083420e68218d00298e8403d06054080a408140003f 13 5 12 7 0 6
def p11_14Data : Forest := fun i => decodeNode 7 19 0x19456010acc51398a268144301c86060e0ca1999a2d31c5ac60b0cc14c9a266344a05074c94dc9a1a62834050698a0cb15189342e0685c0a0b808173342c650580d0b008166342b268500a0a3151331d260324e4d09014129402203044cd0800f0ec401b26834cd06b1a0c936166522c0785b200a6341468028c7053200994010650218d83b130731d0f880198f0319a069400a080140a0280e0564008c681010024a003934066800e4d4131b0263504c68098a81314826280466208c64101b02035040680807416208164202c82059000b1b0163502c680589809a1013410268004c74081e8102a02052040a0081f80 i
def p11_14States := dagTrace p11_14Mask p11_14Stock 6 p11_14Data
def p11_14MoveCert : List (DagMoveRecord 256) := []
def p11_14Moves := dagMoves p11_14MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_14Autos : DagMovesOK p11_14Mask p11_14Goal 256 p11_14Moves := dagMovesOfCheck (by decide +kernel)
def p11_14Sample : DagSample := (0x2a080480c02130080812070a02028130080c0207048202802,11)
def p11_14Tags := dagTraceTags p11_14Mask 11 (dagTagBases p11_14Stock 0x1044a32a844233289 0x3210313190c52118c 11) 6 p11_14Data
def p11_14Check := dagCheckNode p11_14Mask p11_14Goal none (dagKnownCloses p11_14Goal p11_14Cuts) 101 p11_14States p11_14Moves p11_14Links p11_14Sample p11_14Tags
def p11_14RootAt (token : Nat) : Bool :=
  let s := rootState p11_14Stock 6 token
  !dagAllowedRoot p11_14Witnesses s.2.1 || dagLocal p11_14Mask p11_14Goal none (dagKnownCloses p11_14Goal p11_14Cuts) s ||
  dagRef 101 p11_14States p11_14Moves p11_14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_14RootAll_0 : treeBlock 0 64 p11_14RootAt = true := by decide +kernel
theorem p11_14RootAll : treeBlock 0 64 p11_14RootAt = true := p11_14RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_14NodeAll_0 : treeBlock 0 64 p11_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_14NodeAll_64 : treeBlock 64 37 p11_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_14NodeAll_m1_0 : treeBlock 0 101 p11_14Check = true := @treeBlock_merge 0 64 37 p11_14Check p11_14NodeAll_0 p11_14NodeAll_64
theorem p11_14NodeAll : treeBlock 0 101 p11_14Check = true := p11_14NodeAll_m1_0
theorem p11_14Roots : dagCheckRoots p11_14Mask p11_14Goal none (dagKnownCloses p11_14Goal p11_14Cuts) p11_14Witnesses (dagRef 101 p11_14States p11_14Moves p11_14Links 0) p11_14Stock 6 = true := p11_14RootAll
theorem p11_14Known : Known p11_14Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_14Lower : Lower p11_14Mask p11_14Stock p11_14Goal 7 := by
  apply lowerDag _ _ _ _ p11_14Autos _ _ _ p11_14Known _ p11_14Roots p11_14NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p15_14Mask : Word := 0x38e38e
abbrev p15_14Goal : Word := targetWord &&& p15_14Mask
def p15_14Stock := projectDAGStock p15_14Mask sBase [0, 1, 2, 3, 7, 8, 9]
def p15_14Fact : Bound := (p15_14Mask,p15_14Stock,8,p15_14Goal)
def p15_14Witnesses := unpackWitnesses p15_14Stock []
def p15_14Cuts : List Bound := [p11_14Fact]
def p15_14Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p15_14Data : Forest := fun _ => (0,0)
def p15_14States := dagTrace p15_14Mask p15_14Stock 7 p15_14Data
def p15_14MoveCert : List (DagMoveRecord 256) := []
def p15_14Moves := dagMoves p15_14MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_14Autos : DagMovesOK p15_14Mask p15_14Goal 256 p15_14Moves := dagMovesOfCheck (by decide +kernel)
def p15_14Sample : DagSample := (0,0)
def p15_14Tags : Nat → List DagSignals := fun _ => []
def p15_14Check := dagCheckNode p15_14Mask p15_14Goal none (dagKnownCloses p15_14Goal p15_14Cuts) 0 p15_14States p15_14Moves p15_14Links p15_14Sample p15_14Tags
def p15_14RootAt (token : Nat) : Bool :=
  let s := rootState p15_14Stock 7 token
  !dagAllowedRoot p15_14Witnesses s.2.1 || dagLocal p15_14Mask p15_14Goal none (dagKnownCloses p15_14Goal p15_14Cuts) s ||
  dagRef 0 p15_14States p15_14Moves p15_14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_14RootAll_0 : treeBlock 0 64 p15_14RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_14RootAll_64 : treeBlock 64 64 p15_14RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_14RootAll_m1_0 : treeBlock 0 128 p15_14RootAt = true := @treeBlock_merge 0 64 64 p15_14RootAt p15_14RootAll_0 p15_14RootAll_64
theorem p15_14RootAll : treeBlock 0 128 p15_14RootAt = true := p15_14RootAll_m1_0
theorem p15_14NodeAll : treeBlock 0 0 p15_14Check = true := rfl
theorem p15_14Roots : dagCheckRoots p15_14Mask p15_14Goal none (dagKnownCloses p15_14Goal p15_14Cuts) p15_14Witnesses (dagRef 0 p15_14States p15_14Moves p15_14Links 0) p15_14Stock 7 = true := p15_14RootAll
theorem p15_14Known : Known p15_14Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p11_14Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_14Lower : Lower p15_14Mask p15_14Stock p15_14Goal 8 := by
  apply lowerDag _ _ _ _ p15_14Autos _ _ _ p15_14Known _ p15_14Roots p15_14NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p15_14Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p11_13Mask : Word := 0x34034d
abbrev p11_13Goal : Word := targetWord &&& p11_13Mask
def p11_13Stock := projectDAGStock p11_13Mask sBase [0, 1, 3, 6, 8, 9]
def p11_13Fact : Bound := (p11_13Mask,p11_13Stock,4,p11_13Goal)
def p11_13Witnesses := unpackWitnesses p11_13Stock []
def p11_13Cuts : List Bound := []
def p11_13Links : DagLinks := dagLookupLinks 0x119 0x728033 3 1 10 2 0 2
def p11_13Data : Forest := fun i => decodeNode 1 11 0x328866 i
def p11_13States := dagTrace p11_13Mask p11_13Stock 3 p11_13Data
def p11_13MoveCert : List (DagMoveRecord 256) := []
def p11_13Moves := dagMoves p11_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_13Autos : DagMovesOK p11_13Mask p11_13Goal 256 p11_13Moves := dagMovesOfCheck (by decide +kernel)
def p11_13Sample : DagSample := (0x12080a0082808000081203,5)
def p11_13Tags := dagTraceTags p11_13Mask 5 (dagTagBases p11_13Stock 0x3e0028b 0x22c13222 5) 3 p11_13Data
def p11_13Check := dagCheckNode p11_13Mask p11_13Goal none (dagKnownCloses p11_13Goal p11_13Cuts) 2 p11_13States p11_13Moves p11_13Links p11_13Sample p11_13Tags
def p11_13RootAt (token : Nat) : Bool :=
  let s := rootState p11_13Stock 3 token
  !dagAllowedRoot p11_13Witnesses s.2.1 || dagLocal p11_13Mask p11_13Goal none (dagKnownCloses p11_13Goal p11_13Cuts) s ||
  dagRef 2 p11_13States p11_13Moves p11_13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_13RootAll_0 : treeBlock 0 64 p11_13RootAt = true := by decide +kernel
theorem p11_13RootAll : treeBlock 0 64 p11_13RootAt = true := p11_13RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_13NodeAll_0 : treeBlock 0 2 p11_13Check = true := by decide +kernel
theorem p11_13NodeAll : treeBlock 0 2 p11_13Check = true := p11_13NodeAll_0
theorem p11_13Roots : dagCheckRoots p11_13Mask p11_13Goal none (dagKnownCloses p11_13Goal p11_13Cuts) p11_13Witnesses (dagRef 2 p11_13States p11_13Moves p11_13Links 0) p11_13Stock 3 = true := p11_13RootAll
theorem p11_13Known : Known p11_13Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_13Lower : Lower p11_13Mask p11_13Stock p11_13Goal 4 := by
  apply lowerDag _ _ _ _ p11_13Autos _ _ _ p11_13Known _ p11_13Roots p11_13NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p14_13Mask : Word := 0x34d340
abbrev p14_13Goal : Word := targetWord &&& p14_13Mask
def p14_13Stock := projectDAGStock p14_13Mask sBase [1, 2, 3, 6, 8, 9]
def p14_13Fact : Bound := (p14_13Mask,p14_13Stock,4,p14_13Goal)
def p14_13Witnesses := unpackWitnesses p14_13Stock []
def p14_13Cuts : List Bound := []
def p14_13Links : DagLinks := dagLookupLinks 0x119 0x1e1b 3 1 5 2 0 2
def p14_13Data : Forest := fun i => decodeNode 1 6 0xe76 i
def p14_13States := dagTrace p14_13Mask p14_13Stock 3 p14_13Data
def p14_13MoveCert : List (DagMoveRecord 256) := []
def p14_13Moves := dagMoves p14_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_13Autos : DagMovesOK p14_13Mask p14_13Goal 256 p14_13Moves := dagMovesOfCheck (by decide +kernel)
def p14_13Sample : DagSample := (0x1e0e03030280e078300c08,5)
def p14_13Tags := dagTraceTags p14_13Mask 5 (dagTagBases p14_13Stock 0x15503c1 0x24449249 5) 3 p14_13Data
def p14_13Check := dagCheckNode p14_13Mask p14_13Goal none (dagKnownCloses p14_13Goal p14_13Cuts) 2 p14_13States p14_13Moves p14_13Links p14_13Sample p14_13Tags
def p14_13RootAt (token : Nat) : Bool :=
  let s := rootState p14_13Stock 3 token
  !dagAllowedRoot p14_13Witnesses s.2.1 || dagLocal p14_13Mask p14_13Goal none (dagKnownCloses p14_13Goal p14_13Cuts) s ||
  dagRef 2 p14_13States p14_13Moves p14_13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_13RootAll_0 : treeBlock 0 64 p14_13RootAt = true := by decide +kernel
theorem p14_13RootAll : treeBlock 0 64 p14_13RootAt = true := p14_13RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_13NodeAll_0 : treeBlock 0 2 p14_13Check = true := by decide +kernel
theorem p14_13NodeAll : treeBlock 0 2 p14_13Check = true := p14_13NodeAll_0
theorem p14_13Roots : dagCheckRoots p14_13Mask p14_13Goal none (dagKnownCloses p14_13Goal p14_13Cuts) p14_13Witnesses (dagRef 2 p14_13States p14_13Moves p14_13Links 0) p14_13Stock 3 = true := p14_13RootAll
theorem p14_13Known : Known p14_13Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_13Lower : Lower p14_13Mask p14_13Stock p14_13Goal 4 := by
  apply lowerDag _ _ _ _ p14_13Autos _ _ _ p14_13Known _ p14_13Roots p14_13NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p13_13Mask : Word := 0x34d00d
abbrev p13_13Goal : Word := targetWord &&& p13_13Mask
def p13_13Stock := projectDAGStock p13_13Mask sBase [0, 2, 3, 6, 8, 9]
def p13_13Fact : Bound := (p13_13Mask,p13_13Stock,5,p13_13Goal)
def p13_13Witnesses := unpackWitnesses p13_13Stock []
def p13_13Cuts : List Bound := []
def p13_13Links : DagLinks := dagLookupLinks 0x148b4c1 0xc106142cd083803b 5 2 10 3 0 3
def p13_13Data : Forest := fun i => decodeNode 2 12 0xa2cd10710ec i
def p13_13States := dagTrace p13_13Mask p13_13Stock 4 p13_13Data
def p13_13MoveCert : List (DagMoveRecord 256) := []
def p13_13Moves := dagMoves p13_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_13Autos : DagMovesOK p13_13Mask p13_13Goal 256 p13_13Moves := dagMovesOfCheck (by decide +kernel)
def p13_13Sample : DagSample := (0xa0081e0e07830280e000081e03,6)
def p13_13Tags := dagTraceTags p13_13Mask 6 (dagTagBases p13_13Stock 0x76200723 0x6640a4642 6) 4 p13_13Data
def p13_13Check := dagCheckNode p13_13Mask p13_13Goal none (dagKnownCloses p13_13Goal p13_13Cuts) 4 p13_13States p13_13Moves p13_13Links p13_13Sample p13_13Tags
def p13_13RootAt (token : Nat) : Bool :=
  let s := rootState p13_13Stock 4 token
  !dagAllowedRoot p13_13Witnesses s.2.1 || dagLocal p13_13Mask p13_13Goal none (dagKnownCloses p13_13Goal p13_13Cuts) s ||
  dagRef 4 p13_13States p13_13Moves p13_13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_13RootAll_0 : treeBlock 0 64 p13_13RootAt = true := by decide +kernel
theorem p13_13RootAll : treeBlock 0 64 p13_13RootAt = true := p13_13RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_13NodeAll_0 : treeBlock 0 4 p13_13Check = true := by decide +kernel
theorem p13_13NodeAll : treeBlock 0 4 p13_13Check = true := p13_13NodeAll_0
theorem p13_13Roots : dagCheckRoots p13_13Mask p13_13Goal none (dagKnownCloses p13_13Goal p13_13Cuts) p13_13Witnesses (dagRef 4 p13_13States p13_13Moves p13_13Links 0) p13_13Stock 4 = true := p13_13RootAll
theorem p13_13Known : Known p13_13Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_13Lower : Lower p13_13Mask p13_13Stock p13_13Goal 5 := by
  apply lowerDag _ _ _ _ p13_13Autos _ _ _ p13_13Known _ p13_13Roots p13_13NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p15_13Mask : Word := 0x34d34d
abbrev p15_13Goal : Word := targetWord &&& p15_13Mask
def p15_13Stock := projectDAGStock p15_13Mask sBase [0, 1, 2, 3, 6, 8, 9]
def p15_13Fact : Bound := (p15_13Mask,p15_13Stock,7,p15_13Goal)
def p15_13Witnesses := unpackWitnesses p15_13Stock []
def p15_13Cuts : List Bound := [p11_13Fact, p14_13Fact, p13_13Fact]
def p15_13Links : DagLinks := dagLookupLinks 0x2e85d0ba1742e85d0ba1742e85d0ba1742e0db1b61686d05a0b41646c0d71ac3582b0551a8348a88d019e3386704d198330258ca192320638c43826fc9da347644bcd692a34e69490a1a72e641c17002 0x37010d80438010d00738010e00d33010d80a34010dc0ab5012d80a35034d00d3301ccccd30328c8cd2f034c64d30940bcd02e934a0ca20028ba502d640a8d02b3347c07263409cca2531c780a2d62ab0cda931e9007a201d740719011accd1c01ca98aa63358407693408c07289359ccd5801d999025340680a243408c072264084d0183285c04209357ccd9e33574cd1c0366c079a0126590183285c0a1694c5650149344d931234c44cd100343f104e93635908c6412d900a34224d00832a1cca0631e140a840290c0a02011041fc0077 11 4 12 6 0 5
def p15_13Data : Forest := fun i => decodeNode 6 18 0xd2402a780a1d034700d1b33460cd159344e501234046500f62a30cd8c3342d8a8a340264d483352190073401cd00601c199005340164d4433610cd44334100d8401e1004846400cca030280e53029400a4d0264c08d302334080d02c41064d8164205904164004d08134004ca8132804c78102a040a4102804044107f001dc0 i
def p15_13States := dagTrace p15_13Mask p15_13Stock 6 p15_13Data
def p15_13MoveCert : List (DagMoveRecord 256) := []
def p15_13Moves := dagMoves p15_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_13Autos : DagMovesOK p15_13Mask p15_13Goal 256 p15_13Moves := dagMovesOfCheck (by decide +kernel)
def p15_13Sample : DagSample := (0x12080a8382a0c0a82024080900c240200030120c0300c00020780c28080480c0c0c0783828020000c280e078300c08,21)
def p15_13Tags := dagTraceTags p15_13Mask 21 (dagTagBases p15_13Stock 0x22a2368a6a430420000030c19a602020ce98 0x784a88002281ec497e08a00088a0318202408 21) 6 p15_13Data
def p15_13Check := dagCheckNode p15_13Mask p15_13Goal none (dagKnownCloses p15_13Goal p15_13Cuts) 57 p15_13States p15_13Moves p15_13Links p15_13Sample p15_13Tags
def p15_13RootAt (token : Nat) : Bool :=
  let s := rootState p15_13Stock 6 token
  !dagAllowedRoot p15_13Witnesses s.2.1 || dagLocal p15_13Mask p15_13Goal none (dagKnownCloses p15_13Goal p15_13Cuts) s ||
  dagRef 57 p15_13States p15_13Moves p15_13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_13RootAll_0 : treeBlock 0 64 p15_13RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_13RootAll_64 : treeBlock 64 64 p15_13RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_13RootAll_m1_0 : treeBlock 0 128 p15_13RootAt = true := @treeBlock_merge 0 64 64 p15_13RootAt p15_13RootAll_0 p15_13RootAll_64
theorem p15_13RootAll : treeBlock 0 128 p15_13RootAt = true := p15_13RootAll_m1_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_13NodeAll_0 : treeBlock 0 57 p15_13Check = true := by decide +kernel
theorem p15_13NodeAll : treeBlock 0 57 p15_13Check = true := p15_13NodeAll_0
theorem p15_13Roots : dagCheckRoots p15_13Mask p15_13Goal none (dagKnownCloses p15_13Goal p15_13Cuts) p15_13Witnesses (dagRef 57 p15_13States p15_13Moves p15_13Links 0) p15_13Stock 6 = true := p15_13RootAll
theorem p15_13Known : Known p15_13Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p13_13Lower) p14_13Lower) p11_13Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_13Lower : Lower p15_13Mask p15_13Stock p15_13Goal 7 := by
  apply lowerDag _ _ _ _ p15_13Autos _ _ _ p15_13Known _ p15_13Roots p15_13NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p15_13Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel

def p14_7Mask : Word := 0x1c71c0
abbrev p14_7Goal : Word := targetWord &&& p14_7Mask
def p14_7Stock := projectDAGStock p14_7Mask sBase [1, 2, 3, 6, 7, 8]
def p14_7Fact : Bound := (p14_7Mask,p14_7Stock,7,p14_7Goal)
def p14_7Witnesses := unpackWitnesses p14_7Stock []
def p14_7Cuts : List Bound := []
def p14_7Links : DagLinks := dagLookupLinks 0x5f02f817c0be05f02f817c0bd0de06f01780bc05e02e85721b80db86d45681b30d906c43601b005802bc35c1ae0560ab01580ac05602a85521a71520e885440a10cf0e7053429624a0a4c3241910c882441220900c8023851638a0c38e1830a1821bf11f04f237523989c44de26e0b685b02d23680b28d8c4c416202f8d782ba15b12c89548a244f1249910a8424011d94dc866426690947c43641530890060001 0x2e8085c010c265180042e80e5c01cb80397cca2f0085f628be6397d8a2f18e5e628ba03970042e9945c010b06516cc62db1a5b324b063954cd2c19446010b66615cc72818c5732aa063524046d1944801ca46391c0a2d31a5231cb203914042398e590289402158c72a98e50324b1269558a2ab1a586288c039598a2bb15503199203b28072b31455629a864b0c0a6999a523288a051440421b1a4101ca0c5138cd26008509349e66934ca258084e6289e6693a4d2698e4c6349665128072531449328932690cca208144601c90c691cc7228144263088039158923315453198803b08072198e4333482021098c2080e4094064c50b0cd1f98c326407cc68f4ca0d00e3362854668f18d9d9953a329726508cc64e00eb89406ec50d8cd1a8141901c68650780719b1a273286526ac4c79698ea631c2606ac19012b182f6282e050ba5016c9a223302c068b24d95b1b2a63552c68a18a93b14a66284464a94c64e8151b0292a050900751ca0226344268080ca0f8081e6283a068725009b141b33422050698d8cb131831d2e054580a4a8141493c26c8048ca0880e109421ec84399046b200c63216c54298a44b14083360e66a18cd029928402a06052080a0080e8003f 13 5 12 7 0 6
def p14_7Data : Forest := fun i => decodeNode 7 19 0xca2a808556289cc5130ca23008463307ac68dc0a1b3142c62a54c50a18a53992a73344c65098041349a233344526884c710b1a2032840c507a4d0e31a1a31c34c5458c64b00e9633426c604807094a01131822c6840ca0831b0e32a1c65238ca074a00d6281a668340a069940c6341726a28c7853200962813280224d0449b076360ec6a1d8d03b15076290ec501cc64380e879400cc6818d003194060100cc50140d02ca00433408c6c0d898198e8302a060520c0a01c9e02640046500807014a10164202c82059000b190162a02c52058a0099b013350266804c940815010290205004074081f80 i
def p14_7States := dagTrace p14_7Mask p14_7Stock 6 p14_7Data
def p14_7MoveCert : List (DagMoveRecord 256) := []
def p14_7Moves := dagMoves p14_7MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_7Autos : DagMovesOK p14_7Mask p14_7Goal 256 p14_7Moves := dagMovesOfCheck (by decide +kernel)
def p14_7Sample : DagSample := (0x2408030301a13068380c070a04c2808068301a070a0380c08,11)
def p14_7Tags := dagTraceTags p14_7Mask 11 (dagTagBases p14_7Stock 0x24996441048145455 0x1918cc830c8c6241 11) 6 p14_7Data
def p14_7Check := dagCheckNode p14_7Mask p14_7Goal none (dagKnownCloses p14_7Goal p14_7Cuts) 98 p14_7States p14_7Moves p14_7Links p14_7Sample p14_7Tags
def p14_7RootAt (token : Nat) : Bool :=
  let s := rootState p14_7Stock 6 token
  !dagAllowedRoot p14_7Witnesses s.2.1 || dagLocal p14_7Mask p14_7Goal none (dagKnownCloses p14_7Goal p14_7Cuts) s ||
  dagRef 98 p14_7States p14_7Moves p14_7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_7RootAll_0 : treeBlock 0 64 p14_7RootAt = true := by decide +kernel
theorem p14_7RootAll : treeBlock 0 64 p14_7RootAt = true := p14_7RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_7NodeAll_0 : treeBlock 0 64 p14_7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_7NodeAll_64 : treeBlock 64 34 p14_7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_7NodeAll_m1_0 : treeBlock 0 98 p14_7Check = true := @treeBlock_merge 0 64 34 p14_7Check p14_7NodeAll_0 p14_7NodeAll_64
theorem p14_7NodeAll : treeBlock 0 98 p14_7Check = true := p14_7NodeAll_m1_0
theorem p14_7Roots : dagCheckRoots p14_7Mask p14_7Goal none (dagKnownCloses p14_7Goal p14_7Cuts) p14_7Witnesses (dagRef 98 p14_7States p14_7Moves p14_7Links 0) p14_7Stock 6 = true := p14_7RootAll
theorem p14_7Known : Known p14_7Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_7Lower : Lower p14_7Mask p14_7Stock p14_7Goal 7 := by
  apply lowerDag _ _ _ _ p14_7Autos _ _ _ p14_7Known _ p14_7Roots p14_7NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p15_7Mask : Word := 0x1c71c7
abbrev p15_7Goal : Word := targetWord &&& p15_7Mask
def p15_7Stock := projectDAGStock p15_7Mask sBase [0, 1, 2, 3, 6, 7, 8]
def p15_7Fact : Bound := (p15_7Mask,p15_7Stock,8,p15_7Goal)
def p15_7Witnesses := unpackWitnesses p15_7Stock []
def p15_7Cuts : List Bound := [p14_7Fact]
def p15_7Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p15_7Data : Forest := fun _ => (0,0)
def p15_7States := dagTrace p15_7Mask p15_7Stock 7 p15_7Data
def p15_7MoveCert : List (DagMoveRecord 256) := []
def p15_7Moves := dagMoves p15_7MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_7Autos : DagMovesOK p15_7Mask p15_7Goal 256 p15_7Moves := dagMovesOfCheck (by decide +kernel)
def p15_7Sample : DagSample := (0,0)
def p15_7Tags : Nat → List DagSignals := fun _ => []
def p15_7Check := dagCheckNode p15_7Mask p15_7Goal none (dagKnownCloses p15_7Goal p15_7Cuts) 0 p15_7States p15_7Moves p15_7Links p15_7Sample p15_7Tags
def p15_7RootAt (token : Nat) : Bool :=
  let s := rootState p15_7Stock 7 token
  !dagAllowedRoot p15_7Witnesses s.2.1 || dagLocal p15_7Mask p15_7Goal none (dagKnownCloses p15_7Goal p15_7Cuts) s ||
  dagRef 0 p15_7States p15_7Moves p15_7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_7RootAll_0 : treeBlock 0 64 p15_7RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_7RootAll_64 : treeBlock 64 64 p15_7RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_7RootAll_m1_0 : treeBlock 0 128 p15_7RootAt = true := @treeBlock_merge 0 64 64 p15_7RootAt p15_7RootAll_0 p15_7RootAll_64
theorem p15_7RootAll : treeBlock 0 128 p15_7RootAt = true := p15_7RootAll_m1_0
theorem p15_7NodeAll : treeBlock 0 0 p15_7Check = true := rfl
theorem p15_7Roots : dagCheckRoots p15_7Mask p15_7Goal none (dagKnownCloses p15_7Goal p15_7Cuts) p15_7Witnesses (dagRef 0 p15_7States p15_7Moves p15_7Links 0) p15_7Stock 7 = true := p15_7RootAll
theorem p15_7Known : Known p15_7Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p14_7Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_7Lower : Lower p15_7Mask p15_7Stock p15_7Goal 8 := by
  apply lowerDag _ _ _ _ p15_7Autos _ _ _ p15_7Known _ p15_7Roots p15_7NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p15_7Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p13_7Mask : Word := 0x1c7007
abbrev p13_7Goal : Word := targetWord &&& p13_7Mask
def p13_7Stock := projectDAGStock p13_7Mask sBase [0, 2, 3, 6, 7, 8]
def p13_7Fact : Bound := (p13_7Mask,p13_7Stock,6,p13_7Goal)
def p13_7Witnesses := unpackWitnesses p13_7Stock []
def p13_7Cuts : List Bound := []
def p13_7Links : DagLinks := dagLookupLinks 0x3c78f1e3c78d586cca82e4701 0x18ca2c14381c963958d271446347c48d9017182628366840d0414003f 7 3 11 4 0 4
def p13_7Data : Forest := fun i => decodeNode 3 14 0x1947051f1a4c5131a3c48b201c60714166841a105041f8 i
def p13_7States := dagTrace p13_7Mask p13_7Stock 5 p13_7Data
def p13_7MoveCert : List (DagMoveRecord 256) := []
def p13_7Moves := dagMoves p13_7MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_7Autos : DagMovesOK p13_7Mask p13_7Goal 256 p13_7Moves := dagMovesOfCheck (by decide +kernel)
def p13_7Sample : DagSample := (0x2813008301a130900800130a008000c068381a0c0a0380002,11)
def p13_7Tags := dagTraceTags p13_7Mask 11 (dagTagBases p13_7Stock 0x55d404295010f0a1 0x21130c1a328886251 11) 5 p13_7Data
def p13_7Check := dagCheckNode p13_7Mask p13_7Goal none (dagKnownCloses p13_7Goal p13_7Cuts) 13 p13_7States p13_7Moves p13_7Links p13_7Sample p13_7Tags
def p13_7RootAt (token : Nat) : Bool :=
  let s := rootState p13_7Stock 5 token
  !dagAllowedRoot p13_7Witnesses s.2.1 || dagLocal p13_7Mask p13_7Goal none (dagKnownCloses p13_7Goal p13_7Cuts) s ||
  dagRef 13 p13_7States p13_7Moves p13_7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_7RootAll_0 : treeBlock 0 64 p13_7RootAt = true := by decide +kernel
theorem p13_7RootAll : treeBlock 0 64 p13_7RootAt = true := p13_7RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_7NodeAll_0 : treeBlock 0 13 p13_7Check = true := by decide +kernel
theorem p13_7NodeAll : treeBlock 0 13 p13_7Check = true := p13_7NodeAll_0
theorem p13_7Roots : dagCheckRoots p13_7Mask p13_7Goal none (dagKnownCloses p13_7Goal p13_7Cuts) p13_7Witnesses (dagRef 13 p13_7States p13_7Moves p13_7Links 0) p13_7Stock 5 = true := p13_7RootAll
theorem p13_7Known : Known p13_7Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_7Lower : Lower p13_7Mask p13_7Stock p13_7Goal 6 := by
  apply lowerDag _ _ _ _ p13_7Autos _ _ _ p13_7Known _ p13_7Roots p13_7NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p13_15Mask : Word := 0x3cf00f
abbrev p13_15Goal : Word := targetWord &&& p13_15Mask
def p13_15Stock := projectDAGStock p13_15Mask sBase [0, 2, 3, 6, 7, 8, 9]
def p13_15Fact : Bound := (p13_15Mask,p13_15Stock,7,p13_15Goal)
def p13_15Witnesses := unpackWitnesses p13_15Stock []
def p13_15Cuts : List Bound := [p13_7Fact]
def p13_15Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p13_15Data : Forest := fun _ => (0,0)
def p13_15States := dagTrace p13_15Mask p13_15Stock 6 p13_15Data
def p13_15MoveCert : List (DagMoveRecord 256) := []
def p13_15Moves := dagMoves p13_15MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_15Autos : DagMovesOK p13_15Mask p13_15Goal 256 p13_15Moves := dagMovesOfCheck (by decide +kernel)
def p13_15Sample : DagSample := (0,0)
def p13_15Tags : Nat → List DagSignals := fun _ => []
def p13_15Check := dagCheckNode p13_15Mask p13_15Goal none (dagKnownCloses p13_15Goal p13_15Cuts) 0 p13_15States p13_15Moves p13_15Links p13_15Sample p13_15Tags
def p13_15RootAt (token : Nat) : Bool :=
  let s := rootState p13_15Stock 6 token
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
theorem p13_15Roots : dagCheckRoots p13_15Mask p13_15Goal none (dagKnownCloses p13_15Goal p13_15Cuts) p13_15Witnesses (dagRef 0 p13_15States p13_15Moves p13_15Links 0) p13_15Stock 6 = true := p13_15RootAll
theorem p13_15Known : Known p13_15Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p13_7Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_15Lower : Lower p13_15Mask p13_15Stock p13_15Goal 7 := by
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

def p13_14Mask : Word := 0x38e00e
abbrev p13_14Goal : Word := targetWord &&& p13_14Mask
def p13_14Stock := projectDAGStock p13_14Mask sBase [0, 2, 3, 7, 8, 9]
def p13_14Fact : Bound := (p13_14Mask,p13_14Stock,6,p13_14Goal)
def p13_14Witnesses := unpackWitnesses p13_14Stock []
def p13_14Cuts : List Bound := []
def p13_14Links : DagLinks := dagLookupLinks 0x78f1e3c78e38acd192e8701 0x1007258e381cb669589271446347c50d90171a262436804ca0414003f 7 3 11 4 0 4
def p13_14Data : Forest := fun i => decodeNode 3 14 0x6697124c50f1a2c50b201c687121680594105041f8 i
def p13_14States := dagTrace p13_14Mask p13_14Stock 5 p13_14Data
def p13_14MoveCert : List (DagMoveRecord 256) := []
def p13_14Moves := dagMoves p13_14MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_14Autos : DagMovesOK p13_14Mask p13_14Goal 256 p13_14Moves := dagMovesOfCheck (by decide +kernel)
def p13_14Sample : DagSample := (0x80c2a0e0a04c1e130680c2802078382a130084c280e008081e03,12)
def p13_14Tags := dagTraceTags p13_14Mask 12 (dagTagBases p13_14Stock 0x8814663183184248c3 0x53124488a6541a180a 12) 5 p13_14Data
def p13_14Check := dagCheckNode p13_14Mask p13_14Goal none (dagKnownCloses p13_14Goal p13_14Cuts) 12 p13_14States p13_14Moves p13_14Links p13_14Sample p13_14Tags
def p13_14RootAt (token : Nat) : Bool :=
  let s := rootState p13_14Stock 5 token
  !dagAllowedRoot p13_14Witnesses s.2.1 || dagLocal p13_14Mask p13_14Goal none (dagKnownCloses p13_14Goal p13_14Cuts) s ||
  dagRef 12 p13_14States p13_14Moves p13_14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_14RootAll_0 : treeBlock 0 64 p13_14RootAt = true := by decide +kernel
theorem p13_14RootAll : treeBlock 0 64 p13_14RootAt = true := p13_14RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_14NodeAll_0 : treeBlock 0 12 p13_14Check = true := by decide +kernel
theorem p13_14NodeAll : treeBlock 0 12 p13_14Check = true := p13_14NodeAll_0
theorem p13_14Roots : dagCheckRoots p13_14Mask p13_14Goal none (dagKnownCloses p13_14Goal p13_14Cuts) p13_14Witnesses (dagRef 12 p13_14States p13_14Moves p13_14Links 0) p13_14Stock 5 = true := p13_14RootAll
theorem p13_14Known : Known p13_14Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_14Lower : Lower p13_14Mask p13_14Stock p13_14Goal 6 := by
  apply lowerDag _ _ _ _ p13_14Autos _ _ _ p13_14Known _ p13_14Roots p13_14NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p15_15Mask : Word := 0x3cf3cf
abbrev p15_15Goal : Word := targetWord &&& p15_15Mask
def p15_15Stock := projectDAGStock p15_15Mask sBase [0, 1, 2, 3, 6, 7, 8, 9]
def p15_15Fact : Bound := (p15_15Mask,p15_15Stock,10,p15_15Goal)
def p15_15Witnesses := unpackWitnesses p15_15Stock []
def p15_15Cuts : List Bound := [p15_14Fact, p15_13Fact, p14_7Fact, p15_7Fact, p11_14Fact, p13_15Fact, p14_13Fact, p11_13Fact, p13_7Fact, p13_14Fact, p13_13Fact]
def p15_15Links : DagLinks := dagLookupLinks 0x8e70239c08e70239c08e70239c08e70239c08e70239c08e70239c08e70239c08e70239c08e70239c08e70239c08e70239c08e70239c08e70239c08e70239c08e70239c08e68639818e60239808e60239808e60239808e60239808e60239808e60239808e60239808e60239808e60239808e60239808e60239808e60239808e60239808e60239808e60239808e60239808e60239808e60239618e50639218e40639008e40239008e40239008e40239008e40239008e40239008e40239008e30a38c08e30238c08e28638628e10638028e00238008df8637c18de8637818dd8637418dc8637018db0a36828d98636418d80a35e18d70635c08d68635818d60235618d58235418d50235218d48235208d48235208d48235018d30a34a18d28234818d20234808d20234808d20234808d20234428d08633e28ce8a33818cd0a33408cc8633208cc0632e18cb0632a18ca0632618c98232418c88632018c78631e08c70631c08c68631a08c60631618c58231228c48231018c30a30c08c30230a18c28230a08c28230a08c28230a08c20630618c10630408c10230408c10230218c08230208c08230208c08230208c08230208c08230018bf862fe08bf822fe08bf822fa28be062f428bc0a2f008bc022f008bc022f008bc022f008bc022ec28ba862e628b9062e028b7862da28b6822d818b6022d808b6022d808b6022d618b5062d408b5022d408b4862ce28b3822cc18b3022cc08b2862ca08b18a2c608b1822c608b1062c218b0062c008af0a2bc08ae862b818ad862b418ac862b208ac062ae18ab822ac18aa862a818a9862a608a9822a608a9822a608a9822a608a88a2a018a78629a28a60629618a58229608a50628e38a38228e08a30628a18a28228628a10628218a00627e189f06276389d82276089c8a270189b0a26828998626418990226408980a26008970a25828958625228940625008940224e18930624a18920624428908624018900224008900224008900224008900224008900224008900223e188f8223e088f8223e088f0623c088e0a238088d86236088d82236088d82236088d82236088d82236088d82236088d06232188c82232088c82230188c02230088b8622e088b0622a188a0622618898222418888622208888222018878621e08870621a18868221a08868221818858621418850221218840621008840220e18830620a188206206188106204088086200187f0a1f8287d861f4187c0a1f0087b861ee087b061ec087a0a1e61879821e60879061e21878821de2877821dc18760a1d618748a1d01873861ca28718a1c2286f8a1be086e8a1b6286d061b4086d021b0286b861ac186a861a81869861a41868861a018678619c18668619a08658a19418650219408650219408640a18c28630218a18628218a08628218a08628218a08620618618610618218600617a385e8217a085e06176185d06174085c8616e285b0616a185a8216628598216418580a16008578615c18568615818560215808558615418550215028540215008540214c28520a14808520214808520214808510a142184f8a13c184e0a138084e02138084e02138084e02138084e02136184d06134084c86132084c82130184c0212e184b8212e084b0612a184a8212a084a8212a084a8212a084a8212a084a8212a084a8212a084a8212818498612228488212208488212208488212208488212208488212208488212018480211e18478211e08478211e08478211e08478211c18470211c08470211c08468611a08458a11418450211408450211218440610e18430610a18428210818410a1040841021021840060fe183e0e0f8083e020f8083e020f6183c0e0f0083c020ee183b060ea18398a0e60839820e60839820e60839820e60839820e60839060e40839020e40839020e40839020e40838860e01837860de0837820de0837820de0837820de0837820de0837820dc1836860da0836820da0836060d80835860d41834860d20834820d20834820d20834820d20834820d20834820d20834820d20834820d20834820d20834820ce2833060c828308e0c0182e8e0b6282c0e0aa38290e0a028270a09828250a09028238608c18228608438200a07c281d8e074181c0a06e181a8a06a081a0606428178e05e08160e05238140605008140204c281302046381106040280e8e034380c0a02e180a0e02238061601428048601018040200847ff19ff827fd85ff037fb09fe827f909fe027f68dfd627f489fce27f20dfc427f009fbe17ee89fb627ec0dfae17eb81fae07e991fa037e611f9237e30df8637df15f7637dc89f6c37d819f5e17d60df5617d505f4e37d191f4417cf11f3637cb91f2837c811f1a37c399f0647c089ef857bd85ef037ba8dee627b699ece67b191ec227af89ebc17ad8deb417ab11ea827a909e9c47a609e9237a389e86479f91e7c179d11e72179b89e6a27990de5e379689e56279391e4a27910de3c478d8de32278999e24178711e18278411e0e178305e08278109e04078009dfe177f05df8277d85df4177d01df4077b8ddea27790dde2177805ddc277609dd6177489dce277305dc8277185dc2277005dbe176f05db6376c0ddac276911d9e376689d94376485d92076481d8c376301d8c076285d8817608dd7a475d89d72275a91d6437578dd56475489d52075481d52075405d50075401d50075401d4c275209d48075185d44174f8dd38374c8dd2c374911d1e37460dd1237430dd0637400dcfa373c91cec373911cde373591cd417338dcca273091cbc372e85cba072e05cb6172d05cac47298dca417278dc98372411c8c27218dc7c571c19c6a371989c5c571685c5817148dc4c37118dc40370f09c36370c89c2c37098dc1c570609c1617040dc0a370189bfa66fc91bee26fa89be816f88dbda46f399bcc16f111bc026ee8dbb816ed09bae36eb05ba826e88dba016e595b9226e405b8846e011b7e16dd15b7216d999b6606d791b5266d389b4c16d019b3a36ce05b3426cc09b2c26cb01b2c06ca09b2236c691b1816c585b1226c405b0e16c20db0426c009afc26be09af616bc0daea36b90dadc46b419aca36b10dabc46ac19aaa36a90da9e36a689a9246a389a8836a201a8616a00da7e169f05a76369d05a72169c05a6c269b01a66369981a6416978da5e069781a5c169701a5a169589a54169485a50169385a4c169285a44368f11a34468c85a2e268991a2416878da1c16858da14168409a0a368205a061681059fc467d8d9f0367a8d9e43678099da3674919ce2672899c62670899c0166f099b8266d099b0266b099a826688d99e26670599826648d99016628d98816608d980165f09978265c8d96e265a0d96236559995036530994826510993e364d91932264b0d92a16490d91e36460d912364389906463f918f2663b0d8e446378d8da2633998ca2630918ba462c158a846262189426238d88646200d87c261e09874261b8d86c16198d86606190585e36160d85236138984e06138184c16118d846061181844160f11834460c85830160b8582c16098d82416078d8183604118084602018061600898020600057fc25fe857f815fd857f415fc857f015fb097ea15f8917da45f5897ce45f1917c415ef8d7ba25ec157aa35e90d79865e58579225e48179015e38578645e08977e25de8977625dc8976e25da8976625d88975e25d60d75235d38974a25d18974225cf8973a25cd8973225cb8972a25c98971e45c59171225c40570c25c28570625c08970015bf096fc05be856f435bb8d6ea25b90d6de35b6896d245b30d6ca15b10d6be35ae0d6ae55aa0d6a425a71169825a50969215a389688359f95678359c8d66c359a0966235970d65635939164a259189642258f89636458c0d62a35890d62215870d61635840d60a3580915fc357d8d5f0357a8d5e43578855dc35758d5cc5572095c0456e8d5b2456b0d5a065661159615639158a25610d57c455d8d572255c05570055b8556c155a8556245570d55635540d548454f95534554b8d524554619514254311506353f154f4453b8d4e83537954da2534914ca4530914c0152f094b4452b8d4aa25281549c25260949425238d48a25210d47e351d1546c45198d45e45160d454251311444451085440150d95430350a8d42245078941a25058941415038d40c15018d40224fe153ec64f98d3e034f68d3d244f4053ce14f0993c204ee913ae64ea893a814e88d39e24e68939624e40d38c24e20938424de9537814dc8d36c34d98d35c54d58d35224d19933a64cc9132e24ca8932814c81131464c31130a14c0912fe24bd912f414bc852ee24bb052e634b80d2da34b6052ce54b20d2c614b00d2be14ae892b624ac892b204ac812aa44a79929834a41128844a08d278549c8d26664990525e34970525a14949124e24938124a24910d23c448d8d230348a1122044851920864808d1fc347d8d1e68477911d834748d1ce2472891c62470891be246e891b2446b0d1a634688919c34658d18e446305188246185182246005180046001180046001180045f8517a245e8117a045e81178145c8d170145c01170045b09168245a0116234588116204580515e14578115c14568515a04560514e54511514214500513c244e85138144e01136144d81132244a15126144905122144599102a43c250e844369d0ce6431150b4842a9509a84241507ab41b9905c94141903ca40d1102674071501634040d00c240094ff093f820fdc23f510fcc43eea4fa0d3e594f8a63df98f7453db10f6253d424f4463cc28f2083c594f0a63bda8eea63b6a0ebee3ab24e9a93a2a0e7a8397b8e56439390e48338e9ce28938810e0e93801cdf0837a10dd8837410dc2736ca0dac336910d9e336498d8663600cd7c235c94d6853588cd52835214d42334d1cd2e334a0cd1693440ccfe933e88cf05337a4cda233224cb4a32b10ca4432520c8c431f9cc7a231b98c6a231a04c64231808c5e131498c4e23101cc3083089cc18530220bf882fc10be272f614bce52ef24bb062e630b7ed2da2cb5882cf38b28a2c620b0e52bd34adad2b414aca32ae24ab042a89ca9092a194a76829a98a5892929ca32c28824a14627fac9f64279249de32760c9c8826d289ae3269909a222651c984825f1096c82591095862548c944724e18930424a109204247089106241948fa623b1c8e06233a48bc922c948a2822598888721bb4854d2121883e520a2c81c6203207f8a1fc107de91f60c7d231f30c7c441f0087b271e82478ab1e01477651db9076641d79075c11d39c74641cf9073451c92071481c19c6f681bb146dc81b39c6c261ad986a491a4a4686619d246686195a4648718e2062a71881460e917fa05f6417a1c5de5175145c4816a3859a71622457c615b9c55e815498538d14830506d13b344dc8130384aca12720492511f2c472511b0c452d10f2c42e7105b040870fda43ee40f81c3d840f5083c860f1083c210ef883ba20ee0439330e30c38820e18437a60dd8834f40cdb030f40bb442cef0ad3428b509bb8258b090ac2309083c41f0f074bc1af20624c1652051bc12ec046a80f720363c0c2b0284407d2015cc038f000ec0001 0xdf031cdf0328dec328dee328dec628dea334dc6328d9c028d84634d82636d6201dd6001cd80336d7e31edba31cda801cdb831cdc6340d9a010dc0328d9201cda831cda8334d90010da0340d8e010d9c340d9a010d9e040d9a028de8040de8640d7c63cde8640d5e328de6028da401cda431cdaa63cda4334d96010de4028dde628d76028da001cdc631cd9c01cdc6328d9e010da031cd9c328d9e010d5601cdba334dc6940dc6940da0034da8034d9a028dba328da8028dc6640d9a01cda4028da201cda0028dc6334dc6628d9e01cdc6640dd4640de231cdae640db8328db8328dc0628de031cdde934dde940ddc634dd831cdd631cddcc40dda934dd8940dd6934dd4634dd031cdd4940dd2935dca335dcc340dd0935dce335dae340dca634dcc31cdae940d7093cdc0328dbe340dca640dc831cdc2940dbe640dc6334d9c034dc6640dc6c40d9a034dc6934d98028dc6c40dbc31cd5c01cdbc328dc0628dae640dbc334dae640dc0634dbe640dbe940dc031cd5e01cd9601cd9601cdc0328d5e028d96028d8c01cdbc334dbc934dae340dc0328dc463cdc0334dc0334d5e034dbe328dc231cd96034d8a028d94028dbc934dbe340dc0334dc0c40dbe634dbe935dbc328d5c028dbc334d5c034dbc934dbcc40dba334d92034dba328d92028dba634d9001cd8e01cd92634d9001cd8e01cd8e034dbac40dbac40dba940dba934d90028d8e028dbac40db831cdb663cdb4634db2328db233cdac01cdb0334dae334db0340db031cdae31cd8c010dae340dae635dae940d5a028dac028dacc40d8a01cd8a010d8c010d8c040d8a01cd5a01cd92034d9c940d9c940da0334da8334d9a028d92028da8328da8634d9001cda0640d8e01cd9c640d9a01cd9e340d9a328daa334da4328da4634daa33cd9601cda0328d9c034d9c628d9e01cd9c640da0c40d8e034da0c40da8c40da0940da8c40da8940da8934d90028da0940d8e028da8c40d9a034d9e640d9a628da4934da633cda4934da263cd96028da0934d9e034da0940d8c040d9e635d8c640d96034d94040d8a028d94940d9c640d9cc40d9a034d9c934d98028d9cc40d9ac40d98634d98940d9a934d98935d96028d8a040d96034d96034d94028d96c40d8a934d94034d8e034d92c40d92c40d92940d92934d90028d8e028d92c40d8ec40d90934d90935d90c40d8e934d8a01cd8c034d8c01cd8c340d8a028d8ac40d84640d8801cd74c40d86934d7a940d72934d84634d8001cd84934d82936d62029d60034d80936d7e329d6e040d6e340d7c33cd6e340d5e628d7a01cd7801cd76934d76940d74634d7201cd5e028d7063cd6e328d6c33cd6a628d68340d6633cd6433cd5c028d5e628d5c034d5e634d5a940d62940d60028d5ac40d5a040d5c034d5ac40d5c934d5e328d5e034d5a940d5c934d5e334d5ec40d5a940d5c934d5cc40d5a934d5a028d5a935d5ac40d5ac40d58028d58040d56040d5401cd52340d52328c966349fc034c58634cac640ac0040cd0640b98334af2040910028d4894ccce334af0034cac634ac0034d48c4cccc328aee028b96328d4c03490e028d5064cc34628d4e34cd5064090c01cc34640b5c31cd4e640d4a028d4cf4cd4a04cc946409f8040ca2634a24040ca0640cca636c54634aec036b2c64092a040cc4640ae6040cae634d48340ac2034a16034cc4634ae6034a20034c946349f8034a1e028c926349f6034cc8636aea0369f4034c2c634bd83289a2034cc632aae802a990028ca0634b2c63492a034b2264cc9e328a1c028a16028cc4628ae6028d34c4ccc4634b8031cd32c4ccc4634ab001cb1634cb9c31ca4a01cd28c4cae6634a4801cd26c4cae6634ab031cd24c41ab0336b02041a5e011a3a010afc04ca5401ca166349c8634d46940a12628d44328d42028d40942d3e940a0c642d3c029d3a02896801dd38f48d16c4c96401caf8f4c96664096201cd36c48af404cc9c640a02040c9a634a00034c9a628a00028c6c640c9a634b6a31c9bc640a00634ce6c40c70634ce4c409c0634d34634b94328d28034c986289fe028c966289fc0289fa028c946289f8028c926289f6028d3262ad2602a9f402890a01cd34940d32640b9231cd24028ce064cb9031cd22028d34f4ccae64cd2e340b7a31cd32f4cd2c340aaa01cc98640c92634b6831cc5664cc94634b6631cc96642c54640bfe335bc831db6431cc90628d30328b6231cc3864cb5e31cc2c628bd83349a2028bfec40c4064cc2c634b1e34cd2a334bc631cd14028cde64cd2e328d200289ea01c9e801cd2c31ed1e01e99001cd2e634cdc34cd2c334d1c01c90801cbfec40bbe634d2a340ba031cbd8634d2a328d0e028d28940d26640d24328b8e01ccda64cd22328b8c01cd28f4cac264cd20040a4201cd26f4caaa31cd1e040d24f4cd22c40a9a34caaa334d1c040a38010d20634cd834cd1e334d1c01c9fe6409f6634d169359fa6369f4634af804196001d9f86349fc642bfc03595e01dd1a94cd1204cd18028d16f4cd10040af8f4cbfcc409a2634af604cd0e03495c01cd14c41d1263dd106299ea3429e832a990328bfcc40952634d0e04094601cc8a6349e0034c886289de028d0c028c88636b4e341bc431dd0c328d0a93d9de636b4c04195a01dd08634cfc034c866289d8028d0662ac84628cfa02a9d6028cb6628ace028d08940d06640cf8028d08c40cb6640d06c40cb4948cb6640aa201cc86636c84634c30341bc231dc80640d04940c7c628d02328d00028bbc31cc30c4cbc064cc2a6289a0028cfe328bd631ccf6028c30c42c2a642baa31ccfe340b9a31ccfe328cf4028ad4c48cfc940cfa640cf8328cfcc40ace640cfac40ace640aa231ccf8c42aa2342cf6035a5c011cf6328cf4028bd401ccf4040a5201ccf293dcf09359d86369d6634c2e04195801dcf0c40cee9409d0628cec328cea028c2ec4c95664cc2ec429a0642ce802a94c01cce80409c8028ce6634ce4034c706289c0028c746409c4040c726349c2034c706349c0034b7831ca4001cce2934c6e6409be040c686349b6034ce2c4cc6c6289bc028a9e01ca9e31cc6a6289b8028c686289b60289b401cc666289b2028c646289b0028a9c01cc2662899c028a9c31ccb231cac601cc5a628c58628c56628ce062ac54628cda02acae628cde340ac2028cac628ac0028ce0c40cae634cdc340a9a01cce0c4ccac634a9801cc40628b2234cb2034cbe231ca9601cc3c31ccde629cdc31ecd801eca831cabc01ccde94cca631caba01ccdc941ca8342ca632aa94010b22c4cc3a31cbe231ca6801ccdac40ac2634a9a31ccd8040cdac4cac0634a9831ca9631cb0004ca6801ccd8941abc336aba32aa94010cd6634902034900034cd434c8fc0288ec034cd201c8ea01c8e8028ccac4cb86334ab8040ccaf4ccacc40ab6034cacf4ccd0c40b8434ccd0f4ccc4c40b82334cd0f4ccaec4ccce340b7a334caec4ccacc40ccc340cc8c40cca940ab404ccc4f4ccae940c0c34ccc8f4ccc4c40ab2034cc8f4ccc6340aaa034cc2c4ccc4934b80328cc0c4ccc4934ab0028cc2c40cc0940b7e328aae034cb094cb7c328aac034cc2f4ccae94ccbe340b7a328cc0f4ccbc340aaa028cbe934caa64ccbc634aa8028aa6034cbac40cb8940aa4034cbac40cb6940cb8c40cb6940cb4648aa2028be4334bd0328aa0034b78328a9e028a9c028cb2334cb0c40cae934caa340a9a028cb0c4ccac934a98028ca8334cae94ccac940ca6340bce34cbe2328a96028caa941ca8642ca662aa9401cbce64ca92028ca2c4cc94c40b72334c96c42c54c40bc8335b64334bfa329c58c42ca2c41c54c40ca463dbcc341bf6329bccc4cb2cc40bca334c94f4cca2940c9cc42c6e942ca0941c54940b2c341c94c40ca0c40b2cc40b2e94cc9e340c9cf4cc9ac40c6c934c9cc40c6a934b6e334c6ef4cc68c40b6c340c9cf4cc9ac40c6c940c9a934b6a328c76c40c70934c98940c92934b68328c5694cc94934b66328c96942c54940bfa335bc8329b64328c98c40c96934c94940c92c42c2c335bbe329c90634b62334c8e31cc3894cb5e328bfac40c4094cc2c934bee34cc8c334bc6328bfac40bbe934c8c340ba0328c8ac40c64934c8ac40c88934c66934c88936b48341bc4329c86936c84934c28341bc2329c86936c84934c8263dc80635bc0341c2a329c80940c7e640c7c634c7a31cc7801cc28c4cbc094cc28c42c2a942baa328bbc328c76940c70934c74c4cc72c40b60340c70c40c6ec40c6c940c6ef4cc68c40c6a934c66934c6a941c6c935c62631b44341b4a335c6ac4cc68934c66934c64942c60631b46335c26329c62c4cc60c40c5e640c5c31cc58934c56935c54934c38629b2e341c40335c5a940c58942c56941c54940c4a63db30341bf6335c52640c50634c4e31cc4c01cc4ac41c48636c46634c3e341c4431dc4231cc36c48c3894cc3c334c40941bf6935c3e63dc3c342b1a340c3a32ab2ec4cbf6c40c3a340c38940c38c4cb5e334c38c4cc36948c34940b5c328b32940b08328b3094cb2c934b04328bee941b1c642b1a640b1862ab2a64cbbc334c32948b2a34cb2a94c9a4034c2c640bba3289a2040c2a6349a0034c30634c2e034c2663499c034c24634bb834cc20328be0340bb4334a90040bb034cbde334a8e034bdc334bb2328a8c034c2cf4cc24940c18340ba8328c24c4cc2cc40bfa940be834cbec340bae334c26c40b48934bac340c2ac42c28942baa334c26c40b44934b4034cb3e334c24c41bf6936c2263dc20342ba6340bea336bb6c4cc1e31cc1c01cbb693cc1a32899a028bb864cc18334998034bb094ca8a034be8c41c1a942ba6940c18936c1663497a040c14640c0c34ca8804c996040c14c4cc0a340a86040994028992034c08336a8403699003498c04098a034988028c06328a82028c14935c0432aa8002ac02328c14f4cc00334a7e034a7c028a7a034c1294c978034a78034986028984034c1001c982034c0e028c0cf4cc0ac4cc00c40c0cf4cc08c4cc04634a74040c0ac40c0494cc08940a72034c06934c06934a70034c04c41c02942c00936a6e028a6c034bfe634ba4328bfc0348e6028bd8628bf8334972034bf6628b2264cbf4328bf2640ba2334970040bf06348e40348e2028bfa940bbe934bf8340ba0334b2e94cbf6940bf4340bf2c4cbf0c40b9e340b2e94cbee340b06328bba634bec34096e040bb864cbea334bb894cbe833496c034becc4cbeac40ba8640be8634bda34cb9c328be6340b9a328be6334a6a034be2328a680288e0028bdc34cb9c334be4340b9a334b1434cbe2340bdcf4cb1494cbe0340a66040bde334a64034be0c4cbdec40bdc934bda334a620348de01cbdaf4cb1464cbc8640ba433495e040bcc634b1294cbca33496a034966028b0a34cb9c328a5e028964028b12f4c962028b9c328a54028a5e328afa04ca54028b1234c960034bc8634ba434095e034bbe628bd8340952028b12f4cba4c40b2264cbd8634bc632895c028ba4c40ba0328946028bc463495a034bc2634958034bc0628956028bd6340b9a328a5c028bd632abaa328bd402a94c028b9a328a52028a5c328bd4040a52028954034bbe634bd2340952034bb234cb9c334a5e034bd0340b9a334a5c034bce340b14328a32028bb2f4ca26028bc8f4cbcc640bca340b9e334bc4c40b4a634b3c34cb3a334bc8c40b2e64cbbe634b0634cbc6340ba0334bc4c40b46634bac340bc2c42bc0642baa334bbc32abbec40b2e934ba834cbbcc40b2a334b1294cba4940bb864cbba640bae334950034bac34094e040bb4336baa334a5a03694c034bbac4cbb8634ba834094a040bb8c41bb693ebb032aba6328a5802abb4c4cbb2934bb0334a56040baec42bacc41baac40b9e942b3c936ba8342b40336ba6334b1294c948034ba4940ba0334946034ba2c4cb12934b9e340944040ba0c40b9e94cb06934b9c334a54034b9a334a52034b14328a2a028b9cc4cb9ac40b14334b72334b86336b64334a50036b70334b98c40b8434ca4e04cb98f4cb82334a4c034b98f4cb7a334a42034b96f4cb5c328a4a028b94c4cb80328a48028b76328b92c41b80636b7631da3a01cb8ec41a4a642a48636a3a01cb6e334b6c340b6a328b68328b94935b9232ab8e02ab66328b9032ab64328b8c02ab94f4cb7a328a42028b92f4cb90c40b7a634a3801cb8ef4cb8cc40a42634a3801cb60340b78328a40028b76334b8ac4cb52328b74328b5a328b58328b56328b88328b7431cb7431ca3601ca3601cb84f4cb86c4cb7e934a3e040b84f4cb82c4cb7ac40b5c930b78934a3c034b7ec41b80936b76329a3a028b7ef4cb7cc40b7a934a38028b78940b76c4cb52930b74334b74328a36028b72c42b6cc41b64c40b6e936b70335b6ec41b6a936b5a329b6ef4cb6cc40b6a940b68c42b66935b64934b6263db5e629b58341b6094cb5ec40b5c930b58934b5a940b58941b56935b5463db5031eb52930b50334b4a628942028b4a640b3a31c94264093201cb4e634b4c034b4662893e028b4ec40b46640b4cc4093e640b4462893c028b4231c93a01cb48940b44934b3c334b4a940b46934b40340b4a940b3a328b48c40b46940b44c40b42334b40334938034b3e328936028b40c4cb3e934b3c334934034b3a328932028b3cf4cb3a940b12328af8034b10328b38034b3664cb28340b0e31c8dc01cb38f4cb34340b26040b0c01cb3262892e028b30628b36628b2434092c028b2e628b22340b2c62892a0288da01cb340288d801c8d6010b16328b0a31cb02028b20340b1431ca3201cb32640b0831cb2e64cb1e340b0631cb3064cb2c634b0431cb32c40b1c334b2e941b30935b1a334b2a31eb2ec4cb2c940b18340b2a34cb2264cb1e328af6028b2464cb28328b26028b2463cb1c31c92601cb22941b2463eb2031eb1a31cb0001eb22c4cb1831c92401cb2034cafe01cb1e941b1c342b1a340b1832ab16328afc028b1431ca2a01c8d4010b16f4cb1434cb1093cb08328922028b12c41b1093eb0a32aafa02a920028b12f4cb0632891e028b12f4cb0432891c028b10f4cb0e328b0c028b0af4ca2601cb08c42b06941b04935b02328afc028afa01ca3231cb00040a2a01cb02f4ca3234cafe040a26010b0034cafe01cafcf4ca2a34cafaf4ca2601c92e64092201caf8c4192c636af402a92001caf8f4caf604091e01caf8f4c92a63491c01caf694192634292432aaf4f4caecc4cab8340a50034aecf4cac0c40ab6334ac0f4caf2c40a4e04caf2f4cae6c40a4c034af2f4cac2c4caf0040a42034ac2c4cac0c40aee040aeac40aec940ab434cae6f4cac2940a8804caeaf4cae6c40ab2334aeaf4caaa334ae8040a4a028ae4c4cae6934a48028ae2c4cae6934ab0328ae0c41ab0636a34041a5e01da3a01ca2c04ca54028ae4c40ae2940ae0334a46028ac494cade334a44028ae4f4cac294cadc040a42028ae2f4caaa328ada040ae0f4cadec40a9a64caaa634ad8040a3801cadc934abe64cada634ad8028ad6334ad2c40ad0940ad4648acc334ad2c40ace940ad0c40ace940aa2328accc42aa2642aca035a5c01daca334ac8034a60028ac8040a52028a40028a9e328a9c328ac6034ac4c40ac2934a9a328abe040ac4c4cac0934a98328ac294cac0940aba040a96328a3004ca68028abe941abc636aba62aa9401cab4f4cab8c4cab6c40aae934a3e040ab4f4cab2c4caaac40a9a934a7404caa6940a9e934a3c034aaec41ab0936a8c041a5e029a3a028aaef4caacc40a9a94caaa934aa8040a38028aa6940a9c934aa4c42aa2942aa0035a5c029a9e940a9c934a70040a9a941a98935a32041a96035a94034a8cf4ca3294ca92040a26028a90340a66040a5a034a8e334a5804ca64034a90c4ca8ec40a8c934a56040a8a034a5894ca8a034a88f4ca86c4ca7ec4097a630a88f4ca84c4ca80634a74040a86c40a8094ca84940a72034a82934a82934a70034a80c41a7e936a7c629a6e028a7ac40978930a78634a76634a6c034a74c42a72942a70935a6e934a6c629a6204ca54034a6a040a52034a2a04ca68040a66c4ca64c40a62934a62f4ca2a94ca5e334a2804ca54034a5c334a60040a52034a5ec4ca5cc40a32334a5604ca26034a5ac4ca28934a58334a56040a54c4ca52c40a2a334a4ef4ca50c4ca46934a3e040a4ef4ca4cc4ca42c40a40934a3c034a46c41a4a942a48936a3a028a46f4ca44c40a42934a38028a40940a36028a3ec41a3c941a3a940a38936a36029a34334a2c034a28028a32328a30040a2a028a34f4ca3264ca2e040a2601ca3064ca2e028a2cf4ca2a64ca28f4ca260289f8c409fcc4295e035974029a24c4092ac4093094c96a0349f8f4ca20c40a02c42a24c419f4c409be94292a041a16c42a20c419f4c40a2263d9a4041966029a20f4c9f8c40a1e0409a4f4c92ac40a1c040a02f4ca00c409bc9349dcc4c9bac40a1a64ca1801ca169349c8934a169429fa9419f4940a0c63d92c041966035a14640a12634a1031ca0e01ca0cc42a0a642a08640968035a0601da0401c9aef489eec4c964028930f4c966940962028918c4891a04ca02c409b89349bef4c9b6c40a02f4ca00c409960409bc940a009349c6c409c09349fe9409f69349fa9369f49349ee6359300419600299f89349fc94297403595e0299fec409fc9349ea0349faf4c9f89409e80409f6c429f4c409a20359900349520299f264c9e604c9f001c9eef4c9e4040930f4c974c409a293492804c9e203495c0289ecc419ea6429e862a9906289e633d9e4329974c409529349e20409460289e0c409b09349e0c409de9349b29349de9369dc63d94004195a0299d89369d69349da63d9d463599e0419580299d89369d69349560419a00299d4c409d26409d06349ce31c9cc01c99ec4c95694c99ec429a094294c0289ca01e9ca0409c89349c69409c09349c4c4c9c2c4c9c0c4098c04c9bec409bc94098a0409bef4c9b6c409b89349b29349b89419bc9359ba63d93c0419420359b8c4c9b69349b40349b29349b094293e03599c0299acc409acf4c9ae9489acf4c9aa0409a8f4c9a604c9a2f4c9a4c4099804094a0289a2c4093094c97494096c04c96e04095003499cc4094093494e0409a0c4299e94294c03491401e99cc4093c93493804c93603496cc4199a942998936992c42996c41990c4098293598a63698ac4c996c4098893499494299293699093498464198e33d97c33598c64098ac41988936986629984934986934984c4198293698033d97e31d97cc4c97a63097893097663493094c966934948034974940952934972040946034970c4c93093494404096ec4c94a64096c63495ef4c960c4096a04094403495ac4094263493404c932034960c4196893d966636964042920040962036960f4c95ec4095263491e04c95c04094603495ac4093e63494e040958c4295664294c034954c4c952c4094a04c950c4294ec4194cc4094494293493692093494a342938336948c4c946c4094494c91e93494094093c93493403494294093e934938040942940932028940c4093e94093cc4093a034938c4c936934934f4c93294092e940922028930c4192c93692002891a01e930f4c92804091e028930f4c92a93491c02892ec4092603492cf4c92a94092404092894192664292462a922c42920c4091e94191c93591af4c91894891204c916040914c4c912934912f4c91034090ef4c90c34c90a34090a6298da04190802990834090634c904034900c4c9026309009358e20418e40358fe3248fc9308fa6248f86308f63188f66288f434c8f23408f03348ee0108e2c418ec93e8e002a8ea01e8d20128e80348e63408e4c4c8e26348e00348de0408da3408d83408dc3288da9418d863e8d60368d401e8d00128d40408d20348d00408b0c588b2c4c6e464054233438e0402a60348cec4e8aac4c7286426e26405a43355403345e432943804238c0402a40348ccf4e8b0f4d8aaf4c8cac417266366e06345a234d5de3294360368aec4c53e33438a0402a20345a2c588a8c4c4a29586de6405a03343880402a00348caf4c8c8c4072465853a34c43405829e04c8c92588a6c4c7226405383344320408c92588a4c588c664c7206408c434c53633443004029c0348a4f588c2f4c71e6348c034c42e0348bf2588bc94c8ba6588b86348b63585343288b403429a0288b2f5889ec408b09406dc64c38604c85ac428aec41894c407949428ac9418aa94071c64e6da64c8a834142c04e38404c8a6f588a494074265871a64c62a35842a04c8a2f4e89ef4d894f4c8a0c4171863665634d59e32942803638203489f25889cf4c89a64c6d863489834c380034896f4e894f4c8926407166366bc63489034188e34058e32942603634e03488cf4c88a64c6d663488834c657258886f4c49295888464c6d463488234c37e03485b258858c4c7909346d264037c04088094053232886c0347ac94053032886a03452e32887603484cf5887e94087c63452c328874034880c4e846c4d840c4c87e93587a62a49434d59e34187202a374028838f4d87c94287a64248634d87832959c31d52431c87002859a3288600344a325859e94c59832885e03487863446635859632886e034810f4d87694e87494287264287032845004d86e02959401d52201c86cc43802c4186ac3f86894386693f86493d86293737463686004344204185e03785c02b2dc01d85ac4c78a9346d0640520334364040794f58792c406ce64c51e34036204c29804085b258858c4c73e64c6cc64062634c36004079094c85694085463451c3288520347aaf4c7a894085063484e03484a94c84294083063451a32880403484cc418469428409408386364a234d59232951832881003680203477495884494082e63451632880003429602884894e77294c83663682c6345e434159032951432880e0367fe03429402884d25877095883e64c83463482034c51232880c03429202884af4c848c406c062881e340352028847258844c4c83c64c6be62881c34c350028842f4e840f4c83a64083262a6bc62882634181a34058e33580a02a34e02883e93583c63683a63448e34d81633529001c839258836f4c83494076c65883264081834c51031c808028830f4e82ec4182cc4082a9498289356c064e68464c6be6366bc63448034d82434181433556a31d4da31c4a32585e4f4c76895882694082463447435881234058c3287f8034822f4d82093581e64e75e64c81c63681a63481832a80602a7f60285e4f4c58e94081664c81463481234c58a3287f403428e02881125880ef4c80c94074c65880a64080832880604c50e01c804f4e802f4c800c417fec407fc9497fa93535264e35063634e63444004d7f80417f60407f40352da01d7f2c4c7829346b26403420407f2f4c7f09406b06343400347849346ae64033e0407f09427ee6367ec6344c434d5883297ea0367e80347e6c417e49427e29407de6367d863465034d5863297c40367b80347e6f4c7e094c7dc6347c20347e4c427e2c407e09417da62a6a862858434d7ce3357c002a3380287def4e7dc94e7da64e7cc3417c832958231d7be0287d8c427d69437d493f6a86427d03437ca3357d232b56631d650f585849587d06347b2034650f4e7ce94e7cc6367ca6347c63365803287bc0367b00347c86347c634c57e3287ba0347c4f4e7c294e7c064e7be3287bc0417ba02957c01d7b8c427b69437b493f3386427b20437b00357ae02b2d601d7ac93450c33432c0407aa94c7a893469c64032a04077894c6826347a634c7a4c587a2c4069a64c50a34032804c28c0407a0c5879ec4c73665869864061c35832604079c63450832879a034798634796034794f4c79094c69663461a34c324034795258792c4c78a93469464032204078494069263432003478ac4d790c4178e62a6906284bc34d4ca34178c02a31e02878af58788c4068e62878634031c02878494068c63431a034782c4e78062a68a6284c234177e33577c02a3180286f462877a3403f8028776c40686628760340774c41772c4077093576c62a68462849234d76834175e34074c02a778c4c68262875c34c776c4e774c4d772c4c76e93576a62a68062849834d5de34174a02a6ee628758340770c5876ec4c6ec62875434c3f202876cc4d76ac416ee64e6ec63648434d7663417523405b431d3dc01c676628764340768c4d5dec4176662a67462876434e46e34c75033674e32a74802a762c4376094375e94175c93f75a93775864375663775462b75231e74601e492f585def4c67262875034c5b462846435874e34c3ba02874cc4d74ac413f26363dc31c44e04d7480417460403ba01d742f5873cc58744630286040742f4d73ac4e73ec4d738c4c73494d74063572e33573ec4c28403473cc4173a9427389405d434d5d634128202873664028004027e034734f5827c04073293027a0402780345d4f4d730c4a72e9425ba33672c31e26c02872a33426a04072525871cf58728c58726c407109344f03403ec04c72525871af4c722c58720c4c71ec4066a9305f23584ee34071d25871af4c718c58716c4c6f29345f03583ea04070694c6fc9406f89344ec3343e8040710f4d714c4271294264434d5b83355763294ea3283e603471125870ef4c70cc406f295870a94070834c4e83283e403470694c6fa9406f69343e2040704f4e702c4e70094e6fe3415b63355743293e00346fc94c6fa9406f49345ec34c4e63346f894c6f69406f49345ea34c3de0346f2c4d6f0c416ee94e6ec93657234d6ea3416e83405b43293dc0286452585729586e634c5b23345703283da0346dcf4e6daf4c6e4c4e6cec4d6e2c4c694c416e0c406d093656e3414e03406de3355ce3296dcf4d6daf4c6d2c4d6d8c426ccc416bcc406969366d693568493467064164234d6d43355643296d0f4d6d2c426ca9426ae9416ac9406929356909344b834d56c3354de3344b43296d12586cef4c696c586ccc406ca94c6c893c68e9344dc3346c6f4e6c4c416c2c406c094e68494c6be9366bc9346ba6496b86355cc34d6b63416b433556a3294da3286b2f4e6b0c4e6ae9416ac94068c93568a93466862963e3415683354b23296aac426a89426a66436a463f6a23436a033556632969e31f69cc4c682c4069a9586989404d8340696c4d694c4169294169094068e93668c93568a9346829326886496666294b634d63a3414b032968694368494168293f68093567e64367c63f67a63d67862b67634347a34167433567232b65a31f670f4c66ec4c66cc4066a9304d63406689406669344d4334664f4e5ccc4d662c4147c94e47a94c47893666034045232865e31e65cc4c65ac40562340658334654f58656c4064c94064264c63234055a32830a04c64cc58654c4c4a29585e494c6406405c63585ca34c56033430804064ec404c493463e64c55e34030604c652c4e65094e64864263c6405b034255c3343d804230404064ec4c4bc93463a6404ae3584ac33430204064cf4d5de94264663663863464a34e55834c5c83425ae3363d6036648c58646c406449345ac34c5563406303343d404c642f4e640c4e63ec4d63cc4c63ac41638c405ce94e4b89365c434e5543404aa33662e3345c6f4d636c4a63494e55894c63294263033662e3343d203630003462af58624c5860cc4062c6305f234c3d004c62af4d620c4e626c4d61ec4c5f693561a6366286356126345f03423ce0422fe04061ac58626c4c6189342fc040624c4162294e61294c62094261e9405fa64d5ee3363cc0362fa034610c4061c6402f804c6169345ec3403ca04061af4d61894261093e6169365fc6295ea3363c80362f6034614c43612c41610c3f60e94360c93760a64360863760662b5e832a3c602a604c405fa9342f404c602c406009305fe6343c404c5fc9342f20405faf4d5f8c4a5f69425f46365e63363c20362f00345f2f4e5f0c4e5ee94e5ec9415ea9355e89345e66293c00404a295859e9345523342e80405e494c58e9345e264c5d26405e034c5503342e60402680344929585de94c5d06345dc34c5dac585d8c404a29345ce64c54e3402e404c5d6c585d46342660405d2c4c5d0c405ce9585649405cc9345c435854c3405cac585c8c4055a6405c66345c434c2e204c5c26405aa35854a3343be0405c06405be34c5483343bc0405b46345463585bc34c3ba0345ba3342640405b8c585b6c4c5b4c405ac3585443405b23345b0c585aec405aa9345ac34c3b804c5ab2585469585a834c5a63343b60342620285a4f58592c405a294056e64c5a034054e3342e004c588c4c4ca93456c6404a83584a63342de040592f4d59e94259c63659a34e45c34c5983425963365940362dc034593258590f4c49295858e94056a63445a35858c34c58a3402da034588c4c4c293456864055e34c2d8040586f4e58494e58263656663458034057e33657c0362d603457ac58578c4c49293456464055a3582d4040576c58574c4c5726345563585443405703343b004056ef4d56cc4d56ac42568c41566c405646424b663647a63455434c54c3424a433645233456232a560c4e55ec4d55cc4c54e94e4a893645c93455a64e4ae6365586345563425543403ae0422d2040552c58550c4c54e95845a93454c3402d004054ac58548c4c5466345443403ac04053af4d542c4e51ec4d540c4c52093653e93551893453c6354f03424e03403aa04253b258538c58536c4c5349304ee3403a8040520f4d51c94253093e5089364fe6294ec3364de3343a6036532c43518c41530c3f52e94352c93752a64352863752662b52432a52202a52125851ef4c51c94c4dc33451af4e518f4c516c41514c405129354fc64d51032a4da32850e02a50cc5850a9584d834050894c4e63343a0034506c584fc9344d2340504c585029305006344e43404fe94c4d03344fcc4d4fac414f894a4f662a4f432a4ce3284f202a4f0f4d4eec424ec94d4ea94c4e89424e69354e43354e232939c0344e0c414de9414dc9374da9364d89334d66374d462b4d23374d032b4ce3294cc31f4c494c4bc9344b86404a83342ce0404ca94c4c29404b66344ae34c2cc0344ca94c4c86344a63284c60344c4f4c4c294c4c06344be0344bcf4c4b06284ba3402c60282600344b92584b6c584b494c4b29404b09344aa34c4a43344aec584ac9344aa3402c40404a92584a694c4a43342c20344a0c4849a94c48263445e3284440344a2f4d4a0c4a49494248663646633645c3284500364420344a325849295848e64c48063447434c45a32844003425e0284a325849895849094047e63445832843e03425c0284a125849695848c64c49e63447234c45632849c03425a02849af4c49694847c6284703402b8028492c4d498c4149694a48462a47a62846e34046432a44e02a495258492f58490c4c48a64c47862846c34c2b602848ec4d48c94a48a63648834246232a25801c48725848465846a34c46032845431c44c028482f4e480c4d47ec4147c64e47a64c47863646834047632a45231c474c4d47294a47064e46e64c46c63646a32a46832844a02a43c02846725846465846234c46032844802825601c45ef4e45cf4c45ac4d458c4145694a45432a45232844602a2b202845125844e65844c32844a04c44802844601c444f4e442f4c440c4d43ec412b864e2b663643c04043a02a2b201c43525842cf58438c58436c4041a9343ec34c3aa04043525842af4c432c58430c4c42ec403109303d00583a804042d25842af4c428c58426c4c3f69343ea3403ce05840e94c4009403fc9343e83403a603441af4d424c4e422c4242094241e33439a04d41c0353b40293a402841b258418f4c416c403f695841494041233441004c3a202840e94c3fe9403fa9343e234040cf4e40ac4e40894e4063344040414020353b202940094c3fe9403f89343ca04c3a00343fc94c3fa9403f89343de3343c804c3f6c4d3f4c413f29363dc32839804d3f00413ee0403ba0293ecf4d3eac423e894d3e694c3e49423e29413e09403de9353dc9343d404d3c004c3b003539c0343da0293d8c583d6c4039a9343d434c3b804c3ae0403d20343d0f4e3cec4e3cc94e3ca9413c89353c69343c46413c26293c00403bec583bcc4c3bac403b80583ac0403b60343b4c583b2c4c3986343b03403ae0583ac0403900343aaf4d3a8c423a694d3a494c3a29423a093539e32939c03439b25839895839633439404c392034390028386f4e384f4c38ec4e362c4d38cc4c322c4136493638a93535893431664d2e00413880352e4029386f4d384f4c37cc4d382c4c380c42360c4134ec4032493630a04d2fe04c37e0352d4029364f4d37cc4235e94233e94133c94037693e32093531e93437a64930e6292ce04d2de0352ca029378c43358c41376c3f37493637264337063f36e63d36c63736a0432be0413680372dc02936601f365258362f4c324c58360c4035e94c35c93c31c9342fc04c35af4e358f4c356c41354c4035294e35093634e93434c64934a6352bc04d3480413460403440352da029342f4e340c4e33e94133c94031a93531893430c6293060412d80352c802933ac4233894233664333463f3320433300352d602932e01f32cc5832ac4c3289583269402f8058324c4d322c4132094131e94031c93631a9353189342cc04d3020412f60402c6029317258314c58312c4c3109302ee05830e94c30c9402ec04c30af4e308c4e306c4d304c4c302c412e494e2ce9362be9342e204e2d20402c40363000342aa01e2fec422fc9432fa9422f893f2f69352f46432f262b2f06292ee3432ec32b2ea31f2e8c582e6c4c2e49582d49402bc9342e20582d00402e0f4d2dec4d2dcc4c2dac422d8c412d6c402d46422cc6362d204c2d00422c20362b20342cf2582ccc582ca94c2c89402c69342c404c2c20342c0f4e2bef4c2bcc4d2bac412b894e2b69362b40402b20282b001e2aec582acc4c2aa0582a803429ef4d2a6c4e298c4d2a4c4c2a293528a64d2a003529f25829cc4c29a930286358298f4c28434c296c41294c4029293529034025e04d28e03528c95828035827e34c28b25827635828893027435827234c286c4328494328294228093f27e93727c64327a63727862b27634327433727232b27031f26e31b26604326403726002b26c02926a01f254013268c4c25e93426635826435826203426034c25ec4d25cc4125a94a25834025602a25201e25435825203424725923cf5a23af58250c5a212c5924ec581bec4124cc4021493624a93520893418064e16864c1043410ec34024833511a32909e04e07a04c054040247564238f58244c64242c58240c4023e93019666417e64c13a3640ea34009c04c05204023d25923b258238f4d22cc59236c58234c4e210c4d232c4c1c09362309351ae93419465817c64216664014c35913835822e3350f832909a04207804021525922cc4e20e94e1e694d1e494c22894a1c49421bc9351ba93417a6421646400d03591023350e83340cc32909804207604022af4f208f4d228f4b226c4f224c4322294222063621e34f0bc34d21c34321a3371003290e63282180362160342155642132581c0c64210c4c20e95820c9481b89341926581626401363580e433407204005003420b25a209258206f4d204f4c202c4120095a1ae9581fe9421fc9401fa64c1f86361f66340ba3591f434d1f234c1f03410fe3290e23281ee0361ec03404e0281eb25a1e8c5a1e694d1e494c1c29421b69351b493417464215e64014834d0fc3350ca32909204206e0401e2f4e1e0c4f1de94e1dc6361da6341d834f1d63411d43370fa3291d20361d00341cec641ccc581cac401c89641c694018e66415a64c1323640e034006a04c04c0401c49581c294c1b293418c6581706401303580de33408e04004a0341c0f591bef4d1bc94d1ba94c1b89421b69411b49401ac93e1b293616e6361586340ce35914434d12e34c0c832908c0360680341b0c4f1aec4d1acc4b1aac411a894f1a69371a462a1566281a234f0b234d1a034119e34019c33719a32b19802a196f4f194c4e19294f19094e18e94b18c94318a64f18864318662b11834f10c3430c632b18432918231f04203418125917ef4e17cc4e17a95917895817694e17494d17294c17094116e93516c93414035912235810a3410f63350d433416a329088040168f4d166c4216494d16294316094215e94115c94015a93f15893515693415464315262b13e34d1163430f43350d23340c432b15032914e31f14cf5a14ac5a148c59146c58144c41142c4011a95a0d09360bc93414064e13e64c11435a10834e0f23400c233613c33408604e06204c13af4f138c4e13694f13494e13294b13094312e93512c93412a64f12864312662b124629122342084042060040120c6411ec5811cc4011a9640f89400ba93411866411664c1143640f034005e04c040040112c64110c5810ec4010c66410a64c1083640ee34010633408204c03e040105259102c59100c580fec4e0fcc4d0fac4c0f894e0ce9360b29340f66420f46400f23580f034e0ee3420c03360a433408004205c0400ecf4d0eac430e894d0e694c0e49430e29420e093f0de9370dc6430da6370d862b0d66290d43360d233407e0360d15640cec640cc9580ca94c0c89340c66580c46400c23580c033405a04003c0340bf25a0bd2580baf590b8f4d0b6c560b495a0b29580b09420ae64c0ac6360aa6340a834c0a63360a43280a20360a003403a02809f25909cf4e09ac4e09895909695809494e09294d09094c08e94108c93508a93408834008605908405808204108003507e03407c02907af4d078c4207694d07494c07294307094206e94106c94006a93f06893506664306462b06204d06004c05e04305c03505a02b05802905601f054f4d052c4305094304e94204c93f04a93704864304663704462b04234c04004303e03703c02b03a02903801f037259034f4f032c4e03095902e95802c94f02a94e02894d02694c02494b02294302093501e93401c65801a64201864001635901435801234f01034300e33500c33400a32b0083290060420040400020340000ff 18 5 13 11 0 6
def p15_15Data : Forest := fun i => decodeNode 11 24 0x1946da1946b53146b419a6b332068a01468601467a18e65318e6424a063762063049a6304a062f49a62f4a062549ae2449ae2219ae2218e62032061218e61262060131e5e118e5dc6205d549add46205d06205be18e5b231e5ad31a5ab19e5a918e5934a058d62058719e56762055619e55349a55231e5524a054d31ad4b62054049a53a49ad3862052c01a52c62052262051d49a51d1a051862051400e51249a50e49a50649b50549b503194d0319e4f700e4ef00e4ee4a04df31a4de00e4de31e4d01944c819e4c33144c11a04c119e4c019e4bc4a04b50144b56204a66204a362048f02048302047f00e47d19447b32045e32045c7a645b02645b1a04534a04341944340144344a14334a0433014c330144337a443262442f7a641b7a641a19441631a40d19a40d19440a7a64077a64067a640562040531a40419a40400e4044a63ff0143ff7a63fe620bfc31ebfc314bfc0203fb1943f649ebf56203ef6203ee4a03eb1943eb0143eb1943e46203e26203e16213e01943df0203de49ebdd6203dc4a03db1943db0143db0203d831a3d601a3d66263c96263b64a63ab4a0baa6263a64a0ba431a3a31a639a00e3997a63911a03911a03904a038f7a638c1a038c49a38a7a63877a638649a38531a3856203826203814a038132438119a37b6263794a63774a03774a0b7532137531537531eb714a036f62036c1a036b7a636749a36662036149a3614a036062135f31a35e18e35e1a035b62035949b35749b35549a35531eb554a035432035331a35318e35300e3534a034f62634e62034e62034d7a634b49ab4962634849a34849a3474a134662634562034532034518e3454a03424a13414a0b414a034132033f31a33f18e33f00e33f620b3e31b33e31a33e18eb3e18e33e4a0b3b31eb3b1a133b1a033a6263374a43374a03364a432e31a32901a32962032162131f4a131f62031e620b1d31eb1d1a131d18e31c00e31c4a131849b31831a3177a63074a630100e2fd0142fb7a62f96202f84a02f849a2f6620af54a12f549b2f531a2f301a2f34a02ea1a02ea4a02e91a02e96262e86202e81a02e76262e36202e331a2e319a2e01a02dc1a02db6262d76202d749a2d77a62d431a2c71952c10202bf1a02bd1a02bb1a02ba3202b81a02b86202b61a02b66202b56212b43212b46202b36202b26262ae620aad49f2ad6262ac49a2ac19a2ac6212ab620aab6202ab1a12ab19a2ab4a02a96262a86202a74a62a76262a36202a37a629c7a629b7a628a7a62896202897a628862028862628219427d6262797a627862627849b2767a627562027549a2754a027462627319427262127119aa717a626f62026f4a026f62126e49aa6e49a26e31ea6e4a626d62026c49826c4a02694a0a6849aa6831ea6849826719a2676202616202604a025b62025a4a025a62025919a25962625649a2567a62534a02537a624f31424c01424762023f49aa3e62623d4a023d1a623c19423a01423a31f2386262371a62364a0a351a12351a02351952357a62311a62317a622d7a622c19422c01422c7a622b62122a4a0a2a49aa2a7a62271a622600e2267a62257a62247a62204a0a1f7a621e7a62190202190202184a02177a621402021449a2117a620c7a620b7a620a62020a49a20931a20901420919a2083242076202066202054a020562120419a20302020201a1fd6261fb4a61fa4a01fa4a09f831b1f83151f86261f76201f77a61f66261f649b1f47a61f36201f349a1f30201f34a01f26211f14a11f101a9f14a01f049a1f04a09ef49a9ef01a9ef01a1ef0201ee6261eb6201eb49a1eb01a1ea7a61e86201e74a01e749a1e56209e449b1e43149e46201e331a1e331a1e26211e14a11e149a9e149a1e13149e10201df0201de6261dd6201dd7a61dc0201da6261d96201d96261d819a1d80201d86261d76201d76261d67a61d56261d54a11d349b1d37a61d26201d249a1d24a01d16209cf4a09cf4a01cf49b1cf0149cf7a61cc3261cc3261cb0141cb7a61ca3261ca7a61c90141c96209c331e9c27a61c10201c10201c03261be00e1be4a11bb3201b931a1b918e1b900e1b96211b83211b83201b800e9b800e1b87a61b149a1b06201aa49a1aa7a61a94a01a96211a86201a83261a700e1a77a61a66209a43211a43151a419e9a41949a40201a36201a149b19f31e99f31e99e49b19d49a19d62019c32019b31a19b18e19b00e19b02019849a1974a01966261956261946201947a619249a99031e99062618f49a18f01a18f49a18e4a118d4a418b7a618a02018a7a61890261896201866201856211834a11836201824a118149b18162017f4a117e49b17e49a17e19e97e32017d62097c49b17c49a17a62097949b17919e97918e97962617831817849817631a1764a017402017462617362617231a17202017149e96f31b16f02116f01b16f7a616e62016e02016e62016d62116c32116c62616b62016b62116a62096a62016a1a116a6261696201694a61694a01666201654a016562016401a16462616349a1637a61624a01627a615e62015d7a615c4a015c4a095b32115b31515b62115a62015a4a095a49a95a7a61594a41580201576261567a61551a014f7a614e1a614e3149491a01481a614501a14531814449a94219213f49813e31213c31813b3141381a61381a013819a13800813849f13700f13701a1361a013562613431a13401a13302013219412e4a092d31f12d01b12d02012c01a12b02012a6271287a71277a612492c1223261221a61227a61211a612192c1204a612032c12031a1201ac12001a1207ac11f4a011f62091e4a091e4a011e1a091e7ac11d4a011d7a711c62091c92c11b7a611b32611b1a611b7a711a7a611a32011a1a091a1a011a7a61193261191a61197a61183261181a611862711249a9124a111132111131a10e4a710d4a110d32110d19410d01490d62190c61f90c4a190c49f90c49e90c49b90c02190c01b90c01590c92c1096261094a010831a10801a10831a10701a10792c1027a610162010192c1006261007a70ff7a60ff49a8fe31b0fe31a0fe92c0fd7a60fd4a00fd3200fd7a70fc6208fc6200fc4a48fc49a8fc4a00fb31a0fb7a68fa49a8fa3270fa31b0fa31a0fa1950fa3260f931a0f91a60f992c0f87a60f84a00f83200f81940f80260f87a70f77a60f76208f76200f74a48f749a8f70208f70200f701a8f77a60f54a10f331b0f331a0f301b0f301a0f37a60f16210f06200f04a08f07a70ef4a70ef3270ef6210ee4a18ee49f8ee1958ee31a0ed4a70ec31b0ec31a0ec31a0eb1a60eb7a70ea4a70ea3270ea1940ea0208ea0148ea6210e94a18e949f8e90218e901a8e90158e949a0e84a60e749a0e71a60e662c0e56200e562c0e46260e431a0e301a0e331a0e201a0e292c0e06260e06208de3150de0150de7ac0dd6200dd1a00dd4a00dc6270db3150db19a8db0150db1a00da6260d76270d66268d66260d662c0d46260d46268d36208d36268d13150d11a70d16218d04a18d04a08d049f8d049b8d03218d031b8d03158d018f0d01a60cf1a60ce6268cd6208cd0208cd0200cd3180cc7a68cb31a8cb6260ca6208c94a10c94a00c93200c87ac0c64980c56250c34a10c318f0c319a0c262c0c16200c192c0c062c0c06260c06200c092c0bf7a60bf62c0bf6260bf6210bd4a10bd92c0bc7a60bc6200bc4a00bc1a60bc4a60bb7a70ba6270ba4a70ba1a08ba4a60b94a00b94a60b84a00b849a0b86268b76208b74a70b749b0b71a08b71a00b71a60b66270b56260b56200b519a8b57a68b47a60b46210b449a8b419a8b46210b392c0b27a60b26200b24a60b249e0b27a70b16208b16200b14a70b149b0b149a0b13248b131a8b11a08b119a8b17a70b06270b04a08b04a00b06210af4a10af3218af31f8af1a18af19a8af18f8af6260ae4ac0ae4a00ae6268ad6208ad4a08ad4a00ad49b0ad49a8ad49a0ad3248ad4a18ac4a08ac49f8ac49a8ac3218ac31f8ac31e8ac3158ac1a18ac19a8ac1958ac7a60ab6260ab6200ab4980ab4a00aa49a0aa7a70a96208a91a00a918f0a96260a86200a819a0a86200a76260a66270a44a70a46260a37a68a21a70a262c0a16200a149a0a17a70a06270a06268a06260a06208a06200a062509f4a709f4a109f19b09f19a09f31809e7a689d31a89d62609c62089b4a709b4a109b4a009b32009a7a68984a109849b09862189762089761f8974a189749b89732189731b89731589762009662009549809531a09549a0947a68936250934a109331b0937a70926270924a70924a089249a89249a0923148924a60903260901a60904a608f1a608f62c08e62008e62c08d31a08d62608c62008c4ac08c49a08c62c08b62008b31a08b1a608b32008a3200891a60891a608819a08762c08662608662008619a08662c0856200851a608592c0841a608419a0847ac0834a00831a00834a108131b0811a70811a108119b08101b08192c0807a60804a00801a60801a008062607f7a707e4a707e31b07e1a007e19b07e01b07e62c07d62607d62c07c62607c31a07c19a07c7a687b62687b62107b62087b62007b32107b19507b62707a62687a62607a32707a31a07a1a107a1a007a62c0796260794ac0791a007962c07862607831a0781a007862707762607749a87731a87792c07662c07662607649807662187461f8744a187449b87432187431b87431587419507401507492c0737a60734a60737a70727a607262087262007249a87219507201507262c0714ac0714a607062c06f62c06e49806e31a06e4a606d62686c62086c4a506c31506c19506c01506c7a686b62106b4a686b4a606b4a106b49a86b19a86b19486b62086a4a086a49b86a49b06a49986a31b86a31586a19b86a19586a19486a18f86a4a606731a06701a0677a60664a606631a06601a0667a60651a006592c06362c0634a60634a006349a06362c06249a0621a006292c0614a606119a06192c05d92c05c31a05c01a05c7a605b62085a4a505a92c0597ac0596260596268584a505831b0581a105892c05732c0577a705662685662085632705632605631b0561950566268554a505532705532605531b05519505519405592c05432c0541a60541940547a70537a60536268536208534a505319505319405392c05232c05219405202605201405200e0527a70517a605162685162085102005101505162c05062005092c04f62c04f62604f62004f92c04e7a604e62c04e62604e62704c62104c4a104c19a04c01a84c92c04b7a604b62004b4a004b19a04b02604b4a604a7a70496270494a704919a04902084901a8494a60484a00484a60474a004749a04762684662084649b0460208460200467a68456210454a68454a60454a10454a08454a004549a84549a04501484562c0446200441a604401a0447a70436270434a70434a084349a84349a04332084331484302004362c04262604262004202c04201a04262c0416260411a004102c0410200417a68406210404a68404a60404a104049a84019484001a04092c03f4ac03f19a03f02603f01a03f01403f62703e62603e49a83e01a83e7a683d7a603d62603d62103d01a83d62103c32483c62183b61f83b49b03b32183b31f83b31e83b31b83b02183b01b83b00f83b92c03a7a603a62003a4a603a49e03a7a70397a60396208396200394a703949b03949a03932483931a83902083902003901a8397a70386270384a08384a00386210374a103732183731f83702183701a83700f83762c0366260364ac0364a00366268356208354a08354a003549b03549a83549a03592c03462c0346260344980344a60334a00337a703262703262683262603262083201a0326210314a18314a103149f83149a8313218313158313148311a183119583118f83162c0306260304ac03002c0307a682f62682f62602f62102f62082f62002f32102f02602f02102f92c02e62c02e4a602e4a002e49a02e02602e01a02e7a702d7a602d62682d62082d4a702d49b02d02002d01402d00f02d62c02c62602c02c02c01a02c62702b62602b49a82b01a82b92c02a62602a49802a7a602962082862002849a8281a002801a8284ac02792c0254980246218224a18224a102249f82249b82232182231b8223158221a182219b82219582218f82218d82201482200f8226260211ac0211ac02001a0201a601f62681e62081e4a501e1a001e01501e1ac01d01a01d62d01c62c01c62001c49a81c19a81cab201b63201b62c01b62001b49801b92c81a92c01a7a681a62c01a62701a62601a49a81a19a81a6270197a78187a58186278186218184a101831b0181a78181a181819b81801b01801a018ab201792c0176260174ac0174a401792d01692c0167a68167a60166208164ad0164a10164a001632601631b01631a0161a68161a60161a081601b01601a01692d01562d0154a68154a60157a70146278144a701431b01431a0141a78141a081419b81401b01401a01463201362c0136200134b20134a00134ac0124a60127ac8117a68114a68114a60114a10114a08114a001149b0116278106268106258106208104a781049b8103150101a78101a08101a001019b8101958100150107a780f62700f4a780f4a700f4a580f4a180f32780f32180f31580f19480f18f80f92c80e7a700e62700e4ac80e4ac00e4a700e4a680e4a600e4a080e49a80e49a00e19480e7a680d62100d4a680d4a180d4a100d4a080d4a000d49f80d49a80d49a00d32180d31580d19480d18f80d7ad00c62d00c62c80c62c00c62080c62000c32700c32600c19a00c7a780b62700b4a780b4a700b4a580b4a180b49a80b49a00b32780b32180b31580b31480b1a100b63200a62c00a62000a4b200a33200a32600a1b200a63200962c0096200093320093260091b200919a00992c80862c80862c0086270086268086260084a70083210083200081ac0081a70081a10087a68076218074a68074a60074a18074a100749f80749b80732180731b80731580731480719b00719a007ab20066320064ac0064a600649a00632c0063200061ac00619a00692d00592c0057ac8057a680562b0054ad0054ac0054a100532600531b00531a0051a600519b00519400501b00501a00592c8047a70046270044ac8044ac0044a70044a68044a60044a080449a80449a0041a000402c80402c00402080401a80401a0040148047a68036210034a68034a60034a18034a10034a08034a000349f80349a80332180331580302680302600302180301a80301580301480300f8037a68026218024a18024a100249f80249b80232180231b8023158021a600202180201b80201580201480200f80292c8017a78016270014ac8014ac0014a78014a70014a68014a60014a58014a180149a80149a00132c0013210013200011ac8011ac0011a78011a180119a80119a00119580119480102100102000101a00107f800 i
def p15_15States := dagTrace p15_15Mask p15_15Stock 9 p15_15Data
def p15_15MoveCert : List (DagMoveRecord 256) := []
def p15_15Moves := dagMoves p15_15MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15Autos : DagMovesOK p15_15Mask p15_15Goal 256 p15_15Moves := dagMovesOfCheck (by decide +kernel)
def p15_15Sample : DagSample := (0xa838240200808120c0481c02130081c24030a8300c03078381e130001c1e070000c020c000302a08090200c080680c0013068381a0c0a04c1a070684c1e03048200c070a008280e0000828080080c1e0c0480c0c0c,38)
def p15_15Tags := dagTraceTags p15_15Mask 38 (dagTagBases p15_15Stock 0x14208102b8081c82f00e1c04e400420604005041004a00242860c0450a0c704c418508204aa 0x98b44018180000020d026010b6021052ad0121c18060834000d02dc041840100c0c982e10028 38) 9 p15_15Data
def p15_15Check := dagCheckNode p15_15Mask p15_15Goal none (dagKnownCloses p15_15Goal p15_15Cuts) 1785 p15_15States p15_15Moves p15_15Links p15_15Sample p15_15Tags
def p15_15RootAt (token : Nat) : Bool :=
  let s := rootState p15_15Stock 9 token
  !dagAllowedRoot p15_15Witnesses s.2.1 || dagLocal p15_15Mask p15_15Goal none (dagKnownCloses p15_15Goal p15_15Cuts) s ||
  dagRef 1785 p15_15States p15_15Moves p15_15Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15RootAll_0 : treeBlock 0 64 p15_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15RootAll_64 : treeBlock 64 64 p15_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15RootAll_128 : treeBlock 128 64 p15_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15RootAll_192 : treeBlock 192 64 p15_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15RootAll_m1_0 : treeBlock 0 128 p15_15RootAt = true := @treeBlock_merge 0 64 64 p15_15RootAt p15_15RootAll_0 p15_15RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15RootAll_m1_128 : treeBlock 128 128 p15_15RootAt = true := @treeBlock_merge 128 64 64 p15_15RootAt p15_15RootAll_128 p15_15RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15RootAll_m2_0 : treeBlock 0 256 p15_15RootAt = true := @treeBlock_merge 0 128 128 p15_15RootAt p15_15RootAll_m1_0 p15_15RootAll_m1_128
theorem p15_15RootAll : treeBlock 0 256 p15_15RootAt = true := p15_15RootAll_m2_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_0 : treeBlock 0 64 p15_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_64 : treeBlock 64 64 p15_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_128 : treeBlock 128 64 p15_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_192 : treeBlock 192 64 p15_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_256 : treeBlock 256 64 p15_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_320 : treeBlock 320 64 p15_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_384 : treeBlock 384 64 p15_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_448 : treeBlock 448 64 p15_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_512 : treeBlock 512 64 p15_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_576 : treeBlock 576 64 p15_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_640 : treeBlock 640 64 p15_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_704 : treeBlock 704 64 p15_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_768 : treeBlock 768 64 p15_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_832 : treeBlock 832 64 p15_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_896 : treeBlock 896 64 p15_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_960 : treeBlock 960 64 p15_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_1024 : treeBlock 1024 64 p15_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_1088 : treeBlock 1088 64 p15_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_1152 : treeBlock 1152 64 p15_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_1216 : treeBlock 1216 64 p15_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_1280 : treeBlock 1280 64 p15_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_1344 : treeBlock 1344 64 p15_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_1408 : treeBlock 1408 64 p15_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_1472 : treeBlock 1472 64 p15_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_1536 : treeBlock 1536 64 p15_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_1600 : treeBlock 1600 64 p15_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_1664 : treeBlock 1664 64 p15_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_1728 : treeBlock 1728 57 p15_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_m1_0 : treeBlock 0 128 p15_15Check = true := @treeBlock_merge 0 64 64 p15_15Check p15_15NodeAll_0 p15_15NodeAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_m1_128 : treeBlock 128 128 p15_15Check = true := @treeBlock_merge 128 64 64 p15_15Check p15_15NodeAll_128 p15_15NodeAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_m1_256 : treeBlock 256 128 p15_15Check = true := @treeBlock_merge 256 64 64 p15_15Check p15_15NodeAll_256 p15_15NodeAll_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_m1_384 : treeBlock 384 128 p15_15Check = true := @treeBlock_merge 384 64 64 p15_15Check p15_15NodeAll_384 p15_15NodeAll_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_m1_512 : treeBlock 512 128 p15_15Check = true := @treeBlock_merge 512 64 64 p15_15Check p15_15NodeAll_512 p15_15NodeAll_576
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_m1_640 : treeBlock 640 128 p15_15Check = true := @treeBlock_merge 640 64 64 p15_15Check p15_15NodeAll_640 p15_15NodeAll_704
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_m1_768 : treeBlock 768 128 p15_15Check = true := @treeBlock_merge 768 64 64 p15_15Check p15_15NodeAll_768 p15_15NodeAll_832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_m1_896 : treeBlock 896 128 p15_15Check = true := @treeBlock_merge 896 64 64 p15_15Check p15_15NodeAll_896 p15_15NodeAll_960
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_m1_1024 : treeBlock 1024 128 p15_15Check = true := @treeBlock_merge 1024 64 64 p15_15Check p15_15NodeAll_1024 p15_15NodeAll_1088
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_m1_1152 : treeBlock 1152 128 p15_15Check = true := @treeBlock_merge 1152 64 64 p15_15Check p15_15NodeAll_1152 p15_15NodeAll_1216
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_m1_1280 : treeBlock 1280 128 p15_15Check = true := @treeBlock_merge 1280 64 64 p15_15Check p15_15NodeAll_1280 p15_15NodeAll_1344
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_m1_1408 : treeBlock 1408 128 p15_15Check = true := @treeBlock_merge 1408 64 64 p15_15Check p15_15NodeAll_1408 p15_15NodeAll_1472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_m1_1536 : treeBlock 1536 128 p15_15Check = true := @treeBlock_merge 1536 64 64 p15_15Check p15_15NodeAll_1536 p15_15NodeAll_1600
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_m1_1664 : treeBlock 1664 121 p15_15Check = true := @treeBlock_merge 1664 64 57 p15_15Check p15_15NodeAll_1664 p15_15NodeAll_1728
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_m2_0 : treeBlock 0 256 p15_15Check = true := @treeBlock_merge 0 128 128 p15_15Check p15_15NodeAll_m1_0 p15_15NodeAll_m1_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_m2_256 : treeBlock 256 256 p15_15Check = true := @treeBlock_merge 256 128 128 p15_15Check p15_15NodeAll_m1_256 p15_15NodeAll_m1_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_m2_512 : treeBlock 512 256 p15_15Check = true := @treeBlock_merge 512 128 128 p15_15Check p15_15NodeAll_m1_512 p15_15NodeAll_m1_640
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_m2_768 : treeBlock 768 256 p15_15Check = true := @treeBlock_merge 768 128 128 p15_15Check p15_15NodeAll_m1_768 p15_15NodeAll_m1_896
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_m2_1024 : treeBlock 1024 256 p15_15Check = true := @treeBlock_merge 1024 128 128 p15_15Check p15_15NodeAll_m1_1024 p15_15NodeAll_m1_1152
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_m2_1280 : treeBlock 1280 256 p15_15Check = true := @treeBlock_merge 1280 128 128 p15_15Check p15_15NodeAll_m1_1280 p15_15NodeAll_m1_1408
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_m2_1536 : treeBlock 1536 249 p15_15Check = true := @treeBlock_merge 1536 128 121 p15_15Check p15_15NodeAll_m1_1536 p15_15NodeAll_m1_1664
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_m3_0 : treeBlock 0 512 p15_15Check = true := @treeBlock_merge 0 256 256 p15_15Check p15_15NodeAll_m2_0 p15_15NodeAll_m2_256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_m3_512 : treeBlock 512 512 p15_15Check = true := @treeBlock_merge 512 256 256 p15_15Check p15_15NodeAll_m2_512 p15_15NodeAll_m2_768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_m3_1024 : treeBlock 1024 512 p15_15Check = true := @treeBlock_merge 1024 256 256 p15_15Check p15_15NodeAll_m2_1024 p15_15NodeAll_m2_1280
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_m4_0 : treeBlock 0 1024 p15_15Check = true := @treeBlock_merge 0 512 512 p15_15Check p15_15NodeAll_m3_0 p15_15NodeAll_m3_512
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_m4_1024 : treeBlock 1024 761 p15_15Check = true := @treeBlock_merge 1024 512 249 p15_15Check p15_15NodeAll_m3_1024 p15_15NodeAll_m2_1536
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15NodeAll_m5_0 : treeBlock 0 1785 p15_15Check = true := @treeBlock_merge 0 1024 761 p15_15Check p15_15NodeAll_m4_0 p15_15NodeAll_m4_1024
theorem p15_15NodeAll : treeBlock 0 1785 p15_15Check = true := p15_15NodeAll_m5_0
theorem p15_15Roots : dagCheckRoots p15_15Mask p15_15Goal none (dagKnownCloses p15_15Goal p15_15Cuts) p15_15Witnesses (dagRef 1785 p15_15States p15_15Moves p15_15Links 0) p15_15Stock 9 = true := p15_15RootAll
theorem p15_15Known : Known p15_15Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p13_13Lower) p13_14Lower) p13_7Lower) p11_13Lower) p14_13Lower) p13_15Lower) p11_14Lower) p15_7Lower) p14_7Lower) p15_13Lower) p15_14Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15Lower : Lower p15_15Mask p15_15Stock p15_15Goal 10 := by
  apply lowerDag _ _ _ _ p15_15Autos _ _ _ p15_15Known _ p15_15Roots p15_15NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p15_15Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p31_15Mask : Word := 0xf3cf3cf
abbrev p31_15Goal : Word := targetWord &&& p31_15Mask
def p31_15Stock := projectDAGStock p31_15Mask sBase [0, 1, 2, 3, 4, 6, 7, 8, 9]
def p31_15Fact : Bound := (p31_15Mask,p31_15Stock,11,p31_15Goal)
def p31_15Witnesses := unpackWitnesses p31_15Stock []
def p31_15Cuts : List Bound := [p15_15Fact]
def p31_15Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p31_15Data : Forest := fun _ => (0,0)
def p31_15States := dagTrace p31_15Mask p31_15Stock 10 p31_15Data
def p31_15MoveCert : List (DagMoveRecord 256) := []
def p31_15Moves := dagMoves p31_15MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_15Autos : DagMovesOK p31_15Mask p31_15Goal 256 p31_15Moves := dagMovesOfCheck (by decide +kernel)
def p31_15Sample : DagSample := (0,0)
def p31_15Tags : Nat → List DagSignals := fun _ => []
def p31_15Check := dagCheckNode p31_15Mask p31_15Goal none (dagKnownCloses p31_15Goal p31_15Cuts) 0 p31_15States p31_15Moves p31_15Links p31_15Sample p31_15Tags
def p31_15RootAt (token : Nat) : Bool :=
  let s := rootState p31_15Stock 10 token
  !dagAllowedRoot p31_15Witnesses s.2.1 || dagLocal p31_15Mask p31_15Goal none (dagKnownCloses p31_15Goal p31_15Cuts) s ||
  dagRef 0 p31_15States p31_15Moves p31_15Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_15RootAll_0 : treeBlock 0 64 p31_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_15RootAll_64 : treeBlock 64 64 p31_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_15RootAll_128 : treeBlock 128 64 p31_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_15RootAll_192 : treeBlock 192 64 p31_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_15RootAll_256 : treeBlock 256 64 p31_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_15RootAll_320 : treeBlock 320 64 p31_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_15RootAll_384 : treeBlock 384 64 p31_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_15RootAll_448 : treeBlock 448 64 p31_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_15RootAll_m1_0 : treeBlock 0 128 p31_15RootAt = true := @treeBlock_merge 0 64 64 p31_15RootAt p31_15RootAll_0 p31_15RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_15RootAll_m1_128 : treeBlock 128 128 p31_15RootAt = true := @treeBlock_merge 128 64 64 p31_15RootAt p31_15RootAll_128 p31_15RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_15RootAll_m1_256 : treeBlock 256 128 p31_15RootAt = true := @treeBlock_merge 256 64 64 p31_15RootAt p31_15RootAll_256 p31_15RootAll_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_15RootAll_m1_384 : treeBlock 384 128 p31_15RootAt = true := @treeBlock_merge 384 64 64 p31_15RootAt p31_15RootAll_384 p31_15RootAll_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_15RootAll_m2_0 : treeBlock 0 256 p31_15RootAt = true := @treeBlock_merge 0 128 128 p31_15RootAt p31_15RootAll_m1_0 p31_15RootAll_m1_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_15RootAll_m2_256 : treeBlock 256 256 p31_15RootAt = true := @treeBlock_merge 256 128 128 p31_15RootAt p31_15RootAll_m1_256 p31_15RootAll_m1_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_15RootAll_m3_0 : treeBlock 0 512 p31_15RootAt = true := @treeBlock_merge 0 256 256 p31_15RootAt p31_15RootAll_m2_0 p31_15RootAll_m2_256
theorem p31_15RootAll : treeBlock 0 512 p31_15RootAt = true := p31_15RootAll_m3_0
theorem p31_15NodeAll : treeBlock 0 0 p31_15Check = true := rfl
theorem p31_15Roots : dagCheckRoots p31_15Mask p31_15Goal none (dagKnownCloses p31_15Goal p31_15Cuts) p31_15Witnesses (dagRef 0 p31_15States p31_15Moves p31_15Links 0) p31_15Stock 10 = true := p31_15RootAll
theorem p31_15Known : Known p31_15Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p15_15Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_15Lower : Lower p31_15Mask p31_15Stock p31_15Goal 11 := by
  apply lowerDag _ _ _ _ p31_15Autos _ _ _ p31_15Known _ p31_15Roots p31_15NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p31_15Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p63_15Mask : Word := 0x3cf3cf3cf
abbrev p63_15Goal : Word := targetWord &&& p63_15Mask
def p63_15Stock := projectDAGStock p63_15Mask sBase [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
def p63_15Fact : Bound := (p63_15Mask,p63_15Stock,12,p63_15Goal)
def p63_15Witnesses := unpackWitnesses p63_15Stock []
def p63_15Cuts : List Bound := [p31_15Fact]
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
theorem p63_15Known : Known p63_15Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p31_15Lower)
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

def exampleCircuit : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.or, [1, 6]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [0, 14]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [12, 9]⟩, ⟨.or, [17, 10]⟩, ⟨.or, [14, 5]⟩, ⟨.or, [16, 11]⟩, ⟨.and, [15, 20]⟩, ⟨.or, [21, 18]⟩, ⟨.or, [8, 19]⟩, ⟨.and, [13, 23]⟩, ⟨.or, [24, 22]⟩], 25⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exactLower (C : PEqualNP.CircuitLowerBounds.Circuit) (hf : PEqualNP.MetaComplexity.Monotone2 C)
    (hr : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 18661201340 (6 * i.val + j.val)) C) : 14 ≤ C.size := by
  let raw : List (BitVec 36) := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820]
  let target : BitVec 36 := 0x4584b55bc
  have lower : Lower (fullMask 36) (raw.map BitVec.toNat) target.toNat 14 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) prootLower
  have hf2 : PEqualNP.MetaComplexity.FanInTwo C := by
    intro g hg
    have h := hf g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
    exact ⟨by tauto, h.2⟩
  exact promLower raw target 14 _ (by decide +kernel) (by decide +kernel) lower C hf2 hf hr

end PEqualNP.Outside.V_meta_124566__k14

open PEqualNP.Outside.V_meta_124566__k14 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124566__k14 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 14 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 18661201340 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 18661201340 (6 * i.val + j.val)) C →
  14 ≤ C.size) := by
  refine ⟨⟨exampleCircuit, ?_, ?_, ?_, ?_⟩, fun C hf _ hr => exactLower C hf hr⟩
  · simp [exampleCircuit, PEqualNP.MetaComplexity.Monotone2]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
