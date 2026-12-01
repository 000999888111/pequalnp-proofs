import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.V_meta_124355__k13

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
def targetWord : Word := 0x26ec99980

def p22_11Mask : Word := 0xb00b2c0
abbrev p22_11Goal : Word := targetWord &&& p22_11Mask
def p22_11Stock := projectDAGStock p22_11Mask sBase [1, 2, 4, 6, 7, 9]
def p22_11Fact : Bound := (p22_11Mask,p22_11Stock,7,p22_11Goal)
def p22_11Witnesses := unpackWitnesses p22_11Stock []
def p22_11Cuts : List Bound := []
def p22_11Links : DagLinks := dagLookupLinks 0x5902c81640b205902c81640b205886c035e1ae0d702b815c0ae05702b05561aa0d4869c54c1a50d2068c3441a10d0828414209f14f827c13e09e0ce86703342990cc066012c2950c90e3c7164891438a145062820bf8df82fa17b13d81e82ee3741b88db48d626913389982ca1640b185882c406202f8d782ba15b12c89548a624f224991488243469794ac85222330f147043421528890060001 0x2e00e5d01cba021700a2e8145c01cba039700a2d8085a028b603968ca2d80e5b628b403968042d01459028b00393c0d208084800c7a6615c042b00848018a2068fc072080e3c0349c050ec072b8155601e9001d54cd2a1944c034a402154cd2500e5431ca605148ca2501a510349e031400728c9a506287e651000d270144d0349e031300c27314cd3299804b30cd258144a01c906390c0d24814486288a069100a2380e466288a0690cc7220144333484039040720b144003480068fc0a1f8153c01e7c01cf58a1e00e3d32476020f18d1d98e3333474630ac100c00e3932838038c4ca098202703424038e0c79a18eb031c6e06cd80a9080d356284a080800c0b814349345e66090100b01a3393664c54c58a583142f3255206ca00d5181a1b02a34052540a0880f2000e5ec68b8d0169942204058020ae50153141832852068a0d00c81a276294c652940d9201aa30344404a858a1019a1f0403c05074070e3141b0343466864100c19b1331e2e054580a4a8141493c26c8048c708814109421ec54398a46b140c3361666a28cd04992880420e0821810028190402a06052080a0080f0003f 13 5 12 7 0 6
def p22_11Data : Forest := fun i => decodeNode 7 19 0x7260144b6288c0510c0a1f80e3f02a6203cc4cd1798e2e0285c650b64d153142a0184ec5290ca5219a23028460388c0a113142101c42c50800d100141f3343c038798a0e01a1a02a2c01c58c909b1a1231c2463044ca0818f0e0361c054398a06c9a0c93616c542d8a45b140b6341468028ca050080a94012c50240d049a0086290e6521c0d8381a870340e04a1d8a0319a060400c050180703314050340a66810100219b0302a060520c0a01c9e0264004638080a014a10162a02c52058a0099b013350266804c9408210104102080040c80815010290205004078081f80 i
def p22_11States := dagTrace p22_11Mask p22_11Stock 6 p22_11Data
def p22_11MoveCert : List (DagMoveRecord 256) := []
def p22_11Moves := dagMoves p22_11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_11Autos : DagMovesOK p22_11Mask p22_11Goal 256 p22_11Moves := dagMovesOfCheck (by decide +kernel)
def p22_11Sample : DagSample := (0xc1b0c0301a070683c30190486c1207068301a190c06c120f,11)
def p22_11Tags := dagTraceTags p22_11Mask 11 (dagTagBases p22_11Stock 0x25195441119944910 0x1898cc84908c6431 11) 6 p22_11Data
def p22_11Check := dagCheckNode p22_11Mask p22_11Goal none (dagKnownCloses p22_11Goal p22_11Cuts) 94 p22_11States p22_11Moves p22_11Links p22_11Sample p22_11Tags
def p22_11RootAt (token : Nat) : Bool :=
  let s := rootState p22_11Stock 6 token
  !dagAllowedRoot p22_11Witnesses s.2.1 || dagLocal p22_11Mask p22_11Goal none (dagKnownCloses p22_11Goal p22_11Cuts) s ||
  dagRef 94 p22_11States p22_11Moves p22_11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_11RootAll_0 : treeBlock 0 64 p22_11RootAt = true := by decide +kernel
theorem p22_11RootAll : treeBlock 0 64 p22_11RootAt = true := p22_11RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_11NodeAll_0 : treeBlock 0 16 p22_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_11NodeAll_16 : treeBlock 16 16 p22_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_11NodeAll_32 : treeBlock 32 16 p22_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_11NodeAll_48 : treeBlock 48 16 p22_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_11NodeAll_64 : treeBlock 64 16 p22_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_11NodeAll_80 : treeBlock 80 14 p22_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_11NodeAll_m1_0 : treeBlock 0 32 p22_11Check = true := @treeBlock_merge 0 16 16 p22_11Check p22_11NodeAll_0 p22_11NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_11NodeAll_m1_32 : treeBlock 32 32 p22_11Check = true := @treeBlock_merge 32 16 16 p22_11Check p22_11NodeAll_32 p22_11NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_11NodeAll_m1_64 : treeBlock 64 30 p22_11Check = true := @treeBlock_merge 64 16 14 p22_11Check p22_11NodeAll_64 p22_11NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_11NodeAll_m2_0 : treeBlock 0 64 p22_11Check = true := @treeBlock_merge 0 32 32 p22_11Check p22_11NodeAll_m1_0 p22_11NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_11NodeAll_m3_0 : treeBlock 0 94 p22_11Check = true := @treeBlock_merge 0 64 30 p22_11Check p22_11NodeAll_m2_0 p22_11NodeAll_m1_64
theorem p22_11NodeAll : treeBlock 0 94 p22_11Check = true := p22_11NodeAll_m3_0
theorem p22_11Roots : dagCheckRoots p22_11Mask p22_11Goal none (dagKnownCloses p22_11Goal p22_11Cuts) p22_11Witnesses (dagRef 94 p22_11States p22_11Moves p22_11Links 0) p22_11Stock 6 = true := p22_11RootAll
theorem p22_11Known : Known p22_11Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_11Lower : Lower p22_11Mask p22_11Stock p22_11Goal 7 := by
  apply lowerDag _ _ _ _ p22_11Autos _ _ _ p22_11Known _ p22_11Roots p22_11NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p30_11Mask : Word := 0xb2cb2c0
abbrev p30_11Goal : Word := targetWord &&& p30_11Mask
def p30_11Stock := projectDAGStock p30_11Mask sBase [1, 2, 3, 4, 6, 7, 9]
def p30_11Fact : Bound := (p30_11Mask,p30_11Stock,8,p30_11Goal)
def p30_11Witnesses := unpackWitnesses p30_11Stock []
def p30_11Cuts : List Bound := [p22_11Fact]
def p30_11Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p30_11Data : Forest := fun _ => (0,0)
def p30_11States := dagTrace p30_11Mask p30_11Stock 7 p30_11Data
def p30_11MoveCert : List (DagMoveRecord 256) := []
def p30_11Moves := dagMoves p30_11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_11Autos : DagMovesOK p30_11Mask p30_11Goal 256 p30_11Moves := dagMovesOfCheck (by decide +kernel)
def p30_11Sample : DagSample := (0,0)
def p30_11Tags : Nat → List DagSignals := fun _ => []
def p30_11Check := dagCheckNode p30_11Mask p30_11Goal none (dagKnownCloses p30_11Goal p30_11Cuts) 0 p30_11States p30_11Moves p30_11Links p30_11Sample p30_11Tags
def p30_11RootAt (token : Nat) : Bool :=
  let s := rootState p30_11Stock 7 token
  !dagAllowedRoot p30_11Witnesses s.2.1 || dagLocal p30_11Mask p30_11Goal none (dagKnownCloses p30_11Goal p30_11Cuts) s ||
  dagRef 0 p30_11States p30_11Moves p30_11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_11RootAll_0 : treeBlock 0 64 p30_11RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_11RootAll_64 : treeBlock 64 64 p30_11RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_11RootAll_m1_0 : treeBlock 0 128 p30_11RootAt = true := @treeBlock_merge 0 64 64 p30_11RootAt p30_11RootAll_0 p30_11RootAll_64
theorem p30_11RootAll : treeBlock 0 128 p30_11RootAt = true := p30_11RootAll_m1_0
theorem p30_11NodeAll : treeBlock 0 0 p30_11Check = true := rfl
theorem p30_11Roots : dagCheckRoots p30_11Mask p30_11Goal none (dagKnownCloses p30_11Goal p30_11Cuts) p30_11Witnesses (dagRef 0 p30_11States p30_11Moves p30_11Links 0) p30_11Stock 7 = true := p30_11RootAll
theorem p30_11Known : Known p30_11Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p22_11Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_11Lower : Lower p30_11Mask p30_11Stock p30_11Goal 8 := by
  apply lowerDag _ _ _ _ p30_11Autos _ _ _ p30_11Known _ p30_11Roots p30_11NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p30_11Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p62_11Mask : Word := 0x2cb2cb2c0
abbrev p62_11Goal : Word := targetWord &&& p62_11Mask
def p62_11Stock := projectDAGStock p62_11Mask sBase [1, 2, 3, 4, 5, 6, 7, 9]
def p62_11Fact : Bound := (p62_11Mask,p62_11Stock,9,p62_11Goal)
def p62_11Witnesses := unpackWitnesses p62_11Stock []
def p62_11Cuts : List Bound := [p30_11Fact]
def p62_11Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p62_11Data : Forest := fun _ => (0,0)
def p62_11States := dagTrace p62_11Mask p62_11Stock 8 p62_11Data
def p62_11MoveCert : List (DagMoveRecord 256) := []
def p62_11Moves := dagMoves p62_11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_11Autos : DagMovesOK p62_11Mask p62_11Goal 256 p62_11Moves := dagMovesOfCheck (by decide +kernel)
def p62_11Sample : DagSample := (0,0)
def p62_11Tags : Nat → List DagSignals := fun _ => []
def p62_11Check := dagCheckNode p62_11Mask p62_11Goal none (dagKnownCloses p62_11Goal p62_11Cuts) 0 p62_11States p62_11Moves p62_11Links p62_11Sample p62_11Tags
def p62_11RootAt (token : Nat) : Bool :=
  let s := rootState p62_11Stock 8 token
  !dagAllowedRoot p62_11Witnesses s.2.1 || dagLocal p62_11Mask p62_11Goal none (dagKnownCloses p62_11Goal p62_11Cuts) s ||
  dagRef 0 p62_11States p62_11Moves p62_11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_11RootAll_0 : treeBlock 0 64 p62_11RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_11RootAll_64 : treeBlock 64 64 p62_11RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_11RootAll_128 : treeBlock 128 64 p62_11RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_11RootAll_192 : treeBlock 192 64 p62_11RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_11RootAll_m1_0 : treeBlock 0 128 p62_11RootAt = true := @treeBlock_merge 0 64 64 p62_11RootAt p62_11RootAll_0 p62_11RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_11RootAll_m1_128 : treeBlock 128 128 p62_11RootAt = true := @treeBlock_merge 128 64 64 p62_11RootAt p62_11RootAll_128 p62_11RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_11RootAll_m2_0 : treeBlock 0 256 p62_11RootAt = true := @treeBlock_merge 0 128 128 p62_11RootAt p62_11RootAll_m1_0 p62_11RootAll_m1_128
theorem p62_11RootAll : treeBlock 0 256 p62_11RootAt = true := p62_11RootAll_m2_0
theorem p62_11NodeAll : treeBlock 0 0 p62_11Check = true := rfl
theorem p62_11Roots : dagCheckRoots p62_11Mask p62_11Goal none (dagKnownCloses p62_11Goal p62_11Cuts) p62_11Witnesses (dagRef 0 p62_11States p62_11Moves p62_11Links 0) p62_11Stock 8 = true := p62_11RootAll
theorem p62_11Known : Known p62_11Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p30_11Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_11Lower : Lower p62_11Mask p62_11Stock p62_11Goal 9 := by
  apply lowerDag _ _ _ _ p62_11Autos _ _ _ p62_11Known _ p62_11Roots p62_11NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p62_11Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p62_15Mask : Word := 0x3cf3cf3c0
abbrev p62_15Goal : Word := targetWord &&& p62_15Mask
def p62_15Stock := projectDAGStock p62_15Mask sBase [1, 2, 3, 4, 5, 6, 7, 8, 9]
def p62_15Fact : Bound := (p62_15Mask,p62_15Stock,10,p62_15Goal)
def p62_15Witnesses := unpackWitnesses p62_15Stock []
def p62_15Cuts : List Bound := [p62_11Fact]
def p62_15Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p62_15Data : Forest := fun _ => (0,0)
def p62_15States := dagTrace p62_15Mask p62_15Stock 9 p62_15Data
def p62_15MoveCert : List (DagMoveRecord 256) := []
def p62_15Moves := dagMoves p62_15MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_15Autos : DagMovesOK p62_15Mask p62_15Goal 256 p62_15Moves := dagMovesOfCheck (by decide +kernel)
def p62_15Sample : DagSample := (0,0)
def p62_15Tags : Nat → List DagSignals := fun _ => []
def p62_15Check := dagCheckNode p62_15Mask p62_15Goal none (dagKnownCloses p62_15Goal p62_15Cuts) 0 p62_15States p62_15Moves p62_15Links p62_15Sample p62_15Tags
def p62_15RootAt (token : Nat) : Bool :=
  let s := rootState p62_15Stock 9 token
  !dagAllowedRoot p62_15Witnesses s.2.1 || dagLocal p62_15Mask p62_15Goal none (dagKnownCloses p62_15Goal p62_15Cuts) s ||
  dagRef 0 p62_15States p62_15Moves p62_15Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_15RootAll_0 : treeBlock 0 64 p62_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_15RootAll_64 : treeBlock 64 64 p62_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_15RootAll_128 : treeBlock 128 64 p62_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_15RootAll_192 : treeBlock 192 64 p62_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_15RootAll_256 : treeBlock 256 64 p62_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_15RootAll_320 : treeBlock 320 64 p62_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_15RootAll_384 : treeBlock 384 64 p62_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_15RootAll_448 : treeBlock 448 64 p62_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_15RootAll_m1_0 : treeBlock 0 128 p62_15RootAt = true := @treeBlock_merge 0 64 64 p62_15RootAt p62_15RootAll_0 p62_15RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_15RootAll_m1_128 : treeBlock 128 128 p62_15RootAt = true := @treeBlock_merge 128 64 64 p62_15RootAt p62_15RootAll_128 p62_15RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_15RootAll_m1_256 : treeBlock 256 128 p62_15RootAt = true := @treeBlock_merge 256 64 64 p62_15RootAt p62_15RootAll_256 p62_15RootAll_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_15RootAll_m1_384 : treeBlock 384 128 p62_15RootAt = true := @treeBlock_merge 384 64 64 p62_15RootAt p62_15RootAll_384 p62_15RootAll_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_15RootAll_m2_0 : treeBlock 0 256 p62_15RootAt = true := @treeBlock_merge 0 128 128 p62_15RootAt p62_15RootAll_m1_0 p62_15RootAll_m1_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_15RootAll_m2_256 : treeBlock 256 256 p62_15RootAt = true := @treeBlock_merge 256 128 128 p62_15RootAt p62_15RootAll_m1_256 p62_15RootAll_m1_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_15RootAll_m3_0 : treeBlock 0 512 p62_15RootAt = true := @treeBlock_merge 0 256 256 p62_15RootAt p62_15RootAll_m2_0 p62_15RootAll_m2_256
theorem p62_15RootAll : treeBlock 0 512 p62_15RootAt = true := p62_15RootAll_m3_0
theorem p62_15NodeAll : treeBlock 0 0 p62_15Check = true := rfl
theorem p62_15Roots : dagCheckRoots p62_15Mask p62_15Goal none (dagKnownCloses p62_15Goal p62_15Cuts) p62_15Witnesses (dagRef 0 p62_15States p62_15Moves p62_15Links 0) p62_15Stock 9 = true := p62_15RootAll
theorem p62_15Known : Known p62_15Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p62_11Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_15Lower : Lower p62_15Mask p62_15Stock p62_15Goal 10 := by
  apply lowerDag _ _ _ _ p62_15Autos _ _ _ p62_15Known _ p62_15Roots p62_15NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p62_15Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p14_19Mask : Word := 0x4d34c0
abbrev p14_19Goal : Word := targetWord &&& p14_19Mask
def p14_19Stock := projectDAGStock p14_19Mask sBase [1, 2, 3, 6, 7, 10]
def p14_19Fact : Bound := (p14_19Mask,p14_19Stock,7,p14_19Goal)
def p14_19Witnesses := unpackWitnesses p14_19Stock []
def p14_19Cuts : List Bound := []
def p14_19Links : DagLinks := dagLookupLinks 0x5902c81640b205902c81640b205886c035e1ae0d702b815c0ae05702b05561aa0d4869c54c1a50d2068c3441a10d0828414209f14f827c13e09e0ce86703342990cc066012c2950c90e3c7164891438a145062820bf8df82fa17b13d81e82ee3741b88db48d626913389982ca1640b185882c406202f8d782ba15b12c89548a624f224991488243469794ac85222330f147043421528890060001 0x2e00e5d01cba021700a2e8145c01cba039700a2d8085a028b603968ca2d80e5b628b403968042d01459028b00393c0d208084800c7a6615c042b00848018a2068fc072080e3c0349c050ec072b8155601e9001d54cd2a1944c034a402154cd2500e5431ca605148ca2501a510349e031400728c9a506287e651000d270144d0349e031300c27314cd3299804b30cd258144a01c906390c0d24814486288a069100a2380e466288a0690cc7220144333484039040720b144003480068fc0a1f8153c01e7c01cf58a1e00e3d32476020f18d1d98e3333474630ac100c00e3932838038c4ca098202703424038e0c79a18eb031c6e06cd80a9080d356284a080800c0b814349345e66090100b01a3393664c54c58a583142f3255206ca00d5181a1b02a34052540a0880f2000e5ec68b8d0169942204058020ae50153141832852068a0d00c81a276294c652940d9201aa30344404a858a1019a1f0403c05074070e3141b0343466864100c19b1331e2e054580a4a8141493c26c8048c708814109421ec54398a46b140c3361666a28cd04992880420e0821810028190402a06052080a0080f0003f 13 5 12 7 0 6
def p14_19Data : Forest := fun i => decodeNode 7 19 0x7260144b6288c0510c0a1f80e3f02a6203cc4cd1798e2e0285c650b64d153142a0184ec5290ca5219a23028460388c0a113142101c42c50800d100141f3343c038798a0e01a1a02a2c01c58c909b1a1231c2463044ca0818f0e0361c054398a06c9a0c93616c542d8a45b140b6341468028ca050080a94012c50240d049a0086290e6521c0d8381a870340e04a1d8a0319a060400c050180703314050340a66810100219b0302a060520c0a01c9e0264004638080a014a10162a02c52058a0099b013350266804c9408210104102080040c80815010290205004078081f80 i
def p14_19States := dagTrace p14_19Mask p14_19Stock 6 p14_19Data
def p14_19MoveCert : List (DagMoveRecord 256) := []
def p14_19Moves := dagMoves p14_19MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_19Autos : DagMovesOK p14_19Mask p14_19Goal 256 p14_19Moves := dagMovesOfCheck (by decide +kernel)
def p14_19Sample : DagSample := (0xc16090301a07068402413050581407068301a13090581410,11)
def p14_19Tags := dagTraceTags p14_19Mask 11 (dagTagBases p14_19Stock 0x25195441119944910 0x1898cc84908c6431 11) 6 p14_19Data
def p14_19Check := dagCheckNode p14_19Mask p14_19Goal none (dagKnownCloses p14_19Goal p14_19Cuts) 94 p14_19States p14_19Moves p14_19Links p14_19Sample p14_19Tags
def p14_19RootAt (token : Nat) : Bool :=
  let s := rootState p14_19Stock 6 token
  !dagAllowedRoot p14_19Witnesses s.2.1 || dagLocal p14_19Mask p14_19Goal none (dagKnownCloses p14_19Goal p14_19Cuts) s ||
  dagRef 94 p14_19States p14_19Moves p14_19Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_19RootAll_0 : treeBlock 0 64 p14_19RootAt = true := by decide +kernel
theorem p14_19RootAll : treeBlock 0 64 p14_19RootAt = true := p14_19RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_19NodeAll_0 : treeBlock 0 16 p14_19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_19NodeAll_16 : treeBlock 16 16 p14_19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_19NodeAll_32 : treeBlock 32 16 p14_19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_19NodeAll_48 : treeBlock 48 16 p14_19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_19NodeAll_64 : treeBlock 64 16 p14_19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_19NodeAll_80 : treeBlock 80 14 p14_19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_19NodeAll_m1_0 : treeBlock 0 32 p14_19Check = true := @treeBlock_merge 0 16 16 p14_19Check p14_19NodeAll_0 p14_19NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_19NodeAll_m1_32 : treeBlock 32 32 p14_19Check = true := @treeBlock_merge 32 16 16 p14_19Check p14_19NodeAll_32 p14_19NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_19NodeAll_m1_64 : treeBlock 64 30 p14_19Check = true := @treeBlock_merge 64 16 14 p14_19Check p14_19NodeAll_64 p14_19NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_19NodeAll_m2_0 : treeBlock 0 64 p14_19Check = true := @treeBlock_merge 0 32 32 p14_19Check p14_19NodeAll_m1_0 p14_19NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_19NodeAll_m3_0 : treeBlock 0 94 p14_19Check = true := @treeBlock_merge 0 64 30 p14_19Check p14_19NodeAll_m2_0 p14_19NodeAll_m1_64
theorem p14_19NodeAll : treeBlock 0 94 p14_19Check = true := p14_19NodeAll_m3_0
theorem p14_19Roots : dagCheckRoots p14_19Mask p14_19Goal none (dagKnownCloses p14_19Goal p14_19Cuts) p14_19Witnesses (dagRef 94 p14_19States p14_19Moves p14_19Links 0) p14_19Stock 6 = true := p14_19RootAll
theorem p14_19Known : Known p14_19Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_19Lower : Lower p14_19Mask p14_19Stock p14_19Goal 7 := by
  apply lowerDag _ _ _ _ p14_19Autos _ _ _ p14_19Known _ p14_19Roots p14_19NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p30_19Mask : Word := 0x134d34c0
abbrev p30_19Goal : Word := targetWord &&& p30_19Mask
def p30_19Stock := projectDAGStock p30_19Mask sBase [1, 2, 3, 4, 6, 7, 10]
def p30_19Fact : Bound := (p30_19Mask,p30_19Stock,8,p30_19Goal)
def p30_19Witnesses := unpackWitnesses p30_19Stock []
def p30_19Cuts : List Bound := [p14_19Fact]
def p30_19Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p30_19Data : Forest := fun _ => (0,0)
def p30_19States := dagTrace p30_19Mask p30_19Stock 7 p30_19Data
def p30_19MoveCert : List (DagMoveRecord 256) := []
def p30_19Moves := dagMoves p30_19MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_19Autos : DagMovesOK p30_19Mask p30_19Goal 256 p30_19Moves := dagMovesOfCheck (by decide +kernel)
def p30_19Sample : DagSample := (0,0)
def p30_19Tags : Nat → List DagSignals := fun _ => []
def p30_19Check := dagCheckNode p30_19Mask p30_19Goal none (dagKnownCloses p30_19Goal p30_19Cuts) 0 p30_19States p30_19Moves p30_19Links p30_19Sample p30_19Tags
def p30_19RootAt (token : Nat) : Bool :=
  let s := rootState p30_19Stock 7 token
  !dagAllowedRoot p30_19Witnesses s.2.1 || dagLocal p30_19Mask p30_19Goal none (dagKnownCloses p30_19Goal p30_19Cuts) s ||
  dagRef 0 p30_19States p30_19Moves p30_19Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_19RootAll_0 : treeBlock 0 64 p30_19RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_19RootAll_64 : treeBlock 64 64 p30_19RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_19RootAll_m1_0 : treeBlock 0 128 p30_19RootAt = true := @treeBlock_merge 0 64 64 p30_19RootAt p30_19RootAll_0 p30_19RootAll_64
theorem p30_19RootAll : treeBlock 0 128 p30_19RootAt = true := p30_19RootAll_m1_0
theorem p30_19NodeAll : treeBlock 0 0 p30_19Check = true := rfl
theorem p30_19Roots : dagCheckRoots p30_19Mask p30_19Goal none (dagKnownCloses p30_19Goal p30_19Cuts) p30_19Witnesses (dagRef 0 p30_19States p30_19Moves p30_19Links 0) p30_19Stock 7 = true := p30_19RootAll
theorem p30_19Known : Known p30_19Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p14_19Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_19Lower : Lower p30_19Mask p30_19Stock p30_19Goal 8 := by
  apply lowerDag _ _ _ _ p30_19Autos _ _ _ p30_19Known _ p30_19Roots p30_19NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p30_19Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p62_19Mask : Word := 0x4d34d34c0
abbrev p62_19Goal : Word := targetWord &&& p62_19Mask
def p62_19Stock := projectDAGStock p62_19Mask sBase [1, 2, 3, 4, 5, 6, 7, 10]
def p62_19Fact : Bound := (p62_19Mask,p62_19Stock,9,p62_19Goal)
def p62_19Witnesses := unpackWitnesses p62_19Stock []
def p62_19Cuts : List Bound := [p30_19Fact]
def p62_19Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p62_19Data : Forest := fun _ => (0,0)
def p62_19States := dagTrace p62_19Mask p62_19Stock 8 p62_19Data
def p62_19MoveCert : List (DagMoveRecord 256) := []
def p62_19Moves := dagMoves p62_19MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_19Autos : DagMovesOK p62_19Mask p62_19Goal 256 p62_19Moves := dagMovesOfCheck (by decide +kernel)
def p62_19Sample : DagSample := (0,0)
def p62_19Tags : Nat → List DagSignals := fun _ => []
def p62_19Check := dagCheckNode p62_19Mask p62_19Goal none (dagKnownCloses p62_19Goal p62_19Cuts) 0 p62_19States p62_19Moves p62_19Links p62_19Sample p62_19Tags
def p62_19RootAt (token : Nat) : Bool :=
  let s := rootState p62_19Stock 8 token
  !dagAllowedRoot p62_19Witnesses s.2.1 || dagLocal p62_19Mask p62_19Goal none (dagKnownCloses p62_19Goal p62_19Cuts) s ||
  dagRef 0 p62_19States p62_19Moves p62_19Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_19RootAll_0 : treeBlock 0 64 p62_19RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_19RootAll_64 : treeBlock 64 64 p62_19RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_19RootAll_128 : treeBlock 128 64 p62_19RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_19RootAll_192 : treeBlock 192 64 p62_19RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_19RootAll_m1_0 : treeBlock 0 128 p62_19RootAt = true := @treeBlock_merge 0 64 64 p62_19RootAt p62_19RootAll_0 p62_19RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_19RootAll_m1_128 : treeBlock 128 128 p62_19RootAt = true := @treeBlock_merge 128 64 64 p62_19RootAt p62_19RootAll_128 p62_19RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_19RootAll_m2_0 : treeBlock 0 256 p62_19RootAt = true := @treeBlock_merge 0 128 128 p62_19RootAt p62_19RootAll_m1_0 p62_19RootAll_m1_128
theorem p62_19RootAll : treeBlock 0 256 p62_19RootAt = true := p62_19RootAll_m2_0
theorem p62_19NodeAll : treeBlock 0 0 p62_19Check = true := rfl
theorem p62_19Roots : dagCheckRoots p62_19Mask p62_19Goal none (dagKnownCloses p62_19Goal p62_19Cuts) p62_19Witnesses (dagRef 0 p62_19States p62_19Moves p62_19Links 0) p62_19Stock 8 = true := p62_19RootAll
theorem p62_19Known : Known p62_19Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p30_19Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_19Lower : Lower p62_19Mask p62_19Stock p62_19Goal 9 := by
  apply lowerDag _ _ _ _ p62_19Autos _ _ _ p62_19Known _ p62_19Roots p62_19NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p62_19Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p62_23Mask : Word := 0x5d75d75c0
abbrev p62_23Goal : Word := targetWord &&& p62_23Mask
def p62_23Stock := projectDAGStock p62_23Mask sBase [1, 2, 3, 4, 5, 6, 7, 8, 10]
def p62_23Fact : Bound := (p62_23Mask,p62_23Stock,10,p62_23Goal)
def p62_23Witnesses := unpackWitnesses p62_23Stock []
def p62_23Cuts : List Bound := [p62_19Fact]
def p62_23Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p62_23Data : Forest := fun _ => (0,0)
def p62_23States := dagTrace p62_23Mask p62_23Stock 9 p62_23Data
def p62_23MoveCert : List (DagMoveRecord 256) := []
def p62_23Moves := dagMoves p62_23MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_23Autos : DagMovesOK p62_23Mask p62_23Goal 256 p62_23Moves := dagMovesOfCheck (by decide +kernel)
def p62_23Sample : DagSample := (0,0)
def p62_23Tags : Nat → List DagSignals := fun _ => []
def p62_23Check := dagCheckNode p62_23Mask p62_23Goal none (dagKnownCloses p62_23Goal p62_23Cuts) 0 p62_23States p62_23Moves p62_23Links p62_23Sample p62_23Tags
def p62_23RootAt (token : Nat) : Bool :=
  let s := rootState p62_23Stock 9 token
  !dagAllowedRoot p62_23Witnesses s.2.1 || dagLocal p62_23Mask p62_23Goal none (dagKnownCloses p62_23Goal p62_23Cuts) s ||
  dagRef 0 p62_23States p62_23Moves p62_23Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_23RootAll_0 : treeBlock 0 64 p62_23RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_23RootAll_64 : treeBlock 64 64 p62_23RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_23RootAll_128 : treeBlock 128 64 p62_23RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_23RootAll_192 : treeBlock 192 64 p62_23RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_23RootAll_256 : treeBlock 256 64 p62_23RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_23RootAll_320 : treeBlock 320 64 p62_23RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_23RootAll_384 : treeBlock 384 64 p62_23RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_23RootAll_448 : treeBlock 448 64 p62_23RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_23RootAll_m1_0 : treeBlock 0 128 p62_23RootAt = true := @treeBlock_merge 0 64 64 p62_23RootAt p62_23RootAll_0 p62_23RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_23RootAll_m1_128 : treeBlock 128 128 p62_23RootAt = true := @treeBlock_merge 128 64 64 p62_23RootAt p62_23RootAll_128 p62_23RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_23RootAll_m1_256 : treeBlock 256 128 p62_23RootAt = true := @treeBlock_merge 256 64 64 p62_23RootAt p62_23RootAll_256 p62_23RootAll_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_23RootAll_m1_384 : treeBlock 384 128 p62_23RootAt = true := @treeBlock_merge 384 64 64 p62_23RootAt p62_23RootAll_384 p62_23RootAll_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_23RootAll_m2_0 : treeBlock 0 256 p62_23RootAt = true := @treeBlock_merge 0 128 128 p62_23RootAt p62_23RootAll_m1_0 p62_23RootAll_m1_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_23RootAll_m2_256 : treeBlock 256 256 p62_23RootAt = true := @treeBlock_merge 256 128 128 p62_23RootAt p62_23RootAll_m1_256 p62_23RootAll_m1_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_23RootAll_m3_0 : treeBlock 0 512 p62_23RootAt = true := @treeBlock_merge 0 256 256 p62_23RootAt p62_23RootAll_m2_0 p62_23RootAll_m2_256
theorem p62_23RootAll : treeBlock 0 512 p62_23RootAt = true := p62_23RootAll_m3_0
theorem p62_23NodeAll : treeBlock 0 0 p62_23Check = true := rfl
theorem p62_23Roots : dagCheckRoots p62_23Mask p62_23Goal none (dagKnownCloses p62_23Goal p62_23Cuts) p62_23Witnesses (dagRef 0 p62_23States p62_23Moves p62_23Links 0) p62_23Stock 9 = true := p62_23RootAll
theorem p62_23Known : Known p62_23Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p62_19Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_23Lower : Lower p62_23Mask p62_23Stock p62_23Goal 10 := by
  apply lowerDag _ _ _ _ p62_23Autos _ _ _ p62_23Known _ p62_23Roots p62_23NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p62_23Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p62_27Mask : Word := 0x6db6db6c0
abbrev p62_27Goal : Word := targetWord &&& p62_27Mask
def p62_27Stock := projectDAGStock p62_27Mask sBase [1, 2, 3, 4, 5, 6, 7, 9, 10]
def p62_27Fact : Bound := (p62_27Mask,p62_27Stock,10,p62_27Goal)
def p62_27Witnesses := unpackWitnesses p62_27Stock []
def p62_27Cuts : List Bound := [p62_11Fact]
def p62_27Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p62_27Data : Forest := fun _ => (0,0)
def p62_27States := dagTrace p62_27Mask p62_27Stock 9 p62_27Data
def p62_27MoveCert : List (DagMoveRecord 256) := []
def p62_27Moves := dagMoves p62_27MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_27Autos : DagMovesOK p62_27Mask p62_27Goal 256 p62_27Moves := dagMovesOfCheck (by decide +kernel)
def p62_27Sample : DagSample := (0,0)
def p62_27Tags : Nat → List DagSignals := fun _ => []
def p62_27Check := dagCheckNode p62_27Mask p62_27Goal none (dagKnownCloses p62_27Goal p62_27Cuts) 0 p62_27States p62_27Moves p62_27Links p62_27Sample p62_27Tags
def p62_27RootAt (token : Nat) : Bool :=
  let s := rootState p62_27Stock 9 token
  !dagAllowedRoot p62_27Witnesses s.2.1 || dagLocal p62_27Mask p62_27Goal none (dagKnownCloses p62_27Goal p62_27Cuts) s ||
  dagRef 0 p62_27States p62_27Moves p62_27Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_27RootAll_0 : treeBlock 0 64 p62_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_27RootAll_64 : treeBlock 64 64 p62_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_27RootAll_128 : treeBlock 128 64 p62_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_27RootAll_192 : treeBlock 192 64 p62_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_27RootAll_256 : treeBlock 256 64 p62_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_27RootAll_320 : treeBlock 320 64 p62_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_27RootAll_384 : treeBlock 384 64 p62_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_27RootAll_448 : treeBlock 448 64 p62_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_27RootAll_m1_0 : treeBlock 0 128 p62_27RootAt = true := @treeBlock_merge 0 64 64 p62_27RootAt p62_27RootAll_0 p62_27RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_27RootAll_m1_128 : treeBlock 128 128 p62_27RootAt = true := @treeBlock_merge 128 64 64 p62_27RootAt p62_27RootAll_128 p62_27RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_27RootAll_m1_256 : treeBlock 256 128 p62_27RootAt = true := @treeBlock_merge 256 64 64 p62_27RootAt p62_27RootAll_256 p62_27RootAll_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_27RootAll_m1_384 : treeBlock 384 128 p62_27RootAt = true := @treeBlock_merge 384 64 64 p62_27RootAt p62_27RootAll_384 p62_27RootAll_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_27RootAll_m2_0 : treeBlock 0 256 p62_27RootAt = true := @treeBlock_merge 0 128 128 p62_27RootAt p62_27RootAll_m1_0 p62_27RootAll_m1_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_27RootAll_m2_256 : treeBlock 256 256 p62_27RootAt = true := @treeBlock_merge 256 128 128 p62_27RootAt p62_27RootAll_m1_256 p62_27RootAll_m1_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_27RootAll_m3_0 : treeBlock 0 512 p62_27RootAt = true := @treeBlock_merge 0 256 256 p62_27RootAt p62_27RootAll_m2_0 p62_27RootAll_m2_256
theorem p62_27RootAll : treeBlock 0 512 p62_27RootAt = true := p62_27RootAll_m3_0
theorem p62_27NodeAll : treeBlock 0 0 p62_27Check = true := rfl
theorem p62_27Roots : dagCheckRoots p62_27Mask p62_27Goal none (dagKnownCloses p62_27Goal p62_27Cuts) p62_27Witnesses (dagRef 0 p62_27States p62_27Moves p62_27Links 0) p62_27Stock 9 = true := p62_27RootAll
theorem p62_27Known : Known p62_27Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p62_11Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_27Lower : Lower p62_27Mask p62_27Stock p62_27Goal 10 := by
  apply lowerDag _ _ _ _ p62_27Autos _ _ _ p62_27Known _ p62_27Roots p62_27NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p62_27Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p22_28Mask : Word := 0x1c01c700
abbrev p22_28Goal : Word := targetWord &&& p22_28Mask
def p22_28Stock := projectDAGStock p22_28Mask sBase [1, 2, 4, 8, 9, 10]
def p22_28Fact : Bound := (p22_28Mask,p22_28Stock,7,p22_28Goal)
def p22_28Witnesses := unpackWitnesses p22_28Stock []
def p22_28Cuts : List Bound := []
def p22_28Links : DagLinks := dagLookupLinks 0x5882c41620b105882c41601b005802c015e1ae0d686b41562ab05582ac1560ab05506a43520a90538a983482a30d1068434019f0cf827c13e09e0ce86703342990cb8a545262920c9024051e18c1c48e149081830c1060810407f1be89f02f61781bb85d82ea1731380dc00de16c1b48d948c626112f89782ba15b12c89548a624f2249910a8043c217b4b4456226291108043461528890060001 0x5b010b40396c072d0145d028b80396c072d0145b028b403964042c0145901cb063964072cb1458010b0c51280d2b0084300c7a66154042a008533349003948c72b81451328900690c062701a4c01cac050f00d238143b01caa0555007a180753334a4651140d288085001ca0c692c0d261953c31e9e01b380d2500c4d01c980513a4d26b1a4c334960692c0d23814460349403114cd248144801c8a0611d8a63194c502586638fc0d220144363484069000a1f00e3f31c84051058d200143f9347c020f0071eb1a3d32476020f24d1d994303347463094101180e2f31c72068b8ca0a0201f03424038e0c79898ead31c6e06cd80a8c80d2c6346a680d0ca0e8203301064c80a0100e01a1802463280b0cf138201b0346126abd8d9731aad63458662a80d9481aa603444054840a4d0141101e3001cad901501429334400808ccd8a18f2802a4e052980a12e202464046680880a1099a200403ec6a78cd4e8189c02a36052680a0cb20183282e080580d0a80e14c4026c7848cd0880e10c411ec84399046b200c33d1665428ca44994080420e08218100281b040350606808098080f0003f 13 5 12 7 0 6
def p22_28Data : Forest := fun i => decodeNode 7 19 0xa2800e500288c039198a20b143f0286a050c00a9700f2e3345a650b40416b1a2b00d4f2688d8d1199a23034420307c0a0f00e1e629366526c094d8141a63432050618d0b814179342c02058c909c9a1232824630440d0818f0e0361c05438d0069940d0101ac80325005c9a8a63614c6a298d051988a6401205024cd04015070290e0501f1003320063400c05018cd02820056350866a100c42015040290805011900199403040060680c0701e200263c046680807016208164202c8205900099e8132a0265204ca008210104102080040d8081a810340204c04078081f80 i
def p22_28States := dagTrace p22_28Mask p22_28Stock 6 p22_28Data
def p22_28MoveCert : List (DagMoveRecord 256) := []
def p22_28Moves := dagMoves p22_28MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_28Autos : DagMovesOK p22_28Mask p22_28Goal 256 p22_28Moves := dagMovesOfCheck (by decide +kernel)
def p22_28Sample : DagSample := (0x141b0e0401c080703c381a0486c1c10048201c1a0e06c120f,11)
def p22_28Tags := dagTraceTags p22_28Mask 11 (dagTagBases p22_28Stock 0x1084a329919948908 0x321029328908ca429 11) 6 p22_28Data
def p22_28Check := dagCheckNode p22_28Mask p22_28Goal none (dagKnownCloses p22_28Goal p22_28Cuts) 94 p22_28States p22_28Moves p22_28Links p22_28Sample p22_28Tags
def p22_28RootAt (token : Nat) : Bool :=
  let s := rootState p22_28Stock 6 token
  !dagAllowedRoot p22_28Witnesses s.2.1 || dagLocal p22_28Mask p22_28Goal none (dagKnownCloses p22_28Goal p22_28Cuts) s ||
  dagRef 94 p22_28States p22_28Moves p22_28Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_28RootAll_0 : treeBlock 0 64 p22_28RootAt = true := by decide +kernel
theorem p22_28RootAll : treeBlock 0 64 p22_28RootAt = true := p22_28RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_28NodeAll_0 : treeBlock 0 16 p22_28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_28NodeAll_16 : treeBlock 16 16 p22_28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_28NodeAll_32 : treeBlock 32 16 p22_28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_28NodeAll_48 : treeBlock 48 16 p22_28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_28NodeAll_64 : treeBlock 64 16 p22_28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_28NodeAll_80 : treeBlock 80 14 p22_28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_28NodeAll_m1_0 : treeBlock 0 32 p22_28Check = true := @treeBlock_merge 0 16 16 p22_28Check p22_28NodeAll_0 p22_28NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_28NodeAll_m1_32 : treeBlock 32 32 p22_28Check = true := @treeBlock_merge 32 16 16 p22_28Check p22_28NodeAll_32 p22_28NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_28NodeAll_m1_64 : treeBlock 64 30 p22_28Check = true := @treeBlock_merge 64 16 14 p22_28Check p22_28NodeAll_64 p22_28NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_28NodeAll_m2_0 : treeBlock 0 64 p22_28Check = true := @treeBlock_merge 0 32 32 p22_28Check p22_28NodeAll_m1_0 p22_28NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_28NodeAll_m3_0 : treeBlock 0 94 p22_28Check = true := @treeBlock_merge 0 64 30 p22_28Check p22_28NodeAll_m2_0 p22_28NodeAll_m1_64
theorem p22_28NodeAll : treeBlock 0 94 p22_28Check = true := p22_28NodeAll_m3_0
theorem p22_28Roots : dagCheckRoots p22_28Mask p22_28Goal none (dagKnownCloses p22_28Goal p22_28Cuts) p22_28Witnesses (dagRef 94 p22_28States p22_28Moves p22_28Links 0) p22_28Stock 6 = true := p22_28RootAll
theorem p22_28Known : Known p22_28Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_28Lower : Lower p22_28Mask p22_28Stock p22_28Goal 7 := by
  apply lowerDag _ _ _ _ p22_28Autos _ _ _ p22_28Known _ p22_28Roots p22_28NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p30_28Mask : Word := 0x1c71c700
abbrev p30_28Goal : Word := targetWord &&& p30_28Mask
def p30_28Stock := projectDAGStock p30_28Mask sBase [1, 2, 3, 4, 8, 9, 10]
def p30_28Fact : Bound := (p30_28Mask,p30_28Stock,8,p30_28Goal)
def p30_28Witnesses := unpackWitnesses p30_28Stock []
def p30_28Cuts : List Bound := [p22_28Fact]
def p30_28Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p30_28Data : Forest := fun _ => (0,0)
def p30_28States := dagTrace p30_28Mask p30_28Stock 7 p30_28Data
def p30_28MoveCert : List (DagMoveRecord 256) := []
def p30_28Moves := dagMoves p30_28MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_28Autos : DagMovesOK p30_28Mask p30_28Goal 256 p30_28Moves := dagMovesOfCheck (by decide +kernel)
def p30_28Sample : DagSample := (0,0)
def p30_28Tags : Nat → List DagSignals := fun _ => []
def p30_28Check := dagCheckNode p30_28Mask p30_28Goal none (dagKnownCloses p30_28Goal p30_28Cuts) 0 p30_28States p30_28Moves p30_28Links p30_28Sample p30_28Tags
def p30_28RootAt (token : Nat) : Bool :=
  let s := rootState p30_28Stock 7 token
  !dagAllowedRoot p30_28Witnesses s.2.1 || dagLocal p30_28Mask p30_28Goal none (dagKnownCloses p30_28Goal p30_28Cuts) s ||
  dagRef 0 p30_28States p30_28Moves p30_28Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_28RootAll_0 : treeBlock 0 64 p30_28RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_28RootAll_64 : treeBlock 64 64 p30_28RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_28RootAll_m1_0 : treeBlock 0 128 p30_28RootAt = true := @treeBlock_merge 0 64 64 p30_28RootAt p30_28RootAll_0 p30_28RootAll_64
theorem p30_28RootAll : treeBlock 0 128 p30_28RootAt = true := p30_28RootAll_m1_0
theorem p30_28NodeAll : treeBlock 0 0 p30_28Check = true := rfl
theorem p30_28Roots : dagCheckRoots p30_28Mask p30_28Goal none (dagKnownCloses p30_28Goal p30_28Cuts) p30_28Witnesses (dagRef 0 p30_28States p30_28Moves p30_28Links 0) p30_28Stock 7 = true := p30_28RootAll
theorem p30_28Known : Known p30_28Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p22_28Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_28Lower : Lower p30_28Mask p30_28Stock p30_28Goal 8 := by
  apply lowerDag _ _ _ _ p30_28Autos _ _ _ p30_28Known _ p30_28Roots p30_28NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p30_28Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p62_28Mask : Word := 0x71c71c700
abbrev p62_28Goal : Word := targetWord &&& p62_28Mask
def p62_28Stock := projectDAGStock p62_28Mask sBase [1, 2, 3, 4, 5, 8, 9, 10]
def p62_28Fact : Bound := (p62_28Mask,p62_28Stock,9,p62_28Goal)
def p62_28Witnesses := unpackWitnesses p62_28Stock []
def p62_28Cuts : List Bound := [p30_28Fact]
def p62_28Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p62_28Data : Forest := fun _ => (0,0)
def p62_28States := dagTrace p62_28Mask p62_28Stock 8 p62_28Data
def p62_28MoveCert : List (DagMoveRecord 256) := []
def p62_28Moves := dagMoves p62_28MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_28Autos : DagMovesOK p62_28Mask p62_28Goal 256 p62_28Moves := dagMovesOfCheck (by decide +kernel)
def p62_28Sample : DagSample := (0,0)
def p62_28Tags : Nat → List DagSignals := fun _ => []
def p62_28Check := dagCheckNode p62_28Mask p62_28Goal none (dagKnownCloses p62_28Goal p62_28Cuts) 0 p62_28States p62_28Moves p62_28Links p62_28Sample p62_28Tags
def p62_28RootAt (token : Nat) : Bool :=
  let s := rootState p62_28Stock 8 token
  !dagAllowedRoot p62_28Witnesses s.2.1 || dagLocal p62_28Mask p62_28Goal none (dagKnownCloses p62_28Goal p62_28Cuts) s ||
  dagRef 0 p62_28States p62_28Moves p62_28Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_28RootAll_0 : treeBlock 0 64 p62_28RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_28RootAll_64 : treeBlock 64 64 p62_28RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_28RootAll_128 : treeBlock 128 64 p62_28RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_28RootAll_192 : treeBlock 192 64 p62_28RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_28RootAll_m1_0 : treeBlock 0 128 p62_28RootAt = true := @treeBlock_merge 0 64 64 p62_28RootAt p62_28RootAll_0 p62_28RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_28RootAll_m1_128 : treeBlock 128 128 p62_28RootAt = true := @treeBlock_merge 128 64 64 p62_28RootAt p62_28RootAll_128 p62_28RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_28RootAll_m2_0 : treeBlock 0 256 p62_28RootAt = true := @treeBlock_merge 0 128 128 p62_28RootAt p62_28RootAll_m1_0 p62_28RootAll_m1_128
theorem p62_28RootAll : treeBlock 0 256 p62_28RootAt = true := p62_28RootAll_m2_0
theorem p62_28NodeAll : treeBlock 0 0 p62_28Check = true := rfl
theorem p62_28Roots : dagCheckRoots p62_28Mask p62_28Goal none (dagKnownCloses p62_28Goal p62_28Cuts) p62_28Witnesses (dagRef 0 p62_28States p62_28Moves p62_28Links 0) p62_28Stock 8 = true := p62_28RootAll
theorem p62_28Known : Known p62_28Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p30_28Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_28Lower : Lower p62_28Mask p62_28Stock p62_28Goal 9 := by
  apply lowerDag _ _ _ _ p62_28Autos _ _ _ p62_28Known _ p62_28Roots p62_28NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p62_28Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p62_29Mask : Word := 0x75d75d740
abbrev p62_29Goal : Word := targetWord &&& p62_29Mask
def p62_29Stock := projectDAGStock p62_29Mask sBase [1, 2, 3, 4, 5, 6, 8, 9, 10]
def p62_29Fact : Bound := (p62_29Mask,p62_29Stock,10,p62_29Goal)
def p62_29Witnesses := unpackWitnesses p62_29Stock []
def p62_29Cuts : List Bound := [p62_28Fact]
def p62_29Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p62_29Data : Forest := fun _ => (0,0)
def p62_29States := dagTrace p62_29Mask p62_29Stock 9 p62_29Data
def p62_29MoveCert : List (DagMoveRecord 256) := []
def p62_29Moves := dagMoves p62_29MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_29Autos : DagMovesOK p62_29Mask p62_29Goal 256 p62_29Moves := dagMovesOfCheck (by decide +kernel)
def p62_29Sample : DagSample := (0,0)
def p62_29Tags : Nat → List DagSignals := fun _ => []
def p62_29Check := dagCheckNode p62_29Mask p62_29Goal none (dagKnownCloses p62_29Goal p62_29Cuts) 0 p62_29States p62_29Moves p62_29Links p62_29Sample p62_29Tags
def p62_29RootAt (token : Nat) : Bool :=
  let s := rootState p62_29Stock 9 token
  !dagAllowedRoot p62_29Witnesses s.2.1 || dagLocal p62_29Mask p62_29Goal none (dagKnownCloses p62_29Goal p62_29Cuts) s ||
  dagRef 0 p62_29States p62_29Moves p62_29Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_29RootAll_0 : treeBlock 0 64 p62_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_29RootAll_64 : treeBlock 64 64 p62_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_29RootAll_128 : treeBlock 128 64 p62_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_29RootAll_192 : treeBlock 192 64 p62_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_29RootAll_256 : treeBlock 256 64 p62_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_29RootAll_320 : treeBlock 320 64 p62_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_29RootAll_384 : treeBlock 384 64 p62_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_29RootAll_448 : treeBlock 448 64 p62_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_29RootAll_m1_0 : treeBlock 0 128 p62_29RootAt = true := @treeBlock_merge 0 64 64 p62_29RootAt p62_29RootAll_0 p62_29RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_29RootAll_m1_128 : treeBlock 128 128 p62_29RootAt = true := @treeBlock_merge 128 64 64 p62_29RootAt p62_29RootAll_128 p62_29RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_29RootAll_m1_256 : treeBlock 256 128 p62_29RootAt = true := @treeBlock_merge 256 64 64 p62_29RootAt p62_29RootAll_256 p62_29RootAll_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_29RootAll_m1_384 : treeBlock 384 128 p62_29RootAt = true := @treeBlock_merge 384 64 64 p62_29RootAt p62_29RootAll_384 p62_29RootAll_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_29RootAll_m2_0 : treeBlock 0 256 p62_29RootAt = true := @treeBlock_merge 0 128 128 p62_29RootAt p62_29RootAll_m1_0 p62_29RootAll_m1_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_29RootAll_m2_256 : treeBlock 256 256 p62_29RootAt = true := @treeBlock_merge 256 128 128 p62_29RootAt p62_29RootAll_m1_256 p62_29RootAll_m1_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_29RootAll_m3_0 : treeBlock 0 512 p62_29RootAt = true := @treeBlock_merge 0 256 256 p62_29RootAt p62_29RootAll_m2_0 p62_29RootAll_m2_256
theorem p62_29RootAll : treeBlock 0 512 p62_29RootAt = true := p62_29RootAll_m3_0
theorem p62_29NodeAll : treeBlock 0 0 p62_29Check = true := rfl
theorem p62_29Roots : dagCheckRoots p62_29Mask p62_29Goal none (dagKnownCloses p62_29Goal p62_29Cuts) p62_29Witnesses (dagRef 0 p62_29States p62_29Moves p62_29Links 0) p62_29Stock 9 = true := p62_29RootAll
theorem p62_29Known : Known p62_29Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p62_28Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_29Lower : Lower p62_29Mask p62_29Stock p62_29Goal 10 := by
  apply lowerDag _ _ _ _ p62_29Autos _ _ _ p62_29Known _ p62_29Roots p62_29NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p62_29Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p14_26Mask : Word := 0x69a680
abbrev p14_26Goal : Word := targetWord &&& p14_26Mask
def p14_26Stock := projectDAGStock p14_26Mask sBase [1, 2, 3, 7, 9, 10]
def p14_26Fact : Bound := (p14_26Mask,p14_26Stock,7,p14_26Goal)
def p14_26Witnesses := unpackWitnesses p14_26Stock []
def p14_26Cuts : List Bound := []
def p14_26Links : DagLinks := dagLookupLinks 0x2c41620b105882c41620b00d802c015e1ae0d686b415a0ad05606ac3560ab0548aa41520a90538a983482a30d1068434019f0cf827c13e09e0ce86703342990cb8a545262920c9024051e18c1c48e149062820bf8df82fa17b13c0de00ee1741b985c82e21700b785bc0de06c1b48d948c626112f89782ba15b12c89548a624f2249910a8043c217b4ac852223310887c43451528890060001 0x5c010b603970072d8145c01cb6051700a2d80e5a028b203960042b8145801cb0039618a2b98e57010ae651380d240084300c7a66154042a008533349803948c72b01451328980690c062801a4601c90038f00d258143b01caa0555007a180753334a4651240d28808500349c0313c072849a4f6288c6511c0d258144a0349c03124cd268144c01c920612d8a65194c902590039218a2381a470348c05118ca9e18f4500d86638fc0d220144362882069000a1f00e4263482050fcc7200143f6347c020f0071eb143d32476020f18d1d98e3033474630ac100e80e2f31c72050b8ca0a0202703424038e0c79898ead31c6e06cd80a8c80d2c6346a680d0ca128203301064c6890100e01a1802463268b0cc118201b0346126cbd8a97314ad6285864aa40d9401aa2034400547c0a4d0141101e3001caf101531a1d33452050a0cd0f020276354c66a940c520152302944050858d100141f3343c08074cd8a18f1c02a36052680a0cb1a183282e080580d0a80e1494026c7848ca0880e10c421ec6c398d46b1a0c3311665428ca44994080420e08218100281b040350606808098080f0003f 13 5 12 7 0 6
def p14_26Data : Forest := fun i => decodeNode 7 19 0x144a01c94051180723314423287e050d40a9700f2e3345a650b40416c9a2a628540309c0a1300e26629466528c0951b14210343e6546c034d8141a62832c68600a0c014176342c02058c909b1a1231c24630440a0818f0e0361c05438d0069940d0101ac68324d05c9b0a62a14c52298a051928ac4012c68240a0499a086350e66a1c0c43815070290e0501d8d03014063340a08014cd820150402908050118d0199403040060680c0701ca00263c046500807016210163602c6a058d009988132a0265204ca008210104102080040d8081a810340204c04078081f80 i
def p14_26States := dagTrace p14_26Mask p14_26Stock 6 p14_26Data
def p14_26MoveCert : List (DagMoveRecord 256) := []
def p14_26Moves := dagMoves p14_26MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_26Autos : DagMovesOK p14_26Mask p14_26Goal 256 p14_26Moves := dagMovesOfCheck (by decide +kernel)
def p14_26Sample : DagSample := (0x12160a83c1a07068402a13050581a0f0501c1a130a8581410,11)
def p14_26Tags := dagTraceTags p14_26Mask 11 (dagTagBases p14_26Stock 0x251a1029919948908 0x14e42328908ca429 11) 6 p14_26Data
def p14_26Check := dagCheckNode p14_26Mask p14_26Goal none (dagKnownCloses p14_26Goal p14_26Cuts) 93 p14_26States p14_26Moves p14_26Links p14_26Sample p14_26Tags
def p14_26RootAt (token : Nat) : Bool :=
  let s := rootState p14_26Stock 6 token
  !dagAllowedRoot p14_26Witnesses s.2.1 || dagLocal p14_26Mask p14_26Goal none (dagKnownCloses p14_26Goal p14_26Cuts) s ||
  dagRef 93 p14_26States p14_26Moves p14_26Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_26RootAll_0 : treeBlock 0 64 p14_26RootAt = true := by decide +kernel
theorem p14_26RootAll : treeBlock 0 64 p14_26RootAt = true := p14_26RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_26NodeAll_0 : treeBlock 0 16 p14_26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_26NodeAll_16 : treeBlock 16 16 p14_26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_26NodeAll_32 : treeBlock 32 16 p14_26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_26NodeAll_48 : treeBlock 48 16 p14_26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_26NodeAll_64 : treeBlock 64 16 p14_26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_26NodeAll_80 : treeBlock 80 13 p14_26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_26NodeAll_m1_0 : treeBlock 0 32 p14_26Check = true := @treeBlock_merge 0 16 16 p14_26Check p14_26NodeAll_0 p14_26NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_26NodeAll_m1_32 : treeBlock 32 32 p14_26Check = true := @treeBlock_merge 32 16 16 p14_26Check p14_26NodeAll_32 p14_26NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_26NodeAll_m1_64 : treeBlock 64 29 p14_26Check = true := @treeBlock_merge 64 16 13 p14_26Check p14_26NodeAll_64 p14_26NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_26NodeAll_m2_0 : treeBlock 0 64 p14_26Check = true := @treeBlock_merge 0 32 32 p14_26Check p14_26NodeAll_m1_0 p14_26NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_26NodeAll_m3_0 : treeBlock 0 93 p14_26Check = true := @treeBlock_merge 0 64 29 p14_26Check p14_26NodeAll_m2_0 p14_26NodeAll_m1_64
theorem p14_26NodeAll : treeBlock 0 93 p14_26Check = true := p14_26NodeAll_m3_0
theorem p14_26Roots : dagCheckRoots p14_26Mask p14_26Goal none (dagKnownCloses p14_26Goal p14_26Cuts) p14_26Witnesses (dagRef 93 p14_26States p14_26Moves p14_26Links 0) p14_26Stock 6 = true := p14_26RootAll
theorem p14_26Known : Known p14_26Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_26Lower : Lower p14_26Mask p14_26Stock p14_26Goal 7 := by
  apply lowerDag _ _ _ _ p14_26Autos _ _ _ p14_26Known _ p14_26Roots p14_26NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p30_26Mask : Word := 0x1a69a680
abbrev p30_26Goal : Word := targetWord &&& p30_26Mask
def p30_26Stock := projectDAGStock p30_26Mask sBase [1, 2, 3, 4, 7, 9, 10]
def p30_26Fact : Bound := (p30_26Mask,p30_26Stock,8,p30_26Goal)
def p30_26Witnesses := unpackWitnesses p30_26Stock []
def p30_26Cuts : List Bound := [p14_26Fact]
def p30_26Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p30_26Data : Forest := fun _ => (0,0)
def p30_26States := dagTrace p30_26Mask p30_26Stock 7 p30_26Data
def p30_26MoveCert : List (DagMoveRecord 256) := []
def p30_26Moves := dagMoves p30_26MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_26Autos : DagMovesOK p30_26Mask p30_26Goal 256 p30_26Moves := dagMovesOfCheck (by decide +kernel)
def p30_26Sample : DagSample := (0,0)
def p30_26Tags : Nat → List DagSignals := fun _ => []
def p30_26Check := dagCheckNode p30_26Mask p30_26Goal none (dagKnownCloses p30_26Goal p30_26Cuts) 0 p30_26States p30_26Moves p30_26Links p30_26Sample p30_26Tags
def p30_26RootAt (token : Nat) : Bool :=
  let s := rootState p30_26Stock 7 token
  !dagAllowedRoot p30_26Witnesses s.2.1 || dagLocal p30_26Mask p30_26Goal none (dagKnownCloses p30_26Goal p30_26Cuts) s ||
  dagRef 0 p30_26States p30_26Moves p30_26Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_26RootAll_0 : treeBlock 0 64 p30_26RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_26RootAll_64 : treeBlock 64 64 p30_26RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_26RootAll_m1_0 : treeBlock 0 128 p30_26RootAt = true := @treeBlock_merge 0 64 64 p30_26RootAt p30_26RootAll_0 p30_26RootAll_64
theorem p30_26RootAll : treeBlock 0 128 p30_26RootAt = true := p30_26RootAll_m1_0
theorem p30_26NodeAll : treeBlock 0 0 p30_26Check = true := rfl
theorem p30_26Roots : dagCheckRoots p30_26Mask p30_26Goal none (dagKnownCloses p30_26Goal p30_26Cuts) p30_26Witnesses (dagRef 0 p30_26States p30_26Moves p30_26Links 0) p30_26Stock 7 = true := p30_26RootAll
theorem p30_26Known : Known p30_26Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p14_26Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_26Lower : Lower p30_26Mask p30_26Stock p30_26Goal 8 := by
  apply lowerDag _ _ _ _ p30_26Autos _ _ _ p30_26Known _ p30_26Roots p30_26NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p30_26Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p62_26Mask : Word := 0x69a69a680
abbrev p62_26Goal : Word := targetWord &&& p62_26Mask
def p62_26Stock := projectDAGStock p62_26Mask sBase [1, 2, 3, 4, 5, 7, 9, 10]
def p62_26Fact : Bound := (p62_26Mask,p62_26Stock,9,p62_26Goal)
def p62_26Witnesses := unpackWitnesses p62_26Stock []
def p62_26Cuts : List Bound := [p30_26Fact]
def p62_26Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p62_26Data : Forest := fun _ => (0,0)
def p62_26States := dagTrace p62_26Mask p62_26Stock 8 p62_26Data
def p62_26MoveCert : List (DagMoveRecord 256) := []
def p62_26Moves := dagMoves p62_26MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_26Autos : DagMovesOK p62_26Mask p62_26Goal 256 p62_26Moves := dagMovesOfCheck (by decide +kernel)
def p62_26Sample : DagSample := (0,0)
def p62_26Tags : Nat → List DagSignals := fun _ => []
def p62_26Check := dagCheckNode p62_26Mask p62_26Goal none (dagKnownCloses p62_26Goal p62_26Cuts) 0 p62_26States p62_26Moves p62_26Links p62_26Sample p62_26Tags
def p62_26RootAt (token : Nat) : Bool :=
  let s := rootState p62_26Stock 8 token
  !dagAllowedRoot p62_26Witnesses s.2.1 || dagLocal p62_26Mask p62_26Goal none (dagKnownCloses p62_26Goal p62_26Cuts) s ||
  dagRef 0 p62_26States p62_26Moves p62_26Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_26RootAll_0 : treeBlock 0 64 p62_26RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_26RootAll_64 : treeBlock 64 64 p62_26RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_26RootAll_128 : treeBlock 128 64 p62_26RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_26RootAll_192 : treeBlock 192 64 p62_26RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_26RootAll_m1_0 : treeBlock 0 128 p62_26RootAt = true := @treeBlock_merge 0 64 64 p62_26RootAt p62_26RootAll_0 p62_26RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_26RootAll_m1_128 : treeBlock 128 128 p62_26RootAt = true := @treeBlock_merge 128 64 64 p62_26RootAt p62_26RootAll_128 p62_26RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_26RootAll_m2_0 : treeBlock 0 256 p62_26RootAt = true := @treeBlock_merge 0 128 128 p62_26RootAt p62_26RootAll_m1_0 p62_26RootAll_m1_128
theorem p62_26RootAll : treeBlock 0 256 p62_26RootAt = true := p62_26RootAll_m2_0
theorem p62_26NodeAll : treeBlock 0 0 p62_26Check = true := rfl
theorem p62_26Roots : dagCheckRoots p62_26Mask p62_26Goal none (dagKnownCloses p62_26Goal p62_26Cuts) p62_26Witnesses (dagRef 0 p62_26States p62_26Moves p62_26Links 0) p62_26Stock 8 = true := p62_26RootAll
theorem p62_26Known : Known p62_26Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p30_26Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_26Lower : Lower p62_26Mask p62_26Stock p62_26Goal 9 := by
  apply lowerDag _ _ _ _ p62_26Autos _ _ _ p62_26Known _ p62_26Roots p62_26NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p62_26Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p62_30Mask : Word := 0x79e79e780
abbrev p62_30Goal : Word := targetWord &&& p62_30Mask
def p62_30Stock := projectDAGStock p62_30Mask sBase [1, 2, 3, 4, 5, 7, 8, 9, 10]
def p62_30Fact : Bound := (p62_30Mask,p62_30Stock,10,p62_30Goal)
def p62_30Witnesses := unpackWitnesses p62_30Stock []
def p62_30Cuts : List Bound := [p62_26Fact]
def p62_30Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p62_30Data : Forest := fun _ => (0,0)
def p62_30States := dagTrace p62_30Mask p62_30Stock 9 p62_30Data
def p62_30MoveCert : List (DagMoveRecord 256) := []
def p62_30Moves := dagMoves p62_30MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_30Autos : DagMovesOK p62_30Mask p62_30Goal 256 p62_30Moves := dagMovesOfCheck (by decide +kernel)
def p62_30Sample : DagSample := (0,0)
def p62_30Tags : Nat → List DagSignals := fun _ => []
def p62_30Check := dagCheckNode p62_30Mask p62_30Goal none (dagKnownCloses p62_30Goal p62_30Cuts) 0 p62_30States p62_30Moves p62_30Links p62_30Sample p62_30Tags
def p62_30RootAt (token : Nat) : Bool :=
  let s := rootState p62_30Stock 9 token
  !dagAllowedRoot p62_30Witnesses s.2.1 || dagLocal p62_30Mask p62_30Goal none (dagKnownCloses p62_30Goal p62_30Cuts) s ||
  dagRef 0 p62_30States p62_30Moves p62_30Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_30RootAll_0 : treeBlock 0 64 p62_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_30RootAll_64 : treeBlock 64 64 p62_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_30RootAll_128 : treeBlock 128 64 p62_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_30RootAll_192 : treeBlock 192 64 p62_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_30RootAll_256 : treeBlock 256 64 p62_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_30RootAll_320 : treeBlock 320 64 p62_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_30RootAll_384 : treeBlock 384 64 p62_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_30RootAll_448 : treeBlock 448 64 p62_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_30RootAll_m1_0 : treeBlock 0 128 p62_30RootAt = true := @treeBlock_merge 0 64 64 p62_30RootAt p62_30RootAll_0 p62_30RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_30RootAll_m1_128 : treeBlock 128 128 p62_30RootAt = true := @treeBlock_merge 128 64 64 p62_30RootAt p62_30RootAll_128 p62_30RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_30RootAll_m1_256 : treeBlock 256 128 p62_30RootAt = true := @treeBlock_merge 256 64 64 p62_30RootAt p62_30RootAll_256 p62_30RootAll_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_30RootAll_m1_384 : treeBlock 384 128 p62_30RootAt = true := @treeBlock_merge 384 64 64 p62_30RootAt p62_30RootAll_384 p62_30RootAll_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_30RootAll_m2_0 : treeBlock 0 256 p62_30RootAt = true := @treeBlock_merge 0 128 128 p62_30RootAt p62_30RootAll_m1_0 p62_30RootAll_m1_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_30RootAll_m2_256 : treeBlock 256 256 p62_30RootAt = true := @treeBlock_merge 256 128 128 p62_30RootAt p62_30RootAll_m1_256 p62_30RootAll_m1_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_30RootAll_m3_0 : treeBlock 0 512 p62_30RootAt = true := @treeBlock_merge 0 256 256 p62_30RootAt p62_30RootAll_m2_0 p62_30RootAll_m2_256
theorem p62_30RootAll : treeBlock 0 512 p62_30RootAt = true := p62_30RootAll_m3_0
theorem p62_30NodeAll : treeBlock 0 0 p62_30Check = true := rfl
theorem p62_30Roots : dagCheckRoots p62_30Mask p62_30Goal none (dagKnownCloses p62_30Goal p62_30Cuts) p62_30Witnesses (dagRef 0 p62_30States p62_30Moves p62_30Links 0) p62_30Stock 9 = true := p62_30RootAll
theorem p62_30Known : Known p62_30Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p62_26Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_30Lower : Lower p62_30Mask p62_30Stock p62_30Goal 10 := by
  apply lowerDag _ _ _ _ p62_30Autos _ _ _ p62_30Known _ p62_30Roots p62_30NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p62_30Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p46_19Mask : Word := 0x4c04d34c0
abbrev p46_19Goal : Word := targetWord &&& p46_19Mask
def p46_19Stock := projectDAGStock p46_19Mask sBase [1, 2, 3, 5, 6, 7, 10]
def p46_19Fact : Bound := (p46_19Mask,p46_19Stock,8,p46_19Goal)
def p46_19Witnesses := unpackWitnesses p46_19Stock []
def p46_19Cuts : List Bound := [p14_19Fact]
def p46_19Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p46_19Data : Forest := fun _ => (0,0)
def p46_19States := dagTrace p46_19Mask p46_19Stock 7 p46_19Data
def p46_19MoveCert : List (DagMoveRecord 256) := []
def p46_19Moves := dagMoves p46_19MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_19Autos : DagMovesOK p46_19Mask p46_19Goal 256 p46_19Moves := dagMovesOfCheck (by decide +kernel)
def p46_19Sample : DagSample := (0,0)
def p46_19Tags : Nat → List DagSignals := fun _ => []
def p46_19Check := dagCheckNode p46_19Mask p46_19Goal none (dagKnownCloses p46_19Goal p46_19Cuts) 0 p46_19States p46_19Moves p46_19Links p46_19Sample p46_19Tags
def p46_19RootAt (token : Nat) : Bool :=
  let s := rootState p46_19Stock 7 token
  !dagAllowedRoot p46_19Witnesses s.2.1 || dagLocal p46_19Mask p46_19Goal none (dagKnownCloses p46_19Goal p46_19Cuts) s ||
  dagRef 0 p46_19States p46_19Moves p46_19Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_19RootAll_0 : treeBlock 0 64 p46_19RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_19RootAll_64 : treeBlock 64 64 p46_19RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_19RootAll_m1_0 : treeBlock 0 128 p46_19RootAt = true := @treeBlock_merge 0 64 64 p46_19RootAt p46_19RootAll_0 p46_19RootAll_64
theorem p46_19RootAll : treeBlock 0 128 p46_19RootAt = true := p46_19RootAll_m1_0
theorem p46_19NodeAll : treeBlock 0 0 p46_19Check = true := rfl
theorem p46_19Roots : dagCheckRoots p46_19Mask p46_19Goal none (dagKnownCloses p46_19Goal p46_19Cuts) p46_19Witnesses (dagRef 0 p46_19States p46_19Moves p46_19Links 0) p46_19Stock 7 = true := p46_19RootAll
theorem p46_19Known : Known p46_19Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p14_19Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_19Lower : Lower p46_19Mask p46_19Stock p46_19Goal 8 := by
  apply lowerDag _ _ _ _ p46_19Autos _ _ _ p46_19Known _ p46_19Roots p46_19NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p46_19Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p46_23Mask : Word := 0x5c05d75c0
abbrev p46_23Goal : Word := targetWord &&& p46_23Mask
def p46_23Stock := projectDAGStock p46_23Mask sBase [1, 2, 3, 5, 6, 7, 8, 10]
def p46_23Fact : Bound := (p46_23Mask,p46_23Stock,9,p46_23Goal)
def p46_23Witnesses := unpackWitnesses p46_23Stock []
def p46_23Cuts : List Bound := [p46_19Fact]
def p46_23Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p46_23Data : Forest := fun _ => (0,0)
def p46_23States := dagTrace p46_23Mask p46_23Stock 8 p46_23Data
def p46_23MoveCert : List (DagMoveRecord 256) := []
def p46_23Moves := dagMoves p46_23MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_23Autos : DagMovesOK p46_23Mask p46_23Goal 256 p46_23Moves := dagMovesOfCheck (by decide +kernel)
def p46_23Sample : DagSample := (0,0)
def p46_23Tags : Nat → List DagSignals := fun _ => []
def p46_23Check := dagCheckNode p46_23Mask p46_23Goal none (dagKnownCloses p46_23Goal p46_23Cuts) 0 p46_23States p46_23Moves p46_23Links p46_23Sample p46_23Tags
def p46_23RootAt (token : Nat) : Bool :=
  let s := rootState p46_23Stock 8 token
  !dagAllowedRoot p46_23Witnesses s.2.1 || dagLocal p46_23Mask p46_23Goal none (dagKnownCloses p46_23Goal p46_23Cuts) s ||
  dagRef 0 p46_23States p46_23Moves p46_23Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_23RootAll_0 : treeBlock 0 64 p46_23RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_23RootAll_64 : treeBlock 64 64 p46_23RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_23RootAll_128 : treeBlock 128 64 p46_23RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_23RootAll_192 : treeBlock 192 64 p46_23RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_23RootAll_m1_0 : treeBlock 0 128 p46_23RootAt = true := @treeBlock_merge 0 64 64 p46_23RootAt p46_23RootAll_0 p46_23RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_23RootAll_m1_128 : treeBlock 128 128 p46_23RootAt = true := @treeBlock_merge 128 64 64 p46_23RootAt p46_23RootAll_128 p46_23RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_23RootAll_m2_0 : treeBlock 0 256 p46_23RootAt = true := @treeBlock_merge 0 128 128 p46_23RootAt p46_23RootAll_m1_0 p46_23RootAll_m1_128
theorem p46_23RootAll : treeBlock 0 256 p46_23RootAt = true := p46_23RootAll_m2_0
theorem p46_23NodeAll : treeBlock 0 0 p46_23Check = true := rfl
theorem p46_23Roots : dagCheckRoots p46_23Mask p46_23Goal none (dagKnownCloses p46_23Goal p46_23Cuts) p46_23Witnesses (dagRef 0 p46_23States p46_23Moves p46_23Links 0) p46_23Stock 8 = true := p46_23RootAll
theorem p46_23Known : Known p46_23Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p46_19Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_23Lower : Lower p46_23Mask p46_23Stock p46_23Goal 9 := by
  apply lowerDag _ _ _ _ p46_23Autos _ _ _ p46_23Known _ p46_23Roots p46_23NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p46_23Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p46_31Mask : Word := 0x7c07df7c0
abbrev p46_31Goal : Word := targetWord &&& p46_31Mask
def p46_31Stock := projectDAGStock p46_31Mask sBase [1, 2, 3, 5, 6, 7, 8, 9, 10]
def p46_31Fact : Bound := (p46_31Mask,p46_31Stock,10,p46_31Goal)
def p46_31Witnesses := unpackWitnesses p46_31Stock []
def p46_31Cuts : List Bound := [p46_23Fact]
def p46_31Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p46_31Data : Forest := fun _ => (0,0)
def p46_31States := dagTrace p46_31Mask p46_31Stock 9 p46_31Data
def p46_31MoveCert : List (DagMoveRecord 256) := []
def p46_31Moves := dagMoves p46_31MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_31Autos : DagMovesOK p46_31Mask p46_31Goal 256 p46_31Moves := dagMovesOfCheck (by decide +kernel)
def p46_31Sample : DagSample := (0,0)
def p46_31Tags : Nat → List DagSignals := fun _ => []
def p46_31Check := dagCheckNode p46_31Mask p46_31Goal none (dagKnownCloses p46_31Goal p46_31Cuts) 0 p46_31States p46_31Moves p46_31Links p46_31Sample p46_31Tags
def p46_31RootAt (token : Nat) : Bool :=
  let s := rootState p46_31Stock 9 token
  !dagAllowedRoot p46_31Witnesses s.2.1 || dagLocal p46_31Mask p46_31Goal none (dagKnownCloses p46_31Goal p46_31Cuts) s ||
  dagRef 0 p46_31States p46_31Moves p46_31Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_31RootAll_0 : treeBlock 0 64 p46_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_31RootAll_64 : treeBlock 64 64 p46_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_31RootAll_128 : treeBlock 128 64 p46_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_31RootAll_192 : treeBlock 192 64 p46_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_31RootAll_256 : treeBlock 256 64 p46_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_31RootAll_320 : treeBlock 320 64 p46_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_31RootAll_384 : treeBlock 384 64 p46_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_31RootAll_448 : treeBlock 448 64 p46_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_31RootAll_m1_0 : treeBlock 0 128 p46_31RootAt = true := @treeBlock_merge 0 64 64 p46_31RootAt p46_31RootAll_0 p46_31RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_31RootAll_m1_128 : treeBlock 128 128 p46_31RootAt = true := @treeBlock_merge 128 64 64 p46_31RootAt p46_31RootAll_128 p46_31RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_31RootAll_m1_256 : treeBlock 256 128 p46_31RootAt = true := @treeBlock_merge 256 64 64 p46_31RootAt p46_31RootAll_256 p46_31RootAll_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_31RootAll_m1_384 : treeBlock 384 128 p46_31RootAt = true := @treeBlock_merge 384 64 64 p46_31RootAt p46_31RootAll_384 p46_31RootAll_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_31RootAll_m2_0 : treeBlock 0 256 p46_31RootAt = true := @treeBlock_merge 0 128 128 p46_31RootAt p46_31RootAll_m1_0 p46_31RootAll_m1_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_31RootAll_m2_256 : treeBlock 256 256 p46_31RootAt = true := @treeBlock_merge 256 128 128 p46_31RootAt p46_31RootAll_m1_256 p46_31RootAll_m1_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_31RootAll_m3_0 : treeBlock 0 512 p46_31RootAt = true := @treeBlock_merge 0 256 256 p46_31RootAt p46_31RootAll_m2_0 p46_31RootAll_m2_256
theorem p46_31RootAll : treeBlock 0 512 p46_31RootAt = true := p46_31RootAll_m3_0
theorem p46_31NodeAll : treeBlock 0 0 p46_31Check = true := rfl
theorem p46_31Roots : dagCheckRoots p46_31Mask p46_31Goal none (dagKnownCloses p46_31Goal p46_31Cuts) p46_31Witnesses (dagRef 0 p46_31States p46_31Moves p46_31Links 0) p46_31Stock 9 = true := p46_31RootAll
theorem p46_31Known : Known p46_31Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p46_23Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_31Lower : Lower p46_31Mask p46_31Stock p46_31Goal 10 := by
  apply lowerDag _ _ _ _ p46_31Autos _ _ _ p46_31Known _ p46_31Roots p46_31NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p46_31Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p30_15Mask : Word := 0xf3cf3c0
abbrev p30_15Goal : Word := targetWord &&& p30_15Mask
def p30_15Stock := projectDAGStock p30_15Mask sBase [1, 2, 3, 4, 6, 7, 8, 9]
def p30_15Fact : Bound := (p30_15Mask,p30_15Stock,9,p30_15Goal)
def p30_15Witnesses := unpackWitnesses p30_15Stock []
def p30_15Cuts : List Bound := [p30_11Fact]
def p30_15Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p30_15Data : Forest := fun _ => (0,0)
def p30_15States := dagTrace p30_15Mask p30_15Stock 8 p30_15Data
def p30_15MoveCert : List (DagMoveRecord 256) := []
def p30_15Moves := dagMoves p30_15MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_15Autos : DagMovesOK p30_15Mask p30_15Goal 256 p30_15Moves := dagMovesOfCheck (by decide +kernel)
def p30_15Sample : DagSample := (0,0)
def p30_15Tags : Nat → List DagSignals := fun _ => []
def p30_15Check := dagCheckNode p30_15Mask p30_15Goal none (dagKnownCloses p30_15Goal p30_15Cuts) 0 p30_15States p30_15Moves p30_15Links p30_15Sample p30_15Tags
def p30_15RootAt (token : Nat) : Bool :=
  let s := rootState p30_15Stock 8 token
  !dagAllowedRoot p30_15Witnesses s.2.1 || dagLocal p30_15Mask p30_15Goal none (dagKnownCloses p30_15Goal p30_15Cuts) s ||
  dagRef 0 p30_15States p30_15Moves p30_15Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_15RootAll_0 : treeBlock 0 64 p30_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_15RootAll_64 : treeBlock 64 64 p30_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_15RootAll_128 : treeBlock 128 64 p30_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_15RootAll_192 : treeBlock 192 64 p30_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_15RootAll_m1_0 : treeBlock 0 128 p30_15RootAt = true := @treeBlock_merge 0 64 64 p30_15RootAt p30_15RootAll_0 p30_15RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_15RootAll_m1_128 : treeBlock 128 128 p30_15RootAt = true := @treeBlock_merge 128 64 64 p30_15RootAt p30_15RootAll_128 p30_15RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_15RootAll_m2_0 : treeBlock 0 256 p30_15RootAt = true := @treeBlock_merge 0 128 128 p30_15RootAt p30_15RootAll_m1_0 p30_15RootAll_m1_128
theorem p30_15RootAll : treeBlock 0 256 p30_15RootAt = true := p30_15RootAll_m2_0
theorem p30_15NodeAll : treeBlock 0 0 p30_15Check = true := rfl
theorem p30_15Roots : dagCheckRoots p30_15Mask p30_15Goal none (dagKnownCloses p30_15Goal p30_15Cuts) p30_15Witnesses (dagRef 0 p30_15States p30_15Moves p30_15Links 0) p30_15Stock 8 = true := p30_15RootAll
theorem p30_15Known : Known p30_15Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p30_11Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_15Lower : Lower p30_15Mask p30_15Stock p30_15Goal 9 := by
  apply lowerDag _ _ _ _ p30_15Autos _ _ _ p30_15Known _ p30_15Roots p30_15NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p30_15Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p30_31Mask : Word := 0x1f7df7c0
abbrev p30_31Goal : Word := targetWord &&& p30_31Mask
def p30_31Stock := projectDAGStock p30_31Mask sBase [1, 2, 3, 4, 6, 7, 8, 9, 10]
def p30_31Fact : Bound := (p30_31Mask,p30_31Stock,10,p30_31Goal)
def p30_31Witnesses := unpackWitnesses p30_31Stock []
def p30_31Cuts : List Bound := [p30_15Fact]
def p30_31Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p30_31Data : Forest := fun _ => (0,0)
def p30_31States := dagTrace p30_31Mask p30_31Stock 9 p30_31Data
def p30_31MoveCert : List (DagMoveRecord 256) := []
def p30_31Moves := dagMoves p30_31MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_31Autos : DagMovesOK p30_31Mask p30_31Goal 256 p30_31Moves := dagMovesOfCheck (by decide +kernel)
def p30_31Sample : DagSample := (0,0)
def p30_31Tags : Nat → List DagSignals := fun _ => []
def p30_31Check := dagCheckNode p30_31Mask p30_31Goal none (dagKnownCloses p30_31Goal p30_31Cuts) 0 p30_31States p30_31Moves p30_31Links p30_31Sample p30_31Tags
def p30_31RootAt (token : Nat) : Bool :=
  let s := rootState p30_31Stock 9 token
  !dagAllowedRoot p30_31Witnesses s.2.1 || dagLocal p30_31Mask p30_31Goal none (dagKnownCloses p30_31Goal p30_31Cuts) s ||
  dagRef 0 p30_31States p30_31Moves p30_31Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_31RootAll_0 : treeBlock 0 64 p30_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_31RootAll_64 : treeBlock 64 64 p30_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_31RootAll_128 : treeBlock 128 64 p30_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_31RootAll_192 : treeBlock 192 64 p30_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_31RootAll_256 : treeBlock 256 64 p30_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_31RootAll_320 : treeBlock 320 64 p30_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_31RootAll_384 : treeBlock 384 64 p30_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_31RootAll_448 : treeBlock 448 64 p30_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_31RootAll_m1_0 : treeBlock 0 128 p30_31RootAt = true := @treeBlock_merge 0 64 64 p30_31RootAt p30_31RootAll_0 p30_31RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_31RootAll_m1_128 : treeBlock 128 128 p30_31RootAt = true := @treeBlock_merge 128 64 64 p30_31RootAt p30_31RootAll_128 p30_31RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_31RootAll_m1_256 : treeBlock 256 128 p30_31RootAt = true := @treeBlock_merge 256 64 64 p30_31RootAt p30_31RootAll_256 p30_31RootAll_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_31RootAll_m1_384 : treeBlock 384 128 p30_31RootAt = true := @treeBlock_merge 384 64 64 p30_31RootAt p30_31RootAll_384 p30_31RootAll_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_31RootAll_m2_0 : treeBlock 0 256 p30_31RootAt = true := @treeBlock_merge 0 128 128 p30_31RootAt p30_31RootAll_m1_0 p30_31RootAll_m1_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_31RootAll_m2_256 : treeBlock 256 256 p30_31RootAt = true := @treeBlock_merge 256 128 128 p30_31RootAt p30_31RootAll_m1_256 p30_31RootAll_m1_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_31RootAll_m3_0 : treeBlock 0 512 p30_31RootAt = true := @treeBlock_merge 0 256 256 p30_31RootAt p30_31RootAll_m2_0 p30_31RootAll_m2_256
theorem p30_31RootAll : treeBlock 0 512 p30_31RootAt = true := p30_31RootAll_m3_0
theorem p30_31NodeAll : treeBlock 0 0 p30_31Check = true := rfl
theorem p30_31Roots : dagCheckRoots p30_31Mask p30_31Goal none (dagKnownCloses p30_31Goal p30_31Cuts) p30_31Witnesses (dagRef 0 p30_31States p30_31Moves p30_31Links 0) p30_31Stock 9 = true := p30_31RootAll
theorem p30_31Known : Known p30_31Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p30_15Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_31Lower : Lower p30_31Mask p30_31Stock p30_31Goal 10 := by
  apply lowerDag _ _ _ _ p30_31Autos _ _ _ p30_31Known _ p30_31Roots p30_31NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p30_31Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p50_11Mask : Word := 0x2cb0002c0
abbrev p50_11Goal : Word := targetWord &&& p50_11Mask
def p50_11Stock := projectDAGStock p50_11Mask sBase [1, 4, 5, 6, 7, 9]
def p50_11Fact : Bound := (p50_11Mask,p50_11Stock,7,p50_11Goal)
def p50_11Witnesses := unpackWitnesses p50_11Stock []
def p50_11Cuts : List Bound := []
def p50_11Links : DagLinks := dagLookupLinks 0x5c02e01700b805c02e01700b70db06d436a0b505a82d41662b20d886c41620b105806b855a1ac0d586a83521a9054829c54e0a7053829c14e0a515206901442a10cf0e743343990ca924c52228f147062c71418a0438e145062801bf85f82fc07d0bd0ddc6ea2740b811b46d626913389982ca1640b1858c0c60601af85744b815b0ac89548a244d22034eca7223521798ac85222330f147043421528890060001 0xc203980073098e6131cc0021858a303145f010be03978042f80e5f628bc02178042f18e5d31cb8021540a2180e5b0288605154072300843328aa6395c042280e53326a063d3804630085a628b26394c0a2c00e5a934a4039658a2881a58628a46691807270144101c800213006260135701eac025598a1f992559349ec49558a2198e5401ca8c51140a29b1253626a063b380769c9a5231ca2021424d27b124e93498639340a2480e4801098c51280d238084b63494051258a23808483288e039180723314450288b26910c9a198f4101184c5104c72000e3f32882c51018a1f8123e9347ac48ac100a80e2f31c7806884090c00e356245c650980d0b8143563276c54e8c79818ead31c42064e40a9c014b70286c03c68074b00e140126b268d1901998e2404064038c58d0d81430934440804807088082f62a5cc52b58a1481b2002658024ae501531a1532852050a2500c81a276364cc6a958d12312a332944052858d101941f0403c05074040e31a1b0283526864100c315176292cc5054cd89008946342666048ca08814109421ec6c398d46b1a0c6251665428ca44994080420e0821810028190402a06052080a008090003f 13 5 12 7 0 6
def p50_11Data : Forest := fun i => decodeNode 7 19 0x18a29b14526289663920c722808450287d268d58a1a3143301e5cc50b58a15b142a9344a638940412c9a24624492688c0a113142163440050818a0f9941e01c3cc50724d0d1931731e2ec50598a09b14120242526845890881a1062a1c63c380a870148e0281c03c3a4d06b200d31c1a038358d0649a0b62a14c52298a050090a94012c68240a04ca0086360ec6a1d8d03b12873290e0521d8d03194060400c05018040331a050280b2681010023150362906c500ccd81b1a0233004650080a014a10163602c6a058d00b128132a0265204ca008210104102080040c80815010290205004048081f80 i
def p50_11States := dagTrace p50_11Mask p50_11Stock 6 p50_11Data
def p50_11MoveCert : List (DagMoveRecord 256) := []
def p50_11Moves := dagMoves p50_11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_11Autos : DagMovesOK p50_11Mask p50_11Goal 256 p50_11Moves := dagMovesOfCheck (by decide +kernel)
def p50_11Sample : DagSample := (0xc1b0481c3e1e0f86412210c078301b0f81c3e210486c3019,11)
def p50_11Tags := dagTraceTags p50_11Mask 11 (dagTagBases p50_11Stock 0x22b28924059249a08 0x12118c86263018e42 11) 6 p50_11Data
def p50_11Check := dagCheckNode p50_11Mask p50_11Goal none (dagKnownCloses p50_11Goal p50_11Cuts) 98 p50_11States p50_11Moves p50_11Links p50_11Sample p50_11Tags
def p50_11RootAt (token : Nat) : Bool :=
  let s := rootState p50_11Stock 6 token
  !dagAllowedRoot p50_11Witnesses s.2.1 || dagLocal p50_11Mask p50_11Goal none (dagKnownCloses p50_11Goal p50_11Cuts) s ||
  dagRef 98 p50_11States p50_11Moves p50_11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_11RootAll_0 : treeBlock 0 64 p50_11RootAt = true := by decide +kernel
theorem p50_11RootAll : treeBlock 0 64 p50_11RootAt = true := p50_11RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_11NodeAll_0 : treeBlock 0 16 p50_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_11NodeAll_16 : treeBlock 16 16 p50_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_11NodeAll_32 : treeBlock 32 16 p50_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_11NodeAll_48 : treeBlock 48 16 p50_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_11NodeAll_64 : treeBlock 64 16 p50_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_11NodeAll_80 : treeBlock 80 16 p50_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_11NodeAll_96 : treeBlock 96 2 p50_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_11NodeAll_m1_0 : treeBlock 0 32 p50_11Check = true := @treeBlock_merge 0 16 16 p50_11Check p50_11NodeAll_0 p50_11NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_11NodeAll_m1_32 : treeBlock 32 32 p50_11Check = true := @treeBlock_merge 32 16 16 p50_11Check p50_11NodeAll_32 p50_11NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_11NodeAll_m1_64 : treeBlock 64 32 p50_11Check = true := @treeBlock_merge 64 16 16 p50_11Check p50_11NodeAll_64 p50_11NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_11NodeAll_m2_0 : treeBlock 0 64 p50_11Check = true := @treeBlock_merge 0 32 32 p50_11Check p50_11NodeAll_m1_0 p50_11NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_11NodeAll_m2_64 : treeBlock 64 34 p50_11Check = true := @treeBlock_merge 64 32 2 p50_11Check p50_11NodeAll_m1_64 p50_11NodeAll_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_11NodeAll_m3_0 : treeBlock 0 98 p50_11Check = true := @treeBlock_merge 0 64 34 p50_11Check p50_11NodeAll_m2_0 p50_11NodeAll_m2_64
theorem p50_11NodeAll : treeBlock 0 98 p50_11Check = true := p50_11NodeAll_m3_0
theorem p50_11Roots : dagCheckRoots p50_11Mask p50_11Goal none (dagKnownCloses p50_11Goal p50_11Cuts) p50_11Witnesses (dagRef 98 p50_11States p50_11Moves p50_11Links 0) p50_11Stock 6 = true := p50_11RootAll
theorem p50_11Known : Known p50_11Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_11Lower : Lower p50_11Mask p50_11Stock p50_11Goal 7 := by
  apply lowerDag _ _ _ _ p50_11Autos _ _ _ p50_11Known _ p50_11Roots p50_11NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p58_11Mask : Word := 0x2cb2c02c0
abbrev p58_11Goal : Word := targetWord &&& p58_11Mask
def p58_11Stock := projectDAGStock p58_11Mask sBase [1, 3, 4, 5, 6, 7, 9]
def p58_11Fact : Bound := (p58_11Mask,p58_11Stock,8,p58_11Goal)
def p58_11Witnesses := unpackWitnesses p58_11Stock []
def p58_11Cuts : List Bound := [p50_11Fact]
def p58_11Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p58_11Data : Forest := fun _ => (0,0)
def p58_11States := dagTrace p58_11Mask p58_11Stock 7 p58_11Data
def p58_11MoveCert : List (DagMoveRecord 256) := []
def p58_11Moves := dagMoves p58_11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_11Autos : DagMovesOK p58_11Mask p58_11Goal 256 p58_11Moves := dagMovesOfCheck (by decide +kernel)
def p58_11Sample : DagSample := (0,0)
def p58_11Tags : Nat → List DagSignals := fun _ => []
def p58_11Check := dagCheckNode p58_11Mask p58_11Goal none (dagKnownCloses p58_11Goal p58_11Cuts) 0 p58_11States p58_11Moves p58_11Links p58_11Sample p58_11Tags
def p58_11RootAt (token : Nat) : Bool :=
  let s := rootState p58_11Stock 7 token
  !dagAllowedRoot p58_11Witnesses s.2.1 || dagLocal p58_11Mask p58_11Goal none (dagKnownCloses p58_11Goal p58_11Cuts) s ||
  dagRef 0 p58_11States p58_11Moves p58_11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_11RootAll_0 : treeBlock 0 64 p58_11RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_11RootAll_64 : treeBlock 64 64 p58_11RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_11RootAll_m1_0 : treeBlock 0 128 p58_11RootAt = true := @treeBlock_merge 0 64 64 p58_11RootAt p58_11RootAll_0 p58_11RootAll_64
theorem p58_11RootAll : treeBlock 0 128 p58_11RootAt = true := p58_11RootAll_m1_0
theorem p58_11NodeAll : treeBlock 0 0 p58_11Check = true := rfl
theorem p58_11Roots : dagCheckRoots p58_11Mask p58_11Goal none (dagKnownCloses p58_11Goal p58_11Cuts) p58_11Witnesses (dagRef 0 p58_11States p58_11Moves p58_11Links 0) p58_11Stock 7 = true := p58_11RootAll
theorem p58_11Known : Known p58_11Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p50_11Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_11Lower : Lower p58_11Mask p58_11Stock p58_11Goal 8 := by
  apply lowerDag _ _ _ _ p58_11Autos _ _ _ p58_11Known _ p58_11Roots p58_11NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p58_11Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p58_15Mask : Word := 0x3cf3c03c0
abbrev p58_15Goal : Word := targetWord &&& p58_15Mask
def p58_15Stock := projectDAGStock p58_15Mask sBase [1, 3, 4, 5, 6, 7, 8, 9]
def p58_15Fact : Bound := (p58_15Mask,p58_15Stock,9,p58_15Goal)
def p58_15Witnesses := unpackWitnesses p58_15Stock []
def p58_15Cuts : List Bound := [p58_11Fact]
def p58_15Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p58_15Data : Forest := fun _ => (0,0)
def p58_15States := dagTrace p58_15Mask p58_15Stock 8 p58_15Data
def p58_15MoveCert : List (DagMoveRecord 256) := []
def p58_15Moves := dagMoves p58_15MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_15Autos : DagMovesOK p58_15Mask p58_15Goal 256 p58_15Moves := dagMovesOfCheck (by decide +kernel)
def p58_15Sample : DagSample := (0,0)
def p58_15Tags : Nat → List DagSignals := fun _ => []
def p58_15Check := dagCheckNode p58_15Mask p58_15Goal none (dagKnownCloses p58_15Goal p58_15Cuts) 0 p58_15States p58_15Moves p58_15Links p58_15Sample p58_15Tags
def p58_15RootAt (token : Nat) : Bool :=
  let s := rootState p58_15Stock 8 token
  !dagAllowedRoot p58_15Witnesses s.2.1 || dagLocal p58_15Mask p58_15Goal none (dagKnownCloses p58_15Goal p58_15Cuts) s ||
  dagRef 0 p58_15States p58_15Moves p58_15Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_15RootAll_0 : treeBlock 0 64 p58_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_15RootAll_64 : treeBlock 64 64 p58_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_15RootAll_128 : treeBlock 128 64 p58_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_15RootAll_192 : treeBlock 192 64 p58_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_15RootAll_m1_0 : treeBlock 0 128 p58_15RootAt = true := @treeBlock_merge 0 64 64 p58_15RootAt p58_15RootAll_0 p58_15RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_15RootAll_m1_128 : treeBlock 128 128 p58_15RootAt = true := @treeBlock_merge 128 64 64 p58_15RootAt p58_15RootAll_128 p58_15RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_15RootAll_m2_0 : treeBlock 0 256 p58_15RootAt = true := @treeBlock_merge 0 128 128 p58_15RootAt p58_15RootAll_m1_0 p58_15RootAll_m1_128
theorem p58_15RootAll : treeBlock 0 256 p58_15RootAt = true := p58_15RootAll_m2_0
theorem p58_15NodeAll : treeBlock 0 0 p58_15Check = true := rfl
theorem p58_15Roots : dagCheckRoots p58_15Mask p58_15Goal none (dagKnownCloses p58_15Goal p58_15Cuts) p58_15Witnesses (dagRef 0 p58_15States p58_15Moves p58_15Links 0) p58_15Stock 8 = true := p58_15RootAll
theorem p58_15Known : Known p58_15Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p58_11Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_15Lower : Lower p58_15Mask p58_15Stock p58_15Goal 9 := by
  apply lowerDag _ _ _ _ p58_15Autos _ _ _ p58_15Known _ p58_15Roots p58_15NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p58_15Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p58_31Mask : Word := 0x7df7c07c0
abbrev p58_31Goal : Word := targetWord &&& p58_31Mask
def p58_31Stock := projectDAGStock p58_31Mask sBase [1, 3, 4, 5, 6, 7, 8, 9, 10]
def p58_31Fact : Bound := (p58_31Mask,p58_31Stock,10,p58_31Goal)
def p58_31Witnesses := unpackWitnesses p58_31Stock []
def p58_31Cuts : List Bound := [p58_15Fact]
def p58_31Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p58_31Data : Forest := fun _ => (0,0)
def p58_31States := dagTrace p58_31Mask p58_31Stock 9 p58_31Data
def p58_31MoveCert : List (DagMoveRecord 256) := []
def p58_31Moves := dagMoves p58_31MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_31Autos : DagMovesOK p58_31Mask p58_31Goal 256 p58_31Moves := dagMovesOfCheck (by decide +kernel)
def p58_31Sample : DagSample := (0,0)
def p58_31Tags : Nat → List DagSignals := fun _ => []
def p58_31Check := dagCheckNode p58_31Mask p58_31Goal none (dagKnownCloses p58_31Goal p58_31Cuts) 0 p58_31States p58_31Moves p58_31Links p58_31Sample p58_31Tags
def p58_31RootAt (token : Nat) : Bool :=
  let s := rootState p58_31Stock 9 token
  !dagAllowedRoot p58_31Witnesses s.2.1 || dagLocal p58_31Mask p58_31Goal none (dagKnownCloses p58_31Goal p58_31Cuts) s ||
  dagRef 0 p58_31States p58_31Moves p58_31Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_31RootAll_0 : treeBlock 0 64 p58_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_31RootAll_64 : treeBlock 64 64 p58_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_31RootAll_128 : treeBlock 128 64 p58_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_31RootAll_192 : treeBlock 192 64 p58_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_31RootAll_256 : treeBlock 256 64 p58_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_31RootAll_320 : treeBlock 320 64 p58_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_31RootAll_384 : treeBlock 384 64 p58_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_31RootAll_448 : treeBlock 448 64 p58_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_31RootAll_m1_0 : treeBlock 0 128 p58_31RootAt = true := @treeBlock_merge 0 64 64 p58_31RootAt p58_31RootAll_0 p58_31RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_31RootAll_m1_128 : treeBlock 128 128 p58_31RootAt = true := @treeBlock_merge 128 64 64 p58_31RootAt p58_31RootAll_128 p58_31RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_31RootAll_m1_256 : treeBlock 256 128 p58_31RootAt = true := @treeBlock_merge 256 64 64 p58_31RootAt p58_31RootAll_256 p58_31RootAll_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_31RootAll_m1_384 : treeBlock 384 128 p58_31RootAt = true := @treeBlock_merge 384 64 64 p58_31RootAt p58_31RootAll_384 p58_31RootAll_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_31RootAll_m2_0 : treeBlock 0 256 p58_31RootAt = true := @treeBlock_merge 0 128 128 p58_31RootAt p58_31RootAll_m1_0 p58_31RootAll_m1_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_31RootAll_m2_256 : treeBlock 256 256 p58_31RootAt = true := @treeBlock_merge 256 128 128 p58_31RootAt p58_31RootAll_m1_256 p58_31RootAll_m1_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_31RootAll_m3_0 : treeBlock 0 512 p58_31RootAt = true := @treeBlock_merge 0 256 256 p58_31RootAt p58_31RootAll_m2_0 p58_31RootAll_m2_256
theorem p58_31RootAll : treeBlock 0 512 p58_31RootAt = true := p58_31RootAll_m3_0
theorem p58_31NodeAll : treeBlock 0 0 p58_31Check = true := rfl
theorem p58_31Roots : dagCheckRoots p58_31Mask p58_31Goal none (dagKnownCloses p58_31Goal p58_31Cuts) p58_31Witnesses (dagRef 0 p58_31States p58_31Moves p58_31Links 0) p58_31Stock 9 = true := p58_31RootAll
theorem p58_31Known : Known p58_31Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p58_15Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_31Lower : Lower p58_31Mask p58_31Stock p58_31Goal 10 := by
  apply lowerDag _ _ _ _ p58_31Autos _ _ _ p58_31Known _ p58_31Roots p58_31NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p58_31Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p54_11Mask : Word := 0x2cb00b2c0
abbrev p54_11Goal : Word := targetWord &&& p54_11Mask
def p54_11Stock := projectDAGStock p54_11Mask sBase [1, 2, 4, 5, 6, 7, 9]
def p54_11Fact : Bound := (p54_11Mask,p54_11Stock,8,p54_11Goal)
def p54_11Witnesses := unpackWitnesses p54_11Stock []
def p54_11Cuts : List Bound := [p22_11Fact]
def p54_11Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p54_11Data : Forest := fun _ => (0,0)
def p54_11States := dagTrace p54_11Mask p54_11Stock 7 p54_11Data
def p54_11MoveCert : List (DagMoveRecord 256) := []
def p54_11Moves := dagMoves p54_11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_11Autos : DagMovesOK p54_11Mask p54_11Goal 256 p54_11Moves := dagMovesOfCheck (by decide +kernel)
def p54_11Sample : DagSample := (0,0)
def p54_11Tags : Nat → List DagSignals := fun _ => []
def p54_11Check := dagCheckNode p54_11Mask p54_11Goal none (dagKnownCloses p54_11Goal p54_11Cuts) 0 p54_11States p54_11Moves p54_11Links p54_11Sample p54_11Tags
def p54_11RootAt (token : Nat) : Bool :=
  let s := rootState p54_11Stock 7 token
  !dagAllowedRoot p54_11Witnesses s.2.1 || dagLocal p54_11Mask p54_11Goal none (dagKnownCloses p54_11Goal p54_11Cuts) s ||
  dagRef 0 p54_11States p54_11Moves p54_11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_11RootAll_0 : treeBlock 0 64 p54_11RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_11RootAll_64 : treeBlock 64 64 p54_11RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_11RootAll_m1_0 : treeBlock 0 128 p54_11RootAt = true := @treeBlock_merge 0 64 64 p54_11RootAt p54_11RootAll_0 p54_11RootAll_64
theorem p54_11RootAll : treeBlock 0 128 p54_11RootAt = true := p54_11RootAll_m1_0
theorem p54_11NodeAll : treeBlock 0 0 p54_11Check = true := rfl
theorem p54_11Roots : dagCheckRoots p54_11Mask p54_11Goal none (dagKnownCloses p54_11Goal p54_11Cuts) p54_11Witnesses (dagRef 0 p54_11States p54_11Moves p54_11Links 0) p54_11Stock 7 = true := p54_11RootAll
theorem p54_11Known : Known p54_11Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p22_11Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_11Lower : Lower p54_11Mask p54_11Stock p54_11Goal 8 := by
  apply lowerDag _ _ _ _ p54_11Autos _ _ _ p54_11Known _ p54_11Roots p54_11NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p54_11Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p54_15Mask : Word := 0x3cf00f3c0
abbrev p54_15Goal : Word := targetWord &&& p54_15Mask
def p54_15Stock := projectDAGStock p54_15Mask sBase [1, 2, 4, 5, 6, 7, 8, 9]
def p54_15Fact : Bound := (p54_15Mask,p54_15Stock,9,p54_15Goal)
def p54_15Witnesses := unpackWitnesses p54_15Stock []
def p54_15Cuts : List Bound := [p54_11Fact]
def p54_15Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p54_15Data : Forest := fun _ => (0,0)
def p54_15States := dagTrace p54_15Mask p54_15Stock 8 p54_15Data
def p54_15MoveCert : List (DagMoveRecord 256) := []
def p54_15Moves := dagMoves p54_15MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_15Autos : DagMovesOK p54_15Mask p54_15Goal 256 p54_15Moves := dagMovesOfCheck (by decide +kernel)
def p54_15Sample : DagSample := (0,0)
def p54_15Tags : Nat → List DagSignals := fun _ => []
def p54_15Check := dagCheckNode p54_15Mask p54_15Goal none (dagKnownCloses p54_15Goal p54_15Cuts) 0 p54_15States p54_15Moves p54_15Links p54_15Sample p54_15Tags
def p54_15RootAt (token : Nat) : Bool :=
  let s := rootState p54_15Stock 8 token
  !dagAllowedRoot p54_15Witnesses s.2.1 || dagLocal p54_15Mask p54_15Goal none (dagKnownCloses p54_15Goal p54_15Cuts) s ||
  dagRef 0 p54_15States p54_15Moves p54_15Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_15RootAll_0 : treeBlock 0 64 p54_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_15RootAll_64 : treeBlock 64 64 p54_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_15RootAll_128 : treeBlock 128 64 p54_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_15RootAll_192 : treeBlock 192 64 p54_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_15RootAll_m1_0 : treeBlock 0 128 p54_15RootAt = true := @treeBlock_merge 0 64 64 p54_15RootAt p54_15RootAll_0 p54_15RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_15RootAll_m1_128 : treeBlock 128 128 p54_15RootAt = true := @treeBlock_merge 128 64 64 p54_15RootAt p54_15RootAll_128 p54_15RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_15RootAll_m2_0 : treeBlock 0 256 p54_15RootAt = true := @treeBlock_merge 0 128 128 p54_15RootAt p54_15RootAll_m1_0 p54_15RootAll_m1_128
theorem p54_15RootAll : treeBlock 0 256 p54_15RootAt = true := p54_15RootAll_m2_0
theorem p54_15NodeAll : treeBlock 0 0 p54_15Check = true := rfl
theorem p54_15Roots : dagCheckRoots p54_15Mask p54_15Goal none (dagKnownCloses p54_15Goal p54_15Cuts) p54_15Witnesses (dagRef 0 p54_15States p54_15Moves p54_15Links 0) p54_15Stock 8 = true := p54_15RootAll
theorem p54_15Known : Known p54_15Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p54_11Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_15Lower : Lower p54_15Mask p54_15Stock p54_15Goal 9 := by
  apply lowerDag _ _ _ _ p54_15Autos _ _ _ p54_15Known _ p54_15Roots p54_15NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p54_15Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p54_31Mask : Word := 0x7df01f7c0
abbrev p54_31Goal : Word := targetWord &&& p54_31Mask
def p54_31Stock := projectDAGStock p54_31Mask sBase [1, 2, 4, 5, 6, 7, 8, 9, 10]
def p54_31Fact : Bound := (p54_31Mask,p54_31Stock,10,p54_31Goal)
def p54_31Witnesses := unpackWitnesses p54_31Stock []
def p54_31Cuts : List Bound := [p54_15Fact]
def p54_31Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p54_31Data : Forest := fun _ => (0,0)
def p54_31States := dagTrace p54_31Mask p54_31Stock 9 p54_31Data
def p54_31MoveCert : List (DagMoveRecord 256) := []
def p54_31Moves := dagMoves p54_31MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_31Autos : DagMovesOK p54_31Mask p54_31Goal 256 p54_31Moves := dagMovesOfCheck (by decide +kernel)
def p54_31Sample : DagSample := (0,0)
def p54_31Tags : Nat → List DagSignals := fun _ => []
def p54_31Check := dagCheckNode p54_31Mask p54_31Goal none (dagKnownCloses p54_31Goal p54_31Cuts) 0 p54_31States p54_31Moves p54_31Links p54_31Sample p54_31Tags
def p54_31RootAt (token : Nat) : Bool :=
  let s := rootState p54_31Stock 9 token
  !dagAllowedRoot p54_31Witnesses s.2.1 || dagLocal p54_31Mask p54_31Goal none (dagKnownCloses p54_31Goal p54_31Cuts) s ||
  dagRef 0 p54_31States p54_31Moves p54_31Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_31RootAll_0 : treeBlock 0 64 p54_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_31RootAll_64 : treeBlock 64 64 p54_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_31RootAll_128 : treeBlock 128 64 p54_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_31RootAll_192 : treeBlock 192 64 p54_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_31RootAll_256 : treeBlock 256 64 p54_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_31RootAll_320 : treeBlock 320 64 p54_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_31RootAll_384 : treeBlock 384 64 p54_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_31RootAll_448 : treeBlock 448 64 p54_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_31RootAll_m1_0 : treeBlock 0 128 p54_31RootAt = true := @treeBlock_merge 0 64 64 p54_31RootAt p54_31RootAll_0 p54_31RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_31RootAll_m1_128 : treeBlock 128 128 p54_31RootAt = true := @treeBlock_merge 128 64 64 p54_31RootAt p54_31RootAll_128 p54_31RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_31RootAll_m1_256 : treeBlock 256 128 p54_31RootAt = true := @treeBlock_merge 256 64 64 p54_31RootAt p54_31RootAll_256 p54_31RootAll_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_31RootAll_m1_384 : treeBlock 384 128 p54_31RootAt = true := @treeBlock_merge 384 64 64 p54_31RootAt p54_31RootAll_384 p54_31RootAll_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_31RootAll_m2_0 : treeBlock 0 256 p54_31RootAt = true := @treeBlock_merge 0 128 128 p54_31RootAt p54_31RootAll_m1_0 p54_31RootAll_m1_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_31RootAll_m2_256 : treeBlock 256 256 p54_31RootAt = true := @treeBlock_merge 256 128 128 p54_31RootAt p54_31RootAll_m1_256 p54_31RootAll_m1_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_31RootAll_m3_0 : treeBlock 0 512 p54_31RootAt = true := @treeBlock_merge 0 256 256 p54_31RootAt p54_31RootAll_m2_0 p54_31RootAll_m2_256
theorem p54_31RootAll : treeBlock 0 512 p54_31RootAt = true := p54_31RootAll_m3_0
theorem p54_31NodeAll : treeBlock 0 0 p54_31Check = true := rfl
theorem p54_31Roots : dagCheckRoots p54_31Mask p54_31Goal none (dagKnownCloses p54_31Goal p54_31Cuts) p54_31Witnesses (dagRef 0 p54_31States p54_31Moves p54_31Links 0) p54_31Stock 9 = true := p54_31RootAll
theorem p54_31Known : Known p54_31Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p54_15Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_31Lower : Lower p54_31Mask p54_31Stock p54_31Goal 10 := by
  apply lowerDag _ _ _ _ p54_31Autos _ _ _ p54_31Known _ p54_31Roots p54_31NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p54_31Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p28_11Mask : Word := 0xb2cb000
abbrev p28_11Goal : Word := targetWord &&& p28_11Mask
def p28_11Stock := projectDAGStock p28_11Mask sBase [2, 3, 4, 6, 7, 9]
def p28_11Fact : Bound := (p28_11Mask,p28_11Stock,7,p28_11Goal)
def p28_11Witnesses := unpackWitnesses p28_11Stock []
def p28_11Cuts : List Bound := []
def p28_11Links : DagLinks := dagLookupLinks 0x5902c81640b205902c81640b10d806bc35c1ae05702b815c0ae05702b815c0ae05702b05580ac0550aa43501a70d306905461a20d0868033e19e0ce866c5341990cb8a5832a1931480e3851828a144862030e1860c2860c504182041020810218103f89f82f63781ba8dd02e23700b785b06d42662318d7c8ba25b12c89548a624f224991488623d31c14d846822f295909c84641668894060001 0x2d8085b01cb4021680a2e8145c01cb40516c072db145a01cb465164072c8145801cb003964042c80e58028b00515ccd2580852330a20214004228064f034ae0313807268144c034ae03150cd2b1944501caac51100d2a18e43028a86694c072580e4a03492051498a2380e523308c0211406200184f034920392c072381a4d0288c039440aa800f4500e9f269398a249944a0349ac5330ca60012cb62894069240aa380f4800e8ec6918c722b14440348605108072019a410287803900cd1f81a3d02876020f0c71f81a3e3287a038f0cd1d8143534056638840d1d00c2d31c72050a4d01999a2831c3e050e0cd9b9953131a6c03c90074f00e3594068c50acca0e81a2c33438080cd8a59194a60364606a6c0d0a812b162860680bcca1718e160345ac50680d161a0190345666ca4c7928152202930050aa4f14b202831c2e0509d8a13020160304a050924d119a02233428060864d903151f6293cc5050c94e81b1c03536068680a8c814980282e03c58038ab201433426080480a0880e109421ec54398a46b140c3421668228d0049990832a0e65218ca0298f040360606a080d008128003f 13 5 12 7 0 6
def p28_11Data : Forest := fun i => decodeNode 7 19 0xa2480e496288a6510c071f0143c01866650c98a1899a2f01c5e660a40a8f80f1f9343cc50798a4e1949c62836068680a8c8071963430638618a0b81a170282e0385c0a0b19a15034286504c070999a1202824030440a0819b0e32a1c03c3a5006b140d629166522d8a051a00a32814638298a049a0083360f27819900318e066280a080140a02c9a0434008668124d81b150362906c500c0d8181a83034060540c0a418140301e0601c0d900119a02040040500807014a10162a02c52058a009a1013410268004cc80995013290265004c78081b010350206804094081f80 i
def p28_11States := dagTrace p28_11Mask p28_11Stock 6 p28_11Data
def p28_11MoveCert : List (DagMoveRecord 256) := []
def p28_11Moves := dagMoves p28_11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_11Autos : DagMovesOK p28_11Mask p28_11Goal 256 p28_11Moves := dagMovesOfCheck (by decide +kernel)
def p28_11Sample : DagSample := (0x241b0c0301a130683c30190a86c2a13068301a190c06c2a0f,11)
def p28_11Tags := dagTraceTags p28_11Mask 11 (dagTagBases p28_11Stock 0x25195441119888289 0x1898cc8490a1898c 11) 6 p28_11Data
def p28_11Check := dagCheckNode p28_11Mask p28_11Goal none (dagKnownCloses p28_11Goal p28_11Cuts) 94 p28_11States p28_11Moves p28_11Links p28_11Sample p28_11Tags
def p28_11RootAt (token : Nat) : Bool :=
  let s := rootState p28_11Stock 6 token
  !dagAllowedRoot p28_11Witnesses s.2.1 || dagLocal p28_11Mask p28_11Goal none (dagKnownCloses p28_11Goal p28_11Cuts) s ||
  dagRef 94 p28_11States p28_11Moves p28_11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_11RootAll_0 : treeBlock 0 64 p28_11RootAt = true := by decide +kernel
theorem p28_11RootAll : treeBlock 0 64 p28_11RootAt = true := p28_11RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_11NodeAll_0 : treeBlock 0 16 p28_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_11NodeAll_16 : treeBlock 16 16 p28_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_11NodeAll_32 : treeBlock 32 16 p28_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_11NodeAll_48 : treeBlock 48 16 p28_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_11NodeAll_64 : treeBlock 64 16 p28_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_11NodeAll_80 : treeBlock 80 14 p28_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_11NodeAll_m1_0 : treeBlock 0 32 p28_11Check = true := @treeBlock_merge 0 16 16 p28_11Check p28_11NodeAll_0 p28_11NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_11NodeAll_m1_32 : treeBlock 32 32 p28_11Check = true := @treeBlock_merge 32 16 16 p28_11Check p28_11NodeAll_32 p28_11NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_11NodeAll_m1_64 : treeBlock 64 30 p28_11Check = true := @treeBlock_merge 64 16 14 p28_11Check p28_11NodeAll_64 p28_11NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_11NodeAll_m2_0 : treeBlock 0 64 p28_11Check = true := @treeBlock_merge 0 32 32 p28_11Check p28_11NodeAll_m1_0 p28_11NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_11NodeAll_m3_0 : treeBlock 0 94 p28_11Check = true := @treeBlock_merge 0 64 30 p28_11Check p28_11NodeAll_m2_0 p28_11NodeAll_m1_64
theorem p28_11NodeAll : treeBlock 0 94 p28_11Check = true := p28_11NodeAll_m3_0
theorem p28_11Roots : dagCheckRoots p28_11Mask p28_11Goal none (dagKnownCloses p28_11Goal p28_11Cuts) p28_11Witnesses (dagRef 94 p28_11States p28_11Moves p28_11Links 0) p28_11Stock 6 = true := p28_11RootAll
theorem p28_11Known : Known p28_11Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_11Lower : Lower p28_11Mask p28_11Stock p28_11Goal 7 := by
  apply lowerDag _ _ _ _ p28_11Autos _ _ _ p28_11Known _ p28_11Roots p28_11NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p60_11Mask : Word := 0x2cb2cb000
abbrev p60_11Goal : Word := targetWord &&& p60_11Mask
def p60_11Stock := projectDAGStock p60_11Mask sBase [2, 3, 4, 5, 6, 7, 9]
def p60_11Fact : Bound := (p60_11Mask,p60_11Stock,8,p60_11Goal)
def p60_11Witnesses := unpackWitnesses p60_11Stock []
def p60_11Cuts : List Bound := [p28_11Fact]
def p60_11Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p60_11Data : Forest := fun _ => (0,0)
def p60_11States := dagTrace p60_11Mask p60_11Stock 7 p60_11Data
def p60_11MoveCert : List (DagMoveRecord 256) := []
def p60_11Moves := dagMoves p60_11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_11Autos : DagMovesOK p60_11Mask p60_11Goal 256 p60_11Moves := dagMovesOfCheck (by decide +kernel)
def p60_11Sample : DagSample := (0,0)
def p60_11Tags : Nat → List DagSignals := fun _ => []
def p60_11Check := dagCheckNode p60_11Mask p60_11Goal none (dagKnownCloses p60_11Goal p60_11Cuts) 0 p60_11States p60_11Moves p60_11Links p60_11Sample p60_11Tags
def p60_11RootAt (token : Nat) : Bool :=
  let s := rootState p60_11Stock 7 token
  !dagAllowedRoot p60_11Witnesses s.2.1 || dagLocal p60_11Mask p60_11Goal none (dagKnownCloses p60_11Goal p60_11Cuts) s ||
  dagRef 0 p60_11States p60_11Moves p60_11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_11RootAll_0 : treeBlock 0 64 p60_11RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_11RootAll_64 : treeBlock 64 64 p60_11RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_11RootAll_m1_0 : treeBlock 0 128 p60_11RootAt = true := @treeBlock_merge 0 64 64 p60_11RootAt p60_11RootAll_0 p60_11RootAll_64
theorem p60_11RootAll : treeBlock 0 128 p60_11RootAt = true := p60_11RootAll_m1_0
theorem p60_11NodeAll : treeBlock 0 0 p60_11Check = true := rfl
theorem p60_11Roots : dagCheckRoots p60_11Mask p60_11Goal none (dagKnownCloses p60_11Goal p60_11Cuts) p60_11Witnesses (dagRef 0 p60_11States p60_11Moves p60_11Links 0) p60_11Stock 7 = true := p60_11RootAll
theorem p60_11Known : Known p60_11Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p28_11Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_11Lower : Lower p60_11Mask p60_11Stock p60_11Goal 8 := by
  apply lowerDag _ _ _ _ p60_11Autos _ _ _ p60_11Known _ p60_11Roots p60_11NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p60_11Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p60_15Mask : Word := 0x3cf3cf000
abbrev p60_15Goal : Word := targetWord &&& p60_15Mask
def p60_15Stock := projectDAGStock p60_15Mask sBase [2, 3, 4, 5, 6, 7, 8, 9]
def p60_15Fact : Bound := (p60_15Mask,p60_15Stock,9,p60_15Goal)
def p60_15Witnesses := unpackWitnesses p60_15Stock []
def p60_15Cuts : List Bound := [p60_11Fact]
def p60_15Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p60_15Data : Forest := fun _ => (0,0)
def p60_15States := dagTrace p60_15Mask p60_15Stock 8 p60_15Data
def p60_15MoveCert : List (DagMoveRecord 256) := []
def p60_15Moves := dagMoves p60_15MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_15Autos : DagMovesOK p60_15Mask p60_15Goal 256 p60_15Moves := dagMovesOfCheck (by decide +kernel)
def p60_15Sample : DagSample := (0,0)
def p60_15Tags : Nat → List DagSignals := fun _ => []
def p60_15Check := dagCheckNode p60_15Mask p60_15Goal none (dagKnownCloses p60_15Goal p60_15Cuts) 0 p60_15States p60_15Moves p60_15Links p60_15Sample p60_15Tags
def p60_15RootAt (token : Nat) : Bool :=
  let s := rootState p60_15Stock 8 token
  !dagAllowedRoot p60_15Witnesses s.2.1 || dagLocal p60_15Mask p60_15Goal none (dagKnownCloses p60_15Goal p60_15Cuts) s ||
  dagRef 0 p60_15States p60_15Moves p60_15Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_15RootAll_0 : treeBlock 0 64 p60_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_15RootAll_64 : treeBlock 64 64 p60_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_15RootAll_128 : treeBlock 128 64 p60_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_15RootAll_192 : treeBlock 192 64 p60_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_15RootAll_m1_0 : treeBlock 0 128 p60_15RootAt = true := @treeBlock_merge 0 64 64 p60_15RootAt p60_15RootAll_0 p60_15RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_15RootAll_m1_128 : treeBlock 128 128 p60_15RootAt = true := @treeBlock_merge 128 64 64 p60_15RootAt p60_15RootAll_128 p60_15RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_15RootAll_m2_0 : treeBlock 0 256 p60_15RootAt = true := @treeBlock_merge 0 128 128 p60_15RootAt p60_15RootAll_m1_0 p60_15RootAll_m1_128
theorem p60_15RootAll : treeBlock 0 256 p60_15RootAt = true := p60_15RootAll_m2_0
theorem p60_15NodeAll : treeBlock 0 0 p60_15Check = true := rfl
theorem p60_15Roots : dagCheckRoots p60_15Mask p60_15Goal none (dagKnownCloses p60_15Goal p60_15Cuts) p60_15Witnesses (dagRef 0 p60_15States p60_15Moves p60_15Links 0) p60_15Stock 8 = true := p60_15RootAll
theorem p60_15Known : Known p60_15Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p60_11Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_15Lower : Lower p60_15Mask p60_15Stock p60_15Goal 9 := by
  apply lowerDag _ _ _ _ p60_15Autos _ _ _ p60_15Known _ p60_15Roots p60_15NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p60_15Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p60_31Mask : Word := 0x7df7df000
abbrev p60_31Goal : Word := targetWord &&& p60_31Mask
def p60_31Stock := projectDAGStock p60_31Mask sBase [2, 3, 4, 5, 6, 7, 8, 9, 10]
def p60_31Fact : Bound := (p60_31Mask,p60_31Stock,10,p60_31Goal)
def p60_31Witnesses := unpackWitnesses p60_31Stock []
def p60_31Cuts : List Bound := [p60_15Fact]
def p60_31Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p60_31Data : Forest := fun _ => (0,0)
def p60_31States := dagTrace p60_31Mask p60_31Stock 9 p60_31Data
def p60_31MoveCert : List (DagMoveRecord 256) := []
def p60_31Moves := dagMoves p60_31MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_31Autos : DagMovesOK p60_31Mask p60_31Goal 256 p60_31Moves := dagMovesOfCheck (by decide +kernel)
def p60_31Sample : DagSample := (0,0)
def p60_31Tags : Nat → List DagSignals := fun _ => []
def p60_31Check := dagCheckNode p60_31Mask p60_31Goal none (dagKnownCloses p60_31Goal p60_31Cuts) 0 p60_31States p60_31Moves p60_31Links p60_31Sample p60_31Tags
def p60_31RootAt (token : Nat) : Bool :=
  let s := rootState p60_31Stock 9 token
  !dagAllowedRoot p60_31Witnesses s.2.1 || dagLocal p60_31Mask p60_31Goal none (dagKnownCloses p60_31Goal p60_31Cuts) s ||
  dagRef 0 p60_31States p60_31Moves p60_31Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_31RootAll_0 : treeBlock 0 64 p60_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_31RootAll_64 : treeBlock 64 64 p60_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_31RootAll_128 : treeBlock 128 64 p60_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_31RootAll_192 : treeBlock 192 64 p60_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_31RootAll_256 : treeBlock 256 64 p60_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_31RootAll_320 : treeBlock 320 64 p60_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_31RootAll_384 : treeBlock 384 64 p60_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_31RootAll_448 : treeBlock 448 64 p60_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_31RootAll_m1_0 : treeBlock 0 128 p60_31RootAt = true := @treeBlock_merge 0 64 64 p60_31RootAt p60_31RootAll_0 p60_31RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_31RootAll_m1_128 : treeBlock 128 128 p60_31RootAt = true := @treeBlock_merge 128 64 64 p60_31RootAt p60_31RootAll_128 p60_31RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_31RootAll_m1_256 : treeBlock 256 128 p60_31RootAt = true := @treeBlock_merge 256 64 64 p60_31RootAt p60_31RootAll_256 p60_31RootAll_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_31RootAll_m1_384 : treeBlock 384 128 p60_31RootAt = true := @treeBlock_merge 384 64 64 p60_31RootAt p60_31RootAll_384 p60_31RootAll_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_31RootAll_m2_0 : treeBlock 0 256 p60_31RootAt = true := @treeBlock_merge 0 128 128 p60_31RootAt p60_31RootAll_m1_0 p60_31RootAll_m1_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_31RootAll_m2_256 : treeBlock 256 256 p60_31RootAt = true := @treeBlock_merge 256 128 128 p60_31RootAt p60_31RootAll_m1_256 p60_31RootAll_m1_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_31RootAll_m3_0 : treeBlock 0 512 p60_31RootAt = true := @treeBlock_merge 0 256 256 p60_31RootAt p60_31RootAll_m2_0 p60_31RootAll_m2_256
theorem p60_31RootAll : treeBlock 0 512 p60_31RootAt = true := p60_31RootAll_m3_0
theorem p60_31NodeAll : treeBlock 0 0 p60_31Check = true := rfl
theorem p60_31Roots : dagCheckRoots p60_31Mask p60_31Goal none (dagKnownCloses p60_31Goal p60_31Cuts) p60_31Witnesses (dagRef 0 p60_31States p60_31Moves p60_31Links 0) p60_31Stock 9 = true := p60_31RootAll
theorem p60_31Known : Known p60_31Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p60_15Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_31Lower : Lower p60_31Mask p60_31Stock p60_31Goal 10 := by
  apply lowerDag _ _ _ _ p60_31Autos _ _ _ p60_31Known _ p60_31Roots p60_31NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p60_31Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p50_13Mask : Word := 0x34d000340
abbrev p50_13Goal : Word := targetWord &&& p50_13Mask
def p50_13Stock := projectDAGStock p50_13Mask sBase [1, 4, 5, 6, 8, 9]
def p50_13Fact : Bound := (p50_13Mask,p50_13Stock,7,p50_13Goal)
def p50_13Witnesses := unpackWitnesses p50_13Stock []
def p50_13Cuts : List Bound := []
def p50_13Links : DagLinks := dagLookupLinks 0x5c02e01700b805c02e01700b70db06d436a0b505a82d41662b20d886c41620b105806b855a1ac0d586a83521a9054829c54e0a7053829c14e0a515206901442a10cf0e743343990ca924c52228f147062c71418a0438e145062801bf85f82fc07d0bd0ddc6ea2740b811b46d626913389982ca1640b1858c0c60601af85744b815b0ac89548a244d22034eca7223521798ac85222330f147043421528890060001 0xc203980073098e6131cc0021858a303145f010be03978042f80e5f628bc02178042f18e5d31cb8021540a2180e5b0288605154072300843328aa6395c042280e53326a063d3804630085a628b26394c0a2c00e5a934a4039658a2881a58628a46691807270144101c800213006260135701eac025598a1f992559349ec49558a2198e5401ca8c51140a29b1253626a063b380769c9a5231ca2021424d27b124e93498639340a2480e4801098c51280d238084b63494051258a23808483288e039180723314450288b26910c9a198f4101184c5104c72000e3f32882c51018a1f8123e9347ac48ac100a80e2f31c7806884090c00e356245c650980d0b8143563276c54e8c79818ead31c42064e40a9c014b70286c03c68074b00e140126b268d1901998e2404064038c58d0d81430934440804807088082f62a5cc52b58a1481b2002658024ae501531a1532852050a2500c81a276364cc6a958d12312a332944052858d101941f0403c05074040e31a1b0283526864100c315176292cc5054cd89008946342666048ca08814109421ec6c398d46b1a0c6251665428ca44994080420e0821810028190402a06052080a008090003f 13 5 12 7 0 6
def p50_13Data : Forest := fun i => decodeNode 7 19 0x18a29b14526289663920c722808450287d268d58a1a3143301e5cc50b58a15b142a9344a638940412c9a24624492688c0a113142163440050818a0f9941e01c3cc50724d0d1931731e2ec50598a09b14120242526845890881a1062a1c63c380a870148e0281c03c3a4d06b200d31c1a038358d0649a0b62a14c52298a050090a94012c68240a04ca0086360ec6a1d8d03b12873290e0521d8d03194060400c05018040331a050280b2681010023150362906c500ccd81b1a0233004650080a014a10163602c6a058d00b128132a0265204ca008210104102080040c80815010290205004048081f80 i
def p50_13States := dagTrace p50_13Mask p50_13Stock 6 p50_13Data
def p50_13MoveCert : List (DagMoveRecord 256) := []
def p50_13Moves := dagMoves p50_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_13Autos : DagMovesOK p50_13Mask p50_13Goal 256 p50_13Moves := dagMovesOfCheck (by decide +kernel)
def p50_13Sample : DagSample := (0xc1b04820401e1006812210c078301b1002040210486c301a,11)
def p50_13Tags := dagTraceTags p50_13Mask 11 (dagTagBases p50_13Stock 0x22b28924059249a08 0x12118c86263018e42 11) 6 p50_13Data
def p50_13Check := dagCheckNode p50_13Mask p50_13Goal none (dagKnownCloses p50_13Goal p50_13Cuts) 98 p50_13States p50_13Moves p50_13Links p50_13Sample p50_13Tags
def p50_13RootAt (token : Nat) : Bool :=
  let s := rootState p50_13Stock 6 token
  !dagAllowedRoot p50_13Witnesses s.2.1 || dagLocal p50_13Mask p50_13Goal none (dagKnownCloses p50_13Goal p50_13Cuts) s ||
  dagRef 98 p50_13States p50_13Moves p50_13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_13RootAll_0 : treeBlock 0 64 p50_13RootAt = true := by decide +kernel
theorem p50_13RootAll : treeBlock 0 64 p50_13RootAt = true := p50_13RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_13NodeAll_0 : treeBlock 0 16 p50_13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_13NodeAll_16 : treeBlock 16 16 p50_13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_13NodeAll_32 : treeBlock 32 16 p50_13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_13NodeAll_48 : treeBlock 48 16 p50_13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_13NodeAll_64 : treeBlock 64 16 p50_13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_13NodeAll_80 : treeBlock 80 16 p50_13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_13NodeAll_96 : treeBlock 96 2 p50_13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_13NodeAll_m1_0 : treeBlock 0 32 p50_13Check = true := @treeBlock_merge 0 16 16 p50_13Check p50_13NodeAll_0 p50_13NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_13NodeAll_m1_32 : treeBlock 32 32 p50_13Check = true := @treeBlock_merge 32 16 16 p50_13Check p50_13NodeAll_32 p50_13NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_13NodeAll_m1_64 : treeBlock 64 32 p50_13Check = true := @treeBlock_merge 64 16 16 p50_13Check p50_13NodeAll_64 p50_13NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_13NodeAll_m2_0 : treeBlock 0 64 p50_13Check = true := @treeBlock_merge 0 32 32 p50_13Check p50_13NodeAll_m1_0 p50_13NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_13NodeAll_m2_64 : treeBlock 64 34 p50_13Check = true := @treeBlock_merge 64 32 2 p50_13Check p50_13NodeAll_m1_64 p50_13NodeAll_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_13NodeAll_m3_0 : treeBlock 0 98 p50_13Check = true := @treeBlock_merge 0 64 34 p50_13Check p50_13NodeAll_m2_0 p50_13NodeAll_m2_64
theorem p50_13NodeAll : treeBlock 0 98 p50_13Check = true := p50_13NodeAll_m3_0
theorem p50_13Roots : dagCheckRoots p50_13Mask p50_13Goal none (dagKnownCloses p50_13Goal p50_13Cuts) p50_13Witnesses (dagRef 98 p50_13States p50_13Moves p50_13Links 0) p50_13Stock 6 = true := p50_13RootAll
theorem p50_13Known : Known p50_13Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_13Lower : Lower p50_13Mask p50_13Stock p50_13Goal 7 := by
  apply lowerDag _ _ _ _ p50_13Autos _ _ _ p50_13Known _ p50_13Roots p50_13NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p58_29Mask : Word := 0x75d740740
abbrev p58_29Goal : Word := targetWord &&& p58_29Mask
def p58_29Stock := projectDAGStock p58_29Mask sBase [1, 3, 4, 5, 6, 8, 9, 10]
def p58_29Fact : Bound := (p58_29Mask,p58_29Stock,9,p58_29Goal)
def p58_29Witnesses := unpackWitnesses p58_29Stock []
def p58_29Cuts : List Bound := [p50_13Fact]
def p58_29Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p58_29Data : Forest := fun _ => (0,0)
def p58_29States := dagTrace p58_29Mask p58_29Stock 8 p58_29Data
def p58_29MoveCert : List (DagMoveRecord 256) := []
def p58_29Moves := dagMoves p58_29MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_29Autos : DagMovesOK p58_29Mask p58_29Goal 256 p58_29Moves := dagMovesOfCheck (by decide +kernel)
def p58_29Sample : DagSample := (0,0)
def p58_29Tags : Nat → List DagSignals := fun _ => []
def p58_29Check := dagCheckNode p58_29Mask p58_29Goal none (dagKnownCloses p58_29Goal p58_29Cuts) 0 p58_29States p58_29Moves p58_29Links p58_29Sample p58_29Tags
def p58_29RootAt (token : Nat) : Bool :=
  let s := rootState p58_29Stock 8 token
  !dagAllowedRoot p58_29Witnesses s.2.1 || dagLocal p58_29Mask p58_29Goal none (dagKnownCloses p58_29Goal p58_29Cuts) s ||
  dagRef 0 p58_29States p58_29Moves p58_29Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_29RootAll_0 : treeBlock 0 64 p58_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_29RootAll_64 : treeBlock 64 64 p58_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_29RootAll_128 : treeBlock 128 64 p58_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_29RootAll_192 : treeBlock 192 64 p58_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_29RootAll_m1_0 : treeBlock 0 128 p58_29RootAt = true := @treeBlock_merge 0 64 64 p58_29RootAt p58_29RootAll_0 p58_29RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_29RootAll_m1_128 : treeBlock 128 128 p58_29RootAt = true := @treeBlock_merge 128 64 64 p58_29RootAt p58_29RootAll_128 p58_29RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_29RootAll_m2_0 : treeBlock 0 256 p58_29RootAt = true := @treeBlock_merge 0 128 128 p58_29RootAt p58_29RootAll_m1_0 p58_29RootAll_m1_128
theorem p58_29RootAll : treeBlock 0 256 p58_29RootAt = true := p58_29RootAll_m2_0
theorem p58_29NodeAll : treeBlock 0 0 p58_29Check = true := rfl
theorem p58_29Roots : dagCheckRoots p58_29Mask p58_29Goal none (dagKnownCloses p58_29Goal p58_29Cuts) p58_29Witnesses (dagRef 0 p58_29States p58_29Moves p58_29Links 0) p58_29Stock 8 = true := p58_29RootAll
theorem p58_29Known : Known p58_29Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p50_13Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_29Lower : Lower p58_29Mask p58_29Stock p58_29Goal 9 := by
  apply lowerDag _ _ _ _ p58_29Autos _ _ _ p58_29Known _ p58_29Roots p58_29NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p58_29Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p28_19Mask : Word := 0x134d3000
abbrev p28_19Goal : Word := targetWord &&& p28_19Mask
def p28_19Stock := projectDAGStock p28_19Mask sBase [2, 3, 4, 6, 7, 10]
def p28_19Fact : Bound := (p28_19Mask,p28_19Stock,7,p28_19Goal)
def p28_19Witnesses := unpackWitnesses p28_19Stock []
def p28_19Cuts : List Bound := []
def p28_19Links : DagLinks := dagLookupLinks 0x5f02f817c0be05f02f817c0bd0de06ec3741ba05d02e81740ba05c0adc36c1b50da82d416a0b315982cc1660b115806bc35c1ad0d606a85521a71520e885440a10cf0e7053429814a124c3241910c8824031e18e0c58e245101870c28a0c506083041060430208103f89f06f61781bb85d82e636f23705ac6d03661318d7c8ba25b12c89548a244f1249910a8424011d94e446a42f315909c84641668894060001 0x2f8085e01cbe03978043099460010be03978072f18e5f328bc021740a2e0085d628ba039758a2e00e5c628aa0516c062db1a5b024aa03948cd2a9944b010b606150072300c5432a8c63530046c18e5a028ae6513c072b9945901cb4c693cc72c80e4a0109a0214c072900e4d01c980512c072c31a5731c94051598c2480e5631c90039598c2380e483348e02129892301255934a4c51498d2ab144b01ca6c51518aa318ccc01d9a0394d8a29314d13259005340cd279944a0289c021358a2649a483288e0512d8aa518cc901d90c691c072319444034840391a4d2281a4302882021118a2281a4493486039098d208144094064c50840d1f80c326407cc68b8c71e814336283e068f18d9798ebb02a74052e40a0a80cb89406ec50d8ca1698e3503460638d00a19b1a1c0286526aa8cd5880f2301d36038c18a0c81a2f94054c50a4ca0c01a2e6365ac4cb0c752815220292e050ae4f153202931c500509d900d318266284a050925011c9a2233428060864d9031b1f6353cc68758a8e3149b6282864a68c64c815180292e05058074aca01433426080480a0880e109421ec84399046b200c63216c54298a44b140832a0e65218ca0298e840360606a080d008128003f 13 5 12 7 0 6
def p28_19Data : Forest := fun i => decodeNode 7 19 0xca2900852328960212d8a22314420307ac68d8071b31a2e31c5cc60a98a10b151f6283ac5270c94e19a1b328360206d8a0d49a1962a3063260074c31a1701c2f268540d0a49a1301c26c68480a094a01101822c68400a0831b0e02a1c052380a074a00d6281a650340d068140c6341726a2807853140994010c6c1d898398e8793c0cc8018c703014066400ac50140a02ca00493408668124d81b1b0363506c680d8a81b1483628066320c0a81814830280603a0e500119a02040040500807014a10164202c82059000b190162a02c52058a00995013290265004c74081b010350206804094081f80 i
def p28_19States := dagTrace p28_19Mask p28_19Stock 6 p28_19Data
def p28_19MoveCert : List (DagMoveRecord 256) := []
def p28_19Moves := dagMoves p28_19MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_19Autos : DagMovesOK p28_19Mask p28_19Goal 256 p28_19Moves := dagMovesOfCheck (by decide +kernel)
def p28_19Sample : DagSample := (0x3016090301a190684024130e0643816068301a130e0402416,11)
def p28_19Tags := dagTraceTags p28_19Mask 11 (dagTagBases p28_19Stock 0x2499644104822aa8a 0x1918cc830c92098c 11) 6 p28_19Data
def p28_19Check := dagCheckNode p28_19Mask p28_19Goal none (dagKnownCloses p28_19Goal p28_19Cuts) 98 p28_19States p28_19Moves p28_19Links p28_19Sample p28_19Tags
def p28_19RootAt (token : Nat) : Bool :=
  let s := rootState p28_19Stock 6 token
  !dagAllowedRoot p28_19Witnesses s.2.1 || dagLocal p28_19Mask p28_19Goal none (dagKnownCloses p28_19Goal p28_19Cuts) s ||
  dagRef 98 p28_19States p28_19Moves p28_19Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_19RootAll_0 : treeBlock 0 64 p28_19RootAt = true := by decide +kernel
theorem p28_19RootAll : treeBlock 0 64 p28_19RootAt = true := p28_19RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_19NodeAll_0 : treeBlock 0 16 p28_19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_19NodeAll_16 : treeBlock 16 16 p28_19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_19NodeAll_32 : treeBlock 32 16 p28_19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_19NodeAll_48 : treeBlock 48 16 p28_19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_19NodeAll_64 : treeBlock 64 16 p28_19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_19NodeAll_80 : treeBlock 80 16 p28_19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_19NodeAll_96 : treeBlock 96 2 p28_19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_19NodeAll_m1_0 : treeBlock 0 32 p28_19Check = true := @treeBlock_merge 0 16 16 p28_19Check p28_19NodeAll_0 p28_19NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_19NodeAll_m1_32 : treeBlock 32 32 p28_19Check = true := @treeBlock_merge 32 16 16 p28_19Check p28_19NodeAll_32 p28_19NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_19NodeAll_m1_64 : treeBlock 64 32 p28_19Check = true := @treeBlock_merge 64 16 16 p28_19Check p28_19NodeAll_64 p28_19NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_19NodeAll_m2_0 : treeBlock 0 64 p28_19Check = true := @treeBlock_merge 0 32 32 p28_19Check p28_19NodeAll_m1_0 p28_19NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_19NodeAll_m2_64 : treeBlock 64 34 p28_19Check = true := @treeBlock_merge 64 32 2 p28_19Check p28_19NodeAll_m1_64 p28_19NodeAll_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_19NodeAll_m3_0 : treeBlock 0 98 p28_19Check = true := @treeBlock_merge 0 64 34 p28_19Check p28_19NodeAll_m2_0 p28_19NodeAll_m2_64
theorem p28_19NodeAll : treeBlock 0 98 p28_19Check = true := p28_19NodeAll_m3_0
theorem p28_19Roots : dagCheckRoots p28_19Mask p28_19Goal none (dagKnownCloses p28_19Goal p28_19Cuts) p28_19Witnesses (dagRef 98 p28_19States p28_19Moves p28_19Links 0) p28_19Stock 6 = true := p28_19RootAll
theorem p28_19Known : Known p28_19Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_19Lower : Lower p28_19Mask p28_19Stock p28_19Goal 7 := by
  apply lowerDag _ _ _ _ p28_19Autos _ _ _ p28_19Known _ p28_19Roots p28_19NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p60_19Mask : Word := 0x4d34d3000
abbrev p60_19Goal : Word := targetWord &&& p60_19Mask
def p60_19Stock := projectDAGStock p60_19Mask sBase [2, 3, 4, 5, 6, 7, 10]
def p60_19Fact : Bound := (p60_19Mask,p60_19Stock,8,p60_19Goal)
def p60_19Witnesses := unpackWitnesses p60_19Stock []
def p60_19Cuts : List Bound := [p28_19Fact]
def p60_19Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p60_19Data : Forest := fun _ => (0,0)
def p60_19States := dagTrace p60_19Mask p60_19Stock 7 p60_19Data
def p60_19MoveCert : List (DagMoveRecord 256) := []
def p60_19Moves := dagMoves p60_19MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_19Autos : DagMovesOK p60_19Mask p60_19Goal 256 p60_19Moves := dagMovesOfCheck (by decide +kernel)
def p60_19Sample : DagSample := (0,0)
def p60_19Tags : Nat → List DagSignals := fun _ => []
def p60_19Check := dagCheckNode p60_19Mask p60_19Goal none (dagKnownCloses p60_19Goal p60_19Cuts) 0 p60_19States p60_19Moves p60_19Links p60_19Sample p60_19Tags
def p60_19RootAt (token : Nat) : Bool :=
  let s := rootState p60_19Stock 7 token
  !dagAllowedRoot p60_19Witnesses s.2.1 || dagLocal p60_19Mask p60_19Goal none (dagKnownCloses p60_19Goal p60_19Cuts) s ||
  dagRef 0 p60_19States p60_19Moves p60_19Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_19RootAll_0 : treeBlock 0 64 p60_19RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_19RootAll_64 : treeBlock 64 64 p60_19RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_19RootAll_m1_0 : treeBlock 0 128 p60_19RootAt = true := @treeBlock_merge 0 64 64 p60_19RootAt p60_19RootAll_0 p60_19RootAll_64
theorem p60_19RootAll : treeBlock 0 128 p60_19RootAt = true := p60_19RootAll_m1_0
theorem p60_19NodeAll : treeBlock 0 0 p60_19Check = true := rfl
theorem p60_19Roots : dagCheckRoots p60_19Mask p60_19Goal none (dagKnownCloses p60_19Goal p60_19Cuts) p60_19Witnesses (dagRef 0 p60_19States p60_19Moves p60_19Links 0) p60_19Stock 7 = true := p60_19RootAll
theorem p60_19Known : Known p60_19Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p28_19Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_19Lower : Lower p60_19Mask p60_19Stock p60_19Goal 8 := by
  apply lowerDag _ _ _ _ p60_19Autos _ _ _ p60_19Known _ p60_19Roots p60_19NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p60_19Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p60_23Mask : Word := 0x5d75d7000
abbrev p60_23Goal : Word := targetWord &&& p60_23Mask
def p60_23Stock := projectDAGStock p60_23Mask sBase [2, 3, 4, 5, 6, 7, 8, 10]
def p60_23Fact : Bound := (p60_23Mask,p60_23Stock,9,p60_23Goal)
def p60_23Witnesses := unpackWitnesses p60_23Stock []
def p60_23Cuts : List Bound := [p60_19Fact]
def p60_23Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p60_23Data : Forest := fun _ => (0,0)
def p60_23States := dagTrace p60_23Mask p60_23Stock 8 p60_23Data
def p60_23MoveCert : List (DagMoveRecord 256) := []
def p60_23Moves := dagMoves p60_23MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_23Autos : DagMovesOK p60_23Mask p60_23Goal 256 p60_23Moves := dagMovesOfCheck (by decide +kernel)
def p60_23Sample : DagSample := (0,0)
def p60_23Tags : Nat → List DagSignals := fun _ => []
def p60_23Check := dagCheckNode p60_23Mask p60_23Goal none (dagKnownCloses p60_23Goal p60_23Cuts) 0 p60_23States p60_23Moves p60_23Links p60_23Sample p60_23Tags
def p60_23RootAt (token : Nat) : Bool :=
  let s := rootState p60_23Stock 8 token
  !dagAllowedRoot p60_23Witnesses s.2.1 || dagLocal p60_23Mask p60_23Goal none (dagKnownCloses p60_23Goal p60_23Cuts) s ||
  dagRef 0 p60_23States p60_23Moves p60_23Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_23RootAll_0 : treeBlock 0 64 p60_23RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_23RootAll_64 : treeBlock 64 64 p60_23RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_23RootAll_128 : treeBlock 128 64 p60_23RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_23RootAll_192 : treeBlock 192 64 p60_23RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_23RootAll_m1_0 : treeBlock 0 128 p60_23RootAt = true := @treeBlock_merge 0 64 64 p60_23RootAt p60_23RootAll_0 p60_23RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_23RootAll_m1_128 : treeBlock 128 128 p60_23RootAt = true := @treeBlock_merge 128 64 64 p60_23RootAt p60_23RootAll_128 p60_23RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_23RootAll_m2_0 : treeBlock 0 256 p60_23RootAt = true := @treeBlock_merge 0 128 128 p60_23RootAt p60_23RootAll_m1_0 p60_23RootAll_m1_128
theorem p60_23RootAll : treeBlock 0 256 p60_23RootAt = true := p60_23RootAll_m2_0
theorem p60_23NodeAll : treeBlock 0 0 p60_23Check = true := rfl
theorem p60_23Roots : dagCheckRoots p60_23Mask p60_23Goal none (dagKnownCloses p60_23Goal p60_23Cuts) p60_23Witnesses (dagRef 0 p60_23States p60_23Moves p60_23Links 0) p60_23Stock 8 = true := p60_23RootAll
theorem p60_23Known : Known p60_23Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p60_19Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_23Lower : Lower p60_23Mask p60_23Stock p60_23Goal 9 := by
  apply lowerDag _ _ _ _ p60_23Autos _ _ _ p60_23Known _ p60_23Roots p60_23NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p60_23Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p30_29Mask : Word := 0x1d75d740
abbrev p30_29Goal : Word := targetWord &&& p30_29Mask
def p30_29Stock := projectDAGStock p30_29Mask sBase [1, 2, 3, 4, 6, 8, 9, 10]
def p30_29Fact : Bound := (p30_29Mask,p30_29Stock,9,p30_29Goal)
def p30_29Witnesses := unpackWitnesses p30_29Stock []
def p30_29Cuts : List Bound := [p30_28Fact]
def p30_29Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p30_29Data : Forest := fun _ => (0,0)
def p30_29States := dagTrace p30_29Mask p30_29Stock 8 p30_29Data
def p30_29MoveCert : List (DagMoveRecord 256) := []
def p30_29Moves := dagMoves p30_29MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_29Autos : DagMovesOK p30_29Mask p30_29Goal 256 p30_29Moves := dagMovesOfCheck (by decide +kernel)
def p30_29Sample : DagSample := (0,0)
def p30_29Tags : Nat → List DagSignals := fun _ => []
def p30_29Check := dagCheckNode p30_29Mask p30_29Goal none (dagKnownCloses p30_29Goal p30_29Cuts) 0 p30_29States p30_29Moves p30_29Links p30_29Sample p30_29Tags
def p30_29RootAt (token : Nat) : Bool :=
  let s := rootState p30_29Stock 8 token
  !dagAllowedRoot p30_29Witnesses s.2.1 || dagLocal p30_29Mask p30_29Goal none (dagKnownCloses p30_29Goal p30_29Cuts) s ||
  dagRef 0 p30_29States p30_29Moves p30_29Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_29RootAll_0 : treeBlock 0 64 p30_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_29RootAll_64 : treeBlock 64 64 p30_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_29RootAll_128 : treeBlock 128 64 p30_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_29RootAll_192 : treeBlock 192 64 p30_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_29RootAll_m1_0 : treeBlock 0 128 p30_29RootAt = true := @treeBlock_merge 0 64 64 p30_29RootAt p30_29RootAll_0 p30_29RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_29RootAll_m1_128 : treeBlock 128 128 p30_29RootAt = true := @treeBlock_merge 128 64 64 p30_29RootAt p30_29RootAll_128 p30_29RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_29RootAll_m2_0 : treeBlock 0 256 p30_29RootAt = true := @treeBlock_merge 0 128 128 p30_29RootAt p30_29RootAll_m1_0 p30_29RootAll_m1_128
theorem p30_29RootAll : treeBlock 0 256 p30_29RootAt = true := p30_29RootAll_m2_0
theorem p30_29NodeAll : treeBlock 0 0 p30_29Check = true := rfl
theorem p30_29Roots : dagCheckRoots p30_29Mask p30_29Goal none (dagKnownCloses p30_29Goal p30_29Cuts) p30_29Witnesses (dagRef 0 p30_29States p30_29Moves p30_29Links 0) p30_29Stock 8 = true := p30_29RootAll
theorem p30_29Known : Known p30_29Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p30_28Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_29Lower : Lower p30_29Mask p30_29Stock p30_29Goal 9 := by
  apply lowerDag _ _ _ _ p30_29Autos _ _ _ p30_29Known _ p30_29Roots p30_29NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p30_29Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p58_27Mask : Word := 0x6db6c06c0
abbrev p58_27Goal : Word := targetWord &&& p58_27Mask
def p58_27Stock := projectDAGStock p58_27Mask sBase [1, 3, 4, 5, 6, 7, 9, 10]
def p58_27Fact : Bound := (p58_27Mask,p58_27Stock,9,p58_27Goal)
def p58_27Witnesses := unpackWitnesses p58_27Stock []
def p58_27Cuts : List Bound := [p58_11Fact]
def p58_27Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p58_27Data : Forest := fun _ => (0,0)
def p58_27States := dagTrace p58_27Mask p58_27Stock 8 p58_27Data
def p58_27MoveCert : List (DagMoveRecord 256) := []
def p58_27Moves := dagMoves p58_27MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_27Autos : DagMovesOK p58_27Mask p58_27Goal 256 p58_27Moves := dagMovesOfCheck (by decide +kernel)
def p58_27Sample : DagSample := (0,0)
def p58_27Tags : Nat → List DagSignals := fun _ => []
def p58_27Check := dagCheckNode p58_27Mask p58_27Goal none (dagKnownCloses p58_27Goal p58_27Cuts) 0 p58_27States p58_27Moves p58_27Links p58_27Sample p58_27Tags
def p58_27RootAt (token : Nat) : Bool :=
  let s := rootState p58_27Stock 8 token
  !dagAllowedRoot p58_27Witnesses s.2.1 || dagLocal p58_27Mask p58_27Goal none (dagKnownCloses p58_27Goal p58_27Cuts) s ||
  dagRef 0 p58_27States p58_27Moves p58_27Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_27RootAll_0 : treeBlock 0 64 p58_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_27RootAll_64 : treeBlock 64 64 p58_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_27RootAll_128 : treeBlock 128 64 p58_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_27RootAll_192 : treeBlock 192 64 p58_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_27RootAll_m1_0 : treeBlock 0 128 p58_27RootAt = true := @treeBlock_merge 0 64 64 p58_27RootAt p58_27RootAll_0 p58_27RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_27RootAll_m1_128 : treeBlock 128 128 p58_27RootAt = true := @treeBlock_merge 128 64 64 p58_27RootAt p58_27RootAll_128 p58_27RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_27RootAll_m2_0 : treeBlock 0 256 p58_27RootAt = true := @treeBlock_merge 0 128 128 p58_27RootAt p58_27RootAll_m1_0 p58_27RootAll_m1_128
theorem p58_27RootAll : treeBlock 0 256 p58_27RootAt = true := p58_27RootAll_m2_0
theorem p58_27NodeAll : treeBlock 0 0 p58_27Check = true := rfl
theorem p58_27Roots : dagCheckRoots p58_27Mask p58_27Goal none (dagKnownCloses p58_27Goal p58_27Cuts) p58_27Witnesses (dagRef 0 p58_27States p58_27Moves p58_27Links 0) p58_27Stock 8 = true := p58_27RootAll
theorem p58_27Known : Known p58_27Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p58_11Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p58_27Lower : Lower p58_27Mask p58_27Stock p58_27Goal 9 := by
  apply lowerDag _ _ _ _ p58_27Autos _ _ _ p58_27Known _ p58_27Roots p58_27NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p58_27Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p28_26Mask : Word := 0x1a69a000
abbrev p28_26Goal : Word := targetWord &&& p28_26Mask
def p28_26Stock := projectDAGStock p28_26Mask sBase [2, 3, 4, 7, 9, 10]
def p28_26Fact : Bound := (p28_26Mask,p28_26Stock,7,p28_26Goal)
def p28_26Witnesses := unpackWitnesses p28_26Stock []
def p28_26Cuts : List Bound := []
def p28_26Links : DagLinks := dagLookupLinks 0x44088110220440881102204408810c610c117c6f45e0bb1742e45b1b51682cc590b11602b4d60ab1506989211e6384688a31222042980c801 0x80042301084072701290045e0109c0a2201c840a2001c7c0a2501e90075e01c980a2563490ca2493480071f0288c07a101d780722634864d2062a7d8a5e62874ca0f01c54cd0e02870ca9b32968ca1901e44074d01c61900c0285e500b034598d95635518d1202a400a4a0284d90120344650103343d8d8e635358d0c02a2c0a4a0282590886411d900633614cd443340c0a82029040a0003f 11 4 12 6 0 5
def p28_26Data : Forest := fun i => decodeNode 5 17 0x28d014518d27269101e731a364d18c54b6295b142cca1465483294194200790c807940331b158d4ac685640201a1250066683636131a898d0405420291014099082c821640099b04cd42668102a0814840a0207e0 i
def p28_26States := dagTrace p28_26Mask p28_26Stock 6 p28_26Data
def p28_26MoveCert : List (DagMoveRecord 256) := []
def p28_26Moves := dagMoves p28_26MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_26Autos : DagMovesOK p28_26Mask p28_26Goal 256 p28_26Moves := dagMovesOfCheck (by decide +kernel)
def p28_26Sample : DagSample := (0xa86c1a130e0642a160e0401a0f0684038160a84c2a0f0e06c1a19,12)
def p28_26Tags := dagTraceTags p28_26Mask 12 (dagTagBases p28_26Stock 0x1b0846609a035180e4 0x29290c46129290c461 12) 6 p28_26Data
def p28_26Check := dagCheckNode p28_26Mask p28_26Goal none (dagKnownCloses p28_26Goal p28_26Cuts) 40 p28_26States p28_26Moves p28_26Links p28_26Sample p28_26Tags
def p28_26RootAt (token : Nat) : Bool :=
  let s := rootState p28_26Stock 6 token
  !dagAllowedRoot p28_26Witnesses s.2.1 || dagLocal p28_26Mask p28_26Goal none (dagKnownCloses p28_26Goal p28_26Cuts) s ||
  dagRef 40 p28_26States p28_26Moves p28_26Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_26RootAll_0 : treeBlock 0 64 p28_26RootAt = true := by decide +kernel
theorem p28_26RootAll : treeBlock 0 64 p28_26RootAt = true := p28_26RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_26NodeAll_0 : treeBlock 0 16 p28_26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_26NodeAll_16 : treeBlock 16 16 p28_26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_26NodeAll_32 : treeBlock 32 8 p28_26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_26NodeAll_m1_0 : treeBlock 0 32 p28_26Check = true := @treeBlock_merge 0 16 16 p28_26Check p28_26NodeAll_0 p28_26NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_26NodeAll_m2_0 : treeBlock 0 40 p28_26Check = true := @treeBlock_merge 0 32 8 p28_26Check p28_26NodeAll_m1_0 p28_26NodeAll_32
theorem p28_26NodeAll : treeBlock 0 40 p28_26Check = true := p28_26NodeAll_m2_0
theorem p28_26Roots : dagCheckRoots p28_26Mask p28_26Goal none (dagKnownCloses p28_26Goal p28_26Cuts) p28_26Witnesses (dagRef 40 p28_26States p28_26Moves p28_26Links 0) p28_26Stock 6 = true := p28_26RootAll
theorem p28_26Known : Known p28_26Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_26Lower : Lower p28_26Mask p28_26Stock p28_26Goal 7 := by
  apply lowerDag _ _ _ _ p28_26Autos _ _ _ p28_26Known _ p28_26Roots p28_26NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p60_26Mask : Word := 0x69a69a000
abbrev p60_26Goal : Word := targetWord &&& p60_26Mask
def p60_26Stock := projectDAGStock p60_26Mask sBase [2, 3, 4, 5, 7, 9, 10]
def p60_26Fact : Bound := (p60_26Mask,p60_26Stock,8,p60_26Goal)
def p60_26Witnesses := unpackWitnesses p60_26Stock []
def p60_26Cuts : List Bound := [p28_26Fact]
def p60_26Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p60_26Data : Forest := fun _ => (0,0)
def p60_26States := dagTrace p60_26Mask p60_26Stock 7 p60_26Data
def p60_26MoveCert : List (DagMoveRecord 256) := []
def p60_26Moves := dagMoves p60_26MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_26Autos : DagMovesOK p60_26Mask p60_26Goal 256 p60_26Moves := dagMovesOfCheck (by decide +kernel)
def p60_26Sample : DagSample := (0,0)
def p60_26Tags : Nat → List DagSignals := fun _ => []
def p60_26Check := dagCheckNode p60_26Mask p60_26Goal none (dagKnownCloses p60_26Goal p60_26Cuts) 0 p60_26States p60_26Moves p60_26Links p60_26Sample p60_26Tags
def p60_26RootAt (token : Nat) : Bool :=
  let s := rootState p60_26Stock 7 token
  !dagAllowedRoot p60_26Witnesses s.2.1 || dagLocal p60_26Mask p60_26Goal none (dagKnownCloses p60_26Goal p60_26Cuts) s ||
  dagRef 0 p60_26States p60_26Moves p60_26Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_26RootAll_0 : treeBlock 0 64 p60_26RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_26RootAll_64 : treeBlock 64 64 p60_26RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_26RootAll_m1_0 : treeBlock 0 128 p60_26RootAt = true := @treeBlock_merge 0 64 64 p60_26RootAt p60_26RootAll_0 p60_26RootAll_64
theorem p60_26RootAll : treeBlock 0 128 p60_26RootAt = true := p60_26RootAll_m1_0
theorem p60_26NodeAll : treeBlock 0 0 p60_26Check = true := rfl
theorem p60_26Roots : dagCheckRoots p60_26Mask p60_26Goal none (dagKnownCloses p60_26Goal p60_26Cuts) p60_26Witnesses (dagRef 0 p60_26States p60_26Moves p60_26Links 0) p60_26Stock 7 = true := p60_26RootAll
theorem p60_26Known : Known p60_26Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p28_26Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_26Lower : Lower p60_26Mask p60_26Stock p60_26Goal 8 := by
  apply lowerDag _ _ _ _ p60_26Autos _ _ _ p60_26Known _ p60_26Roots p60_26NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p60_26Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p60_30Mask : Word := 0x79e79e000
abbrev p60_30Goal : Word := targetWord &&& p60_30Mask
def p60_30Stock := projectDAGStock p60_30Mask sBase [2, 3, 4, 5, 7, 8, 9, 10]
def p60_30Fact : Bound := (p60_30Mask,p60_30Stock,9,p60_30Goal)
def p60_30Witnesses := unpackWitnesses p60_30Stock []
def p60_30Cuts : List Bound := [p60_26Fact]
def p60_30Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p60_30Data : Forest := fun _ => (0,0)
def p60_30States := dagTrace p60_30Mask p60_30Stock 8 p60_30Data
def p60_30MoveCert : List (DagMoveRecord 256) := []
def p60_30Moves := dagMoves p60_30MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_30Autos : DagMovesOK p60_30Mask p60_30Goal 256 p60_30Moves := dagMovesOfCheck (by decide +kernel)
def p60_30Sample : DagSample := (0,0)
def p60_30Tags : Nat → List DagSignals := fun _ => []
def p60_30Check := dagCheckNode p60_30Mask p60_30Goal none (dagKnownCloses p60_30Goal p60_30Cuts) 0 p60_30States p60_30Moves p60_30Links p60_30Sample p60_30Tags
def p60_30RootAt (token : Nat) : Bool :=
  let s := rootState p60_30Stock 8 token
  !dagAllowedRoot p60_30Witnesses s.2.1 || dagLocal p60_30Mask p60_30Goal none (dagKnownCloses p60_30Goal p60_30Cuts) s ||
  dagRef 0 p60_30States p60_30Moves p60_30Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_30RootAll_0 : treeBlock 0 64 p60_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_30RootAll_64 : treeBlock 64 64 p60_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_30RootAll_128 : treeBlock 128 64 p60_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_30RootAll_192 : treeBlock 192 64 p60_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_30RootAll_m1_0 : treeBlock 0 128 p60_30RootAt = true := @treeBlock_merge 0 64 64 p60_30RootAt p60_30RootAll_0 p60_30RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_30RootAll_m1_128 : treeBlock 128 128 p60_30RootAt = true := @treeBlock_merge 128 64 64 p60_30RootAt p60_30RootAll_128 p60_30RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_30RootAll_m2_0 : treeBlock 0 256 p60_30RootAt = true := @treeBlock_merge 0 128 128 p60_30RootAt p60_30RootAll_m1_0 p60_30RootAll_m1_128
theorem p60_30RootAll : treeBlock 0 256 p60_30RootAt = true := p60_30RootAll_m2_0
theorem p60_30NodeAll : treeBlock 0 0 p60_30Check = true := rfl
theorem p60_30Roots : dagCheckRoots p60_30Mask p60_30Goal none (dagKnownCloses p60_30Goal p60_30Cuts) p60_30Witnesses (dagRef 0 p60_30States p60_30Moves p60_30Links 0) p60_30Stock 8 = true := p60_30RootAll
theorem p60_30Known : Known p60_30Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p60_26Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p60_30Lower : Lower p60_30Mask p60_30Stock p60_30Goal 9 := by
  apply lowerDag _ _ _ _ p60_30Autos _ _ _ p60_30Known _ p60_30Roots p60_30NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p60_30Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p30_27Mask : Word := 0x1b6db6c0
abbrev p30_27Goal : Word := targetWord &&& p30_27Mask
def p30_27Stock := projectDAGStock p30_27Mask sBase [1, 2, 3, 4, 6, 7, 9, 10]
def p30_27Fact : Bound := (p30_27Mask,p30_27Stock,9,p30_27Goal)
def p30_27Witnesses := unpackWitnesses p30_27Stock []
def p30_27Cuts : List Bound := [p30_11Fact]
def p30_27Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p30_27Data : Forest := fun _ => (0,0)
def p30_27States := dagTrace p30_27Mask p30_27Stock 8 p30_27Data
def p30_27MoveCert : List (DagMoveRecord 256) := []
def p30_27Moves := dagMoves p30_27MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_27Autos : DagMovesOK p30_27Mask p30_27Goal 256 p30_27Moves := dagMovesOfCheck (by decide +kernel)
def p30_27Sample : DagSample := (0,0)
def p30_27Tags : Nat → List DagSignals := fun _ => []
def p30_27Check := dagCheckNode p30_27Mask p30_27Goal none (dagKnownCloses p30_27Goal p30_27Cuts) 0 p30_27States p30_27Moves p30_27Links p30_27Sample p30_27Tags
def p30_27RootAt (token : Nat) : Bool :=
  let s := rootState p30_27Stock 8 token
  !dagAllowedRoot p30_27Witnesses s.2.1 || dagLocal p30_27Mask p30_27Goal none (dagKnownCloses p30_27Goal p30_27Cuts) s ||
  dagRef 0 p30_27States p30_27Moves p30_27Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_27RootAll_0 : treeBlock 0 64 p30_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_27RootAll_64 : treeBlock 64 64 p30_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_27RootAll_128 : treeBlock 128 64 p30_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_27RootAll_192 : treeBlock 192 64 p30_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_27RootAll_m1_0 : treeBlock 0 128 p30_27RootAt = true := @treeBlock_merge 0 64 64 p30_27RootAt p30_27RootAll_0 p30_27RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_27RootAll_m1_128 : treeBlock 128 128 p30_27RootAt = true := @treeBlock_merge 128 64 64 p30_27RootAt p30_27RootAll_128 p30_27RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_27RootAll_m2_0 : treeBlock 0 256 p30_27RootAt = true := @treeBlock_merge 0 128 128 p30_27RootAt p30_27RootAll_m1_0 p30_27RootAll_m1_128
theorem p30_27RootAll : treeBlock 0 256 p30_27RootAt = true := p30_27RootAll_m2_0
theorem p30_27NodeAll : treeBlock 0 0 p30_27Check = true := rfl
theorem p30_27Roots : dagCheckRoots p30_27Mask p30_27Goal none (dagKnownCloses p30_27Goal p30_27Cuts) p30_27Witnesses (dagRef 0 p30_27States p30_27Moves p30_27Links 0) p30_27Stock 8 = true := p30_27RootAll
theorem p30_27Known : Known p30_27Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p30_11Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_27Lower : Lower p30_27Mask p30_27Stock p30_27Goal 9 := by
  apply lowerDag _ _ _ _ p30_27Autos _ _ _ p30_27Known _ p30_27Roots p30_27NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p30_27Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p14_7Mask : Word := 0x1c71c0
abbrev p14_7Goal : Word := targetWord &&& p14_7Mask
def p14_7Stock := projectDAGStock p14_7Mask sBase [1, 2, 3, 6, 7, 8]
def p14_7Fact : Bound := (p14_7Mask,p14_7Stock,6,p14_7Goal)
def p14_7Witnesses := unpackWitnesses p14_7Stock []
def p14_7Cuts : List Bound := []
def p14_7Links : DagLinks := dagLookupLinks 0xf1e3c78e3a70d292e8701 0x12c6298e4028ac50e0a271a40347050d901714234036684c90414003f 7 3 11 4 0 4
def p14_7Data : Forest := fun i => decodeNode 3 14 0x3144c68c1a2050b201c505a01668592105041f8 i
def p14_7States := dagTrace p14_7Mask p14_7Stock 5 p14_7Data
def p14_7MoveCert : List (DagMoveRecord 256) := []
def p14_7Moves := dagMoves p14_7MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_7Autos : DagMovesOK p14_7Mask p14_7Goal 256 p14_7Moves := dagMovesOfCheck (by decide +kernel)
def p14_7Sample : DagSample := (0x1c1306830240803030280c0a04c0c080681c1a130301c2808,11)
def p14_7Tags := dagTraceTags p14_7Mask 11 (dagTagBases p14_7Stock 0x88c2e5810916011b 0x230a0c32458706092 11) 5 p14_7Data
def p14_7Check := dagCheckNode p14_7Mask p14_7Goal none (dagKnownCloses p14_7Goal p14_7Cuts) 11 p14_7States p14_7Moves p14_7Links p14_7Sample p14_7Tags
def p14_7RootAt (token : Nat) : Bool :=
  let s := rootState p14_7Stock 5 token
  !dagAllowedRoot p14_7Witnesses s.2.1 || dagLocal p14_7Mask p14_7Goal none (dagKnownCloses p14_7Goal p14_7Cuts) s ||
  dagRef 11 p14_7States p14_7Moves p14_7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_7RootAll_0 : treeBlock 0 64 p14_7RootAt = true := by decide +kernel
theorem p14_7RootAll : treeBlock 0 64 p14_7RootAt = true := p14_7RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_7NodeAll_0 : treeBlock 0 11 p14_7Check = true := by decide +kernel
theorem p14_7NodeAll : treeBlock 0 11 p14_7Check = true := p14_7NodeAll_0
theorem p14_7Roots : dagCheckRoots p14_7Mask p14_7Goal none (dagKnownCloses p14_7Goal p14_7Cuts) p14_7Witnesses (dagRef 11 p14_7States p14_7Moves p14_7Links 0) p14_7Stock 5 = true := p14_7RootAll
theorem p14_7Known : Known p14_7Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_7Lower : Lower p14_7Mask p14_7Stock p14_7Goal 6 := by
  apply lowerDag _ _ _ _ p14_7Autos _ _ _ p14_7Known _ p14_7Roots p14_7NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p30_7Mask : Word := 0x71c71c0
abbrev p30_7Goal : Word := targetWord &&& p30_7Mask
def p30_7Stock := projectDAGStock p30_7Mask sBase [1, 2, 3, 4, 6, 7, 8]
def p30_7Fact : Bound := (p30_7Mask,p30_7Stock,7,p30_7Goal)
def p30_7Witnesses := unpackWitnesses p30_7Stock []
def p30_7Cuts : List Bound := [p14_7Fact]
def p30_7Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p30_7Data : Forest := fun _ => (0,0)
def p30_7States := dagTrace p30_7Mask p30_7Stock 6 p30_7Data
def p30_7MoveCert : List (DagMoveRecord 256) := []
def p30_7Moves := dagMoves p30_7MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_7Autos : DagMovesOK p30_7Mask p30_7Goal 256 p30_7Moves := dagMovesOfCheck (by decide +kernel)
def p30_7Sample : DagSample := (0,0)
def p30_7Tags : Nat → List DagSignals := fun _ => []
def p30_7Check := dagCheckNode p30_7Mask p30_7Goal none (dagKnownCloses p30_7Goal p30_7Cuts) 0 p30_7States p30_7Moves p30_7Links p30_7Sample p30_7Tags
def p30_7RootAt (token : Nat) : Bool :=
  let s := rootState p30_7Stock 6 token
  !dagAllowedRoot p30_7Witnesses s.2.1 || dagLocal p30_7Mask p30_7Goal none (dagKnownCloses p30_7Goal p30_7Cuts) s ||
  dagRef 0 p30_7States p30_7Moves p30_7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_7RootAll_0 : treeBlock 0 64 p30_7RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_7RootAll_64 : treeBlock 64 64 p30_7RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_7RootAll_m1_0 : treeBlock 0 128 p30_7RootAt = true := @treeBlock_merge 0 64 64 p30_7RootAt p30_7RootAll_0 p30_7RootAll_64
theorem p30_7RootAll : treeBlock 0 128 p30_7RootAt = true := p30_7RootAll_m1_0
theorem p30_7NodeAll : treeBlock 0 0 p30_7Check = true := rfl
theorem p30_7Roots : dagCheckRoots p30_7Mask p30_7Goal none (dagKnownCloses p30_7Goal p30_7Cuts) p30_7Witnesses (dagRef 0 p30_7States p30_7Moves p30_7Links 0) p30_7Stock 6 = true := p30_7RootAll
theorem p30_7Known : Known p30_7Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p14_7Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_7Lower : Lower p30_7Mask p30_7Stock p30_7Goal 7 := by
  apply lowerDag _ _ _ _ p30_7Autos _ _ _ p30_7Known _ p30_7Roots p30_7NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p30_7Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p62_7Mask : Word := 0x1c71c71c0
abbrev p62_7Goal : Word := targetWord &&& p62_7Mask
def p62_7Stock := projectDAGStock p62_7Mask sBase [1, 2, 3, 4, 5, 6, 7, 8]
def p62_7Fact : Bound := (p62_7Mask,p62_7Stock,8,p62_7Goal)
def p62_7Witnesses := unpackWitnesses p62_7Stock []
def p62_7Cuts : List Bound := [p30_7Fact]
def p62_7Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p62_7Data : Forest := fun _ => (0,0)
def p62_7States := dagTrace p62_7Mask p62_7Stock 7 p62_7Data
def p62_7MoveCert : List (DagMoveRecord 256) := []
def p62_7Moves := dagMoves p62_7MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_7Autos : DagMovesOK p62_7Mask p62_7Goal 256 p62_7Moves := dagMovesOfCheck (by decide +kernel)
def p62_7Sample : DagSample := (0,0)
def p62_7Tags : Nat → List DagSignals := fun _ => []
def p62_7Check := dagCheckNode p62_7Mask p62_7Goal none (dagKnownCloses p62_7Goal p62_7Cuts) 0 p62_7States p62_7Moves p62_7Links p62_7Sample p62_7Tags
def p62_7RootAt (token : Nat) : Bool :=
  let s := rootState p62_7Stock 7 token
  !dagAllowedRoot p62_7Witnesses s.2.1 || dagLocal p62_7Mask p62_7Goal none (dagKnownCloses p62_7Goal p62_7Cuts) s ||
  dagRef 0 p62_7States p62_7Moves p62_7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_7RootAll_0 : treeBlock 0 64 p62_7RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_7RootAll_64 : treeBlock 64 64 p62_7RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_7RootAll_128 : treeBlock 128 64 p62_7RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_7RootAll_192 : treeBlock 192 64 p62_7RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_7RootAll_m1_0 : treeBlock 0 128 p62_7RootAt = true := @treeBlock_merge 0 64 64 p62_7RootAt p62_7RootAll_0 p62_7RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_7RootAll_m1_128 : treeBlock 128 128 p62_7RootAt = true := @treeBlock_merge 128 64 64 p62_7RootAt p62_7RootAll_128 p62_7RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_7RootAll_m2_0 : treeBlock 0 256 p62_7RootAt = true := @treeBlock_merge 0 128 128 p62_7RootAt p62_7RootAll_m1_0 p62_7RootAll_m1_128
theorem p62_7RootAll : treeBlock 0 256 p62_7RootAt = true := p62_7RootAll_m2_0
theorem p62_7NodeAll : treeBlock 0 0 p62_7Check = true := rfl
theorem p62_7Roots : dagCheckRoots p62_7Mask p62_7Goal none (dagKnownCloses p62_7Goal p62_7Cuts) p62_7Witnesses (dagRef 0 p62_7States p62_7Moves p62_7Links 0) p62_7Stock 7 = true := p62_7RootAll
theorem p62_7Known : Known p62_7Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p30_7Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_7Lower : Lower p62_7Mask p62_7Stock p62_7Goal 8 := by
  apply lowerDag _ _ _ _ p62_7Autos _ _ _ p62_7Known _ p62_7Roots p62_7NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p62_7Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p46_26Mask : Word := 0x68069a680
abbrev p46_26Goal : Word := targetWord &&& p46_26Mask
def p46_26Stock := projectDAGStock p46_26Mask sBase [1, 2, 3, 5, 7, 9, 10]
def p46_26Fact : Bound := (p46_26Mask,p46_26Stock,8,p46_26Goal)
def p46_26Witnesses := unpackWitnesses p46_26Stock []
def p46_26Cuts : List Bound := [p14_26Fact]
def p46_26Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p46_26Data : Forest := fun _ => (0,0)
def p46_26States := dagTrace p46_26Mask p46_26Stock 7 p46_26Data
def p46_26MoveCert : List (DagMoveRecord 256) := []
def p46_26Moves := dagMoves p46_26MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_26Autos : DagMovesOK p46_26Mask p46_26Goal 256 p46_26Moves := dagMovesOfCheck (by decide +kernel)
def p46_26Sample : DagSample := (0,0)
def p46_26Tags : Nat → List DagSignals := fun _ => []
def p46_26Check := dagCheckNode p46_26Mask p46_26Goal none (dagKnownCloses p46_26Goal p46_26Cuts) 0 p46_26States p46_26Moves p46_26Links p46_26Sample p46_26Tags
def p46_26RootAt (token : Nat) : Bool :=
  let s := rootState p46_26Stock 7 token
  !dagAllowedRoot p46_26Witnesses s.2.1 || dagLocal p46_26Mask p46_26Goal none (dagKnownCloses p46_26Goal p46_26Cuts) s ||
  dagRef 0 p46_26States p46_26Moves p46_26Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_26RootAll_0 : treeBlock 0 64 p46_26RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_26RootAll_64 : treeBlock 64 64 p46_26RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_26RootAll_m1_0 : treeBlock 0 128 p46_26RootAt = true := @treeBlock_merge 0 64 64 p46_26RootAt p46_26RootAll_0 p46_26RootAll_64
theorem p46_26RootAll : treeBlock 0 128 p46_26RootAt = true := p46_26RootAll_m1_0
theorem p46_26NodeAll : treeBlock 0 0 p46_26Check = true := rfl
theorem p46_26Roots : dagCheckRoots p46_26Mask p46_26Goal none (dagKnownCloses p46_26Goal p46_26Cuts) p46_26Witnesses (dagRef 0 p46_26States p46_26Moves p46_26Links 0) p46_26Stock 7 = true := p46_26RootAll
theorem p46_26Known : Known p46_26Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p14_26Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_26Lower : Lower p46_26Mask p46_26Stock p46_26Goal 8 := by
  apply lowerDag _ _ _ _ p46_26Autos _ _ _ p46_26Known _ p46_26Roots p46_26NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p46_26Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p46_30Mask : Word := 0x78079e780
abbrev p46_30Goal : Word := targetWord &&& p46_30Mask
def p46_30Stock := projectDAGStock p46_30Mask sBase [1, 2, 3, 5, 7, 8, 9, 10]
def p46_30Fact : Bound := (p46_30Mask,p46_30Stock,9,p46_30Goal)
def p46_30Witnesses := unpackWitnesses p46_30Stock []
def p46_30Cuts : List Bound := [p46_26Fact]
def p46_30Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p46_30Data : Forest := fun _ => (0,0)
def p46_30States := dagTrace p46_30Mask p46_30Stock 8 p46_30Data
def p46_30MoveCert : List (DagMoveRecord 256) := []
def p46_30Moves := dagMoves p46_30MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_30Autos : DagMovesOK p46_30Mask p46_30Goal 256 p46_30Moves := dagMovesOfCheck (by decide +kernel)
def p46_30Sample : DagSample := (0,0)
def p46_30Tags : Nat → List DagSignals := fun _ => []
def p46_30Check := dagCheckNode p46_30Mask p46_30Goal none (dagKnownCloses p46_30Goal p46_30Cuts) 0 p46_30States p46_30Moves p46_30Links p46_30Sample p46_30Tags
def p46_30RootAt (token : Nat) : Bool :=
  let s := rootState p46_30Stock 8 token
  !dagAllowedRoot p46_30Witnesses s.2.1 || dagLocal p46_30Mask p46_30Goal none (dagKnownCloses p46_30Goal p46_30Cuts) s ||
  dagRef 0 p46_30States p46_30Moves p46_30Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_30RootAll_0 : treeBlock 0 64 p46_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_30RootAll_64 : treeBlock 64 64 p46_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_30RootAll_128 : treeBlock 128 64 p46_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_30RootAll_192 : treeBlock 192 64 p46_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_30RootAll_m1_0 : treeBlock 0 128 p46_30RootAt = true := @treeBlock_merge 0 64 64 p46_30RootAt p46_30RootAll_0 p46_30RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_30RootAll_m1_128 : treeBlock 128 128 p46_30RootAt = true := @treeBlock_merge 128 64 64 p46_30RootAt p46_30RootAll_128 p46_30RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_30RootAll_m2_0 : treeBlock 0 256 p46_30RootAt = true := @treeBlock_merge 0 128 128 p46_30RootAt p46_30RootAll_m1_0 p46_30RootAll_m1_128
theorem p46_30RootAll : treeBlock 0 256 p46_30RootAt = true := p46_30RootAll_m2_0
theorem p46_30NodeAll : treeBlock 0 0 p46_30Check = true := rfl
theorem p46_30Roots : dagCheckRoots p46_30Mask p46_30Goal none (dagKnownCloses p46_30Goal p46_30Cuts) p46_30Witnesses (dagRef 0 p46_30States p46_30Moves p46_30Links 0) p46_30Stock 8 = true := p46_30RootAll
theorem p46_30Known : Known p46_30Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p46_26Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p46_30Lower : Lower p46_30Mask p46_30Stock p46_30Goal 9 := by
  apply lowerDag _ _ _ _ p46_30Autos _ _ _ p46_30Known _ p46_30Roots p46_30NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p46_30Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p54_27Mask : Word := 0x6db01b6c0
abbrev p54_27Goal : Word := targetWord &&& p54_27Mask
def p54_27Stock := projectDAGStock p54_27Mask sBase [1, 2, 4, 5, 6, 7, 9, 10]
def p54_27Fact : Bound := (p54_27Mask,p54_27Stock,9,p54_27Goal)
def p54_27Witnesses := unpackWitnesses p54_27Stock []
def p54_27Cuts : List Bound := [p54_11Fact]
def p54_27Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p54_27Data : Forest := fun _ => (0,0)
def p54_27States := dagTrace p54_27Mask p54_27Stock 8 p54_27Data
def p54_27MoveCert : List (DagMoveRecord 256) := []
def p54_27Moves := dagMoves p54_27MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_27Autos : DagMovesOK p54_27Mask p54_27Goal 256 p54_27Moves := dagMovesOfCheck (by decide +kernel)
def p54_27Sample : DagSample := (0,0)
def p54_27Tags : Nat → List DagSignals := fun _ => []
def p54_27Check := dagCheckNode p54_27Mask p54_27Goal none (dagKnownCloses p54_27Goal p54_27Cuts) 0 p54_27States p54_27Moves p54_27Links p54_27Sample p54_27Tags
def p54_27RootAt (token : Nat) : Bool :=
  let s := rootState p54_27Stock 8 token
  !dagAllowedRoot p54_27Witnesses s.2.1 || dagLocal p54_27Mask p54_27Goal none (dagKnownCloses p54_27Goal p54_27Cuts) s ||
  dagRef 0 p54_27States p54_27Moves p54_27Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_27RootAll_0 : treeBlock 0 64 p54_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_27RootAll_64 : treeBlock 64 64 p54_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_27RootAll_128 : treeBlock 128 64 p54_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_27RootAll_192 : treeBlock 192 64 p54_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_27RootAll_m1_0 : treeBlock 0 128 p54_27RootAt = true := @treeBlock_merge 0 64 64 p54_27RootAt p54_27RootAll_0 p54_27RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_27RootAll_m1_128 : treeBlock 128 128 p54_27RootAt = true := @treeBlock_merge 128 64 64 p54_27RootAt p54_27RootAll_128 p54_27RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_27RootAll_m2_0 : treeBlock 0 256 p54_27RootAt = true := @treeBlock_merge 0 128 128 p54_27RootAt p54_27RootAll_m1_0 p54_27RootAll_m1_128
theorem p54_27RootAll : treeBlock 0 256 p54_27RootAt = true := p54_27RootAll_m2_0
theorem p54_27NodeAll : treeBlock 0 0 p54_27Check = true := rfl
theorem p54_27Roots : dagCheckRoots p54_27Mask p54_27Goal none (dagKnownCloses p54_27Goal p54_27Cuts) p54_27Witnesses (dagRef 0 p54_27States p54_27Moves p54_27Links 0) p54_27Stock 8 = true := p54_27RootAll
theorem p54_27Known : Known p54_27Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p54_11Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_27Lower : Lower p54_27Mask p54_27Stock p54_27Goal 9 := by
  apply lowerDag _ _ _ _ p54_27Autos _ _ _ p54_27Known _ p54_27Roots p54_27NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p54_27Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p62_31Mask : Word := 0x7df7df7c0
abbrev p62_31Goal : Word := targetWord &&& p62_31Mask
def p62_31Stock := projectDAGStock p62_31Mask sBase [1, 2, 3, 4, 5, 6, 7, 8, 9, 10]
def p62_31Fact : Bound := (p62_31Mask,p62_31Stock,12,p62_31Goal)
def p62_31Witnesses := unpackWitnesses p62_31Stock []
def p62_31Cuts : List Bound := [p62_15Fact, p62_23Fact, p62_27Fact, p62_29Fact, p62_30Fact, p46_31Fact, p30_31Fact, p58_31Fact, p54_31Fact, p60_31Fact, p58_29Fact, p60_23Fact, p30_29Fact, p58_27Fact, p60_30Fact, p62_28Fact, p30_27Fact, p60_15Fact, p62_7Fact, p62_26Fact, p30_15Fact, p62_19Fact, p46_30Fact, p62_11Fact, p54_27Fact]
def p62_31Links : DagLinks := dagLookupLinks 0xb10b10b01af1ae1ad1ac1ab1ab0ab0ab0ab0ab0ab0ab0ab0a92a72a52a50a50a50a50a50a50a41a40a319f49f09f09f09f09f09f09f09f09d29d09d09d09c19b19a19739619429138f28b48a18918818628247d57c17c07b17837627427136e36c26936816626606516416316125f25e15c25b15925635335124e34c24844263c63753162f22b42561d81941450e601d001 0x5f04cbe06d78132f9a0de04cbcc5770d32e81b5b358b209974d06d0265a058b86b171906db15d8040b4055658aec0205804cb00995e53a2b14560406e051580d2aca13c02890c5150101c8144b328a806934d9261ac490588c09914cd2419a53935a526aec0d28fb250f4c9ecc910d327b20ce62b86698e810268154c02a96081218d250203903470081240aa4620420588ac691c101b81a433586c081180aa2e2041058892830cd61a8203d04c840990410211a0413407c08100cd1f82040c407a080ff131f6263d0406e068f0d01c81a3a35870098d8101de203a3586a080e7101c1ac37c406c6b0d4131a32c266345b268ccd0190261303459268c59312b1a303405e098480d1433227658466b080d3088202e02a5b898b310111a61f340380c8af19156262994150cc878d30802027664360c89b1912e201d3402c0b0931311b3222640340c854160782021c4c40cc87d900f1ac1d340320c85016070201c640366b068160c82618c582f89858d00a82c1404c278984b1008b32103581e098381006e380cc58178982a5c04ca0086640ecb01990029ac0434c060e0081900820003ff 12 4 12 7 0 5
def p62_31Data : Forest := fun i => decodeNode 7 19 0x341b6c5764d067320c462b88055118add8263694e6a068ce509901a309355926aafd9157a62a64152c56a40a94815280404c080940a9262023040440548710104a09f3583e6806cd00d62017c4c2d89854100a9a013c40226b04710081ac10c401e6b03c1307b2c0e3401a0983593061a00c04c180542f13056200ac6413898265044b3209664118c81f1003e26066640cc801b1302b32056400a6b014d002b2004358080b010130262c03c4c066800c160182603c4c058800999011ac0204c040800b1c00e2c01c4c032e0065000b320165802c8004d6009a601070020c80410009ff80 i
def p62_31States := dagTrace p62_31Mask p62_31Stock 11 p62_31Data
def p62_31MoveCert : List (DagMoveRecord 256) := []
def p62_31Moves := dagMoves p62_31MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31Autos : DagMovesOK p62_31Mask p62_31Goal 256 p62_31Moves := dagMovesOfCheck (by decide +kernel)
def p62_31Sample : DagSample := (0x4016100404013030582a0805084381e0906824080506c141e11020241b0c05812160301c281e0704c1a0f0681c3e100a03044070a0840c1e0c0300c1b0684c3e19070302a1605020441a0905814160a03c441903030281a0703c38190a8843e070e0581a100a04c120811084441e0a83c1a190c06c28160683044100c0783e130486c301a0481c2808,61)
def p62_31Tags := dagTraceTags p62_31Mask 61 (dagTagBases p62_31Stock 0x3401820098060280089042402282a080990000182020029000a90c045210480882131010021400c4103000083020014800288a8030658032009300a04410000b1105421180112224020044003 0x19c00806a24608010040004008480ae000c504130408080001c0c00141240463403811000449c0201411104305002040040009011204c44281292224040001c050042090028c60142480400a 61) 11 p62_31Data
def p62_31Check := dagCheckNode p62_31Mask p62_31Goal none (dagKnownCloses p62_31Goal p62_31Cuts) 96 p62_31States p62_31Moves p62_31Links p62_31Sample p62_31Tags
def p62_31RootAt (token : Nat) : Bool :=
  let s := rootState p62_31Stock 11 token
  !dagAllowedRoot p62_31Witnesses s.2.1 || dagLocal p62_31Mask p62_31Goal none (dagKnownCloses p62_31Goal p62_31Cuts) s ||
  dagRef 96 p62_31States p62_31Moves p62_31Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31RootAll_0 : treeBlock 0 64 p62_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31RootAll_64 : treeBlock 64 64 p62_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31RootAll_128 : treeBlock 128 64 p62_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31RootAll_192 : treeBlock 192 64 p62_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31RootAll_256 : treeBlock 256 64 p62_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31RootAll_320 : treeBlock 320 64 p62_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31RootAll_384 : treeBlock 384 64 p62_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31RootAll_448 : treeBlock 448 64 p62_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31RootAll_512 : treeBlock 512 64 p62_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31RootAll_576 : treeBlock 576 64 p62_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31RootAll_640 : treeBlock 640 64 p62_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31RootAll_704 : treeBlock 704 64 p62_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31RootAll_768 : treeBlock 768 64 p62_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31RootAll_832 : treeBlock 832 64 p62_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31RootAll_896 : treeBlock 896 64 p62_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31RootAll_960 : treeBlock 960 64 p62_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31RootAll_m1_0 : treeBlock 0 128 p62_31RootAt = true := @treeBlock_merge 0 64 64 p62_31RootAt p62_31RootAll_0 p62_31RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31RootAll_m1_128 : treeBlock 128 128 p62_31RootAt = true := @treeBlock_merge 128 64 64 p62_31RootAt p62_31RootAll_128 p62_31RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31RootAll_m1_256 : treeBlock 256 128 p62_31RootAt = true := @treeBlock_merge 256 64 64 p62_31RootAt p62_31RootAll_256 p62_31RootAll_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31RootAll_m1_384 : treeBlock 384 128 p62_31RootAt = true := @treeBlock_merge 384 64 64 p62_31RootAt p62_31RootAll_384 p62_31RootAll_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31RootAll_m1_512 : treeBlock 512 128 p62_31RootAt = true := @treeBlock_merge 512 64 64 p62_31RootAt p62_31RootAll_512 p62_31RootAll_576
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31RootAll_m1_640 : treeBlock 640 128 p62_31RootAt = true := @treeBlock_merge 640 64 64 p62_31RootAt p62_31RootAll_640 p62_31RootAll_704
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31RootAll_m1_768 : treeBlock 768 128 p62_31RootAt = true := @treeBlock_merge 768 64 64 p62_31RootAt p62_31RootAll_768 p62_31RootAll_832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31RootAll_m1_896 : treeBlock 896 128 p62_31RootAt = true := @treeBlock_merge 896 64 64 p62_31RootAt p62_31RootAll_896 p62_31RootAll_960
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31RootAll_m2_0 : treeBlock 0 256 p62_31RootAt = true := @treeBlock_merge 0 128 128 p62_31RootAt p62_31RootAll_m1_0 p62_31RootAll_m1_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31RootAll_m2_256 : treeBlock 256 256 p62_31RootAt = true := @treeBlock_merge 256 128 128 p62_31RootAt p62_31RootAll_m1_256 p62_31RootAll_m1_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31RootAll_m2_512 : treeBlock 512 256 p62_31RootAt = true := @treeBlock_merge 512 128 128 p62_31RootAt p62_31RootAll_m1_512 p62_31RootAll_m1_640
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31RootAll_m2_768 : treeBlock 768 256 p62_31RootAt = true := @treeBlock_merge 768 128 128 p62_31RootAt p62_31RootAll_m1_768 p62_31RootAll_m1_896
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31RootAll_m3_0 : treeBlock 0 512 p62_31RootAt = true := @treeBlock_merge 0 256 256 p62_31RootAt p62_31RootAll_m2_0 p62_31RootAll_m2_256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31RootAll_m3_512 : treeBlock 512 512 p62_31RootAt = true := @treeBlock_merge 512 256 256 p62_31RootAt p62_31RootAll_m2_512 p62_31RootAll_m2_768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31RootAll_m4_0 : treeBlock 0 1024 p62_31RootAt = true := @treeBlock_merge 0 512 512 p62_31RootAt p62_31RootAll_m3_0 p62_31RootAll_m3_512
theorem p62_31RootAll : treeBlock 0 1024 p62_31RootAt = true := p62_31RootAll_m4_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31NodeAll_0 : treeBlock 0 16 p62_31Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31NodeAll_16 : treeBlock 16 16 p62_31Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31NodeAll_32 : treeBlock 32 16 p62_31Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31NodeAll_48 : treeBlock 48 16 p62_31Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31NodeAll_64 : treeBlock 64 16 p62_31Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31NodeAll_80 : treeBlock 80 16 p62_31Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31NodeAll_m1_0 : treeBlock 0 32 p62_31Check = true := @treeBlock_merge 0 16 16 p62_31Check p62_31NodeAll_0 p62_31NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31NodeAll_m1_32 : treeBlock 32 32 p62_31Check = true := @treeBlock_merge 32 16 16 p62_31Check p62_31NodeAll_32 p62_31NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31NodeAll_m1_64 : treeBlock 64 32 p62_31Check = true := @treeBlock_merge 64 16 16 p62_31Check p62_31NodeAll_64 p62_31NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31NodeAll_m2_0 : treeBlock 0 64 p62_31Check = true := @treeBlock_merge 0 32 32 p62_31Check p62_31NodeAll_m1_0 p62_31NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31NodeAll_m3_0 : treeBlock 0 96 p62_31Check = true := @treeBlock_merge 0 64 32 p62_31Check p62_31NodeAll_m2_0 p62_31NodeAll_m1_64
theorem p62_31NodeAll : treeBlock 0 96 p62_31Check = true := p62_31NodeAll_m3_0
theorem p62_31Roots : dagCheckRoots p62_31Mask p62_31Goal none (dagKnownCloses p62_31Goal p62_31Cuts) p62_31Witnesses (dagRef 96 p62_31States p62_31Moves p62_31Links 0) p62_31Stock 11 = true := p62_31RootAll
theorem p62_31Known : Known p62_31Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p54_27Lower) p62_11Lower) p46_30Lower) p62_19Lower) p30_15Lower) p62_26Lower) p62_7Lower) p60_15Lower) p30_27Lower) p62_28Lower) p60_30Lower) p58_27Lower) p30_29Lower) p60_23Lower) p58_29Lower) p60_31Lower) p54_31Lower) p58_31Lower) p30_31Lower) p46_31Lower) p62_30Lower) p62_29Lower) p62_27Lower) p62_23Lower) p62_15Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_31Lower : Lower p62_31Mask p62_31Stock p62_31Goal 12 := by
  apply lowerDag _ _ _ _ p62_31Autos _ _ _ p62_31Known _ p62_31Roots p62_31NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p62_31Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p62_63Mask : Word := 0xfffffffc0
abbrev p62_63Goal : Word := targetWord &&& p62_63Mask
def p62_63Stock := projectDAGStock p62_63Mask sBase [1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
def p62_63Fact : Bound := (p62_63Mask,p62_63Stock,13,p62_63Goal)
def p62_63Witnesses := unpackWitnesses p62_63Stock []
def p62_63Cuts : List Bound := [p62_31Fact]
def p62_63Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p62_63Data : Forest := fun _ => (0,0)
def p62_63States := dagTrace p62_63Mask p62_63Stock 12 p62_63Data
def p62_63MoveCert : List (DagMoveRecord 256) := []
def p62_63Moves := dagMoves p62_63MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63Autos : DagMovesOK p62_63Mask p62_63Goal 256 p62_63Moves := dagMovesOfCheck (by decide +kernel)
def p62_63Sample : DagSample := (0,0)
def p62_63Tags : Nat → List DagSignals := fun _ => []
def p62_63Check := dagCheckNode p62_63Mask p62_63Goal none (dagKnownCloses p62_63Goal p62_63Cuts) 0 p62_63States p62_63Moves p62_63Links p62_63Sample p62_63Tags
def p62_63RootAt (token : Nat) : Bool :=
  let s := rootState p62_63Stock 12 token
  !dagAllowedRoot p62_63Witnesses s.2.1 || dagLocal p62_63Mask p62_63Goal none (dagKnownCloses p62_63Goal p62_63Cuts) s ||
  dagRef 0 p62_63States p62_63Moves p62_63Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_0 : treeBlock 0 64 p62_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_64 : treeBlock 64 64 p62_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_128 : treeBlock 128 64 p62_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_192 : treeBlock 192 64 p62_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_256 : treeBlock 256 64 p62_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_320 : treeBlock 320 64 p62_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_384 : treeBlock 384 64 p62_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_448 : treeBlock 448 64 p62_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_512 : treeBlock 512 64 p62_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_576 : treeBlock 576 64 p62_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_640 : treeBlock 640 64 p62_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_704 : treeBlock 704 64 p62_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_768 : treeBlock 768 64 p62_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_832 : treeBlock 832 64 p62_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_896 : treeBlock 896 64 p62_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_960 : treeBlock 960 64 p62_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_1024 : treeBlock 1024 64 p62_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_1088 : treeBlock 1088 64 p62_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_1152 : treeBlock 1152 64 p62_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_1216 : treeBlock 1216 64 p62_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_1280 : treeBlock 1280 64 p62_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_1344 : treeBlock 1344 64 p62_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_1408 : treeBlock 1408 64 p62_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_1472 : treeBlock 1472 64 p62_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_1536 : treeBlock 1536 64 p62_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_1600 : treeBlock 1600 64 p62_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_1664 : treeBlock 1664 64 p62_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_1728 : treeBlock 1728 64 p62_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_1792 : treeBlock 1792 64 p62_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_1856 : treeBlock 1856 64 p62_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_1920 : treeBlock 1920 64 p62_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_1984 : treeBlock 1984 64 p62_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_m1_0 : treeBlock 0 128 p62_63RootAt = true := @treeBlock_merge 0 64 64 p62_63RootAt p62_63RootAll_0 p62_63RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_m1_128 : treeBlock 128 128 p62_63RootAt = true := @treeBlock_merge 128 64 64 p62_63RootAt p62_63RootAll_128 p62_63RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_m1_256 : treeBlock 256 128 p62_63RootAt = true := @treeBlock_merge 256 64 64 p62_63RootAt p62_63RootAll_256 p62_63RootAll_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_m1_384 : treeBlock 384 128 p62_63RootAt = true := @treeBlock_merge 384 64 64 p62_63RootAt p62_63RootAll_384 p62_63RootAll_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_m1_512 : treeBlock 512 128 p62_63RootAt = true := @treeBlock_merge 512 64 64 p62_63RootAt p62_63RootAll_512 p62_63RootAll_576
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_m1_640 : treeBlock 640 128 p62_63RootAt = true := @treeBlock_merge 640 64 64 p62_63RootAt p62_63RootAll_640 p62_63RootAll_704
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_m1_768 : treeBlock 768 128 p62_63RootAt = true := @treeBlock_merge 768 64 64 p62_63RootAt p62_63RootAll_768 p62_63RootAll_832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_m1_896 : treeBlock 896 128 p62_63RootAt = true := @treeBlock_merge 896 64 64 p62_63RootAt p62_63RootAll_896 p62_63RootAll_960
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_m1_1024 : treeBlock 1024 128 p62_63RootAt = true := @treeBlock_merge 1024 64 64 p62_63RootAt p62_63RootAll_1024 p62_63RootAll_1088
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_m1_1152 : treeBlock 1152 128 p62_63RootAt = true := @treeBlock_merge 1152 64 64 p62_63RootAt p62_63RootAll_1152 p62_63RootAll_1216
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_m1_1280 : treeBlock 1280 128 p62_63RootAt = true := @treeBlock_merge 1280 64 64 p62_63RootAt p62_63RootAll_1280 p62_63RootAll_1344
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_m1_1408 : treeBlock 1408 128 p62_63RootAt = true := @treeBlock_merge 1408 64 64 p62_63RootAt p62_63RootAll_1408 p62_63RootAll_1472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_m1_1536 : treeBlock 1536 128 p62_63RootAt = true := @treeBlock_merge 1536 64 64 p62_63RootAt p62_63RootAll_1536 p62_63RootAll_1600
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_m1_1664 : treeBlock 1664 128 p62_63RootAt = true := @treeBlock_merge 1664 64 64 p62_63RootAt p62_63RootAll_1664 p62_63RootAll_1728
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_m1_1792 : treeBlock 1792 128 p62_63RootAt = true := @treeBlock_merge 1792 64 64 p62_63RootAt p62_63RootAll_1792 p62_63RootAll_1856
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_m1_1920 : treeBlock 1920 128 p62_63RootAt = true := @treeBlock_merge 1920 64 64 p62_63RootAt p62_63RootAll_1920 p62_63RootAll_1984
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_m2_0 : treeBlock 0 256 p62_63RootAt = true := @treeBlock_merge 0 128 128 p62_63RootAt p62_63RootAll_m1_0 p62_63RootAll_m1_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_m2_256 : treeBlock 256 256 p62_63RootAt = true := @treeBlock_merge 256 128 128 p62_63RootAt p62_63RootAll_m1_256 p62_63RootAll_m1_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_m2_512 : treeBlock 512 256 p62_63RootAt = true := @treeBlock_merge 512 128 128 p62_63RootAt p62_63RootAll_m1_512 p62_63RootAll_m1_640
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_m2_768 : treeBlock 768 256 p62_63RootAt = true := @treeBlock_merge 768 128 128 p62_63RootAt p62_63RootAll_m1_768 p62_63RootAll_m1_896
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_m2_1024 : treeBlock 1024 256 p62_63RootAt = true := @treeBlock_merge 1024 128 128 p62_63RootAt p62_63RootAll_m1_1024 p62_63RootAll_m1_1152
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_m2_1280 : treeBlock 1280 256 p62_63RootAt = true := @treeBlock_merge 1280 128 128 p62_63RootAt p62_63RootAll_m1_1280 p62_63RootAll_m1_1408
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_m2_1536 : treeBlock 1536 256 p62_63RootAt = true := @treeBlock_merge 1536 128 128 p62_63RootAt p62_63RootAll_m1_1536 p62_63RootAll_m1_1664
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_m2_1792 : treeBlock 1792 256 p62_63RootAt = true := @treeBlock_merge 1792 128 128 p62_63RootAt p62_63RootAll_m1_1792 p62_63RootAll_m1_1920
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_m3_0 : treeBlock 0 512 p62_63RootAt = true := @treeBlock_merge 0 256 256 p62_63RootAt p62_63RootAll_m2_0 p62_63RootAll_m2_256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_m3_512 : treeBlock 512 512 p62_63RootAt = true := @treeBlock_merge 512 256 256 p62_63RootAt p62_63RootAll_m2_512 p62_63RootAll_m2_768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_m3_1024 : treeBlock 1024 512 p62_63RootAt = true := @treeBlock_merge 1024 256 256 p62_63RootAt p62_63RootAll_m2_1024 p62_63RootAll_m2_1280
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_m3_1536 : treeBlock 1536 512 p62_63RootAt = true := @treeBlock_merge 1536 256 256 p62_63RootAt p62_63RootAll_m2_1536 p62_63RootAll_m2_1792
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_m4_0 : treeBlock 0 1024 p62_63RootAt = true := @treeBlock_merge 0 512 512 p62_63RootAt p62_63RootAll_m3_0 p62_63RootAll_m3_512
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_m4_1024 : treeBlock 1024 1024 p62_63RootAt = true := @treeBlock_merge 1024 512 512 p62_63RootAt p62_63RootAll_m3_1024 p62_63RootAll_m3_1536
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63RootAll_m5_0 : treeBlock 0 2048 p62_63RootAt = true := @treeBlock_merge 0 1024 1024 p62_63RootAt p62_63RootAll_m4_0 p62_63RootAll_m4_1024
theorem p62_63RootAll : treeBlock 0 2048 p62_63RootAt = true := p62_63RootAll_m5_0
theorem p62_63NodeAll : treeBlock 0 0 p62_63Check = true := rfl
theorem p62_63Roots : dagCheckRoots p62_63Mask p62_63Goal none (dagKnownCloses p62_63Goal p62_63Cuts) p62_63Witnesses (dagRef 0 p62_63States p62_63Moves p62_63Links 0) p62_63Stock 12 = true := p62_63RootAll
theorem p62_63Known : Known p62_63Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p62_31Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p62_63Lower : Lower p62_63Mask p62_63Stock p62_63Goal 13 := by
  apply lowerDag _ _ _ _ p62_63Autos _ _ _ p62_63Known _ p62_63Roots p62_63NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p62_63Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def prootMask : Word := 0xfffffffff
abbrev prootGoal : Word := targetWord &&& prootMask
def prootStock := projectDAGStock prootMask sBase [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
def prootFact : Bound := (prootMask,prootStock,13,prootGoal)
def prootWitnesses := unpackWitnesses prootStock []
def prootCuts : List Bound := [p62_63Fact]
def prootLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def prootData : Forest := fun _ => (0,0)
def prootStates := dagTrace prootMask prootStock 12 prootData
def prootMoveCert : List (DagMoveRecord 256) := []
def prootMoves := dagMoves prootMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootAutos : DagMovesOK prootMask prootGoal 256 prootMoves := dagMovesOfCheck (by decide +kernel)
def prootSample : DagSample := (0,0)
def prootTags : Nat → List DagSignals := fun _ => []
def prootCheck := dagCheckNode prootMask prootGoal none (dagKnownCloses prootGoal prootCuts) 0 prootStates prootMoves prootLinks prootSample prootTags
def prootRootAt (token : Nat) : Bool :=
  let s := rootState prootStock 12 token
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
theorem prootRoots : dagCheckRoots prootMask prootGoal none (dagKnownCloses prootGoal prootCuts) prootWitnesses (dagRef 0 prootStates prootMoves prootLinks 0) prootStock 12 = true := prootRootAll
theorem prootKnown : Known prootCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p62_63Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootLower : Lower prootMask prootStock prootGoal 13 := by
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

def exampleCircuit : Circuit := ⟨[⟨.or, [2, 7]⟩, ⟨.or, [3, 9]⟩, ⟨.or, [4, 10]⟩, ⟨.or, [1, 14]⟩, ⟨.or, [12, 11]⟩, ⟨.and, [13, 14]⟩, ⟨.or, [17, 16]⟩, ⟨.or, [13, 6]⟩, ⟨.or, [18, 5]⟩, ⟨.and, [19, 20]⟩, ⟨.or, [18, 8]⟩, ⟨.and, [15, 22]⟩, ⟨.or, [23, 21]⟩], 24⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exactLower (C : PEqualNP.CircuitLowerBounds.Circuit) (hf : PEqualNP.MetaComplexity.Monotone2 C)
    (hr : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10448640384 (6 * i.val + j.val)) C) : 13 ≤ C.size := by
  let raw : List (BitVec 36) := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820]
  let target : BitVec 36 := 0x26ec99980
  have lower : Lower (fullMask 36) (raw.map BitVec.toNat) target.toNat 13 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) prootLower
  have hf2 : PEqualNP.MetaComplexity.FanInTwo C := by
    intro g hg
    have h := hf g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
    exact ⟨by tauto, h.2⟩
  exact promLower raw target 13 _ (by decide +kernel) (by decide +kernel) lower C hf2 hf hr

end PEqualNP.Outside.V_meta_124355__k13

open PEqualNP.Outside.V_meta_124355__k13 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124355__k13 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10448640384 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 10448640384 (6 * i.val + j.val)) C →
  13 ≤ C.size) := by
  refine ⟨⟨exampleCircuit, ?_, ?_, ?_, ?_⟩, fun C hf _ hr => exactLower C hf hr⟩
  · simp [exampleCircuit, PEqualNP.MetaComplexity.Monotone2]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
