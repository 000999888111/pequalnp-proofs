import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.V_meta_124297__k13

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
def targetWord : Word := 0x1f37c0607

def p25_52Mask : Word := 0x34d00034
abbrev p25_52Goal : Word := targetWord &&& p25_52Mask
def p25_52Stock := projectDAGStock p25_52Mask sBase [0, 3, 4, 8, 10, 11]
def p25_52Fact : Bound := (p25_52Mask,p25_52Stock,7,p25_52Goal)
def p25_52Witnesses := unpackWitnesses p25_52Stock []
def p25_52Cuts : List Bound := []
def p25_52Links : DagLinks := dagLookupLinks 0x63831c18e0c7063831c18e0c706307143881c30e107081840c206103081840c20600b001800c006003001800bf0df06f05780bc05e02e85721b715b06d43681b30d906c81640b205902c81602af0d592a454e2a515206901480a024f0a743343971cb065432438f1c7062c71418a0438e145081830c1060810407f1be89e86f21780bb85d82e637303905bc6da26c0b411946c626112f89744b815b0ac89548a054c22410eda7223521798b4456226291108043461528890060001 0x1b8073798e6f01cdc021bcc73898e7001cdec51b98a3798e6e01cd8039b4043600e6d01cd8021b0043680e6d628d8039acc72e0145b01cd40519d8a3318e54028ca0399e4d2b00e69628aa069a18a2b19a5000ccec5198ca328145401cb605170073180e48028a20391c04280136401ec40258c072b80e5d626b663b20076db145c328c4051780a288144801c8a0213806270135801ec2025818a221925f028bcc515c0a2e9935b31e90023724d293125c628b6651680a2cb1458628ae0515e4d2a49a5631caa03951892a3135331da203b4e4d2931251934a06513c0a2600e4a0109cc512c0d248084d62892021318a2581a4a31c9206920ca238144662888669158a220124393484c4894101180e4193480c80fcc70f8203e01c7a668f00d1d8141901874c60b8cd1381a1d02875264e58a5c195373296c650640c9a8153402966050c8079080e9c01c28024c58a1502030934340804c07088082f62a5cc52b58a1101b1802658024ad8a150202993440080a18a93b14a66284666c4c0452e202462846680881010c9a200403ec62798a8eb149c6283666a680d4cb14183402e080580d0a808146282668048c90882010c411ec7a398a86b148c6281668428d0449a0080420e08218100281b04035060680809808090003f 13 5 12 7 0 6
def p25_52Data : Forest := fun i => decodeNode 7 19 0xc72f00e5e31caa039558a2600e4b31c940510d8a203143f62876650ec0a1d80f3701c6c050cc04973142d02858c50acc993b14253284a050958a1231423934426388007103131d93438c48724d0d9941a02834c50658a0c314170342e638580d0b194150282ac50518a090121293422c48464d083201031c2003840cd0781a0f0281f264358a469950d3291a650340a868148d0281a03c358a0649a0b62a14c52298a050090a62812080264d04315076290ec501f1003314063400c0801a4d028200563108c54118a42314043350806a118a019a003040060680c0401b1402340046480810016208163d02c54058a40b14013420268204d0008210104102080040d8081a810340204c04048081f80 i
def p25_52States := dagTrace p25_52Mask p25_52Stock 6 p25_52Data
def p25_52MoveCert : List (DagMoveRecord 256) := []
def p25_52Moves := dagMoves p25_52MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_52Autos : DagMovesOK p25_52Mask p25_52Goal 256 p25_52Moves := dagMovesOfCheck (by decide +kernel)
def p25_52Sample : DagSample := (0x8020b8740a160d008341c0b850341d0205834140b858081c,11)
def p25_52Tags := dagTraceTags p25_52Mask 11 (dagTagBases p25_52Stock 0x10814b94894497480 0x1914091a835111509 11) 6 p25_52Data
def p25_52Check := dagCheckNode p25_52Mask p25_52Goal none (dagKnownCloses p25_52Goal p25_52Cuts) 114 p25_52States p25_52Moves p25_52Links p25_52Sample p25_52Tags
def p25_52RootAt (token : Nat) : Bool :=
  let s := rootState p25_52Stock 6 token
  !dagAllowedRoot p25_52Witnesses s.2.1 || dagLocal p25_52Mask p25_52Goal none (dagKnownCloses p25_52Goal p25_52Cuts) s ||
  dagRef 114 p25_52States p25_52Moves p25_52Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_52RootAll_0 : treeBlock 0 64 p25_52RootAt = true := by decide +kernel
theorem p25_52RootAll : treeBlock 0 64 p25_52RootAt = true := p25_52RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_52NodeAll_0 : treeBlock 0 16 p25_52Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_52NodeAll_16 : treeBlock 16 16 p25_52Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_52NodeAll_32 : treeBlock 32 16 p25_52Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_52NodeAll_48 : treeBlock 48 16 p25_52Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_52NodeAll_64 : treeBlock 64 16 p25_52Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_52NodeAll_80 : treeBlock 80 16 p25_52Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_52NodeAll_96 : treeBlock 96 16 p25_52Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_52NodeAll_112 : treeBlock 112 2 p25_52Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_52NodeAll_m1_0 : treeBlock 0 32 p25_52Check = true := @treeBlock_merge 0 16 16 p25_52Check p25_52NodeAll_0 p25_52NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_52NodeAll_m1_32 : treeBlock 32 32 p25_52Check = true := @treeBlock_merge 32 16 16 p25_52Check p25_52NodeAll_32 p25_52NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_52NodeAll_m1_64 : treeBlock 64 32 p25_52Check = true := @treeBlock_merge 64 16 16 p25_52Check p25_52NodeAll_64 p25_52NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_52NodeAll_m1_96 : treeBlock 96 18 p25_52Check = true := @treeBlock_merge 96 16 2 p25_52Check p25_52NodeAll_96 p25_52NodeAll_112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_52NodeAll_m2_0 : treeBlock 0 64 p25_52Check = true := @treeBlock_merge 0 32 32 p25_52Check p25_52NodeAll_m1_0 p25_52NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_52NodeAll_m2_64 : treeBlock 64 50 p25_52Check = true := @treeBlock_merge 64 32 18 p25_52Check p25_52NodeAll_m1_64 p25_52NodeAll_m1_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_52NodeAll_m3_0 : treeBlock 0 114 p25_52Check = true := @treeBlock_merge 0 64 50 p25_52Check p25_52NodeAll_m2_0 p25_52NodeAll_m2_64
theorem p25_52NodeAll : treeBlock 0 114 p25_52Check = true := p25_52NodeAll_m3_0
theorem p25_52Roots : dagCheckRoots p25_52Mask p25_52Goal none (dagKnownCloses p25_52Goal p25_52Cuts) p25_52Witnesses (dagRef 114 p25_52States p25_52Moves p25_52Links 0) p25_52Stock 6 = true := p25_52RootAll
theorem p25_52Known : Known p25_52Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_52Lower : Lower p25_52Mask p25_52Stock p25_52Goal 7 := by
  apply lowerDag _ _ _ _ p25_52Autos _ _ _ p25_52Known _ p25_52Roots p25_52NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p27_52Mask : Word := 0x34d00d34
abbrev p27_52Goal : Word := targetWord &&& p27_52Mask
def p27_52Stock := projectDAGStock p27_52Mask sBase [0, 1, 3, 4, 8, 10, 11]
def p27_52Fact : Bound := (p27_52Mask,p27_52Stock,8,p27_52Goal)
def p27_52Witnesses := unpackWitnesses p27_52Stock []
def p27_52Cuts : List Bound := [p25_52Fact]
def p27_52Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p27_52Data : Forest := fun _ => (0,0)
def p27_52States := dagTrace p27_52Mask p27_52Stock 7 p27_52Data
def p27_52MoveCert : List (DagMoveRecord 256) := []
def p27_52Moves := dagMoves p27_52MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_52Autos : DagMovesOK p27_52Mask p27_52Goal 256 p27_52Moves := dagMovesOfCheck (by decide +kernel)
def p27_52Sample : DagSample := (0,0)
def p27_52Tags : Nat → List DagSignals := fun _ => []
def p27_52Check := dagCheckNode p27_52Mask p27_52Goal none (dagKnownCloses p27_52Goal p27_52Cuts) 0 p27_52States p27_52Moves p27_52Links p27_52Sample p27_52Tags
def p27_52RootAt (token : Nat) : Bool :=
  let s := rootState p27_52Stock 7 token
  !dagAllowedRoot p27_52Witnesses s.2.1 || dagLocal p27_52Mask p27_52Goal none (dagKnownCloses p27_52Goal p27_52Cuts) s ||
  dagRef 0 p27_52States p27_52Moves p27_52Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_52RootAll_0 : treeBlock 0 64 p27_52RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_52RootAll_64 : treeBlock 64 64 p27_52RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_52RootAll_m1_0 : treeBlock 0 128 p27_52RootAt = true := @treeBlock_merge 0 64 64 p27_52RootAt p27_52RootAll_0 p27_52RootAll_64
theorem p27_52RootAll : treeBlock 0 128 p27_52RootAt = true := p27_52RootAll_m1_0
theorem p27_52NodeAll : treeBlock 0 0 p27_52Check = true := rfl
theorem p27_52Roots : dagCheckRoots p27_52Mask p27_52Goal none (dagKnownCloses p27_52Goal p27_52Cuts) p27_52Witnesses (dagRef 0 p27_52States p27_52Moves p27_52Links 0) p27_52Stock 7 = true := p27_52RootAll
theorem p27_52Known : Known p27_52Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p25_52Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_52Lower : Lower p27_52Mask p27_52Stock p27_52Goal 8 := by
  apply lowerDag _ _ _ _ p27_52Autos _ _ _ p27_52Known _ p27_52Roots p27_52NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p27_52Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p25_53Mask : Word := 0x35d40035
abbrev p25_53Goal : Word := targetWord &&& p25_53Mask
def p25_53Stock := projectDAGStock p25_53Mask sBase [0, 3, 4, 6, 8, 10, 11]
def p25_53Fact : Bound := (p25_53Mask,p25_53Stock,8,p25_53Goal)
def p25_53Witnesses := unpackWitnesses p25_53Stock []
def p25_53Cuts : List Bound := [p25_52Fact]
def p25_53Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p25_53Data : Forest := fun _ => (0,0)
def p25_53States := dagTrace p25_53Mask p25_53Stock 7 p25_53Data
def p25_53MoveCert : List (DagMoveRecord 256) := []
def p25_53Moves := dagMoves p25_53MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_53Autos : DagMovesOK p25_53Mask p25_53Goal 256 p25_53Moves := dagMovesOfCheck (by decide +kernel)
def p25_53Sample : DagSample := (0,0)
def p25_53Tags : Nat → List DagSignals := fun _ => []
def p25_53Check := dagCheckNode p25_53Mask p25_53Goal none (dagKnownCloses p25_53Goal p25_53Cuts) 0 p25_53States p25_53Moves p25_53Links p25_53Sample p25_53Tags
def p25_53RootAt (token : Nat) : Bool :=
  let s := rootState p25_53Stock 7 token
  !dagAllowedRoot p25_53Witnesses s.2.1 || dagLocal p25_53Mask p25_53Goal none (dagKnownCloses p25_53Goal p25_53Cuts) s ||
  dagRef 0 p25_53States p25_53Moves p25_53Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_53RootAll_0 : treeBlock 0 64 p25_53RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_53RootAll_64 : treeBlock 64 64 p25_53RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_53RootAll_m1_0 : treeBlock 0 128 p25_53RootAt = true := @treeBlock_merge 0 64 64 p25_53RootAt p25_53RootAll_0 p25_53RootAll_64
theorem p25_53RootAll : treeBlock 0 128 p25_53RootAt = true := p25_53RootAll_m1_0
theorem p25_53NodeAll : treeBlock 0 0 p25_53Check = true := rfl
theorem p25_53Roots : dagCheckRoots p25_53Mask p25_53Goal none (dagKnownCloses p25_53Goal p25_53Cuts) p25_53Witnesses (dagRef 0 p25_53States p25_53Moves p25_53Links 0) p25_53Stock 7 = true := p25_53RootAll
theorem p25_53Known : Known p25_53Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p25_52Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_53Lower : Lower p25_53Mask p25_53Stock p25_53Goal 8 := by
  apply lowerDag _ _ _ _ p25_53Autos _ _ _ p25_53Known _ p25_53Roots p25_53NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p25_53Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p19_21Mask : Word := 0x15000555
abbrev p19_21Goal : Word := targetWord &&& p19_21Mask
def p19_21Stock := projectDAGStock p19_21Mask sBase [0, 1, 4, 6, 8, 10]
def p19_21Fact : Bound := (p19_21Mask,p19_21Stock,7,p19_21Goal)
def p19_21Witnesses := unpackWitnesses p19_21Stock []
def p19_21Cuts : List Bound := []
def p19_21Links : DagLinks := dagLookupLinks 0x16e0b705b82dc16e0b705b82dc16e0b705a8ad03661b20d902c81640b205902c81640b20580ac01600b005802c01600b005802b855a1ac0d586a45501a70d306943481a30d1068434019e14e86703380991cb0e50524290147863451818b0c5062430e2860c2860c50418204102081040810bf89f82f63781bb85d82e63701b785b06d42662318d7c8ba25b12c89548a624f2249910a8424011d94dc86a22f315909c84641668894060001 0x19c0a320086401cce0399cca330146501cc605190073180e64628c6c51880a308086201cc202188073100861028c20515cca300146001caac617c072f0145d018be0557406af0095b334b8639740a2d98e47034b8c51180d2db1a5a028b2051400d2b80c580289c069340d260144b034ae031598d2501455630a8039200922018500349c021480a2501a4c028920394c0aa780f4800ea4c69340d270154a01ea201d424d27b1a4e0349a069318a62192cb0299526924ca2431a470348c05114072219a410287e03910cd2101a430287c020fcc72101a4131c80050fcca1f01a303345c63884101e80c3c32876068a4d0161942831c3e068e8cd9a9933931e70054dc0a5b0143563468668ccca1918e1604062c6874101699a1c0405c654a4c79301b2303536068c24d17b1a2e33434080b4cd0c8202c62956652940d9101a980342a04aab0f14ca0283282e0689d8d0b01e260344a0509250119a02233428078864d5031b1f6353cc6850cc4e81b1c03536068680a8c814980282e03c58038ab1a1434026068480a0880e109351ec6c398d46b1a0c33e1666c28cd4499a0832a0e65218ca0298f04042060820810008188003f 13 5 12 7 0 6
def p19_21Data : Forest := fun i => decodeNode 7 19 0x328b6051480729314476288c021040a1f80e3c02a6e024dc0a1b3143463466050cc0a190143001858c68ad8c1480e2902a3ec6878038e49a1b634360686c0d0d314990293326860ca0c31a170342e0505c070b99a150282a06850c7098141332824068480608994100342066c38c7870150e0291c050398d0699a0d3281a638358d0649a096341266824cd04314873290f8781a5003194066340a068140a02ca00434008668124d41b1b0363506c680c0d8181a83034060540c0a418140301e0601c0d8d011a0020340405008070149a8163602c6a058d0099f013360266a04cd00995013290265004c7808210104102080040c4081f80 i
def p19_21States := dagTrace p19_21Mask p19_21Stock 6 p19_21Data
def p19_21MoveCert : List (DagMoveRecord 256) := []
def p19_21Moves := dagMoves p19_21MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_21Autos : DagMovesOK p19_21Mask p19_21Goal 256 p19_21Moves := dagMovesOfCheck (by decide +kernel)
def p19_21Sample : DagSample := (0x1018030280802020700c000d00834180202808000d0700c18,11)
def p19_21Tags := dagTraceTags p19_21Mask 11 (dagTagBases p19_21Stock 0x1451208ab24d04164 0xc64324820cb2098c 11) 6 p19_21Data
def p19_21Check := dagCheckNode p19_21Mask p19_21Goal none (dagKnownCloses p19_21Goal p19_21Cuts) 104 p19_21States p19_21Moves p19_21Links p19_21Sample p19_21Tags
def p19_21RootAt (token : Nat) : Bool :=
  let s := rootState p19_21Stock 6 token
  !dagAllowedRoot p19_21Witnesses s.2.1 || dagLocal p19_21Mask p19_21Goal none (dagKnownCloses p19_21Goal p19_21Cuts) s ||
  dagRef 104 p19_21States p19_21Moves p19_21Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_21RootAll_0 : treeBlock 0 64 p19_21RootAt = true := by decide +kernel
theorem p19_21RootAll : treeBlock 0 64 p19_21RootAt = true := p19_21RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_21NodeAll_0 : treeBlock 0 16 p19_21Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_21NodeAll_16 : treeBlock 16 16 p19_21Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_21NodeAll_32 : treeBlock 32 16 p19_21Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_21NodeAll_48 : treeBlock 48 16 p19_21Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_21NodeAll_64 : treeBlock 64 16 p19_21Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_21NodeAll_80 : treeBlock 80 16 p19_21Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_21NodeAll_96 : treeBlock 96 8 p19_21Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_21NodeAll_m1_0 : treeBlock 0 32 p19_21Check = true := @treeBlock_merge 0 16 16 p19_21Check p19_21NodeAll_0 p19_21NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_21NodeAll_m1_32 : treeBlock 32 32 p19_21Check = true := @treeBlock_merge 32 16 16 p19_21Check p19_21NodeAll_32 p19_21NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_21NodeAll_m1_64 : treeBlock 64 32 p19_21Check = true := @treeBlock_merge 64 16 16 p19_21Check p19_21NodeAll_64 p19_21NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_21NodeAll_m2_0 : treeBlock 0 64 p19_21Check = true := @treeBlock_merge 0 32 32 p19_21Check p19_21NodeAll_m1_0 p19_21NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_21NodeAll_m2_64 : treeBlock 64 40 p19_21Check = true := @treeBlock_merge 64 32 8 p19_21Check p19_21NodeAll_m1_64 p19_21NodeAll_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_21NodeAll_m3_0 : treeBlock 0 104 p19_21Check = true := @treeBlock_merge 0 64 40 p19_21Check p19_21NodeAll_m2_0 p19_21NodeAll_m2_64
theorem p19_21NodeAll : treeBlock 0 104 p19_21Check = true := p19_21NodeAll_m3_0
theorem p19_21Roots : dagCheckRoots p19_21Mask p19_21Goal none (dagKnownCloses p19_21Goal p19_21Cuts) p19_21Witnesses (dagRef 104 p19_21States p19_21Moves p19_21Links 0) p19_21Stock 6 = true := p19_21RootAll
theorem p19_21Known : Known p19_21Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_21Lower : Lower p19_21Mask p19_21Stock p19_21Goal 7 := by
  apply lowerDag _ _ _ _ p19_21Autos _ _ _ p19_21Known _ p19_21Roots p19_21NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p27_21Mask : Word := 0x15540555
abbrev p27_21Goal : Word := targetWord &&& p27_21Mask
def p27_21Stock := projectDAGStock p27_21Mask sBase [0, 1, 3, 4, 6, 8, 10]
def p27_21Fact : Bound := (p27_21Mask,p27_21Stock,8,p27_21Goal)
def p27_21Witnesses := unpackWitnesses p27_21Stock []
def p27_21Cuts : List Bound := [p19_21Fact]
def p27_21Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p27_21Data : Forest := fun _ => (0,0)
def p27_21States := dagTrace p27_21Mask p27_21Stock 7 p27_21Data
def p27_21MoveCert : List (DagMoveRecord 256) := []
def p27_21Moves := dagMoves p27_21MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_21Autos : DagMovesOK p27_21Mask p27_21Goal 256 p27_21Moves := dagMovesOfCheck (by decide +kernel)
def p27_21Sample : DagSample := (0,0)
def p27_21Tags : Nat → List DagSignals := fun _ => []
def p27_21Check := dagCheckNode p27_21Mask p27_21Goal none (dagKnownCloses p27_21Goal p27_21Cuts) 0 p27_21States p27_21Moves p27_21Links p27_21Sample p27_21Tags
def p27_21RootAt (token : Nat) : Bool :=
  let s := rootState p27_21Stock 7 token
  !dagAllowedRoot p27_21Witnesses s.2.1 || dagLocal p27_21Mask p27_21Goal none (dagKnownCloses p27_21Goal p27_21Cuts) s ||
  dagRef 0 p27_21States p27_21Moves p27_21Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_21RootAll_0 : treeBlock 0 64 p27_21RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_21RootAll_64 : treeBlock 64 64 p27_21RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_21RootAll_m1_0 : treeBlock 0 128 p27_21RootAt = true := @treeBlock_merge 0 64 64 p27_21RootAt p27_21RootAll_0 p27_21RootAll_64
theorem p27_21RootAll : treeBlock 0 128 p27_21RootAt = true := p27_21RootAll_m1_0
theorem p27_21NodeAll : treeBlock 0 0 p27_21Check = true := rfl
theorem p27_21Roots : dagCheckRoots p27_21Mask p27_21Goal none (dagKnownCloses p27_21Goal p27_21Cuts) p27_21Witnesses (dagRef 0 p27_21States p27_21Moves p27_21Links 0) p27_21Stock 7 = true := p27_21RootAll
theorem p27_21Known : Known p27_21Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p19_21Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_21Lower : Lower p27_21Mask p27_21Stock p27_21Goal 8 := by
  apply lowerDag _ _ _ _ p27_21Autos _ _ _ p27_21Known _ p27_21Roots p27_21NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p27_21Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p19_53Mask : Word := 0x35000d75
abbrev p19_53Goal : Word := targetWord &&& p19_53Mask
def p19_53Stock := projectDAGStock p19_53Mask sBase [0, 1, 4, 6, 8, 10, 11]
def p19_53Fact : Bound := (p19_53Mask,p19_53Stock,8,p19_53Goal)
def p19_53Witnesses := unpackWitnesses p19_53Stock []
def p19_53Cuts : List Bound := [p19_21Fact]
def p19_53Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p19_53Data : Forest := fun _ => (0,0)
def p19_53States := dagTrace p19_53Mask p19_53Stock 7 p19_53Data
def p19_53MoveCert : List (DagMoveRecord 256) := []
def p19_53Moves := dagMoves p19_53MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_53Autos : DagMovesOK p19_53Mask p19_53Goal 256 p19_53Moves := dagMovesOfCheck (by decide +kernel)
def p19_53Sample : DagSample := (0,0)
def p19_53Tags : Nat → List DagSignals := fun _ => []
def p19_53Check := dagCheckNode p19_53Mask p19_53Goal none (dagKnownCloses p19_53Goal p19_53Cuts) 0 p19_53States p19_53Moves p19_53Links p19_53Sample p19_53Tags
def p19_53RootAt (token : Nat) : Bool :=
  let s := rootState p19_53Stock 7 token
  !dagAllowedRoot p19_53Witnesses s.2.1 || dagLocal p19_53Mask p19_53Goal none (dagKnownCloses p19_53Goal p19_53Cuts) s ||
  dagRef 0 p19_53States p19_53Moves p19_53Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_53RootAll_0 : treeBlock 0 64 p19_53RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_53RootAll_64 : treeBlock 64 64 p19_53RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_53RootAll_m1_0 : treeBlock 0 128 p19_53RootAt = true := @treeBlock_merge 0 64 64 p19_53RootAt p19_53RootAll_0 p19_53RootAll_64
theorem p19_53RootAll : treeBlock 0 128 p19_53RootAt = true := p19_53RootAll_m1_0
theorem p19_53NodeAll : treeBlock 0 0 p19_53Check = true := rfl
theorem p19_53Roots : dagCheckRoots p19_53Mask p19_53Goal none (dagKnownCloses p19_53Goal p19_53Cuts) p19_53Witnesses (dagRef 0 p19_53States p19_53Moves p19_53Links 0) p19_53Stock 7 = true := p19_53RootAll
theorem p19_53Known : Known p19_53Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p19_21Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_53Lower : Lower p19_53Mask p19_53Stock p19_53Goal 8 := by
  apply lowerDag _ _ _ _ p19_53Autos _ _ _ p19_53Known _ p19_53Roots p19_53NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p19_53Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p19_37Mask : Word := 0x25000965
abbrev p19_37Goal : Word := targetWord &&& p19_37Mask
def p19_37Stock := projectDAGStock p19_37Mask sBase [0, 1, 4, 6, 8, 11]
def p19_37Fact : Bound := (p19_37Mask,p19_37Stock,5,p19_37Goal)
def p19_37Witnesses := unpackWitnesses p19_37Stock []
def p19_37Cuts : List Bound := []
def p19_37Links : DagLinks := dagLookupLinks 0x2948b4c1 0x101c7942ca086803d 5 2 10 3 0 3
def p19_37Data : Forest := fun i => decodeNode 2 12 0x73ca2ca10d10f4 i
def p19_37States := dagTrace p19_37Mask p19_37Stock 4 p19_37Data
def p19_37MoveCert : List (DagMoveRecord 256) := []
def p19_37Moves := dagMoves p19_37MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_37Autos : DagMovesOK p19_37Mask p19_37Goal 256 p19_37Moves := dagMovesOfCheck (by decide +kernel)
def p19_37Sample : DagSample := (0x300034180d0740c18028003402,6)
def p19_37Tags := dagTraceTags p19_37Mask 6 (dagTagBases p19_37Stock 0x201d9c023 0x99919902 6) 4 p19_37Data
def p19_37Check := dagCheckNode p19_37Mask p19_37Goal none (dagKnownCloses p19_37Goal p19_37Cuts) 5 p19_37States p19_37Moves p19_37Links p19_37Sample p19_37Tags
def p19_37RootAt (token : Nat) : Bool :=
  let s := rootState p19_37Stock 4 token
  !dagAllowedRoot p19_37Witnesses s.2.1 || dagLocal p19_37Mask p19_37Goal none (dagKnownCloses p19_37Goal p19_37Cuts) s ||
  dagRef 5 p19_37States p19_37Moves p19_37Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_37RootAll_0 : treeBlock 0 64 p19_37RootAt = true := by decide +kernel
theorem p19_37RootAll : treeBlock 0 64 p19_37RootAt = true := p19_37RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_37NodeAll_0 : treeBlock 0 5 p19_37Check = true := by decide +kernel
theorem p19_37NodeAll : treeBlock 0 5 p19_37Check = true := p19_37NodeAll_0
theorem p19_37Roots : dagCheckRoots p19_37Mask p19_37Goal none (dagKnownCloses p19_37Goal p19_37Cuts) p19_37Witnesses (dagRef 5 p19_37States p19_37Moves p19_37Links 0) p19_37Stock 4 = true := p19_37RootAll
theorem p19_37Known : Known p19_37Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_37Lower : Lower p19_37Mask p19_37Stock p19_37Goal 5 := by
  apply lowerDag _ _ _ _ p19_37Autos _ _ _ p19_37Known _ p19_37Roots p19_37NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p27_37Mask : Word := 0x25940965
abbrev p27_37Goal : Word := targetWord &&& p27_37Mask
def p27_37Stock := projectDAGStock p27_37Mask sBase [0, 1, 3, 4, 6, 8, 11]
def p27_37Fact : Bound := (p27_37Mask,p27_37Stock,6,p27_37Goal)
def p27_37Witnesses := unpackWitnesses p27_37Stock []
def p27_37Cuts : List Bound := [p19_37Fact]
def p27_37Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p27_37Data : Forest := fun _ => (0,0)
def p27_37States := dagTrace p27_37Mask p27_37Stock 5 p27_37Data
def p27_37MoveCert : List (DagMoveRecord 256) := []
def p27_37Moves := dagMoves p27_37MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_37Autos : DagMovesOK p27_37Mask p27_37Goal 256 p27_37Moves := dagMovesOfCheck (by decide +kernel)
def p27_37Sample : DagSample := (0,0)
def p27_37Tags : Nat → List DagSignals := fun _ => []
def p27_37Check := dagCheckNode p27_37Mask p27_37Goal none (dagKnownCloses p27_37Goal p27_37Cuts) 0 p27_37States p27_37Moves p27_37Links p27_37Sample p27_37Tags
def p27_37RootAt (token : Nat) : Bool :=
  let s := rootState p27_37Stock 5 token
  !dagAllowedRoot p27_37Witnesses s.2.1 || dagLocal p27_37Mask p27_37Goal none (dagKnownCloses p27_37Goal p27_37Cuts) s ||
  dagRef 0 p27_37States p27_37Moves p27_37Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_37RootAll_0 : treeBlock 0 64 p27_37RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_37RootAll_64 : treeBlock 64 64 p27_37RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_37RootAll_m1_0 : treeBlock 0 128 p27_37RootAt = true := @treeBlock_merge 0 64 64 p27_37RootAt p27_37RootAll_0 p27_37RootAll_64
theorem p27_37RootAll : treeBlock 0 128 p27_37RootAt = true := p27_37RootAll_m1_0
theorem p27_37NodeAll : treeBlock 0 0 p27_37Check = true := rfl
theorem p27_37Roots : dagCheckRoots p27_37Mask p27_37Goal none (dagKnownCloses p27_37Goal p27_37Cuts) p27_37Witnesses (dagRef 0 p27_37States p27_37Moves p27_37Links 0) p27_37Stock 5 = true := p27_37RootAll
theorem p27_37Known : Known p27_37Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p19_37Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_37Lower : Lower p27_37Mask p27_37Stock p27_37Goal 6 := by
  apply lowerDag _ _ _ _ p27_37Autos _ _ _ p27_37Known _ p27_37Roots p27_37NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p27_37Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p11_49Mask : Word := 0xc40c71
abbrev p11_49Goal : Word := targetWord &&& p11_49Mask
def p11_49Stock := projectDAGStock p11_49Mask sBase [0, 1, 3, 6, 10, 11]
def p11_49Fact : Bound := (p11_49Mask,p11_49Stock,5,p11_49Goal)
def p11_49Witnesses := unpackWitnesses p11_49Stock []
def p11_49Cuts : List Bound := []
def p11_49Links : DagLinks := dagLookupLinks 0x148b4c1 0xc286142ca086801f 5 2 10 3 0 3
def p11_49Data : Forest := fun i => decodeNode 2 12 0xa2ca10d107c i
def p11_49States := dagTrace p11_49Mask p11_49Stock 4 p11_49Data
def p11_49MoveCert : List (DagMoveRecord 256) := []
def p11_49Moves := dagMoves p11_49MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_49Autos : DagMovesOK p11_49Mask p11_49Goal 256 p11_49Moves := dagMovesOfCheck (by decide +kernel)
def p11_49Sample : DagSample := (0xb8480816020282e16030480800,6)
def p11_49Tags := dagTraceTags p11_49Mask 6 (dagTagBases p11_49Stock 0x1c8f6201 0x9190a4099 6) 4 p11_49Data
def p11_49Check := dagCheckNode p11_49Mask p11_49Goal none (dagKnownCloses p11_49Goal p11_49Cuts) 4 p11_49States p11_49Moves p11_49Links p11_49Sample p11_49Tags
def p11_49RootAt (token : Nat) : Bool :=
  let s := rootState p11_49Stock 4 token
  !dagAllowedRoot p11_49Witnesses s.2.1 || dagLocal p11_49Mask p11_49Goal none (dagKnownCloses p11_49Goal p11_49Cuts) s ||
  dagRef 4 p11_49States p11_49Moves p11_49Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_49RootAll_0 : treeBlock 0 64 p11_49RootAt = true := by decide +kernel
theorem p11_49RootAll : treeBlock 0 64 p11_49RootAt = true := p11_49RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_49NodeAll_0 : treeBlock 0 4 p11_49Check = true := by decide +kernel
theorem p11_49NodeAll : treeBlock 0 4 p11_49Check = true := p11_49NodeAll_0
theorem p11_49Roots : dagCheckRoots p11_49Mask p11_49Goal none (dagKnownCloses p11_49Goal p11_49Cuts) p11_49Witnesses (dagRef 4 p11_49States p11_49Moves p11_49Links 0) p11_49Stock 4 = true := p11_49RootAll
theorem p11_49Known : Known p11_49Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_49Lower : Lower p11_49Mask p11_49Stock p11_49Goal 5 := by
  apply lowerDag _ _ _ _ p11_49Autos _ _ _ p11_49Known _ p11_49Roots p11_49NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p11_53Mask : Word := 0xd40d75
abbrev p11_53Goal : Word := targetWord &&& p11_53Mask
def p11_53Stock := projectDAGStock p11_53Mask sBase [0, 1, 3, 6, 8, 10, 11]
def p11_53Fact : Bound := (p11_53Mask,p11_53Stock,6,p11_53Goal)
def p11_53Witnesses := unpackWitnesses p11_53Stock []
def p11_53Cuts : List Bound := [p11_49Fact]
def p11_53Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p11_53Data : Forest := fun _ => (0,0)
def p11_53States := dagTrace p11_53Mask p11_53Stock 5 p11_53Data
def p11_53MoveCert : List (DagMoveRecord 256) := []
def p11_53Moves := dagMoves p11_53MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_53Autos : DagMovesOK p11_53Mask p11_53Goal 256 p11_53Moves := dagMovesOfCheck (by decide +kernel)
def p11_53Sample : DagSample := (0,0)
def p11_53Tags : Nat → List DagSignals := fun _ => []
def p11_53Check := dagCheckNode p11_53Mask p11_53Goal none (dagKnownCloses p11_53Goal p11_53Cuts) 0 p11_53States p11_53Moves p11_53Links p11_53Sample p11_53Tags
def p11_53RootAt (token : Nat) : Bool :=
  let s := rootState p11_53Stock 5 token
  !dagAllowedRoot p11_53Witnesses s.2.1 || dagLocal p11_53Mask p11_53Goal none (dagKnownCloses p11_53Goal p11_53Cuts) s ||
  dagRef 0 p11_53States p11_53Moves p11_53Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_53RootAll_0 : treeBlock 0 64 p11_53RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_53RootAll_64 : treeBlock 64 64 p11_53RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_53RootAll_m1_0 : treeBlock 0 128 p11_53RootAt = true := @treeBlock_merge 0 64 64 p11_53RootAt p11_53RootAll_0 p11_53RootAll_64
theorem p11_53RootAll : treeBlock 0 128 p11_53RootAt = true := p11_53RootAll_m1_0
theorem p11_53NodeAll : treeBlock 0 0 p11_53Check = true := rfl
theorem p11_53Roots : dagCheckRoots p11_53Mask p11_53Goal none (dagKnownCloses p11_53Goal p11_53Cuts) p11_53Witnesses (dagRef 0 p11_53States p11_53Moves p11_53Links 0) p11_53Stock 5 = true := p11_53RootAll
theorem p11_53Known : Known p11_53Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p11_49Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_53Lower : Lower p11_53Mask p11_53Stock p11_53Goal 6 := by
  apply lowerDag _ _ _ _ p11_53Autos _ _ _ p11_53Known _ p11_53Roots p11_53NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p11_53Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p26_37Mask : Word := 0x25940940
abbrev p26_37Goal : Word := targetWord &&& p26_37Mask
def p26_37Stock := projectDAGStock p26_37Mask sBase [1, 3, 4, 6, 8, 11]
def p26_37Fact : Bound := (p26_37Mask,p26_37Stock,5,p26_37Goal)
def p26_37Witnesses := unpackWitnesses p26_37Stock []
def p26_37Cuts : List Bound := []
def p26_37Links : DagLinks := dagLookupLinks 0x2948b4c1 0x101c7942ca086803e 5 2 10 3 0 3
def p26_37Data : Forest := fun i => decodeNode 2 12 0x73ca2ca10d10f8 i
def p26_37States := dagTrace p26_37Mask p26_37Stock 4 p26_37Data
def p26_37MoveCert : List (DagMoveRecord 256) := []
def p26_37Moves := dagMoves p26_37MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_37Autos : DagMovesOK p26_37Mask p26_37Goal 256 p26_37Moves := dagMovesOfCheck (by decide +kernel)
def p26_37Sample : DagSample := (0x304834180d0740c180b8483414,6)
def p26_37Tags := dagTraceTags p26_37Mask 6 (dagTagBases p26_37Stock 0x201d9c8c0 0x999190a4 6) 4 p26_37Data
def p26_37Check := dagCheckNode p26_37Mask p26_37Goal none (dagKnownCloses p26_37Goal p26_37Cuts) 5 p26_37States p26_37Moves p26_37Links p26_37Sample p26_37Tags
def p26_37RootAt (token : Nat) : Bool :=
  let s := rootState p26_37Stock 4 token
  !dagAllowedRoot p26_37Witnesses s.2.1 || dagLocal p26_37Mask p26_37Goal none (dagKnownCloses p26_37Goal p26_37Cuts) s ||
  dagRef 5 p26_37States p26_37Moves p26_37Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_37RootAll_0 : treeBlock 0 64 p26_37RootAt = true := by decide +kernel
theorem p26_37RootAll : treeBlock 0 64 p26_37RootAt = true := p26_37RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_37NodeAll_0 : treeBlock 0 5 p26_37Check = true := by decide +kernel
theorem p26_37NodeAll : treeBlock 0 5 p26_37Check = true := p26_37NodeAll_0
theorem p26_37Roots : dagCheckRoots p26_37Mask p26_37Goal none (dagKnownCloses p26_37Goal p26_37Cuts) p26_37Witnesses (dagRef 5 p26_37States p26_37Moves p26_37Links 0) p26_37Stock 4 = true := p26_37RootAll
theorem p26_37Known : Known p26_37Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_37Lower : Lower p26_37Mask p26_37Stock p26_37Goal 5 := by
  apply lowerDag _ _ _ _ p26_37Autos _ _ _ p26_37Known _ p26_37Roots p26_37NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p27_53Mask : Word := 0x35d40d75
abbrev p27_53Goal : Word := targetWord &&& p27_53Mask
def p27_53Stock := projectDAGStock p27_53Mask sBase [0, 1, 3, 4, 6, 8, 10, 11]
def p27_53Fact : Bound := (p27_53Mask,p27_53Stock,10,p27_53Goal)
def p27_53Witnesses := unpackWitnesses p27_53Stock []
def p27_53Cuts : List Bound := [p27_52Fact, p25_53Fact, p27_21Fact, p19_53Fact, p19_21Fact, p25_52Fact, p27_37Fact, p11_53Fact, p11_49Fact, p26_37Fact]
def p27_53Links : DagLinks := dagLookupLinks 0x106208310418060c0106008300418020c0105e182e0c160a0b01058082c0416020a4705018270c13060943046282304110608810421821041082080303e181d140e82074103a081d040d8a06830321817140b0604c7024181204080a038501a180c0c06020301016180b04058202c1016080b04058202c1016080b04058202c1016080b04058202c1016080b04058202c1016080b0405060281014080a0404860203010080804040202010100808040402020101008070c038201c100e08060c020a00c3004180204010200810040802040085ffc4ffe07ff03ff81ffc0ffe07ff03ff81ffc0ffe07ff03ff81ffc0ffe07ff03ff81ff82ffc07fe03fd8dfe44fee27f703fb81fdc0fee07f41bfa01fd00fe807f403fa01fd00fe807f403fa01fd00fe807f213f78dfb06fd237e903f389f9c0fce07e703f20df8c2fc607e303f105f880fc407e203f101f880fc407e203f101f880fc407e10bf081f802fc007e003f001f800fc007e003f001f7c2fbc17dd0bed89f682fb217d80bec01f600fae17d60beb01f580faa17d40be88df402fa007d003e801f400fa007d003e801f400fa007d003e785f3c0f9e07cf03e781f382f9c07ce03e701f380f9c07ce03e701f380f9c07ce03e701f380f9c07ce03e701f380f9c07ce03e701f380f9a17cc0be509f280f9217c713e381f1c0f8a27c313e181f0c0f8607c303e181f0c0f8607c303e181f082f8407c203e101f080f8407c203e101f080f8217c103e005efc2f7e07bf03df81efc0f7c17bd0bde05ee46f7017b70bdb05ed80f6c07b603db01ed80f6c07b603db01ed80f6c07b603db01ed80f6c07b603db01ed80f6c07b603db01ed80f6c07b603db01ed80f6c07b603db01ed80f6c07b603db01ed80f6c07b603db01ed80f6c07b603db01ed80f6c07b603db01ed80f6c07b603db01ed80f6c07b603db01ed80f6c07b603db01ed80f6c07b603db01ed80f6c07b603db01ed80f6827b023d801ec00f5e17ae0bd685eb02f5237a61bd18de806f3a379a1bcb8de506f20478c23c411e146f04377f1bbe0dde46eec37731bb80ddb46ed8176b0bb505da42ed0176803b401d984eca17640bb201d8c2ec6076303b105d842ebe275d13ad0dd642eb0175613aa85d540eaa07540baa01d500ea807511ba70dd342e96274a0ba295d086e7e373c1b9c8dcd86e682734039909cb88e54472623918dc882e3e371d138e05c700e304716138911c480e202710038801c400e20070d1b8491c240e101706138111c080e0026ff0b7f81bf82df826f8237b09bd04de616f01b7785bb82dd636e81b7385b944dc626e1137005b7c2dbe06de0b6f01b704db046d51b6a05b4c2da416ce23658db2c0d9416c90b6405b200d8c26c4136185b0c0d8606c3036089b002d7e16be0b5d8dae82d7216b80b5c01ae00d6e16b60b5a85ad02d6616b20b5885ac40d6016ad1b550daa04d4e16a5135189a882d40269e134d8da606d26569113470da304d16168a0b438da1c0d0e068703420da0c2d0416810b3f0d9f42cf8167c033d859ec0cf6067a0b3c099dc2cec16741339099c42ce0166f0b37059b42cd8166b0b35819ac0cd4166a0334099908cc806602330019784cba165c0b2e019700cb8065b0b2d8196c0cb4165a032c859640cb206580b2c019600cb00658032c019600cb00658032c019600cb00658032c019600cb006570b2b059504ca616511327899344c9436452b210d9080c821641031f898f44c724639031b898d44c6626311317898b44c5626291313898944c4a06231311058842c3e261c1b0d098604c3006170b0b058580c2c0616030a858540c28161213090183c6c1a260a1b038d8144c0626020b01018004bfe15ff02ff057f80bfa15fd02fe817ec4bf605f912fc057e00bf005f802fb857d06be615f20af8857c02bdc25ec12f5857ac0bd605e912f29178c4bc225e00aef857744bb245d712eb0574c6ba035cc22e4117146b8435bf1ade0d6e46b7205b902dc056d84b6a15b312d8896b48b5a05ad02d6816a48b5205a712d3816906b4615a112ce916740b3a059b12cd8166c0b34159622ca096500b2805930ac9056480b2405910ac80563c2b1c158d0ac6056246b12058902c4816240b12058902c4816240b12058902c4816148b02457d22bd895e06ae845730ab9815c44ada456922b38958c8abe455b22ac0d5584aa825530aa90553c6a98354b0aa5815244a90154612a18d5006a7e153e0a9e094e84a6e35360a998d4c82a6405301297854b44a5435271a93054942a4625220a90094746a3815191a8c054600a2e15160a8a094500a2805121288094400a2005100287094304a18050b0a85054204a0e15060a828540c4a0415010a80053f089e884f30a77913ac89cc54df3a6c1d341099084c13a5ca12c5095284a23a4f11268892c448f3a460d2246904747e223b9d1c8a8dc446832328d17cc8b074551a2815121088084384217a50ac8846841b420b1503908106404220010ff087f233f521f71cfa887c673dc39ea20f4847a213cd21e398f1c078833c401e200f10078803c401e010ef0877233b619d79cea0e744639f19cc98e60272e139609ca84e38e718238821c09ce0026f2737809b918dc426dc336739b114d7c66b8335539a71cd28868a533d419c90cc8e656732721920cc846636631721881cc24e60282ff117f04bf425f812f5397798bb065ce52e4197184b8c05be42db216c0cb54659c72c831609caf0a56692ab41540ca84e5347297194914a2ce508727e313d109d4a4de626c193410984e4b4725621298c930e48e5241311ca08d48462422849121087ca42e820f4103a07fd03ee81f320f9047c803e021ee10f6847a483ca41e218f00877c23b831da10eb8c750639881c630e0186e4e36661ac38d2206846336619438c620614e2fa817730b8985bc42dc116b18b40c59082c0415c20a6bc5150276a12d70922445da20f00f97078a038601a300c278594028a0126f084783a401ad20b7004e6820380e100608022700d2000720001 0x7f4328fec651fd00a3fb18e7f401cfc4c69f98ca3f90147ea028fd8051fa8073f800e7ea328fe0051f780a3ee0147de01cfdc039f78ca3f70147ea628fd0039faa4d3f631a7ea628fd0051f89893f33147e2334fc8051f88c93ef3147e0028fbcc51f80073ef49a7dc634f74039f3a4f3dd0147da01cf74c51f680d3dd3147da028f79279f68cd3d53147d893cf54c69ed00a3e93147d031cf64069f5a4d3d80207d4634f5c081f498d3e819a7ce028f88c51f08c73e03147be31cf40069f32503e549a79e040f90c81f198d3ce0207c4634f84669f018d3df19a7bc028f79261ef24c3dd1947a263cf59279ee80d3dc01a7ba328f70051e8a4f3dd31a7b8634f6c069eda4d3da01a7b4934f65281ec18d3d700e7ac63cf44c61e8a4c3d501a7aa328f51279ea8cd3d301a7a863cf4c669e600d3d200e79a034f48051e68ca3d231a7a4628f49269e8a4c3cd1947a2630f41281e798d3ce00e79a934f30651e618d3cb1a069e028f2d881b499235801a69601cd5c069ab81035601a6aec40e45881e518d3c719a704c40f24c69e40cd391320704340de4651e51903c91a06f0334e44c81e518a3c718e722c40f20681bb8c7382320792628f20639c131037831a78e340e2cc81da18a3b318e76401cd84c81d498a3a818e74e01ce94c818718a3a418e74601ce44c51bb0cd382194716628c3c081b080a3c632078a340de0651e21903c302061c034e44c81e10d0374194716640f040818680d3823206f0628f00681df8d03be02077a034d84c816518d3bc1a072e328e58051ca80a355020776028d50081dd00d3b9015770034d55281aa24d7ba0146aa940eec681dd98a3b900e6a8c40ee9281dc8103b8020770028c81269db80a3204a076e935db8681b98cd3520146d8340dcc651a900d3b60146fcc48ed4051a924d35249a76c334dac081da80d33600e716640d84081d280d3b4320752040c38051c5b103a8020748028ecc681d38103a301a6c2940b29269d90d03b11a069e034ec0681d100a38b4a0768628ecc651d900a3b149a760334e98069d080a369624762940d2c069d000a3b031af5e035e7c03dd78d03af19a75c034e78051d701039d01475c040eb5269d618d3ab19a754034d3d269d30103614a0752628ea0651d380a3a631ae96629d3d269d10cd3a102074a940c38c51d20ca3a3014740042e88c85cf810b4b49a742640e80c69cf80d39e02073a034e78081ce810b1b49a732040e712818f18a39b194734028c6d285cc010b9931af30629e5c639cb8d039602072a034e58039ca8073941a0726040e48069c818d39131471a31cba0c69c831338c62071e94ce39281c6a5338a4a0712940d14081a200d3881a0686034e30c69c598a38a18e71201ce2126bc380d74201570e340e18639c32503854a0708634e0c639a081338131a704628dfc639c0b133804a66fe94cdf8c91a000d33f02067a028cec0699e81037d01a6f802adec0699ea4d73d6206fa940df0081bd81037a49ae7204cce006db718d30702660c040c14081820102d73206e6c40de5881bc18d37719a6f2940de0c51bb8ca3766265f604cbe8081baa502f90206e8940be00816b19037362066e040dcd2699b00a36e6206da63ccc8039b498f33501a65e01cdc9299b8a5037031a6de31cbd0099b72503340206dac3cdb12819900d36c49a6d6028da80519924d33249a6d6640da8069b4b0f32f01a6d0028d9c03db300a32f314e5e934da0c69b380d36601a6ca629cac0699500ab6402064a034d9008192010323020566034c880815900a32101a5ca634d89881b1a503604a06be940d5d281a918d34f31a6b4040d88c69b098a36018e6be01cd78c81ae98d35c18e6b601cd6926ba58cab5900e6b2940ced2999e98db3219a65e32acfc081ac010b573206ac340cf8069aa9903531a06aa934d50051a9a4d33c01466804ccdc0819a80d35231a6a2334ccc081a800d33601469e634d38669a681034c02169e942d2c085a7250b4a02169a940d31269a58cd34a01a692c4ccec099a425032d014692c40ce8069a425032c01468ec42d18085a2b13339026688940cac051a2b1033801a688940ca8051a1b10b42021680940d04c91a025033f62667664cce40999f31033d320678040cede999d2503397a6670940cd066d998ca337620e6c934cdd8819b24d3347a666a940bd0c919a31033331a666940cc86699880d33049a65e334cb80699699032c31a656640ca8c699380d329020650034ca408194010b27020646040ac4069910102b001464c034c9008191013323020642034c940859231332219b646c41c89e9990a5032031a616034c80c818d98d31a02063e640c78c698e8c731c00e636642c640858d0cd719194e3001cc612818a19030a020624634bd80997f8102f501a62e642c580858a99031462661204cbf80818998d2f20205fa028c49281840102fc01a5e6028c44c818718d31018e61801cc3d899838132fb0205b0934be80818280a30e62060c040be405186a503040205f0034c31281828d02f919a616635c2989984993309326610636bd866d841902f219460e64cc18c81828c730400e60604cc080818080d3000085fe635bf4c537fb106fe3215f8636bf8c997ea4d2fc3205f664cbe8c817c8c72f800e5ec335bc863b7b8ca6f67a65ea940bd0c91798ca2f24a05e2334bc00817800d2ef0205da04cbb0099770102ed0265d804cbb9899768132ec02058e040ba80696a80a2bd00e5d2034b50051630072bc0085d6040b40051628072bb00858e640bac069751902e9020594034b6c0816980d2c701457401cba1899738102e601a5b4040b48069618072b90085b204cb440817200d2c20085cac4cb90069718102d001a58201cae00216f8132cf0205c4034b000216f0132e101a56e01cafc0216c3132e201a5c2028b380815f0042c73145c0040b7c0996f0132e06265be04cb780816e9902dc020594028b6d8996c8132d70145ac028b698996c8132d84a05ae040b580696a9902d40205a0034b4d881670102d102659e040b49881688102d062059e040adc039670132cd320598040b2806966a532cb020592034b20069662532cb01459494cb24051640072c732058c040b14069622502be02058404cb000815f8102c34a0584040b05281600102bf01a57c04caf4c815e0102bb01a574940adc0815ca502b84a056e034ad40995b0072b402656201cad80695880a2b501a568028ad4c995a1932b2026566028ac865159a4d2b24a656004cac4051580ca2b149a56094caade99150d01be026372028abde9d570d39bf02139a0416f40815680a9cb014b62028ab189955bd62291ac42834c6b4069553d32a932655004c6f00813b31321a1a6426340824668d600a2a57a6548940a9cc99511902a61a654034084865152a532a449a54664ca88c51508d321119a5403289c129937a4d29f3264dc6289b46514f01329d0204d8028a718b14db1323f31443234c840681170ca16002c3d2028415269209962301ac41e34085c650f581615f026534c4ca658812019622f1ac430340838650f501615e02653094ca5d2811f99622d1ac42c340834668f401615d02652c94ca552811719621732041c6348f86b0f381615c0265289407a4cb08699323d1ac4580588540810600d29332648c334a48099488102906205183346e40994201029062651e64ca200994180d28f49b51c34ea34655458ca28201b4f20294a004b470d02870204f8034a346994301327b020518c41a2c68145010685020502036a0006b3d00d28a19a4fe0409e00689380c1b9620d1294249d27d4424da8702750c02aa14050dcbd3284626506934a086994080a28019a4fe04c9dc0689300c27e620cfa9364992653e013a7b0154f40289e4c993c0132770204ecc4c8186b1058d020819a36e04c6a80513ab1027432040834c9cc681050ca2720204e20348e4680f101016f01a4d6c409a4c81338d325e0204ac0349c189937a4d2683264dc6349b46692e8132550204d80349ad89d330d3a6a0213960416c40812a00da5a01aca60349a52873424fe651a14c80434a007f2c80ae5201528002799d2833324d66519a4c604198806b2d80d25101549e029920051321902631a64c2040938068e5b106621a74c204e49c0952c00da4d01ac980344fc06530310e5f61fcbc94397527f2e24ddb149aa7e93396c084e5bd325a6264b264c9600989f00c257620b62c4095929d2aa52a544a0ca694094868128813a50620c9e34e93809c93012a4d020c9804092d2872524fe4949ac9004291cc99230ca24502648804090d281198d61da02c2d204c8f18990f0d31a802c4849488e9280fa8ca1a7026484c588dd8992099324032047e6288f86391e80723449e3ec358870680fa0ca23c62147634e87466d0d8cd1a602126003548c0631d250a3749f47234e7cc654f90ca1a50211d80298e18871bb0fe361a146a04348c07ee380dda401b2780338d1899198c71a302c4629488ad281191951a2026462c588c0c991799022e31445a31c8b003915a509a10211d40298a64b1153131a002c33a0288a64b10f0d61d602c33e04c8a06991381322602043834c750098ad010225620c4834088c0831101022101b44003587c0690f3d3a1d4a143894186d280fb0ca99c02725e04186989b0318d99b02738c04d668098e280a61a7a64086286640810ca562184a042e628858650aa01321501432e04c54c080a9013181026428f4d84d89b05b1059602738804d654098e180a61492c32804c84de990924f20a49a3260408458990825620f4a041c628834650a481320c01429e04082d8830524d9ee020b2403660006aa700d0e9014a9a04c819eb104a532084a040e654640098c600714801a3ec34c748098a3810206620c086367b4082c780d97e01aa8c0343a003b02b102044a64063408080810080d2001a03fe0407f8068f98d01cf0202880347f526afe0cd1fb01abf40347e4054fc00a5f70143ecc4d7d4c84fa18d9f331abe463462c084758075ef1a02f204c4b80808f80f1ed1ac3dc3407b0668bc0130e401a3969427c469cf801391f0253840425f0082bb81013b01f3dec4c5d80b09681311e02438a94e7b4c6ce081397b026aea04c38c06c8f0069ee620b8694e70009cbd01357402625804238806cf6bd61ec4a02e604c384050f33131ad4ac3ac04c78d280d61931d10143c0c4c7acc98f51901e93143d031c79c038eda4f1d202c3a8040740050f33109b93213ca63547cc62f20139d501b3a603478d284f024f9aa3213ae62978809ce780a9ce0143c2c4378187eef990dde31fbba6376c4c6c9d98cddc0213b6c4c768038ecb131d86263ae940759e9ceaa509d44a0ba6940674c9c8f18f5d21953a4c4d744c84e818d9cf31ab9c634630684e6bd61c61ac38834c731e98e5a531ca32639204c4e8078e43131c51a638634071d898e34961c54ac3820584e4090e24961c34ac3800584e0090e13131c10263800406fd898cd81319602037cc4e6dd89adeb131a002733404c654080c800d9bc62635a6586a06b0d181619f0263280406d9280d61931a71a634404c664080c980d18e014376f4c6e9880dc9931b81a633c0346dde98db25016149e35464c694698c78161a1026324034634050dab13961625368c416cd880d91905b13203603406bc09cd73131980263220406b5e9ad62535ab4a13549416a5280ce81098c015350f4d69d29ad32509a54a0b48940670084c580a9a37a6b4494d685282d049619f7a633c940674cb0ce01619b7a6b34f4c665282aa24f598326b2e34163c654cb3d35957a6328c4164d282a4a4f59249ab2264d641e98c7b1618e32031a634630698c58131831a031404c4ac0808e00f17e1ac3003405f4668bc0130e001a31294162069cc381391c02530c041614080c23d61821ac2fe34c60d898bb01612a02623604860929abf18d97b026aea04c37c06cc080791b00d300c415fd29abd01357402625204246807c6f00d97e7ac2fa9405cc0986e80a17c7ac2f63585e8698bcb13978626aeec4c5d809cba8131740202e60365a9278a381615a02029e034514050b919057131aa386315c009cad80d95901a2ce64158cc52b098956f02728c04c538068a200a9430142dc6435b4c7eb618d56b0212d4c4c548098a681016900e2d0c4e59d89ab33131643272c463656009cab01314c020284036595898b219615702629604058d280b1193155020294034504050b0b1316032c2be64c578c80ae8c7154026292040570038ada5095a4a0ab294054927aac193557320a3663d51c654ab190555315aa862754c656a30ca952193aa231f540636a7a4dd4e49aa9a933530c82a598dd1a319a9462b524c4ea4313947626a8cc4c514c6ca218d54331a28434150463aa025313f1a627c3404f40989e3131391a626c0584e06989a81613b626274c4c4e46989c0d013402c26ec4c4d86989a8d013402c26664c4c80989881013062625e34c460090978d612d02c25404c4b00b09481312e62625a04c4b008095b1312a0262520404a1298938d31261a024a04c4900808600d0fe0141ec01c48d8988901610b0202440343f40507a8071181a62220584280809080d0f40141f801c4786b08d8d311602c22004c4240809000d0fb00e23434c4540b08781310101a1e60283e80388fb1311e1a621c0584200808e80d0f900e1e40104718988d8d311a1a022805841c0808c80d0f800e1e20104606b0830100f700e22ec4c3f4c508b0d31151a01e83284500b089b1311232c222358440698878d010e02c21a0284318808599610a1ac2123403cc6508401610702620c0404158b0821931031a6204334404650800130ff0201fc9403f4cb07e0d60fb1a01f43343e40b07c0130f70201ec9403d4cb07a0d60f319a1e40583c4098781900e81ac1de3403a4650770100ed01a1d89403ac650752500e83141c604c37c08074a4d0e20261bc0403a12b0738d00e60201ca034391280718100e201a1c20283812806f8100de01a1ba0283664b26bb164dc627180c4d36d8984e8d38971a612034022466c3201686c02c8c60583680543500a45c0141b3564361898579990a71b213834c23c6803c81906202c1af2583592905fa500ae32c14c358258680470cd0851940f00581840986ab160d46261a696434929868a500ad3321a06282946c84a8d308d1a019e3281dc0c8218160ce01419a93c2b0cb0438d90a41ac134340230668420ca07602c09604c331e9a65b108ca32619235a32066c638cd0c602698a04c310084618104c20201820350bc062603d34bf4a117893e2a8c985f0d68861ac14634c22c668418ca8821940fe04d1d00982f8108540208920400840525eb13cbc625976c412e8c805c8d38b802785e04b2dc0825b0100b501b9680362cc06a5900d03e019962c4c2a0cc8510d90921a61143402c06503901904702c15ef4f2b929e56a52cac4a19569422a928254a500a849f93034220465434813c5b02707a04b0d40861700fc2001594ef4f29929e52a52ca44a194694128927e50993ca032193e62b1a009e2d01383c0258680430b407e0f80ac9e00f93b259271e9c4da5089a4a093294024927a4398a8981ac0fa0591b80b02c81385102688404c0cc0821600f4977a692c94325527e4a190c9331590c62a248c4e3e0134670218b00421400822081003b01f83c02b24403e16006c907a691ec4323928646a4fc8c49b9169352292663d8134660218ae04213c0822001003a01f8640370ac0660e80ac897a6910c5a21d8b24331608532110863620cc6a4118d0811a60f404d1b40982b01084e02087e04007003a4031387f6268fcc4c1a92b43e8d387c1a60f63401e866c3281684d02c8980580e40ac1881382a0250360361e5e9e3c253c774a58ec9431d52843a2504734a00e493f1c4c9e2e1938393258e06430a8c7e3798ac6e0210da02a1b2ac835b1306a4b20d26641a06c8338d30661a00ca0640e00a83249646392c0c4f4d18529a21a524604a10be9411792802e99645c32c0b63581680b02c8108580200ae0341580542ab138546268a6c4c1492b2288d38501a609e34013866c2681644c02c06004e0a40940d00d84b4a18949421252822425004749f88c64d114c861498fc443158866271080842081004001a07e02a0f98981ea5903c33207664c0e8c801c8d90381ac06e0640d98981a9990341b206634c0c86801881903002c0500480bd8981725902d33205864c0acc80150d90291ac05034c09c0c81301602502004803408c050110070214a004065807c6b00f0d001d19a03832806c0b00d01301992c830f4f05d29e0b252c154a182894204d2820925001149f82065803c6b0070d080d1a001833402c6540501640902c01004f01c09c0301340502600804b00c0860100fc010158000ff 17 5 13 10 0 6
def p27_53Data : Forest := fun i => decodeNode 10 23 0x18e7e401cfc8051f680a3e80147be634f60c51eb80a3d73147aa028f54649ea0073d149a7a0634f3c669d024f39949a70a634e10c69bf8cd37f0146fe940dc5269b899037031a6e0634db8669b718d36a19a6d4930d98c69a618d34b49a68e934d0d281a118d34200e68463cd046698d18f31719a62e934bf4c617b2502f531a5ea01cbd52697a18d2f262055e628a90c51510c72a21a0542640a6c6814d99029a020534340a640814c0d02971a052c040a580694b0d0295314506940a080814100a28049acf63349c80693918a2691944d20289a52813398d66619a4c80409892693018d26019a4c0034980c512f0ca25e0144bc6359712812b0ca2560144ac64294cc812918d25201a4a404093c08526a5024b19449602892cc6b2498a6491a048e01c918039228d0244020488034910c5121b132414a64809409012991f98d23831447031c8e00391c24d6371a046c9408d12811998d23318e4666288c98991825322f4a645c6488b1281110102220204429358812810918a212194424c4c84528107a5020e49a41694c8212810418d20818e41094081d8790324d205320404034809878ff18d1fa01a3f40347e4c52fc0101f14a03d4634784c50f08c71e100e3c264077cc68ef8c71df00e3be935775280ed8109be32037a3406f5268dd00a1ba49a3726346dc668db80d1b74a13649426c5280d824d1b019a3600346c1880d62501ab6213540426a9880d3a501a662134a042694c90d1a501a2626342c4067cc80cf81019f7a633c940679e98cea5019d62032693464d280c8b101904a031e33463c068c7a4d18e19a31c034638c80c698d18d320318634630080c40109860203080345f8084bc313177620aeaf4c5d1280ba1901723202dc6345b8638b700716e3212da3355b0652b625016a3212ce04259cc80b331316531a2c894058cc80b10c71626262c2c4057d280af25015d31aab4c4c564c98ac1901563262aa640554638aa8071550262a2040544068a8804151620a9a64c531268a599014b326294640528638a500714a194a88f4c50d280a1992143194286940508668a100d13e020276c4c4d40989a81013501a24c64049408092b131230202420344858988f00d11e02023a0344680508d31311502622a040454c808a010114626226c4c43c09887a5010e02021c034438c808681010d620218c4042408084b1010802021004c41d29882a5310101420294c400050800071003201fe0403fc0687fa500fe4a01f40403e92807c8100f901a1f204c3e0c807b8100f701a1ee9403d928079a500f201a1e40343a8c98739930e649a1c694c3892686fa530de7a71b834e3700546e3130db7ac1b4f4c364c986c8130d93261ae34c35d2986b24d0d63261ac6283586986b0ca0d63261aa04c3540806ab160d46261a8c4c349880692530d14a01a294c341280682500cf32619c04c338080673130cc49b19634032869864b104c81a019033431d2846324d8c602718c02a318050633130c549a18a34c314050628cd0c4026188c4130d26c618138c301518602830cc98610130c2020184c4c305880601900c01a0180040300068603130bd49a17a6342f46685e80d0bd6271780422f12865da4fcbb4a09749352e86685d1900b91a617234e2e009c5c310cb761f96e9432dd27e5ba4dcb702116ec4c2d8c985b0130b662096a94e2d52945aa504b54a016a3402d409c5ab104b41a716804e2d00825a0100b44a196693f2cd26a598108b33261643282c8098590100b24a0162c582b8c98571900ae31415c31c2b8038573108ac1a71589422ac69c55b10caa61f9543422a8086553130a918e15265429d8b0531930a632014c628298638530070a64a1148c4c27a4b04e8d309c0261380402718824d0d009a02093404026806c4d00d49a01a134f4e2652844ca504994a0132f4c25d2b04b25009631412c3282580504b4960907a611e93c23d8984725608e4a011c6282386504700a08e6209189362312984525008a32a114c4121d880432530861a010c040218068430d008502010a03421526a418cd08301a90603420c0544180a483014106c4d208c844118d88231a90463420869c3f81387f6260fcc411f1eb03da5007b3260f06401e0c503c0c707800e0f0c421d8c6a3b0138764a10ea04e1d58863a30fc743218e863f1d0c6e3a0108746260e601c1cd898393130714a00e0f4e1bd28437a5046f4a00dec4d1b8c843718d86e31a8dc6341b9eb036bd306c4a60d864c1b00983631306b6260d52581a12b0344960674ac0cec4c198098330100666260cac4e191898323130637a60c2c40184c98308d30617a60c094018189c2fb1045f6200be64117cc802f8d005f0270bec4c179e9a2ea5345d4a10ba9411752802ebd345c4a68b89421712822e25005c7a68b694d16d2822dc9605a7a60b4940168cb02d01605a7a68b2f4c1652822c9934591a08b2f4d161e982c3104584a08b0935160c9a2c3d305762c0ae64015cc682b8d30570260ae04c1592822a0d38540270a80411500802a3d60536260a494d14403c28b104504a68a0f5813d28027bd604e1ac09c34c13989c26b1344d62609a04e1340982681004d01b09a64112cc6a2581384b027094643124c7e2498d449021092c4c1200382431384762688ec4c11d898231960464a008a64c11589822196044326088640110638220070444a108694110d28021993443320886641108c5621189c4219588432710863e210c6c4249b8829351052662099044131b88262b104c4e20b13840626880c4c100c6c2018d44031a08034110063a2025303f1a607e3400fc0981fb1303e626074c4c0e46981c8d003962607034c0e06801c01603832606e04c0dc0801bb130361ac068c4c0c80981901003262606204c0c408018a530301a60603400c00981801003062605e0340bc0681700d02d62605634c0ac06815b1302a1a60543400a8068150d602962605034c0a06801401602862604e65809c6b0138d30271a004e05809c05013b1002632c04c3580986801301602602604c0400998b0129930251a604a3340946501281302502004a940090cb0120d60241a00483340900b01201302402004894008ccb0118d602319a04605808c098119900221a0044040088068112500211940429400812680f25601d1a003a0400740680ea5001c0200380340700500e25001b02003603406c0500db1381a62603402a06aac80cb1301992c0309480618b00bb130174b202e94c05d2800b98a01719402e02805d2780b3d341562102a64c0546b40a8cd81519a02a04d0540980a81081502082a04005406a0abd34144a102835a05189e09b12c1362082664004c69c09813c1302082604004c06e0980d81301a82603404d898090ca0127a782294f04529608a50c114a102294104528008a4fc117a782094f04129608250c104a082093f040c9e08190c1031582001f0424b207bd380f4a101e94103d280078d600f7a681c94303927e07190c0e31581c62703803e073d340d62181a94303527e06a4dc0d49a81a933035e9a0631680c62c818c58030c840618d80c31a8186340306980631380b626816c4c02c69c058d300b1a001633602de9e05253c0a4a58149430292840525040a4a001493f028c9e05190c0a31581404202805405559009626012964024cc8048d90091a60123400240c804c9640892c010f4d02129a042508084a0810940020cb2041960081ac0100580200840401000801a01002a02189c03b1340762600e95901c69c038d30071a000e33601c0b2038160074a180c9420192820325000649f80c64d018c860318ac0631380c0420180800300d00601500cc4c0152c80299900532600a6400146c8028d600503200ac4c010cc8020d90041a60083400100c80201600462600696400ccc80199300332000636400c6b0018d300303200605800c0800180d00301400601c00d280011960021ac004340008668010ca00202c00404c00a4b200bd3c014a780294b00528600a508014a080294000527e009960011ac002342004680008cd0011950020590040b000813c0102700204d00409800812c0102180203f0040560083fc00 i
def p27_53States := dagTrace p27_53Mask p27_53Stock 9 p27_53Data
def p27_53MoveCert : List (DagMoveRecord 256) := []
def p27_53Moves := dagMoves p27_53MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53Autos : DagMovesOK p27_53Mask p27_53Goal 256 p27_53Moves := dagMovesOfCheck (by decide +kernel)
def p27_53Sample : DagSample := (0xd028161d02874081d0b8740a0a03028161205800160205850101d03000081c028581018020082e120d050341c0b85034180205834020d0740c18020002e1603048080a,30)
def p27_53Tags := dagTraceTags p27_53Mask 30 (dagTagBases p27_53Stock 0x7810008218184850060a900062511a781514c00489a86860000040322048 0x6de24810401208980113580082001280003580200120443f90048d01a089 30) 9 p27_53Data
def p27_53Check := dagCheckNode p27_53Mask p27_53Goal none (dagKnownCloses p27_53Goal p27_53Cuts) 1020 p27_53States p27_53Moves p27_53Links p27_53Sample p27_53Tags
def p27_53RootAt (token : Nat) : Bool :=
  let s := rootState p27_53Stock 9 token
  !dagAllowedRoot p27_53Witnesses s.2.1 || dagLocal p27_53Mask p27_53Goal none (dagKnownCloses p27_53Goal p27_53Cuts) s ||
  dagRef 1020 p27_53States p27_53Moves p27_53Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53RootAll_0 : treeBlock 0 64 p27_53RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53RootAll_64 : treeBlock 64 64 p27_53RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53RootAll_128 : treeBlock 128 64 p27_53RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53RootAll_192 : treeBlock 192 64 p27_53RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53RootAll_m1_0 : treeBlock 0 128 p27_53RootAt = true := @treeBlock_merge 0 64 64 p27_53RootAt p27_53RootAll_0 p27_53RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53RootAll_m1_128 : treeBlock 128 128 p27_53RootAt = true := @treeBlock_merge 128 64 64 p27_53RootAt p27_53RootAll_128 p27_53RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53RootAll_m2_0 : treeBlock 0 256 p27_53RootAt = true := @treeBlock_merge 0 128 128 p27_53RootAt p27_53RootAll_m1_0 p27_53RootAll_m1_128
theorem p27_53RootAll : treeBlock 0 256 p27_53RootAt = true := p27_53RootAll_m2_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_0 : treeBlock 0 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_16 : treeBlock 16 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_32 : treeBlock 32 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_48 : treeBlock 48 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_64 : treeBlock 64 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_80 : treeBlock 80 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_96 : treeBlock 96 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_112 : treeBlock 112 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_128 : treeBlock 128 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_144 : treeBlock 144 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_160 : treeBlock 160 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_176 : treeBlock 176 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_192 : treeBlock 192 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_208 : treeBlock 208 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_224 : treeBlock 224 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_240 : treeBlock 240 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_256 : treeBlock 256 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_272 : treeBlock 272 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_288 : treeBlock 288 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_304 : treeBlock 304 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_320 : treeBlock 320 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_336 : treeBlock 336 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_352 : treeBlock 352 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_368 : treeBlock 368 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_384 : treeBlock 384 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_400 : treeBlock 400 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_416 : treeBlock 416 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_432 : treeBlock 432 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_448 : treeBlock 448 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_464 : treeBlock 464 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_480 : treeBlock 480 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_496 : treeBlock 496 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_512 : treeBlock 512 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_528 : treeBlock 528 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_544 : treeBlock 544 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_560 : treeBlock 560 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_576 : treeBlock 576 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_592 : treeBlock 592 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_608 : treeBlock 608 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_624 : treeBlock 624 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_640 : treeBlock 640 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_656 : treeBlock 656 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_672 : treeBlock 672 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_688 : treeBlock 688 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_704 : treeBlock 704 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_720 : treeBlock 720 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_736 : treeBlock 736 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_752 : treeBlock 752 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_768 : treeBlock 768 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_784 : treeBlock 784 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_800 : treeBlock 800 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_816 : treeBlock 816 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_832 : treeBlock 832 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_848 : treeBlock 848 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_864 : treeBlock 864 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_880 : treeBlock 880 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_896 : treeBlock 896 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_912 : treeBlock 912 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_928 : treeBlock 928 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_944 : treeBlock 944 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_960 : treeBlock 960 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_976 : treeBlock 976 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_992 : treeBlock 992 16 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_1008 : treeBlock 1008 12 p27_53Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m1_0 : treeBlock 0 32 p27_53Check = true := @treeBlock_merge 0 16 16 p27_53Check p27_53NodeAll_0 p27_53NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m1_32 : treeBlock 32 32 p27_53Check = true := @treeBlock_merge 32 16 16 p27_53Check p27_53NodeAll_32 p27_53NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m1_64 : treeBlock 64 32 p27_53Check = true := @treeBlock_merge 64 16 16 p27_53Check p27_53NodeAll_64 p27_53NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m1_96 : treeBlock 96 32 p27_53Check = true := @treeBlock_merge 96 16 16 p27_53Check p27_53NodeAll_96 p27_53NodeAll_112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m1_128 : treeBlock 128 32 p27_53Check = true := @treeBlock_merge 128 16 16 p27_53Check p27_53NodeAll_128 p27_53NodeAll_144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m1_160 : treeBlock 160 32 p27_53Check = true := @treeBlock_merge 160 16 16 p27_53Check p27_53NodeAll_160 p27_53NodeAll_176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m1_192 : treeBlock 192 32 p27_53Check = true := @treeBlock_merge 192 16 16 p27_53Check p27_53NodeAll_192 p27_53NodeAll_208
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m1_224 : treeBlock 224 32 p27_53Check = true := @treeBlock_merge 224 16 16 p27_53Check p27_53NodeAll_224 p27_53NodeAll_240
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m1_256 : treeBlock 256 32 p27_53Check = true := @treeBlock_merge 256 16 16 p27_53Check p27_53NodeAll_256 p27_53NodeAll_272
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m1_288 : treeBlock 288 32 p27_53Check = true := @treeBlock_merge 288 16 16 p27_53Check p27_53NodeAll_288 p27_53NodeAll_304
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m1_320 : treeBlock 320 32 p27_53Check = true := @treeBlock_merge 320 16 16 p27_53Check p27_53NodeAll_320 p27_53NodeAll_336
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m1_352 : treeBlock 352 32 p27_53Check = true := @treeBlock_merge 352 16 16 p27_53Check p27_53NodeAll_352 p27_53NodeAll_368
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m1_384 : treeBlock 384 32 p27_53Check = true := @treeBlock_merge 384 16 16 p27_53Check p27_53NodeAll_384 p27_53NodeAll_400
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m1_416 : treeBlock 416 32 p27_53Check = true := @treeBlock_merge 416 16 16 p27_53Check p27_53NodeAll_416 p27_53NodeAll_432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m1_448 : treeBlock 448 32 p27_53Check = true := @treeBlock_merge 448 16 16 p27_53Check p27_53NodeAll_448 p27_53NodeAll_464
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m1_480 : treeBlock 480 32 p27_53Check = true := @treeBlock_merge 480 16 16 p27_53Check p27_53NodeAll_480 p27_53NodeAll_496
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m1_512 : treeBlock 512 32 p27_53Check = true := @treeBlock_merge 512 16 16 p27_53Check p27_53NodeAll_512 p27_53NodeAll_528
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m1_544 : treeBlock 544 32 p27_53Check = true := @treeBlock_merge 544 16 16 p27_53Check p27_53NodeAll_544 p27_53NodeAll_560
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m1_576 : treeBlock 576 32 p27_53Check = true := @treeBlock_merge 576 16 16 p27_53Check p27_53NodeAll_576 p27_53NodeAll_592
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m1_608 : treeBlock 608 32 p27_53Check = true := @treeBlock_merge 608 16 16 p27_53Check p27_53NodeAll_608 p27_53NodeAll_624
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m1_640 : treeBlock 640 32 p27_53Check = true := @treeBlock_merge 640 16 16 p27_53Check p27_53NodeAll_640 p27_53NodeAll_656
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m1_672 : treeBlock 672 32 p27_53Check = true := @treeBlock_merge 672 16 16 p27_53Check p27_53NodeAll_672 p27_53NodeAll_688
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m1_704 : treeBlock 704 32 p27_53Check = true := @treeBlock_merge 704 16 16 p27_53Check p27_53NodeAll_704 p27_53NodeAll_720
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m1_736 : treeBlock 736 32 p27_53Check = true := @treeBlock_merge 736 16 16 p27_53Check p27_53NodeAll_736 p27_53NodeAll_752
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m1_768 : treeBlock 768 32 p27_53Check = true := @treeBlock_merge 768 16 16 p27_53Check p27_53NodeAll_768 p27_53NodeAll_784
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m1_800 : treeBlock 800 32 p27_53Check = true := @treeBlock_merge 800 16 16 p27_53Check p27_53NodeAll_800 p27_53NodeAll_816
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m1_832 : treeBlock 832 32 p27_53Check = true := @treeBlock_merge 832 16 16 p27_53Check p27_53NodeAll_832 p27_53NodeAll_848
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m1_864 : treeBlock 864 32 p27_53Check = true := @treeBlock_merge 864 16 16 p27_53Check p27_53NodeAll_864 p27_53NodeAll_880
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m1_896 : treeBlock 896 32 p27_53Check = true := @treeBlock_merge 896 16 16 p27_53Check p27_53NodeAll_896 p27_53NodeAll_912
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m1_928 : treeBlock 928 32 p27_53Check = true := @treeBlock_merge 928 16 16 p27_53Check p27_53NodeAll_928 p27_53NodeAll_944
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m1_960 : treeBlock 960 32 p27_53Check = true := @treeBlock_merge 960 16 16 p27_53Check p27_53NodeAll_960 p27_53NodeAll_976
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m1_992 : treeBlock 992 28 p27_53Check = true := @treeBlock_merge 992 16 12 p27_53Check p27_53NodeAll_992 p27_53NodeAll_1008
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m2_0 : treeBlock 0 64 p27_53Check = true := @treeBlock_merge 0 32 32 p27_53Check p27_53NodeAll_m1_0 p27_53NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m2_64 : treeBlock 64 64 p27_53Check = true := @treeBlock_merge 64 32 32 p27_53Check p27_53NodeAll_m1_64 p27_53NodeAll_m1_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m2_128 : treeBlock 128 64 p27_53Check = true := @treeBlock_merge 128 32 32 p27_53Check p27_53NodeAll_m1_128 p27_53NodeAll_m1_160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m2_192 : treeBlock 192 64 p27_53Check = true := @treeBlock_merge 192 32 32 p27_53Check p27_53NodeAll_m1_192 p27_53NodeAll_m1_224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m2_256 : treeBlock 256 64 p27_53Check = true := @treeBlock_merge 256 32 32 p27_53Check p27_53NodeAll_m1_256 p27_53NodeAll_m1_288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m2_320 : treeBlock 320 64 p27_53Check = true := @treeBlock_merge 320 32 32 p27_53Check p27_53NodeAll_m1_320 p27_53NodeAll_m1_352
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m2_384 : treeBlock 384 64 p27_53Check = true := @treeBlock_merge 384 32 32 p27_53Check p27_53NodeAll_m1_384 p27_53NodeAll_m1_416
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m2_448 : treeBlock 448 64 p27_53Check = true := @treeBlock_merge 448 32 32 p27_53Check p27_53NodeAll_m1_448 p27_53NodeAll_m1_480
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m2_512 : treeBlock 512 64 p27_53Check = true := @treeBlock_merge 512 32 32 p27_53Check p27_53NodeAll_m1_512 p27_53NodeAll_m1_544
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m2_576 : treeBlock 576 64 p27_53Check = true := @treeBlock_merge 576 32 32 p27_53Check p27_53NodeAll_m1_576 p27_53NodeAll_m1_608
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m2_640 : treeBlock 640 64 p27_53Check = true := @treeBlock_merge 640 32 32 p27_53Check p27_53NodeAll_m1_640 p27_53NodeAll_m1_672
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m2_704 : treeBlock 704 64 p27_53Check = true := @treeBlock_merge 704 32 32 p27_53Check p27_53NodeAll_m1_704 p27_53NodeAll_m1_736
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m2_768 : treeBlock 768 64 p27_53Check = true := @treeBlock_merge 768 32 32 p27_53Check p27_53NodeAll_m1_768 p27_53NodeAll_m1_800
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m2_832 : treeBlock 832 64 p27_53Check = true := @treeBlock_merge 832 32 32 p27_53Check p27_53NodeAll_m1_832 p27_53NodeAll_m1_864
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m2_896 : treeBlock 896 64 p27_53Check = true := @treeBlock_merge 896 32 32 p27_53Check p27_53NodeAll_m1_896 p27_53NodeAll_m1_928
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m2_960 : treeBlock 960 60 p27_53Check = true := @treeBlock_merge 960 32 28 p27_53Check p27_53NodeAll_m1_960 p27_53NodeAll_m1_992
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m3_0 : treeBlock 0 128 p27_53Check = true := @treeBlock_merge 0 64 64 p27_53Check p27_53NodeAll_m2_0 p27_53NodeAll_m2_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m3_128 : treeBlock 128 128 p27_53Check = true := @treeBlock_merge 128 64 64 p27_53Check p27_53NodeAll_m2_128 p27_53NodeAll_m2_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m3_256 : treeBlock 256 128 p27_53Check = true := @treeBlock_merge 256 64 64 p27_53Check p27_53NodeAll_m2_256 p27_53NodeAll_m2_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m3_384 : treeBlock 384 128 p27_53Check = true := @treeBlock_merge 384 64 64 p27_53Check p27_53NodeAll_m2_384 p27_53NodeAll_m2_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m3_512 : treeBlock 512 128 p27_53Check = true := @treeBlock_merge 512 64 64 p27_53Check p27_53NodeAll_m2_512 p27_53NodeAll_m2_576
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m3_640 : treeBlock 640 128 p27_53Check = true := @treeBlock_merge 640 64 64 p27_53Check p27_53NodeAll_m2_640 p27_53NodeAll_m2_704
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m3_768 : treeBlock 768 128 p27_53Check = true := @treeBlock_merge 768 64 64 p27_53Check p27_53NodeAll_m2_768 p27_53NodeAll_m2_832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m3_896 : treeBlock 896 124 p27_53Check = true := @treeBlock_merge 896 64 60 p27_53Check p27_53NodeAll_m2_896 p27_53NodeAll_m2_960
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m4_0 : treeBlock 0 256 p27_53Check = true := @treeBlock_merge 0 128 128 p27_53Check p27_53NodeAll_m3_0 p27_53NodeAll_m3_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m4_256 : treeBlock 256 256 p27_53Check = true := @treeBlock_merge 256 128 128 p27_53Check p27_53NodeAll_m3_256 p27_53NodeAll_m3_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m4_512 : treeBlock 512 256 p27_53Check = true := @treeBlock_merge 512 128 128 p27_53Check p27_53NodeAll_m3_512 p27_53NodeAll_m3_640
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m4_768 : treeBlock 768 252 p27_53Check = true := @treeBlock_merge 768 128 124 p27_53Check p27_53NodeAll_m3_768 p27_53NodeAll_m3_896
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m5_0 : treeBlock 0 512 p27_53Check = true := @treeBlock_merge 0 256 256 p27_53Check p27_53NodeAll_m4_0 p27_53NodeAll_m4_256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m5_512 : treeBlock 512 508 p27_53Check = true := @treeBlock_merge 512 256 252 p27_53Check p27_53NodeAll_m4_512 p27_53NodeAll_m4_768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53NodeAll_m6_0 : treeBlock 0 1020 p27_53Check = true := @treeBlock_merge 0 512 508 p27_53Check p27_53NodeAll_m5_0 p27_53NodeAll_m5_512
theorem p27_53NodeAll : treeBlock 0 1020 p27_53Check = true := p27_53NodeAll_m6_0
theorem p27_53Roots : dagCheckRoots p27_53Mask p27_53Goal none (dagKnownCloses p27_53Goal p27_53Cuts) p27_53Witnesses (dagRef 1020 p27_53States p27_53Moves p27_53Links 0) p27_53Stock 9 = true := p27_53RootAll
theorem p27_53Known : Known p27_53Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p26_37Lower) p11_49Lower) p11_53Lower) p27_37Lower) p25_52Lower) p19_21Lower) p19_53Lower) p27_21Lower) p25_53Lower) p27_52Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_53Lower : Lower p27_53Mask p27_53Stock p27_53Goal 10 := by
  apply lowerDag _ _ _ _ p27_53Autos _ _ _ p27_53Known _ p27_53Roots p27_53NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p27_53Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p59_53Mask : Word := 0xd75d40d75
abbrev p59_53Goal : Word := targetWord &&& p59_53Mask
def p59_53Stock := projectDAGStock p59_53Mask sBase [0, 1, 3, 4, 5, 6, 8, 10, 11]
def p59_53Fact : Bound := (p59_53Mask,p59_53Stock,11,p59_53Goal)
def p59_53Witnesses := unpackWitnesses p59_53Stock []
def p59_53Cuts : List Bound := [p27_53Fact]
def p59_53Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p59_53Data : Forest := fun _ => (0,0)
def p59_53States := dagTrace p59_53Mask p59_53Stock 10 p59_53Data
def p59_53MoveCert : List (DagMoveRecord 256) := []
def p59_53Moves := dagMoves p59_53MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_53Autos : DagMovesOK p59_53Mask p59_53Goal 256 p59_53Moves := dagMovesOfCheck (by decide +kernel)
def p59_53Sample : DagSample := (0,0)
def p59_53Tags : Nat → List DagSignals := fun _ => []
def p59_53Check := dagCheckNode p59_53Mask p59_53Goal none (dagKnownCloses p59_53Goal p59_53Cuts) 0 p59_53States p59_53Moves p59_53Links p59_53Sample p59_53Tags
def p59_53RootAt (token : Nat) : Bool :=
  let s := rootState p59_53Stock 10 token
  !dagAllowedRoot p59_53Witnesses s.2.1 || dagLocal p59_53Mask p59_53Goal none (dagKnownCloses p59_53Goal p59_53Cuts) s ||
  dagRef 0 p59_53States p59_53Moves p59_53Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_53RootAll_0 : treeBlock 0 64 p59_53RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_53RootAll_64 : treeBlock 64 64 p59_53RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_53RootAll_128 : treeBlock 128 64 p59_53RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_53RootAll_192 : treeBlock 192 64 p59_53RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_53RootAll_256 : treeBlock 256 64 p59_53RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_53RootAll_320 : treeBlock 320 64 p59_53RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_53RootAll_384 : treeBlock 384 64 p59_53RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_53RootAll_448 : treeBlock 448 64 p59_53RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_53RootAll_m1_0 : treeBlock 0 128 p59_53RootAt = true := @treeBlock_merge 0 64 64 p59_53RootAt p59_53RootAll_0 p59_53RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_53RootAll_m1_128 : treeBlock 128 128 p59_53RootAt = true := @treeBlock_merge 128 64 64 p59_53RootAt p59_53RootAll_128 p59_53RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_53RootAll_m1_256 : treeBlock 256 128 p59_53RootAt = true := @treeBlock_merge 256 64 64 p59_53RootAt p59_53RootAll_256 p59_53RootAll_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_53RootAll_m1_384 : treeBlock 384 128 p59_53RootAt = true := @treeBlock_merge 384 64 64 p59_53RootAt p59_53RootAll_384 p59_53RootAll_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_53RootAll_m2_0 : treeBlock 0 256 p59_53RootAt = true := @treeBlock_merge 0 128 128 p59_53RootAt p59_53RootAll_m1_0 p59_53RootAll_m1_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_53RootAll_m2_256 : treeBlock 256 256 p59_53RootAt = true := @treeBlock_merge 256 128 128 p59_53RootAt p59_53RootAll_m1_256 p59_53RootAll_m1_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_53RootAll_m3_0 : treeBlock 0 512 p59_53RootAt = true := @treeBlock_merge 0 256 256 p59_53RootAt p59_53RootAll_m2_0 p59_53RootAll_m2_256
theorem p59_53RootAll : treeBlock 0 512 p59_53RootAt = true := p59_53RootAll_m3_0
theorem p59_53NodeAll : treeBlock 0 0 p59_53Check = true := rfl
theorem p59_53Roots : dagCheckRoots p59_53Mask p59_53Goal none (dagKnownCloses p59_53Goal p59_53Cuts) p59_53Witnesses (dagRef 0 p59_53States p59_53Moves p59_53Links 0) p59_53Stock 10 = true := p59_53RootAll
theorem p59_53Known : Known p59_53Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p27_53Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_53Lower : Lower p59_53Mask p59_53Stock p59_53Goal 11 := by
  apply lowerDag _ _ _ _ p59_53Autos _ _ _ p59_53Known _ p59_53Roots p59_53NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p59_53Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p59_55Mask : Word := 0xdf7dc0df7
abbrev p59_55Goal : Word := targetWord &&& p59_55Mask
def p59_55Stock := projectDAGStock p59_55Mask sBase [0, 1, 3, 4, 5, 6, 7, 8, 10, 11]
def p59_55Fact : Bound := (p59_55Mask,p59_55Stock,12,p59_55Goal)
def p59_55Witnesses := unpackWitnesses p59_55Stock []
def p59_55Cuts : List Bound := [p59_53Fact]
def p59_55Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p59_55Data : Forest := fun _ => (0,0)
def p59_55States := dagTrace p59_55Mask p59_55Stock 11 p59_55Data
def p59_55MoveCert : List (DagMoveRecord 256) := []
def p59_55Moves := dagMoves p59_55MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_55Autos : DagMovesOK p59_55Mask p59_55Goal 256 p59_55Moves := dagMovesOfCheck (by decide +kernel)
def p59_55Sample : DagSample := (0,0)
def p59_55Tags : Nat → List DagSignals := fun _ => []
def p59_55Check := dagCheckNode p59_55Mask p59_55Goal none (dagKnownCloses p59_55Goal p59_55Cuts) 0 p59_55States p59_55Moves p59_55Links p59_55Sample p59_55Tags
def p59_55RootAt (token : Nat) : Bool :=
  let s := rootState p59_55Stock 11 token
  !dagAllowedRoot p59_55Witnesses s.2.1 || dagLocal p59_55Mask p59_55Goal none (dagKnownCloses p59_55Goal p59_55Cuts) s ||
  dagRef 0 p59_55States p59_55Moves p59_55Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_55RootAll_0 : treeBlock 0 64 p59_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_55RootAll_64 : treeBlock 64 64 p59_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_55RootAll_128 : treeBlock 128 64 p59_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_55RootAll_192 : treeBlock 192 64 p59_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_55RootAll_256 : treeBlock 256 64 p59_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_55RootAll_320 : treeBlock 320 64 p59_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_55RootAll_384 : treeBlock 384 64 p59_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_55RootAll_448 : treeBlock 448 64 p59_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_55RootAll_512 : treeBlock 512 64 p59_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_55RootAll_576 : treeBlock 576 64 p59_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_55RootAll_640 : treeBlock 640 64 p59_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_55RootAll_704 : treeBlock 704 64 p59_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_55RootAll_768 : treeBlock 768 64 p59_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_55RootAll_832 : treeBlock 832 64 p59_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_55RootAll_896 : treeBlock 896 64 p59_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_55RootAll_960 : treeBlock 960 64 p59_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_55RootAll_m1_0 : treeBlock 0 128 p59_55RootAt = true := @treeBlock_merge 0 64 64 p59_55RootAt p59_55RootAll_0 p59_55RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_55RootAll_m1_128 : treeBlock 128 128 p59_55RootAt = true := @treeBlock_merge 128 64 64 p59_55RootAt p59_55RootAll_128 p59_55RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_55RootAll_m1_256 : treeBlock 256 128 p59_55RootAt = true := @treeBlock_merge 256 64 64 p59_55RootAt p59_55RootAll_256 p59_55RootAll_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_55RootAll_m1_384 : treeBlock 384 128 p59_55RootAt = true := @treeBlock_merge 384 64 64 p59_55RootAt p59_55RootAll_384 p59_55RootAll_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_55RootAll_m1_512 : treeBlock 512 128 p59_55RootAt = true := @treeBlock_merge 512 64 64 p59_55RootAt p59_55RootAll_512 p59_55RootAll_576
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_55RootAll_m1_640 : treeBlock 640 128 p59_55RootAt = true := @treeBlock_merge 640 64 64 p59_55RootAt p59_55RootAll_640 p59_55RootAll_704
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_55RootAll_m1_768 : treeBlock 768 128 p59_55RootAt = true := @treeBlock_merge 768 64 64 p59_55RootAt p59_55RootAll_768 p59_55RootAll_832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_55RootAll_m1_896 : treeBlock 896 128 p59_55RootAt = true := @treeBlock_merge 896 64 64 p59_55RootAt p59_55RootAll_896 p59_55RootAll_960
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_55RootAll_m2_0 : treeBlock 0 256 p59_55RootAt = true := @treeBlock_merge 0 128 128 p59_55RootAt p59_55RootAll_m1_0 p59_55RootAll_m1_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_55RootAll_m2_256 : treeBlock 256 256 p59_55RootAt = true := @treeBlock_merge 256 128 128 p59_55RootAt p59_55RootAll_m1_256 p59_55RootAll_m1_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_55RootAll_m2_512 : treeBlock 512 256 p59_55RootAt = true := @treeBlock_merge 512 128 128 p59_55RootAt p59_55RootAll_m1_512 p59_55RootAll_m1_640
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_55RootAll_m2_768 : treeBlock 768 256 p59_55RootAt = true := @treeBlock_merge 768 128 128 p59_55RootAt p59_55RootAll_m1_768 p59_55RootAll_m1_896
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_55RootAll_m3_0 : treeBlock 0 512 p59_55RootAt = true := @treeBlock_merge 0 256 256 p59_55RootAt p59_55RootAll_m2_0 p59_55RootAll_m2_256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_55RootAll_m3_512 : treeBlock 512 512 p59_55RootAt = true := @treeBlock_merge 512 256 256 p59_55RootAt p59_55RootAll_m2_512 p59_55RootAll_m2_768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_55RootAll_m4_0 : treeBlock 0 1024 p59_55RootAt = true := @treeBlock_merge 0 512 512 p59_55RootAt p59_55RootAll_m3_0 p59_55RootAll_m3_512
theorem p59_55RootAll : treeBlock 0 1024 p59_55RootAt = true := p59_55RootAll_m4_0
theorem p59_55NodeAll : treeBlock 0 0 p59_55Check = true := rfl
theorem p59_55Roots : dagCheckRoots p59_55Mask p59_55Goal none (dagKnownCloses p59_55Goal p59_55Cuts) p59_55Witnesses (dagRef 0 p59_55States p59_55Moves p59_55Links 0) p59_55Stock 11 = true := p59_55RootAll
theorem p59_55Known : Known p59_55Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p59_53Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_55Lower : Lower p59_55Mask p59_55Stock p59_55Goal 12 := by
  apply lowerDag _ _ _ _ p59_55Autos _ _ _ p59_55Known _ p59_55Roots p59_55NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p59_55Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p59_63Mask : Word := 0xffffc0fff
abbrev p59_63Goal : Word := targetWord &&& p59_63Mask
def p59_63Stock := projectDAGStock p59_63Mask sBase [0, 1, 3, 4, 5, 6, 7, 8, 9, 10, 11]
def p59_63Fact : Bound := (p59_63Mask,p59_63Stock,13,p59_63Goal)
def p59_63Witnesses := unpackWitnesses p59_63Stock []
def p59_63Cuts : List Bound := [p59_55Fact]
def p59_63Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p59_63Data : Forest := fun _ => (0,0)
def p59_63States := dagTrace p59_63Mask p59_63Stock 12 p59_63Data
def p59_63MoveCert : List (DagMoveRecord 256) := []
def p59_63Moves := dagMoves p59_63MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63Autos : DagMovesOK p59_63Mask p59_63Goal 256 p59_63Moves := dagMovesOfCheck (by decide +kernel)
def p59_63Sample : DagSample := (0,0)
def p59_63Tags : Nat → List DagSignals := fun _ => []
def p59_63Check := dagCheckNode p59_63Mask p59_63Goal none (dagKnownCloses p59_63Goal p59_63Cuts) 0 p59_63States p59_63Moves p59_63Links p59_63Sample p59_63Tags
def p59_63RootAt (token : Nat) : Bool :=
  let s := rootState p59_63Stock 12 token
  !dagAllowedRoot p59_63Witnesses s.2.1 || dagLocal p59_63Mask p59_63Goal none (dagKnownCloses p59_63Goal p59_63Cuts) s ||
  dagRef 0 p59_63States p59_63Moves p59_63Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_0 : treeBlock 0 64 p59_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_64 : treeBlock 64 64 p59_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_128 : treeBlock 128 64 p59_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_192 : treeBlock 192 64 p59_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_256 : treeBlock 256 64 p59_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_320 : treeBlock 320 64 p59_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_384 : treeBlock 384 64 p59_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_448 : treeBlock 448 64 p59_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_512 : treeBlock 512 64 p59_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_576 : treeBlock 576 64 p59_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_640 : treeBlock 640 64 p59_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_704 : treeBlock 704 64 p59_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_768 : treeBlock 768 64 p59_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_832 : treeBlock 832 64 p59_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_896 : treeBlock 896 64 p59_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_960 : treeBlock 960 64 p59_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_1024 : treeBlock 1024 64 p59_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_1088 : treeBlock 1088 64 p59_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_1152 : treeBlock 1152 64 p59_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_1216 : treeBlock 1216 64 p59_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_1280 : treeBlock 1280 64 p59_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_1344 : treeBlock 1344 64 p59_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_1408 : treeBlock 1408 64 p59_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_1472 : treeBlock 1472 64 p59_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_1536 : treeBlock 1536 64 p59_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_1600 : treeBlock 1600 64 p59_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_1664 : treeBlock 1664 64 p59_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_1728 : treeBlock 1728 64 p59_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_1792 : treeBlock 1792 64 p59_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_1856 : treeBlock 1856 64 p59_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_1920 : treeBlock 1920 64 p59_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_1984 : treeBlock 1984 64 p59_63RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_m1_0 : treeBlock 0 128 p59_63RootAt = true := @treeBlock_merge 0 64 64 p59_63RootAt p59_63RootAll_0 p59_63RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_m1_128 : treeBlock 128 128 p59_63RootAt = true := @treeBlock_merge 128 64 64 p59_63RootAt p59_63RootAll_128 p59_63RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_m1_256 : treeBlock 256 128 p59_63RootAt = true := @treeBlock_merge 256 64 64 p59_63RootAt p59_63RootAll_256 p59_63RootAll_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_m1_384 : treeBlock 384 128 p59_63RootAt = true := @treeBlock_merge 384 64 64 p59_63RootAt p59_63RootAll_384 p59_63RootAll_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_m1_512 : treeBlock 512 128 p59_63RootAt = true := @treeBlock_merge 512 64 64 p59_63RootAt p59_63RootAll_512 p59_63RootAll_576
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_m1_640 : treeBlock 640 128 p59_63RootAt = true := @treeBlock_merge 640 64 64 p59_63RootAt p59_63RootAll_640 p59_63RootAll_704
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_m1_768 : treeBlock 768 128 p59_63RootAt = true := @treeBlock_merge 768 64 64 p59_63RootAt p59_63RootAll_768 p59_63RootAll_832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_m1_896 : treeBlock 896 128 p59_63RootAt = true := @treeBlock_merge 896 64 64 p59_63RootAt p59_63RootAll_896 p59_63RootAll_960
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_m1_1024 : treeBlock 1024 128 p59_63RootAt = true := @treeBlock_merge 1024 64 64 p59_63RootAt p59_63RootAll_1024 p59_63RootAll_1088
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_m1_1152 : treeBlock 1152 128 p59_63RootAt = true := @treeBlock_merge 1152 64 64 p59_63RootAt p59_63RootAll_1152 p59_63RootAll_1216
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_m1_1280 : treeBlock 1280 128 p59_63RootAt = true := @treeBlock_merge 1280 64 64 p59_63RootAt p59_63RootAll_1280 p59_63RootAll_1344
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_m1_1408 : treeBlock 1408 128 p59_63RootAt = true := @treeBlock_merge 1408 64 64 p59_63RootAt p59_63RootAll_1408 p59_63RootAll_1472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_m1_1536 : treeBlock 1536 128 p59_63RootAt = true := @treeBlock_merge 1536 64 64 p59_63RootAt p59_63RootAll_1536 p59_63RootAll_1600
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_m1_1664 : treeBlock 1664 128 p59_63RootAt = true := @treeBlock_merge 1664 64 64 p59_63RootAt p59_63RootAll_1664 p59_63RootAll_1728
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_m1_1792 : treeBlock 1792 128 p59_63RootAt = true := @treeBlock_merge 1792 64 64 p59_63RootAt p59_63RootAll_1792 p59_63RootAll_1856
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_m1_1920 : treeBlock 1920 128 p59_63RootAt = true := @treeBlock_merge 1920 64 64 p59_63RootAt p59_63RootAll_1920 p59_63RootAll_1984
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_m2_0 : treeBlock 0 256 p59_63RootAt = true := @treeBlock_merge 0 128 128 p59_63RootAt p59_63RootAll_m1_0 p59_63RootAll_m1_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_m2_256 : treeBlock 256 256 p59_63RootAt = true := @treeBlock_merge 256 128 128 p59_63RootAt p59_63RootAll_m1_256 p59_63RootAll_m1_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_m2_512 : treeBlock 512 256 p59_63RootAt = true := @treeBlock_merge 512 128 128 p59_63RootAt p59_63RootAll_m1_512 p59_63RootAll_m1_640
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_m2_768 : treeBlock 768 256 p59_63RootAt = true := @treeBlock_merge 768 128 128 p59_63RootAt p59_63RootAll_m1_768 p59_63RootAll_m1_896
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_m2_1024 : treeBlock 1024 256 p59_63RootAt = true := @treeBlock_merge 1024 128 128 p59_63RootAt p59_63RootAll_m1_1024 p59_63RootAll_m1_1152
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_m2_1280 : treeBlock 1280 256 p59_63RootAt = true := @treeBlock_merge 1280 128 128 p59_63RootAt p59_63RootAll_m1_1280 p59_63RootAll_m1_1408
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_m2_1536 : treeBlock 1536 256 p59_63RootAt = true := @treeBlock_merge 1536 128 128 p59_63RootAt p59_63RootAll_m1_1536 p59_63RootAll_m1_1664
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_m2_1792 : treeBlock 1792 256 p59_63RootAt = true := @treeBlock_merge 1792 128 128 p59_63RootAt p59_63RootAll_m1_1792 p59_63RootAll_m1_1920
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_m3_0 : treeBlock 0 512 p59_63RootAt = true := @treeBlock_merge 0 256 256 p59_63RootAt p59_63RootAll_m2_0 p59_63RootAll_m2_256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_m3_512 : treeBlock 512 512 p59_63RootAt = true := @treeBlock_merge 512 256 256 p59_63RootAt p59_63RootAll_m2_512 p59_63RootAll_m2_768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_m3_1024 : treeBlock 1024 512 p59_63RootAt = true := @treeBlock_merge 1024 256 256 p59_63RootAt p59_63RootAll_m2_1024 p59_63RootAll_m2_1280
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_m3_1536 : treeBlock 1536 512 p59_63RootAt = true := @treeBlock_merge 1536 256 256 p59_63RootAt p59_63RootAll_m2_1536 p59_63RootAll_m2_1792
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_m4_0 : treeBlock 0 1024 p59_63RootAt = true := @treeBlock_merge 0 512 512 p59_63RootAt p59_63RootAll_m3_0 p59_63RootAll_m3_512
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_m4_1024 : treeBlock 1024 1024 p59_63RootAt = true := @treeBlock_merge 1024 512 512 p59_63RootAt p59_63RootAll_m3_1024 p59_63RootAll_m3_1536
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63RootAll_m5_0 : treeBlock 0 2048 p59_63RootAt = true := @treeBlock_merge 0 1024 1024 p59_63RootAt p59_63RootAll_m4_0 p59_63RootAll_m4_1024
theorem p59_63RootAll : treeBlock 0 2048 p59_63RootAt = true := p59_63RootAll_m5_0
theorem p59_63NodeAll : treeBlock 0 0 p59_63Check = true := rfl
theorem p59_63Roots : dagCheckRoots p59_63Mask p59_63Goal none (dagKnownCloses p59_63Goal p59_63Cuts) p59_63Witnesses (dagRef 0 p59_63States p59_63Moves p59_63Links 0) p59_63Stock 12 = true := p59_63RootAll
theorem p59_63Known : Known p59_63Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p59_55Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p59_63Lower : Lower p59_63Mask p59_63Stock p59_63Goal 13 := by
  apply lowerDag _ _ _ _ p59_63Autos _ _ _ p59_63Known _ p59_63Roots p59_63NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p59_63Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def prootMask : Word := 0xfffffffff
abbrev prootGoal : Word := targetWord &&& prootMask
def prootStock := projectDAGStock prootMask sBase [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
def prootFact : Bound := (prootMask,prootStock,13,prootGoal)
def prootWitnesses := unpackWitnesses prootStock []
def prootCuts : List Bound := [p59_63Fact]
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
theorem prootKnown : Known prootCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p59_63Lower)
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

def exampleCircuit : Circuit := ⟨[⟨.or, [0, 3]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [12, 5]⟩, ⟨.or, [6, 7]⟩, ⟨.or, [15, 8]⟩, ⟨.or, [15, 10]⟩, ⟨.and, [16, 14]⟩, ⟨.or, [9, 10]⟩, ⟨.and, [13, 19]⟩, ⟨.or, [20, 18]⟩, ⟨.or, [17, 11]⟩, ⟨.and, [4, 22]⟩, ⟨.or, [23, 21]⟩], 24⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exactLower (C : PEqualNP.CircuitLowerBounds.Circuit) (hf : PEqualNP.MetaComplexity.Monotone2 C)
    (hr : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8379958791 (6 * i.val + j.val)) C) : 13 ≤ C.size := by
  let raw : List (BitVec 36) := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820]
  let target : BitVec 36 := 0x1f37c0607
  have lower : Lower (fullMask 36) (raw.map BitVec.toNat) target.toNat 13 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) prootLower
  have hf2 : PEqualNP.MetaComplexity.FanInTwo C := by
    intro g hg
    have h := hf g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
    exact ⟨by tauto, h.2⟩
  exact promLower raw target 13 _ (by decide +kernel) (by decide +kernel) lower C hf2 hf hr

end PEqualNP.Outside.V_meta_124297__k13

open PEqualNP.Outside.V_meta_124297__k13 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124297__k13 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8379958791 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 8379958791 (6 * i.val + j.val)) C →
  13 ≤ C.size) := by
  refine ⟨⟨exampleCircuit, ?_, ?_, ?_, ?_⟩, fun C hf _ hr => exactLower C hf hr⟩
  · simp [exampleCircuit, PEqualNP.MetaComplexity.Monotone2]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
