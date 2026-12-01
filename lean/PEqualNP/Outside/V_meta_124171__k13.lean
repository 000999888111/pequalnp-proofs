import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.V_meta_124171__k13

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
def targetWord : Word := 0xe01911a1

def p35_49Mask : Word := 0xc40000c71
abbrev p35_49Goal : Word := targetWord &&& p35_49Mask
def p35_49Stock := projectDAGStock p35_49Mask sBase [0, 1, 5, 6, 10, 11]
def p35_49Fact : Bound := (p35_49Mask,p35_49Stock,4,p35_49Goal)
def p35_49Witnesses := unpackWitnesses p35_49Stock []
def p35_49Cuts : List Bound := []
def p35_49Links : DagLinks := dagLookupLinks 0x119 0x72802d 3 1 10 2 0 2
def p35_49Data : Forest := fun i => decodeNode 1 11 0x32885a i
def p35_49States := dagTrace p35_49Mask p35_49Stock 3 p35_49Data
def p35_49MoveCert : List (DagMoveRecord 256) := []
def p35_49Moves := dagMoves p35_49MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_49Autos : DagMovesOK p35_49Mask p35_49Goal 256 p35_49Moves := dagMovesOfCheck (by decide +kernel)
def p35_49Sample : DagSample := (0x461e030000c1e020004605,5)
def p35_49Tags := dagTraceTags p35_49Mask 5 (dagTagBases p35_49Stock 0x20f500b 0x22264582 5) 3 p35_49Data
def p35_49Check := dagCheckNode p35_49Mask p35_49Goal none (dagKnownCloses p35_49Goal p35_49Cuts) 2 p35_49States p35_49Moves p35_49Links p35_49Sample p35_49Tags
def p35_49RootAt (token : Nat) : Bool :=
  let s := rootState p35_49Stock 3 token
  !dagAllowedRoot p35_49Witnesses s.2.1 || dagLocal p35_49Mask p35_49Goal none (dagKnownCloses p35_49Goal p35_49Cuts) s ||
  dagRef 2 p35_49States p35_49Moves p35_49Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_49RootAll_0 : treeBlock 0 64 p35_49RootAt = true := by decide +kernel
theorem p35_49RootAll : treeBlock 0 64 p35_49RootAt = true := p35_49RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_49NodeAll_0 : treeBlock 0 2 p35_49Check = true := by decide +kernel
theorem p35_49NodeAll : treeBlock 0 2 p35_49Check = true := p35_49NodeAll_0
theorem p35_49Roots : dagCheckRoots p35_49Mask p35_49Goal none (dagKnownCloses p35_49Goal p35_49Cuts) p35_49Witnesses (dagRef 2 p35_49States p35_49Moves p35_49Links 0) p35_49Stock 3 = true := p35_49RootAll
theorem p35_49Known : Known p35_49Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_49Lower : Lower p35_49Mask p35_49Stock p35_49Goal 4 := by
  apply lowerDag _ _ _ _ p35_49Autos _ _ _ p35_49Known _ p35_49Roots p35_49NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p38_49Mask : Word := 0xc40031c40
abbrev p38_49Goal : Word := targetWord &&& p38_49Mask
def p38_49Stock := projectDAGStock p38_49Mask sBase [1, 2, 5, 6, 10, 11]
def p38_49Fact : Bound := (p38_49Mask,p38_49Stock,4,p38_49Goal)
def p38_49Witnesses := unpackWitnesses p38_49Stock []
def p38_49Cuts : List Bound := []
def p38_49Links : DagLinks := dagLookupLinks 0x119 0x72801e 3 1 10 2 0 2
def p38_49Data : Forest := fun i => decodeNode 1 11 0x32883c i
def p38_49States := dagTrace p38_49Mask p38_49Stock 3 p38_49Data
def p38_49MoveCert : List (DagMoveRecord 256) := []
def p38_49Moves := dagMoves p38_49MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_49Autos : DagMovesOK p38_49Mask p38_49Goal 256 p38_49Moves := dagMovesOfCheck (by decide +kernel)
def p38_49Sample : DagSample := (0x441e088300c1e030304410,5)
def p38_49Tags := dagTraceTags p38_49Mask 5 (dagTagBases p38_49Stock 0x1f5160 0x11134506 5) 3 p38_49Data
def p38_49Check := dagCheckNode p38_49Mask p38_49Goal none (dagKnownCloses p38_49Goal p38_49Cuts) 2 p38_49States p38_49Moves p38_49Links p38_49Sample p38_49Tags
def p38_49RootAt (token : Nat) : Bool :=
  let s := rootState p38_49Stock 3 token
  !dagAllowedRoot p38_49Witnesses s.2.1 || dagLocal p38_49Mask p38_49Goal none (dagKnownCloses p38_49Goal p38_49Cuts) s ||
  dagRef 2 p38_49States p38_49Moves p38_49Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_49RootAll_0 : treeBlock 0 64 p38_49RootAt = true := by decide +kernel
theorem p38_49RootAll : treeBlock 0 64 p38_49RootAt = true := p38_49RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_49NodeAll_0 : treeBlock 0 2 p38_49Check = true := by decide +kernel
theorem p38_49NodeAll : treeBlock 0 2 p38_49Check = true := p38_49NodeAll_0
theorem p38_49Roots : dagCheckRoots p38_49Mask p38_49Goal none (dagKnownCloses p38_49Goal p38_49Cuts) p38_49Witnesses (dagRef 2 p38_49States p38_49Moves p38_49Links 0) p38_49Stock 3 = true := p38_49RootAll
theorem p38_49Known : Known p38_49Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_49Lower : Lower p38_49Mask p38_49Stock p38_49Goal 4 := by
  apply lowerDag _ _ _ _ p38_49Autos _ _ _ p38_49Known _ p38_49Roots p38_49NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p7_49Mask : Word := 0x31c71
abbrev p7_49Goal : Word := targetWord &&& p7_49Mask
def p7_49Stock := projectDAGStock p7_49Mask sBase [0, 1, 2, 6, 10, 11]
def p7_49Fact : Bound := (p7_49Mask,p7_49Stock,5,p7_49Goal)
def p7_49Witnesses := unpackWitnesses p7_49Stock []
def p7_49Cuts : List Bound := []
def p7_49Links : DagLinks := dagLookupLinks 0x2948b4c1 0x101c7942cd085003d 5 2 10 3 0 3
def p7_49Data : Forest := fun i => decodeNode 2 12 0x73ca2cd10a10f4 i
def p7_49States := dagTrace p7_49Mask p7_49Stock 4 p7_49Data
def p7_49MoveCert : List (DagMoveRecord 256) := []
def p7_49Moves := dagMoves p7_49MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_49Autos : DagMovesOK p7_49Mask p7_49Goal 256 p7_49Moves := dagMovesOfCheck (by decide +kernel)
def p7_49Sample : DagSample := (0x3000220c088400c0c020002205,6)
def p7_49Tags := dagTraceTags p7_49Mask 6 (dagTagBases p7_49Stock 0x48d9c023 0x642919902 6) 4 p7_49Data
def p7_49Check := dagCheckNode p7_49Mask p7_49Goal none (dagKnownCloses p7_49Goal p7_49Cuts) 5 p7_49States p7_49Moves p7_49Links p7_49Sample p7_49Tags
def p7_49RootAt (token : Nat) : Bool :=
  let s := rootState p7_49Stock 4 token
  !dagAllowedRoot p7_49Witnesses s.2.1 || dagLocal p7_49Mask p7_49Goal none (dagKnownCloses p7_49Goal p7_49Cuts) s ||
  dagRef 5 p7_49States p7_49Moves p7_49Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_49RootAll_0 : treeBlock 0 64 p7_49RootAt = true := by decide +kernel
theorem p7_49RootAll : treeBlock 0 64 p7_49RootAt = true := p7_49RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_49NodeAll_0 : treeBlock 0 5 p7_49Check = true := by decide +kernel
theorem p7_49NodeAll : treeBlock 0 5 p7_49Check = true := p7_49NodeAll_0
theorem p7_49Roots : dagCheckRoots p7_49Mask p7_49Goal none (dagKnownCloses p7_49Goal p7_49Cuts) p7_49Witnesses (dagRef 5 p7_49States p7_49Moves p7_49Links 0) p7_49Stock 4 = true := p7_49RootAll
theorem p7_49Known : Known p7_49Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_49Lower : Lower p7_49Mask p7_49Stock p7_49Goal 5 := by
  apply lowerDag _ _ _ _ p7_49Autos _ _ _ p7_49Known _ p7_49Roots p7_49NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p39_49Mask : Word := 0xc40031c71
abbrev p39_49Goal : Word := targetWord &&& p39_49Mask
def p39_49Stock := projectDAGStock p39_49Mask sBase [0, 1, 2, 5, 6, 10, 11]
def p39_49Fact : Bound := (p39_49Mask,p39_49Stock,7,p39_49Goal)
def p39_49Witnesses := unpackWitnesses p39_49Stock []
def p39_49Cuts : List Bound := [p35_49Fact, p38_49Fact, p7_49Fact]
def p39_49Links : DagLinks := dagLookupLinks 0xca194328650ca194328650ca194328650ca194328650ca194328650ca194328641c638c318621c2384308601c017c6f85e1ba3706e05b1b43646c0d80ae3586b0551a834c690d029e33c270cd19832c650c9190320238c43826fc9e1ba26e6d498a2a74e69490a1a72e641c17002 0x4e01c9c0513407268144502888051280a218144902898039300a258144a63492051200a23814460288ac69100a2198ec201d820510007200143f3347c668ec101eca03c94076680e7101d4a02004073880e250161a0373346c050d58a5419ab402966668c80a18b14b03293206abd900e81a2e94050c50b4ca0e0202c93556c6ca8c75201b2203536068a40754620273344c050958d120202394032c5088d010814209353ec6c78c74e81b1c0353606868074cca0183342e0505a530aca01464c2669848d00899a100401f2823a4d46b210c64016c6c298d049a1083410e68018c74281b040350606808074083f8007d 11 4 12 7 0 5
def p39_49Data : Forest := fun i => decodeNode 6 18 0xa37028cc0a27028998d250288c0a22028800a1f634780a1d31d70075c0286c0a183345ccd16940525013340465010c403e500f334380a0e629340a4d334300a0c6292cca4b6402a5009328264d4863620c74801d2310073341c0a0763418100694014d005028164d4463610c744036100d440341007449400ccd030280e530294009930234c08d002334081002941064d41642059001636058d0134204d04134004c741036040d4103404074107f001f40 i
def p39_49States := dagTrace p39_49Mask p39_49Stock 6 p39_49Data
def p39_49MoveCert : List (DagMoveRecord 256) := []
def p39_49Moves := dagMoves p39_49MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_49Autos : DagMovesOK p39_49Mask p39_49Goal 256 p39_49Moves := dagMovesOfCheck (by decide +kernel)
def p39_49Sample : DagSample := (0x461e05878141e05840160c050141400020404610110140800088142210030300c1e118144410088300c0002014441e,21)
def p39_49Tags := dagTraceTags p39_49Mask 21 (dagTagBases p39_49Stock 0x2288846221d44cde00208cc660000000ce26 0x6c4ca09d826000c480c18800c21f818802402 21) 6 p39_49Data
def p39_49Check := dagCheckNode p39_49Mask p39_49Goal none (dagKnownCloses p39_49Goal p39_49Cuts) 79 p39_49States p39_49Moves p39_49Links p39_49Sample p39_49Tags
def p39_49RootAt (token : Nat) : Bool :=
  let s := rootState p39_49Stock 6 token
  !dagAllowedRoot p39_49Witnesses s.2.1 || dagLocal p39_49Mask p39_49Goal none (dagKnownCloses p39_49Goal p39_49Cuts) s ||
  dagRef 79 p39_49States p39_49Moves p39_49Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_49RootAll_0 : treeBlock 0 64 p39_49RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_49RootAll_64 : treeBlock 64 64 p39_49RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_49RootAll_m1_0 : treeBlock 0 128 p39_49RootAt = true := @treeBlock_merge 0 64 64 p39_49RootAt p39_49RootAll_0 p39_49RootAll_64
theorem p39_49RootAll : treeBlock 0 128 p39_49RootAt = true := p39_49RootAll_m1_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_49NodeAll_0 : treeBlock 0 16 p39_49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_49NodeAll_16 : treeBlock 16 16 p39_49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_49NodeAll_32 : treeBlock 32 16 p39_49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_49NodeAll_48 : treeBlock 48 16 p39_49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_49NodeAll_64 : treeBlock 64 15 p39_49Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_49NodeAll_m1_0 : treeBlock 0 32 p39_49Check = true := @treeBlock_merge 0 16 16 p39_49Check p39_49NodeAll_0 p39_49NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_49NodeAll_m1_32 : treeBlock 32 32 p39_49Check = true := @treeBlock_merge 32 16 16 p39_49Check p39_49NodeAll_32 p39_49NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_49NodeAll_m2_0 : treeBlock 0 64 p39_49Check = true := @treeBlock_merge 0 32 32 p39_49Check p39_49NodeAll_m1_0 p39_49NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_49NodeAll_m3_0 : treeBlock 0 79 p39_49Check = true := @treeBlock_merge 0 64 15 p39_49Check p39_49NodeAll_m2_0 p39_49NodeAll_64
theorem p39_49NodeAll : treeBlock 0 79 p39_49Check = true := p39_49NodeAll_m3_0
theorem p39_49Roots : dagCheckRoots p39_49Mask p39_49Goal none (dagKnownCloses p39_49Goal p39_49Cuts) p39_49Witnesses (dagRef 79 p39_49States p39_49Moves p39_49Links 0) p39_49Stock 6 = true := p39_49RootAll
theorem p39_49Known : Known p39_49Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p7_49Lower) p38_49Lower) p35_49Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_49Lower : Lower p39_49Mask p39_49Stock p39_49Goal 7 := by
  apply lowerDag _ _ _ _ p39_49Autos _ _ _ p39_49Known _ p39_49Roots p39_49NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p39_49Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel

def p38_19Mask : Word := 0x4c00134c0
abbrev p38_19Goal : Word := targetWord &&& p38_19Mask
def p38_19Stock := projectDAGStock p38_19Mask sBase [1, 2, 5, 6, 7, 10]
def p38_19Fact : Bound := (p38_19Mask,p38_19Stock,7,p38_19Goal)
def p38_19Witnesses := unpackWitnesses p38_19Stock []
def p38_19Cuts : List Bound := []
def p38_19Links : DagLinks := dagLookupLinks 0x16e0b705b82dc16e0b705b82dc16e0b705b06d816c0b50da06cc3660b11578ab45581ab0d506a43501a70d3829c14e0a7053829c14c1a50d2828c5460a3051828c1460a3051068434019f0cf82707342990cb8a545262920c9024051e18c1c48e149081830c1060810407f1be0de08ec27413909c04de16e0b58da82d21680b3098c6c60620af8d782ba15b12c89548a624f2249910a8043c217b4b4456226290947483621530890060001 0x18804308086201cc20519c0a3300e63028c8021940a3200e65628ca6399007323146301cc6c5188073081462028c2021200a300146001caa0317c0aaa80d5e01282c617c072f0145a3348c03974ca2380e583348c05150092601a4a01cb8050fc0d228143e01cb60552c07aa0075a334b2651100d2c00857028aec69240d251953f31eac01b54ca2781a5101ca8c69480d280145301c9e639480d28b1a500289f26938072601a480189a051280d2649a4b63494069240d2481a450288606920062219a470288c039100c22b14c432586052fc0a2131a4162480038fe4d1f194303407a630800d0f00e3c32876068b8cd0a0201a02824038e8ca9c994b83286e06c94099b00f2c6406a668d0ca0c01a3301064c80a010120181702863280b0cf13820160346126abd8d9731aad63458662a80d9481aa60343a054700a4a8141101e4801cad901501a293403606878ca8a18f280364e06a980d12b202433446080880a1080e209403ec8078d00e81a1c33436080698d4c99a980312e054580a4a81414c402727848cd08814109411ec84399046b200c33d1666c28cd4499a080420e0821810028190402a06052080a0080f0003f 13 5 12 7 0 6
def p38_19Data : Forest := fun i => decodeNode 7 19 0x28ae0395cc729b14516289e05114042280e3c01c70050dcca1a8143002a5c668b4ca168082d6345601a9cca1331a2501c4a068918d118142393444038880a1049a1e6343c068780d0e00c1a02832038658a4b192960292cc6851890980e139342465048c608994100342065438ca471940e0361c03c38cd069940d0101ac80325005c9a8a63614c6a298d051988a6401206824d00401b070350e0681d900319a060400c0501807034a0056400a680140d0299a0404008c6a0ccd418188302a060520c0a01e200293c04668080a014a08164202c8205900099e813360266a04cd008210104102080040c80815010290205004078081f80 i
def p38_19States := dagTrace p38_19Mask p38_19Stock 6 p38_19Data
def p38_19MoveCert : List (DagMoveRecord 256) := []
def p38_19Moves := dagMoves p38_19MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_19Autos : DagMovesOK p38_19Mask p38_19Goal 256 p38_19Moves := dagMovesOfCheck (by decide +kernel)
def p38_19Sample : DagSample := (0x141e0301c1a100687c0c0c11040441e0681c1a0c1107c0c1e,11)
def p38_19Tags := dagTraceTags p38_19Mask 11 (dagTagBases p38_19Stock 0x9028a8ab24cb2208 0x21918c4820c8c6641 11) 6 p38_19Data
def p38_19Check := dagCheckNode p38_19Mask p38_19Goal none (dagKnownCloses p38_19Goal p38_19Cuts) 104 p38_19States p38_19Moves p38_19Links p38_19Sample p38_19Tags
def p38_19RootAt (token : Nat) : Bool :=
  let s := rootState p38_19Stock 6 token
  !dagAllowedRoot p38_19Witnesses s.2.1 || dagLocal p38_19Mask p38_19Goal none (dagKnownCloses p38_19Goal p38_19Cuts) s ||
  dagRef 104 p38_19States p38_19Moves p38_19Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_19RootAll_0 : treeBlock 0 64 p38_19RootAt = true := by decide +kernel
theorem p38_19RootAll : treeBlock 0 64 p38_19RootAt = true := p38_19RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_19NodeAll_0 : treeBlock 0 16 p38_19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_19NodeAll_16 : treeBlock 16 16 p38_19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_19NodeAll_32 : treeBlock 32 16 p38_19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_19NodeAll_48 : treeBlock 48 16 p38_19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_19NodeAll_64 : treeBlock 64 16 p38_19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_19NodeAll_80 : treeBlock 80 16 p38_19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_19NodeAll_96 : treeBlock 96 8 p38_19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_19NodeAll_m1_0 : treeBlock 0 32 p38_19Check = true := @treeBlock_merge 0 16 16 p38_19Check p38_19NodeAll_0 p38_19NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_19NodeAll_m1_32 : treeBlock 32 32 p38_19Check = true := @treeBlock_merge 32 16 16 p38_19Check p38_19NodeAll_32 p38_19NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_19NodeAll_m1_64 : treeBlock 64 32 p38_19Check = true := @treeBlock_merge 64 16 16 p38_19Check p38_19NodeAll_64 p38_19NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_19NodeAll_m2_0 : treeBlock 0 64 p38_19Check = true := @treeBlock_merge 0 32 32 p38_19Check p38_19NodeAll_m1_0 p38_19NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_19NodeAll_m2_64 : treeBlock 64 40 p38_19Check = true := @treeBlock_merge 64 32 8 p38_19Check p38_19NodeAll_m1_64 p38_19NodeAll_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_19NodeAll_m3_0 : treeBlock 0 104 p38_19Check = true := @treeBlock_merge 0 64 40 p38_19Check p38_19NodeAll_m2_0 p38_19NodeAll_m2_64
theorem p38_19NodeAll : treeBlock 0 104 p38_19Check = true := p38_19NodeAll_m3_0
theorem p38_19Roots : dagCheckRoots p38_19Mask p38_19Goal none (dagKnownCloses p38_19Goal p38_19Cuts) p38_19Witnesses (dagRef 104 p38_19States p38_19Moves p38_19Links 0) p38_19Stock 6 = true := p38_19RootAll
theorem p38_19Known : Known p38_19Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_19Lower : Lower p38_19Mask p38_19Stock p38_19Goal 7 := by
  apply lowerDag _ _ _ _ p38_19Autos _ _ _ p38_19Known _ p38_19Roots p38_19NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p35_35Mask : Word := 0x8c00008e3
abbrev p35_35Goal : Word := targetWord &&& p35_35Mask
def p35_35Stock := projectDAGStock p35_35Mask sBase [0, 1, 5, 6, 7, 11]
def p35_35Fact : Bound := (p35_35Mask,p35_35Stock,7,p35_35Goal)
def p35_35Witnesses := unpackWitnesses p35_35Stock []
def p35_35Cuts : List Bound := []
def p35_35Links : DagLinks := dagLookupLinks 0x16e0b705b82dc16e0b705b82dc16e0b705a8ad03661b20d902c81640b205902c43601af0d782bc15c1ad0d606b01542aa05502a81540aa0540aa01500a80530a943481a30d1068434019e14e86703380991cc06547262911478a3451818b0c5062430e2860c2860c50037e13e09e84f217903c81e40f20780bb09d42e436f1b591a82d21661b18d882be35d12c91548a624f224991c48a24029d94dc86a22f3159098a4441e208b4060001 0x19c0a310086201cce0399d8a3200e64010c60518c043200e63028cc05194073201463010c205188073098e62628c2c5160ca3000e60028acc617c072f0145d018be0557406af0094c028b666970c72e8145b31c80069718d1f8145b934b4039280d2c00c59028900691c0d2301444034b00310c0a2bb1a56630aa03914cd2a0145201ca46393c0d2a18e53028a4651340d208124503094069200728814430348c0510807280154901e8201d14cd2781a4e0289a021318d2381a4832a8663d2c036549a49634900691c0d23314c5325880530e4d211944163480068fc0a1f00e303345c63874101e80c3c33476050a8d0161942831c36068e8cd9a1933931e70054dc0a5b0143564030068b4cd0b8202e32a5463c880d8f81a9603468c80ccd0191943131c22068c25017b202e3402a068b4d00a01a2c6355666a9c0c508151e02926050ab1014c9e28334240509d8d0c9a0260344a050900711b202204022060840a104a01f3403c668640f0ec9a9c63636c6a698d0c998980362e06a580d0a8151402926050480788807109411ec84399046b200c3421668228d0049990832a0e65218ca0298f0403d0606c080d4081a0003f 13 5 12 7 0 6
def p35_35Data : Forest := fun i => decodeNode 7 19 0x628b6051300726014460108cc51018a1f8143c02a6e024dc0a1ab1a3393464038c80a1800c2c63454c60a4071498e260284c650940a0e8151b0343405068040d31a1900d2f268598d0b01a160342ac5250c94a01494934266504d8d0901a120282403848060899a100282066c38c7870150e0291c050399006b200a3401465028c7054a0096401268024d00431a873350f8801a4f0319a066340a068140a0280e0564008080100a024a003340066680e4d4131b0263504c6808cc4101b0203504068080a81014820280403c0803814a08164202c820590009a1013410268004cc80995013290265004c78081e810360206a040d0081f80 i
def p35_35States := dagTrace p35_35Mask p35_35Stock 6 p35_35Data
def p35_35MoveCert : List (DagMoveRecord 256) := []
def p35_35Moves := dagMoves p35_35MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_35Autos : DagMovesOK p35_35Mask p35_35Goal 256 p35_35Moves := dagMovesOfCheck (by decide +kernel)
def p35_35Sample : DagSample := (0x161e0301c02050087c0c0011814461e0081c02001187c0c1e,11)
def p35_35Tags := dagTraceTags p35_35Mask 11 (dagTagBases p35_35Stock 0x9028a8ab24d04164 0x21918c4820cb2098c 11) 6 p35_35Data
def p35_35Check := dagCheckNode p35_35Mask p35_35Goal none (dagKnownCloses p35_35Goal p35_35Cuts) 104 p35_35States p35_35Moves p35_35Links p35_35Sample p35_35Tags
def p35_35RootAt (token : Nat) : Bool :=
  let s := rootState p35_35Stock 6 token
  !dagAllowedRoot p35_35Witnesses s.2.1 || dagLocal p35_35Mask p35_35Goal none (dagKnownCloses p35_35Goal p35_35Cuts) s ||
  dagRef 104 p35_35States p35_35Moves p35_35Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_35RootAll_0 : treeBlock 0 64 p35_35RootAt = true := by decide +kernel
theorem p35_35RootAll : treeBlock 0 64 p35_35RootAt = true := p35_35RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_35NodeAll_0 : treeBlock 0 16 p35_35Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_35NodeAll_16 : treeBlock 16 16 p35_35Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_35NodeAll_32 : treeBlock 32 16 p35_35Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_35NodeAll_48 : treeBlock 48 16 p35_35Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_35NodeAll_64 : treeBlock 64 16 p35_35Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_35NodeAll_80 : treeBlock 80 16 p35_35Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_35NodeAll_96 : treeBlock 96 8 p35_35Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_35NodeAll_m1_0 : treeBlock 0 32 p35_35Check = true := @treeBlock_merge 0 16 16 p35_35Check p35_35NodeAll_0 p35_35NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_35NodeAll_m1_32 : treeBlock 32 32 p35_35Check = true := @treeBlock_merge 32 16 16 p35_35Check p35_35NodeAll_32 p35_35NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_35NodeAll_m1_64 : treeBlock 64 32 p35_35Check = true := @treeBlock_merge 64 16 16 p35_35Check p35_35NodeAll_64 p35_35NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_35NodeAll_m2_0 : treeBlock 0 64 p35_35Check = true := @treeBlock_merge 0 32 32 p35_35Check p35_35NodeAll_m1_0 p35_35NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_35NodeAll_m2_64 : treeBlock 64 40 p35_35Check = true := @treeBlock_merge 64 32 8 p35_35Check p35_35NodeAll_m1_64 p35_35NodeAll_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_35NodeAll_m3_0 : treeBlock 0 104 p35_35Check = true := @treeBlock_merge 0 64 40 p35_35Check p35_35NodeAll_m2_0 p35_35NodeAll_m2_64
theorem p35_35NodeAll : treeBlock 0 104 p35_35Check = true := p35_35NodeAll_m3_0
theorem p35_35Roots : dagCheckRoots p35_35Mask p35_35Goal none (dagKnownCloses p35_35Goal p35_35Cuts) p35_35Witnesses (dagRef 104 p35_35States p35_35Moves p35_35Links 0) p35_35Stock 6 = true := p35_35RootAll
theorem p35_35Known : Known p35_35Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_35Lower : Lower p35_35Mask p35_35Stock p35_35Goal 7 := by
  apply lowerDag _ _ _ _ p35_35Autos _ _ _ p35_35Known _ p35_35Roots p35_35NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p39_19Mask : Word := 0x4c00134d3
abbrev p39_19Goal : Word := targetWord &&& p39_19Mask
def p39_19Stock := projectDAGStock p39_19Mask sBase [0, 1, 2, 5, 6, 7, 10]
def p39_19Fact : Bound := (p39_19Mask,p39_19Stock,8,p39_19Goal)
def p39_19Witnesses := unpackWitnesses p39_19Stock []
def p39_19Cuts : List Bound := [p38_19Fact]
def p39_19Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p39_19Data : Forest := fun _ => (0,0)
def p39_19States := dagTrace p39_19Mask p39_19Stock 7 p39_19Data
def p39_19MoveCert : List (DagMoveRecord 256) := []
def p39_19Moves := dagMoves p39_19MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_19Autos : DagMovesOK p39_19Mask p39_19Goal 256 p39_19Moves := dagMovesOfCheck (by decide +kernel)
def p39_19Sample : DagSample := (0,0)
def p39_19Tags : Nat → List DagSignals := fun _ => []
def p39_19Check := dagCheckNode p39_19Mask p39_19Goal none (dagKnownCloses p39_19Goal p39_19Cuts) 0 p39_19States p39_19Moves p39_19Links p39_19Sample p39_19Tags
def p39_19RootAt (token : Nat) : Bool :=
  let s := rootState p39_19Stock 7 token
  !dagAllowedRoot p39_19Witnesses s.2.1 || dagLocal p39_19Mask p39_19Goal none (dagKnownCloses p39_19Goal p39_19Cuts) s ||
  dagRef 0 p39_19States p39_19Moves p39_19Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_19RootAll_0 : treeBlock 0 64 p39_19RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_19RootAll_64 : treeBlock 64 64 p39_19RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_19RootAll_m1_0 : treeBlock 0 128 p39_19RootAt = true := @treeBlock_merge 0 64 64 p39_19RootAt p39_19RootAll_0 p39_19RootAll_64
theorem p39_19RootAll : treeBlock 0 128 p39_19RootAt = true := p39_19RootAll_m1_0
theorem p39_19NodeAll : treeBlock 0 0 p39_19Check = true := rfl
theorem p39_19Roots : dagCheckRoots p39_19Mask p39_19Goal none (dagKnownCloses p39_19Goal p39_19Cuts) p39_19Witnesses (dagRef 0 p39_19States p39_19Moves p39_19Links 0) p39_19Stock 7 = true := p39_19RootAll
theorem p39_19Known : Known p39_19Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p38_19Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_19Lower : Lower p39_19Mask p39_19Stock p39_19Goal 8 := by
  apply lowerDag _ _ _ _ p39_19Autos _ _ _ p39_19Known _ p39_19Roots p39_19NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p39_19Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p39_35Mask : Word := 0x8c00238e3
abbrev p39_35Goal : Word := targetWord &&& p39_35Mask
def p39_35Stock := projectDAGStock p39_35Mask sBase [0, 1, 2, 5, 6, 7, 11]
def p39_35Fact : Bound := (p39_35Mask,p39_35Stock,8,p39_35Goal)
def p39_35Witnesses := unpackWitnesses p39_35Stock []
def p39_35Cuts : List Bound := [p35_35Fact]
def p39_35Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p39_35Data : Forest := fun _ => (0,0)
def p39_35States := dagTrace p39_35Mask p39_35Stock 7 p39_35Data
def p39_35MoveCert : List (DagMoveRecord 256) := []
def p39_35Moves := dagMoves p39_35MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_35Autos : DagMovesOK p39_35Mask p39_35Goal 256 p39_35Moves := dagMovesOfCheck (by decide +kernel)
def p39_35Sample : DagSample := (0,0)
def p39_35Tags : Nat → List DagSignals := fun _ => []
def p39_35Check := dagCheckNode p39_35Mask p39_35Goal none (dagKnownCloses p39_35Goal p39_35Cuts) 0 p39_35States p39_35Moves p39_35Links p39_35Sample p39_35Tags
def p39_35RootAt (token : Nat) : Bool :=
  let s := rootState p39_35Stock 7 token
  !dagAllowedRoot p39_35Witnesses s.2.1 || dagLocal p39_35Mask p39_35Goal none (dagKnownCloses p39_35Goal p39_35Cuts) s ||
  dagRef 0 p39_35States p39_35Moves p39_35Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_35RootAll_0 : treeBlock 0 64 p39_35RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_35RootAll_64 : treeBlock 64 64 p39_35RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_35RootAll_m1_0 : treeBlock 0 128 p39_35RootAt = true := @treeBlock_merge 0 64 64 p39_35RootAt p39_35RootAll_0 p39_35RootAll_64
theorem p39_35RootAll : treeBlock 0 128 p39_35RootAt = true := p39_35RootAll_m1_0
theorem p39_35NodeAll : treeBlock 0 0 p39_35Check = true := rfl
theorem p39_35Roots : dagCheckRoots p39_35Mask p39_35Goal none (dagKnownCloses p39_35Goal p39_35Cuts) p39_35Witnesses (dagRef 0 p39_35States p39_35Moves p39_35Links 0) p39_35Stock 7 = true := p39_35RootAll
theorem p39_35Known : Known p39_35Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p35_35Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_35Lower : Lower p39_35Mask p39_35Stock p39_35Goal 8 := by
  apply lowerDag _ _ _ _ p39_35Autos _ _ _ p39_35Known _ p39_35Roots p39_35NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p39_35Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p7_19Mask : Word := 0x134d3
abbrev p7_19Goal : Word := targetWord &&& p7_19Mask
def p7_19Stock := projectDAGStock p7_19Mask sBase [0, 1, 2, 6, 7, 10]
def p7_19Fact : Bound := (p7_19Mask,p7_19Stock,6,p7_19Goal)
def p7_19Witnesses := unpackWitnesses p7_19Stock []
def p7_19Cuts : List Bound := []
def p7_19Links : DagLinks := dagLookupLinks 0x78f1e3c78d586cca82e4701 0x16ca258e5634806938a1c1440307050d8d15a023303650410041a003f 7 3 11 4 0 4
def p7_19Data : Forest := fun i => decodeNode 3 14 0x651f1a6c510183050b1a16805981650420106841f8 i
def p7_19States := dagTrace p7_19Mask p7_19Stock 5 p7_19Data
def p7_19MoveCert : List (DagMoveRecord 256) := []
def p7_19Moves := dagMoves p7_19MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_19Autos : DagMovesOK p7_19Mask p7_19Goal 256 p7_19Moves := dagMovesOfCheck (by decide +kernel)
def p7_19Sample : DagSample := (0x300002100681c0807050000c07020401a0c0081c1a10030300800,12)
def p7_19Tags := dagTraceTags p7_19Mask 12 (dagTagBases p7_19Stock 0x424348893436348881 0x1a161c8422148c2529 12) 5 p7_19Data
def p7_19Check := dagCheckNode p7_19Mask p7_19Goal none (dagKnownCloses p7_19Goal p7_19Cuts) 12 p7_19States p7_19Moves p7_19Links p7_19Sample p7_19Tags
def p7_19RootAt (token : Nat) : Bool :=
  let s := rootState p7_19Stock 5 token
  !dagAllowedRoot p7_19Witnesses s.2.1 || dagLocal p7_19Mask p7_19Goal none (dagKnownCloses p7_19Goal p7_19Cuts) s ||
  dagRef 12 p7_19States p7_19Moves p7_19Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_19RootAll_0 : treeBlock 0 64 p7_19RootAt = true := by decide +kernel
theorem p7_19RootAll : treeBlock 0 64 p7_19RootAt = true := p7_19RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_19NodeAll_0 : treeBlock 0 12 p7_19Check = true := by decide +kernel
theorem p7_19NodeAll : treeBlock 0 12 p7_19Check = true := p7_19NodeAll_0
theorem p7_19Roots : dagCheckRoots p7_19Mask p7_19Goal none (dagKnownCloses p7_19Goal p7_19Cuts) p7_19Witnesses (dagRef 12 p7_19States p7_19Moves p7_19Links 0) p7_19Stock 5 = true := p7_19RootAll
theorem p7_19Known : Known p7_19Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_19Lower : Lower p7_19Mask p7_19Stock p7_19Goal 6 := by
  apply lowerDag _ _ _ _ p7_19Autos _ _ _ p7_19Known _ p7_19Roots p7_19NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p7_51Mask : Word := 0x33cf3
abbrev p7_51Goal : Word := targetWord &&& p7_51Mask
def p7_51Stock := projectDAGStock p7_51Mask sBase [0, 1, 2, 6, 7, 10, 11]
def p7_51Fact : Bound := (p7_51Mask,p7_51Stock,7,p7_51Goal)
def p7_51Witnesses := unpackWitnesses p7_51Stock []
def p7_51Cuts : List Bound := [p7_19Fact]
def p7_51Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p7_51Data : Forest := fun _ => (0,0)
def p7_51States := dagTrace p7_51Mask p7_51Stock 6 p7_51Data
def p7_51MoveCert : List (DagMoveRecord 256) := []
def p7_51Moves := dagMoves p7_51MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_51Autos : DagMovesOK p7_51Mask p7_51Goal 256 p7_51Moves := dagMovesOfCheck (by decide +kernel)
def p7_51Sample : DagSample := (0,0)
def p7_51Tags : Nat → List DagSignals := fun _ => []
def p7_51Check := dagCheckNode p7_51Mask p7_51Goal none (dagKnownCloses p7_51Goal p7_51Cuts) 0 p7_51States p7_51Moves p7_51Links p7_51Sample p7_51Tags
def p7_51RootAt (token : Nat) : Bool :=
  let s := rootState p7_51Stock 6 token
  !dagAllowedRoot p7_51Witnesses s.2.1 || dagLocal p7_51Mask p7_51Goal none (dagKnownCloses p7_51Goal p7_51Cuts) s ||
  dagRef 0 p7_51States p7_51Moves p7_51Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_51RootAll_0 : treeBlock 0 64 p7_51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_51RootAll_64 : treeBlock 64 64 p7_51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_51RootAll_m1_0 : treeBlock 0 128 p7_51RootAt = true := @treeBlock_merge 0 64 64 p7_51RootAt p7_51RootAll_0 p7_51RootAll_64
theorem p7_51RootAll : treeBlock 0 128 p7_51RootAt = true := p7_51RootAll_m1_0
theorem p7_51NodeAll : treeBlock 0 0 p7_51Check = true := rfl
theorem p7_51Roots : dagCheckRoots p7_51Mask p7_51Goal none (dagKnownCloses p7_51Goal p7_51Cuts) p7_51Witnesses (dagRef 0 p7_51States p7_51Moves p7_51Links 0) p7_51Stock 6 = true := p7_51RootAll
theorem p7_51Known : Known p7_51Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p7_19Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_51Lower : Lower p7_51Mask p7_51Stock p7_51Goal 7 := by
  apply lowerDag _ _ _ _ p7_51Autos _ _ _ p7_51Known _ p7_51Roots p7_51NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p7_51Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p7_35Mask : Word := 0x238e3
abbrev p7_35Goal : Word := targetWord &&& p7_35Mask
def p7_35Stock := projectDAGStock p7_35Mask sBase [0, 1, 2, 6, 7, 11]
def p7_35Fact : Bound := (p7_35Mask,p7_35Stock,6,p7_35Goal)
def p7_35Witnesses := unpackWitnesses p7_35Stock []
def p7_35Cuts : List Bound := []
def p7_35Links : DagLinks := dagLookupLinks 0xf1e3c78e3a70d994e8701 0x14c9258e4034ac6938a1c1440347050d90171a234036604ca041a003f 7 3 11 4 0 4
def p7_35Data : Forest := fun i => decodeNode 3 14 0x31a4c50c1a2050b201c685a01660594106841f8 i
def p7_35States := dagTrace p7_35Mask p7_35Stock 5 p7_35Data
def p7_35MoveCert : List (DagMoveRecord 256) := []
def p7_35Moves := dagMoves p7_35MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_35Autos : DagMovesOK p7_35Mask p7_35Goal 256 p7_35Moves := dagMovesOfCheck (by decide +kernel)
def p7_35Sample : DagSample := (0x160c0301c1a050081c2207088300205030000c0c008002205,11)
def p7_35Tags := dagTraceTags p7_35Mask 11 (dagTagBases p7_35Stock 0x88ac085d0916011b 0x23099241858706092 11) 5 p7_35Data
def p7_35Check := dagCheckNode p7_35Mask p7_35Goal none (dagKnownCloses p7_35Goal p7_35Cuts) 11 p7_35States p7_35Moves p7_35Links p7_35Sample p7_35Tags
def p7_35RootAt (token : Nat) : Bool :=
  let s := rootState p7_35Stock 5 token
  !dagAllowedRoot p7_35Witnesses s.2.1 || dagLocal p7_35Mask p7_35Goal none (dagKnownCloses p7_35Goal p7_35Cuts) s ||
  dagRef 11 p7_35States p7_35Moves p7_35Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_35RootAll_0 : treeBlock 0 64 p7_35RootAt = true := by decide +kernel
theorem p7_35RootAll : treeBlock 0 64 p7_35RootAt = true := p7_35RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_35NodeAll_0 : treeBlock 0 11 p7_35Check = true := by decide +kernel
theorem p7_35NodeAll : treeBlock 0 11 p7_35Check = true := p7_35NodeAll_0
theorem p7_35Roots : dagCheckRoots p7_35Mask p7_35Goal none (dagKnownCloses p7_35Goal p7_35Cuts) p7_35Witnesses (dagRef 11 p7_35States p7_35Moves p7_35Links 0) p7_35Stock 5 = true := p7_35RootAll
theorem p7_35Known : Known p7_35Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_35Lower : Lower p7_35Mask p7_35Stock p7_35Goal 6 := by
  apply lowerDag _ _ _ _ p7_35Autos _ _ _ p7_35Known _ p7_35Roots p7_35NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p39_51Mask : Word := 0xcc0033cf3
abbrev p39_51Goal : Word := targetWord &&& p39_51Mask
def p39_51Stock := projectDAGStock p39_51Mask sBase [0, 1, 2, 5, 6, 7, 10, 11]
def p39_51Fact : Bound := (p39_51Mask,p39_51Stock,10,p39_51Goal)
def p39_51Witnesses := unpackWitnesses p39_51Stock []
def p39_51Cuts : List Bound := [p39_49Fact, p38_19Fact, p35_35Fact, p39_19Fact, p39_35Fact, p7_51Fact, p35_49Fact, p38_49Fact, p7_19Fact, p7_35Fact, p7_49Fact]
def p39_51Links : DagLinks := dagLookupLinks 0xfb807dc03edc3f6c1fb50fda83ed41f6a0fb507da83ed41f6a0fb507da83ed41f6a0fb507da83ed41f6a0fb507da83ed41f6a0fb507da83ed41f6a0fb507da83ed41f6a0fb507da83ed41f6a0fb507da83ed41f6a0fb507da83ed41f6a0fb507da83ed41f6a0fb507da83ed41f6a0fb507da83ed41f6a0fb507da83ed41f6a0fb507da83ed03f661fb20fd903ec81f640fb207d903ec81f640fb207d903ec81f640fb207d903ec81f640fb207d903ec81f640fb207d903ec81f640fb207d903ec43f620faf17d783ebc1f5e0faf07d707eb43f5a0fab17d583eac1f522fa80fd403ea01f500fa807d403e947f443f9f1fcf83e7c1f3e0f9f07cf83e7c1f3a2f9c0fce03e701f380f9b0fcd83e6c1f360f9b07cc8be641f320f9907cc07e5c3f2e0f9517ca83e541f2a0f9507c98be483f221f900fc70be343f1a0f8c0fc587e283f121f8907c407e1c3f0e0f8707c307e181f0c0f8607c303e181f0c0f8417c187e0c1f022f800fbf87dfc1efe0f7f07bf83dfc1efc1f7e07be0bde85ef02f7807bb87ddc1eee0f7707bb83dd83eec0f7607bb03dd81eec0f7607bb03dd81ee82f7217b887dbc5edc1f6c17b603db01ed80f6c07b603db01ed80f6c07b603db01ed80f6c07b603db01ed80f6c07b603db01ed80f6c07b603da85ed02f6617b287d8c5ec41f6017af0bd781eba1f5d07ae07d647eac3f5417a987d445ea20f500fa803d3c3e9c1f4c17a50bd205e8c2f4417a10bd043e801f3f0f9f07cf05e761f3a0f9c0bcdc3e6c1f34179987cc83e602f30079803cbc3e5c1f2b1f9583cac1e541f2a079487ca03e4e1f260f9303c981e4c0f26079303c981e4c0f250f9283c903e461f220f9103c881e440f22079103c881e421f21079007c7c3e3c1f1e078f03c743e381f1c078e03c701e380f1c078e03c6c3e360f1b078d83c683e340f1a078d03c681e340f1a078d03c681e340f1a078d03c681e340f1a078d03c681e340f1a078d03c681e340f1a078d03c681e340f1a078d03c681e340f1a078c87c603e2e1f160f8b03c543e2a0f140f8987c483e240f110f8807c401e1e1f0e0f8687c303e161f0b078583c2c1e141f0a078487c203e0e1f07078383c1c1e0c1f050f8283c103e061f020f8103c081e040f02078103c081e021f000f8003c001e000f00078003c001dfe1efe0f7f03bf43df81efb0f7d83bec1df60efb077d83be83df40ef90f7c83be03df00ef70f7b83bd83dec0ef6077b03bd81dec0ef6077b03bd81dec0ef6077b03bd81dea1ef40f7987bc45de20ef1077883bc41de01eef0f7783bb07dd61ee9177483ba41dd20ee80f7387b9c1dce0ee707728bb8c5dc22edf176f83b7c1dbc1edb1f6c8bb641db20ed80f6c03b601dae1ed7076b83b5c1dac1ed50f6a07b501da80ed4076a03b4c3da60ed20f6887b403da00ed0076803b401d9e1ece0f6687b303d942ec8176387b183d882ec2176087b003d7c2ebd0f5e07ae85d702eb6175a0bac85d602eae175703ab81d5a1ead075683ab03d561eab075583aa83d521ea717528ba903d461ea20f5087a841d420ea00f4f87a783d3a1e9d074e83a741d3a0e9b174d07a681d321e97174b07a581d2c0e9417490ba481d221e91074883a441d220e91074883a441d220e8f17468ba303d142e890f438ba1c1d0a2e85074283a141d0a0e85074283a141d0a0e85074283a141d0a0e85074207a101d080e830f4183a083cfe3e7e0f3e879f03cf61e7b073d839ec1cf60e7a0f3d039e81cf40e7a073c879e03cee1e77073b839dc1cec1e76073b039d81cec0e76073b039d81cea1e75073a839d41ce81e74073a039d01ce80e74073a039d01ce80e74073a039d01ce80e74073a039d01ce80e74073a039d01ce80e74073a039cc3ce41e720739039c81ce40e720739039c81ce21e700f37879bc1cdc1e6e0737039b43cd81e6c0735879ac1cd03e651f310f97c7cb83e591f2b0f94c7ca22e5107270f9305c904e451f220790c3c841e410f1f8b8f83c7c0e3d0f1e078f01c780e391f1a938d03c642e310f18078bc3c564e281f12138809c365e19170b8b84c9c241e0e27060b82c3c0c5e041701877fc9bf83dfc06fc8f7ccdbde4de746f09b7749baa8dd316e9837407b9c2dcb1ee39370c9b822dc00edd976e45b720db80edb876d83b6a1db316d7936b45b543da90ed4836a03b4e1da706d3836907b404d9f0ece8b6687b321d980ecb8764c9b1a6d8926c30f604bb001d7e16bd135e43aea4d721eb80b5b47ad43d6816b28f5849aba4d5b16ac0f5509aa23d4f16a59352c1a960d4916a38b51c1a864d401e9e134e47a6c3d331e97934ac9a503d270e928b4849a3a4d1a1e8b134489a202d0e16851341c7a083cff2e7e8b3e0b9ee1cf326779339d19cc1ce12e6f8b37459b81cd8266a8f35419a43ccf1e6593320798e1cc516618b30459820cc00e5f0b2ec796e4cb41e590b2c439620cae1e57032b4395a0cab1655072a0594e1ca60e530329439443c9f1e4e0f260992c2c950e498b24079184c8826440321c390c1c812e3f8b1f838fc0c7b1e3d831e838f40c78163b871d458e81c730e39831c838de3c6c1e348f19498c62c620e2e1b158d8a63c520e288713c589a2c4d06249310cd8841c40161f870f458781c3b0e1c8b0e0386c2c350e1a070cc38641c310e18070b478581c2b0e140f09c384a2c240e110b08438420c1e1e0e0b064782c3c1416090b044381e2c0c1e050b024380e2c0516020700477fe2bfe0dfd8efe077ea3bf21df886fb877d63bea0df486f9877c44bde25ec1af54779e6bce0de58ef20778e1bc60de18eefc97726bb525d90eebc77583ba91dd38ae98374a1ba21dcf8ee7457343b9815cb86e5457281b911dc70ee3057123b8905c482e20370e1b841dc08edf496f24b7525b892db496d43b652db206d8476b66b5535a79ad2c96922b461da20acfcb6783b3a159c0acd476643b3015970acb8165a1b2b15948aca0364a3b240d910ac80563c2b1d0d8c92c64162a4b1315888ac3c561a2b0b158392c1456062b01157f8abf075f23af7157a0ebc095dc2aeb1d7392b9835c44adc356d0ab6435aa4ad5056a06b4c35a41ad2056886b4035a00ad0056786b3455981ac91d6406b18558a1ac5056206b0c35822abf155e8aaec55722ab7155a8aacc55622aae1d558eaa4554e2aa515518aa84553e2a9d154d8aa64552e2a9515498aa44551e2a8c1d448ea1495024a800d3e8e9ec54f41a78153a8e9cc54e03a6b2d340e99474c43a60152e1296854ae3a541d279693074923a461d220a904747e2a3b251c8a8dc546c1a341519868c4545e2a2e0d17028b434581a291d130e89054442a20150f0a87054304a151d090e83c74164a081d038681c140e0a0515018a80c14022a000cff0a7f433f819fb0cfd067e433f019f70cf9167c813e409f204f9027c813e409f10cf8067b473da09ed04f6827ac53d419ea04f4867a033c659e304ef9277073b049d51ce90e738939639c81ce212700937659b914db8a6cc936419ae24d51269c734459a10ccf8a66c933419971cca0e63cb31459852cc0165ecb2ec597414b88e5b872d639681cb21258852c2195c2cad0a55c72ac19531ca80e5347292494714a1165043280193f0c9f064ec727039342498124b092504924248f1a4705236191a0c8d0245c7228391214871242c7212290524810e3fc71fa28fb147c8a3d491e818f21476963a0b1c848e30c6f1637051b428d90c6a9234871a408ce24632230c718038bd1c5c922e0316c28b414590a2bc715648a724509a26cd13038970c4b0625051242892044712220d10a3881243f0e1f430f0587614398e1c070dc286b1c348a19870ca18621c2f8e168b0a8684e34241a11090842840141d960e0706a38321c178e0b45056282a0c13120943044381e240d8e0683028681024070a034301248080c0386014500818011bff0dfec6ff227f713fa89fcc4fe227ef13f591fa44fcc37e31bf00df746fb247d80bec01f600fb007cd5be491f10af72b7ae5bd511e90cf3c679833c919e290f06777f23be0ddc56ed6676343b089d68eea4874853a28dd048e70972f4b922dc74ee20d70c23848dbf96df066ef4b722db884db676d34364a9b186d8446b94b58a1ab0ad4e56a1334d99a54cd1e66883b4211a084cfe367d133d899e44cf016713b351d9890cb6765343261d90d2c7a66316312358618c16d6005afc9d7d0abe045ed1af415788cbb485d52ae52d7052b7855b34ad4a96948b42459f12ce0d6684b24858d2ac3995fd0af4556d6ab50d5890ab295542aa5a55054a7a4539229b894d06a6425294a8e354646a2c35150a88154346a143504327f193e889ec44f12a76153a849c484dd2a6c15348c990a4c2325c292c1094e949e4a4aa52312908847f2a3b251c4a8d09462322d21131c88e54422a1f110e8886c442c52148d088e83e34183a0b09039080c840221fca4fc127d843e821f09cf6507ac33d319e888f30a79233c619e110ef0c76c63b129d614ea0874843a309ce1ce608728439021c594e0d06fc537641b720d9906be735839a7a4d192680633a319a18cad26487320218f08c6c66322317118a88c0a660212ff117c98bdc45ec12f0317784ba0e5c272d941691cb25258472ba415a18a99c5425298494994a2d050c527e413d109cce4da6260692a3091da478b23061149c890a44042136903347ed63e681e570eda874d039c51c738df246ec634f4193a0c3b05d642ccf15490a2bc4ed425ec1207887483ee61d510db7865442ede16490a5684854209c0eeb06c5830ac1422082f02f900e4c00760001 0xca431cca4334ca431cca231cca2334ca231cc7a334c84034c48010c4a334c84029c84334c48034c24940c2631cc24630c64634c74340c76334c5e040c62034c38010c5c640c08340c0a334c9c940c9e31cc9c630c7c334c7e034c44010c4c334c7e029c7e334c44034c64334c7631cc64934c0a01cc7431cc5c040c0801cc5c934c56034c7a934c7c934c7a334c7a634c7c334c7c634ca0640c9e328c9c330c5a334c76328c5a934c74328c7c934c96340c9a31cc98334c70328c96340c94334c7a934c5a634c90340c92334c8e334c8a328c90c40c8e935c8c335c8a634c88936c86629c7a328c4a028c7c328c4c028c7a31cc4a01cc4801cc7a31cc8401cc4801cc4a31cc8401cc48334c84034c0c63cc82040c74640c76634c64334c08640c0a634c5c340c7c31cc4c01cc4401cc7c31cc7e01cc7863cc80340c4401cc4c31cc7e01cc44334c7e034c76328c0a028c74328c08028c7c334c4c034c7a334c4a034c44034c48034c48028c7a334c7a628c46028c44028c7c334c7c628c42028c40040c7cc40c7c934c3e034c3c040c7ac40c7a934c3a034c76934c74934c74940c76934c5a334c7833cc74934c76934c76934c74934c5a628c72340c72628c72940c70334c3801cc3801cc38028c34034c32040c6e334c6c63cc6631cc6001cc6a634c6a934c68634c68934c66328c66934c64328c6201cc64329c64934c64934c6201cc62934c60028c60934c5c028c5e01cc5e01cc5e934c5c335c5c934c5c934c2c028c2a028c5a634c5a634c5a629c5a934c5a934c58034c56028c54028c52334c52628c4a934c4c934c4a034c50034c4801cc4a634c50329c2e040c30034c3801cc4c034c4e034c4401cc4c634c4e329c44034c42028c40034c3c028c48034c46028c46034c48028c46629c2a040c2c034c38028c42034c44028c42629c4c934c40940c2a628c4262ac4a934c3c640c2c628c4662ac44034c48034c48028c4a334c4a628c50028c48634c50034c44028c4c334c4c628c4e028c44634c4e034c40040c4cc40c4c934c3e034c3c040c4ac40c4a934c3a034c44c40c3c040c48c40c40040c48934c46034c44934c42034c40c40c3e940c3cc40c3a940c38028c36334c32040c38934c38934c36324c32040c34624c32040c30028c30934c2e028c2e934c2a634c2c634c2c934c2a934c28640c26328c24330c0a028bfe040c08028bfe934c10040c2201cc20034c04028bfe634c1c040c1e034c1a034c16028c1cc40c1a935c18335c16634c14936c12629c10040c0e034c0a934c0c33cc08934c08940c0a934bfe340c08934c0a934c0a934c08934bfe628c06040c06628c06c40c04034c02034c0063cbfe634bfe634bfe635bfe934bfe934b6433488404c882034b6234cb70640ae6334936040b76640ae833494a040b76634ae834094a034ae8940b7a33494e034b70634ae6340936034ae6940b7833494c034bfc94c97a04c86e040bfa94cb7e34cb4e340bf8340bda034b76628ae434094a028bf6340bd8034b76628ae0340ae231cbec028b76640bf0340aaa31cbf4028bea028bd2028be801cbee328be6028bd0028be4028bf2328ae4640bf0328be2028bf2636ae0335bf031dbe001cbee340bee328bde028bce034bcc034bca034ae0640ae2340aaa328bdc028bda048bea040be403494a628bec328adc040ade01c94a640be2040bd80308d801cbec335be8042be6035be0034bdc012bea640be801cbe6328bde028be4642adc335be231dbe001cbde040adc640ade3408d8328bdc028bda048bd4040ad604cbd2042b06035bca01e84401d82601cbd803081401cbd0034bd663dbd4635ad6341bd2329b06635bd0042bce01eb06940844640bce040ad6642bcc635ad2626bca33582633481432a9be34c9da340a5231cbc6028b84641b8a635a0e341a163359d6334bc831ea6231da4031c9c094c9dc940ab664cab8640bc8334bc4034bc63289b604c9d0040a5001cb82641b86635a0a0419b0040a12035bc401e7fc01d7ec01cbbe634bc2340b70628acc340936028bbc634bc0340bbe348bb8340bae334b70628ac8340aca31cba2028b70640bac340bbc330aa431cbbe348bb4340ac434cbb2342b02335ba431eafe31da8831cbbc330a7a31cbb0334bba328bb8328bb2328bb8640ba001cbb663dbb4635ac4341bb2329baa328b9e028b02635bb0342ba831ebb0328bae328b9c028acc640bac328b9a028bae642ac8335bac31db9801cbaa340baa328b96028b02940afe640ba8340ba8334ba6334ba4334ac8640aca340aa4328b94028ac4642ba6635ac0626ba4335a88334a7a32a936628ba2328abc040abe01c936640b9a0408d001cba2335ba0042b9e035b98034b94012ba001cb9e328b96028b9c636abc335b9a31db9801cb96040abc640abe3408d0328b940289aa34cb92334a4c31cb92328b900289a404cb900348ac01c9a834cb8e334a4a31cb8e328b8c0289a204cb8c0348aa01cb8a6349dc340ab8328b86034b8ac409d4340b88334a7e31c9dcc40b88328b86c409ca04081801cb846349c034cab6328b82034b84c409ba340a7c31c9c0c40b80028b82c409ae040b8003481601cb7e34c97604cb7c32897404cb70c40ab0334aa2328922040aa0334a9a32892004cb76c40aae334aa832891e040b70f4cb3c34ca9e334b76f4cb4a34ca98334b76c40b7a340aaa334b70c40b78340aa4334b50324b76934aa8340aac32891c034b76940b72340aaa32891a028b0e334918034b74936aa8635b7262991602899c34c99e340a4e328914034b60348b6e340b6c334b70934aa2340aa6328912034b70940b6a340b50330aa4328b6e940910028b0c33490e034b6c942aa2635b6a62990c02899a34cb68334a4c32899834cb66334a4a328b64342a94336afe335a88334afc329a9234ca70328990342af8335b6232aaf4329a6e328b62f4cb56934a9034098e334a6c328b5293499434ca8e340992334b52941b56935a02341a06335988334a8c32aa62329a40328a8634cb5e342afc335a8a32aafe329a88328b60348b5a340b50330a7a328b58334a86641b5e629b5c33db5a335afc935b58342afa32ab52940b32340a82334b5694098c34ca80334b56c40986340b54334a7e328b52c40980340a7c328a6a334a7a334b50324b50940b4e34097c340a3e328b4c334b0a34090a040af8c4caf234caee328a029349fe34ca5e3409fc334afc936b4c342af0336b4a34c90804cb48334ae6934b46340906040904034b443349020348680409c064086603490004086404c862034b4af4caa09408fe04cb4af4cb46c4ca9e940b4494099c6288fc040b48c42b46935aa262a8fa034b4494099a628848034b083408f8040af494caec34caea334a069349fa34ca583409f8334b42640b40634b3e34ca56340a5a34c8f604caea9429fa936aee6429fe636b3e319b3c34c8f404c8f2034ae8934b3a3408f0040b38334b363348ee034b323409dc640b30334b34340b2e34cb2c334b3cf4ca9a6408ec04cb3cf4cb3ac4ca98940b3694099e6288ea040b3a935b38635aa862a8e8034b36940998628b34c4cb32936a70642b2e641a6e640994636b1e319b32c41b30936a6c636b2c629988628b1c319b32f4cb3094098c64cb2ef4cb2c940a6a940b2a624b2864897c628b2634cb24340b22334b20010b1ec41b1c941b1a336b18334b1632ab14328b12340b123348e6034b10340b103348e4034b0e340b0c340b0a3408e2040b0ac4cb083408e0040b08c4cafe640844040844034b06034b04034844940b06640b04040afe634b02634afe940b02640b00340b00334af864c83e04caf6640af464c83c04c83a040afef4caf464caec34caf864caf234cafec40afc640afa340af8f4caf6c4caea34caf4f4caee34caf234c83804caf0340aee34c83604caf2f4caf0c4caee34caec34c83404c832040aea34c83004caecf4caea34ca94340ab0336a883348de036a9234c82e04c82c040aae3368dc036826034ae8640aaa3348d8034ae6640aa43348d0034ab8934a9034082a040ad8034ae232aade02a826028ae4640aaa3288d8028ad6028ad4034ae462aae032aadc02aae2640aaa628ae0340ada028ade6408d8628adc340ada028ad863582663481462aad6342ad4335ad2326ab6934a8e340820040ab694cab89409c064c9dc640ad0334ace034ac6334aca32aa88328abe02aacc640aa43288d0028ac4328ac2334acc62aac832aabc02aaca640aa4628ac8340aba028ac6635a88634a7a62aac4342ac2335ac0326abe6408d0628abc340aba028ab6940a8233481c034ab8940a8033481a034ab8c40a7e328818028ab6c40a7c328816028a7834c81204ca7634081004caa03428ca04280e040ab4c4ca9e3408c80409c062880c040ab4936a9c3368c6036a7434c80804c806040a7234c80404ca7034ca9a342a6e3408c4042ab2c4ca983408c20409dc628a6c340ab2936a963368c003696204c960040ab0c4ca9a34c8be040aaec4caa034c8bc040aaac4caa4c40a9e34ca98340aac940aaa934aa83408ba034aa6940aa4934aa23408b8034aa0c4ca9ec40a9c94c8b6040a9ac4ca98c40a9694c8b4040a92f4ca94c4ca7034ca8ec41a88c40a82936a74341a6e340a92f4ca90c41a80936a78341a82c4ca90c40a8c940a7e934a6c340986328a80c4ca8ec40a8c940a7c93498c34c980328a8a935a88934a7a629a86342a84335a6831aa82f4ca80c4ca7e940a7c934a7ac40a6a340a78f4ca76c4ca7234ca74f4ca7234ca70c41a6ec40a6c94198c62aa6a335a68940a66340a64328a626347fc034a6064c7fa04ca62c409f634ca58340a62c409f434ca5e340a6064ca5434ca6064ca5c34ca5a34ca5e3407f8040a5c34c7f404c8b2040a5ec419f6936a5c341a5a34ca5a34c7f204ca583407f0040a5434c7ee04c8b0040a58c419f4936a56625a54341a5232aa40328a5002a7ec028a4c3288ac028a4a3288aa028a3c3407e8040a3a3407e4040a3634c7e204ca46342a343408a60427e0040a443408a4040a423408a2040a323347de034a303347dc034a4e940a4c9348a0034a4e940a4a93489e034a4c940a4a934a4634ca4434089c040a48624a4634ca4234089a040a4434ca42340a40934a32341a3a335a40934a3e629a30341a3c335a3e934a3cc41a32936a36341a34340a3ac41a30936a38625a36341a34340a2e31ea32f4ca30c4ca2e340a2c34ca2a340a28334a26010a24034a24040a22340a22634a20340a1c34ca1a34ca18340a1e640a1ec4ca1c34ca1a340a1c34ca1a3407ce0407cc040a183407ca04ca183407c8040a16634a12034a16c40a14334a14328a10028a12c40a10034a0e634a0a034a0ec40a0c334a0c328a08028a0ac40a08034a029409fa3409f6334a069409fe3409f4334a06c40a04334a02c40a003349fe3407be0409fc3347bc0349fef4c9fc9409fa3407ba0409f83347b80349faf4c9f89409f63347b60349f43347b40349f6f4c9f4c4c9963347b20349f09409e801c9f29409ee31c9f2c409e031c9de01c9f0c409c431c9c201c9eec4c9ec6409ea63495e0349e8f4c9e66409e46349a00409943409c06409923347b00349c06407ae0347ac0409903407aa0409dc64098e3347a80349dc64098c3349e29309d83289cc0289e29329dc6359da32a9d63289d002a9e2c409e03289de0289dcc409d43289ca0289dcc409d23289c80289dac409ce01c9d89369d69349d43359d23299d0c409ce01c9cc9369ca3359c83299c69309bc3289b20289c693e9c06419be32a9b602a9b00289c6c409c43289c20289c0c409ba3289ae0289c0c409b83289ac0289bec409b401c9bc9369ba3359b83299b6c409b401c9b29369b09349ae3359ac3299aa3289a40289a83289a20289a60289aac409a89409a60349a4c409a29409580409a001095604095403495203499c64099a63488c03499e64099863488a03499ec4088802899cc4088602899ac40998940996c40982634996c4098a63498c94199493598863497c31d98cc4c986640980634994f4c990c40992940990c4098e94098c64c98a93698893498663598462998293698063597e62997c94097634c97a04c97034c97802896204097600c95402895604c96003497402497232495202897001896e62495002896c31896c62896a34c96834096633496401096204c960040962c4296093595602a95804095e01095604095c03495a034958c3e95694195463695231d95001d936c409223408de0348ce02892034c8ca0348c402894ac4091e3408dc0348d6028936f4c8f404c8c803494af4c90804c8c203494ac4094e0408d8034870024936c4094c0408d003488004894604094003494a9349483348d60408da02894a94093e0408700308d802894863594404294203593c0348d401e94694094402894233493a0349409428d663593e62993c02893a04093833489404c8980408ae0289369349343348ce0408d202893694092c0408d002893463593204293003592a0348cc01e93202893033492803492e9368ce63592c62992a02892804089004c9260348ac02888e04c9240348aa028920f4c922c4c8ec04c8be0408b6028920f4c91ec4c8fe04c8bc0408b402891494088c04c8ea0408a003488802891c93591a0429180359160348ba02a91494088a04c8fc04089e03488602891293591004290e03590c0348b802a90a3408e204090ac4c8f604c8b2040908f4c8ca9408fe04c908f4c906c4c8c89409029408946288fc0409069359046358ce62a8fa034902940890628900c4c8fec418fc9418fa9408b663688c62a8f83408e00408f8c4c8f604c8b00408f604c8f4f4c8c46408ec04c8f4f4c8f0c4c8c29408ee9408986288ea0408f2c428f09358d662a8e80348ee94088e6288ecc418ea9418e89408b463688a62a8e60408e40408e2c4c8e0c4c8dec4c8c434c8be0408dcc4c8ca34c8bc0408d8c4c8d0c408c834c8c23408da9408d89348d63408d40348d29408d09348ce3408cc0348cac4c8c8c408c694c8b60408c4c4c8c2c408c094c8b40408bec4c8bcc408ba94c8b89408b604c8b40408b204c8b00408b20408b00408ae9408ac9348a00348ae9408aa93489e0348ac9408aa9348a86248a634c8a434089c0408a634c8a234089a0408a434c8a23408a094189e93589c04189a03589464089063488c03489864088e63488a034898c40896028894c40892028890c4088e94088cf4c88ac4c888640886634884f4c82e04c8100347aa04288403683e03580e03483c02988204282c0368440358260348420298769347ac04c82a0407a803482404c87e04284203582802a84402982602888004887a04087003081402887803482464187e62987c33d87a33584293587804284002a8749348200407b003480c0288749418769357c204179e0407c603581e02a7fc0297ec0288749407ae04c81c03487694086804081a034876c407a4040818028874c4079c04087203481602880a03481403487002487094c86e04c79804c7ea02883ec4c83804c8360287c29347be04c7f80407bc03484634c7f634086c04086a03481094286494180e9407ac936868636854325868c4186693680c63686262979e628852319868f4c8669407ae64c864f4c86294080a94086062485e64879862885c04c85a040858034856010854c4185294185003684e03484c02a84a02883c94c83404c8300347c69347ba04c7f00407b80348429368480428320367f204c8309427ba9368366427be63684632583c64c83404c844f4c83e64c83804c844c4084264084004083ef4c83004c83cf4c83ac4c83604c838f4c83634c834f4c832c4c83034c82ef4c820c4181c93680834182ef4c82cc4c81034c82ac41826c4081a93681234180e34081cc4c82ac4081e9408189347ae34c7a432882893582693481462982434282233580231a81ac4c820c4081e94081693480c34079c32881cf4c81ac4c818940816934814c4c80a34c812f4c80434c810c4180ec4080c9417ae62a80a335808f4c806c4c80434c80294c80004c7fe0287fcc407b604c7f00407fcc407b404c7f80407fa64c7ee04c7fa64c7f404c7f204c7f8c417b69367f66257f43417f204c7f0c417b49367ee3417ec9347ea6297de3417e43357ec9347dc3417e83357ea9407e8c417de9367e66257e23417e03407da31e7e4c417dc9367e23417e03407def4c7dcc4c7da34c7d804c7d60407d40347d20107d00407ca04c7ce04c7c80407ce0407ccc4c7ca04c7c80407c29407ba0407b60347c69407be0407b40347c6c407c40347c2c407c00347bef4c7bc9407baf4c7b89407b6f4c7b4c4c7b2c407a06347ae9417ac93579e63479831d7b2c407a66347aef4c7a464079c6347aac407b09407ae64c7acf4c7aac407a89407a69367a46357a26297a093679e93479c63579a629798c40786c4269664266c64079634e5723365aa33557033479432a59c329542328382042790f58792c583c80582e604c66a65856e34c52e33451e3282e405869464e66864c42434279033659633552c33478a32a59232951c32838004e2e204c784c4269264278e34e56c3365a833556a33478c32a5a432955832837e0422e004078af58788c586a035866634c786f5869064c5fa35852a3343c605837c04c784f5869e65868e64c63235851a33437a04c782c4c68c64078034c56833477032437804077ec4c68a64077c34c56633470e32437604077095870e94c69c65864264077a35877834c3c404c2bc0406b093466464c4263585643404223345183282de04c77635476834c75c34074403455c35875834073003477293676e63676634e7743425a434155834074832a5a632956032874203672e03477294c76c63475434c77033c55e32874003476e64176c62976434e76234175234075032974631e73e02876034072a03476a94a76894155c64d76663576432a73c02a7280285a494176263676034e74e33674c32a48c32673a03672603475ec4375c94375a93775864375663755863548c63375462b75232a73802a75063474e34c7360345a4c4c5a694c74c34c72204055c94e74a94155894074864156064055e63674633673403672003474494e74264174062973e32873c04e73a04173804073602973401e73294373064372e63572c62b72a04372804272603572402b72201f72001e48801b6a893466264c42c35855034042a3345283282cc04c6a894d6b094171e63671c63445c34d40a34c46434141c34071a32a4e43294be32871803671603470c6347143546f834c6e83407046345463586e434071093670a6367026346f634e71234259c3415423406d232a59e32954a3286cc03671094c7086346e034c70e33c5483286ca03470c94e70a6417086296f434e6f03416de3406dc3296d031e6c802870694370464370263570062b6fc3436f23426ee3356fe32b6d831f6ce31e48631b6fc6346ec3406fa94a6f894154664d6f66356f432a6f23286c602a59c9416f06366ee6346ec34e6da3366d632a4843266c40366eac436e89436e69376e46436e26375426354846336e062b6de32a6c202a6dc6346da34c6c003459cc4c59e94c6d86406d634c54694e6d49415429406d264154a6405486366d03366ce3346be0366cc6416ca6296c83286c604e6c40416c20406c00296be01e6bc6343fa3586ba3404bc3286b80346b66343f83586b43404ba3286b20346a894c64e6404283585ea34c53a3342c80406b094c64c64042035862234c5383342c60406b0f4c6ae63441834c6ac3405363286aa0346a8f4c6a663440634c6a43405343286a203469ef4e69894151434258e3415123403ea3366a031e69ef5851034069c3183be0583e83283bc04c3ec35850e3343ba04c69a3243b8058698f583b60583e63283b404c3a8058694f58690f4c696c585de35850c34050232835004c694f5868ef4c692c5861635850a34050032834e04c690f5868ef4c68cc5868ac4c6143585dc34c50834064232467e94c6709403e43585da34c4a83343e032834c04068894168693568434e6823416803405b633550632a34a03467e94c66e9403e235861234c4a63343de32834804067cc4e67a94167893567634e6743416723405b433550432a34603467094c66e94060e34c5d63404a43343dc32866af4d668f4c662c4d66cc4c64e93660834d5d234c4fe34258c3414fc3403d233658632966af4d668f4c664c4d64c93664664163834d4fa34258a3414f83403d033666632a5843294e832864ec4d664c4166094064a93645434d6063415d03404f63364e033549c3344503293ce32864cc4d662c4166094064893664062945234d3d634c6363414f43364de33549a33444e3293cc32865e94365c93565a64365862b65634365434265233558832b4f232a48032765031f64f25864cf5864a94c6489403d43585ce3404f0334646f4c644c4c5c834c4ee3406423246409405c63404983343ca32863ec4c60234c4d8340596c4c63865858234c57e3282b805845c93463664c44c3584d434044a3342b604c59c93663a64263464063c34e5b234258033647e33234404263ac585fe3585b034c4d034034204c638f4d636c4d634c4c58694245493660034d5fc34c57c3424d63414ce340448336632f4e52e94261c94152c94042693662263661634e34004e2b204c632f5862cc5852a94061434c33e04c622c4d62494262093652863661862940a62861234233c0422b0040630c4362e94362c93762a64362863762662b54262a47e62761033633a03662494c3fa62860e34033804062325862094c4286582ae04061ec5833604c61cf5861ac582ac04c61894c2aa040616c4d614c4161294d61094c60e9415026363e462a33404059294c60865857a34c57633429e05846493460664c4463584c834044433429c04c5a493660a64260c34e5ae34257833647c33233204229a04060ac585fe3585ac34c4c434033004c608f4d606c4d58494245293660462560034d5fc34c5743424cc3414c234047a33e44233660231e6006584ca34c29805857694244693657e64244c6365fe34e5fc34c32e04e29604c5faf4e5ea93651e6425e464151c64042c6365de34e5d234c32c04e5faf585f4c5851a9405dc34c32a04c5eac4d5ec9425e89365186365e062941c6285da3425d03403280425f8c435f69435f49375f26435f06375ee62b55862a47c6275d83363260365ec94c3f86285d63403240405eb2585e894c4206585ce3405e6c585d434c5e4f585e2c585cc34c5e094c5ca3405dec4d5dcc415da94d5d894c5d69415d46415006363e262a3220405d2c415d09415ce9375cc6374e863647a6335ca62b3d662a5c83375c632b5c431f5c231b5c03195be6405bc34c3200405ba6405b834c31e0403a60585b6c585b4c4c5b03585ac34c4c03405b2c585b034c31c04c5aec585ac34c31a04c5aaf5859295858c64c57a3583a405829404c5a8f5859695858e65858a64c58235829204c5a6c4c5a494c5a234c5a004059ec4c59c94c59a64059834c596f58594c5858664c57635828e04c592f58590c5858464c57e35828c04c58ef583a205858cf5858af4c588c4c58665858464c57c35857434c47833c582f58580c5857e65857c34c28a04c57af58578c5857665857434c28804c56ef58572c5851e6584fe34c3a005828604c550c4d570c4c53a93652464d51c64c50c3424fc34039e04c31804228404056ef5856cc5852e6585143584fa34c28204c564c4d56ac4c53893653264d52c64c51234c50a3424f8340316042280040568c58566c4c52a65851a64c51035850834039c04c31404053ac58564c4c54e94c53693442865851864c4186284f634027e04056294156094055e93655c64e55a641558640556336554036552034538c58550c4c54e94c53493442065852864c4066284f434027a04054c94154a94054893654664e54464154264054033653e33453c03653b258538f5853694c53494050e34c4f033439a040278034532f58530c585206584ec34c27404c52ec4d52cc4c52ac4252894d52694c42862a50234230e042272040524f58522c585206584ea34c27004c51ec4d51cc4c51ac4251894d51694c42062a5003424e834030c042514c4d512c4c510c4250e9353ec32a39804c50cc5850ac4c508c4050695850494c50235850034c30a0404fec4d4fcc4c4fac414f8c404f694d4f49414f29404f09354ee6354ec34d4ea3414e83403d432a4e631a4e4c4c4e06404403584c834c26c0404e4c4c4de64043e3584d434c26a0404e29584dc64c4c635826804c4e29584da64c4d235826604c4d03584c434c4c03403080404e0c4d4dec414dc64d4da6414d634d4ce34c4cc3414c234043c3364d832a4d664c4ca35826404c4d4c4d4409364d264d4d03424ce3403060422620404cc64c4ca35826004c4c8c4d43e9364c664d4c43424c234030404225e0404c03403020404be9404bc9364ac64d4b66414a833649c33430003625c0344be9404ba9364aa64d4b86414a633649a3342fe03625a0344bc94c4ba9404a43342fc0344b8c4d4ac9364b464d4b264c4b06424a23424963402fa0422560404b6c4d4aa9364b464d4b264c4ae6424a03424943402f80422540404b06584ae64c49e3402f60404ad2584aaf584923342520344a894d4a69414a49354a234d4a034149e3352f403449c94149a93549862b49634149433549232b49031f48e31b48c64c48a34c48804048694048464c48234c46c358396058480c4c47a64c47864047435846a34c47ec5846835824a04c47cc5847a64c47235847864047035846634c248040476c5847464c47235847034039405824604c46ec5846c65846a64c46835846634024404c45c94c45464044634c44033424204046494c45264044c34c43e334240040464f4c46263446034045e03445cf4c45a63445834045603439204c455258452f5845094c44e94044834c44234043c33444d25844a94c44834023a04044725844494c44234023804044125843ef5843c33423603443af4c438c4840c6403da334234034438c4a42894d42694140a6403fa6363e43362f203623203443af4c436c4841e6403d8334230034436c4a42094d42c94141c6403f86363e23363d63342f0036439258436f5843494c4329403ee34c43031c39004042e01c429258420f5841864c4066403ec34c3d433438e04022e03442d258424c4c42a94c4286583d234038c04c22c040427258424c4c42294c4206583ea34c3d034022a04041ec4241cc4041a93e41864141663541432a41232841002a40e02840cc4240ac4040893e40664140463540232a4003283fe02a3fc0283faf4c3f8c4c3f63403f43283f20343f00283eec4a3ec94d3ea9413e86363e631d3860403e52583e2f583e064c3de6403dc6342e80343daf4e3d8c4e3d6c4c3d494d3d29413d09353ce6403cc6343ca31d3c6f4e3c06413a00423a404139e04038c0363c802a3c6f583be35839c0403c40183bc34c38a0283ba34c38e05839a0343b23583c20243c0f583b03583ae34c3880283bec433bc9433ba9373b86433b66373b462b3b23433b03373ae32b3ac31f3aa31b3a60433a203739803639603339202b38602a3a801f3840133a63583a4f583a23583a0c4d39ec4c39cc4239a93538e32a39804c39665839405839234c390c4a38e94d38c94138a63638831d386040384358380f5837cf4c382c5835034c32c05831804030e028380f5837af4c37ec5834e34c34005831604030c02837cf5837af4c378c58376c4c33e05832a04c3140402bc02436494c35494034c3402f205832804c3000342ee028374c4e37294137093536e33436c04e36a04136804036603531202a36494c3529403483402f005833c04c2fe0342ec02836294136093535e33435c04e35a04135804035603531002a35494c35294033804c3240402fc0342ea028350c4d34ec4134c94d34a94c34894134694034204d33404c33004132204030a0363080352f40342e802a344c5834234c32e05831c04c306040340c4d33ec4133c94d33a94c33894133664130e6362f262a334040332c5833034c32e05831a04c30404032cc4d32ac4132894d32694c32494130c6362f062a322040320c5831ec4c31c05831a04c302040318c58316c4c314c4031295831094c30e35830c34c30a04030834030605830404c30204030094d2fe9412fc9352fa34d2f83412f63352f40342f32582f0f582ee64c2ec6402ea6342e80342e4f4d2e2f4c2ccc4d2c89362c064129e04d28604229404128404022c0362e602a28e0292720282e4f4d2e2f4c2dec4d2e0c4c2c69362b804d2b204c28204229204128004022a03628c0292c8c4d2dec412ca9402c49362ba62924204d23204c29c04127e03626c03525c03423e0292280282dc9432da9352d86432d662b2d40432d20422d003529002b27c02a24c0272ce01f2c6c4d2ccc412ca9402c293624004d2b60412b004027a03626a03525a03423c0292260282c92582c6f582c494c2c294022e0582ae04c2780342c0f582bec582a80582760402bc0242ba94c2a604c2580342240282b8f4d2b6c4d28e9422429362b462529804d29604c28a04226404126204024a03e23a03622001e2b2c412b09412ae9372ac63727263624a6332aa62b23262a2a83372a632b2a431f2a231b2a031929ef4d29cc4d29ac4c28c94224093629804d29604c28804226004125e040238036294f58292f4c290c5828e65828c64c28a05828804c24803c286c4d284c4c282c41280c4027e94d27c94c27a94127893527663527434d27234c27034122e32a26e31a26cc4d26ac4126864d26664126404d26204c26004125e04023603621e02a25c94125a93525862b25634125433525232b25031f24e31b24cc5824a35824834024605824404c243258240f5823e94c23c94023a04c238040236034234f4e232f4c230c4e22e94d22c94122a93522864022663422431d222c5822005821e040218f59216f58210f4e1e8c5921cc581c49361ac64e19c64c16c35915e35812834213c3411263400ae33621a32a13432911232809e05808004e05c04c218f59216f5820ef4e206c59214c581c29361bc6581aa64e19a64c18a35918035812434213a3411223400ac33621232a13232910e32807e04e05a04c210f6420ef5820cc6420ac581ba6641a864c17e36415c35812034020832409c05807c04c1c4c59206c4d1e694c1c89421c09361a66421986400cc3590b835816a34d15a34c11e3361063350f03340c83290aa32807a042058040204c4f20294f2009411fe9371fc6361fa34f1f834e1f63411f43401f23371f032b1ee32a0de3271ec0361ea0341c2c591e8c4d1e694c1c69421be9361a26421966400ca3590b435818834d17c34c11a3361043350ee3340c63290a83280760420540401e4c4f1e294f1e09411de9371dc6361da6341d834f1d634e1d43411d23401d03371ce32b1cc32a0dc3271ca0361c89581c694c1b865819e64017835815634c0ec3340a632809a04c0720401c55641c32641c09581be94c1b66581926400b036417635815434c11633409804c0520401bcc4d1bac431b89431b69371b46431b26371b062b14434313033710c3360da3330c432b0a432a1ae31f09004c1acc591aac4d1a8c411a69591a49581a294d1a094c19e94118435916e35816634d14c34c14234110a3360fe3350e23340a232a07004019cc4d19ac4119894d19694119494019293719063718e62b18234d16434114a34012e3371083360fc3350e03340d83330c232b0a032a18c31f18af59188c59186c581349420cc93618464e18264c16235916035814034e12c3420fa3410f83400d633e0c033606e04e04c04c180c4d17ec4317c94d17a94c1789431769371746431726371126360d663317062b0b862a16e34206c04204a04016cf5916ac59168c581329420ca93616664e16464c16235916035813e34e12a3420f63410f43400d433e0be33606a04e04804c15ec4d15cc4315a94d15894c15694315493715264315063710e6360d463314e62b0b462a14c34214a340068042148c64146c5814466414264c14036413e3580f234008e05806604c13cf6413af58138c64136c5813496413295813066412e64c12c36412a3580d233c08c05804604c128c59126c58124c4d122c4c120c4211e95911c95811a94d11894c11693511465911265811064d10e64c0b062a10c35810a34210834008a04c064042044040106c59104c4d10295910094d0fe6420fc6400fa3590f83580f634d0f434c0f23420bc3360620420420400f094d0ee9410ec9370ea64d0e86410e66370e462b0e23360e03340600360400340dec640dcc580da9640d894c0d66640d46580d26400d03640ce35808805803e04c0cd5640cb2640c89580c694c0c46580c26400c03580be34c0bc33408604c03c0400bb25a0b92580b6f5a0b4f580b2c560b09590ae94d0ac9410aa64c0a86400a66360a434c0a23360a033408404005e03603a03409ec4d09cc4309a94309893709664309463709262b09034c08e04308c03708a03608803308602b08402a08201f080c5907ec4d07cc4107a95907895807694d07494c07294107034006e05906c05806a04d06804c06604106403606203506003405e02a05cc4d05ac4105894d05694c05494105293705063704e62b04c04d04a04c04804104603704403604203504003403e03303c02b03a02a03801f036c59034c4d032c4303095902e95802c94d02a94c02894302693702465802264202064001e35901c35801a34d01834c01634301433701233601033500e33400c33300a32b00832a00604c0040420020400000ff 17 5 13 11 0 6
def p39_51Data : Forest := fun i => decodeNode 11 24 0x18e64f18e6133205af1945af1985ae18e5a219a5a11a05a019a5a019a59062058e49ad8d19ad8d31a58c49b58b314d8b01a56e02056a1a056101a55e49a54f49a54c19e54449a54049a53f4a053319a52c19a51d31e51949a4f749a4f349a4f149a4ea49a4e849a4e249a4db49a4d749a4c301a4bd0144bb0144b93144b501a46b01a46749a46449a46149a45e01a45e49a45d01a45d62045c4a045c62045b4a045b49a45019244f31244e02044e49a44c49a44a49a44549a44432043f19443f19843e00e43701a43601a42b62042949ac2819ac2831a42749b426314c2602042401a42419e41349a40d49a40c62040001a3fc01a3f431e3f049a3ce4a63be4a63bd1a03bc1a03b90143b631b3aa18ebaa1943a819aba032039f00e39f19439e32139d18eb9d00e39d02039c01439b02439a01839731eb9531ab95194b9502139402039231ab9119ab9119a38e19438d00f38c1a038b1a03881a438419838119437e32037b31eb7a31ab7a194b7a19437732137018eb7019436e19a36c31ab6819ab6819ab6500e36419436331b36218eb6200e36202036101436019435e01a35d19435b01a35a62035819435762035662035462035201a3521a634f19434e1a03471a03464a034449b341314b414a033d4a033c4a133a314b3a19a33919a3381a13377a63341a432e314b2b19eb2b19ab2b1a132a62032619a3266203254a03221a03221a131b7a630b62130949ab094a030832030331a30318caff7a62ef49aaed31aaed4a02ec6262eb7a62e84a02e87a62e74a02e63122e53242e41a62e21a02e219a2e20082e2620ae14a0ae119b2e119a2e11952e11942e119a2df19a2dd1a02dc1a02db6262d96262d73202d10202d13202ce19a2cd6202c53202c51a02c57a62c46262c47a62c37a62bf6262bf1a62bf7a62bb1a62bb3202b53202b43152ad3202ac1a02ac3202ab1a02ab0142ab31aaaa1a12aa19aaaa1932aa19a2a801a2a83152a23202a11a02a131aaa01a12a019aaa01932a032029f1a029f01429f62029c62029b49b29449b28c6262876262864a028449a2841a02844a028349a2831a02836262826202824a62826262816202814a62816262807a627e62027c62027b4a027b49aa7a49a27a1a127a19aa7a7a62796262794a027949a2796202787a62776262777a62761a6276620a756202754a0a7519aa754a02741a027419427462027032626e620a681a0a681a6266620a62312a621a0a621952600152604a02544a025349a2533122511a62511a62501a025049a24e49a24d620a4c620a4b312a4b1a0a4b1a024b7a624a62624a1a02491a62481a024819a24800824802024531a2421a024162623b1a623a1a02391a023462023219423162023001a23062022e19422d62022c01a22c62022919a22962022819a2287a62254a02257a62224a02227a621f62621f62021b62021a62621932021931a2197a621832021831a21862020e19420e01420e62020c62020b49b20a49a20a19aa0a194a0a62020900e20949b20819aa08194a0862020519420501420562020362020249b20119aa01194a0162020000e20049b1ff49a1ff19a9ff1949ff6201fb4a01fb01a1fa6201f94a01f90081f86201f16201f06201ef4a01ef6201ed7a61ea4a01ea6201e94a01e93261e949b1e849a1e831a9e83149e849b1e731a9e73149e74a01e60261e30141e20061e00121dd1921dc00c1da3121d93141d61a61d61a01d619a1d60081d66211cd49a9cd0081c901a1c601a1c561f1c44a09c431b1c418e9c400e9c40201bd0201bc4a01b931a9b84a01b70141b719a1b64a11b53149b50141b50201b419a1b34a01b131a9b00141af19a1ae49b1ad3149ad0141ad0201ac01a1ab01a1aa6261a97a61a86261a849a9a60211a601a9a601a1a64a01a549a9a40211a401a9a401a1a46261a27a61a049a99e31a99e4a019d62619c62099b4a099b4a019b6261990261987a619662119449a9944a01936209924a09924a019202019102019062618f62618e62618d62618c4a018a49a18a1a018a01a18a4a018949a1891a018901a1896261886201884a61886261876201874a61876261866201864a61864a01860261860201860201840201834a01804a017f49a17f31217e1a617d1a617c1a017c4a097b49a97b02097b01a97b6201780141786201770141776201764a01767a617562617532017531a17501b17202117102416d31496a19e96a19a96a02116962016362016201a1624a615f02615f02015b01a15b7a61584a01587a61574a015631215532415402615202015201a1520081526209514a095101b15101a15101515101415102114e19294c6201493201490201497a61487a61476261477a61461a61467a61456261451a61457a614262614262014049a93f49a13f1a113f19a93f62013e4a013e7a613d62613d4a013d49a13d62613c7a613b62093a62013a4a093a19a93a7a61396261391a61394a61380261380141386201363261346209323129321a09320261316209301a093049a12e4a012d62092c31292c62092b1a092b1a012b7a612a62612a1a612902612802012801a12800812802012702012462612302612302012362012001a12062011f01a11f7a611e4a011e7a611d4a011d7a611c62611c6201194a01173261177a61166201164a011649b11531a91531491549b11449a11431a9143149146201131a710f19510f62c10e19b10c1a710b19510b7ac10a62c10a7ac1097ac1086261071a61076261061a61061ac1051a61051aa1031a11014a610019e1003208ff3148ff4a50fd4a08fd31a8fd1950fd31b0fc1a70fc6218fb4a18fb49b8fb3218fb31b8fb3158fb1950fb31a0fa1a60fa1a60f94a08f83208f819b0f84a70f73208f73148f71940f70270f70208f70200f70148f700f0f74a18f63218f631a8f63158f60218f60210f601a8f60158f600f8f600f0f631b0f431a0f41950f401b0f401a0f41aa0f31a10f14a60f019e0f04a70ef3208ef3148ef4a18ee3218ee31a8ee3158ee1958ee31a0ed4a50ec4a08ec31a8ec1950ec1940ec31b0eb31a0eb1a70eb6218ea4a18ea49b8ea3218ea31b8ea3158ea1950ea31a0e91a60e93200e81a60e84a08e73208e719b0e719a0e73208e63148e61940e60270e60208e60200e60148e600f0e631a0e51a00e501a0e531a0e41a00e401a0e47a60e131a0e11a00e101a0e17a60e031a0e01a00e001a0e018f0df7ac0de18c0de1920db7ac0da62c0d77ac0d662c0d67ac0d57a60d562c0d56260d54a08d349a8d31a70d31a08d31a00d34a60d26270d14a08d149a8d11a70d11a08d11a00d14a60d04a00d06260cf7a68ce7a60ce1950ce6208cd6208cc4a00cc4a18cb49a8cb3218cb3158cb1a18cb1a10cb19a8cb18f8cb92c0ca7ac0ca4a60ca4a00ca7a60c96260c91920c94a00c86260c71a70c462c0c37a68c26268c26260c27ac0c06218be4a18be49b8be3218be31b8be3158be4a60bd92c0bc4a60bc62c0bb7ac0ba62c0ba4a60b96268b86208b84a68b84a60b84a08b81a70b562c0b47a68b36268b33128b318f0b332c0b21a70b11a60b17ac0af6218ad4a18ad49b8ad3218ad31b8ad3158ad4a60ac92c0ab4a60ab62c0aa7ac0a962c0a94a60a86268a76208a74a68a74a60a74a08a73208a76208a64a08a649b8a631b8a63158a619b8a61958a618f8a618d8a618c8a63200a51a60a53200a41a60a462c0a26260a262c0a11a60a162c0a01a60a07ac09f7ac09e62609d4a609d1a609d02009d62609c4a609c32009c1a609c7ac09b62c09b7ac09a62c09a7ac0997ac0987a609862609832c0983260987ac09762c09732c0971a60977ac09662c09632c0961a609662c0956260947ac09362c09362609262c0916260916260904a088f4a008f49b08f32708f32088f32008f19b08f01b08f01a08f62608e4a608e4a088d4a008d49b08d32708d32088d32008d19b08d19a08d01b08d92c08c7ac08c4a608c4a008c7ac08b62c08b62688a62608a62108a4a688a4a608a7ac08962c08932c0896268886260886210884a68884a608862688762608762108749a88762c0866260866200864ac0864a60861ac0861a60866268856260856208856200854a68854a08854a008549a88531a8851a68851a08851a008518d0856260834ac08162687f62087f32687f32087f19507f32607e62687d32687d1a107d1a007d32607c1ac07c62687b32687b1a107b1a007b1a007a4a00784a60774a007762687662687532687532607532c07432607492c0737ac0734a68724a087249a8721a68721a087219a8724a087149a8713158711a087119a87119587118f87118d8713260701a60700200704a006f32606f1a606f62606d62c06c62c06b32606b32006a62c0693260691ac0691a006962c06832c0683260681ac0681a00687a606531a0651a006501a0657a606431a0641a006401a06492c0627ac0624a60624a006292c0614a60611a006192c0604a60601a006092c05f7ac05f19a05f7a605c92c05a7ac05a4a605a4a005a18e05a00e05a92c0584a605832c05892c0576260574a605732c05762105662005649f05632085631a85619505619405601505601405662105562005549f05532085531a8551950551940550150550140557a60546260541a005419405401a0540140546250534a68534a085331b05318e85392c0527ac05232605232005231a0527a70516270516260514a68514a085149a85132005131a05118e8510150507ac04f00c04f01204c7ac04b6218494a184949b84932184931b8493158491a184919b84919584918f84918d84900f8491ac0487ac0471ac04762684662604662104649a84602604632c04502c0451a60446250434a68434a084331b04318e8430200431ac04262c0417ac04062c0407ac03f7a603f62c03f62603f62703d4a083d49a83d19a03d02703d02083d02003d01a83d4a603c4a083b49a83b19a03b02703b02083b02003b01a83b4a603a4a003a6268396208394a68394a60394a08394a003962c0381a60386268376208374a68374a60374a083732083702003762c0361a603602c0366268356208354a68354a60354a083502003562c03462603402c03402603462c0336260336200334ac0334a60331ac0331a60330200331a003202c0320260320200324a68314a083149a8311a68311a083119a83101a03192c0307ac03032603032003031a03001a03001502f7a682e7a602e62602e62082d4a182c49a82c32182c31582c02182c02102c01a82c00f82c62082b4a002b92c02a7ac02a4a602a4a002a7ac02962c0290120294a60287a68276268273128276208264a082649b82631b82631582619b82619582618f82618d82618c8267a68256268256260250268250260257ac0247a602462c02432c02432602402c0240260246268236260236208236200234a68234a60234a082349a82331a8231a68231a60231a082318d0236268226208223268223208220268220260220208220200224a082149a8213158211a082119a82119582118f82118d82162c0201ac0201a002002c02002602092c01f7ac01f4a601f4a001f02601f02001f01a01f7a701e7a601e62701e4a681e4a081e49a81e32001e31a01e18e81e62c01d02c01d02001d62c01c19501c7ac81b7ac01b62c01b19501b7b201a7ac01a63201a62c01a19201a6268196278184a78184a081849b81831b0181a78181a70181a08181a001819b81819581819501801b01801a0186268174a60176278164a78164a081649b81631b01631a0161a78161a70161a08161a001619b81619581619501601b0164ac0154a6015ab20149320144ac0144a60146268136218134a181349b81332181331b81331581318f81362c8126268126208124ac8124ac0124a68124a60124a08126268116208114a68114a08114a001149b81131b81131581118f8117ac81062c81062c01032701032601062680f62180f4a680f4a600f4a180f49b80f32180f31b80f31580f1a100f7ac80e62c80e62c00e32700e32600e1ac80e1ac00e62680d62180d4a680d4a600d4a180d49b80d32180d31b80d31580d1a100d1a000d63200c62c00c33200c32600c1b200c1ac00c7b200b7ac00b63200b62c00b4b200b4ac00b33200b32600b1b200b1ac00b62c80a62c00a62680a62600a62100a4ac80a4ac00a4a680a4a600a49a80a32c80a32c00a32680a32600a1ac00a1a100a1a000a62c8096268094ac8094a68093210093200091ac8091ac0091a68091a60091a10094a68084a080849b80832680832080831b80831580819b00819a00863200762c0074b20074a600733200732c0073200071b20071ac007ab20069320064ac0064a600632c0063200061ac0061a600619a00692d00592c0057ad0057ac00562b0054ac8054a68054a080532600532000531b0051a600519b00519a0056268046218044a180449b80432180431b8043158041a600402180401b80401b00401980401580401500400f80462c8036268036208034ac8034ac0034a68034a60034a08031a000302c80302c00302680302600302080301b00301a80301a0030150036268026208024a68024a60024a080249b80231b80231580202680202600202080201b80201b00201a80201a00201980201580201500200f80262c8016268016218014ac8014ac0014a68014a60014a180149b80132c0013210013200011ac8011ac0011a68011a60011a180119b80119b00119a80119a00119980119580119500102600102100102000107f800 i
def p39_51States := dagTrace p39_51Mask p39_51Stock 9 p39_51Data
def p39_51MoveCert : List (DagMoveRecord 256) := []
def p39_51Moves := dagMoves p39_51MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51Autos : DagMovesOK p39_51Mask p39_51Goal 256 p39_51Moves := dagMovesOfCheck (by decide +kernel)
def p39_51Sample : DagSample := (0x440000800140505830021f11840161008830221f0081c14000501c02100881c440511078081f02040080708840141e06814161e0683002050687c0c071187822051187c0c00020140c0c0684008000681c0c1e110404605,39)
def p39_51Tags := dagTraceTags p39_51Mask 39 (dagTagBases p39_51Stock 0x20020489020c10a00088235281904689085895408818a54082e10a201880150808047011024591 0x1784121c034067d002492120170140000001144840300140603082a90a0c8c0288a22424704090 39) 9 p39_51Data
def p39_51Check := dagCheckNode p39_51Mask p39_51Goal none (dagKnownCloses p39_51Goal p39_51Cuts) 1619 p39_51States p39_51Moves p39_51Links p39_51Sample p39_51Tags
def p39_51RootAt (token : Nat) : Bool :=
  let s := rootState p39_51Stock 9 token
  !dagAllowedRoot p39_51Witnesses s.2.1 || dagLocal p39_51Mask p39_51Goal none (dagKnownCloses p39_51Goal p39_51Cuts) s ||
  dagRef 1619 p39_51States p39_51Moves p39_51Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51RootAll_0 : treeBlock 0 64 p39_51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51RootAll_64 : treeBlock 64 64 p39_51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51RootAll_128 : treeBlock 128 64 p39_51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51RootAll_192 : treeBlock 192 64 p39_51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51RootAll_m1_0 : treeBlock 0 128 p39_51RootAt = true := @treeBlock_merge 0 64 64 p39_51RootAt p39_51RootAll_0 p39_51RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51RootAll_m1_128 : treeBlock 128 128 p39_51RootAt = true := @treeBlock_merge 128 64 64 p39_51RootAt p39_51RootAll_128 p39_51RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51RootAll_m2_0 : treeBlock 0 256 p39_51RootAt = true := @treeBlock_merge 0 128 128 p39_51RootAt p39_51RootAll_m1_0 p39_51RootAll_m1_128
theorem p39_51RootAll : treeBlock 0 256 p39_51RootAt = true := p39_51RootAll_m2_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_0 : treeBlock 0 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_16 : treeBlock 16 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_32 : treeBlock 32 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_48 : treeBlock 48 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_64 : treeBlock 64 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_80 : treeBlock 80 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_96 : treeBlock 96 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_112 : treeBlock 112 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_128 : treeBlock 128 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_144 : treeBlock 144 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_160 : treeBlock 160 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_176 : treeBlock 176 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_192 : treeBlock 192 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_208 : treeBlock 208 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_224 : treeBlock 224 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_240 : treeBlock 240 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_256 : treeBlock 256 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_272 : treeBlock 272 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_288 : treeBlock 288 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_304 : treeBlock 304 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_320 : treeBlock 320 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_336 : treeBlock 336 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_352 : treeBlock 352 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_368 : treeBlock 368 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_384 : treeBlock 384 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_400 : treeBlock 400 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_416 : treeBlock 416 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_432 : treeBlock 432 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_448 : treeBlock 448 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_464 : treeBlock 464 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_480 : treeBlock 480 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_496 : treeBlock 496 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_512 : treeBlock 512 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_528 : treeBlock 528 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_544 : treeBlock 544 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_560 : treeBlock 560 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_576 : treeBlock 576 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_592 : treeBlock 592 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_608 : treeBlock 608 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_624 : treeBlock 624 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_640 : treeBlock 640 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_656 : treeBlock 656 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_672 : treeBlock 672 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_688 : treeBlock 688 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_704 : treeBlock 704 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_720 : treeBlock 720 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_736 : treeBlock 736 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_752 : treeBlock 752 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_768 : treeBlock 768 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_784 : treeBlock 784 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_800 : treeBlock 800 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_816 : treeBlock 816 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_832 : treeBlock 832 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_848 : treeBlock 848 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_864 : treeBlock 864 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_880 : treeBlock 880 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_896 : treeBlock 896 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_912 : treeBlock 912 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_928 : treeBlock 928 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_944 : treeBlock 944 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_960 : treeBlock 960 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_976 : treeBlock 976 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_992 : treeBlock 992 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_1008 : treeBlock 1008 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_1024 : treeBlock 1024 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_1040 : treeBlock 1040 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_1056 : treeBlock 1056 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_1072 : treeBlock 1072 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_1088 : treeBlock 1088 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_1104 : treeBlock 1104 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_1120 : treeBlock 1120 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_1136 : treeBlock 1136 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_1152 : treeBlock 1152 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_1168 : treeBlock 1168 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_1184 : treeBlock 1184 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_1200 : treeBlock 1200 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_1216 : treeBlock 1216 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_1232 : treeBlock 1232 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_1248 : treeBlock 1248 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_1264 : treeBlock 1264 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_1280 : treeBlock 1280 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_1296 : treeBlock 1296 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_1312 : treeBlock 1312 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_1328 : treeBlock 1328 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_1344 : treeBlock 1344 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_1360 : treeBlock 1360 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_1376 : treeBlock 1376 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_1392 : treeBlock 1392 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_1408 : treeBlock 1408 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_1424 : treeBlock 1424 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_1440 : treeBlock 1440 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_1456 : treeBlock 1456 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_1472 : treeBlock 1472 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_1488 : treeBlock 1488 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_1504 : treeBlock 1504 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_1520 : treeBlock 1520 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_1536 : treeBlock 1536 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_1552 : treeBlock 1552 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_1568 : treeBlock 1568 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_1584 : treeBlock 1584 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_1600 : treeBlock 1600 16 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_1616 : treeBlock 1616 3 p39_51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_0 : treeBlock 0 32 p39_51Check = true := @treeBlock_merge 0 16 16 p39_51Check p39_51NodeAll_0 p39_51NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_32 : treeBlock 32 32 p39_51Check = true := @treeBlock_merge 32 16 16 p39_51Check p39_51NodeAll_32 p39_51NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_64 : treeBlock 64 32 p39_51Check = true := @treeBlock_merge 64 16 16 p39_51Check p39_51NodeAll_64 p39_51NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_96 : treeBlock 96 32 p39_51Check = true := @treeBlock_merge 96 16 16 p39_51Check p39_51NodeAll_96 p39_51NodeAll_112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_128 : treeBlock 128 32 p39_51Check = true := @treeBlock_merge 128 16 16 p39_51Check p39_51NodeAll_128 p39_51NodeAll_144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_160 : treeBlock 160 32 p39_51Check = true := @treeBlock_merge 160 16 16 p39_51Check p39_51NodeAll_160 p39_51NodeAll_176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_192 : treeBlock 192 32 p39_51Check = true := @treeBlock_merge 192 16 16 p39_51Check p39_51NodeAll_192 p39_51NodeAll_208
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_224 : treeBlock 224 32 p39_51Check = true := @treeBlock_merge 224 16 16 p39_51Check p39_51NodeAll_224 p39_51NodeAll_240
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_256 : treeBlock 256 32 p39_51Check = true := @treeBlock_merge 256 16 16 p39_51Check p39_51NodeAll_256 p39_51NodeAll_272
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_288 : treeBlock 288 32 p39_51Check = true := @treeBlock_merge 288 16 16 p39_51Check p39_51NodeAll_288 p39_51NodeAll_304
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_320 : treeBlock 320 32 p39_51Check = true := @treeBlock_merge 320 16 16 p39_51Check p39_51NodeAll_320 p39_51NodeAll_336
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_352 : treeBlock 352 32 p39_51Check = true := @treeBlock_merge 352 16 16 p39_51Check p39_51NodeAll_352 p39_51NodeAll_368
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_384 : treeBlock 384 32 p39_51Check = true := @treeBlock_merge 384 16 16 p39_51Check p39_51NodeAll_384 p39_51NodeAll_400
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_416 : treeBlock 416 32 p39_51Check = true := @treeBlock_merge 416 16 16 p39_51Check p39_51NodeAll_416 p39_51NodeAll_432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_448 : treeBlock 448 32 p39_51Check = true := @treeBlock_merge 448 16 16 p39_51Check p39_51NodeAll_448 p39_51NodeAll_464
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_480 : treeBlock 480 32 p39_51Check = true := @treeBlock_merge 480 16 16 p39_51Check p39_51NodeAll_480 p39_51NodeAll_496
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_512 : treeBlock 512 32 p39_51Check = true := @treeBlock_merge 512 16 16 p39_51Check p39_51NodeAll_512 p39_51NodeAll_528
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_544 : treeBlock 544 32 p39_51Check = true := @treeBlock_merge 544 16 16 p39_51Check p39_51NodeAll_544 p39_51NodeAll_560
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_576 : treeBlock 576 32 p39_51Check = true := @treeBlock_merge 576 16 16 p39_51Check p39_51NodeAll_576 p39_51NodeAll_592
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_608 : treeBlock 608 32 p39_51Check = true := @treeBlock_merge 608 16 16 p39_51Check p39_51NodeAll_608 p39_51NodeAll_624
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_640 : treeBlock 640 32 p39_51Check = true := @treeBlock_merge 640 16 16 p39_51Check p39_51NodeAll_640 p39_51NodeAll_656
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_672 : treeBlock 672 32 p39_51Check = true := @treeBlock_merge 672 16 16 p39_51Check p39_51NodeAll_672 p39_51NodeAll_688
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_704 : treeBlock 704 32 p39_51Check = true := @treeBlock_merge 704 16 16 p39_51Check p39_51NodeAll_704 p39_51NodeAll_720
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_736 : treeBlock 736 32 p39_51Check = true := @treeBlock_merge 736 16 16 p39_51Check p39_51NodeAll_736 p39_51NodeAll_752
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_768 : treeBlock 768 32 p39_51Check = true := @treeBlock_merge 768 16 16 p39_51Check p39_51NodeAll_768 p39_51NodeAll_784
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_800 : treeBlock 800 32 p39_51Check = true := @treeBlock_merge 800 16 16 p39_51Check p39_51NodeAll_800 p39_51NodeAll_816
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_832 : treeBlock 832 32 p39_51Check = true := @treeBlock_merge 832 16 16 p39_51Check p39_51NodeAll_832 p39_51NodeAll_848
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_864 : treeBlock 864 32 p39_51Check = true := @treeBlock_merge 864 16 16 p39_51Check p39_51NodeAll_864 p39_51NodeAll_880
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_896 : treeBlock 896 32 p39_51Check = true := @treeBlock_merge 896 16 16 p39_51Check p39_51NodeAll_896 p39_51NodeAll_912
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_928 : treeBlock 928 32 p39_51Check = true := @treeBlock_merge 928 16 16 p39_51Check p39_51NodeAll_928 p39_51NodeAll_944
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_960 : treeBlock 960 32 p39_51Check = true := @treeBlock_merge 960 16 16 p39_51Check p39_51NodeAll_960 p39_51NodeAll_976
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_992 : treeBlock 992 32 p39_51Check = true := @treeBlock_merge 992 16 16 p39_51Check p39_51NodeAll_992 p39_51NodeAll_1008
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_1024 : treeBlock 1024 32 p39_51Check = true := @treeBlock_merge 1024 16 16 p39_51Check p39_51NodeAll_1024 p39_51NodeAll_1040
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_1056 : treeBlock 1056 32 p39_51Check = true := @treeBlock_merge 1056 16 16 p39_51Check p39_51NodeAll_1056 p39_51NodeAll_1072
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_1088 : treeBlock 1088 32 p39_51Check = true := @treeBlock_merge 1088 16 16 p39_51Check p39_51NodeAll_1088 p39_51NodeAll_1104
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_1120 : treeBlock 1120 32 p39_51Check = true := @treeBlock_merge 1120 16 16 p39_51Check p39_51NodeAll_1120 p39_51NodeAll_1136
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_1152 : treeBlock 1152 32 p39_51Check = true := @treeBlock_merge 1152 16 16 p39_51Check p39_51NodeAll_1152 p39_51NodeAll_1168
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_1184 : treeBlock 1184 32 p39_51Check = true := @treeBlock_merge 1184 16 16 p39_51Check p39_51NodeAll_1184 p39_51NodeAll_1200
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_1216 : treeBlock 1216 32 p39_51Check = true := @treeBlock_merge 1216 16 16 p39_51Check p39_51NodeAll_1216 p39_51NodeAll_1232
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_1248 : treeBlock 1248 32 p39_51Check = true := @treeBlock_merge 1248 16 16 p39_51Check p39_51NodeAll_1248 p39_51NodeAll_1264
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_1280 : treeBlock 1280 32 p39_51Check = true := @treeBlock_merge 1280 16 16 p39_51Check p39_51NodeAll_1280 p39_51NodeAll_1296
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_1312 : treeBlock 1312 32 p39_51Check = true := @treeBlock_merge 1312 16 16 p39_51Check p39_51NodeAll_1312 p39_51NodeAll_1328
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_1344 : treeBlock 1344 32 p39_51Check = true := @treeBlock_merge 1344 16 16 p39_51Check p39_51NodeAll_1344 p39_51NodeAll_1360
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_1376 : treeBlock 1376 32 p39_51Check = true := @treeBlock_merge 1376 16 16 p39_51Check p39_51NodeAll_1376 p39_51NodeAll_1392
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_1408 : treeBlock 1408 32 p39_51Check = true := @treeBlock_merge 1408 16 16 p39_51Check p39_51NodeAll_1408 p39_51NodeAll_1424
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_1440 : treeBlock 1440 32 p39_51Check = true := @treeBlock_merge 1440 16 16 p39_51Check p39_51NodeAll_1440 p39_51NodeAll_1456
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_1472 : treeBlock 1472 32 p39_51Check = true := @treeBlock_merge 1472 16 16 p39_51Check p39_51NodeAll_1472 p39_51NodeAll_1488
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_1504 : treeBlock 1504 32 p39_51Check = true := @treeBlock_merge 1504 16 16 p39_51Check p39_51NodeAll_1504 p39_51NodeAll_1520
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_1536 : treeBlock 1536 32 p39_51Check = true := @treeBlock_merge 1536 16 16 p39_51Check p39_51NodeAll_1536 p39_51NodeAll_1552
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_1568 : treeBlock 1568 32 p39_51Check = true := @treeBlock_merge 1568 16 16 p39_51Check p39_51NodeAll_1568 p39_51NodeAll_1584
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m1_1600 : treeBlock 1600 19 p39_51Check = true := @treeBlock_merge 1600 16 3 p39_51Check p39_51NodeAll_1600 p39_51NodeAll_1616
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m2_0 : treeBlock 0 64 p39_51Check = true := @treeBlock_merge 0 32 32 p39_51Check p39_51NodeAll_m1_0 p39_51NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m2_64 : treeBlock 64 64 p39_51Check = true := @treeBlock_merge 64 32 32 p39_51Check p39_51NodeAll_m1_64 p39_51NodeAll_m1_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m2_128 : treeBlock 128 64 p39_51Check = true := @treeBlock_merge 128 32 32 p39_51Check p39_51NodeAll_m1_128 p39_51NodeAll_m1_160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m2_192 : treeBlock 192 64 p39_51Check = true := @treeBlock_merge 192 32 32 p39_51Check p39_51NodeAll_m1_192 p39_51NodeAll_m1_224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m2_256 : treeBlock 256 64 p39_51Check = true := @treeBlock_merge 256 32 32 p39_51Check p39_51NodeAll_m1_256 p39_51NodeAll_m1_288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m2_320 : treeBlock 320 64 p39_51Check = true := @treeBlock_merge 320 32 32 p39_51Check p39_51NodeAll_m1_320 p39_51NodeAll_m1_352
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m2_384 : treeBlock 384 64 p39_51Check = true := @treeBlock_merge 384 32 32 p39_51Check p39_51NodeAll_m1_384 p39_51NodeAll_m1_416
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m2_448 : treeBlock 448 64 p39_51Check = true := @treeBlock_merge 448 32 32 p39_51Check p39_51NodeAll_m1_448 p39_51NodeAll_m1_480
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m2_512 : treeBlock 512 64 p39_51Check = true := @treeBlock_merge 512 32 32 p39_51Check p39_51NodeAll_m1_512 p39_51NodeAll_m1_544
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m2_576 : treeBlock 576 64 p39_51Check = true := @treeBlock_merge 576 32 32 p39_51Check p39_51NodeAll_m1_576 p39_51NodeAll_m1_608
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m2_640 : treeBlock 640 64 p39_51Check = true := @treeBlock_merge 640 32 32 p39_51Check p39_51NodeAll_m1_640 p39_51NodeAll_m1_672
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m2_704 : treeBlock 704 64 p39_51Check = true := @treeBlock_merge 704 32 32 p39_51Check p39_51NodeAll_m1_704 p39_51NodeAll_m1_736
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m2_768 : treeBlock 768 64 p39_51Check = true := @treeBlock_merge 768 32 32 p39_51Check p39_51NodeAll_m1_768 p39_51NodeAll_m1_800
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m2_832 : treeBlock 832 64 p39_51Check = true := @treeBlock_merge 832 32 32 p39_51Check p39_51NodeAll_m1_832 p39_51NodeAll_m1_864
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m2_896 : treeBlock 896 64 p39_51Check = true := @treeBlock_merge 896 32 32 p39_51Check p39_51NodeAll_m1_896 p39_51NodeAll_m1_928
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m2_960 : treeBlock 960 64 p39_51Check = true := @treeBlock_merge 960 32 32 p39_51Check p39_51NodeAll_m1_960 p39_51NodeAll_m1_992
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m2_1024 : treeBlock 1024 64 p39_51Check = true := @treeBlock_merge 1024 32 32 p39_51Check p39_51NodeAll_m1_1024 p39_51NodeAll_m1_1056
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m2_1088 : treeBlock 1088 64 p39_51Check = true := @treeBlock_merge 1088 32 32 p39_51Check p39_51NodeAll_m1_1088 p39_51NodeAll_m1_1120
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m2_1152 : treeBlock 1152 64 p39_51Check = true := @treeBlock_merge 1152 32 32 p39_51Check p39_51NodeAll_m1_1152 p39_51NodeAll_m1_1184
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m2_1216 : treeBlock 1216 64 p39_51Check = true := @treeBlock_merge 1216 32 32 p39_51Check p39_51NodeAll_m1_1216 p39_51NodeAll_m1_1248
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m2_1280 : treeBlock 1280 64 p39_51Check = true := @treeBlock_merge 1280 32 32 p39_51Check p39_51NodeAll_m1_1280 p39_51NodeAll_m1_1312
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m2_1344 : treeBlock 1344 64 p39_51Check = true := @treeBlock_merge 1344 32 32 p39_51Check p39_51NodeAll_m1_1344 p39_51NodeAll_m1_1376
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m2_1408 : treeBlock 1408 64 p39_51Check = true := @treeBlock_merge 1408 32 32 p39_51Check p39_51NodeAll_m1_1408 p39_51NodeAll_m1_1440
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m2_1472 : treeBlock 1472 64 p39_51Check = true := @treeBlock_merge 1472 32 32 p39_51Check p39_51NodeAll_m1_1472 p39_51NodeAll_m1_1504
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m2_1536 : treeBlock 1536 64 p39_51Check = true := @treeBlock_merge 1536 32 32 p39_51Check p39_51NodeAll_m1_1536 p39_51NodeAll_m1_1568
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m3_0 : treeBlock 0 128 p39_51Check = true := @treeBlock_merge 0 64 64 p39_51Check p39_51NodeAll_m2_0 p39_51NodeAll_m2_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m3_128 : treeBlock 128 128 p39_51Check = true := @treeBlock_merge 128 64 64 p39_51Check p39_51NodeAll_m2_128 p39_51NodeAll_m2_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m3_256 : treeBlock 256 128 p39_51Check = true := @treeBlock_merge 256 64 64 p39_51Check p39_51NodeAll_m2_256 p39_51NodeAll_m2_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m3_384 : treeBlock 384 128 p39_51Check = true := @treeBlock_merge 384 64 64 p39_51Check p39_51NodeAll_m2_384 p39_51NodeAll_m2_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m3_512 : treeBlock 512 128 p39_51Check = true := @treeBlock_merge 512 64 64 p39_51Check p39_51NodeAll_m2_512 p39_51NodeAll_m2_576
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m3_640 : treeBlock 640 128 p39_51Check = true := @treeBlock_merge 640 64 64 p39_51Check p39_51NodeAll_m2_640 p39_51NodeAll_m2_704
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m3_768 : treeBlock 768 128 p39_51Check = true := @treeBlock_merge 768 64 64 p39_51Check p39_51NodeAll_m2_768 p39_51NodeAll_m2_832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m3_896 : treeBlock 896 128 p39_51Check = true := @treeBlock_merge 896 64 64 p39_51Check p39_51NodeAll_m2_896 p39_51NodeAll_m2_960
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m3_1024 : treeBlock 1024 128 p39_51Check = true := @treeBlock_merge 1024 64 64 p39_51Check p39_51NodeAll_m2_1024 p39_51NodeAll_m2_1088
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m3_1152 : treeBlock 1152 128 p39_51Check = true := @treeBlock_merge 1152 64 64 p39_51Check p39_51NodeAll_m2_1152 p39_51NodeAll_m2_1216
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m3_1280 : treeBlock 1280 128 p39_51Check = true := @treeBlock_merge 1280 64 64 p39_51Check p39_51NodeAll_m2_1280 p39_51NodeAll_m2_1344
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m3_1408 : treeBlock 1408 128 p39_51Check = true := @treeBlock_merge 1408 64 64 p39_51Check p39_51NodeAll_m2_1408 p39_51NodeAll_m2_1472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m3_1536 : treeBlock 1536 83 p39_51Check = true := @treeBlock_merge 1536 64 19 p39_51Check p39_51NodeAll_m2_1536 p39_51NodeAll_m1_1600
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m4_0 : treeBlock 0 256 p39_51Check = true := @treeBlock_merge 0 128 128 p39_51Check p39_51NodeAll_m3_0 p39_51NodeAll_m3_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m4_256 : treeBlock 256 256 p39_51Check = true := @treeBlock_merge 256 128 128 p39_51Check p39_51NodeAll_m3_256 p39_51NodeAll_m3_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m4_512 : treeBlock 512 256 p39_51Check = true := @treeBlock_merge 512 128 128 p39_51Check p39_51NodeAll_m3_512 p39_51NodeAll_m3_640
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m4_768 : treeBlock 768 256 p39_51Check = true := @treeBlock_merge 768 128 128 p39_51Check p39_51NodeAll_m3_768 p39_51NodeAll_m3_896
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m4_1024 : treeBlock 1024 256 p39_51Check = true := @treeBlock_merge 1024 128 128 p39_51Check p39_51NodeAll_m3_1024 p39_51NodeAll_m3_1152
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m4_1280 : treeBlock 1280 256 p39_51Check = true := @treeBlock_merge 1280 128 128 p39_51Check p39_51NodeAll_m3_1280 p39_51NodeAll_m3_1408
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m5_0 : treeBlock 0 512 p39_51Check = true := @treeBlock_merge 0 256 256 p39_51Check p39_51NodeAll_m4_0 p39_51NodeAll_m4_256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m5_512 : treeBlock 512 512 p39_51Check = true := @treeBlock_merge 512 256 256 p39_51Check p39_51NodeAll_m4_512 p39_51NodeAll_m4_768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m5_1024 : treeBlock 1024 512 p39_51Check = true := @treeBlock_merge 1024 256 256 p39_51Check p39_51NodeAll_m4_1024 p39_51NodeAll_m4_1280
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m6_0 : treeBlock 0 1024 p39_51Check = true := @treeBlock_merge 0 512 512 p39_51Check p39_51NodeAll_m5_0 p39_51NodeAll_m5_512
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m6_1024 : treeBlock 1024 595 p39_51Check = true := @treeBlock_merge 1024 512 83 p39_51Check p39_51NodeAll_m5_1024 p39_51NodeAll_m3_1536
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51NodeAll_m7_0 : treeBlock 0 1619 p39_51Check = true := @treeBlock_merge 0 1024 595 p39_51Check p39_51NodeAll_m6_0 p39_51NodeAll_m6_1024
theorem p39_51NodeAll : treeBlock 0 1619 p39_51Check = true := p39_51NodeAll_m7_0
theorem p39_51Roots : dagCheckRoots p39_51Mask p39_51Goal none (dagKnownCloses p39_51Goal p39_51Cuts) p39_51Witnesses (dagRef 1619 p39_51States p39_51Moves p39_51Links 0) p39_51Stock 9 = true := p39_51RootAll
theorem p39_51Known : Known p39_51Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p7_49Lower) p7_35Lower) p7_19Lower) p38_49Lower) p35_49Lower) p7_51Lower) p39_35Lower) p39_19Lower) p35_35Lower) p38_19Lower) p39_49Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_51Lower : Lower p39_51Mask p39_51Stock p39_51Goal 10 := by
  apply lowerDag _ _ _ _ p39_51Autos _ _ _ p39_51Known _ p39_51Roots p39_51NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p39_51Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p47_51Mask : Word := 0xcc0cf3cf3
abbrev p47_51Goal : Word := targetWord &&& p47_51Mask
def p47_51Stock := projectDAGStock p47_51Mask sBase [0, 1, 2, 3, 5, 6, 7, 10, 11]
def p47_51Fact : Bound := (p47_51Mask,p47_51Stock,11,p47_51Goal)
def p47_51Witnesses := unpackWitnesses p47_51Stock []
def p47_51Cuts : List Bound := [p39_51Fact]
def p47_51Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p47_51Data : Forest := fun _ => (0,0)
def p47_51States := dagTrace p47_51Mask p47_51Stock 10 p47_51Data
def p47_51MoveCert : List (DagMoveRecord 256) := []
def p47_51Moves := dagMoves p47_51MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_51Autos : DagMovesOK p47_51Mask p47_51Goal 256 p47_51Moves := dagMovesOfCheck (by decide +kernel)
def p47_51Sample : DagSample := (0,0)
def p47_51Tags : Nat → List DagSignals := fun _ => []
def p47_51Check := dagCheckNode p47_51Mask p47_51Goal none (dagKnownCloses p47_51Goal p47_51Cuts) 0 p47_51States p47_51Moves p47_51Links p47_51Sample p47_51Tags
def p47_51RootAt (token : Nat) : Bool :=
  let s := rootState p47_51Stock 10 token
  !dagAllowedRoot p47_51Witnesses s.2.1 || dagLocal p47_51Mask p47_51Goal none (dagKnownCloses p47_51Goal p47_51Cuts) s ||
  dagRef 0 p47_51States p47_51Moves p47_51Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_51RootAll_0 : treeBlock 0 64 p47_51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_51RootAll_64 : treeBlock 64 64 p47_51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_51RootAll_128 : treeBlock 128 64 p47_51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_51RootAll_192 : treeBlock 192 64 p47_51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_51RootAll_256 : treeBlock 256 64 p47_51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_51RootAll_320 : treeBlock 320 64 p47_51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_51RootAll_384 : treeBlock 384 64 p47_51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_51RootAll_448 : treeBlock 448 64 p47_51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_51RootAll_m1_0 : treeBlock 0 128 p47_51RootAt = true := @treeBlock_merge 0 64 64 p47_51RootAt p47_51RootAll_0 p47_51RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_51RootAll_m1_128 : treeBlock 128 128 p47_51RootAt = true := @treeBlock_merge 128 64 64 p47_51RootAt p47_51RootAll_128 p47_51RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_51RootAll_m1_256 : treeBlock 256 128 p47_51RootAt = true := @treeBlock_merge 256 64 64 p47_51RootAt p47_51RootAll_256 p47_51RootAll_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_51RootAll_m1_384 : treeBlock 384 128 p47_51RootAt = true := @treeBlock_merge 384 64 64 p47_51RootAt p47_51RootAll_384 p47_51RootAll_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_51RootAll_m2_0 : treeBlock 0 256 p47_51RootAt = true := @treeBlock_merge 0 128 128 p47_51RootAt p47_51RootAll_m1_0 p47_51RootAll_m1_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_51RootAll_m2_256 : treeBlock 256 256 p47_51RootAt = true := @treeBlock_merge 256 128 128 p47_51RootAt p47_51RootAll_m1_256 p47_51RootAll_m1_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_51RootAll_m3_0 : treeBlock 0 512 p47_51RootAt = true := @treeBlock_merge 0 256 256 p47_51RootAt p47_51RootAll_m2_0 p47_51RootAll_m2_256
theorem p47_51RootAll : treeBlock 0 512 p47_51RootAt = true := p47_51RootAll_m3_0
theorem p47_51NodeAll : treeBlock 0 0 p47_51Check = true := rfl
theorem p47_51Roots : dagCheckRoots p47_51Mask p47_51Goal none (dagKnownCloses p47_51Goal p47_51Cuts) p47_51Witnesses (dagRef 0 p47_51States p47_51Moves p47_51Links 0) p47_51Stock 10 = true := p47_51RootAll
theorem p47_51Known : Known p47_51Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p39_51Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_51Lower : Lower p47_51Mask p47_51Stock p47_51Goal 11 := by
  apply lowerDag _ _ _ _ p47_51Autos _ _ _ p47_51Known _ p47_51Roots p47_51NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p47_51Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p63_51Mask : Word := 0xcf3cf3cf3
abbrev p63_51Goal : Word := targetWord &&& p63_51Mask
def p63_51Stock := projectDAGStock p63_51Mask sBase [0, 1, 2, 3, 4, 5, 6, 7, 10, 11]
def p63_51Fact : Bound := (p63_51Mask,p63_51Stock,12,p63_51Goal)
def p63_51Witnesses := unpackWitnesses p63_51Stock []
def p63_51Cuts : List Bound := [p47_51Fact]
def p63_51Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p63_51Data : Forest := fun _ => (0,0)
def p63_51States := dagTrace p63_51Mask p63_51Stock 11 p63_51Data
def p63_51MoveCert : List (DagMoveRecord 256) := []
def p63_51Moves := dagMoves p63_51MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_51Autos : DagMovesOK p63_51Mask p63_51Goal 256 p63_51Moves := dagMovesOfCheck (by decide +kernel)
def p63_51Sample : DagSample := (0,0)
def p63_51Tags : Nat → List DagSignals := fun _ => []
def p63_51Check := dagCheckNode p63_51Mask p63_51Goal none (dagKnownCloses p63_51Goal p63_51Cuts) 0 p63_51States p63_51Moves p63_51Links p63_51Sample p63_51Tags
def p63_51RootAt (token : Nat) : Bool :=
  let s := rootState p63_51Stock 11 token
  !dagAllowedRoot p63_51Witnesses s.2.1 || dagLocal p63_51Mask p63_51Goal none (dagKnownCloses p63_51Goal p63_51Cuts) s ||
  dagRef 0 p63_51States p63_51Moves p63_51Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_51RootAll_0 : treeBlock 0 64 p63_51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_51RootAll_64 : treeBlock 64 64 p63_51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_51RootAll_128 : treeBlock 128 64 p63_51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_51RootAll_192 : treeBlock 192 64 p63_51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_51RootAll_256 : treeBlock 256 64 p63_51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_51RootAll_320 : treeBlock 320 64 p63_51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_51RootAll_384 : treeBlock 384 64 p63_51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_51RootAll_448 : treeBlock 448 64 p63_51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_51RootAll_512 : treeBlock 512 64 p63_51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_51RootAll_576 : treeBlock 576 64 p63_51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_51RootAll_640 : treeBlock 640 64 p63_51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_51RootAll_704 : treeBlock 704 64 p63_51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_51RootAll_768 : treeBlock 768 64 p63_51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_51RootAll_832 : treeBlock 832 64 p63_51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_51RootAll_896 : treeBlock 896 64 p63_51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_51RootAll_960 : treeBlock 960 64 p63_51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_51RootAll_m1_0 : treeBlock 0 128 p63_51RootAt = true := @treeBlock_merge 0 64 64 p63_51RootAt p63_51RootAll_0 p63_51RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_51RootAll_m1_128 : treeBlock 128 128 p63_51RootAt = true := @treeBlock_merge 128 64 64 p63_51RootAt p63_51RootAll_128 p63_51RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_51RootAll_m1_256 : treeBlock 256 128 p63_51RootAt = true := @treeBlock_merge 256 64 64 p63_51RootAt p63_51RootAll_256 p63_51RootAll_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_51RootAll_m1_384 : treeBlock 384 128 p63_51RootAt = true := @treeBlock_merge 384 64 64 p63_51RootAt p63_51RootAll_384 p63_51RootAll_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_51RootAll_m1_512 : treeBlock 512 128 p63_51RootAt = true := @treeBlock_merge 512 64 64 p63_51RootAt p63_51RootAll_512 p63_51RootAll_576
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_51RootAll_m1_640 : treeBlock 640 128 p63_51RootAt = true := @treeBlock_merge 640 64 64 p63_51RootAt p63_51RootAll_640 p63_51RootAll_704
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_51RootAll_m1_768 : treeBlock 768 128 p63_51RootAt = true := @treeBlock_merge 768 64 64 p63_51RootAt p63_51RootAll_768 p63_51RootAll_832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_51RootAll_m1_896 : treeBlock 896 128 p63_51RootAt = true := @treeBlock_merge 896 64 64 p63_51RootAt p63_51RootAll_896 p63_51RootAll_960
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_51RootAll_m2_0 : treeBlock 0 256 p63_51RootAt = true := @treeBlock_merge 0 128 128 p63_51RootAt p63_51RootAll_m1_0 p63_51RootAll_m1_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_51RootAll_m2_256 : treeBlock 256 256 p63_51RootAt = true := @treeBlock_merge 256 128 128 p63_51RootAt p63_51RootAll_m1_256 p63_51RootAll_m1_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_51RootAll_m2_512 : treeBlock 512 256 p63_51RootAt = true := @treeBlock_merge 512 128 128 p63_51RootAt p63_51RootAll_m1_512 p63_51RootAll_m1_640
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_51RootAll_m2_768 : treeBlock 768 256 p63_51RootAt = true := @treeBlock_merge 768 128 128 p63_51RootAt p63_51RootAll_m1_768 p63_51RootAll_m1_896
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_51RootAll_m3_0 : treeBlock 0 512 p63_51RootAt = true := @treeBlock_merge 0 256 256 p63_51RootAt p63_51RootAll_m2_0 p63_51RootAll_m2_256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_51RootAll_m3_512 : treeBlock 512 512 p63_51RootAt = true := @treeBlock_merge 512 256 256 p63_51RootAt p63_51RootAll_m2_512 p63_51RootAll_m2_768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_51RootAll_m4_0 : treeBlock 0 1024 p63_51RootAt = true := @treeBlock_merge 0 512 512 p63_51RootAt p63_51RootAll_m3_0 p63_51RootAll_m3_512
theorem p63_51RootAll : treeBlock 0 1024 p63_51RootAt = true := p63_51RootAll_m4_0
theorem p63_51NodeAll : treeBlock 0 0 p63_51Check = true := rfl
theorem p63_51Roots : dagCheckRoots p63_51Mask p63_51Goal none (dagKnownCloses p63_51Goal p63_51Cuts) p63_51Witnesses (dagRef 0 p63_51States p63_51Moves p63_51Links 0) p63_51Stock 11 = true := p63_51RootAll
theorem p63_51Known : Known p63_51Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p47_51Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_51Lower : Lower p63_51Mask p63_51Stock p63_51Goal 12 := by
  apply lowerDag _ _ _ _ p63_51Autos _ _ _ p63_51Known _ p63_51Roots p63_51NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p63_51Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p63_55Mask : Word := 0xdf7df7df7
abbrev p63_55Goal : Word := targetWord &&& p63_55Mask
def p63_55Stock := projectDAGStock p63_55Mask sBase [0, 1, 2, 3, 4, 5, 6, 7, 8, 10, 11]
def p63_55Fact : Bound := (p63_55Mask,p63_55Stock,13,p63_55Goal)
def p63_55Witnesses := unpackWitnesses p63_55Stock []
def p63_55Cuts : List Bound := [p63_51Fact]
def p63_55Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p63_55Data : Forest := fun _ => (0,0)
def p63_55States := dagTrace p63_55Mask p63_55Stock 12 p63_55Data
def p63_55MoveCert : List (DagMoveRecord 256) := []
def p63_55Moves := dagMoves p63_55MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55Autos : DagMovesOK p63_55Mask p63_55Goal 256 p63_55Moves := dagMovesOfCheck (by decide +kernel)
def p63_55Sample : DagSample := (0,0)
def p63_55Tags : Nat → List DagSignals := fun _ => []
def p63_55Check := dagCheckNode p63_55Mask p63_55Goal none (dagKnownCloses p63_55Goal p63_55Cuts) 0 p63_55States p63_55Moves p63_55Links p63_55Sample p63_55Tags
def p63_55RootAt (token : Nat) : Bool :=
  let s := rootState p63_55Stock 12 token
  !dagAllowedRoot p63_55Witnesses s.2.1 || dagLocal p63_55Mask p63_55Goal none (dagKnownCloses p63_55Goal p63_55Cuts) s ||
  dagRef 0 p63_55States p63_55Moves p63_55Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_0 : treeBlock 0 64 p63_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_64 : treeBlock 64 64 p63_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_128 : treeBlock 128 64 p63_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_192 : treeBlock 192 64 p63_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_256 : treeBlock 256 64 p63_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_320 : treeBlock 320 64 p63_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_384 : treeBlock 384 64 p63_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_448 : treeBlock 448 64 p63_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_512 : treeBlock 512 64 p63_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_576 : treeBlock 576 64 p63_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_640 : treeBlock 640 64 p63_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_704 : treeBlock 704 64 p63_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_768 : treeBlock 768 64 p63_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_832 : treeBlock 832 64 p63_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_896 : treeBlock 896 64 p63_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_960 : treeBlock 960 64 p63_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_1024 : treeBlock 1024 64 p63_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_1088 : treeBlock 1088 64 p63_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_1152 : treeBlock 1152 64 p63_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_1216 : treeBlock 1216 64 p63_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_1280 : treeBlock 1280 64 p63_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_1344 : treeBlock 1344 64 p63_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_1408 : treeBlock 1408 64 p63_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_1472 : treeBlock 1472 64 p63_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_1536 : treeBlock 1536 64 p63_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_1600 : treeBlock 1600 64 p63_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_1664 : treeBlock 1664 64 p63_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_1728 : treeBlock 1728 64 p63_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_1792 : treeBlock 1792 64 p63_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_1856 : treeBlock 1856 64 p63_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_1920 : treeBlock 1920 64 p63_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_1984 : treeBlock 1984 64 p63_55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_m1_0 : treeBlock 0 128 p63_55RootAt = true := @treeBlock_merge 0 64 64 p63_55RootAt p63_55RootAll_0 p63_55RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_m1_128 : treeBlock 128 128 p63_55RootAt = true := @treeBlock_merge 128 64 64 p63_55RootAt p63_55RootAll_128 p63_55RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_m1_256 : treeBlock 256 128 p63_55RootAt = true := @treeBlock_merge 256 64 64 p63_55RootAt p63_55RootAll_256 p63_55RootAll_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_m1_384 : treeBlock 384 128 p63_55RootAt = true := @treeBlock_merge 384 64 64 p63_55RootAt p63_55RootAll_384 p63_55RootAll_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_m1_512 : treeBlock 512 128 p63_55RootAt = true := @treeBlock_merge 512 64 64 p63_55RootAt p63_55RootAll_512 p63_55RootAll_576
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_m1_640 : treeBlock 640 128 p63_55RootAt = true := @treeBlock_merge 640 64 64 p63_55RootAt p63_55RootAll_640 p63_55RootAll_704
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_m1_768 : treeBlock 768 128 p63_55RootAt = true := @treeBlock_merge 768 64 64 p63_55RootAt p63_55RootAll_768 p63_55RootAll_832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_m1_896 : treeBlock 896 128 p63_55RootAt = true := @treeBlock_merge 896 64 64 p63_55RootAt p63_55RootAll_896 p63_55RootAll_960
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_m1_1024 : treeBlock 1024 128 p63_55RootAt = true := @treeBlock_merge 1024 64 64 p63_55RootAt p63_55RootAll_1024 p63_55RootAll_1088
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_m1_1152 : treeBlock 1152 128 p63_55RootAt = true := @treeBlock_merge 1152 64 64 p63_55RootAt p63_55RootAll_1152 p63_55RootAll_1216
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_m1_1280 : treeBlock 1280 128 p63_55RootAt = true := @treeBlock_merge 1280 64 64 p63_55RootAt p63_55RootAll_1280 p63_55RootAll_1344
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_m1_1408 : treeBlock 1408 128 p63_55RootAt = true := @treeBlock_merge 1408 64 64 p63_55RootAt p63_55RootAll_1408 p63_55RootAll_1472
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_m1_1536 : treeBlock 1536 128 p63_55RootAt = true := @treeBlock_merge 1536 64 64 p63_55RootAt p63_55RootAll_1536 p63_55RootAll_1600
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_m1_1664 : treeBlock 1664 128 p63_55RootAt = true := @treeBlock_merge 1664 64 64 p63_55RootAt p63_55RootAll_1664 p63_55RootAll_1728
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_m1_1792 : treeBlock 1792 128 p63_55RootAt = true := @treeBlock_merge 1792 64 64 p63_55RootAt p63_55RootAll_1792 p63_55RootAll_1856
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_m1_1920 : treeBlock 1920 128 p63_55RootAt = true := @treeBlock_merge 1920 64 64 p63_55RootAt p63_55RootAll_1920 p63_55RootAll_1984
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_m2_0 : treeBlock 0 256 p63_55RootAt = true := @treeBlock_merge 0 128 128 p63_55RootAt p63_55RootAll_m1_0 p63_55RootAll_m1_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_m2_256 : treeBlock 256 256 p63_55RootAt = true := @treeBlock_merge 256 128 128 p63_55RootAt p63_55RootAll_m1_256 p63_55RootAll_m1_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_m2_512 : treeBlock 512 256 p63_55RootAt = true := @treeBlock_merge 512 128 128 p63_55RootAt p63_55RootAll_m1_512 p63_55RootAll_m1_640
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_m2_768 : treeBlock 768 256 p63_55RootAt = true := @treeBlock_merge 768 128 128 p63_55RootAt p63_55RootAll_m1_768 p63_55RootAll_m1_896
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_m2_1024 : treeBlock 1024 256 p63_55RootAt = true := @treeBlock_merge 1024 128 128 p63_55RootAt p63_55RootAll_m1_1024 p63_55RootAll_m1_1152
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_m2_1280 : treeBlock 1280 256 p63_55RootAt = true := @treeBlock_merge 1280 128 128 p63_55RootAt p63_55RootAll_m1_1280 p63_55RootAll_m1_1408
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_m2_1536 : treeBlock 1536 256 p63_55RootAt = true := @treeBlock_merge 1536 128 128 p63_55RootAt p63_55RootAll_m1_1536 p63_55RootAll_m1_1664
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_m2_1792 : treeBlock 1792 256 p63_55RootAt = true := @treeBlock_merge 1792 128 128 p63_55RootAt p63_55RootAll_m1_1792 p63_55RootAll_m1_1920
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_m3_0 : treeBlock 0 512 p63_55RootAt = true := @treeBlock_merge 0 256 256 p63_55RootAt p63_55RootAll_m2_0 p63_55RootAll_m2_256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_m3_512 : treeBlock 512 512 p63_55RootAt = true := @treeBlock_merge 512 256 256 p63_55RootAt p63_55RootAll_m2_512 p63_55RootAll_m2_768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_m3_1024 : treeBlock 1024 512 p63_55RootAt = true := @treeBlock_merge 1024 256 256 p63_55RootAt p63_55RootAll_m2_1024 p63_55RootAll_m2_1280
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_m3_1536 : treeBlock 1536 512 p63_55RootAt = true := @treeBlock_merge 1536 256 256 p63_55RootAt p63_55RootAll_m2_1536 p63_55RootAll_m2_1792
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_m4_0 : treeBlock 0 1024 p63_55RootAt = true := @treeBlock_merge 0 512 512 p63_55RootAt p63_55RootAll_m3_0 p63_55RootAll_m3_512
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_m4_1024 : treeBlock 1024 1024 p63_55RootAt = true := @treeBlock_merge 1024 512 512 p63_55RootAt p63_55RootAll_m3_1024 p63_55RootAll_m3_1536
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55RootAll_m5_0 : treeBlock 0 2048 p63_55RootAt = true := @treeBlock_merge 0 1024 1024 p63_55RootAt p63_55RootAll_m4_0 p63_55RootAll_m4_1024
theorem p63_55RootAll : treeBlock 0 2048 p63_55RootAt = true := p63_55RootAll_m5_0
theorem p63_55NodeAll : treeBlock 0 0 p63_55Check = true := rfl
theorem p63_55Roots : dagCheckRoots p63_55Mask p63_55Goal none (dagKnownCloses p63_55Goal p63_55Cuts) p63_55Witnesses (dagRef 0 p63_55States p63_55Moves p63_55Links 0) p63_55Stock 12 = true := p63_55RootAll
theorem p63_55Known : Known p63_55Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p63_51Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_55Lower : Lower p63_55Mask p63_55Stock p63_55Goal 13 := by
  apply lowerDag _ _ _ _ p63_55Autos _ _ _ p63_55Known _ p63_55Roots p63_55NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p63_55Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def prootMask : Word := 0xfffffffff
abbrev prootGoal : Word := targetWord &&& prootMask
def prootStock := projectDAGStock prootMask sBase [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
def prootFact : Bound := (prootMask,prootStock,13,prootGoal)
def prootWitnesses := unpackWitnesses prootStock []
def prootCuts : List Bound := [p63_55Fact]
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
theorem prootKnown : Known prootCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p63_55Lower)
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

def exampleCircuit : Circuit := ⟨[⟨.or, [0, 4]⟩, ⟨.or, [0, 5]⟩, ⟨.or, [1, 3]⟩, ⟨.or, [2, 7]⟩, ⟨.or, [14, 6]⟩, ⟨.and, [12, 11]⟩, ⟨.or, [16, 5]⟩, ⟨.or, [8, 13]⟩, ⟨.and, [16, 19]⟩, ⟨.or, [17, 20]⟩, ⟨.or, [10, 18]⟩, ⟨.and, [15, 22]⟩, ⟨.or, [21, 23]⟩], 24⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exactLower (C : PEqualNP.CircuitLowerBounds.Circuit) (hf : PEqualNP.MetaComplexity.Monotone2 C)
    (hr : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 3759739297 (6 * i.val + j.val)) C) : 13 ≤ C.size := by
  let raw : List (BitVec 36) := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820]
  let target : BitVec 36 := 0xe01911a1
  have lower : Lower (fullMask 36) (raw.map BitVec.toNat) target.toNat 13 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) prootLower
  have hf2 : PEqualNP.MetaComplexity.FanInTwo C := by
    intro g hg
    have h := hf g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
    exact ⟨by tauto, h.2⟩
  exact promLower raw target 13 _ (by decide +kernel) (by decide +kernel) lower C hf2 hf hr

end PEqualNP.Outside.V_meta_124171__k13

open PEqualNP.Outside.V_meta_124171__k13 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124171__k13 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 13 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 3759739297 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 3759739297 (6 * i.val + j.val)) C →
  13 ≤ C.size) := by
  refine ⟨⟨exampleCircuit, ?_, ?_, ?_, ?_⟩, fun C hf _ hr => exactLower C hf hr⟩
  · simp [exampleCircuit, PEqualNP.MetaComplexity.Monotone2]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
