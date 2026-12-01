import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.V_meta_123844__k10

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
    ((w == mask ^^^ a) || (availableB mask bank b && (w == a &&& b || w == a ||| b)))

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
  (∃ a, AvailableWord mask bank a ∧ out = mask ^^^ a) ∨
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
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq⟩
  · exact Or.inl ⟨a, availableWeaken sub ha, rfl⟩
  · exact Or.inr ⟨a, b, availableWeaken sub ha, availableWeaken sub hb, eq⟩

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
    · rcases h.1 with ⟨a, ha, eq⟩ | ⟨a, b, ha, hb, eq | eq⟩
      · exact Or.inl ⟨f a, av supply ha, eq ▸ invert a⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inl (eq ▸ meet a b)⟩
      · exact Or.inr ⟨f a, f b, av supply ha, av supply hb, Or.inr (eq ▸ join a b)⟩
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
    (∃ (u : Nat) (U : Finset (Word)) (a : Word), t=u+1 ∧ S=insert a U ∧ properWord mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Word)) (a b : Word) (d : Bool), S=insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (binWord d a b) U))
theorem LiveWord.stop {target : Word} (hp : properWord mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Word} {k t : Nat} {U : Finset (Word)} {a : Word} (ha : properWord mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Word} {k t : Nat} {U : Finset (Word)} {a b : Word} {d : Bool}
    (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
    (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Word} {motive : ∀ (k t : Nat) (S : Finset (Word)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : properWord mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Word)} {a : Word} (ha : properWord mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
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

def wordRep (mask : Nat) (ws : List Word) (w : Word) : Prop :=
  w ∈ ws ∨ ¬properWord mask w

def wordWitness (mask : Nat) (ws : List Word) (w : Word) : Prop :=
  (∃ a ∈ ws, properWord mask a ∧ w = mask ^^^ a) ∨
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
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, h | h⟩
  · rcases classify ha with rfl | hma | ⟨hm, hp⟩
    · exact Or.inl (by simpa using cm)
    · exact Or.inl (by simpa [hma] using c0)
    · exact Or.inr (Or.inl ⟨a, hm, hp, rfl⟩)
  · subst out; exact (classifyBinary all false ha hb).imp id Or.inr
  · subst out; exact (classifyBinary all true ha hb).imp id Or.inr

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
    ((a = b ∧ op = 2 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4)) ∧
    childState mask (gateToken a b op keep) state = some child

theorem unaryProgress {mask fuel k t : Nat} {x target : Word} {U : Finset Word} {ws : List Word}
    {history : List (Word × Word × Word)}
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
  let child : RowState := (fuel - 1, insertWord (mask ^^^ x) rest, (mask ^^^ x, x, x) :: history)
  refine ⟨child, ⟨a, a, 2, keep, ha, Or.inl ⟨rfl, rfl, keepLt⟩, ?_⟩, ?_⟩
  · have eq := unaryChild (fuel := fuel) (history := history) ha (by omega) (by omega) keepLt hx p fn
    rw [keepBit] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup nd save x) (fun h => fn (keepSubset save x ws _ h)),
      k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord (mask ^^^ x) rest).toFinset
    rw [insertWordSet, keepSet nd he]
    exact tail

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

theorem gateOfAvailable {bank : List Word} {w : Word}
    (av : AvailableWord mask bank w) : GateWord mask bank w :=
  Or.inr ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩

theorem toNatAvailable (bank : List (BitVec rows)) (i : Nat) :
    AvailableWord (fullMask rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))

def buildable (m g : Word) : Nat → Finset (Word) → Prop
  | 0, s => g ∈ s
  | n+1, s => buildable m g n s ∨
    (∃ a ∈ s, buildable m g n (insert (m ^^^ a) s)) ∨
    (∃ a ∈ s, ∃ b ∈ s, ∃ d, buildable m g n (insert (binWord d a b) s))

theorem supplyPool {m g : Word} {n s q} (sub : s ⊆ q) (h : buildable m g n s) : buildable m g n q := by
  induction n generalizing s q with
  | zero => exact sub h
  | succ n ih =>
    rcases h with h | ⟨a,ha,h⟩ | ⟨a,ha,b,hb,d,h⟩
    · exact Or.inl (ih sub h)
    · exact Or.inr (Or.inl ⟨a,sub ha,ih (Finset.insert_subset_insert _ sub) h⟩)
    · exact Or.inr (Or.inr ⟨a,sub ha,b,sub hb,d,ih (Finset.insert_subset_insert _ sub) h⟩)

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

theorem availableB_spec {mask : Nat} {bank : List Word} {v : Word} :
    availableB mask bank v = true ↔ AvailableWord mask bank v := by
  simp [availableB, AvailableWord, or_assoc]

theorem recipeGate_spec {mask : Nat} {bank : List Word} {v a b : Word}
    (h : recipeGate mask bank v a b = true) : GateWord mask bank v := by
  simp only [recipeGate, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, availableB_spec] at h
  rcases h with ⟨ha, first | ⟨hb, second⟩⟩
  · exact Or.inl ⟨a, ha, first⟩
  · exact Or.inr ⟨a, b, ha, hb, second⟩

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
    rcases h with h | ⟨a, ha, h⟩ | ⟨a, ha, b, hb, d, h⟩
    · obtain ⟨values, cap, build, hit⟩ := ih h supply
      exact ⟨values, by omega, build, hit⟩
    · exact add (Or.inl ⟨a, supply a ha, rfl⟩) h
    · apply add (w := binWord d a b) ?_ h
      exact Or.inr ⟨a, b, supply a ha, supply b hb, by cases d <;> simp [binWord]⟩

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

theorem liveDirected {mask goal : Word} {k : Nat} {S : Finset Word}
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
        (if ws.length == fuel + 1 then !dagPartition true ws goal (mask ^^^ goal)
         else !dagPartition false ws goal (mask ^^^ goal))))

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
  · have sep := dagPartitionLive (directed := false) masked live (by simp)
    simp [dagLocal, fit, hz, tight, sep, noCut]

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
  change (insertWord out bank : List Word).toFinset.card + t ≤ k+1 at size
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

theorem dagChildAt {mask goal : Word} {chart : Option RowChart}
    {cut : CutCheck} {ref : Nat → RowState → Bool} {state child : RowState} {sample : DagSample} {tags : List DagSignals} {a b op keep : Nat}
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

theorem dagShiftGates {mask : Word} {move : WordMove} {width : Nat}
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

def dagShiftCheck (width mask goal oldMask oldGoal : Word) (stock old : List Word) (move : WordMove) : Bool :=
  Nat.beq (mask &&& fullMask width) mask && dagShiftUnique mask move width 0 &&
    Nat.beq (dagShift mask move mask) oldMask && Nat.beq (dagShift mask move goal) oldGoal &&
    stock.all (fun w => availableB oldMask old (dagShift mask move w))

theorem dagShiftLower {width mask goal oldMask oldGoal : Word} {stock old : List Word} {min : Nat}
    (move : WordMove) (origin : Lower oldMask old oldGoal min)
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

theorem hcsLowerEq {m1 m2 g1 g2 min : Nat} {b1 b2 : List Word}
    (hm : m1 = m2) (hb : b1 = b2) (hg : g1 = g2)
    (h : Lower m1 b1 g1 min) : Lower m2 b2 g2 min := by
  subst hm; subst hb; subst hg; exact h

theorem hcsLower {n : Nat} (raw : List (BitVec (2 ^ n))) (goal : BitVec (2 ^ n)) (min : Nat)
    (f : (Fin n → Bool) → Bool)
    (hRaw : hcsCheckPow (fun r => (raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin n => r.testBit j.val) n 0 = true)
    (hGoal : hcsCheckPow (fun r => goal.getLsbD r == f (fun j : Fin n => r.testBit j.val)) n 0 = true)
    (claim : Lower (fullMask (2 ^ n)) (raw.map BitVec.toNat) goal.toNat min)
    (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize n f t) : min ≤ t := by
  obtain ⟨C, hfan, hsz, hev⟩ := h
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates hfan
  let eb := C.gates.foldl hcsStep raw
  have same : eb.getD C.output 0 = goal := by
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
  have av : AvailableWord (fullMask (2 ^ n)) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length ≤ t := hsz
  omega


def sBase : List Word := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210]
def targetWord : Word := 0xf41ca3

def p9_10Mask : Word := 0x5000a
abbrev p9_10Goal : Word := targetWord &&& p9_10Mask
def p9_10Stock := projectDAGStock p9_10Mask sBase [0, 3, 6, 8]
def p9_10Fact : Bound := (p9_10Mask,p9_10Stock,3,p9_10Goal)
def p9_10Witnesses := unpackWitnesses p9_10Stock []
def p9_10Cuts : List Bound := []
def p9_10Links : DagLinks := dagLookupLinks 0x20820804 0x74a4b05 6 3 4 3 0 4
def p9_10Data : Forest := fun i => decodeNode 1 5 0xa498a i
def p9_10States := dagTrace p9_10Mask p9_10Stock 2 p9_10Data
def p9_10MoveCert : List (DagMoveRecord 256) := []
def p9_10Moves := dagMoves p9_10MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_10Autos : DagMovesOK p9_10Mask p9_10Goal 256 p9_10Moves := dagMovesOfCheck (by decide +kernel)
def p9_10Sample : DagSample := (0x80480601,2)
def p9_10Tags := dagTraceTags p9_10Mask 2 (dagTagBases p9_10Stock 0x99 0x69 2) 2 p9_10Data
def p9_10Check := dagCheckNode p9_10Mask p9_10Goal none (dagKnownCloses p9_10Goal p9_10Cuts) 4 p9_10States p9_10Moves p9_10Links p9_10Sample p9_10Tags
def p9_10RootAt (token : Nat) : Bool :=
  let s := rootState p9_10Stock 2 token
  !dagAllowedRoot p9_10Witnesses s.2.1 || dagLocal p9_10Mask p9_10Goal none (dagKnownCloses p9_10Goal p9_10Cuts) s ||
  dagRef 4 p9_10States p9_10Moves p9_10Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_10RootAll_0 : treeBlock 0 16 p9_10RootAt = true := by decide +kernel
theorem p9_10RootAll : treeBlock 0 16 p9_10RootAt = true := p9_10RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_10NodeAll_0 : treeBlock 0 4 p9_10Check = true := by decide +kernel
theorem p9_10NodeAll : treeBlock 0 4 p9_10Check = true := p9_10NodeAll_0
theorem p9_10Roots : dagCheckRoots p9_10Mask p9_10Goal none (dagKnownCloses p9_10Goal p9_10Cuts) p9_10Witnesses (dagRef 4 p9_10States p9_10Moves p9_10Links 0) p9_10Stock 2 = true := p9_10RootAll
theorem p9_10Known : Known p9_10Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_10Lower : Lower p9_10Mask p9_10Stock p9_10Goal 3 := by
  apply lowerDag _ _ _ _ p9_10Autos _ _ _ p9_10Known _ p9_10Roots p9_10NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p12_10Mask : Word := 0x52800
abbrev p12_10Goal : Word := targetWord &&& p12_10Mask
def p12_10Stock := projectDAGStock p12_10Mask sBase [2, 3, 6, 8]
def p12_10Fact : Bound := (p12_10Mask,p12_10Stock,3,p12_10Goal)
def p12_10Witnesses := unpackWitnesses p12_10Stock []
def p12_10Cuts : List Bound := []
def p12_10Links : DagLinks := dagLookupLinks 0x20820804 0x74a4b05 6 3 4 3 0 4
def p12_10Data : Forest := fun i => decodeNode 1 5 0xa498a i
def p12_10States := dagTrace p12_10Mask p12_10Stock 2 p12_10Data
def p12_10MoveCert : List (DagMoveRecord 256) := []
def p12_10Moves := dagMoves p12_10MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p12_10Autos : DagMovesOK p12_10Mask p12_10Goal 256 p12_10Moves := dagMovesOfCheck (by decide +kernel)
def p12_10Sample : DagSample := (0x80481a0b,2)
def p12_10Tags := dagTraceTags p12_10Mask 2 (dagTagBases p12_10Stock 0x99 0x69 2) 2 p12_10Data
def p12_10Check := dagCheckNode p12_10Mask p12_10Goal none (dagKnownCloses p12_10Goal p12_10Cuts) 4 p12_10States p12_10Moves p12_10Links p12_10Sample p12_10Tags
def p12_10RootAt (token : Nat) : Bool :=
  let s := rootState p12_10Stock 2 token
  !dagAllowedRoot p12_10Witnesses s.2.1 || dagLocal p12_10Mask p12_10Goal none (dagKnownCloses p12_10Goal p12_10Cuts) s ||
  dagRef 4 p12_10States p12_10Moves p12_10Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p12_10RootAll_0 : treeBlock 0 16 p12_10RootAt = true := by decide +kernel
theorem p12_10RootAll : treeBlock 0 16 p12_10RootAt = true := p12_10RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p12_10NodeAll_0 : treeBlock 0 4 p12_10Check = true := by decide +kernel
theorem p12_10NodeAll : treeBlock 0 4 p12_10Check = true := p12_10NodeAll_0
theorem p12_10Roots : dagCheckRoots p12_10Mask p12_10Goal none (dagKnownCloses p12_10Goal p12_10Cuts) p12_10Witnesses (dagRef 4 p12_10States p12_10Moves p12_10Links 0) p12_10Stock 2 = true := p12_10RootAll
theorem p12_10Known : Known p12_10Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p12_10Lower : Lower p12_10Mask p12_10Stock p12_10Goal 3 := by
  apply lowerDag _ _ _ _ p12_10Autos _ _ _ p12_10Known _ p12_10Roots p12_10NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p13_10Mask : Word := 0x5280a
abbrev p13_10Goal : Word := targetWord &&& p13_10Mask
def p13_10Stock := projectDAGStock p13_10Mask sBase [0, 2, 3, 6, 8]
def p13_10Fact : Bound := (p13_10Mask,p13_10Stock,4,p13_10Goal)
def p13_10Witnesses := unpackWitnesses p13_10Stock []
def p13_10Cuts : List Bound := [p9_10Fact, p12_10Fact]
def p13_10Links : DagLinks := dagLookupLinks 0xccc3 0x171a0c 4 2 5 2 0 3
def p13_10Data : Forest := fun i => decodeNode 1 6 0x38a18 i
def p13_10States := dagTrace p13_10Mask p13_10Stock 3 p13_10Data
def p13_10MoveCert : List (DagMoveRecord 256) := []
def p13_10Moves := dagMoves p13_10MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_10Autos : DagMovesOK p13_10Mask p13_10Goal 256 p13_10Moves := dagMovesOfCheck (by decide +kernel)
def p13_10Sample : DagSample := (0x80480601018482001,4)
def p13_10Tags := dagTraceTags p13_10Mask 4 (dagTagBases p13_10Stock 0xa5a05 0x69906 4) 3 p13_10Data
def p13_10Check := dagCheckNode p13_10Mask p13_10Goal none (dagKnownCloses p13_10Goal p13_10Cuts) 3 p13_10States p13_10Moves p13_10Links p13_10Sample p13_10Tags
def p13_10RootAt (token : Nat) : Bool :=
  let s := rootState p13_10Stock 3 token
  !dagAllowedRoot p13_10Witnesses s.2.1 || dagLocal p13_10Mask p13_10Goal none (dagKnownCloses p13_10Goal p13_10Cuts) s ||
  dagRef 3 p13_10States p13_10Moves p13_10Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_10RootAll_0 : treeBlock 0 32 p13_10RootAt = true := by decide +kernel
theorem p13_10RootAll : treeBlock 0 32 p13_10RootAt = true := p13_10RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_10NodeAll_0 : treeBlock 0 3 p13_10Check = true := by decide +kernel
theorem p13_10NodeAll : treeBlock 0 3 p13_10Check = true := p13_10NodeAll_0
theorem p13_10Roots : dagCheckRoots p13_10Mask p13_10Goal none (dagKnownCloses p13_10Goal p13_10Cuts) p13_10Witnesses (dagRef 3 p13_10States p13_10Moves p13_10Links 0) p13_10Stock 3 = true := p13_10RootAll
theorem p13_10Known : Known p13_10Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p12_10Lower) p9_10Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_10Lower : Lower p13_10Mask p13_10Stock p13_10Goal 4 := by
  apply lowerDag _ _ _ _ p13_10Autos _ _ _ p13_10Known _ p13_10Roots p13_10NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p13_10Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p12_12Mask : Word := 0x63000
abbrev p12_12Goal : Word := targetWord &&& p12_12Mask
def p12_12Stock := projectDAGStock p12_12Mask sBase [2, 3, 7, 8]
def p12_12Fact : Bound := (p12_12Mask,p12_12Stock,3,p12_12Goal)
def p12_12Witnesses := unpackWitnesses p12_12Stock []
def p12_12Cuts : List Bound := []
def p12_12Links : DagLinks := dagLookupLinks 0x20820804 0x74a4b05 6 3 4 3 0 4
def p12_12Data : Forest := fun i => decodeNode 1 5 0xa498a i
def p12_12States := dagTrace p12_12Mask p12_12Stock 2 p12_12Data
def p12_12MoveCert : List (DagMoveRecord 256) := []
def p12_12Moves := dagMoves p12_12MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p12_12Autos : DagMovesOK p12_12Mask p12_12Goal 256 p12_12Moves := dagMovesOfCheck (by decide +kernel)
def p12_12Sample : DagSample := (0x88481a0c,2)
def p12_12Tags := dagTraceTags p12_12Mask 2 (dagTagBases p12_12Stock 0x99 0x69 2) 2 p12_12Data
def p12_12Check := dagCheckNode p12_12Mask p12_12Goal none (dagKnownCloses p12_12Goal p12_12Cuts) 4 p12_12States p12_12Moves p12_12Links p12_12Sample p12_12Tags
def p12_12RootAt (token : Nat) : Bool :=
  let s := rootState p12_12Stock 2 token
  !dagAllowedRoot p12_12Witnesses s.2.1 || dagLocal p12_12Mask p12_12Goal none (dagKnownCloses p12_12Goal p12_12Cuts) s ||
  dagRef 4 p12_12States p12_12Moves p12_12Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p12_12RootAll_0 : treeBlock 0 16 p12_12RootAt = true := by decide +kernel
theorem p12_12RootAll : treeBlock 0 16 p12_12RootAt = true := p12_12RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p12_12NodeAll_0 : treeBlock 0 4 p12_12Check = true := by decide +kernel
theorem p12_12NodeAll : treeBlock 0 4 p12_12Check = true := p12_12NodeAll_0
theorem p12_12Roots : dagCheckRoots p12_12Mask p12_12Goal none (dagKnownCloses p12_12Goal p12_12Cuts) p12_12Witnesses (dagRef 4 p12_12States p12_12Moves p12_12Links 0) p12_12Stock 2 = true := p12_12RootAll
theorem p12_12Known : Known p12_12Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p12_12Lower : Lower p12_12Mask p12_12Stock p12_12Goal 3 := by
  apply lowerDag _ _ _ _ p12_12Autos _ _ _ p12_12Known _ p12_12Roots p12_12NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p12_14Mask : Word := 0x73800
abbrev p12_14Goal : Word := targetWord &&& p12_14Mask
def p12_14Stock := projectDAGStock p12_14Mask sBase [2, 3, 6, 7, 8]
def p12_14Fact : Bound := (p12_14Mask,p12_14Stock,4,p12_14Goal)
def p12_14Witnesses := unpackWitnesses p12_14Stock []
def p12_14Cuts : List Bound := [p12_10Fact, p12_12Fact]
def p12_14Links : DagLinks := dagLookupLinks 0xccc3 0x14d911 4 2 5 2 0 3
def p12_14Data : Forest := fun i => decodeNode 1 6 0x26922 i
def p12_14States := dagTrace p12_14Mask p12_14Stock 3 p12_14Data
def p12_14MoveCert : List (DagMoveRecord 256) := []
def p12_14Moves := dagMoves p12_14MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p12_14Autos : DagMovesOK p12_14Mask p12_14Goal 256 p12_14Moves := dagMovesOfCheck (by decide +kernel)
def p12_14Sample : DagSample := (0x6848200b080481a0b,4)
def p12_14Tags := dagTraceTags p12_14Mask 4 (dagTagBases p12_14Stock 0xa05a5 0x90669 4) 3 p12_14Data
def p12_14Check := dagCheckNode p12_14Mask p12_14Goal none (dagKnownCloses p12_14Goal p12_14Cuts) 3 p12_14States p12_14Moves p12_14Links p12_14Sample p12_14Tags
def p12_14RootAt (token : Nat) : Bool :=
  let s := rootState p12_14Stock 3 token
  !dagAllowedRoot p12_14Witnesses s.2.1 || dagLocal p12_14Mask p12_14Goal none (dagKnownCloses p12_14Goal p12_14Cuts) s ||
  dagRef 3 p12_14States p12_14Moves p12_14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p12_14RootAll_0 : treeBlock 0 32 p12_14RootAt = true := by decide +kernel
theorem p12_14RootAll : treeBlock 0 32 p12_14RootAt = true := p12_14RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p12_14NodeAll_0 : treeBlock 0 3 p12_14Check = true := by decide +kernel
theorem p12_14NodeAll : treeBlock 0 3 p12_14Check = true := p12_14NodeAll_0
theorem p12_14Roots : dagCheckRoots p12_14Mask p12_14Goal none (dagKnownCloses p12_14Goal p12_14Cuts) p12_14Witnesses (dagRef 3 p12_14States p12_14Moves p12_14Links 0) p12_14Stock 3 = true := p12_14RootAll
theorem p12_14Known : Known p12_14Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p12_12Lower) p12_10Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p12_14Lower : Lower p12_14Mask p12_14Stock p12_14Goal 4 := by
  apply lowerDag _ _ _ _ p12_14Autos _ _ _ p12_14Known _ p12_14Roots p12_14NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p12_14Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p13_14Mask : Word := 0x7380e
abbrev p13_14Goal : Word := targetWord &&& p13_14Mask
def p13_14Stock := projectDAGStock p13_14Mask sBase [0, 2, 3, 6, 7, 8]
def p13_14Fact : Bound := (p13_14Mask,p13_14Stock,6,p13_14Goal)
def p13_14Witnesses := unpackWitnesses p13_14Stock []
def p13_14Cuts : List Bound := [p13_10Fact, p12_14Fact, p9_10Fact, p12_12Fact]
def p13_14Links : DagLinks := dagLookupLinks 0xa20a20a20a20a20a20a20a20a20a20a20a20a20a20a20a20a20a019e19a29629419219018e18e08e08e08e08e08e08e08c18a18a08a08818808618608608608608608037e17e07c17c07a17817807617417406866235e25c15825044c24c04633492c4282261222220201010 0x460288a65110ca218144263482c51018a1fb183e01c7a650f0049d98e3a01c74c50d9881b98a3900870038e0c75b8083701c6c050d98a1ab1e3463466c50c8d018820300345e650b80d1680e2c03456038a80a14b14283283ec549cc75318e2502a4863a8c0a9131421328400684a4b0fb101e31d28628740a8e00f1b01d3403858020c98e9802a2e05058048a98e9401226068498a4880f100281e07e380f8681e8c03b1606e280d8481a880330e05e180b828168402b0603e08078080e8001b 12 5 12 7 0 6
def p13_14Data : Forest := fun i => decodeNode 6 17 0x28d9946aca34051a634cf14678a32c61881cc1945e04a76393628840436c758038ae284b1e218d10c5083404020200d1065078343c0e1e0d0e0387028371418ca0c63a5b1c2c1516c74a05456282194100d08c403b1d1c150e078703a381c1d8e8c0a860503012198e8a048506826290c0f060a0107e003e001e800ec006e0036001a800cc005e002e0016800ac003e001e000e8006c0 i
def p13_14States := dagTrace p13_14Mask p13_14Stock 5 p13_14Data
def p13_14MoveCert : List (DagMoveRecord 256) := []
def p13_14Moves := dagMoves p13_14MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_14Autos : DagMovesOK p13_14Mask p13_14Goal 256 p13_14Moves := dagMovesOfCheck (by decide +kernel)
def p13_14Sample : DagSample := (0x41208030060c06804220108048220c0180406120802c0401088481a0b06848040c068302001,17)
def p13_14Tags := dagTraceTags p13_14Mask 17 (dagTagBases p13_14Stock 0x21250c4061968c24a1892c3241 0xc63514644440a728440354344 17) 5 p13_14Data
def p13_14Check := dagCheckNode p13_14Mask p13_14Goal none (dagKnownCloses p13_14Goal p13_14Cuts) 71 p13_14States p13_14Moves p13_14Links p13_14Sample p13_14Tags
def p13_14RootAt (token : Nat) : Bool :=
  let s := rootState p13_14Stock 5 token
  !dagAllowedRoot p13_14Witnesses s.2.1 || dagLocal p13_14Mask p13_14Goal none (dagKnownCloses p13_14Goal p13_14Cuts) s ||
  dagRef 71 p13_14States p13_14Moves p13_14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_14RootAll_0 : treeBlock 0 64 p13_14RootAt = true := by decide +kernel
theorem p13_14RootAll : treeBlock 0 64 p13_14RootAt = true := p13_14RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_14NodeAll_0 : treeBlock 0 16 p13_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_14NodeAll_16 : treeBlock 16 16 p13_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_14NodeAll_32 : treeBlock 32 16 p13_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_14NodeAll_48 : treeBlock 48 16 p13_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_14NodeAll_64 : treeBlock 64 7 p13_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_14NodeAll_m1_0 : treeBlock 0 32 p13_14Check = true := @treeBlock_merge 0 16 16 p13_14Check p13_14NodeAll_0 p13_14NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_14NodeAll_m1_32 : treeBlock 32 32 p13_14Check = true := @treeBlock_merge 32 16 16 p13_14Check p13_14NodeAll_32 p13_14NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_14NodeAll_m2_0 : treeBlock 0 64 p13_14Check = true := @treeBlock_merge 0 32 32 p13_14Check p13_14NodeAll_m1_0 p13_14NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_14NodeAll_m3_0 : treeBlock 0 71 p13_14Check = true := @treeBlock_merge 0 64 7 p13_14Check p13_14NodeAll_m2_0 p13_14NodeAll_64
theorem p13_14NodeAll : treeBlock 0 71 p13_14Check = true := p13_14NodeAll_m3_0
theorem p13_14Roots : dagCheckRoots p13_14Mask p13_14Goal none (dagKnownCloses p13_14Goal p13_14Cuts) p13_14Witnesses (dagRef 71 p13_14States p13_14Moves p13_14Links 0) p13_14Stock 5 = true := p13_14RootAll
theorem p13_14Known : Known p13_14Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p12_12Lower) p9_10Lower) p12_14Lower) p13_10Lower)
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
  · simp only [p13_14Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

def p10_12Mask : Word := 0x60180
abbrev p10_12Goal : Word := targetWord &&& p10_12Mask
def p10_12Stock := projectDAGStock p10_12Mask sBase [1, 3, 7, 8]
def p10_12Fact : Bound := (p10_12Mask,p10_12Stock,3,p10_12Goal)
def p10_12Witnesses := unpackWitnesses p10_12Stock []
def p10_12Cuts : List Bound := []
def p10_12Links : DagLinks := dagLookupLinks 0x20820804 0x74a4b05 6 3 4 3 0 4
def p10_12Data : Forest := fun i => decodeNode 1 5 0xa498a i
def p10_12States := dagTrace p10_12Mask p10_12Stock 2 p10_12Data
def p10_12MoveCert : List (DagMoveRecord 256) := []
def p10_12Moves := dagMoves p10_12MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_12Autos : DagMovesOK p10_12Mask p10_12Goal 256 p10_12Moves := dagMovesOfCheck (by decide +kernel)
def p10_12Sample : DagSample := (0x88481007,2)
def p10_12Tags := dagTraceTags p10_12Mask 2 (dagTagBases p10_12Stock 0x99 0x69 2) 2 p10_12Data
def p10_12Check := dagCheckNode p10_12Mask p10_12Goal none (dagKnownCloses p10_12Goal p10_12Cuts) 4 p10_12States p10_12Moves p10_12Links p10_12Sample p10_12Tags
def p10_12RootAt (token : Nat) : Bool :=
  let s := rootState p10_12Stock 2 token
  !dagAllowedRoot p10_12Witnesses s.2.1 || dagLocal p10_12Mask p10_12Goal none (dagKnownCloses p10_12Goal p10_12Cuts) s ||
  dagRef 4 p10_12States p10_12Moves p10_12Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_12RootAll_0 : treeBlock 0 16 p10_12RootAt = true := by decide +kernel
theorem p10_12RootAll : treeBlock 0 16 p10_12RootAt = true := p10_12RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_12NodeAll_0 : treeBlock 0 4 p10_12Check = true := by decide +kernel
theorem p10_12NodeAll : treeBlock 0 4 p10_12Check = true := p10_12NodeAll_0
theorem p10_12Roots : dagCheckRoots p10_12Mask p10_12Goal none (dagKnownCloses p10_12Goal p10_12Cuts) p10_12Witnesses (dagRef 4 p10_12States p10_12Moves p10_12Links 0) p10_12Stock 2 = true := p10_12RootAll
theorem p10_12Known : Known p10_12Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_12Lower : Lower p10_12Mask p10_12Stock p10_12Goal 3 := by
  apply lowerDag _ _ _ _ p10_12Autos _ _ _ p10_12Known _ p10_12Roots p10_12NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p14_12Mask : Word := 0x63180
abbrev p14_12Goal : Word := targetWord &&& p14_12Mask
def p14_12Stock := projectDAGStock p14_12Mask sBase [1, 2, 3, 7, 8]
def p14_12Fact : Bound := (p14_12Mask,p14_12Stock,4,p14_12Goal)
def p14_12Witnesses := unpackWitnesses p14_12Stock []
def p14_12Cuts : List Bound := [p10_12Fact, p12_12Fact]
def p14_12Links : DagLinks := dagLookupLinks 0xccc3 0x171a0c 4 2 5 2 0 3
def p14_12Data : Forest := fun i => decodeNode 1 6 0x38a18 i
def p14_12States := dagTrace p14_12Mask p14_12Stock 3 p14_12Data
def p14_12MoveCert : List (DagMoveRecord 256) := []
def p14_12Moves := dagMoves p14_12MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_12Autos : DagMovesOK p14_12Mask p14_12Goal 256 p14_12Moves := dagMovesOfCheck (by decide +kernel)
def p14_12Sample : DagSample := (0x88481007040482207,4)
def p14_12Tags := dagTraceTags p14_12Mask 4 (dagTagBases p14_12Stock 0xa5a05 0x69906 4) 3 p14_12Data
def p14_12Check := dagCheckNode p14_12Mask p14_12Goal none (dagKnownCloses p14_12Goal p14_12Cuts) 3 p14_12States p14_12Moves p14_12Links p14_12Sample p14_12Tags
def p14_12RootAt (token : Nat) : Bool :=
  let s := rootState p14_12Stock 3 token
  !dagAllowedRoot p14_12Witnesses s.2.1 || dagLocal p14_12Mask p14_12Goal none (dagKnownCloses p14_12Goal p14_12Cuts) s ||
  dagRef 3 p14_12States p14_12Moves p14_12Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_12RootAll_0 : treeBlock 0 32 p14_12RootAt = true := by decide +kernel
theorem p14_12RootAll : treeBlock 0 32 p14_12RootAt = true := p14_12RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_12NodeAll_0 : treeBlock 0 3 p14_12Check = true := by decide +kernel
theorem p14_12NodeAll : treeBlock 0 3 p14_12Check = true := p14_12NodeAll_0
theorem p14_12Roots : dagCheckRoots p14_12Mask p14_12Goal none (dagKnownCloses p14_12Goal p14_12Cuts) p14_12Witnesses (dagRef 3 p14_12States p14_12Moves p14_12Links 0) p14_12Stock 3 = true := p14_12RootAll
theorem p14_12Known : Known p14_12Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p12_12Lower) p10_12Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_12Lower : Lower p14_12Mask p14_12Stock p14_12Goal 4 := by
  apply lowerDag _ _ _ _ p14_12Autos _ _ _ p14_12Known _ p14_12Roots p14_12NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p14_12Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p14_14Mask : Word := 0x739c0
abbrev p14_14Goal : Word := targetWord &&& p14_14Mask
def p14_14Stock := projectDAGStock p14_14Mask sBase [1, 2, 3, 6, 7, 8]
def p14_14Fact : Bound := (p14_14Mask,p14_14Stock,6,p14_14Goal)
def p14_14Witnesses := unpackWitnesses p14_14Stock []
def p14_14Cuts : List Bound := [p14_12Fact, p12_14Fact, p12_10Fact, p10_12Fact]
def p14_14Links : DagLinks := dagLookupLinks 0xa20a20a20a20a20a20a20a20a20a20a20a20a20a20a20a20a019c29a19629419219018e18e08e08e08e08c18c08a18a08a08a08a08438218208018007e17c17c07c07c07c07a17817807807807617417406866235e25c15634493c43823422c4282280261222220201010 0x3f01c8a651100a219944263482c51018d1fb183e01c7a638f0071e3143662072628ec021d00e3a31d72020e4071c0093731c6c050d98a1ab1e3463466c50c8d018820300285e638b80d168142c03456050a80714b14283284e0684a4b0cb102631d38628940a9200f2301d4403878021098ea002a3e05078048e98e9c01236c5068ca0cb151831d2e638580a8a98e9402a26050498a888151001c1e07e380f8681e8c03b1606e280d8481a880330e05e180b828168402b0603e08078080e8001b 12 5 12 7 0 6
def p14_14Data : Forest := fun i => decodeNode 6 17 0x1946a0a35651a634cf14678d32c61881cc18e5f8a280111b1d800e3a0498638be284b1e218d10c5083404020200a1063878343c141e0d0e050701c371418ca0c068631d2c1516078b03a581c2d8e940a8a0505012298e920489c50432823150ec747638382a1d8e8c0a86050262a0c1506070107e003e001e800ec006e0036001a800cc005e002e0016800ac003e001e000e8006c0 i
def p14_14States := dagTrace p14_14Mask p14_14Stock 5 p14_14Data
def p14_14MoveCert : List (DagMoveRecord 256) := []
def p14_14Moves := dagMoves p14_14MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_14Autos : DagMovesOK p14_14Mask p14_14Goal 256 p14_14Moves := dagMovesOfCheck (by decide +kernel)
def p14_14Sample : DagSample := (0xc120882c100b0681c200708848200b0401c1012088300c07080481a0c068480c0b0682c2207,17)
def p14_14Tags := dagTraceTags p14_14Mask 17 (dagTagBases p14_14Stock 0x2125032d16203424a1892c3241 0xc63488818a322728440354344 17) 5 p14_14Data
def p14_14Check := dagCheckNode p14_14Mask p14_14Goal none (dagKnownCloses p14_14Goal p14_14Cuts) 70 p14_14States p14_14Moves p14_14Links p14_14Sample p14_14Tags
def p14_14RootAt (token : Nat) : Bool :=
  let s := rootState p14_14Stock 5 token
  !dagAllowedRoot p14_14Witnesses s.2.1 || dagLocal p14_14Mask p14_14Goal none (dagKnownCloses p14_14Goal p14_14Cuts) s ||
  dagRef 70 p14_14States p14_14Moves p14_14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_14RootAll_0 : treeBlock 0 64 p14_14RootAt = true := by decide +kernel
theorem p14_14RootAll : treeBlock 0 64 p14_14RootAt = true := p14_14RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_14NodeAll_0 : treeBlock 0 16 p14_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_14NodeAll_16 : treeBlock 16 16 p14_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_14NodeAll_32 : treeBlock 32 16 p14_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_14NodeAll_48 : treeBlock 48 16 p14_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_14NodeAll_64 : treeBlock 64 6 p14_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_14NodeAll_m1_0 : treeBlock 0 32 p14_14Check = true := @treeBlock_merge 0 16 16 p14_14Check p14_14NodeAll_0 p14_14NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_14NodeAll_m1_32 : treeBlock 32 32 p14_14Check = true := @treeBlock_merge 32 16 16 p14_14Check p14_14NodeAll_32 p14_14NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_14NodeAll_m2_0 : treeBlock 0 64 p14_14Check = true := @treeBlock_merge 0 32 32 p14_14Check p14_14NodeAll_m1_0 p14_14NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_14NodeAll_m3_0 : treeBlock 0 70 p14_14Check = true := @treeBlock_merge 0 64 6 p14_14Check p14_14NodeAll_m2_0 p14_14NodeAll_64
theorem p14_14NodeAll : treeBlock 0 70 p14_14Check = true := p14_14NodeAll_m3_0
theorem p14_14Roots : dagCheckRoots p14_14Mask p14_14Goal none (dagKnownCloses p14_14Goal p14_14Cuts) p14_14Witnesses (dagRef 70 p14_14States p14_14Moves p14_14Links 0) p14_14Stock 5 = true := p14_14RootAll
theorem p14_14Known : Known p14_14Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p10_12Lower) p12_10Lower) p12_14Lower) p14_12Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_14Lower : Lower p14_14Mask p14_14Stock p14_14Goal 6 := by
  apply lowerDag _ _ _ _ p14_14Autos _ _ _ p14_14Known _ p14_14Roots p14_14NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p14_14Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

def p15_14Mask : Word := 0x739ce
abbrev p15_14Goal : Word := targetWord &&& p15_14Mask
def p15_14Stock := projectDAGStock p15_14Mask sBase [0, 1, 2, 3, 6, 7, 8]
def p15_14Fact : Bound := (p15_14Mask,p15_14Stock,7,p15_14Goal)
def p15_14Witnesses := unpackWitnesses p15_14Stock []
def p15_14Cuts : List Bound := [p13_14Fact, p14_14Fact]
def p15_14Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p15_14Data : Forest := fun _ => (0,0)
def p15_14States := dagTrace p15_14Mask p15_14Stock 6 p15_14Data
def p15_14MoveCert : List (DagMoveRecord 256) := []
def p15_14Moves := dagMoves p15_14MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_14Autos : DagMovesOK p15_14Mask p15_14Goal 256 p15_14Moves := dagMovesOfCheck (by decide +kernel)
def p15_14Sample : DagSample := (0,0)
def p15_14Tags : Nat → List DagSignals := fun _ => []
def p15_14Check := dagCheckNode p15_14Mask p15_14Goal none (dagKnownCloses p15_14Goal p15_14Cuts) 0 p15_14States p15_14Moves p15_14Links p15_14Sample p15_14Tags
def p15_14RootAt (token : Nat) : Bool :=
  let s := rootState p15_14Stock 6 token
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
theorem p15_14Roots : dagCheckRoots p15_14Mask p15_14Goal none (dagKnownCloses p15_14Goal p15_14Cuts) p15_14Witnesses (dagRef 0 p15_14States p15_14Moves p15_14Links 0) p15_14Stock 6 = true := p15_14RootAll
theorem p15_14Known : Known p15_14Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p14_14Lower) p13_14Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_14Lower : Lower p15_14Mask p15_14Stock p15_14Goal 7 := by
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
    rcases h with rfl | rfl <;> decide +kernel

def p28_10Mask : Word := 0xa52800
abbrev p28_10Goal : Word := targetWord &&& p28_10Mask
def p28_10Stock := projectDAGStock p28_10Mask sBase [2, 3, 4, 6, 8]
def p28_10Fact : Bound := (p28_10Mask,p28_10Stock,4,p28_10Goal)
def p28_10Witnesses := unpackWitnesses p28_10Stock []
def p28_10Cuts : List Bound := [p12_10Fact]
def p28_10Links : DagLinks := dagLookupLinks 0x882 0x198b 4 2 5 2 0 3
def p28_10Data : Forest := fun i => decodeNode 1 6 0x996 i
def p28_10States := dagTrace p28_10Mask p28_10Stock 3 p28_10Data
def p28_10MoveCert : List (DagMoveRecord 256) := []
def p28_10Moves := dagMoves p28_10MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_10Autos : DagMovesOK p28_10Mask p28_10Goal 256 p28_10Moves := dagMovesOfCheck (by decide +kernel)
def p28_10Sample : DagSample := (0x802c20120682c2015,4)
def p28_10Tags := dagTraceTags p28_10Mask 4 (dagTagBases p28_10Stock 0x4b14a 0x2d0d2 4) 3 p28_10Data
def p28_10Check := dagCheckNode p28_10Mask p28_10Goal none (dagKnownCloses p28_10Goal p28_10Cuts) 2 p28_10States p28_10Moves p28_10Links p28_10Sample p28_10Tags
def p28_10RootAt (token : Nat) : Bool :=
  let s := rootState p28_10Stock 3 token
  !dagAllowedRoot p28_10Witnesses s.2.1 || dagLocal p28_10Mask p28_10Goal none (dagKnownCloses p28_10Goal p28_10Cuts) s ||
  dagRef 2 p28_10States p28_10Moves p28_10Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_10RootAll_0 : treeBlock 0 32 p28_10RootAt = true := by decide +kernel
theorem p28_10RootAll : treeBlock 0 32 p28_10RootAt = true := p28_10RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_10NodeAll_0 : treeBlock 0 2 p28_10Check = true := by decide +kernel
theorem p28_10NodeAll : treeBlock 0 2 p28_10Check = true := p28_10NodeAll_0
theorem p28_10Roots : dagCheckRoots p28_10Mask p28_10Goal none (dagKnownCloses p28_10Goal p28_10Cuts) p28_10Witnesses (dagRef 2 p28_10States p28_10Moves p28_10Links 0) p28_10Stock 3 = true := p28_10RootAll
theorem p28_10Known : Known p28_10Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p12_10Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_10Lower : Lower p28_10Mask p28_10Stock p28_10Goal 4 := by
  apply lowerDag _ _ _ _ p28_10Autos _ _ _ p28_10Known _ p28_10Roots p28_10NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p28_10Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p28_12Mask : Word := 0xc63000
abbrev p28_12Goal : Word := targetWord &&& p28_12Mask
def p28_12Stock := projectDAGStock p28_12Mask sBase [2, 3, 4, 7, 8]
def p28_12Fact : Bound := (p28_12Mask,p28_12Stock,4,p28_12Goal)
def p28_12Witnesses := unpackWitnesses p28_12Stock []
def p28_12Cuts : List Bound := [p12_12Fact]
def p28_12Links : DagLinks := dagLookupLinks 0x882 0x198b 4 2 5 2 0 3
def p28_12Data : Forest := fun i => decodeNode 1 6 0x996 i
def p28_12States := dagTrace p28_12Mask p28_12Stock 3 p28_12Data
def p28_12MoveCert : List (DagMoveRecord 256) := []
def p28_12Moves := dagMoves p28_12MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_12Autos : DagMovesOK p28_12Mask p28_12Goal 256 p28_12Moves := dagMovesOfCheck (by decide +kernel)
def p28_12Sample : DagSample := (0x88302212068302216,4)
def p28_12Tags := dagTraceTags p28_12Mask 4 (dagTagBases p28_12Stock 0x4b14a 0x2d0d2 4) 3 p28_12Data
def p28_12Check := dagCheckNode p28_12Mask p28_12Goal none (dagKnownCloses p28_12Goal p28_12Cuts) 2 p28_12States p28_12Moves p28_12Links p28_12Sample p28_12Tags
def p28_12RootAt (token : Nat) : Bool :=
  let s := rootState p28_12Stock 3 token
  !dagAllowedRoot p28_12Witnesses s.2.1 || dagLocal p28_12Mask p28_12Goal none (dagKnownCloses p28_12Goal p28_12Cuts) s ||
  dagRef 2 p28_12States p28_12Moves p28_12Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_12RootAll_0 : treeBlock 0 32 p28_12RootAt = true := by decide +kernel
theorem p28_12RootAll : treeBlock 0 32 p28_12RootAt = true := p28_12RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_12NodeAll_0 : treeBlock 0 2 p28_12Check = true := by decide +kernel
theorem p28_12NodeAll : treeBlock 0 2 p28_12Check = true := p28_12NodeAll_0
theorem p28_12Roots : dagCheckRoots p28_12Mask p28_12Goal none (dagKnownCloses p28_12Goal p28_12Cuts) p28_12Witnesses (dagRef 2 p28_12States p28_12Moves p28_12Links 0) p28_12Stock 3 = true := p28_12RootAll
theorem p28_12Known : Known p28_12Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p12_12Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_12Lower : Lower p28_12Mask p28_12Stock p28_12Goal 4 := by
  apply lowerDag _ _ _ _ p28_12Autos _ _ _ p28_12Known _ p28_12Roots p28_12NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p28_12Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p28_14Mask : Word := 0xe73800
abbrev p28_14Goal : Word := targetWord &&& p28_14Mask
def p28_14Stock := projectDAGStock p28_14Mask sBase [2, 3, 4, 6, 7, 8]
def p28_14Fact : Bound := (p28_14Mask,p28_14Stock,5,p28_14Goal)
def p28_14Witnesses := unpackWitnesses p28_14Stock []
def p28_14Cuts : List Bound := [p28_10Fact, p12_14Fact, p28_12Fact]
def p28_14Links : DagLinks := dagLookupLinks 0xcc61 0xb1e41a023 4 2 10 2 0 3
def p28_14Data : Forest := fun i => decodeNode 1 11 0x18f41a846 i
def p28_14States := dagTrace p28_14Mask p28_14Stock 4 p28_14Data
def p28_14MoveCert : List (DagMoveRecord 256) := []
def p28_14Moves := dagMoves p28_14MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_14Autos : DagMovesOK p28_14Mask p28_14Goal 256 p28_14Moves := dagMovesOfCheck (by decide +kernel)
def p28_14Sample : DagSample := (0x1a120682c20120685c2015,5)
def p28_14Tags := dagTraceTags p28_14Mask 5 (dagTagBases p28_14Stock 0x2c048e88 0x340280ba 5) 4 p28_14Data
def p28_14Check := dagCheckNode p28_14Mask p28_14Goal none (dagKnownCloses p28_14Goal p28_14Cuts) 3 p28_14States p28_14Moves p28_14Links p28_14Sample p28_14Tags
def p28_14RootAt (token : Nat) : Bool :=
  let s := rootState p28_14Stock 4 token
  !dagAllowedRoot p28_14Witnesses s.2.1 || dagLocal p28_14Mask p28_14Goal none (dagKnownCloses p28_14Goal p28_14Cuts) s ||
  dagRef 3 p28_14States p28_14Moves p28_14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_14RootAll_0 : treeBlock 0 64 p28_14RootAt = true := by decide +kernel
theorem p28_14RootAll : treeBlock 0 64 p28_14RootAt = true := p28_14RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_14NodeAll_0 : treeBlock 0 3 p28_14Check = true := by decide +kernel
theorem p28_14NodeAll : treeBlock 0 3 p28_14Check = true := p28_14NodeAll_0
theorem p28_14Roots : dagCheckRoots p28_14Mask p28_14Goal none (dagKnownCloses p28_14Goal p28_14Cuts) p28_14Witnesses (dagRef 3 p28_14States p28_14Moves p28_14Links 0) p28_14Stock 4 = true := p28_14RootAll
theorem p28_14Known : Known p28_14Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p28_12Lower) p12_14Lower) p28_10Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_14Lower : Lower p28_14Mask p28_14Stock p28_14Goal 5 := by
  apply lowerDag _ _ _ _ p28_14Autos _ _ _ p28_14Known _ p28_14Roots p28_14NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p28_14Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel

def p25_10Mask : Word := 0xa5000a
abbrev p25_10Goal : Word := targetWord &&& p25_10Mask
def p25_10Stock := projectDAGStock p25_10Mask sBase [0, 3, 4, 6, 8]
def p25_10Fact : Bound := (p25_10Mask,p25_10Stock,4,p25_10Goal)
def p25_10Witnesses := unpackWitnesses p25_10Stock []
def p25_10Cuts : List Bound := [p9_10Fact]
def p25_10Links : DagLinks := dagLookupLinks 0x882 0x198b 4 2 5 2 0 3
def p25_10Data : Forest := fun i => decodeNode 1 6 0x996 i
def p25_10States := dagTrace p25_10Mask p25_10Stock 3 p25_10Data
def p25_10MoveCert : List (DagMoveRecord 256) := []
def p25_10Moves := dagMoves p25_10MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_10Autos : DagMovesOK p25_10Mask p25_10Goal 256 p25_10Moves := dagMovesOfCheck (by decide +kernel)
def p25_10Sample : DagSample := (0x80042012018042015,4)
def p25_10Tags := dagTraceTags p25_10Mask 4 (dagTagBases p25_10Stock 0x4b14a 0x2d0d2 4) 3 p25_10Data
def p25_10Check := dagCheckNode p25_10Mask p25_10Goal none (dagKnownCloses p25_10Goal p25_10Cuts) 2 p25_10States p25_10Moves p25_10Links p25_10Sample p25_10Tags
def p25_10RootAt (token : Nat) : Bool :=
  let s := rootState p25_10Stock 3 token
  !dagAllowedRoot p25_10Witnesses s.2.1 || dagLocal p25_10Mask p25_10Goal none (dagKnownCloses p25_10Goal p25_10Cuts) s ||
  dagRef 2 p25_10States p25_10Moves p25_10Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_10RootAll_0 : treeBlock 0 32 p25_10RootAt = true := by decide +kernel
theorem p25_10RootAll : treeBlock 0 32 p25_10RootAt = true := p25_10RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_10NodeAll_0 : treeBlock 0 2 p25_10Check = true := by decide +kernel
theorem p25_10NodeAll : treeBlock 0 2 p25_10Check = true := p25_10NodeAll_0
theorem p25_10Roots : dagCheckRoots p25_10Mask p25_10Goal none (dagKnownCloses p25_10Goal p25_10Cuts) p25_10Witnesses (dagRef 2 p25_10States p25_10Moves p25_10Links 0) p25_10Stock 3 = true := p25_10RootAll
theorem p25_10Known : Known p25_10Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p9_10Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_10Lower : Lower p25_10Mask p25_10Stock p25_10Goal 4 := by
  apply lowerDag _ _ _ _ p25_10Autos _ _ _ p25_10Known _ p25_10Roots p25_10NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p25_10Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p29_10Mask : Word := 0xa5280a
abbrev p29_10Goal : Word := targetWord &&& p29_10Mask
def p29_10Stock := projectDAGStock p29_10Mask sBase [0, 2, 3, 4, 6, 8]
def p29_10Fact : Bound := (p29_10Mask,p29_10Stock,5,p29_10Goal)
def p29_10Witnesses := unpackWitnesses p29_10Stock []
def p29_10Cuts : List Bound := [p13_10Fact, p25_10Fact]
def p29_10Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p29_10Data : Forest := fun _ => (0,0)
def p29_10States := dagTrace p29_10Mask p29_10Stock 4 p29_10Data
def p29_10MoveCert : List (DagMoveRecord 256) := []
def p29_10Moves := dagMoves p29_10MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_10Autos : DagMovesOK p29_10Mask p29_10Goal 256 p29_10Moves := dagMovesOfCheck (by decide +kernel)
def p29_10Sample : DagSample := (0,0)
def p29_10Tags : Nat → List DagSignals := fun _ => []
def p29_10Check := dagCheckNode p29_10Mask p29_10Goal none (dagKnownCloses p29_10Goal p29_10Cuts) 0 p29_10States p29_10Moves p29_10Links p29_10Sample p29_10Tags
def p29_10RootAt (token : Nat) : Bool :=
  let s := rootState p29_10Stock 4 token
  !dagAllowedRoot p29_10Witnesses s.2.1 || dagLocal p29_10Mask p29_10Goal none (dagKnownCloses p29_10Goal p29_10Cuts) s ||
  dagRef 0 p29_10States p29_10Moves p29_10Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_10RootAll_0 : treeBlock 0 64 p29_10RootAt = true := by decide +kernel
theorem p29_10RootAll : treeBlock 0 64 p29_10RootAt = true := p29_10RootAll_0
theorem p29_10NodeAll : treeBlock 0 0 p29_10Check = true := rfl
theorem p29_10Roots : dagCheckRoots p29_10Mask p29_10Goal none (dagKnownCloses p29_10Goal p29_10Cuts) p29_10Witnesses (dagRef 0 p29_10States p29_10Moves p29_10Links 0) p29_10Stock 4 = true := p29_10RootAll
theorem p29_10Known : Known p29_10Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p25_10Lower) p13_10Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_10Lower : Lower p29_10Mask p29_10Stock p29_10Goal 5 := by
  apply lowerDag _ _ _ _ p29_10Autos _ _ _ p29_10Known _ p29_10Roots p29_10NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p29_10Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p29_14Mask : Word := 0xe7380e
abbrev p29_14Goal : Word := targetWord &&& p29_14Mask
def p29_14Stock := projectDAGStock p29_14Mask sBase [0, 2, 3, 4, 6, 7, 8]
def p29_14Fact : Bound := (p29_14Mask,p29_14Stock,7,p29_14Goal)
def p29_14Witnesses := unpackWitnesses p29_14Stock []
def p29_14Cuts : List Bound := [p28_14Fact, p13_14Fact, p29_10Fact, p25_10Fact, p12_14Fact, p28_12Fact, p9_10Fact]
def p29_14Links : DagLinks := dagLookupLinks 0xb02c0b02c0b02c0b02c0b02c0b02c0b0293a0671986519424188a1184201789d1615805c561581243905910404 0x899442c7200391334859a40cd1f638f31c7d953cc51a638cb1c7594380416020de20699532c51803cb8125c142c0a15c80a3344d94240a11c6c86293f101cca0dc6c66292f1014cc8965243281d8a0c078502426200c3b8419c10ae0037 10 4 11 6 0 5
def p29_14Data : Forest := fun i => decodeNode 5 16 0x669566946693654f628f650b020bc4096549628903c905070506c804668465040504c6c3c523c4036503c6c2c522c402664265226502628203c20242c4010ee00ce00ae006e0 i
def p29_14States := dagTrace p29_14Mask p29_14Stock 6 p29_14Data
def p29_14MoveCert : List (DagMoveRecord 256) := []
def p29_14Moves := dagMoves p29_14MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_14Autos : DagMovesOK p29_14Mask p29_14Goal 256 p29_14Moves := dagMovesOfCheck (by decide +kernel)
def p29_14Sample : DagSample := (0x1a12080301a0b0102c200b080481a0c0103022160800406010185c04010884820150685c0416,17)
def p29_14Tags := dagTraceTags p29_14Mask 17 (dagTagBases p29_14Stock 0x420a90e0270d40093c2021ec0000d0 0x511884632988400002663288042271 17) 6 p29_14Data
def p29_14Check := dagCheckNode p29_14Mask p29_14Goal none (dagKnownCloses p29_14Goal p29_14Cuts) 35 p29_14States p29_14Moves p29_14Links p29_14Sample p29_14Tags
def p29_14RootAt (token : Nat) : Bool :=
  let s := rootState p29_14Stock 6 token
  !dagAllowedRoot p29_14Witnesses s.2.1 || dagLocal p29_14Mask p29_14Goal none (dagKnownCloses p29_14Goal p29_14Cuts) s ||
  dagRef 35 p29_14States p29_14Moves p29_14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_14RootAll_0 : treeBlock 0 64 p29_14RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_14RootAll_64 : treeBlock 64 64 p29_14RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_14RootAll_m1_0 : treeBlock 0 128 p29_14RootAt = true := @treeBlock_merge 0 64 64 p29_14RootAt p29_14RootAll_0 p29_14RootAll_64
theorem p29_14RootAll : treeBlock 0 128 p29_14RootAt = true := p29_14RootAll_m1_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_14NodeAll_0 : treeBlock 0 16 p29_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_14NodeAll_16 : treeBlock 16 16 p29_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_14NodeAll_32 : treeBlock 32 3 p29_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_14NodeAll_m1_0 : treeBlock 0 32 p29_14Check = true := @treeBlock_merge 0 16 16 p29_14Check p29_14NodeAll_0 p29_14NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_14NodeAll_m2_0 : treeBlock 0 35 p29_14Check = true := @treeBlock_merge 0 32 3 p29_14Check p29_14NodeAll_m1_0 p29_14NodeAll_32
theorem p29_14NodeAll : treeBlock 0 35 p29_14Check = true := p29_14NodeAll_m2_0
theorem p29_14Roots : dagCheckRoots p29_14Mask p29_14Goal none (dagKnownCloses p29_14Goal p29_14Cuts) p29_14Witnesses (dagRef 35 p29_14States p29_14Moves p29_14Links 0) p29_14Stock 6 = true := p29_14RootAll
theorem p29_14Known : Known p29_14Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p9_10Lower) p28_12Lower) p12_14Lower) p25_10Lower) p29_10Lower) p13_14Lower) p28_14Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_14Lower : Lower p29_14Mask p29_14Stock p29_14Goal 7 := by
  apply lowerDag _ _ _ _ p29_14Autos _ _ _ p29_14Known _ p29_14Roots p29_14NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p29_14Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p31_14Mask : Word := 0xe739ce
abbrev p31_14Goal : Word := targetWord &&& p31_14Mask
def p31_14Stock := projectDAGStock p31_14Mask sBase [0, 1, 2, 3, 4, 6, 7, 8]
def p31_14Fact : Bound := (p31_14Mask,p31_14Stock,8,p31_14Goal)
def p31_14Witnesses := unpackWitnesses p31_14Stock []
def p31_14Cuts : List Bound := [p15_14Fact, p29_14Fact]
def p31_14Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p31_14Data : Forest := fun _ => (0,0)
def p31_14States := dagTrace p31_14Mask p31_14Stock 7 p31_14Data
def p31_14MoveCert : List (DagMoveRecord 256) := []
def p31_14Moves := dagMoves p31_14MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_14Autos : DagMovesOK p31_14Mask p31_14Goal 256 p31_14Moves := dagMovesOfCheck (by decide +kernel)
def p31_14Sample : DagSample := (0,0)
def p31_14Tags : Nat → List DagSignals := fun _ => []
def p31_14Check := dagCheckNode p31_14Mask p31_14Goal none (dagKnownCloses p31_14Goal p31_14Cuts) 0 p31_14States p31_14Moves p31_14Links p31_14Sample p31_14Tags
def p31_14RootAt (token : Nat) : Bool :=
  let s := rootState p31_14Stock 7 token
  !dagAllowedRoot p31_14Witnesses s.2.1 || dagLocal p31_14Mask p31_14Goal none (dagKnownCloses p31_14Goal p31_14Cuts) s ||
  dagRef 0 p31_14States p31_14Moves p31_14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_14RootAll_0 : treeBlock 0 64 p31_14RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_14RootAll_64 : treeBlock 64 64 p31_14RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_14RootAll_128 : treeBlock 128 64 p31_14RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_14RootAll_192 : treeBlock 192 64 p31_14RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_14RootAll_m1_0 : treeBlock 0 128 p31_14RootAt = true := @treeBlock_merge 0 64 64 p31_14RootAt p31_14RootAll_0 p31_14RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_14RootAll_m1_128 : treeBlock 128 128 p31_14RootAt = true := @treeBlock_merge 128 64 64 p31_14RootAt p31_14RootAll_128 p31_14RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_14RootAll_m2_0 : treeBlock 0 256 p31_14RootAt = true := @treeBlock_merge 0 128 128 p31_14RootAt p31_14RootAll_m1_0 p31_14RootAll_m1_128
theorem p31_14RootAll : treeBlock 0 256 p31_14RootAt = true := p31_14RootAll_m2_0
theorem p31_14NodeAll : treeBlock 0 0 p31_14Check = true := rfl
theorem p31_14Roots : dagCheckRoots p31_14Mask p31_14Goal none (dagKnownCloses p31_14Goal p31_14Cuts) p31_14Witnesses (dagRef 0 p31_14States p31_14Moves p31_14Links 0) p31_14Stock 7 = true := p31_14RootAll
theorem p31_14Known : Known p31_14Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p29_14Lower) p15_14Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_14Lower : Lower p31_14Mask p31_14Stock p31_14Goal 8 := by
  apply lowerDag _ _ _ _ p31_14Autos _ _ _ p31_14Known _ p31_14Roots p31_14NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p31_14Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p9_9Mask : Word := 0x48009
abbrev p9_9Goal : Word := targetWord &&& p9_9Mask
def p9_9Stock := projectDAGStock p9_9Mask sBase [0, 3, 5, 8]
def p9_9Fact : Bound := (p9_9Mask,p9_9Stock,3,p9_9Goal)
def p9_9Witnesses := unpackWitnesses p9_9Stock []
def p9_9Cuts : List Bound := []
def p9_9Links : DagLinks := dagLookupLinks 0x20820804 0x74a4b05 6 3 4 3 0 4
def p9_9Data : Forest := fun i => decodeNode 1 5 0xa498a i
def p9_9States := dagTrace p9_9Mask p9_9Stock 2 p9_9Data
def p9_9MoveCert : List (DagMoveRecord 256) := []
def p9_9Moves := dagMoves p9_9MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_9Autos : DagMovesOK p9_9Mask p9_9Goal 256 p9_9Moves := dagMovesOfCheck (by decide +kernel)
def p9_9Sample : DagSample := (0x78480600,2)
def p9_9Tags := dagTraceTags p9_9Mask 2 (dagTagBases p9_9Stock 0x99 0x69 2) 2 p9_9Data
def p9_9Check := dagCheckNode p9_9Mask p9_9Goal none (dagKnownCloses p9_9Goal p9_9Cuts) 4 p9_9States p9_9Moves p9_9Links p9_9Sample p9_9Tags
def p9_9RootAt (token : Nat) : Bool :=
  let s := rootState p9_9Stock 2 token
  !dagAllowedRoot p9_9Witnesses s.2.1 || dagLocal p9_9Mask p9_9Goal none (dagKnownCloses p9_9Goal p9_9Cuts) s ||
  dagRef 4 p9_9States p9_9Moves p9_9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_9RootAll_0 : treeBlock 0 16 p9_9RootAt = true := by decide +kernel
theorem p9_9RootAll : treeBlock 0 16 p9_9RootAt = true := p9_9RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_9NodeAll_0 : treeBlock 0 4 p9_9Check = true := by decide +kernel
theorem p9_9NodeAll : treeBlock 0 4 p9_9Check = true := p9_9NodeAll_0
theorem p9_9Roots : dagCheckRoots p9_9Mask p9_9Goal none (dagKnownCloses p9_9Goal p9_9Cuts) p9_9Witnesses (dagRef 4 p9_9States p9_9Moves p9_9Links 0) p9_9Stock 2 = true := p9_9RootAll
theorem p9_9Known : Known p9_9Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_9Lower : Lower p9_9Mask p9_9Stock p9_9Goal 3 := by
  apply lowerDag _ _ _ _ p9_9Autos _ _ _ p9_9Known _ p9_9Roots p9_9NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p10_9Mask : Word := 0x48120
abbrev p10_9Goal : Word := targetWord &&& p10_9Mask
def p10_9Stock := projectDAGStock p10_9Mask sBase [1, 3, 5, 8]
def p10_9Fact : Bound := (p10_9Mask,p10_9Stock,3,p10_9Goal)
def p10_9Witnesses := unpackWitnesses p10_9Stock []
def p10_9Cuts : List Bound := []
def p10_9Links : DagLinks := dagLookupLinks 0x20820804 0x74a4b05 6 3 4 3 0 4
def p10_9Data : Forest := fun i => decodeNode 1 5 0xa498a i
def p10_9States := dagTrace p10_9Mask p10_9Stock 2 p10_9Data
def p10_9MoveCert : List (DagMoveRecord 256) := []
def p10_9Moves := dagMoves p10_9MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_9Autos : DagMovesOK p10_9Mask p10_9Goal 256 p10_9Moves := dagMovesOfCheck (by decide +kernel)
def p10_9Sample : DagSample := (0x78481005,2)
def p10_9Tags := dagTraceTags p10_9Mask 2 (dagTagBases p10_9Stock 0x99 0x69 2) 2 p10_9Data
def p10_9Check := dagCheckNode p10_9Mask p10_9Goal none (dagKnownCloses p10_9Goal p10_9Cuts) 4 p10_9States p10_9Moves p10_9Links p10_9Sample p10_9Tags
def p10_9RootAt (token : Nat) : Bool :=
  let s := rootState p10_9Stock 2 token
  !dagAllowedRoot p10_9Witnesses s.2.1 || dagLocal p10_9Mask p10_9Goal none (dagKnownCloses p10_9Goal p10_9Cuts) s ||
  dagRef 4 p10_9States p10_9Moves p10_9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_9RootAll_0 : treeBlock 0 16 p10_9RootAt = true := by decide +kernel
theorem p10_9RootAll : treeBlock 0 16 p10_9RootAt = true := p10_9RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_9NodeAll_0 : treeBlock 0 4 p10_9Check = true := by decide +kernel
theorem p10_9NodeAll : treeBlock 0 4 p10_9Check = true := p10_9NodeAll_0
theorem p10_9Roots : dagCheckRoots p10_9Mask p10_9Goal none (dagKnownCloses p10_9Goal p10_9Cuts) p10_9Witnesses (dagRef 4 p10_9States p10_9Moves p10_9Links 0) p10_9Stock 2 = true := p10_9RootAll
theorem p10_9Known : Known p10_9Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_9Lower : Lower p10_9Mask p10_9Stock p10_9Goal 3 := by
  apply lowerDag _ _ _ _ p10_9Autos _ _ _ p10_9Known _ p10_9Roots p10_9NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p11_9Mask : Word := 0x48129
abbrev p11_9Goal : Word := targetWord &&& p11_9Mask
def p11_9Stock := projectDAGStock p11_9Mask sBase [0, 1, 3, 5, 8]
def p11_9Fact : Bound := (p11_9Mask,p11_9Stock,4,p11_9Goal)
def p11_9Witnesses := unpackWitnesses p11_9Stock []
def p11_9Cuts : List Bound := [p9_9Fact, p10_9Fact]
def p11_9Links : DagLinks := dagLookupLinks 0xccc3 0x171a0c 4 2 5 2 0 3
def p11_9Data : Forest := fun i => decodeNode 1 6 0x38a18 i
def p11_9States := dagTrace p11_9Mask p11_9Stock 3 p11_9Data
def p11_9MoveCert : List (DagMoveRecord 256) := []
def p11_9Moves := dagMoves p11_9MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_9Autos : DagMovesOK p11_9Mask p11_9Goal 256 p11_9Moves := dagMovesOfCheck (by decide +kernel)
def p11_9Sample : DagSample := (0x78480600018481e00,4)
def p11_9Tags := dagTraceTags p11_9Mask 4 (dagTagBases p11_9Stock 0xa5a05 0x69906 4) 3 p11_9Data
def p11_9Check := dagCheckNode p11_9Mask p11_9Goal none (dagKnownCloses p11_9Goal p11_9Cuts) 3 p11_9States p11_9Moves p11_9Links p11_9Sample p11_9Tags
def p11_9RootAt (token : Nat) : Bool :=
  let s := rootState p11_9Stock 3 token
  !dagAllowedRoot p11_9Witnesses s.2.1 || dagLocal p11_9Mask p11_9Goal none (dagKnownCloses p11_9Goal p11_9Cuts) s ||
  dagRef 3 p11_9States p11_9Moves p11_9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_9RootAll_0 : treeBlock 0 32 p11_9RootAt = true := by decide +kernel
theorem p11_9RootAll : treeBlock 0 32 p11_9RootAt = true := p11_9RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_9NodeAll_0 : treeBlock 0 3 p11_9Check = true := by decide +kernel
theorem p11_9NodeAll : treeBlock 0 3 p11_9Check = true := p11_9NodeAll_0
theorem p11_9Roots : dagCheckRoots p11_9Mask p11_9Goal none (dagKnownCloses p11_9Goal p11_9Cuts) p11_9Witnesses (dagRef 3 p11_9States p11_9Moves p11_9Links 0) p11_9Stock 3 = true := p11_9RootAll
theorem p11_9Known : Known p11_9Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p10_9Lower) p9_9Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_9Lower : Lower p11_9Mask p11_9Stock p11_9Goal 4 := by
  apply lowerDag _ _ _ _ p11_9Autos _ _ _ p11_9Known _ p11_9Roots p11_9NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p11_9Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p9_11Mask : Word := 0x5800b
abbrev p9_11Goal : Word := targetWord &&& p9_11Mask
def p9_11Stock := projectDAGStock p9_11Mask sBase [0, 3, 5, 6, 8]
def p9_11Fact : Bound := (p9_11Mask,p9_11Stock,4,p9_11Goal)
def p9_11Witnesses := unpackWitnesses p9_11Stock []
def p9_11Cuts : List Bound := [p9_9Fact, p9_10Fact]
def p9_11Links : DagLinks := dagLookupLinks 0xccc3 0x14d911 4 2 5 2 0 3
def p9_11Data : Forest := fun i => decodeNode 1 6 0x26922 i
def p9_11States := dagTrace p9_11Mask p9_11Stock 3 p9_11Data
def p9_11MoveCert : List (DagMoveRecord 256) := []
def p9_11Moves := dagMoves p9_11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_11Autos : DagMovesOK p9_11Mask p9_11Goal 256 p9_11Moves := dagMovesOfCheck (by decide +kernel)
def p9_11Sample : DagSample := (0x18481e00078480600,4)
def p9_11Tags := dagTraceTags p9_11Mask 4 (dagTagBases p9_11Stock 0xa05a5 0x90669 4) 3 p9_11Data
def p9_11Check := dagCheckNode p9_11Mask p9_11Goal none (dagKnownCloses p9_11Goal p9_11Cuts) 3 p9_11States p9_11Moves p9_11Links p9_11Sample p9_11Tags
def p9_11RootAt (token : Nat) : Bool :=
  let s := rootState p9_11Stock 3 token
  !dagAllowedRoot p9_11Witnesses s.2.1 || dagLocal p9_11Mask p9_11Goal none (dagKnownCloses p9_11Goal p9_11Cuts) s ||
  dagRef 3 p9_11States p9_11Moves p9_11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_11RootAll_0 : treeBlock 0 32 p9_11RootAt = true := by decide +kernel
theorem p9_11RootAll : treeBlock 0 32 p9_11RootAt = true := p9_11RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_11NodeAll_0 : treeBlock 0 3 p9_11Check = true := by decide +kernel
theorem p9_11NodeAll : treeBlock 0 3 p9_11Check = true := p9_11NodeAll_0
theorem p9_11Roots : dagCheckRoots p9_11Mask p9_11Goal none (dagKnownCloses p9_11Goal p9_11Cuts) p9_11Witnesses (dagRef 3 p9_11States p9_11Moves p9_11Links 0) p9_11Stock 3 = true := p9_11RootAll
theorem p9_11Known : Known p9_11Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p9_10Lower) p9_9Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_11Lower : Lower p9_11Mask p9_11Stock p9_11Goal 4 := by
  apply lowerDag _ _ _ _ p9_11Autos _ _ _ p9_11Known _ p9_11Roots p9_11NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p9_11Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p11_11Mask : Word := 0x5816b
abbrev p11_11Goal : Word := targetWord &&& p11_11Mask
def p11_11Stock := projectDAGStock p11_11Mask sBase [0, 1, 3, 5, 6, 8]
def p11_11Fact : Bound := (p11_11Mask,p11_11Stock,6,p11_11Goal)
def p11_11Witnesses := unpackWitnesses p11_11Stock []
def p11_11Cuts : List Bound := [p11_9Fact, p9_11Fact, p10_9Fact, p9_10Fact, p9_9Fact]
def p11_11Links : DagLinks := dagLookupLinks 0xa20a20a20a20a20a20a20a20a20a20a20a20a20a20a20a20a20a019e19a29819619229209209018e18e08e08e08e08e08e08e08c18a18818618608418408218208208208208207c37c07a17817807617417406866425e35c15825424c44c04633e42c9282261260222201010 0x463288a05110ca218144262882c61018d1fb143e01c7a650f0049d98e3a31c74c50e4071c98eb66206e628e0021b8083701c6c050d98a1ab1e3463466c50c8d01899a300405e068b807169942c03456038a8ca14b14280284e63a980a8e3152531d486388c0a9131421334400507cc74f0151d0282c0244a4b0e3101b31d28628680a8c80f1801d2e03858020a80e9401126668498a4880f103281e07e380f8681e8c03b1606e280d8481a880330e05e180b828168402b0603e08078080e8001b 12 5 12 7 0 6
def p11_11Data : Forest := fun i => decodeNode 6 17 0x328d8146aca34051a628cf18658d31c51881cb9945a04a56392628898ebc0218038ae284b1e218d10c508340419a201010068781c3d941c0d0e03873283714180a0c63a582a2d8e94c70a0545628219a100a0863a382a1c140f880663a302a180f0c07460383008180e8a04456682629080f04ca0107e003e001e800ec006e0036001a800cc005e002e0016800ac003e001e000e8006c0 i
def p11_11States := dagTrace p11_11Mask p11_11Stock 5 p11_11Data
def p11_11MoveCert : List (DagMoveRecord 256) := []
def p11_11Moves := dagMoves p11_11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_11Autos : DagMovesOK p11_11Mask p11_11Goal 256 p11_11Moves := dagMovesOfCheck (by decide +kernel)
def p11_11Sample : DagSample := (0xc12080140605078041001078482001040141012078000c05080480600018480c01018041e05,17)
def p11_11Tags := dagTraceTags p11_11Mask 17 (dagTagBases p11_11Stock 0x2125034066168c24a184823496 0xa63584641440ab2862688401a 17) 5 p11_11Data
def p11_11Check := dagCheckNode p11_11Mask p11_11Goal none (dagKnownCloses p11_11Goal p11_11Cuts) 71 p11_11States p11_11Moves p11_11Links p11_11Sample p11_11Tags
def p11_11RootAt (token : Nat) : Bool :=
  let s := rootState p11_11Stock 5 token
  !dagAllowedRoot p11_11Witnesses s.2.1 || dagLocal p11_11Mask p11_11Goal none (dagKnownCloses p11_11Goal p11_11Cuts) s ||
  dagRef 71 p11_11States p11_11Moves p11_11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_11RootAll_0 : treeBlock 0 64 p11_11RootAt = true := by decide +kernel
theorem p11_11RootAll : treeBlock 0 64 p11_11RootAt = true := p11_11RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_11NodeAll_0 : treeBlock 0 16 p11_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_11NodeAll_16 : treeBlock 16 16 p11_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_11NodeAll_32 : treeBlock 32 16 p11_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_11NodeAll_48 : treeBlock 48 16 p11_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_11NodeAll_64 : treeBlock 64 7 p11_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_11NodeAll_m1_0 : treeBlock 0 32 p11_11Check = true := @treeBlock_merge 0 16 16 p11_11Check p11_11NodeAll_0 p11_11NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_11NodeAll_m1_32 : treeBlock 32 32 p11_11Check = true := @treeBlock_merge 32 16 16 p11_11Check p11_11NodeAll_32 p11_11NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_11NodeAll_m2_0 : treeBlock 0 64 p11_11Check = true := @treeBlock_merge 0 32 32 p11_11Check p11_11NodeAll_m1_0 p11_11NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_11NodeAll_m3_0 : treeBlock 0 71 p11_11Check = true := @treeBlock_merge 0 64 7 p11_11Check p11_11NodeAll_m2_0 p11_11NodeAll_64
theorem p11_11NodeAll : treeBlock 0 71 p11_11Check = true := p11_11NodeAll_m3_0
theorem p11_11Roots : dagCheckRoots p11_11Mask p11_11Goal none (dagKnownCloses p11_11Goal p11_11Cuts) p11_11Witnesses (dagRef 71 p11_11States p11_11Moves p11_11Links 0) p11_11Stock 5 = true := p11_11RootAll
theorem p11_11Known : Known p11_11Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p9_9Lower) p9_10Lower) p10_9Lower) p9_11Lower) p11_9Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_11Lower : Lower p11_11Mask p11_11Stock p11_11Goal 6 := by
  apply lowerDag _ _ _ _ p11_11Autos _ _ _ p11_11Known _ p11_11Roots p11_11NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p11_11Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p10_13Mask : Word := 0x681a0
abbrev p10_13Goal : Word := targetWord &&& p10_13Mask
def p10_13Stock := projectDAGStock p10_13Mask sBase [1, 3, 5, 7, 8]
def p10_13Fact : Bound := (p10_13Mask,p10_13Stock,4,p10_13Goal)
def p10_13Witnesses := unpackWitnesses p10_13Stock []
def p10_13Cuts : List Bound := [p10_9Fact, p10_12Fact]
def p10_13Links : DagLinks := dagLookupLinks 0xccc3 0x14d911 4 2 5 2 0 3
def p10_13Data : Forest := fun i => decodeNode 1 6 0x26922 i
def p10_13States := dagTrace p10_13Mask p10_13Stock 3 p10_13Data
def p10_13MoveCert : List (DagMoveRecord 256) := []
def p10_13Moves := dagMoves p10_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_13Autos : DagMovesOK p10_13Mask p10_13Goal 256 p10_13Moves := dagMovesOfCheck (by decide +kernel)
def p10_13Sample : DagSample := (0x40481e05078481005,4)
def p10_13Tags := dagTraceTags p10_13Mask 4 (dagTagBases p10_13Stock 0xa05a5 0x90669 4) 3 p10_13Data
def p10_13Check := dagCheckNode p10_13Mask p10_13Goal none (dagKnownCloses p10_13Goal p10_13Cuts) 3 p10_13States p10_13Moves p10_13Links p10_13Sample p10_13Tags
def p10_13RootAt (token : Nat) : Bool :=
  let s := rootState p10_13Stock 3 token
  !dagAllowedRoot p10_13Witnesses s.2.1 || dagLocal p10_13Mask p10_13Goal none (dagKnownCloses p10_13Goal p10_13Cuts) s ||
  dagRef 3 p10_13States p10_13Moves p10_13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_13RootAll_0 : treeBlock 0 32 p10_13RootAt = true := by decide +kernel
theorem p10_13RootAll : treeBlock 0 32 p10_13RootAt = true := p10_13RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_13NodeAll_0 : treeBlock 0 3 p10_13Check = true := by decide +kernel
theorem p10_13NodeAll : treeBlock 0 3 p10_13Check = true := p10_13NodeAll_0
theorem p10_13Roots : dagCheckRoots p10_13Mask p10_13Goal none (dagKnownCloses p10_13Goal p10_13Cuts) p10_13Witnesses (dagRef 3 p10_13States p10_13Moves p10_13Links 0) p10_13Stock 3 = true := p10_13RootAll
theorem p10_13Known : Known p10_13Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p10_12Lower) p10_9Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_13Lower : Lower p10_13Mask p10_13Stock p10_13Goal 4 := by
  apply lowerDag _ _ _ _ p10_13Autos _ _ _ p10_13Known _ p10_13Roots p10_13NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p10_13Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p11_13Mask : Word := 0x681ad
abbrev p11_13Goal : Word := targetWord &&& p11_13Mask
def p11_13Stock := projectDAGStock p11_13Mask sBase [0, 1, 3, 5, 7, 8]
def p11_13Fact : Bound := (p11_13Mask,p11_13Stock,6,p11_13Goal)
def p11_13Witnesses := unpackWitnesses p11_13Stock []
def p11_13Cuts : List Bound := [p11_9Fact, p10_13Fact, p9_9Fact, p10_12Fact]
def p11_13Links : DagLinks := dagLookupLinks 0xa20a20a20a20a20a20a20a20a20a20a20a20a20a20a20a20a20a019e19a29629419219018e18e08e08e08e08e08e08e08c18a18a08a08818808618608608608608608037e17e07c17c07a17817807617417406866235e25c15825044c24c04633492c4282261222220201010 0x460288a65110ca218144263482c51018a1fb183e01c7a650f0049d98e3a01c74c50d9881b98a3900870038e0c75b8083701c6c050d98a1ab1e3463466c50c8d018820300345e650b80d1680e2c03456038a80a14b14283283ec549cc75318e2502a4863a8c0a9131421328400684a4b0fb101e31d28628740a8e00f1b01d3403858020c98e9802a2e05058048a98e9401226068498a4880f100281e07e380f8681e8c03b1606e280d8481a880330e05e180b828168402b0603e08078080e8001b 12 5 12 7 0 6
def p11_13Data : Forest := fun i => decodeNode 6 17 0x28d9946aca34051a634cf14678a32c61881cc1945e04a76393628840436c758038ae284b1e218d10c5083404020200d1065078343c0e1e0d0e0387028371418ca0c63a5b1c2c1516c74a05456282194100d08c403b1d1c150e078703a381c1d8e8c0a860503012198e8a048506826290c0f060a0107e003e001e800ec006e0036001a800cc005e002e0016800ac003e001e000e8006c0 i
def p11_13States := dagTrace p11_13Mask p11_13Stock 5 p11_13Data
def p11_13MoveCert : List (DagMoveRecord 256) := []
def p11_13Moves := dagMoves p11_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_13Autos : DagMovesOK p11_13Mask p11_13Goal 256 p11_13Moves := dagMovesOfCheck (by decide +kernel)
def p11_13Sample : DagSample := (0x4120781c06070400022000784822070180006120781404000884810050404804070401c1e00,17)
def p11_13Tags := dagTraceTags p11_13Mask 17 (dagTagBases p11_13Stock 0x21250c4061968c24a1892c3241 0xc63514644440a728440354344 17) 5 p11_13Data
def p11_13Check := dagCheckNode p11_13Mask p11_13Goal none (dagKnownCloses p11_13Goal p11_13Cuts) 71 p11_13States p11_13Moves p11_13Links p11_13Sample p11_13Tags
def p11_13RootAt (token : Nat) : Bool :=
  let s := rootState p11_13Stock 5 token
  !dagAllowedRoot p11_13Witnesses s.2.1 || dagLocal p11_13Mask p11_13Goal none (dagKnownCloses p11_13Goal p11_13Cuts) s ||
  dagRef 71 p11_13States p11_13Moves p11_13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_13RootAll_0 : treeBlock 0 64 p11_13RootAt = true := by decide +kernel
theorem p11_13RootAll : treeBlock 0 64 p11_13RootAt = true := p11_13RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_13NodeAll_0 : treeBlock 0 16 p11_13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_13NodeAll_16 : treeBlock 16 16 p11_13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_13NodeAll_32 : treeBlock 32 16 p11_13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_13NodeAll_48 : treeBlock 48 16 p11_13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_13NodeAll_64 : treeBlock 64 7 p11_13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_13NodeAll_m1_0 : treeBlock 0 32 p11_13Check = true := @treeBlock_merge 0 16 16 p11_13Check p11_13NodeAll_0 p11_13NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_13NodeAll_m1_32 : treeBlock 32 32 p11_13Check = true := @treeBlock_merge 32 16 16 p11_13Check p11_13NodeAll_32 p11_13NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_13NodeAll_m2_0 : treeBlock 0 64 p11_13Check = true := @treeBlock_merge 0 32 32 p11_13Check p11_13NodeAll_m1_0 p11_13NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_13NodeAll_m3_0 : treeBlock 0 71 p11_13Check = true := @treeBlock_merge 0 64 7 p11_13Check p11_13NodeAll_m2_0 p11_13NodeAll_64
theorem p11_13NodeAll : treeBlock 0 71 p11_13Check = true := p11_13NodeAll_m3_0
theorem p11_13Roots : dagCheckRoots p11_13Mask p11_13Goal none (dagKnownCloses p11_13Goal p11_13Cuts) p11_13Witnesses (dagRef 71 p11_13States p11_13Moves p11_13Links 0) p11_13Stock 5 = true := p11_13RootAll
theorem p11_13Known : Known p11_13Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p10_12Lower) p9_9Lower) p10_13Lower) p11_9Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_13Lower : Lower p11_13Mask p11_13Stock p11_13Goal 6 := by
  apply lowerDag _ _ _ _ p11_13Autos _ _ _ p11_13Known _ p11_13Roots p11_13NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p11_13Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

def p11_15Mask : Word := 0x781ef
abbrev p11_15Goal : Word := targetWord &&& p11_15Mask
def p11_15Stock := projectDAGStock p11_15Mask sBase [0, 1, 3, 5, 6, 7, 8]
def p11_15Fact : Bound := (p11_15Mask,p11_15Stock,7,p11_15Goal)
def p11_15Witnesses := unpackWitnesses p11_15Stock []
def p11_15Cuts : List Bound := [p11_11Fact, p11_13Fact]
def p11_15Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p11_15Data : Forest := fun _ => (0,0)
def p11_15States := dagTrace p11_15Mask p11_15Stock 6 p11_15Data
def p11_15MoveCert : List (DagMoveRecord 256) := []
def p11_15Moves := dagMoves p11_15MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_15Autos : DagMovesOK p11_15Mask p11_15Goal 256 p11_15Moves := dagMovesOfCheck (by decide +kernel)
def p11_15Sample : DagSample := (0,0)
def p11_15Tags : Nat → List DagSignals := fun _ => []
def p11_15Check := dagCheckNode p11_15Mask p11_15Goal none (dagKnownCloses p11_15Goal p11_15Cuts) 0 p11_15States p11_15Moves p11_15Links p11_15Sample p11_15Tags
def p11_15RootAt (token : Nat) : Bool :=
  let s := rootState p11_15Stock 6 token
  !dagAllowedRoot p11_15Witnesses s.2.1 || dagLocal p11_15Mask p11_15Goal none (dagKnownCloses p11_15Goal p11_15Cuts) s ||
  dagRef 0 p11_15States p11_15Moves p11_15Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_15RootAll_0 : treeBlock 0 64 p11_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_15RootAll_64 : treeBlock 64 64 p11_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_15RootAll_m1_0 : treeBlock 0 128 p11_15RootAt = true := @treeBlock_merge 0 64 64 p11_15RootAt p11_15RootAll_0 p11_15RootAll_64
theorem p11_15RootAll : treeBlock 0 128 p11_15RootAt = true := p11_15RootAll_m1_0
theorem p11_15NodeAll : treeBlock 0 0 p11_15Check = true := rfl
theorem p11_15Roots : dagCheckRoots p11_15Mask p11_15Goal none (dagKnownCloses p11_15Goal p11_15Cuts) p11_15Witnesses (dagRef 0 p11_15States p11_15Moves p11_15Links 0) p11_15Stock 6 = true := p11_15RootAll
theorem p11_15Known : Known p11_15Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p11_13Lower) p11_11Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_15Lower : Lower p11_15Mask p11_15Stock p11_15Goal 7 := by
  apply lowerDag _ _ _ _ p11_15Autos _ _ _ p11_15Known _ p11_15Roots p11_15NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p11_15Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p12_9Mask : Word := 0x4a400
abbrev p12_9Goal : Word := targetWord &&& p12_9Mask
def p12_9Stock := projectDAGStock p12_9Mask sBase [2, 3, 5, 8]
def p12_9Fact : Bound := (p12_9Mask,p12_9Stock,3,p12_9Goal)
def p12_9Witnesses := unpackWitnesses p12_9Stock []
def p12_9Cuts : List Bound := []
def p12_9Links : DagLinks := dagLookupLinks 0x20820804 0x74a4b05 6 3 4 3 0 4
def p12_9Data : Forest := fun i => decodeNode 1 5 0xa498a i
def p12_9States := dagTrace p12_9Mask p12_9Stock 2 p12_9Data
def p12_9MoveCert : List (DagMoveRecord 256) := []
def p12_9Moves := dagMoves p12_9MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p12_9Autos : DagMovesOK p12_9Mask p12_9Goal 256 p12_9Moves := dagMovesOfCheck (by decide +kernel)
def p12_9Sample : DagSample := (0x78481a0a,2)
def p12_9Tags := dagTraceTags p12_9Mask 2 (dagTagBases p12_9Stock 0x99 0x69 2) 2 p12_9Data
def p12_9Check := dagCheckNode p12_9Mask p12_9Goal none (dagKnownCloses p12_9Goal p12_9Cuts) 4 p12_9States p12_9Moves p12_9Links p12_9Sample p12_9Tags
def p12_9RootAt (token : Nat) : Bool :=
  let s := rootState p12_9Stock 2 token
  !dagAllowedRoot p12_9Witnesses s.2.1 || dagLocal p12_9Mask p12_9Goal none (dagKnownCloses p12_9Goal p12_9Cuts) s ||
  dagRef 4 p12_9States p12_9Moves p12_9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p12_9RootAll_0 : treeBlock 0 16 p12_9RootAt = true := by decide +kernel
theorem p12_9RootAll : treeBlock 0 16 p12_9RootAt = true := p12_9RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p12_9NodeAll_0 : treeBlock 0 4 p12_9Check = true := by decide +kernel
theorem p12_9NodeAll : treeBlock 0 4 p12_9Check = true := p12_9NodeAll_0
theorem p12_9Roots : dagCheckRoots p12_9Mask p12_9Goal none (dagKnownCloses p12_9Goal p12_9Cuts) p12_9Witnesses (dagRef 4 p12_9States p12_9Moves p12_9Links 0) p12_9Stock 2 = true := p12_9RootAll
theorem p12_9Known : Known p12_9Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p12_9Lower : Lower p12_9Mask p12_9Stock p12_9Goal 3 := by
  apply lowerDag _ _ _ _ p12_9Autos _ _ _ p12_9Known _ p12_9Roots p12_9NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p14_9Mask : Word := 0x4a520
abbrev p14_9Goal : Word := targetWord &&& p14_9Mask
def p14_9Stock := projectDAGStock p14_9Mask sBase [1, 2, 3, 5, 8]
def p14_9Fact : Bound := (p14_9Mask,p14_9Stock,4,p14_9Goal)
def p14_9Witnesses := unpackWitnesses p14_9Stock []
def p14_9Cuts : List Bound := [p10_9Fact, p12_9Fact]
def p14_9Links : DagLinks := dagLookupLinks 0xccc3 0x171a0c 4 2 5 2 0 3
def p14_9Data : Forest := fun i => decodeNode 1 6 0x38a18 i
def p14_9States := dagTrace p14_9Mask p14_9Stock 3 p14_9Data
def p14_9MoveCert : List (DagMoveRecord 256) := []
def p14_9Moves := dagMoves p14_9MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_9Autos : DagMovesOK p14_9Mask p14_9Goal 256 p14_9Moves := dagMovesOfCheck (by decide +kernel)
def p14_9Sample : DagSample := (0x78481005040481e05,4)
def p14_9Tags := dagTraceTags p14_9Mask 4 (dagTagBases p14_9Stock 0xa5a05 0x69906 4) 3 p14_9Data
def p14_9Check := dagCheckNode p14_9Mask p14_9Goal none (dagKnownCloses p14_9Goal p14_9Cuts) 3 p14_9States p14_9Moves p14_9Links p14_9Sample p14_9Tags
def p14_9RootAt (token : Nat) : Bool :=
  let s := rootState p14_9Stock 3 token
  !dagAllowedRoot p14_9Witnesses s.2.1 || dagLocal p14_9Mask p14_9Goal none (dagKnownCloses p14_9Goal p14_9Cuts) s ||
  dagRef 3 p14_9States p14_9Moves p14_9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_9RootAll_0 : treeBlock 0 32 p14_9RootAt = true := by decide +kernel
theorem p14_9RootAll : treeBlock 0 32 p14_9RootAt = true := p14_9RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_9NodeAll_0 : treeBlock 0 3 p14_9Check = true := by decide +kernel
theorem p14_9NodeAll : treeBlock 0 3 p14_9Check = true := p14_9NodeAll_0
theorem p14_9Roots : dagCheckRoots p14_9Mask p14_9Goal none (dagKnownCloses p14_9Goal p14_9Cuts) p14_9Witnesses (dagRef 3 p14_9States p14_9Moves p14_9Links 0) p14_9Stock 3 = true := p14_9RootAll
theorem p14_9Known : Known p14_9Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p12_9Lower) p10_9Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_9Lower : Lower p14_9Mask p14_9Stock p14_9Goal 4 := by
  apply lowerDag _ _ _ _ p14_9Autos _ _ _ p14_9Known _ p14_9Roots p14_9NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p14_9Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p12_11Mask : Word := 0x5ac00
abbrev p12_11Goal : Word := targetWord &&& p12_11Mask
def p12_11Stock := projectDAGStock p12_11Mask sBase [2, 3, 5, 6, 8]
def p12_11Fact : Bound := (p12_11Mask,p12_11Stock,4,p12_11Goal)
def p12_11Witnesses := unpackWitnesses p12_11Stock []
def p12_11Cuts : List Bound := [p12_9Fact, p12_10Fact]
def p12_11Links : DagLinks := dagLookupLinks 0xccc3 0x14d911 4 2 5 2 0 3
def p12_11Data : Forest := fun i => decodeNode 1 6 0x26922 i
def p12_11States := dagTrace p12_11Mask p12_11Stock 3 p12_11Data
def p12_11MoveCert : List (DagMoveRecord 256) := []
def p12_11Moves := dagMoves p12_11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p12_11Autos : DagMovesOK p12_11Mask p12_11Goal 256 p12_11Moves := dagMovesOfCheck (by decide +kernel)
def p12_11Sample : DagSample := (0x68481e0a078481a0a,4)
def p12_11Tags := dagTraceTags p12_11Mask 4 (dagTagBases p12_11Stock 0xa05a5 0x90669 4) 3 p12_11Data
def p12_11Check := dagCheckNode p12_11Mask p12_11Goal none (dagKnownCloses p12_11Goal p12_11Cuts) 3 p12_11States p12_11Moves p12_11Links p12_11Sample p12_11Tags
def p12_11RootAt (token : Nat) : Bool :=
  let s := rootState p12_11Stock 3 token
  !dagAllowedRoot p12_11Witnesses s.2.1 || dagLocal p12_11Mask p12_11Goal none (dagKnownCloses p12_11Goal p12_11Cuts) s ||
  dagRef 3 p12_11States p12_11Moves p12_11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p12_11RootAll_0 : treeBlock 0 32 p12_11RootAt = true := by decide +kernel
theorem p12_11RootAll : treeBlock 0 32 p12_11RootAt = true := p12_11RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p12_11NodeAll_0 : treeBlock 0 3 p12_11Check = true := by decide +kernel
theorem p12_11NodeAll : treeBlock 0 3 p12_11Check = true := p12_11NodeAll_0
theorem p12_11Roots : dagCheckRoots p12_11Mask p12_11Goal none (dagKnownCloses p12_11Goal p12_11Cuts) p12_11Witnesses (dagRef 3 p12_11States p12_11Moves p12_11Links 0) p12_11Stock 3 = true := p12_11RootAll
theorem p12_11Known : Known p12_11Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p12_10Lower) p12_9Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p12_11Lower : Lower p12_11Mask p12_11Stock p12_11Goal 4 := by
  apply lowerDag _ _ _ _ p12_11Autos _ _ _ p12_11Known _ p12_11Roots p12_11NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p12_11Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p14_11Mask : Word := 0x5ad60
abbrev p14_11Goal : Word := targetWord &&& p14_11Mask
def p14_11Stock := projectDAGStock p14_11Mask sBase [1, 2, 3, 5, 6, 8]
def p14_11Fact : Bound := (p14_11Mask,p14_11Stock,6,p14_11Goal)
def p14_11Witnesses := unpackWitnesses p14_11Stock []
def p14_11Cuts : List Bound := [p14_9Fact, p12_11Fact, p10_9Fact, p12_10Fact]
def p14_11Links : DagLinks := dagLookupLinks 0xa20a20a20a20a20a20a20a20a20a20a20a20a20a20a20a20a20a019e19a29629419219018e18e08e08e08e08e08e08e08c18a18a08a08818808618608608608608608037e17e07c17c07a17817807617417406866235e25c15825044c24c04633492c4282261222220201010 0x460288a65110ca218144263482c51018a1fb183e01c7a650f0049d98e3a01c74c50d9881b98a3900870038e0c75b8083701c6c050d98a1ab1e3463466c50c8d018820300345e650b80d1680e2c03456038a80a14b14283283ec549cc75318e2502a4863a8c0a9131421328400684a4b0fb101e31d28628740a8e00f1b01d3403858020c98e9802a2e05058048a98e9401226068498a4880f100281e07e380f8681e8c03b1606e280d8481a880330e05e180b828168402b0603e08078080e8001b 12 5 12 7 0 6
def p14_11Data : Forest := fun i => decodeNode 6 17 0x28d9946aca34051a634cf14678a32c61881cc1945e04a76393628840436c758038ae284b1e218d10c5083404020200d1065078343c0e1e0d0e0387028371418ca0c63a5b1c2c1516c74a05456282194100d08c403b1d1c150e078703a381c1d8e8c0a860503012198e8a048506826290c0f060a0107e003e001e800ec006e0036001a800cc005e002e0016800ac003e001e000e8006c0 i
def p14_11States := dagTrace p14_11Mask p14_11Stock 5 p14_11Data
def p14_11MoveCert : List (DagMoveRecord 256) := []
def p14_11Moves := dagMoves p14_11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_11Autos : DagMovesOK p14_11Mask p14_11Goal 256 p14_11Moves := dagMovesOfCheck (by decide +kernel)
def p14_11Sample : DagSample := (0xc120782c100b06814200507848200b040141012078280c05080481a0a068480c0b0682c1e05,17)
def p14_11Tags := dagTraceTags p14_11Mask 17 (dagTagBases p14_11Stock 0x21250c4061968c24a1892c3241 0xc63514644440a728440354344 17) 5 p14_11Data
def p14_11Check := dagCheckNode p14_11Mask p14_11Goal none (dagKnownCloses p14_11Goal p14_11Cuts) 71 p14_11States p14_11Moves p14_11Links p14_11Sample p14_11Tags
def p14_11RootAt (token : Nat) : Bool :=
  let s := rootState p14_11Stock 5 token
  !dagAllowedRoot p14_11Witnesses s.2.1 || dagLocal p14_11Mask p14_11Goal none (dagKnownCloses p14_11Goal p14_11Cuts) s ||
  dagRef 71 p14_11States p14_11Moves p14_11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_11RootAll_0 : treeBlock 0 64 p14_11RootAt = true := by decide +kernel
theorem p14_11RootAll : treeBlock 0 64 p14_11RootAt = true := p14_11RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_11NodeAll_0 : treeBlock 0 16 p14_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_11NodeAll_16 : treeBlock 16 16 p14_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_11NodeAll_32 : treeBlock 32 16 p14_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_11NodeAll_48 : treeBlock 48 16 p14_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_11NodeAll_64 : treeBlock 64 7 p14_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_11NodeAll_m1_0 : treeBlock 0 32 p14_11Check = true := @treeBlock_merge 0 16 16 p14_11Check p14_11NodeAll_0 p14_11NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_11NodeAll_m1_32 : treeBlock 32 32 p14_11Check = true := @treeBlock_merge 32 16 16 p14_11Check p14_11NodeAll_32 p14_11NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_11NodeAll_m2_0 : treeBlock 0 64 p14_11Check = true := @treeBlock_merge 0 32 32 p14_11Check p14_11NodeAll_m1_0 p14_11NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_11NodeAll_m3_0 : treeBlock 0 71 p14_11Check = true := @treeBlock_merge 0 64 7 p14_11Check p14_11NodeAll_m2_0 p14_11NodeAll_64
theorem p14_11NodeAll : treeBlock 0 71 p14_11Check = true := p14_11NodeAll_m3_0
theorem p14_11Roots : dagCheckRoots p14_11Mask p14_11Goal none (dagKnownCloses p14_11Goal p14_11Cuts) p14_11Witnesses (dagRef 71 p14_11States p14_11Moves p14_11Links 0) p14_11Stock 5 = true := p14_11RootAll
theorem p14_11Known : Known p14_11Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p12_10Lower) p10_9Lower) p12_11Lower) p14_9Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_11Lower : Lower p14_11Mask p14_11Stock p14_11Goal 6 := by
  apply lowerDag _ _ _ _ p14_11Autos _ _ _ p14_11Known _ p14_11Roots p14_11NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p14_11Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

def p15_15Mask : Word := 0x7bdef
abbrev p15_15Goal : Word := targetWord &&& p15_15Mask
def p15_15Stock := projectDAGStock p15_15Mask sBase [0, 1, 2, 3, 5, 6, 7, 8]
def p15_15Fact : Bound := (p15_15Mask,p15_15Stock,8,p15_15Goal)
def p15_15Witnesses := unpackWitnesses p15_15Stock []
def p15_15Cuts : List Bound := [p15_14Fact, p11_15Fact, p14_11Fact]
def p15_15Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p15_15Data : Forest := fun _ => (0,0)
def p15_15States := dagTrace p15_15Mask p15_15Stock 7 p15_15Data
def p15_15MoveCert : List (DagMoveRecord 256) := []
def p15_15Moves := dagMoves p15_15MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15Autos : DagMovesOK p15_15Mask p15_15Goal 256 p15_15Moves := dagMovesOfCheck (by decide +kernel)
def p15_15Sample : DagSample := (0,0)
def p15_15Tags : Nat → List DagSignals := fun _ => []
def p15_15Check := dagCheckNode p15_15Mask p15_15Goal none (dagKnownCloses p15_15Goal p15_15Cuts) 0 p15_15States p15_15Moves p15_15Links p15_15Sample p15_15Tags
def p15_15RootAt (token : Nat) : Bool :=
  let s := rootState p15_15Stock 7 token
  !dagAllowedRoot p15_15Witnesses s.2.1 || dagLocal p15_15Mask p15_15Goal none (dagKnownCloses p15_15Goal p15_15Cuts) s ||
  dagRef 0 p15_15States p15_15Moves p15_15Links 0 token s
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
theorem p15_15NodeAll : treeBlock 0 0 p15_15Check = true := rfl
theorem p15_15Roots : dagCheckRoots p15_15Mask p15_15Goal none (dagKnownCloses p15_15Goal p15_15Cuts) p15_15Witnesses (dagRef 0 p15_15States p15_15Moves p15_15Links 0) p15_15Stock 7 = true := p15_15RootAll
theorem p15_15Known : Known p15_15Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p14_11Lower) p11_15Lower) p15_14Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_15Lower : Lower p15_15Mask p15_15Stock p15_15Goal 8 := by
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
    rcases h with rfl | rfl | rfl <;> decide +kernel

def p25_9Mask : Word := 0x948009
abbrev p25_9Goal : Word := targetWord &&& p25_9Mask
def p25_9Stock := projectDAGStock p25_9Mask sBase [0, 3, 4, 5, 8]
def p25_9Fact : Bound := (p25_9Mask,p25_9Stock,4,p25_9Goal)
def p25_9Witnesses := unpackWitnesses p25_9Stock []
def p25_9Cuts : List Bound := [p9_9Fact]
def p25_9Links : DagLinks := dagLookupLinks 0x882 0x198b 4 2 5 2 0 3
def p25_9Data : Forest := fun i => decodeNode 1 6 0x996 i
def p25_9States := dagTrace p25_9Mask p25_9Stock 3 p25_9Data
def p25_9MoveCert : List (DagMoveRecord 256) := []
def p25_9Moves := dagMoves p25_9MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_9Autos : DagMovesOK p25_9Mask p25_9Goal 256 p25_9Moves := dagMovesOfCheck (by decide +kernel)
def p25_9Sample : DagSample := (0x78001e12018001e14,4)
def p25_9Tags := dagTraceTags p25_9Mask 4 (dagTagBases p25_9Stock 0x4b14a 0x2d0d2 4) 3 p25_9Data
def p25_9Check := dagCheckNode p25_9Mask p25_9Goal none (dagKnownCloses p25_9Goal p25_9Cuts) 2 p25_9States p25_9Moves p25_9Links p25_9Sample p25_9Tags
def p25_9RootAt (token : Nat) : Bool :=
  let s := rootState p25_9Stock 3 token
  !dagAllowedRoot p25_9Witnesses s.2.1 || dagLocal p25_9Mask p25_9Goal none (dagKnownCloses p25_9Goal p25_9Cuts) s ||
  dagRef 2 p25_9States p25_9Moves p25_9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_9RootAll_0 : treeBlock 0 32 p25_9RootAt = true := by decide +kernel
theorem p25_9RootAll : treeBlock 0 32 p25_9RootAt = true := p25_9RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_9NodeAll_0 : treeBlock 0 2 p25_9Check = true := by decide +kernel
theorem p25_9NodeAll : treeBlock 0 2 p25_9Check = true := p25_9NodeAll_0
theorem p25_9Roots : dagCheckRoots p25_9Mask p25_9Goal none (dagKnownCloses p25_9Goal p25_9Cuts) p25_9Witnesses (dagRef 2 p25_9States p25_9Moves p25_9Links 0) p25_9Stock 3 = true := p25_9RootAll
theorem p25_9Known : Known p25_9Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p9_9Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_9Lower : Lower p25_9Mask p25_9Stock p25_9Goal 4 := by
  apply lowerDag _ _ _ _ p25_9Autos _ _ _ p25_9Known _ p25_9Roots p25_9NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p25_9Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p25_11Mask : Word := 0xb5800b
abbrev p25_11Goal : Word := targetWord &&& p25_11Mask
def p25_11Stock := projectDAGStock p25_11Mask sBase [0, 3, 4, 5, 6, 8]
def p25_11Fact : Bound := (p25_11Mask,p25_11Stock,5,p25_11Goal)
def p25_11Witnesses := unpackWitnesses p25_11Stock []
def p25_11Cuts : List Bound := [p25_9Fact, p9_11Fact, p25_10Fact]
def p25_11Links : DagLinks := dagLookupLinks 0xcc61 0xb1e41a023 4 2 10 2 0 3
def p25_11Data : Forest := fun i => decodeNode 1 11 0x18f41a846 i
def p25_11States := dagTrace p25_11Mask p25_11Stock 4 p25_11Data
def p25_11MoveCert : List (DagMoveRecord 256) := []
def p25_11Moves := dagMoves p25_11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_11Autos : DagMovesOK p25_11Mask p25_11Goal 256 p25_11Moves := dagMovesOfCheck (by decide +kernel)
def p25_11Sample : DagSample := (0x612018001e120185c1e14,5)
def p25_11Tags := dagTraceTags p25_11Mask 5 (dagTagBases p25_11Stock 0x2c048e88 0x340280ba 5) 4 p25_11Data
def p25_11Check := dagCheckNode p25_11Mask p25_11Goal none (dagKnownCloses p25_11Goal p25_11Cuts) 3 p25_11States p25_11Moves p25_11Links p25_11Sample p25_11Tags
def p25_11RootAt (token : Nat) : Bool :=
  let s := rootState p25_11Stock 4 token
  !dagAllowedRoot p25_11Witnesses s.2.1 || dagLocal p25_11Mask p25_11Goal none (dagKnownCloses p25_11Goal p25_11Cuts) s ||
  dagRef 3 p25_11States p25_11Moves p25_11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_11RootAll_0 : treeBlock 0 64 p25_11RootAt = true := by decide +kernel
theorem p25_11RootAll : treeBlock 0 64 p25_11RootAt = true := p25_11RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_11NodeAll_0 : treeBlock 0 3 p25_11Check = true := by decide +kernel
theorem p25_11NodeAll : treeBlock 0 3 p25_11Check = true := p25_11NodeAll_0
theorem p25_11Roots : dagCheckRoots p25_11Mask p25_11Goal none (dagKnownCloses p25_11Goal p25_11Cuts) p25_11Witnesses (dagRef 3 p25_11States p25_11Moves p25_11Links 0) p25_11Stock 4 = true := p25_11RootAll
theorem p25_11Known : Known p25_11Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p25_10Lower) p9_11Lower) p25_9Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_11Lower : Lower p25_11Mask p25_11Stock p25_11Goal 5 := by
  apply lowerDag _ _ _ _ p25_11Autos _ _ _ p25_11Known _ p25_11Roots p25_11NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p25_11Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel

def p27_9Mask : Word := 0x948129
abbrev p27_9Goal : Word := targetWord &&& p27_9Mask
def p27_9Stock := projectDAGStock p27_9Mask sBase [0, 1, 3, 4, 5, 8]
def p27_9Fact : Bound := (p27_9Mask,p27_9Stock,5,p27_9Goal)
def p27_9Witnesses := unpackWitnesses p27_9Stock []
def p27_9Cuts : List Bound := [p11_9Fact, p25_9Fact]
def p27_9Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p27_9Data : Forest := fun _ => (0,0)
def p27_9States := dagTrace p27_9Mask p27_9Stock 4 p27_9Data
def p27_9MoveCert : List (DagMoveRecord 256) := []
def p27_9Moves := dagMoves p27_9MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_9Autos : DagMovesOK p27_9Mask p27_9Goal 256 p27_9Moves := dagMovesOfCheck (by decide +kernel)
def p27_9Sample : DagSample := (0,0)
def p27_9Tags : Nat → List DagSignals := fun _ => []
def p27_9Check := dagCheckNode p27_9Mask p27_9Goal none (dagKnownCloses p27_9Goal p27_9Cuts) 0 p27_9States p27_9Moves p27_9Links p27_9Sample p27_9Tags
def p27_9RootAt (token : Nat) : Bool :=
  let s := rootState p27_9Stock 4 token
  !dagAllowedRoot p27_9Witnesses s.2.1 || dagLocal p27_9Mask p27_9Goal none (dagKnownCloses p27_9Goal p27_9Cuts) s ||
  dagRef 0 p27_9States p27_9Moves p27_9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_9RootAll_0 : treeBlock 0 64 p27_9RootAt = true := by decide +kernel
theorem p27_9RootAll : treeBlock 0 64 p27_9RootAt = true := p27_9RootAll_0
theorem p27_9NodeAll : treeBlock 0 0 p27_9Check = true := rfl
theorem p27_9Roots : dagCheckRoots p27_9Mask p27_9Goal none (dagKnownCloses p27_9Goal p27_9Cuts) p27_9Witnesses (dagRef 0 p27_9States p27_9Moves p27_9Links 0) p27_9Stock 4 = true := p27_9RootAll
theorem p27_9Known : Known p27_9Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p25_9Lower) p11_9Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_9Lower : Lower p27_9Mask p27_9Stock p27_9Goal 5 := by
  apply lowerDag _ _ _ _ p27_9Autos _ _ _ p27_9Known _ p27_9Roots p27_9NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p27_9Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p26_9Mask : Word := 0x948120
abbrev p26_9Goal : Word := targetWord &&& p26_9Mask
def p26_9Stock := projectDAGStock p26_9Mask sBase [1, 3, 4, 5, 8]
def p26_9Fact : Bound := (p26_9Mask,p26_9Stock,4,p26_9Goal)
def p26_9Witnesses := unpackWitnesses p26_9Stock []
def p26_9Cuts : List Bound := [p10_9Fact]
def p26_9Links : DagLinks := dagLookupLinks 0x882 0x198b 4 2 5 2 0 3
def p26_9Data : Forest := fun i => decodeNode 1 6 0x996 i
def p26_9States := dagTrace p26_9Mask p26_9Stock 3 p26_9Data
def p26_9MoveCert : List (DagMoveRecord 256) := []
def p26_9Moves := dagMoves p26_9MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_9Autos : DagMovesOK p26_9Mask p26_9Goal 256 p26_9Moves := dagMovesOfCheck (by decide +kernel)
def p26_9Sample : DagSample := (0x78141e12040141e14,4)
def p26_9Tags := dagTraceTags p26_9Mask 4 (dagTagBases p26_9Stock 0x4b14a 0x2d0d2 4) 3 p26_9Data
def p26_9Check := dagCheckNode p26_9Mask p26_9Goal none (dagKnownCloses p26_9Goal p26_9Cuts) 2 p26_9States p26_9Moves p26_9Links p26_9Sample p26_9Tags
def p26_9RootAt (token : Nat) : Bool :=
  let s := rootState p26_9Stock 3 token
  !dagAllowedRoot p26_9Witnesses s.2.1 || dagLocal p26_9Mask p26_9Goal none (dagKnownCloses p26_9Goal p26_9Cuts) s ||
  dagRef 2 p26_9States p26_9Moves p26_9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_9RootAll_0 : treeBlock 0 32 p26_9RootAt = true := by decide +kernel
theorem p26_9RootAll : treeBlock 0 32 p26_9RootAt = true := p26_9RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_9NodeAll_0 : treeBlock 0 2 p26_9Check = true := by decide +kernel
theorem p26_9NodeAll : treeBlock 0 2 p26_9Check = true := p26_9NodeAll_0
theorem p26_9Roots : dagCheckRoots p26_9Mask p26_9Goal none (dagKnownCloses p26_9Goal p26_9Cuts) p26_9Witnesses (dagRef 2 p26_9States p26_9Moves p26_9Links 0) p26_9Stock 3 = true := p26_9RootAll
theorem p26_9Known : Known p26_9Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p10_9Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_9Lower : Lower p26_9Mask p26_9Stock p26_9Goal 4 := by
  apply lowerDag _ _ _ _ p26_9Autos _ _ _ p26_9Known _ p26_9Roots p26_9NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p26_9Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p27_11Mask : Word := 0xb5816b
abbrev p27_11Goal : Word := targetWord &&& p27_11Mask
def p27_11Stock := projectDAGStock p27_11Mask sBase [0, 1, 3, 4, 5, 6, 8]
def p27_11Fact : Bound := (p27_11Mask,p27_11Stock,7,p27_11Goal)
def p27_11Witnesses := unpackWitnesses p27_11Stock []
def p27_11Cuts : List Bound := [p25_11Fact, p11_11Fact, p27_9Fact, p26_9Fact, p9_11Fact, p25_10Fact, p10_9Fact]
def p27_11Links : DagLinks := dagLookupLinks 0xb02c0b02c0b02c0b02c0b02c0b02c0b0293a0671986519424188a11842017c5d27057558560581243905910404 0x898e420a200391334859a40cd1f038f01c7d953cc51a038c81c5c143a0a1c020b0106f1034ca99628c01e5c092c0a15c80a3284c1a240a11c6c86293f101c0a0dc6c66292f1014c78906440291c140c044501026200c3b8419c10ae0037 10 4 11 6 0 5
def p27_11Data : Forest := fun i => decodeNode 5 16 0x669566946693654f628f050a020ac4086548628803c802480507c804650406840504c6c3c523c4030503c6c2c522c40263c206420522050202220102c4010ee00ce00ae006e0 i
def p27_11States := dagTrace p27_11Mask p27_11Stock 6 p27_11Data
def p27_11MoveCert : List (DagMoveRecord 256) := []
def p27_11Moves := dagMoves p27_11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_11Autos : DagMovesOK p27_11Mask p27_11Goal 256 p27_11Moves := dagMovesOfCheck (by decide +kernel)
def p27_11Sample : DagSample := (0x612078040c00018001e000784806010300420150781410050405c0c05080481e140185c0c15,17)
def p27_11Tags := dagTraceTags p27_11Mask 17 (dagTagBases p27_11Stock 0x420a90e0270d40093c202001a0f600 0x491888632988400002663084e32402 17) 6 p27_11Data
def p27_11Check := dagCheckNode p27_11Mask p27_11Goal none (dagKnownCloses p27_11Goal p27_11Cuts) 35 p27_11States p27_11Moves p27_11Links p27_11Sample p27_11Tags
def p27_11RootAt (token : Nat) : Bool :=
  let s := rootState p27_11Stock 6 token
  !dagAllowedRoot p27_11Witnesses s.2.1 || dagLocal p27_11Mask p27_11Goal none (dagKnownCloses p27_11Goal p27_11Cuts) s ||
  dagRef 35 p27_11States p27_11Moves p27_11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_11RootAll_0 : treeBlock 0 64 p27_11RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_11RootAll_64 : treeBlock 64 64 p27_11RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_11RootAll_m1_0 : treeBlock 0 128 p27_11RootAt = true := @treeBlock_merge 0 64 64 p27_11RootAt p27_11RootAll_0 p27_11RootAll_64
theorem p27_11RootAll : treeBlock 0 128 p27_11RootAt = true := p27_11RootAll_m1_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_11NodeAll_0 : treeBlock 0 16 p27_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_11NodeAll_16 : treeBlock 16 16 p27_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_11NodeAll_32 : treeBlock 32 3 p27_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_11NodeAll_m1_0 : treeBlock 0 32 p27_11Check = true := @treeBlock_merge 0 16 16 p27_11Check p27_11NodeAll_0 p27_11NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_11NodeAll_m2_0 : treeBlock 0 35 p27_11Check = true := @treeBlock_merge 0 32 3 p27_11Check p27_11NodeAll_m1_0 p27_11NodeAll_32
theorem p27_11NodeAll : treeBlock 0 35 p27_11Check = true := p27_11NodeAll_m2_0
theorem p27_11Roots : dagCheckRoots p27_11Mask p27_11Goal none (dagKnownCloses p27_11Goal p27_11Cuts) p27_11Witnesses (dagRef 35 p27_11States p27_11Moves p27_11Links 0) p27_11Stock 6 = true := p27_11RootAll
theorem p27_11Known : Known p27_11Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p10_9Lower) p25_10Lower) p9_11Lower) p26_9Lower) p27_9Lower) p11_11Lower) p25_11Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_11Lower : Lower p27_11Mask p27_11Stock p27_11Goal 7 := by
  apply lowerDag _ _ _ _ p27_11Autos _ _ _ p27_11Known _ p27_11Roots p27_11NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p27_11Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p26_12Mask : Word := 0xc60180
abbrev p26_12Goal : Word := targetWord &&& p26_12Mask
def p26_12Stock := projectDAGStock p26_12Mask sBase [1, 3, 4, 7, 8]
def p26_12Fact : Bound := (p26_12Mask,p26_12Stock,4,p26_12Goal)
def p26_12Witnesses := unpackWitnesses p26_12Stock []
def p26_12Cuts : List Bound := [p10_12Fact]
def p26_12Links : DagLinks := dagLookupLinks 0x882 0x198b 4 2 5 2 0 3
def p26_12Data : Forest := fun i => decodeNode 1 6 0x996 i
def p26_12States := dagTrace p26_12Mask p26_12Stock 3 p26_12Data
def p26_12MoveCert : List (DagMoveRecord 256) := []
def p26_12Moves := dagMoves p26_12MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_12Autos : DagMovesOK p26_12Mask p26_12Goal 256 p26_12Moves := dagMovesOfCheck (by decide +kernel)
def p26_12Sample : DagSample := (0x881c22120401c2216,4)
def p26_12Tags := dagTraceTags p26_12Mask 4 (dagTagBases p26_12Stock 0x4b14a 0x2d0d2 4) 3 p26_12Data
def p26_12Check := dagCheckNode p26_12Mask p26_12Goal none (dagKnownCloses p26_12Goal p26_12Cuts) 2 p26_12States p26_12Moves p26_12Links p26_12Sample p26_12Tags
def p26_12RootAt (token : Nat) : Bool :=
  let s := rootState p26_12Stock 3 token
  !dagAllowedRoot p26_12Witnesses s.2.1 || dagLocal p26_12Mask p26_12Goal none (dagKnownCloses p26_12Goal p26_12Cuts) s ||
  dagRef 2 p26_12States p26_12Moves p26_12Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_12RootAll_0 : treeBlock 0 32 p26_12RootAt = true := by decide +kernel
theorem p26_12RootAll : treeBlock 0 32 p26_12RootAt = true := p26_12RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_12NodeAll_0 : treeBlock 0 2 p26_12Check = true := by decide +kernel
theorem p26_12NodeAll : treeBlock 0 2 p26_12Check = true := p26_12NodeAll_0
theorem p26_12Roots : dagCheckRoots p26_12Mask p26_12Goal none (dagKnownCloses p26_12Goal p26_12Cuts) p26_12Witnesses (dagRef 2 p26_12States p26_12Moves p26_12Links 0) p26_12Stock 3 = true := p26_12RootAll
theorem p26_12Known : Known p26_12Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p10_12Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_12Lower : Lower p26_12Mask p26_12Stock p26_12Goal 4 := by
  apply lowerDag _ _ _ _ p26_12Autos _ _ _ p26_12Known _ p26_12Roots p26_12NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p26_12Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p26_13Mask : Word := 0xd681a0
abbrev p26_13Goal : Word := targetWord &&& p26_13Mask
def p26_13Stock := projectDAGStock p26_13Mask sBase [1, 3, 4, 5, 7, 8]
def p26_13Fact : Bound := (p26_13Mask,p26_13Stock,5,p26_13Goal)
def p26_13Witnesses := unpackWitnesses p26_13Stock []
def p26_13Cuts : List Bound := [p26_9Fact, p10_13Fact, p26_12Fact]
def p26_13Links : DagLinks := dagLookupLinks 0xcc61 0xb1e41a023 4 2 10 2 0 3
def p26_13Data : Forest := fun i => decodeNode 1 11 0x18f41a846 i
def p26_13States := dagTrace p26_13Mask p26_13Stock 4 p26_13Data
def p26_13MoveCert : List (DagMoveRecord 256) := []
def p26_13Moves := dagMoves p26_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_13Autos : DagMovesOK p26_13Mask p26_13Goal 256 p26_13Moves := dagMovesOfCheck (by decide +kernel)
def p26_13Sample : DagSample := (0x1012040141e120405c1e14,5)
def p26_13Tags := dagTraceTags p26_13Mask 5 (dagTagBases p26_13Stock 0x2c048e88 0x340280ba 5) 4 p26_13Data
def p26_13Check := dagCheckNode p26_13Mask p26_13Goal none (dagKnownCloses p26_13Goal p26_13Cuts) 3 p26_13States p26_13Moves p26_13Links p26_13Sample p26_13Tags
def p26_13RootAt (token : Nat) : Bool :=
  let s := rootState p26_13Stock 4 token
  !dagAllowedRoot p26_13Witnesses s.2.1 || dagLocal p26_13Mask p26_13Goal none (dagKnownCloses p26_13Goal p26_13Cuts) s ||
  dagRef 3 p26_13States p26_13Moves p26_13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_13RootAll_0 : treeBlock 0 64 p26_13RootAt = true := by decide +kernel
theorem p26_13RootAll : treeBlock 0 64 p26_13RootAt = true := p26_13RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_13NodeAll_0 : treeBlock 0 3 p26_13Check = true := by decide +kernel
theorem p26_13NodeAll : treeBlock 0 3 p26_13Check = true := p26_13NodeAll_0
theorem p26_13Roots : dagCheckRoots p26_13Mask p26_13Goal none (dagKnownCloses p26_13Goal p26_13Cuts) p26_13Witnesses (dagRef 3 p26_13States p26_13Moves p26_13Links 0) p26_13Stock 4 = true := p26_13RootAll
theorem p26_13Known : Known p26_13Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p26_12Lower) p10_13Lower) p26_9Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_13Lower : Lower p26_13Mask p26_13Stock p26_13Goal 5 := by
  apply lowerDag _ _ _ _ p26_13Autos _ _ _ p26_13Known _ p26_13Roots p26_13NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p26_13Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel

def p27_13Mask : Word := 0xd681ad
abbrev p27_13Goal : Word := targetWord &&& p27_13Mask
def p27_13Stock := projectDAGStock p27_13Mask sBase [0, 1, 3, 4, 5, 7, 8]
def p27_13Fact : Bound := (p27_13Mask,p27_13Stock,7,p27_13Goal)
def p27_13Witnesses := unpackWitnesses p27_13Stock []
def p27_13Cuts : List Bound := [p26_13Fact, p11_13Fact, p27_9Fact, p25_9Fact, p10_13Fact, p26_12Fact, p9_9Fact]
def p27_13Links : DagLinks := dagLookupLinks 0xb02c0b02c0b02c0b02c0b02c0b02c0b0293a0671986519424188a1184201789d1615805c561581243905910404 0x899442c7200391334859a40cd1f638f31c7d953cc51a638cb1c7594380416020de20699532c51803cb8125c142c0a15c80a3344d94240a11c6c86293f101cca0dc6c66292f1014cc8965243281d8a0c078502426200c3b8419c10ae0037 10 4 11 6 0 5
def p27_13Data : Forest := fun i => decodeNode 5 16 0x669566946693654f628f650b020bc4096549628903c905070506c804668465040504c6c3c523c4036503c6c2c522c402664265226502628203c20242c4010ee00ce00ae006e0 i
def p27_13States := dagTrace p27_13Mask p27_13Stock 6 p27_13Data
def p27_13MoveCert : List (DagMoveRecord 256) := []
def p27_13Moves := dagMoves p27_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_13Autos : DagMovesOK p27_13Mask p27_13Goal 256 p27_13Moves := dagMovesOfCheck (by decide +kernel)
def p27_13Sample : DagSample := (0x10120781c1005010141e050784810070101c22160780006000185c0400088481e140405c0416,17)
def p27_13Tags := dagTraceTags p27_13Mask 17 (dagTagBases p27_13Stock 0x420a90e0270d40093c2021ec0000d0 0x511884632988400002663288042271 17) 6 p27_13Data
def p27_13Check := dagCheckNode p27_13Mask p27_13Goal none (dagKnownCloses p27_13Goal p27_13Cuts) 35 p27_13States p27_13Moves p27_13Links p27_13Sample p27_13Tags
def p27_13RootAt (token : Nat) : Bool :=
  let s := rootState p27_13Stock 6 token
  !dagAllowedRoot p27_13Witnesses s.2.1 || dagLocal p27_13Mask p27_13Goal none (dagKnownCloses p27_13Goal p27_13Cuts) s ||
  dagRef 35 p27_13States p27_13Moves p27_13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_13RootAll_0 : treeBlock 0 64 p27_13RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_13RootAll_64 : treeBlock 64 64 p27_13RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_13RootAll_m1_0 : treeBlock 0 128 p27_13RootAt = true := @treeBlock_merge 0 64 64 p27_13RootAt p27_13RootAll_0 p27_13RootAll_64
theorem p27_13RootAll : treeBlock 0 128 p27_13RootAt = true := p27_13RootAll_m1_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_13NodeAll_0 : treeBlock 0 16 p27_13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_13NodeAll_16 : treeBlock 16 16 p27_13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_13NodeAll_32 : treeBlock 32 3 p27_13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_13NodeAll_m1_0 : treeBlock 0 32 p27_13Check = true := @treeBlock_merge 0 16 16 p27_13Check p27_13NodeAll_0 p27_13NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_13NodeAll_m2_0 : treeBlock 0 35 p27_13Check = true := @treeBlock_merge 0 32 3 p27_13Check p27_13NodeAll_m1_0 p27_13NodeAll_32
theorem p27_13NodeAll : treeBlock 0 35 p27_13Check = true := p27_13NodeAll_m2_0
theorem p27_13Roots : dagCheckRoots p27_13Mask p27_13Goal none (dagKnownCloses p27_13Goal p27_13Cuts) p27_13Witnesses (dagRef 35 p27_13States p27_13Moves p27_13Links 0) p27_13Stock 6 = true := p27_13RootAll
theorem p27_13Known : Known p27_13Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p9_9Lower) p26_12Lower) p10_13Lower) p25_9Lower) p27_9Lower) p11_13Lower) p26_13Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_13Lower : Lower p27_13Mask p27_13Stock p27_13Goal 7 := by
  apply lowerDag _ _ _ _ p27_13Autos _ _ _ p27_13Known _ p27_13Roots p27_13NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p27_13Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p27_15Mask : Word := 0xf781ef
abbrev p27_15Goal : Word := targetWord &&& p27_15Mask
def p27_15Stock := projectDAGStock p27_15Mask sBase [0, 1, 3, 4, 5, 6, 7, 8]
def p27_15Fact : Bound := (p27_15Mask,p27_15Stock,8,p27_15Goal)
def p27_15Witnesses := unpackWitnesses p27_15Stock []
def p27_15Cuts : List Bound := [p27_11Fact, p27_13Fact]
def p27_15Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p27_15Data : Forest := fun _ => (0,0)
def p27_15States := dagTrace p27_15Mask p27_15Stock 7 p27_15Data
def p27_15MoveCert : List (DagMoveRecord 256) := []
def p27_15Moves := dagMoves p27_15MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_15Autos : DagMovesOK p27_15Mask p27_15Goal 256 p27_15Moves := dagMovesOfCheck (by decide +kernel)
def p27_15Sample : DagSample := (0,0)
def p27_15Tags : Nat → List DagSignals := fun _ => []
def p27_15Check := dagCheckNode p27_15Mask p27_15Goal none (dagKnownCloses p27_15Goal p27_15Cuts) 0 p27_15States p27_15Moves p27_15Links p27_15Sample p27_15Tags
def p27_15RootAt (token : Nat) : Bool :=
  let s := rootState p27_15Stock 7 token
  !dagAllowedRoot p27_15Witnesses s.2.1 || dagLocal p27_15Mask p27_15Goal none (dagKnownCloses p27_15Goal p27_15Cuts) s ||
  dagRef 0 p27_15States p27_15Moves p27_15Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_15RootAll_0 : treeBlock 0 64 p27_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_15RootAll_64 : treeBlock 64 64 p27_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_15RootAll_128 : treeBlock 128 64 p27_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_15RootAll_192 : treeBlock 192 64 p27_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_15RootAll_m1_0 : treeBlock 0 128 p27_15RootAt = true := @treeBlock_merge 0 64 64 p27_15RootAt p27_15RootAll_0 p27_15RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_15RootAll_m1_128 : treeBlock 128 128 p27_15RootAt = true := @treeBlock_merge 128 64 64 p27_15RootAt p27_15RootAll_128 p27_15RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_15RootAll_m2_0 : treeBlock 0 256 p27_15RootAt = true := @treeBlock_merge 0 128 128 p27_15RootAt p27_15RootAll_m1_0 p27_15RootAll_m1_128
theorem p27_15RootAll : treeBlock 0 256 p27_15RootAt = true := p27_15RootAll_m2_0
theorem p27_15NodeAll : treeBlock 0 0 p27_15Check = true := rfl
theorem p27_15Roots : dagCheckRoots p27_15Mask p27_15Goal none (dagKnownCloses p27_15Goal p27_15Cuts) p27_15Witnesses (dagRef 0 p27_15States p27_15Moves p27_15Links 0) p27_15Stock 7 = true := p27_15RootAll
theorem p27_15Known : Known p27_15Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p27_13Lower) p27_11Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_15Lower : Lower p27_15Mask p27_15Stock p27_15Goal 8 := by
  apply lowerDag _ _ _ _ p27_15Autos _ _ _ p27_15Known _ p27_15Roots p27_15NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p27_15Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p31_15Mask : Word := 0xf7bdef
abbrev p31_15Goal : Word := targetWord &&& p31_15Mask
def p31_15Stock := projectDAGStock p31_15Mask sBase [0, 1, 2, 3, 4, 5, 6, 7, 8]
def p31_15Fact : Bound := (p31_15Mask,p31_15Stock,9,p31_15Goal)
def p31_15Witnesses := unpackWitnesses p31_15Stock []
def p31_15Cuts : List Bound := [p31_14Fact, p15_15Fact, p27_15Fact]
def p31_15Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p31_15Data : Forest := fun _ => (0,0)
def p31_15States := dagTrace p31_15Mask p31_15Stock 8 p31_15Data
def p31_15MoveCert : List (DagMoveRecord 256) := []
def p31_15Moves := dagMoves p31_15MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_15Autos : DagMovesOK p31_15Mask p31_15Goal 256 p31_15Moves := dagMovesOfCheck (by decide +kernel)
def p31_15Sample : DagSample := (0,0)
def p31_15Tags : Nat → List DagSignals := fun _ => []
def p31_15Check := dagCheckNode p31_15Mask p31_15Goal none (dagKnownCloses p31_15Goal p31_15Cuts) 0 p31_15States p31_15Moves p31_15Links p31_15Sample p31_15Tags
def p31_15RootAt (token : Nat) : Bool :=
  let s := rootState p31_15Stock 8 token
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
theorem p31_15Roots : dagCheckRoots p31_15Mask p31_15Goal none (dagKnownCloses p31_15Goal p31_15Cuts) p31_15Witnesses (dagRef 0 p31_15States p31_15Moves p31_15Links 0) p31_15Stock 8 = true := p31_15RootAll
theorem p31_15Known : Known p31_15Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p27_15Lower) p15_15Lower) p31_14Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_15Lower : Lower p31_15Mask p31_15Stock p31_15Goal 9 := by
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
    rcases h with rfl | rfl | rfl <;> decide +kernel

def p3_6Mask : Word := 0xc6
abbrev p3_6Goal : Word := targetWord &&& p3_6Mask
def p3_6Stock := projectDAGStock p3_6Mask sBase [0, 1, 6, 7]
def p3_6Fact : Bound := (p3_6Mask,p3_6Stock,3,p3_6Goal)
def p3_6Witnesses := unpackWitnesses p3_6Stock []
def p3_6Cuts : List Bound := []
def p3_6Links : DagLinks := dagLookupLinks 0x20820804 0x74a4b05 6 3 4 3 0 4
def p3_6Data : Forest := fun i => decodeNode 1 5 0xa498a i
def p3_6States := dagTrace p3_6Mask p3_6Stock 2 p3_6Data
def p3_6MoveCert : List (DagMoveRecord 256) := []
def p3_6Moves := dagMoves p3_6MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3_6Autos : DagMovesOK p3_6Mask p3_6Goal 256 p3_6Moves := dagMovesOfCheck (by decide +kernel)
def p3_6Sample : DagSample := (0x301c0401,2)
def p3_6Tags := dagTraceTags p3_6Mask 2 (dagTagBases p3_6Stock 0x99 0x69 2) 2 p3_6Data
def p3_6Check := dagCheckNode p3_6Mask p3_6Goal none (dagKnownCloses p3_6Goal p3_6Cuts) 4 p3_6States p3_6Moves p3_6Links p3_6Sample p3_6Tags
def p3_6RootAt (token : Nat) : Bool :=
  let s := rootState p3_6Stock 2 token
  !dagAllowedRoot p3_6Witnesses s.2.1 || dagLocal p3_6Mask p3_6Goal none (dagKnownCloses p3_6Goal p3_6Cuts) s ||
  dagRef 4 p3_6States p3_6Moves p3_6Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3_6RootAll_0 : treeBlock 0 16 p3_6RootAt = true := by decide +kernel
theorem p3_6RootAll : treeBlock 0 16 p3_6RootAt = true := p3_6RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3_6NodeAll_0 : treeBlock 0 4 p3_6Check = true := by decide +kernel
theorem p3_6NodeAll : treeBlock 0 4 p3_6Check = true := p3_6NodeAll_0
theorem p3_6Roots : dagCheckRoots p3_6Mask p3_6Goal none (dagKnownCloses p3_6Goal p3_6Cuts) p3_6Witnesses (dagRef 4 p3_6States p3_6Moves p3_6Links 0) p3_6Stock 2 = true := p3_6RootAll
theorem p3_6Known : Known p3_6Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3_6Lower : Lower p3_6Mask p3_6Stock p3_6Goal 3 := by
  apply lowerDag _ _ _ _ p3_6Autos _ _ _ p3_6Known _ p3_6Roots p3_6NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p11_14Mask : Word := 0x701ce
abbrev p11_14Goal : Word := targetWord &&& p11_14Mask
def p11_14Stock := projectDAGStock p11_14Mask sBase [0, 1, 3, 6, 7, 8]
def p11_14Fact : Bound := (p11_14Mask,p11_14Stock,5,p11_14Goal)
def p11_14Witnesses := unpackWitnesses p11_14Stock []
def p11_14Cuts : List Bound := [p3_6Fact, p9_10Fact, p10_12Fact]
def p11_14Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p11_14Data : Forest := fun _ => (0,0)
def p11_14States := dagTrace p11_14Mask p11_14Stock 4 p11_14Data
def p11_14MoveCert : List (DagMoveRecord 256) := []
def p11_14Moves := dagMoves p11_14MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_14Autos : DagMovesOK p11_14Mask p11_14Goal 256 p11_14Moves := dagMovesOfCheck (by decide +kernel)
def p11_14Sample : DagSample := (0,0)
def p11_14Tags : Nat → List DagSignals := fun _ => []
def p11_14Check := dagCheckNode p11_14Mask p11_14Goal none (dagKnownCloses p11_14Goal p11_14Cuts) 0 p11_14States p11_14Moves p11_14Links p11_14Sample p11_14Tags
def p11_14RootAt (token : Nat) : Bool :=
  let s := rootState p11_14Stock 4 token
  !dagAllowedRoot p11_14Witnesses s.2.1 || dagLocal p11_14Mask p11_14Goal none (dagKnownCloses p11_14Goal p11_14Cuts) s ||
  dagRef 0 p11_14States p11_14Moves p11_14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_14RootAll_0 : treeBlock 0 64 p11_14RootAt = true := by decide +kernel
theorem p11_14RootAll : treeBlock 0 64 p11_14RootAt = true := p11_14RootAll_0
theorem p11_14NodeAll : treeBlock 0 0 p11_14Check = true := rfl
theorem p11_14Roots : dagCheckRoots p11_14Mask p11_14Goal none (dagKnownCloses p11_14Goal p11_14Cuts) p11_14Witnesses (dagRef 0 p11_14States p11_14Moves p11_14Links 0) p11_14Stock 4 = true := p11_14RootAll
theorem p11_14Known : Known p11_14Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p10_12Lower) p9_10Lower) p3_6Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_14Lower : Lower p11_14Mask p11_14Stock p11_14Goal 5 := by
  apply lowerDag _ _ _ _ p11_14Autos _ _ _ p11_14Known _ p11_14Roots p11_14NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p11_14Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel

def p19_6Mask : Word := 0x6000c6
abbrev p19_6Goal : Word := targetWord &&& p19_6Mask
def p19_6Stock := projectDAGStock p19_6Mask sBase [0, 1, 4, 6, 7]
def p19_6Fact : Bound := (p19_6Mask,p19_6Stock,4,p19_6Goal)
def p19_6Witnesses := unpackWitnesses p19_6Stock []
def p19_6Cuts : List Bound := [p3_6Fact]
def p19_6Links : DagLinks := dagLookupLinks 0x882 0x198b 4 2 5 2 0 3
def p19_6Data : Forest := fun i => decodeNode 1 6 0x996 i
def p19_6States := dagTrace p19_6Mask p19_6Stock 3 p19_6Data
def p19_6MoveCert : List (DagMoveRecord 256) := []
def p19_6Moves := dagMoves p19_6MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_6Autos : DagMovesOK p19_6Mask p19_6Goal 256 p19_6Moves := dagMovesOfCheck (by decide +kernel)
def p19_6Sample : DagSample := (0x30040c07010040c15,4)
def p19_6Tags := dagTraceTags p19_6Mask 4 (dagTagBases p19_6Stock 0x4b14a 0x2d0d2 4) 3 p19_6Data
def p19_6Check := dagCheckNode p19_6Mask p19_6Goal none (dagKnownCloses p19_6Goal p19_6Cuts) 2 p19_6States p19_6Moves p19_6Links p19_6Sample p19_6Tags
def p19_6RootAt (token : Nat) : Bool :=
  let s := rootState p19_6Stock 3 token
  !dagAllowedRoot p19_6Witnesses s.2.1 || dagLocal p19_6Mask p19_6Goal none (dagKnownCloses p19_6Goal p19_6Cuts) s ||
  dagRef 2 p19_6States p19_6Moves p19_6Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_6RootAll_0 : treeBlock 0 32 p19_6RootAt = true := by decide +kernel
theorem p19_6RootAll : treeBlock 0 32 p19_6RootAt = true := p19_6RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_6NodeAll_0 : treeBlock 0 2 p19_6Check = true := by decide +kernel
theorem p19_6NodeAll : treeBlock 0 2 p19_6Check = true := p19_6NodeAll_0
theorem p19_6Roots : dagCheckRoots p19_6Mask p19_6Goal none (dagKnownCloses p19_6Goal p19_6Cuts) p19_6Witnesses (dagRef 2 p19_6States p19_6Moves p19_6Links 0) p19_6Stock 3 = true := p19_6RootAll
theorem p19_6Known : Known p19_6Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p3_6Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_6Lower : Lower p19_6Mask p19_6Stock p19_6Goal 4 := by
  apply lowerDag _ _ _ _ p19_6Autos _ _ _ p19_6Known _ p19_6Roots p19_6NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p19_6Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p27_14Mask : Word := 0xe701ce
abbrev p27_14Goal : Word := targetWord &&& p27_14Mask
def p27_14Stock := projectDAGStock p27_14Mask sBase [0, 1, 3, 4, 6, 7, 8]
def p27_14Fact : Bound := (p27_14Mask,p27_14Stock,6,p27_14Goal)
def p27_14Witnesses := unpackWitnesses p27_14Stock []
def p27_14Cuts : List Bound := [p11_14Fact, p19_6Fact, p25_10Fact]
def p27_14Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p27_14Data : Forest := fun _ => (0,0)
def p27_14States := dagTrace p27_14Mask p27_14Stock 5 p27_14Data
def p27_14MoveCert : List (DagMoveRecord 256) := []
def p27_14Moves := dagMoves p27_14MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_14Autos : DagMovesOK p27_14Mask p27_14Goal 256 p27_14Moves := dagMovesOfCheck (by decide +kernel)
def p27_14Sample : DagSample := (0,0)
def p27_14Tags : Nat → List DagSignals := fun _ => []
def p27_14Check := dagCheckNode p27_14Mask p27_14Goal none (dagKnownCloses p27_14Goal p27_14Cuts) 0 p27_14States p27_14Moves p27_14Links p27_14Sample p27_14Tags
def p27_14RootAt (token : Nat) : Bool :=
  let s := rootState p27_14Stock 5 token
  !dagAllowedRoot p27_14Witnesses s.2.1 || dagLocal p27_14Mask p27_14Goal none (dagKnownCloses p27_14Goal p27_14Cuts) s ||
  dagRef 0 p27_14States p27_14Moves p27_14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_14RootAll_0 : treeBlock 0 64 p27_14RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_14RootAll_64 : treeBlock 64 64 p27_14RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_14RootAll_m1_0 : treeBlock 0 128 p27_14RootAt = true := @treeBlock_merge 0 64 64 p27_14RootAt p27_14RootAll_0 p27_14RootAll_64
theorem p27_14RootAll : treeBlock 0 128 p27_14RootAt = true := p27_14RootAll_m1_0
theorem p27_14NodeAll : treeBlock 0 0 p27_14Check = true := rfl
theorem p27_14Roots : dagCheckRoots p27_14Mask p27_14Goal none (dagKnownCloses p27_14Goal p27_14Cuts) p27_14Witnesses (dagRef 0 p27_14States p27_14Moves p27_14Links 0) p27_14Stock 5 = true := p27_14RootAll
theorem p27_14Known : Known p27_14Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p25_10Lower) p19_6Lower) p11_14Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_14Lower : Lower p27_14Mask p27_14Stock p27_14Goal 6 := by
  apply lowerDag _ _ _ _ p27_14Autos _ _ _ p27_14Known _ p27_14Roots p27_14NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p27_14Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel

def p19_22Mask : Word := 0x16002d6
abbrev p19_22Goal : Word := targetWord &&& p19_22Mask
def p19_22Stock := projectDAGStock p19_22Mask sBase [0, 1, 4, 6, 7, 9]
def p19_22Fact : Bound := (p19_22Mask,p19_22Stock,5,p19_22Goal)
def p19_22Witnesses := unpackWitnesses p19_22Stock []
def p19_22Cuts : List Bound := [p19_6Fact]
def p19_22Links : DagLinks := dagLookupLinks 0x80e58a24081004 0xc1460a2e5103460fa07883a01b 7 3 10 3 0 4
def p19_22Data : Forest := fun i => decodeNode 3 13 0x5172881a407c03c01d00d8 i
def p19_22States := dagTrace p19_22Mask p19_22Stock 4 p19_22Data
def p19_22MoveCert : List (DagMoveRecord 256) := []
def p19_22Moves := dagMoves p19_22MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_22Autos : DagMovesOK p19_22Mask p19_22Goal 256 p19_22Moves := dagMovesOfCheck (by decide +kernel)
def p19_22Sample : DagSample := (0x3016020041207010043015030540407010580c01,9)
def p19_22Tags := dagTraceTags p19_22Mask 9 (dagTagBases p19_22Stock 0x1465cc6888a1 0x3a02604c4092a6 9) 4 p19_22Data
def p19_22Check := dagCheckNode p19_22Mask p19_22Goal none (dagKnownCloses p19_22Goal p19_22Cuts) 7 p19_22States p19_22Moves p19_22Links p19_22Sample p19_22Tags
def p19_22RootAt (token : Nat) : Bool :=
  let s := rootState p19_22Stock 4 token
  !dagAllowedRoot p19_22Witnesses s.2.1 || dagLocal p19_22Mask p19_22Goal none (dagKnownCloses p19_22Goal p19_22Cuts) s ||
  dagRef 7 p19_22States p19_22Moves p19_22Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_22RootAll_0 : treeBlock 0 64 p19_22RootAt = true := by decide +kernel
theorem p19_22RootAll : treeBlock 0 64 p19_22RootAt = true := p19_22RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_22NodeAll_0 : treeBlock 0 7 p19_22Check = true := by decide +kernel
theorem p19_22NodeAll : treeBlock 0 7 p19_22Check = true := p19_22NodeAll_0
theorem p19_22Roots : dagCheckRoots p19_22Mask p19_22Goal none (dagKnownCloses p19_22Goal p19_22Cuts) p19_22Witnesses (dagRef 7 p19_22States p19_22Moves p19_22Links 0) p19_22Stock 4 = true := p19_22RootAll
theorem p19_22Known : Known p19_22Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p19_6Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_22Lower : Lower p19_22Mask p19_22Stock p19_22Goal 5 := by
  apply lowerDag _ _ _ _ p19_22Autos _ _ _ p19_22Known _ p19_22Roots p19_22NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p19_22Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p19_30Mask : Word := 0x1e003de
abbrev p19_30Goal : Word := targetWord &&& p19_30Mask
def p19_30Stock := projectDAGStock p19_30Mask sBase [0, 1, 4, 6, 7, 8, 9]
def p19_30Fact : Bound := (p19_30Mask,p19_30Stock,6,p19_30Goal)
def p19_30Witnesses := unpackWitnesses p19_30Stock []
def p19_30Cuts : List Bound := [p19_22Fact]
def p19_30Links : DagLinks := dagLookupLinks 0xd34d34c6da65924796383 0x301cbc7281c9ca231c70d1b2850d133430d085e117405b 6 2 10 4 0 3
def p19_30Data : Forest := fun i => decodeNode 4 14 0x1c9c7201c7ca1b1c30d0f2820d0b3410d045e017405b0 i
def p19_30States := dagTrace p19_30Mask p19_30Stock 5 p19_30Data
def p19_30MoveCert : List (DagMoveRecord 256) := []
def p19_30Moves := dagMoves p19_30MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_30Autos : DagMovesOK p19_30Mask p19_30Goal 256 p19_30Moves := dagMovesOfCheck (by decide +kernel)
def p19_30Sample : DagSample := (0x481c08010401c04010300404160101c0c15018043017,10)
def p19_30Tags := dagTraceTags p19_30Mask 10 (dagTagBases p19_30Stock 0x69859815a2162 0x3012085809001a915a 10) 5 p19_30Data
def p19_30Check := dagCheckNode p19_30Mask p19_30Goal none (dagKnownCloses p19_30Goal p19_30Cuts) 13 p19_30States p19_30Moves p19_30Links p19_30Sample p19_30Tags
def p19_30RootAt (token : Nat) : Bool :=
  let s := rootState p19_30Stock 5 token
  !dagAllowedRoot p19_30Witnesses s.2.1 || dagLocal p19_30Mask p19_30Goal none (dagKnownCloses p19_30Goal p19_30Cuts) s ||
  dagRef 13 p19_30States p19_30Moves p19_30Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_30RootAll_0 : treeBlock 0 64 p19_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_30RootAll_64 : treeBlock 64 64 p19_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_30RootAll_m1_0 : treeBlock 0 128 p19_30RootAt = true := @treeBlock_merge 0 64 64 p19_30RootAt p19_30RootAll_0 p19_30RootAll_64
theorem p19_30RootAll : treeBlock 0 128 p19_30RootAt = true := p19_30RootAll_m1_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_30NodeAll_0 : treeBlock 0 13 p19_30Check = true := by decide +kernel
theorem p19_30NodeAll : treeBlock 0 13 p19_30Check = true := p19_30NodeAll_0
theorem p19_30Roots : dagCheckRoots p19_30Mask p19_30Goal none (dagKnownCloses p19_30Goal p19_30Cuts) p19_30Witnesses (dagRef 13 p19_30States p19_30Moves p19_30Links 0) p19_30Stock 5 = true := p19_30RootAll
theorem p19_30Known : Known p19_30Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p19_22Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_30Lower : Lower p19_30Mask p19_30Stock p19_30Goal 6 := by
  apply lowerDag _ _ _ _ p19_30Autos _ _ _ p19_30Known _ p19_30Roots p19_30NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p19_30Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p25_26Mask : Word := 0x1ad001a
abbrev p25_26Goal : Word := targetWord &&& p25_26Mask
def p25_26Stock := projectDAGStock p25_26Mask sBase [0, 3, 4, 6, 8, 9]
def p25_26Fact : Bound := (p25_26Mask,p25_26Stock,5,p25_26Goal)
def p25_26Witnesses := unpackWitnesses p25_26Stock []
def p25_26Cuts : List Bound := [p25_10Fact]
def p25_26Links : DagLinks := dagLookupLinks 0x80e58a24081004 0xc1460a2e5103460fa07883a01b 7 3 10 3 0 4
def p25_26Data : Forest := fun i => decodeNode 3 13 0x5172881a407c03c01d00d8 i
def p25_26States := dagTrace p25_26Mask p25_26Stock 4 p25_26Data
def p25_26MoveCert : List (DagMoveRecord 256) := []
def p25_26Moves := dagMoves p25_26MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_26Autos : DagMovesOK p25_26Mask p25_26Goal 256 p25_26Moves := dagMovesOfCheck (by decide +kernel)
def p25_26Sample : DagSample := (0x30170200426120180430150805406120185c2001,9)
def p25_26Tags := dagTraceTags p25_26Mask 9 (dagTagBases p25_26Stock 0x1465cc6888a1 0x3a02604c4092a6 9) 4 p25_26Data
def p25_26Check := dagCheckNode p25_26Mask p25_26Goal none (dagKnownCloses p25_26Goal p25_26Cuts) 7 p25_26States p25_26Moves p25_26Links p25_26Sample p25_26Tags
def p25_26RootAt (token : Nat) : Bool :=
  let s := rootState p25_26Stock 4 token
  !dagAllowedRoot p25_26Witnesses s.2.1 || dagLocal p25_26Mask p25_26Goal none (dagKnownCloses p25_26Goal p25_26Cuts) s ||
  dagRef 7 p25_26States p25_26Moves p25_26Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_26RootAll_0 : treeBlock 0 64 p25_26RootAt = true := by decide +kernel
theorem p25_26RootAll : treeBlock 0 64 p25_26RootAt = true := p25_26RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_26NodeAll_0 : treeBlock 0 7 p25_26Check = true := by decide +kernel
theorem p25_26NodeAll : treeBlock 0 7 p25_26Check = true := p25_26NodeAll_0
theorem p25_26Roots : dagCheckRoots p25_26Mask p25_26Goal none (dagKnownCloses p25_26Goal p25_26Cuts) p25_26Witnesses (dagRef 7 p25_26States p25_26Moves p25_26Links 0) p25_26Stock 4 = true := p25_26RootAll
theorem p25_26Known : Known p25_26Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p25_10Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_26Lower : Lower p25_26Mask p25_26Stock p25_26Goal 5 := by
  apply lowerDag _ _ _ _ p25_26Autos _ _ _ p25_26Known _ p25_26Roots p25_26NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p25_26Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p25_30Mask : Word := 0x1ef001e
abbrev p25_30Goal : Word := targetWord &&& p25_30Mask
def p25_30Stock := projectDAGStock p25_30Mask sBase [0, 3, 4, 6, 7, 8, 9]
def p25_30Fact : Bound := (p25_30Mask,p25_30Stock,6,p25_30Goal)
def p25_30Witnesses := unpackWitnesses p25_30Stock []
def p25_30Cuts : List Bound := [p25_26Fact]
def p25_30Links : DagLinks := dagLookupLinks 0xd34d34c6da65924796383 0x301cbc7281c9ca231c70d1b2850d133430d086e11b406b 6 2 10 4 0 3
def p25_30Data : Forest := fun i => decodeNode 4 14 0x1c9c7201c7ca1b1c30d0f2820d0b3410d046e01b406b0 i
def p25_30States := dagTrace p25_30Mask p25_30Stock 5 p25_30Data
def p25_30MoveCert : List (DagMoveRecord 256) := []
def p25_30Moves := dagMoves p25_30MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_30Autos : DagMovesOK p25_30Mask p25_30Goal 256 p25_30Moves := dagMovesOfCheck (by decide +kernel)
def p25_30Sample : DagSample := (0x98480801088480601080040617018482015010043016,10)
def p25_30Tags := dagTraceTags p25_30Mask 10 (dagTagBases p25_30Stock 0xa600159815a2162 0x3011608209001a915a 10) 5 p25_30Data
def p25_30Check := dagCheckNode p25_30Mask p25_30Goal none (dagKnownCloses p25_30Goal p25_30Cuts) 13 p25_30States p25_30Moves p25_30Links p25_30Sample p25_30Tags
def p25_30RootAt (token : Nat) : Bool :=
  let s := rootState p25_30Stock 5 token
  !dagAllowedRoot p25_30Witnesses s.2.1 || dagLocal p25_30Mask p25_30Goal none (dagKnownCloses p25_30Goal p25_30Cuts) s ||
  dagRef 13 p25_30States p25_30Moves p25_30Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_30RootAll_0 : treeBlock 0 64 p25_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_30RootAll_64 : treeBlock 64 64 p25_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_30RootAll_m1_0 : treeBlock 0 128 p25_30RootAt = true := @treeBlock_merge 0 64 64 p25_30RootAt p25_30RootAll_0 p25_30RootAll_64
theorem p25_30RootAll : treeBlock 0 128 p25_30RootAt = true := p25_30RootAll_m1_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_30NodeAll_0 : treeBlock 0 13 p25_30Check = true := by decide +kernel
theorem p25_30NodeAll : treeBlock 0 13 p25_30Check = true := p25_30NodeAll_0
theorem p25_30Roots : dagCheckRoots p25_30Mask p25_30Goal none (dagKnownCloses p25_30Goal p25_30Cuts) p25_30Witnesses (dagRef 13 p25_30States p25_30Moves p25_30Links 0) p25_30Stock 5 = true := p25_30RootAll
theorem p25_30Known : Known p25_30Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p25_26Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_30Lower : Lower p25_30Mask p25_30Stock p25_30Goal 6 := by
  apply lowerDag _ _ _ _ p25_30Autos _ _ _ p25_30Known _ p25_30Roots p25_30NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p25_30Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p26_28Mask : Word := 0x1ce0380
abbrev p26_28Goal : Word := targetWord &&& p26_28Mask
def p26_28Stock := projectDAGStock p26_28Mask sBase [1, 3, 4, 7, 8, 9]
def p26_28Fact : Bound := (p26_28Mask,p26_28Stock,5,p26_28Goal)
def p26_28Witnesses := unpackWitnesses p26_28Stock []
def p26_28Cuts : List Bound := [p26_12Fact]
def p26_28Links : DagLinks := dagLookupLinks 0x80e58a24081004 0xc1460a2e5103460fa07883a01b 7 3 10 3 0 4
def p26_28Data : Forest := fun i => decodeNode 3 13 0x5172881a407c03c01d00d8 i
def p26_28States := dagTrace p26_28Mask p26_28Stock 4 p26_28Data
def p26_28MoveCert : List (DagMoveRecord 256) := []
def p26_28Moves := dagMoves p26_28MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_28Autos : DagMovesOK p26_28Mask p26_28Goal 256 p26_28Moves := dagMovesOfCheck (by decide +kernel)
def p26_28Sample : DagSample := (0x30170481c26120401c30160885810120405c2207,9)
def p26_28Tags := dagTraceTags p26_28Mask 9 (dagTagBases p26_28Stock 0x1465cc6888a1 0x3a02604c4092a6 9) 4 p26_28Data
def p26_28Check := dagCheckNode p26_28Mask p26_28Goal none (dagKnownCloses p26_28Goal p26_28Cuts) 7 p26_28States p26_28Moves p26_28Links p26_28Sample p26_28Tags
def p26_28RootAt (token : Nat) : Bool :=
  let s := rootState p26_28Stock 4 token
  !dagAllowedRoot p26_28Witnesses s.2.1 || dagLocal p26_28Mask p26_28Goal none (dagKnownCloses p26_28Goal p26_28Cuts) s ||
  dagRef 7 p26_28States p26_28Moves p26_28Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_28RootAll_0 : treeBlock 0 64 p26_28RootAt = true := by decide +kernel
theorem p26_28RootAll : treeBlock 0 64 p26_28RootAt = true := p26_28RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_28NodeAll_0 : treeBlock 0 7 p26_28Check = true := by decide +kernel
theorem p26_28NodeAll : treeBlock 0 7 p26_28Check = true := p26_28NodeAll_0
theorem p26_28Roots : dagCheckRoots p26_28Mask p26_28Goal none (dagKnownCloses p26_28Goal p26_28Cuts) p26_28Witnesses (dagRef 7 p26_28States p26_28Moves p26_28Links 0) p26_28Stock 4 = true := p26_28RootAll
theorem p26_28Known : Known p26_28Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p26_12Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_28Lower : Lower p26_28Mask p26_28Stock p26_28Goal 5 := by
  apply lowerDag _ _ _ _ p26_28Autos _ _ _ p26_28Known _ p26_28Roots p26_28NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p26_28Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p26_30Mask : Word := 0x1ef03c0
abbrev p26_30Goal : Word := targetWord &&& p26_30Mask
def p26_30Stock := projectDAGStock p26_30Mask sBase [1, 3, 4, 6, 7, 8, 9]
def p26_30Fact : Bound := (p26_30Mask,p26_30Stock,6,p26_30Goal)
def p26_30Witnesses := unpackWitnesses p26_30Stock []
def p26_30Cuts : List Bound := [p26_28Fact]
def p26_30Links : DagLinks := dagLookupLinks 0xd34d34c6da65924796383 0x301cbc7281c9ca231c70d1b2850d133430d087611d4073 6 2 10 4 0 3
def p26_30Data : Forest := fun i => decodeNode 4 14 0x1c9c7201c7ca1b1c30d0f2820d0b3410d047601d40730 i
def p26_30States := dagTrace p26_30Mask p26_30Stock 5 p26_30Data
def p26_30MoveCert : List (DagMoveRecord 256) := []
def p26_30Moves := dagMoves p26_30MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_30Autos : DagMovesOK p26_30Mask p26_30Goal 256 p26_30Moves := dagMovesOfCheck (by decide +kernel)
def p26_30Sample : DagSample := (0x984812070804810070881c10170404822160301c3015,10)
def p26_30Tags := dagTraceTags p26_30Mask 10 (dagTagBases p26_30Stock 0xa616600415a2162 0x3011602420801a915a 10) 5 p26_30Data
def p26_30Check := dagCheckNode p26_30Mask p26_30Goal none (dagKnownCloses p26_30Goal p26_30Cuts) 13 p26_30States p26_30Moves p26_30Links p26_30Sample p26_30Tags
def p26_30RootAt (token : Nat) : Bool :=
  let s := rootState p26_30Stock 5 token
  !dagAllowedRoot p26_30Witnesses s.2.1 || dagLocal p26_30Mask p26_30Goal none (dagKnownCloses p26_30Goal p26_30Cuts) s ||
  dagRef 13 p26_30States p26_30Moves p26_30Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_30RootAll_0 : treeBlock 0 64 p26_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_30RootAll_64 : treeBlock 64 64 p26_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_30RootAll_m1_0 : treeBlock 0 128 p26_30RootAt = true := @treeBlock_merge 0 64 64 p26_30RootAt p26_30RootAll_0 p26_30RootAll_64
theorem p26_30RootAll : treeBlock 0 128 p26_30RootAt = true := p26_30RootAll_m1_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_30NodeAll_0 : treeBlock 0 13 p26_30Check = true := by decide +kernel
theorem p26_30NodeAll : treeBlock 0 13 p26_30Check = true := p26_30NodeAll_0
theorem p26_30Roots : dagCheckRoots p26_30Mask p26_30Goal none (dagKnownCloses p26_30Goal p26_30Cuts) p26_30Witnesses (dagRef 13 p26_30States p26_30Moves p26_30Links 0) p26_30Stock 5 = true := p26_30RootAll
theorem p26_30Known : Known p26_30Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p26_28Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_30Lower : Lower p26_30Mask p26_30Stock p26_30Goal 6 := by
  apply lowerDag _ _ _ _ p26_30Autos _ _ _ p26_30Known _ p26_30Roots p26_30NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p26_30Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p27_30Mask : Word := 0x1ef03de
abbrev p27_30Goal : Word := targetWord &&& p27_30Mask
def p27_30Stock := projectDAGStock p27_30Mask sBase [0, 1, 3, 4, 6, 7, 8, 9]
def p27_30Fact : Bound := (p27_30Mask,p27_30Stock,8,p27_30Goal)
def p27_30Witnesses := unpackWitnesses p27_30Stock []
def p27_30Cuts : List Bound := [p27_14Fact, p11_14Fact, p19_30Fact, p25_30Fact, p26_30Fact, p19_22Fact, p25_26Fact, p26_28Fact, p19_6Fact, p25_10Fact, p26_12Fact]
def p27_30Links : DagLinks := dagLookupLinks 0xfb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ec0fb03ea1fa07e61f907e21f807de1f707da1f683da0f683da0f683da0f683da0f683da0f683da0f683da0f683d81f587d22f407ce1f307c82f187c22f083c20f083c20f083c20f083c01ef87ba2ee83b81ed87b60ed07b40ec87b01ec03ae1eb83ae0eb83ae0eb83ae0eb83ae0eb07aa1ea83a81e987a41e80ba00e7879c1e7039a1e6839a0e6839a0e6839a0e6839a0e607961e583941e503921e407900e3878c1e287862e107821df8b7c1de0b742dc87701db0b682d987641d80b5e1d68b562d507502d3874c1d287481d187441d087401cf873c1ce87381cb972e0cb832e0cb072a1ca07261c907221c8071e1c7071a1c417100c403100c3870c1c287081c187041c087001bf86fc1bc96f20bc82f20bc82ee2ba8ae62b88ade2b68ad62b48ace2b382ca2b206c61b106c21b082be2af06ba1ae06b61ad82b22ac06ae1ab06aa1a98a9e4a68a924a38a864a08a7e29f067829d867229c826e29b826a29a82681990a60298025e1968a5629582560948a4e29306482918642290824018f0a3828e023428d023028c022e18a8a2628982260888a1e2870618285861228482101830a08282020618089fe27f81fa27e81f627d81f607c0dea37799d83748dc66700dba36b99aa26989a22659992261998225f897a25d896a659895a6558952253894a24f993a24b992a245a90a63f98f263998da63490ca43090be22c98aa428909a425888a620907a41c906e217244e7101c3270c80019 0x2d20816a040b401a5a8102d408169040b481a5a00d2d008166010b280859c0d2c80216701cb3814594072cc0696401cb30145940d2c805162034b181a58cca6c405361634b0c965824b2be6695f92caf4965758d2bb2595c92cad01a56c0d2b66535a029ac81a5664b2b125957034abc9655a4b2aa0695592caa4965480d2a606953329a9014d240aa900394d028a380e52c0729e0694501ca88145400729e0554e01ca78145380729a0514c01ca6815530072920694b01ca280e5280a28e02149034a400e51c0728c03945010a20145100728606943028a001a5080a2820693c034a001a4fc0a27c0693d034a04964fd8aa7cc413d3149e0044ec04274039390349d8144e80d26a069390349c00e4dc0a26c0513992c9c3154dd8826c62935008998084c8072680693301c990144c00a2680693301c990144c40a2692593362a993104c4c52600112d334940204b8d02580992f34c950204bccd2520992e340958264b4d324e0692c340958264a8cd2520992834c9381a498cd24a069246289101a48d8a244069213349001a47d8d23a0691e6348e814470cd2360691a6408c01446590230051163288900e45cd022a651140408880e45ccd220039163408a99a44c1021e0391433489814448d0222669100408781442d8a21c6690d634849944324d21726908334854a04264d2106690733582814418cd60a0510433481e1c408ca202c55006287f99a3fb0e1fa650fc6367db1a3dd8a1f4068f96347a8143e24d1ef268f40347b4a03d64d1e8668f33347961c3c4ca1e0c54ef6287719abb00a1da66aec0287581a3ab0e1d2050e863673b1a38cca1cc068e5334708143924d1c7268e0034714a03864d1c0068df0346f61c3740a1b8c54db6286d01a3670e1b0050d76366b31a354cd5a6050d433569814348d019e654c602a671953301018a054d134068194334c7196080c90346200e348d01a2654c302a681953200d184054cf33467194334c7194080c70346080e330cd196654ca02a649953200d18e054c633462994310c7186080c20286080e2f0cd170080c03285f81a2f8cd17a080bc92c5db152e988172628b40345900f2cc0d162020b892c5bb152d98816a628b40345980f2c80a162020ae334550202b4c7160068ac328578202ba4b15ac54ac6205598a2980d14803ca5034518082ab0e152c6ca86205398a2980a14a03ca401c51808280cd1380809f31c51014278ca142068a0c384fb1b2798813a628980284b00f25c0a12a0209cc384db1b26988132628980284b80f2580712a0209495849b2c24990122c6890358479a6238cd11a0b08c04c4582022993112c508834c4399a2181310a0808464c41b1a208d31026508004c3f8201f9930fac807c34c3d9941e8130f20687864c3bb201d8d30ea6687404c398141ca500e32687064c37b1a1b8d30da6806c340359941a8100d20686894133b151998a0ca68064c4131b1b1898d0c2680606402f9a017a500bb2685c64c2db1a168130b2080589412bb151598a0aa6805434029994148100a206850c4127b1b1398d09a0804c6402582012a500932684834c2399a1181308a0804494121b151098a08208040c411fb1b0f98d07a0803c3401d9940e810072068383401b8200d99006ac683462a199a60c8cd0626543004c178200b80a85b2582c62a15b100a8cd05263c280401380f09b0e04ac6c2462011994088c78420802001e0ffa20799083ac401c3280d98f0680d03203c180ff0b87f0583f42a1f6140f7098778483b8221da100eb0787383837c1a1bc0c0dd0586d82835c1217e080be0385e8182ec0a16e0407f0183f0081f4020f600077 14 5 12 9 0 6
def p27_30Data : Forest := fun i => decodeNode 9 21 0x204b00d254081280288a0144440d2200511032983014c1a4b2072590192c7f4963f24b1e5258f032976814bb64b1d5258e892c6f4963724b1b3258d73296a014b500a19c038ce0286580e32c0a992038c801c638143140d188038c401c6180e30804184038c00285f0142f00d177258b562a5ab102d4c516a010b50285701a2b64b14ec54a76205398a29c0214f2589962a4cb10264c513201099334489a0240d311e6808e04c4719a2341311a6988c0344619a2280d114c50896284381a218cd1080688463441b1a2040a1006687e0343f3201f5900f60507a3343b9a01d8cd0ec668750283a9a01d0cd0e8080740283a19a1cd8d0e526871934384a01be4d0dc6686e3353619a9a80a0d466868c383399419d8a8ccc50663343261c18cca0c6c6c626343101a17d8d0bd2685d9342e4a016e4d0b46685a3342c61c15cca0aec54566282b19a950cd4a4050520342861c13c0a09ec6c4e6342701a12ccd09526849934244a011e4d08c068460342261c10c0a086c54426282101a1030e07e0503f6361f31a0f8cd47866a3a0281d1a00d0ca86865433334191940c8c70646683132a188150c4ca8600683002a1819a0bcca05e6382f040178140bc0705e6502d0341699a0b0100592582b62a15b100acc50572582962a14b100a4c50520682901e148140a0040500682604012c960918a848c40243141261c0898d844c40223141101408807844038210101081407c0d03d8701d6360eb10074c503b8701b6360db1006cc50360501b01e0d80e068040352b0196580cb200658d0326b01934c0c99a06416032098190400cb260618a030698183340c02606010030c98176340b9a605cca02e098170400bb260599002c698163280b0260580d02cc98156400a9a6054cd02a098150280aca00524d028c98146340a1a6050d0028680133280982004c0d0272821262a09314048d00258821163608b1a044d0022c8010340084a003e4d01ec980f6340782603c1001f2820e62a07314038d001c6800d328068200340d01b8820c6360631a03010018c800b04005ca002a4d0146980a33405026028100152820962a04b1402410013882086360431a02010010680073280382001c0d00e68006040033200158d00ac540534c0299a014ca80a09805040028150164b008c54046200219a010c78080800401e0261c00d8d806c40033280198f00c1000603c03f4401321009880046500231e0101a008078041fe000fe0007e8003ec001ee000ef000770003b4001d6000e70006f800378001ba000db0006b8002fc0017c000bd0005d8002dc000fe0007e0003e8001ec000ee00 i
def p27_30States := dagTrace p27_30Mask p27_30Stock 7 p27_30Data
def p27_30MoveCert : List (DagMoveRecord 256) := []
def p27_30Moves := dagMoves p27_30MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30Autos : DagMovesOK p27_30Mask p27_30Goal 256 p27_30Moves := dagMovesOfCheck (by decide +kernel)
def p27_30Sample : DagSample := (0x305c04170885412150c00412170805806160c04830070205c26160205826150801c1001010480c120181c22010480412120204826070201c2601088580c070305410120185c20010884804070200412070984806010805430160c05c04010405c20120401c04160c05406120881c0c01,50)
def p27_30Tags := dagTraceTags p27_30Mask 50 (dagTagBases p27_30Stock 0x31283181a22c4035a21b0510c8e01461249909f73c002a03a600203181220440042219050088200461049101 0x1cfc0fc0398200404801810a460009020c044a08090064084108c000000182088584586284294014c1c1028504a28a099114 50) 7 p27_30Data
def p27_30Check := dagCheckNode p27_30Mask p27_30Goal none (dagKnownCloses p27_30Goal p27_30Cuts) 363 p27_30States p27_30Moves p27_30Links p27_30Sample p27_30Tags
def p27_30RootAt (token : Nat) : Bool :=
  let s := rootState p27_30Stock 7 token
  !dagAllowedRoot p27_30Witnesses s.2.1 || dagLocal p27_30Mask p27_30Goal none (dagKnownCloses p27_30Goal p27_30Cuts) s ||
  dagRef 363 p27_30States p27_30Moves p27_30Links 0 token s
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_0 : treeBlock 0 16 p27_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_16 : treeBlock 16 16 p27_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_32 : treeBlock 32 16 p27_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_48 : treeBlock 48 16 p27_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_64 : treeBlock 64 16 p27_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_80 : treeBlock 80 16 p27_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_96 : treeBlock 96 16 p27_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_112 : treeBlock 112 16 p27_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_128 : treeBlock 128 16 p27_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_144 : treeBlock 144 16 p27_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_160 : treeBlock 160 16 p27_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_176 : treeBlock 176 16 p27_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_192 : treeBlock 192 16 p27_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_208 : treeBlock 208 16 p27_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_224 : treeBlock 224 16 p27_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_240 : treeBlock 240 16 p27_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_256 : treeBlock 256 16 p27_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_272 : treeBlock 272 16 p27_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_288 : treeBlock 288 16 p27_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_304 : treeBlock 304 16 p27_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_320 : treeBlock 320 16 p27_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_336 : treeBlock 336 16 p27_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_352 : treeBlock 352 11 p27_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_m1_0 : treeBlock 0 32 p27_30Check = true := @treeBlock_merge 0 16 16 p27_30Check p27_30NodeAll_0 p27_30NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_m1_32 : treeBlock 32 32 p27_30Check = true := @treeBlock_merge 32 16 16 p27_30Check p27_30NodeAll_32 p27_30NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_m1_64 : treeBlock 64 32 p27_30Check = true := @treeBlock_merge 64 16 16 p27_30Check p27_30NodeAll_64 p27_30NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_m1_96 : treeBlock 96 32 p27_30Check = true := @treeBlock_merge 96 16 16 p27_30Check p27_30NodeAll_96 p27_30NodeAll_112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_m1_128 : treeBlock 128 32 p27_30Check = true := @treeBlock_merge 128 16 16 p27_30Check p27_30NodeAll_128 p27_30NodeAll_144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_m1_160 : treeBlock 160 32 p27_30Check = true := @treeBlock_merge 160 16 16 p27_30Check p27_30NodeAll_160 p27_30NodeAll_176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_m1_192 : treeBlock 192 32 p27_30Check = true := @treeBlock_merge 192 16 16 p27_30Check p27_30NodeAll_192 p27_30NodeAll_208
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_m1_224 : treeBlock 224 32 p27_30Check = true := @treeBlock_merge 224 16 16 p27_30Check p27_30NodeAll_224 p27_30NodeAll_240
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_m1_256 : treeBlock 256 32 p27_30Check = true := @treeBlock_merge 256 16 16 p27_30Check p27_30NodeAll_256 p27_30NodeAll_272
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_m1_288 : treeBlock 288 32 p27_30Check = true := @treeBlock_merge 288 16 16 p27_30Check p27_30NodeAll_288 p27_30NodeAll_304
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_m1_320 : treeBlock 320 32 p27_30Check = true := @treeBlock_merge 320 16 16 p27_30Check p27_30NodeAll_320 p27_30NodeAll_336
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_m2_0 : treeBlock 0 64 p27_30Check = true := @treeBlock_merge 0 32 32 p27_30Check p27_30NodeAll_m1_0 p27_30NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_m2_64 : treeBlock 64 64 p27_30Check = true := @treeBlock_merge 64 32 32 p27_30Check p27_30NodeAll_m1_64 p27_30NodeAll_m1_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_m2_128 : treeBlock 128 64 p27_30Check = true := @treeBlock_merge 128 32 32 p27_30Check p27_30NodeAll_m1_128 p27_30NodeAll_m1_160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_m2_192 : treeBlock 192 64 p27_30Check = true := @treeBlock_merge 192 32 32 p27_30Check p27_30NodeAll_m1_192 p27_30NodeAll_m1_224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_m2_256 : treeBlock 256 64 p27_30Check = true := @treeBlock_merge 256 32 32 p27_30Check p27_30NodeAll_m1_256 p27_30NodeAll_m1_288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_m2_320 : treeBlock 320 43 p27_30Check = true := @treeBlock_merge 320 32 11 p27_30Check p27_30NodeAll_m1_320 p27_30NodeAll_352
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_m3_0 : treeBlock 0 128 p27_30Check = true := @treeBlock_merge 0 64 64 p27_30Check p27_30NodeAll_m2_0 p27_30NodeAll_m2_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_m3_128 : treeBlock 128 128 p27_30Check = true := @treeBlock_merge 128 64 64 p27_30Check p27_30NodeAll_m2_128 p27_30NodeAll_m2_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_m3_256 : treeBlock 256 107 p27_30Check = true := @treeBlock_merge 256 64 43 p27_30Check p27_30NodeAll_m2_256 p27_30NodeAll_m2_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_m4_0 : treeBlock 0 256 p27_30Check = true := @treeBlock_merge 0 128 128 p27_30Check p27_30NodeAll_m3_0 p27_30NodeAll_m3_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30NodeAll_m5_0 : treeBlock 0 363 p27_30Check = true := @treeBlock_merge 0 256 107 p27_30Check p27_30NodeAll_m4_0 p27_30NodeAll_m3_256
theorem p27_30NodeAll : treeBlock 0 363 p27_30Check = true := p27_30NodeAll_m5_0
theorem p27_30Roots : dagCheckRoots p27_30Mask p27_30Goal none (dagKnownCloses p27_30Goal p27_30Cuts) p27_30Witnesses (dagRef 363 p27_30States p27_30Moves p27_30Links 0) p27_30Stock 7 = true := p27_30RootAll
theorem p27_30Known : Known p27_30Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p26_12Lower) p25_10Lower) p19_6Lower) p26_28Lower) p25_26Lower) p19_22Lower) p26_30Lower) p25_30Lower) p19_30Lower) p11_14Lower) p27_14Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_30Lower : Lower p27_30Mask p27_30Stock p27_30Goal 8 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p28_26Mask : Word := 0x1ad6800
abbrev p28_26Goal : Word := targetWord &&& p28_26Mask
def p28_26Stock := projectDAGStock p28_26Mask sBase [2, 3, 4, 6, 8, 9]
def p28_26Fact : Bound := (p28_26Mask,p28_26Stock,5,p28_26Goal)
def p28_26Witnesses := unpackWitnesses p28_26Stock []
def p28_26Cuts : List Bound := [p28_10Fact]
def p28_26Links : DagLinks := dagLookupLinks 0x80e58a24081004 0xc1460a2e5103460fa07883a01b 7 3 10 3 0 4
def p28_26Data : Forest := fun i => decodeNode 3 13 0x5172881a407c03c01d00d8 i
def p28_26States := dagTrace p28_26Mask p28_26Stock 4 p28_26Data
def p28_26MoveCert : List (DagMoveRecord 256) := []
def p28_26Moves := dagMoves p28_26MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_26Autos : DagMovesOK p28_26Mask p28_26Goal 256 p28_26Moves := dagMovesOfCheck (by decide +kernel)
def p28_26Sample : DagSample := (0x30170702c26120682c3015080541a120685c200b,9)
def p28_26Tags := dagTraceTags p28_26Mask 9 (dagTagBases p28_26Stock 0x1465cc6888a1 0x3a02604c4092a6 9) 4 p28_26Data
def p28_26Check := dagCheckNode p28_26Mask p28_26Goal none (dagKnownCloses p28_26Goal p28_26Cuts) 7 p28_26States p28_26Moves p28_26Links p28_26Sample p28_26Tags
def p28_26RootAt (token : Nat) : Bool :=
  let s := rootState p28_26Stock 4 token
  !dagAllowedRoot p28_26Witnesses s.2.1 || dagLocal p28_26Mask p28_26Goal none (dagKnownCloses p28_26Goal p28_26Cuts) s ||
  dagRef 7 p28_26States p28_26Moves p28_26Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_26RootAll_0 : treeBlock 0 64 p28_26RootAt = true := by decide +kernel
theorem p28_26RootAll : treeBlock 0 64 p28_26RootAt = true := p28_26RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_26NodeAll_0 : treeBlock 0 7 p28_26Check = true := by decide +kernel
theorem p28_26NodeAll : treeBlock 0 7 p28_26Check = true := p28_26NodeAll_0
theorem p28_26Roots : dagCheckRoots p28_26Mask p28_26Goal none (dagKnownCloses p28_26Goal p28_26Cuts) p28_26Witnesses (dagRef 7 p28_26States p28_26Moves p28_26Links 0) p28_26Stock 4 = true := p28_26RootAll
theorem p28_26Known : Known p28_26Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p28_10Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_26Lower : Lower p28_26Mask p28_26Stock p28_26Goal 5 := by
  apply lowerDag _ _ _ _ p28_26Autos _ _ _ p28_26Known _ p28_26Roots p28_26NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p28_26Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p28_30Mask : Word := 0x1ef7800
abbrev p28_30Goal : Word := targetWord &&& p28_30Mask
def p28_30Stock := projectDAGStock p28_30Mask sBase [2, 3, 4, 6, 7, 8, 9]
def p28_30Fact : Bound := (p28_30Mask,p28_30Stock,6,p28_30Goal)
def p28_30Witnesses := unpackWitnesses p28_30Stock []
def p28_30Cuts : List Bound := [p28_14Fact, p28_26Fact]
def p28_30Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p28_30Data : Forest := fun _ => (0,0)
def p28_30States := dagTrace p28_30Mask p28_30Stock 5 p28_30Data
def p28_30MoveCert : List (DagMoveRecord 256) := []
def p28_30Moves := dagMoves p28_30MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_30Autos : DagMovesOK p28_30Mask p28_30Goal 256 p28_30Moves := dagMovesOfCheck (by decide +kernel)
def p28_30Sample : DagSample := (0,0)
def p28_30Tags : Nat → List DagSignals := fun _ => []
def p28_30Check := dagCheckNode p28_30Mask p28_30Goal none (dagKnownCloses p28_30Goal p28_30Cuts) 0 p28_30States p28_30Moves p28_30Links p28_30Sample p28_30Tags
def p28_30RootAt (token : Nat) : Bool :=
  let s := rootState p28_30Stock 5 token
  !dagAllowedRoot p28_30Witnesses s.2.1 || dagLocal p28_30Mask p28_30Goal none (dagKnownCloses p28_30Goal p28_30Cuts) s ||
  dagRef 0 p28_30States p28_30Moves p28_30Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_30RootAll_0 : treeBlock 0 64 p28_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_30RootAll_64 : treeBlock 64 64 p28_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_30RootAll_m1_0 : treeBlock 0 128 p28_30RootAt = true := @treeBlock_merge 0 64 64 p28_30RootAt p28_30RootAll_0 p28_30RootAll_64
theorem p28_30RootAll : treeBlock 0 128 p28_30RootAt = true := p28_30RootAll_m1_0
theorem p28_30NodeAll : treeBlock 0 0 p28_30Check = true := rfl
theorem p28_30Roots : dagCheckRoots p28_30Mask p28_30Goal none (dagKnownCloses p28_30Goal p28_30Cuts) p28_30Witnesses (dagRef 0 p28_30States p28_30Moves p28_30Links 0) p28_30Stock 5 = true := p28_30RootAll
theorem p28_30Known : Known p28_30Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p28_26Lower) p28_14Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_30Lower : Lower p28_30Mask p28_30Stock p28_30Goal 6 := by
  apply lowerDag _ _ _ _ p28_30Autos _ _ _ p28_30Known _ p28_30Roots p28_30NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p28_30Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p28_28Mask : Word := 0x1ce7000
abbrev p28_28Goal : Word := targetWord &&& p28_28Mask
def p28_28Stock := projectDAGStock p28_28Mask sBase [2, 3, 4, 7, 8, 9]
def p28_28Fact : Bound := (p28_28Mask,p28_28Stock,5,p28_28Goal)
def p28_28Witnesses := unpackWitnesses p28_28Stock []
def p28_28Cuts : List Bound := [p28_12Fact]
def p28_28Links : DagLinks := dagLookupLinks 0x80e58a24081004 0xc1460a2e5103460fa07883a01b 7 3 10 3 0 4
def p28_28Data : Forest := fun i => decodeNode 3 13 0x5172881a407c03c01d00d8 i
def p28_28States := dagTrace p28_28Mask p28_28Stock 4 p28_28Data
def p28_28MoveCert : List (DagMoveRecord 256) := []
def p28_28Moves := dagMoves p28_28MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_28Autos : DagMovesOK p28_28Mask p28_28Goal 256 p28_28Moves := dagMovesOfCheck (by decide +kernel)
def p28_28Sample : DagSample := (0x3017070302612068303016088581a120685c220c,9)
def p28_28Tags := dagTraceTags p28_28Mask 9 (dagTagBases p28_28Stock 0x1465cc6888a1 0x3a02604c4092a6 9) 4 p28_28Data
def p28_28Check := dagCheckNode p28_28Mask p28_28Goal none (dagKnownCloses p28_28Goal p28_28Cuts) 7 p28_28States p28_28Moves p28_28Links p28_28Sample p28_28Tags
def p28_28RootAt (token : Nat) : Bool :=
  let s := rootState p28_28Stock 4 token
  !dagAllowedRoot p28_28Witnesses s.2.1 || dagLocal p28_28Mask p28_28Goal none (dagKnownCloses p28_28Goal p28_28Cuts) s ||
  dagRef 7 p28_28States p28_28Moves p28_28Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_28RootAll_0 : treeBlock 0 64 p28_28RootAt = true := by decide +kernel
theorem p28_28RootAll : treeBlock 0 64 p28_28RootAt = true := p28_28RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_28NodeAll_0 : treeBlock 0 7 p28_28Check = true := by decide +kernel
theorem p28_28NodeAll : treeBlock 0 7 p28_28Check = true := p28_28NodeAll_0
theorem p28_28Roots : dagCheckRoots p28_28Mask p28_28Goal none (dagKnownCloses p28_28Goal p28_28Cuts) p28_28Witnesses (dagRef 7 p28_28States p28_28Moves p28_28Links 0) p28_28Stock 4 = true := p28_28RootAll
theorem p28_28Known : Known p28_28Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p28_12Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_28Lower : Lower p28_28Mask p28_28Stock p28_28Goal 5 := by
  apply lowerDag _ _ _ _ p28_28Autos _ _ _ p28_28Known _ p28_28Roots p28_28NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p28_28Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p21_28Mask : Word := 0x1c0701c
abbrev p21_28Goal : Word := targetWord &&& p21_28Mask
def p21_28Stock := projectDAGStock p21_28Mask sBase [0, 2, 4, 7, 8, 9]
def p21_28Fact : Bound := (p21_28Mask,p21_28Stock,4,p21_28Goal)
def p21_28Witnesses := unpackWitnesses p21_28Stock []
def p21_28Cuts : List Bound := []
def p21_28Links : DagLinks := dagLookupLinks 0x119 0x681e 3 1 6 2 0 2
def p21_28Data : Forest := fun i => decodeNode 1 7 0x28bc i
def p21_28States := dagTrace p21_28Mask p21_28Stock 3 p21_28Data
def p21_28MoveCert : List (DagMoveRecord 256) := []
def p21_28Moves := dagMoves p21_28MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_28Autos : DagMovesOK p21_28Mask p21_28Goal 256 p21_28Moves := dagMovesOfCheck (by decide +kernel)
def p21_28Sample : DagSample := (0x1a170c0583017010581a0c,5)
def p21_28Tags := dagTraceTags p21_28Mask 5 (dagTagBases p21_28Stock 0x145f820 0x19113222 5) 3 p21_28Data
def p21_28Check := dagCheckNode p21_28Mask p21_28Goal none (dagKnownCloses p21_28Goal p21_28Cuts) 2 p21_28States p21_28Moves p21_28Links p21_28Sample p21_28Tags
def p21_28RootAt (token : Nat) : Bool :=
  let s := rootState p21_28Stock 3 token
  !dagAllowedRoot p21_28Witnesses s.2.1 || dagLocal p21_28Mask p21_28Goal none (dagKnownCloses p21_28Goal p21_28Cuts) s ||
  dagRef 2 p21_28States p21_28Moves p21_28Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_28RootAll_0 : treeBlock 0 64 p21_28RootAt = true := by decide +kernel
theorem p21_28RootAll : treeBlock 0 64 p21_28RootAt = true := p21_28RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_28NodeAll_0 : treeBlock 0 2 p21_28Check = true := by decide +kernel
theorem p21_28NodeAll : treeBlock 0 2 p21_28Check = true := p21_28NodeAll_0
theorem p21_28Roots : dagCheckRoots p21_28Mask p21_28Goal none (dagKnownCloses p21_28Goal p21_28Cuts) p21_28Witnesses (dagRef 2 p21_28States p21_28Moves p21_28Links 0) p21_28Stock 3 = true := p21_28RootAll
theorem p21_28Known : Known p21_28Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_28Lower : Lower p21_28Mask p21_28Stock p21_28Goal 4 := by
  apply lowerDag _ _ _ _ p21_28Autos _ _ _ p21_28Known _ p21_28Roots p21_28NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p21_30Mask : Word := 0x1e0781e
abbrev p21_30Goal : Word := targetWord &&& p21_30Mask
def p21_30Stock := projectDAGStock p21_30Mask sBase [0, 2, 4, 6, 7, 8, 9]
def p21_30Fact : Bound := (p21_30Mask,p21_30Stock,5,p21_30Goal)
def p21_30Witnesses := unpackWitnesses p21_30Stock []
def p21_30Cuts : List Bound := [p21_28Fact]
def p21_30Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p21_30Data : Forest := fun _ => (0,0)
def p21_30States := dagTrace p21_30Mask p21_30Stock 4 p21_30Data
def p21_30MoveCert : List (DagMoveRecord 256) := []
def p21_30Moves := dagMoves p21_30MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_30Autos : DagMovesOK p21_30Mask p21_30Goal 256 p21_30Moves := dagMovesOfCheck (by decide +kernel)
def p21_30Sample : DagSample := (0,0)
def p21_30Tags : Nat → List DagSignals := fun _ => []
def p21_30Check := dagCheckNode p21_30Mask p21_30Goal none (dagKnownCloses p21_30Goal p21_30Cuts) 0 p21_30States p21_30Moves p21_30Links p21_30Sample p21_30Tags
def p21_30RootAt (token : Nat) : Bool :=
  let s := rootState p21_30Stock 4 token
  !dagAllowedRoot p21_30Witnesses s.2.1 || dagLocal p21_30Mask p21_30Goal none (dagKnownCloses p21_30Goal p21_30Cuts) s ||
  dagRef 0 p21_30States p21_30Moves p21_30Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_30RootAll_0 : treeBlock 0 64 p21_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_30RootAll_64 : treeBlock 64 64 p21_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_30RootAll_m1_0 : treeBlock 0 128 p21_30RootAt = true := @treeBlock_merge 0 64 64 p21_30RootAt p21_30RootAll_0 p21_30RootAll_64
theorem p21_30RootAll : treeBlock 0 128 p21_30RootAt = true := p21_30RootAll_m1_0
theorem p21_30NodeAll : treeBlock 0 0 p21_30Check = true := rfl
theorem p21_30Roots : dagCheckRoots p21_30Mask p21_30Goal none (dagKnownCloses p21_30Goal p21_30Cuts) p21_30Witnesses (dagRef 0 p21_30States p21_30Moves p21_30Links 0) p21_30Stock 4 = true := p21_30RootAll
theorem p21_30Known : Known p21_30Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p21_28Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_30Lower : Lower p21_30Mask p21_30Stock p21_30Goal 5 := by
  apply lowerDag _ _ _ _ p21_30Autos _ _ _ p21_30Known _ p21_30Roots p21_30NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p21_30Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p13_22Mask : Word := 0xb5816
abbrev p13_22Goal : Word := targetWord &&& p13_22Mask
def p13_22Stock := projectDAGStock p13_22Mask sBase [0, 2, 3, 6, 7, 9]
def p13_22Fact : Bound := (p13_22Mask,p13_22Stock,4,p13_22Goal)
def p13_22Witnesses := unpackWitnesses p13_22Stock []
def p13_22Cuts : List Bound := []
def p13_22Links : DagLinks := dagLookupLinks 0x119 0x681b 3 1 6 2 0 2
def p13_22Data : Forest := fun i => decodeNode 1 7 0x28b6 i
def p13_22States := dagTrace p13_22Mask p13_22Stock 3 p13_22Data
def p13_22MoveCert : List (DagMoveRecord 256) := []
def p13_22Moves := dagMoves p13_22MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_22Autos : DagMovesOK p13_22Mask p13_22Goal 256 p13_22Moves := dagMovesOfCheck (by decide +kernel)
def p13_22Sample : DagSample := (0x200b08004040c0702c0401,5)
def p13_22Tags := dagTraceTags p13_22Mask 5 (dagTagBases p13_22Stock 0x4d82c9 0x45c6045 5) 3 p13_22Data
def p13_22Check := dagCheckNode p13_22Mask p13_22Goal none (dagKnownCloses p13_22Goal p13_22Cuts) 2 p13_22States p13_22Moves p13_22Links p13_22Sample p13_22Tags
def p13_22RootAt (token : Nat) : Bool :=
  let s := rootState p13_22Stock 3 token
  !dagAllowedRoot p13_22Witnesses s.2.1 || dagLocal p13_22Mask p13_22Goal none (dagKnownCloses p13_22Goal p13_22Cuts) s ||
  dagRef 2 p13_22States p13_22Moves p13_22Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_22RootAll_0 : treeBlock 0 64 p13_22RootAt = true := by decide +kernel
theorem p13_22RootAll : treeBlock 0 64 p13_22RootAt = true := p13_22RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_22NodeAll_0 : treeBlock 0 2 p13_22Check = true := by decide +kernel
theorem p13_22NodeAll : treeBlock 0 2 p13_22Check = true := p13_22NodeAll_0
theorem p13_22Roots : dagCheckRoots p13_22Mask p13_22Goal none (dagKnownCloses p13_22Goal p13_22Cuts) p13_22Witnesses (dagRef 2 p13_22States p13_22Moves p13_22Links 0) p13_22Stock 3 = true := p13_22RootAll
theorem p13_22Known : Known p13_22Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_22Lower : Lower p13_22Mask p13_22Stock p13_22Goal 4 := by
  apply lowerDag _ _ _ _ p13_22Autos _ _ _ p13_22Known _ p13_22Roots p13_22NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p29_30Mask : Word := 0x1ef781e
abbrev p29_30Goal : Word := targetWord &&& p29_30Mask
def p29_30Stock := projectDAGStock p29_30Mask sBase [0, 2, 3, 4, 6, 7, 8, 9]
def p29_30Fact : Bound := (p29_30Mask,p29_30Stock,8,p29_30Goal)
def p29_30Witnesses := unpackWitnesses p29_30Stock []
def p29_30Cuts : List Bound := [p13_14Fact, p29_10Fact, p25_30Fact, p28_30Fact, p28_28Fact, p29_14Fact, p25_26Fact, p28_26Fact, p21_30Fact, p28_12Fact, p13_22Fact]
def p29_30Links : DagLinks := dagLookupLinks 0xc70c70c70c70c70c70c70c70c70c70c70c70c52c41c40c40c40c40c31c21c20c20c20c20c02be2bd1bc1bb1ba1b91b72b52b41b31b12b01af1ae1ad1ab2a92a90a81a62a42a13a019f19f09f09e19d19b29a19919369219209209209119019008f18f08f08f08e18d18d08d08d08d08d08d08d08d08d08d08d08a38738437f57c37757437137107017006d36b26746525c95a25825715614d94a34914904634424134014003b53923813713523413403223113103012e225917e0f80c3057005 0x1f40d3f00e7e028fa011f40d3e1a076040f6681d4103c02077040f8681e807be1a07b335f203de8103c81a78040ee081e0103b81a76340ec681d4cd7801474028d0021c0c73a00e6f034e6051a0073918a6c034e4669ac103880e6a034d2069c24d3781a70628dc051b40d3481a6f92cdcc55b4c536014eb009d4011a40d3400e68628ce0699c0d3381a66640c46996813321a161340ba0859990301a65904ccac6b8cd0af9a05c042b008190d03199a5b04cc468384d03019adf334bc03d74d02e19a5b04cb468364cd6c19a54340af2692c102101a53334940815d8a2b194550348203938cd2382054c38a7259498aa8994d03159e629300da301a4002a9c66914102681a3f01086069300d25c9aca92c92c5520c52381ac60348a0531007618044293482c51000d1f80e3e33474080d8041f19a390407b878f00d1a8083703476628e80d5c814b801d6e010d80d1a80e3304068050cf0e1931b3134060c50bc071831a2e0105e668b80416b20ac64056c6aa98d149a72834c4e09c98131282024f44478848a4d50c962062a3e66a78cd0e9949c31d3662868108c8201802a2e0245bd10a99a943292663a48c508821100401e0243bd106b210c03417e88299084b1a886290ec4018c78280f0407f060fc081f4083d80077 12 4 12 7 0 5
def p29_30Data : Forest := fun i => decodeNode 7 19 0x51c80d361a061335c00817c0d2f8205c034b868168cd6c80e56028a6669440728b144a92c8ec551cc523814c70098e0111c0d233144103474c80b18d559a02a33454682a4d01499aa93345203ca4d01419a2804c506829ccd5399a2762842650840d10e1c1f92c3ec547cca4f98a9f3143e668780d0e81a1b93535258698a8d18a1a03534068680a4d00e9a00835268658a0c81a1901c30668570f0a01a143142206a440a4880e91008220684007080140ec381ac6c34d00631a093340c020199042b20056350ac6814d3829a60504e0a098141002fa204c420926a124b02315043350866810ca4218e84314080841010020150401209e880ccd419948331d066280c10818200301207e8809908101a02f4402c84058d40b14816200263c04078083f8007e000fa001ec003b80 i
def p29_30States := dagTrace p29_30Mask p29_30Stock 7 p29_30Data
def p29_30MoveCert : List (DagMoveRecord 256) := []
def p29_30Moves := dagMoves p29_30MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_30Autos : DagMovesOK p29_30Mask p29_30Goal 256 p29_30Moves := dagMovesOfCheck (by decide +kernel)
def p29_30Sample : DagSample := (0x60101048201208848060c08804220c010580612080540801070301a0b0802c3017068301a170702c04010885826120c0543016068480617010302001,27)
def p29_30Tags := dagTraceTags p29_30Mask 27 (dagTagBases p29_30Stock 0xe1051302c444942363210142968e1001202875014210101 0x324e111130315c00c1102200100020606c8830400670464d0106 27) 7 p29_30Data
def p29_30Check := dagCheckNode p29_30Mask p29_30Goal none (dagKnownCloses p29_30Goal p29_30Cuts) 127 p29_30States p29_30Moves p29_30Links p29_30Sample p29_30Tags
def p29_30RootAt (token : Nat) : Bool :=
  let s := rootState p29_30Stock 7 token
  !dagAllowedRoot p29_30Witnesses s.2.1 || dagLocal p29_30Mask p29_30Goal none (dagKnownCloses p29_30Goal p29_30Cuts) s ||
  dagRef 127 p29_30States p29_30Moves p29_30Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_30RootAll_0 : treeBlock 0 64 p29_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_30RootAll_64 : treeBlock 64 64 p29_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_30RootAll_128 : treeBlock 128 64 p29_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_30RootAll_192 : treeBlock 192 64 p29_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_30RootAll_m1_0 : treeBlock 0 128 p29_30RootAt = true := @treeBlock_merge 0 64 64 p29_30RootAt p29_30RootAll_0 p29_30RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_30RootAll_m1_128 : treeBlock 128 128 p29_30RootAt = true := @treeBlock_merge 128 64 64 p29_30RootAt p29_30RootAll_128 p29_30RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_30RootAll_m2_0 : treeBlock 0 256 p29_30RootAt = true := @treeBlock_merge 0 128 128 p29_30RootAt p29_30RootAll_m1_0 p29_30RootAll_m1_128
theorem p29_30RootAll : treeBlock 0 256 p29_30RootAt = true := p29_30RootAll_m2_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_30NodeAll_0 : treeBlock 0 16 p29_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_30NodeAll_16 : treeBlock 16 16 p29_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_30NodeAll_32 : treeBlock 32 16 p29_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_30NodeAll_48 : treeBlock 48 16 p29_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_30NodeAll_64 : treeBlock 64 16 p29_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_30NodeAll_80 : treeBlock 80 16 p29_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_30NodeAll_96 : treeBlock 96 16 p29_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_30NodeAll_112 : treeBlock 112 15 p29_30Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_30NodeAll_m1_0 : treeBlock 0 32 p29_30Check = true := @treeBlock_merge 0 16 16 p29_30Check p29_30NodeAll_0 p29_30NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_30NodeAll_m1_32 : treeBlock 32 32 p29_30Check = true := @treeBlock_merge 32 16 16 p29_30Check p29_30NodeAll_32 p29_30NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_30NodeAll_m1_64 : treeBlock 64 32 p29_30Check = true := @treeBlock_merge 64 16 16 p29_30Check p29_30NodeAll_64 p29_30NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_30NodeAll_m1_96 : treeBlock 96 31 p29_30Check = true := @treeBlock_merge 96 16 15 p29_30Check p29_30NodeAll_96 p29_30NodeAll_112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_30NodeAll_m2_0 : treeBlock 0 64 p29_30Check = true := @treeBlock_merge 0 32 32 p29_30Check p29_30NodeAll_m1_0 p29_30NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_30NodeAll_m2_64 : treeBlock 64 63 p29_30Check = true := @treeBlock_merge 64 32 31 p29_30Check p29_30NodeAll_m1_64 p29_30NodeAll_m1_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_30NodeAll_m3_0 : treeBlock 0 127 p29_30Check = true := @treeBlock_merge 0 64 63 p29_30Check p29_30NodeAll_m2_0 p29_30NodeAll_m2_64
theorem p29_30NodeAll : treeBlock 0 127 p29_30Check = true := p29_30NodeAll_m3_0
theorem p29_30Roots : dagCheckRoots p29_30Mask p29_30Goal none (dagKnownCloses p29_30Goal p29_30Cuts) p29_30Witnesses (dagRef 127 p29_30States p29_30Moves p29_30Links 0) p29_30Stock 7 = true := p29_30RootAll
theorem p29_30Known : Known p29_30Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p13_22Lower) p28_12Lower) p21_30Lower) p28_26Lower) p25_26Lower) p29_14Lower) p28_28Lower) p28_30Lower) p25_30Lower) p29_10Lower) p13_14Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_30Lower : Lower p29_30Mask p29_30Stock p29_30Goal 8 := by
  apply lowerDag _ _ _ _ p29_30Autos _ _ _ p29_30Known _ p29_30Roots p29_30NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p29_30Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p31_30Mask : Word := 0x1ef7bde
abbrev p31_30Goal : Word := targetWord &&& p31_30Mask
def p31_30Stock := projectDAGStock p31_30Mask sBase [0, 1, 2, 3, 4, 6, 7, 8, 9]
def p31_30Fact : Bound := (p31_30Mask,p31_30Stock,9,p31_30Goal)
def p31_30Witnesses := unpackWitnesses p31_30Stock []
def p31_30Cuts : List Bound := [p31_14Fact, p27_30Fact, p29_30Fact]
def p31_30Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p31_30Data : Forest := fun _ => (0,0)
def p31_30States := dagTrace p31_30Mask p31_30Stock 8 p31_30Data
def p31_30MoveCert : List (DagMoveRecord 256) := []
def p31_30Moves := dagMoves p31_30MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_30Autos : DagMovesOK p31_30Mask p31_30Goal 256 p31_30Moves := dagMovesOfCheck (by decide +kernel)
def p31_30Sample : DagSample := (0,0)
def p31_30Tags : Nat → List DagSignals := fun _ => []
def p31_30Check := dagCheckNode p31_30Mask p31_30Goal none (dagKnownCloses p31_30Goal p31_30Cuts) 0 p31_30States p31_30Moves p31_30Links p31_30Sample p31_30Tags
def p31_30RootAt (token : Nat) : Bool :=
  let s := rootState p31_30Stock 8 token
  !dagAllowedRoot p31_30Witnesses s.2.1 || dagLocal p31_30Mask p31_30Goal none (dagKnownCloses p31_30Goal p31_30Cuts) s ||
  dagRef 0 p31_30States p31_30Moves p31_30Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_30RootAll_0 : treeBlock 0 64 p31_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_30RootAll_64 : treeBlock 64 64 p31_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_30RootAll_128 : treeBlock 128 64 p31_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_30RootAll_192 : treeBlock 192 64 p31_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_30RootAll_256 : treeBlock 256 64 p31_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_30RootAll_320 : treeBlock 320 64 p31_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_30RootAll_384 : treeBlock 384 64 p31_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_30RootAll_448 : treeBlock 448 64 p31_30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_30RootAll_m1_0 : treeBlock 0 128 p31_30RootAt = true := @treeBlock_merge 0 64 64 p31_30RootAt p31_30RootAll_0 p31_30RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_30RootAll_m1_128 : treeBlock 128 128 p31_30RootAt = true := @treeBlock_merge 128 64 64 p31_30RootAt p31_30RootAll_128 p31_30RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_30RootAll_m1_256 : treeBlock 256 128 p31_30RootAt = true := @treeBlock_merge 256 64 64 p31_30RootAt p31_30RootAll_256 p31_30RootAll_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_30RootAll_m1_384 : treeBlock 384 128 p31_30RootAt = true := @treeBlock_merge 384 64 64 p31_30RootAt p31_30RootAll_384 p31_30RootAll_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_30RootAll_m2_0 : treeBlock 0 256 p31_30RootAt = true := @treeBlock_merge 0 128 128 p31_30RootAt p31_30RootAll_m1_0 p31_30RootAll_m1_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_30RootAll_m2_256 : treeBlock 256 256 p31_30RootAt = true := @treeBlock_merge 256 128 128 p31_30RootAt p31_30RootAll_m1_256 p31_30RootAll_m1_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_30RootAll_m3_0 : treeBlock 0 512 p31_30RootAt = true := @treeBlock_merge 0 256 256 p31_30RootAt p31_30RootAll_m2_0 p31_30RootAll_m2_256
theorem p31_30RootAll : treeBlock 0 512 p31_30RootAt = true := p31_30RootAll_m3_0
theorem p31_30NodeAll : treeBlock 0 0 p31_30Check = true := rfl
theorem p31_30Roots : dagCheckRoots p31_30Mask p31_30Goal none (dagKnownCloses p31_30Goal p31_30Cuts) p31_30Witnesses (dagRef 0 p31_30States p31_30Moves p31_30Links 0) p31_30Stock 8 = true := p31_30RootAll
theorem p31_30Known : Known p31_30Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p29_30Lower) p27_30Lower) p31_14Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_30Lower : Lower p31_30Mask p31_30Stock p31_30Goal 9 := by
  apply lowerDag _ _ _ _ p31_30Autos _ _ _ p31_30Known _ p31_30Roots p31_30NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p31_30Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel

def prootMask : Word := 0x1ffffff
abbrev prootGoal : Word := targetWord &&& prootMask
def prootStock := projectDAGStock prootMask sBase [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
def prootFact : Bound := (prootMask,prootStock,10,prootGoal)
def prootWitnesses := unpackWitnesses prootStock []
def prootCuts : List Bound := [p31_15Fact, p31_30Fact]
def prootLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def prootData : Forest := fun _ => (0,0)
def prootStates := dagTrace prootMask prootStock 9 prootData
def prootMoveCert : List (DagMoveRecord 256) := []
def prootMoves := dagMoves prootMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootAutos : DagMovesOK prootMask prootGoal 256 prootMoves := dagMovesOfCheck (by decide +kernel)
def prootSample : DagSample := (0,0)
def prootTags : Nat → List DagSignals := fun _ => []
def prootCheck := dagCheckNode prootMask prootGoal none (dagKnownCloses prootGoal prootCuts) 0 prootStates prootMoves prootLinks prootSample prootTags
def prootRootAt (token : Nat) : Bool :=
  let s := rootState prootStock 9 token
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
theorem prootRootAll_m3_0 : treeBlock 0 512 prootRootAt = true := @treeBlock_merge 0 256 256 prootRootAt prootRootAll_m2_0 prootRootAll_m2_256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m3_512 : treeBlock 512 512 prootRootAt = true := @treeBlock_merge 512 256 256 prootRootAt prootRootAll_m2_512 prootRootAll_m2_768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m4_0 : treeBlock 0 1024 prootRootAt = true := @treeBlock_merge 0 512 512 prootRootAt prootRootAll_m3_0 prootRootAll_m3_512
theorem prootRootAll : treeBlock 0 1024 prootRootAt = true := prootRootAll_m4_0
theorem prootNodeAll : treeBlock 0 0 prootCheck = true := rfl
theorem prootRoots : dagCheckRoots prootMask prootGoal none (dagKnownCloses prootGoal prootCuts) prootWitnesses (dagRef 0 prootStates prootMoves prootLinks 0) prootStock 9 = true := prootRootAll
theorem prootKnown : Known prootCuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p31_30Lower) p31_15Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootLower : Lower prootMask prootStock prootGoal 10 := by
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
    rcases h with rfl | rfl <;> decide +kernel

theorem promLower (raw : List (BitVec 25)) (goal : BitVec 25) (min : Nat) (A : Fin 5 → Fin 5 → Bool)
    (hRaw : ∀ u v : Fin 5, raw.map (fun w => w.getLsbD (5 * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ u v : Fin 5, goal.getLsbD (5 * u.val + v.val) = A u v)
    (claim : Lower (fullMask 25) (raw.map BitVec.toNat) goal.toNat min)
    (C : PEqualNP.CircuitLowerBounds.Circuit) (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hrep : PEqualNP.Represents.Represents A C) : min ≤ C.size := by
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates hfan
  let eb := C.gates.foldl hcsStep raw
  have same : eb.getD C.output 0 = goal := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let u : Fin 5 := ⟨j / 5, by omega⟩
    let v : Fin 5 := ⟨j % 5, by omega⟩
    have e : 5 * u.val + v.val = j := by
      show 5 * (j / 5) + j % 5 = j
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
  have av : AvailableWord (fullMask 25) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length = C.size := rfl
  omega

open PEqualNP.CircuitLowerBounds

def exampleCircuit : Circuit := ⟨[⟨.or, [0, 6]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [3, 4]⟩, ⟨.or, [3, 8]⟩, ⟨.and, [10, 11]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [8, 12]⟩, ⟨.or, [15, 9]⟩, ⟨.not, [17]⟩, ⟨.or, [18, 16]⟩], 19⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exactLower (C : PEqualNP.CircuitLowerBounds.Circuit) (hf : PEqualNP.MetaComplexity.FanInTwo C)
    (hr : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15998115 (5 * i.val + j.val)) C) : 10 ≤ C.size := by
  let raw : List (BitVec 25) := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210]
  let target : BitVec 25 := 0xf41ca3
  have lower : Lower (fullMask 25) (raw.map BitVec.toNat) target.toNat 10 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) prootLower
  exact promLower raw target 10 _ (by decide +kernel) (by decide +kernel) lower C hf hr

end PEqualNP.Outside.V_meta_123844__k10

open PEqualNP.Outside.V_meta_123844__k10 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_123844__k10 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15998115 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 15998115 (5 * i.val + j.val)) C →
  10 ≤ C.size) := by
  refine ⟨⟨exampleCircuit, ?_, ?_, ?_, ?_⟩, fun C hf _ hr => exactLower C hf hr⟩
  · simp [exampleCircuit, PEqualNP.MetaComplexity.FanInTwo]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
