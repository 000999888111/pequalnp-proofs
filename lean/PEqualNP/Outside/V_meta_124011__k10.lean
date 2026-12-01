import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.V_meta_124011__k10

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
def targetWord : Word := 0x177a4e2

def p5_3Mask : Word := 0xc03
abbrev p5_3Goal : Word := targetWord &&& p5_3Mask
def p5_3Stock := projectDAGStock p5_3Mask sBase [0, 2, 5, 6]
def p5_3Fact : Bound := (p5_3Mask,p5_3Stock,3,p5_3Goal)
def p5_3Witnesses := unpackWitnesses p5_3Stock []
def p5_3Cuts : List Bound := []
def p5_3Links : DagLinks := dagLookupLinks 0x20820804 0x74a4b05 6 3 4 3 0 4
def p5_3Data : Forest := fun i => decodeNode 1 5 0xa498a i
def p5_3States := dagTrace p5_3Mask p5_3Stock 2 p5_3Data
def p5_3MoveCert : List (DagMoveRecord 256) := []
def p5_3Moves := dagMoves p5_3MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5_3Autos : DagMovesOK p5_3Mask p5_3Goal 256 p5_3Moves := dagMovesOfCheck (by decide +kernel)
def p5_3Sample : DagSample := (0x58280001,2)
def p5_3Tags := dagTraceTags p5_3Mask 2 (dagTagBases p5_3Stock 0x69 0x99 2) 2 p5_3Data
def p5_3Check := dagCheckNode p5_3Mask p5_3Goal none (dagKnownCloses p5_3Goal p5_3Cuts) 4 p5_3States p5_3Moves p5_3Links p5_3Sample p5_3Tags
def p5_3RootAt (token : Nat) : Bool :=
  let s := rootState p5_3Stock 2 token
  !dagAllowedRoot p5_3Witnesses s.2.1 || dagLocal p5_3Mask p5_3Goal none (dagKnownCloses p5_3Goal p5_3Cuts) s ||
  dagRef 4 p5_3States p5_3Moves p5_3Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5_3RootAll_0 : treeBlock 0 16 p5_3RootAt = true := by decide +kernel
theorem p5_3RootAll : treeBlock 0 16 p5_3RootAt = true := p5_3RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5_3NodeAll_0 : treeBlock 0 4 p5_3Check = true := by decide +kernel
theorem p5_3NodeAll : treeBlock 0 4 p5_3Check = true := p5_3NodeAll_0
theorem p5_3Roots : dagCheckRoots p5_3Mask p5_3Goal none (dagKnownCloses p5_3Goal p5_3Cuts) p5_3Witnesses (dagRef 4 p5_3States p5_3Moves p5_3Links 0) p5_3Stock 2 = true := p5_3RootAll
theorem p5_3Known : Known p5_3Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5_3Lower : Lower p5_3Mask p5_3Stock p5_3Goal 3 := by
  apply lowerDag _ _ _ _ p5_3Autos _ _ _ p5_3Known _ p5_3Roots p5_3NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p13_3Mask : Word := 0x18c03
abbrev p13_3Goal : Word := targetWord &&& p13_3Mask
def p13_3Stock := projectDAGStock p13_3Mask sBase [0, 2, 3, 5, 6]
def p13_3Fact : Bound := (p13_3Mask,p13_3Stock,4,p13_3Goal)
def p13_3Witnesses := unpackWitnesses p13_3Stock []
def p13_3Cuts : List Bound := [p5_3Fact]
def p13_3Links : DagLinks := dagLookupLinks 0x882 0x198b 4 2 5 2 0 3
def p13_3Data : Forest := fun i => decodeNode 1 6 0x996 i
def p13_3States := dagTrace p13_3Mask p13_3Stock 3 p13_3Data
def p13_3MoveCert : List (DagMoveRecord 256) := []
def p13_3Moves := dagMoves p13_3MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_3Autos : DagMovesOK p13_3Mask p13_3Goal 256 p13_3Moves := dagMovesOfCheck (by decide +kernel)
def p13_3Sample : DagSample := (0x5804160a00004000f,4)
def p13_3Tags := dagTraceTags p13_3Mask 4 (dagTagBases p13_3Stock 0xa514a 0xc30c3 4) 3 p13_3Data
def p13_3Check := dagCheckNode p13_3Mask p13_3Goal none (dagKnownCloses p13_3Goal p13_3Cuts) 2 p13_3States p13_3Moves p13_3Links p13_3Sample p13_3Tags
def p13_3RootAt (token : Nat) : Bool :=
  let s := rootState p13_3Stock 3 token
  !dagAllowedRoot p13_3Witnesses s.2.1 || dagLocal p13_3Mask p13_3Goal none (dagKnownCloses p13_3Goal p13_3Cuts) s ||
  dagRef 2 p13_3States p13_3Moves p13_3Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_3RootAll_0 : treeBlock 0 32 p13_3RootAt = true := by decide +kernel
theorem p13_3RootAll : treeBlock 0 32 p13_3RootAt = true := p13_3RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_3NodeAll_0 : treeBlock 0 2 p13_3Check = true := by decide +kernel
theorem p13_3NodeAll : treeBlock 0 2 p13_3Check = true := p13_3NodeAll_0
theorem p13_3Roots : dagCheckRoots p13_3Mask p13_3Goal none (dagKnownCloses p13_3Goal p13_3Cuts) p13_3Witnesses (dagRef 2 p13_3States p13_3Moves p13_3Links 0) p13_3Stock 3 = true := p13_3RootAll
theorem p13_3Known : Known p13_3Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p5_3Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_3Lower : Lower p13_3Mask p13_3Stock p13_3Goal 4 := by
  apply lowerDag _ _ _ _ p13_3Autos _ _ _ p13_3Known _ p13_3Roots p13_3NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p13_3Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p5_10Mask : Word := 0x280a
abbrev p5_10Goal : Word := targetWord &&& p5_10Mask
def p5_10Stock := projectDAGStock p5_10Mask sBase [0, 2, 6, 8]
def p5_10Fact : Bound := (p5_10Mask,p5_10Stock,3,p5_10Goal)
def p5_10Witnesses := unpackWitnesses p5_10Stock []
def p5_10Cuts : List Bound := []
def p5_10Links : DagLinks := dagLookupLinks 0x20820804 0x74a4b05 6 3 4 3 0 4
def p5_10Data : Forest := fun i => decodeNode 1 5 0xa498a i
def p5_10States := dagTrace p5_10Mask p5_10Stock 2 p5_10Data
def p5_10MoveCert : List (DagMoveRecord 256) := []
def p5_10Moves := dagMoves p5_10MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5_10Autos : DagMovesOK p5_10Mask p5_10Goal 256 p5_10Moves := dagMovesOfCheck (by decide +kernel)
def p5_10Sample : DagSample := (0x58340601,2)
def p5_10Tags := dagTraceTags p5_10Mask 2 (dagTagBases p5_10Stock 0x99 0x69 2) 2 p5_10Data
def p5_10Check := dagCheckNode p5_10Mask p5_10Goal none (dagKnownCloses p5_10Goal p5_10Cuts) 4 p5_10States p5_10Moves p5_10Links p5_10Sample p5_10Tags
def p5_10RootAt (token : Nat) : Bool :=
  let s := rootState p5_10Stock 2 token
  !dagAllowedRoot p5_10Witnesses s.2.1 || dagLocal p5_10Mask p5_10Goal none (dagKnownCloses p5_10Goal p5_10Cuts) s ||
  dagRef 4 p5_10States p5_10Moves p5_10Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5_10RootAll_0 : treeBlock 0 16 p5_10RootAt = true := by decide +kernel
theorem p5_10RootAll : treeBlock 0 16 p5_10RootAt = true := p5_10RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5_10NodeAll_0 : treeBlock 0 4 p5_10Check = true := by decide +kernel
theorem p5_10NodeAll : treeBlock 0 4 p5_10Check = true := p5_10NodeAll_0
theorem p5_10Roots : dagCheckRoots p5_10Mask p5_10Goal none (dagKnownCloses p5_10Goal p5_10Cuts) p5_10Witnesses (dagRef 4 p5_10States p5_10Moves p5_10Links 0) p5_10Stock 2 = true := p5_10RootAll
theorem p5_10Known : Known p5_10Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5_10Lower : Lower p5_10Mask p5_10Stock p5_10Goal 3 := by
  apply lowerDag _ _ _ _ p5_10Autos _ _ _ p5_10Known _ p5_10Roots p5_10NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p5_11Mask : Word := 0x2c0b
abbrev p5_11Goal : Word := targetWord &&& p5_11Mask
def p5_11Stock := projectDAGStock p5_11Mask sBase [0, 2, 5, 6, 8]
def p5_11Fact : Bound := (p5_11Mask,p5_11Stock,4,p5_11Goal)
def p5_11Witnesses := unpackWitnesses p5_11Stock []
def p5_11Cuts : List Bound := [p5_3Fact, p5_10Fact]
def p5_11Links : DagLinks := dagLookupLinks 0xccc3 0x2b689 4 2 4 2 0 3
def p5_11Data : Forest := fun i => decodeNode 1 5 0x5a92 i
def p5_11States := dagTrace p5_11Mask p5_11Stock 3 p5_11Data
def p5_11MoveCert : List (DagMoveRecord 256) := []
def p5_11Moves := dagMoves p5_11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5_11Autos : DagMovesOK p5_11Mask p5_11Goal 256 p5_11Moves := dagMovesOfCheck (by decide +kernel)
def p5_11Sample : DagSample := (0x28160100004160a,4)
def p5_11Tags := dagTraceTags p5_11Mask 4 (dagTagBases p5_11Stock 0x6996 0x5a5a 4) 3 p5_11Data
def p5_11Check := dagCheckNode p5_11Mask p5_11Goal none (dagKnownCloses p5_11Goal p5_11Cuts) 3 p5_11States p5_11Moves p5_11Links p5_11Sample p5_11Tags
def p5_11RootAt (token : Nat) : Bool :=
  let s := rootState p5_11Stock 3 token
  !dagAllowedRoot p5_11Witnesses s.2.1 || dagLocal p5_11Mask p5_11Goal none (dagKnownCloses p5_11Goal p5_11Cuts) s ||
  dagRef 3 p5_11States p5_11Moves p5_11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5_11RootAll_0 : treeBlock 0 32 p5_11RootAt = true := by decide +kernel
theorem p5_11RootAll : treeBlock 0 32 p5_11RootAt = true := p5_11RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5_11NodeAll_0 : treeBlock 0 3 p5_11Check = true := by decide +kernel
theorem p5_11NodeAll : treeBlock 0 3 p5_11Check = true := p5_11NodeAll_0
theorem p5_11Roots : dagCheckRoots p5_11Mask p5_11Goal none (dagKnownCloses p5_11Goal p5_11Cuts) p5_11Witnesses (dagRef 3 p5_11States p5_11Moves p5_11Links 0) p5_11Stock 3 = true := p5_11RootAll
theorem p5_11Known : Known p5_11Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p5_10Lower) p5_3Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5_11Lower : Lower p5_11Mask p5_11Stock p5_11Goal 4 := by
  apply lowerDag _ _ _ _ p5_11Autos _ _ _ p5_11Known _ p5_11Roots p5_11NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p5_11Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p13_10Mask : Word := 0x5280a
abbrev p13_10Goal : Word := targetWord &&& p13_10Mask
def p13_10Stock := projectDAGStock p13_10Mask sBase [0, 2, 3, 6, 8]
def p13_10Fact : Bound := (p13_10Mask,p13_10Stock,4,p13_10Goal)
def p13_10Witnesses := unpackWitnesses p13_10Stock []
def p13_10Cuts : List Bound := [p5_10Fact]
def p13_10Links : DagLinks := dagLookupLinks 0x882 0x198b 4 2 5 2 0 3
def p13_10Data : Forest := fun i => decodeNode 1 6 0x996 i
def p13_10States := dagTrace p13_10Mask p13_10Stock 3 p13_10Data
def p13_10MoveCert : List (DagMoveRecord 256) := []
def p13_10Moves := dagMoves p13_10MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_10Autos : DagMovesOK p13_10Mask p13_10Goal 256 p13_10Moves := dagMovesOfCheck (by decide +kernel)
def p13_10Sample : DagSample := (0x5804160d018041610,4)
def p13_10Tags := dagTraceTags p13_10Mask 4 (dagTagBases p13_10Stock 0x4b14a 0x2d0d2 4) 3 p13_10Data
def p13_10Check := dagCheckNode p13_10Mask p13_10Goal none (dagKnownCloses p13_10Goal p13_10Cuts) 2 p13_10States p13_10Moves p13_10Links p13_10Sample p13_10Tags
def p13_10RootAt (token : Nat) : Bool :=
  let s := rootState p13_10Stock 3 token
  !dagAllowedRoot p13_10Witnesses s.2.1 || dagLocal p13_10Mask p13_10Goal none (dagKnownCloses p13_10Goal p13_10Cuts) s ||
  dagRef 2 p13_10States p13_10Moves p13_10Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_10RootAll_0 : treeBlock 0 32 p13_10RootAt = true := by decide +kernel
theorem p13_10RootAll : treeBlock 0 32 p13_10RootAt = true := p13_10RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_10NodeAll_0 : treeBlock 0 2 p13_10Check = true := by decide +kernel
theorem p13_10NodeAll : treeBlock 0 2 p13_10Check = true := p13_10NodeAll_0
theorem p13_10Roots : dagCheckRoots p13_10Mask p13_10Goal none (dagKnownCloses p13_10Goal p13_10Cuts) p13_10Witnesses (dagRef 2 p13_10States p13_10Moves p13_10Links 0) p13_10Stock 3 = true := p13_10RootAll
theorem p13_10Known : Known p13_10Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p5_10Lower)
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
    rcases h with rfl <;> decide +kernel

def p13_11Mask : Word := 0x5ac0b
abbrev p13_11Goal : Word := targetWord &&& p13_11Mask
def p13_11Stock := projectDAGStock p13_11Mask sBase [0, 2, 3, 5, 6, 8]
def p13_11Fact : Bound := (p13_11Mask,p13_11Stock,5,p13_11Goal)
def p13_11Witnesses := unpackWitnesses p13_11Stock []
def p13_11Cuts : List Bound := [p13_3Fact, p5_11Fact, p13_10Fact]
def p13_11Links : DagLinks := dagLookupLinks 0xcc61 0xb1a41e013 4 2 10 2 0 3
def p13_11Data : Forest := fun i => decodeNode 1 11 0x18d41e826 i
def p13_11States := dagTrace p13_11Mask p13_11Stock 4 p13_11Data
def p13_11MoveCert : List (DagMoveRecord 256) := []
def p13_11Moves := dagMoves p13_11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_11Autos : DagMovesOK p13_11Mask p13_11Goal 256 p13_11Moves := dagMovesOfCheck (by decide +kernel)
def p13_11Sample : DagSample := (0x160a05804000105840000f,5)
def p13_11Tags := dagTraceTags p13_11Mask 5 (dagTagBases p13_11Stock 0xe88e0c 0x1a28345 5) 4 p13_11Data
def p13_11Check := dagCheckNode p13_11Mask p13_11Goal none (dagKnownCloses p13_11Goal p13_11Cuts) 3 p13_11States p13_11Moves p13_11Links p13_11Sample p13_11Tags
def p13_11RootAt (token : Nat) : Bool :=
  let s := rootState p13_11Stock 4 token
  !dagAllowedRoot p13_11Witnesses s.2.1 || dagLocal p13_11Mask p13_11Goal none (dagKnownCloses p13_11Goal p13_11Cuts) s ||
  dagRef 3 p13_11States p13_11Moves p13_11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_11RootAll_0 : treeBlock 0 64 p13_11RootAt = true := by decide +kernel
theorem p13_11RootAll : treeBlock 0 64 p13_11RootAt = true := p13_11RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_11NodeAll_0 : treeBlock 0 3 p13_11Check = true := by decide +kernel
theorem p13_11NodeAll : treeBlock 0 3 p13_11Check = true := p13_11NodeAll_0
theorem p13_11Roots : dagCheckRoots p13_11Mask p13_11Goal none (dagKnownCloses p13_11Goal p13_11Cuts) p13_11Witnesses (dagRef 3 p13_11States p13_11Moves p13_11Links 0) p13_11Stock 4 = true := p13_11RootAll
theorem p13_11Known : Known p13_11Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p13_10Lower) p5_11Lower) p13_3Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_11Lower : Lower p13_11Mask p13_11Stock p13_11Goal 5 := by
  apply lowerDag _ _ _ _ p13_11Autos _ _ _ p13_11Known _ p13_11Roots p13_11NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p13_11Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel

def p7_3Mask : Word := 0xc63
abbrev p7_3Goal : Word := targetWord &&& p7_3Mask
def p7_3Stock := projectDAGStock p7_3Mask sBase [0, 1, 2, 5, 6]
def p7_3Fact : Bound := (p7_3Mask,p7_3Stock,4,p7_3Goal)
def p7_3Witnesses := unpackWitnesses p7_3Stock []
def p7_3Cuts : List Bound := [p5_3Fact]
def p7_3Links : DagLinks := dagLookupLinks 0x882 0x1a8d 4 2 5 2 0 3
def p7_3Data : Forest := fun i => decodeNode 1 6 0xa9a i
def p7_3States := dagTrace p7_3Mask p7_3Stock 3 p7_3Data
def p7_3MoveCert : List (DagMoveRecord 256) := []
def p7_3Moves := dagMoves p7_3MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_3Autos : DagMovesOK p7_3Mask p7_3Goal 256 p7_3Moves := dagMovesOfCheck (by decide +kernel)
def p7_3Sample : DagSample := (0x5804160a000040005,4)
def p7_3Tags := dagTraceTags p7_3Mask 4 (dagTagBases p7_3Stock 0xa541a 0xc3c03 4) 3 p7_3Data
def p7_3Check := dagCheckNode p7_3Mask p7_3Goal none (dagKnownCloses p7_3Goal p7_3Cuts) 2 p7_3States p7_3Moves p7_3Links p7_3Sample p7_3Tags
def p7_3RootAt (token : Nat) : Bool :=
  let s := rootState p7_3Stock 3 token
  !dagAllowedRoot p7_3Witnesses s.2.1 || dagLocal p7_3Mask p7_3Goal none (dagKnownCloses p7_3Goal p7_3Cuts) s ||
  dagRef 2 p7_3States p7_3Moves p7_3Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_3RootAll_0 : treeBlock 0 32 p7_3RootAt = true := by decide +kernel
theorem p7_3RootAll : treeBlock 0 32 p7_3RootAt = true := p7_3RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_3NodeAll_0 : treeBlock 0 2 p7_3Check = true := by decide +kernel
theorem p7_3NodeAll : treeBlock 0 2 p7_3Check = true := p7_3NodeAll_0
theorem p7_3Roots : dagCheckRoots p7_3Mask p7_3Goal none (dagKnownCloses p7_3Goal p7_3Cuts) p7_3Witnesses (dagRef 2 p7_3States p7_3Moves p7_3Links 0) p7_3Stock 3 = true := p7_3RootAll
theorem p7_3Known : Known p7_3Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p5_3Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_3Lower : Lower p7_3Mask p7_3Stock p7_3Goal 4 := by
  apply lowerDag _ _ _ _ p7_3Autos _ _ _ p7_3Known _ p7_3Roots p7_3NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p7_3Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p6_10Mask : Word := 0x2940
abbrev p6_10Goal : Word := targetWord &&& p6_10Mask
def p6_10Stock := projectDAGStock p6_10Mask sBase [1, 2, 6, 8]
def p6_10Fact : Bound := (p6_10Mask,p6_10Stock,3,p6_10Goal)
def p6_10Witnesses := unpackWitnesses p6_10Stock []
def p6_10Cuts : List Bound := []
def p6_10Links : DagLinks := dagLookupLinks 0x20820804 0x74a4b05 6 3 4 3 0 4
def p6_10Data : Forest := fun i => decodeNode 1 5 0xa498a i
def p6_10States := dagTrace p6_10Mask p6_10Stock 2 p6_10Data
def p6_10MoveCert : List (DagMoveRecord 256) := []
def p6_10Moves := dagMoves p6_10MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6_10Autos : DagMovesOK p6_10Mask p6_10Goal 256 p6_10Moves := dagMovesOfCheck (by decide +kernel)
def p6_10Sample : DagSample := (0x58341006,2)
def p6_10Tags := dagTraceTags p6_10Mask 2 (dagTagBases p6_10Stock 0x99 0x69 2) 2 p6_10Data
def p6_10Check := dagCheckNode p6_10Mask p6_10Goal none (dagKnownCloses p6_10Goal p6_10Cuts) 4 p6_10States p6_10Moves p6_10Links p6_10Sample p6_10Tags
def p6_10RootAt (token : Nat) : Bool :=
  let s := rootState p6_10Stock 2 token
  !dagAllowedRoot p6_10Witnesses s.2.1 || dagLocal p6_10Mask p6_10Goal none (dagKnownCloses p6_10Goal p6_10Cuts) s ||
  dagRef 4 p6_10States p6_10Moves p6_10Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6_10RootAll_0 : treeBlock 0 16 p6_10RootAt = true := by decide +kernel
theorem p6_10RootAll : treeBlock 0 16 p6_10RootAt = true := p6_10RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6_10NodeAll_0 : treeBlock 0 4 p6_10Check = true := by decide +kernel
theorem p6_10NodeAll : treeBlock 0 4 p6_10Check = true := p6_10NodeAll_0
theorem p6_10Roots : dagCheckRoots p6_10Mask p6_10Goal none (dagKnownCloses p6_10Goal p6_10Cuts) p6_10Witnesses (dagRef 4 p6_10States p6_10Moves p6_10Links 0) p6_10Stock 2 = true := p6_10RootAll
theorem p6_10Known : Known p6_10Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6_10Lower : Lower p6_10Mask p6_10Stock p6_10Goal 3 := by
  apply lowerDag _ _ _ _ p6_10Autos _ _ _ p6_10Known _ p6_10Roots p6_10NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p7_10Mask : Word := 0x294a
abbrev p7_10Goal : Word := targetWord &&& p7_10Mask
def p7_10Stock := projectDAGStock p7_10Mask sBase [0, 1, 2, 6, 8]
def p7_10Fact : Bound := (p7_10Mask,p7_10Stock,4,p7_10Goal)
def p7_10Witnesses := unpackWitnesses p7_10Stock []
def p7_10Cuts : List Bound := [p5_10Fact, p6_10Fact]
def p7_10Links : DagLinks := dagLookupLinks 0xccc3 0x171a0c 4 2 5 2 0 3
def p7_10Data : Forest := fun i => decodeNode 1 6 0x38a18 i
def p7_10States := dagTrace p7_10Mask p7_10Stock 3 p7_10Data
def p7_10MoveCert : List (DagMoveRecord 256) := []
def p7_10Moves := dagMoves p7_10MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_10Autos : DagMovesOK p7_10Mask p7_10Goal 256 p7_10Moves := dagMovesOfCheck (by decide +kernel)
def p7_10Sample : DagSample := (0x58340601018341601,4)
def p7_10Tags := dagTraceTags p7_10Mask 4 (dagTagBases p7_10Stock 0xa5a05 0x69906 4) 3 p7_10Data
def p7_10Check := dagCheckNode p7_10Mask p7_10Goal none (dagKnownCloses p7_10Goal p7_10Cuts) 3 p7_10States p7_10Moves p7_10Links p7_10Sample p7_10Tags
def p7_10RootAt (token : Nat) : Bool :=
  let s := rootState p7_10Stock 3 token
  !dagAllowedRoot p7_10Witnesses s.2.1 || dagLocal p7_10Mask p7_10Goal none (dagKnownCloses p7_10Goal p7_10Cuts) s ||
  dagRef 3 p7_10States p7_10Moves p7_10Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_10RootAll_0 : treeBlock 0 32 p7_10RootAt = true := by decide +kernel
theorem p7_10RootAll : treeBlock 0 32 p7_10RootAt = true := p7_10RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_10NodeAll_0 : treeBlock 0 3 p7_10Check = true := by decide +kernel
theorem p7_10NodeAll : treeBlock 0 3 p7_10Check = true := p7_10NodeAll_0
theorem p7_10Roots : dagCheckRoots p7_10Mask p7_10Goal none (dagKnownCloses p7_10Goal p7_10Cuts) p7_10Witnesses (dagRef 3 p7_10States p7_10Moves p7_10Links 0) p7_10Stock 3 = true := p7_10RootAll
theorem p7_10Known : Known p7_10Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p6_10Lower) p5_10Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_10Lower : Lower p7_10Mask p7_10Stock p7_10Goal 4 := by
  apply lowerDag _ _ _ _ p7_10Autos _ _ _ p7_10Known _ p7_10Roots p7_10NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p7_10Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p6_11Mask : Word := 0x2d60
abbrev p6_11Goal : Word := targetWord &&& p6_11Mask
def p6_11Stock := projectDAGStock p6_11Mask sBase [1, 2, 5, 6, 8]
def p6_11Fact : Bound := (p6_11Mask,p6_11Stock,4,p6_11Goal)
def p6_11Witnesses := unpackWitnesses p6_11Stock []
def p6_11Cuts : List Bound := [p6_10Fact]
def p6_11Links : DagLinks := dagLookupLinks 0x882 0x1d19 4 2 5 2 0 3
def p6_11Data : Forest := fun i => decodeNode 1 6 0xd32 i
def p6_11States := dagTrace p6_11Mask p6_11Stock 3 p6_11Data
def p6_11MoveCert : List (DagMoveRecord 256) := []
def p6_11Moves := dagMoves p6_11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6_11Autos : DagMovesOK p6_11Mask p6_11Goal 256 p6_11Moves := dagMovesOfCheck (by decide +kernel)
def p6_11Sample : DagSample := (0x4018100d058181005,4)
def p6_11Tags := dagTraceTags p6_11Mask 4 (dagTagBases p6_11Stock 0x4a14b 0xd202d 4) 3 p6_11Data
def p6_11Check := dagCheckNode p6_11Mask p6_11Goal none (dagKnownCloses p6_11Goal p6_11Cuts) 2 p6_11States p6_11Moves p6_11Links p6_11Sample p6_11Tags
def p6_11RootAt (token : Nat) : Bool :=
  let s := rootState p6_11Stock 3 token
  !dagAllowedRoot p6_11Witnesses s.2.1 || dagLocal p6_11Mask p6_11Goal none (dagKnownCloses p6_11Goal p6_11Cuts) s ||
  dagRef 2 p6_11States p6_11Moves p6_11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6_11RootAll_0 : treeBlock 0 32 p6_11RootAt = true := by decide +kernel
theorem p6_11RootAll : treeBlock 0 32 p6_11RootAt = true := p6_11RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6_11NodeAll_0 : treeBlock 0 2 p6_11Check = true := by decide +kernel
theorem p6_11NodeAll : treeBlock 0 2 p6_11Check = true := p6_11NodeAll_0
theorem p6_11Roots : dagCheckRoots p6_11Mask p6_11Goal none (dagKnownCloses p6_11Goal p6_11Cuts) p6_11Witnesses (dagRef 2 p6_11States p6_11Moves p6_11Links 0) p6_11Stock 3 = true := p6_11RootAll
theorem p6_11Known : Known p6_11Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p6_10Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6_11Lower : Lower p6_11Mask p6_11Stock p6_11Goal 4 := by
  apply lowerDag _ _ _ _ p6_11Autos _ _ _ p6_11Known _ p6_11Roots p6_11NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p6_11Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p7_11Mask : Word := 0x2d6b
abbrev p7_11Goal : Word := targetWord &&& p7_11Mask
def p7_11Stock := projectDAGStock p7_11Mask sBase [0, 1, 2, 5, 6, 8]
def p7_11Fact : Bound := (p7_11Mask,p7_11Stock,6,p7_11Goal)
def p7_11Witnesses := unpackWitnesses p7_11Stock []
def p7_11Cuts : List Bound := [p7_3Fact, p7_10Fact, p5_11Fact, p6_11Fact, p5_3Fact, p6_10Fact]
def p7_11Links : DagLinks := dagLookupLinks 0xec1d83b0760ec1d83b0760ec1d83b0703dc3b0750ea0d41a0740661cc190710e20c03802f0de0b83702e05c0b81702e05c0b81686c0d0498518e20be3706c8d90301600c0170aa24c480d00010 0x6cca35051901cd31a678d32c518810c58e60c730c51781cbd8edc022d025631caf1a54d02908140289c1a4c0a2563920348c1444c721c6903287c1a3cca5d03ce01c6d94b40a1903cc3285d8e2d8a15050a31d4c1524c751638802a3c1f9c0f8d07a603b2c1b940d8906a40331c178c0b8505a202b0c0f84078103a001b 11 5 11 6 0 6
def p7_11Data : Forest := fun i => decodeNode 6 17 0x328b014598d2bc695628a58e498a2163ae8086c0924c711c6883404020200a1006878283d8e1c0d0e050731c371a18ca0c06863292c0f16070b6525028280f14ca086382e28101408c7430541b1d098e040a8207e003e001e800ec006e0036001a800cc005e002e0016800ac003e001e000e8006c0 i
def p7_11States := dagTrace p7_11Mask p7_11Stock 5 p7_11Data
def p7_11MoveCert : List (DagMoveRecord 256) := []
def p7_11Moves := dagMoves p7_11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_11Autos : DagMovesOK p7_11Mask p7_11Goal 256 p7_11Moves := dagMovesOfCheck (by decide +kernel)
def p7_11Sample : DagSample := (0xd04004060504018060d04034160a01804160100014000a00004160d040141606,15)
def p7_11Tags := dagTraceTags p7_11Mask 15 (dagTagBases p7_11Stock 0x230228c922651c50c11a0c8 0x1f4101458070051550154b8 15) 5 p7_11Data
def p7_11Check := dagCheckNode p7_11Mask p7_11Goal none (dagKnownCloses p7_11Goal p7_11Cuts) 55 p7_11States p7_11Moves p7_11Links p7_11Sample p7_11Tags
def p7_11RootAt (token : Nat) : Bool :=
  let s := rootState p7_11Stock 5 token
  !dagAllowedRoot p7_11Witnesses s.2.1 || dagLocal p7_11Mask p7_11Goal none (dagKnownCloses p7_11Goal p7_11Cuts) s ||
  dagRef 55 p7_11States p7_11Moves p7_11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_11RootAll_0 : treeBlock 0 64 p7_11RootAt = true := by decide +kernel
theorem p7_11RootAll : treeBlock 0 64 p7_11RootAt = true := p7_11RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_11NodeAll_0 : treeBlock 0 16 p7_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_11NodeAll_16 : treeBlock 16 16 p7_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_11NodeAll_32 : treeBlock 32 16 p7_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_11NodeAll_48 : treeBlock 48 7 p7_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_11NodeAll_m1_0 : treeBlock 0 32 p7_11Check = true := @treeBlock_merge 0 16 16 p7_11Check p7_11NodeAll_0 p7_11NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_11NodeAll_m1_32 : treeBlock 32 23 p7_11Check = true := @treeBlock_merge 32 16 7 p7_11Check p7_11NodeAll_32 p7_11NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_11NodeAll_m2_0 : treeBlock 0 55 p7_11Check = true := @treeBlock_merge 0 32 23 p7_11Check p7_11NodeAll_m1_0 p7_11NodeAll_m1_32
theorem p7_11NodeAll : treeBlock 0 55 p7_11Check = true := p7_11NodeAll_m2_0
theorem p7_11Roots : dagCheckRoots p7_11Mask p7_11Goal none (dagKnownCloses p7_11Goal p7_11Cuts) p7_11Witnesses (dagRef 55 p7_11States p7_11Moves p7_11Links 0) p7_11Stock 5 = true := p7_11RootAll
theorem p7_11Known : Known p7_11Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p6_10Lower) p5_3Lower) p6_11Lower) p5_11Lower) p7_10Lower) p7_3Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_11Lower : Lower p7_11Mask p7_11Stock p7_11Goal 6 := by
  apply lowerDag _ _ _ _ p7_11Autos _ _ _ p7_11Known _ p7_11Roots p7_11NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p7_11Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p15_10Mask : Word := 0x5294a
abbrev p15_10Goal : Word := targetWord &&& p15_10Mask
def p15_10Stock := projectDAGStock p15_10Mask sBase [0, 1, 2, 3, 6, 8]
def p15_10Fact : Bound := (p15_10Mask,p15_10Stock,5,p15_10Goal)
def p15_10Witnesses := unpackWitnesses p15_10Stock []
def p15_10Cuts : List Bound := [p7_10Fact, p13_10Fact]
def p15_10Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p15_10Data : Forest := fun _ => (0,0)
def p15_10States := dagTrace p15_10Mask p15_10Stock 4 p15_10Data
def p15_10MoveCert : List (DagMoveRecord 256) := []
def p15_10Moves := dagMoves p15_10MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_10Autos : DagMovesOK p15_10Mask p15_10Goal 256 p15_10Moves := dagMovesOfCheck (by decide +kernel)
def p15_10Sample : DagSample := (0,0)
def p15_10Tags : Nat → List DagSignals := fun _ => []
def p15_10Check := dagCheckNode p15_10Mask p15_10Goal none (dagKnownCloses p15_10Goal p15_10Cuts) 0 p15_10States p15_10Moves p15_10Links p15_10Sample p15_10Tags
def p15_10RootAt (token : Nat) : Bool :=
  let s := rootState p15_10Stock 4 token
  !dagAllowedRoot p15_10Witnesses s.2.1 || dagLocal p15_10Mask p15_10Goal none (dagKnownCloses p15_10Goal p15_10Cuts) s ||
  dagRef 0 p15_10States p15_10Moves p15_10Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_10RootAll_0 : treeBlock 0 64 p15_10RootAt = true := by decide +kernel
theorem p15_10RootAll : treeBlock 0 64 p15_10RootAt = true := p15_10RootAll_0
theorem p15_10NodeAll : treeBlock 0 0 p15_10Check = true := rfl
theorem p15_10Roots : dagCheckRoots p15_10Mask p15_10Goal none (dagKnownCloses p15_10Goal p15_10Cuts) p15_10Witnesses (dagRef 0 p15_10States p15_10Moves p15_10Links 0) p15_10Stock 4 = true := p15_10RootAll
theorem p15_10Known : Known p15_10Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p13_10Lower) p7_10Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_10Lower : Lower p15_10Mask p15_10Stock p15_10Goal 5 := by
  apply lowerDag _ _ _ _ p15_10Autos _ _ _ p15_10Known _ p15_10Roots p15_10NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p15_10Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p14_10Mask : Word := 0x52940
abbrev p14_10Goal : Word := targetWord &&& p14_10Mask
def p14_10Stock := projectDAGStock p14_10Mask sBase [1, 2, 3, 6, 8]
def p14_10Fact : Bound := (p14_10Mask,p14_10Stock,4,p14_10Goal)
def p14_10Witnesses := unpackWitnesses p14_10Stock []
def p14_10Cuts : List Bound := [p6_10Fact]
def p14_10Links : DagLinks := dagLookupLinks 0x882 0x198b 4 2 5 2 0 3
def p14_10Data : Forest := fun i => decodeNode 1 6 0x996 i
def p14_10States := dagTrace p14_10Mask p14_10Stock 3 p14_10Data
def p14_10MoveCert : List (DagMoveRecord 256) := []
def p14_10Moves := dagMoves p14_10MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_10Autos : DagMovesOK p14_10Mask p14_10Goal 256 p14_10Moves := dagMovesOfCheck (by decide +kernel)
def p14_10Sample : DagSample := (0x5818160d040181610,4)
def p14_10Tags := dagTraceTags p14_10Mask 4 (dagTagBases p14_10Stock 0x4b14a 0x2d0d2 4) 3 p14_10Data
def p14_10Check := dagCheckNode p14_10Mask p14_10Goal none (dagKnownCloses p14_10Goal p14_10Cuts) 2 p14_10States p14_10Moves p14_10Links p14_10Sample p14_10Tags
def p14_10RootAt (token : Nat) : Bool :=
  let s := rootState p14_10Stock 3 token
  !dagAllowedRoot p14_10Witnesses s.2.1 || dagLocal p14_10Mask p14_10Goal none (dagKnownCloses p14_10Goal p14_10Cuts) s ||
  dagRef 2 p14_10States p14_10Moves p14_10Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_10RootAll_0 : treeBlock 0 32 p14_10RootAt = true := by decide +kernel
theorem p14_10RootAll : treeBlock 0 32 p14_10RootAt = true := p14_10RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_10NodeAll_0 : treeBlock 0 2 p14_10Check = true := by decide +kernel
theorem p14_10NodeAll : treeBlock 0 2 p14_10Check = true := p14_10NodeAll_0
theorem p14_10Roots : dagCheckRoots p14_10Mask p14_10Goal none (dagKnownCloses p14_10Goal p14_10Cuts) p14_10Witnesses (dagRef 2 p14_10States p14_10Moves p14_10Links 0) p14_10Stock 3 = true := p14_10RootAll
theorem p14_10Known : Known p14_10Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p6_10Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_10Lower : Lower p14_10Mask p14_10Stock p14_10Goal 4 := by
  apply lowerDag _ _ _ _ p14_10Autos _ _ _ p14_10Known _ p14_10Roots p14_10NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p14_10Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p15_11Mask : Word := 0x5ad6b
abbrev p15_11Goal : Word := targetWord &&& p15_11Mask
def p15_11Stock := projectDAGStock p15_11Mask sBase [0, 1, 2, 3, 5, 6, 8]
def p15_11Fact : Bound := (p15_11Mask,p15_11Stock,7,p15_11Goal)
def p15_11Witnesses := unpackWitnesses p15_11Stock []
def p15_11Cuts : List Bound := [p13_11Fact, p7_11Fact, p15_10Fact, p13_3Fact, p5_11Fact, p14_10Fact, p6_11Fact, p7_3Fact, p13_10Fact]
def p15_11Links : DagLinks := dagLookupLinks 0x2d85b0b616c2d85b0b616c2d85b0b616c2d0d91ae55c29a521a41446885019e33c2784e19a3342684d09832c650c828e318628c41845045db392702d4d73ac2544a09312514828c518203400788e116619428823004 0x3b31ce4c73c624dc043b620e8c678012d80239328e00a37010dc0a36010d8073501cd40735010d0ca32028ccca31028d0cd33324c8cd3131cb4ca3092cb8c7ac31c9c07a50118c022f634acca2a31cb8cd2b31898072d329b0ca2b31aa8c528029a407a2008a0ca240109ccd2601c958d240348cca2201c84c721314818a1f62078ca9d02a78c71c02874c71c0286d901a630658a183345cca16034558d546344d899262044ca903283c0d4e02a34044c0082d880a328258c886291d8a0662014cd840360c1dc20670415c0037 11 4 12 6 0 5
def p15_11Data : Forest := fun i => decodeNode 6 18 0x1892f620b4c66d328b00a2a0289c072301074cd1932460cd1731c5e4b1563450cd1232944ca1131a44c51101e44ca103343c070f634380d0e32834070d3142d8a0a62020c70631c140a05640118c0462810cd04328100d046350d8d036260d880332a0cca030350c0a830110c020362008ca02632058a41628058801336040d810770019c0057000dc0 i
def p15_11States := dagTrace p15_11Mask p15_11Stock 6 p15_11Data
def p15_11MoveCert : List (DagMoveRecord 256) := []
def p15_11Moves := dagMoves p15_11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_11Autos : DagMovesOK p15_11Mask p15_11Goal 256 p15_11Moves := dagMovesOfCheck (by decide +kernel)
def p15_11Sample : DagSample := (0x28000605814060d04028160d04018160605804160a00014060104014061200004000f058401012,18)
def p15_11Tags := dagTraceTags p15_11Mask 18 (dagTagBases p15_11Stock 0x50114392aa1a40005e7100632800248 0x687125c0b008c0000097020a08740dc 18) 6 p15_11Data
def p15_11Check := dagCheckNode p15_11Mask p15_11Goal none (dagKnownCloses p15_11Goal p15_11Cuts) 61 p15_11States p15_11Moves p15_11Links p15_11Sample p15_11Tags
def p15_11RootAt (token : Nat) : Bool :=
  let s := rootState p15_11Stock 6 token
  !dagAllowedRoot p15_11Witnesses s.2.1 || dagLocal p15_11Mask p15_11Goal none (dagKnownCloses p15_11Goal p15_11Cuts) s ||
  dagRef 61 p15_11States p15_11Moves p15_11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_11RootAll_0 : treeBlock 0 64 p15_11RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_11RootAll_64 : treeBlock 64 64 p15_11RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_11RootAll_m1_0 : treeBlock 0 128 p15_11RootAt = true := @treeBlock_merge 0 64 64 p15_11RootAt p15_11RootAll_0 p15_11RootAll_64
theorem p15_11RootAll : treeBlock 0 128 p15_11RootAt = true := p15_11RootAll_m1_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_11NodeAll_0 : treeBlock 0 16 p15_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_11NodeAll_16 : treeBlock 16 16 p15_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_11NodeAll_32 : treeBlock 32 16 p15_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_11NodeAll_48 : treeBlock 48 13 p15_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_11NodeAll_m1_0 : treeBlock 0 32 p15_11Check = true := @treeBlock_merge 0 16 16 p15_11Check p15_11NodeAll_0 p15_11NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_11NodeAll_m1_32 : treeBlock 32 29 p15_11Check = true := @treeBlock_merge 32 16 13 p15_11Check p15_11NodeAll_32 p15_11NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_11NodeAll_m2_0 : treeBlock 0 61 p15_11Check = true := @treeBlock_merge 0 32 29 p15_11Check p15_11NodeAll_m1_0 p15_11NodeAll_m1_32
theorem p15_11NodeAll : treeBlock 0 61 p15_11Check = true := p15_11NodeAll_m2_0
theorem p15_11Roots : dagCheckRoots p15_11Mask p15_11Goal none (dagKnownCloses p15_11Goal p15_11Cuts) p15_11Witnesses (dagRef 61 p15_11States p15_11Moves p15_11Links 0) p15_11Stock 6 = true := p15_11RootAll
theorem p15_11Known : Known p15_11Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p13_10Lower) p7_3Lower) p6_11Lower) p14_10Lower) p5_11Lower) p13_3Lower) p15_10Lower) p7_11Lower) p13_11Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_11Lower : Lower p15_11Mask p15_11Stock p15_11Goal 7 := by
  apply lowerDag _ _ _ _ p15_11Autos _ _ _ p15_11Known _ p15_11Roots p15_11NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p15_11Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p13_26Mask : Word := 0xd681a
abbrev p13_26Goal : Word := targetWord &&& p13_26Mask
def p13_26Stock := projectDAGStock p13_26Mask sBase [0, 2, 3, 6, 8, 9]
def p13_26Fact : Bound := (p13_26Mask,p13_26Stock,5,p13_26Goal)
def p13_26Witnesses := unpackWitnesses p13_26Stock []
def p13_26Cuts : List Bound := [p13_10Fact]
def p13_26Links : DagLinks := dagLookupLinks 0x80e58a24081004 0xc1460a2e5103460fa07883a01b 7 3 10 3 0 4
def p13_26Data : Forest := fun i => decodeNode 3 13 0x5172881a407c03c01d00d8 i
def p13_26States := dagTrace p13_26Mask p13_26Stock 4 p13_26Data
def p13_26MoveCert : List (DagMoveRecord 256) := []
def p13_26Moves := dagMoves p13_26MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_26Autos : DagMovesOK p13_26Mask p13_26Goal 256 p13_26Moves := dagMovesOfCheck (by decide +kernel)
def p13_26Sample : DagSample := (0x2612020041c0d01804261005840060d018481601,9)
def p13_26Tags := dagTraceTags p13_26Mask 9 (dagTagBases p13_26Stock 0x1465cc6888a1 0x3a02604c4092a6 9) 4 p13_26Data
def p13_26Check := dagCheckNode p13_26Mask p13_26Goal none (dagKnownCloses p13_26Goal p13_26Cuts) 7 p13_26States p13_26Moves p13_26Links p13_26Sample p13_26Tags
def p13_26RootAt (token : Nat) : Bool :=
  let s := rootState p13_26Stock 4 token
  !dagAllowedRoot p13_26Witnesses s.2.1 || dagLocal p13_26Mask p13_26Goal none (dagKnownCloses p13_26Goal p13_26Cuts) s ||
  dagRef 7 p13_26States p13_26Moves p13_26Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_26RootAll_0 : treeBlock 0 64 p13_26RootAt = true := by decide +kernel
theorem p13_26RootAll : treeBlock 0 64 p13_26RootAt = true := p13_26RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_26NodeAll_0 : treeBlock 0 7 p13_26Check = true := by decide +kernel
theorem p13_26NodeAll : treeBlock 0 7 p13_26Check = true := p13_26NodeAll_0
theorem p13_26Roots : dagCheckRoots p13_26Mask p13_26Goal none (dagKnownCloses p13_26Goal p13_26Cuts) p13_26Witnesses (dagRef 7 p13_26States p13_26Moves p13_26Links 0) p13_26Stock 4 = true := p13_26RootAll
theorem p13_26Known : Known p13_26Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p13_10Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_26Lower : Lower p13_26Mask p13_26Stock p13_26Goal 5 := by
  apply lowerDag _ _ _ _ p13_26Autos _ _ _ p13_26Known _ p13_26Roots p13_26NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p13_26Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p14_26Mask : Word := 0xd6b40
abbrev p14_26Goal : Word := targetWord &&& p14_26Mask
def p14_26Stock := projectDAGStock p14_26Mask sBase [1, 2, 3, 6, 8, 9]
def p14_26Fact : Bound := (p14_26Mask,p14_26Stock,5,p14_26Goal)
def p14_26Witnesses := unpackWitnesses p14_26Stock []
def p14_26Cuts : List Bound := [p14_10Fact]
def p14_26Links : DagLinks := dagLookupLinks 0x80e58a24081004 0xc1460a2e5103460fa07883a01b 7 3 10 3 0 4
def p14_26Data : Forest := fun i => decodeNode 3 13 0x5172881a407c03c01d00d8 i
def p14_26States := dagTrace p14_26Mask p14_26Stock 4 p14_26Data
def p14_26MoveCert : List (DagMoveRecord 256) := []
def p14_26Moves := dagMoves p14_26MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_26Autos : DagMovesOK p14_26Mask p14_26Goal 256 p14_26Moves := dagMovesOfCheck (by decide +kernel)
def p14_26Sample : DagSample := (0x2612048181c0d04018261005840100d040481606,9)
def p14_26Tags := dagTraceTags p14_26Mask 9 (dagTagBases p14_26Stock 0x1465cc6888a1 0x3a02604c4092a6 9) 4 p14_26Data
def p14_26Check := dagCheckNode p14_26Mask p14_26Goal none (dagKnownCloses p14_26Goal p14_26Cuts) 7 p14_26States p14_26Moves p14_26Links p14_26Sample p14_26Tags
def p14_26RootAt (token : Nat) : Bool :=
  let s := rootState p14_26Stock 4 token
  !dagAllowedRoot p14_26Witnesses s.2.1 || dagLocal p14_26Mask p14_26Goal none (dagKnownCloses p14_26Goal p14_26Cuts) s ||
  dagRef 7 p14_26States p14_26Moves p14_26Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_26RootAll_0 : treeBlock 0 64 p14_26RootAt = true := by decide +kernel
theorem p14_26RootAll : treeBlock 0 64 p14_26RootAt = true := p14_26RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_26NodeAll_0 : treeBlock 0 7 p14_26Check = true := by decide +kernel
theorem p14_26NodeAll : treeBlock 0 7 p14_26Check = true := p14_26NodeAll_0
theorem p14_26Roots : dagCheckRoots p14_26Mask p14_26Goal none (dagKnownCloses p14_26Goal p14_26Cuts) p14_26Witnesses (dagRef 7 p14_26States p14_26Moves p14_26Links 0) p14_26Stock 4 = true := p14_26RootAll
theorem p14_26Known : Known p14_26Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p14_10Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_26Lower : Lower p14_26Mask p14_26Stock p14_26Goal 5 := by
  apply lowerDag _ _ _ _ p14_26Autos _ _ _ p14_26Known _ p14_26Roots p14_26NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p14_26Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p13_19Mask : Word := 0x9cc13
abbrev p13_19Goal : Word := targetWord &&& p13_19Mask
def p13_19Stock := projectDAGStock p13_19Mask sBase [0, 2, 3, 5, 6, 9]
def p13_19Fact : Bound := (p13_19Mask,p13_19Stock,5,p13_19Goal)
def p13_19Witnesses := unpackWitnesses p13_19Stock []
def p13_19Cuts : List Bound := [p13_3Fact]
def p13_19Links : DagLinks := dagLookupLinks 0x80e58a24081004 0xc1460a2e6902860fa07883a01b 7 3 10 3 0 4
def p13_19Data : Forest := fun i => decodeNode 3 13 0x51734814407c03c01d00d8 i
def p13_19States := dagTrace p13_19Mask p13_19Stock 4 p13_19Data
def p13_19MoveCert : List (DagMoveRecord 256) := []
def p13_19Moves := dagMoves p13_19MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_19Autos : DagMovesOK p13_19Mask p13_19Goal 256 p13_19Moves := dagMovesOfCheck (by decide +kernel)
def p13_19Sample : DagSample := (0x261007028080100004260f05840000a0003c1601,9)
def p13_19Tags := dagTraceTags p13_19Mask 9 (dagTagBases p13_19Stock 0x1694b4690861 0x3a009134411266 9) 4 p13_19Data
def p13_19Check := dagCheckNode p13_19Mask p13_19Goal none (dagKnownCloses p13_19Goal p13_19Cuts) 7 p13_19States p13_19Moves p13_19Links p13_19Sample p13_19Tags
def p13_19RootAt (token : Nat) : Bool :=
  let s := rootState p13_19Stock 4 token
  !dagAllowedRoot p13_19Witnesses s.2.1 || dagLocal p13_19Mask p13_19Goal none (dagKnownCloses p13_19Goal p13_19Cuts) s ||
  dagRef 7 p13_19States p13_19Moves p13_19Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_19RootAll_0 : treeBlock 0 64 p13_19RootAt = true := by decide +kernel
theorem p13_19RootAll : treeBlock 0 64 p13_19RootAt = true := p13_19RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_19NodeAll_0 : treeBlock 0 7 p13_19Check = true := by decide +kernel
theorem p13_19NodeAll : treeBlock 0 7 p13_19Check = true := p13_19NodeAll_0
theorem p13_19Roots : dagCheckRoots p13_19Mask p13_19Goal none (dagKnownCloses p13_19Goal p13_19Cuts) p13_19Witnesses (dagRef 7 p13_19States p13_19Moves p13_19Links 0) p13_19Stock 4 = true := p13_19RootAll
theorem p13_19Known : Known p13_19Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p13_3Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_19Lower : Lower p13_19Mask p13_19Stock p13_19Goal 5 := by
  apply lowerDag _ _ _ _ p13_19Autos _ _ _ p13_19Known _ p13_19Roots p13_19NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p13_19Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p13_27Mask : Word := 0xdec1b
abbrev p13_27Goal : Word := targetWord &&& p13_27Mask
def p13_27Stock := projectDAGStock p13_27Mask sBase [0, 2, 3, 5, 6, 8, 9]
def p13_27Fact : Bound := (p13_27Mask,p13_27Stock,6,p13_27Goal)
def p13_27Witnesses := unpackWitnesses p13_27Stock []
def p13_27Cuts : List Bound := [p13_11Fact, p13_19Fact]
def p13_27Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p13_27Data : Forest := fun _ => (0,0)
def p13_27States := dagTrace p13_27Mask p13_27Stock 5 p13_27Data
def p13_27MoveCert : List (DagMoveRecord 256) := []
def p13_27Moves := dagMoves p13_27MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_27Autos : DagMovesOK p13_27Mask p13_27Goal 256 p13_27Moves := dagMovesOfCheck (by decide +kernel)
def p13_27Sample : DagSample := (0,0)
def p13_27Tags : Nat → List DagSignals := fun _ => []
def p13_27Check := dagCheckNode p13_27Mask p13_27Goal none (dagKnownCloses p13_27Goal p13_27Cuts) 0 p13_27States p13_27Moves p13_27Links p13_27Sample p13_27Tags
def p13_27RootAt (token : Nat) : Bool :=
  let s := rootState p13_27Stock 5 token
  !dagAllowedRoot p13_27Witnesses s.2.1 || dagLocal p13_27Mask p13_27Goal none (dagKnownCloses p13_27Goal p13_27Cuts) s ||
  dagRef 0 p13_27States p13_27Moves p13_27Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_27RootAll_0 : treeBlock 0 64 p13_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_27RootAll_64 : treeBlock 64 64 p13_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_27RootAll_m1_0 : treeBlock 0 128 p13_27RootAt = true := @treeBlock_merge 0 64 64 p13_27RootAt p13_27RootAll_0 p13_27RootAll_64
theorem p13_27RootAll : treeBlock 0 128 p13_27RootAt = true := p13_27RootAll_m1_0
theorem p13_27NodeAll : treeBlock 0 0 p13_27Check = true := rfl
theorem p13_27Roots : dagCheckRoots p13_27Mask p13_27Goal none (dagKnownCloses p13_27Goal p13_27Cuts) p13_27Witnesses (dagRef 0 p13_27States p13_27Moves p13_27Links 0) p13_27Stock 5 = true := p13_27RootAll
theorem p13_27Known : Known p13_27Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p13_19Lower) p13_11Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_27Lower : Lower p13_27Mask p13_27Stock p13_27Goal 6 := by
  apply lowerDag _ _ _ _ p13_27Autos _ _ _ p13_27Known _ p13_27Roots p13_27NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p13_27Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p7_19Mask : Word := 0x4e73
abbrev p7_19Goal : Word := targetWord &&& p7_19Mask
def p7_19Stock := projectDAGStock p7_19Mask sBase [0, 1, 2, 5, 6, 9]
def p7_19Fact : Bound := (p7_19Mask,p7_19Stock,5,p7_19Goal)
def p7_19Witnesses := unpackWitnesses p7_19Stock []
def p7_19Cuts : List Bound := [p7_3Fact]
def p7_19Links : DagLinks := dagLookupLinks 0x80e58a24081004 0xc073628b8d2028607d01e207401b 7 3 11 3 0 4
def p7_19Data : Forest := fun i => decodeNode 3 14 0x3145c69014403e00f003a00d8 i
def p7_19States := dagTrace p7_19Mask p7_19Stock 4 p7_19Data
def p7_19MoveCert : List (DagMoveRecord 256) := []
def p7_19Moves := dagMoves p7_19MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_19Autos : DagMovesOK p7_19Mask p7_19Goal 256 p7_19Moves := dagMovesOfCheck (by decide +kernel)
def p7_19Sample : DagSample := (0x1c0a04818080100004120505818000a000141601,9)
def p7_19Tags := dagTraceTags p7_19Mask 9 (dagTagBases p7_19Stock 0xe98b4113461 0x3a009134252066 9) 4 p7_19Data
def p7_19Check := dagCheckNode p7_19Mask p7_19Goal none (dagKnownCloses p7_19Goal p7_19Cuts) 7 p7_19States p7_19Moves p7_19Links p7_19Sample p7_19Tags
def p7_19RootAt (token : Nat) : Bool :=
  let s := rootState p7_19Stock 4 token
  !dagAllowedRoot p7_19Witnesses s.2.1 || dagLocal p7_19Mask p7_19Goal none (dagKnownCloses p7_19Goal p7_19Cuts) s ||
  dagRef 7 p7_19States p7_19Moves p7_19Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_19RootAll_0 : treeBlock 0 64 p7_19RootAt = true := by decide +kernel
theorem p7_19RootAll : treeBlock 0 64 p7_19RootAt = true := p7_19RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_19NodeAll_0 : treeBlock 0 7 p7_19Check = true := by decide +kernel
theorem p7_19NodeAll : treeBlock 0 7 p7_19Check = true := p7_19NodeAll_0
theorem p7_19Roots : dagCheckRoots p7_19Mask p7_19Goal none (dagKnownCloses p7_19Goal p7_19Cuts) p7_19Witnesses (dagRef 7 p7_19States p7_19Moves p7_19Links 0) p7_19Stock 4 = true := p7_19RootAll
theorem p7_19Known : Known p7_19Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p7_3Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_19Lower : Lower p7_19Mask p7_19Stock p7_19Goal 5 := by
  apply lowerDag _ _ _ _ p7_19Autos _ _ _ p7_19Known _ p7_19Roots p7_19NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p7_19Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p7_25Mask : Word := 0x6739
abbrev p7_25Goal : Word := targetWord &&& p7_25Mask
def p7_25Stock := projectDAGStock p7_25Mask sBase [0, 1, 2, 5, 8, 9]
def p7_25Fact : Bound := (p7_25Mask,p7_25Stock,4,p7_25Goal)
def p7_25Witnesses := unpackWitnesses p7_25Stock []
def p7_25Cuts : List Bound := []
def p7_25Links : DagLinks := dagLookupLinks 0x119 0x681e 3 1 6 2 0 2
def p7_25Data : Forest := fun i => decodeNode 1 7 0x28bc i
def p7_25States := dagTrace p7_25Mask p7_25Stock 3 p7_25Data
def p7_25MoveCert : List (DagMoveRecord 256) := []
def p7_25Moves := dagMoves p7_25MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_25Autos : DagMovesOK p7_25Mask p7_25Goal 256 p7_25Moves := dagMovesOfCheck (by decide +kernel)
def p7_25Sample : DagSample := (0x100d070281c0d000281005,5)
def p7_25Tags := dagTraceTags p7_25Mask 5 (dagTagBases p7_25Stock 0x145f820 0x19113222 5) 3 p7_25Data
def p7_25Check := dagCheckNode p7_25Mask p7_25Goal none (dagKnownCloses p7_25Goal p7_25Cuts) 2 p7_25States p7_25Moves p7_25Links p7_25Sample p7_25Tags
def p7_25RootAt (token : Nat) : Bool :=
  let s := rootState p7_25Stock 3 token
  !dagAllowedRoot p7_25Witnesses s.2.1 || dagLocal p7_25Mask p7_25Goal none (dagKnownCloses p7_25Goal p7_25Cuts) s ||
  dagRef 2 p7_25States p7_25Moves p7_25Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_25RootAll_0 : treeBlock 0 64 p7_25RootAt = true := by decide +kernel
theorem p7_25RootAll : treeBlock 0 64 p7_25RootAt = true := p7_25RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_25NodeAll_0 : treeBlock 0 2 p7_25Check = true := by decide +kernel
theorem p7_25NodeAll : treeBlock 0 2 p7_25Check = true := p7_25NodeAll_0
theorem p7_25Roots : dagCheckRoots p7_25Mask p7_25Goal none (dagKnownCloses p7_25Goal p7_25Cuts) p7_25Witnesses (dagRef 2 p7_25States p7_25Moves p7_25Links 0) p7_25Stock 3 = true := p7_25RootAll
theorem p7_25Known : Known p7_25Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_25Lower : Lower p7_25Mask p7_25Stock p7_25Goal 4 := by
  apply lowerDag _ _ _ _ p7_25Autos _ _ _ p7_25Known _ p7_25Roots p7_25NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p7_27Mask : Word := 0x6f7b
abbrev p7_27Goal : Word := targetWord &&& p7_27Mask
def p7_27Stock := projectDAGStock p7_27Mask sBase [0, 1, 2, 5, 6, 8, 9]
def p7_27Fact : Bound := (p7_27Mask,p7_27Stock,7,p7_27Goal)
def p7_27Witnesses := unpackWitnesses p7_27Stock []
def p7_27Cuts : List Bound := [p7_19Fact, p7_11Fact, p7_3Fact, p7_10Fact, p7_25Fact]
def p7_27Links : DagLinks := dagLookupLinks 0xb40b40b40b40b40b40b22b20b20b20b20b20b20b20b20b20b20b20b20b20b02af1af0af0ad2aa3a82a71a43a139e39e09e09c29b19a19a09a09739529239119018f18e18e08e08c28a28918728618608608518418408408408408408408408408408408408408408408408408047d37a37196d46856626155d45b25655515505415224f34f04964904814714614514324213b73b03a13a03a03a03a03a039139039037236135134134028c1cc0fd04b004 0xe8639cc07368146c01ccc039b00a3680e64028ca0398c043900f71012d0039b989b618ee401dd8c51b4ca3881465028c803984043480f70012dec69a00a371936c31ec8023b64d333126d628d8651ac0a3531a69634d0051a24d3398ee501dcf269998932c9a64328c6051898d3098a61634c12817d892681a4b01cbc669740d2380e543349e069180a2e314db329b4651640a6c0145701e9203b140721009569408606904071e80855636a8c6b4d8d2501552012a3281200d2831b4f6359cc692ccaa0808cd94098c692cd02502049934900811d8aa3314c56288866b0c0d6001a3f03484628f80a2131a413407a081024b1fb103e3297a62af0c51d8043703474c50d80d1a8143932870050c00a1bc96366206a652d0c79998a3201d62010c00d170082f01c5a020bc0d1701a2d03459282ad8d9531aa9634506829cd013020a5040480548c0a510141d01243258818d4fb101e3293a62a18c50e01a9b034340543c04820089000833258618d4bb10163292a63c14c50a01a9303424054440748009090111e0103a4b06b1a8c6201666a28c78498a080350e03a180482808840080607e080f8081e8003b 12 4 12 7 0 5
def p7_27Data : Forest := fun i => decodeNode 7 19 0x18e6f01cde03d6c0a2c00954634a664d3d8a269944d0289ac69318d25c9a499348ac49164d221944302886c69098d1f4a02d6245a668b00d16314aa32954650a80a550142a01e55280a58d9431aa863450024a25013b1b266354cc689a5012b1a253404a080964d120202462a46c528d8a1199aa303546c6878d00f4961c6203865270c54e18a1c00838c5064ca0b0141692c28c4050ca4a18f143142803a50020a01a12034100681c0d034a08463608c6a118d021a084340080821010020150402908050124b01b1a83620066520cc54181a83034060540e4b0131a826200465208c78101a82034040540807410090200805258058d40b10013350263c04c50081a8101d020240404408040103f0007c000f4001d80 i
def p7_27States := dagTrace p7_27Mask p7_27Stock 6 p7_27Data
def p7_27MoveCert : List (DagMoveRecord 256) := []
def p7_27Moves := dagMoves p7_27MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_27Autos : DagMovesOK p7_27Mask p7_27Goal 256 p7_27Moves := dagMovesOfCheck (by decide +kernel)
def p7_27Sample : DagSample := (0x4004060101834160a01814120507034080100028160d000041005058181206070281601040340005,18)
def p7_27Tags := dagTraceTags p7_27Mask 18 (dagTagBases p7_27Stock 0x2240b04b41c924cb0a0c1c70484 0x1c18e8108412400a04492c84149a681 18) 6 p7_27Data
def p7_27Check := dagCheckNode p7_27Mask p7_27Goal none (dagKnownCloses p7_27Goal p7_27Cuts) 117 p7_27States p7_27Moves p7_27Links p7_27Sample p7_27Tags
def p7_27RootAt (token : Nat) : Bool :=
  let s := rootState p7_27Stock 6 token
  !dagAllowedRoot p7_27Witnesses s.2.1 || dagLocal p7_27Mask p7_27Goal none (dagKnownCloses p7_27Goal p7_27Cuts) s ||
  dagRef 117 p7_27States p7_27Moves p7_27Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_27RootAll_0 : treeBlock 0 64 p7_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_27RootAll_64 : treeBlock 64 64 p7_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_27RootAll_m1_0 : treeBlock 0 128 p7_27RootAt = true := @treeBlock_merge 0 64 64 p7_27RootAt p7_27RootAll_0 p7_27RootAll_64
theorem p7_27RootAll : treeBlock 0 128 p7_27RootAt = true := p7_27RootAll_m1_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_27NodeAll_0 : treeBlock 0 16 p7_27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_27NodeAll_16 : treeBlock 16 16 p7_27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_27NodeAll_32 : treeBlock 32 16 p7_27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_27NodeAll_48 : treeBlock 48 16 p7_27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_27NodeAll_64 : treeBlock 64 16 p7_27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_27NodeAll_80 : treeBlock 80 16 p7_27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_27NodeAll_96 : treeBlock 96 16 p7_27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_27NodeAll_112 : treeBlock 112 5 p7_27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_27NodeAll_m1_0 : treeBlock 0 32 p7_27Check = true := @treeBlock_merge 0 16 16 p7_27Check p7_27NodeAll_0 p7_27NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_27NodeAll_m1_32 : treeBlock 32 32 p7_27Check = true := @treeBlock_merge 32 16 16 p7_27Check p7_27NodeAll_32 p7_27NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_27NodeAll_m1_64 : treeBlock 64 32 p7_27Check = true := @treeBlock_merge 64 16 16 p7_27Check p7_27NodeAll_64 p7_27NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_27NodeAll_m1_96 : treeBlock 96 21 p7_27Check = true := @treeBlock_merge 96 16 5 p7_27Check p7_27NodeAll_96 p7_27NodeAll_112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_27NodeAll_m2_0 : treeBlock 0 64 p7_27Check = true := @treeBlock_merge 0 32 32 p7_27Check p7_27NodeAll_m1_0 p7_27NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_27NodeAll_m2_64 : treeBlock 64 53 p7_27Check = true := @treeBlock_merge 64 32 21 p7_27Check p7_27NodeAll_m1_64 p7_27NodeAll_m1_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_27NodeAll_m3_0 : treeBlock 0 117 p7_27Check = true := @treeBlock_merge 0 64 53 p7_27Check p7_27NodeAll_m2_0 p7_27NodeAll_m2_64
theorem p7_27NodeAll : treeBlock 0 117 p7_27Check = true := p7_27NodeAll_m3_0
theorem p7_27Roots : dagCheckRoots p7_27Mask p7_27Goal none (dagKnownCloses p7_27Goal p7_27Cuts) p7_27Witnesses (dagRef 117 p7_27States p7_27Moves p7_27Links 0) p7_27Stock 6 = true := p7_27RootAll
theorem p7_27Known : Known p7_27Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p7_25Lower) p7_10Lower) p7_3Lower) p7_11Lower) p7_19Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_27Lower : Lower p7_27Mask p7_27Stock p7_27Goal 7 := by
  apply lowerDag _ _ _ _ p7_27Autos _ _ _ p7_27Known _ p7_27Roots p7_27NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p7_27Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p15_27Mask : Word := 0xdef7b
abbrev p15_27Goal : Word := targetWord &&& p15_27Mask
def p15_27Stock := projectDAGStock p15_27Mask sBase [0, 1, 2, 3, 5, 6, 8, 9]
def p15_27Fact : Bound := (p15_27Mask,p15_27Stock,8,p15_27Goal)
def p15_27Witnesses := unpackWitnesses p15_27Stock []
def p15_27Cuts : List Bound := [p15_11Fact, p13_26Fact, p14_26Fact, p13_27Fact, p7_27Fact, p13_19Fact, p13_3Fact, p15_10Fact]
def p15_27Links : DagLinks := dagLookupLinks 0x8844221108844203007134582b150a443001 0xe640d640c628b93ca0289010a02890108c387635663256204336331e2036101e0077 9 4 12 4 0 5
def p15_27Data : Forest := fun i => decodeNode 4 16 0x64096407628793c602830102c381635163216201336131e1036101e10770 i
def p15_27States := dagTrace p15_27Mask p15_27Stock 7 p15_27Data
def p15_27MoveCert : List (DagMoveRecord 256) := []
def p15_27Moves := dagMoves p15_27MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_27Autos : DagMovesOK p15_27Mask p15_27Goal 256 p15_27Moves := dagMovesOfCheck (by decide +kernel)
def p15_27Sample : DagSample := (0x1006098481606058040601000041c0a04818000501848100505840080107034120504048000f,17)
def p15_27Tags := dagTraceTags p15_27Mask 17 (dagTagBases p15_27Stock 0x2022af460054540518102286883810 0x430e44308c04009014000190a2048c1991 17) 7 p15_27Data
def p15_27Check := dagCheckNode p15_27Mask p15_27Goal none (dagKnownCloses p15_27Goal p15_27Cuts) 15 p15_27States p15_27Moves p15_27Links p15_27Sample p15_27Tags
def p15_27RootAt (token : Nat) : Bool :=
  let s := rootState p15_27Stock 7 token
  !dagAllowedRoot p15_27Witnesses s.2.1 || dagLocal p15_27Mask p15_27Goal none (dagKnownCloses p15_27Goal p15_27Cuts) s ||
  dagRef 15 p15_27States p15_27Moves p15_27Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_27RootAll_0 : treeBlock 0 64 p15_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_27RootAll_64 : treeBlock 64 64 p15_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_27RootAll_128 : treeBlock 128 64 p15_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_27RootAll_192 : treeBlock 192 64 p15_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_27RootAll_m1_0 : treeBlock 0 128 p15_27RootAt = true := @treeBlock_merge 0 64 64 p15_27RootAt p15_27RootAll_0 p15_27RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_27RootAll_m1_128 : treeBlock 128 128 p15_27RootAt = true := @treeBlock_merge 128 64 64 p15_27RootAt p15_27RootAll_128 p15_27RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_27RootAll_m2_0 : treeBlock 0 256 p15_27RootAt = true := @treeBlock_merge 0 128 128 p15_27RootAt p15_27RootAll_m1_0 p15_27RootAll_m1_128
theorem p15_27RootAll : treeBlock 0 256 p15_27RootAt = true := p15_27RootAll_m2_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_27NodeAll_0 : treeBlock 0 15 p15_27Check = true := by decide +kernel
theorem p15_27NodeAll : treeBlock 0 15 p15_27Check = true := p15_27NodeAll_0
theorem p15_27Roots : dagCheckRoots p15_27Mask p15_27Goal none (dagKnownCloses p15_27Goal p15_27Cuts) p15_27Witnesses (dagRef 15 p15_27States p15_27Moves p15_27Links 0) p15_27Stock 7 = true := p15_27RootAll
theorem p15_27Known : Known p15_27Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p15_10Lower) p13_3Lower) p13_19Lower) p7_27Lower) p13_27Lower) p14_26Lower) p13_26Lower) p15_11Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_27Lower : Lower p15_27Mask p15_27Stock p15_27Goal 8 := by
  apply lowerDag _ _ _ _ p15_27Autos _ _ _ p15_27Known _ p15_27Roots p15_27NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p15_27Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p21_3Mask : Word := 0x300c03
abbrev p21_3Goal : Word := targetWord &&& p21_3Mask
def p21_3Stock := projectDAGStock p21_3Mask sBase [0, 2, 4, 5, 6]
def p21_3Fact : Bound := (p21_3Mask,p21_3Stock,4,p21_3Goal)
def p21_3Witnesses := unpackWitnesses p21_3Stock []
def p21_3Cuts : List Bound := [p5_3Fact]
def p21_3Links : DagLinks := dagLookupLinks 0x882 0x198b 4 2 5 2 0 3
def p21_3Data : Forest := fun i => decodeNode 1 6 0x996 i
def p21_3States := dagTrace p21_3Mask p21_3Stock 3 p21_3Data
def p21_3MoveCert : List (DagMoveRecord 256) := []
def p21_3Moves := dagMoves p21_3MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_3Autos : DagMovesOK p21_3Mask p21_3Goal 256 p21_3Moves := dagMovesOfCheck (by decide +kernel)
def p21_3Sample : DagSample := (0x5804160a000040014,4)
def p21_3Tags := dagTraceTags p21_3Mask 4 (dagTagBases p21_3Stock 0xa514a 0xc30c3 4) 3 p21_3Data
def p21_3Check := dagCheckNode p21_3Mask p21_3Goal none (dagKnownCloses p21_3Goal p21_3Cuts) 2 p21_3States p21_3Moves p21_3Links p21_3Sample p21_3Tags
def p21_3RootAt (token : Nat) : Bool :=
  let s := rootState p21_3Stock 3 token
  !dagAllowedRoot p21_3Witnesses s.2.1 || dagLocal p21_3Mask p21_3Goal none (dagKnownCloses p21_3Goal p21_3Cuts) s ||
  dagRef 2 p21_3States p21_3Moves p21_3Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_3RootAll_0 : treeBlock 0 32 p21_3RootAt = true := by decide +kernel
theorem p21_3RootAll : treeBlock 0 32 p21_3RootAt = true := p21_3RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_3NodeAll_0 : treeBlock 0 2 p21_3Check = true := by decide +kernel
theorem p21_3NodeAll : treeBlock 0 2 p21_3Check = true := p21_3NodeAll_0
theorem p21_3Roots : dagCheckRoots p21_3Mask p21_3Goal none (dagKnownCloses p21_3Goal p21_3Cuts) p21_3Witnesses (dagRef 2 p21_3States p21_3Moves p21_3Links 0) p21_3Stock 3 = true := p21_3RootAll
theorem p21_3Known : Known p21_3Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p5_3Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_3Lower : Lower p21_3Mask p21_3Stock p21_3Goal 4 := by
  apply lowerDag _ _ _ _ p21_3Autos _ _ _ p21_3Known _ p21_3Roots p21_3NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p21_3Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p20_10Mask : Word := 0xa02800
abbrev p20_10Goal : Word := targetWord &&& p20_10Mask
def p20_10Stock := projectDAGStock p20_10Mask sBase [2, 4, 6, 8]
def p20_10Fact : Bound := (p20_10Mask,p20_10Stock,3,p20_10Goal)
def p20_10Witnesses := unpackWitnesses p20_10Stock []
def p20_10Cuts : List Bound := []
def p20_10Links : DagLinks := dagLookupLinks 0x20820804 0x74a4b05 6 3 4 3 0 4
def p20_10Data : Forest := fun i => decodeNode 1 5 0xa498a i
def p20_10States := dagTrace p20_10Mask p20_10Stock 2 p20_10Data
def p20_10MoveCert : List (DagMoveRecord 256) := []
def p20_10Moves := dagMoves p20_10MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_10Autos : DagMovesOK p20_10Mask p20_10Goal 256 p20_10Moves := dagMovesOfCheck (by decide +kernel)
def p20_10Sample : DagSample := (0xb854160d,2)
def p20_10Tags := dagTraceTags p20_10Mask 2 (dagTagBases p20_10Stock 0x69 0x99 2) 2 p20_10Data
def p20_10Check := dagCheckNode p20_10Mask p20_10Goal none (dagKnownCloses p20_10Goal p20_10Cuts) 4 p20_10States p20_10Moves p20_10Links p20_10Sample p20_10Tags
def p20_10RootAt (token : Nat) : Bool :=
  let s := rootState p20_10Stock 2 token
  !dagAllowedRoot p20_10Witnesses s.2.1 || dagLocal p20_10Mask p20_10Goal none (dagKnownCloses p20_10Goal p20_10Cuts) s ||
  dagRef 4 p20_10States p20_10Moves p20_10Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_10RootAll_0 : treeBlock 0 16 p20_10RootAt = true := by decide +kernel
theorem p20_10RootAll : treeBlock 0 16 p20_10RootAt = true := p20_10RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_10NodeAll_0 : treeBlock 0 4 p20_10Check = true := by decide +kernel
theorem p20_10NodeAll : treeBlock 0 4 p20_10Check = true := p20_10NodeAll_0
theorem p20_10Roots : dagCheckRoots p20_10Mask p20_10Goal none (dagKnownCloses p20_10Goal p20_10Cuts) p20_10Witnesses (dagRef 4 p20_10States p20_10Moves p20_10Links 0) p20_10Stock 2 = true := p20_10RootAll
theorem p20_10Known : Known p20_10Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_10Lower : Lower p20_10Mask p20_10Stock p20_10Goal 3 := by
  apply lowerDag _ _ _ _ p20_10Autos _ _ _ p20_10Known _ p20_10Roots p20_10NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p21_10Mask : Word := 0xa0280a
abbrev p21_10Goal : Word := targetWord &&& p21_10Mask
def p21_10Stock := projectDAGStock p21_10Mask sBase [0, 2, 4, 6, 8]
def p21_10Fact : Bound := (p21_10Mask,p21_10Stock,4,p21_10Goal)
def p21_10Witnesses := unpackWitnesses p21_10Stock []
def p21_10Cuts : List Bound := [p5_10Fact, p20_10Fact]
def p21_10Links : DagLinks := dagLookupLinks 0xccc3 0x16990a 4 2 5 2 0 3
def p21_10Data : Forest := fun i => decodeNode 1 6 0x34914 i
def p21_10States := dagTrace p21_10Mask p21_10Stock 3 p21_10Data
def p21_10MoveCert : List (DagMoveRecord 256) := []
def p21_10Moves := dagMoves p21_10MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_10Autos : DagMovesOK p21_10Mask p21_10Goal 256 p21_10Moves := dagMovesOfCheck (by decide +kernel)
def p21_10Sample : DagSample := (0x58340601018341601,4)
def p21_10Tags := dagTraceTags p21_10Mask 4 (dagTagBases p21_10Stock 0xa50a5 0x69096 4) 3 p21_10Data
def p21_10Check := dagCheckNode p21_10Mask p21_10Goal none (dagKnownCloses p21_10Goal p21_10Cuts) 3 p21_10States p21_10Moves p21_10Links p21_10Sample p21_10Tags
def p21_10RootAt (token : Nat) : Bool :=
  let s := rootState p21_10Stock 3 token
  !dagAllowedRoot p21_10Witnesses s.2.1 || dagLocal p21_10Mask p21_10Goal none (dagKnownCloses p21_10Goal p21_10Cuts) s ||
  dagRef 3 p21_10States p21_10Moves p21_10Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_10RootAll_0 : treeBlock 0 32 p21_10RootAt = true := by decide +kernel
theorem p21_10RootAll : treeBlock 0 32 p21_10RootAt = true := p21_10RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_10NodeAll_0 : treeBlock 0 3 p21_10Check = true := by decide +kernel
theorem p21_10NodeAll : treeBlock 0 3 p21_10Check = true := p21_10NodeAll_0
theorem p21_10Roots : dagCheckRoots p21_10Mask p21_10Goal none (dagKnownCloses p21_10Goal p21_10Cuts) p21_10Witnesses (dagRef 3 p21_10States p21_10Moves p21_10Links 0) p21_10Stock 3 = true := p21_10RootAll
theorem p21_10Known : Known p21_10Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p20_10Lower) p5_10Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_10Lower : Lower p21_10Mask p21_10Stock p21_10Goal 4 := by
  apply lowerDag _ _ _ _ p21_10Autos _ _ _ p21_10Known _ p21_10Roots p21_10NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p21_10Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p20_11Mask : Word := 0xb02c00
abbrev p20_11Goal : Word := targetWord &&& p20_11Mask
def p20_11Stock := projectDAGStock p20_11Mask sBase [2, 4, 5, 6, 8]
def p20_11Fact : Bound := (p20_11Mask,p20_11Stock,4,p20_11Goal)
def p20_11Witnesses := unpackWitnesses p20_11Stock []
def p20_11Cuts : List Bound := [p20_10Fact]
def p20_11Links : DagLinks := dagLookupLinks 0x882 0x1d19 4 2 5 2 0 3
def p20_11Data : Forest := fun i => decodeNode 1 6 0xd32 i
def p20_11States := dagTrace p20_11Mask p20_11Stock 3 p20_11Data
def p20_11MoveCert : List (DagMoveRecord 256) := []
def p20_11Moves := dagMoves p20_11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_11Autos : DagMovesOK p20_11Mask p20_11Goal 256 p20_11Moves := dagMovesOfCheck (by decide +kernel)
def p20_11Sample : DagSample := (0x583416150b834160a,4)
def p20_11Tags := dagTraceTags p20_11Mask 4 (dagTagBases p20_11Stock 0xa414b 0x2d02d 4) 3 p20_11Data
def p20_11Check := dagCheckNode p20_11Mask p20_11Goal none (dagKnownCloses p20_11Goal p20_11Cuts) 2 p20_11States p20_11Moves p20_11Links p20_11Sample p20_11Tags
def p20_11RootAt (token : Nat) : Bool :=
  let s := rootState p20_11Stock 3 token
  !dagAllowedRoot p20_11Witnesses s.2.1 || dagLocal p20_11Mask p20_11Goal none (dagKnownCloses p20_11Goal p20_11Cuts) s ||
  dagRef 2 p20_11States p20_11Moves p20_11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_11RootAll_0 : treeBlock 0 32 p20_11RootAt = true := by decide +kernel
theorem p20_11RootAll : treeBlock 0 32 p20_11RootAt = true := p20_11RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_11NodeAll_0 : treeBlock 0 2 p20_11Check = true := by decide +kernel
theorem p20_11NodeAll : treeBlock 0 2 p20_11Check = true := p20_11NodeAll_0
theorem p20_11Roots : dagCheckRoots p20_11Mask p20_11Goal none (dagKnownCloses p20_11Goal p20_11Cuts) p20_11Witnesses (dagRef 2 p20_11States p20_11Moves p20_11Links 0) p20_11Stock 3 = true := p20_11RootAll
theorem p20_11Known : Known p20_11Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p20_10Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_11Lower : Lower p20_11Mask p20_11Stock p20_11Goal 4 := by
  apply lowerDag _ _ _ _ p20_11Autos _ _ _ p20_11Known _ p20_11Roots p20_11NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p20_11Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p21_11Mask : Word := 0xb02c0b
abbrev p21_11Goal : Word := targetWord &&& p21_11Mask
def p21_11Stock := projectDAGStock p21_11Mask sBase [0, 2, 4, 5, 6, 8]
def p21_11Fact : Bound := (p21_11Mask,p21_11Stock,6,p21_11Goal)
def p21_11Witnesses := unpackWitnesses p21_11Stock []
def p21_11Cuts : List Bound := [p21_3Fact, p21_10Fact, p5_11Fact, p20_11Fact, p5_3Fact, p20_10Fact]
def p21_11Links : DagLinks := dagLookupLinks 0x3b0760ec1d83b0760ec1d83b0741dc7b0750ea0d41a8340e80cc390710e20c41806f0de0b83702e05c0b81702e05c0b81686c0d0498528621be3706e0191b01600b85702a24c498101810 0x68ca33c699034c414640d31051801cc0085ec72fc517011bb145b882c03d6010af2054cd2908140289d9a4cca25639231c8c1a440a21c5103347c1a3cc79d638e0296d94b40a1903cc6285d8e2cca15050a32a4c0ea4c751638802a3c1f9c0f8d07a603b2c1b940d8906a40331c178c0b8505a202b0c0f84078103a001b 11 5 11 6 0 6
def p21_11Data : Forest := fun i => decodeNode 6 17 0xca2cc695834a814520423c510e287710360411c8083344020200a106687b283d8e1cc70d0686828371418cd0c068631e2d8e160a4b6524828240f138a086383328101408ca8303a1b1d058e020a8107e003e001e800ec006e0036001a800cc005e002e0016800ac003e001e000e8006c0 i
def p21_11States := dagTrace p21_11Mask p21_11Stock 5 p21_11Data
def p21_11MoveCert : List (DagMoveRecord 256) := []
def p21_11Moves := dagMoves p21_11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_11Autos : DagMovesOK p21_11Mask p21_11Goal 256 p21_11Moves := dagMovesOfCheck (by decide +kernel)
def p21_11Sample : DagSample := (0xd0b8040614000280601058540001018342e14058342e150b834160100050160a,15)
def p21_11Tags := dagTraceTags p21_11Mask 15 (dagTagBases p21_11Stock 0x205427143086494a454a504 0x1a6c022592048160112dd82 15) 5 p21_11Data
def p21_11Check := dagCheckNode p21_11Mask p21_11Goal none (dagKnownCloses p21_11Goal p21_11Cuts) 53 p21_11States p21_11Moves p21_11Links p21_11Sample p21_11Tags
def p21_11RootAt (token : Nat) : Bool :=
  let s := rootState p21_11Stock 5 token
  !dagAllowedRoot p21_11Witnesses s.2.1 || dagLocal p21_11Mask p21_11Goal none (dagKnownCloses p21_11Goal p21_11Cuts) s ||
  dagRef 53 p21_11States p21_11Moves p21_11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_11RootAll_0 : treeBlock 0 64 p21_11RootAt = true := by decide +kernel
theorem p21_11RootAll : treeBlock 0 64 p21_11RootAt = true := p21_11RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_11NodeAll_0 : treeBlock 0 16 p21_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_11NodeAll_16 : treeBlock 16 16 p21_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_11NodeAll_32 : treeBlock 32 16 p21_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_11NodeAll_48 : treeBlock 48 5 p21_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_11NodeAll_m1_0 : treeBlock 0 32 p21_11Check = true := @treeBlock_merge 0 16 16 p21_11Check p21_11NodeAll_0 p21_11NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_11NodeAll_m1_32 : treeBlock 32 21 p21_11Check = true := @treeBlock_merge 32 16 5 p21_11Check p21_11NodeAll_32 p21_11NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_11NodeAll_m2_0 : treeBlock 0 53 p21_11Check = true := @treeBlock_merge 0 32 21 p21_11Check p21_11NodeAll_m1_0 p21_11NodeAll_m1_32
theorem p21_11NodeAll : treeBlock 0 53 p21_11Check = true := p21_11NodeAll_m2_0
theorem p21_11Roots : dagCheckRoots p21_11Mask p21_11Goal none (dagKnownCloses p21_11Goal p21_11Cuts) p21_11Witnesses (dagRef 53 p21_11States p21_11Moves p21_11Links 0) p21_11Stock 5 = true := p21_11RootAll
theorem p21_11Known : Known p21_11Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p20_10Lower) p5_3Lower) p20_11Lower) p5_11Lower) p21_10Lower) p21_3Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_11Lower : Lower p21_11Mask p21_11Stock p21_11Goal 6 := by
  apply lowerDag _ _ _ _ p21_11Autos _ _ _ p21_11Known _ p21_11Roots p21_11NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p21_11Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p20_24Mask : Word := 0x1806000
abbrev p20_24Goal : Word := targetWord &&& p20_24Mask
def p20_24Stock := projectDAGStock p20_24Mask sBase [2, 4, 8, 9]
def p20_24Fact : Bound := (p20_24Mask,p20_24Stock,3,p20_24Goal)
def p20_24Witnesses := unpackWitnesses p20_24Stock []
def p20_24Cuts : List Bound := []
def p20_24Links : DagLinks := dagLookupLinks 0x20820804 0x74a4b05 6 3 4 3 0 4
def p20_24Data : Forest := fun i => decodeNode 1 5 0xa498a i
def p20_24States := dagTrace p20_24Mask p20_24Stock 2 p20_24Data
def p20_24MoveCert : List (DagMoveRecord 256) := []
def p20_24Moves := dagMoves p20_24MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_24Autos : DagMovesOK p20_24Mask p20_24Goal 256 p20_24Moves := dagMovesOfCheck (by decide +kernel)
def p20_24Sample : DagSample := (0xb8601c0d,2)
def p20_24Tags := dagTraceTags p20_24Mask 2 (dagTagBases p20_24Stock 0x99 0x69 2) 2 p20_24Data
def p20_24Check := dagCheckNode p20_24Mask p20_24Goal none (dagKnownCloses p20_24Goal p20_24Cuts) 4 p20_24States p20_24Moves p20_24Links p20_24Sample p20_24Tags
def p20_24RootAt (token : Nat) : Bool :=
  let s := rootState p20_24Stock 2 token
  !dagAllowedRoot p20_24Witnesses s.2.1 || dagLocal p20_24Mask p20_24Goal none (dagKnownCloses p20_24Goal p20_24Cuts) s ||
  dagRef 4 p20_24States p20_24Moves p20_24Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_24RootAll_0 : treeBlock 0 16 p20_24RootAt = true := by decide +kernel
theorem p20_24RootAll : treeBlock 0 16 p20_24RootAt = true := p20_24RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_24NodeAll_0 : treeBlock 0 4 p20_24Check = true := by decide +kernel
theorem p20_24NodeAll : treeBlock 0 4 p20_24Check = true := p20_24NodeAll_0
theorem p20_24Roots : dagCheckRoots p20_24Mask p20_24Goal none (dagKnownCloses p20_24Goal p20_24Cuts) p20_24Witnesses (dagRef 4 p20_24States p20_24Moves p20_24Links 0) p20_24Stock 2 = true := p20_24RootAll
theorem p20_24Known : Known p20_24Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_24Lower : Lower p20_24Mask p20_24Stock p20_24Goal 3 := by
  apply lowerDag _ _ _ _ p20_24Autos _ _ _ p20_24Known _ p20_24Roots p20_24NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p20_26Mask : Word := 0x1a06800
abbrev p20_26Goal : Word := targetWord &&& p20_26Mask
def p20_26Stock := projectDAGStock p20_26Mask sBase [2, 4, 6, 8, 9]
def p20_26Fact : Bound := (p20_26Mask,p20_26Stock,4,p20_26Goal)
def p20_26Witnesses := unpackWitnesses p20_26Stock []
def p20_26Cuts : List Bound := [p20_10Fact, p20_24Fact]
def p20_26Links : DagLinks := dagLookupLinks 0xccc3 0x2b689 4 2 4 2 0 3
def p20_26Data : Forest := fun i => decodeNode 1 5 0x5a92 i
def p20_26States := dagTrace p20_26Mask p20_26Stock 3 p20_26Data
def p20_26MoveCert : List (DagMoveRecord 256) := []
def p20_26Moves := dagMoves p20_26MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_26Autos : DagMovesOK p20_26Mask p20_26Goal 256 p20_26Moves := dagMovesOfCheck (by decide +kernel)
def p20_26Sample : DagSample := (0x58542e0d058342e15,4)
def p20_26Tags := dagTraceTags p20_26Mask 4 (dagTagBases p20_26Stock 0x6996 0x5a5a 4) 3 p20_26Data
def p20_26Check := dagCheckNode p20_26Mask p20_26Goal none (dagKnownCloses p20_26Goal p20_26Cuts) 3 p20_26States p20_26Moves p20_26Links p20_26Sample p20_26Tags
def p20_26RootAt (token : Nat) : Bool :=
  let s := rootState p20_26Stock 3 token
  !dagAllowedRoot p20_26Witnesses s.2.1 || dagLocal p20_26Mask p20_26Goal none (dagKnownCloses p20_26Goal p20_26Cuts) s ||
  dagRef 3 p20_26States p20_26Moves p20_26Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_26RootAll_0 : treeBlock 0 32 p20_26RootAt = true := by decide +kernel
theorem p20_26RootAll : treeBlock 0 32 p20_26RootAt = true := p20_26RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_26NodeAll_0 : treeBlock 0 3 p20_26Check = true := by decide +kernel
theorem p20_26NodeAll : treeBlock 0 3 p20_26Check = true := p20_26NodeAll_0
theorem p20_26Roots : dagCheckRoots p20_26Mask p20_26Goal none (dagKnownCloses p20_26Goal p20_26Cuts) p20_26Witnesses (dagRef 3 p20_26States p20_26Moves p20_26Links 0) p20_26Stock 3 = true := p20_26RootAll
theorem p20_26Known : Known p20_26Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p20_24Lower) p20_10Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_26Lower : Lower p20_26Mask p20_26Stock p20_26Goal 4 := by
  apply lowerDag _ _ _ _ p20_26Autos _ _ _ p20_26Known _ p20_26Roots p20_26NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p20_26Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p21_26Mask : Word := 0x1a0681a
abbrev p21_26Goal : Word := targetWord &&& p21_26Mask
def p21_26Stock := projectDAGStock p21_26Mask sBase [0, 2, 4, 6, 8, 9]
def p21_26Fact : Bound := (p21_26Mask,p21_26Stock,6,p21_26Goal)
def p21_26Witnesses := unpackWitnesses p21_26Stock []
def p21_26Cuts : List Bound := [p21_10Fact, p20_26Fact, p5_10Fact, p20_24Fact]
def p21_26Links : DagLinks := dagLookupLinks 0xa20a20a20a20a20a20a20a20a20a20a20a20a20a209e29c19a19629419219019008e18e08e08e08e08e08c18c08a18a08a08a08818808808618418218208208208207c37c07a17817617607417406866236015c25825045004c24a14624414403e32c9282204010 0x4332882639098d2001a416287e051000c1f8143e01c7a650f0071d98f3831c74050e80a1c3143962070628dc021b808370106c050d8045ab1a3434066660c8ca18820300345e650b8c71681a2c03456050a80714b1a2833436c529cc793014a5028486528c079101a1c6294263c800a0fb141e3283a068724b0db101a32a3263c60c74b98e103142c03a50020a98e940122663a480a88814100121e07e380f8681e8c03b1606e280d8481a880330e05e180b828168402b0603e08078080e8001b 12 5 12 7 0 6
def p21_26Data : Forest := fun i => decodeNode 6 18 0x328d98d35628cc0c32028c40730328b8072831e980a1e62060c51801054045263440d01033040ca10040400d103283cc70f0343c0d0e02834070d63430cd0c31e2c0a4b0282cca4901e240d0831e1c0a0662810ca04034124b036200cca8331e0cc74331c0c074331d08048231d040a8102804048103f000f8003d000ec0037000d80035000cc002f000b8002d000ac001f00078001d0006c0 i
def p21_26States := dagTrace p21_26Mask p21_26Stock 5 p21_26Data
def p21_26MoveCert : List (DagMoveRecord 256) := []
def p21_26Moves := dagMoves p21_26MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_26Autos : DagMovesOK p21_26Mask p21_26Goal 256 p21_26Moves := dagMovesOfCheck (by decide +kernel)
def p21_26Sample : DagSample := (0x161801860080d0b8041c01058341c1801804060d058540801070342e150b83408180b8601601,17)
def p21_26Tags := dagTraceTags p21_26Mask 17 (dagTagBases p21_26Stock 0x3080c49281968e125892503241 0xa8c8a31a84408806a3942c344 17) 5 p21_26Data
def p21_26Check := dagCheckNode p21_26Mask p21_26Goal none (dagKnownCloses p21_26Goal p21_26Cuts) 68 p21_26States p21_26Moves p21_26Links p21_26Sample p21_26Tags
def p21_26RootAt (token : Nat) : Bool :=
  let s := rootState p21_26Stock 5 token
  !dagAllowedRoot p21_26Witnesses s.2.1 || dagLocal p21_26Mask p21_26Goal none (dagKnownCloses p21_26Goal p21_26Cuts) s ||
  dagRef 68 p21_26States p21_26Moves p21_26Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_26RootAll_0 : treeBlock 0 64 p21_26RootAt = true := by decide +kernel
theorem p21_26RootAll : treeBlock 0 64 p21_26RootAt = true := p21_26RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_26NodeAll_0 : treeBlock 0 16 p21_26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_26NodeAll_16 : treeBlock 16 16 p21_26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_26NodeAll_32 : treeBlock 32 16 p21_26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_26NodeAll_48 : treeBlock 48 16 p21_26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_26NodeAll_64 : treeBlock 64 4 p21_26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_26NodeAll_m1_0 : treeBlock 0 32 p21_26Check = true := @treeBlock_merge 0 16 16 p21_26Check p21_26NodeAll_0 p21_26NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_26NodeAll_m1_32 : treeBlock 32 32 p21_26Check = true := @treeBlock_merge 32 16 16 p21_26Check p21_26NodeAll_32 p21_26NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_26NodeAll_m2_0 : treeBlock 0 64 p21_26Check = true := @treeBlock_merge 0 32 32 p21_26Check p21_26NodeAll_m1_0 p21_26NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_26NodeAll_m3_0 : treeBlock 0 68 p21_26Check = true := @treeBlock_merge 0 64 4 p21_26Check p21_26NodeAll_m2_0 p21_26NodeAll_64
theorem p21_26NodeAll : treeBlock 0 68 p21_26Check = true := p21_26NodeAll_m3_0
theorem p21_26Roots : dagCheckRoots p21_26Mask p21_26Goal none (dagKnownCloses p21_26Goal p21_26Cuts) p21_26Witnesses (dagRef 68 p21_26States p21_26Moves p21_26Links 0) p21_26Stock 5 = true := p21_26RootAll
theorem p21_26Known : Known p21_26Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p20_24Lower) p5_10Lower) p20_26Lower) p21_10Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_26Lower : Lower p21_26Mask p21_26Stock p21_26Goal 6 := by
  apply lowerDag _ _ _ _ p21_26Autos _ _ _ p21_26Known _ p21_26Roots p21_26NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p21_26Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

def p21_27Mask : Word := 0x1b06c1b
abbrev p21_27Goal : Word := targetWord &&& p21_27Mask
def p21_27Stock := projectDAGStock p21_27Mask sBase [0, 2, 4, 5, 6, 8, 9]
def p21_27Fact : Bound := (p21_27Mask,p21_27Stock,7,p21_27Goal)
def p21_27Witnesses := unpackWitnesses p21_27Stock []
def p21_27Cuts : List Bound := [p21_11Fact, p21_26Fact]
def p21_27Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p21_27Data : Forest := fun _ => (0,0)
def p21_27States := dagTrace p21_27Mask p21_27Stock 6 p21_27Data
def p21_27MoveCert : List (DagMoveRecord 256) := []
def p21_27Moves := dagMoves p21_27MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_27Autos : DagMovesOK p21_27Mask p21_27Goal 256 p21_27Moves := dagMovesOfCheck (by decide +kernel)
def p21_27Sample : DagSample := (0,0)
def p21_27Tags : Nat → List DagSignals := fun _ => []
def p21_27Check := dagCheckNode p21_27Mask p21_27Goal none (dagKnownCloses p21_27Goal p21_27Cuts) 0 p21_27States p21_27Moves p21_27Links p21_27Sample p21_27Tags
def p21_27RootAt (token : Nat) : Bool :=
  let s := rootState p21_27Stock 6 token
  !dagAllowedRoot p21_27Witnesses s.2.1 || dagLocal p21_27Mask p21_27Goal none (dagKnownCloses p21_27Goal p21_27Cuts) s ||
  dagRef 0 p21_27States p21_27Moves p21_27Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_27RootAll_0 : treeBlock 0 64 p21_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_27RootAll_64 : treeBlock 64 64 p21_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_27RootAll_m1_0 : treeBlock 0 128 p21_27RootAt = true := @treeBlock_merge 0 64 64 p21_27RootAt p21_27RootAll_0 p21_27RootAll_64
theorem p21_27RootAll : treeBlock 0 128 p21_27RootAt = true := p21_27RootAll_m1_0
theorem p21_27NodeAll : treeBlock 0 0 p21_27Check = true := rfl
theorem p21_27Roots : dagCheckRoots p21_27Mask p21_27Goal none (dagKnownCloses p21_27Goal p21_27Cuts) p21_27Witnesses (dagRef 0 p21_27States p21_27Moves p21_27Links 0) p21_27Stock 6 = true := p21_27RootAll
theorem p21_27Known : Known p21_27Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p21_26Lower) p21_11Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_27Lower : Lower p21_27Mask p21_27Stock p21_27Goal 7 := by
  apply lowerDag _ _ _ _ p21_27Autos _ _ _ p21_27Known _ p21_27Roots p21_27NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p21_27Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p23_27Mask : Word := 0x1b06f7b
abbrev p23_27Goal : Word := targetWord &&& p23_27Mask
def p23_27Stock := projectDAGStock p23_27Mask sBase [0, 1, 2, 4, 5, 6, 8, 9]
def p23_27Fact : Bound := (p23_27Mask,p23_27Stock,8,p23_27Goal)
def p23_27Witnesses := unpackWitnesses p23_27Stock []
def p23_27Cuts : List Bound := [p7_27Fact, p21_27Fact]
def p23_27Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p23_27Data : Forest := fun _ => (0,0)
def p23_27States := dagTrace p23_27Mask p23_27Stock 7 p23_27Data
def p23_27MoveCert : List (DagMoveRecord 256) := []
def p23_27Moves := dagMoves p23_27MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_27Autos : DagMovesOK p23_27Mask p23_27Goal 256 p23_27Moves := dagMovesOfCheck (by decide +kernel)
def p23_27Sample : DagSample := (0,0)
def p23_27Tags : Nat → List DagSignals := fun _ => []
def p23_27Check := dagCheckNode p23_27Mask p23_27Goal none (dagKnownCloses p23_27Goal p23_27Cuts) 0 p23_27States p23_27Moves p23_27Links p23_27Sample p23_27Tags
def p23_27RootAt (token : Nat) : Bool :=
  let s := rootState p23_27Stock 7 token
  !dagAllowedRoot p23_27Witnesses s.2.1 || dagLocal p23_27Mask p23_27Goal none (dagKnownCloses p23_27Goal p23_27Cuts) s ||
  dagRef 0 p23_27States p23_27Moves p23_27Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_27RootAll_0 : treeBlock 0 64 p23_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_27RootAll_64 : treeBlock 64 64 p23_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_27RootAll_128 : treeBlock 128 64 p23_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_27RootAll_192 : treeBlock 192 64 p23_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_27RootAll_m1_0 : treeBlock 0 128 p23_27RootAt = true := @treeBlock_merge 0 64 64 p23_27RootAt p23_27RootAll_0 p23_27RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_27RootAll_m1_128 : treeBlock 128 128 p23_27RootAt = true := @treeBlock_merge 128 64 64 p23_27RootAt p23_27RootAll_128 p23_27RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_27RootAll_m2_0 : treeBlock 0 256 p23_27RootAt = true := @treeBlock_merge 0 128 128 p23_27RootAt p23_27RootAll_m1_0 p23_27RootAll_m1_128
theorem p23_27RootAll : treeBlock 0 256 p23_27RootAt = true := p23_27RootAll_m2_0
theorem p23_27NodeAll : treeBlock 0 0 p23_27Check = true := rfl
theorem p23_27Roots : dagCheckRoots p23_27Mask p23_27Goal none (dagKnownCloses p23_27Goal p23_27Cuts) p23_27Witnesses (dagRef 0 p23_27States p23_27Moves p23_27Links 0) p23_27Stock 7 = true := p23_27RootAll
theorem p23_27Known : Known p23_27Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p21_27Lower) p7_27Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_27Lower : Lower p23_27Mask p23_27Stock p23_27Goal 8 := by
  apply lowerDag _ _ _ _ p23_27Autos _ _ _ p23_27Known _ p23_27Roots p23_27NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p23_27Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p31_27Mask : Word := 0x1bdef7b
abbrev p31_27Goal : Word := targetWord &&& p31_27Mask
def p31_27Stock := projectDAGStock p31_27Mask sBase [0, 1, 2, 3, 4, 5, 6, 8, 9]
def p31_27Fact : Bound := (p31_27Mask,p31_27Stock,9,p31_27Goal)
def p31_27Witnesses := unpackWitnesses p31_27Stock []
def p31_27Cuts : List Bound := [p15_27Fact, p23_27Fact]
def p31_27Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p31_27Data : Forest := fun _ => (0,0)
def p31_27States := dagTrace p31_27Mask p31_27Stock 8 p31_27Data
def p31_27MoveCert : List (DagMoveRecord 256) := []
def p31_27Moves := dagMoves p31_27MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_27Autos : DagMovesOK p31_27Mask p31_27Goal 256 p31_27Moves := dagMovesOfCheck (by decide +kernel)
def p31_27Sample : DagSample := (0,0)
def p31_27Tags : Nat → List DagSignals := fun _ => []
def p31_27Check := dagCheckNode p31_27Mask p31_27Goal none (dagKnownCloses p31_27Goal p31_27Cuts) 0 p31_27States p31_27Moves p31_27Links p31_27Sample p31_27Tags
def p31_27RootAt (token : Nat) : Bool :=
  let s := rootState p31_27Stock 8 token
  !dagAllowedRoot p31_27Witnesses s.2.1 || dagLocal p31_27Mask p31_27Goal none (dagKnownCloses p31_27Goal p31_27Cuts) s ||
  dagRef 0 p31_27States p31_27Moves p31_27Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_27RootAll_0 : treeBlock 0 64 p31_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_27RootAll_64 : treeBlock 64 64 p31_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_27RootAll_128 : treeBlock 128 64 p31_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_27RootAll_192 : treeBlock 192 64 p31_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_27RootAll_256 : treeBlock 256 64 p31_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_27RootAll_320 : treeBlock 320 64 p31_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_27RootAll_384 : treeBlock 384 64 p31_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_27RootAll_448 : treeBlock 448 64 p31_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_27RootAll_m1_0 : treeBlock 0 128 p31_27RootAt = true := @treeBlock_merge 0 64 64 p31_27RootAt p31_27RootAll_0 p31_27RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_27RootAll_m1_128 : treeBlock 128 128 p31_27RootAt = true := @treeBlock_merge 128 64 64 p31_27RootAt p31_27RootAll_128 p31_27RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_27RootAll_m1_256 : treeBlock 256 128 p31_27RootAt = true := @treeBlock_merge 256 64 64 p31_27RootAt p31_27RootAll_256 p31_27RootAll_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_27RootAll_m1_384 : treeBlock 384 128 p31_27RootAt = true := @treeBlock_merge 384 64 64 p31_27RootAt p31_27RootAll_384 p31_27RootAll_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_27RootAll_m2_0 : treeBlock 0 256 p31_27RootAt = true := @treeBlock_merge 0 128 128 p31_27RootAt p31_27RootAll_m1_0 p31_27RootAll_m1_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_27RootAll_m2_256 : treeBlock 256 256 p31_27RootAt = true := @treeBlock_merge 256 128 128 p31_27RootAt p31_27RootAll_m1_256 p31_27RootAll_m1_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_27RootAll_m3_0 : treeBlock 0 512 p31_27RootAt = true := @treeBlock_merge 0 256 256 p31_27RootAt p31_27RootAll_m2_0 p31_27RootAll_m2_256
theorem p31_27RootAll : treeBlock 0 512 p31_27RootAt = true := p31_27RootAll_m3_0
theorem p31_27NodeAll : treeBlock 0 0 p31_27Check = true := rfl
theorem p31_27Roots : dagCheckRoots p31_27Mask p31_27Goal none (dagKnownCloses p31_27Goal p31_27Cuts) p31_27Witnesses (dagRef 0 p31_27States p31_27Moves p31_27Links 0) p31_27Stock 8 = true := p31_27RootAll
theorem p31_27Known : Known p31_27Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p23_27Lower) p15_27Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_27Lower : Lower p31_27Mask p31_27Stock p31_27Goal 9 := by
  apply lowerDag _ _ _ _ p31_27Autos _ _ _ p31_27Known _ p31_27Roots p31_27NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p31_27Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p24_24Mask : Word := 0x18c0000
abbrev p24_24Goal : Word := targetWord &&& p24_24Mask
def p24_24Stock := projectDAGStock p24_24Mask sBase [3, 4, 8, 9]
def p24_24Fact : Bound := (p24_24Mask,p24_24Stock,3,p24_24Goal)
def p24_24Witnesses := unpackWitnesses p24_24Stock []
def p24_24Cuts : List Bound := []
def p24_24Links : DagLinks := dagLookupLinks 0x20820804 0x74a4b05 6 3 4 3 0 4
def p24_24Data : Forest := fun i => decodeNode 1 5 0xa498a i
def p24_24States := dagTrace p24_24Mask p24_24Stock 2 p24_24Data
def p24_24MoveCert : List (DagMoveRecord 256) := []
def p24_24Moves := dagMoves p24_24MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p24_24Autos : DagMovesOK p24_24Mask p24_24Goal 256 p24_24Moves := dagMovesOfCheck (by decide +kernel)
def p24_24Sample : DagSample := (0xb8602612,2)
def p24_24Tags := dagTraceTags p24_24Mask 2 (dagTagBases p24_24Stock 0x99 0x69 2) 2 p24_24Data
def p24_24Check := dagCheckNode p24_24Mask p24_24Goal none (dagKnownCloses p24_24Goal p24_24Cuts) 4 p24_24States p24_24Moves p24_24Links p24_24Sample p24_24Tags
def p24_24RootAt (token : Nat) : Bool :=
  let s := rootState p24_24Stock 2 token
  !dagAllowedRoot p24_24Witnesses s.2.1 || dagLocal p24_24Mask p24_24Goal none (dagKnownCloses p24_24Goal p24_24Cuts) s ||
  dagRef 4 p24_24States p24_24Moves p24_24Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p24_24RootAll_0 : treeBlock 0 16 p24_24RootAt = true := by decide +kernel
theorem p24_24RootAll : treeBlock 0 16 p24_24RootAt = true := p24_24RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p24_24NodeAll_0 : treeBlock 0 4 p24_24Check = true := by decide +kernel
theorem p24_24NodeAll : treeBlock 0 4 p24_24Check = true := p24_24NodeAll_0
theorem p24_24Roots : dagCheckRoots p24_24Mask p24_24Goal none (dagKnownCloses p24_24Goal p24_24Cuts) p24_24Witnesses (dagRef 4 p24_24States p24_24Moves p24_24Links 0) p24_24Stock 2 = true := p24_24RootAll
theorem p24_24Known : Known p24_24Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p24_24Lower : Lower p24_24Mask p24_24Stock p24_24Goal 3 := by
  apply lowerDag _ _ _ _ p24_24Autos _ _ _ p24_24Known _ p24_24Roots p24_24NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p24_28Mask : Word := 0x1ce0000
abbrev p24_28Goal : Word := targetWord &&& p24_28Mask
def p24_28Stock := projectDAGStock p24_28Mask sBase [3, 4, 7, 8, 9]
def p24_28Fact : Bound := (p24_28Mask,p24_28Stock,4,p24_28Goal)
def p24_28Witnesses := unpackWitnesses p24_28Stock []
def p24_28Cuts : List Bound := [p24_24Fact]
def p24_28Links : DagLinks := dagLookupLinks 0x882 0x1d19 4 2 5 2 0 3
def p24_28Data : Forest := fun i => decodeNode 1 6 0xd32 i
def p24_28States := dagTrace p24_28Mask p24_28Stock 3 p24_28Data
def p24_28MoveCert : List (DagMoveRecord 256) := []
def p24_28Moves := dagMoves p24_28MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p24_28Autos : DagMovesOK p24_28Mask p24_28Goal 256 p24_28Moves := dagMovesOfCheck (by decide +kernel)
def p24_28Sample : DagSample := (0x984826180b8482611,4)
def p24_28Tags := dagTraceTags p24_28Mask 4 (dagTagBases p24_28Stock 0x4a14b 0xd202d 4) 3 p24_28Data
def p24_28Check := dagCheckNode p24_28Mask p24_28Goal none (dagKnownCloses p24_28Goal p24_28Cuts) 2 p24_28States p24_28Moves p24_28Links p24_28Sample p24_28Tags
def p24_28RootAt (token : Nat) : Bool :=
  let s := rootState p24_28Stock 3 token
  !dagAllowedRoot p24_28Witnesses s.2.1 || dagLocal p24_28Mask p24_28Goal none (dagKnownCloses p24_28Goal p24_28Cuts) s ||
  dagRef 2 p24_28States p24_28Moves p24_28Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p24_28RootAll_0 : treeBlock 0 32 p24_28RootAt = true := by decide +kernel
theorem p24_28RootAll : treeBlock 0 32 p24_28RootAt = true := p24_28RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p24_28NodeAll_0 : treeBlock 0 2 p24_28Check = true := by decide +kernel
theorem p24_28NodeAll : treeBlock 0 2 p24_28Check = true := p24_28NodeAll_0
theorem p24_28Roots : dagCheckRoots p24_28Mask p24_28Goal none (dagKnownCloses p24_28Goal p24_28Cuts) p24_28Witnesses (dagRef 2 p24_28States p24_28Moves p24_28Links 0) p24_28Stock 3 = true := p24_28RootAll
theorem p24_28Known : Known p24_28Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p24_24Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p24_28Lower : Lower p24_28Mask p24_28Stock p24_28Goal 4 := by
  apply lowerDag _ _ _ _ p24_28Autos _ _ _ p24_28Known _ p24_28Roots p24_28NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p24_28Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p25_28Mask : Word := 0x1ce001c
abbrev p25_28Goal : Word := targetWord &&& p25_28Mask
def p25_28Stock := projectDAGStock p25_28Mask sBase [0, 3, 4, 7, 8, 9]
def p25_28Fact : Bound := (p25_28Mask,p25_28Stock,5,p25_28Goal)
def p25_28Witnesses := unpackWitnesses p25_28Stock []
def p25_28Cuts : List Bound := [p24_28Fact]
def p25_28Links : DagLinks := dagLookupLinks 0x4080e58a24081004 0x7071b285ca103430f883610b801e 7 3 10 4 0 4
def p25_28Data : Forest := fun i => decodeNode 3 13 0x7365172881a40f806c02e00f0 i
def p25_28States := dagTrace p25_28Mask p25_28Stock 4 p25_28Data
def p25_28MoveCert : List (DagMoveRecord 256) := []
def p25_28Moves := dagMoves p25_28MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_28Autos : DagMovesOK p25_28Mask p25_28Goal 256 p25_28Moves := dagMovesOfCheck (by decide +kernel)
def p25_28Sample : DagSample := (0x8180184804160b8480411098442e180b8582612,9)
def p25_28Tags := dagTraceTags p25_28Mask 9 (dagTagBases p25_28Stock 0x208a12d5197200 0x212a62809813d0 9) 4 p25_28Data
def p25_28Check := dagCheckNode p25_28Mask p25_28Goal none (dagKnownCloses p25_28Goal p25_28Cuts) 8 p25_28States p25_28Moves p25_28Links p25_28Sample p25_28Tags
def p25_28RootAt (token : Nat) : Bool :=
  let s := rootState p25_28Stock 4 token
  !dagAllowedRoot p25_28Witnesses s.2.1 || dagLocal p25_28Mask p25_28Goal none (dagKnownCloses p25_28Goal p25_28Cuts) s ||
  dagRef 8 p25_28States p25_28Moves p25_28Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_28RootAll_0 : treeBlock 0 64 p25_28RootAt = true := by decide +kernel
theorem p25_28RootAll : treeBlock 0 64 p25_28RootAt = true := p25_28RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_28NodeAll_0 : treeBlock 0 8 p25_28Check = true := by decide +kernel
theorem p25_28NodeAll : treeBlock 0 8 p25_28Check = true := p25_28NodeAll_0
theorem p25_28Roots : dagCheckRoots p25_28Mask p25_28Goal none (dagKnownCloses p25_28Goal p25_28Cuts) p25_28Witnesses (dagRef 8 p25_28States p25_28Moves p25_28Links 0) p25_28Stock 4 = true := p25_28RootAll
theorem p25_28Known : Known p25_28Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p24_28Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_28Lower : Lower p25_28Mask p25_28Stock p25_28Goal 5 := by
  apply lowerDag _ _ _ _ p25_28Autos _ _ _ p25_28Known _ p25_28Roots p25_28NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p25_28Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p20_12Mask : Word := 0xc03000
abbrev p20_12Goal : Word := targetWord &&& p20_12Mask
def p20_12Stock := projectDAGStock p20_12Mask sBase [2, 4, 7, 8]
def p20_12Fact : Bound := (p20_12Mask,p20_12Stock,3,p20_12Goal)
def p20_12Witnesses := unpackWitnesses p20_12Stock []
def p20_12Cuts : List Bound := []
def p20_12Links : DagLinks := dagLookupLinks 0x20820804 0x74a4b05 6 3 4 3 0 4
def p20_12Data : Forest := fun i => decodeNode 1 5 0xa498a i
def p20_12States := dagTrace p20_12Mask p20_12Stock 2 p20_12Data
def p20_12MoveCert : List (DagMoveRecord 256) := []
def p20_12Moves := dagMoves p20_12MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_12Autos : DagMovesOK p20_12Mask p20_12Goal 256 p20_12Moves := dagMovesOfCheck (by decide +kernel)
def p20_12Sample : DagSample := (0xb858180d,2)
def p20_12Tags := dagTraceTags p20_12Mask 2 (dagTagBases p20_12Stock 0x69 0x99 2) 2 p20_12Data
def p20_12Check := dagCheckNode p20_12Mask p20_12Goal none (dagKnownCloses p20_12Goal p20_12Cuts) 4 p20_12States p20_12Moves p20_12Links p20_12Sample p20_12Tags
def p20_12RootAt (token : Nat) : Bool :=
  let s := rootState p20_12Stock 2 token
  !dagAllowedRoot p20_12Witnesses s.2.1 || dagLocal p20_12Mask p20_12Goal none (dagKnownCloses p20_12Goal p20_12Cuts) s ||
  dagRef 4 p20_12States p20_12Moves p20_12Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_12RootAll_0 : treeBlock 0 16 p20_12RootAt = true := by decide +kernel
theorem p20_12RootAll : treeBlock 0 16 p20_12RootAt = true := p20_12RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_12NodeAll_0 : treeBlock 0 4 p20_12Check = true := by decide +kernel
theorem p20_12NodeAll : treeBlock 0 4 p20_12Check = true := p20_12NodeAll_0
theorem p20_12Roots : dagCheckRoots p20_12Mask p20_12Goal none (dagKnownCloses p20_12Goal p20_12Cuts) p20_12Witnesses (dagRef 4 p20_12States p20_12Moves p20_12Links 0) p20_12Stock 2 = true := p20_12RootAll
theorem p20_12Known : Known p20_12Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_12Lower : Lower p20_12Mask p20_12Stock p20_12Goal 3 := by
  apply lowerDag _ _ _ _ p20_12Autos _ _ _ p20_12Known _ p20_12Roots p20_12NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p28_12Mask : Word := 0xc63000
abbrev p28_12Goal : Word := targetWord &&& p28_12Mask
def p28_12Stock := projectDAGStock p28_12Mask sBase [2, 3, 4, 7, 8]
def p28_12Fact : Bound := (p28_12Mask,p28_12Stock,4,p28_12Goal)
def p28_12Witnesses := unpackWitnesses p28_12Stock []
def p28_12Cuts : List Bound := [p20_12Fact]
def p28_12Links : DagLinks := dagLookupLinks 0x882 0x1a8d 4 2 5 2 0 3
def p28_12Data : Forest := fun i => decodeNode 1 6 0xa9a i
def p28_12States := dagTrace p28_12Mask p28_12Stock 3 p28_12Data
def p28_12MoveCert : List (DagMoveRecord 256) := []
def p28_12Moves := dagMoves p28_12MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_12Autos : DagMovesOK p28_12Mask p28_12Goal 256 p28_12Moves := dagMovesOfCheck (by decide +kernel)
def p28_12Sample : DagSample := (0xb8342e16060341811,4)
def p28_12Tags := dagTraceTags p28_12Mask 4 (dagTagBases p28_12Stock 0xa541a 0xc3c03 4) 3 p28_12Data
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
theorem p28_12Known : Known p28_12Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p20_12Lower)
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

def p28_24Mask : Word := 0x18c6000
abbrev p28_24Goal : Word := targetWord &&& p28_24Mask
def p28_24Stock := projectDAGStock p28_24Mask sBase [2, 3, 4, 8, 9]
def p28_24Fact : Bound := (p28_24Mask,p28_24Stock,4,p28_24Goal)
def p28_24Witnesses := unpackWitnesses p28_24Stock []
def p28_24Cuts : List Bound := [p20_24Fact, p24_24Fact]
def p28_24Links : DagLinks := dagLookupLinks 0xccc3 0x171a0c 4 2 5 2 0 3
def p28_24Data : Forest := fun i => decodeNode 1 6 0x38a18 i
def p28_24States := dagTrace p28_24Mask p28_24Stock 3 p28_24Data
def p28_24MoveCert : List (DagMoveRecord 256) := []
def p28_24Moves := dagMoves p28_24MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_24Autos : DagMovesOK p28_24Mask p28_24Goal 256 p28_24Moves := dagMovesOfCheck (by decide +kernel)
def p28_24Sample : DagSample := (0xb8601c0d070602e0d,4)
def p28_24Tags := dagTraceTags p28_24Mask 4 (dagTagBases p28_24Stock 0xa5a05 0x69906 4) 3 p28_24Data
def p28_24Check := dagCheckNode p28_24Mask p28_24Goal none (dagKnownCloses p28_24Goal p28_24Cuts) 3 p28_24States p28_24Moves p28_24Links p28_24Sample p28_24Tags
def p28_24RootAt (token : Nat) : Bool :=
  let s := rootState p28_24Stock 3 token
  !dagAllowedRoot p28_24Witnesses s.2.1 || dagLocal p28_24Mask p28_24Goal none (dagKnownCloses p28_24Goal p28_24Cuts) s ||
  dagRef 3 p28_24States p28_24Moves p28_24Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_24RootAll_0 : treeBlock 0 32 p28_24RootAt = true := by decide +kernel
theorem p28_24RootAll : treeBlock 0 32 p28_24RootAt = true := p28_24RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_24NodeAll_0 : treeBlock 0 3 p28_24Check = true := by decide +kernel
theorem p28_24NodeAll : treeBlock 0 3 p28_24Check = true := p28_24NodeAll_0
theorem p28_24Roots : dagCheckRoots p28_24Mask p28_24Goal none (dagKnownCloses p28_24Goal p28_24Cuts) p28_24Witnesses (dagRef 3 p28_24States p28_24Moves p28_24Links 0) p28_24Stock 3 = true := p28_24RootAll
theorem p28_24Known : Known p28_24Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p24_24Lower) p20_24Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_24Lower : Lower p28_24Mask p28_24Stock p28_24Goal 4 := by
  apply lowerDag _ _ _ _ p28_24Autos _ _ _ p28_24Known _ p28_24Roots p28_24NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p28_24Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p20_28Mask : Word := 0x1c07000
abbrev p20_28Goal : Word := targetWord &&& p20_28Mask
def p20_28Stock := projectDAGStock p20_28Mask sBase [2, 4, 7, 8, 9]
def p20_28Fact : Bound := (p20_28Mask,p20_28Stock,4,p20_28Goal)
def p20_28Witnesses := unpackWitnesses p20_28Stock []
def p20_28Cuts : List Bound := [p20_12Fact, p20_24Fact]
def p20_28Links : DagLinks := dagLookupLinks 0xccc3 0x2b689 4 2 4 2 0 3
def p20_28Data : Forest := fun i => decodeNode 1 5 0x5a92 i
def p20_28States := dagTrace p20_28Mask p20_28Stock 3 p20_28Data
def p20_28MoveCert : List (DagMoveRecord 256) := []
def p20_28Moves := dagMoves p20_28MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_28Autos : DagMovesOK p20_28Mask p20_28Goal 256 p20_28Moves := dagMovesOfCheck (by decide +kernel)
def p20_28Sample : DagSample := (0x60582e0d060342e16,4)
def p20_28Tags := dagTraceTags p20_28Mask 4 (dagTagBases p20_28Stock 0x6996 0x5a5a 4) 3 p20_28Data
def p20_28Check := dagCheckNode p20_28Mask p20_28Goal none (dagKnownCloses p20_28Goal p20_28Cuts) 3 p20_28States p20_28Moves p20_28Links p20_28Sample p20_28Tags
def p20_28RootAt (token : Nat) : Bool :=
  let s := rootState p20_28Stock 3 token
  !dagAllowedRoot p20_28Witnesses s.2.1 || dagLocal p20_28Mask p20_28Goal none (dagKnownCloses p20_28Goal p20_28Cuts) s ||
  dagRef 3 p20_28States p20_28Moves p20_28Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_28RootAll_0 : treeBlock 0 32 p20_28RootAt = true := by decide +kernel
theorem p20_28RootAll : treeBlock 0 32 p20_28RootAt = true := p20_28RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_28NodeAll_0 : treeBlock 0 3 p20_28Check = true := by decide +kernel
theorem p20_28NodeAll : treeBlock 0 3 p20_28Check = true := p20_28NodeAll_0
theorem p20_28Roots : dagCheckRoots p20_28Mask p20_28Goal none (dagKnownCloses p20_28Goal p20_28Cuts) p20_28Witnesses (dagRef 3 p20_28States p20_28Moves p20_28Links 0) p20_28Stock 3 = true := p20_28RootAll
theorem p20_28Known : Known p20_28Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p20_24Lower) p20_12Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_28Lower : Lower p20_28Mask p20_28Stock p20_28Goal 4 := by
  apply lowerDag _ _ _ _ p20_28Autos _ _ _ p20_28Known _ p20_28Roots p20_28NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p20_28Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p28_28Mask : Word := 0x1ce7000
abbrev p28_28Goal : Word := targetWord &&& p28_28Mask
def p28_28Stock := projectDAGStock p28_28Mask sBase [2, 3, 4, 7, 8, 9]
def p28_28Fact : Bound := (p28_28Mask,p28_28Stock,6,p28_28Goal)
def p28_28Witnesses := unpackWitnesses p28_28Stock []
def p28_28Cuts : List Bound := [p28_12Fact, p28_24Fact, p20_28Fact, p24_28Fact, p20_12Fact, p24_24Fact]
def p28_28Links : DagLinks := dagLookupLinks 0xec1d83b0760ec1d83b0760ec1d83b0703dc3b0750ea0d41a0740661cc190710e20c03802f0de0b83702e05c0b81702e05c0b81686c0d0498518e20be3706c8d90301600c0170aa24c480d00010 0x6cca35051901cd31a678d32c518810c58e60c730c51781cbd8edc022d025631caf1a54d02908140289c1a4c0a2563920348c1444c721c6903287c1a3cca5d03ce01c6d94b40a1903cc3285d8e2d8a15050a31d4c1524c751638802a3c1f9c0f8d07a603b2c1b940d8906a40331c178c0b8505a202b0c0f84078103a001b 11 5 11 6 0 6
def p28_28Data : Forest := fun i => decodeNode 6 17 0x328b014598d2bc695628a58e498a2163ae8086c0924c711c6883404020200a1006878283d8e1c0d0e050731c371a18ca0c06863292c0f16070b6525028280f14ca086382e28101408c7430541b1d098e040a8207e003e001e800ec006e0036001a800cc005e002e0016800ac003e001e000e8006c0 i
def p28_28States := dagTrace p28_28Mask p28_28Stock 5 p28_28Data
def p28_28MoveCert : List (DagMoveRecord 256) := []
def p28_28Moves := dagMoves p28_28MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_28Autos : DagMovesOK p28_28Mask p28_28Goal 256 p28_28Moves := dagMovesOfCheck (by decide +kernel)
def p28_28Sample : DagSample := (0x1818098341c11098481c18098602e16070342e0d060441816060342e18098442e12,15)
def p28_28Tags := dagTraceTags p28_28Mask 15 (dagTagBases p28_28Stock 0x230228c922651c50c11a0c8 0x1f4101458070051550154b8 15) 5 p28_28Data
def p28_28Check := dagCheckNode p28_28Mask p28_28Goal none (dagKnownCloses p28_28Goal p28_28Cuts) 55 p28_28States p28_28Moves p28_28Links p28_28Sample p28_28Tags
def p28_28RootAt (token : Nat) : Bool :=
  let s := rootState p28_28Stock 5 token
  !dagAllowedRoot p28_28Witnesses s.2.1 || dagLocal p28_28Mask p28_28Goal none (dagKnownCloses p28_28Goal p28_28Cuts) s ||
  dagRef 55 p28_28States p28_28Moves p28_28Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_28RootAll_0 : treeBlock 0 64 p28_28RootAt = true := by decide +kernel
theorem p28_28RootAll : treeBlock 0 64 p28_28RootAt = true := p28_28RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_28NodeAll_0 : treeBlock 0 16 p28_28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_28NodeAll_16 : treeBlock 16 16 p28_28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_28NodeAll_32 : treeBlock 32 16 p28_28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_28NodeAll_48 : treeBlock 48 7 p28_28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_28NodeAll_m1_0 : treeBlock 0 32 p28_28Check = true := @treeBlock_merge 0 16 16 p28_28Check p28_28NodeAll_0 p28_28NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_28NodeAll_m1_32 : treeBlock 32 23 p28_28Check = true := @treeBlock_merge 32 16 7 p28_28Check p28_28NodeAll_32 p28_28NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_28NodeAll_m2_0 : treeBlock 0 55 p28_28Check = true := @treeBlock_merge 0 32 23 p28_28Check p28_28NodeAll_m1_0 p28_28NodeAll_m1_32
theorem p28_28NodeAll : treeBlock 0 55 p28_28Check = true := p28_28NodeAll_m2_0
theorem p28_28Roots : dagCheckRoots p28_28Mask p28_28Goal none (dagKnownCloses p28_28Goal p28_28Cuts) p28_28Witnesses (dagRef 55 p28_28States p28_28Moves p28_28Links 0) p28_28Stock 5 = true := p28_28RootAll
theorem p28_28Known : Known p28_28Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p24_24Lower) p20_12Lower) p24_28Lower) p20_28Lower) p28_24Lower) p28_12Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_28Lower : Lower p28_28Mask p28_28Stock p28_28Goal 6 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p13_28Mask : Word := 0xe701c
abbrev p13_28Goal : Word := targetWord &&& p13_28Mask
def p13_28Stock := projectDAGStock p13_28Mask sBase [0, 2, 3, 7, 8, 9]
def p13_28Fact : Bound := (p13_28Mask,p13_28Stock,4,p13_28Goal)
def p13_28Witnesses := unpackWitnesses p13_28Stock []
def p13_28Cuts : List Bound := []
def p13_28Links : DagLinks := dagLookupLinks 0x119 0x1e1e 3 1 5 2 0 2
def p13_28Data : Forest := fun i => decodeNode 1 6 0xe7c i
def p13_28States := dagTrace p13_28Mask p13_28Stock 3 p13_28Data
def p13_28MoveCert : List (DagMoveRecord 256) := []
def p13_28Moves := dagMoves p13_28MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_28Autos : DagMovesOK p13_28Mask p13_28Goal 256 p13_28Moves := dagMovesOfCheck (by decide +kernel)
def p13_28Sample : DagSample := (0x261206044061209844180d,5)
def p13_28Tags := dagTraceTags p13_28Mask 5 (dagTagBases p13_28Stock 0x1557820 0x2444c924 5) 3 p13_28Data
def p13_28Check := dagCheckNode p13_28Mask p13_28Goal none (dagKnownCloses p13_28Goal p13_28Cuts) 2 p13_28States p13_28Moves p13_28Links p13_28Sample p13_28Tags
def p13_28RootAt (token : Nat) : Bool :=
  let s := rootState p13_28Stock 3 token
  !dagAllowedRoot p13_28Witnesses s.2.1 || dagLocal p13_28Mask p13_28Goal none (dagKnownCloses p13_28Goal p13_28Cuts) s ||
  dagRef 2 p13_28States p13_28Moves p13_28Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_28RootAll_0 : treeBlock 0 64 p13_28RootAt = true := by decide +kernel
theorem p13_28RootAll : treeBlock 0 64 p13_28RootAt = true := p13_28RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_28NodeAll_0 : treeBlock 0 2 p13_28Check = true := by decide +kernel
theorem p13_28NodeAll : treeBlock 0 2 p13_28Check = true := p13_28NodeAll_0
theorem p13_28Roots : dagCheckRoots p13_28Mask p13_28Goal none (dagKnownCloses p13_28Goal p13_28Cuts) p13_28Witnesses (dagRef 2 p13_28States p13_28Moves p13_28Links 0) p13_28Stock 3 = true := p13_28RootAll
theorem p13_28Known : Known p13_28Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_28Lower : Lower p13_28Mask p13_28Stock p13_28Goal 4 := by
  apply lowerDag _ _ _ _ p13_28Autos _ _ _ p13_28Known _ p13_28Roots p13_28NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p29_28Mask : Word := 0x1ce701c
abbrev p29_28Goal : Word := targetWord &&& p29_28Mask
def p29_28Stock := projectDAGStock p29_28Mask sBase [0, 2, 3, 4, 7, 8, 9]
def p29_28Fact : Bound := (p29_28Mask,p29_28Stock,7,p29_28Goal)
def p29_28Witnesses := unpackWitnesses p29_28Stock []
def p29_28Cuts : List Bound := [p25_28Fact, p28_28Fact, p24_28Fact, p20_28Fact, p13_28Fact]
def p29_28Links : DagLinks := dagLookupLinks 0xb50b50b50b50b50b50b50b50b50b32b30b30b30b30b30b30b30b30b30b30b30b30b30b30b21af3ad2ac1a93a63a51a23a20a20a029e29d19c19c09c09939639519509509329219118f28e18d18b28b08b08b08b08b08b08b08b08b08b08b08b08928818628518508418408408408137e37597326f46a56826355f45a55645605515415315125014f14874714614604604514504504324214203f33e13e03e03e03c23c03b13a13a034634028c1bd10b04c004 0x7531ce8039c807338146801ccc021cc07b88097201cd8c4d84c77380ee1628c0651c40a3681468028ce03990043500f70012dec698ccc370146d634d864d84c7b3808e0628c2651ac0a3531a6931dd003ba64d3449a67328cc051958d3199a64634c6061800a3080e62634c205180073049a60620be669780d2500e543349c069240a19b14dd32ab86536cca2d01559028b003d20072280957634a00815a502301a4401c84021558daa31ad3634960554804a8b1a500409ec6d398d66b1a3432a88022ca502631a3434096081298aa4b14c86288e66b180d62b1a4434086661081020814400347e068ec0d1c008390287e068de4b1f3153d62078628ec0a5d0093900870050dc0d1b01a379346c068c64d1aca03203468038c40d19c963001c5e050b40719496b192c60c54bd881718a2d0081f282b18d95b1aaa63452684a0d0539a0260424a080900a91814220121b8705e4d85c9a9892c42c6a818a8fb101e3363a65270c50d81b1a03432024330e0c49b0e9352f25859880a99b1432926628480d88815100121f8723b0e06c9b0c93517258298d84b14886200e628180a8281404012060fc081b8082f0003e 12 4 12 7 0 5
def p29_28Data : Forest := fun i => decodeNode 7 19 0xc73680e6d01eb80396c0a2c80954634a6051498d289934e0289ac69324d2449a473288c051198d22b1a4303086c68d40a1a310313345a068b4ca95994ab32856054ac0a1580f2b63455280a58d9431aa863450024a18d13820276364cc6a998d1331a250404ac54918a52314243354806a918d119a023330460808c0a1081a2003438c546d880d98a1b029360246c020d8141a934260684e500800e1092c1725a1a4b03315066200c62818020331b0463508c6810d0821a084340080841010020150402808024118d41b15036200666c0cca4198a03036060680c0481c9b0292c04c4008cd81194823140406c080a8100902c3903870064d80c9a8192c02c6c058a40b100131402054040a008090107e000dc00178001f00 i
def p29_28States := dagTrace p29_28Mask p29_28Stock 6 p29_28Data
def p29_28MoveCert : List (DagMoveRecord 256) := []
def p29_28Moves := dagMoves p29_28MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_28Autos : DagMovesOK p29_28Mask p29_28Goal 256 p29_28Moves := dagMovesOfCheck (by decide +kernel)
def p29_28Sample : DagSample := (0x60582e0d0b8481c0d070440818010442618018342612070602e16060440416018482e18060342611,18)
def p29_28Tags := dagTraceTags p29_28Mask 18 (dagTagBases p29_28Stock 0x148470c2a287185350a929508080000 0x7581609320832601100501982881a18 18) 6 p29_28Data
def p29_28Check := dagCheckNode p29_28Mask p29_28Goal none (dagKnownCloses p29_28Goal p29_28Cuts) 118 p29_28States p29_28Moves p29_28Links p29_28Sample p29_28Tags
def p29_28RootAt (token : Nat) : Bool :=
  let s := rootState p29_28Stock 6 token
  !dagAllowedRoot p29_28Witnesses s.2.1 || dagLocal p29_28Mask p29_28Goal none (dagKnownCloses p29_28Goal p29_28Cuts) s ||
  dagRef 118 p29_28States p29_28Moves p29_28Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_28RootAll_0 : treeBlock 0 64 p29_28RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_28RootAll_64 : treeBlock 64 64 p29_28RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_28RootAll_m1_0 : treeBlock 0 128 p29_28RootAt = true := @treeBlock_merge 0 64 64 p29_28RootAt p29_28RootAll_0 p29_28RootAll_64
theorem p29_28RootAll : treeBlock 0 128 p29_28RootAt = true := p29_28RootAll_m1_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_28NodeAll_0 : treeBlock 0 16 p29_28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_28NodeAll_16 : treeBlock 16 16 p29_28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_28NodeAll_32 : treeBlock 32 16 p29_28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_28NodeAll_48 : treeBlock 48 16 p29_28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_28NodeAll_64 : treeBlock 64 16 p29_28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_28NodeAll_80 : treeBlock 80 16 p29_28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_28NodeAll_96 : treeBlock 96 16 p29_28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_28NodeAll_112 : treeBlock 112 6 p29_28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_28NodeAll_m1_0 : treeBlock 0 32 p29_28Check = true := @treeBlock_merge 0 16 16 p29_28Check p29_28NodeAll_0 p29_28NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_28NodeAll_m1_32 : treeBlock 32 32 p29_28Check = true := @treeBlock_merge 32 16 16 p29_28Check p29_28NodeAll_32 p29_28NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_28NodeAll_m1_64 : treeBlock 64 32 p29_28Check = true := @treeBlock_merge 64 16 16 p29_28Check p29_28NodeAll_64 p29_28NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_28NodeAll_m1_96 : treeBlock 96 22 p29_28Check = true := @treeBlock_merge 96 16 6 p29_28Check p29_28NodeAll_96 p29_28NodeAll_112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_28NodeAll_m2_0 : treeBlock 0 64 p29_28Check = true := @treeBlock_merge 0 32 32 p29_28Check p29_28NodeAll_m1_0 p29_28NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_28NodeAll_m2_64 : treeBlock 64 54 p29_28Check = true := @treeBlock_merge 64 32 22 p29_28Check p29_28NodeAll_m1_64 p29_28NodeAll_m1_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_28NodeAll_m3_0 : treeBlock 0 118 p29_28Check = true := @treeBlock_merge 0 64 54 p29_28Check p29_28NodeAll_m2_0 p29_28NodeAll_m2_64
theorem p29_28NodeAll : treeBlock 0 118 p29_28Check = true := p29_28NodeAll_m3_0
theorem p29_28Roots : dagCheckRoots p29_28Mask p29_28Goal none (dagKnownCloses p29_28Goal p29_28Cuts) p29_28Witnesses (dagRef 118 p29_28States p29_28Moves p29_28Links 0) p29_28Stock 6 = true := p29_28RootAll
theorem p29_28Known : Known p29_28Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p13_28Lower) p20_28Lower) p24_28Lower) p28_28Lower) p25_28Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_28Lower : Lower p29_28Mask p29_28Stock p29_28Goal 7 := by
  apply lowerDag _ _ _ _ p29_28Autos _ _ _ p29_28Known _ p29_28Roots p29_28NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p29_28Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p6_12Mask : Word := 0x3180
abbrev p6_12Goal : Word := targetWord &&& p6_12Mask
def p6_12Stock := projectDAGStock p6_12Mask sBase [1, 2, 7, 8]
def p6_12Fact : Bound := (p6_12Mask,p6_12Stock,3,p6_12Goal)
def p6_12Witnesses := unpackWitnesses p6_12Stock []
def p6_12Cuts : List Bound := []
def p6_12Links : DagLinks := dagLookupLinks 0x20820804 0x74a4b05 6 3 4 3 0 4
def p6_12Data : Forest := fun i => decodeNode 1 5 0xa498a i
def p6_12States := dagTrace p6_12Mask p6_12Stock 2 p6_12Data
def p6_12MoveCert : List (DagMoveRecord 256) := []
def p6_12Moves := dagMoves p6_12MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6_12Autos : DagMovesOK p6_12Mask p6_12Goal 256 p6_12Moves := dagMovesOfCheck (by decide +kernel)
def p6_12Sample : DagSample := (0x60341007,2)
def p6_12Tags := dagTraceTags p6_12Mask 2 (dagTagBases p6_12Stock 0x99 0x69 2) 2 p6_12Data
def p6_12Check := dagCheckNode p6_12Mask p6_12Goal none (dagKnownCloses p6_12Goal p6_12Cuts) 4 p6_12States p6_12Moves p6_12Links p6_12Sample p6_12Tags
def p6_12RootAt (token : Nat) : Bool :=
  let s := rootState p6_12Stock 2 token
  !dagAllowedRoot p6_12Witnesses s.2.1 || dagLocal p6_12Mask p6_12Goal none (dagKnownCloses p6_12Goal p6_12Cuts) s ||
  dagRef 4 p6_12States p6_12Moves p6_12Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6_12RootAll_0 : treeBlock 0 16 p6_12RootAt = true := by decide +kernel
theorem p6_12RootAll : treeBlock 0 16 p6_12RootAt = true := p6_12RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6_12NodeAll_0 : treeBlock 0 4 p6_12Check = true := by decide +kernel
theorem p6_12NodeAll : treeBlock 0 4 p6_12Check = true := p6_12NodeAll_0
theorem p6_12Roots : dagCheckRoots p6_12Mask p6_12Goal none (dagKnownCloses p6_12Goal p6_12Cuts) p6_12Witnesses (dagRef 4 p6_12States p6_12Moves p6_12Links 0) p6_12Stock 2 = true := p6_12RootAll
theorem p6_12Known : Known p6_12Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6_12Lower : Lower p6_12Mask p6_12Stock p6_12Goal 3 := by
  apply lowerDag _ _ _ _ p6_12Autos _ _ _ p6_12Known _ p6_12Roots p6_12NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p22_12Mask : Word := 0xc03180
abbrev p22_12Goal : Word := targetWord &&& p22_12Mask
def p22_12Stock := projectDAGStock p22_12Mask sBase [1, 2, 4, 7, 8]
def p22_12Fact : Bound := (p22_12Mask,p22_12Stock,4,p22_12Goal)
def p22_12Witnesses := unpackWitnesses p22_12Stock []
def p22_12Cuts : List Bound := [p6_12Fact, p20_12Fact]
def p22_12Links : DagLinks := dagLookupLinks 0xccc3 0x16990a 4 2 5 2 0 3
def p22_12Data : Forest := fun i => decodeNode 1 6 0x34914 i
def p22_12States := dagTrace p22_12Mask p22_12Stock 3 p22_12Data
def p22_12MoveCert : List (DagMoveRecord 256) := []
def p22_12Moves := dagMoves p22_12MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_12Autos : DagMovesOK p22_12Mask p22_12Goal 256 p22_12Moves := dagMovesOfCheck (by decide +kernel)
def p22_12Sample : DagSample := (0x60341007040341807,4)
def p22_12Tags := dagTraceTags p22_12Mask 4 (dagTagBases p22_12Stock 0xa50a5 0x69096 4) 3 p22_12Data
def p22_12Check := dagCheckNode p22_12Mask p22_12Goal none (dagKnownCloses p22_12Goal p22_12Cuts) 3 p22_12States p22_12Moves p22_12Links p22_12Sample p22_12Tags
def p22_12RootAt (token : Nat) : Bool :=
  let s := rootState p22_12Stock 3 token
  !dagAllowedRoot p22_12Witnesses s.2.1 || dagLocal p22_12Mask p22_12Goal none (dagKnownCloses p22_12Goal p22_12Cuts) s ||
  dagRef 3 p22_12States p22_12Moves p22_12Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_12RootAll_0 : treeBlock 0 32 p22_12RootAt = true := by decide +kernel
theorem p22_12RootAll : treeBlock 0 32 p22_12RootAt = true := p22_12RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_12NodeAll_0 : treeBlock 0 3 p22_12Check = true := by decide +kernel
theorem p22_12NodeAll : treeBlock 0 3 p22_12Check = true := p22_12NodeAll_0
theorem p22_12Roots : dagCheckRoots p22_12Mask p22_12Goal none (dagKnownCloses p22_12Goal p22_12Cuts) p22_12Witnesses (dagRef 3 p22_12States p22_12Moves p22_12Links 0) p22_12Stock 3 = true := p22_12RootAll
theorem p22_12Known : Known p22_12Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p20_12Lower) p6_12Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_12Lower : Lower p22_12Mask p22_12Stock p22_12Goal 4 := by
  apply lowerDag _ _ _ _ p22_12Autos _ _ _ p22_12Known _ p22_12Roots p22_12NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p22_12Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p22_28Mask : Word := 0x1c07380
abbrev p22_28Goal : Word := targetWord &&& p22_28Mask
def p22_28Stock := projectDAGStock p22_28Mask sBase [1, 2, 4, 7, 8, 9]
def p22_28Fact : Bound := (p22_28Mask,p22_28Stock,6,p22_28Goal)
def p22_28Witnesses := unpackWitnesses p22_28Stock []
def p22_28Cuts : List Bound := [p22_12Fact, p20_28Fact, p6_12Fact, p20_24Fact]
def p22_28Links : DagLinks := dagLookupLinks 0xa20a20a20a20a20a20a20a20a20a20a20a20a20a209e29c19a19629419219019008e18e08e08e08e08e08c18c08a18a08a08a08818808808618418218208208208207c37c07a17817617607417406866236015c25825045004c24a14624414403e32c9282204010 0x4332882639098d2001a416287e051000c1f8143e01c7a650f0071d98f3831c74050e80a1c3143962070628dc021b808370106c050d8045ab1a3434066660c8ca18820300345e650b8c71681a2c03456050a80714b1a2833436c529cc793014a5028486528c079101a1c6294263c800a0fb141e3283a068724b0db101a32a3263c60c74b98e103142c03a50020a98e940122663a480a88814100121e07e380f8681e8c03b1606e280d8481a880330e05e180b828168402b0603e08078080e8001b 12 5 12 7 0 6
def p22_28Data : Forest := fun i => decodeNode 6 18 0x328d98d35628cc0c32028c40730328b8072831e980a1e62060c51801054045263440d01033040ca10040400d103283cc70f0343c0d0e02834070d63430cd0c31e2c0a4b0282cca4901e240d0831e1c0a0662810ca04034124b036200cca8331e0cc74331c0c074331d08048231d040a8102804048103f000f8003d000ec0037000d80035000cc002f000b8002d000ac001f00078001d0006c0 i
def p22_28States := dagTrace p22_28Mask p22_28Stock 5 p22_28Data
def p22_28MoveCert : List (DagMoveRecord 256) := []
def p22_28Moves := dagMoves p22_28MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_28Autos : DagMovesOK p22_28Mask p22_28Goal 256 p22_28Moves := dagMovesOfCheck (by decide +kernel)
def p22_28Sample : DagSample := (0x181804060120d0b81c1c07060341c180401c100d060581207070342e160b83412180b8601807,17)
def p22_28Tags := dagTraceTags p22_28Mask 17 (dagTagBases p22_28Stock 0x3080c49281968e125892503241 0xa8c8a31a84408806a3942c344 17) 5 p22_28Data
def p22_28Check := dagCheckNode p22_28Mask p22_28Goal none (dagKnownCloses p22_28Goal p22_28Cuts) 68 p22_28States p22_28Moves p22_28Links p22_28Sample p22_28Tags
def p22_28RootAt (token : Nat) : Bool :=
  let s := rootState p22_28Stock 5 token
  !dagAllowedRoot p22_28Witnesses s.2.1 || dagLocal p22_28Mask p22_28Goal none (dagKnownCloses p22_28Goal p22_28Cuts) s ||
  dagRef 68 p22_28States p22_28Moves p22_28Links 0 token s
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
theorem p22_28NodeAll_64 : treeBlock 64 4 p22_28Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_28NodeAll_m1_0 : treeBlock 0 32 p22_28Check = true := @treeBlock_merge 0 16 16 p22_28Check p22_28NodeAll_0 p22_28NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_28NodeAll_m1_32 : treeBlock 32 32 p22_28Check = true := @treeBlock_merge 32 16 16 p22_28Check p22_28NodeAll_32 p22_28NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_28NodeAll_m2_0 : treeBlock 0 64 p22_28Check = true := @treeBlock_merge 0 32 32 p22_28Check p22_28NodeAll_m1_0 p22_28NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_28NodeAll_m3_0 : treeBlock 0 68 p22_28Check = true := @treeBlock_merge 0 64 4 p22_28Check p22_28NodeAll_m2_0 p22_28NodeAll_64
theorem p22_28NodeAll : treeBlock 0 68 p22_28Check = true := p22_28NodeAll_m3_0
theorem p22_28Roots : dagCheckRoots p22_28Mask p22_28Goal none (dagKnownCloses p22_28Goal p22_28Cuts) p22_28Witnesses (dagRef 68 p22_28States p22_28Moves p22_28Links 0) p22_28Stock 5 = true := p22_28RootAll
theorem p22_28Known : Known p22_28Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p20_24Lower) p6_12Lower) p20_28Lower) p22_12Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_28Lower : Lower p22_28Mask p22_28Stock p22_28Goal 6 := by
  apply lowerDag _ _ _ _ p22_28Autos _ _ _ p22_28Known _ p22_28Roots p22_28NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p22_28Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

def p30_28Mask : Word := 0x1ce7380
abbrev p30_28Goal : Word := targetWord &&& p30_28Mask
def p30_28Stock := projectDAGStock p30_28Mask sBase [1, 2, 3, 4, 7, 8, 9]
def p30_28Fact : Bound := (p30_28Mask,p30_28Stock,7,p30_28Goal)
def p30_28Witnesses := unpackWitnesses p30_28Stock []
def p30_28Cuts : List Bound := [p22_28Fact, p28_28Fact]
def p30_28Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p30_28Data : Forest := fun _ => (0,0)
def p30_28States := dagTrace p30_28Mask p30_28Stock 6 p30_28Data
def p30_28MoveCert : List (DagMoveRecord 256) := []
def p30_28Moves := dagMoves p30_28MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_28Autos : DagMovesOK p30_28Mask p30_28Goal 256 p30_28Moves := dagMovesOfCheck (by decide +kernel)
def p30_28Sample : DagSample := (0,0)
def p30_28Tags : Nat → List DagSignals := fun _ => []
def p30_28Check := dagCheckNode p30_28Mask p30_28Goal none (dagKnownCloses p30_28Goal p30_28Cuts) 0 p30_28States p30_28Moves p30_28Links p30_28Sample p30_28Tags
def p30_28RootAt (token : Nat) : Bool :=
  let s := rootState p30_28Stock 6 token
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
theorem p30_28Roots : dagCheckRoots p30_28Mask p30_28Goal none (dagKnownCloses p30_28Goal p30_28Cuts) p30_28Witnesses (dagRef 0 p30_28States p30_28Moves p30_28Links 0) p30_28Stock 6 = true := p30_28RootAll
theorem p30_28Known : Known p30_28Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p28_28Lower) p22_28Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_28Lower : Lower p30_28Mask p30_28Stock p30_28Goal 7 := by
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
    rcases h with rfl | rfl <;> decide +kernel

def p31_28Mask : Word := 0x1ce739c
abbrev p31_28Goal : Word := targetWord &&& p31_28Mask
def p31_28Stock := projectDAGStock p31_28Mask sBase [0, 1, 2, 3, 4, 7, 8, 9]
def p31_28Fact : Bound := (p31_28Mask,p31_28Stock,8,p31_28Goal)
def p31_28Witnesses := unpackWitnesses p31_28Stock []
def p31_28Cuts : List Bound := [p29_28Fact, p30_28Fact]
def p31_28Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p31_28Data : Forest := fun _ => (0,0)
def p31_28States := dagTrace p31_28Mask p31_28Stock 7 p31_28Data
def p31_28MoveCert : List (DagMoveRecord 256) := []
def p31_28Moves := dagMoves p31_28MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_28Autos : DagMovesOK p31_28Mask p31_28Goal 256 p31_28Moves := dagMovesOfCheck (by decide +kernel)
def p31_28Sample : DagSample := (0,0)
def p31_28Tags : Nat → List DagSignals := fun _ => []
def p31_28Check := dagCheckNode p31_28Mask p31_28Goal none (dagKnownCloses p31_28Goal p31_28Cuts) 0 p31_28States p31_28Moves p31_28Links p31_28Sample p31_28Tags
def p31_28RootAt (token : Nat) : Bool :=
  let s := rootState p31_28Stock 7 token
  !dagAllowedRoot p31_28Witnesses s.2.1 || dagLocal p31_28Mask p31_28Goal none (dagKnownCloses p31_28Goal p31_28Cuts) s ||
  dagRef 0 p31_28States p31_28Moves p31_28Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_28RootAll_0 : treeBlock 0 64 p31_28RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_28RootAll_64 : treeBlock 64 64 p31_28RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_28RootAll_128 : treeBlock 128 64 p31_28RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_28RootAll_192 : treeBlock 192 64 p31_28RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_28RootAll_m1_0 : treeBlock 0 128 p31_28RootAt = true := @treeBlock_merge 0 64 64 p31_28RootAt p31_28RootAll_0 p31_28RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_28RootAll_m1_128 : treeBlock 128 128 p31_28RootAt = true := @treeBlock_merge 128 64 64 p31_28RootAt p31_28RootAll_128 p31_28RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_28RootAll_m2_0 : treeBlock 0 256 p31_28RootAt = true := @treeBlock_merge 0 128 128 p31_28RootAt p31_28RootAll_m1_0 p31_28RootAll_m1_128
theorem p31_28RootAll : treeBlock 0 256 p31_28RootAt = true := p31_28RootAll_m2_0
theorem p31_28NodeAll : treeBlock 0 0 p31_28Check = true := rfl
theorem p31_28Roots : dagCheckRoots p31_28Mask p31_28Goal none (dagKnownCloses p31_28Goal p31_28Cuts) p31_28Witnesses (dagRef 0 p31_28States p31_28Moves p31_28Links 0) p31_28Stock 7 = true := p31_28RootAll
theorem p31_28Known : Known p31_28Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p30_28Lower) p29_28Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_28Lower : Lower p31_28Mask p31_28Stock p31_28Goal 8 := by
  apply lowerDag _ _ _ _ p31_28Autos _ _ _ p31_28Known _ p31_28Roots p31_28NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p31_28Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p20_25Mask : Word := 0x1906400
abbrev p20_25Goal : Word := targetWord &&& p20_25Mask
def p20_25Stock := projectDAGStock p20_25Mask sBase [2, 4, 5, 8, 9]
def p20_25Fact : Bound := (p20_25Mask,p20_25Stock,4,p20_25Goal)
def p20_25Witnesses := unpackWitnesses p20_25Stock []
def p20_25Cuts : List Bound := [p20_24Fact]
def p20_25Links : DagLinks := dagLookupLinks 0x882 0x1d19 4 2 5 2 0 3
def p20_25Data : Forest := fun i => decodeNode 1 6 0xd32 i
def p20_25States := dagTrace p20_25Mask p20_25Stock 3 p20_25Data
def p20_25MoveCert : List (DagMoveRecord 256) := []
def p20_25Moves := dagMoves p20_25MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_25Autos : DagMovesOK p20_25Mask p20_25Goal 256 p20_25Moves := dagMovesOfCheck (by decide +kernel)
def p20_25Sample : DagSample := (0x70341c180b8341c0a,4)
def p20_25Tags := dagTraceTags p20_25Mask 4 (dagTagBases p20_25Stock 0x4a14b 0xd202d 4) 3 p20_25Data
def p20_25Check := dagCheckNode p20_25Mask p20_25Goal none (dagKnownCloses p20_25Goal p20_25Cuts) 2 p20_25States p20_25Moves p20_25Links p20_25Sample p20_25Tags
def p20_25RootAt (token : Nat) : Bool :=
  let s := rootState p20_25Stock 3 token
  !dagAllowedRoot p20_25Witnesses s.2.1 || dagLocal p20_25Mask p20_25Goal none (dagKnownCloses p20_25Goal p20_25Cuts) s ||
  dagRef 2 p20_25States p20_25Moves p20_25Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_25RootAll_0 : treeBlock 0 32 p20_25RootAt = true := by decide +kernel
theorem p20_25RootAll : treeBlock 0 32 p20_25RootAt = true := p20_25RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_25NodeAll_0 : treeBlock 0 2 p20_25Check = true := by decide +kernel
theorem p20_25NodeAll : treeBlock 0 2 p20_25Check = true := p20_25NodeAll_0
theorem p20_25Roots : dagCheckRoots p20_25Mask p20_25Goal none (dagKnownCloses p20_25Goal p20_25Cuts) p20_25Witnesses (dagRef 2 p20_25States p20_25Moves p20_25Links 0) p20_25Stock 3 = true := p20_25RootAll
theorem p20_25Known : Known p20_25Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p20_24Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_25Lower : Lower p20_25Mask p20_25Stock p20_25Goal 4 := by
  apply lowerDag _ _ _ _ p20_25Autos _ _ _ p20_25Known _ p20_25Roots p20_25NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p20_25Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p21_25Mask : Word := 0x1906419
abbrev p21_25Goal : Word := targetWord &&& p21_25Mask
def p21_25Stock := projectDAGStock p21_25Mask sBase [0, 2, 4, 5, 8, 9]
def p21_25Fact : Bound := (p21_25Mask,p21_25Stock,5,p21_25Goal)
def p21_25Witnesses := unpackWitnesses p21_25Stock []
def p21_25Cuts : List Bound := [p20_25Fact]
def p21_25Links : DagLinks := dagLookupLinks 0x4080e58a24081004 0x7071b285ca103430f883610b801e 7 3 10 4 0 4
def p21_25Data : Forest := fun i => decodeNode 3 13 0x7365172881a40f806c02e00f0 i
def p21_25States := dagTrace p21_25Mask p21_25Stock 4 p21_25Data
def p21_25MoveCert : List (DagMoveRecord 256) := []
def p21_25Moves := dagMoves p21_25MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_25Autos : DagMovesOK p21_25Mask p21_25Goal 256 p21_25Moves := dagMovesOfCheck (by decide +kernel)
def p21_25Sample : DagSample := (0x8180183400140b834000a070282e180b8501c0d,9)
def p21_25Tags := dagTraceTags p21_25Mask 9 (dagTagBases p21_25Stock 0x208a12d5197200 0x212a62809813d0 9) 4 p21_25Data
def p21_25Check := dagCheckNode p21_25Mask p21_25Goal none (dagKnownCloses p21_25Goal p21_25Cuts) 8 p21_25States p21_25Moves p21_25Links p21_25Sample p21_25Tags
def p21_25RootAt (token : Nat) : Bool :=
  let s := rootState p21_25Stock 4 token
  !dagAllowedRoot p21_25Witnesses s.2.1 || dagLocal p21_25Mask p21_25Goal none (dagKnownCloses p21_25Goal p21_25Cuts) s ||
  dagRef 8 p21_25States p21_25Moves p21_25Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_25RootAll_0 : treeBlock 0 64 p21_25RootAt = true := by decide +kernel
theorem p21_25RootAll : treeBlock 0 64 p21_25RootAt = true := p21_25RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_25NodeAll_0 : treeBlock 0 8 p21_25Check = true := by decide +kernel
theorem p21_25NodeAll : treeBlock 0 8 p21_25Check = true := p21_25NodeAll_0
theorem p21_25Roots : dagCheckRoots p21_25Mask p21_25Goal none (dagKnownCloses p21_25Goal p21_25Cuts) p21_25Witnesses (dagRef 8 p21_25States p21_25Moves p21_25Links 0) p21_25Stock 4 = true := p21_25RootAll
theorem p21_25Known : Known p21_25Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p20_25Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_25Lower : Lower p21_25Mask p21_25Stock p21_25Goal 5 := by
  apply lowerDag _ _ _ _ p21_25Autos _ _ _ p21_25Known _ p21_25Roots p21_25NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p21_25Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p23_25Mask : Word := 0x1906739
abbrev p23_25Goal : Word := targetWord &&& p23_25Mask
def p23_25Stock := projectDAGStock p23_25Mask sBase [0, 1, 2, 4, 5, 8, 9]
def p23_25Fact : Bound := (p23_25Mask,p23_25Stock,6,p23_25Goal)
def p23_25Witnesses := unpackWitnesses p23_25Stock []
def p23_25Cuts : List Bound := [p21_25Fact]
def p23_25Links : DagLinks := dagLookupLinks 0xd34d34c6da65796383 0x5028a051207271440347050cca141a2628306841b442e803d 6 2 11 4 0 3
def p23_25Data : Forest := fun i => decodeNode 3 14 0x146c5101a3050d942068b14106843680ba01e8 i
def p23_25States := dagTrace p23_25Mask p23_25Stock 5 p23_25Data
def p23_25MoveCert : List (DagMoveRecord 256) := []
def p23_25Moves := dagMoves p23_25MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_25Autos : DagMovesOK p23_25Mask p23_25Goal 256 p23_25Moves := dagMovesOfCheck (by decide +kernel)
def p23_25Sample : DagSample := (0x50000a070342e0d048602e140b860100d070280005,10)
def p23_25Tags := dagTraceTags p23_25Mask 10 (dagTagBases p23_25Stock 0x28313138e1c600400 0xa2173011608209301 10) 5 p23_25Data
def p23_25Check := dagCheckNode p23_25Mask p23_25Goal none (dagKnownCloses p23_25Goal p23_25Cuts) 11 p23_25States p23_25Moves p23_25Links p23_25Sample p23_25Tags
def p23_25RootAt (token : Nat) : Bool :=
  let s := rootState p23_25Stock 5 token
  !dagAllowedRoot p23_25Witnesses s.2.1 || dagLocal p23_25Mask p23_25Goal none (dagKnownCloses p23_25Goal p23_25Cuts) s ||
  dagRef 11 p23_25States p23_25Moves p23_25Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_25RootAll_0 : treeBlock 0 64 p23_25RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_25RootAll_64 : treeBlock 64 64 p23_25RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_25RootAll_m1_0 : treeBlock 0 128 p23_25RootAt = true := @treeBlock_merge 0 64 64 p23_25RootAt p23_25RootAll_0 p23_25RootAll_64
theorem p23_25RootAll : treeBlock 0 128 p23_25RootAt = true := p23_25RootAll_m1_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_25NodeAll_0 : treeBlock 0 11 p23_25Check = true := by decide +kernel
theorem p23_25NodeAll : treeBlock 0 11 p23_25Check = true := p23_25NodeAll_0
theorem p23_25Roots : dagCheckRoots p23_25Mask p23_25Goal none (dagKnownCloses p23_25Goal p23_25Cuts) p23_25Witnesses (dagRef 11 p23_25States p23_25Moves p23_25Links 0) p23_25Stock 5 = true := p23_25RootAll
theorem p23_25Known : Known p23_25Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p21_25Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_25Lower : Lower p23_25Mask p23_25Stock p23_25Goal 6 := by
  apply lowerDag _ _ _ _ p23_25Autos _ _ _ p23_25Known _ p23_25Roots p23_25NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p23_25Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p6_13Mask : Word := 0x35a0
abbrev p6_13Goal : Word := targetWord &&& p6_13Mask
def p6_13Stock := projectDAGStock p6_13Mask sBase [1, 2, 5, 7, 8]
def p6_13Fact : Bound := (p6_13Mask,p6_13Stock,4,p6_13Goal)
def p6_13Witnesses := unpackWitnesses p6_13Stock []
def p6_13Cuts : List Bound := [p6_12Fact]
def p6_13Links : DagLinks := dagLookupLinks 0x882 0x1d19 4 2 5 2 0 3
def p6_13Data : Forest := fun i => decodeNode 1 6 0xd32 i
def p6_13States := dagTrace p6_13Mask p6_13Stock 3 p6_13Data
def p6_13MoveCert : List (DagMoveRecord 256) := []
def p6_13Moves := dagMoves p6_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6_13Autos : DagMovesOK p6_13Mask p6_13Goal 256 p6_13Moves := dagMovesOfCheck (by decide +kernel)
def p6_13Sample : DagSample := (0x401c100d0601c1005,4)
def p6_13Tags := dagTraceTags p6_13Mask 4 (dagTagBases p6_13Stock 0x4a14b 0xd202d 4) 3 p6_13Data
def p6_13Check := dagCheckNode p6_13Mask p6_13Goal none (dagKnownCloses p6_13Goal p6_13Cuts) 2 p6_13States p6_13Moves p6_13Links p6_13Sample p6_13Tags
def p6_13RootAt (token : Nat) : Bool :=
  let s := rootState p6_13Stock 3 token
  !dagAllowedRoot p6_13Witnesses s.2.1 || dagLocal p6_13Mask p6_13Goal none (dagKnownCloses p6_13Goal p6_13Cuts) s ||
  dagRef 2 p6_13States p6_13Moves p6_13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6_13RootAll_0 : treeBlock 0 32 p6_13RootAt = true := by decide +kernel
theorem p6_13RootAll : treeBlock 0 32 p6_13RootAt = true := p6_13RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6_13NodeAll_0 : treeBlock 0 2 p6_13Check = true := by decide +kernel
theorem p6_13NodeAll : treeBlock 0 2 p6_13Check = true := p6_13NodeAll_0
theorem p6_13Roots : dagCheckRoots p6_13Mask p6_13Goal none (dagKnownCloses p6_13Goal p6_13Cuts) p6_13Witnesses (dagRef 2 p6_13States p6_13Moves p6_13Links 0) p6_13Stock 3 = true := p6_13RootAll
theorem p6_13Known : Known p6_13Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p6_12Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6_13Lower : Lower p6_13Mask p6_13Stock p6_13Goal 4 := by
  apply lowerDag _ _ _ _ p6_13Autos _ _ _ p6_13Known _ p6_13Roots p6_13NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p6_13Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p7_13Mask : Word := 0x35ad
abbrev p7_13Goal : Word := targetWord &&& p7_13Mask
def p7_13Stock := projectDAGStock p7_13Mask sBase [0, 1, 2, 5, 7, 8]
def p7_13Fact : Bound := (p7_13Mask,p7_13Stock,5,p7_13Goal)
def p7_13Witnesses := unpackWitnesses p7_13Stock []
def p7_13Cuts : List Bound := [p6_13Fact]
def p7_13Links : DagLinks := dagLookupLinks 0x4080e58a24081004 0x7071b285ca103430f883610b801e 7 3 10 4 0 4
def p7_13Data : Forest := fun i => decodeNode 3 13 0x7365172881a40f806c02e00f0 i
def p7_13States := dagTrace p7_13Mask p7_13Stock 4 p7_13Data
def p7_13MoveCert : List (DagMoveRecord 256) := []
def p7_13Moves := dagMoves p7_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_13Autos : DagMovesOK p7_13Mask p7_13Goal 256 p7_13Moves := dagMovesOfCheck (by decide +kernel)
def p7_13Sample : DagSample := (0x60d0101c000a0601c000504014180d060281007,9)
def p7_13Tags := dagTraceTags p7_13Mask 9 (dagTagBases p7_13Stock 0x208a12d5197200 0x212a62809813d0 9) 4 p7_13Data
def p7_13Check := dagCheckNode p7_13Mask p7_13Goal none (dagKnownCloses p7_13Goal p7_13Cuts) 8 p7_13States p7_13Moves p7_13Links p7_13Sample p7_13Tags
def p7_13RootAt (token : Nat) : Bool :=
  let s := rootState p7_13Stock 4 token
  !dagAllowedRoot p7_13Witnesses s.2.1 || dagLocal p7_13Mask p7_13Goal none (dagKnownCloses p7_13Goal p7_13Cuts) s ||
  dagRef 8 p7_13States p7_13Moves p7_13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_13RootAll_0 : treeBlock 0 64 p7_13RootAt = true := by decide +kernel
theorem p7_13RootAll : treeBlock 0 64 p7_13RootAt = true := p7_13RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_13NodeAll_0 : treeBlock 0 8 p7_13Check = true := by decide +kernel
theorem p7_13NodeAll : treeBlock 0 8 p7_13Check = true := p7_13NodeAll_0
theorem p7_13Roots : dagCheckRoots p7_13Mask p7_13Goal none (dagKnownCloses p7_13Goal p7_13Cuts) p7_13Witnesses (dagRef 8 p7_13States p7_13Moves p7_13Links 0) p7_13Stock 4 = true := p7_13RootAll
theorem p7_13Known : Known p7_13Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p6_13Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_13Lower : Lower p7_13Mask p7_13Stock p7_13Goal 5 := by
  apply lowerDag _ _ _ _ p7_13Autos _ _ _ p7_13Known _ p7_13Roots p7_13NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p7_13Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p20_13Mask : Word := 0xd03400
abbrev p20_13Goal : Word := targetWord &&& p20_13Mask
def p20_13Stock := projectDAGStock p20_13Mask sBase [2, 4, 5, 7, 8]
def p20_13Fact : Bound := (p20_13Mask,p20_13Stock,4,p20_13Goal)
def p20_13Witnesses := unpackWitnesses p20_13Stock []
def p20_13Cuts : List Bound := [p20_12Fact]
def p20_13Links : DagLinks := dagLookupLinks 0x882 0x1d19 4 2 5 2 0 3
def p20_13Data : Forest := fun i => decodeNode 1 6 0xd32 i
def p20_13States := dagTrace p20_13Mask p20_13Stock 3 p20_13Data
def p20_13MoveCert : List (DagMoveRecord 256) := []
def p20_13Moves := dagMoves p20_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_13Autos : DagMovesOK p20_13Mask p20_13Goal 256 p20_13Moves := dagMovesOfCheck (by decide +kernel)
def p20_13Sample : DagSample := (0x603418160b834180a,4)
def p20_13Tags := dagTraceTags p20_13Mask 4 (dagTagBases p20_13Stock 0xa414b 0x2d02d 4) 3 p20_13Data
def p20_13Check := dagCheckNode p20_13Mask p20_13Goal none (dagKnownCloses p20_13Goal p20_13Cuts) 2 p20_13States p20_13Moves p20_13Links p20_13Sample p20_13Tags
def p20_13RootAt (token : Nat) : Bool :=
  let s := rootState p20_13Stock 3 token
  !dagAllowedRoot p20_13Witnesses s.2.1 || dagLocal p20_13Mask p20_13Goal none (dagKnownCloses p20_13Goal p20_13Cuts) s ||
  dagRef 2 p20_13States p20_13Moves p20_13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_13RootAll_0 : treeBlock 0 32 p20_13RootAt = true := by decide +kernel
theorem p20_13RootAll : treeBlock 0 32 p20_13RootAt = true := p20_13RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_13NodeAll_0 : treeBlock 0 2 p20_13Check = true := by decide +kernel
theorem p20_13NodeAll : treeBlock 0 2 p20_13Check = true := p20_13NodeAll_0
theorem p20_13Roots : dagCheckRoots p20_13Mask p20_13Goal none (dagKnownCloses p20_13Goal p20_13Cuts) p20_13Witnesses (dagRef 2 p20_13States p20_13Moves p20_13Links 0) p20_13Stock 3 = true := p20_13RootAll
theorem p20_13Known : Known p20_13Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p20_12Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_13Lower : Lower p20_13Mask p20_13Stock p20_13Goal 4 := by
  apply lowerDag _ _ _ _ p20_13Autos _ _ _ p20_13Known _ p20_13Roots p20_13NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p20_13Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p22_13Mask : Word := 0xd035a0
abbrev p22_13Goal : Word := targetWord &&& p22_13Mask
def p22_13Stock := projectDAGStock p22_13Mask sBase [1, 2, 4, 5, 7, 8]
def p22_13Fact : Bound := (p22_13Mask,p22_13Stock,5,p22_13Goal)
def p22_13Witnesses := unpackWitnesses p22_13Stock []
def p22_13Cuts : List Bound := [p22_12Fact, p6_13Fact, p20_13Fact]
def p22_13Links : DagLinks := dagLookupLinks 0xcc61 0x9d4d32 4 2 6 2 0 3
def p22_13Data : Forest := fun i => decodeNode 1 7 0xecde4 i
def p22_13States := dagTrace p22_13Mask p22_13Stock 4 p22_13Data
def p22_13MoveCert : List (DagMoveRecord 256) := []
def p22_13Moves := dagMoves p22_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_13Autos : DagMovesOK p22_13Mask p22_13Goal 256 p22_13Moves := dagMovesOfCheck (by decide +kernel)
def p22_13Sample : DagSample := (0x180d0601c100d060281005,5)
def p22_13Tags := dagTraceTags p22_13Mask 5 (dagTagBases p22_13Stock 0x288182c9 0xba00345 5) 4 p22_13Data
def p22_13Check := dagCheckNode p22_13Mask p22_13Goal none (dagKnownCloses p22_13Goal p22_13Cuts) 3 p22_13States p22_13Moves p22_13Links p22_13Sample p22_13Tags
def p22_13RootAt (token : Nat) : Bool :=
  let s := rootState p22_13Stock 4 token
  !dagAllowedRoot p22_13Witnesses s.2.1 || dagLocal p22_13Mask p22_13Goal none (dagKnownCloses p22_13Goal p22_13Cuts) s ||
  dagRef 3 p22_13States p22_13Moves p22_13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_13RootAll_0 : treeBlock 0 64 p22_13RootAt = true := by decide +kernel
theorem p22_13RootAll : treeBlock 0 64 p22_13RootAt = true := p22_13RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_13NodeAll_0 : treeBlock 0 3 p22_13Check = true := by decide +kernel
theorem p22_13NodeAll : treeBlock 0 3 p22_13Check = true := p22_13NodeAll_0
theorem p22_13Roots : dagCheckRoots p22_13Mask p22_13Goal none (dagKnownCloses p22_13Goal p22_13Cuts) p22_13Witnesses (dagRef 3 p22_13States p22_13Moves p22_13Links 0) p22_13Stock 4 = true := p22_13RootAll
theorem p22_13Known : Known p22_13Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p20_13Lower) p6_13Lower) p22_12Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_13Lower : Lower p22_13Mask p22_13Stock p22_13Goal 5 := by
  apply lowerDag _ _ _ _ p22_13Autos _ _ _ p22_13Known _ p22_13Roots p22_13NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p22_13Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel

def p21_13Mask : Word := 0xd0340d
abbrev p21_13Goal : Word := targetWord &&& p21_13Mask
def p21_13Stock := projectDAGStock p21_13Mask sBase [0, 2, 4, 5, 7, 8]
def p21_13Fact : Bound := (p21_13Mask,p21_13Stock,5,p21_13Goal)
def p21_13Witnesses := unpackWitnesses p21_13Stock []
def p21_13Cuts : List Bound := [p20_13Fact]
def p21_13Links : DagLinks := dagLookupLinks 0x4080e58a24081004 0x7071b285cd102830f883610b801e 7 3 10 4 0 4
def p21_13Data : Forest := fun i => decodeNode 3 13 0x7365173481440f806c02e00f0 i
def p21_13States := dagTrace p21_13Mask p21_13Stock 4 p21_13Data
def p21_13MoveCert : List (DagMoveRecord 256) := []
def p21_13Moves := dagMoves p21_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_13Autos : DagMovesOK p21_13Mask p21_13Goal 256 p21_13Moves := dagMovesOfCheck (by decide +kernel)
def p21_13Sample : DagSample := (0x4160183400140b834000a060282e160b850180d,9)
def p21_13Tags := dagTraceTags p21_13Mask 9 (dagTagBases p21_13Stock 0x143042d5197200 0x14d092809813d0 9) 4 p21_13Data
def p21_13Check := dagCheckNode p21_13Mask p21_13Goal none (dagKnownCloses p21_13Goal p21_13Cuts) 8 p21_13States p21_13Moves p21_13Links p21_13Sample p21_13Tags
def p21_13RootAt (token : Nat) : Bool :=
  let s := rootState p21_13Stock 4 token
  !dagAllowedRoot p21_13Witnesses s.2.1 || dagLocal p21_13Mask p21_13Goal none (dagKnownCloses p21_13Goal p21_13Cuts) s ||
  dagRef 8 p21_13States p21_13Moves p21_13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_13RootAll_0 : treeBlock 0 64 p21_13RootAt = true := by decide +kernel
theorem p21_13RootAll : treeBlock 0 64 p21_13RootAt = true := p21_13RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_13NodeAll_0 : treeBlock 0 8 p21_13Check = true := by decide +kernel
theorem p21_13NodeAll : treeBlock 0 8 p21_13Check = true := p21_13NodeAll_0
theorem p21_13Roots : dagCheckRoots p21_13Mask p21_13Goal none (dagKnownCloses p21_13Goal p21_13Cuts) p21_13Witnesses (dagRef 8 p21_13States p21_13Moves p21_13Links 0) p21_13Stock 4 = true := p21_13RootAll
theorem p21_13Known : Known p21_13Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p20_13Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_13Lower : Lower p21_13Mask p21_13Stock p21_13Goal 5 := by
  apply lowerDag _ _ _ _ p21_13Autos _ _ _ p21_13Known _ p21_13Roots p21_13NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p21_13Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p23_13Mask : Word := 0xd035ad
abbrev p23_13Goal : Word := targetWord &&& p23_13Mask
def p23_13Stock := projectDAGStock p23_13Mask sBase [0, 1, 2, 4, 5, 7, 8]
def p23_13Fact : Bound := (p23_13Mask,p23_13Stock,6,p23_13Goal)
def p23_13Witnesses := unpackWitnesses p23_13Stock []
def p23_13Cuts : List Bound := [p7_13Fact, p22_13Fact, p21_13Fact]
def p23_13Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p23_13Data : Forest := fun _ => (0,0)
def p23_13States := dagTrace p23_13Mask p23_13Stock 5 p23_13Data
def p23_13MoveCert : List (DagMoveRecord 256) := []
def p23_13Moves := dagMoves p23_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_13Autos : DagMovesOK p23_13Mask p23_13Goal 256 p23_13Moves := dagMovesOfCheck (by decide +kernel)
def p23_13Sample : DagSample := (0,0)
def p23_13Tags : Nat → List DagSignals := fun _ => []
def p23_13Check := dagCheckNode p23_13Mask p23_13Goal none (dagKnownCloses p23_13Goal p23_13Cuts) 0 p23_13States p23_13Moves p23_13Links p23_13Sample p23_13Tags
def p23_13RootAt (token : Nat) : Bool :=
  let s := rootState p23_13Stock 5 token
  !dagAllowedRoot p23_13Witnesses s.2.1 || dagLocal p23_13Mask p23_13Goal none (dagKnownCloses p23_13Goal p23_13Cuts) s ||
  dagRef 0 p23_13States p23_13Moves p23_13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_13RootAll_0 : treeBlock 0 64 p23_13RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_13RootAll_64 : treeBlock 64 64 p23_13RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_13RootAll_m1_0 : treeBlock 0 128 p23_13RootAt = true := @treeBlock_merge 0 64 64 p23_13RootAt p23_13RootAll_0 p23_13RootAll_64
theorem p23_13RootAll : treeBlock 0 128 p23_13RootAt = true := p23_13RootAll_m1_0
theorem p23_13NodeAll : treeBlock 0 0 p23_13Check = true := rfl
theorem p23_13Roots : dagCheckRoots p23_13Mask p23_13Goal none (dagKnownCloses p23_13Goal p23_13Cuts) p23_13Witnesses (dagRef 0 p23_13States p23_13Moves p23_13Links 0) p23_13Stock 5 = true := p23_13RootAll
theorem p23_13Known : Known p23_13Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p21_13Lower) p22_13Lower) p7_13Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_13Lower : Lower p23_13Mask p23_13Stock p23_13Goal 6 := by
  apply lowerDag _ _ _ _ p23_13Autos _ _ _ p23_13Known _ p23_13Roots p23_13NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p23_13Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel

def p20_29Mask : Word := 0x1d07400
abbrev p20_29Goal : Word := targetWord &&& p20_29Mask
def p20_29Stock := projectDAGStock p20_29Mask sBase [2, 4, 5, 7, 8, 9]
def p20_29Fact : Bound := (p20_29Mask,p20_29Stock,5,p20_29Goal)
def p20_29Witnesses := unpackWitnesses p20_29Stock []
def p20_29Cuts : List Bound := [p20_13Fact, p20_28Fact, p20_25Fact]
def p20_29Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p20_29Data : Forest := fun _ => (0,0)
def p20_29States := dagTrace p20_29Mask p20_29Stock 4 p20_29Data
def p20_29MoveCert : List (DagMoveRecord 256) := []
def p20_29Moves := dagMoves p20_29MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_29Autos : DagMovesOK p20_29Mask p20_29Goal 256 p20_29Moves := dagMovesOfCheck (by decide +kernel)
def p20_29Sample : DagSample := (0,0)
def p20_29Tags : Nat → List DagSignals := fun _ => []
def p20_29Check := dagCheckNode p20_29Mask p20_29Goal none (dagKnownCloses p20_29Goal p20_29Cuts) 0 p20_29States p20_29Moves p20_29Links p20_29Sample p20_29Tags
def p20_29RootAt (token : Nat) : Bool :=
  let s := rootState p20_29Stock 4 token
  !dagAllowedRoot p20_29Witnesses s.2.1 || dagLocal p20_29Mask p20_29Goal none (dagKnownCloses p20_29Goal p20_29Cuts) s ||
  dagRef 0 p20_29States p20_29Moves p20_29Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_29RootAll_0 : treeBlock 0 64 p20_29RootAt = true := by decide +kernel
theorem p20_29RootAll : treeBlock 0 64 p20_29RootAt = true := p20_29RootAll_0
theorem p20_29NodeAll : treeBlock 0 0 p20_29Check = true := rfl
theorem p20_29Roots : dagCheckRoots p20_29Mask p20_29Goal none (dagKnownCloses p20_29Goal p20_29Cuts) p20_29Witnesses (dagRef 0 p20_29States p20_29Moves p20_29Links 0) p20_29Stock 4 = true := p20_29RootAll
theorem p20_29Known : Known p20_29Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p20_25Lower) p20_28Lower) p20_13Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_29Lower : Lower p20_29Mask p20_29Stock p20_29Goal 5 := by
  apply lowerDag _ _ _ _ p20_29Autos _ _ _ p20_29Known _ p20_29Roots p20_29NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p20_29Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel

def p22_29Mask : Word := 0x1d077a0
abbrev p22_29Goal : Word := targetWord &&& p22_29Mask
def p22_29Stock := projectDAGStock p22_29Mask sBase [1, 2, 4, 5, 7, 8, 9]
def p22_29Fact : Bound := (p22_29Mask,p22_29Stock,7,p22_29Goal)
def p22_29Witnesses := unpackWitnesses p22_29Stock []
def p22_29Cuts : List Bound := [p22_13Fact, p22_28Fact, p22_12Fact, p20_29Fact, p6_13Fact, p20_25Fact, p20_24Fact]
def p22_29Links : DagLinks := dagLookupLinks 0xb02c0b02c0b02c0b02c0b02c0b02c0b02c0b02c0b02b1a867398651906318c230885d5705a26819160580589242648111004 0x98ca2431c958d246288c0a23028898a21628818a1f3287a4b1d62a70c75b31468045a628640d1801c5c071601c5d881601d5590146284ccd12028464d5092c3d8d4e62034ca8c31e2cc70a02924064892c1e4b06329140a8401c0c1dc2076041d40073 10 4 12 6 0 5
def p22_29Data : Forest := fun i => decodeNode 5 17 0x194598d28c5140289b14498a22c5103286c96318a9863ac31463142c0d14038a620280e959008c5043342014124d4725836351b100cca8663c331c18148c0647258292c0994840a820381077003b001d400e60 i
def p22_29States := dagTrace p22_29Mask p22_29Stock 6 p22_29Data
def p22_29MoveCert : List (DagMoveRecord 256) := []
def p22_29Moves := dagMoves p22_29MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_29Autos : DagMovesOK p22_29Mask p22_29Goal 256 p22_29Moves := dagMovesOfCheck (by decide +kernel)
def p22_29Sample : DagSample := (0x180d0401c1216070602e160601c2e0d0481c2e18040141816070281218040342e14060281205,17)
def p22_29Tags := dagTraceTags p22_29Mask 17 (dagTagBases p22_29Stock 0x84420810da4000539c55208548a81 0x188c52b19084200000541250c4c299 17) 6 p22_29Data
def p22_29Check := dagCheckNode p22_29Mask p22_29Goal none (dagKnownCloses p22_29Goal p22_29Cuts) 39 p22_29States p22_29Moves p22_29Links p22_29Sample p22_29Tags
def p22_29RootAt (token : Nat) : Bool :=
  let s := rootState p22_29Stock 6 token
  !dagAllowedRoot p22_29Witnesses s.2.1 || dagLocal p22_29Mask p22_29Goal none (dagKnownCloses p22_29Goal p22_29Cuts) s ||
  dagRef 39 p22_29States p22_29Moves p22_29Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_29RootAll_0 : treeBlock 0 64 p22_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_29RootAll_64 : treeBlock 64 64 p22_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_29RootAll_m1_0 : treeBlock 0 128 p22_29RootAt = true := @treeBlock_merge 0 64 64 p22_29RootAt p22_29RootAll_0 p22_29RootAll_64
theorem p22_29RootAll : treeBlock 0 128 p22_29RootAt = true := p22_29RootAll_m1_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_29NodeAll_0 : treeBlock 0 16 p22_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_29NodeAll_16 : treeBlock 16 16 p22_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_29NodeAll_32 : treeBlock 32 7 p22_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_29NodeAll_m1_0 : treeBlock 0 32 p22_29Check = true := @treeBlock_merge 0 16 16 p22_29Check p22_29NodeAll_0 p22_29NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_29NodeAll_m2_0 : treeBlock 0 39 p22_29Check = true := @treeBlock_merge 0 32 7 p22_29Check p22_29NodeAll_m1_0 p22_29NodeAll_32
theorem p22_29NodeAll : treeBlock 0 39 p22_29Check = true := p22_29NodeAll_m2_0
theorem p22_29Roots : dagCheckRoots p22_29Mask p22_29Goal none (dagKnownCloses p22_29Goal p22_29Cuts) p22_29Witnesses (dagRef 39 p22_29States p22_29Moves p22_29Links 0) p22_29Stock 6 = true := p22_29RootAll
theorem p22_29Known : Known p22_29Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p20_24Lower) p20_25Lower) p6_13Lower) p20_29Lower) p22_12Lower) p22_28Lower) p22_13Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_29Lower : Lower p22_29Mask p22_29Stock p22_29Goal 7 := by
  apply lowerDag _ _ _ _ p22_29Autos _ _ _ p22_29Known _ p22_29Roots p22_29NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p22_29Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p7_21Mask : Word := 0x56b5
abbrev p7_21Goal : Word := targetWord &&& p7_21Mask
def p7_21Stock := projectDAGStock p7_21Mask sBase [0, 1, 2, 5, 7, 9]
def p7_21Fact : Bound := (p7_21Mask,p7_21Stock,4,p7_21Goal)
def p7_21Witnesses := unpackWitnesses p7_21Stock []
def p7_21Cuts : List Bound := []
def p7_21Links : DagLinks := dagLookupLinks 0x119 0x72801e 3 1 10 2 0 2
def p7_21Data : Forest := fun i => decodeNode 1 11 0x32883c i
def p7_21States := dagTrace p7_21Mask p7_21Stock 3 p7_21Data
def p7_21MoveCert : List (DagMoveRecord 256) := []
def p7_21Moves := dagMoves p7_21MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_21Autos : DagMovesOK p7_21Mask p7_21Goal 256 p7_21Moves := dagMovesOfCheck (by decide +kernel)
def p7_21Sample : DagSample := (0x180a04814000a000141807,5)
def p7_21Tags := dagTraceTags p7_21Mask 5 (dagTagBases p7_21Stock 0x1f5160 0x11134506 5) 3 p7_21Data
def p7_21Check := dagCheckNode p7_21Mask p7_21Goal none (dagKnownCloses p7_21Goal p7_21Cuts) 2 p7_21States p7_21Moves p7_21Links p7_21Sample p7_21Tags
def p7_21RootAt (token : Nat) : Bool :=
  let s := rootState p7_21Stock 3 token
  !dagAllowedRoot p7_21Witnesses s.2.1 || dagLocal p7_21Mask p7_21Goal none (dagKnownCloses p7_21Goal p7_21Cuts) s ||
  dagRef 2 p7_21States p7_21Moves p7_21Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_21RootAll_0 : treeBlock 0 64 p7_21RootAt = true := by decide +kernel
theorem p7_21RootAll : treeBlock 0 64 p7_21RootAt = true := p7_21RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_21NodeAll_0 : treeBlock 0 2 p7_21Check = true := by decide +kernel
theorem p7_21NodeAll : treeBlock 0 2 p7_21Check = true := p7_21NodeAll_0
theorem p7_21Roots : dagCheckRoots p7_21Mask p7_21Goal none (dagKnownCloses p7_21Goal p7_21Cuts) p7_21Witnesses (dagRef 2 p7_21States p7_21Moves p7_21Links 0) p7_21Stock 3 = true := p7_21RootAll
theorem p7_21Known : Known p7_21Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_21Lower : Lower p7_21Mask p7_21Stock p7_21Goal 4 := by
  apply lowerDag _ _ _ _ p7_21Autos _ _ _ p7_21Known _ p7_21Roots p7_21NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p23_21Mask : Word := 0x15056b5
abbrev p23_21Goal : Word := targetWord &&& p23_21Mask
def p23_21Stock := projectDAGStock p23_21Mask sBase [0, 1, 2, 4, 5, 7, 9]
def p23_21Fact : Bound := (p23_21Mask,p23_21Stock,5,p23_21Goal)
def p23_21Witnesses := unpackWitnesses p23_21Stock []
def p23_21Cuts : List Bound := [p7_21Fact]
def p23_21Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p23_21Data : Forest := fun _ => (0,0)
def p23_21States := dagTrace p23_21Mask p23_21Stock 4 p23_21Data
def p23_21MoveCert : List (DagMoveRecord 256) := []
def p23_21Moves := dagMoves p23_21MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_21Autos : DagMovesOK p23_21Mask p23_21Goal 256 p23_21Moves := dagMovesOfCheck (by decide +kernel)
def p23_21Sample : DagSample := (0,0)
def p23_21Tags : Nat → List DagSignals := fun _ => []
def p23_21Check := dagCheckNode p23_21Mask p23_21Goal none (dagKnownCloses p23_21Goal p23_21Cuts) 0 p23_21States p23_21Moves p23_21Links p23_21Sample p23_21Tags
def p23_21RootAt (token : Nat) : Bool :=
  let s := rootState p23_21Stock 4 token
  !dagAllowedRoot p23_21Witnesses s.2.1 || dagLocal p23_21Mask p23_21Goal none (dagKnownCloses p23_21Goal p23_21Cuts) s ||
  dagRef 0 p23_21States p23_21Moves p23_21Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_21RootAll_0 : treeBlock 0 64 p23_21RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_21RootAll_64 : treeBlock 64 64 p23_21RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_21RootAll_m1_0 : treeBlock 0 128 p23_21RootAt = true := @treeBlock_merge 0 64 64 p23_21RootAt p23_21RootAll_0 p23_21RootAll_64
theorem p23_21RootAll : treeBlock 0 128 p23_21RootAt = true := p23_21RootAll_m1_0
theorem p23_21NodeAll : treeBlock 0 0 p23_21Check = true := rfl
theorem p23_21Roots : dagCheckRoots p23_21Mask p23_21Goal none (dagKnownCloses p23_21Goal p23_21Cuts) p23_21Witnesses (dagRef 0 p23_21States p23_21Moves p23_21Links 0) p23_21Stock 4 = true := p23_21RootAll
theorem p23_21Known : Known p23_21Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p7_21Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_21Lower : Lower p23_21Mask p23_21Stock p23_21Goal 5 := by
  apply lowerDag _ _ _ _ p23_21Autos _ _ _ p23_21Known _ p23_21Roots p23_21NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p23_21Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p19_25Mask : Word := 0x1900339
abbrev p19_25Goal : Word := targetWord &&& p19_25Mask
def p19_25Stock := projectDAGStock p19_25Mask sBase [0, 1, 4, 5, 8, 9]
def p19_25Fact : Bound := (p19_25Mask,p19_25Stock,4,p19_25Goal)
def p19_25Witnesses := unpackWitnesses p19_25Stock []
def p19_25Cuts : List Bound := []
def p19_25Links : DagLinks := dagLookupLinks 0x119 0x682e 3 1 6 2 0 2
def p19_25Data : Forest := fun i => decodeNode 1 7 0x28dc i
def p19_25States := dagTrace p19_25Mask p19_25Stock 3 p19_25Data
def p19_25MoveCert : List (DagMoveRecord 256) := []
def p19_25Moves := dagMoves p19_25MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_25Autos : DagMovesOK p19_25Mask p19_25Goal 256 p19_25Moves := dagMovesOfCheck (by decide +kernel)
def p19_25Sample : DagSample := (0x12180b8502e18000501205,5)
def p19_25Tags := dagTraceTags p19_25Mask 5 (dagTagBases p19_25Stock 0x2805f820 0x22c13222 5) 3 p19_25Data
def p19_25Check := dagCheckNode p19_25Mask p19_25Goal none (dagKnownCloses p19_25Goal p19_25Cuts) 2 p19_25States p19_25Moves p19_25Links p19_25Sample p19_25Tags
def p19_25RootAt (token : Nat) : Bool :=
  let s := rootState p19_25Stock 3 token
  !dagAllowedRoot p19_25Witnesses s.2.1 || dagLocal p19_25Mask p19_25Goal none (dagKnownCloses p19_25Goal p19_25Cuts) s ||
  dagRef 2 p19_25States p19_25Moves p19_25Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_25RootAll_0 : treeBlock 0 64 p19_25RootAt = true := by decide +kernel
theorem p19_25RootAll : treeBlock 0 64 p19_25RootAt = true := p19_25RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_25NodeAll_0 : treeBlock 0 2 p19_25Check = true := by decide +kernel
theorem p19_25NodeAll : treeBlock 0 2 p19_25Check = true := p19_25NodeAll_0
theorem p19_25Roots : dagCheckRoots p19_25Mask p19_25Goal none (dagKnownCloses p19_25Goal p19_25Cuts) p19_25Witnesses (dagRef 2 p19_25States p19_25Moves p19_25Links 0) p19_25Stock 3 = true := p19_25RootAll
theorem p19_25Known : Known p19_25Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_25Lower : Lower p19_25Mask p19_25Stock p19_25Goal 4 := by
  apply lowerDag _ _ _ _ p19_25Autos _ _ _ p19_25Known _ p19_25Roots p19_25NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p23_29Mask : Word := 0x1d077bd
abbrev p23_29Goal : Word := targetWord &&& p23_29Mask
def p23_29Stock := projectDAGStock p23_29Mask sBase [0, 1, 2, 4, 5, 7, 8, 9]
def p23_29Fact : Bound := (p23_29Mask,p23_29Stock,8,p23_29Goal)
def p23_29Witnesses := unpackWitnesses p23_29Stock []
def p23_29Cuts : List Bound := [p22_28Fact, p23_25Fact, p7_13Fact, p23_13Fact, p20_29Fact, p21_13Fact, p22_29Fact, p23_21Fact, p21_25Fact, p6_13Fact, p19_25Fact]
def p23_29Links : DagLinks := dagLookupLinks 0xd40d40d40d40d40d40d40d40d40d40d40d40d40d40d40d40d40d40d40d40d40d40d40d40d40d40d40d40d40d40d40d40d22d11cf2cf0cf0ce1cd1cd0cd0cd0cc1cb1c92c81c71c61c42c22c11c01bf1be1bc2bb1b92b72b52b41b31b21b11b01b00b00b00b00b00b00b00af1ae1ae0ae0ad1ad0ad0ac1ab1ab0ab0ab0aa1a91a81a71a61a60a60a51a32a21a11a019f19e19c29b19929639519508f68f08f08e18d18a38558237f37c37757707437136f26f06e16d16d06c16a26826716436226205d55d05a35915815625515415225024d34944724613d93c13a23192e32e02591e716813305e005 0x976289901c98328973289502896314953289402893028940349301c923289003692334916298f036900288f01c8c334860348e0368d3348c940840408b0288a329890368894083040870348502886640856348404084040830358201c820288002881028806347f0287f01c7a01c7e0347e0287d028760287001c7c034710347b0287b6347a6287a628760287503479314740287864077328730407203476629756207431d733157231471008700107031c6f3406e3286d0346c3356b3346a32969328680426794c633405c04c66642656405e042649406334c5b0406263661634603415d0365a0345f6405e04c5d0345c0415b0355a03459c405604059c40580285764056c405563454c404c0405034054c404f34053318523345102850c384f9364e6364d3144a0364cc404b6344a040490404803449029480084134047c4047c4040334463284503444628390343001c446283e328380342f01c43334420403304041c38409363f6363e6293d6203c3143a036320342e01e310343b6403a0343963538629376203631d3531534314330353203431008303282f31c2e0282d6422c6402b34d2a34c29335283342704c260422504024c4123c382293621636203351f3141e0361dc411cc381b9361a6361934118340173141603615329143141304012f4411c42109420f6420e6350d6290c6200b3350a3340931408042070400601e05012040fe030ee020de010be0007e 12 4 12 8 0 5
def p23_29Data : Forest := fun i => decodeNode 7 19 0x73d19479328f0629d4ca3a01a6e01cdc669ad8a750146901cd206d98cd32ca064028c6653880db14a061034c0c817d8d2f0205c035b6051480a2631a4b01c8c0510c0a2001a3e63476c50e4c51bb20363286cc52cd881998eb331566628cc021998e2f3405c650b80d1719aad3345a652b4ca168212d94c58c84ad9015ca02a34c54c6ca58d149a0a96404e0989c0d13820a60354c0689b101181422640418807d8d0fe201c318386686c0a0de1c1993632c6c64c50ce20176342e0805c0a4a00414c4022650400d083140e3341a080370e05c9b0b63616c522d880598a0b64012068258d44314886201063a20c54418a08035100682002041940731c0e0501d9082b200534d0a69814cd4299a0504c0a084141002e2084c380926c118d8219a843140806c131041e1c0393606c6c0cd0419a0033140606c0cca4118a0204005e88071080ca10164202c6a058a40b10013350266804c500821010400203c04048087f000ee001bc002f8003f00 i
def p23_29States := dagTrace p23_29Mask p23_29Stock 7 p23_29Data
def p23_29MoveCert : List (DagMoveRecord 256) := []
def p23_29Moves := dagMoves p23_29MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_29Autos : DagMovesOK p23_29Mask p23_29Goal 256 p23_29Moves := dagMovesOfCheck (by decide +kernel)
def p23_29Sample : DagSample := (0x1818048342e0d040341c070401c10180703412050b85008180101c18160b858000a0601c041606028121804014060d00050180d000141c0a0481c2e18,27)
def p23_29Tags := dagTraceTags p23_29Mask 27 (dagTagBases p23_29Stock 0x8220202e20014030760100612ac826ca42e2049503244450000000 0x49a020c6c883060067080001028204400312128515a00c10019468 27) 7 p23_29Data
def p23_29Check := dagCheckNode p23_29Mask p23_29Goal none (dagKnownCloses p23_29Goal p23_29Cuts) 154 p23_29States p23_29Moves p23_29Links p23_29Sample p23_29Tags
def p23_29RootAt (token : Nat) : Bool :=
  let s := rootState p23_29Stock 7 token
  !dagAllowedRoot p23_29Witnesses s.2.1 || dagLocal p23_29Mask p23_29Goal none (dagKnownCloses p23_29Goal p23_29Cuts) s ||
  dagRef 154 p23_29States p23_29Moves p23_29Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_29RootAll_0 : treeBlock 0 64 p23_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_29RootAll_64 : treeBlock 64 64 p23_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_29RootAll_128 : treeBlock 128 64 p23_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_29RootAll_192 : treeBlock 192 64 p23_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_29RootAll_m1_0 : treeBlock 0 128 p23_29RootAt = true := @treeBlock_merge 0 64 64 p23_29RootAt p23_29RootAll_0 p23_29RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_29RootAll_m1_128 : treeBlock 128 128 p23_29RootAt = true := @treeBlock_merge 128 64 64 p23_29RootAt p23_29RootAll_128 p23_29RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_29RootAll_m2_0 : treeBlock 0 256 p23_29RootAt = true := @treeBlock_merge 0 128 128 p23_29RootAt p23_29RootAll_m1_0 p23_29RootAll_m1_128
theorem p23_29RootAll : treeBlock 0 256 p23_29RootAt = true := p23_29RootAll_m2_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_29NodeAll_0 : treeBlock 0 16 p23_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_29NodeAll_16 : treeBlock 16 16 p23_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_29NodeAll_32 : treeBlock 32 16 p23_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_29NodeAll_48 : treeBlock 48 16 p23_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_29NodeAll_64 : treeBlock 64 16 p23_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_29NodeAll_80 : treeBlock 80 16 p23_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_29NodeAll_96 : treeBlock 96 16 p23_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_29NodeAll_112 : treeBlock 112 16 p23_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_29NodeAll_128 : treeBlock 128 16 p23_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_29NodeAll_144 : treeBlock 144 10 p23_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_29NodeAll_m1_0 : treeBlock 0 32 p23_29Check = true := @treeBlock_merge 0 16 16 p23_29Check p23_29NodeAll_0 p23_29NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_29NodeAll_m1_32 : treeBlock 32 32 p23_29Check = true := @treeBlock_merge 32 16 16 p23_29Check p23_29NodeAll_32 p23_29NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_29NodeAll_m1_64 : treeBlock 64 32 p23_29Check = true := @treeBlock_merge 64 16 16 p23_29Check p23_29NodeAll_64 p23_29NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_29NodeAll_m1_96 : treeBlock 96 32 p23_29Check = true := @treeBlock_merge 96 16 16 p23_29Check p23_29NodeAll_96 p23_29NodeAll_112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_29NodeAll_m1_128 : treeBlock 128 26 p23_29Check = true := @treeBlock_merge 128 16 10 p23_29Check p23_29NodeAll_128 p23_29NodeAll_144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_29NodeAll_m2_0 : treeBlock 0 64 p23_29Check = true := @treeBlock_merge 0 32 32 p23_29Check p23_29NodeAll_m1_0 p23_29NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_29NodeAll_m2_64 : treeBlock 64 64 p23_29Check = true := @treeBlock_merge 64 32 32 p23_29Check p23_29NodeAll_m1_64 p23_29NodeAll_m1_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_29NodeAll_m3_0 : treeBlock 0 128 p23_29Check = true := @treeBlock_merge 0 64 64 p23_29Check p23_29NodeAll_m2_0 p23_29NodeAll_m2_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_29NodeAll_m4_0 : treeBlock 0 154 p23_29Check = true := @treeBlock_merge 0 128 26 p23_29Check p23_29NodeAll_m3_0 p23_29NodeAll_m1_128
theorem p23_29NodeAll : treeBlock 0 154 p23_29Check = true := p23_29NodeAll_m4_0
theorem p23_29Roots : dagCheckRoots p23_29Mask p23_29Goal none (dagKnownCloses p23_29Goal p23_29Cuts) p23_29Witnesses (dagRef 154 p23_29States p23_29Moves p23_29Links 0) p23_29Stock 7 = true := p23_29RootAll
theorem p23_29Known : Known p23_29Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p19_25Lower) p6_13Lower) p21_25Lower) p23_21Lower) p22_29Lower) p21_13Lower) p20_29Lower) p23_13Lower) p7_13Lower) p23_25Lower) p22_28Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_29Lower : Lower p23_29Mask p23_29Stock p23_29Goal 8 := by
  apply lowerDag _ _ _ _ p23_29Autos _ _ _ p23_29Known _ p23_29Roots p23_29NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p23_29Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p24_25Mask : Word := 0x19c8000
abbrev p24_25Goal : Word := targetWord &&& p24_25Mask
def p24_25Stock := projectDAGStock p24_25Mask sBase [3, 4, 5, 8, 9]
def p24_25Fact : Bound := (p24_25Mask,p24_25Stock,4,p24_25Goal)
def p24_25Witnesses := unpackWitnesses p24_25Stock []
def p24_25Cuts : List Bound := [p24_24Fact]
def p24_25Links : DagLinks := dagLookupLinks 0x882 0x1d19 4 2 5 2 0 3
def p24_25Data : Forest := fun i => decodeNode 1 6 0xd32 i
def p24_25States := dagTrace p24_25Mask p24_25Stock 3 p24_25Data
def p24_25MoveCert : List (DagMoveRecord 256) := []
def p24_25Moves := dagMoves p24_25MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p24_25Autos : DagMovesOK p24_25Mask p24_25Goal 256 p24_25Moves := dagMovesOfCheck (by decide +kernel)
def p24_25Sample : DagSample := (0x984826180b848260f,4)
def p24_25Tags := dagTraceTags p24_25Mask 4 (dagTagBases p24_25Stock 0x4a14b 0xd202d 4) 3 p24_25Data
def p24_25Check := dagCheckNode p24_25Mask p24_25Goal none (dagKnownCloses p24_25Goal p24_25Cuts) 2 p24_25States p24_25Moves p24_25Links p24_25Sample p24_25Tags
def p24_25RootAt (token : Nat) : Bool :=
  let s := rootState p24_25Stock 3 token
  !dagAllowedRoot p24_25Witnesses s.2.1 || dagLocal p24_25Mask p24_25Goal none (dagKnownCloses p24_25Goal p24_25Cuts) s ||
  dagRef 2 p24_25States p24_25Moves p24_25Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p24_25RootAll_0 : treeBlock 0 32 p24_25RootAt = true := by decide +kernel
theorem p24_25RootAll : treeBlock 0 32 p24_25RootAt = true := p24_25RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p24_25NodeAll_0 : treeBlock 0 2 p24_25Check = true := by decide +kernel
theorem p24_25NodeAll : treeBlock 0 2 p24_25Check = true := p24_25NodeAll_0
theorem p24_25Roots : dagCheckRoots p24_25Mask p24_25Goal none (dagKnownCloses p24_25Goal p24_25Cuts) p24_25Witnesses (dagRef 2 p24_25States p24_25Moves p24_25Links 0) p24_25Stock 3 = true := p24_25RootAll
theorem p24_25Known : Known p24_25Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p24_24Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p24_25Lower : Lower p24_25Mask p24_25Stock p24_25Goal 4 := by
  apply lowerDag _ _ _ _ p24_25Autos _ _ _ p24_25Known _ p24_25Roots p24_25NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p24_25Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p28_25Mask : Word := 0x19ce400
abbrev p28_25Goal : Word := targetWord &&& p28_25Mask
def p28_25Stock := projectDAGStock p28_25Mask sBase [2, 3, 4, 5, 8, 9]
def p28_25Fact : Bound := (p28_25Mask,p28_25Stock,5,p28_25Goal)
def p28_25Witnesses := unpackWitnesses p28_25Stock []
def p28_25Cuts : List Bound := [p28_24Fact, p20_25Fact, p24_25Fact]
def p28_25Links : DagLinks := dagLookupLinks 0xcc61 0x9d4d34 4 2 6 2 0 3
def p28_25Data : Forest := fun i => decodeNode 1 7 0xecde8 i
def p28_25States := dagTrace p28_25Mask p28_25Stock 4 p28_25Data
def p28_25MoveCert : List (DagMoveRecord 256) := []
def p28_25Moves := dagMoves p28_25MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_25Autos : DagMovesOK p28_25Mask p28_25Goal 256 p28_25Moves := dagMovesOfCheck (by decide +kernel)
def p28_25Sample : DagSample := (0x2e180b8341c180b8501c0a,5)
def p28_25Tags := dagTraceTags p28_25Mask 5 (dagTagBases p28_25Stock 0x2881d809 0xba06805 5) 4 p28_25Data
def p28_25Check := dagCheckNode p28_25Mask p28_25Goal none (dagKnownCloses p28_25Goal p28_25Cuts) 3 p28_25States p28_25Moves p28_25Links p28_25Sample p28_25Tags
def p28_25RootAt (token : Nat) : Bool :=
  let s := rootState p28_25Stock 4 token
  !dagAllowedRoot p28_25Witnesses s.2.1 || dagLocal p28_25Mask p28_25Goal none (dagKnownCloses p28_25Goal p28_25Cuts) s ||
  dagRef 3 p28_25States p28_25Moves p28_25Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_25RootAll_0 : treeBlock 0 64 p28_25RootAt = true := by decide +kernel
theorem p28_25RootAll : treeBlock 0 64 p28_25RootAt = true := p28_25RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_25NodeAll_0 : treeBlock 0 3 p28_25Check = true := by decide +kernel
theorem p28_25NodeAll : treeBlock 0 3 p28_25Check = true := p28_25NodeAll_0
theorem p28_25Roots : dagCheckRoots p28_25Mask p28_25Goal none (dagKnownCloses p28_25Goal p28_25Cuts) p28_25Witnesses (dagRef 3 p28_25States p28_25Moves p28_25Links 0) p28_25Stock 4 = true := p28_25RootAll
theorem p28_25Known : Known p28_25Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p24_25Lower) p20_25Lower) p28_24Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_25Lower : Lower p28_25Mask p28_25Stock p28_25Goal 5 := by
  apply lowerDag _ _ _ _ p28_25Autos _ _ _ p28_25Known _ p28_25Roots p28_25NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p28_25Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel

def p25_25Mask : Word := 0x19c8019
abbrev p25_25Goal : Word := targetWord &&& p25_25Mask
def p25_25Stock := projectDAGStock p25_25Mask sBase [0, 3, 4, 5, 8, 9]
def p25_25Fact : Bound := (p25_25Mask,p25_25Stock,5,p25_25Goal)
def p25_25Witnesses := unpackWitnesses p25_25Stock []
def p25_25Cuts : List Bound := [p24_25Fact]
def p25_25Links : DagLinks := dagLookupLinks 0x4080e58a24081004 0x7071b285ca103430f883610b801e 7 3 10 4 0 4
def p25_25Data : Forest := fun i => decodeNode 3 13 0x7365172881a40f806c02e00f0 i
def p25_25States := dagTrace p25_25Mask p25_25Stock 4 p25_25Data
def p25_25MoveCert : List (DagMoveRecord 256) := []
def p25_25Moves := dagMoves p25_25MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_25Autos : DagMovesOK p25_25Mask p25_25Goal 256 p25_25Moves := dagMovesOfCheck (by decide +kernel)
def p25_25Sample : DagSample := (0x8180184800140b848000f0983c2e180b8502612,9)
def p25_25Tags := dagTraceTags p25_25Mask 9 (dagTagBases p25_25Stock 0x208a12d5197200 0x212a62809813d0 9) 4 p25_25Data
def p25_25Check := dagCheckNode p25_25Mask p25_25Goal none (dagKnownCloses p25_25Goal p25_25Cuts) 8 p25_25States p25_25Moves p25_25Links p25_25Sample p25_25Tags
def p25_25RootAt (token : Nat) : Bool :=
  let s := rootState p25_25Stock 4 token
  !dagAllowedRoot p25_25Witnesses s.2.1 || dagLocal p25_25Mask p25_25Goal none (dagKnownCloses p25_25Goal p25_25Cuts) s ||
  dagRef 8 p25_25States p25_25Moves p25_25Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_25RootAll_0 : treeBlock 0 64 p25_25RootAt = true := by decide +kernel
theorem p25_25RootAll : treeBlock 0 64 p25_25RootAt = true := p25_25RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_25NodeAll_0 : treeBlock 0 8 p25_25Check = true := by decide +kernel
theorem p25_25NodeAll : treeBlock 0 8 p25_25Check = true := p25_25NodeAll_0
theorem p25_25Roots : dagCheckRoots p25_25Mask p25_25Goal none (dagKnownCloses p25_25Goal p25_25Cuts) p25_25Witnesses (dagRef 8 p25_25States p25_25Moves p25_25Links 0) p25_25Stock 4 = true := p25_25RootAll
theorem p25_25Known : Known p25_25Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p24_25Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_25Lower : Lower p25_25Mask p25_25Stock p25_25Goal 5 := by
  apply lowerDag _ _ _ _ p25_25Autos _ _ _ p25_25Known _ p25_25Roots p25_25NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p25_25Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p29_25Mask : Word := 0x19ce419
abbrev p29_25Goal : Word := targetWord &&& p29_25Mask
def p29_25Stock := projectDAGStock p29_25Mask sBase [0, 2, 3, 4, 5, 8, 9]
def p29_25Fact : Bound := (p29_25Mask,p29_25Stock,6,p29_25Goal)
def p29_25Witnesses := unpackWitnesses p29_25Stock []
def p29_25Cuts : List Bound := [p21_25Fact, p28_25Fact, p25_25Fact]
def p29_25Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p29_25Data : Forest := fun _ => (0,0)
def p29_25States := dagTrace p29_25Mask p29_25Stock 5 p29_25Data
def p29_25MoveCert : List (DagMoveRecord 256) := []
def p29_25Moves := dagMoves p29_25MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_25Autos : DagMovesOK p29_25Mask p29_25Goal 256 p29_25Moves := dagMovesOfCheck (by decide +kernel)
def p29_25Sample : DagSample := (0,0)
def p29_25Tags : Nat → List DagSignals := fun _ => []
def p29_25Check := dagCheckNode p29_25Mask p29_25Goal none (dagKnownCloses p29_25Goal p29_25Cuts) 0 p29_25States p29_25Moves p29_25Links p29_25Sample p29_25Tags
def p29_25RootAt (token : Nat) : Bool :=
  let s := rootState p29_25Stock 5 token
  !dagAllowedRoot p29_25Witnesses s.2.1 || dagLocal p29_25Mask p29_25Goal none (dagKnownCloses p29_25Goal p29_25Cuts) s ||
  dagRef 0 p29_25States p29_25Moves p29_25Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_25RootAll_0 : treeBlock 0 64 p29_25RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_25RootAll_64 : treeBlock 64 64 p29_25RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_25RootAll_m1_0 : treeBlock 0 128 p29_25RootAt = true := @treeBlock_merge 0 64 64 p29_25RootAt p29_25RootAll_0 p29_25RootAll_64
theorem p29_25RootAll : treeBlock 0 128 p29_25RootAt = true := p29_25RootAll_m1_0
theorem p29_25NodeAll : treeBlock 0 0 p29_25Check = true := rfl
theorem p29_25Roots : dagCheckRoots p29_25Mask p29_25Goal none (dagKnownCloses p29_25Goal p29_25Cuts) p29_25Witnesses (dagRef 0 p29_25States p29_25Moves p29_25Links 0) p29_25Stock 5 = true := p29_25RootAll
theorem p29_25Known : Known p29_25Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p25_25Lower) p28_25Lower) p21_25Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_25Lower : Lower p29_25Mask p29_25Stock p29_25Goal 6 := by
  apply lowerDag _ _ _ _ p29_25Autos _ _ _ p29_25Known _ p29_25Roots p29_25NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p29_25Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel

def p28_29Mask : Word := 0x1def400
abbrev p28_29Goal : Word := targetWord &&& p28_29Mask
def p28_29Stock := projectDAGStock p28_29Mask sBase [2, 3, 4, 5, 7, 8, 9]
def p28_29Fact : Bound := (p28_29Mask,p28_29Stock,7,p28_29Goal)
def p28_29Witnesses := unpackWitnesses p28_29Stock []
def p28_29Cuts : List Bound := [p28_25Fact, p28_28Fact, p28_24Fact, p24_25Fact, p20_29Fact, p20_13Fact, p28_12Fact, p20_25Fact]
def p28_29Links : DagLinks := dagLookupLinks 0x5c0b81702e05c0b81702e05c0b81702e05c0b81702e05b1b43646c8581b015c6b0d51a834c698530a614c298530a4348288cf2969286504828e318628c41845082013f17a4f41d1b826e2d49993125c69dd292413cc744e096620c1a821004 0x860210cc72198e3e01c8463904041f8083e01084020f98a2098e4131c80048fcc79f18a3d01a78010ecc71d194390286e638d4071c31a376246cc68d58a1998e3202868020ccca1880e323296263ac00217b14220345cc50940d108142c31c40050a58a168082c328526307c0715b152a6205264ca0c51380f260123c020958d1218e2331c45258858a901949f31d3c63874020e18e1c62036c80698c0cb14183342e650580d0ac96143352664a48c748815100281f8703a4b06b1b0c3351664a28c74498e080360e054180a02c960431c060ee081d8083a80073 11 4 12 7 0 5
def p28_29Data : Forest := fun i => decodeNode 6 18 0x31cc8042a31c80092031e7cc51f01a7c021f31c78ca1c028718d19624618d176285c04143284cca5131d440211628418a0f01030ca0b62a29880a32628c50a01e28048a63424c70931c224b0762a1cca4731d1cc7070081d8805640118c0462810cd04328100d0492c0ccd433250cc74302a0c0a03c380a4b0263608cd4232508c74231c080d8202a080a0292c04c701077001d80075001cc0 i
def p28_29States := dagTrace p28_29Mask p28_29Stock 6 p28_29Data
def p28_29MoveCert : List (DagMoveRecord 256) := []
def p28_29Moves := dagMoves p28_29MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_29Autos : DagMovesOK p28_29Mask p28_29Goal 256 p28_29Moves := dagMovesOfCheck (by decide +kernel)
def p28_29Sample : DagSample := (0x983426160b8441812070342e0d060582e180b8582e12098441c18060441c0a09860260f0b850180a,18)
def p28_29Tags := dagTraceTags p28_29Mask 18 (dagTagBases p28_29Stock 0x4489c4018aa00005d0e4a306923011 0x320dc25c084821000009702c02306871 18) 6 p28_29Data
def p28_29Check := dagCheckNode p28_29Mask p28_29Goal none (dagKnownCloses p28_29Goal p28_29Cuts) 68 p28_29States p28_29Moves p28_29Links p28_29Sample p28_29Tags
def p28_29RootAt (token : Nat) : Bool :=
  let s := rootState p28_29Stock 6 token
  !dagAllowedRoot p28_29Witnesses s.2.1 || dagLocal p28_29Mask p28_29Goal none (dagKnownCloses p28_29Goal p28_29Cuts) s ||
  dagRef 68 p28_29States p28_29Moves p28_29Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_29RootAll_0 : treeBlock 0 64 p28_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_29RootAll_64 : treeBlock 64 64 p28_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_29RootAll_m1_0 : treeBlock 0 128 p28_29RootAt = true := @treeBlock_merge 0 64 64 p28_29RootAt p28_29RootAll_0 p28_29RootAll_64
theorem p28_29RootAll : treeBlock 0 128 p28_29RootAt = true := p28_29RootAll_m1_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_29NodeAll_0 : treeBlock 0 16 p28_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_29NodeAll_16 : treeBlock 16 16 p28_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_29NodeAll_32 : treeBlock 32 16 p28_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_29NodeAll_48 : treeBlock 48 16 p28_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_29NodeAll_64 : treeBlock 64 4 p28_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_29NodeAll_m1_0 : treeBlock 0 32 p28_29Check = true := @treeBlock_merge 0 16 16 p28_29Check p28_29NodeAll_0 p28_29NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_29NodeAll_m1_32 : treeBlock 32 32 p28_29Check = true := @treeBlock_merge 32 16 16 p28_29Check p28_29NodeAll_32 p28_29NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_29NodeAll_m2_0 : treeBlock 0 64 p28_29Check = true := @treeBlock_merge 0 32 32 p28_29Check p28_29NodeAll_m1_0 p28_29NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_29NodeAll_m3_0 : treeBlock 0 68 p28_29Check = true := @treeBlock_merge 0 64 4 p28_29Check p28_29NodeAll_m2_0 p28_29NodeAll_64
theorem p28_29NodeAll : treeBlock 0 68 p28_29Check = true := p28_29NodeAll_m3_0
theorem p28_29Roots : dagCheckRoots p28_29Mask p28_29Goal none (dagKnownCloses p28_29Goal p28_29Cuts) p28_29Witnesses (dagRef 68 p28_29States p28_29Moves p28_29Links 0) p28_29Stock 6 = true := p28_29RootAll
theorem p28_29Known : Known p28_29Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p20_25Lower) p28_12Lower) p20_13Lower) p20_29Lower) p24_25Lower) p28_24Lower) p28_28Lower) p28_25Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_29Lower : Lower p28_29Mask p28_29Stock p28_29Goal 7 := by
  apply lowerDag _ _ _ _ p28_29Autos _ _ _ p28_29Known _ p28_29Roots p28_29NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p28_29Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p29_29Mask : Word := 0x1def41d
abbrev p29_29Goal : Word := targetWord &&& p29_29Mask
def p29_29Stock := projectDAGStock p29_29Mask sBase [0, 2, 3, 4, 5, 7, 8, 9]
def p29_29Fact : Bound := (p29_29Mask,p29_29Stock,8,p29_29Goal)
def p29_29Witnesses := unpackWitnesses p29_29Stock []
def p29_29Cuts : List Bound := [p29_28Fact, p21_13Fact, p29_25Fact, p25_25Fact, p28_29Fact, p24_25Fact, p20_29Fact]
def p29_29Links : DagLinks := dagLookupLinks 0x8844221108844202f170b45a0b250a443001 0xdc40e624dc40a628c31cb01ca63496348c417c3869365641463636312629162000ee 9 4 12 4 0 5
def p29_29Data : Forest := fun i => decodeNode 4 16 0x6248c40731c401c463436342c411c3819361641163616311629162010ee0 i
def p29_29States := dagTrace p29_29Mask p29_29Stock 7 p29_29Data
def p29_29MoveCert : List (DagMoveRecord 256) := []
def p29_29Moves := dagMoves p29_29MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_29Autos : DagMovesOK p29_29Mask p29_29Goal 256 p29_29Moves := dagMovesOfCheck (by decide +kernel)
def p29_29Sample : DagSample := (0x1c140b8602e160986018160183406120206026110b85018110983c041601044000a07028180a,17)
def p29_29Tags := dagTraceTags p29_29Mask 17 (dagTagBases p29_29Stock 0x510003000a2b100a7f948015a0100e0000 0x91913320020b2000460400848220860e1c 17) 7 p29_29Data
def p29_29Check := dagCheckNode p29_29Mask p29_29Goal none (dagKnownCloses p29_29Goal p29_29Cuts) 15 p29_29States p29_29Moves p29_29Links p29_29Sample p29_29Tags
def p29_29RootAt (token : Nat) : Bool :=
  let s := rootState p29_29Stock 7 token
  !dagAllowedRoot p29_29Witnesses s.2.1 || dagLocal p29_29Mask p29_29Goal none (dagKnownCloses p29_29Goal p29_29Cuts) s ||
  dagRef 15 p29_29States p29_29Moves p29_29Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_29RootAll_0 : treeBlock 0 64 p29_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_29RootAll_64 : treeBlock 64 64 p29_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_29RootAll_128 : treeBlock 128 64 p29_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_29RootAll_192 : treeBlock 192 64 p29_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_29RootAll_m1_0 : treeBlock 0 128 p29_29RootAt = true := @treeBlock_merge 0 64 64 p29_29RootAt p29_29RootAll_0 p29_29RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_29RootAll_m1_128 : treeBlock 128 128 p29_29RootAt = true := @treeBlock_merge 128 64 64 p29_29RootAt p29_29RootAll_128 p29_29RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_29RootAll_m2_0 : treeBlock 0 256 p29_29RootAt = true := @treeBlock_merge 0 128 128 p29_29RootAt p29_29RootAll_m1_0 p29_29RootAll_m1_128
theorem p29_29RootAll : treeBlock 0 256 p29_29RootAt = true := p29_29RootAll_m2_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_29NodeAll_0 : treeBlock 0 15 p29_29Check = true := by decide +kernel
theorem p29_29NodeAll : treeBlock 0 15 p29_29Check = true := p29_29NodeAll_0
theorem p29_29Roots : dagCheckRoots p29_29Mask p29_29Goal none (dagKnownCloses p29_29Goal p29_29Cuts) p29_29Witnesses (dagRef 15 p29_29States p29_29Moves p29_29Links 0) p29_29Stock 7 = true := p29_29RootAll
theorem p29_29Known : Known p29_29Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p20_29Lower) p24_25Lower) p28_29Lower) p25_25Lower) p29_25Lower) p21_13Lower) p29_28Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_29Lower : Lower p29_29Mask p29_29Stock p29_29Goal 8 := by
  apply lowerDag _ _ _ _ p29_29Autos _ _ _ p29_29Known _ p29_29Roots p29_29NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p29_29Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p31_29Mask : Word := 0x1def7bd
abbrev p31_29Goal : Word := targetWord &&& p31_29Mask
def p31_29Stock := projectDAGStock p31_29Mask sBase [0, 1, 2, 3, 4, 5, 7, 8, 9]
def p31_29Fact : Bound := (p31_29Mask,p31_29Stock,9,p31_29Goal)
def p31_29Witnesses := unpackWitnesses p31_29Stock []
def p31_29Cuts : List Bound := [p31_28Fact, p23_29Fact, p29_29Fact]
def p31_29Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p31_29Data : Forest := fun _ => (0,0)
def p31_29States := dagTrace p31_29Mask p31_29Stock 8 p31_29Data
def p31_29MoveCert : List (DagMoveRecord 256) := []
def p31_29Moves := dagMoves p31_29MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29Autos : DagMovesOK p31_29Mask p31_29Goal 256 p31_29Moves := dagMovesOfCheck (by decide +kernel)
def p31_29Sample : DagSample := (0,0)
def p31_29Tags : Nat → List DagSignals := fun _ => []
def p31_29Check := dagCheckNode p31_29Mask p31_29Goal none (dagKnownCloses p31_29Goal p31_29Cuts) 0 p31_29States p31_29Moves p31_29Links p31_29Sample p31_29Tags
def p31_29RootAt (token : Nat) : Bool :=
  let s := rootState p31_29Stock 8 token
  !dagAllowedRoot p31_29Witnesses s.2.1 || dagLocal p31_29Mask p31_29Goal none (dagKnownCloses p31_29Goal p31_29Cuts) s ||
  dagRef 0 p31_29States p31_29Moves p31_29Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29RootAll_0 : treeBlock 0 64 p31_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29RootAll_64 : treeBlock 64 64 p31_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29RootAll_128 : treeBlock 128 64 p31_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29RootAll_192 : treeBlock 192 64 p31_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29RootAll_256 : treeBlock 256 64 p31_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29RootAll_320 : treeBlock 320 64 p31_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29RootAll_384 : treeBlock 384 64 p31_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29RootAll_448 : treeBlock 448 64 p31_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29RootAll_m1_0 : treeBlock 0 128 p31_29RootAt = true := @treeBlock_merge 0 64 64 p31_29RootAt p31_29RootAll_0 p31_29RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29RootAll_m1_128 : treeBlock 128 128 p31_29RootAt = true := @treeBlock_merge 128 64 64 p31_29RootAt p31_29RootAll_128 p31_29RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29RootAll_m1_256 : treeBlock 256 128 p31_29RootAt = true := @treeBlock_merge 256 64 64 p31_29RootAt p31_29RootAll_256 p31_29RootAll_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29RootAll_m1_384 : treeBlock 384 128 p31_29RootAt = true := @treeBlock_merge 384 64 64 p31_29RootAt p31_29RootAll_384 p31_29RootAll_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29RootAll_m2_0 : treeBlock 0 256 p31_29RootAt = true := @treeBlock_merge 0 128 128 p31_29RootAt p31_29RootAll_m1_0 p31_29RootAll_m1_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29RootAll_m2_256 : treeBlock 256 256 p31_29RootAt = true := @treeBlock_merge 256 128 128 p31_29RootAt p31_29RootAll_m1_256 p31_29RootAll_m1_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29RootAll_m3_0 : treeBlock 0 512 p31_29RootAt = true := @treeBlock_merge 0 256 256 p31_29RootAt p31_29RootAll_m2_0 p31_29RootAll_m2_256
theorem p31_29RootAll : treeBlock 0 512 p31_29RootAt = true := p31_29RootAll_m3_0
theorem p31_29NodeAll : treeBlock 0 0 p31_29Check = true := rfl
theorem p31_29Roots : dagCheckRoots p31_29Mask p31_29Goal none (dagKnownCloses p31_29Goal p31_29Cuts) p31_29Witnesses (dagRef 0 p31_29States p31_29Moves p31_29Links 0) p31_29Stock 8 = true := p31_29RootAll
theorem p31_29Known : Known p31_29Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p29_29Lower) p23_29Lower) p31_28Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29Lower : Lower p31_29Mask p31_29Stock p31_29Goal 9 := by
  apply lowerDag _ _ _ _ p31_29Autos _ _ _ p31_29Known _ p31_29Roots p31_29NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p31_29Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel

def prootMask : Word := 0x1ffffff
abbrev prootGoal : Word := targetWord &&& prootMask
def prootStock := projectDAGStock prootMask sBase [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
def prootFact : Bound := (prootMask,prootStock,10,prootGoal)
def prootWitnesses := unpackWitnesses prootStock []
def prootCuts : List Bound := [p31_27Fact, p31_29Fact]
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
theorem prootKnown : Known prootCuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p31_29Lower) p31_27Lower)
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

def exampleCircuit : Circuit := ⟨[⟨.or, [0, 9]⟩, ⟨.or, [1, 7]⟩, ⟨.or, [2, 8]⟩, ⟨.not, [10]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [11, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.not, [16]⟩, ⟨.or, [13, 14]⟩, ⟨.and, [17, 18]⟩], 19⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exactLower (C : PEqualNP.CircuitLowerBounds.Circuit) (hf : PEqualNP.MetaComplexity.FanInTwo C)
    (hr : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24618210 (5 * i.val + j.val)) C) : 10 ≤ C.size := by
  let raw : List (BitVec 25) := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210]
  let target : BitVec 25 := 0x177a4e2
  have lower : Lower (fullMask 25) (raw.map BitVec.toNat) target.toNat 10 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) prootLower
  exact promLower raw target 10 _ (by decide +kernel) (by decide +kernel) lower C hf hr

end PEqualNP.Outside.V_meta_124011__k10

open PEqualNP.Outside.V_meta_124011__k10 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124011__k10 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24618210 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24618210 (5 * i.val + j.val)) C →
  10 ≤ C.size) := by
  refine ⟨⟨exampleCircuit, ?_, ?_, ?_, ?_⟩, fun C hf _ hr => exactLower C hf hr⟩
  · simp [exampleCircuit, PEqualNP.MetaComplexity.FanInTwo]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
