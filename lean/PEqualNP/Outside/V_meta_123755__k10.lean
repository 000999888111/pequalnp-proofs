import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.V_meta_123755__k10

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
def targetWord : Word := 0xb4a0e7

def p5_9Mask : Word := 0x2409
abbrev p5_9Goal : Word := targetWord &&& p5_9Mask
def p5_9Stock := projectDAGStock p5_9Mask sBase [0, 2, 5, 8]
def p5_9Fact : Bound := (p5_9Mask,p5_9Stock,3,p5_9Goal)
def p5_9Witnesses := unpackWitnesses p5_9Stock []
def p5_9Cuts : List Bound := []
def p5_9Links : DagLinks := dagLookupLinks 0x20820804 0x74a4b05 6 3 4 3 0 4
def p5_9Data : Forest := fun i => decodeNode 1 5 0xa498a i
def p5_9States := dagTrace p5_9Mask p5_9Stock 2 p5_9Data
def p5_9MoveCert : List (DagMoveRecord 256) := []
def p5_9Moves := dagMoves p5_9MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5_9Autos : DagMovesOK p5_9Mask p5_9Goal 256 p5_9Moves := dagMovesOfCheck (by decide +kernel)
def p5_9Sample : DagSample := (0x50340600,2)
def p5_9Tags := dagTraceTags p5_9Mask 2 (dagTagBases p5_9Stock 0x99 0x69 2) 2 p5_9Data
def p5_9Check := dagCheckNode p5_9Mask p5_9Goal none (dagKnownCloses p5_9Goal p5_9Cuts) 4 p5_9States p5_9Moves p5_9Links p5_9Sample p5_9Tags
def p5_9RootAt (token : Nat) : Bool :=
  let s := rootState p5_9Stock 2 token
  !dagAllowedRoot p5_9Witnesses s.2.1 || dagLocal p5_9Mask p5_9Goal none (dagKnownCloses p5_9Goal p5_9Cuts) s ||
  dagRef 4 p5_9States p5_9Moves p5_9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5_9RootAll_0 : treeBlock 0 16 p5_9RootAt = true := by decide +kernel
theorem p5_9RootAll : treeBlock 0 16 p5_9RootAt = true := p5_9RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5_9NodeAll_0 : treeBlock 0 4 p5_9Check = true := by decide +kernel
theorem p5_9NodeAll : treeBlock 0 4 p5_9Check = true := p5_9NodeAll_0
theorem p5_9Roots : dagCheckRoots p5_9Mask p5_9Goal none (dagKnownCloses p5_9Goal p5_9Cuts) p5_9Witnesses (dagRef 4 p5_9States p5_9Moves p5_9Links 0) p5_9Stock 2 = true := p5_9RootAll
theorem p5_9Known : Known p5_9Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5_9Lower : Lower p5_9Mask p5_9Stock p5_9Goal 3 := by
  apply lowerDag _ _ _ _ p5_9Autos _ _ _ p5_9Known _ p5_9Roots p5_9NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p6_9Mask : Word := 0x2520
abbrev p6_9Goal : Word := targetWord &&& p6_9Mask
def p6_9Stock := projectDAGStock p6_9Mask sBase [1, 2, 5, 8]
def p6_9Fact : Bound := (p6_9Mask,p6_9Stock,3,p6_9Goal)
def p6_9Witnesses := unpackWitnesses p6_9Stock []
def p6_9Cuts : List Bound := []
def p6_9Links : DagLinks := dagLookupLinks 0x20820804 0x74a4b05 6 3 4 3 0 4
def p6_9Data : Forest := fun i => decodeNode 1 5 0xa498a i
def p6_9States := dagTrace p6_9Mask p6_9Stock 2 p6_9Data
def p6_9MoveCert : List (DagMoveRecord 256) := []
def p6_9Moves := dagMoves p6_9MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6_9Autos : DagMovesOK p6_9Mask p6_9Goal 256 p6_9Moves := dagMovesOfCheck (by decide +kernel)
def p6_9Sample : DagSample := (0x50341005,2)
def p6_9Tags := dagTraceTags p6_9Mask 2 (dagTagBases p6_9Stock 0x99 0x69 2) 2 p6_9Data
def p6_9Check := dagCheckNode p6_9Mask p6_9Goal none (dagKnownCloses p6_9Goal p6_9Cuts) 4 p6_9States p6_9Moves p6_9Links p6_9Sample p6_9Tags
def p6_9RootAt (token : Nat) : Bool :=
  let s := rootState p6_9Stock 2 token
  !dagAllowedRoot p6_9Witnesses s.2.1 || dagLocal p6_9Mask p6_9Goal none (dagKnownCloses p6_9Goal p6_9Cuts) s ||
  dagRef 4 p6_9States p6_9Moves p6_9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6_9RootAll_0 : treeBlock 0 16 p6_9RootAt = true := by decide +kernel
theorem p6_9RootAll : treeBlock 0 16 p6_9RootAt = true := p6_9RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6_9NodeAll_0 : treeBlock 0 4 p6_9Check = true := by decide +kernel
theorem p6_9NodeAll : treeBlock 0 4 p6_9Check = true := p6_9NodeAll_0
theorem p6_9Roots : dagCheckRoots p6_9Mask p6_9Goal none (dagKnownCloses p6_9Goal p6_9Cuts) p6_9Witnesses (dagRef 4 p6_9States p6_9Moves p6_9Links 0) p6_9Stock 2 = true := p6_9RootAll
theorem p6_9Known : Known p6_9Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6_9Lower : Lower p6_9Mask p6_9Stock p6_9Goal 3 := by
  apply lowerDag _ _ _ _ p6_9Autos _ _ _ p6_9Known _ p6_9Roots p6_9NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p7_9Mask : Word := 0x2529
abbrev p7_9Goal : Word := targetWord &&& p7_9Mask
def p7_9Stock := projectDAGStock p7_9Mask sBase [0, 1, 2, 5, 8]
def p7_9Fact : Bound := (p7_9Mask,p7_9Stock,4,p7_9Goal)
def p7_9Witnesses := unpackWitnesses p7_9Stock []
def p7_9Cuts : List Bound := [p5_9Fact, p6_9Fact]
def p7_9Links : DagLinks := dagLookupLinks 0xccc3 0x171a0c 4 2 5 2 0 3
def p7_9Data : Forest := fun i => decodeNode 1 6 0x38a18 i
def p7_9States := dagTrace p7_9Mask p7_9Stock 3 p7_9Data
def p7_9MoveCert : List (DagMoveRecord 256) := []
def p7_9Moves := dagMoves p7_9MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_9Autos : DagMovesOK p7_9Mask p7_9Goal 256 p7_9Moves := dagMovesOfCheck (by decide +kernel)
def p7_9Sample : DagSample := (0x50340600018341400,4)
def p7_9Tags := dagTraceTags p7_9Mask 4 (dagTagBases p7_9Stock 0xa5a05 0x69906 4) 3 p7_9Data
def p7_9Check := dagCheckNode p7_9Mask p7_9Goal none (dagKnownCloses p7_9Goal p7_9Cuts) 3 p7_9States p7_9Moves p7_9Links p7_9Sample p7_9Tags
def p7_9RootAt (token : Nat) : Bool :=
  let s := rootState p7_9Stock 3 token
  !dagAllowedRoot p7_9Witnesses s.2.1 || dagLocal p7_9Mask p7_9Goal none (dagKnownCloses p7_9Goal p7_9Cuts) s ||
  dagRef 3 p7_9States p7_9Moves p7_9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_9RootAll_0 : treeBlock 0 32 p7_9RootAt = true := by decide +kernel
theorem p7_9RootAll : treeBlock 0 32 p7_9RootAt = true := p7_9RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_9NodeAll_0 : treeBlock 0 3 p7_9Check = true := by decide +kernel
theorem p7_9NodeAll : treeBlock 0 3 p7_9Check = true := p7_9NodeAll_0
theorem p7_9Roots : dagCheckRoots p7_9Mask p7_9Goal none (dagKnownCloses p7_9Goal p7_9Cuts) p7_9Witnesses (dagRef 3 p7_9States p7_9Moves p7_9Links 0) p7_9Stock 3 = true := p7_9RootAll
theorem p7_9Known : Known p7_9Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p6_9Lower) p5_9Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_9Lower : Lower p7_9Mask p7_9Stock p7_9Goal 4 := by
  apply lowerDag _ _ _ _ p7_9Autos _ _ _ p7_9Known _ p7_9Roots p7_9NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p7_9Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p13_9Mask : Word := 0x4a409
abbrev p13_9Goal : Word := targetWord &&& p13_9Mask
def p13_9Stock := projectDAGStock p13_9Mask sBase [0, 2, 3, 5, 8]
def p13_9Fact : Bound := (p13_9Mask,p13_9Stock,4,p13_9Goal)
def p13_9Witnesses := unpackWitnesses p13_9Stock []
def p13_9Cuts : List Bound := [p5_9Fact]
def p13_9Links : DagLinks := dagLookupLinks 0x882 0x198b 4 2 5 2 0 3
def p13_9Data : Forest := fun i => decodeNode 1 6 0x996 i
def p13_9States := dagTrace p13_9Mask p13_9Stock 3 p13_9Data
def p13_9MoveCert : List (DagMoveRecord 256) := []
def p13_9Moves := dagMoves p13_9MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_9Autos : DagMovesOK p13_9Mask p13_9Goal 256 p13_9Moves := dagMovesOfCheck (by decide +kernel)
def p13_9Sample : DagSample := (0x5000140d01800140f,4)
def p13_9Tags := dagTraceTags p13_9Mask 4 (dagTagBases p13_9Stock 0x4b14a 0x2d0d2 4) 3 p13_9Data
def p13_9Check := dagCheckNode p13_9Mask p13_9Goal none (dagKnownCloses p13_9Goal p13_9Cuts) 2 p13_9States p13_9Moves p13_9Links p13_9Sample p13_9Tags
def p13_9RootAt (token : Nat) : Bool :=
  let s := rootState p13_9Stock 3 token
  !dagAllowedRoot p13_9Witnesses s.2.1 || dagLocal p13_9Mask p13_9Goal none (dagKnownCloses p13_9Goal p13_9Cuts) s ||
  dagRef 2 p13_9States p13_9Moves p13_9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_9RootAll_0 : treeBlock 0 32 p13_9RootAt = true := by decide +kernel
theorem p13_9RootAll : treeBlock 0 32 p13_9RootAt = true := p13_9RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_9NodeAll_0 : treeBlock 0 2 p13_9Check = true := by decide +kernel
theorem p13_9NodeAll : treeBlock 0 2 p13_9Check = true := p13_9NodeAll_0
theorem p13_9Roots : dagCheckRoots p13_9Mask p13_9Goal none (dagKnownCloses p13_9Goal p13_9Cuts) p13_9Witnesses (dagRef 2 p13_9States p13_9Moves p13_9Links 0) p13_9Stock 3 = true := p13_9RootAll
theorem p13_9Known : Known p13_9Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p5_9Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_9Lower : Lower p13_9Mask p13_9Stock p13_9Goal 4 := by
  apply lowerDag _ _ _ _ p13_9Autos _ _ _ p13_9Known _ p13_9Roots p13_9NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p13_9Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p15_9Mask : Word := 0x4a529
abbrev p15_9Goal : Word := targetWord &&& p15_9Mask
def p15_9Stock := projectDAGStock p15_9Mask sBase [0, 1, 2, 3, 5, 8]
def p15_9Fact : Bound := (p15_9Mask,p15_9Stock,5,p15_9Goal)
def p15_9Witnesses := unpackWitnesses p15_9Stock []
def p15_9Cuts : List Bound := [p7_9Fact, p13_9Fact]
def p15_9Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p15_9Data : Forest := fun _ => (0,0)
def p15_9States := dagTrace p15_9Mask p15_9Stock 4 p15_9Data
def p15_9MoveCert : List (DagMoveRecord 256) := []
def p15_9Moves := dagMoves p15_9MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_9Autos : DagMovesOK p15_9Mask p15_9Goal 256 p15_9Moves := dagMovesOfCheck (by decide +kernel)
def p15_9Sample : DagSample := (0,0)
def p15_9Tags : Nat → List DagSignals := fun _ => []
def p15_9Check := dagCheckNode p15_9Mask p15_9Goal none (dagKnownCloses p15_9Goal p15_9Cuts) 0 p15_9States p15_9Moves p15_9Links p15_9Sample p15_9Tags
def p15_9RootAt (token : Nat) : Bool :=
  let s := rootState p15_9Stock 4 token
  !dagAllowedRoot p15_9Witnesses s.2.1 || dagLocal p15_9Mask p15_9Goal none (dagKnownCloses p15_9Goal p15_9Cuts) s ||
  dagRef 0 p15_9States p15_9Moves p15_9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_9RootAll_0 : treeBlock 0 64 p15_9RootAt = true := by decide +kernel
theorem p15_9RootAll : treeBlock 0 64 p15_9RootAt = true := p15_9RootAll_0
theorem p15_9NodeAll : treeBlock 0 0 p15_9Check = true := rfl
theorem p15_9Roots : dagCheckRoots p15_9Mask p15_9Goal none (dagKnownCloses p15_9Goal p15_9Cuts) p15_9Witnesses (dagRef 0 p15_9States p15_9Moves p15_9Links 0) p15_9Stock 4 = true := p15_9RootAll
theorem p15_9Known : Known p15_9Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p13_9Lower) p7_9Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_9Lower : Lower p15_9Mask p15_9Stock p15_9Goal 5 := by
  apply lowerDag _ _ _ _ p15_9Autos _ _ _ p15_9Known _ p15_9Roots p15_9NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p15_9Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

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

def p10_10Mask : Word := 0x50140
abbrev p10_10Goal : Word := targetWord &&& p10_10Mask
def p10_10Stock := projectDAGStock p10_10Mask sBase [1, 3, 6, 8]
def p10_10Fact : Bound := (p10_10Mask,p10_10Stock,3,p10_10Goal)
def p10_10Witnesses := unpackWitnesses p10_10Stock []
def p10_10Cuts : List Bound := []
def p10_10Links : DagLinks := dagLookupLinks 0x20820804 0x74a4b05 6 3 4 3 0 4
def p10_10Data : Forest := fun i => decodeNode 1 5 0xa498a i
def p10_10States := dagTrace p10_10Mask p10_10Stock 2 p10_10Data
def p10_10MoveCert : List (DagMoveRecord 256) := []
def p10_10Moves := dagMoves p10_10MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_10Autos : DagMovesOK p10_10Mask p10_10Goal 256 p10_10Moves := dagMovesOfCheck (by decide +kernel)
def p10_10Sample : DagSample := (0x80481006,2)
def p10_10Tags := dagTraceTags p10_10Mask 2 (dagTagBases p10_10Stock 0x99 0x69 2) 2 p10_10Data
def p10_10Check := dagCheckNode p10_10Mask p10_10Goal none (dagKnownCloses p10_10Goal p10_10Cuts) 4 p10_10States p10_10Moves p10_10Links p10_10Sample p10_10Tags
def p10_10RootAt (token : Nat) : Bool :=
  let s := rootState p10_10Stock 2 token
  !dagAllowedRoot p10_10Witnesses s.2.1 || dagLocal p10_10Mask p10_10Goal none (dagKnownCloses p10_10Goal p10_10Cuts) s ||
  dagRef 4 p10_10States p10_10Moves p10_10Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_10RootAll_0 : treeBlock 0 16 p10_10RootAt = true := by decide +kernel
theorem p10_10RootAll : treeBlock 0 16 p10_10RootAt = true := p10_10RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_10NodeAll_0 : treeBlock 0 4 p10_10Check = true := by decide +kernel
theorem p10_10NodeAll : treeBlock 0 4 p10_10Check = true := p10_10NodeAll_0
theorem p10_10Roots : dagCheckRoots p10_10Mask p10_10Goal none (dagKnownCloses p10_10Goal p10_10Cuts) p10_10Witnesses (dagRef 4 p10_10States p10_10Moves p10_10Links 0) p10_10Stock 2 = true := p10_10RootAll
theorem p10_10Known : Known p10_10Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_10Lower : Lower p10_10Mask p10_10Stock p10_10Goal 3 := by
  apply lowerDag _ _ _ _ p10_10Autos _ _ _ p10_10Known _ p10_10Roots p10_10NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p11_10Mask : Word := 0x5014a
abbrev p11_10Goal : Word := targetWord &&& p11_10Mask
def p11_10Stock := projectDAGStock p11_10Mask sBase [0, 1, 3, 6, 8]
def p11_10Fact : Bound := (p11_10Mask,p11_10Stock,4,p11_10Goal)
def p11_10Witnesses := unpackWitnesses p11_10Stock []
def p11_10Cuts : List Bound := [p9_10Fact, p10_10Fact]
def p11_10Links : DagLinks := dagLookupLinks 0xccc3 0x171a0c 4 2 5 2 0 3
def p11_10Data : Forest := fun i => decodeNode 1 6 0x38a18 i
def p11_10States := dagTrace p11_10Mask p11_10Stock 3 p11_10Data
def p11_10MoveCert : List (DagMoveRecord 256) := []
def p11_10Moves := dagMoves p11_10MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_10Autos : DagMovesOK p11_10Mask p11_10Goal 256 p11_10Moves := dagMovesOfCheck (by decide +kernel)
def p11_10Sample : DagSample := (0x80480601018482001,4)
def p11_10Tags := dagTraceTags p11_10Mask 4 (dagTagBases p11_10Stock 0xa5a05 0x69906 4) 3 p11_10Data
def p11_10Check := dagCheckNode p11_10Mask p11_10Goal none (dagKnownCloses p11_10Goal p11_10Cuts) 3 p11_10States p11_10Moves p11_10Links p11_10Sample p11_10Tags
def p11_10RootAt (token : Nat) : Bool :=
  let s := rootState p11_10Stock 3 token
  !dagAllowedRoot p11_10Witnesses s.2.1 || dagLocal p11_10Mask p11_10Goal none (dagKnownCloses p11_10Goal p11_10Cuts) s ||
  dagRef 3 p11_10States p11_10Moves p11_10Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_10RootAll_0 : treeBlock 0 32 p11_10RootAt = true := by decide +kernel
theorem p11_10RootAll : treeBlock 0 32 p11_10RootAt = true := p11_10RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_10NodeAll_0 : treeBlock 0 3 p11_10Check = true := by decide +kernel
theorem p11_10NodeAll : treeBlock 0 3 p11_10Check = true := p11_10NodeAll_0
theorem p11_10Roots : dagCheckRoots p11_10Mask p11_10Goal none (dagKnownCloses p11_10Goal p11_10Cuts) p11_10Witnesses (dagRef 3 p11_10States p11_10Moves p11_10Links 0) p11_10Stock 3 = true := p11_10RootAll
theorem p11_10Known : Known p11_10Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p10_10Lower) p9_10Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_10Lower : Lower p11_10Mask p11_10Stock p11_10Goal 4 := by
  apply lowerDag _ _ _ _ p11_10Autos _ _ _ p11_10Known _ p11_10Roots p11_10NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p11_10Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p9_11Mask : Word := 0x5800b
abbrev p9_11Goal : Word := targetWord &&& p9_11Mask
def p9_11Stock := projectDAGStock p9_11Mask sBase [0, 3, 5, 6, 8]
def p9_11Fact : Bound := (p9_11Mask,p9_11Stock,4,p9_11Goal)
def p9_11Witnesses := unpackWitnesses p9_11Stock []
def p9_11Cuts : List Bound := [p9_10Fact]
def p9_11Links : DagLinks := dagLookupLinks 0x882 0x1d19 4 2 5 2 0 3
def p9_11Data : Forest := fun i => decodeNode 1 6 0xd32 i
def p9_11States := dagTrace p9_11Mask p9_11Stock 3 p9_11Data
def p9_11MoveCert : List (DagMoveRecord 256) := []
def p9_11Moves := dagMoves p9_11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_11Autos : DagMovesOK p9_11Mask p9_11Goal 256 p9_11Moves := dagMovesOfCheck (by decide +kernel)
def p9_11Sample : DagSample := (0x18040612080040600,4)
def p9_11Tags := dagTraceTags p9_11Mask 4 (dagTagBases p9_11Stock 0x4a14b 0xd202d 4) 3 p9_11Data
def p9_11Check := dagCheckNode p9_11Mask p9_11Goal none (dagKnownCloses p9_11Goal p9_11Cuts) 2 p9_11States p9_11Moves p9_11Links p9_11Sample p9_11Tags
def p9_11RootAt (token : Nat) : Bool :=
  let s := rootState p9_11Stock 3 token
  !dagAllowedRoot p9_11Witnesses s.2.1 || dagLocal p9_11Mask p9_11Goal none (dagKnownCloses p9_11Goal p9_11Cuts) s ||
  dagRef 2 p9_11States p9_11Moves p9_11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_11RootAll_0 : treeBlock 0 32 p9_11RootAt = true := by decide +kernel
theorem p9_11RootAll : treeBlock 0 32 p9_11RootAt = true := p9_11RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_11NodeAll_0 : treeBlock 0 2 p9_11Check = true := by decide +kernel
theorem p9_11NodeAll : treeBlock 0 2 p9_11Check = true := p9_11NodeAll_0
theorem p9_11Roots : dagCheckRoots p9_11Mask p9_11Goal none (dagKnownCloses p9_11Goal p9_11Cuts) p9_11Witnesses (dagRef 2 p9_11States p9_11Moves p9_11Links 0) p9_11Stock 3 = true := p9_11RootAll
theorem p9_11Known : Known p9_11Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p9_10Lower)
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
    rcases h with rfl <;> decide +kernel

def p10_11Mask : Word := 0x58160
abbrev p10_11Goal : Word := targetWord &&& p10_11Mask
def p10_11Stock := projectDAGStock p10_11Mask sBase [1, 3, 5, 6, 8]
def p10_11Fact : Bound := (p10_11Mask,p10_11Stock,4,p10_11Goal)
def p10_11Witnesses := unpackWitnesses p10_11Stock []
def p10_11Cuts : List Bound := [p10_10Fact]
def p10_11Links : DagLinks := dagLookupLinks 0x882 0x1d19 4 2 5 2 0 3
def p10_11Data : Forest := fun i => decodeNode 1 6 0xd32 i
def p10_11States := dagTrace p10_11Mask p10_11Stock 3 p10_11Data
def p10_11MoveCert : List (DagMoveRecord 256) := []
def p10_11Moves := dagMoves p10_11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_11Autos : DagMovesOK p10_11Mask p10_11Goal 256 p10_11Moves := dagMovesOfCheck (by decide +kernel)
def p10_11Sample : DagSample := (0x40181012080181005,4)
def p10_11Tags := dagTraceTags p10_11Mask 4 (dagTagBases p10_11Stock 0x4a14b 0xd202d 4) 3 p10_11Data
def p10_11Check := dagCheckNode p10_11Mask p10_11Goal none (dagKnownCloses p10_11Goal p10_11Cuts) 2 p10_11States p10_11Moves p10_11Links p10_11Sample p10_11Tags
def p10_11RootAt (token : Nat) : Bool :=
  let s := rootState p10_11Stock 3 token
  !dagAllowedRoot p10_11Witnesses s.2.1 || dagLocal p10_11Mask p10_11Goal none (dagKnownCloses p10_11Goal p10_11Cuts) s ||
  dagRef 2 p10_11States p10_11Moves p10_11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_11RootAll_0 : treeBlock 0 32 p10_11RootAt = true := by decide +kernel
theorem p10_11RootAll : treeBlock 0 32 p10_11RootAt = true := p10_11RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_11NodeAll_0 : treeBlock 0 2 p10_11Check = true := by decide +kernel
theorem p10_11NodeAll : treeBlock 0 2 p10_11Check = true := p10_11NodeAll_0
theorem p10_11Roots : dagCheckRoots p10_11Mask p10_11Goal none (dagKnownCloses p10_11Goal p10_11Cuts) p10_11Witnesses (dagRef 2 p10_11States p10_11Moves p10_11Links 0) p10_11Stock 3 = true := p10_11RootAll
theorem p10_11Known : Known p10_11Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p10_10Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_11Lower : Lower p10_11Mask p10_11Stock p10_11Goal 4 := by
  apply lowerDag _ _ _ _ p10_11Autos _ _ _ p10_11Known _ p10_11Roots p10_11NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p10_11Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p11_11Mask : Word := 0x5816b
abbrev p11_11Goal : Word := targetWord &&& p11_11Mask
def p11_11Stock := projectDAGStock p11_11Mask sBase [0, 1, 3, 5, 6, 8]
def p11_11Fact : Bound := (p11_11Mask,p11_11Stock,5,p11_11Goal)
def p11_11Witnesses := unpackWitnesses p11_11Stock []
def p11_11Cuts : List Bound := [p11_10Fact, p9_11Fact, p10_11Fact]
def p11_11Links : DagLinks := dagLookupLinks 0xcc61 0x9d4d34 4 2 6 2 0 3
def p11_11Data : Forest := fun i => decodeNode 1 7 0xecde8 i
def p11_11States := dagTrace p11_11Mask p11_11Stock 4 p11_11Data
def p11_11MoveCert : List (DagMoveRecord 256) := []
def p11_11Moves := dagMoves p11_11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_11Autos : DagMovesOK p11_11Mask p11_11Goal 256 p11_11Moves := dagMovesOfCheck (by decide +kernel)
def p11_11Sample : DagSample := (0x20120800406120803c0600,5)
def p11_11Tags := dagTraceTags p11_11Mask 5 (dagTagBases p11_11Stock 0x2881d809 0xba06805 5) 4 p11_11Data
def p11_11Check := dagCheckNode p11_11Mask p11_11Goal none (dagKnownCloses p11_11Goal p11_11Cuts) 3 p11_11States p11_11Moves p11_11Links p11_11Sample p11_11Tags
def p11_11RootAt (token : Nat) : Bool :=
  let s := rootState p11_11Stock 4 token
  !dagAllowedRoot p11_11Witnesses s.2.1 || dagLocal p11_11Mask p11_11Goal none (dagKnownCloses p11_11Goal p11_11Cuts) s ||
  dagRef 3 p11_11States p11_11Moves p11_11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_11RootAll_0 : treeBlock 0 64 p11_11RootAt = true := by decide +kernel
theorem p11_11RootAll : treeBlock 0 64 p11_11RootAt = true := p11_11RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_11NodeAll_0 : treeBlock 0 3 p11_11Check = true := by decide +kernel
theorem p11_11NodeAll : treeBlock 0 3 p11_11Check = true := p11_11NodeAll_0
theorem p11_11Roots : dagCheckRoots p11_11Mask p11_11Goal none (dagKnownCloses p11_11Goal p11_11Cuts) p11_11Witnesses (dagRef 3 p11_11States p11_11Moves p11_11Links 0) p11_11Stock 4 = true := p11_11RootAll
theorem p11_11Known : Known p11_11Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p10_11Lower) p9_11Lower) p11_10Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_11Lower : Lower p11_11Mask p11_11Stock p11_11Goal 5 := by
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
    rcases h with rfl | rfl | rfl <;> decide +kernel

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

def p13_10Mask : Word := 0x5280a
abbrev p13_10Goal : Word := targetWord &&& p13_10Mask
def p13_10Stock := projectDAGStock p13_10Mask sBase [0, 2, 3, 6, 8]
def p13_10Fact : Bound := (p13_10Mask,p13_10Stock,4,p13_10Goal)
def p13_10Witnesses := unpackWitnesses p13_10Stock []
def p13_10Cuts : List Bound := [p5_10Fact, p9_10Fact]
def p13_10Links : DagLinks := dagLookupLinks 0xccc3 0x165889 4 2 5 2 0 3
def p13_10Data : Forest := fun i => decodeNode 1 6 0x32892 i
def p13_10States := dagTrace p13_10Mask p13_10Stock 3 p13_10Data
def p13_10MoveCert : List (DagMoveRecord 256) := []
def p13_10Moves := dagMoves p13_10MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_10Autos : DagMovesOK p13_10Mask p13_10Goal 256 p13_10Moves := dagMovesOfCheck (by decide +kernel)
def p13_10Sample : DagSample := (0x5834060105804060d,4)
def p13_10Tags := dagTraceTags p13_10Mask 4 (dagTagBases p13_10Stock 0x96096 0x5a0a5 4) 3 p13_10Data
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
theorem p13_10Known : Known p13_10Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p9_10Lower) p5_10Lower)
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

def p15_10Mask : Word := 0x5294a
abbrev p15_10Goal : Word := targetWord &&& p15_10Mask
def p15_10Stock := projectDAGStock p15_10Mask sBase [0, 1, 2, 3, 6, 8]
def p15_10Fact : Bound := (p15_10Mask,p15_10Stock,5,p15_10Goal)
def p15_10Witnesses := unpackWitnesses p15_10Stock []
def p15_10Cuts : List Bound := [p7_10Fact, p13_10Fact, p11_10Fact]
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
theorem p15_10Known : Known p15_10Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p11_10Lower) p13_10Lower) p7_10Lower)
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
    rcases h with rfl | rfl | rfl <;> decide +kernel

def p5_11Mask : Word := 0x2c0b
abbrev p5_11Goal : Word := targetWord &&& p5_11Mask
def p5_11Stock := projectDAGStock p5_11Mask sBase [0, 2, 5, 6, 8]
def p5_11Fact : Bound := (p5_11Mask,p5_11Stock,4,p5_11Goal)
def p5_11Witnesses := unpackWitnesses p5_11Stock []
def p5_11Cuts : List Bound := [p5_9Fact, p5_10Fact]
def p5_11Links : DagLinks := dagLookupLinks 0xccc3 0x14d911 4 2 5 2 0 3
def p5_11Data : Forest := fun i => decodeNode 1 6 0x26922 i
def p5_11States := dagTrace p5_11Mask p5_11Stock 3 p5_11Data
def p5_11MoveCert : List (DagMoveRecord 256) := []
def p5_11Moves := dagMoves p5_11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5_11Autos : DagMovesOK p5_11Mask p5_11Goal 256 p5_11Moves := dagMovesOfCheck (by decide +kernel)
def p5_11Sample : DagSample := (0x18341400050340600,4)
def p5_11Tags := dagTraceTags p5_11Mask 4 (dagTagBases p5_11Stock 0xa05a5 0x90669 4) 3 p5_11Data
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
theorem p5_11Known : Known p5_11Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p5_10Lower) p5_9Lower)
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

def p13_11Mask : Word := 0x5ac0b
abbrev p13_11Goal : Word := targetWord &&& p13_11Mask
def p13_11Stock := projectDAGStock p13_11Mask sBase [0, 2, 3, 5, 6, 8]
def p13_11Fact : Bound := (p13_11Mask,p13_11Stock,6,p13_11Goal)
def p13_11Witnesses := unpackWitnesses p13_11Stock []
def p13_11Cuts : List Bound := [p13_9Fact, p13_10Fact, p5_11Fact, p9_11Fact, p5_9Fact, p9_10Fact]
def p13_11Links : DagLinks := dagLookupLinks 0x3b0760ec1d83b0760ec1d83b0741e43c0751ea0d41a8340e80cc390720621c41806f0de0b83702e05c0b81702d0da0b03602c05049c328a21be37c0e0d91ae25c0a8921a2140280100010 0x680a320698834cf1a640d310518010c0145e072fc517011bb145ac52c021601eaf1a54cd2965140409d8e4ccd2565123348d94440721c6903287c143cca9d650e01d6d9534c71903ac3285c142cca9503aa32a4c0ea40711c50831c3c1f9c0f8d07a603b2c1b940d8906a40331c178c0b8505a202b0c0f84078103a001b 11 5 11 6 0 6
def p13_11Data : Forest := fun i => decodeNode 6 17 0xa2cc694834a414520a23c510628758a360793c68833441942010106387b3439941ccd0d650681c371a18ca0c050632a299414074a6544b1c240e92ca08050432a180e8cca8503a281c171408c70307e003e001e800ec006e0036001a800cc005e002e0016800ac003e001e000e8006c0 i
def p13_11States := dagTrace p13_11Mask p13_11Stock 5 p13_11Data
def p13_11MoveCert : List (DagMoveRecord 256) := []
def p13_11Moves := dagMoves p13_11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_11Autos : DagMovesOK p13_11Mask p13_11Goal 256 p13_11Moves := dagMovesOfCheck (by decide +kernel)
def p13_11Sample : DagSample := (0x200d05004160f05000160d01848140d05804200f01804201208004060d0503c0600,15)
def p13_11Tags := dagTraceTags p13_11Mask 15 (dagTagBases p13_11Stock 0x238a20a83086494a28228a9 0x112d4d852050161ec10225 15) 5 p13_11Data
def p13_11Check := dagCheckNode p13_11Mask p13_11Goal none (dagKnownCloses p13_11Goal p13_11Cuts) 53 p13_11States p13_11Moves p13_11Links p13_11Sample p13_11Tags
def p13_11RootAt (token : Nat) : Bool :=
  let s := rootState p13_11Stock 5 token
  !dagAllowedRoot p13_11Witnesses s.2.1 || dagLocal p13_11Mask p13_11Goal none (dagKnownCloses p13_11Goal p13_11Cuts) s ||
  dagRef 53 p13_11States p13_11Moves p13_11Links 0 token s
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
theorem p13_11NodeAll_32 : treeBlock 32 16 p13_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_11NodeAll_48 : treeBlock 48 5 p13_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_11NodeAll_m1_0 : treeBlock 0 32 p13_11Check = true := @treeBlock_merge 0 16 16 p13_11Check p13_11NodeAll_0 p13_11NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_11NodeAll_m1_32 : treeBlock 32 21 p13_11Check = true := @treeBlock_merge 32 16 5 p13_11Check p13_11NodeAll_32 p13_11NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_11NodeAll_m2_0 : treeBlock 0 53 p13_11Check = true := @treeBlock_merge 0 32 21 p13_11Check p13_11NodeAll_m1_0 p13_11NodeAll_m1_32
theorem p13_11NodeAll : treeBlock 0 53 p13_11Check = true := p13_11NodeAll_m2_0
theorem p13_11Roots : dagCheckRoots p13_11Mask p13_11Goal none (dagKnownCloses p13_11Goal p13_11Cuts) p13_11Witnesses (dagRef 53 p13_11States p13_11Moves p13_11Links 0) p13_11Stock 5 = true := p13_11RootAll
theorem p13_11Known : Known p13_11Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p9_10Lower) p5_9Lower) p9_11Lower) p5_11Lower) p13_10Lower) p13_9Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_11Lower : Lower p13_11Mask p13_11Stock p13_11Goal 6 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p14_9Mask : Word := 0x4a520
abbrev p14_9Goal : Word := targetWord &&& p14_9Mask
def p14_9Stock := projectDAGStock p14_9Mask sBase [1, 2, 3, 5, 8]
def p14_9Fact : Bound := (p14_9Mask,p14_9Stock,4,p14_9Goal)
def p14_9Witnesses := unpackWitnesses p14_9Stock []
def p14_9Cuts : List Bound := [p6_9Fact]
def p14_9Links : DagLinks := dagLookupLinks 0x882 0x198b 4 2 5 2 0 3
def p14_9Data : Forest := fun i => decodeNode 1 6 0x996 i
def p14_9States := dagTrace p14_9Mask p14_9Stock 3 p14_9Data
def p14_9MoveCert : List (DagMoveRecord 256) := []
def p14_9Moves := dagMoves p14_9MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_9Autos : DagMovesOK p14_9Mask p14_9Goal 256 p14_9Moves := dagMovesOfCheck (by decide +kernel)
def p14_9Sample : DagSample := (0x5014140d04014140f,4)
def p14_9Tags := dagTraceTags p14_9Mask 4 (dagTagBases p14_9Stock 0x4b14a 0x2d0d2 4) 3 p14_9Data
def p14_9Check := dagCheckNode p14_9Mask p14_9Goal none (dagKnownCloses p14_9Goal p14_9Cuts) 2 p14_9States p14_9Moves p14_9Links p14_9Sample p14_9Tags
def p14_9RootAt (token : Nat) : Bool :=
  let s := rootState p14_9Stock 3 token
  !dagAllowedRoot p14_9Witnesses s.2.1 || dagLocal p14_9Mask p14_9Goal none (dagKnownCloses p14_9Goal p14_9Cuts) s ||
  dagRef 2 p14_9States p14_9Moves p14_9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_9RootAll_0 : treeBlock 0 32 p14_9RootAt = true := by decide +kernel
theorem p14_9RootAll : treeBlock 0 32 p14_9RootAt = true := p14_9RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_9NodeAll_0 : treeBlock 0 2 p14_9Check = true := by decide +kernel
theorem p14_9NodeAll : treeBlock 0 2 p14_9Check = true := p14_9NodeAll_0
theorem p14_9Roots : dagCheckRoots p14_9Mask p14_9Goal none (dagKnownCloses p14_9Goal p14_9Cuts) p14_9Witnesses (dagRef 2 p14_9States p14_9Moves p14_9Links 0) p14_9Stock 3 = true := p14_9RootAll
theorem p14_9Known : Known p14_9Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p6_9Lower)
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
    rcases h with rfl <;> decide +kernel

def p14_10Mask : Word := 0x52940
abbrev p14_10Goal : Word := targetWord &&& p14_10Mask
def p14_10Stock := projectDAGStock p14_10Mask sBase [1, 2, 3, 6, 8]
def p14_10Fact : Bound := (p14_10Mask,p14_10Stock,4,p14_10Goal)
def p14_10Witnesses := unpackWitnesses p14_10Stock []
def p14_10Cuts : List Bound := [p6_10Fact, p10_10Fact]
def p14_10Links : DagLinks := dagLookupLinks 0xccc3 0x165889 4 2 5 2 0 3
def p14_10Data : Forest := fun i => decodeNode 1 6 0x32892 i
def p14_10States := dagTrace p14_10Mask p14_10Stock 3 p14_10Data
def p14_10MoveCert : List (DagMoveRecord 256) := []
def p14_10Moves := dagMoves p14_10MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_10Autos : DagMovesOK p14_10Mask p14_10Goal 256 p14_10Moves := dagMovesOfCheck (by decide +kernel)
def p14_10Sample : DagSample := (0x5834100605818100d,4)
def p14_10Tags := dagTraceTags p14_10Mask 4 (dagTagBases p14_10Stock 0x96096 0x5a0a5 4) 3 p14_10Data
def p14_10Check := dagCheckNode p14_10Mask p14_10Goal none (dagKnownCloses p14_10Goal p14_10Cuts) 3 p14_10States p14_10Moves p14_10Links p14_10Sample p14_10Tags
def p14_10RootAt (token : Nat) : Bool :=
  let s := rootState p14_10Stock 3 token
  !dagAllowedRoot p14_10Witnesses s.2.1 || dagLocal p14_10Mask p14_10Goal none (dagKnownCloses p14_10Goal p14_10Cuts) s ||
  dagRef 3 p14_10States p14_10Moves p14_10Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_10RootAll_0 : treeBlock 0 32 p14_10RootAt = true := by decide +kernel
theorem p14_10RootAll : treeBlock 0 32 p14_10RootAt = true := p14_10RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_10NodeAll_0 : treeBlock 0 3 p14_10Check = true := by decide +kernel
theorem p14_10NodeAll : treeBlock 0 3 p14_10Check = true := p14_10NodeAll_0
theorem p14_10Roots : dagCheckRoots p14_10Mask p14_10Goal none (dagKnownCloses p14_10Goal p14_10Cuts) p14_10Witnesses (dagRef 3 p14_10States p14_10Moves p14_10Links 0) p14_10Stock 3 = true := p14_10RootAll
theorem p14_10Known : Known p14_10Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p10_10Lower) p6_10Lower)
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
    rcases h with rfl | rfl <;> decide +kernel

def p6_11Mask : Word := 0x2d60
abbrev p6_11Goal : Word := targetWord &&& p6_11Mask
def p6_11Stock := projectDAGStock p6_11Mask sBase [1, 2, 5, 6, 8]
def p6_11Fact : Bound := (p6_11Mask,p6_11Stock,4,p6_11Goal)
def p6_11Witnesses := unpackWitnesses p6_11Stock []
def p6_11Cuts : List Bound := [p6_9Fact, p6_10Fact]
def p6_11Links : DagLinks := dagLookupLinks 0xccc3 0x14d911 4 2 5 2 0 3
def p6_11Data : Forest := fun i => decodeNode 1 6 0x26922 i
def p6_11States := dagTrace p6_11Mask p6_11Stock 3 p6_11Data
def p6_11MoveCert : List (DagMoveRecord 256) := []
def p6_11Moves := dagMoves p6_11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6_11Autos : DagMovesOK p6_11Mask p6_11Goal 256 p6_11Moves := dagMovesOfCheck (by decide +kernel)
def p6_11Sample : DagSample := (0x40341405050341005,4)
def p6_11Tags := dagTraceTags p6_11Mask 4 (dagTagBases p6_11Stock 0xa05a5 0x90669 4) 3 p6_11Data
def p6_11Check := dagCheckNode p6_11Mask p6_11Goal none (dagKnownCloses p6_11Goal p6_11Cuts) 3 p6_11States p6_11Moves p6_11Links p6_11Sample p6_11Tags
def p6_11RootAt (token : Nat) : Bool :=
  let s := rootState p6_11Stock 3 token
  !dagAllowedRoot p6_11Witnesses s.2.1 || dagLocal p6_11Mask p6_11Goal none (dagKnownCloses p6_11Goal p6_11Cuts) s ||
  dagRef 3 p6_11States p6_11Moves p6_11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6_11RootAll_0 : treeBlock 0 32 p6_11RootAt = true := by decide +kernel
theorem p6_11RootAll : treeBlock 0 32 p6_11RootAt = true := p6_11RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6_11NodeAll_0 : treeBlock 0 3 p6_11Check = true := by decide +kernel
theorem p6_11NodeAll : treeBlock 0 3 p6_11Check = true := p6_11NodeAll_0
theorem p6_11Roots : dagCheckRoots p6_11Mask p6_11Goal none (dagKnownCloses p6_11Goal p6_11Cuts) p6_11Witnesses (dagRef 3 p6_11States p6_11Moves p6_11Links 0) p6_11Stock 3 = true := p6_11RootAll
theorem p6_11Known : Known p6_11Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p6_10Lower) p6_9Lower)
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
    rcases h with rfl | rfl <;> decide +kernel

def p14_11Mask : Word := 0x5ad60
abbrev p14_11Goal : Word := targetWord &&& p14_11Mask
def p14_11Stock := projectDAGStock p14_11Mask sBase [1, 2, 3, 5, 6, 8]
def p14_11Fact : Bound := (p14_11Mask,p14_11Stock,6,p14_11Goal)
def p14_11Witnesses := unpackWitnesses p14_11Stock []
def p14_11Cuts : List Bound := [p14_9Fact, p14_10Fact, p6_11Fact, p10_11Fact, p6_9Fact, p10_10Fact]
def p14_11Links : DagLinks := dagLookupLinks 0x3b0760ec1d83b0760ec1d83b0741e43c0751ea0d41a8340e80cc390720621c41806f0de0b83702e05c0b81702d0da0b03602c05049c328a21be37c0e0d91ae25c0a8921a2140280100010 0x680a320698834cf1a640d310518010c0145e072fc517011bb145ac52c021601eaf1a54cd2965140409d8e4ccd2565123348d94440721c6903287c143cca9d650e01d6d9534c71903ac3285c142cca9503aa32a4c0ea40711c50831c3c1f9c0f8d07a603b2c1b940d8906a40331c178c0b8505a202b0c0f84078103a001b 11 5 11 6 0 6
def p14_11Data : Forest := fun i => decodeNode 6 17 0xa2cc694834a414520a23c510628758a360793c68833441942010106387b3439941ccd0d650681c371a18ca0c050632a299414074a6544b1c240e92ca08050432a180e8cca8503a281c171408c70307e003e001e800ec006e0036001a800cc005e002e0016800ac003e001e000e8006c0 i
def p14_11States := dagTrace p14_11Mask p14_11Stock 5 p14_11Data
def p14_11MoveCert : List (DagMoveRecord 256) := []
def p14_11Moves := dagMoves p14_11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_11Autos : DagMovesOK p14_11Mask p14_11Goal 256 p14_11Moves := dagMovesOfCheck (by decide +kernel)
def p14_11Sample : DagSample := (0x200d05018160f05014160d04048140d05818200f04018201208018100d0503c1005,15)
def p14_11Tags := dagTraceTags p14_11Mask 15 (dagTagBases p14_11Stock 0x238a20a83086494a28228a9 0x112d4d852050161ec10225 15) 5 p14_11Data
def p14_11Check := dagCheckNode p14_11Mask p14_11Goal none (dagKnownCloses p14_11Goal p14_11Cuts) 53 p14_11States p14_11Moves p14_11Links p14_11Sample p14_11Tags
def p14_11RootAt (token : Nat) : Bool :=
  let s := rootState p14_11Stock 5 token
  !dagAllowedRoot p14_11Witnesses s.2.1 || dagLocal p14_11Mask p14_11Goal none (dagKnownCloses p14_11Goal p14_11Cuts) s ||
  dagRef 53 p14_11States p14_11Moves p14_11Links 0 token s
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
theorem p14_11NodeAll_48 : treeBlock 48 5 p14_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_11NodeAll_m1_0 : treeBlock 0 32 p14_11Check = true := @treeBlock_merge 0 16 16 p14_11Check p14_11NodeAll_0 p14_11NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_11NodeAll_m1_32 : treeBlock 32 21 p14_11Check = true := @treeBlock_merge 32 16 5 p14_11Check p14_11NodeAll_32 p14_11NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_11NodeAll_m2_0 : treeBlock 0 53 p14_11Check = true := @treeBlock_merge 0 32 21 p14_11Check p14_11NodeAll_m1_0 p14_11NodeAll_m1_32
theorem p14_11NodeAll : treeBlock 0 53 p14_11Check = true := p14_11NodeAll_m2_0
theorem p14_11Roots : dagCheckRoots p14_11Mask p14_11Goal none (dagKnownCloses p14_11Goal p14_11Cuts) p14_11Witnesses (dagRef 53 p14_11States p14_11Moves p14_11Links 0) p14_11Stock 5 = true := p14_11RootAll
theorem p14_11Known : Known p14_11Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p10_10Lower) p6_9Lower) p10_11Lower) p6_11Lower) p14_10Lower) p14_9Lower)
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p15_11Mask : Word := 0x5ad6b
abbrev p15_11Goal : Word := targetWord &&& p15_11Mask
def p15_11Stock := projectDAGStock p15_11Mask sBase [0, 1, 2, 3, 5, 6, 8]
def p15_11Fact : Bound := (p15_11Mask,p15_11Stock,7,p15_11Goal)
def p15_11Witnesses := unpackWitnesses p15_11Stock []
def p15_11Cuts : List Bound := [p15_9Fact, p11_11Fact, p15_10Fact, p7_9Fact, p13_11Fact, p14_11Fact, p7_10Fact]
def p15_11Links : DagLinks := dagLookupLinks 0x30c29a28844 0x2e3931c63e21b08b803c 6 3 10 3 0 4
def p15_11Data : Forest := fun i => decodeNode 3 13 0x31c98e11f00d805c01e0 i
def p15_11States := dagTrace p15_11Mask p15_11Stock 6 p15_11Data
def p15_11MoveCert : List (DagMoveRecord 256) := []
def p15_11Moves := dagMoves p15_11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_11Autos : DagMovesOK p15_11Mask p15_11Goal 256 p15_11Moves := dagMovesOfCheck (by decide +kernel)
def p15_11Sample : DagSample := (0x60008048140f01834140d05834200f018481601080041400,11)
def p15_11Tags := dagTraceTags p15_11Mask 11 (dagTagBases p15_11Stock 0xba00351163038000407 0x12211b14142459400488 11) 6 p15_11Data
def p15_11Check := dagCheckNode p15_11Mask p15_11Goal none (dagKnownCloses p15_11Goal p15_11Cuts) 6 p15_11States p15_11Moves p15_11Links p15_11Sample p15_11Tags
def p15_11RootAt (token : Nat) : Bool :=
  let s := rootState p15_11Stock 6 token
  !dagAllowedRoot p15_11Witnesses s.2.1 || dagLocal p15_11Mask p15_11Goal none (dagKnownCloses p15_11Goal p15_11Cuts) s ||
  dagRef 6 p15_11States p15_11Moves p15_11Links 0 token s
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
theorem p15_11NodeAll_0 : treeBlock 0 6 p15_11Check = true := by decide +kernel
theorem p15_11NodeAll : treeBlock 0 6 p15_11Check = true := p15_11NodeAll_0
theorem p15_11Roots : dagCheckRoots p15_11Mask p15_11Goal none (dagKnownCloses p15_11Goal p15_11Cuts) p15_11Witnesses (dagRef 6 p15_11States p15_11Moves p15_11Links 0) p15_11Stock 6 = true := p15_11RootAll
theorem p15_11Known : Known p15_11Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p7_10Lower) p14_11Lower) p13_11Lower) p7_9Lower) p15_10Lower) p11_11Lower) p15_9Lower)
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p21_9Mask : Word := 0x902409
abbrev p21_9Goal : Word := targetWord &&& p21_9Mask
def p21_9Stock := projectDAGStock p21_9Mask sBase [0, 2, 4, 5, 8]
def p21_9Fact : Bound := (p21_9Mask,p21_9Stock,4,p21_9Goal)
def p21_9Witnesses := unpackWitnesses p21_9Stock []
def p21_9Cuts : List Bound := [p5_9Fact]
def p21_9Links : DagLinks := dagLookupLinks 0x882 0x198b 4 2 5 2 0 3
def p21_9Data : Forest := fun i => decodeNode 1 6 0x996 i
def p21_9States := dagTrace p21_9Mask p21_9Stock 3 p21_9Data
def p21_9MoveCert : List (DagMoveRecord 256) := []
def p21_9Moves := dagMoves p21_9MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_9Autos : DagMovesOK p21_9Mask p21_9Goal 256 p21_9Moves := dagMovesOfCheck (by decide +kernel)
def p21_9Sample : DagSample := (0x5000140d018001414,4)
def p21_9Tags := dagTraceTags p21_9Mask 4 (dagTagBases p21_9Stock 0x4b14a 0x2d0d2 4) 3 p21_9Data
def p21_9Check := dagCheckNode p21_9Mask p21_9Goal none (dagKnownCloses p21_9Goal p21_9Cuts) 2 p21_9States p21_9Moves p21_9Links p21_9Sample p21_9Tags
def p21_9RootAt (token : Nat) : Bool :=
  let s := rootState p21_9Stock 3 token
  !dagAllowedRoot p21_9Witnesses s.2.1 || dagLocal p21_9Mask p21_9Goal none (dagKnownCloses p21_9Goal p21_9Cuts) s ||
  dagRef 2 p21_9States p21_9Moves p21_9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_9RootAll_0 : treeBlock 0 32 p21_9RootAt = true := by decide +kernel
theorem p21_9RootAll : treeBlock 0 32 p21_9RootAt = true := p21_9RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_9NodeAll_0 : treeBlock 0 2 p21_9Check = true := by decide +kernel
theorem p21_9NodeAll : treeBlock 0 2 p21_9Check = true := p21_9NodeAll_0
theorem p21_9Roots : dagCheckRoots p21_9Mask p21_9Goal none (dagKnownCloses p21_9Goal p21_9Cuts) p21_9Witnesses (dagRef 2 p21_9States p21_9Moves p21_9Links 0) p21_9Stock 3 = true := p21_9RootAll
theorem p21_9Known : Known p21_9Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p5_9Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_9Lower : Lower p21_9Mask p21_9Stock p21_9Goal 4 := by
  apply lowerDag _ _ _ _ p21_9Autos _ _ _ p21_9Known _ p21_9Roots p21_9NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p21_9Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p21_10Mask : Word := 0xa0280a
abbrev p21_10Goal : Word := targetWord &&& p21_10Mask
def p21_10Stock := projectDAGStock p21_10Mask sBase [0, 2, 4, 6, 8]
def p21_10Fact : Bound := (p21_10Mask,p21_10Stock,4,p21_10Goal)
def p21_10Witnesses := unpackWitnesses p21_10Stock []
def p21_10Cuts : List Bound := [p5_10Fact]
def p21_10Links : DagLinks := dagLookupLinks 0x882 0x198b 4 2 5 2 0 3
def p21_10Data : Forest := fun i => decodeNode 1 6 0x996 i
def p21_10States := dagTrace p21_10Mask p21_10Stock 3 p21_10Data
def p21_10MoveCert : List (DagMoveRecord 256) := []
def p21_10Moves := dagMoves p21_10MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_10Autos : DagMovesOK p21_10Mask p21_10Goal 256 p21_10Moves := dagMovesOfCheck (by decide +kernel)
def p21_10Sample : DagSample := (0x5804160d018041615,4)
def p21_10Tags := dagTraceTags p21_10Mask 4 (dagTagBases p21_10Stock 0x4b14a 0x2d0d2 4) 3 p21_10Data
def p21_10Check := dagCheckNode p21_10Mask p21_10Goal none (dagKnownCloses p21_10Goal p21_10Cuts) 2 p21_10States p21_10Moves p21_10Links p21_10Sample p21_10Tags
def p21_10RootAt (token : Nat) : Bool :=
  let s := rootState p21_10Stock 3 token
  !dagAllowedRoot p21_10Witnesses s.2.1 || dagLocal p21_10Mask p21_10Goal none (dagKnownCloses p21_10Goal p21_10Cuts) s ||
  dagRef 2 p21_10States p21_10Moves p21_10Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_10RootAll_0 : treeBlock 0 32 p21_10RootAt = true := by decide +kernel
theorem p21_10RootAll : treeBlock 0 32 p21_10RootAt = true := p21_10RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_10NodeAll_0 : treeBlock 0 2 p21_10Check = true := by decide +kernel
theorem p21_10NodeAll : treeBlock 0 2 p21_10Check = true := p21_10NodeAll_0
theorem p21_10Roots : dagCheckRoots p21_10Mask p21_10Goal none (dagKnownCloses p21_10Goal p21_10Cuts) p21_10Witnesses (dagRef 2 p21_10States p21_10Moves p21_10Links 0) p21_10Stock 3 = true := p21_10RootAll
theorem p21_10Known : Known p21_10Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p5_10Lower)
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
    rcases h with rfl <;> decide +kernel

def p21_11Mask : Word := 0xb02c0b
abbrev p21_11Goal : Word := targetWord &&& p21_11Mask
def p21_11Stock := projectDAGStock p21_11Mask sBase [0, 2, 4, 5, 6, 8]
def p21_11Fact : Bound := (p21_11Mask,p21_11Stock,5,p21_11Goal)
def p21_11Witnesses := unpackWitnesses p21_11Stock []
def p21_11Cuts : List Bound := [p21_9Fact, p5_11Fact, p21_10Fact]
def p21_11Links : DagLinks := dagLookupLinks 0xcc61 0xb1e41a023 4 2 10 2 0 3
def p21_11Data : Forest := fun i => decodeNode 1 11 0x18f41a846 i
def p21_11States := dagTrace p21_11Mask p21_11Stock 4 p21_11Data
def p21_11MoveCert : List (DagMoveRecord 256) := []
def p21_11Moves := dagMoves p21_11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_11Autos : DagMovesOK p21_11Mask p21_11Goal 256 p21_11Moves := dagMovesOfCheck (by decide +kernel)
def p21_11Sample : DagSample := (0x60d01800140d0185c1414,5)
def p21_11Tags := dagTraceTags p21_11Mask 5 (dagTagBases p21_11Stock 0x2c048e88 0x340280ba 5) 4 p21_11Data
def p21_11Check := dagCheckNode p21_11Mask p21_11Goal none (dagKnownCloses p21_11Goal p21_11Cuts) 3 p21_11States p21_11Moves p21_11Links p21_11Sample p21_11Tags
def p21_11RootAt (token : Nat) : Bool :=
  let s := rootState p21_11Stock 4 token
  !dagAllowedRoot p21_11Witnesses s.2.1 || dagLocal p21_11Mask p21_11Goal none (dagKnownCloses p21_11Goal p21_11Cuts) s ||
  dagRef 3 p21_11States p21_11Moves p21_11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_11RootAll_0 : treeBlock 0 64 p21_11RootAt = true := by decide +kernel
theorem p21_11RootAll : treeBlock 0 64 p21_11RootAt = true := p21_11RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_11NodeAll_0 : treeBlock 0 3 p21_11Check = true := by decide +kernel
theorem p21_11NodeAll : treeBlock 0 3 p21_11Check = true := p21_11NodeAll_0
theorem p21_11Roots : dagCheckRoots p21_11Mask p21_11Goal none (dagKnownCloses p21_11Goal p21_11Cuts) p21_11Witnesses (dagRef 3 p21_11States p21_11Moves p21_11Links 0) p21_11Stock 4 = true := p21_11RootAll
theorem p21_11Known : Known p21_11Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p21_10Lower) p5_11Lower) p21_9Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_11Lower : Lower p21_11Mask p21_11Stock p21_11Goal 5 := by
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
    rcases h with rfl | rfl | rfl <;> decide +kernel

def p29_10Mask : Word := 0xa5280a
abbrev p29_10Goal : Word := targetWord &&& p29_10Mask
def p29_10Stock := projectDAGStock p29_10Mask sBase [0, 2, 3, 4, 6, 8]
def p29_10Fact : Bound := (p29_10Mask,p29_10Stock,5,p29_10Goal)
def p29_10Witnesses := unpackWitnesses p29_10Stock []
def p29_10Cuts : List Bound := [p13_10Fact, p21_10Fact]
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
theorem p29_10Known : Known p29_10Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p21_10Lower) p13_10Lower)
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

def p29_11Mask : Word := 0xb5ac0b
abbrev p29_11Goal : Word := targetWord &&& p29_11Mask
def p29_11Stock := projectDAGStock p29_11Mask sBase [0, 2, 3, 4, 5, 6, 8]
def p29_11Fact : Bound := (p29_11Mask,p29_11Stock,7,p29_11Goal)
def p29_11Witnesses := unpackWitnesses p29_11Stock []
def p29_11Cuts : List Bound := [p21_11Fact, p13_11Fact, p29_10Fact, p21_9Fact, p5_11Fact, p25_10Fact, p9_11Fact, p13_9Fact, p21_10Fact]
def p29_11Links : DagLinks := dagLookupLinks 0x2d85b0b616c2d85b0b616c2d85b0b616c2d0d91b21642c0d71ac3582a8d329e9386704d19a1306604c09632865049190318a28c32842fcdc3b62684c89812e25a29d930a42444845081e33c0744e096619419821004 0x700437021b010f00e78ca39639db24dc0e74c6b9629c01ed8046e0736039a810d40e6a0733051a030c814620734c519b34c81a620d2f65158249c0e60caae63b6314ac135207660391008bd944a072ec696b1cb594480a2c651181caf1a540a29c6946209d954cca2505520118c0444ca21650f01c85943a0720050fe2079953a0a9c010e31c6f20358a19680c03c5c1a2c0a15c6ca6344d9b24ca5163a83143c191c0a4d05060082f1b14cd8906440291c140c0205c5020080c3b8419c10ae0037 11 4 11 6 0 5
def p29_11Data : Forest := fun i => decodeNode 6 17 0xca2b649431a9d8a4e07a7039301c900e3d8a19668c034601a2eca95650a6344d9424ca11c688028431a1f880e654732838151c044e01073283594160a0ac40432a201510c705c80262811a0080f040682028131b078d0366c1b290d8e86c50306418290c14060203c6c13360819040a4205010080b140202010ee0067002b800dc0 i
def p29_11States := dagTrace p29_11Mask p29_11Stock 6 p29_11Data
def p29_11MoveCert : List (DagMoveRecord 256) := []
def p29_11Moves := dagMoves p29_11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_11Autos : DagMovesOK p29_11Mask p29_11Goal 256 p29_11Moves := dagMovesOfCheck (by decide +kernel)
def p29_11Sample : DagSample := (0x500014120183c16010800006010804806120183406000503c160d0803c16150503414140185c2015,18)
def p29_11Tags := dagTraceTags p29_11Mask 18 (dagTagBases p29_11Stock 0x10e4a14046a1a40005d8ca0009227100 0x97021a1c7008c000002821d03709702 18) 6 p29_11Data
def p29_11Check := dagCheckNode p29_11Mask p29_11Goal none (dagKnownCloses p29_11Goal p29_11Cuts) 61 p29_11States p29_11Moves p29_11Links p29_11Sample p29_11Tags
def p29_11RootAt (token : Nat) : Bool :=
  let s := rootState p29_11Stock 6 token
  !dagAllowedRoot p29_11Witnesses s.2.1 || dagLocal p29_11Mask p29_11Goal none (dagKnownCloses p29_11Goal p29_11Cuts) s ||
  dagRef 61 p29_11States p29_11Moves p29_11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_11RootAll_0 : treeBlock 0 64 p29_11RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_11RootAll_64 : treeBlock 64 64 p29_11RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_11RootAll_m1_0 : treeBlock 0 128 p29_11RootAt = true := @treeBlock_merge 0 64 64 p29_11RootAt p29_11RootAll_0 p29_11RootAll_64
theorem p29_11RootAll : treeBlock 0 128 p29_11RootAt = true := p29_11RootAll_m1_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_11NodeAll_0 : treeBlock 0 16 p29_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_11NodeAll_16 : treeBlock 16 16 p29_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_11NodeAll_32 : treeBlock 32 16 p29_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_11NodeAll_48 : treeBlock 48 13 p29_11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_11NodeAll_m1_0 : treeBlock 0 32 p29_11Check = true := @treeBlock_merge 0 16 16 p29_11Check p29_11NodeAll_0 p29_11NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_11NodeAll_m1_32 : treeBlock 32 29 p29_11Check = true := @treeBlock_merge 32 16 13 p29_11Check p29_11NodeAll_32 p29_11NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_11NodeAll_m2_0 : treeBlock 0 61 p29_11Check = true := @treeBlock_merge 0 32 29 p29_11Check p29_11NodeAll_m1_0 p29_11NodeAll_m1_32
theorem p29_11NodeAll : treeBlock 0 61 p29_11Check = true := p29_11NodeAll_m2_0
theorem p29_11Roots : dagCheckRoots p29_11Mask p29_11Goal none (dagKnownCloses p29_11Goal p29_11Cuts) p29_11Witnesses (dagRef 61 p29_11States p29_11Moves p29_11Links 0) p29_11Stock 6 = true := p29_11RootAll
theorem p29_11Known : Known p29_11Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p21_10Lower) p13_9Lower) p9_11Lower) p25_10Lower) p5_11Lower) p21_9Lower) p29_10Lower) p13_11Lower) p21_11Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_11Lower : Lower p29_11Mask p29_11Stock p29_11Goal 7 := by
  apply lowerDag _ _ _ _ p29_11Autos _ _ _ p29_11Known _ p29_11Roots p29_11NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p29_11Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p31_11Mask : Word := 0xb5ad6b
abbrev p31_11Goal : Word := targetWord &&& p31_11Mask
def p31_11Stock := projectDAGStock p31_11Mask sBase [0, 1, 2, 3, 4, 5, 6, 8]
def p31_11Fact : Bound := (p31_11Mask,p31_11Stock,8,p31_11Goal)
def p31_11Witnesses := unpackWitnesses p31_11Stock []
def p31_11Cuts : List Bound := [p15_11Fact, p29_11Fact]
def p31_11Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p31_11Data : Forest := fun _ => (0,0)
def p31_11States := dagTrace p31_11Mask p31_11Stock 7 p31_11Data
def p31_11MoveCert : List (DagMoveRecord 256) := []
def p31_11Moves := dagMoves p31_11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_11Autos : DagMovesOK p31_11Mask p31_11Goal 256 p31_11Moves := dagMovesOfCheck (by decide +kernel)
def p31_11Sample : DagSample := (0,0)
def p31_11Tags : Nat → List DagSignals := fun _ => []
def p31_11Check := dagCheckNode p31_11Mask p31_11Goal none (dagKnownCloses p31_11Goal p31_11Cuts) 0 p31_11States p31_11Moves p31_11Links p31_11Sample p31_11Tags
def p31_11RootAt (token : Nat) : Bool :=
  let s := rootState p31_11Stock 7 token
  !dagAllowedRoot p31_11Witnesses s.2.1 || dagLocal p31_11Mask p31_11Goal none (dagKnownCloses p31_11Goal p31_11Cuts) s ||
  dagRef 0 p31_11States p31_11Moves p31_11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_11RootAll_0 : treeBlock 0 64 p31_11RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_11RootAll_64 : treeBlock 64 64 p31_11RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_11RootAll_128 : treeBlock 128 64 p31_11RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_11RootAll_192 : treeBlock 192 64 p31_11RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_11RootAll_m1_0 : treeBlock 0 128 p31_11RootAt = true := @treeBlock_merge 0 64 64 p31_11RootAt p31_11RootAll_0 p31_11RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_11RootAll_m1_128 : treeBlock 128 128 p31_11RootAt = true := @treeBlock_merge 128 64 64 p31_11RootAt p31_11RootAll_128 p31_11RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_11RootAll_m2_0 : treeBlock 0 256 p31_11RootAt = true := @treeBlock_merge 0 128 128 p31_11RootAt p31_11RootAll_m1_0 p31_11RootAll_m1_128
theorem p31_11RootAll : treeBlock 0 256 p31_11RootAt = true := p31_11RootAll_m2_0
theorem p31_11NodeAll : treeBlock 0 0 p31_11Check = true := rfl
theorem p31_11Roots : dagCheckRoots p31_11Mask p31_11Goal none (dagKnownCloses p31_11Goal p31_11Cuts) p31_11Witnesses (dagRef 0 p31_11States p31_11Moves p31_11Links 0) p31_11Stock 7 = true := p31_11RootAll
theorem p31_11Known : Known p31_11Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p29_11Lower) p15_11Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_11Lower : Lower p31_11Mask p31_11Stock p31_11Goal 8 := by
  apply lowerDag _ _ _ _ p31_11Autos _ _ _ p31_11Known _ p31_11Roots p31_11NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p31_11Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p27_10Mask : Word := 0xa5014a
abbrev p27_10Goal : Word := targetWord &&& p27_10Mask
def p27_10Stock := projectDAGStock p27_10Mask sBase [0, 1, 3, 4, 6, 8]
def p27_10Fact : Bound := (p27_10Mask,p27_10Stock,5,p27_10Goal)
def p27_10Witnesses := unpackWitnesses p27_10Stock []
def p27_10Cuts : List Bound := [p11_10Fact, p25_10Fact]
def p27_10Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p27_10Data : Forest := fun _ => (0,0)
def p27_10States := dagTrace p27_10Mask p27_10Stock 4 p27_10Data
def p27_10MoveCert : List (DagMoveRecord 256) := []
def p27_10Moves := dagMoves p27_10MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_10Autos : DagMovesOK p27_10Mask p27_10Goal 256 p27_10Moves := dagMovesOfCheck (by decide +kernel)
def p27_10Sample : DagSample := (0,0)
def p27_10Tags : Nat → List DagSignals := fun _ => []
def p27_10Check := dagCheckNode p27_10Mask p27_10Goal none (dagKnownCloses p27_10Goal p27_10Cuts) 0 p27_10States p27_10Moves p27_10Links p27_10Sample p27_10Tags
def p27_10RootAt (token : Nat) : Bool :=
  let s := rootState p27_10Stock 4 token
  !dagAllowedRoot p27_10Witnesses s.2.1 || dagLocal p27_10Mask p27_10Goal none (dagKnownCloses p27_10Goal p27_10Cuts) s ||
  dagRef 0 p27_10States p27_10Moves p27_10Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_10RootAll_0 : treeBlock 0 64 p27_10RootAt = true := by decide +kernel
theorem p27_10RootAll : treeBlock 0 64 p27_10RootAt = true := p27_10RootAll_0
theorem p27_10NodeAll : treeBlock 0 0 p27_10Check = true := rfl
theorem p27_10Roots : dagCheckRoots p27_10Mask p27_10Goal none (dagKnownCloses p27_10Goal p27_10Cuts) p27_10Witnesses (dagRef 0 p27_10States p27_10Moves p27_10Links 0) p27_10Stock 4 = true := p27_10RootAll
theorem p27_10Known : Known p27_10Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p25_10Lower) p11_10Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_10Lower : Lower p27_10Mask p27_10Stock p27_10Goal 5 := by
  apply lowerDag _ _ _ _ p27_10Autos _ _ _ p27_10Known _ p27_10Roots p27_10NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p27_10Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p17_12Mask : Word := 0xc0000c
abbrev p17_12Goal : Word := targetWord &&& p17_12Mask
def p17_12Stock := projectDAGStock p17_12Mask sBase [0, 4, 7, 8]
def p17_12Fact : Bound := (p17_12Mask,p17_12Stock,3,p17_12Goal)
def p17_12Witnesses := unpackWitnesses p17_12Stock []
def p17_12Cuts : List Bound := []
def p17_12Links : DagLinks := dagLookupLinks 0x20820804 0x74a4b05 6 3 4 3 0 4
def p17_12Data : Forest := fun i => decodeNode 1 5 0xa498a i
def p17_12States := dagTrace p17_12Mask p17_12Stock 2 p17_12Data
def p17_12MoveCert : List (DagMoveRecord 256) := []
def p17_12Moves := dagMoves p17_12MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p17_12Autos : DagMovesOK p17_12Mask p17_12Goal 256 p17_12Moves := dagMovesOfCheck (by decide +kernel)
def p17_12Sample : DagSample := (0xb05c0602,2)
def p17_12Tags := dagTraceTags p17_12Mask 2 (dagTagBases p17_12Stock 0x99 0x69 2) 2 p17_12Data
def p17_12Check := dagCheckNode p17_12Mask p17_12Goal none (dagKnownCloses p17_12Goal p17_12Cuts) 4 p17_12States p17_12Moves p17_12Links p17_12Sample p17_12Tags
def p17_12RootAt (token : Nat) : Bool :=
  let s := rootState p17_12Stock 2 token
  !dagAllowedRoot p17_12Witnesses s.2.1 || dagLocal p17_12Mask p17_12Goal none (dagKnownCloses p17_12Goal p17_12Cuts) s ||
  dagRef 4 p17_12States p17_12Moves p17_12Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p17_12RootAll_0 : treeBlock 0 16 p17_12RootAt = true := by decide +kernel
theorem p17_12RootAll : treeBlock 0 16 p17_12RootAt = true := p17_12RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p17_12NodeAll_0 : treeBlock 0 4 p17_12Check = true := by decide +kernel
theorem p17_12NodeAll : treeBlock 0 4 p17_12Check = true := p17_12NodeAll_0
theorem p17_12Roots : dagCheckRoots p17_12Mask p17_12Goal none (dagKnownCloses p17_12Goal p17_12Cuts) p17_12Witnesses (dagRef 4 p17_12States p17_12Moves p17_12Links 0) p17_12Stock 2 = true := p17_12RootAll
theorem p17_12Known : Known p17_12Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p17_12Lower : Lower p17_12Mask p17_12Stock p17_12Goal 3 := by
  apply lowerDag _ _ _ _ p17_12Autos _ _ _ p17_12Known _ p17_12Roots p17_12NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p18_12Mask : Word := 0xc00180
abbrev p18_12Goal : Word := targetWord &&& p18_12Mask
def p18_12Stock := projectDAGStock p18_12Mask sBase [1, 4, 7, 8]
def p18_12Fact : Bound := (p18_12Mask,p18_12Stock,3,p18_12Goal)
def p18_12Witnesses := unpackWitnesses p18_12Stock []
def p18_12Cuts : List Bound := []
def p18_12Links : DagLinks := dagLookupLinks 0x20820804 0x74a4b05 6 3 4 3 0 4
def p18_12Data : Forest := fun i => decodeNode 1 5 0xa498a i
def p18_12States := dagTrace p18_12Mask p18_12Stock 2 p18_12Data
def p18_12MoveCert : List (DagMoveRecord 256) := []
def p18_12Moves := dagMoves p18_12MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p18_12Autos : DagMovesOK p18_12Mask p18_12Goal 256 p18_12Moves := dagMovesOfCheck (by decide +kernel)
def p18_12Sample : DagSample := (0xb05c1007,2)
def p18_12Tags := dagTraceTags p18_12Mask 2 (dagTagBases p18_12Stock 0x99 0x69 2) 2 p18_12Data
def p18_12Check := dagCheckNode p18_12Mask p18_12Goal none (dagKnownCloses p18_12Goal p18_12Cuts) 4 p18_12States p18_12Moves p18_12Links p18_12Sample p18_12Tags
def p18_12RootAt (token : Nat) : Bool :=
  let s := rootState p18_12Stock 2 token
  !dagAllowedRoot p18_12Witnesses s.2.1 || dagLocal p18_12Mask p18_12Goal none (dagKnownCloses p18_12Goal p18_12Cuts) s ||
  dagRef 4 p18_12States p18_12Moves p18_12Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p18_12RootAll_0 : treeBlock 0 16 p18_12RootAt = true := by decide +kernel
theorem p18_12RootAll : treeBlock 0 16 p18_12RootAt = true := p18_12RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p18_12NodeAll_0 : treeBlock 0 4 p18_12Check = true := by decide +kernel
theorem p18_12NodeAll : treeBlock 0 4 p18_12Check = true := p18_12NodeAll_0
theorem p18_12Roots : dagCheckRoots p18_12Mask p18_12Goal none (dagKnownCloses p18_12Goal p18_12Cuts) p18_12Witnesses (dagRef 4 p18_12States p18_12Moves p18_12Links 0) p18_12Stock 2 = true := p18_12RootAll
theorem p18_12Known : Known p18_12Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p18_12Lower : Lower p18_12Mask p18_12Stock p18_12Goal 3 := by
  apply lowerDag _ _ _ _ p18_12Autos _ _ _ p18_12Known _ p18_12Roots p18_12NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p19_12Mask : Word := 0xc0018c
abbrev p19_12Goal : Word := targetWord &&& p19_12Mask
def p19_12Stock := projectDAGStock p19_12Mask sBase [0, 1, 4, 7, 8]
def p19_12Fact : Bound := (p19_12Mask,p19_12Stock,4,p19_12Goal)
def p19_12Witnesses := unpackWitnesses p19_12Stock []
def p19_12Cuts : List Bound := [p17_12Fact, p18_12Fact]
def p19_12Links : DagLinks := dagLookupLinks 0xccc3 0x171a0c 4 2 5 2 0 3
def p19_12Data : Forest := fun i => decodeNode 1 6 0x38a18 i
def p19_12States := dagTrace p19_12Mask p19_12Stock 3 p19_12Data
def p19_12MoveCert : List (DagMoveRecord 256) := []
def p19_12Moves := dagMoves p19_12MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_12Autos : DagMovesOK p19_12Mask p19_12Goal 256 p19_12Moves := dagMovesOfCheck (by decide +kernel)
def p19_12Sample : DagSample := (0xb05c06020185c2c02,4)
def p19_12Tags := dagTraceTags p19_12Mask 4 (dagTagBases p19_12Stock 0xa5a05 0x69906 4) 3 p19_12Data
def p19_12Check := dagCheckNode p19_12Mask p19_12Goal none (dagKnownCloses p19_12Goal p19_12Cuts) 3 p19_12States p19_12Moves p19_12Links p19_12Sample p19_12Tags
def p19_12RootAt (token : Nat) : Bool :=
  let s := rootState p19_12Stock 3 token
  !dagAllowedRoot p19_12Witnesses s.2.1 || dagLocal p19_12Mask p19_12Goal none (dagKnownCloses p19_12Goal p19_12Cuts) s ||
  dagRef 3 p19_12States p19_12Moves p19_12Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_12RootAll_0 : treeBlock 0 32 p19_12RootAt = true := by decide +kernel
theorem p19_12RootAll : treeBlock 0 32 p19_12RootAt = true := p19_12RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_12NodeAll_0 : treeBlock 0 3 p19_12Check = true := by decide +kernel
theorem p19_12NodeAll : treeBlock 0 3 p19_12Check = true := p19_12NodeAll_0
theorem p19_12Roots : dagCheckRoots p19_12Mask p19_12Goal none (dagKnownCloses p19_12Goal p19_12Cuts) p19_12Witnesses (dagRef 3 p19_12States p19_12Moves p19_12Links 0) p19_12Stock 3 = true := p19_12RootAll
theorem p19_12Known : Known p19_12Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p18_12Lower) p17_12Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_12Lower : Lower p19_12Mask p19_12Stock p19_12Goal 4 := by
  apply lowerDag _ _ _ _ p19_12Autos _ _ _ p19_12Known _ p19_12Roots p19_12NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p19_12Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p17_14Mask : Word := 0xe0000e
abbrev p17_14Goal : Word := targetWord &&& p17_14Mask
def p17_14Stock := projectDAGStock p17_14Mask sBase [0, 4, 6, 7, 8]
def p17_14Fact : Bound := (p17_14Mask,p17_14Stock,4,p17_14Goal)
def p17_14Witnesses := unpackWitnesses p17_14Stock []
def p17_14Cuts : List Bound := [p17_12Fact]
def p17_14Links : DagLinks := dagLookupLinks 0x882 0x1d19 4 2 5 2 0 3
def p17_14Data : Forest := fun i => decodeNode 1 6 0xd32 i
def p17_14States := dagTrace p17_14Mask p17_14Stock 3 p17_14Data
def p17_14MoveCert : List (DagMoveRecord 256) := []
def p17_14Moves := dagMoves p17_14MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p17_14Autos : DagMovesOK p17_14Mask p17_14Goal 256 p17_14Moves := dagMovesOfCheck (by decide +kernel)
def p17_14Sample : DagSample := (0x180806170b0080601,4)
def p17_14Tags := dagTraceTags p17_14Mask 4 (dagTagBases p17_14Stock 0x4a14b 0xd202d 4) 3 p17_14Data
def p17_14Check := dagCheckNode p17_14Mask p17_14Goal none (dagKnownCloses p17_14Goal p17_14Cuts) 2 p17_14States p17_14Moves p17_14Links p17_14Sample p17_14Tags
def p17_14RootAt (token : Nat) : Bool :=
  let s := rootState p17_14Stock 3 token
  !dagAllowedRoot p17_14Witnesses s.2.1 || dagLocal p17_14Mask p17_14Goal none (dagKnownCloses p17_14Goal p17_14Cuts) s ||
  dagRef 2 p17_14States p17_14Moves p17_14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p17_14RootAll_0 : treeBlock 0 32 p17_14RootAt = true := by decide +kernel
theorem p17_14RootAll : treeBlock 0 32 p17_14RootAt = true := p17_14RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p17_14NodeAll_0 : treeBlock 0 2 p17_14Check = true := by decide +kernel
theorem p17_14NodeAll : treeBlock 0 2 p17_14Check = true := p17_14NodeAll_0
theorem p17_14Roots : dagCheckRoots p17_14Mask p17_14Goal none (dagKnownCloses p17_14Goal p17_14Cuts) p17_14Witnesses (dagRef 2 p17_14States p17_14Moves p17_14Links 0) p17_14Stock 3 = true := p17_14RootAll
theorem p17_14Known : Known p17_14Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p17_12Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p17_14Lower : Lower p17_14Mask p17_14Stock p17_14Goal 4 := by
  apply lowerDag _ _ _ _ p17_14Autos _ _ _ p17_14Known _ p17_14Roots p17_14NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p17_14Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p18_14Mask : Word := 0xe001c0
abbrev p18_14Goal : Word := targetWord &&& p18_14Mask
def p18_14Stock := projectDAGStock p18_14Mask sBase [1, 4, 6, 7, 8]
def p18_14Fact : Bound := (p18_14Mask,p18_14Stock,4,p18_14Goal)
def p18_14Witnesses := unpackWitnesses p18_14Stock []
def p18_14Cuts : List Bound := [p18_12Fact]
def p18_14Links : DagLinks := dagLookupLinks 0x882 0x1d19 4 2 5 2 0 3
def p18_14Data : Forest := fun i => decodeNode 1 6 0xd32 i
def p18_14States := dagTrace p18_14Mask p18_14Stock 3 p18_14Data
def p18_14MoveCert : List (DagMoveRecord 256) := []
def p18_14Moves := dagMoves p18_14MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p18_14Autos : DagMovesOK p18_14Mask p18_14Goal 256 p18_14Moves := dagMovesOfCheck (by decide +kernel)
def p18_14Sample : DagSample := (0x401c10170b01c1006,4)
def p18_14Tags := dagTraceTags p18_14Mask 4 (dagTagBases p18_14Stock 0x4a14b 0xd202d 4) 3 p18_14Data
def p18_14Check := dagCheckNode p18_14Mask p18_14Goal none (dagKnownCloses p18_14Goal p18_14Cuts) 2 p18_14States p18_14Moves p18_14Links p18_14Sample p18_14Tags
def p18_14RootAt (token : Nat) : Bool :=
  let s := rootState p18_14Stock 3 token
  !dagAllowedRoot p18_14Witnesses s.2.1 || dagLocal p18_14Mask p18_14Goal none (dagKnownCloses p18_14Goal p18_14Cuts) s ||
  dagRef 2 p18_14States p18_14Moves p18_14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p18_14RootAll_0 : treeBlock 0 32 p18_14RootAt = true := by decide +kernel
theorem p18_14RootAll : treeBlock 0 32 p18_14RootAt = true := p18_14RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p18_14NodeAll_0 : treeBlock 0 2 p18_14Check = true := by decide +kernel
theorem p18_14NodeAll : treeBlock 0 2 p18_14Check = true := p18_14NodeAll_0
theorem p18_14Roots : dagCheckRoots p18_14Mask p18_14Goal none (dagKnownCloses p18_14Goal p18_14Cuts) p18_14Witnesses (dagRef 2 p18_14States p18_14Moves p18_14Links 0) p18_14Stock 3 = true := p18_14RootAll
theorem p18_14Known : Known p18_14Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p18_12Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p18_14Lower : Lower p18_14Mask p18_14Stock p18_14Goal 4 := by
  apply lowerDag _ _ _ _ p18_14Autos _ _ _ p18_14Known _ p18_14Roots p18_14NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p18_14Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p19_14Mask : Word := 0xe001ce
abbrev p19_14Goal : Word := targetWord &&& p19_14Mask
def p19_14Stock := projectDAGStock p19_14Mask sBase [0, 1, 4, 6, 7, 8]
def p19_14Fact : Bound := (p19_14Mask,p19_14Stock,5,p19_14Goal)
def p19_14Witnesses := unpackWitnesses p19_14Stock []
def p19_14Cuts : List Bound := [p19_12Fact, p17_14Fact, p18_14Fact]
def p19_14Links : DagLinks := dagLookupLinks 0xcc61 0x9d4d34 4 2 6 2 0 3
def p19_14Data : Forest := fun i => decodeNode 1 7 0xecde8 i
def p19_14States := dagTrace p19_14Mask p19_14Stock 4 p19_14Data
def p19_14MoveCert : List (DagMoveRecord 256) := []
def p19_14Moves := dagMoves p19_14MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_14Autos : DagMovesOK p19_14Mask p19_14Goal 256 p19_14Moves := dagMovesOfCheck (by decide +kernel)
def p19_14Sample : DagSample := (0x2c170b00806170b0540601,5)
def p19_14Tags := dagTraceTags p19_14Mask 5 (dagTagBases p19_14Stock 0x2881d809 0xba06805 5) 4 p19_14Data
def p19_14Check := dagCheckNode p19_14Mask p19_14Goal none (dagKnownCloses p19_14Goal p19_14Cuts) 3 p19_14States p19_14Moves p19_14Links p19_14Sample p19_14Tags
def p19_14RootAt (token : Nat) : Bool :=
  let s := rootState p19_14Stock 4 token
  !dagAllowedRoot p19_14Witnesses s.2.1 || dagLocal p19_14Mask p19_14Goal none (dagKnownCloses p19_14Goal p19_14Cuts) s ||
  dagRef 3 p19_14States p19_14Moves p19_14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_14RootAll_0 : treeBlock 0 64 p19_14RootAt = true := by decide +kernel
theorem p19_14RootAll : treeBlock 0 64 p19_14RootAt = true := p19_14RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_14NodeAll_0 : treeBlock 0 3 p19_14Check = true := by decide +kernel
theorem p19_14NodeAll : treeBlock 0 3 p19_14Check = true := p19_14NodeAll_0
theorem p19_14Roots : dagCheckRoots p19_14Mask p19_14Goal none (dagKnownCloses p19_14Goal p19_14Cuts) p19_14Witnesses (dagRef 3 p19_14States p19_14Moves p19_14Links 0) p19_14Stock 4 = true := p19_14RootAll
theorem p19_14Known : Known p19_14Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p18_14Lower) p17_14Lower) p19_12Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_14Lower : Lower p19_14Mask p19_14Stock p19_14Goal 5 := by
  apply lowerDag _ _ _ _ p19_14Autos _ _ _ p19_14Known _ p19_14Roots p19_14NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p19_14Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel

def p9_12Mask : Word := 0x6000c
abbrev p9_12Goal : Word := targetWord &&& p9_12Mask
def p9_12Stock := projectDAGStock p9_12Mask sBase [0, 3, 7, 8]
def p9_12Fact : Bound := (p9_12Mask,p9_12Stock,3,p9_12Goal)
def p9_12Witnesses := unpackWitnesses p9_12Stock []
def p9_12Cuts : List Bound := []
def p9_12Links : DagLinks := dagLookupLinks 0x20820804 0x74a4b05 6 3 4 3 0 4
def p9_12Data : Forest := fun i => decodeNode 1 5 0xa498a i
def p9_12States := dagTrace p9_12Mask p9_12Stock 2 p9_12Data
def p9_12MoveCert : List (DagMoveRecord 256) := []
def p9_12Moves := dagMoves p9_12MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_12Autos : DagMovesOK p9_12Mask p9_12Goal 256 p9_12Moves := dagMovesOfCheck (by decide +kernel)
def p9_12Sample : DagSample := (0x88480602,2)
def p9_12Tags := dagTraceTags p9_12Mask 2 (dagTagBases p9_12Stock 0x99 0x69 2) 2 p9_12Data
def p9_12Check := dagCheckNode p9_12Mask p9_12Goal none (dagKnownCloses p9_12Goal p9_12Cuts) 4 p9_12States p9_12Moves p9_12Links p9_12Sample p9_12Tags
def p9_12RootAt (token : Nat) : Bool :=
  let s := rootState p9_12Stock 2 token
  !dagAllowedRoot p9_12Witnesses s.2.1 || dagLocal p9_12Mask p9_12Goal none (dagKnownCloses p9_12Goal p9_12Cuts) s ||
  dagRef 4 p9_12States p9_12Moves p9_12Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_12RootAll_0 : treeBlock 0 16 p9_12RootAt = true := by decide +kernel
theorem p9_12RootAll : treeBlock 0 16 p9_12RootAt = true := p9_12RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_12NodeAll_0 : treeBlock 0 4 p9_12Check = true := by decide +kernel
theorem p9_12NodeAll : treeBlock 0 4 p9_12Check = true := p9_12NodeAll_0
theorem p9_12Roots : dagCheckRoots p9_12Mask p9_12Goal none (dagKnownCloses p9_12Goal p9_12Cuts) p9_12Witnesses (dagRef 4 p9_12States p9_12Moves p9_12Links 0) p9_12Stock 2 = true := p9_12RootAll
theorem p9_12Known : Known p9_12Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_12Lower : Lower p9_12Mask p9_12Stock p9_12Goal 3 := by
  apply lowerDag _ _ _ _ p9_12Autos _ _ _ p9_12Known _ p9_12Roots p9_12NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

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

def p11_12Mask : Word := 0x6018c
abbrev p11_12Goal : Word := targetWord &&& p11_12Mask
def p11_12Stock := projectDAGStock p11_12Mask sBase [0, 1, 3, 7, 8]
def p11_12Fact : Bound := (p11_12Mask,p11_12Stock,4,p11_12Goal)
def p11_12Witnesses := unpackWitnesses p11_12Stock []
def p11_12Cuts : List Bound := [p9_12Fact, p10_12Fact]
def p11_12Links : DagLinks := dagLookupLinks 0xccc3 0x171a0c 4 2 5 2 0 3
def p11_12Data : Forest := fun i => decodeNode 1 6 0x38a18 i
def p11_12States := dagTrace p11_12Mask p11_12Stock 3 p11_12Data
def p11_12MoveCert : List (DagMoveRecord 256) := []
def p11_12Moves := dagMoves p11_12MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_12Autos : DagMovesOK p11_12Mask p11_12Goal 256 p11_12Moves := dagMovesOfCheck (by decide +kernel)
def p11_12Sample : DagSample := (0x88480602018482202,4)
def p11_12Tags := dagTraceTags p11_12Mask 4 (dagTagBases p11_12Stock 0xa5a05 0x69906 4) 3 p11_12Data
def p11_12Check := dagCheckNode p11_12Mask p11_12Goal none (dagKnownCloses p11_12Goal p11_12Cuts) 3 p11_12States p11_12Moves p11_12Links p11_12Sample p11_12Tags
def p11_12RootAt (token : Nat) : Bool :=
  let s := rootState p11_12Stock 3 token
  !dagAllowedRoot p11_12Witnesses s.2.1 || dagLocal p11_12Mask p11_12Goal none (dagKnownCloses p11_12Goal p11_12Cuts) s ||
  dagRef 3 p11_12States p11_12Moves p11_12Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_12RootAll_0 : treeBlock 0 32 p11_12RootAt = true := by decide +kernel
theorem p11_12RootAll : treeBlock 0 32 p11_12RootAt = true := p11_12RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_12NodeAll_0 : treeBlock 0 3 p11_12Check = true := by decide +kernel
theorem p11_12NodeAll : treeBlock 0 3 p11_12Check = true := p11_12NodeAll_0
theorem p11_12Roots : dagCheckRoots p11_12Mask p11_12Goal none (dagKnownCloses p11_12Goal p11_12Cuts) p11_12Witnesses (dagRef 3 p11_12States p11_12Moves p11_12Links 0) p11_12Stock 3 = true := p11_12RootAll
theorem p11_12Known : Known p11_12Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p10_12Lower) p9_12Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_12Lower : Lower p11_12Mask p11_12Stock p11_12Goal 4 := by
  apply lowerDag _ _ _ _ p11_12Autos _ _ _ p11_12Known _ p11_12Roots p11_12NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p11_12Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p25_12Mask : Word := 0xc6000c
abbrev p25_12Goal : Word := targetWord &&& p25_12Mask
def p25_12Stock := projectDAGStock p25_12Mask sBase [0, 3, 4, 7, 8]
def p25_12Fact : Bound := (p25_12Mask,p25_12Stock,4,p25_12Goal)
def p25_12Witnesses := unpackWitnesses p25_12Stock []
def p25_12Cuts : List Bound := [p9_12Fact, p17_12Fact]
def p25_12Links : DagLinks := dagLookupLinks 0xccc3 0x165889 4 2 5 2 0 3
def p25_12Data : Forest := fun i => decodeNode 1 6 0x32892 i
def p25_12States := dagTrace p25_12Mask p25_12Stock 3 p25_12Data
def p25_12MoveCert : List (DagMoveRecord 256) := []
def p25_12Moves := dagMoves p25_12MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_12Autos : DagMovesOK p25_12Mask p25_12Goal 256 p25_12Moves := dagMovesOfCheck (by decide +kernel)
def p25_12Sample : DagSample := (0x88480602088080612,4)
def p25_12Tags := dagTraceTags p25_12Mask 4 (dagTagBases p25_12Stock 0x96096 0x5a0a5 4) 3 p25_12Data
def p25_12Check := dagCheckNode p25_12Mask p25_12Goal none (dagKnownCloses p25_12Goal p25_12Cuts) 3 p25_12States p25_12Moves p25_12Links p25_12Sample p25_12Tags
def p25_12RootAt (token : Nat) : Bool :=
  let s := rootState p25_12Stock 3 token
  !dagAllowedRoot p25_12Witnesses s.2.1 || dagLocal p25_12Mask p25_12Goal none (dagKnownCloses p25_12Goal p25_12Cuts) s ||
  dagRef 3 p25_12States p25_12Moves p25_12Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_12RootAll_0 : treeBlock 0 32 p25_12RootAt = true := by decide +kernel
theorem p25_12RootAll : treeBlock 0 32 p25_12RootAt = true := p25_12RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_12NodeAll_0 : treeBlock 0 3 p25_12Check = true := by decide +kernel
theorem p25_12NodeAll : treeBlock 0 3 p25_12Check = true := p25_12NodeAll_0
theorem p25_12Roots : dagCheckRoots p25_12Mask p25_12Goal none (dagKnownCloses p25_12Goal p25_12Cuts) p25_12Witnesses (dagRef 3 p25_12States p25_12Moves p25_12Links 0) p25_12Stock 3 = true := p25_12RootAll
theorem p25_12Known : Known p25_12Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p17_12Lower) p9_12Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_12Lower : Lower p25_12Mask p25_12Stock p25_12Goal 4 := by
  apply lowerDag _ _ _ _ p25_12Autos _ _ _ p25_12Known _ p25_12Roots p25_12NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p25_12Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p27_12Mask : Word := 0xc6018c
abbrev p27_12Goal : Word := targetWord &&& p27_12Mask
def p27_12Stock := projectDAGStock p27_12Mask sBase [0, 1, 3, 4, 7, 8]
def p27_12Fact : Bound := (p27_12Mask,p27_12Stock,5,p27_12Goal)
def p27_12Witnesses := unpackWitnesses p27_12Stock []
def p27_12Cuts : List Bound := [p11_12Fact, p25_12Fact, p19_12Fact]
def p27_12Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p27_12Data : Forest := fun _ => (0,0)
def p27_12States := dagTrace p27_12Mask p27_12Stock 4 p27_12Data
def p27_12MoveCert : List (DagMoveRecord 256) := []
def p27_12Moves := dagMoves p27_12MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_12Autos : DagMovesOK p27_12Mask p27_12Goal 256 p27_12Moves := dagMovesOfCheck (by decide +kernel)
def p27_12Sample : DagSample := (0,0)
def p27_12Tags : Nat → List DagSignals := fun _ => []
def p27_12Check := dagCheckNode p27_12Mask p27_12Goal none (dagKnownCloses p27_12Goal p27_12Cuts) 0 p27_12States p27_12Moves p27_12Links p27_12Sample p27_12Tags
def p27_12RootAt (token : Nat) : Bool :=
  let s := rootState p27_12Stock 4 token
  !dagAllowedRoot p27_12Witnesses s.2.1 || dagLocal p27_12Mask p27_12Goal none (dagKnownCloses p27_12Goal p27_12Cuts) s ||
  dagRef 0 p27_12States p27_12Moves p27_12Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_12RootAll_0 : treeBlock 0 64 p27_12RootAt = true := by decide +kernel
theorem p27_12RootAll : treeBlock 0 64 p27_12RootAt = true := p27_12RootAll_0
theorem p27_12NodeAll : treeBlock 0 0 p27_12Check = true := rfl
theorem p27_12Roots : dagCheckRoots p27_12Mask p27_12Goal none (dagKnownCloses p27_12Goal p27_12Cuts) p27_12Witnesses (dagRef 0 p27_12States p27_12Moves p27_12Links 0) p27_12Stock 4 = true := p27_12RootAll
theorem p27_12Known : Known p27_12Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p19_12Lower) p25_12Lower) p11_12Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_12Lower : Lower p27_12Mask p27_12Stock p27_12Goal 5 := by
  apply lowerDag _ _ _ _ p27_12Autos _ _ _ p27_12Known _ p27_12Roots p27_12NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p27_12Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel

def p9_14Mask : Word := 0x7000e
abbrev p9_14Goal : Word := targetWord &&& p9_14Mask
def p9_14Stock := projectDAGStock p9_14Mask sBase [0, 3, 6, 7, 8]
def p9_14Fact : Bound := (p9_14Mask,p9_14Stock,4,p9_14Goal)
def p9_14Witnesses := unpackWitnesses p9_14Stock []
def p9_14Cuts : List Bound := [p9_10Fact, p9_12Fact]
def p9_14Links : DagLinks := dagLookupLinks 0xccc3 0x14d911 4 2 5 2 0 3
def p9_14Data : Forest := fun i => decodeNode 1 6 0x26922 i
def p9_14States := dagTrace p9_14Mask p9_14Stock 3 p9_14Data
def p9_14MoveCert : List (DagMoveRecord 256) := []
def p9_14Moves := dagMoves p9_14MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_14Autos : DagMovesOK p9_14Mask p9_14Goal 256 p9_14Moves := dagMovesOfCheck (by decide +kernel)
def p9_14Sample : DagSample := (0x18482001080480601,4)
def p9_14Tags := dagTraceTags p9_14Mask 4 (dagTagBases p9_14Stock 0xa05a5 0x90669 4) 3 p9_14Data
def p9_14Check := dagCheckNode p9_14Mask p9_14Goal none (dagKnownCloses p9_14Goal p9_14Cuts) 3 p9_14States p9_14Moves p9_14Links p9_14Sample p9_14Tags
def p9_14RootAt (token : Nat) : Bool :=
  let s := rootState p9_14Stock 3 token
  !dagAllowedRoot p9_14Witnesses s.2.1 || dagLocal p9_14Mask p9_14Goal none (dagKnownCloses p9_14Goal p9_14Cuts) s ||
  dagRef 3 p9_14States p9_14Moves p9_14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_14RootAll_0 : treeBlock 0 32 p9_14RootAt = true := by decide +kernel
theorem p9_14RootAll : treeBlock 0 32 p9_14RootAt = true := p9_14RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_14NodeAll_0 : treeBlock 0 3 p9_14Check = true := by decide +kernel
theorem p9_14NodeAll : treeBlock 0 3 p9_14Check = true := p9_14NodeAll_0
theorem p9_14Roots : dagCheckRoots p9_14Mask p9_14Goal none (dagKnownCloses p9_14Goal p9_14Cuts) p9_14Witnesses (dagRef 3 p9_14States p9_14Moves p9_14Links 0) p9_14Stock 3 = true := p9_14RootAll
theorem p9_14Known : Known p9_14Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p9_12Lower) p9_10Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_14Lower : Lower p9_14Mask p9_14Stock p9_14Goal 4 := by
  apply lowerDag _ _ _ _ p9_14Autos _ _ _ p9_14Known _ p9_14Roots p9_14NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p9_14Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p25_14Mask : Word := 0xe7000e
abbrev p25_14Goal : Word := targetWord &&& p25_14Mask
def p25_14Stock := projectDAGStock p25_14Mask sBase [0, 3, 4, 6, 7, 8]
def p25_14Fact : Bound := (p25_14Mask,p25_14Stock,6,p25_14Goal)
def p25_14Witnesses := unpackWitnesses p25_14Stock []
def p25_14Cuts : List Bound := [p25_10Fact, p25_12Fact, p9_14Fact, p17_14Fact, p9_10Fact, p17_12Fact]
def p25_14Links : DagLinks := dagLookupLinks 0x3b0760ec1d83b0760ec1d83b0741e43c0751ea0d41a8340e80cc390720621c41806f0de0b83702e05c0b81702d0da0b03602c05049c328a21be37c0e0d91ae25c0a8921a2140280100010 0x680a320698834cf1a640d310518010c0145e072fc517011bb145ac52c021601eaf1a54cd2965140409d8e4ccd2565123348d94440721c6903287c143cca9d650e01d6d9534c71903ac3285c142cca9503aa32a4c0ea40711c50831c3c1f9c0f8d07a603b2c1b940d8906a40331c178c0b8505a202b0c0f84078103a001b 11 5 11 6 0 6
def p25_14Data : Forest := fun i => decodeNode 6 17 0xa2cc694834a414520a23c510628758a360793c68833441942010106387b3439941ccd0d650681c371a18ca0c050632a299414074a6544b1c240e92ca08050432a180e8cca8503a281c171408c70307e003e001e800ec006e0036001a800cc005e002e0016800ac003e001e000e8006c0 i
def p25_14States := dagTrace p25_14Mask p25_14Stock 5 p25_14Data
def p25_14MoveCert : List (DagMoveRecord 256) := []
def p25_14Moves := dagMoves p25_14MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_14Autos : DagMovesOK p25_14Mask p25_14Goal 256 p25_14Moves := dagMovesOfCheck (by decide +kernel)
def p25_14Sample : DagSample := (0x2c120800822150800422120185c2012088082c15018082c170b0080612080540601,15)
def p25_14Tags := dagTraceTags p25_14Mask 15 (dagTagBases p25_14Stock 0x238a20a83086494a28228a9 0x112d4d852050161ec10225 15) 5 p25_14Data
def p25_14Check := dagCheckNode p25_14Mask p25_14Goal none (dagKnownCloses p25_14Goal p25_14Cuts) 53 p25_14States p25_14Moves p25_14Links p25_14Sample p25_14Tags
def p25_14RootAt (token : Nat) : Bool :=
  let s := rootState p25_14Stock 5 token
  !dagAllowedRoot p25_14Witnesses s.2.1 || dagLocal p25_14Mask p25_14Goal none (dagKnownCloses p25_14Goal p25_14Cuts) s ||
  dagRef 53 p25_14States p25_14Moves p25_14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_14RootAll_0 : treeBlock 0 64 p25_14RootAt = true := by decide +kernel
theorem p25_14RootAll : treeBlock 0 64 p25_14RootAt = true := p25_14RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_14NodeAll_0 : treeBlock 0 16 p25_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_14NodeAll_16 : treeBlock 16 16 p25_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_14NodeAll_32 : treeBlock 32 16 p25_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_14NodeAll_48 : treeBlock 48 5 p25_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_14NodeAll_m1_0 : treeBlock 0 32 p25_14Check = true := @treeBlock_merge 0 16 16 p25_14Check p25_14NodeAll_0 p25_14NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_14NodeAll_m1_32 : treeBlock 32 21 p25_14Check = true := @treeBlock_merge 32 16 5 p25_14Check p25_14NodeAll_32 p25_14NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_14NodeAll_m2_0 : treeBlock 0 53 p25_14Check = true := @treeBlock_merge 0 32 21 p25_14Check p25_14NodeAll_m1_0 p25_14NodeAll_m1_32
theorem p25_14NodeAll : treeBlock 0 53 p25_14Check = true := p25_14NodeAll_m2_0
theorem p25_14Roots : dagCheckRoots p25_14Mask p25_14Goal none (dagKnownCloses p25_14Goal p25_14Cuts) p25_14Witnesses (dagRef 53 p25_14States p25_14Moves p25_14Links 0) p25_14Stock 5 = true := p25_14RootAll
theorem p25_14Known : Known p25_14Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p17_12Lower) p9_10Lower) p17_14Lower) p9_14Lower) p25_12Lower) p25_10Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_14Lower : Lower p25_14Mask p25_14Stock p25_14Goal 6 := by
  apply lowerDag _ _ _ _ p25_14Autos _ _ _ p25_14Known _ p25_14Roots p25_14NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p25_14Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p26_10Mask : Word := 0xa50140
abbrev p26_10Goal : Word := targetWord &&& p26_10Mask
def p26_10Stock := projectDAGStock p26_10Mask sBase [1, 3, 4, 6, 8]
def p26_10Fact : Bound := (p26_10Mask,p26_10Stock,4,p26_10Goal)
def p26_10Witnesses := unpackWitnesses p26_10Stock []
def p26_10Cuts : List Bound := [p10_10Fact]
def p26_10Links : DagLinks := dagLookupLinks 0x882 0x198b 4 2 5 2 0 3
def p26_10Data : Forest := fun i => decodeNode 1 6 0x996 i
def p26_10States := dagTrace p26_10Mask p26_10Stock 3 p26_10Data
def p26_10MoveCert : List (DagMoveRecord 256) := []
def p26_10Moves := dagMoves p26_10MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_10Autos : DagMovesOK p26_10Mask p26_10Goal 256 p26_10Moves := dagMovesOfCheck (by decide +kernel)
def p26_10Sample : DagSample := (0x80182012040182015,4)
def p26_10Tags := dagTraceTags p26_10Mask 4 (dagTagBases p26_10Stock 0x4b14a 0x2d0d2 4) 3 p26_10Data
def p26_10Check := dagCheckNode p26_10Mask p26_10Goal none (dagKnownCloses p26_10Goal p26_10Cuts) 2 p26_10States p26_10Moves p26_10Links p26_10Sample p26_10Tags
def p26_10RootAt (token : Nat) : Bool :=
  let s := rootState p26_10Stock 3 token
  !dagAllowedRoot p26_10Witnesses s.2.1 || dagLocal p26_10Mask p26_10Goal none (dagKnownCloses p26_10Goal p26_10Cuts) s ||
  dagRef 2 p26_10States p26_10Moves p26_10Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_10RootAll_0 : treeBlock 0 32 p26_10RootAt = true := by decide +kernel
theorem p26_10RootAll : treeBlock 0 32 p26_10RootAt = true := p26_10RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_10NodeAll_0 : treeBlock 0 2 p26_10Check = true := by decide +kernel
theorem p26_10NodeAll : treeBlock 0 2 p26_10Check = true := p26_10NodeAll_0
theorem p26_10Roots : dagCheckRoots p26_10Mask p26_10Goal none (dagKnownCloses p26_10Goal p26_10Cuts) p26_10Witnesses (dagRef 2 p26_10States p26_10Moves p26_10Links 0) p26_10Stock 3 = true := p26_10RootAll
theorem p26_10Known : Known p26_10Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p10_10Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_10Lower : Lower p26_10Mask p26_10Stock p26_10Goal 4 := by
  apply lowerDag _ _ _ _ p26_10Autos _ _ _ p26_10Known _ p26_10Roots p26_10NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p26_10Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p26_12Mask : Word := 0xc60180
abbrev p26_12Goal : Word := targetWord &&& p26_12Mask
def p26_12Stock := projectDAGStock p26_12Mask sBase [1, 3, 4, 7, 8]
def p26_12Fact : Bound := (p26_12Mask,p26_12Stock,4,p26_12Goal)
def p26_12Witnesses := unpackWitnesses p26_12Stock []
def p26_12Cuts : List Bound := [p10_12Fact, p18_12Fact]
def p26_12Links : DagLinks := dagLookupLinks 0xccc3 0x165889 4 2 5 2 0 3
def p26_12Data : Forest := fun i => decodeNode 1 6 0x32892 i
def p26_12States := dagTrace p26_12Mask p26_12Stock 3 p26_12Data
def p26_12MoveCert : List (DagMoveRecord 256) := []
def p26_12Moves := dagMoves p26_12MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_12Autos : DagMovesOK p26_12Mask p26_12Goal 256 p26_12Moves := dagMovesOfCheck (by decide +kernel)
def p26_12Sample : DagSample := (0x884810070881c1012,4)
def p26_12Tags := dagTraceTags p26_12Mask 4 (dagTagBases p26_12Stock 0x96096 0x5a0a5 4) 3 p26_12Data
def p26_12Check := dagCheckNode p26_12Mask p26_12Goal none (dagKnownCloses p26_12Goal p26_12Cuts) 3 p26_12States p26_12Moves p26_12Links p26_12Sample p26_12Tags
def p26_12RootAt (token : Nat) : Bool :=
  let s := rootState p26_12Stock 3 token
  !dagAllowedRoot p26_12Witnesses s.2.1 || dagLocal p26_12Mask p26_12Goal none (dagKnownCloses p26_12Goal p26_12Cuts) s ||
  dagRef 3 p26_12States p26_12Moves p26_12Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_12RootAll_0 : treeBlock 0 32 p26_12RootAt = true := by decide +kernel
theorem p26_12RootAll : treeBlock 0 32 p26_12RootAt = true := p26_12RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_12NodeAll_0 : treeBlock 0 3 p26_12Check = true := by decide +kernel
theorem p26_12NodeAll : treeBlock 0 3 p26_12Check = true := p26_12NodeAll_0
theorem p26_12Roots : dagCheckRoots p26_12Mask p26_12Goal none (dagKnownCloses p26_12Goal p26_12Cuts) p26_12Witnesses (dagRef 3 p26_12States p26_12Moves p26_12Links 0) p26_12Stock 3 = true := p26_12RootAll
theorem p26_12Known : Known p26_12Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p18_12Lower) p10_12Lower)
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
    rcases h with rfl | rfl <;> decide +kernel

def p10_14Mask : Word := 0x701c0
abbrev p10_14Goal : Word := targetWord &&& p10_14Mask
def p10_14Stock := projectDAGStock p10_14Mask sBase [1, 3, 6, 7, 8]
def p10_14Fact : Bound := (p10_14Mask,p10_14Stock,4,p10_14Goal)
def p10_14Witnesses := unpackWitnesses p10_14Stock []
def p10_14Cuts : List Bound := [p10_10Fact, p10_12Fact]
def p10_14Links : DagLinks := dagLookupLinks 0xccc3 0x14d911 4 2 5 2 0 3
def p10_14Data : Forest := fun i => decodeNode 1 6 0x26922 i
def p10_14States := dagTrace p10_14Mask p10_14Stock 3 p10_14Data
def p10_14MoveCert : List (DagMoveRecord 256) := []
def p10_14Moves := dagMoves p10_14MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_14Autos : DagMovesOK p10_14Mask p10_14Goal 256 p10_14Moves := dagMovesOfCheck (by decide +kernel)
def p10_14Sample : DagSample := (0x40482006080481006,4)
def p10_14Tags := dagTraceTags p10_14Mask 4 (dagTagBases p10_14Stock 0xa05a5 0x90669 4) 3 p10_14Data
def p10_14Check := dagCheckNode p10_14Mask p10_14Goal none (dagKnownCloses p10_14Goal p10_14Cuts) 3 p10_14States p10_14Moves p10_14Links p10_14Sample p10_14Tags
def p10_14RootAt (token : Nat) : Bool :=
  let s := rootState p10_14Stock 3 token
  !dagAllowedRoot p10_14Witnesses s.2.1 || dagLocal p10_14Mask p10_14Goal none (dagKnownCloses p10_14Goal p10_14Cuts) s ||
  dagRef 3 p10_14States p10_14Moves p10_14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_14RootAll_0 : treeBlock 0 32 p10_14RootAt = true := by decide +kernel
theorem p10_14RootAll : treeBlock 0 32 p10_14RootAt = true := p10_14RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_14NodeAll_0 : treeBlock 0 3 p10_14Check = true := by decide +kernel
theorem p10_14NodeAll : treeBlock 0 3 p10_14Check = true := p10_14NodeAll_0
theorem p10_14Roots : dagCheckRoots p10_14Mask p10_14Goal none (dagKnownCloses p10_14Goal p10_14Cuts) p10_14Witnesses (dagRef 3 p10_14States p10_14Moves p10_14Links 0) p10_14Stock 3 = true := p10_14RootAll
theorem p10_14Known : Known p10_14Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p10_12Lower) p10_10Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_14Lower : Lower p10_14Mask p10_14Stock p10_14Goal 4 := by
  apply lowerDag _ _ _ _ p10_14Autos _ _ _ p10_14Known _ p10_14Roots p10_14NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p10_14Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p26_14Mask : Word := 0xe701c0
abbrev p26_14Goal : Word := targetWord &&& p26_14Mask
def p26_14Stock := projectDAGStock p26_14Mask sBase [1, 3, 4, 6, 7, 8]
def p26_14Fact : Bound := (p26_14Mask,p26_14Stock,6,p26_14Goal)
def p26_14Witnesses := unpackWitnesses p26_14Stock []
def p26_14Cuts : List Bound := [p26_10Fact, p26_12Fact, p10_14Fact, p18_14Fact, p10_10Fact, p18_12Fact]
def p26_14Links : DagLinks := dagLookupLinks 0x3b0760ec1d83b0760ec1d83b0741e43c0751ea0d41a8340e80cc390720621c41806f0de0b83702e05c0b81702d0da0b03602c05049c328a21be37c0e0d91ae25c0a8921a2140280100010 0x680a320698834cf1a640d310518010c0145e072fc517011bb145ac52c021601eaf1a54cd2965140409d8e4ccd2565123348d94440721c6903287c143cca9d650e01d6d9534c71903ac3285c142cca9503aa32a4c0ea40711c50831c3c1f9c0f8d07a603b2c1b940d8906a40331c178c0b8505a202b0c0f84078103a001b 11 5 11 6 0 6
def p26_14Data : Forest := fun i => decodeNode 6 17 0xa2cc694834a414520a23c510628758a360793c68833441942010106387b3439941ccd0d650681c371a18ca0c050632a299414074a6544b1c240e92ca08050432a180e8cca8503a281c171408c70307e003e001e800ec006e0036001a800cc005e002e0016800ac003e001e000e8006c0 i
def p26_14States := dagTrace p26_14Mask p26_14Stock 5 p26_14Data
def p26_14MoveCert : List (DagMoveRecord 256) := []
def p26_14Moves := dagMoves p26_14MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_14Autos : DagMovesOK p26_14Mask p26_14Goal 256 p26_14Moves := dagMovesOfCheck (by decide +kernel)
def p26_14Sample : DagSample := (0x2c120801c22150801822120405c20120881c2c150401c2c170b01c1012080541006,15)
def p26_14Tags := dagTraceTags p26_14Mask 15 (dagTagBases p26_14Stock 0x238a20a83086494a28228a9 0x112d4d852050161ec10225 15) 5 p26_14Data
def p26_14Check := dagCheckNode p26_14Mask p26_14Goal none (dagKnownCloses p26_14Goal p26_14Cuts) 53 p26_14States p26_14Moves p26_14Links p26_14Sample p26_14Tags
def p26_14RootAt (token : Nat) : Bool :=
  let s := rootState p26_14Stock 5 token
  !dagAllowedRoot p26_14Witnesses s.2.1 || dagLocal p26_14Mask p26_14Goal none (dagKnownCloses p26_14Goal p26_14Cuts) s ||
  dagRef 53 p26_14States p26_14Moves p26_14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_14RootAll_0 : treeBlock 0 64 p26_14RootAt = true := by decide +kernel
theorem p26_14RootAll : treeBlock 0 64 p26_14RootAt = true := p26_14RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_14NodeAll_0 : treeBlock 0 16 p26_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_14NodeAll_16 : treeBlock 16 16 p26_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_14NodeAll_32 : treeBlock 32 16 p26_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_14NodeAll_48 : treeBlock 48 5 p26_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_14NodeAll_m1_0 : treeBlock 0 32 p26_14Check = true := @treeBlock_merge 0 16 16 p26_14Check p26_14NodeAll_0 p26_14NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_14NodeAll_m1_32 : treeBlock 32 21 p26_14Check = true := @treeBlock_merge 32 16 5 p26_14Check p26_14NodeAll_32 p26_14NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_14NodeAll_m2_0 : treeBlock 0 53 p26_14Check = true := @treeBlock_merge 0 32 21 p26_14Check p26_14NodeAll_m1_0 p26_14NodeAll_m1_32
theorem p26_14NodeAll : treeBlock 0 53 p26_14Check = true := p26_14NodeAll_m2_0
theorem p26_14Roots : dagCheckRoots p26_14Mask p26_14Goal none (dagKnownCloses p26_14Goal p26_14Cuts) p26_14Witnesses (dagRef 53 p26_14States p26_14Moves p26_14Links 0) p26_14Stock 5 = true := p26_14RootAll
theorem p26_14Known : Known p26_14Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p18_12Lower) p10_10Lower) p18_14Lower) p10_14Lower) p26_12Lower) p26_10Lower)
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
  · simp only [p26_14Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p27_14Mask : Word := 0xe701ce
abbrev p27_14Goal : Word := targetWord &&& p27_14Mask
def p27_14Stock := projectDAGStock p27_14Mask sBase [0, 1, 3, 4, 6, 7, 8]
def p27_14Fact : Bound := (p27_14Mask,p27_14Stock,7,p27_14Goal)
def p27_14Witnesses := unpackWitnesses p27_14Stock []
def p27_14Cuts : List Bound := [p27_10Fact, p19_14Fact, p27_12Fact, p11_10Fact, p25_14Fact, p26_14Fact, p11_12Fact]
def p27_14Links : DagLinks := dagLookupLinks 0x30c29a28844 0x2e3931c63e21b08b803c 6 3 10 3 0 4
def p27_14Data : Forest := fun i => decodeNode 3 13 0x31c98e11f00d805c01e0 i
def p27_14States := dagTrace p27_14Mask p27_14Stock 6 p27_14Data
def p27_14MoveCert : List (DagMoveRecord 256) := []
def p27_14Moves := dagMoves p27_14MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_14Autos : DagMovesOK p27_14Mask p27_14Goal 256 p27_14Moves := dagMovesOfCheck (by decide +kernel)
def p27_14Sample : DagSample := (0x6010b05c2015018482012088482c150185c22020b0082001,11)
def p27_14Tags := dagTraceTags p27_14Mask 11 (dagTagBases p27_14Stock 0xba00351163038000407 0x12211b14142459400488 11) 6 p27_14Data
def p27_14Check := dagCheckNode p27_14Mask p27_14Goal none (dagKnownCloses p27_14Goal p27_14Cuts) 6 p27_14States p27_14Moves p27_14Links p27_14Sample p27_14Tags
def p27_14RootAt (token : Nat) : Bool :=
  let s := rootState p27_14Stock 6 token
  !dagAllowedRoot p27_14Witnesses s.2.1 || dagLocal p27_14Mask p27_14Goal none (dagKnownCloses p27_14Goal p27_14Cuts) s ||
  dagRef 6 p27_14States p27_14Moves p27_14Links 0 token s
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_14NodeAll_0 : treeBlock 0 6 p27_14Check = true := by decide +kernel
theorem p27_14NodeAll : treeBlock 0 6 p27_14Check = true := p27_14NodeAll_0
theorem p27_14Roots : dagCheckRoots p27_14Mask p27_14Goal none (dagKnownCloses p27_14Goal p27_14Cuts) p27_14Witnesses (dagRef 6 p27_14States p27_14Moves p27_14Links 0) p27_14Stock 6 = true := p27_14RootAll
theorem p27_14Known : Known p27_14Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p11_12Lower) p26_14Lower) p25_14Lower) p11_10Lower) p27_12Lower) p19_14Lower) p27_10Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_14Lower : Lower p27_14Mask p27_14Stock p27_14Goal 7 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p17_13Mask : Word := 0xd0000d
abbrev p17_13Goal : Word := targetWord &&& p17_13Mask
def p17_13Stock := projectDAGStock p17_13Mask sBase [0, 4, 5, 7, 8]
def p17_13Fact : Bound := (p17_13Mask,p17_13Stock,4,p17_13Goal)
def p17_13Witnesses := unpackWitnesses p17_13Stock []
def p17_13Cuts : List Bound := [p17_12Fact]
def p17_13Links : DagLinks := dagLookupLinks 0x882 0x1d19 4 2 5 2 0 3
def p17_13Data : Forest := fun i => decodeNode 1 6 0xd32 i
def p17_13States := dagTrace p17_13Mask p17_13Stock 3 p17_13Data
def p17_13MoveCert : List (DagMoveRecord 256) := []
def p17_13Moves := dagMoves p17_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p17_13Autos : DagMovesOK p17_13Mask p17_13Goal 256 p17_13Moves := dagMovesOfCheck (by decide +kernel)
def p17_13Sample : DagSample := (0x180806170b0080600,4)
def p17_13Tags := dagTraceTags p17_13Mask 4 (dagTagBases p17_13Stock 0x4a14b 0xd202d 4) 3 p17_13Data
def p17_13Check := dagCheckNode p17_13Mask p17_13Goal none (dagKnownCloses p17_13Goal p17_13Cuts) 2 p17_13States p17_13Moves p17_13Links p17_13Sample p17_13Tags
def p17_13RootAt (token : Nat) : Bool :=
  let s := rootState p17_13Stock 3 token
  !dagAllowedRoot p17_13Witnesses s.2.1 || dagLocal p17_13Mask p17_13Goal none (dagKnownCloses p17_13Goal p17_13Cuts) s ||
  dagRef 2 p17_13States p17_13Moves p17_13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p17_13RootAll_0 : treeBlock 0 32 p17_13RootAt = true := by decide +kernel
theorem p17_13RootAll : treeBlock 0 32 p17_13RootAt = true := p17_13RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p17_13NodeAll_0 : treeBlock 0 2 p17_13Check = true := by decide +kernel
theorem p17_13NodeAll : treeBlock 0 2 p17_13Check = true := p17_13NodeAll_0
theorem p17_13Roots : dagCheckRoots p17_13Mask p17_13Goal none (dagKnownCloses p17_13Goal p17_13Cuts) p17_13Witnesses (dagRef 2 p17_13States p17_13Moves p17_13Links 0) p17_13Stock 3 = true := p17_13RootAll
theorem p17_13Known : Known p17_13Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p17_12Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p17_13Lower : Lower p17_13Mask p17_13Stock p17_13Goal 4 := by
  apply lowerDag _ _ _ _ p17_13Autos _ _ _ p17_13Known _ p17_13Roots p17_13NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p17_13Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p18_13Mask : Word := 0xd001a0
abbrev p18_13Goal : Word := targetWord &&& p18_13Mask
def p18_13Stock := projectDAGStock p18_13Mask sBase [1, 4, 5, 7, 8]
def p18_13Fact : Bound := (p18_13Mask,p18_13Stock,4,p18_13Goal)
def p18_13Witnesses := unpackWitnesses p18_13Stock []
def p18_13Cuts : List Bound := [p18_12Fact]
def p18_13Links : DagLinks := dagLookupLinks 0x882 0x1d19 4 2 5 2 0 3
def p18_13Data : Forest := fun i => decodeNode 1 6 0xd32 i
def p18_13States := dagTrace p18_13Mask p18_13Stock 3 p18_13Data
def p18_13MoveCert : List (DagMoveRecord 256) := []
def p18_13Moves := dagMoves p18_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p18_13Autos : DagMovesOK p18_13Mask p18_13Goal 256 p18_13Moves := dagMovesOfCheck (by decide +kernel)
def p18_13Sample : DagSample := (0x401c10170b01c1005,4)
def p18_13Tags := dagTraceTags p18_13Mask 4 (dagTagBases p18_13Stock 0x4a14b 0xd202d 4) 3 p18_13Data
def p18_13Check := dagCheckNode p18_13Mask p18_13Goal none (dagKnownCloses p18_13Goal p18_13Cuts) 2 p18_13States p18_13Moves p18_13Links p18_13Sample p18_13Tags
def p18_13RootAt (token : Nat) : Bool :=
  let s := rootState p18_13Stock 3 token
  !dagAllowedRoot p18_13Witnesses s.2.1 || dagLocal p18_13Mask p18_13Goal none (dagKnownCloses p18_13Goal p18_13Cuts) s ||
  dagRef 2 p18_13States p18_13Moves p18_13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p18_13RootAll_0 : treeBlock 0 32 p18_13RootAt = true := by decide +kernel
theorem p18_13RootAll : treeBlock 0 32 p18_13RootAt = true := p18_13RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p18_13NodeAll_0 : treeBlock 0 2 p18_13Check = true := by decide +kernel
theorem p18_13NodeAll : treeBlock 0 2 p18_13Check = true := p18_13NodeAll_0
theorem p18_13Roots : dagCheckRoots p18_13Mask p18_13Goal none (dagKnownCloses p18_13Goal p18_13Cuts) p18_13Witnesses (dagRef 2 p18_13States p18_13Moves p18_13Links 0) p18_13Stock 3 = true := p18_13RootAll
theorem p18_13Known : Known p18_13Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p18_12Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p18_13Lower : Lower p18_13Mask p18_13Stock p18_13Goal 4 := by
  apply lowerDag _ _ _ _ p18_13Autos _ _ _ p18_13Known _ p18_13Roots p18_13NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p18_13Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p19_13Mask : Word := 0xd001ad
abbrev p19_13Goal : Word := targetWord &&& p19_13Mask
def p19_13Stock := projectDAGStock p19_13Mask sBase [0, 1, 4, 5, 7, 8]
def p19_13Fact : Bound := (p19_13Mask,p19_13Stock,5,p19_13Goal)
def p19_13Witnesses := unpackWitnesses p19_13Stock []
def p19_13Cuts : List Bound := [p19_12Fact, p17_13Fact, p18_13Fact]
def p19_13Links : DagLinks := dagLookupLinks 0xcc61 0x9d4d34 4 2 6 2 0 3
def p19_13Data : Forest := fun i => decodeNode 1 7 0xecde8 i
def p19_13States := dagTrace p19_13Mask p19_13Stock 4 p19_13Data
def p19_13MoveCert : List (DagMoveRecord 256) := []
def p19_13Moves := dagMoves p19_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_13Autos : DagMovesOK p19_13Mask p19_13Goal 256 p19_13Moves := dagMovesOfCheck (by decide +kernel)
def p19_13Sample : DagSample := (0x2c170b00806170b0500600,5)
def p19_13Tags := dagTraceTags p19_13Mask 5 (dagTagBases p19_13Stock 0x2881d809 0xba06805 5) 4 p19_13Data
def p19_13Check := dagCheckNode p19_13Mask p19_13Goal none (dagKnownCloses p19_13Goal p19_13Cuts) 3 p19_13States p19_13Moves p19_13Links p19_13Sample p19_13Tags
def p19_13RootAt (token : Nat) : Bool :=
  let s := rootState p19_13Stock 4 token
  !dagAllowedRoot p19_13Witnesses s.2.1 || dagLocal p19_13Mask p19_13Goal none (dagKnownCloses p19_13Goal p19_13Cuts) s ||
  dagRef 3 p19_13States p19_13Moves p19_13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_13RootAll_0 : treeBlock 0 64 p19_13RootAt = true := by decide +kernel
theorem p19_13RootAll : treeBlock 0 64 p19_13RootAt = true := p19_13RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_13NodeAll_0 : treeBlock 0 3 p19_13Check = true := by decide +kernel
theorem p19_13NodeAll : treeBlock 0 3 p19_13Check = true := p19_13NodeAll_0
theorem p19_13Roots : dagCheckRoots p19_13Mask p19_13Goal none (dagKnownCloses p19_13Goal p19_13Cuts) p19_13Witnesses (dagRef 3 p19_13States p19_13Moves p19_13Links 0) p19_13Stock 4 = true := p19_13RootAll
theorem p19_13Known : Known p19_13Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p18_13Lower) p17_13Lower) p19_12Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_13Lower : Lower p19_13Mask p19_13Stock p19_13Goal 5 := by
  apply lowerDag _ _ _ _ p19_13Autos _ _ _ p19_13Known _ p19_13Roots p19_13NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p19_13Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel

def p9_13Mask : Word := 0x6800d
abbrev p9_13Goal : Word := targetWord &&& p9_13Mask
def p9_13Stock := projectDAGStock p9_13Mask sBase [0, 3, 5, 7, 8]
def p9_13Fact : Bound := (p9_13Mask,p9_13Stock,4,p9_13Goal)
def p9_13Witnesses := unpackWitnesses p9_13Stock []
def p9_13Cuts : List Bound := [p9_12Fact]
def p9_13Links : DagLinks := dagLookupLinks 0x882 0x1d19 4 2 5 2 0 3
def p9_13Data : Forest := fun i => decodeNode 1 6 0xd32 i
def p9_13States := dagTrace p9_13Mask p9_13Stock 3 p9_13Data
def p9_13MoveCert : List (DagMoveRecord 256) := []
def p9_13Moves := dagMoves p9_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_13Autos : DagMovesOK p9_13Mask p9_13Goal 256 p9_13Moves := dagMovesOfCheck (by decide +kernel)
def p9_13Sample : DagSample := (0x18080612088080600,4)
def p9_13Tags := dagTraceTags p9_13Mask 4 (dagTagBases p9_13Stock 0x4a14b 0xd202d 4) 3 p9_13Data
def p9_13Check := dagCheckNode p9_13Mask p9_13Goal none (dagKnownCloses p9_13Goal p9_13Cuts) 2 p9_13States p9_13Moves p9_13Links p9_13Sample p9_13Tags
def p9_13RootAt (token : Nat) : Bool :=
  let s := rootState p9_13Stock 3 token
  !dagAllowedRoot p9_13Witnesses s.2.1 || dagLocal p9_13Mask p9_13Goal none (dagKnownCloses p9_13Goal p9_13Cuts) s ||
  dagRef 2 p9_13States p9_13Moves p9_13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_13RootAll_0 : treeBlock 0 32 p9_13RootAt = true := by decide +kernel
theorem p9_13RootAll : treeBlock 0 32 p9_13RootAt = true := p9_13RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_13NodeAll_0 : treeBlock 0 2 p9_13Check = true := by decide +kernel
theorem p9_13NodeAll : treeBlock 0 2 p9_13Check = true := p9_13NodeAll_0
theorem p9_13Roots : dagCheckRoots p9_13Mask p9_13Goal none (dagKnownCloses p9_13Goal p9_13Cuts) p9_13Witnesses (dagRef 2 p9_13States p9_13Moves p9_13Links 0) p9_13Stock 3 = true := p9_13RootAll
theorem p9_13Known : Known p9_13Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p9_12Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_13Lower : Lower p9_13Mask p9_13Stock p9_13Goal 4 := by
  apply lowerDag _ _ _ _ p9_13Autos _ _ _ p9_13Known _ p9_13Roots p9_13NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p9_13Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p10_13Mask : Word := 0x681a0
abbrev p10_13Goal : Word := targetWord &&& p10_13Mask
def p10_13Stock := projectDAGStock p10_13Mask sBase [1, 3, 5, 7, 8]
def p10_13Fact : Bound := (p10_13Mask,p10_13Stock,4,p10_13Goal)
def p10_13Witnesses := unpackWitnesses p10_13Stock []
def p10_13Cuts : List Bound := [p10_12Fact]
def p10_13Links : DagLinks := dagLookupLinks 0x882 0x1d19 4 2 5 2 0 3
def p10_13Data : Forest := fun i => decodeNode 1 6 0xd32 i
def p10_13States := dagTrace p10_13Mask p10_13Stock 3 p10_13Data
def p10_13MoveCert : List (DagMoveRecord 256) := []
def p10_13Moves := dagMoves p10_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_13Autos : DagMovesOK p10_13Mask p10_13Goal 256 p10_13Moves := dagMovesOfCheck (by decide +kernel)
def p10_13Sample : DagSample := (0x401c10120881c1005,4)
def p10_13Tags := dagTraceTags p10_13Mask 4 (dagTagBases p10_13Stock 0x4a14b 0xd202d 4) 3 p10_13Data
def p10_13Check := dagCheckNode p10_13Mask p10_13Goal none (dagKnownCloses p10_13Goal p10_13Cuts) 2 p10_13States p10_13Moves p10_13Links p10_13Sample p10_13Tags
def p10_13RootAt (token : Nat) : Bool :=
  let s := rootState p10_13Stock 3 token
  !dagAllowedRoot p10_13Witnesses s.2.1 || dagLocal p10_13Mask p10_13Goal none (dagKnownCloses p10_13Goal p10_13Cuts) s ||
  dagRef 2 p10_13States p10_13Moves p10_13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_13RootAll_0 : treeBlock 0 32 p10_13RootAt = true := by decide +kernel
theorem p10_13RootAll : treeBlock 0 32 p10_13RootAt = true := p10_13RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_13NodeAll_0 : treeBlock 0 2 p10_13Check = true := by decide +kernel
theorem p10_13NodeAll : treeBlock 0 2 p10_13Check = true := p10_13NodeAll_0
theorem p10_13Roots : dagCheckRoots p10_13Mask p10_13Goal none (dagKnownCloses p10_13Goal p10_13Cuts) p10_13Witnesses (dagRef 2 p10_13States p10_13Moves p10_13Links 0) p10_13Stock 3 = true := p10_13RootAll
theorem p10_13Known : Known p10_13Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p10_12Lower)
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
    rcases h with rfl <;> decide +kernel

def p11_13Mask : Word := 0x681ad
abbrev p11_13Goal : Word := targetWord &&& p11_13Mask
def p11_13Stock := projectDAGStock p11_13Mask sBase [0, 1, 3, 5, 7, 8]
def p11_13Fact : Bound := (p11_13Mask,p11_13Stock,5,p11_13Goal)
def p11_13Witnesses := unpackWitnesses p11_13Stock []
def p11_13Cuts : List Bound := [p11_12Fact, p9_13Fact, p10_13Fact]
def p11_13Links : DagLinks := dagLookupLinks 0xcc61 0x9d4d34 4 2 6 2 0 3
def p11_13Data : Forest := fun i => decodeNode 1 7 0xecde8 i
def p11_13States := dagTrace p11_13Mask p11_13Stock 4 p11_13Data
def p11_13MoveCert : List (DagMoveRecord 256) := []
def p11_13Moves := dagMoves p11_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_13Autos : DagMovesOK p11_13Mask p11_13Goal 256 p11_13Moves := dagMovesOfCheck (by decide +kernel)
def p11_13Sample : DagSample := (0x22120880806120883c0600,5)
def p11_13Tags := dagTraceTags p11_13Mask 5 (dagTagBases p11_13Stock 0x2881d809 0xba06805 5) 4 p11_13Data
def p11_13Check := dagCheckNode p11_13Mask p11_13Goal none (dagKnownCloses p11_13Goal p11_13Cuts) 3 p11_13States p11_13Moves p11_13Links p11_13Sample p11_13Tags
def p11_13RootAt (token : Nat) : Bool :=
  let s := rootState p11_13Stock 4 token
  !dagAllowedRoot p11_13Witnesses s.2.1 || dagLocal p11_13Mask p11_13Goal none (dagKnownCloses p11_13Goal p11_13Cuts) s ||
  dagRef 3 p11_13States p11_13Moves p11_13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_13RootAll_0 : treeBlock 0 64 p11_13RootAt = true := by decide +kernel
theorem p11_13RootAll : treeBlock 0 64 p11_13RootAt = true := p11_13RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_13NodeAll_0 : treeBlock 0 3 p11_13Check = true := by decide +kernel
theorem p11_13NodeAll : treeBlock 0 3 p11_13Check = true := p11_13NodeAll_0
theorem p11_13Roots : dagCheckRoots p11_13Mask p11_13Goal none (dagKnownCloses p11_13Goal p11_13Cuts) p11_13Witnesses (dagRef 3 p11_13States p11_13Moves p11_13Links 0) p11_13Stock 4 = true := p11_13RootAll
theorem p11_13Known : Known p11_13Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p10_13Lower) p9_13Lower) p11_12Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_13Lower : Lower p11_13Mask p11_13Stock p11_13Goal 5 := by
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
    rcases h with rfl | rfl | rfl <;> decide +kernel

def p25_13Mask : Word := 0xd6800d
abbrev p25_13Goal : Word := targetWord &&& p25_13Mask
def p25_13Stock := projectDAGStock p25_13Mask sBase [0, 3, 4, 5, 7, 8]
def p25_13Fact : Bound := (p25_13Mask,p25_13Stock,5,p25_13Goal)
def p25_13Witnesses := unpackWitnesses p25_13Stock []
def p25_13Cuts : List Bound := [p25_12Fact, p9_13Fact, p17_13Fact]
def p25_13Links : DagLinks := dagLookupLinks 0xcc61 0x995131 4 2 6 2 0 3
def p25_13Data : Forest := fun i => decodeNode 1 7 0xcd1e2 i
def p25_13States := dagTrace p25_13Mask p25_13Stock 4 p25_13Data
def p25_13MoveCert : List (DagMoveRecord 256) := []
def p25_13Moves := dagMoves p25_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_13Autos : DagMovesOK p25_13Mask p25_13Goal 256 p25_13Moves := dagMovesOfCheck (by decide +kernel)
def p25_13Sample : DagSample := (0x6120180822020883c0600,5)
def p25_13Tags := dagTraceTags p25_13Mask 5 (dagTagBases p25_13Stock 0x20c1824d 0x326000d9 5) 4 p25_13Data
def p25_13Check := dagCheckNode p25_13Mask p25_13Goal none (dagKnownCloses p25_13Goal p25_13Cuts) 3 p25_13States p25_13Moves p25_13Links p25_13Sample p25_13Tags
def p25_13RootAt (token : Nat) : Bool :=
  let s := rootState p25_13Stock 4 token
  !dagAllowedRoot p25_13Witnesses s.2.1 || dagLocal p25_13Mask p25_13Goal none (dagKnownCloses p25_13Goal p25_13Cuts) s ||
  dagRef 3 p25_13States p25_13Moves p25_13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_13RootAll_0 : treeBlock 0 64 p25_13RootAt = true := by decide +kernel
theorem p25_13RootAll : treeBlock 0 64 p25_13RootAt = true := p25_13RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_13NodeAll_0 : treeBlock 0 3 p25_13Check = true := by decide +kernel
theorem p25_13NodeAll : treeBlock 0 3 p25_13Check = true := p25_13NodeAll_0
theorem p25_13Roots : dagCheckRoots p25_13Mask p25_13Goal none (dagKnownCloses p25_13Goal p25_13Cuts) p25_13Witnesses (dagRef 3 p25_13States p25_13Moves p25_13Links 0) p25_13Stock 4 = true := p25_13RootAll
theorem p25_13Known : Known p25_13Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p17_13Lower) p9_13Lower) p25_12Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_13Lower : Lower p25_13Mask p25_13Stock p25_13Goal 5 := by
  apply lowerDag _ _ _ _ p25_13Autos _ _ _ p25_13Known _ p25_13Roots p25_13NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p25_13Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel

def p27_13Mask : Word := 0xd681ad
abbrev p27_13Goal : Word := targetWord &&& p27_13Mask
def p27_13Stock := projectDAGStock p27_13Mask sBase [0, 1, 3, 4, 5, 7, 8]
def p27_13Fact : Bound := (p27_13Mask,p27_13Stock,6,p27_13Goal)
def p27_13Witnesses := unpackWitnesses p27_13Stock []
def p27_13Cuts : List Bound := [p27_12Fact, p11_13Fact, p19_13Fact, p25_13Fact]
def p27_13Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p27_13Data : Forest := fun _ => (0,0)
def p27_13States := dagTrace p27_13Mask p27_13Stock 5 p27_13Data
def p27_13MoveCert : List (DagMoveRecord 256) := []
def p27_13Moves := dagMoves p27_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_13Autos : DagMovesOK p27_13Mask p27_13Goal 256 p27_13Moves := dagMovesOfCheck (by decide +kernel)
def p27_13Sample : DagSample := (0,0)
def p27_13Tags : Nat → List DagSignals := fun _ => []
def p27_13Check := dagCheckNode p27_13Mask p27_13Goal none (dagKnownCloses p27_13Goal p27_13Cuts) 0 p27_13States p27_13Moves p27_13Links p27_13Sample p27_13Tags
def p27_13RootAt (token : Nat) : Bool :=
  let s := rootState p27_13Stock 5 token
  !dagAllowedRoot p27_13Witnesses s.2.1 || dagLocal p27_13Mask p27_13Goal none (dagKnownCloses p27_13Goal p27_13Cuts) s ||
  dagRef 0 p27_13States p27_13Moves p27_13Links 0 token s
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
theorem p27_13NodeAll : treeBlock 0 0 p27_13Check = true := rfl
theorem p27_13Roots : dagCheckRoots p27_13Mask p27_13Goal none (dagKnownCloses p27_13Goal p27_13Cuts) p27_13Witnesses (dagRef 0 p27_13States p27_13Moves p27_13Links 0) p27_13Stock 5 = true := p27_13RootAll
theorem p27_13Known : Known p27_13Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p25_13Lower) p19_13Lower) p11_13Lower) p27_12Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_13Lower : Lower p27_13Mask p27_13Stock p27_13Goal 6 := by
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
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

def p9_15Mask : Word := 0x7800f
abbrev p9_15Goal : Word := targetWord &&& p9_15Mask
def p9_15Stock := projectDAGStock p9_15Mask sBase [0, 3, 5, 6, 7, 8]
def p9_15Fact : Bound := (p9_15Mask,p9_15Stock,5,p9_15Goal)
def p9_15Witnesses := unpackWitnesses p9_15Stock []
def p9_15Cuts : List Bound := [p9_11Fact, p9_14Fact, p9_13Fact]
def p9_15Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p9_15Data : Forest := fun _ => (0,0)
def p9_15States := dagTrace p9_15Mask p9_15Stock 4 p9_15Data
def p9_15MoveCert : List (DagMoveRecord 256) := []
def p9_15Moves := dagMoves p9_15MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_15Autos : DagMovesOK p9_15Mask p9_15Goal 256 p9_15Moves := dagMovesOfCheck (by decide +kernel)
def p9_15Sample : DagSample := (0,0)
def p9_15Tags : Nat → List DagSignals := fun _ => []
def p9_15Check := dagCheckNode p9_15Mask p9_15Goal none (dagKnownCloses p9_15Goal p9_15Cuts) 0 p9_15States p9_15Moves p9_15Links p9_15Sample p9_15Tags
def p9_15RootAt (token : Nat) : Bool :=
  let s := rootState p9_15Stock 4 token
  !dagAllowedRoot p9_15Witnesses s.2.1 || dagLocal p9_15Mask p9_15Goal none (dagKnownCloses p9_15Goal p9_15Cuts) s ||
  dagRef 0 p9_15States p9_15Moves p9_15Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_15RootAll_0 : treeBlock 0 64 p9_15RootAt = true := by decide +kernel
theorem p9_15RootAll : treeBlock 0 64 p9_15RootAt = true := p9_15RootAll_0
theorem p9_15NodeAll : treeBlock 0 0 p9_15Check = true := rfl
theorem p9_15Roots : dagCheckRoots p9_15Mask p9_15Goal none (dagKnownCloses p9_15Goal p9_15Cuts) p9_15Witnesses (dagRef 0 p9_15States p9_15Moves p9_15Links 0) p9_15Stock 4 = true := p9_15RootAll
theorem p9_15Known : Known p9_15Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p9_13Lower) p9_14Lower) p9_11Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_15Lower : Lower p9_15Mask p9_15Stock p9_15Goal 5 := by
  apply lowerDag _ _ _ _ p9_15Autos _ _ _ p9_15Known _ p9_15Roots p9_15NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p9_15Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel

def p25_15Mask : Word := 0xf7800f
abbrev p25_15Goal : Word := targetWord &&& p25_15Mask
def p25_15Stock := projectDAGStock p25_15Mask sBase [0, 3, 4, 5, 6, 7, 8]
def p25_15Fact : Bound := (p25_15Mask,p25_15Stock,7,p25_15Goal)
def p25_15Witnesses := unpackWitnesses p25_15Stock []
def p25_15Cuts : List Bound := [p25_13Fact, p25_14Fact, p25_12Fact, p17_13Fact, p9_15Fact, p9_11Fact, p25_10Fact, p9_13Fact]
def p25_15Links : DagLinks := dagLookupLinks 0x5c0b81702e05c0b81702e05c0b81702e05c0b81702e05b1b61686c8d81ae3586b0560aa350691511a2140678ce19c12925049190318a28c3284304600c00800f4de0ba2704dc5a9332642b19512824c48cce396628439825004 0x7e020fc071f80e3f62876020e8041e00e3d0107c648f4071e8143a01c78020e00a1db103a31472032e0045b8143602468068cc0a1b3143563468068cc0d193143162061258bc0756008ae01c5ac68ac0a1631a2b02844038a4ca1080e283344e638780415496296205063c9407520089d0104e6387004101942601c4a6688c071219a20030460508a4b10b10203253e63a780a8e8141c01e36c80698a0c9a01803c2e068580a0ae1c1431c2787048cd8899a100311e052380746e1c0c92c16c5428cd8499a0832a0e062180a4280e8401c060ee081d8083a80073 11 4 12 7 0 5
def p25_15Data : Forest := fun i => decodeNode 6 18 0x628b0c92502890042162078c51e01978045e028718a19634600d180345d8a16620564b1201d480711634418d0f0283e4b0a62028c78a31c2407083341ccd060281a4b0562014c94531d140a85028140785640118a04340100f04034100a04c380cc703c3808cd82334080c42029080742c38064b0162a04cd8133404ca81031040a4101d040701077001d80075001cc0 i
def p25_15States := dagTrace p25_15Mask p25_15Stock 6 p25_15Data
def p25_15MoveCert : List (DagMoveRecord 256) := []
def p25_15Moves := dagMoves p25_15MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_15Autos : DagMovesOK p25_15Mask p25_15Goal 256 p25_15Moves := dagMovesOfCheck (by decide +kernel)
def p25_15Sample : DagSample := (0xb04806150b00420170884806120800406020180406170b054220f0b0082015088082c1401800200f,18)
def p25_15Tags := dagTraceTags p25_15Mask 18 (dagTagBases p25_15Stock 0x27100010a18a900011d41948c1048e2a 0x11702a83b048110000280a41a1651702 18) 6 p25_15Data
def p25_15Check := dagCheckNode p25_15Mask p25_15Goal none (dagKnownCloses p25_15Goal p25_15Cuts) 64 p25_15States p25_15Moves p25_15Links p25_15Sample p25_15Tags
def p25_15RootAt (token : Nat) : Bool :=
  let s := rootState p25_15Stock 6 token
  !dagAllowedRoot p25_15Witnesses s.2.1 || dagLocal p25_15Mask p25_15Goal none (dagKnownCloses p25_15Goal p25_15Cuts) s ||
  dagRef 64 p25_15States p25_15Moves p25_15Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_15RootAll_0 : treeBlock 0 64 p25_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_15RootAll_64 : treeBlock 64 64 p25_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_15RootAll_m1_0 : treeBlock 0 128 p25_15RootAt = true := @treeBlock_merge 0 64 64 p25_15RootAt p25_15RootAll_0 p25_15RootAll_64
theorem p25_15RootAll : treeBlock 0 128 p25_15RootAt = true := p25_15RootAll_m1_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_15NodeAll_0 : treeBlock 0 16 p25_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_15NodeAll_16 : treeBlock 16 16 p25_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_15NodeAll_32 : treeBlock 32 16 p25_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_15NodeAll_48 : treeBlock 48 16 p25_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_15NodeAll_m1_0 : treeBlock 0 32 p25_15Check = true := @treeBlock_merge 0 16 16 p25_15Check p25_15NodeAll_0 p25_15NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_15NodeAll_m1_32 : treeBlock 32 32 p25_15Check = true := @treeBlock_merge 32 16 16 p25_15Check p25_15NodeAll_32 p25_15NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_15NodeAll_m2_0 : treeBlock 0 64 p25_15Check = true := @treeBlock_merge 0 32 32 p25_15Check p25_15NodeAll_m1_0 p25_15NodeAll_m1_32
theorem p25_15NodeAll : treeBlock 0 64 p25_15Check = true := p25_15NodeAll_m2_0
theorem p25_15Roots : dagCheckRoots p25_15Mask p25_15Goal none (dagKnownCloses p25_15Goal p25_15Cuts) p25_15Witnesses (dagRef 64 p25_15States p25_15Moves p25_15Links 0) p25_15Stock 6 = true := p25_15RootAll
theorem p25_15Known : Known p25_15Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p9_13Lower) p25_10Lower) p9_11Lower) p9_15Lower) p17_13Lower) p25_12Lower) p25_14Lower) p25_13Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_15Lower : Lower p25_15Mask p25_15Stock p25_15Goal 7 := by
  apply lowerDag _ _ _ _ p25_15Autos _ _ _ p25_15Known _ p25_15Roots p25_15NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p25_15Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p26_13Mask : Word := 0xd681a0
abbrev p26_13Goal : Word := targetWord &&& p26_13Mask
def p26_13Stock := projectDAGStock p26_13Mask sBase [1, 3, 4, 5, 7, 8]
def p26_13Fact : Bound := (p26_13Mask,p26_13Stock,5,p26_13Goal)
def p26_13Witnesses := unpackWitnesses p26_13Stock []
def p26_13Cuts : List Bound := [p26_12Fact, p10_13Fact, p18_13Fact]
def p26_13Links : DagLinks := dagLookupLinks 0xcc61 0x995131 4 2 6 2 0 3
def p26_13Data : Forest := fun i => decodeNode 1 7 0xcd1e2 i
def p26_13States := dagTrace p26_13Mask p26_13Stock 4 p26_13Data
def p26_13MoveCert : List (DagMoveRecord 256) := []
def p26_13Moves := dagMoves p26_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_13Autos : DagMovesOK p26_13Mask p26_13Goal 256 p26_13Moves := dagMovesOfCheck (by decide +kernel)
def p26_13Sample : DagSample := (0x10120401c22070883c1005,5)
def p26_13Tags := dagTraceTags p26_13Mask 5 (dagTagBases p26_13Stock 0x20c1824d 0x326000d9 5) 4 p26_13Data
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
theorem p26_13Known : Known p26_13Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p18_13Lower) p10_13Lower) p26_12Lower)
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

def p10_15Mask : Word := 0x781e0
abbrev p10_15Goal : Word := targetWord &&& p10_15Mask
def p10_15Stock := projectDAGStock p10_15Mask sBase [1, 3, 5, 6, 7, 8]
def p10_15Fact : Bound := (p10_15Mask,p10_15Stock,5,p10_15Goal)
def p10_15Witnesses := unpackWitnesses p10_15Stock []
def p10_15Cuts : List Bound := [p10_11Fact, p10_14Fact, p10_13Fact]
def p10_15Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p10_15Data : Forest := fun _ => (0,0)
def p10_15States := dagTrace p10_15Mask p10_15Stock 4 p10_15Data
def p10_15MoveCert : List (DagMoveRecord 256) := []
def p10_15Moves := dagMoves p10_15MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_15Autos : DagMovesOK p10_15Mask p10_15Goal 256 p10_15Moves := dagMovesOfCheck (by decide +kernel)
def p10_15Sample : DagSample := (0,0)
def p10_15Tags : Nat → List DagSignals := fun _ => []
def p10_15Check := dagCheckNode p10_15Mask p10_15Goal none (dagKnownCloses p10_15Goal p10_15Cuts) 0 p10_15States p10_15Moves p10_15Links p10_15Sample p10_15Tags
def p10_15RootAt (token : Nat) : Bool :=
  let s := rootState p10_15Stock 4 token
  !dagAllowedRoot p10_15Witnesses s.2.1 || dagLocal p10_15Mask p10_15Goal none (dagKnownCloses p10_15Goal p10_15Cuts) s ||
  dagRef 0 p10_15States p10_15Moves p10_15Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_15RootAll_0 : treeBlock 0 64 p10_15RootAt = true := by decide +kernel
theorem p10_15RootAll : treeBlock 0 64 p10_15RootAt = true := p10_15RootAll_0
theorem p10_15NodeAll : treeBlock 0 0 p10_15Check = true := rfl
theorem p10_15Roots : dagCheckRoots p10_15Mask p10_15Goal none (dagKnownCloses p10_15Goal p10_15Cuts) p10_15Witnesses (dagRef 0 p10_15States p10_15Moves p10_15Links 0) p10_15Stock 4 = true := p10_15RootAll
theorem p10_15Known : Known p10_15Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p10_13Lower) p10_14Lower) p10_11Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_15Lower : Lower p10_15Mask p10_15Stock p10_15Goal 5 := by
  apply lowerDag _ _ _ _ p10_15Autos _ _ _ p10_15Known _ p10_15Roots p10_15NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p10_15Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel

def p26_15Mask : Word := 0xf781e0
abbrev p26_15Goal : Word := targetWord &&& p26_15Mask
def p26_15Stock := projectDAGStock p26_15Mask sBase [1, 3, 4, 5, 6, 7, 8]
def p26_15Fact : Bound := (p26_15Mask,p26_15Stock,7,p26_15Goal)
def p26_15Witnesses := unpackWitnesses p26_15Stock []
def p26_15Cuts : List Bound := [p26_13Fact, p26_14Fact, p26_12Fact, p18_13Fact, p10_15Fact, p10_11Fact, p26_10Fact, p10_13Fact]
def p26_15Links : DagLinks := dagLookupLinks 0x5c0b81702e05c0b81702e05c0b81702e05c0b81702e05b1b61686c8d81ae3586b0560aa350691511a2140678ce19c12925049190318a28c3284304600c00800f4de0ba2704dc5a9332642b19512824c48cce396628439825004 0x7e020fc071f80e3f62876020e8041e00e3d0107c648f4071e8143a01c78020e00a1db103a31472032e0045b8143602468068cc0a1b3143563468068cc0d193143162061258bc0756008ae01c5ac68ac0a1631a2b02844038a4ca1080e283344e638780415496296205063c9407520089d0104e6387004101942601c4a6688c071219a20030460508a4b10b10203253e63a780a8e8141c01e36c80698a0c9a01803c2e068580a0ae1c1431c2787048cd8899a100311e052380746e1c0c92c16c5428cd8499a0832a0e062180a4280e8401c060ee081d8083a80073 11 4 12 7 0 5
def p26_15Data : Forest := fun i => decodeNode 6 18 0x628b0c92502890042162078c51e01978045e028718a19634600d180345d8a16620564b1201d480711634418d0f0283e4b0a62028c78a31c2407083341ccd060281a4b0562014c94531d140a85028140785640118a04340100f04034100a04c380cc703c3808cd82334080c42029080742c38064b0162a04cd8133404ca81031040a4101d040701077001d80075001cc0 i
def p26_15States := dagTrace p26_15Mask p26_15Stock 6 p26_15Data
def p26_15MoveCert : List (DagMoveRecord 256) := []
def p26_15Moves := dagMoves p26_15MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_15Autos : DagMovesOK p26_15Mask p26_15Goal 256 p26_15Moves := dagMovesOfCheck (by decide +kernel)
def p26_15Sample : DagSample := (0xb04810150b01820170884810120801810070401810170b054220f0b01c20150881c2c1404014200f,18)
def p26_15Tags := dagTraceTags p26_15Mask 18 (dagTagBases p26_15Stock 0x27100010a18a900011d41948c1048e2a 0x11702a83b048110000280a41a1651702 18) 6 p26_15Data
def p26_15Check := dagCheckNode p26_15Mask p26_15Goal none (dagKnownCloses p26_15Goal p26_15Cuts) 64 p26_15States p26_15Moves p26_15Links p26_15Sample p26_15Tags
def p26_15RootAt (token : Nat) : Bool :=
  let s := rootState p26_15Stock 6 token
  !dagAllowedRoot p26_15Witnesses s.2.1 || dagLocal p26_15Mask p26_15Goal none (dagKnownCloses p26_15Goal p26_15Cuts) s ||
  dagRef 64 p26_15States p26_15Moves p26_15Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_15RootAll_0 : treeBlock 0 64 p26_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_15RootAll_64 : treeBlock 64 64 p26_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_15RootAll_m1_0 : treeBlock 0 128 p26_15RootAt = true := @treeBlock_merge 0 64 64 p26_15RootAt p26_15RootAll_0 p26_15RootAll_64
theorem p26_15RootAll : treeBlock 0 128 p26_15RootAt = true := p26_15RootAll_m1_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_15NodeAll_0 : treeBlock 0 16 p26_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_15NodeAll_16 : treeBlock 16 16 p26_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_15NodeAll_32 : treeBlock 32 16 p26_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_15NodeAll_48 : treeBlock 48 16 p26_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_15NodeAll_m1_0 : treeBlock 0 32 p26_15Check = true := @treeBlock_merge 0 16 16 p26_15Check p26_15NodeAll_0 p26_15NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_15NodeAll_m1_32 : treeBlock 32 32 p26_15Check = true := @treeBlock_merge 32 16 16 p26_15Check p26_15NodeAll_32 p26_15NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_15NodeAll_m2_0 : treeBlock 0 64 p26_15Check = true := @treeBlock_merge 0 32 32 p26_15Check p26_15NodeAll_m1_0 p26_15NodeAll_m1_32
theorem p26_15NodeAll : treeBlock 0 64 p26_15Check = true := p26_15NodeAll_m2_0
theorem p26_15Roots : dagCheckRoots p26_15Mask p26_15Goal none (dagKnownCloses p26_15Goal p26_15Cuts) p26_15Witnesses (dagRef 64 p26_15States p26_15Moves p26_15Links 0) p26_15Stock 6 = true := p26_15RootAll
theorem p26_15Known : Known p26_15Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p10_13Lower) p26_10Lower) p10_11Lower) p10_15Lower) p18_13Lower) p26_12Lower) p26_14Lower) p26_13Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_15Lower : Lower p26_15Mask p26_15Stock p26_15Goal 7 := by
  apply lowerDag _ _ _ _ p26_15Autos _ _ _ p26_15Known _ p26_15Roots p26_15NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p26_15Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p27_15Mask : Word := 0xf781ef
abbrev p27_15Goal : Word := targetWord &&& p27_15Mask
def p27_15Stock := projectDAGStock p27_15Mask sBase [0, 1, 3, 4, 5, 6, 7, 8]
def p27_15Fact : Bound := (p27_15Mask,p27_15Stock,8,p27_15Goal)
def p27_15Witnesses := unpackWitnesses p27_15Stock []
def p27_15Cuts : List Bound := [p27_14Fact, p11_11Fact, p19_13Fact, p27_13Fact, p27_10Fact, p27_12Fact, p11_13Fact, p25_15Fact, p26_15Fact]
def p27_15Links : DagLinks := dagLookupLinks 0x2082081d6521c1 0x76286628562146203c392c38131c00ec 6 2 12 4 0 3
def p27_15Data : Forest := fun i => decodeNode 3 15 0x6288c50d8853102c3938704c708760 i
def p27_15States := dagTrace p27_15Mask p27_15Stock 7 p27_15Data
def p27_15MoveCert : List (DagMoveRecord 256) := []
def p27_15Moves := dagMoves p27_15MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_15Autos : DagMovesOK p27_15Mask p27_15Goal 256 p27_15Moves := dagMovesOfCheck (by decide +kernel)
def p27_15Sample : DagSample := (0x601018082c150805422020803c2c1401800220f0184806170b0082001,13)
def p27_15Tags := dagTraceTags p27_15Mask 13 (dagTagBases p27_15Stock 0x6240ac020f03220260001923 0xc1615485020002210e4400182c 13) 7 p27_15Data
def p27_15Check := dagCheckNode p27_15Mask p27_15Goal none (dagKnownCloses p27_15Goal p27_15Cuts) 8 p27_15States p27_15Moves p27_15Links p27_15Sample p27_15Tags
def p27_15RootAt (token : Nat) : Bool :=
  let s := rootState p27_15Stock 7 token
  !dagAllowedRoot p27_15Witnesses s.2.1 || dagLocal p27_15Mask p27_15Goal none (dagKnownCloses p27_15Goal p27_15Cuts) s ||
  dagRef 8 p27_15States p27_15Moves p27_15Links 0 token s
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_15NodeAll_0 : treeBlock 0 8 p27_15Check = true := by decide +kernel
theorem p27_15NodeAll : treeBlock 0 8 p27_15Check = true := p27_15NodeAll_0
theorem p27_15Roots : dagCheckRoots p27_15Mask p27_15Goal none (dagKnownCloses p27_15Goal p27_15Cuts) p27_15Witnesses (dagRef 8 p27_15States p27_15Moves p27_15Links 0) p27_15Stock 7 = true := p27_15RootAll
theorem p27_15Known : Known p27_15Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p26_15Lower) p25_15Lower) p11_13Lower) p27_12Lower) p27_10Lower) p27_13Lower) p19_13Lower) p11_11Lower) p27_14Lower)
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p5_12Mask : Word := 0x300c
abbrev p5_12Goal : Word := targetWord &&& p5_12Mask
def p5_12Stock := projectDAGStock p5_12Mask sBase [0, 2, 7, 8]
def p5_12Fact : Bound := (p5_12Mask,p5_12Stock,3,p5_12Goal)
def p5_12Witnesses := unpackWitnesses p5_12Stock []
def p5_12Cuts : List Bound := []
def p5_12Links : DagLinks := dagLookupLinks 0x20820804 0x74a4b05 6 3 4 3 0 4
def p5_12Data : Forest := fun i => decodeNode 1 5 0xa498a i
def p5_12States := dagTrace p5_12Mask p5_12Stock 2 p5_12Data
def p5_12MoveCert : List (DagMoveRecord 256) := []
def p5_12Moves := dagMoves p5_12MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5_12Autos : DagMovesOK p5_12Mask p5_12Goal 256 p5_12Moves := dagMovesOfCheck (by decide +kernel)
def p5_12Sample : DagSample := (0x60340602,2)
def p5_12Tags := dagTraceTags p5_12Mask 2 (dagTagBases p5_12Stock 0x99 0x69 2) 2 p5_12Data
def p5_12Check := dagCheckNode p5_12Mask p5_12Goal none (dagKnownCloses p5_12Goal p5_12Cuts) 4 p5_12States p5_12Moves p5_12Links p5_12Sample p5_12Tags
def p5_12RootAt (token : Nat) : Bool :=
  let s := rootState p5_12Stock 2 token
  !dagAllowedRoot p5_12Witnesses s.2.1 || dagLocal p5_12Mask p5_12Goal none (dagKnownCloses p5_12Goal p5_12Cuts) s ||
  dagRef 4 p5_12States p5_12Moves p5_12Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5_12RootAll_0 : treeBlock 0 16 p5_12RootAt = true := by decide +kernel
theorem p5_12RootAll : treeBlock 0 16 p5_12RootAt = true := p5_12RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5_12NodeAll_0 : treeBlock 0 4 p5_12Check = true := by decide +kernel
theorem p5_12NodeAll : treeBlock 0 4 p5_12Check = true := p5_12NodeAll_0
theorem p5_12Roots : dagCheckRoots p5_12Mask p5_12Goal none (dagKnownCloses p5_12Goal p5_12Cuts) p5_12Witnesses (dagRef 4 p5_12States p5_12Moves p5_12Links 0) p5_12Stock 2 = true := p5_12RootAll
theorem p5_12Known : Known p5_12Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5_12Lower : Lower p5_12Mask p5_12Stock p5_12Goal 3 := by
  apply lowerDag _ _ _ _ p5_12Autos _ _ _ p5_12Known _ p5_12Roots p5_12NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p13_12Mask : Word := 0x6300c
abbrev p13_12Goal : Word := targetWord &&& p13_12Mask
def p13_12Stock := projectDAGStock p13_12Mask sBase [0, 2, 3, 7, 8]
def p13_12Fact : Bound := (p13_12Mask,p13_12Stock,4,p13_12Goal)
def p13_12Witnesses := unpackWitnesses p13_12Stock []
def p13_12Cuts : List Bound := [p5_12Fact, p9_12Fact]
def p13_12Links : DagLinks := dagLookupLinks 0xccc3 0x165889 4 2 5 2 0 3
def p13_12Data : Forest := fun i => decodeNode 1 6 0x32892 i
def p13_12States := dagTrace p13_12Mask p13_12Stock 3 p13_12Data
def p13_12MoveCert : List (DagMoveRecord 256) := []
def p13_12Moves := dagMoves p13_12MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_12Autos : DagMovesOK p13_12Mask p13_12Goal 256 p13_12Moves := dagMovesOfCheck (by decide +kernel)
def p13_12Sample : DagSample := (0x6034060206008060d,4)
def p13_12Tags := dagTraceTags p13_12Mask 4 (dagTagBases p13_12Stock 0x96096 0x5a0a5 4) 3 p13_12Data
def p13_12Check := dagCheckNode p13_12Mask p13_12Goal none (dagKnownCloses p13_12Goal p13_12Cuts) 3 p13_12States p13_12Moves p13_12Links p13_12Sample p13_12Tags
def p13_12RootAt (token : Nat) : Bool :=
  let s := rootState p13_12Stock 3 token
  !dagAllowedRoot p13_12Witnesses s.2.1 || dagLocal p13_12Mask p13_12Goal none (dagKnownCloses p13_12Goal p13_12Cuts) s ||
  dagRef 3 p13_12States p13_12Moves p13_12Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_12RootAll_0 : treeBlock 0 32 p13_12RootAt = true := by decide +kernel
theorem p13_12RootAll : treeBlock 0 32 p13_12RootAt = true := p13_12RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_12NodeAll_0 : treeBlock 0 3 p13_12Check = true := by decide +kernel
theorem p13_12NodeAll : treeBlock 0 3 p13_12Check = true := p13_12NodeAll_0
theorem p13_12Roots : dagCheckRoots p13_12Mask p13_12Goal none (dagKnownCloses p13_12Goal p13_12Cuts) p13_12Witnesses (dagRef 3 p13_12States p13_12Moves p13_12Links 0) p13_12Stock 3 = true := p13_12RootAll
theorem p13_12Known : Known p13_12Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p9_12Lower) p5_12Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_12Lower : Lower p13_12Mask p13_12Stock p13_12Goal 4 := by
  apply lowerDag _ _ _ _ p13_12Autos _ _ _ p13_12Known _ p13_12Roots p13_12NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p13_12Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p5_13Mask : Word := 0x340d
abbrev p5_13Goal : Word := targetWord &&& p5_13Mask
def p5_13Stock := projectDAGStock p5_13Mask sBase [0, 2, 5, 7, 8]
def p5_13Fact : Bound := (p5_13Mask,p5_13Stock,4,p5_13Goal)
def p5_13Witnesses := unpackWitnesses p5_13Stock []
def p5_13Cuts : List Bound := [p5_9Fact, p5_12Fact]
def p5_13Links : DagLinks := dagLookupLinks 0xccc3 0x14d911 4 2 5 2 0 3
def p5_13Data : Forest := fun i => decodeNode 1 6 0x26922 i
def p5_13States := dagTrace p5_13Mask p5_13Stock 3 p5_13Data
def p5_13MoveCert : List (DagMoveRecord 256) := []
def p5_13Moves := dagMoves p5_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5_13Autos : DagMovesOK p5_13Mask p5_13Goal 256 p5_13Moves := dagMovesOfCheck (by decide +kernel)
def p5_13Sample : DagSample := (0x18341400050340600,4)
def p5_13Tags := dagTraceTags p5_13Mask 4 (dagTagBases p5_13Stock 0xa05a5 0x90669 4) 3 p5_13Data
def p5_13Check := dagCheckNode p5_13Mask p5_13Goal none (dagKnownCloses p5_13Goal p5_13Cuts) 3 p5_13States p5_13Moves p5_13Links p5_13Sample p5_13Tags
def p5_13RootAt (token : Nat) : Bool :=
  let s := rootState p5_13Stock 3 token
  !dagAllowedRoot p5_13Witnesses s.2.1 || dagLocal p5_13Mask p5_13Goal none (dagKnownCloses p5_13Goal p5_13Cuts) s ||
  dagRef 3 p5_13States p5_13Moves p5_13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5_13RootAll_0 : treeBlock 0 32 p5_13RootAt = true := by decide +kernel
theorem p5_13RootAll : treeBlock 0 32 p5_13RootAt = true := p5_13RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5_13NodeAll_0 : treeBlock 0 3 p5_13Check = true := by decide +kernel
theorem p5_13NodeAll : treeBlock 0 3 p5_13Check = true := p5_13NodeAll_0
theorem p5_13Roots : dagCheckRoots p5_13Mask p5_13Goal none (dagKnownCloses p5_13Goal p5_13Cuts) p5_13Witnesses (dagRef 3 p5_13States p5_13Moves p5_13Links 0) p5_13Stock 3 = true := p5_13RootAll
theorem p5_13Known : Known p5_13Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p5_12Lower) p5_9Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5_13Lower : Lower p5_13Mask p5_13Stock p5_13Goal 4 := by
  apply lowerDag _ _ _ _ p5_13Autos _ _ _ p5_13Known _ p5_13Roots p5_13NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p5_13Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p13_13Mask : Word := 0x6b40d
abbrev p13_13Goal : Word := targetWord &&& p13_13Mask
def p13_13Stock := projectDAGStock p13_13Mask sBase [0, 2, 3, 5, 7, 8]
def p13_13Fact : Bound := (p13_13Mask,p13_13Stock,6,p13_13Goal)
def p13_13Witnesses := unpackWitnesses p13_13Stock []
def p13_13Cuts : List Bound := [p13_9Fact, p13_12Fact, p5_13Fact, p9_13Fact, p5_9Fact, p9_12Fact]
def p13_13Links : DagLinks := dagLookupLinks 0x3b0760ec1d83b0760ec1d83b0741e43c0751ea0d41a8340e80cc390720621c41806f0de0b83702e05c0b81702d0da0b03602c05049c328a21be37c0e0d91ae25c0a8921a2140280100010 0x680a320698834cf1a640d310518010c0145e072fc517011bb145ac52c021601eaf1a54cd2965140409d8e4ccd2565123348d94440721c6903287c143cca9d650e01d6d9534c71903ac3285c142cca9503aa32a4c0ea40711c50831c3c1f9c0f8d07a603b2c1b940d8906a40331c178c0b8505a202b0c0f84078103a001b 11 5 11 6 0 6
def p13_13Data : Forest := fun i => decodeNode 6 17 0xa2cc694834a414520a23c510628758a360793c68833441942010106387b3439941ccd0d650681c371a18ca0c050632a299414074a6544b1c240e92ca08050432a180e8cca8503a281c171408c70307e003e001e800ec006e0036001a800cc005e002e0016800ac003e001e000e8006c0 i
def p13_13States := dagTrace p13_13Mask p13_13Stock 5 p13_13Data
def p13_13MoveCert : List (DagMoveRecord 256) := []
def p13_13Moves := dagMoves p13_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_13Autos : DagMovesOK p13_13Mask p13_13Goal 256 p13_13Moves := dagMovesOfCheck (by decide +kernel)
def p13_13Sample : DagSample := (0x220d05008180f05000180d01848140d06008220f01808221208808060d0503c0600,15)
def p13_13Tags := dagTraceTags p13_13Mask 15 (dagTagBases p13_13Stock 0x238a20a83086494a28228a9 0x112d4d852050161ec10225 15) 5 p13_13Data
def p13_13Check := dagCheckNode p13_13Mask p13_13Goal none (dagKnownCloses p13_13Goal p13_13Cuts) 53 p13_13States p13_13Moves p13_13Links p13_13Sample p13_13Tags
def p13_13RootAt (token : Nat) : Bool :=
  let s := rootState p13_13Stock 5 token
  !dagAllowedRoot p13_13Witnesses s.2.1 || dagLocal p13_13Mask p13_13Goal none (dagKnownCloses p13_13Goal p13_13Cuts) s ||
  dagRef 53 p13_13States p13_13Moves p13_13Links 0 token s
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
theorem p13_13NodeAll_48 : treeBlock 48 5 p13_13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_13NodeAll_m1_0 : treeBlock 0 32 p13_13Check = true := @treeBlock_merge 0 16 16 p13_13Check p13_13NodeAll_0 p13_13NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_13NodeAll_m1_32 : treeBlock 32 21 p13_13Check = true := @treeBlock_merge 32 16 5 p13_13Check p13_13NodeAll_32 p13_13NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_13NodeAll_m2_0 : treeBlock 0 53 p13_13Check = true := @treeBlock_merge 0 32 21 p13_13Check p13_13NodeAll_m1_0 p13_13NodeAll_m1_32
theorem p13_13NodeAll : treeBlock 0 53 p13_13Check = true := p13_13NodeAll_m2_0
theorem p13_13Roots : dagCheckRoots p13_13Mask p13_13Goal none (dagKnownCloses p13_13Goal p13_13Cuts) p13_13Witnesses (dagRef 53 p13_13States p13_13Moves p13_13Links 0) p13_13Stock 5 = true := p13_13RootAll
theorem p13_13Known : Known p13_13Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p9_12Lower) p5_9Lower) p9_13Lower) p5_13Lower) p13_12Lower) p13_9Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_13Lower : Lower p13_13Mask p13_13Stock p13_13Goal 6 := by
  apply lowerDag _ _ _ _ p13_13Autos _ _ _ p13_13Known _ p13_13Roots p13_13NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p13_13Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p29_15Mask : Word := 0xf7bc0f
abbrev p29_15Goal : Word := targetWord &&& p29_15Mask
def p29_15Stock := projectDAGStock p29_15Mask sBase [0, 2, 3, 4, 5, 6, 7, 8]
def p29_15Fact : Bound := (p29_15Mask,p29_15Stock,8,p29_15Goal)
def p29_15Witnesses := unpackWitnesses p29_15Stock []
def p29_15Cuts : List Bound := [p29_11Fact, p25_15Fact, p13_13Fact]
def p29_15Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p29_15Data : Forest := fun _ => (0,0)
def p29_15States := dagTrace p29_15Mask p29_15Stock 7 p29_15Data
def p29_15MoveCert : List (DagMoveRecord 256) := []
def p29_15Moves := dagMoves p29_15MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_15Autos : DagMovesOK p29_15Mask p29_15Goal 256 p29_15Moves := dagMovesOfCheck (by decide +kernel)
def p29_15Sample : DagSample := (0,0)
def p29_15Tags : Nat → List DagSignals := fun _ => []
def p29_15Check := dagCheckNode p29_15Mask p29_15Goal none (dagKnownCloses p29_15Goal p29_15Cuts) 0 p29_15States p29_15Moves p29_15Links p29_15Sample p29_15Tags
def p29_15RootAt (token : Nat) : Bool :=
  let s := rootState p29_15Stock 7 token
  !dagAllowedRoot p29_15Witnesses s.2.1 || dagLocal p29_15Mask p29_15Goal none (dagKnownCloses p29_15Goal p29_15Cuts) s ||
  dagRef 0 p29_15States p29_15Moves p29_15Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_15RootAll_0 : treeBlock 0 64 p29_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_15RootAll_64 : treeBlock 64 64 p29_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_15RootAll_128 : treeBlock 128 64 p29_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_15RootAll_192 : treeBlock 192 64 p29_15RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_15RootAll_m1_0 : treeBlock 0 128 p29_15RootAt = true := @treeBlock_merge 0 64 64 p29_15RootAt p29_15RootAll_0 p29_15RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_15RootAll_m1_128 : treeBlock 128 128 p29_15RootAt = true := @treeBlock_merge 128 64 64 p29_15RootAt p29_15RootAll_128 p29_15RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_15RootAll_m2_0 : treeBlock 0 256 p29_15RootAt = true := @treeBlock_merge 0 128 128 p29_15RootAt p29_15RootAll_m1_0 p29_15RootAll_m1_128
theorem p29_15RootAll : treeBlock 0 256 p29_15RootAt = true := p29_15RootAll_m2_0
theorem p29_15NodeAll : treeBlock 0 0 p29_15Check = true := rfl
theorem p29_15Roots : dagCheckRoots p29_15Mask p29_15Goal none (dagKnownCloses p29_15Goal p29_15Cuts) p29_15Witnesses (dagRef 0 p29_15States p29_15Moves p29_15Links 0) p29_15Stock 7 = true := p29_15RootAll
theorem p29_15Known : Known p29_15Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p13_13Lower) p25_15Lower) p29_11Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_15Lower : Lower p29_15Mask p29_15Stock p29_15Goal 8 := by
  apply lowerDag _ _ _ _ p29_15Autos _ _ _ p29_15Known _ p29_15Roots p29_15NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p29_15Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel

def p31_15Mask : Word := 0xf7bdef
abbrev p31_15Goal : Word := targetWord &&& p31_15Mask
def p31_15Stock := projectDAGStock p31_15Mask sBase [0, 1, 2, 3, 4, 5, 6, 7, 8]
def p31_15Fact : Bound := (p31_15Mask,p31_15Stock,9,p31_15Goal)
def p31_15Witnesses := unpackWitnesses p31_15Stock []
def p31_15Cuts : List Bound := [p31_11Fact, p27_15Fact, p29_15Fact]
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
theorem p31_15Known : Known p31_15Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p29_15Lower) p27_15Lower) p31_11Lower)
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

def p13_25Mask : Word := 0xce419
abbrev p13_25Goal : Word := targetWord &&& p13_25Mask
def p13_25Stock := projectDAGStock p13_25Mask sBase [0, 2, 3, 5, 8, 9]
def p13_25Fact : Bound := (p13_25Mask,p13_25Stock,5,p13_25Goal)
def p13_25Witnesses := unpackWitnesses p13_25Stock []
def p13_25Cuts : List Bound := [p13_9Fact]
def p13_25Links : DagLinks := dagLookupLinks 0x80e58a24081004 0xc1460a2e5103460fa07883a01b 7 3 10 3 0 4
def p13_25Data : Forest := fun i => decodeNode 3 13 0x5172881a407c03c01d00d8 i
def p13_25States := dagTrace p13_25Mask p13_25Stock 4 p13_25Data
def p13_25MoveCert : List (DagMoveRecord 256) := []
def p13_25Moves := dagMoves p13_25MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_25Autos : DagMovesOK p13_25Mask p13_25Goal 256 p13_25Moves := dagMovesOfCheck (by decide +kernel)
def p13_25Sample : DagSample := (0x2612020001c0d01800260f0503c060d018481400,9)
def p13_25Tags := dagTraceTags p13_25Mask 9 (dagTagBases p13_25Stock 0x1465cc6888a1 0x3a02604c4092a6 9) 4 p13_25Data
def p13_25Check := dagCheckNode p13_25Mask p13_25Goal none (dagKnownCloses p13_25Goal p13_25Cuts) 7 p13_25States p13_25Moves p13_25Links p13_25Sample p13_25Tags
def p13_25RootAt (token : Nat) : Bool :=
  let s := rootState p13_25Stock 4 token
  !dagAllowedRoot p13_25Witnesses s.2.1 || dagLocal p13_25Mask p13_25Goal none (dagKnownCloses p13_25Goal p13_25Cuts) s ||
  dagRef 7 p13_25States p13_25Moves p13_25Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_25RootAll_0 : treeBlock 0 64 p13_25RootAt = true := by decide +kernel
theorem p13_25RootAll : treeBlock 0 64 p13_25RootAt = true := p13_25RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_25NodeAll_0 : treeBlock 0 7 p13_25Check = true := by decide +kernel
theorem p13_25NodeAll : treeBlock 0 7 p13_25Check = true := p13_25NodeAll_0
theorem p13_25Roots : dagCheckRoots p13_25Mask p13_25Goal none (dagKnownCloses p13_25Goal p13_25Cuts) p13_25Witnesses (dagRef 7 p13_25States p13_25Moves p13_25Links 0) p13_25Stock 4 = true := p13_25RootAll
theorem p13_25Known : Known p13_25Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p13_9Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_25Lower : Lower p13_25Mask p13_25Stock p13_25Goal 5 := by
  apply lowerDag _ _ _ _ p13_25Autos _ _ _ p13_25Known _ p13_25Roots p13_25NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p13_25Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p13_19Mask : Word := 0x9cc13
abbrev p13_19Goal : Word := targetWord &&& p13_19Mask
def p13_19Stock := projectDAGStock p13_19Mask sBase [0, 2, 3, 5, 6, 9]
def p13_19Fact : Bound := (p13_19Mask,p13_19Stock,4,p13_19Goal)
def p13_19Witnesses := unpackWitnesses p13_19Stock []
def p13_19Cuts : List Bound := []
def p13_19Links : DagLinks := dagLookupLinks 0x119 0x72801d 3 1 10 2 0 2
def p13_19Data : Forest := fun i => decodeNode 1 11 0x32883a i
def p13_19States := dagTrace p13_19Mask p13_19Stock 3 p13_19Data
def p13_19MoveCert : List (DagMoveRecord 256) := []
def p13_19Moves := dagMoves p13_19MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_19Autos : DagMovesOK p13_19Mask p13_19Goal 256 p13_19Moves := dagMovesOfCheck (by decide +kernel)
def p13_19Sample : DagSample := (0x200f05000140f020002001,5)
def p13_19Tags := dagTraceTags p13_19Mask 5 (dagTagBases p13_19Stock 0x1f500b 0x5164582 5) 3 p13_19Data
def p13_19Check := dagCheckNode p13_19Mask p13_19Goal none (dagKnownCloses p13_19Goal p13_19Cuts) 2 p13_19States p13_19Moves p13_19Links p13_19Sample p13_19Tags
def p13_19RootAt (token : Nat) : Bool :=
  let s := rootState p13_19Stock 3 token
  !dagAllowedRoot p13_19Witnesses s.2.1 || dagLocal p13_19Mask p13_19Goal none (dagKnownCloses p13_19Goal p13_19Cuts) s ||
  dagRef 2 p13_19States p13_19Moves p13_19Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_19RootAll_0 : treeBlock 0 64 p13_19RootAt = true := by decide +kernel
theorem p13_19RootAll : treeBlock 0 64 p13_19RootAt = true := p13_19RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_19NodeAll_0 : treeBlock 0 2 p13_19Check = true := by decide +kernel
theorem p13_19NodeAll : treeBlock 0 2 p13_19Check = true := p13_19NodeAll_0
theorem p13_19Roots : dagCheckRoots p13_19Mask p13_19Goal none (dagKnownCloses p13_19Goal p13_19Cuts) p13_19Witnesses (dagRef 2 p13_19States p13_19Moves p13_19Links 0) p13_19Stock 3 = true := p13_19RootAll
theorem p13_19Known : Known p13_19Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_19Lower : Lower p13_19Mask p13_19Stock p13_19Goal 4 := by
  apply lowerDag _ _ _ _ p13_19Autos _ _ _ p13_19Known _ p13_19Roots p13_19NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p13_27Mask : Word := 0xdec1b
abbrev p13_27Goal : Word := targetWord &&& p13_27Mask
def p13_27Stock := projectDAGStock p13_27Mask sBase [0, 2, 3, 5, 6, 8, 9]
def p13_27Fact : Bound := (p13_27Mask,p13_27Stock,7,p13_27Goal)
def p13_27Witnesses := unpackWitnesses p13_27Stock []
def p13_27Cuts : List Bound := [p13_25Fact, p13_11Fact, p13_9Fact, p13_10Fact, p13_19Fact]
def p13_27Links : DagLinks := dagLookupLinks 0xaa0aa0aa0aa0aa0aa0aa0a82a80a80a80a80a80a80a80a80a80a71a61a51a50a50a32a12a019f19e19d19b29b09b09b09b09b09b09929639429319038d38c18a28a08a08a08a08a08a08a08918818718618428408408408408408408408408408408047c47757527056c46a26556235f35695605605605515505325215115105015005004a648248045344143142141141040139738138037135235035034128c1db11c04d004 0x368146c01cd0651ac07350146b02ad4025940d3400c69028c6069880d3081460034d0031940d318085e034c20517407338156401ec40698c0aaf00f6600ecb269918d3181a62034c2c53800a6f8045d008bc0517c072f49a5d328ac66950c7250205c0187268148ca1c18e49034b666d68c7ac81558029ae0514ccd238205432a7263d3c0da601ac6034ad269558d2a19a45040a6669101029314d13299c06d2c0d6181a506349e069380a26ca04c340966692a4d64b1ac86348e06b180d228154402986050dc079b0084102884039040a2031a3f6287d258f5881e18a3b01d70012d8021d31a3700873280e0ca1b81a3601c6a650bc071918e3131c6b258d1881998f3231460052b804968043132860650bcca170142d01c5926aad8d5531a29335506689cca93194a53282463c901091820a204043870818a4fb101e3293a63c18c50e0149b01d220241004498041ac3832c5261880b99b163292a65014c50a01a930121202248024880410c381ec5239880699b0c3291665028c74498a080350e03c180482808840080607e080f8081e8003b 12 4 12 7 0 5
def p13_27Data : Forest := fun i => decodeNode 7 19 0xa3380e6702ab0025600a2b00c5202a9201d1e4d2331a460348c069158a62014c401c73268e0ca1c00c2d3365663cac0a95814ab02857268a18d1419a283344ec5298ca5331a250344a0509650121a0243344926a8d8d51b1a23035460688c0a91814a302846038740a0e31a1b6283325859880b18a1601d2cc6856500999413034260384a4b063100c31e1862830ca059940932810050200702c9a8463508c6810cd4219a0432a0865210ca020210404108080130e01b1483620066520cc7818148301d07870098a41310023360465208ca0101a820120401208020161c0162902c4004cd80994813280263a04c50081a8101e020240404408040103f0007c000f4001d80 i
def p13_27States := dagTrace p13_27Mask p13_27Stock 6 p13_27Data
def p13_27MoveCert : List (DagMoveRecord 256) := []
def p13_27Moves := dagMoves p13_27MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_27Autos : DagMovesOK p13_27Mask p13_27Goal 256 p13_27Moves := dagMovesOfCheck (by decide +kernel)
def p13_27Sample : DagSample := (0x8034160d0180016010583c260f07034080105000060105034200f01848261202000200101834140f,18)
def p13_27Tags := dagTraceTags p13_27Mask 18 (dagTagBases p13_27Stock 0xc22c845042c9243071c2208c70c 0x1c182048b604400a0610545aa04852a 18) 6 p13_27Data
def p13_27Check := dagCheckNode p13_27Mask p13_27Goal none (dagKnownCloses p13_27Goal p13_27Cuts) 110 p13_27States p13_27Moves p13_27Links p13_27Sample p13_27Tags
def p13_27RootAt (token : Nat) : Bool :=
  let s := rootState p13_27Stock 6 token
  !dagAllowedRoot p13_27Witnesses s.2.1 || dagLocal p13_27Mask p13_27Goal none (dagKnownCloses p13_27Goal p13_27Cuts) s ||
  dagRef 110 p13_27States p13_27Moves p13_27Links 0 token s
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_27NodeAll_0 : treeBlock 0 16 p13_27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_27NodeAll_16 : treeBlock 16 16 p13_27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_27NodeAll_32 : treeBlock 32 16 p13_27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_27NodeAll_48 : treeBlock 48 16 p13_27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_27NodeAll_64 : treeBlock 64 16 p13_27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_27NodeAll_80 : treeBlock 80 16 p13_27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_27NodeAll_96 : treeBlock 96 14 p13_27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_27NodeAll_m1_0 : treeBlock 0 32 p13_27Check = true := @treeBlock_merge 0 16 16 p13_27Check p13_27NodeAll_0 p13_27NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_27NodeAll_m1_32 : treeBlock 32 32 p13_27Check = true := @treeBlock_merge 32 16 16 p13_27Check p13_27NodeAll_32 p13_27NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_27NodeAll_m1_64 : treeBlock 64 32 p13_27Check = true := @treeBlock_merge 64 16 16 p13_27Check p13_27NodeAll_64 p13_27NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_27NodeAll_m2_0 : treeBlock 0 64 p13_27Check = true := @treeBlock_merge 0 32 32 p13_27Check p13_27NodeAll_m1_0 p13_27NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_27NodeAll_m2_64 : treeBlock 64 46 p13_27Check = true := @treeBlock_merge 64 32 14 p13_27Check p13_27NodeAll_m1_64 p13_27NodeAll_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_27NodeAll_m3_0 : treeBlock 0 110 p13_27Check = true := @treeBlock_merge 0 64 46 p13_27Check p13_27NodeAll_m2_0 p13_27NodeAll_m2_64
theorem p13_27NodeAll : treeBlock 0 110 p13_27Check = true := p13_27NodeAll_m3_0
theorem p13_27Roots : dagCheckRoots p13_27Mask p13_27Goal none (dagKnownCloses p13_27Goal p13_27Cuts) p13_27Witnesses (dagRef 110 p13_27States p13_27Moves p13_27Links 0) p13_27Stock 6 = true := p13_27RootAll
theorem p13_27Known : Known p13_27Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p13_19Lower) p13_10Lower) p13_9Lower) p13_11Lower) p13_25Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_27Lower : Lower p13_27Mask p13_27Stock p13_27Goal 7 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p7_27Mask : Word := 0x6f7b
abbrev p7_27Goal : Word := targetWord &&& p7_27Mask
def p7_27Stock := projectDAGStock p7_27Mask sBase [0, 1, 2, 5, 6, 8, 9]
def p7_27Fact : Bound := (p7_27Mask,p7_27Stock,5,p7_27Goal)
def p7_27Witnesses := unpackWitnesses p7_27Stock []
def p7_27Cuts : List Bound := [p7_9Fact]
def p7_27Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p7_27Data : Forest := fun _ => (0,0)
def p7_27States := dagTrace p7_27Mask p7_27Stock 4 p7_27Data
def p7_27MoveCert : List (DagMoveRecord 256) := []
def p7_27Moves := dagMoves p7_27MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_27Autos : DagMovesOK p7_27Mask p7_27Goal 256 p7_27Moves := dagMovesOfCheck (by decide +kernel)
def p7_27Sample : DagSample := (0,0)
def p7_27Tags : Nat → List DagSignals := fun _ => []
def p7_27Check := dagCheckNode p7_27Mask p7_27Goal none (dagKnownCloses p7_27Goal p7_27Cuts) 0 p7_27States p7_27Moves p7_27Links p7_27Sample p7_27Tags
def p7_27RootAt (token : Nat) : Bool :=
  let s := rootState p7_27Stock 4 token
  !dagAllowedRoot p7_27Witnesses s.2.1 || dagLocal p7_27Mask p7_27Goal none (dagKnownCloses p7_27Goal p7_27Cuts) s ||
  dagRef 0 p7_27States p7_27Moves p7_27Links 0 token s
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
theorem p7_27NodeAll : treeBlock 0 0 p7_27Check = true := rfl
theorem p7_27Roots : dagCheckRoots p7_27Mask p7_27Goal none (dagKnownCloses p7_27Goal p7_27Cuts) p7_27Witnesses (dagRef 0 p7_27States p7_27Moves p7_27Links 0) p7_27Stock 4 = true := p7_27RootAll
theorem p7_27Known : Known p7_27Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p7_9Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_27Lower : Lower p7_27Mask p7_27Stock p7_27Goal 5 := by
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
    rcases h with rfl <;> decide +kernel

def p14_25Mask : Word := 0xce720
abbrev p14_25Goal : Word := targetWord &&& p14_25Mask
def p14_25Stock := projectDAGStock p14_25Mask sBase [1, 2, 3, 5, 8, 9]
def p14_25Fact : Bound := (p14_25Mask,p14_25Stock,5,p14_25Goal)
def p14_25Witnesses := unpackWitnesses p14_25Stock []
def p14_25Cuts : List Bound := [p14_9Fact]
def p14_25Links : DagLinks := dagLookupLinks 0x80e58a24081004 0xc1460a2e5103460fa07883a01b 7 3 10 3 0 4
def p14_25Data : Forest := fun i => decodeNode 3 13 0x5172881a407c03c01d00d8 i
def p14_25States := dagTrace p14_25Mask p14_25Stock 4 p14_25Data
def p14_25MoveCert : List (DagMoveRecord 256) := []
def p14_25Moves := dagMoves p14_25MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_25Autos : DagMovesOK p14_25Mask p14_25Goal 256 p14_25Moves := dagMovesOfCheck (by decide +kernel)
def p14_25Sample : DagSample := (0x2612048141c0d04014260f0503c100d040481405,9)
def p14_25Tags := dagTraceTags p14_25Mask 9 (dagTagBases p14_25Stock 0x1465cc6888a1 0x3a02604c4092a6 9) 4 p14_25Data
def p14_25Check := dagCheckNode p14_25Mask p14_25Goal none (dagKnownCloses p14_25Goal p14_25Cuts) 7 p14_25States p14_25Moves p14_25Links p14_25Sample p14_25Tags
def p14_25RootAt (token : Nat) : Bool :=
  let s := rootState p14_25Stock 4 token
  !dagAllowedRoot p14_25Witnesses s.2.1 || dagLocal p14_25Mask p14_25Goal none (dagKnownCloses p14_25Goal p14_25Cuts) s ||
  dagRef 7 p14_25States p14_25Moves p14_25Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_25RootAll_0 : treeBlock 0 64 p14_25RootAt = true := by decide +kernel
theorem p14_25RootAll : treeBlock 0 64 p14_25RootAt = true := p14_25RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_25NodeAll_0 : treeBlock 0 7 p14_25Check = true := by decide +kernel
theorem p14_25NodeAll : treeBlock 0 7 p14_25Check = true := p14_25NodeAll_0
theorem p14_25Roots : dagCheckRoots p14_25Mask p14_25Goal none (dagKnownCloses p14_25Goal p14_25Cuts) p14_25Witnesses (dagRef 7 p14_25States p14_25Moves p14_25Links 0) p14_25Stock 4 = true := p14_25RootAll
theorem p14_25Known : Known p14_25Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p14_9Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_25Lower : Lower p14_25Mask p14_25Stock p14_25Goal 5 := by
  apply lowerDag _ _ _ _ p14_25Autos _ _ _ p14_25Known _ p14_25Roots p14_25NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p14_25Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p14_19Mask : Word := 0x9ce60
abbrev p14_19Goal : Word := targetWord &&& p14_19Mask
def p14_19Stock := projectDAGStock p14_19Mask sBase [1, 2, 3, 5, 6, 9]
def p14_19Fact : Bound := (p14_19Mask,p14_19Stock,4,p14_19Goal)
def p14_19Witnesses := unpackWitnesses p14_19Stock []
def p14_19Cuts : List Bound := []
def p14_19Links : DagLinks := dagLookupLinks 0x119 0x72801d 3 1 10 2 0 2
def p14_19Data : Forest := fun i => decodeNode 1 11 0x32883a i
def p14_19States := dagTrace p14_19Mask p14_19Stock 3 p14_19Data
def p14_19MoveCert : List (DagMoveRecord 256) := []
def p14_19Moves := dagMoves p14_19MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_19Autos : DagMovesOK p14_19Mask p14_19Goal 256 p14_19Moves := dagMovesOfCheck (by decide +kernel)
def p14_19Sample : DagSample := (0x200f05014140f048142006,5)
def p14_19Tags := dagTraceTags p14_19Mask 5 (dagTagBases p14_19Stock 0x1f500b 0x5164582 5) 3 p14_19Data
def p14_19Check := dagCheckNode p14_19Mask p14_19Goal none (dagKnownCloses p14_19Goal p14_19Cuts) 2 p14_19States p14_19Moves p14_19Links p14_19Sample p14_19Tags
def p14_19RootAt (token : Nat) : Bool :=
  let s := rootState p14_19Stock 3 token
  !dagAllowedRoot p14_19Witnesses s.2.1 || dagLocal p14_19Mask p14_19Goal none (dagKnownCloses p14_19Goal p14_19Cuts) s ||
  dagRef 2 p14_19States p14_19Moves p14_19Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_19RootAll_0 : treeBlock 0 64 p14_19RootAt = true := by decide +kernel
theorem p14_19RootAll : treeBlock 0 64 p14_19RootAt = true := p14_19RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_19NodeAll_0 : treeBlock 0 2 p14_19Check = true := by decide +kernel
theorem p14_19NodeAll : treeBlock 0 2 p14_19Check = true := p14_19NodeAll_0
theorem p14_19Roots : dagCheckRoots p14_19Mask p14_19Goal none (dagKnownCloses p14_19Goal p14_19Cuts) p14_19Witnesses (dagRef 2 p14_19States p14_19Moves p14_19Links 0) p14_19Stock 3 = true := p14_19RootAll
theorem p14_19Known : Known p14_19Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_19Lower : Lower p14_19Mask p14_19Stock p14_19Goal 4 := by
  apply lowerDag _ _ _ _ p14_19Autos _ _ _ p14_19Known _ p14_19Roots p14_19NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p14_27Mask : Word := 0xdef60
abbrev p14_27Goal : Word := targetWord &&& p14_27Mask
def p14_27Stock := projectDAGStock p14_27Mask sBase [1, 2, 3, 5, 6, 8, 9]
def p14_27Fact : Bound := (p14_27Mask,p14_27Stock,7,p14_27Goal)
def p14_27Witnesses := unpackWitnesses p14_27Stock []
def p14_27Cuts : List Bound := [p14_25Fact, p14_11Fact, p14_9Fact, p14_10Fact, p14_19Fact]
def p14_27Links : DagLinks := dagLookupLinks 0xaa0aa0aa0aa0aa0aa0aa0a82a80a80a80a80a80a80a80a80a80a71a61a51a50a50a32a12a019f19e19d19b29b09b09b09b09b09b09929639429319038d38c18a28a08a08a08a08a08a08a08918818718618428408408408408408408408408408408047c47757527056c46a26556235f35695605605605515505325215115105015005004a648248045344143142141141040139738138037135235035034128c1db11c04d004 0x368146c01cd0651ac07350146b02ad4025940d3400c69028c6069880d3081460034d0031940d318085e034c20517407338156401ec40698c0aaf00f6600ecb269918d3181a62034c2c53800a6f8045d008bc0517c072f49a5d328ac66950c7250205c0187268148ca1c18e49034b666d68c7ac81558029ae0514ccd238205432a7263d3c0da601ac6034ad269558d2a19a45040a6669101029314d13299c06d2c0d6181a506349e069380a26ca04c340966692a4d64b1ac86348e06b180d228154402986050dc079b0084102884039040a2031a3f6287d258f5881e18a3b01d70012d8021d31a3700873280e0ca1b81a3601c6a650bc071918e3131c6b258d1881998f3231460052b804968043132860650bcca170142d01c5926aad8d5531a29335506689cca93194a53282463c901091820a204043870818a4fb101e3293a63c18c50e0149b01d220241004498041ac3832c5261880b99b163292a65014c50a01a930121202248024880410c381ec5239880699b0c3291665028c74498a080350e03c180482808840080607e080f8081e8003b 12 4 12 7 0 5
def p14_27Data : Forest := fun i => decodeNode 7 19 0xa3380e6702ab0025600a2b00c5202a9201d1e4d2331a460348c069158a62014c401c73268e0ca1c00c2d3365663cac0a95814ab02857268a18d1419a283344ec5298ca5331a250344a0509650121a0243344926a8d8d51b1a23035460688c0a91814a302846038740a0e31a1b6283325859880b18a1601d2cc6856500999413034260384a4b063100c31e1862830ca059940932810050200702c9a8463508c6810cd4219a0432a0865210ca020210404108080130e01b1483620066520cc7818148301d07870098a41310023360465208ca0101a820120401208020161c0162902c4004cd80994813280263a04c50081a8101e020240404408040103f0007c000f4001d80 i
def p14_27States := dagTrace p14_27Mask p14_27Stock 6 p14_27Data
def p14_27MoveCert : List (DagMoveRecord 256) := []
def p14_27Moves := dagMoves p14_27MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_27Autos : DagMovesOK p14_27Mask p14_27Goal 256 p14_27Moves := dagMovesOfCheck (by decide +kernel)
def p14_27Sample : DagSample := (0x8034160d0401416060583c260f07034120605014100605034200f04048261204814200604034140f,18)
def p14_27Tags := dagTraceTags p14_27Mask 18 (dagTagBases p14_27Stock 0xc22c845042c9243071c2208c70c 0x1c182048b604400a0610545aa04852a 18) 6 p14_27Data
def p14_27Check := dagCheckNode p14_27Mask p14_27Goal none (dagKnownCloses p14_27Goal p14_27Cuts) 110 p14_27States p14_27Moves p14_27Links p14_27Sample p14_27Tags
def p14_27RootAt (token : Nat) : Bool :=
  let s := rootState p14_27Stock 6 token
  !dagAllowedRoot p14_27Witnesses s.2.1 || dagLocal p14_27Mask p14_27Goal none (dagKnownCloses p14_27Goal p14_27Cuts) s ||
  dagRef 110 p14_27States p14_27Moves p14_27Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_27RootAll_0 : treeBlock 0 64 p14_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_27RootAll_64 : treeBlock 64 64 p14_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_27RootAll_m1_0 : treeBlock 0 128 p14_27RootAt = true := @treeBlock_merge 0 64 64 p14_27RootAt p14_27RootAll_0 p14_27RootAll_64
theorem p14_27RootAll : treeBlock 0 128 p14_27RootAt = true := p14_27RootAll_m1_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_27NodeAll_0 : treeBlock 0 16 p14_27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_27NodeAll_16 : treeBlock 16 16 p14_27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_27NodeAll_32 : treeBlock 32 16 p14_27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_27NodeAll_48 : treeBlock 48 16 p14_27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_27NodeAll_64 : treeBlock 64 16 p14_27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_27NodeAll_80 : treeBlock 80 16 p14_27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_27NodeAll_96 : treeBlock 96 14 p14_27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_27NodeAll_m1_0 : treeBlock 0 32 p14_27Check = true := @treeBlock_merge 0 16 16 p14_27Check p14_27NodeAll_0 p14_27NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_27NodeAll_m1_32 : treeBlock 32 32 p14_27Check = true := @treeBlock_merge 32 16 16 p14_27Check p14_27NodeAll_32 p14_27NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_27NodeAll_m1_64 : treeBlock 64 32 p14_27Check = true := @treeBlock_merge 64 16 16 p14_27Check p14_27NodeAll_64 p14_27NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_27NodeAll_m2_0 : treeBlock 0 64 p14_27Check = true := @treeBlock_merge 0 32 32 p14_27Check p14_27NodeAll_m1_0 p14_27NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_27NodeAll_m2_64 : treeBlock 64 46 p14_27Check = true := @treeBlock_merge 64 32 14 p14_27Check p14_27NodeAll_m1_64 p14_27NodeAll_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_27NodeAll_m3_0 : treeBlock 0 110 p14_27Check = true := @treeBlock_merge 0 64 46 p14_27Check p14_27NodeAll_m2_0 p14_27NodeAll_m2_64
theorem p14_27NodeAll : treeBlock 0 110 p14_27Check = true := p14_27NodeAll_m3_0
theorem p14_27Roots : dagCheckRoots p14_27Mask p14_27Goal none (dagKnownCloses p14_27Goal p14_27Cuts) p14_27Witnesses (dagRef 110 p14_27States p14_27Moves p14_27Links 0) p14_27Stock 6 = true := p14_27RootAll
theorem p14_27Known : Known p14_27Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p14_19Lower) p14_10Lower) p14_9Lower) p14_11Lower) p14_25Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_27Lower : Lower p14_27Mask p14_27Stock p14_27Goal 7 := by
  apply lowerDag _ _ _ _ p14_27Autos _ _ _ p14_27Known _ p14_27Roots p14_27NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p14_27Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p15_27Mask : Word := 0xdef7b
abbrev p15_27Goal : Word := targetWord &&& p15_27Mask
def p15_27Stock := projectDAGStock p15_27Mask sBase [0, 1, 2, 3, 5, 6, 8, 9]
def p15_27Fact : Bound := (p15_27Mask,p15_27Stock,8,p15_27Goal)
def p15_27Witnesses := unpackWitnesses p15_27Stock []
def p15_27Cuts : List Bound := [p11_10Fact, p15_10Fact, p15_9Fact, p15_11Fact, p7_9Fact, p13_27Fact, p11_11Fact, p7_10Fact, p7_27Fact, p14_27Fact]
def p15_27Links : DagLinks := dagLookupLinks 0xc20c20c20c20c20c20c20c20c20c01c00c00be1be0bc1ba1b81b61b60b22b01ae1ae0ae0ae0aa2aa0a81a80a80a61a41a40a40a21a01a009e19e09c19829809809809809809809618e48e08e08a27e67c17637036845a74c74253a42e6283033001 0x3a01c7c038e80a1d18e3e02870050fd899c008bd0347c050f9881e98f3d01c7ac68f0ca1d9933901c74020e8041cb13380126ec50c40a5b00ea90112c010d4ca0f0083532a4806aac07518089d0102a010d0c799814aa01d28010b40d140143201c63268a4ca138143001c5ec40b8ca5218f2d0364c05088079600e2b62954c40a4ca9401b2702a4c050840792e1e2494046650880a1080e209323ec6c780a8e80e1c93236c6c68c78c8151801e2e03858c78a80e94008278724b0e08c961062b1ec54398a46b100c3371665228c78498a080370e056180a4280e84013060240804408040007c 12 5 12 7 0 6
def p15_27Data : Forest := fun i => decodeNode 6 18 0x626b5882763488ca2132678041962660049862844075032a30c78b0292807099342007086201cca470361c070762919880632a180d8602a180a06c3c165005328140a0501c164c84636100a8401c124c836360cc78302a0c078301c0cc78201d080202c39070e0192c058ac162a058a4162004cdc132904c781314040dc102b040a4101d0404c1012040441008041f00 i
def p15_27States := dagTrace p15_27Mask p15_27Stock 7 p15_27Data
def p15_27MoveCert : List (DagMoveRecord 256) := []
def p15_27Moves := dagMoves p15_27MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_27Autos : DagMovesOK p15_27Mask p15_27Goal 256 p15_27Moves := dagMovesOfCheck (by decide +kernel)
def p15_27Sample : DagSample := (0x1c0108048160f01834160d0803c08000503414000503c2612020041c0d0983c0612080041601,17)
def p15_27Tags := dagTraceTags p15_27Mask 17 (dagTagBases p15_27Stock 0x2c95200464d8864660c84000010523 0x823c08011b0060380442554e4400002424 17) 7 p15_27Data
def p15_27Check := dagCheckNode p15_27Mask p15_27Goal none (dagKnownCloses p15_27Goal p15_27Cuts) 64 p15_27States p15_27Moves p15_27Links p15_27Sample p15_27Tags
def p15_27RootAt (token : Nat) : Bool :=
  let s := rootState p15_27Stock 7 token
  !dagAllowedRoot p15_27Witnesses s.2.1 || dagLocal p15_27Mask p15_27Goal none (dagKnownCloses p15_27Goal p15_27Cuts) s ||
  dagRef 64 p15_27States p15_27Moves p15_27Links 0 token s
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
theorem p15_27NodeAll_0 : treeBlock 0 16 p15_27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_27NodeAll_16 : treeBlock 16 16 p15_27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_27NodeAll_32 : treeBlock 32 16 p15_27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_27NodeAll_48 : treeBlock 48 16 p15_27Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_27NodeAll_m1_0 : treeBlock 0 32 p15_27Check = true := @treeBlock_merge 0 16 16 p15_27Check p15_27NodeAll_0 p15_27NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_27NodeAll_m1_32 : treeBlock 32 32 p15_27Check = true := @treeBlock_merge 32 16 16 p15_27Check p15_27NodeAll_32 p15_27NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_27NodeAll_m2_0 : treeBlock 0 64 p15_27Check = true := @treeBlock_merge 0 32 32 p15_27Check p15_27NodeAll_m1_0 p15_27NodeAll_m1_32
theorem p15_27NodeAll : treeBlock 0 64 p15_27Check = true := p15_27NodeAll_m2_0
theorem p15_27Roots : dagCheckRoots p15_27Mask p15_27Goal none (dagKnownCloses p15_27Goal p15_27Cuts) p15_27Witnesses (dagRef 64 p15_27States p15_27Moves p15_27Links 0) p15_27Stock 7 = true := p15_27RootAll
theorem p15_27Known : Known p15_27Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p14_27Lower) p7_27Lower) p7_10Lower) p11_11Lower) p13_27Lower) p7_9Lower) p15_11Lower) p15_9Lower) p15_10Lower) p11_10Lower)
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p21_26Mask : Word := 0x1a0681a
abbrev p21_26Goal : Word := targetWord &&& p21_26Mask
def p21_26Stock := projectDAGStock p21_26Mask sBase [0, 2, 4, 6, 8, 9]
def p21_26Fact : Bound := (p21_26Mask,p21_26Stock,5,p21_26Goal)
def p21_26Witnesses := unpackWitnesses p21_26Stock []
def p21_26Cuts : List Bound := [p21_10Fact]
def p21_26Links : DagLinks := dagLookupLinks 0x80e58a24081004 0xc1460a2e5103460fa07883a01b 7 3 10 3 0 4
def p21_26Data : Forest := fun i => decodeNode 3 13 0x5172881a407c03c01d00d8 i
def p21_26States := dagTrace p21_26Mask p21_26Stock 4 p21_26Data
def p21_26MoveCert : List (DagMoveRecord 256) := []
def p21_26Moves := dagMoves p21_26MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_26Autos : DagMovesOK p21_26Mask p21_26Goal 256 p21_26Moves := dagMovesOfCheck (by decide +kernel)
def p21_26Sample : DagSample := (0x3017020041c0d01804301505854060d0185c1601,9)
def p21_26Tags := dagTraceTags p21_26Mask 9 (dagTagBases p21_26Stock 0x1465cc6888a1 0x3a02604c4092a6 9) 4 p21_26Data
def p21_26Check := dagCheckNode p21_26Mask p21_26Goal none (dagKnownCloses p21_26Goal p21_26Cuts) 7 p21_26States p21_26Moves p21_26Links p21_26Sample p21_26Tags
def p21_26RootAt (token : Nat) : Bool :=
  let s := rootState p21_26Stock 4 token
  !dagAllowedRoot p21_26Witnesses s.2.1 || dagLocal p21_26Mask p21_26Goal none (dagKnownCloses p21_26Goal p21_26Cuts) s ||
  dagRef 7 p21_26States p21_26Moves p21_26Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_26RootAll_0 : treeBlock 0 64 p21_26RootAt = true := by decide +kernel
theorem p21_26RootAll : treeBlock 0 64 p21_26RootAt = true := p21_26RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_26NodeAll_0 : treeBlock 0 7 p21_26Check = true := by decide +kernel
theorem p21_26NodeAll : treeBlock 0 7 p21_26Check = true := p21_26NodeAll_0
theorem p21_26Roots : dagCheckRoots p21_26Mask p21_26Goal none (dagKnownCloses p21_26Goal p21_26Cuts) p21_26Witnesses (dagRef 7 p21_26States p21_26Moves p21_26Links 0) p21_26Stock 4 = true := p21_26RootAll
theorem p21_26Known : Known p21_26Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p21_10Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_26Lower : Lower p21_26Mask p21_26Stock p21_26Goal 5 := by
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

def p21_25Mask : Word := 0x1906419
abbrev p21_25Goal : Word := targetWord &&& p21_25Mask
def p21_25Stock := projectDAGStock p21_25Mask sBase [0, 2, 4, 5, 8, 9]
def p21_25Fact : Bound := (p21_25Mask,p21_25Stock,5,p21_25Goal)
def p21_25Witnesses := unpackWitnesses p21_25Stock []
def p21_25Cuts : List Bound := [p21_9Fact]
def p21_25Links : DagLinks := dagLookupLinks 0x80e58a24081004 0xc1460a2e5103460fa07883a01b 7 3 10 3 0 4
def p21_25Data : Forest := fun i => decodeNode 3 13 0x5172881a407c03c01d00d8 i
def p21_25States := dagTrace p21_25Mask p21_25Stock 4 p21_25Data
def p21_25MoveCert : List (DagMoveRecord 256) := []
def p21_25Moves := dagMoves p21_25MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_25Autos : DagMovesOK p21_25Mask p21_25Goal 256 p21_25Moves := dagMovesOfCheck (by decide +kernel)
def p21_25Sample : DagSample := (0x3017020001c0d01800301405050060d0185c1400,9)
def p21_25Tags := dagTraceTags p21_25Mask 9 (dagTagBases p21_25Stock 0x1465cc6888a1 0x3a02604c4092a6 9) 4 p21_25Data
def p21_25Check := dagCheckNode p21_25Mask p21_25Goal none (dagKnownCloses p21_25Goal p21_25Cuts) 7 p21_25States p21_25Moves p21_25Links p21_25Sample p21_25Tags
def p21_25RootAt (token : Nat) : Bool :=
  let s := rootState p21_25Stock 4 token
  !dagAllowedRoot p21_25Witnesses s.2.1 || dagLocal p21_25Mask p21_25Goal none (dagKnownCloses p21_25Goal p21_25Cuts) s ||
  dagRef 7 p21_25States p21_25Moves p21_25Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_25RootAll_0 : treeBlock 0 64 p21_25RootAt = true := by decide +kernel
theorem p21_25RootAll : treeBlock 0 64 p21_25RootAt = true := p21_25RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_25NodeAll_0 : treeBlock 0 7 p21_25Check = true := by decide +kernel
theorem p21_25NodeAll : treeBlock 0 7 p21_25Check = true := p21_25NodeAll_0
theorem p21_25Roots : dagCheckRoots p21_25Mask p21_25Goal none (dagKnownCloses p21_25Goal p21_25Cuts) p21_25Witnesses (dagRef 7 p21_25States p21_25Moves p21_25Links 0) p21_25Stock 4 = true := p21_25RootAll
theorem p21_25Known : Known p21_25Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p21_9Lower)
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

def p21_27Mask : Word := 0x1b06c1b
abbrev p21_27Goal : Word := targetWord &&& p21_27Mask
def p21_27Stock := projectDAGStock p21_27Mask sBase [0, 2, 4, 5, 6, 8, 9]
def p21_27Fact : Bound := (p21_27Mask,p21_27Stock,6,p21_27Goal)
def p21_27Witnesses := unpackWitnesses p21_27Stock []
def p21_27Cuts : List Bound := [p21_11Fact, p21_25Fact]
def p21_27Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p21_27Data : Forest := fun _ => (0,0)
def p21_27States := dagTrace p21_27Mask p21_27Stock 5 p21_27Data
def p21_27MoveCert : List (DagMoveRecord 256) := []
def p21_27Moves := dagMoves p21_27MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_27Autos : DagMovesOK p21_27Mask p21_27Goal 256 p21_27Moves := dagMovesOfCheck (by decide +kernel)
def p21_27Sample : DagSample := (0,0)
def p21_27Tags : Nat → List DagSignals := fun _ => []
def p21_27Check := dagCheckNode p21_27Mask p21_27Goal none (dagKnownCloses p21_27Goal p21_27Cuts) 0 p21_27States p21_27Moves p21_27Links p21_27Sample p21_27Tags
def p21_27RootAt (token : Nat) : Bool :=
  let s := rootState p21_27Stock 5 token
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
theorem p21_27Roots : dagCheckRoots p21_27Mask p21_27Goal none (dagKnownCloses p21_27Goal p21_27Cuts) p21_27Witnesses (dagRef 0 p21_27States p21_27Moves p21_27Links 0) p21_27Stock 5 = true := p21_27RootAll
theorem p21_27Known : Known p21_27Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p21_25Lower) p21_11Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_27Lower : Lower p21_27Mask p21_27Stock p21_27Goal 6 := by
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

def p29_27Mask : Word := 0x1bdec1b
abbrev p29_27Goal : Word := targetWord &&& p29_27Mask
def p29_27Stock := projectDAGStock p29_27Mask sBase [0, 2, 3, 4, 5, 6, 8, 9]
def p29_27Fact : Bound := (p29_27Mask,p29_27Stock,8,p29_27Goal)
def p29_27Witnesses := unpackWitnesses p29_27Stock []
def p29_27Cuts : List Bound := [p29_11Fact, p21_26Fact, p25_26Fact, p21_27Fact, p13_27Fact, p21_25Fact, p21_9Fact, p29_10Fact]
def p29_27Links : DagLinks := dagLookupLinks 0x8844221108844202f170b8184b150a443001 0xe040d334d334c034b028a010a01c9c3c8f44764263425041403e301d201110080077 9 4 12 4 0 5
def p29_27Data : Forest := fun i => decodeNode 4 16 0x40933470345028501c3c3c2f44164213421041103e101d1011100810770 i
def p29_27States := dagTrace p29_27Mask p29_27Stock 7 p29_27Data
def p29_27MoveCert : List (DagMoveRecord 256) := []
def p29_27Moves := dagMoves p29_27MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_27Autos : DagMovesOK p29_27Mask p29_27Goal 256 p29_27Moves := dagMovesOfCheck (by decide +kernel)
def p29_27Sample : DagSample := (0x20120c054061201834160d05034080009848140f05854200f0185c1c0d02004260f080541414,17)
def p29_27Tags := dagTraceTags p29_27Mask 17 (dagTagBases p29_27Stock 0x5e8c1011405454051d0d1070200408 0x430e180822184090140004091833226428 17) 7 p29_27Data
def p29_27Check := dagCheckNode p29_27Mask p29_27Goal none (dagKnownCloses p29_27Goal p29_27Cuts) 15 p29_27States p29_27Moves p29_27Links p29_27Sample p29_27Tags
def p29_27RootAt (token : Nat) : Bool :=
  let s := rootState p29_27Stock 7 token
  !dagAllowedRoot p29_27Witnesses s.2.1 || dagLocal p29_27Mask p29_27Goal none (dagKnownCloses p29_27Goal p29_27Cuts) s ||
  dagRef 15 p29_27States p29_27Moves p29_27Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_27RootAll_0 : treeBlock 0 64 p29_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_27RootAll_64 : treeBlock 64 64 p29_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_27RootAll_128 : treeBlock 128 64 p29_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_27RootAll_192 : treeBlock 192 64 p29_27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_27RootAll_m1_0 : treeBlock 0 128 p29_27RootAt = true := @treeBlock_merge 0 64 64 p29_27RootAt p29_27RootAll_0 p29_27RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_27RootAll_m1_128 : treeBlock 128 128 p29_27RootAt = true := @treeBlock_merge 128 64 64 p29_27RootAt p29_27RootAll_128 p29_27RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_27RootAll_m2_0 : treeBlock 0 256 p29_27RootAt = true := @treeBlock_merge 0 128 128 p29_27RootAt p29_27RootAll_m1_0 p29_27RootAll_m1_128
theorem p29_27RootAll : treeBlock 0 256 p29_27RootAt = true := p29_27RootAll_m2_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_27NodeAll_0 : treeBlock 0 15 p29_27Check = true := by decide +kernel
theorem p29_27NodeAll : treeBlock 0 15 p29_27Check = true := p29_27NodeAll_0
theorem p29_27Roots : dagCheckRoots p29_27Mask p29_27Goal none (dagKnownCloses p29_27Goal p29_27Cuts) p29_27Witnesses (dagRef 15 p29_27States p29_27Moves p29_27Links 0) p29_27Stock 7 = true := p29_27RootAll
theorem p29_27Known : Known p29_27Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p29_10Lower) p21_9Lower) p21_25Lower) p13_27Lower) p21_27Lower) p25_26Lower) p21_26Lower) p29_11Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_27Lower : Lower p29_27Mask p29_27Stock p29_27Goal 8 := by
  apply lowerDag _ _ _ _ p29_27Autos _ _ _ p29_27Known _ p29_27Roots p29_27NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p29_27Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p31_27Mask : Word := 0x1bdef7b
abbrev p31_27Goal : Word := targetWord &&& p31_27Mask
def p31_27Stock := projectDAGStock p31_27Mask sBase [0, 1, 2, 3, 4, 5, 6, 8, 9]
def p31_27Fact : Bound := (p31_27Mask,p31_27Stock,9,p31_27Goal)
def p31_27Witnesses := unpackWitnesses p31_27Stock []
def p31_27Cuts : List Bound := [p31_11Fact, p15_27Fact, p29_27Fact]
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
theorem p31_27Known : Known p31_27Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p29_27Lower) p15_27Lower) p31_11Lower)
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
    rcases h with rfl | rfl | rfl <;> decide +kernel

def prootMask : Word := 0x1ffffff
abbrev prootGoal : Word := targetWord &&& prootMask
def prootStock := projectDAGStock prootMask sBase [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
def prootFact : Bound := (prootMask,prootStock,10,prootGoal)
def prootWitnesses := unpackWitnesses prootStock []
def prootCuts : List Bound := [p31_15Fact, p31_27Fact]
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
theorem prootKnown : Known prootCuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p31_27Lower) p31_15Lower)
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

def exampleCircuit : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [10, 5]⟩, ⟨.or, [2, 8]⟩, ⟨.and, [11, 12]⟩, ⟨.or, [13, 9]⟩, ⟨.or, [11, 8]⟩, ⟨.not, [14]⟩, ⟨.and, [15, 16]⟩, ⟨.and, [4, 6]⟩, ⟨.or, [18, 17]⟩], 19⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exactLower (C : PEqualNP.CircuitLowerBounds.Circuit) (hf : PEqualNP.MetaComplexity.FanInTwo C)
    (hr : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11837671 (5 * i.val + j.val)) C) : 10 ≤ C.size := by
  let raw : List (BitVec 25) := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210]
  let target : BitVec 25 := 0xb4a0e7
  have lower : Lower (fullMask 25) (raw.map BitVec.toNat) target.toNat 10 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) prootLower
  exact promLower raw target 10 _ (by decide +kernel) (by decide +kernel) lower C hf hr

end PEqualNP.Outside.V_meta_123755__k10

open PEqualNP.Outside.V_meta_123755__k10 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_123755__k10 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 10 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11837671 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11837671 (5 * i.val + j.val)) C →
  10 ≤ C.size) := by
  refine ⟨⟨exampleCircuit, ?_, ?_, ?_, ?_⟩, fun C hf _ hr => exactLower C hf hr⟩
  · simp [exampleCircuit, PEqualNP.MetaComplexity.FanInTwo]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
