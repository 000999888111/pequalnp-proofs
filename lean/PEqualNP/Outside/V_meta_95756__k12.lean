import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.V_meta_95756__k12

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


def sBase : List Word := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000]
def targetWord : Word := 0x15375777153f57ff153757771f3f5fff

def p0b5a6bMask : Word := 0xaaaaaaaa0000000000000000
abbrev p0b5a6bGoal : Word := targetWord &&& p0b5a6bMask
def p0b5a6bStock := projectDAGStock p0b5a6bMask sBase [1, 2, 3, 4]
def p0b5a6bFact : Bound := (p0b5a6bMask,p0b5a6bStock,7,p0b5a6bGoal)
def p0b5a6bWitnesses := unpackWitnesses p0b5a6bStock [37451, 299597, 558667, 822871]
def p0b5a6bCuts : List Bound := []
def p0b5a6bLinks : DagLinks := dagLookupLinks 0xdc1b83706e0dc1b83706e0dc1b83706e0dc1b83706e0dc1b83706e0dc1b8370664c4578af0564a83486714a294109200be1744d89a0b21640a901a001 0x2692c81881831454022a330a40c2831c9c072692c7d8817314540225324958d249308c092233484042092c7d881631454021e02478cd1d93070c91b03468071900c64c71892c5d881631454021492d4e4b1262b4589d06213d880e32b34c9cc31f2cc6ca31524c50802b1c09c601f1406c40130c03c200904020000f 11 5 12 6 0 6
def p0b5a6bData : Forest := fun i => decodeNode 5 17 0x1984c0c26639201c9496418d1d260d024699a300419258a620519a224c0e6487034300e18c7092582620118a08020525a192c0b158589c2c421620099584c9c263e131b098a84c5020561027080f8406c2026100f080484020201e0 i
def p0b5a6bStates := dagTrace p0b5a6bMask p0b5a6bStock 6 p0b5a6bData
def p0b5a6bMoveCert : List (DagMoveRecord 256) := []
def p0b5a6bMoves := dagMoves p0b5a6bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b5a6bAutos : DagMovesOK p0b5a6bMask p0b5a6bGoal 256 p0b5a6bMoves := dagMovesOfCheck (by decide +kernel)
def p0b5a6bSample : DagSample := (0xba552d94c9a452590cb2552691c96532791cb2492b954ae5326924b25125924ae47,15)
def p0b5a6bTags := dagTraceTags p0b5a6bMask 15 (dagTagBases p0b5a6bStock 0xca68012ab50ab91 0xc8ebff3a95ca9b3 15) 6 p0b5a6bData
def p0b5a6bCheck := dagCheckNode p0b5a6bMask p0b5a6bGoal none (dagKnownCloses p0b5a6bGoal p0b5a6bCuts) 43 p0b5a6bStates p0b5a6bMoves p0b5a6bLinks p0b5a6bSample p0b5a6bTags
def p0b5a6bRootAt (token : Nat) : Bool :=
  let s := rootState p0b5a6bStock 6 token
  !dagAllowedRoot p0b5a6bWitnesses s.2.1 || dagLocal p0b5a6bMask p0b5a6bGoal none (dagKnownCloses p0b5a6bGoal p0b5a6bCuts) s ||
  dagRef 43 p0b5a6bStates p0b5a6bMoves p0b5a6bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b5a6bRootAll_0 : treeBlock 0 16 p0b5a6bRootAt = true := by decide +kernel
theorem p0b5a6bRootAll : treeBlock 0 16 p0b5a6bRootAt = true := p0b5a6bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b5a6bNodeAll_0 : treeBlock 0 16 p0b5a6bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b5a6bNodeAll_16 : treeBlock 16 16 p0b5a6bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b5a6bNodeAll_32 : treeBlock 32 11 p0b5a6bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b5a6bNodeAll_m1_0 : treeBlock 0 32 p0b5a6bCheck = true := @treeBlock_merge 0 16 16 p0b5a6bCheck p0b5a6bNodeAll_0 p0b5a6bNodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b5a6bNodeAll_m2_0 : treeBlock 0 43 p0b5a6bCheck = true := @treeBlock_merge 0 32 11 p0b5a6bCheck p0b5a6bNodeAll_m1_0 p0b5a6bNodeAll_32
theorem p0b5a6bNodeAll : treeBlock 0 43 p0b5a6bCheck = true := p0b5a6bNodeAll_m2_0
theorem p0b5a6bRoots : dagCheckRoots p0b5a6bMask p0b5a6bGoal none (dagKnownCloses p0b5a6bGoal p0b5a6bCuts) p0b5a6bWitnesses (dagRef 43 p0b5a6bStates p0b5a6bMoves p0b5a6bLinks 0) p0b5a6bStock 6 = true := p0b5a6bRootAll
theorem p0b5a6bKnown : Known p0b5a6bCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b5a6bLower : Lower p0b5a6bMask p0b5a6bStock p0b5a6bGoal 7 := by
  apply lowerDag _ _ _ _ p0b5a6bAutos _ _ _ p0b5a6bKnown _ p0b5a6bRoots p0b5a6bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0b5aMask : Word := 0xaaaaaaaa00000000aaaaaaaa
abbrev p0b5aGoal : Word := targetWord &&& p0b5aMask
def p0b5aStock := projectDAGStock p0b5aMask sBase [1, 2, 3, 4, 6]
def p0b5aFact : Bound := (p0b5aMask,p0b5aStock,8,p0b5aGoal)
def p0b5aWitnesses := unpackWitnesses p0b5aStock [10775, 266765, 526861, 790039, 1054283]
def p0b5aCuts : List Bound := [p0b5a6bFact]
def p0b5aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0b5aData : Forest := fun _ => (0,0)
def p0b5aStates := dagTrace p0b5aMask p0b5aStock 7 p0b5aData
def p0b5aMoveCert : List (DagMoveRecord 256) := []
def p0b5aMoves := dagMoves p0b5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b5aAutos : DagMovesOK p0b5aMask p0b5aGoal 256 p0b5aMoves := dagMovesOfCheck (by decide +kernel)
def p0b5aSample : DagSample := (0,0)
def p0b5aTags : Nat → List DagSignals := fun _ => []
def p0b5aCheck := dagCheckNode p0b5aMask p0b5aGoal none (dagKnownCloses p0b5aGoal p0b5aCuts) 0 p0b5aStates p0b5aMoves p0b5aLinks p0b5aSample p0b5aTags
def p0b5aRootAt (token : Nat) : Bool :=
  let s := rootState p0b5aStock 7 token
  !dagAllowedRoot p0b5aWitnesses s.2.1 || dagLocal p0b5aMask p0b5aGoal none (dagKnownCloses p0b5aGoal p0b5aCuts) s ||
  dagRef 0 p0b5aStates p0b5aMoves p0b5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b5aRootAll_0 : treeBlock 0 32 p0b5aRootAt = true := by decide +kernel
theorem p0b5aRootAll : treeBlock 0 32 p0b5aRootAt = true := p0b5aRootAll_0
theorem p0b5aNodeAll : treeBlock 0 0 p0b5aCheck = true := rfl
theorem p0b5aRoots : dagCheckRoots p0b5aMask p0b5aGoal none (dagKnownCloses p0b5aGoal p0b5aCuts) p0b5aWitnesses (dagRef 0 p0b5aStates p0b5aMoves p0b5aLinks 0) p0b5aStock 7 = true := p0b5aRootAll
theorem p0b5aKnown : Known p0b5aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b5a6bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b5aLower : Lower p0b5aMask p0b5aStock p0b5aGoal 8 := by
  apply lowerDag _ _ _ _ p0b5aAutos _ _ _ p0b5aKnown _ p0b5aRoots p0b5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0b5aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0b6aMask : Word := 0xaaaaaaaaaaaaaaaa
abbrev p0b6aGoal : Word := targetWord &&& p0b6aMask
def p0b6aStock := projectDAGStock p0b6aMask sBase [1, 2, 3, 4, 5]
def p0b6aFact : Bound := (p0b6aMask,p0b6aStock,8,p0b6aGoal)
def p0b6aWitnesses := unpackWitnesses p0b6aStock [10775, 266765, 526861, 790039, 1050147]
def p0b6aCuts : List Bound := []
def p0b6aLinks : DagLinks := dagLookupLinks 0xa00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a00a009659419219208858808808618418407a57437217016e16c16636605c55a15435215014a34814804804803e503e001 0x7f870f24b18310233143e011040f201943fc3877258bd881118a1f0087c660f4071e61c3b92c5cc4084c50f8043a93c72c78e00f1b99a366306a680d24c199a03233462020c30e17c962e620406287c0216c9e2c03456050a80714e1e280284f2789a4c1299224034478708a4b10b10203143e0107b0e4ee1c1c937372666a4b4cc96186372ec66598acab139462126c4048cdc89999032b1e64e38c7c698d8c31516628280dc48198802b0e04e1807c280d840130601e0802408040001f 12 5 12 7 0 6
def p0b6aData : Forest := fun i => decodeNode 5 17 0xf3a651cc38d1985c072d871492ca49e4d8f260793334931844d021260f340719a38041d870c92c6310324f16068a028500e2b0f12050893c3c981cc90e0686c3814960988046282008161c870e0326e19330c96864b02c6e16330b158589c2c421620099b84ccc26561327098f84c6c262a1314081b840cc20561027080f8406c2026100f080484020203e0 i
def p0b6aStates := dagTrace p0b6aMask p0b6aStock 7 p0b6aData
def p0b6aMoveCert : List (DagMoveRecord 256) := []
def p0b6aMoves := dagMoves p0b6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b6aAutos : DagMovesOK p0b6aMask p0b6aGoal 256 p0b6aMoves := dagMovesOfCheck (by decide +kernel)
def p0b6aSample : DagSample := (0x1e8d44e251d86c3e1b1182c1a0b068241a051180c721b0b86c46070681c46310686446130685456290b85472310b81c5a291c8644e07198c472290b84c1e07,28)
def p0b6aTags := dagTraceTags p0b6aMask 28 (dagTagBases p0b6aStock 0xc00454cb067b2a3e62464c118a913cf9093 0xe8d557cb0603aeb74ad65d72aad378b569b 28) 7 p0b6aData
def p0b6aCheck := dagCheckNode p0b6aMask p0b6aGoal none (dagKnownCloses p0b6aGoal p0b6aCuts) 66 p0b6aStates p0b6aMoves p0b6aLinks p0b6aSample p0b6aTags
def p0b6aRootAt (token : Nat) : Bool :=
  let s := rootState p0b6aStock 7 token
  !dagAllowedRoot p0b6aWitnesses s.2.1 || dagLocal p0b6aMask p0b6aGoal none (dagKnownCloses p0b6aGoal p0b6aCuts) s ||
  dagRef 66 p0b6aStates p0b6aMoves p0b6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b6aRootAll_0 : treeBlock 0 32 p0b6aRootAt = true := by decide +kernel
theorem p0b6aRootAll : treeBlock 0 32 p0b6aRootAt = true := p0b6aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b6aNodeAll_0 : treeBlock 0 16 p0b6aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b6aNodeAll_16 : treeBlock 16 16 p0b6aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b6aNodeAll_32 : treeBlock 32 16 p0b6aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b6aNodeAll_48 : treeBlock 48 16 p0b6aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b6aNodeAll_64 : treeBlock 64 2 p0b6aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b6aNodeAll_m1_0 : treeBlock 0 32 p0b6aCheck = true := @treeBlock_merge 0 16 16 p0b6aCheck p0b6aNodeAll_0 p0b6aNodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b6aNodeAll_m1_32 : treeBlock 32 32 p0b6aCheck = true := @treeBlock_merge 32 16 16 p0b6aCheck p0b6aNodeAll_32 p0b6aNodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b6aNodeAll_m2_0 : treeBlock 0 64 p0b6aCheck = true := @treeBlock_merge 0 32 32 p0b6aCheck p0b6aNodeAll_m1_0 p0b6aNodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b6aNodeAll_m3_0 : treeBlock 0 66 p0b6aCheck = true := @treeBlock_merge 0 64 2 p0b6aCheck p0b6aNodeAll_m2_0 p0b6aNodeAll_64
theorem p0b6aNodeAll : treeBlock 0 66 p0b6aCheck = true := p0b6aNodeAll_m3_0
theorem p0b6aRoots : dagCheckRoots p0b6aMask p0b6aGoal none (dagKnownCloses p0b6aGoal p0b6aCuts) p0b6aWitnesses (dagRef 66 p0b6aStates p0b6aMoves p0b6aLinks 0) p0b6aStock 7 = true := p0b6aRootAll
theorem p0b6aKnown : Known p0b6aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b6aLower : Lower p0b6aMask p0b6aStock p0b6aGoal 8 := by
  apply lowerDag _ _ _ _ p0b6aAutos _ _ _ p0b6aKnown _ p0b6aRoots p0b6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0b6bMask : Word := 0xaaaaaaaaaaaaaaaa0000000000000000
abbrev p0b6bGoal : Word := targetWord &&& p0b6bMask
def p0b6bStock := projectDAGStock p0b6bMask sBase [1, 2, 3, 4, 5]
def p0b6bFact : Bound := (p0b6bMask,p0b6bStock,8,p0b6bGoal)
def p0b6bWitnesses := unpackWitnesses p0b6bStock [37451, 299597, 558667, 822871, 1082979]
def p0b6bCuts : List Bound := [p0b5a6bFact]
def p0b6bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0b6bData : Forest := fun _ => (0,0)
def p0b6bStates := dagTrace p0b6bMask p0b6bStock 7 p0b6bData
def p0b6bMoveCert : List (DagMoveRecord 256) := []
def p0b6bMoves := dagMoves p0b6bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b6bAutos : DagMovesOK p0b6bMask p0b6bGoal 256 p0b6bMoves := dagMovesOfCheck (by decide +kernel)
def p0b6bSample : DagSample := (0,0)
def p0b6bTags : Nat → List DagSignals := fun _ => []
def p0b6bCheck := dagCheckNode p0b6bMask p0b6bGoal none (dagKnownCloses p0b6bGoal p0b6bCuts) 0 p0b6bStates p0b6bMoves p0b6bLinks p0b6bSample p0b6bTags
def p0b6bRootAt (token : Nat) : Bool :=
  let s := rootState p0b6bStock 7 token
  !dagAllowedRoot p0b6bWitnesses s.2.1 || dagLocal p0b6bMask p0b6bGoal none (dagKnownCloses p0b6bGoal p0b6bCuts) s ||
  dagRef 0 p0b6bStates p0b6bMoves p0b6bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b6bRootAll_0 : treeBlock 0 32 p0b6bRootAt = true := by decide +kernel
theorem p0b6bRootAll : treeBlock 0 32 p0b6bRootAt = true := p0b6bRootAll_0
theorem p0b6bNodeAll : treeBlock 0 0 p0b6bCheck = true := rfl
theorem p0b6bRoots : dagCheckRoots p0b6bMask p0b6bGoal none (dagKnownCloses p0b6bGoal p0b6bCuts) p0b6bWitnesses (dagRef 0 p0b6bStates p0b6bMoves p0b6bLinks 0) p0b6bStock 7 = true := p0b6bRootAll
theorem p0b6bKnown : Known p0b6bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b5a6bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b6bLower : Lower p0b6bMask p0b6bStock p0b6bGoal 8 := by
  apply lowerDag _ _ _ _ p0b6bAutos _ _ _ p0b6bKnown _ p0b6bRoots p0b6bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0b6bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0b2a4bMask : Word := 0xa0a00000a0a00000a0a00000a0a0000
abbrev p0b2a4bGoal : Word := targetWord &&& p0b2a4bMask
def p0b2a4bStock := projectDAGStock p0b2a4bMask sBase [1, 3, 5, 6]
def p0b2a4bFact : Bound := (p0b2a4bMask,p0b2a4bStock,5,p0b2a4bGoal)
def p0b2a4bWitnesses := unpackWitnesses p0b2a4bStock [25139, 287289, 534067, 799321]
def p0b2a4bCuts : List Bound := []
def p0b2a4bLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p0b2a4bData : Forest := fun i => decodeNode 1 5 0x1e i
def p0b2a4bStates := dagTrace p0b2a4bMask p0b2a4bStock 4 p0b2a4bData
def p0b2a4bMoveCert : List (DagMoveRecord 256) := []
def p0b2a4bMoves := dagMoves p0b2a4bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b2a4bAutos : DagMovesOK p0b2a4bMask p0b2a4bGoal 256 p0b2a4bMoves := dagMovesOfCheck (by decide +kernel)
def p0b2a4bSample : DagSample := (0xb2531994cb21b1c864b2191c8c46613,7)
def p0b2a4bTags := dagTraceTags p0b2a4bMask 7 (dagTagBases p0b2a4bStock 0xc008e71 0xa8aef21 7) 4 p0b2a4bData
def p0b2a4bCheck := dagCheckNode p0b2a4bMask p0b2a4bGoal none (dagKnownCloses p0b2a4bGoal p0b2a4bCuts) 1 p0b2a4bStates p0b2a4bMoves p0b2a4bLinks p0b2a4bSample p0b2a4bTags
def p0b2a4bRootAt (token : Nat) : Bool :=
  let s := rootState p0b2a4bStock 4 token
  !dagAllowedRoot p0b2a4bWitnesses s.2.1 || dagLocal p0b2a4bMask p0b2a4bGoal none (dagKnownCloses p0b2a4bGoal p0b2a4bCuts) s ||
  dagRef 1 p0b2a4bStates p0b2a4bMoves p0b2a4bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b2a4bRootAll_0 : treeBlock 0 16 p0b2a4bRootAt = true := by decide +kernel
theorem p0b2a4bRootAll : treeBlock 0 16 p0b2a4bRootAt = true := p0b2a4bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b2a4bNodeAll_0 : treeBlock 0 1 p0b2a4bCheck = true := by decide +kernel
theorem p0b2a4bNodeAll : treeBlock 0 1 p0b2a4bCheck = true := p0b2a4bNodeAll_0
theorem p0b2a4bRoots : dagCheckRoots p0b2a4bMask p0b2a4bGoal none (dagKnownCloses p0b2a4bGoal p0b2a4bCuts) p0b2a4bWitnesses (dagRef 1 p0b2a4bStates p0b2a4bMoves p0b2a4bLinks 0) p0b2a4bStock 4 = true := p0b2a4bRootAll
theorem p0b2a4bKnown : Known p0b2a4bCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b2a4bLower : Lower p0b2a4bMask p0b2a4bStock p0b2a4bGoal 5 := by
  apply lowerDag _ _ _ _ p0b2a4bAutos _ _ _ p0b2a4bKnown _ p0b2a4bRoots p0b2a4bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0b2aMask : Word := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
abbrev p0b2aGoal : Word := targetWord &&& p0b2aMask
def p0b2aStock := projectDAGStock p0b2aMask sBase [1, 3, 4, 5, 6]
def p0b2aFact : Bound := (p0b2aMask,p0b2aStock,6,p0b2aGoal)
def p0b2aWitnesses := unpackWitnesses p0b2aStock [16931, 287289, 545337, 788003, 1054283]
def p0b2aCuts : List Bound := [p0b2a4bFact]
def p0b2aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0b2aData : Forest := fun _ => (0,0)
def p0b2aStates := dagTrace p0b2aMask p0b2aStock 5 p0b2aData
def p0b2aMoveCert : List (DagMoveRecord 256) := []
def p0b2aMoves := dagMoves p0b2aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b2aAutos : DagMovesOK p0b2aMask p0b2aGoal 256 p0b2aMoves := dagMovesOfCheck (by decide +kernel)
def p0b2aSample : DagSample := (0,0)
def p0b2aTags : Nat → List DagSignals := fun _ => []
def p0b2aCheck := dagCheckNode p0b2aMask p0b2aGoal none (dagKnownCloses p0b2aGoal p0b2aCuts) 0 p0b2aStates p0b2aMoves p0b2aLinks p0b2aSample p0b2aTags
def p0b2aRootAt (token : Nat) : Bool :=
  let s := rootState p0b2aStock 5 token
  !dagAllowedRoot p0b2aWitnesses s.2.1 || dagLocal p0b2aMask p0b2aGoal none (dagKnownCloses p0b2aGoal p0b2aCuts) s ||
  dagRef 0 p0b2aStates p0b2aMoves p0b2aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b2aRootAll_0 : treeBlock 0 32 p0b2aRootAt = true := by decide +kernel
theorem p0b2aRootAll : treeBlock 0 32 p0b2aRootAt = true := p0b2aRootAll_0
theorem p0b2aNodeAll : treeBlock 0 0 p0b2aCheck = true := rfl
theorem p0b2aRoots : dagCheckRoots p0b2aMask p0b2aGoal none (dagKnownCloses p0b2aGoal p0b2aCuts) p0b2aWitnesses (dagRef 0 p0b2aStates p0b2aMoves p0b2aLinks 0) p0b2aStock 5 = true := p0b2aRootAll
theorem p0b2aKnown : Known p0b2aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b2a4bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b2aLower : Lower p0b2aMask p0b2aStock p0b2aGoal 6 := by
  apply lowerDag _ _ _ _ p0b2aAutos _ _ _ p0b2aKnown _ p0b2aRoots p0b2aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0b2aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0b1b5aMask : Word := 0x888888880000000088888888
abbrev p0b1b5aGoal : Word := targetWord &&& p0b1b5aMask
def p0b1b5aStock := projectDAGStock p0b1b5aMask sBase [2, 3, 4, 6]
def p0b1b5aFact : Bound := (p0b1b5aMask,p0b1b5aStock,5,p0b1b5aGoal)
def p0b1b5aWitnesses := unpackWitnesses p0b1b5aStock [5647, 265743, 527895, 792139]
def p0b1b5aCuts : List Bound := []
def p0b1b5aLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p0b1b5aData : Forest := fun i => decodeNode 1 5 0x1e i
def p0b1b5aStates := dagTrace p0b1b5aMask p0b1b5aStock 4 p0b1b5aData
def p0b1b5aMoveCert : List (DagMoveRecord 256) := []
def p0b1b5aMoves := dagMoves p0b1b5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1b5aAutos : DagMovesOK p0b1b5aMask p0b1b5aGoal 256 p0b1b5aMoves := dagMovesOfCheck (by decide +kernel)
def p0b1b5aSample : DagSample := (0x2594c961b0782cae532582c1e07,6)
def p0b1b5aTags := dagTraceTags p0b1b5aMask 6 (dagTagBases p0b1b5aStock 0x934681 0xd84ecd 6) 4 p0b1b5aData
def p0b1b5aCheck := dagCheckNode p0b1b5aMask p0b1b5aGoal none (dagKnownCloses p0b1b5aGoal p0b1b5aCuts) 1 p0b1b5aStates p0b1b5aMoves p0b1b5aLinks p0b1b5aSample p0b1b5aTags
def p0b1b5aRootAt (token : Nat) : Bool :=
  let s := rootState p0b1b5aStock 4 token
  !dagAllowedRoot p0b1b5aWitnesses s.2.1 || dagLocal p0b1b5aMask p0b1b5aGoal none (dagKnownCloses p0b1b5aGoal p0b1b5aCuts) s ||
  dagRef 1 p0b1b5aStates p0b1b5aMoves p0b1b5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1b5aRootAll_0 : treeBlock 0 16 p0b1b5aRootAt = true := by decide +kernel
theorem p0b1b5aRootAll : treeBlock 0 16 p0b1b5aRootAt = true := p0b1b5aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1b5aNodeAll_0 : treeBlock 0 1 p0b1b5aCheck = true := by decide +kernel
theorem p0b1b5aNodeAll : treeBlock 0 1 p0b1b5aCheck = true := p0b1b5aNodeAll_0
theorem p0b1b5aRoots : dagCheckRoots p0b1b5aMask p0b1b5aGoal none (dagKnownCloses p0b1b5aGoal p0b1b5aCuts) p0b1b5aWitnesses (dagRef 1 p0b1b5aStates p0b1b5aMoves p0b1b5aLinks 0) p0b1b5aStock 4 = true := p0b1b5aRootAll
theorem p0b1b5aKnown : Known p0b1b5aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1b5aLower : Lower p0b1b5aMask p0b1b5aStock p0b1b5aGoal 5 := by
  apply lowerDag _ _ _ _ p0b1b5aAutos _ _ _ p0b1b5aKnown _ p0b1b5aRoots p0b1b5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0b1bMask : Word := 0x88888888888888888888888888888888
abbrev p0b1bGoal : Word := targetWord &&& p0b1bMask
def p0b1bStock := projectDAGStock p0b1bMask sBase [2, 3, 4, 5, 6]
def p0b1bFact : Bound := (p0b1bMask,p0b1bStock,6,p0b1bGoal)
def p0b1bWitnesses := unpackWitnesses p0b1bStock [5647, 265743, 527895, 788003, 1054283]
def p0b1bCuts : List Bound := [p0b1b5aFact]
def p0b1bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0b1bData : Forest := fun _ => (0,0)
def p0b1bStates := dagTrace p0b1bMask p0b1bStock 5 p0b1bData
def p0b1bMoveCert : List (DagMoveRecord 256) := []
def p0b1bMoves := dagMoves p0b1bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1bAutos : DagMovesOK p0b1bMask p0b1bGoal 256 p0b1bMoves := dagMovesOfCheck (by decide +kernel)
def p0b1bSample : DagSample := (0,0)
def p0b1bTags : Nat → List DagSignals := fun _ => []
def p0b1bCheck := dagCheckNode p0b1bMask p0b1bGoal none (dagKnownCloses p0b1bGoal p0b1bCuts) 0 p0b1bStates p0b1bMoves p0b1bLinks p0b1bSample p0b1bTags
def p0b1bRootAt (token : Nat) : Bool :=
  let s := rootState p0b1bStock 5 token
  !dagAllowedRoot p0b1bWitnesses s.2.1 || dagLocal p0b1bMask p0b1bGoal none (dagKnownCloses p0b1bGoal p0b1bCuts) s ||
  dagRef 0 p0b1bStates p0b1bMoves p0b1bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1bRootAll_0 : treeBlock 0 32 p0b1bRootAt = true := by decide +kernel
theorem p0b1bRootAll : treeBlock 0 32 p0b1bRootAt = true := p0b1bRootAll_0
theorem p0b1bNodeAll : treeBlock 0 0 p0b1bCheck = true := rfl
theorem p0b1bRoots : dagCheckRoots p0b1bMask p0b1bGoal none (dagKnownCloses p0b1bGoal p0b1bCuts) p0b1bWitnesses (dagRef 0 p0b1bStates p0b1bMoves p0b1bLinks 0) p0b1bStock 5 = true := p0b1bRootAll
theorem p0b1bKnown : Known p0b1bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1b5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1bLower : Lower p0b1bMask p0b1bStock p0b1bGoal 6 := by
  apply lowerDag _ _ _ _ p0b1bAutos _ _ _ p0b1bKnown _ p0b1bRoots p0b1bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0b1bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0b4a6bMask : Word := 0xaaaa0000aaaa0000000000000000
abbrev p0b4a6bGoal : Word := targetWord &&& p0b4a6bMask
def p0b4a6bStock := projectDAGStock p0b4a6bMask sBase [1, 2, 3, 5]
def p0b4a6bFact : Bound := (p0b4a6bMask,p0b4a6bStock,5,p0b4a6bGoal)
def p0b4a6bWitnesses := unpackWitnesses p0b4a6bStock [37451, 299597, 558667, 820835]
def p0b4a6bCuts : List Bound := []
def p0b4a6bLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p0b4a6bData : Forest := fun i => decodeNode 1 5 0x1e i
def p0b4a6bStates := dagTrace p0b4a6bMask p0b4a6bStock 4 p0b4a6bData
def p0b4a6bMoveCert : List (DagMoveRecord 256) := []
def p0b4a6bMoves := dagMoves p0b4a6bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b4a6bAutos : DagMovesOK p0b4a6bMask p0b4a6bGoal 256 p0b4a6bMoves := dagMovesOfCheck (by decide +kernel)
def p0b4a6bSample : DagSample := (0x2699496493191cce65269249643,6)
def p0b4a6bTags := dagTraceTags p0b4a6bMask 6 (dagTagBases p0b4a6bStock 0x912b09 0x33399d 6) 4 p0b4a6bData
def p0b4a6bCheck := dagCheckNode p0b4a6bMask p0b4a6bGoal none (dagKnownCloses p0b4a6bGoal p0b4a6bCuts) 1 p0b4a6bStates p0b4a6bMoves p0b4a6bLinks p0b4a6bSample p0b4a6bTags
def p0b4a6bRootAt (token : Nat) : Bool :=
  let s := rootState p0b4a6bStock 4 token
  !dagAllowedRoot p0b4a6bWitnesses s.2.1 || dagLocal p0b4a6bMask p0b4a6bGoal none (dagKnownCloses p0b4a6bGoal p0b4a6bCuts) s ||
  dagRef 1 p0b4a6bStates p0b4a6bMoves p0b4a6bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b4a6bRootAll_0 : treeBlock 0 16 p0b4a6bRootAt = true := by decide +kernel
theorem p0b4a6bRootAll : treeBlock 0 16 p0b4a6bRootAt = true := p0b4a6bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b4a6bNodeAll_0 : treeBlock 0 1 p0b4a6bCheck = true := by decide +kernel
theorem p0b4a6bNodeAll : treeBlock 0 1 p0b4a6bCheck = true := p0b4a6bNodeAll_0
theorem p0b4a6bRoots : dagCheckRoots p0b4a6bMask p0b4a6bGoal none (dagKnownCloses p0b4a6bGoal p0b4a6bCuts) p0b4a6bWitnesses (dagRef 1 p0b4a6bStates p0b4a6bMoves p0b4a6bLinks 0) p0b4a6bStock 4 = true := p0b4a6bRootAll
theorem p0b4a6bKnown : Known p0b4a6bCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b4a6bLower : Lower p0b4a6bMask p0b4a6bStock p0b4a6bGoal 5 := by
  apply lowerDag _ _ _ _ p0b4a6bAutos _ _ _ p0b4a6bKnown _ p0b4a6bRoots p0b4a6bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0b4aMask : Word := 0xaaaa0000aaaa0000aaaa0000aaaa
abbrev p0b4aGoal : Word := targetWord &&& p0b4aMask
def p0b4aStock := projectDAGStock p0b4aMask sBase [1, 2, 3, 5, 6]
def p0b4aFact : Bound := (p0b4aMask,p0b4aStock,6,p0b4aGoal)
def p0b4aWitnesses := unpackWitnesses p0b4aStock [16931, 266765, 526861, 788003, 1054283]
def p0b4aCuts : List Bound := [p0b4a6bFact]
def p0b4aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0b4aData : Forest := fun _ => (0,0)
def p0b4aStates := dagTrace p0b4aMask p0b4aStock 5 p0b4aData
def p0b4aMoveCert : List (DagMoveRecord 256) := []
def p0b4aMoves := dagMoves p0b4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b4aAutos : DagMovesOK p0b4aMask p0b4aGoal 256 p0b4aMoves := dagMovesOfCheck (by decide +kernel)
def p0b4aSample : DagSample := (0,0)
def p0b4aTags : Nat → List DagSignals := fun _ => []
def p0b4aCheck := dagCheckNode p0b4aMask p0b4aGoal none (dagKnownCloses p0b4aGoal p0b4aCuts) 0 p0b4aStates p0b4aMoves p0b4aLinks p0b4aSample p0b4aTags
def p0b4aRootAt (token : Nat) : Bool :=
  let s := rootState p0b4aStock 5 token
  !dagAllowedRoot p0b4aWitnesses s.2.1 || dagLocal p0b4aMask p0b4aGoal none (dagKnownCloses p0b4aGoal p0b4aCuts) s ||
  dagRef 0 p0b4aStates p0b4aMoves p0b4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b4aRootAll_0 : treeBlock 0 32 p0b4aRootAt = true := by decide +kernel
theorem p0b4aRootAll : treeBlock 0 32 p0b4aRootAt = true := p0b4aRootAll_0
theorem p0b4aNodeAll : treeBlock 0 0 p0b4aCheck = true := rfl
theorem p0b4aRoots : dagCheckRoots p0b4aMask p0b4aGoal none (dagKnownCloses p0b4aGoal p0b4aCuts) p0b4aWitnesses (dagRef 0 p0b4aStates p0b4aMoves p0b4aLinks 0) p0b4aStock 5 = true := p0b4aRootAll
theorem p0b4aKnown : Known p0b4aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b4a6bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b4aLower : Lower p0b4aMask p0b4aStock p0b4aGoal 6 := by
  apply lowerDag _ _ _ _ p0b4aAutos _ _ _ p0b4aKnown _ p0b4aRoots p0b4aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0b4aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0b4bMask : Word := 0xaaaa0000aaaa0000aaaa0000aaaa0000
abbrev p0b4bGoal : Word := targetWord &&& p0b4bMask
def p0b4bStock := projectDAGStock p0b4bMask sBase [1, 2, 3, 5, 6]
def p0b4bFact : Bound := (p0b4bMask,p0b4bStock,6,p0b4bGoal)
def p0b4bWitnesses := unpackWitnesses p0b4bStock [10775, 271895, 535069, 796211, 1061465]
def p0b4bCuts : List Bound := [p0b2a4bFact]
def p0b4bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0b4bData : Forest := fun _ => (0,0)
def p0b4bStates := dagTrace p0b4bMask p0b4bStock 5 p0b4bData
def p0b4bMoveCert : List (DagMoveRecord 256) := []
def p0b4bMoves := dagMoves p0b4bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b4bAutos : DagMovesOK p0b4bMask p0b4bGoal 256 p0b4bMoves := dagMovesOfCheck (by decide +kernel)
def p0b4bSample : DagSample := (0,0)
def p0b4bTags : Nat → List DagSignals := fun _ => []
def p0b4bCheck := dagCheckNode p0b4bMask p0b4bGoal none (dagKnownCloses p0b4bGoal p0b4bCuts) 0 p0b4bStates p0b4bMoves p0b4bLinks p0b4bSample p0b4bTags
def p0b4bRootAt (token : Nat) : Bool :=
  let s := rootState p0b4bStock 5 token
  !dagAllowedRoot p0b4bWitnesses s.2.1 || dagLocal p0b4bMask p0b4bGoal none (dagKnownCloses p0b4bGoal p0b4bCuts) s ||
  dagRef 0 p0b4bStates p0b4bMoves p0b4bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b4bRootAll_0 : treeBlock 0 32 p0b4bRootAt = true := by decide +kernel
theorem p0b4bRootAll : treeBlock 0 32 p0b4bRootAt = true := p0b4bRootAll_0
theorem p0b4bNodeAll : treeBlock 0 0 p0b4bCheck = true := rfl
theorem p0b4bRoots : dagCheckRoots p0b4bMask p0b4bGoal none (dagKnownCloses p0b4bGoal p0b4bCuts) p0b4bWitnesses (dagRef 0 p0b4bStates p0b4bMoves p0b4bLinks 0) p0b4bStock 5 = true := p0b4bRootAll
theorem p0b4bKnown : Known p0b4bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b2a4bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b4bLower : Lower p0b4bMask p0b4bStock p0b4bGoal 6 := by
  apply lowerDag _ _ _ _ p0b4bAutos _ _ _ p0b4bKnown _ p0b4bRoots p0b4bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0b4bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0bMask : Word := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
abbrev p0bGoal : Word := targetWord &&& p0bMask
def p0bStock := projectDAGStock p0bMask sBase [1, 2, 3, 4, 5, 6]
def p0bFact : Bound := (p0bMask,p0bStock,10,p0bGoal)
def p0bWitnesses := unpackWitnesses p0bStock [10775, 266765, 526861, 790039, 1050147, 1316427]
def p0bCuts : List Bound := [p0b5aFact, p0b6aFact, p0b6bFact, p0b2aFact, p0b1bFact, p0b4aFact, p0b4bFact, p0b2a4bFact]
def p0bLinks : DagLinks := dagLookupLinks 0x3a01ce1e60f303981cc0e607303981cc0e607303981cc0e607303981cc0e607303981cc0e607303981cc0e607303981cc0e607303981cc0e31f183845c20de1ef03743b81dc06e03701b42da06d03681b40da06d03681b40da06c87587ac0d606b03489a40d10e8833879a1ca1e40b1c38e0c60e303181882c30e183045820c106083041820c106083041820c105f8af45781ba15d02e43720b80dc02d476a0b505a82d416a0b505a82d416a0b505a82d41681b405a02d01680b215886c03600ae15702b43581a91d4829c54e0a705306905369962c81a156e726e2b511852b66553252d2048463c319a4bc85832440abc068001 0x9401c9402493625916207d008933309201c92329903148600891630903288592c7b6208e6408fc388e6207a0088d6208c31a87314790088d9308a640896348831c8c9308bc388a62078008896207700888620879308592c756208631c8592c7462084620823148493083624836208293081024803347f034806207f01e7e0087e3347b92c756207d3307c01c7b92c746207a340799307834077334760107592c74620736306892c233146d92d6792c5a62b4b6203e32b393273131f2b31522314706256c620723307103121008709356b92c6f31d4a3146e01c200086dc386c9366b9325662954625496203c329383251f3146a01e6900e6892d6792c5f62b5d6274f621486204432b433273031f2d31b2a3151e3146602b650276401f6301b620136100f606315f6205e031420251d0085d92c5c3405b32a1c0085ac3859931589305792c566205331a4e314550251b0085492c5362a5234051334500101a0084f92c4e62a2e31d193144d0264c00e4b92c4a6274962148620413273a31f3731b29315183144701b4600f45631446204392c4263541620283144002a3f01e3ec383d9303c6203b3243a3143601a39c383892c376203632a2731435035340343301e3200831c383092c2f6262e3142d92c263142c02a2bc382a92c2962028332273262631a2502a2401e2392d2292c2162b206271f6211e6201d32b1c3271b31f1a31b19315183141702b1601f150131492d1392c1262b11627106210f6200e32b0d3270c31f0b31b0a315093140802b070270601f0501b040130300f02009010080003f 13 5 12 8 0 6
def p0bData : Forest := fun i => decodeNode 8 20 0x2493330713296f6306d3286cc385d6205d9305793054c38536205362052620519304f31c4b92c499303d6203c9303b0243b6203501e35334283302201c2192c1f3401d9301c3401b3341b0101b92c19620196301633013031139351231d1201c12c3811936119321101e1100e1192d1092c1002b100271001f1001b100131000f106310f6200f0310f92c0e3400e32a0ec380d9310d9300d92c0d6200d0250d92c0c62a0c3400c3340c0100c92c0b62a0b0260b00e0b92c0a6270a6210a6200a01b0a00f0a631096200992c08635086200802a0801e08c380793007620073240731407c380692c066200632a06035060340601e0600806c380592c05626053140592c0402a04c380392c0362003332033260331a0302a0301e0392d0292c0262b0262702621026200232b023270231f0231b02315023140202b0201f020130292d0192c0162b0162701621016200132b013270131f0131b01315013140102b010270101f0101b010130100f01009010080103f00 i
def p0bStates := dagTrace p0bMask p0bStock 9 p0bData
def p0bMoveCert : List (DagMoveRecord 256) := []
def p0bMoves := dagMoves p0bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0bAutos : DagMovesOK p0bMask p0bGoal 256 p0bMoves := dagMovesOfCheck (by decide +kernel)
def p0bSample : DagSample := (0x158a43a151984c560b0b8149653078243a05078141a0133994ae472c92472290e8641a0b25924e6712d86c4e350782c2e1b06854462906864761b0781cba552b94c96431c8c446210f86c4e072c864b6530b81c7219359a42e1316894da690b854f2693190c960b,46)
def p0bTags := dagTraceTags p0bMask 46 (dagTagBases p0bStock 0x438c01c125a0091440c0b4640276dab522483eb70299549b0123048a0d044b1b3643 0x438e01c325ec091450d1b6691e645abd335f3eabdadb54bf31eb8c9e2fac3f5b76cb 46) 9 p0bData
def p0bCheck := dagCheckNode p0bMask p0bGoal none (dagKnownCloses p0bGoal p0bCuts) 149 p0bStates p0bMoves p0bLinks p0bSample p0bTags
def p0bRootAt (token : Nat) : Bool :=
  let s := rootState p0bStock 9 token
  !dagAllowedRoot p0bWitnesses s.2.1 || dagLocal p0bMask p0bGoal none (dagKnownCloses p0bGoal p0bCuts) s ||
  dagRef 149 p0bStates p0bMoves p0bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0bRootAll_0 : treeBlock 0 64 p0bRootAt = true := by decide +kernel
theorem p0bRootAll : treeBlock 0 64 p0bRootAt = true := p0bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0bNodeAll_0 : treeBlock 0 16 p0bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0bNodeAll_16 : treeBlock 16 16 p0bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0bNodeAll_32 : treeBlock 32 16 p0bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0bNodeAll_48 : treeBlock 48 16 p0bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0bNodeAll_64 : treeBlock 64 16 p0bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0bNodeAll_80 : treeBlock 80 16 p0bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0bNodeAll_96 : treeBlock 96 16 p0bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0bNodeAll_112 : treeBlock 112 16 p0bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0bNodeAll_128 : treeBlock 128 16 p0bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0bNodeAll_144 : treeBlock 144 5 p0bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0bNodeAll_m1_0 : treeBlock 0 32 p0bCheck = true := @treeBlock_merge 0 16 16 p0bCheck p0bNodeAll_0 p0bNodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0bNodeAll_m1_32 : treeBlock 32 32 p0bCheck = true := @treeBlock_merge 32 16 16 p0bCheck p0bNodeAll_32 p0bNodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0bNodeAll_m1_64 : treeBlock 64 32 p0bCheck = true := @treeBlock_merge 64 16 16 p0bCheck p0bNodeAll_64 p0bNodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0bNodeAll_m1_96 : treeBlock 96 32 p0bCheck = true := @treeBlock_merge 96 16 16 p0bCheck p0bNodeAll_96 p0bNodeAll_112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0bNodeAll_m1_128 : treeBlock 128 21 p0bCheck = true := @treeBlock_merge 128 16 5 p0bCheck p0bNodeAll_128 p0bNodeAll_144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0bNodeAll_m2_0 : treeBlock 0 64 p0bCheck = true := @treeBlock_merge 0 32 32 p0bCheck p0bNodeAll_m1_0 p0bNodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0bNodeAll_m2_64 : treeBlock 64 64 p0bCheck = true := @treeBlock_merge 64 32 32 p0bCheck p0bNodeAll_m1_64 p0bNodeAll_m1_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0bNodeAll_m3_0 : treeBlock 0 128 p0bCheck = true := @treeBlock_merge 0 64 64 p0bCheck p0bNodeAll_m2_0 p0bNodeAll_m2_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0bNodeAll_m4_0 : treeBlock 0 149 p0bCheck = true := @treeBlock_merge 0 128 21 p0bCheck p0bNodeAll_m3_0 p0bNodeAll_m1_128
theorem p0bNodeAll : treeBlock 0 149 p0bCheck = true := p0bNodeAll_m4_0
theorem p0bRoots : dagCheckRoots p0bMask p0bGoal none (dagKnownCloses p0bGoal p0bCuts) p0bWitnesses (dagRef 149 p0bStates p0bMoves p0bLinks 0) p0bStock 9 = true := p0bRootAll
theorem p0bKnown : Known p0bCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b2a4bLower) p0b4bLower) p0b4aLower) p0b1bLower) p0b2aLower) p0b6bLower) p0b6aLower) p0b5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0bLower : Lower p0bMask p0bStock p0bGoal 10 := by
  apply lowerDag _ _ _ _ p0bAutos _ _ _ p0bKnown _ p0bRoots p0bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p3b5b6aMask : Word := 0xff00ff0000000000
abbrev p3b5b6aGoal : Word := targetWord &&& p3b5b6aMask
def p3b5b6aStock := projectDAGStock p3b5b6aMask sBase [0, 1, 2, 4]
def p3b5b6aFact : Bound := (p3b5b6aMask,p3b5b6aStock,7,p3b5b6aGoal)
def p3b5b6aWitnesses := unpackWitnesses p3b5b6aStock [21547, 283179, 545325, 807481]
def p3b5b6aCuts : List Bound := []
def p3b5b6aLinks : DagLinks := dagLookupLinks 0xdc1b83706e0dc1b83706e0dc1b83706e0dc1b83706e0dc1b83706e0dc1b8370664c83887105a4b03586a0d21a41292314227c4e89b1322640a901a001 0x2992c99881831454022a624aa4d2992c958817314540228324a18d273189d8a2692c9588163145402246308ccc220288407209307cc91e03474071c6306d891a034640a1892c5d881631454021492d4e4b1262b4589d06213d880e32b34c9cc31f2cc6ca31524c50802b1c09c601f1406c40130c03c200904020000f 11 5 12 6 0 6
def p3b5b6aData : Forest := fun i => decodeNode 5 17 0x49a4a4b20c68e6286496298814c60933048142007112607324381a18070cc605624281a100a092582620118a08020525a192c0b158589c2c421620099584c9c263e131b098a84c5020561027080f8406c2026100f080484020201e0 i
def p3b5b6aStates := dagTrace p3b5b6aMask p3b5b6aStock 6 p3b5b6aData
def p3b5b6aMoveCert : List (DagMoveRecord 256) := []
def p3b5b6aMoves := dagMoves p3b5b6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b5b6aAutos : DagMovesOK p3b5b6aMask p3b5b6aGoal 256 p3b5b6aMoves := dagMovesOfCheck (by decide +kernel)
def p3b5b6aSample : DagSample := (0x7a3c1d8e85a2c158a8723c168b8563a178b872291f0f07c3a168a472381f0b85629,15)
def p3b5b6aTags := dagTraceTags p3b5b6aMask 15 (dagTagBases p3b5b6aStock 0xca695a895c90049 0xc8ed4ae94d9ffcd 15) 6 p3b5b6aData
def p3b5b6aCheck := dagCheckNode p3b5b6aMask p3b5b6aGoal none (dagKnownCloses p3b5b6aGoal p3b5b6aCuts) 43 p3b5b6aStates p3b5b6aMoves p3b5b6aLinks p3b5b6aSample p3b5b6aTags
def p3b5b6aRootAt (token : Nat) : Bool :=
  let s := rootState p3b5b6aStock 6 token
  !dagAllowedRoot p3b5b6aWitnesses s.2.1 || dagLocal p3b5b6aMask p3b5b6aGoal none (dagKnownCloses p3b5b6aGoal p3b5b6aCuts) s ||
  dagRef 43 p3b5b6aStates p3b5b6aMoves p3b5b6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b5b6aRootAll_0 : treeBlock 0 16 p3b5b6aRootAt = true := by decide +kernel
theorem p3b5b6aRootAll : treeBlock 0 16 p3b5b6aRootAt = true := p3b5b6aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b5b6aNodeAll_0 : treeBlock 0 16 p3b5b6aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b5b6aNodeAll_16 : treeBlock 16 16 p3b5b6aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b5b6aNodeAll_32 : treeBlock 32 11 p3b5b6aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b5b6aNodeAll_m1_0 : treeBlock 0 32 p3b5b6aCheck = true := @treeBlock_merge 0 16 16 p3b5b6aCheck p3b5b6aNodeAll_0 p3b5b6aNodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b5b6aNodeAll_m2_0 : treeBlock 0 43 p3b5b6aCheck = true := @treeBlock_merge 0 32 11 p3b5b6aCheck p3b5b6aNodeAll_m1_0 p3b5b6aNodeAll_32
theorem p3b5b6aNodeAll : treeBlock 0 43 p3b5b6aCheck = true := p3b5b6aNodeAll_m2_0
theorem p3b5b6aRoots : dagCheckRoots p3b5b6aMask p3b5b6aGoal none (dagKnownCloses p3b5b6aGoal p3b5b6aCuts) p3b5b6aWitnesses (dagRef 43 p3b5b6aStates p3b5b6aMoves p3b5b6aLinks 0) p3b5b6aStock 6 = true := p3b5b6aRootAll
theorem p3b5b6aKnown : Known p3b5b6aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b5b6aLower : Lower p3b5b6aMask p3b5b6aStock p3b5b6aGoal 7 := by
  apply lowerDag _ _ _ _ p3b5b6aAutos _ _ _ p3b5b6aKnown _ p3b5b6aRoots p3b5b6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p3b6aMask : Word := 0xff00ff00ff00ff00
abbrev p3b6aGoal : Word := targetWord &&& p3b6aMask
def p3b6aStock := projectDAGStock p3b6aMask sBase [0, 1, 2, 4, 5]
def p3b6aFact : Bound := (p3b6aMask,p3b6aStock,8,p3b6aGoal)
def p3b6aWitnesses := unpackWitnesses p3b6aStock [6157, 276510, 528909, 793630, 1054251]
def p3b6aCuts : List Bound := [p3b5b6aFact]
def p3b6aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p3b6aData : Forest := fun _ => (0,0)
def p3b6aStates := dagTrace p3b6aMask p3b6aStock 7 p3b6aData
def p3b6aMoveCert : List (DagMoveRecord 256) := []
def p3b6aMoves := dagMoves p3b6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b6aAutos : DagMovesOK p3b6aMask p3b6aGoal 256 p3b6aMoves := dagMovesOfCheck (by decide +kernel)
def p3b6aSample : DagSample := (0,0)
def p3b6aTags : Nat → List DagSignals := fun _ => []
def p3b6aCheck := dagCheckNode p3b6aMask p3b6aGoal none (dagKnownCloses p3b6aGoal p3b6aCuts) 0 p3b6aStates p3b6aMoves p3b6aLinks p3b6aSample p3b6aTags
def p3b6aRootAt (token : Nat) : Bool :=
  let s := rootState p3b6aStock 7 token
  !dagAllowedRoot p3b6aWitnesses s.2.1 || dagLocal p3b6aMask p3b6aGoal none (dagKnownCloses p3b6aGoal p3b6aCuts) s ||
  dagRef 0 p3b6aStates p3b6aMoves p3b6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b6aRootAll_0 : treeBlock 0 32 p3b6aRootAt = true := by decide +kernel
theorem p3b6aRootAll : treeBlock 0 32 p3b6aRootAt = true := p3b6aRootAll_0
theorem p3b6aNodeAll : treeBlock 0 0 p3b6aCheck = true := rfl
theorem p3b6aRoots : dagCheckRoots p3b6aMask p3b6aGoal none (dagKnownCloses p3b6aGoal p3b6aCuts) p3b6aWitnesses (dagRef 0 p3b6aStates p3b6aMoves p3b6aLinks 0) p3b6aStock 7 = true := p3b6aRootAll
theorem p3b6aKnown : Known p3b6aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p3b5b6aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b6aLower : Lower p3b6aMask p3b6aStock p3b6aGoal 8 := by
  apply lowerDag _ _ _ _ p3b6aAutos _ _ _ p3b6aKnown _ p3b6aRoots p3b6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p3b6aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p5b6aMask : Word := 0xffffffff00000000
abbrev p5b6aGoal : Word := targetWord &&& p5b6aMask
def p5b6aStock := projectDAGStock p5b6aMask sBase [0, 1, 2, 3, 4]
def p5b6aFact : Bound := (p5b6aMask,p5b6aStock,8,p5b6aGoal)
def p5b6aWitnesses := unpackWitnesses p5b6aStock [17443, 279075, 545325, 805421, 1068086]
def p5b6aCuts : List Bound := [p3b5b6aFact]
def p5b6aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p5b6aData : Forest := fun _ => (0,0)
def p5b6aStates := dagTrace p5b6aMask p5b6aStock 7 p5b6aData
def p5b6aMoveCert : List (DagMoveRecord 256) := []
def p5b6aMoves := dagMoves p5b6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5b6aAutos : DagMovesOK p5b6aMask p5b6aGoal 256 p5b6aMoves := dagMovesOfCheck (by decide +kernel)
def p5b6aSample : DagSample := (0,0)
def p5b6aTags : Nat → List DagSignals := fun _ => []
def p5b6aCheck := dagCheckNode p5b6aMask p5b6aGoal none (dagKnownCloses p5b6aGoal p5b6aCuts) 0 p5b6aStates p5b6aMoves p5b6aLinks p5b6aSample p5b6aTags
def p5b6aRootAt (token : Nat) : Bool :=
  let s := rootState p5b6aStock 7 token
  !dagAllowedRoot p5b6aWitnesses s.2.1 || dagLocal p5b6aMask p5b6aGoal none (dagKnownCloses p5b6aGoal p5b6aCuts) s ||
  dagRef 0 p5b6aStates p5b6aMoves p5b6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5b6aRootAll_0 : treeBlock 0 32 p5b6aRootAt = true := by decide +kernel
theorem p5b6aRootAll : treeBlock 0 32 p5b6aRootAt = true := p5b6aRootAll_0
theorem p5b6aNodeAll : treeBlock 0 0 p5b6aCheck = true := rfl
theorem p5b6aRoots : dagCheckRoots p5b6aMask p5b6aGoal none (dagKnownCloses p5b6aGoal p5b6aCuts) p5b6aWitnesses (dagRef 0 p5b6aStates p5b6aMoves p5b6aLinks 0) p5b6aStock 7 = true := p5b6aRootAll
theorem p5b6aKnown : Known p5b6aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p3b5b6aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5b6aLower : Lower p5b6aMask p5b6aStock p5b6aGoal 8 := by
  apply lowerDag _ _ _ _ p5b6aAutos _ _ _ p5b6aKnown _ p5b6aRoots p5b6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p5b6aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p1b3b6aMask : Word := 0xcc00cc00cc00cc00
abbrev p1b3b6aGoal : Word := targetWord &&& p1b3b6aMask
def p1b3b6aStock := projectDAGStock p1b3b6aMask sBase [0, 2, 4, 5]
def p1b3b6aFact : Bound := (p1b3b6aMask,p1b3b6aStock,5,p1b3b6aGoal)
def p1b3b6aWitnesses := unpackWitnesses p1b3b6aStock [7183, 267791, 531486, 792107]
def p1b3b6aCuts : List Bound := []
def p1b3b6aLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p1b3b6aData : Forest := fun i => decodeNode 1 5 0x1e i
def p1b3b6aStates := dagTrace p1b3b6aMask p1b3b6aStock 4 p1b3b6aData
def p1b3b6aMoveCert : List (DagMoveRecord 256) := []
def p1b3b6aMoves := dagMoves p1b3b6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b3b6aAutos : DagMovesOK p1b3b6aMask p1b3b6aGoal 256 p1b3b6aMoves := dagMovesOfCheck (by decide +kernel)
def p1b3b6aSample : DagSample := (0xf0e8561b07838763a0f0381e0b,6)
def p1b3b6aTags := dagTraceTags p1b3b6aMask 6 (dagTagBases p1b3b6aStock 0x934291 0x526add 6) 4 p1b3b6aData
def p1b3b6aCheck := dagCheckNode p1b3b6aMask p1b3b6aGoal none (dagKnownCloses p1b3b6aGoal p1b3b6aCuts) 1 p1b3b6aStates p1b3b6aMoves p1b3b6aLinks p1b3b6aSample p1b3b6aTags
def p1b3b6aRootAt (token : Nat) : Bool :=
  let s := rootState p1b3b6aStock 4 token
  !dagAllowedRoot p1b3b6aWitnesses s.2.1 || dagLocal p1b3b6aMask p1b3b6aGoal none (dagKnownCloses p1b3b6aGoal p1b3b6aCuts) s ||
  dagRef 1 p1b3b6aStates p1b3b6aMoves p1b3b6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b3b6aRootAll_0 : treeBlock 0 16 p1b3b6aRootAt = true := by decide +kernel
theorem p1b3b6aRootAll : treeBlock 0 16 p1b3b6aRootAt = true := p1b3b6aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b3b6aNodeAll_0 : treeBlock 0 1 p1b3b6aCheck = true := by decide +kernel
theorem p1b3b6aNodeAll : treeBlock 0 1 p1b3b6aCheck = true := p1b3b6aNodeAll_0
theorem p1b3b6aRoots : dagCheckRoots p1b3b6aMask p1b3b6aGoal none (dagKnownCloses p1b3b6aGoal p1b3b6aCuts) p1b3b6aWitnesses (dagRef 1 p1b3b6aStates p1b3b6aMoves p1b3b6aLinks 0) p1b3b6aStock 4 = true := p1b3b6aRootAll
theorem p1b3b6aKnown : Known p1b3b6aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b3b6aLower : Lower p1b3b6aMask p1b3b6aStock p1b3b6aGoal 5 := by
  apply lowerDag _ _ _ _ p1b3b6aAutos _ _ _ p1b3b6aKnown _ p1b3b6aRoots p1b3b6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p1b6aMask : Word := 0xcccccccccccccccc
abbrev p1b6aGoal : Word := targetWord &&& p1b6aMask
def p1b6aStock := projectDAGStock p1b6aMask sBase [0, 2, 3, 4, 5]
def p1b6aFact : Bound := (p1b6aMask,p1b6aStock,6,p1b6aGoal)
def p1b6aWitnesses := unpackWitnesses p1b6aStock [7183, 267791, 527887, 789526, 1050147]
def p1b6aCuts : List Bound := [p1b3b6aFact]
def p1b6aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p1b6aData : Forest := fun _ => (0,0)
def p1b6aStates := dagTrace p1b6aMask p1b6aStock 5 p1b6aData
def p1b6aMoveCert : List (DagMoveRecord 256) := []
def p1b6aMoves := dagMoves p1b6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b6aAutos : DagMovesOK p1b6aMask p1b6aGoal 256 p1b6aMoves := dagMovesOfCheck (by decide +kernel)
def p1b6aSample : DagSample := (0,0)
def p1b6aTags : Nat → List DagSignals := fun _ => []
def p1b6aCheck := dagCheckNode p1b6aMask p1b6aGoal none (dagKnownCloses p1b6aGoal p1b6aCuts) 0 p1b6aStates p1b6aMoves p1b6aLinks p1b6aSample p1b6aTags
def p1b6aRootAt (token : Nat) : Bool :=
  let s := rootState p1b6aStock 5 token
  !dagAllowedRoot p1b6aWitnesses s.2.1 || dagLocal p1b6aMask p1b6aGoal none (dagKnownCloses p1b6aGoal p1b6aCuts) s ||
  dagRef 0 p1b6aStates p1b6aMoves p1b6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b6aRootAll_0 : treeBlock 0 32 p1b6aRootAt = true := by decide +kernel
theorem p1b6aRootAll : treeBlock 0 32 p1b6aRootAt = true := p1b6aRootAll_0
theorem p1b6aNodeAll : treeBlock 0 0 p1b6aCheck = true := rfl
theorem p1b6aRoots : dagCheckRoots p1b6aMask p1b6aGoal none (dagKnownCloses p1b6aGoal p1b6aCuts) p1b6aWitnesses (dagRef 0 p1b6aStates p1b6aMoves p1b6aLinks 0) p1b6aStock 5 = true := p1b6aRootAll
theorem p1b6aKnown : Known p1b6aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p1b3b6aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b6aLower : Lower p1b6aMask p1b6aStock p1b6aGoal 6 := by
  apply lowerDag _ _ _ _ p1b6aAutos _ _ _ p1b6aKnown _ p1b6aRoots p1b6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p1b6aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p2b5b6aMask : Word := 0xf0f0f0f000000000
abbrev p2b5b6aGoal : Word := targetWord &&& p2b5b6aMask
def p2b5b6aStock := projectDAGStock p2b5b6aMask sBase [0, 1, 3, 4]
def p2b5b6aFact : Bound := (p2b5b6aMask,p2b5b6aStock,5,p2b5b6aGoal)
def p2b5b6aWitnesses := unpackWitnesses p2b5b6aStock [19495, 281127, 543277, 805942]
def p2b5b6aCuts : List Bound := []
def p2b5b6aLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p2b5b6aData : Forest := fun i => decodeNode 1 5 0x1e i
def p2b5b6aStates := dagTrace p2b5b6aMask p2b5b6aStock 4 p2b5b6aData
def p2b5b6aMoveCert : List (DagMoveRecord 256) := []
def p2b5b6aMoves := dagMoves p2b5b6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b5b6aAutos : DagMovesOK p2b5b6aMask p2b5b6aGoal 256 p2b5b6aMoves := dagMovesOfCheck (by decide +kernel)
def p2b5b6aSample : DagSample := (0x1b0f06c2e138987a3c1b0984e25,6)
def p2b5b6aTags := dagTraceTags p2b5b6aMask 6 (dagTagBases p2b5b6aStock 0x934681 0xd84ecd 6) 4 p2b5b6aData
def p2b5b6aCheck := dagCheckNode p2b5b6aMask p2b5b6aGoal none (dagKnownCloses p2b5b6aGoal p2b5b6aCuts) 1 p2b5b6aStates p2b5b6aMoves p2b5b6aLinks p2b5b6aSample p2b5b6aTags
def p2b5b6aRootAt (token : Nat) : Bool :=
  let s := rootState p2b5b6aStock 4 token
  !dagAllowedRoot p2b5b6aWitnesses s.2.1 || dagLocal p2b5b6aMask p2b5b6aGoal none (dagKnownCloses p2b5b6aGoal p2b5b6aCuts) s ||
  dagRef 1 p2b5b6aStates p2b5b6aMoves p2b5b6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b5b6aRootAll_0 : treeBlock 0 16 p2b5b6aRootAt = true := by decide +kernel
theorem p2b5b6aRootAll : treeBlock 0 16 p2b5b6aRootAt = true := p2b5b6aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b5b6aNodeAll_0 : treeBlock 0 1 p2b5b6aCheck = true := by decide +kernel
theorem p2b5b6aNodeAll : treeBlock 0 1 p2b5b6aCheck = true := p2b5b6aNodeAll_0
theorem p2b5b6aRoots : dagCheckRoots p2b5b6aMask p2b5b6aGoal none (dagKnownCloses p2b5b6aGoal p2b5b6aCuts) p2b5b6aWitnesses (dagRef 1 p2b5b6aStates p2b5b6aMoves p2b5b6aLinks 0) p2b5b6aStock 4 = true := p2b5b6aRootAll
theorem p2b5b6aKnown : Known p2b5b6aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b5b6aLower : Lower p2b5b6aMask p2b5b6aStock p2b5b6aGoal 5 := by
  apply lowerDag _ _ _ _ p2b5b6aAutos _ _ _ p2b5b6aKnown _ p2b5b6aRoots p2b5b6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p2b6aMask : Word := 0xf0f0f0f0f0f0f0f0
abbrev p2b6aGoal : Word := targetWord &&& p2b6aMask
def p2b6aStock := projectDAGStock p2b6aMask sBase [0, 1, 3, 4, 5]
def p2b6aFact : Bound := (p2b6aMask,p2b6aStock,6,p2b6aGoal)
def p2b6aWitnesses := unpackWitnesses p2b6aStock [6157, 272406, 526861, 789526, 1052199]
def p2b6aCuts : List Bound := [p2b5b6aFact]
def p2b6aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p2b6aData : Forest := fun _ => (0,0)
def p2b6aStates := dagTrace p2b6aMask p2b6aStock 5 p2b6aData
def p2b6aMoveCert : List (DagMoveRecord 256) := []
def p2b6aMoves := dagMoves p2b6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b6aAutos : DagMovesOK p2b6aMask p2b6aGoal 256 p2b6aMoves := dagMovesOfCheck (by decide +kernel)
def p2b6aSample : DagSample := (0,0)
def p2b6aTags : Nat → List DagSignals := fun _ => []
def p2b6aCheck := dagCheckNode p2b6aMask p2b6aGoal none (dagKnownCloses p2b6aGoal p2b6aCuts) 0 p2b6aStates p2b6aMoves p2b6aLinks p2b6aSample p2b6aTags
def p2b6aRootAt (token : Nat) : Bool :=
  let s := rootState p2b6aStock 5 token
  !dagAllowedRoot p2b6aWitnesses s.2.1 || dagLocal p2b6aMask p2b6aGoal none (dagKnownCloses p2b6aGoal p2b6aCuts) s ||
  dagRef 0 p2b6aStates p2b6aMoves p2b6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b6aRootAll_0 : treeBlock 0 32 p2b6aRootAt = true := by decide +kernel
theorem p2b6aRootAll : treeBlock 0 32 p2b6aRootAt = true := p2b6aRootAll_0
theorem p2b6aNodeAll : treeBlock 0 0 p2b6aCheck = true := rfl
theorem p2b6aRoots : dagCheckRoots p2b6aMask p2b6aGoal none (dagKnownCloses p2b6aGoal p2b6aCuts) p2b6aWitnesses (dagRef 0 p2b6aStates p2b6aMoves p2b6aLinks 0) p2b6aStock 5 = true := p2b6aRootAll
theorem p2b6aKnown : Known p2b6aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p2b5b6aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b6aLower : Lower p2b6aMask p2b6aStock p2b6aGoal 6 := by
  apply lowerDag _ _ _ _ p2b6aAutos _ _ _ p2b6aKnown _ p2b6aRoots p2b6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p2b6aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p3b4b6aMask : Word := 0xff000000ff000000
abbrev p3b4b6aGoal : Word := targetWord &&& p3b4b6aMask
def p3b4b6aStock := projectDAGStock p3b4b6aMask sBase [0, 1, 2, 5]
def p3b4b6aFact : Bound := (p3b4b6aMask,p3b4b6aStock,5,p3b4b6aGoal)
def p3b4b6aWitnesses := unpackWitnesses p3b4b6aStock [14365, 276510, 537117, 799289]
def p3b4b6aCuts : List Bound := []
def p3b4b6aLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p3b4b6aData : Forest := fun i => decodeNode 1 5 0x1e i
def p3b4b6aStates := dagTrace p3b4b6aMask p3b4b6aStock 4 p3b4b6aData
def p3b4b6aMoveCert : List (DagMoveRecord 256) := []
def p3b4b6aMoves := dagMoves p3b4b6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b4b6aAutos : DagMovesOK p3b4b6aMask p3b4b6aGoal 256 p3b4b6aMoves := dagMovesOfCheck (by decide +kernel)
def p3b4b6aSample : DagSample := (0xf0e83a1c1c86c763a0f0703a19,6)
def p3b4b6aTags := dagTraceTags p3b4b6aMask 6 (dagTagBases p3b4b6aStock 0x912b09 0x33399d 6) 4 p3b4b6aData
def p3b4b6aCheck := dagCheckNode p3b4b6aMask p3b4b6aGoal none (dagKnownCloses p3b4b6aGoal p3b4b6aCuts) 1 p3b4b6aStates p3b4b6aMoves p3b4b6aLinks p3b4b6aSample p3b4b6aTags
def p3b4b6aRootAt (token : Nat) : Bool :=
  let s := rootState p3b4b6aStock 4 token
  !dagAllowedRoot p3b4b6aWitnesses s.2.1 || dagLocal p3b4b6aMask p3b4b6aGoal none (dagKnownCloses p3b4b6aGoal p3b4b6aCuts) s ||
  dagRef 1 p3b4b6aStates p3b4b6aMoves p3b4b6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b4b6aRootAll_0 : treeBlock 0 16 p3b4b6aRootAt = true := by decide +kernel
theorem p3b4b6aRootAll : treeBlock 0 16 p3b4b6aRootAt = true := p3b4b6aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b4b6aNodeAll_0 : treeBlock 0 1 p3b4b6aCheck = true := by decide +kernel
theorem p3b4b6aNodeAll : treeBlock 0 1 p3b4b6aCheck = true := p3b4b6aNodeAll_0
theorem p3b4b6aRoots : dagCheckRoots p3b4b6aMask p3b4b6aGoal none (dagKnownCloses p3b4b6aGoal p3b4b6aCuts) p3b4b6aWitnesses (dagRef 1 p3b4b6aStates p3b4b6aMoves p3b4b6aLinks 0) p3b4b6aStock 4 = true := p3b4b6aRootAll
theorem p3b4b6aKnown : Known p3b4b6aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b4b6aLower : Lower p3b4b6aMask p3b4b6aStock p3b4b6aGoal 5 := by
  apply lowerDag _ _ _ _ p3b4b6aAutos _ _ _ p3b4b6aKnown _ p3b4b6aRoots p3b4b6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p4b6aMask : Word := 0xffff0000ffff0000
abbrev p4b6aGoal : Word := targetWord &&& p4b6aMask
def p4b6aStock := projectDAGStock p4b6aMask sBase [0, 1, 2, 3, 5]
def p4b6aFact : Bound := (p4b6aMask,p4b6aStock,6,p4b6aGoal)
def p4b6aWitnesses := unpackWitnesses p4b6aStock [14365, 272406, 533526, 797213, 1058355]
def p4b6aCuts : List Bound := [p3b4b6aFact]
def p4b6aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p4b6aData : Forest := fun _ => (0,0)
def p4b6aStates := dagTrace p4b6aMask p4b6aStock 5 p4b6aData
def p4b6aMoveCert : List (DagMoveRecord 256) := []
def p4b6aMoves := dagMoves p4b6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4b6aAutos : DagMovesOK p4b6aMask p4b6aGoal 256 p4b6aMoves := dagMovesOfCheck (by decide +kernel)
def p4b6aSample : DagSample := (0,0)
def p4b6aTags : Nat → List DagSignals := fun _ => []
def p4b6aCheck := dagCheckNode p4b6aMask p4b6aGoal none (dagKnownCloses p4b6aGoal p4b6aCuts) 0 p4b6aStates p4b6aMoves p4b6aLinks p4b6aSample p4b6aTags
def p4b6aRootAt (token : Nat) : Bool :=
  let s := rootState p4b6aStock 5 token
  !dagAllowedRoot p4b6aWitnesses s.2.1 || dagLocal p4b6aMask p4b6aGoal none (dagKnownCloses p4b6aGoal p4b6aCuts) s ||
  dagRef 0 p4b6aStates p4b6aMoves p4b6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4b6aRootAll_0 : treeBlock 0 32 p4b6aRootAt = true := by decide +kernel
theorem p4b6aRootAll : treeBlock 0 32 p4b6aRootAt = true := p4b6aRootAll_0
theorem p4b6aNodeAll : treeBlock 0 0 p4b6aCheck = true := rfl
theorem p4b6aRoots : dagCheckRoots p4b6aMask p4b6aGoal none (dagKnownCloses p4b6aGoal p4b6aCuts) p4b6aWitnesses (dagRef 0 p4b6aStates p4b6aMoves p4b6aLinks 0) p4b6aStock 5 = true := p4b6aRootAll
theorem p4b6aKnown : Known p4b6aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p3b4b6aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4b6aLower : Lower p4b6aMask p4b6aStock p4b6aGoal 6 := by
  apply lowerDag _ _ _ _ p4b6aAutos _ _ _ p4b6aKnown _ p4b6aRoots p4b6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p4b6aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p4b5b6aMask : Word := 0xffff000000000000
abbrev p4b5b6aGoal : Word := targetWord &&& p4b5b6aMask
def p4b5b6aStock := projectDAGStock p4b5b6aMask sBase [0, 1, 2, 3]
def p4b5b6aFact : Bound := (p4b5b6aMask,p4b5b6aStock,5,p4b5b6aGoal)
def p4b5b6aWitnesses := unpackWitnesses p4b5b6aStock [25651, 287283, 549942, 811577]
def p4b5b6aCuts : List Bound := []
def p4b5b6aLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p4b5b6aData : Forest := fun i => decodeNode 1 5 0x1e i
def p4b5b6aStates := dagTrace p4b5b6aMask p4b5b6aStock 4 p4b5b6aData
def p4b5b6aMoveCert : List (DagMoveRecord 256) := []
def p4b5b6aMoves := dagMoves p4b5b6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4b5b6aAutos : DagMovesOK p4b5b6aMask p4b5b6aGoal 256 p4b5b6aMoves := dagMovesOfCheck (by decide +kernel)
def p4b5b6aSample : DagSample := (0x1b0f07235198c87a3c1b0c86631,6)
def p4b5b6aTags := dagTraceTags p4b5b6aMask 6 (dagTagBases p4b5b6aStock 0x934291 0x526add 6) 4 p4b5b6aData
def p4b5b6aCheck := dagCheckNode p4b5b6aMask p4b5b6aGoal none (dagKnownCloses p4b5b6aGoal p4b5b6aCuts) 1 p4b5b6aStates p4b5b6aMoves p4b5b6aLinks p4b5b6aSample p4b5b6aTags
def p4b5b6aRootAt (token : Nat) : Bool :=
  let s := rootState p4b5b6aStock 4 token
  !dagAllowedRoot p4b5b6aWitnesses s.2.1 || dagLocal p4b5b6aMask p4b5b6aGoal none (dagKnownCloses p4b5b6aGoal p4b5b6aCuts) s ||
  dagRef 1 p4b5b6aStates p4b5b6aMoves p4b5b6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4b5b6aRootAll_0 : treeBlock 0 16 p4b5b6aRootAt = true := by decide +kernel
theorem p4b5b6aRootAll : treeBlock 0 16 p4b5b6aRootAt = true := p4b5b6aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4b5b6aNodeAll_0 : treeBlock 0 1 p4b5b6aCheck = true := by decide +kernel
theorem p4b5b6aNodeAll : treeBlock 0 1 p4b5b6aCheck = true := p4b5b6aNodeAll_0
theorem p4b5b6aRoots : dagCheckRoots p4b5b6aMask p4b5b6aGoal none (dagKnownCloses p4b5b6aGoal p4b5b6aCuts) p4b5b6aWitnesses (dagRef 1 p4b5b6aStates p4b5b6aMoves p4b5b6aLinks 0) p4b5b6aStock 4 = true := p4b5b6aRootAll
theorem p4b5b6aKnown : Known p4b5b6aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4b5b6aLower : Lower p4b5b6aMask p4b5b6aStock p4b5b6aGoal 5 := by
  apply lowerDag _ _ _ _ p4b5b6aAutos _ _ _ p4b5b6aKnown _ p4b5b6aRoots p4b5b6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p6aMask : Word := 0xffffffffffffffff
abbrev p6aGoal : Word := targetWord &&& p6aMask
def p6aStock := projectDAGStock p6aMask sBase [0, 1, 2, 3, 4, 5]
def p6aFact : Bound := (p6aMask,p6aStock,10,p6aGoal)
def p6aWitnesses := unpackWitnesses p6aStock [6157, 272406, 528909, 789005, 1051670, 1312291]
def p6aCuts : List Bound := [p0b6aFact, p3b6aFact, p5b6aFact, p1b6aFact, p2b6aFact, p4b6aFact, p3b4b6aFact, p4b5b6aFact]
def p6aLinks : DagLinks := dagLookupLinks 0x1742e85d0ba1742e85d0ba1742e85d0ba1742d95b0b61686d05a0b41646c8572aa5542a0d31a6148690511a2144288510a2144288510a21442885019e33c2784e19c130a42408788d99922a84c8818f11952a83600e001 0x38331d8c53d048d64b3c948ee4f3a631e5883af48e7d238c3cdc0c3592cda4f35c38d24f33930ba4f6a92c898f54620b24b6992c798adc627618853620c80af101fc24f2f33d84cc52314bbd12b92cb5882434168c651314b3d12b93e6d8950620ab0e69c388d8de06335d884f620a00de701f9bd22563d918c636208bd121941824b1662068c99f3147bd11d93e73d11b92c55881a33e64c518f445e4b1663e558994c394f0e12637458cd06213d880e0373407ccc392f0e0a637258cc86211d880633714ccc431f0cc6c231504c50003f 11 4 12 6 0 5
def p6aData : Forest := fun i => decodeNode 6 18 0x48ba522893ca3d225f48930f22030824f13c38424f0e930380acc01f324f0b33d2fd10a6202bd10993e270e48c38200dc801f23d20763d1d8c476201fd1069411a4b063141bd10593e17d10492c10cf8431413d10392c0d8f836260f0e42c38098dc2633098842620080dc201f0b0e41c38058dc163305884162004cdc133304c7c131b04c541314040fc0 i
def p6aStates := dagTrace p6aMask p6aStock 9 p6aData
def p6aMoveCert : List (DagMoveRecord 256) := []
def p6aMoves := dagMoves p6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6aAutos : DagMovesOK p6aMask p6aGoal 256 p6aMoves := dagMovesOfCheck (by decide +kernel)
def p6aSample : DagSample := (0x1e090b0102c021c8e06c32118883c1c068141a0b138943a1c068646613118c43a15078381e0b198c43a190b81c4e071c8a47219158a42c120b0507c2e168a41e07198c87231068304603,33)
def p6aTags := dagTraceTags p6aMask 33 (dagTagBases p6aStock 0x711114d8347cc58c92b1a73121b18c348b22662b303bdfe35 0x71313cdaf454edcc93b3a73b75f9dc7cbb93767b32bfffe3f 33) 9 p6aData
def p6aCheck := dagCheckNode p6aMask p6aGoal none (dagKnownCloses p6aGoal p6aCuts) 62 p6aStates p6aMoves p6aLinks p6aSample p6aTags
def p6aRootAt (token : Nat) : Bool :=
  let s := rootState p6aStock 9 token
  !dagAllowedRoot p6aWitnesses s.2.1 || dagLocal p6aMask p6aGoal none (dagKnownCloses p6aGoal p6aCuts) s ||
  dagRef 62 p6aStates p6aMoves p6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6aRootAll_0 : treeBlock 0 64 p6aRootAt = true := by decide +kernel
theorem p6aRootAll : treeBlock 0 64 p6aRootAt = true := p6aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6aNodeAll_0 : treeBlock 0 16 p6aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6aNodeAll_16 : treeBlock 16 16 p6aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6aNodeAll_32 : treeBlock 32 16 p6aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6aNodeAll_48 : treeBlock 48 14 p6aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6aNodeAll_m1_0 : treeBlock 0 32 p6aCheck = true := @treeBlock_merge 0 16 16 p6aCheck p6aNodeAll_0 p6aNodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6aNodeAll_m1_32 : treeBlock 32 30 p6aCheck = true := @treeBlock_merge 32 16 14 p6aCheck p6aNodeAll_32 p6aNodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6aNodeAll_m2_0 : treeBlock 0 62 p6aCheck = true := @treeBlock_merge 0 32 30 p6aCheck p6aNodeAll_m1_0 p6aNodeAll_m1_32
theorem p6aNodeAll : treeBlock 0 62 p6aCheck = true := p6aNodeAll_m2_0
theorem p6aRoots : dagCheckRoots p6aMask p6aGoal none (dagKnownCloses p6aGoal p6aCuts) p6aWitnesses (dagRef 62 p6aStates p6aMoves p6aLinks 0) p6aStock 9 = true := p6aRootAll
theorem p6aKnown : Known p6aCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p4b5b6aLower) p3b4b6aLower) p4b6aLower) p2b6aLower) p1b6aLower) p5b6aLower) p3b6aLower) p0b6aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6aLower : Lower p6aMask p6aStock p6aGoal 10 := by
  apply lowerDag _ _ _ _ p6aAutos _ _ _ p6aKnown _ p6aRoots p6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p6aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p3b5a6bMask : Word := 0xff00ff000000000000000000
abbrev p3b5a6bGoal : Word := targetWord &&& p3b5a6bMask
def p3b5a6bStock := projectDAGStock p3b5a6bMask sBase [0, 1, 2, 4]
def p3b5a6bFact : Bound := (p3b5a6bMask,p3b5a6bStock,7,p3b5a6bGoal)
def p3b5a6bWitnesses := unpackWitnesses p3b5a6bStock [37963, 299595, 561741, 823897]
def p3b5a6bCuts : List Bound := []
def p3b5a6bLinks : DagLinks := dagLookupLinks 0xdc1b83706e0dc1b83706e0dc1b83706e0dc1b83706e0dc1b83706e0dc1b8370664c83887105a4b03586a0d21a41292314227c4e89b1322640a901a001 0x2992c99881831454022a624aa4d2992c958817314540228324a18d273189d8a2692c9588163145402246308ccc220288407209307cc91e03474071c6306d891a034640a1892c5d881631454021492d4e4b1262b4589d06213d880e32b34c9cc31f2cc6ca31524c50802b1c09c601f1406c40130c03c200904020000f 11 5 12 6 0 6
def p3b5a6bData : Forest := fun i => decodeNode 5 17 0x49a4a4b20c68e6286496298814c60933048142007112607324381a18070cc605624281a100a092582620118a08020525a192c0b158589c2c421620099584c9c263e131b098a84c5020561027080f8406c2026100f080484020201e0 i
def p3b5a6bStates := dagTrace p3b5a6bMask p3b5a6bStock 6 p3b5a6bData
def p3b5a6bMoveCert : List (DagMoveRecord 256) := []
def p3b5a6bMoves := dagMoves p3b5a6bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b5a6bAutos : DagMovesOK p3b5a6bMask p3b5a6bGoal 256 p3b5a6bMoves := dagMovesOfCheck (by decide +kernel)
def p3b5a6bSample : DagSample := (0xba5c2d9689a4c25928b25c26938965a27938b2492f170bc5a26924b2582f1389649,15)
def p3b5a6bTags := dagTraceTags p3b5a6bMask 15 (dagTagBases p3b5a6bStock 0xca695a895c90049 0xc8ed4ae94d9ffcd 15) 6 p3b5a6bData
def p3b5a6bCheck := dagCheckNode p3b5a6bMask p3b5a6bGoal none (dagKnownCloses p3b5a6bGoal p3b5a6bCuts) 43 p3b5a6bStates p3b5a6bMoves p3b5a6bLinks p3b5a6bSample p3b5a6bTags
def p3b5a6bRootAt (token : Nat) : Bool :=
  let s := rootState p3b5a6bStock 6 token
  !dagAllowedRoot p3b5a6bWitnesses s.2.1 || dagLocal p3b5a6bMask p3b5a6bGoal none (dagKnownCloses p3b5a6bGoal p3b5a6bCuts) s ||
  dagRef 43 p3b5a6bStates p3b5a6bMoves p3b5a6bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b5a6bRootAll_0 : treeBlock 0 16 p3b5a6bRootAt = true := by decide +kernel
theorem p3b5a6bRootAll : treeBlock 0 16 p3b5a6bRootAt = true := p3b5a6bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b5a6bNodeAll_0 : treeBlock 0 16 p3b5a6bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b5a6bNodeAll_16 : treeBlock 16 16 p3b5a6bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b5a6bNodeAll_32 : treeBlock 32 11 p3b5a6bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b5a6bNodeAll_m1_0 : treeBlock 0 32 p3b5a6bCheck = true := @treeBlock_merge 0 16 16 p3b5a6bCheck p3b5a6bNodeAll_0 p3b5a6bNodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b5a6bNodeAll_m2_0 : treeBlock 0 43 p3b5a6bCheck = true := @treeBlock_merge 0 32 11 p3b5a6bCheck p3b5a6bNodeAll_m1_0 p3b5a6bNodeAll_32
theorem p3b5a6bNodeAll : treeBlock 0 43 p3b5a6bCheck = true := p3b5a6bNodeAll_m2_0
theorem p3b5a6bRoots : dagCheckRoots p3b5a6bMask p3b5a6bGoal none (dagKnownCloses p3b5a6bGoal p3b5a6bCuts) p3b5a6bWitnesses (dagRef 43 p3b5a6bStates p3b5a6bMoves p3b5a6bLinks 0) p3b5a6bStock 6 = true := p3b5a6bRootAll
theorem p3b5a6bKnown : Known p3b5a6bCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b5a6bLower : Lower p3b5a6bMask p3b5a6bStock p3b5a6bGoal 7 := by
  apply lowerDag _ _ _ _ p3b5a6bAutos _ _ _ p3b5a6bKnown _ p3b5a6bRoots p3b5a6bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p3b5aMask : Word := 0xff00ff0000000000ff00ff00
abbrev p3b5aGoal : Word := targetWord &&& p3b5aMask
def p3b5aStock := projectDAGStock p3b5aMask sBase [0, 1, 2, 4, 6]
def p3b5aFact : Bound := (p3b5aMask,p3b5aStock,8,p3b5aGoal)
def p3b5aWitnesses := unpackWitnesses p3b5aStock [6157, 276510, 528909, 793630, 1054283]
def p3b5aCuts : List Bound := [p3b5a6bFact]
def p3b5aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p3b5aData : Forest := fun _ => (0,0)
def p3b5aStates := dagTrace p3b5aMask p3b5aStock 7 p3b5aData
def p3b5aMoveCert : List (DagMoveRecord 256) := []
def p3b5aMoves := dagMoves p3b5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b5aAutos : DagMovesOK p3b5aMask p3b5aGoal 256 p3b5aMoves := dagMovesOfCheck (by decide +kernel)
def p3b5aSample : DagSample := (0,0)
def p3b5aTags : Nat → List DagSignals := fun _ => []
def p3b5aCheck := dagCheckNode p3b5aMask p3b5aGoal none (dagKnownCloses p3b5aGoal p3b5aCuts) 0 p3b5aStates p3b5aMoves p3b5aLinks p3b5aSample p3b5aTags
def p3b5aRootAt (token : Nat) : Bool :=
  let s := rootState p3b5aStock 7 token
  !dagAllowedRoot p3b5aWitnesses s.2.1 || dagLocal p3b5aMask p3b5aGoal none (dagKnownCloses p3b5aGoal p3b5aCuts) s ||
  dagRef 0 p3b5aStates p3b5aMoves p3b5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b5aRootAll_0 : treeBlock 0 32 p3b5aRootAt = true := by decide +kernel
theorem p3b5aRootAll : treeBlock 0 32 p3b5aRootAt = true := p3b5aRootAll_0
theorem p3b5aNodeAll : treeBlock 0 0 p3b5aCheck = true := rfl
theorem p3b5aRoots : dagCheckRoots p3b5aMask p3b5aGoal none (dagKnownCloses p3b5aGoal p3b5aCuts) p3b5aWitnesses (dagRef 0 p3b5aStates p3b5aMoves p3b5aLinks 0) p3b5aStock 7 = true := p3b5aRootAll
theorem p3b5aKnown : Known p3b5aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p3b5a6bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b5aLower : Lower p3b5aMask p3b5aStock p3b5aGoal 8 := by
  apply lowerDag _ _ _ _ p3b5aAutos _ _ _ p3b5aKnown _ p3b5aRoots p3b5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p3b5aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p3bMask : Word := 0xff00ff00ff00ff00ff00ff00ff00ff00
abbrev p3bGoal : Word := targetWord &&& p3bMask
def p3bStock := projectDAGStock p3bMask sBase [0, 1, 2, 4, 5, 6]
def p3bFact : Bound := (p3bMask,p3bStock,9,p3bGoal)
def p3bWitnesses := unpackWitnesses p3bStock [6157, 276510, 528909, 793630, 1054251, 1316427]
def p3bCuts : List Bound := [p3b5aFact]
def p3bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p3bData : Forest := fun _ => (0,0)
def p3bStates := dagTrace p3bMask p3bStock 8 p3bData
def p3bMoveCert : List (DagMoveRecord 256) := []
def p3bMoves := dagMoves p3bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3bAutos : DagMovesOK p3bMask p3bGoal 256 p3bMoves := dagMovesOfCheck (by decide +kernel)
def p3bSample : DagSample := (0,0)
def p3bTags : Nat → List DagSignals := fun _ => []
def p3bCheck := dagCheckNode p3bMask p3bGoal none (dagKnownCloses p3bGoal p3bCuts) 0 p3bStates p3bMoves p3bLinks p3bSample p3bTags
def p3bRootAt (token : Nat) : Bool :=
  let s := rootState p3bStock 8 token
  !dagAllowedRoot p3bWitnesses s.2.1 || dagLocal p3bMask p3bGoal none (dagKnownCloses p3bGoal p3bCuts) s ||
  dagRef 0 p3bStates p3bMoves p3bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3bRootAll_0 : treeBlock 0 64 p3bRootAt = true := by decide +kernel
theorem p3bRootAll : treeBlock 0 64 p3bRootAt = true := p3bRootAll_0
theorem p3bNodeAll : treeBlock 0 0 p3bCheck = true := rfl
theorem p3bRoots : dagCheckRoots p3bMask p3bGoal none (dagKnownCloses p3bGoal p3bCuts) p3bWitnesses (dagRef 0 p3bStates p3bMoves p3bLinks 0) p3bStock 8 = true := p3bRootAll
theorem p3bKnown : Known p3bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p3b5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3bLower : Lower p3bMask p3bStock p3bGoal 9 := by
  apply lowerDag _ _ _ _ p3bAutos _ _ _ p3bKnown _ p3bRoots p3bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p3bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p5a6bMask : Word := 0xffffffff0000000000000000
abbrev p5a6bGoal : Word := targetWord &&& p5a6bMask
def p5a6bStock := projectDAGStock p5a6bMask sBase [0, 1, 2, 3, 4]
def p5a6bFact : Bound := (p5a6bMask,p5a6bStock,8,p5a6bGoal)
def p5a6bWitnesses := unpackWitnesses p5a6bStock [37963, 299595, 561741, 820811, 1084502]
def p5a6bCuts : List Bound := [p0b5a6bFact]
def p5a6bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p5a6bData : Forest := fun _ => (0,0)
def p5a6bStates := dagTrace p5a6bMask p5a6bStock 7 p5a6bData
def p5a6bMoveCert : List (DagMoveRecord 256) := []
def p5a6bMoves := dagMoves p5a6bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5a6bAutos : DagMovesOK p5a6bMask p5a6bGoal 256 p5a6bMoves := dagMovesOfCheck (by decide +kernel)
def p5a6bSample : DagSample := (0,0)
def p5a6bTags : Nat → List DagSignals := fun _ => []
def p5a6bCheck := dagCheckNode p5a6bMask p5a6bGoal none (dagKnownCloses p5a6bGoal p5a6bCuts) 0 p5a6bStates p5a6bMoves p5a6bLinks p5a6bSample p5a6bTags
def p5a6bRootAt (token : Nat) : Bool :=
  let s := rootState p5a6bStock 7 token
  !dagAllowedRoot p5a6bWitnesses s.2.1 || dagLocal p5a6bMask p5a6bGoal none (dagKnownCloses p5a6bGoal p5a6bCuts) s ||
  dagRef 0 p5a6bStates p5a6bMoves p5a6bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5a6bRootAll_0 : treeBlock 0 32 p5a6bRootAt = true := by decide +kernel
theorem p5a6bRootAll : treeBlock 0 32 p5a6bRootAt = true := p5a6bRootAll_0
theorem p5a6bNodeAll : treeBlock 0 0 p5a6bCheck = true := rfl
theorem p5a6bRoots : dagCheckRoots p5a6bMask p5a6bGoal none (dagKnownCloses p5a6bGoal p5a6bCuts) p5a6bWitnesses (dagRef 0 p5a6bStates p5a6bMoves p5a6bLinks 0) p5a6bStock 7 = true := p5a6bRootAll
theorem p5a6bKnown : Known p5a6bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b5a6bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5a6bLower : Lower p5a6bMask p5a6bStock p5a6bGoal 8 := by
  apply lowerDag _ _ _ _ p5a6bAutos _ _ _ p5a6bKnown _ p5a6bRoots p5a6bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p5a6bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p3b5b6bMask : Word := 0xff00ff00000000000000000000000000
abbrev p3b5b6bGoal : Word := targetWord &&& p3b5b6bMask
def p3b5b6bStock := projectDAGStock p3b5b6bMask sBase [0, 1, 2, 4]
def p3b5b6bFact : Bound := (p3b5b6bMask,p3b5b6bStock,7,p3b5b6bGoal)
def p3b5b6bWitnesses := unpackWitnesses p3b5b6bStock [54379, 316011, 578157, 840313]
def p3b5b6bCuts : List Bound := []
def p3b5b6bLinks : DagLinks := dagLookupLinks 0xdc1b83706e0dc1b83706e0dc1b83706e0dc1b83706e0dc1b83706e0dc1b8370664c83887105a4b03586a0d21a41292314227c4e89b1322640a901a001 0x2992c99881831454022a624aa4d2992c958817314540228324a18d273189d8a2692c9588163145402246308ccc220288407209307cc91e03474071c6306d891a034640a1892c5d881631454021492d4e4b1262b4589d06213d880e32b34c9cc31f2cc6ca31524c50802b1c09c601f1406c40130c03c200904020000f 11 5 12 6 0 6
def p3b5b6bData : Forest := fun i => decodeNode 5 17 0x49a4a4b20c68e6286496298814c60933048142007112607324381a18070cc605624281a100a092582620118a08020525a192c0b158589c2c421620099584c9c263e131b098a84c5020561027080f8406c2026100f080484020201e0 i
def p3b5b6bStates := dagTrace p3b5b6bMask p3b5b6bStock 6 p3b5b6bData
def p3b5b6bMoveCert : List (DagMoveRecord 256) := []
def p3b5b6bMoves := dagMoves p3b5b6bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b5b6bAutos : DagMovesOK p3b5b6bMask p3b5b6bGoal 256 p3b5b6bMoves := dagMovesOfCheck (by decide +kernel)
def p3b5b6bSample : DagSample := (0xfa7c3d9e8da6c359a8f27c369b8d67a379b8f2693f1f0fc7a369a4f2783f1b8d669,15)
def p3b5b6bTags := dagTraceTags p3b5b6bMask 15 (dagTagBases p3b5b6bStock 0xca695a895c90049 0xc8ed4ae94d9ffcd 15) 6 p3b5b6bData
def p3b5b6bCheck := dagCheckNode p3b5b6bMask p3b5b6bGoal none (dagKnownCloses p3b5b6bGoal p3b5b6bCuts) 43 p3b5b6bStates p3b5b6bMoves p3b5b6bLinks p3b5b6bSample p3b5b6bTags
def p3b5b6bRootAt (token : Nat) : Bool :=
  let s := rootState p3b5b6bStock 6 token
  !dagAllowedRoot p3b5b6bWitnesses s.2.1 || dagLocal p3b5b6bMask p3b5b6bGoal none (dagKnownCloses p3b5b6bGoal p3b5b6bCuts) s ||
  dagRef 43 p3b5b6bStates p3b5b6bMoves p3b5b6bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b5b6bRootAll_0 : treeBlock 0 16 p3b5b6bRootAt = true := by decide +kernel
theorem p3b5b6bRootAll : treeBlock 0 16 p3b5b6bRootAt = true := p3b5b6bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b5b6bNodeAll_0 : treeBlock 0 16 p3b5b6bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b5b6bNodeAll_16 : treeBlock 16 16 p3b5b6bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b5b6bNodeAll_32 : treeBlock 32 11 p3b5b6bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b5b6bNodeAll_m1_0 : treeBlock 0 32 p3b5b6bCheck = true := @treeBlock_merge 0 16 16 p3b5b6bCheck p3b5b6bNodeAll_0 p3b5b6bNodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b5b6bNodeAll_m2_0 : treeBlock 0 43 p3b5b6bCheck = true := @treeBlock_merge 0 32 11 p3b5b6bCheck p3b5b6bNodeAll_m1_0 p3b5b6bNodeAll_32
theorem p3b5b6bNodeAll : treeBlock 0 43 p3b5b6bCheck = true := p3b5b6bNodeAll_m2_0
theorem p3b5b6bRoots : dagCheckRoots p3b5b6bMask p3b5b6bGoal none (dagKnownCloses p3b5b6bGoal p3b5b6bCuts) p3b5b6bWitnesses (dagRef 43 p3b5b6bStates p3b5b6bMoves p3b5b6bLinks 0) p3b5b6bStock 6 = true := p3b5b6bRootAll
theorem p3b5b6bKnown : Known p3b5b6bCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b5b6bLower : Lower p3b5b6bMask p3b5b6bStock p3b5b6bGoal 7 := by
  apply lowerDag _ _ _ _ p3b5b6bAutos _ _ _ p3b5b6bKnown _ p3b5b6bRoots p3b5b6bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p5b6bMask : Word := 0xffffffff000000000000000000000000
abbrev p5b6bGoal : Word := targetWord &&& p5b6bMask
def p5b6bStock := projectDAGStock p5b6bMask sBase [0, 1, 2, 3, 4]
def p5b6bFact : Bound := (p5b6bMask,p5b6bStock,8,p5b6bGoal)
def p5b6bWitnesses := unpackWitnesses p5b6bStock [50275, 311907, 578157, 838253, 1100918]
def p5b6bCuts : List Bound := [p3b5b6bFact]
def p5b6bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p5b6bData : Forest := fun _ => (0,0)
def p5b6bStates := dagTrace p5b6bMask p5b6bStock 7 p5b6bData
def p5b6bMoveCert : List (DagMoveRecord 256) := []
def p5b6bMoves := dagMoves p5b6bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5b6bAutos : DagMovesOK p5b6bMask p5b6bGoal 256 p5b6bMoves := dagMovesOfCheck (by decide +kernel)
def p5b6bSample : DagSample := (0,0)
def p5b6bTags : Nat → List DagSignals := fun _ => []
def p5b6bCheck := dagCheckNode p5b6bMask p5b6bGoal none (dagKnownCloses p5b6bGoal p5b6bCuts) 0 p5b6bStates p5b6bMoves p5b6bLinks p5b6bSample p5b6bTags
def p5b6bRootAt (token : Nat) : Bool :=
  let s := rootState p5b6bStock 7 token
  !dagAllowedRoot p5b6bWitnesses s.2.1 || dagLocal p5b6bMask p5b6bGoal none (dagKnownCloses p5b6bGoal p5b6bCuts) s ||
  dagRef 0 p5b6bStates p5b6bMoves p5b6bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5b6bRootAll_0 : treeBlock 0 32 p5b6bRootAt = true := by decide +kernel
theorem p5b6bRootAll : treeBlock 0 32 p5b6bRootAt = true := p5b6bRootAll_0
theorem p5b6bNodeAll : treeBlock 0 0 p5b6bCheck = true := rfl
theorem p5b6bRoots : dagCheckRoots p5b6bMask p5b6bGoal none (dagKnownCloses p5b6bGoal p5b6bCuts) p5b6bWitnesses (dagRef 0 p5b6bStates p5b6bMoves p5b6bLinks 0) p5b6bStock 7 = true := p5b6bRootAll
theorem p5b6bKnown : Known p5b6bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p3b5b6bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5b6bLower : Lower p5b6bMask p5b6bStock p5b6bGoal 8 := by
  apply lowerDag _ _ _ _ p5b6bAutos _ _ _ p5b6bKnown _ p5b6bRoots p5b6bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p5b6bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p3b6bMask : Word := 0xff00ff00ff00ff000000000000000000
abbrev p3b6bGoal : Word := targetWord &&& p3b6bMask
def p3b6bStock := projectDAGStock p3b6bMask sBase [0, 1, 2, 4, 5]
def p3b6bFact : Bound := (p3b6bMask,p3b6bStock,7,p3b6bGoal)
def p3b6bWitnesses := unpackWitnesses p3b6bStock [37963, 299595, 561741, 823897]
def p3b6bCuts : List Bound := [p3b5a6bFact]
def p3b6bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p3b6bData : Forest := fun _ => (0,0)
def p3b6bStates := dagTrace p3b6bMask p3b6bStock 6 p3b6bData
def p3b6bMoveCert : List (DagMoveRecord 256) := []
def p3b6bMoves := dagMoves p3b6bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b6bAutos : DagMovesOK p3b6bMask p3b6bGoal 256 p3b6bMoves := dagMovesOfCheck (by decide +kernel)
def p3b6bSample : DagSample := (0,0)
def p3b6bTags : Nat → List DagSignals := fun _ => []
def p3b6bCheck := dagCheckNode p3b6bMask p3b6bGoal none (dagKnownCloses p3b6bGoal p3b6bCuts) 0 p3b6bStates p3b6bMoves p3b6bLinks p3b6bSample p3b6bTags
def p3b6bRootAt (token : Nat) : Bool :=
  let s := rootState p3b6bStock 6 token
  !dagAllowedRoot p3b6bWitnesses s.2.1 || dagLocal p3b6bMask p3b6bGoal none (dagKnownCloses p3b6bGoal p3b6bCuts) s ||
  dagRef 0 p3b6bStates p3b6bMoves p3b6bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b6bRootAll_0 : treeBlock 0 32 p3b6bRootAt = true := by decide +kernel
theorem p3b6bRootAll : treeBlock 0 32 p3b6bRootAt = true := p3b6bRootAll_0
theorem p3b6bNodeAll : treeBlock 0 0 p3b6bCheck = true := rfl
theorem p3b6bRoots : dagCheckRoots p3b6bMask p3b6bGoal none (dagKnownCloses p3b6bGoal p3b6bCuts) p3b6bWitnesses (dagRef 0 p3b6bStates p3b6bMoves p3b6bLinks 0) p3b6bStock 6 = true := p3b6bRootAll
theorem p3b6bKnown : Known p3b6bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p3b5a6bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b6bLower : Lower p3b6bMask p3b6bStock p3b6bGoal 7 := by
  apply lowerDag _ _ _ _ p3b6bAutos _ _ _ p3b6bKnown _ p3b6bRoots p3b6bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p3b6bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0b2a6bMask : Word := 0xa0a0a0a0a0a0a0a0000000000000000
abbrev p0b2a6bGoal : Word := targetWord &&& p0b2a6bMask
def p0b2a6bStock := projectDAGStock p0b2a6bMask sBase [1, 3, 4, 5]
def p0b2a6bFact : Bound := (p0b2a6bMask,p0b2a6bStock,5,p0b2a6bGoal)
def p0b2a6bWitnesses := unpackWitnesses p0b2a6bStock [37451, 296523, 561753, 820835]
def p0b2a6bCuts : List Bound := []
def p0b2a6bLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p0b2a6bData : Forest := fun i => decodeNode 1 5 0x1e i
def p0b2a6bStates := dagTrace p0b2a6bMask p0b2a6bStock 4 p0b2a6bData
def p0b2a6bMoveCert : List (DagMoveRecord 256) := []
def p0b2a6bMoves := dagMoves p0b2a6bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b2a6bAutos : DagMovesOK p0b2a6bMask p0b2a6bGoal 256 p0b2a6bMoves := dagMovesOfCheck (by decide +kernel)
def p0b2a6bSample : DagSample := (0x2c9c4c65325924e6712c9249643,6)
def p0b2a6bTags := dagTraceTags p0b2a6bMask 6 (dagTagBases p0b2a6bStock 0x934291 0x526add 6) 4 p0b2a6bData
def p0b2a6bCheck := dagCheckNode p0b2a6bMask p0b2a6bGoal none (dagKnownCloses p0b2a6bGoal p0b2a6bCuts) 1 p0b2a6bStates p0b2a6bMoves p0b2a6bLinks p0b2a6bSample p0b2a6bTags
def p0b2a6bRootAt (token : Nat) : Bool :=
  let s := rootState p0b2a6bStock 4 token
  !dagAllowedRoot p0b2a6bWitnesses s.2.1 || dagLocal p0b2a6bMask p0b2a6bGoal none (dagKnownCloses p0b2a6bGoal p0b2a6bCuts) s ||
  dagRef 1 p0b2a6bStates p0b2a6bMoves p0b2a6bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b2a6bRootAll_0 : treeBlock 0 16 p0b2a6bRootAt = true := by decide +kernel
theorem p0b2a6bRootAll : treeBlock 0 16 p0b2a6bRootAt = true := p0b2a6bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b2a6bNodeAll_0 : treeBlock 0 1 p0b2a6bCheck = true := by decide +kernel
theorem p0b2a6bNodeAll : treeBlock 0 1 p0b2a6bCheck = true := p0b2a6bNodeAll_0
theorem p0b2a6bRoots : dagCheckRoots p0b2a6bMask p0b2a6bGoal none (dagKnownCloses p0b2a6bGoal p0b2a6bCuts) p0b2a6bWitnesses (dagRef 1 p0b2a6bStates p0b2a6bMoves p0b2a6bLinks 0) p0b2a6bStock 4 = true := p0b2a6bRootAll
theorem p0b2a6bKnown : Known p0b2a6bCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b2a6bLower : Lower p0b2a6bMask p0b2a6bStock p0b2a6bGoal 5 := by
  apply lowerDag _ _ _ _ p0b2a6bAutos _ _ _ p0b2a6bKnown _ p0b2a6bRoots p0b2a6bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p2a6bMask : Word := 0xf0f0f0f0f0f0f0f0000000000000000
abbrev p2a6bGoal : Word := targetWord &&& p2a6bMask
def p2a6bStock := projectDAGStock p2a6bMask sBase [0, 1, 3, 4, 5]
def p2a6bFact : Bound := (p2a6bMask,p2a6bStock,6,p2a6bGoal)
def p2a6bWitnesses := unpackWitnesses p2a6bStock [37963, 299595, 558667, 823897, 1082979]
def p2a6bCuts : List Bound := [p0b2a6bFact]
def p2a6bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p2a6bData : Forest := fun _ => (0,0)
def p2a6bStates := dagTrace p2a6bMask p2a6bStock 5 p2a6bData
def p2a6bMoveCert : List (DagMoveRecord 256) := []
def p2a6bMoves := dagMoves p2a6bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2a6bAutos : DagMovesOK p2a6bMask p2a6bGoal 256 p2a6bMoves := dagMovesOfCheck (by decide +kernel)
def p2a6bSample : DagSample := (0,0)
def p2a6bTags : Nat → List DagSignals := fun _ => []
def p2a6bCheck := dagCheckNode p2a6bMask p2a6bGoal none (dagKnownCloses p2a6bGoal p2a6bCuts) 0 p2a6bStates p2a6bMoves p2a6bLinks p2a6bSample p2a6bTags
def p2a6bRootAt (token : Nat) : Bool :=
  let s := rootState p2a6bStock 5 token
  !dagAllowedRoot p2a6bWitnesses s.2.1 || dagLocal p2a6bMask p2a6bGoal none (dagKnownCloses p2a6bGoal p2a6bCuts) s ||
  dagRef 0 p2a6bStates p2a6bMoves p2a6bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2a6bRootAll_0 : treeBlock 0 32 p2a6bRootAt = true := by decide +kernel
theorem p2a6bRootAll : treeBlock 0 32 p2a6bRootAt = true := p2a6bRootAll_0
theorem p2a6bNodeAll : treeBlock 0 0 p2a6bCheck = true := rfl
theorem p2a6bRoots : dagCheckRoots p2a6bMask p2a6bGoal none (dagKnownCloses p2a6bGoal p2a6bCuts) p2a6bWitnesses (dagRef 0 p2a6bStates p2a6bMoves p2a6bLinks 0) p2a6bStock 5 = true := p2a6bRootAll
theorem p2a6bKnown : Known p2a6bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b2a6bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2a6bLower : Lower p2a6bMask p2a6bStock p2a6bGoal 6 := by
  apply lowerDag _ _ _ _ p2a6bAutos _ _ _ p2a6bKnown _ p2a6bRoots p2a6bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p2a6bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p2b5b6bMask : Word := 0xf0f0f0f0000000000000000000000000
abbrev p2b5b6bGoal : Word := targetWord &&& p2b5b6bMask
def p2b5b6bStock := projectDAGStock p2b5b6bMask sBase [0, 1, 3, 4]
def p2b5b6bFact : Bound := (p2b5b6bMask,p2b5b6bStock,5,p2b5b6bGoal)
def p2b5b6bWitnesses := unpackWitnesses p2b5b6bStock [52327, 313959, 576109, 838774]
def p2b5b6bCuts : List Bound := []
def p2b5b6bLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p2b5b6bData : Forest := fun i => decodeNode 1 5 0x1e i
def p2b5b6bStates := dagTrace p2b5b6bMask p2b5b6bStock 4 p2b5b6bData
def p2b5b6bMoveCert : List (DagMoveRecord 256) := []
def p2b5b6bMoves := dagMoves p2b5b6bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b5b6bAutos : DagMovesOK p2b5b6bMask p2b5b6bGoal 256 p2b5b6bMoves := dagMovesOfCheck (by decide +kernel)
def p2b5b6bSample : DagSample := (0x3b1f0ec6e33998fa7c3b198ce65,6)
def p2b5b6bTags := dagTraceTags p2b5b6bMask 6 (dagTagBases p2b5b6bStock 0x934681 0xd84ecd 6) 4 p2b5b6bData
def p2b5b6bCheck := dagCheckNode p2b5b6bMask p2b5b6bGoal none (dagKnownCloses p2b5b6bGoal p2b5b6bCuts) 1 p2b5b6bStates p2b5b6bMoves p2b5b6bLinks p2b5b6bSample p2b5b6bTags
def p2b5b6bRootAt (token : Nat) : Bool :=
  let s := rootState p2b5b6bStock 4 token
  !dagAllowedRoot p2b5b6bWitnesses s.2.1 || dagLocal p2b5b6bMask p2b5b6bGoal none (dagKnownCloses p2b5b6bGoal p2b5b6bCuts) s ||
  dagRef 1 p2b5b6bStates p2b5b6bMoves p2b5b6bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b5b6bRootAll_0 : treeBlock 0 16 p2b5b6bRootAt = true := by decide +kernel
theorem p2b5b6bRootAll : treeBlock 0 16 p2b5b6bRootAt = true := p2b5b6bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b5b6bNodeAll_0 : treeBlock 0 1 p2b5b6bCheck = true := by decide +kernel
theorem p2b5b6bNodeAll : treeBlock 0 1 p2b5b6bCheck = true := p2b5b6bNodeAll_0
theorem p2b5b6bRoots : dagCheckRoots p2b5b6bMask p2b5b6bGoal none (dagKnownCloses p2b5b6bGoal p2b5b6bCuts) p2b5b6bWitnesses (dagRef 1 p2b5b6bStates p2b5b6bMoves p2b5b6bLinks 0) p2b5b6bStock 4 = true := p2b5b6bRootAll
theorem p2b5b6bKnown : Known p2b5b6bCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b5b6bLower : Lower p2b5b6bMask p2b5b6bStock p2b5b6bGoal 5 := by
  apply lowerDag _ _ _ _ p2b5b6bAutos _ _ _ p2b5b6bKnown _ p2b5b6bRoots p2b5b6bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p2b6bMask : Word := 0xf0f0f0f0f0f0f0f00000000000000000
abbrev p2b6bGoal : Word := targetWord &&& p2b6bMask
def p2b6bStock := projectDAGStock p2b6bMask sBase [0, 1, 3, 4, 5]
def p2b6bFact : Bound := (p2b6bMask,p2b6bStock,6,p2b6bGoal)
def p2b6bWitnesses := unpackWitnesses p2b6bStock [38989, 305238, 559693, 822358, 1085031]
def p2b6bCuts : List Bound := [p2b5b6bFact]
def p2b6bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p2b6bData : Forest := fun _ => (0,0)
def p2b6bStates := dagTrace p2b6bMask p2b6bStock 5 p2b6bData
def p2b6bMoveCert : List (DagMoveRecord 256) := []
def p2b6bMoves := dagMoves p2b6bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b6bAutos : DagMovesOK p2b6bMask p2b6bGoal 256 p2b6bMoves := dagMovesOfCheck (by decide +kernel)
def p2b6bSample : DagSample := (0,0)
def p2b6bTags : Nat → List DagSignals := fun _ => []
def p2b6bCheck := dagCheckNode p2b6bMask p2b6bGoal none (dagKnownCloses p2b6bGoal p2b6bCuts) 0 p2b6bStates p2b6bMoves p2b6bLinks p2b6bSample p2b6bTags
def p2b6bRootAt (token : Nat) : Bool :=
  let s := rootState p2b6bStock 5 token
  !dagAllowedRoot p2b6bWitnesses s.2.1 || dagLocal p2b6bMask p2b6bGoal none (dagKnownCloses p2b6bGoal p2b6bCuts) s ||
  dagRef 0 p2b6bStates p2b6bMoves p2b6bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b6bRootAll_0 : treeBlock 0 32 p2b6bRootAt = true := by decide +kernel
theorem p2b6bRootAll : treeBlock 0 32 p2b6bRootAt = true := p2b6bRootAll_0
theorem p2b6bNodeAll : treeBlock 0 0 p2b6bCheck = true := rfl
theorem p2b6bRoots : dagCheckRoots p2b6bMask p2b6bGoal none (dagKnownCloses p2b6bGoal p2b6bCuts) p2b6bWitnesses (dagRef 0 p2b6bStates p2b6bMoves p2b6bLinks 0) p2b6bStock 5 = true := p2b6bRootAll
theorem p2b6bKnown : Known p2b6bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p2b5b6bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b6bLower : Lower p2b6bMask p2b6bStock p2b6bGoal 6 := by
  apply lowerDag _ _ _ _ p2b6bAutos _ _ _ p2b6bKnown _ p2b6bRoots p2b6bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p2b6bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p4a6bMask : Word := 0xffff0000ffff0000000000000000
abbrev p4a6bGoal : Word := targetWord &&& p4a6bMask
def p4a6bStock := projectDAGStock p4a6bMask sBase [0, 1, 2, 3, 5]
def p4a6bFact : Bound := (p4a6bMask,p4a6bStock,6,p4a6bGoal)
def p4a6bWitnesses := unpackWitnesses p4a6bStock [37963, 299595, 561741, 820811, 1082979]
def p4a6bCuts : List Bound := [p0b4a6bFact]
def p4a6bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p4a6bData : Forest := fun _ => (0,0)
def p4a6bStates := dagTrace p4a6bMask p4a6bStock 5 p4a6bData
def p4a6bMoveCert : List (DagMoveRecord 256) := []
def p4a6bMoves := dagMoves p4a6bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4a6bAutos : DagMovesOK p4a6bMask p4a6bGoal 256 p4a6bMoves := dagMovesOfCheck (by decide +kernel)
def p4a6bSample : DagSample := (0,0)
def p4a6bTags : Nat → List DagSignals := fun _ => []
def p4a6bCheck := dagCheckNode p4a6bMask p4a6bGoal none (dagKnownCloses p4a6bGoal p4a6bCuts) 0 p4a6bStates p4a6bMoves p4a6bLinks p4a6bSample p4a6bTags
def p4a6bRootAt (token : Nat) : Bool :=
  let s := rootState p4a6bStock 5 token
  !dagAllowedRoot p4a6bWitnesses s.2.1 || dagLocal p4a6bMask p4a6bGoal none (dagKnownCloses p4a6bGoal p4a6bCuts) s ||
  dagRef 0 p4a6bStates p4a6bMoves p4a6bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4a6bRootAll_0 : treeBlock 0 32 p4a6bRootAt = true := by decide +kernel
theorem p4a6bRootAll : treeBlock 0 32 p4a6bRootAt = true := p4a6bRootAll_0
theorem p4a6bNodeAll : treeBlock 0 0 p4a6bCheck = true := rfl
theorem p4a6bRoots : dagCheckRoots p4a6bMask p4a6bGoal none (dagKnownCloses p4a6bGoal p4a6bCuts) p4a6bWitnesses (dagRef 0 p4a6bStates p4a6bMoves p4a6bLinks 0) p4a6bStock 5 = true := p4a6bRootAll
theorem p4a6bKnown : Known p4a6bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b4a6bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4a6bLower : Lower p4a6bMask p4a6bStock p4a6bGoal 6 := by
  apply lowerDag _ _ _ _ p4a6bAutos _ _ _ p4a6bKnown _ p4a6bRoots p4a6bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p4a6bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p4b5b6bMask : Word := 0xffff0000000000000000000000000000
abbrev p4b5b6bGoal : Word := targetWord &&& p4b5b6bMask
def p4b5b6bStock := projectDAGStock p4b5b6bMask sBase [0, 1, 2, 3]
def p4b5b6bFact : Bound := (p4b5b6bMask,p4b5b6bStock,5,p4b5b6bGoal)
def p4b5b6bWitnesses := unpackWitnesses p4b5b6bStock [58483, 320115, 582774, 844409]
def p4b5b6bCuts : List Bound := []
def p4b5b6bLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p4b5b6bData : Forest := fun i => decodeNode 1 5 0x1e i
def p4b5b6bStates := dagTrace p4b5b6bMask p4b5b6bStock 4 p4b5b6bData
def p4b5b6bMoveCert : List (DagMoveRecord 256) := []
def p4b5b6bMoves := dagMoves p4b5b6bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4b5b6bAutos : DagMovesOK p4b5b6bMask p4b5b6bGoal 256 p4b5b6bMoves := dagMovesOfCheck (by decide +kernel)
def p4b5b6bSample : DagSample := (0x3b1f0f275399c8fa7c3b1c8e671,6)
def p4b5b6bTags := dagTraceTags p4b5b6bMask 6 (dagTagBases p4b5b6bStock 0x934291 0x526add 6) 4 p4b5b6bData
def p4b5b6bCheck := dagCheckNode p4b5b6bMask p4b5b6bGoal none (dagKnownCloses p4b5b6bGoal p4b5b6bCuts) 1 p4b5b6bStates p4b5b6bMoves p4b5b6bLinks p4b5b6bSample p4b5b6bTags
def p4b5b6bRootAt (token : Nat) : Bool :=
  let s := rootState p4b5b6bStock 4 token
  !dagAllowedRoot p4b5b6bWitnesses s.2.1 || dagLocal p4b5b6bMask p4b5b6bGoal none (dagKnownCloses p4b5b6bGoal p4b5b6bCuts) s ||
  dagRef 1 p4b5b6bStates p4b5b6bMoves p4b5b6bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4b5b6bRootAll_0 : treeBlock 0 16 p4b5b6bRootAt = true := by decide +kernel
theorem p4b5b6bRootAll : treeBlock 0 16 p4b5b6bRootAt = true := p4b5b6bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4b5b6bNodeAll_0 : treeBlock 0 1 p4b5b6bCheck = true := by decide +kernel
theorem p4b5b6bNodeAll : treeBlock 0 1 p4b5b6bCheck = true := p4b5b6bNodeAll_0
theorem p4b5b6bRoots : dagCheckRoots p4b5b6bMask p4b5b6bGoal none (dagKnownCloses p4b5b6bGoal p4b5b6bCuts) p4b5b6bWitnesses (dagRef 1 p4b5b6bStates p4b5b6bMoves p4b5b6bLinks 0) p4b5b6bStock 4 = true := p4b5b6bRootAll
theorem p4b5b6bKnown : Known p4b5b6bCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4b5b6bLower : Lower p4b5b6bMask p4b5b6bStock p4b5b6bGoal 5 := by
  apply lowerDag _ _ _ _ p4b5b6bAutos _ _ _ p4b5b6bKnown _ p4b5b6bRoots p4b5b6bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p4b6bMask : Word := 0xffff0000ffff00000000000000000000
abbrev p4b6bGoal : Word := targetWord &&& p4b6bMask
def p4b6bStock := projectDAGStock p4b6bMask sBase [0, 1, 2, 3, 5]
def p4b6bFact : Bound := (p4b6bMask,p4b6bStock,6,p4b6bGoal)
def p4b6bWitnesses := unpackWitnesses p4b6bStock [45145, 305238, 566358, 827993, 1091187]
def p4b6bCuts : List Bound := [p4b5b6bFact]
def p4b6bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p4b6bData : Forest := fun _ => (0,0)
def p4b6bStates := dagTrace p4b6bMask p4b6bStock 5 p4b6bData
def p4b6bMoveCert : List (DagMoveRecord 256) := []
def p4b6bMoves := dagMoves p4b6bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4b6bAutos : DagMovesOK p4b6bMask p4b6bGoal 256 p4b6bMoves := dagMovesOfCheck (by decide +kernel)
def p4b6bSample : DagSample := (0,0)
def p4b6bTags : Nat → List DagSignals := fun _ => []
def p4b6bCheck := dagCheckNode p4b6bMask p4b6bGoal none (dagKnownCloses p4b6bGoal p4b6bCuts) 0 p4b6bStates p4b6bMoves p4b6bLinks p4b6bSample p4b6bTags
def p4b6bRootAt (token : Nat) : Bool :=
  let s := rootState p4b6bStock 5 token
  !dagAllowedRoot p4b6bWitnesses s.2.1 || dagLocal p4b6bMask p4b6bGoal none (dagKnownCloses p4b6bGoal p4b6bCuts) s ||
  dagRef 0 p4b6bStates p4b6bMoves p4b6bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4b6bRootAll_0 : treeBlock 0 32 p4b6bRootAt = true := by decide +kernel
theorem p4b6bRootAll : treeBlock 0 32 p4b6bRootAt = true := p4b6bRootAll_0
theorem p4b6bNodeAll : treeBlock 0 0 p4b6bCheck = true := rfl
theorem p4b6bRoots : dagCheckRoots p4b6bMask p4b6bGoal none (dagKnownCloses p4b6bGoal p4b6bCuts) p4b6bWitnesses (dagRef 0 p4b6bStates p4b6bMoves p4b6bLinks 0) p4b6bStock 5 = true := p4b6bRootAll
theorem p4b6bKnown : Known p4b6bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p4b5b6bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4b6bLower : Lower p4b6bMask p4b6bStock p4b6bGoal 6 := by
  apply lowerDag _ _ _ _ p4b6bAutos _ _ _ p4b6bKnown _ p4b6bRoots p4b6bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p4b6bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p6bMask : Word := 0xffffffffffffffff0000000000000000
abbrev p6bGoal : Word := targetWord &&& p6bMask
def p6bStock := projectDAGStock p6bMask sBase [0, 1, 2, 3, 4, 5]
def p6bFact : Bound := (p6bMask,p6bStock,10,p6bGoal)
def p6bWitnesses := unpackWitnesses p6bStock [37963, 299595, 561741, 820811, 1084502, 1345123]
def p6bCuts : List Bound := [p0b6bFact, p5a6bFact, p3b5a6bFact, p5b6bFact, p3b6bFact, p2a6bFact, p2b6bFact, p4a6bFact, p4b6bFact]
def p6bLinks : DagLinks := dagLookupLinks 0xa2144288510a2144288501a01402804f19e13c2784f09e13c2784f09e13c2784f09e13c2784f09e138668cc19812c650c919031c6293f674ad55992d65289510a1d42ec3680e001 0x32314c64b3192cc98c32940c70e3063cbc0a2e93cb4102892c59882992d9e4b2162b7d89dc62155882b630b0cf6433178c654314ae502634180ca6a31d4cc529f44498828c399f0e256378d8cdb62145882663195882233168c5249418e4b22641658821f44818f9d31960c51ff447a509d6295d881cf446e4b1a642658f9862a5d8996c39570e146374d8cd26214588100373c0cce01f3406ccc392f0e0a637258cc86211d880633714ccc431f0cc6c231504c50003f 11 4 12 6 0 5
def p6bData : Forest := fun i => decodeNode 5 17 0x4a0530e24c791028849e3c101c67ab940518eabd1138728c3843189d880f282692c33209bd10ac7c5f4424a1118a49e88392c1b210d8f86c5436261e1c8b0e04c6e2633131089880406e2033100f8806c58721c380b1b858cc2c421620099b84ccc263e131b098a84c50207e0 i
def p6bStates := dagTrace p6bMask p6bStock 9 p6bData
def p6bMoveCert : List (DagMoveRecord 256) := []
def p6bMoves := dagMoves p6bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6bAutos : DagMovesOK p6bMask p6bGoal 256 p6bMoves := dagMovesOfCheck (by decide +kernel)
def p6bSample : DagSample := (0xe6713c9a4ce652f170ae5327924ac442d968b65326924fc7a319c4c6652c960b251279389a4c2791c9a4531984ae552b91ce6533391cb2492b148ec7425924da693f1b8c6433e9d4ba5c319889643,35)
def p6bTags := dagTraceTags p6bMask 35 (dagTagBases p6bStock 0x380e040b54cdb0530c5565809c86413da4b026851d19f66d3fcd9 0x380e04cbd6dd30772c55e7e09da7cc3dadb2fee57dd9f6efffcdf 35) 9 p6bData
def p6bCheck := dagCheckNode p6bMask p6bGoal none (dagKnownCloses p6bGoal p6bCuts) 51 p6bStates p6bMoves p6bLinks p6bSample p6bTags
def p6bRootAt (token : Nat) : Bool :=
  let s := rootState p6bStock 9 token
  !dagAllowedRoot p6bWitnesses s.2.1 || dagLocal p6bMask p6bGoal none (dagKnownCloses p6bGoal p6bCuts) s ||
  dagRef 51 p6bStates p6bMoves p6bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6bRootAll_0 : treeBlock 0 64 p6bRootAt = true := by decide +kernel
theorem p6bRootAll : treeBlock 0 64 p6bRootAt = true := p6bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6bNodeAll_0 : treeBlock 0 16 p6bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6bNodeAll_16 : treeBlock 16 16 p6bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6bNodeAll_32 : treeBlock 32 16 p6bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6bNodeAll_48 : treeBlock 48 3 p6bCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6bNodeAll_m1_0 : treeBlock 0 32 p6bCheck = true := @treeBlock_merge 0 16 16 p6bCheck p6bNodeAll_0 p6bNodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6bNodeAll_m1_32 : treeBlock 32 19 p6bCheck = true := @treeBlock_merge 32 16 3 p6bCheck p6bNodeAll_32 p6bNodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6bNodeAll_m2_0 : treeBlock 0 51 p6bCheck = true := @treeBlock_merge 0 32 19 p6bCheck p6bNodeAll_m1_0 p6bNodeAll_m1_32
theorem p6bNodeAll : treeBlock 0 51 p6bCheck = true := p6bNodeAll_m2_0
theorem p6bRoots : dagCheckRoots p6bMask p6bGoal none (dagKnownCloses p6bGoal p6bCuts) p6bWitnesses (dagRef 51 p6bStates p6bMoves p6bLinks 0) p6bStock 9 = true := p6bRootAll
theorem p6bKnown : Known p6bCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p4b6bLower) p4a6bLower) p2b6bLower) p2a6bLower) p3b6bLower) p5b6bLower) p3b5a6bLower) p5a6bLower) p0b6bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6bLower : Lower p6bMask p6bStock p6bGoal 10 := by
  apply lowerDag _ _ _ _ p6bAutos _ _ _ p6bKnown _ p6bRoots p6bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p6bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p2a4bMask : Word := 0xf0f00000f0f00000f0f00000f0f0000
abbrev p2a4bGoal : Word := targetWord &&& p2a4bMask
def p2a4bStock := projectDAGStock p2a4bMask sBase [0, 1, 3, 5, 6]
def p2a4bFact : Bound := (p2a4bMask,p2a4bStock,6,p2a4bGoal)
def p2a4bWitnesses := unpackWitnesses p2a4bStock [25651, 287283, 549433, 796211, 1061465]
def p2a4bCuts : List Bound := [p0b2a4bFact]
def p2a4bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p2a4bData : Forest := fun _ => (0,0)
def p2a4bStates := dagTrace p2a4bMask p2a4bStock 5 p2a4bData
def p2a4bMoveCert : List (DagMoveRecord 256) := []
def p2a4bMoves := dagMoves p2a4bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2a4bAutos : DagMovesOK p2a4bMask p2a4bGoal 256 p2a4bMoves := dagMovesOfCheck (by decide +kernel)
def p2a4bSample : DagSample := (0,0)
def p2a4bTags : Nat → List DagSignals := fun _ => []
def p2a4bCheck := dagCheckNode p2a4bMask p2a4bGoal none (dagKnownCloses p2a4bGoal p2a4bCuts) 0 p2a4bStates p2a4bMoves p2a4bLinks p2a4bSample p2a4bTags
def p2a4bRootAt (token : Nat) : Bool :=
  let s := rootState p2a4bStock 5 token
  !dagAllowedRoot p2a4bWitnesses s.2.1 || dagLocal p2a4bMask p2a4bGoal none (dagKnownCloses p2a4bGoal p2a4bCuts) s ||
  dagRef 0 p2a4bStates p2a4bMoves p2a4bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2a4bRootAll_0 : treeBlock 0 32 p2a4bRootAt = true := by decide +kernel
theorem p2a4bRootAll : treeBlock 0 32 p2a4bRootAt = true := p2a4bRootAll_0
theorem p2a4bNodeAll : treeBlock 0 0 p2a4bCheck = true := rfl
theorem p2a4bRoots : dagCheckRoots p2a4bMask p2a4bGoal none (dagKnownCloses p2a4bGoal p2a4bCuts) p2a4bWitnesses (dagRef 0 p2a4bStates p2a4bMoves p2a4bLinks 0) p2a4bStock 5 = true := p2a4bRootAll
theorem p2a4bKnown : Known p2a4bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b2a4bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2a4bLower : Lower p2a4bMask p2a4bStock p2a4bGoal 6 := by
  apply lowerDag _ _ _ _ p2a4bAutos _ _ _ p2a4bKnown _ p2a4bRoots p2a4bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p2a4bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p3b4b5aMask : Word := 0xff00000000000000ff000000
abbrev p3b4b5aGoal : Word := targetWord &&& p3b4b5aMask
def p3b4b5aStock := projectDAGStock p3b4b5aMask sBase [0, 1, 2, 6]
def p3b4b5aFact : Bound := (p3b4b5aMask,p3b4b5aStock,5,p3b4b5aGoal)
def p3b4b5aWitnesses := unpackWitnesses p3b4b5aStock [14365, 276510, 537117, 799321]
def p3b4b5aCuts : List Bound := []
def p3b4b5aLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p3b4b5aData : Forest := fun i => decodeNode 1 5 0x1e i
def p3b4b5aStates := dagTrace p3b4b5aMask p3b4b5aStock 4 p3b4b5aData
def p3b4b5aMoveCert : List (DagMoveRecord 256) := []
def p3b4b5aMoves := dagMoves p3b4b5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b4b5aAutos : DagMovesOK p3b4b5aMask p3b4b5aGoal 256 p3b4b5aMoves := dagMovesOfCheck (by decide +kernel)
def p3b4b5aSample : DagSample := (0xf1683a1c2c86cb65a0f0703a19,6)
def p3b4b5aTags := dagTraceTags p3b4b5aMask 6 (dagTagBases p3b4b5aStock 0x912b09 0x33399d 6) 4 p3b4b5aData
def p3b4b5aCheck := dagCheckNode p3b4b5aMask p3b4b5aGoal none (dagKnownCloses p3b4b5aGoal p3b4b5aCuts) 1 p3b4b5aStates p3b4b5aMoves p3b4b5aLinks p3b4b5aSample p3b4b5aTags
def p3b4b5aRootAt (token : Nat) : Bool :=
  let s := rootState p3b4b5aStock 4 token
  !dagAllowedRoot p3b4b5aWitnesses s.2.1 || dagLocal p3b4b5aMask p3b4b5aGoal none (dagKnownCloses p3b4b5aGoal p3b4b5aCuts) s ||
  dagRef 1 p3b4b5aStates p3b4b5aMoves p3b4b5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b4b5aRootAll_0 : treeBlock 0 16 p3b4b5aRootAt = true := by decide +kernel
theorem p3b4b5aRootAll : treeBlock 0 16 p3b4b5aRootAt = true := p3b4b5aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b4b5aNodeAll_0 : treeBlock 0 1 p3b4b5aCheck = true := by decide +kernel
theorem p3b4b5aNodeAll : treeBlock 0 1 p3b4b5aCheck = true := p3b4b5aNodeAll_0
theorem p3b4b5aRoots : dagCheckRoots p3b4b5aMask p3b4b5aGoal none (dagKnownCloses p3b4b5aGoal p3b4b5aCuts) p3b4b5aWitnesses (dagRef 1 p3b4b5aStates p3b4b5aMoves p3b4b5aLinks 0) p3b4b5aStock 4 = true := p3b4b5aRootAll
theorem p3b4b5aKnown : Known p3b4b5aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b4b5aLower : Lower p3b4b5aMask p3b4b5aStock p3b4b5aGoal 5 := by
  apply lowerDag _ _ _ _ p3b4b5aAutos _ _ _ p3b4b5aKnown _ p3b4b5aRoots p3b4b5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p3b4bMask : Word := 0xff000000ff000000ff000000ff000000
abbrev p3b4bGoal : Word := targetWord &&& p3b4bMask
def p3b4bStock := projectDAGStock p3b4bMask sBase [0, 1, 2, 5, 6]
def p3b4bFact : Bound := (p3b4bMask,p3b4bStock,6,p3b4bGoal)
def p3b4bWitnesses := unpackWitnesses p3b4bStock [14365, 276510, 537117, 799289, 1061465]
def p3b4bCuts : List Bound := [p3b4b5aFact]
def p3b4bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p3b4bData : Forest := fun _ => (0,0)
def p3b4bStates := dagTrace p3b4bMask p3b4bStock 5 p3b4bData
def p3b4bMoveCert : List (DagMoveRecord 256) := []
def p3b4bMoves := dagMoves p3b4bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b4bAutos : DagMovesOK p3b4bMask p3b4bGoal 256 p3b4bMoves := dagMovesOfCheck (by decide +kernel)
def p3b4bSample : DagSample := (0,0)
def p3b4bTags : Nat → List DagSignals := fun _ => []
def p3b4bCheck := dagCheckNode p3b4bMask p3b4bGoal none (dagKnownCloses p3b4bGoal p3b4bCuts) 0 p3b4bStates p3b4bMoves p3b4bLinks p3b4bSample p3b4bTags
def p3b4bRootAt (token : Nat) : Bool :=
  let s := rootState p3b4bStock 5 token
  !dagAllowedRoot p3b4bWitnesses s.2.1 || dagLocal p3b4bMask p3b4bGoal none (dagKnownCloses p3b4bGoal p3b4bCuts) s ||
  dagRef 0 p3b4bStates p3b4bMoves p3b4bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b4bRootAll_0 : treeBlock 0 32 p3b4bRootAt = true := by decide +kernel
theorem p3b4bRootAll : treeBlock 0 32 p3b4bRootAt = true := p3b4bRootAll_0
theorem p3b4bNodeAll : treeBlock 0 0 p3b4bCheck = true := rfl
theorem p3b4bRoots : dagCheckRoots p3b4bMask p3b4bGoal none (dagKnownCloses p3b4bGoal p3b4bCuts) p3b4bWitnesses (dagRef 0 p3b4bStates p3b4bMoves p3b4bLinks 0) p3b4bStock 5 = true := p3b4bRootAll
theorem p3b4bKnown : Known p3b4bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p3b4b5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b4bLower : Lower p3b4bMask p3b4bStock p3b4bGoal 6 := by
  apply lowerDag _ _ _ _ p3b4bAutos _ _ _ p3b4bKnown _ p3b4bRoots p3b4bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p3b4bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0b4b5aMask : Word := 0xaaaa000000000000aaaa0000
abbrev p0b4b5aGoal : Word := targetWord &&& p0b4b5aMask
def p0b4b5aStock := projectDAGStock p0b4b5aMask sBase [1, 2, 3, 6]
def p0b4b5aFact : Bound := (p0b4b5aMask,p0b4b5aStock,5,p0b4b5aGoal)
def p0b4b5aWitnesses := unpackWitnesses p0b4b5aStock [10775, 271895, 535069, 799321]
def p0b4b5aCuts : List Bound := []
def p0b4b5aLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p0b4b5aData : Forest := fun i => decodeNode 1 5 0x1e i
def p0b4b5aStates := dagTrace p0b4b5aMask p0b4b5aStock 4 p0b4b5aData
def p0b4b5aMoveCert : List (DagMoveRecord 256) := []
def p0b4b5aMoves := dagMoves p0b4b5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b4b5aAutos : DagMovesOK p0b4b5aMask p0b4b5aGoal 256 p0b4b5aMoves := dagMovesOfCheck (by decide +kernel)
def p0b4b5aSample : DagSample := (0xb2530b94cb21b0e864b2190e8542e13,7)
def p0b4b5aTags := dagTraceTags p0b4b5aMask 7 (dagTagBases p0b4b5aStock 0xc070171 0xa9795a1 7) 4 p0b4b5aData
def p0b4b5aCheck := dagCheckNode p0b4b5aMask p0b4b5aGoal none (dagKnownCloses p0b4b5aGoal p0b4b5aCuts) 1 p0b4b5aStates p0b4b5aMoves p0b4b5aLinks p0b4b5aSample p0b4b5aTags
def p0b4b5aRootAt (token : Nat) : Bool :=
  let s := rootState p0b4b5aStock 4 token
  !dagAllowedRoot p0b4b5aWitnesses s.2.1 || dagLocal p0b4b5aMask p0b4b5aGoal none (dagKnownCloses p0b4b5aGoal p0b4b5aCuts) s ||
  dagRef 1 p0b4b5aStates p0b4b5aMoves p0b4b5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b4b5aRootAll_0 : treeBlock 0 16 p0b4b5aRootAt = true := by decide +kernel
theorem p0b4b5aRootAll : treeBlock 0 16 p0b4b5aRootAt = true := p0b4b5aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b4b5aNodeAll_0 : treeBlock 0 1 p0b4b5aCheck = true := by decide +kernel
theorem p0b4b5aNodeAll : treeBlock 0 1 p0b4b5aCheck = true := p0b4b5aNodeAll_0
theorem p0b4b5aRoots : dagCheckRoots p0b4b5aMask p0b4b5aGoal none (dagKnownCloses p0b4b5aGoal p0b4b5aCuts) p0b4b5aWitnesses (dagRef 1 p0b4b5aStates p0b4b5aMoves p0b4b5aLinks 0) p0b4b5aStock 4 = true := p0b4b5aRootAll
theorem p0b4b5aKnown : Known p0b4b5aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b4b5aLower : Lower p0b4b5aMask p0b4b5aStock p0b4b5aGoal 5 := by
  apply lowerDag _ _ _ _ p0b4b5aAutos _ _ _ p0b4b5aKnown _ p0b4b5aRoots p0b4b5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p4b5aMask : Word := 0xffff000000000000ffff0000
abbrev p4b5aGoal : Word := targetWord &&& p4b5aMask
def p4b5aStock := projectDAGStock p4b5aMask sBase [0, 1, 2, 3, 6]
def p4b5aFact : Bound := (p4b5aMask,p4b5aStock,6,p4b5aGoal)
def p4b5aWitnesses := unpackWitnesses p4b5aStock [14365, 272406, 533526, 797213, 1061465]
def p4b5aCuts : List Bound := [p0b4b5aFact]
def p4b5aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p4b5aData : Forest := fun _ => (0,0)
def p4b5aStates := dagTrace p4b5aMask p4b5aStock 5 p4b5aData
def p4b5aMoveCert : List (DagMoveRecord 256) := []
def p4b5aMoves := dagMoves p4b5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4b5aAutos : DagMovesOK p4b5aMask p4b5aGoal 256 p4b5aMoves := dagMovesOfCheck (by decide +kernel)
def p4b5aSample : DagSample := (0,0)
def p4b5aTags : Nat → List DagSignals := fun _ => []
def p4b5aCheck := dagCheckNode p4b5aMask p4b5aGoal none (dagKnownCloses p4b5aGoal p4b5aCuts) 0 p4b5aStates p4b5aMoves p4b5aLinks p4b5aSample p4b5aTags
def p4b5aRootAt (token : Nat) : Bool :=
  let s := rootState p4b5aStock 5 token
  !dagAllowedRoot p4b5aWitnesses s.2.1 || dagLocal p4b5aMask p4b5aGoal none (dagKnownCloses p4b5aGoal p4b5aCuts) s ||
  dagRef 0 p4b5aStates p4b5aMoves p4b5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4b5aRootAll_0 : treeBlock 0 32 p4b5aRootAt = true := by decide +kernel
theorem p4b5aRootAll : treeBlock 0 32 p4b5aRootAt = true := p4b5aRootAll_0
theorem p4b5aNodeAll : treeBlock 0 0 p4b5aCheck = true := rfl
theorem p4b5aRoots : dagCheckRoots p4b5aMask p4b5aGoal none (dagKnownCloses p4b5aGoal p4b5aCuts) p4b5aWitnesses (dagRef 0 p4b5aStates p4b5aMoves p4b5aLinks 0) p4b5aStock 5 = true := p4b5aRootAll
theorem p4b5aKnown : Known p4b5aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b4b5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4b5aLower : Lower p4b5aMask p4b5aStock p4b5aGoal 6 := by
  apply lowerDag _ _ _ _ p4b5aAutos _ _ _ p4b5aKnown _ p4b5aRoots p4b5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p4b5aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p4bMask : Word := 0xffff0000ffff0000ffff0000ffff0000
abbrev p4bGoal : Word := targetWord &&& p4bMask
def p4bStock := projectDAGStock p4bMask sBase [0, 1, 2, 3, 5, 6]
def p4bFact : Bound := (p4bMask,p4bStock,8,p4bGoal)
def p4bWitnesses := unpackWitnesses p4bStock [14365, 272406, 533526, 797213, 1058355, 1323609]
def p4bCuts : List Bound := [p0b4bFact, p2a4bFact, p3b4bFact, p4b5aFact, p4b6aFact]
def p4bLinks : DagLinks := dagLookupLinks 0x119 0x71403f 3 1 10 2 0 2
def p4bData : Forest := fun i => decodeNode 1 11 0x31487e i
def p4bStates := dagTrace p4bMask p4bStock 7 p4bData
def p4bMoveCert : List (DagMoveRecord 256) := []
def p4bMoves := dagMoves p4bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4bAutos : DagMovesOK p4bMask p4bGoal 256 p4bMoves := dagMovesOfCheck (by decide +kernel)
def p4bSample : DagSample := (0x72310f070b61b0e864b6533994cfc7a399c8e6712c8643a1c1c8642c140e8542c12,15)
def p4bTags := dagTraceTags p4bMask 15 (dagTagBases p4bStock 0x3e041c072708058bc0de6a 0xbf043c8fa74a45dbe2defa 15) 7 p4bData
def p4bCheck := dagCheckNode p4bMask p4bGoal none (dagKnownCloses p4bGoal p4bCuts) 2 p4bStates p4bMoves p4bLinks p4bSample p4bTags
def p4bRootAt (token : Nat) : Bool :=
  let s := rootState p4bStock 7 token
  !dagAllowedRoot p4bWitnesses s.2.1 || dagLocal p4bMask p4bGoal none (dagKnownCloses p4bGoal p4bCuts) s ||
  dagRef 2 p4bStates p4bMoves p4bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4bRootAll_0 : treeBlock 0 64 p4bRootAt = true := by decide +kernel
theorem p4bRootAll : treeBlock 0 64 p4bRootAt = true := p4bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4bNodeAll_0 : treeBlock 0 2 p4bCheck = true := by decide +kernel
theorem p4bNodeAll : treeBlock 0 2 p4bCheck = true := p4bNodeAll_0
theorem p4bRoots : dagCheckRoots p4bMask p4bGoal none (dagKnownCloses p4bGoal p4bCuts) p4bWitnesses (dagRef 2 p4bStates p4bMoves p4bLinks 0) p4bStock 7 = true := p4bRootAll
theorem p4bKnown : Known p4bCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p4b6aLower) p4b5aLower) p3b4bLower) p2a4bLower) p0b4bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4bLower : Lower p4bMask p4bStock p4bGoal 8 := by
  apply lowerDag _ _ _ _ p4bAutos _ _ _ p4bKnown _ p4bRoots p4bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p4bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p5aMask : Word := 0xffffffff00000000ffffffff
abbrev p5aGoal : Word := targetWord &&& p5aMask
def p5aStock := projectDAGStock p5aMask sBase [0, 1, 2, 3, 4, 6]
def p5aFact : Bound := (p5aMask,p5aStock,9,p5aGoal)
def p5aWitnesses := unpackWitnesses p5aStock [6157, 272406, 528909, 789005, 1051670, 1316427]
def p5aCuts : List Bound := [p0b5aFact]
def p5aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p5aData : Forest := fun _ => (0,0)
def p5aStates := dagTrace p5aMask p5aStock 8 p5aData
def p5aMoveCert : List (DagMoveRecord 256) := []
def p5aMoves := dagMoves p5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5aAutos : DagMovesOK p5aMask p5aGoal 256 p5aMoves := dagMovesOfCheck (by decide +kernel)
def p5aSample : DagSample := (0,0)
def p5aTags : Nat → List DagSignals := fun _ => []
def p5aCheck := dagCheckNode p5aMask p5aGoal none (dagKnownCloses p5aGoal p5aCuts) 0 p5aStates p5aMoves p5aLinks p5aSample p5aTags
def p5aRootAt (token : Nat) : Bool :=
  let s := rootState p5aStock 8 token
  !dagAllowedRoot p5aWitnesses s.2.1 || dagLocal p5aMask p5aGoal none (dagKnownCloses p5aGoal p5aCuts) s ||
  dagRef 0 p5aStates p5aMoves p5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5aRootAll_0 : treeBlock 0 64 p5aRootAt = true := by decide +kernel
theorem p5aRootAll : treeBlock 0 64 p5aRootAt = true := p5aRootAll_0
theorem p5aNodeAll : treeBlock 0 0 p5aCheck = true := rfl
theorem p5aRoots : dagCheckRoots p5aMask p5aGoal none (dagKnownCloses p5aGoal p5aCuts) p5aWitnesses (dagRef 0 p5aStates p5aMoves p5aLinks 0) p5aStock 8 = true := p5aRootAll
theorem p5aKnown : Known p5aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5aLower : Lower p5aMask p5aStock p5aGoal 9 := by
  apply lowerDag _ _ _ _ p5aAutos _ _ _ p5aKnown _ p5aRoots p5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p5aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p2aMask : Word := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
abbrev p2aGoal : Word := targetWord &&& p2aMask
def p2aStock := projectDAGStock p2aMask sBase [0, 1, 3, 4, 5, 6]
def p2aFact : Bound := (p2aMask,p2aStock,7,p2aGoal)
def p2aWitnesses := unpackWitnesses p2aStock [17443, 279075, 549433, 807481, 1050147, 1316427]
def p2aCuts : List Bound := [p0b2aFact]
def p2aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p2aData : Forest := fun _ => (0,0)
def p2aStates := dagTrace p2aMask p2aStock 6 p2aData
def p2aMoveCert : List (DagMoveRecord 256) := []
def p2aMoves := dagMoves p2aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2aAutos : DagMovesOK p2aMask p2aGoal 256 p2aMoves := dagMovesOfCheck (by decide +kernel)
def p2aSample : DagSample := (0,0)
def p2aTags : Nat → List DagSignals := fun _ => []
def p2aCheck := dagCheckNode p2aMask p2aGoal none (dagKnownCloses p2aGoal p2aCuts) 0 p2aStates p2aMoves p2aLinks p2aSample p2aTags
def p2aRootAt (token : Nat) : Bool :=
  let s := rootState p2aStock 6 token
  !dagAllowedRoot p2aWitnesses s.2.1 || dagLocal p2aMask p2aGoal none (dagKnownCloses p2aGoal p2aCuts) s ||
  dagRef 0 p2aStates p2aMoves p2aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2aRootAll_0 : treeBlock 0 64 p2aRootAt = true := by decide +kernel
theorem p2aRootAll : treeBlock 0 64 p2aRootAt = true := p2aRootAll_0
theorem p2aNodeAll : treeBlock 0 0 p2aCheck = true := rfl
theorem p2aRoots : dagCheckRoots p2aMask p2aGoal none (dagKnownCloses p2aGoal p2aCuts) p2aWitnesses (dagRef 0 p2aStates p2aMoves p2aLinks 0) p2aStock 6 = true := p2aRootAll
theorem p2aKnown : Known p2aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b2aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2aLower : Lower p2aMask p2aStock p2aGoal 7 := by
  apply lowerDag _ _ _ _ p2aAutos _ _ _ p2aKnown _ p2aRoots p2aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p2aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p1bMask : Word := 0xcccccccccccccccccccccccccccccccc
abbrev p1bGoal : Word := targetWord &&& p1bMask
def p1bStock := projectDAGStock p1bMask sBase [0, 2, 3, 4, 5, 6]
def p1bFact : Bound := (p1bMask,p1bStock,7,p1bGoal)
def p1bWitnesses := unpackWitnesses p1bStock [7183, 267791, 527887, 789526, 1050147, 1316427]
def p1bCuts : List Bound := [p0b1bFact]
def p1bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p1bData : Forest := fun _ => (0,0)
def p1bStates := dagTrace p1bMask p1bStock 6 p1bData
def p1bMoveCert : List (DagMoveRecord 256) := []
def p1bMoves := dagMoves p1bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1bAutos : DagMovesOK p1bMask p1bGoal 256 p1bMoves := dagMovesOfCheck (by decide +kernel)
def p1bSample : DagSample := (0,0)
def p1bTags : Nat → List DagSignals := fun _ => []
def p1bCheck := dagCheckNode p1bMask p1bGoal none (dagKnownCloses p1bGoal p1bCuts) 0 p1bStates p1bMoves p1bLinks p1bSample p1bTags
def p1bRootAt (token : Nat) : Bool :=
  let s := rootState p1bStock 6 token
  !dagAllowedRoot p1bWitnesses s.2.1 || dagLocal p1bMask p1bGoal none (dagKnownCloses p1bGoal p1bCuts) s ||
  dagRef 0 p1bStates p1bMoves p1bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1bRootAll_0 : treeBlock 0 64 p1bRootAt = true := by decide +kernel
theorem p1bRootAll : treeBlock 0 64 p1bRootAt = true := p1bRootAll_0
theorem p1bNodeAll : treeBlock 0 0 p1bCheck = true := rfl
theorem p1bRoots : dagCheckRoots p1bMask p1bGoal none (dagKnownCloses p1bGoal p1bCuts) p1bWitnesses (dagRef 0 p1bStates p1bMoves p1bLinks 0) p1bStock 6 = true := p1bRootAll
theorem p1bKnown : Known p1bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1bLower : Lower p1bMask p1bStock p1bGoal 7 := by
  apply lowerDag _ _ _ _ p1bAutos _ _ _ p1bKnown _ p1bRoots p1bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p1bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p4aMask : Word := 0xffff0000ffff0000ffff0000ffff
abbrev p4aGoal : Word := targetWord &&& p4aMask
def p4aStock := projectDAGStock p4aMask sBase [0, 1, 2, 3, 5, 6]
def p4aFact : Bound := (p4aMask,p4aStock,7,p4aGoal)
def p4aWitnesses := unpackWitnesses p4aStock [6157, 279075, 528909, 789005, 1050147, 1316427]
def p4aCuts : List Bound := [p0b4aFact]
def p4aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p4aData : Forest := fun _ => (0,0)
def p4aStates := dagTrace p4aMask p4aStock 6 p4aData
def p4aMoveCert : List (DagMoveRecord 256) := []
def p4aMoves := dagMoves p4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4aAutos : DagMovesOK p4aMask p4aGoal 256 p4aMoves := dagMovesOfCheck (by decide +kernel)
def p4aSample : DagSample := (0,0)
def p4aTags : Nat → List DagSignals := fun _ => []
def p4aCheck := dagCheckNode p4aMask p4aGoal none (dagKnownCloses p4aGoal p4aCuts) 0 p4aStates p4aMoves p4aLinks p4aSample p4aTags
def p4aRootAt (token : Nat) : Bool :=
  let s := rootState p4aStock 6 token
  !dagAllowedRoot p4aWitnesses s.2.1 || dagLocal p4aMask p4aGoal none (dagKnownCloses p4aGoal p4aCuts) s ||
  dagRef 0 p4aStates p4aMoves p4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4aRootAll_0 : treeBlock 0 64 p4aRootAt = true := by decide +kernel
theorem p4aRootAll : treeBlock 0 64 p4aRootAt = true := p4aRootAll_0
theorem p4aNodeAll : treeBlock 0 0 p4aCheck = true := rfl
theorem p4aRoots : dagCheckRoots p4aMask p4aGoal none (dagKnownCloses p4aGoal p4aCuts) p4aWitnesses (dagRef 0 p4aStates p4aMoves p4aLinks 0) p4aStock 6 = true := p4aRootAll
theorem p4aKnown : Known p4aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b4aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4aLower : Lower p4aMask p4aStock p4aGoal 7 := by
  apply lowerDag _ _ _ _ p4aAutos _ _ _ p4aKnown _ p4aRoots p4aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p4aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p5bMask : Word := 0xffffffff00000000ffffffff00000000
abbrev p5bGoal : Word := targetWord &&& p5bMask
def p5bStock := projectDAGStock p5bMask sBase [0, 1, 2, 3, 4, 6]
def p5bFact : Bound := (p5bMask,p5bStock,8,p5bGoal)
def p5bWitnesses := unpackWitnesses p5bStock [17443, 279075, 545325, 805421, 1068086]
def p5bCuts : List Bound := [p5b6aFact]
def p5bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p5bData : Forest := fun _ => (0,0)
def p5bStates := dagTrace p5bMask p5bStock 7 p5bData
def p5bMoveCert : List (DagMoveRecord 256) := []
def p5bMoves := dagMoves p5bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5bAutos : DagMovesOK p5bMask p5bGoal 256 p5bMoves := dagMovesOfCheck (by decide +kernel)
def p5bSample : DagSample := (0,0)
def p5bTags : Nat → List DagSignals := fun _ => []
def p5bCheck := dagCheckNode p5bMask p5bGoal none (dagKnownCloses p5bGoal p5bCuts) 0 p5bStates p5bMoves p5bLinks p5bSample p5bTags
def p5bRootAt (token : Nat) : Bool :=
  let s := rootState p5bStock 7 token
  !dagAllowedRoot p5bWitnesses s.2.1 || dagLocal p5bMask p5bGoal none (dagKnownCloses p5bGoal p5bCuts) s ||
  dagRef 0 p5bStates p5bMoves p5bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5bRootAll_0 : treeBlock 0 64 p5bRootAt = true := by decide +kernel
theorem p5bRootAll : treeBlock 0 64 p5bRootAt = true := p5bRootAll_0
theorem p5bNodeAll : treeBlock 0 0 p5bCheck = true := rfl
theorem p5bRoots : dagCheckRoots p5bMask p5bGoal none (dagKnownCloses p5bGoal p5bCuts) p5bWitnesses (dagRef 0 p5bStates p5bMoves p5bLinks 0) p5bStock 7 = true := p5bRootAll
theorem p5bKnown : Known p5bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p5b6aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5bLower : Lower p5bMask p5bStock p5bGoal 8 := by
  apply lowerDag _ _ _ _ p5bAutos _ _ _ p5bKnown _ p5bRoots p5bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p5bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p1b3b5aMask : Word := 0xcc00cc0000000000cc00cc00
abbrev p1b3b5aGoal : Word := targetWord &&& p1b3b5aMask
def p1b3b5aStock := projectDAGStock p1b3b5aMask sBase [0, 2, 4, 6]
def p1b3b5aFact : Bound := (p1b3b5aMask,p1b3b5aStock,5,p1b3b5aGoal)
def p1b3b5aWitnesses := unpackWitnesses p1b3b5aStock [7183, 267791, 531486, 792139]
def p1b3b5aCuts : List Bound := []
def p1b3b5aLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p1b3b5aData : Forest := fun i => decodeNode 1 5 0x1e i
def p1b3b5aStates := dagTrace p1b3b5aMask p1b3b5aStock 4 p1b3b5aData
def p1b3b5aMoveCert : List (DagMoveRecord 256) := []
def p1b3b5aMoves := dagMoves p1b3b5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b3b5aAutos : DagMovesOK p1b3b5aMask p1b3b5aGoal 256 p1b3b5aMoves := dagMovesOfCheck (by decide +kernel)
def p1b3b5aSample : DagSample := (0xf168961b07838b65a0f0381e0b,6)
def p1b3b5aTags := dagTraceTags p1b3b5aMask 6 (dagTagBases p1b3b5aStock 0x934291 0x526add 6) 4 p1b3b5aData
def p1b3b5aCheck := dagCheckNode p1b3b5aMask p1b3b5aGoal none (dagKnownCloses p1b3b5aGoal p1b3b5aCuts) 1 p1b3b5aStates p1b3b5aMoves p1b3b5aLinks p1b3b5aSample p1b3b5aTags
def p1b3b5aRootAt (token : Nat) : Bool :=
  let s := rootState p1b3b5aStock 4 token
  !dagAllowedRoot p1b3b5aWitnesses s.2.1 || dagLocal p1b3b5aMask p1b3b5aGoal none (dagKnownCloses p1b3b5aGoal p1b3b5aCuts) s ||
  dagRef 1 p1b3b5aStates p1b3b5aMoves p1b3b5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b3b5aRootAll_0 : treeBlock 0 16 p1b3b5aRootAt = true := by decide +kernel
theorem p1b3b5aRootAll : treeBlock 0 16 p1b3b5aRootAt = true := p1b3b5aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b3b5aNodeAll_0 : treeBlock 0 1 p1b3b5aCheck = true := by decide +kernel
theorem p1b3b5aNodeAll : treeBlock 0 1 p1b3b5aCheck = true := p1b3b5aNodeAll_0
theorem p1b3b5aRoots : dagCheckRoots p1b3b5aMask p1b3b5aGoal none (dagKnownCloses p1b3b5aGoal p1b3b5aCuts) p1b3b5aWitnesses (dagRef 1 p1b3b5aStates p1b3b5aMoves p1b3b5aLinks 0) p1b3b5aStock 4 = true := p1b3b5aRootAll
theorem p1b3b5aKnown : Known p1b3b5aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b3b5aLower : Lower p1b3b5aMask p1b3b5aStock p1b3b5aGoal 5 := by
  apply lowerDag _ _ _ _ p1b3b5aAutos _ _ _ p1b3b5aKnown _ p1b3b5aRoots p1b3b5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p1b3bMask : Word := 0xcc00cc00cc00cc00cc00cc00cc00cc00
abbrev p1b3bGoal : Word := targetWord &&& p1b3bMask
def p1b3bStock := projectDAGStock p1b3bMask sBase [0, 2, 4, 5, 6]
def p1b3bFact : Bound := (p1b3bMask,p1b3bStock,6,p1b3bGoal)
def p1b3bWitnesses := unpackWitnesses p1b3bStock [7183, 267791, 531486, 792107, 1054283]
def p1b3bCuts : List Bound := [p1b3b5aFact]
def p1b3bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p1b3bData : Forest := fun _ => (0,0)
def p1b3bStates := dagTrace p1b3bMask p1b3bStock 5 p1b3bData
def p1b3bMoveCert : List (DagMoveRecord 256) := []
def p1b3bMoves := dagMoves p1b3bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b3bAutos : DagMovesOK p1b3bMask p1b3bGoal 256 p1b3bMoves := dagMovesOfCheck (by decide +kernel)
def p1b3bSample : DagSample := (0,0)
def p1b3bTags : Nat → List DagSignals := fun _ => []
def p1b3bCheck := dagCheckNode p1b3bMask p1b3bGoal none (dagKnownCloses p1b3bGoal p1b3bCuts) 0 p1b3bStates p1b3bMoves p1b3bLinks p1b3bSample p1b3bTags
def p1b3bRootAt (token : Nat) : Bool :=
  let s := rootState p1b3bStock 5 token
  !dagAllowedRoot p1b3bWitnesses s.2.1 || dagLocal p1b3bMask p1b3bGoal none (dagKnownCloses p1b3bGoal p1b3bCuts) s ||
  dagRef 0 p1b3bStates p1b3bMoves p1b3bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b3bRootAll_0 : treeBlock 0 32 p1b3bRootAt = true := by decide +kernel
theorem p1b3bRootAll : treeBlock 0 32 p1b3bRootAt = true := p1b3bRootAll_0
theorem p1b3bNodeAll : treeBlock 0 0 p1b3bCheck = true := rfl
theorem p1b3bRoots : dagCheckRoots p1b3bMask p1b3bGoal none (dagKnownCloses p1b3bGoal p1b3bCuts) p1b3bWitnesses (dagRef 0 p1b3bStates p1b3bMoves p1b3bLinks 0) p1b3bStock 5 = true := p1b3bRootAll
theorem p1b3bKnown : Known p1b3bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p1b3b5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b3bLower : Lower p1b3bMask p1b3bStock p1b3bGoal 6 := by
  apply lowerDag _ _ _ _ p1b3bAutos _ _ _ p1b3bKnown _ p1b3bRoots p1b3bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p1b3bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p1b5aMask : Word := 0xcccccccc00000000cccccccc
abbrev p1b5aGoal : Word := targetWord &&& p1b5aMask
def p1b5aStock := projectDAGStock p1b5aMask sBase [0, 2, 3, 4, 6]
def p1b5aFact : Bound := (p1b5aMask,p1b5aStock,6,p1b5aGoal)
def p1b5aWitnesses := unpackWitnesses p1b5aStock [7183, 267791, 527887, 789526, 1054283]
def p1b5aCuts : List Bound := [p0b1b5aFact]
def p1b5aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p1b5aData : Forest := fun _ => (0,0)
def p1b5aStates := dagTrace p1b5aMask p1b5aStock 5 p1b5aData
def p1b5aMoveCert : List (DagMoveRecord 256) := []
def p1b5aMoves := dagMoves p1b5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b5aAutos : DagMovesOK p1b5aMask p1b5aGoal 256 p1b5aMoves := dagMovesOfCheck (by decide +kernel)
def p1b5aSample : DagSample := (0,0)
def p1b5aTags : Nat → List DagSignals := fun _ => []
def p1b5aCheck := dagCheckNode p1b5aMask p1b5aGoal none (dagKnownCloses p1b5aGoal p1b5aCuts) 0 p1b5aStates p1b5aMoves p1b5aLinks p1b5aSample p1b5aTags
def p1b5aRootAt (token : Nat) : Bool :=
  let s := rootState p1b5aStock 5 token
  !dagAllowedRoot p1b5aWitnesses s.2.1 || dagLocal p1b5aMask p1b5aGoal none (dagKnownCloses p1b5aGoal p1b5aCuts) s ||
  dagRef 0 p1b5aStates p1b5aMoves p1b5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b5aRootAll_0 : treeBlock 0 32 p1b5aRootAt = true := by decide +kernel
theorem p1b5aRootAll : treeBlock 0 32 p1b5aRootAt = true := p1b5aRootAll_0
theorem p1b5aNodeAll : treeBlock 0 0 p1b5aCheck = true := rfl
theorem p1b5aRoots : dagCheckRoots p1b5aMask p1b5aGoal none (dagKnownCloses p1b5aGoal p1b5aCuts) p1b5aWitnesses (dagRef 0 p1b5aStates p1b5aMoves p1b5aLinks 0) p1b5aStock 5 = true := p1b5aRootAll
theorem p1b5aKnown : Known p1b5aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1b5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b5aLower : Lower p1b5aMask p1b5aStock p1b5aGoal 6 := by
  apply lowerDag _ _ _ _ p1b5aAutos _ _ _ p1b5aKnown _ p1b5aRoots p1b5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p1b5aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def prootMask : Word := 0xffffffffffffffffffffffffffffffff
abbrev prootGoal : Word := targetWord &&& prootMask
def prootStock := projectDAGStock prootMask sBase [0, 1, 2, 3, 4, 5, 6]
def prootFact : Bound := (prootMask,prootStock,12,prootGoal)
def prootWitnesses := unpackWitnesses prootStock [6157, 272406, 528909, 789005, 1051670, 1312291, 1578571]
def prootCuts : List Bound := [p0bFact, p6aFact, p3bFact, p6bFact, p4bFact, p5aFact, p3b5aFact, p2aFact, p1bFact, p4aFact, p2a4bFact, p5b6aFact, p2b6aFact, p5bFact, p1b3bFact, p1b5aFact, p2b5b6aFact, p3b4bFact, p3b5b6aFact]
def prootLinks : DagLinks := dagLookupLinks 0x37006e00dc01b8037006e00dc01b8037006e00dc01b8037006e00dc01b8037006e00dc01b8037006e00dc01b8037006e00dc01b8037006e00dc01b8037006e00dc01b8037006e00dc01b8037006e00dc01b8037006e00dc01b8037006e00dc01b8037006e00dc01b8037006e00dc01b8037006e00dc01b8037006e00dc01b7876f06de0dbc1b7076e06da1db41b6836d06da0db41b6836d06d81dac3b507671ece0d983b2876506c62d8c1b1836306c60d8c1b1836306c60d8c1b183620ec40d881b1036206c40d881b1036206c40d843b0836106c20d841b0836106c20d841b0076006be1d7c1af835f06be0d7c1af835f06be0d7c1af835f06be0d7c1af835f06be0d7c1af835f06be0d7c1af835f06be0d7c1af835f06be0d7c1af075e06bc0d743ae835d06ba0d741ae835d06ba0d741ae835d06b81d6c3ad835b06b60d6c1ad835b06b60d6c1ad835b06b60d6c1ad835b06b60d6c1ad835b06b60d6c1ad835b06b60d683ad035a06b40d681ad035a06b40d643ab8b5706ac1d581ab035606aa1d541aa835506aa0d541aa835506a81d501aa035406a80d501aa035406a80d501aa03530ea60d4c1a9835306a60d4c1a9835306a60d4c1a9835306a60d4c1a9075206a02d401a7874f069e0d3c1a7834f069e0d3c1a7834f069e0d3c1a7834e0e9c0d343a6834d06981d2c3a5834a0e940d281a29745068a0d103a187420e821d041a0073c26742ce4398a32e1e525c9c5928b221e3c4c64b88a30e1e106c0cb7e9af735e64bc07749ee61dc82b7cb6f06dc15b42b6436c06d615ac0b4c76792c935901b0115d96b535643ac055612ab0d4e4a7d14c9a9145147a0153d1a771ce839b8d3496661cc8298472f0e5a24aa593cd251646247e78e4d1b8a360c5a98ac51582262c3e787c10d92191432086410a9215042a084c50906120420283850702073c0c180890101fe23f637e82fd01fa03ea57d40f815ec23d61794cf205e023be177c0ef81de0bb827646ec05d32b9e47382e2a5c3137c56f04dc8db5236436a14d28da50336a65c8ca0d94031696282c48587130a2600ac0017842e085994af215642a2551589f1d335a4cd480c8e11191a1cb42887f30f261ccc361c6630c25161228da49448378f681a262cbc4888710086e093c0188001 0xd530e36663cd4b0e37093cdbb1236cc3cdbbd136cc38d718836a010da0d036892cd6988366620d9a4d36403cd880f36001cd780935c93cd681035093cd630f358c38d598cb5693cd530e352c38d424f354f44d53d1352c38d4b0e350028d424f34e93cd331234ac3cd33d134ac38d224b346632d118834693cd124f342010d00d0340620cab126eec38ab2525dc92ccdb0e1da314bb24b310c39bab0e26c93795a4ce3892d75a4b33e337cf0caf3f250cd3d11d4620cf494332f44ba30e33a93e8d9882e692c741882e492c739882aa33dce0cc5cc314ca18f6e2620aa0cf25431ac9b0f6e0c38a9a4f5c892ccd80db0ec39b7b0e26a93794a4ce3492d71a4b334037cc80af30649a918f5c4620c918f70c620a88cf67a3319e0c95c2314c8a4c70a92ccb98f6a063170188331250cbb0e30892c8c988278332cb0c532b250c1b0e32092cae1936446256f98832b250c9bd13166296f18830492cca0cd5ba314c9bd1322c41c0b0e31e92cad1906426256e188324c3dc8b0e1b6314c60c75b4314c849431ec386c98831c032c6806b18658c5bd1300620c498a5ae6206b0c51aa3146a18831401ac4bd12fe620a78cfb11250c1b12a509316924b311250c3bd125e93568a4b2fa33ebd0c9b04948c3bd130ac42c0b0fa5c93593a4c5a092cbf0cfaf2326c324f70a92cc218f69a63167988307250c130f702c38c018a59c620be00cafe629669882f001abf30e198620bebd12f893e93189596620bd98f2f4f44bcb0e2f0932559882eef45babd12b2943a624fe2c92d64a4b2dc343b30caeef250b9b0f6e0c38a5a4f59092cbb00aaeaf44b7b0e2769338aa4b58e92cb40ccec4327ba00aee6f44b924b29463db898a674625631882d8041b830e6dec38aba4de929338a24b58a92cb58cded2333b28caec2327b74942da93db624c6d692cb518f588620b4b0e29093d61a4b2d0f446124b2ce02ab34942cac38b224f2c6932899882c001ab13d12c2c388924b2c032aaf8102bc949ae24f6b292cad98f6b0620aea4f6b4931aba4b2bd250aeb0e222314ae4942b6c3dad30e220314acc942b093daba4b28e631879882ad250a9313698c388724b244632a19882ad250a9bd1296c3886a4b28c636aaa4d69492caa18d218620a9bd12a0c41a4b0e21692ca298da42632a11882a5250a8b0f6a0c38a6a4b214620a08c529e628a70ca29ac4ca6494296f44a530f692c38a3a5061292c9d18ca80620a400f68e92c9f8c528cf44a2b0e288932928c6610314a1c94284c38a0a5068092c9f9905d86209f00ca76c3883a4b2726369c18827ac489e0d2276f448324b27463e9b98827492c82988272f449c3d126e92c9b494268c4a9b49426af449930fa60c3897a4b2466258218826293c9abd1266c3e9724b2486269a494266c3896988206314993d1262c3e96188260f4497bd125cc3896a4fa58932811882572509430e20292c91192a4062095c94252f4491a4d60092c9518d252f4493b0e2489367fa4b24263e8f9881fc6209449424ec387ea4b24c0329298d248c3891bd123c31491494242c387e1881f66209049423ec388f18a5946208e80ca392508b30e21c94a80a4ca1a9488e494234f448ab0e20e93e8224da009327b8cf9e63368d80a6186488298c234f448a30e21693e7fa4c9e43368c99221463c881931f86248c00a1fc6307d9891de0348b80a2049347ea4c1560248b49422af448a30e21e94284a4fa0c9327c0cf9ec3328980a6240258898f6206318798821d25086bd1218c3d85b0e21494184a4b20a6328418a9f86267618820ef448324b20a63e7d989a08f4481a4fa0462080c94200f447fb0e1fc9327ea4b1f863e7d98c9946207d0075f26487c24b1eef447b24b1eac487a18c1e6f447930e1e293c7824c9de632773d15d6f4471250dbe93f6924b59292c5f8d0d6432b774941d0c3d7230e1bc93d6424b17233d7680a9d801275bd11c6c386ba4cda292d63a4b16a333588cad503277500add2013743d11ce92c6e98f5cc6296a98958c6205e8105ca0297230e5c6c387024ddb89336824b58a92c5e0cdd6032b714941c293d7024b1b6631679881bf2506f3d11bac3d6e30e1b69416b24c99c92c6d1935aa6326c98817003d6c0075aef446b24f99a92c6a98f9a86205500a5a601d694941a2f446830e19e9426724f99a932548ca54e3256600f99603265004992f446430e58ec386324cd8a92c5d0cdd6e3335a0c9d880376180cd8402760804d8000f5fc9417c93d5ea4c57892c5d98f5746205cbd117093d5ba4b16c02a5abd116892c5980a96525058bd1160c3857a4f95c93d56a4f15893255a4b1546325498814c01a543d114e92c530ca94a040523d1542f444c250d2893f42a4b4f492c38190cd463f2918ac8a6271b9884406205249413cc3d4d30e12693d3ca4b0d263d2f18cca262b1b18843e6205180a94401e50bd1132c3845a4cd0892d3c24b0ba6332818ac886271a98843c6205000ad3e01f4f3d113a92c4918f538629449895066213b9880d033d4d8ca4ac325278c7c8631b1a0c543a3144d30e532c384b24dd229334124b4ec92c3718dcce6332718ac84627199884386204c49412e93d4b24b1206314098812a33d330cc4b8327190c54363144a494126f444930f522c38482505149324024b11e64d4498c91c620360d04b6333248cad1a31f460c7474319188c543431445bd111493e3fa4b11263e441880ca33f240cac82325438c7d0c31d1c8c64603150c8c510b250423d1106c3f4130e1029424024f8fe9323218fcb46332398a480625179884306203f00f8fa0323e0078f601a3d3d10f2c393c30e0ee9333b24b0d66373198ccb26271718842e6203a80dce803339809ce401f38806ce125037a4f4dc92c3698f4d8631359880c4331168c50d525034bd10d0c3d33b0e0cc94132a4ccc892d31a4b0c46412c18cc8c62b1f989c58621159880ac332308cacc032a1d0c98be3142f3d14baf442e250cb693f2d24b4b292c2c18fc7c627151880ae33f2b0cf8aa32a2a0c9c72326298c50a525028bd14a0f4427b0fc9cc3826a4fc9893e25a4c89492c2498fc906332398808c33f1e8c6c7831a1d8c645231422c94088f4421b0fc84c3820a4c88092c1f98fc7c6331e98ac7862a1d98a4506211398807433e1c8cc8703141bc9406cf451abd1068c3f19b0e06494318a4fc6093317a4b45c92c1699085863f1598f8546321498a8506271398984c0431280f8480321180ac4402a10809840f440fb0e43cc380ea4cc3892c0d98dc346330c989c306210b98802c0370a80cc2802709807c2401b08bd1020c3907b0e01c93306a4b0186370598cc1462704988410620038cdc0c333028c9c0831f018c6c04315008c500007f 15 5 13 9 0 6
def prootData : Forest := fun i => decodeNode 9 22 0x1279687a25958716500858d2596049a52c0794201e5000392201247d2791402044d870f249e3c1e88c861c319278b749e2d1e88ae61c2b9258ae49e2ad278aa0082a4c40a69282864a0a049f2806629d01b26c06e9a015a6a4a09661c2586289692825066a937a224987a9161c2464a08f61c23c0648f00d23ccb08e7a2234034897a221e4a0857a220d27a82496208c7a8292820587a8161c204c5281314a018707f7a21f927c7e31e1f5e887c61c1f12647c9281e80547a7a21e4056797a21e1258783149e18727761c1de4a07649e9d9262764961d8c7a7661c1d5e88740151d24a07361c1cd278734991cde887261c1c8654720201ca4a06e61c1ba4a06d61e9b58706d9281b127a6c4961b24a06a49a9a4c68697a21a24a06761e99d87067314198650666261964a0647a219187a6461c19007a6449618de886161c18526461928181870604a098125860320980064606241746905d7a2169258577a2159e88544961524a0517a213e4a04d61c135e884c61f131e884b7a21218704849f12126448928114c68447a210e4a04161c1040644131a1018703d7a20f24a03b61c0ee4a03961c0e4c52390190e64a0360148d9e88343240cc050320140c64a02f7a20bd8702f0148bc04a2f31e8b8c622e3100ba4a02c7a20b187a2c61c0b12822c4960b0c542c7a20ad2582b31f0ade882a49f0a8c402a9280a1e882861c0a1264284960a0c7c283190a003a2832409d258267a209525825624090c60247a208d8702349e08d2642331908e4a020015080024207a207c0561f00987de881e496078c521e0148798721d61c0764a01c49e8712581c92806de881b61e86d8701b4a086cc9a1b31006c03a1b7a206927c1a31f068c401a00e86a4a0197a2065870194a106527c1949906407c19019064024197a20618721861c0612661849606006e1801986004e1800986001e1892805d27a1749885d2581731e85cc40177a205927a16496058054167a2055258150150564a0147a20518701449f05127a1449e05126414496050c6414310051e881349604c6541302004e4a01101504403c117a20400561000f841e880f49603cc520f19483d8720e61c03a4a00d49e8352580d19e8364a00c7a203187a0c61c0312820c326830c400c18f83063a0c7a202d27c0b31f02cc400b18f82c63a0b928029e880a61f8298700a4a102927c0a49902807c0a01902803c0a00d029e880961c825870094998252580901b8240660901382403e0900d8264a00849e8212580831e820c62083100224a0077a201d87a0761c01d2820749981d25a0749601cc820719581c6540718a01de8a067a20192860649f81925a06496018c7e0619f81867c0619501864e0618a01a4a0057a2815e880561f8158700549f81527c054990152580531f814c660531001467e05928011e880461f811870044990112580431f810c6604315810c540431481067c041990106280492800de8a037a200d87e0361c00d2860349f80d2660349680d2580332100cc7e0331f00cc640331500cc4e0331300c0860301f00c0640301580c0540301300de880261c809870024998092580231b808c6602313808c420231000806e0201980804e0200f808036027a20058720161c00526601496004c6e01319804c4e01310804c400119b8046660119380463e0118d80462a0118a0040fe00 i
def prootStates := dagTrace prootMask prootStock 11 prootData
def prootMoveCert : List (DagMoveRecord 256) := []
def prootMoves := dagMoves prootMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootAutos : DagMovesOK prootMask prootGoal 256 prootMoves := dagMovesOfCheck (by decide +kernel)
def prootSample : DagSample := (0x1a452d9247a750786c1a072d94446073991c2e110780c9e4e1d82cb251269d4660b399c43c3c399d46e250b068da290f0286c3c3f1e01a150e86c5a2c25928ce7506864b6531b0c8f2782b94c1e073b1986631269a4fc7a33994fa751c9a49643259247c2e1984c7c3c0782cc6432d86cce660b0509a493c9a4c6613b1c89e472e9702c061c8c4e6532c864763a,63)
def prootTags := dagTraceTags prootMask 63 (dagTagBases prootStock 0x1ca5a8235afe15f908017aca67f289c49a46e9e7e54328af50329f74865b4c475649c550631461c06dc8514dc8b786affefb46736fae74e 0x8a5a9235af61df988c4daca66f3a9c6b2cdfba1ed672abffc7c8df6a6fb4cd771c97fdaef1673c15fcfdc6decffceaffffb47f76faf76f 63) 11 prootData
def prootCheck := dagCheckNode prootMask prootGoal none (dagKnownCloses prootGoal prootCuts) 441 prootStates prootMoves prootLinks prootSample prootTags
def prootRootAt (token : Nat) : Bool :=
  let s := rootState prootStock 11 token
  !dagAllowedRoot prootWitnesses s.2.1 || dagLocal prootMask prootGoal none (dagKnownCloses prootGoal prootCuts) s ||
  dagRef 441 prootStates prootMoves prootLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_0 : treeBlock 0 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_64 : treeBlock 64 64 prootRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m1_0 : treeBlock 0 128 prootRootAt = true := @treeBlock_merge 0 64 64 prootRootAt prootRootAll_0 prootRootAll_64
theorem prootRootAll : treeBlock 0 128 prootRootAt = true := prootRootAll_m1_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_0 : treeBlock 0 16 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_16 : treeBlock 16 16 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_32 : treeBlock 32 16 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_48 : treeBlock 48 16 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_64 : treeBlock 64 16 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_80 : treeBlock 80 16 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_96 : treeBlock 96 16 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_112 : treeBlock 112 16 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_128 : treeBlock 128 16 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_144 : treeBlock 144 16 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_160 : treeBlock 160 16 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_176 : treeBlock 176 16 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_192 : treeBlock 192 16 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_208 : treeBlock 208 16 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_224 : treeBlock 224 16 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_240 : treeBlock 240 16 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_256 : treeBlock 256 16 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_272 : treeBlock 272 16 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_288 : treeBlock 288 16 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_304 : treeBlock 304 16 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_320 : treeBlock 320 16 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_336 : treeBlock 336 16 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_352 : treeBlock 352 16 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_368 : treeBlock 368 16 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_384 : treeBlock 384 16 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_400 : treeBlock 400 16 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_416 : treeBlock 416 16 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_432 : treeBlock 432 9 prootCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_0 : treeBlock 0 32 prootCheck = true := @treeBlock_merge 0 16 16 prootCheck prootNodeAll_0 prootNodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_32 : treeBlock 32 32 prootCheck = true := @treeBlock_merge 32 16 16 prootCheck prootNodeAll_32 prootNodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_64 : treeBlock 64 32 prootCheck = true := @treeBlock_merge 64 16 16 prootCheck prootNodeAll_64 prootNodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_96 : treeBlock 96 32 prootCheck = true := @treeBlock_merge 96 16 16 prootCheck prootNodeAll_96 prootNodeAll_112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_128 : treeBlock 128 32 prootCheck = true := @treeBlock_merge 128 16 16 prootCheck prootNodeAll_128 prootNodeAll_144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_160 : treeBlock 160 32 prootCheck = true := @treeBlock_merge 160 16 16 prootCheck prootNodeAll_160 prootNodeAll_176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_192 : treeBlock 192 32 prootCheck = true := @treeBlock_merge 192 16 16 prootCheck prootNodeAll_192 prootNodeAll_208
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_224 : treeBlock 224 32 prootCheck = true := @treeBlock_merge 224 16 16 prootCheck prootNodeAll_224 prootNodeAll_240
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_256 : treeBlock 256 32 prootCheck = true := @treeBlock_merge 256 16 16 prootCheck prootNodeAll_256 prootNodeAll_272
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_288 : treeBlock 288 32 prootCheck = true := @treeBlock_merge 288 16 16 prootCheck prootNodeAll_288 prootNodeAll_304
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_320 : treeBlock 320 32 prootCheck = true := @treeBlock_merge 320 16 16 prootCheck prootNodeAll_320 prootNodeAll_336
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_352 : treeBlock 352 32 prootCheck = true := @treeBlock_merge 352 16 16 prootCheck prootNodeAll_352 prootNodeAll_368
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_384 : treeBlock 384 32 prootCheck = true := @treeBlock_merge 384 16 16 prootCheck prootNodeAll_384 prootNodeAll_400
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m1_416 : treeBlock 416 25 prootCheck = true := @treeBlock_merge 416 16 9 prootCheck prootNodeAll_416 prootNodeAll_432
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_0 : treeBlock 0 64 prootCheck = true := @treeBlock_merge 0 32 32 prootCheck prootNodeAll_m1_0 prootNodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_64 : treeBlock 64 64 prootCheck = true := @treeBlock_merge 64 32 32 prootCheck prootNodeAll_m1_64 prootNodeAll_m1_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_128 : treeBlock 128 64 prootCheck = true := @treeBlock_merge 128 32 32 prootCheck prootNodeAll_m1_128 prootNodeAll_m1_160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_192 : treeBlock 192 64 prootCheck = true := @treeBlock_merge 192 32 32 prootCheck prootNodeAll_m1_192 prootNodeAll_m1_224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_256 : treeBlock 256 64 prootCheck = true := @treeBlock_merge 256 32 32 prootCheck prootNodeAll_m1_256 prootNodeAll_m1_288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_320 : treeBlock 320 64 prootCheck = true := @treeBlock_merge 320 32 32 prootCheck prootNodeAll_m1_320 prootNodeAll_m1_352
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_384 : treeBlock 384 57 prootCheck = true := @treeBlock_merge 384 32 25 prootCheck prootNodeAll_m1_384 prootNodeAll_m1_416
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m3_0 : treeBlock 0 128 prootCheck = true := @treeBlock_merge 0 64 64 prootCheck prootNodeAll_m2_0 prootNodeAll_m2_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m3_128 : treeBlock 128 128 prootCheck = true := @treeBlock_merge 128 64 64 prootCheck prootNodeAll_m2_128 prootNodeAll_m2_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m3_256 : treeBlock 256 128 prootCheck = true := @treeBlock_merge 256 64 64 prootCheck prootNodeAll_m2_256 prootNodeAll_m2_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m4_0 : treeBlock 0 256 prootCheck = true := @treeBlock_merge 0 128 128 prootCheck prootNodeAll_m3_0 prootNodeAll_m3_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m4_256 : treeBlock 256 185 prootCheck = true := @treeBlock_merge 256 128 57 prootCheck prootNodeAll_m3_256 prootNodeAll_m2_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m5_0 : treeBlock 0 441 prootCheck = true := @treeBlock_merge 0 256 185 prootCheck prootNodeAll_m4_0 prootNodeAll_m4_256
theorem prootNodeAll : treeBlock 0 441 prootCheck = true := prootNodeAll_m5_0
theorem prootRoots : dagCheckRoots prootMask prootGoal none (dagKnownCloses prootGoal prootCuts) prootWitnesses (dagRef 441 prootStates prootMoves prootLinks 0) prootStock 11 = true := prootRootAll
theorem prootKnown : Known prootCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p3b5b6aLower) p3b4bLower) p2b5b6aLower) p1b5aLower) p1b3bLower) p5bLower) p2b6aLower) p5b6aLower) p2a4bLower) p4aLower) p1bLower) p2aLower) p3b5aLower) p5aLower) p4bLower) p6bLower) p3bLower) p6aLower) p0bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootLower : Lower prootMask prootStock prootGoal 12 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

open PEqualNP.CircuitLowerBounds

def exampleCircuit : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [0, 3]⟩, ⟨.and, [8, 4]⟩, ⟨.or, [7, 9]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [10, 12]⟩, ⟨.and, [1, 4]⟩, ⟨.or, [8, 14]⟩, ⟨.and, [15, 2]⟩, ⟨.or, [13, 16]⟩, ⟨.not, [17]⟩], 18⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exactLower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28201138243065268827548685910535004159 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 12 ≤ t := by
  let raw : List (BitVec 128) := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000]
  let target : BitVec 128 := 0x15375777153f57ff153757771f3f5fff
  have lower : Lower (fullMask 128) (raw.map BitVec.toNat) target.toNat 12 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) prootLower
  exact hcsLower (n := 7) raw target 12 _ (by decide +kernel) (by decide +kernel) lower t h

end PEqualNP.Outside.V_meta_95756__k12

open PEqualNP.Outside.V_meta_95756__k12 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_95756__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28201138243065268827548685910535004159 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (28201138243065268827548685910535004159 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t :=
  ⟨⟨exampleCircuit, by simp [exampleCircuit, PEqualNP.MetaComplexity.FanInTwo],
    by decide +kernel, by decide +kernel⟩, exactLower⟩
