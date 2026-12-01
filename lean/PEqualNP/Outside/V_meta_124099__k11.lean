import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.V_meta_124099__k11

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


def sBase : List Word := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820]
def targetWord : Word := 0x22a693c2

def p5_3Mask : Word := 0x3003
abbrev p5_3Goal : Word := targetWord &&& p5_3Mask
def p5_3Stock := projectDAGStock p5_3Mask sBase [0, 2, 6, 7]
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
def p5_3Sample : DagSample := (0x68300001,2)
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

def p7_3Mask : Word := 0x30c3
abbrev p7_3Goal : Word := targetWord &&& p7_3Mask
def p7_3Stock := projectDAGStock p7_3Mask sBase [0, 1, 2, 6, 7]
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
def p7_3Sample : DagSample := (0x68041a0c000040006,4)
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

def p9_3Mask : Word := 0xc0003
abbrev p9_3Goal : Word := targetWord &&& p9_3Mask
def p9_3Stock := projectDAGStock p9_3Mask sBase [0, 3, 6, 7]
def p9_3Fact : Bound := (p9_3Mask,p9_3Stock,3,p9_3Goal)
def p9_3Witnesses := unpackWitnesses p9_3Stock []
def p9_3Cuts : List Bound := []
def p9_3Links : DagLinks := dagLookupLinks 0x20820804 0x74a4b05 6 3 4 3 0 4
def p9_3Data : Forest := fun i => decodeNode 1 5 0xa498a i
def p9_3States := dagTrace p9_3Mask p9_3Stock 2 p9_3Data
def p9_3MoveCert : List (DagMoveRecord 256) := []
def p9_3Moves := dagMoves p9_3MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_3Autos : DagMovesOK p9_3Mask p9_3Goal 256 p9_3Moves := dagMovesOfCheck (by decide +kernel)
def p9_3Sample : DagSample := (0x98480001,2)
def p9_3Tags := dagTraceTags p9_3Mask 2 (dagTagBases p9_3Stock 0x69 0x99 2) 2 p9_3Data
def p9_3Check := dagCheckNode p9_3Mask p9_3Goal none (dagKnownCloses p9_3Goal p9_3Cuts) 4 p9_3States p9_3Moves p9_3Links p9_3Sample p9_3Tags
def p9_3RootAt (token : Nat) : Bool :=
  let s := rootState p9_3Stock 2 token
  !dagAllowedRoot p9_3Witnesses s.2.1 || dagLocal p9_3Mask p9_3Goal none (dagKnownCloses p9_3Goal p9_3Cuts) s ||
  dagRef 4 p9_3States p9_3Moves p9_3Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_3RootAll_0 : treeBlock 0 16 p9_3RootAt = true := by decide +kernel
theorem p9_3RootAll : treeBlock 0 16 p9_3RootAt = true := p9_3RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_3NodeAll_0 : treeBlock 0 4 p9_3Check = true := by decide +kernel
theorem p9_3NodeAll : treeBlock 0 4 p9_3Check = true := p9_3NodeAll_0
theorem p9_3Roots : dagCheckRoots p9_3Mask p9_3Goal none (dagKnownCloses p9_3Goal p9_3Cuts) p9_3Witnesses (dagRef 4 p9_3States p9_3Moves p9_3Links 0) p9_3Stock 2 = true := p9_3RootAll
theorem p9_3Known : Known p9_3Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_3Lower : Lower p9_3Mask p9_3Stock p9_3Goal 3 := by
  apply lowerDag _ _ _ _ p9_3Autos _ _ _ p9_3Known _ p9_3Roots p9_3NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p13_3Mask : Word := 0xc3003
abbrev p13_3Goal : Word := targetWord &&& p13_3Mask
def p13_3Stock := projectDAGStock p13_3Mask sBase [0, 2, 3, 6, 7]
def p13_3Fact : Bound := (p13_3Mask,p13_3Stock,4,p13_3Goal)
def p13_3Witnesses := unpackWitnesses p13_3Stock []
def p13_3Cuts : List Bound := [p5_3Fact, p9_3Fact]
def p13_3Links : DagLinks := dagLookupLinks 0xccc3 0x165889 4 2 5 2 0 3
def p13_3Data : Forest := fun i => decodeNode 1 6 0x32892 i
def p13_3States := dagTrace p13_3Mask p13_3Stock 3 p13_3Data
def p13_3MoveCert : List (DagMoveRecord 256) := []
def p13_3Moves := dagMoves p13_3MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_3Autos : DagMovesOK p13_3Mask p13_3Goal 256 p13_3Moves := dagMovesOfCheck (by decide +kernel)
def p13_3Sample : DagSample := (0x6830000106804000c,4)
def p13_3Tags := dagTraceTags p13_3Mask 4 (dagTagBases p13_3Stock 0x69096 0xa50a5 4) 3 p13_3Data
def p13_3Check := dagCheckNode p13_3Mask p13_3Goal none (dagKnownCloses p13_3Goal p13_3Cuts) 3 p13_3States p13_3Moves p13_3Links p13_3Sample p13_3Tags
def p13_3RootAt (token : Nat) : Bool :=
  let s := rootState p13_3Stock 3 token
  !dagAllowedRoot p13_3Witnesses s.2.1 || dagLocal p13_3Mask p13_3Goal none (dagKnownCloses p13_3Goal p13_3Cuts) s ||
  dagRef 3 p13_3States p13_3Moves p13_3Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_3RootAll_0 : treeBlock 0 32 p13_3RootAt = true := by decide +kernel
theorem p13_3RootAll : treeBlock 0 32 p13_3RootAt = true := p13_3RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_3NodeAll_0 : treeBlock 0 3 p13_3Check = true := by decide +kernel
theorem p13_3NodeAll : treeBlock 0 3 p13_3Check = true := p13_3NodeAll_0
theorem p13_3Roots : dagCheckRoots p13_3Mask p13_3Goal none (dagKnownCloses p13_3Goal p13_3Cuts) p13_3Witnesses (dagRef 3 p13_3States p13_3Moves p13_3Links 0) p13_3Stock 3 = true := p13_3RootAll
theorem p13_3Known : Known p13_3Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p9_3Lower) p5_3Lower)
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
    rcases h with rfl | rfl <;> decide +kernel

def p11_3Mask : Word := 0xc00c3
abbrev p11_3Goal : Word := targetWord &&& p11_3Mask
def p11_3Stock := projectDAGStock p11_3Mask sBase [0, 1, 3, 6, 7]
def p11_3Fact : Bound := (p11_3Mask,p11_3Stock,4,p11_3Goal)
def p11_3Witnesses := unpackWitnesses p11_3Stock []
def p11_3Cuts : List Bound := [p9_3Fact]
def p11_3Links : DagLinks := dagLookupLinks 0x882 0x1a8d 4 2 5 2 0 3
def p11_3Data : Forest := fun i => decodeNode 1 6 0xa9a i
def p11_3States := dagTrace p11_3Mask p11_3Stock 3 p11_3Data
def p11_3MoveCert : List (DagMoveRecord 256) := []
def p11_3Moves := dagMoves p11_3MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_3Autos : DagMovesOK p11_3Mask p11_3Goal 256 p11_3Moves := dagMovesOfCheck (by decide +kernel)
def p11_3Sample : DagSample := (0x98042612000040006,4)
def p11_3Tags := dagTraceTags p11_3Mask 4 (dagTagBases p11_3Stock 0xa541a 0xc3c03 4) 3 p11_3Data
def p11_3Check := dagCheckNode p11_3Mask p11_3Goal none (dagKnownCloses p11_3Goal p11_3Cuts) 2 p11_3States p11_3Moves p11_3Links p11_3Sample p11_3Tags
def p11_3RootAt (token : Nat) : Bool :=
  let s := rootState p11_3Stock 3 token
  !dagAllowedRoot p11_3Witnesses s.2.1 || dagLocal p11_3Mask p11_3Goal none (dagKnownCloses p11_3Goal p11_3Cuts) s ||
  dagRef 2 p11_3States p11_3Moves p11_3Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_3RootAll_0 : treeBlock 0 32 p11_3RootAt = true := by decide +kernel
theorem p11_3RootAll : treeBlock 0 32 p11_3RootAt = true := p11_3RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_3NodeAll_0 : treeBlock 0 2 p11_3Check = true := by decide +kernel
theorem p11_3NodeAll : treeBlock 0 2 p11_3Check = true := p11_3NodeAll_0
theorem p11_3Roots : dagCheckRoots p11_3Mask p11_3Goal none (dagKnownCloses p11_3Goal p11_3Cuts) p11_3Witnesses (dagRef 2 p11_3States p11_3Moves p11_3Links 0) p11_3Stock 3 = true := p11_3RootAll
theorem p11_3Known : Known p11_3Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p9_3Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_3Lower : Lower p11_3Mask p11_3Stock p11_3Goal 4 := by
  apply lowerDag _ _ _ _ p11_3Autos _ _ _ p11_3Known _ p11_3Roots p11_3NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p11_3Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p15_3Mask : Word := 0xc30c3
abbrev p15_3Goal : Word := targetWord &&& p15_3Mask
def p15_3Stock := projectDAGStock p15_3Mask sBase [0, 1, 2, 3, 6, 7]
def p15_3Fact : Bound := (p15_3Mask,p15_3Stock,5,p15_3Goal)
def p15_3Witnesses := unpackWitnesses p15_3Stock []
def p15_3Cuts : List Bound := [p7_3Fact, p13_3Fact, p11_3Fact]
def p15_3Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p15_3Data : Forest := fun _ => (0,0)
def p15_3States := dagTrace p15_3Mask p15_3Stock 4 p15_3Data
def p15_3MoveCert : List (DagMoveRecord 256) := []
def p15_3Moves := dagMoves p15_3MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_3Autos : DagMovesOK p15_3Mask p15_3Goal 256 p15_3Moves := dagMovesOfCheck (by decide +kernel)
def p15_3Sample : DagSample := (0,0)
def p15_3Tags : Nat → List DagSignals := fun _ => []
def p15_3Check := dagCheckNode p15_3Mask p15_3Goal none (dagKnownCloses p15_3Goal p15_3Cuts) 0 p15_3States p15_3Moves p15_3Links p15_3Sample p15_3Tags
def p15_3RootAt (token : Nat) : Bool :=
  let s := rootState p15_3Stock 4 token
  !dagAllowedRoot p15_3Witnesses s.2.1 || dagLocal p15_3Mask p15_3Goal none (dagKnownCloses p15_3Goal p15_3Cuts) s ||
  dagRef 0 p15_3States p15_3Moves p15_3Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_3RootAll_0 : treeBlock 0 64 p15_3RootAt = true := by decide +kernel
theorem p15_3RootAll : treeBlock 0 64 p15_3RootAt = true := p15_3RootAll_0
theorem p15_3NodeAll : treeBlock 0 0 p15_3Check = true := rfl
theorem p15_3Roots : dagCheckRoots p15_3Mask p15_3Goal none (dagKnownCloses p15_3Goal p15_3Cuts) p15_3Witnesses (dagRef 0 p15_3States p15_3Moves p15_3Links 0) p15_3Stock 4 = true := p15_3RootAll
theorem p15_3Known : Known p15_3Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p11_3Lower) p13_3Lower) p7_3Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_3Lower : Lower p15_3Mask p15_3Stock p15_3Goal 5 := by
  apply lowerDag _ _ _ _ p15_3Autos _ _ _ p15_3Known _ p15_3Roots p15_3NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p15_3Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel

def p6_34Mask : Word := 0x22880
abbrev p6_34Goal : Word := targetWord &&& p6_34Mask
def p6_34Stock := projectDAGStock p6_34Mask sBase [1, 2, 7, 11]
def p6_34Fact : Bound := (p6_34Mask,p6_34Stock,3,p6_34Goal)
def p6_34Witnesses := unpackWitnesses p6_34Stock []
def p6_34Cuts : List Bound := []
def p6_34Links : DagLinks := dagLookupLinks 0x20820804 0x74a4b05 6 3 4 3 0 4
def p6_34Data : Forest := fun i => decodeNode 1 5 0xa498a i
def p6_34States := dagTrace p6_34Mask p6_34Stock 2 p6_34Data
def p6_34MoveCert : List (DagMoveRecord 256) := []
def p6_34Moves := dagMoves p6_34MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6_34Autos : DagMovesOK p6_34Mask p6_34Goal 256 p6_34Moves := dagMovesOfCheck (by decide +kernel)
def p6_34Sample : DagSample := (0x68441607,2)
def p6_34Tags := dagTraceTags p6_34Mask 2 (dagTagBases p6_34Stock 0x99 0x69 2) 2 p6_34Data
def p6_34Check := dagCheckNode p6_34Mask p6_34Goal none (dagKnownCloses p6_34Goal p6_34Cuts) 4 p6_34States p6_34Moves p6_34Links p6_34Sample p6_34Tags
def p6_34RootAt (token : Nat) : Bool :=
  let s := rootState p6_34Stock 2 token
  !dagAllowedRoot p6_34Witnesses s.2.1 || dagLocal p6_34Mask p6_34Goal none (dagKnownCloses p6_34Goal p6_34Cuts) s ||
  dagRef 4 p6_34States p6_34Moves p6_34Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6_34RootAll_0 : treeBlock 0 16 p6_34RootAt = true := by decide +kernel
theorem p6_34RootAll : treeBlock 0 16 p6_34RootAt = true := p6_34RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6_34NodeAll_0 : treeBlock 0 4 p6_34Check = true := by decide +kernel
theorem p6_34NodeAll : treeBlock 0 4 p6_34Check = true := p6_34NodeAll_0
theorem p6_34Roots : dagCheckRoots p6_34Mask p6_34Goal none (dagKnownCloses p6_34Goal p6_34Cuts) p6_34Witnesses (dagRef 4 p6_34States p6_34Moves p6_34Links 0) p6_34Stock 2 = true := p6_34RootAll
theorem p6_34Known : Known p6_34Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6_34Lower : Lower p6_34Mask p6_34Stock p6_34Goal 3 := by
  apply lowerDag _ _ _ _ p6_34Autos _ _ _ p6_34Known _ p6_34Roots p6_34NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p10_34Mask : Word := 0x880880
abbrev p10_34Goal : Word := targetWord &&& p10_34Mask
def p10_34Stock := projectDAGStock p10_34Mask sBase [1, 3, 7, 11]
def p10_34Fact : Bound := (p10_34Mask,p10_34Stock,3,p10_34Goal)
def p10_34Witnesses := unpackWitnesses p10_34Stock []
def p10_34Cuts : List Bound := []
def p10_34Links : DagLinks := dagLookupLinks 0x20820804 0x74a4b05 6 3 4 3 0 4
def p10_34Data : Forest := fun i => decodeNode 1 5 0xa498a i
def p10_34States := dagTrace p10_34Mask p10_34Stock 2 p10_34Data
def p10_34MoveCert : List (DagMoveRecord 256) := []
def p10_34Moves := dagMoves p10_34MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_34Autos : DagMovesOK p10_34Mask p10_34Goal 256 p10_34Moves := dagMovesOfCheck (by decide +kernel)
def p10_34Sample : DagSample := (0x985c1607,2)
def p10_34Tags := dagTraceTags p10_34Mask 2 (dagTagBases p10_34Stock 0x99 0x69 2) 2 p10_34Data
def p10_34Check := dagCheckNode p10_34Mask p10_34Goal none (dagKnownCloses p10_34Goal p10_34Cuts) 4 p10_34States p10_34Moves p10_34Links p10_34Sample p10_34Tags
def p10_34RootAt (token : Nat) : Bool :=
  let s := rootState p10_34Stock 2 token
  !dagAllowedRoot p10_34Witnesses s.2.1 || dagLocal p10_34Mask p10_34Goal none (dagKnownCloses p10_34Goal p10_34Cuts) s ||
  dagRef 4 p10_34States p10_34Moves p10_34Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_34RootAll_0 : treeBlock 0 16 p10_34RootAt = true := by decide +kernel
theorem p10_34RootAll : treeBlock 0 16 p10_34RootAt = true := p10_34RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_34NodeAll_0 : treeBlock 0 4 p10_34Check = true := by decide +kernel
theorem p10_34NodeAll : treeBlock 0 4 p10_34Check = true := p10_34NodeAll_0
theorem p10_34Roots : dagCheckRoots p10_34Mask p10_34Goal none (dagKnownCloses p10_34Goal p10_34Cuts) p10_34Witnesses (dagRef 4 p10_34States p10_34Moves p10_34Links 0) p10_34Stock 2 = true := p10_34RootAll
theorem p10_34Known : Known p10_34Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_34Lower : Lower p10_34Mask p10_34Stock p10_34Goal 3 := by
  apply lowerDag _ _ _ _ p10_34Autos _ _ _ p10_34Known _ p10_34Roots p10_34NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p14_34Mask : Word := 0x8a2880
abbrev p14_34Goal : Word := targetWord &&& p14_34Mask
def p14_34Stock := projectDAGStock p14_34Mask sBase [1, 2, 3, 7, 11]
def p14_34Fact : Bound := (p14_34Mask,p14_34Stock,4,p14_34Goal)
def p14_34Witnesses := unpackWitnesses p14_34Stock []
def p14_34Cuts : List Bound := [p6_34Fact, p10_34Fact]
def p14_34Links : DagLinks := dagLookupLinks 0xccc3 0x165889 4 2 5 2 0 3
def p14_34Data : Forest := fun i => decodeNode 1 6 0x32892 i
def p14_34States := dagTrace p14_34Mask p14_34Stock 3 p14_34Data
def p14_34MoveCert : List (DagMoveRecord 256) := []
def p14_34Moves := dagMoves p14_34MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_34Autos : DagMovesOK p14_34Mask p14_34Goal 256 p14_34Moves := dagMovesOfCheck (by decide +kernel)
def p14_34Sample : DagSample := (0x684416070681c1611,4)
def p14_34Tags := dagTraceTags p14_34Mask 4 (dagTagBases p14_34Stock 0x96096 0x5a0a5 4) 3 p14_34Data
def p14_34Check := dagCheckNode p14_34Mask p14_34Goal none (dagKnownCloses p14_34Goal p14_34Cuts) 3 p14_34States p14_34Moves p14_34Links p14_34Sample p14_34Tags
def p14_34RootAt (token : Nat) : Bool :=
  let s := rootState p14_34Stock 3 token
  !dagAllowedRoot p14_34Witnesses s.2.1 || dagLocal p14_34Mask p14_34Goal none (dagKnownCloses p14_34Goal p14_34Cuts) s ||
  dagRef 3 p14_34States p14_34Moves p14_34Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_34RootAll_0 : treeBlock 0 32 p14_34RootAt = true := by decide +kernel
theorem p14_34RootAll : treeBlock 0 32 p14_34RootAt = true := p14_34RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_34NodeAll_0 : treeBlock 0 3 p14_34Check = true := by decide +kernel
theorem p14_34NodeAll : treeBlock 0 3 p14_34Check = true := p14_34NodeAll_0
theorem p14_34Roots : dagCheckRoots p14_34Mask p14_34Goal none (dagKnownCloses p14_34Goal p14_34Cuts) p14_34Witnesses (dagRef 3 p14_34States p14_34Moves p14_34Links 0) p14_34Stock 3 = true := p14_34RootAll
theorem p14_34Known : Known p14_34Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p10_34Lower) p6_34Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_34Lower : Lower p14_34Mask p14_34Stock p14_34Goal 4 := by
  apply lowerDag _ _ _ _ p14_34Autos _ _ _ p14_34Known _ p14_34Roots p14_34NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p14_34Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p6_35Mask : Word := 0x238c0
abbrev p6_35Goal : Word := targetWord &&& p6_35Mask
def p6_35Stock := projectDAGStock p6_35Mask sBase [1, 2, 6, 7, 11]
def p6_35Fact : Bound := (p6_35Mask,p6_35Stock,4,p6_35Goal)
def p6_35Witnesses := unpackWitnesses p6_35Stock []
def p6_35Cuts : List Bound := [p6_34Fact]
def p6_35Links : DagLinks := dagLookupLinks 0x882 0x1d19 4 2 5 2 0 3
def p6_35Data : Forest := fun i => decodeNode 1 6 0xd32 i
def p6_35States := dagTrace p6_35Mask p6_35Stock 3 p6_35Data
def p6_35MoveCert : List (DagMoveRecord 256) := []
def p6_35Moves := dagMoves p6_35MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6_35Autos : DagMovesOK p6_35Mask p6_35Goal 256 p6_35Moves := dagMovesOfCheck (by decide +kernel)
def p6_35Sample : DagSample := (0x581c16110681c1606,4)
def p6_35Tags := dagTraceTags p6_35Mask 4 (dagTagBases p6_35Stock 0x4a14b 0xd202d 4) 3 p6_35Data
def p6_35Check := dagCheckNode p6_35Mask p6_35Goal none (dagKnownCloses p6_35Goal p6_35Cuts) 2 p6_35States p6_35Moves p6_35Links p6_35Sample p6_35Tags
def p6_35RootAt (token : Nat) : Bool :=
  let s := rootState p6_35Stock 3 token
  !dagAllowedRoot p6_35Witnesses s.2.1 || dagLocal p6_35Mask p6_35Goal none (dagKnownCloses p6_35Goal p6_35Cuts) s ||
  dagRef 2 p6_35States p6_35Moves p6_35Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6_35RootAll_0 : treeBlock 0 32 p6_35RootAt = true := by decide +kernel
theorem p6_35RootAll : treeBlock 0 32 p6_35RootAt = true := p6_35RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6_35NodeAll_0 : treeBlock 0 2 p6_35Check = true := by decide +kernel
theorem p6_35NodeAll : treeBlock 0 2 p6_35Check = true := p6_35NodeAll_0
theorem p6_35Roots : dagCheckRoots p6_35Mask p6_35Goal none (dagKnownCloses p6_35Goal p6_35Cuts) p6_35Witnesses (dagRef 2 p6_35States p6_35Moves p6_35Links 0) p6_35Stock 3 = true := p6_35RootAll
theorem p6_35Known : Known p6_35Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p6_34Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6_35Lower : Lower p6_35Mask p6_35Stock p6_35Goal 4 := by
  apply lowerDag _ _ _ _ p6_35Autos _ _ _ p6_35Known _ p6_35Roots p6_35NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p6_35Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p10_35Mask : Word := 0x8c08c0
abbrev p10_35Goal : Word := targetWord &&& p10_35Mask
def p10_35Stock := projectDAGStock p10_35Mask sBase [1, 3, 6, 7, 11]
def p10_35Fact : Bound := (p10_35Mask,p10_35Stock,4,p10_35Goal)
def p10_35Witnesses := unpackWitnesses p10_35Stock []
def p10_35Cuts : List Bound := [p10_34Fact]
def p10_35Links : DagLinks := dagLookupLinks 0x882 0x1d19 4 2 5 2 0 3
def p10_35Data : Forest := fun i => decodeNode 1 6 0xd32 i
def p10_35States := dagTrace p10_35Mask p10_35Stock 3 p10_35Data
def p10_35MoveCert : List (DagMoveRecord 256) := []
def p10_35Moves := dagMoves p10_35MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_35Autos : DagMovesOK p10_35Mask p10_35Goal 256 p10_35Moves := dagMovesOfCheck (by decide +kernel)
def p10_35Sample : DagSample := (0x581c16170981c1606,4)
def p10_35Tags := dagTraceTags p10_35Mask 4 (dagTagBases p10_35Stock 0x4a14b 0xd202d 4) 3 p10_35Data
def p10_35Check := dagCheckNode p10_35Mask p10_35Goal none (dagKnownCloses p10_35Goal p10_35Cuts) 2 p10_35States p10_35Moves p10_35Links p10_35Sample p10_35Tags
def p10_35RootAt (token : Nat) : Bool :=
  let s := rootState p10_35Stock 3 token
  !dagAllowedRoot p10_35Witnesses s.2.1 || dagLocal p10_35Mask p10_35Goal none (dagKnownCloses p10_35Goal p10_35Cuts) s ||
  dagRef 2 p10_35States p10_35Moves p10_35Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_35RootAll_0 : treeBlock 0 32 p10_35RootAt = true := by decide +kernel
theorem p10_35RootAll : treeBlock 0 32 p10_35RootAt = true := p10_35RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_35NodeAll_0 : treeBlock 0 2 p10_35Check = true := by decide +kernel
theorem p10_35NodeAll : treeBlock 0 2 p10_35Check = true := p10_35NodeAll_0
theorem p10_35Roots : dagCheckRoots p10_35Mask p10_35Goal none (dagKnownCloses p10_35Goal p10_35Cuts) p10_35Witnesses (dagRef 2 p10_35States p10_35Moves p10_35Links 0) p10_35Stock 3 = true := p10_35RootAll
theorem p10_35Known : Known p10_35Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p10_34Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_35Lower : Lower p10_35Mask p10_35Stock p10_35Goal 4 := by
  apply lowerDag _ _ _ _ p10_35Autos _ _ _ p10_35Known _ p10_35Roots p10_35NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p10_35Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p14_35Mask : Word := 0x8e38c0
abbrev p14_35Goal : Word := targetWord &&& p14_35Mask
def p14_35Stock := projectDAGStock p14_35Mask sBase [1, 2, 3, 6, 7, 11]
def p14_35Fact : Bound := (p14_35Mask,p14_35Stock,5,p14_35Goal)
def p14_35Witnesses := unpackWitnesses p14_35Stock []
def p14_35Cuts : List Bound := [p14_34Fact, p6_35Fact, p10_35Fact]
def p14_35Links : DagLinks := dagLookupLinks 0xcc61 0x995131 4 2 6 2 0 3
def p14_35Data : Forest := fun i => decodeNode 1 7 0xcd1e2 i
def p14_35States := dagTrace p14_35Mask p14_35Stock 4 p14_35Data
def p14_35MoveCert : List (DagMoveRecord 256) := []
def p14_35Moves := dagMoves p14_35MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_35Autos : DagMovesOK p14_35Mask p14_35Goal 256 p14_35Moves := dagMovesOfCheck (by decide +kernel)
def p14_35Sample : DagSample := (0x16110581c1a07068301606,5)
def p14_35Tags := dagTraceTags p14_35Mask 5 (dagTagBases p14_35Stock 0x20c1824d 0x326000d9 5) 4 p14_35Data
def p14_35Check := dagCheckNode p14_35Mask p14_35Goal none (dagKnownCloses p14_35Goal p14_35Cuts) 3 p14_35States p14_35Moves p14_35Links p14_35Sample p14_35Tags
def p14_35RootAt (token : Nat) : Bool :=
  let s := rootState p14_35Stock 4 token
  !dagAllowedRoot p14_35Witnesses s.2.1 || dagLocal p14_35Mask p14_35Goal none (dagKnownCloses p14_35Goal p14_35Cuts) s ||
  dagRef 3 p14_35States p14_35Moves p14_35Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_35RootAll_0 : treeBlock 0 64 p14_35RootAt = true := by decide +kernel
theorem p14_35RootAll : treeBlock 0 64 p14_35RootAt = true := p14_35RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_35NodeAll_0 : treeBlock 0 3 p14_35Check = true := by decide +kernel
theorem p14_35NodeAll : treeBlock 0 3 p14_35Check = true := p14_35NodeAll_0
theorem p14_35Roots : dagCheckRoots p14_35Mask p14_35Goal none (dagKnownCloses p14_35Goal p14_35Cuts) p14_35Witnesses (dagRef 3 p14_35States p14_35Moves p14_35Links 0) p14_35Stock 4 = true := p14_35RootAll
theorem p14_35Known : Known p14_35Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p10_35Lower) p6_35Lower) p14_34Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_35Lower : Lower p14_35Mask p14_35Stock p14_35Goal 5 := by
  apply lowerDag _ _ _ _ p14_35Autos _ _ _ p14_35Known _ p14_35Roots p14_35NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p14_35Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel

def p5_34Mask : Word := 0x22022
abbrev p5_34Goal : Word := targetWord &&& p5_34Mask
def p5_34Stock := projectDAGStock p5_34Mask sBase [0, 2, 7, 11]
def p5_34Fact : Bound := (p5_34Mask,p5_34Stock,3,p5_34Goal)
def p5_34Witnesses := unpackWitnesses p5_34Stock []
def p5_34Cuts : List Bound := []
def p5_34Links : DagLinks := dagLookupLinks 0x20820804 0x74a4b05 6 3 4 3 0 4
def p5_34Data : Forest := fun i => decodeNode 1 5 0xa498a i
def p5_34States := dagTrace p5_34Mask p5_34Stock 2 p5_34Data
def p5_34MoveCert : List (DagMoveRecord 256) := []
def p5_34Moves := dagMoves p5_34MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5_34Autos : DagMovesOK p5_34Mask p5_34Goal 256 p5_34Moves := dagMovesOfCheck (by decide +kernel)
def p5_34Sample : DagSample := (0x68440a01,2)
def p5_34Tags := dagTraceTags p5_34Mask 2 (dagTagBases p5_34Stock 0x99 0x69 2) 2 p5_34Data
def p5_34Check := dagCheckNode p5_34Mask p5_34Goal none (dagKnownCloses p5_34Goal p5_34Cuts) 4 p5_34States p5_34Moves p5_34Links p5_34Sample p5_34Tags
def p5_34RootAt (token : Nat) : Bool :=
  let s := rootState p5_34Stock 2 token
  !dagAllowedRoot p5_34Witnesses s.2.1 || dagLocal p5_34Mask p5_34Goal none (dagKnownCloses p5_34Goal p5_34Cuts) s ||
  dagRef 4 p5_34States p5_34Moves p5_34Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5_34RootAll_0 : treeBlock 0 16 p5_34RootAt = true := by decide +kernel
theorem p5_34RootAll : treeBlock 0 16 p5_34RootAt = true := p5_34RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5_34NodeAll_0 : treeBlock 0 4 p5_34Check = true := by decide +kernel
theorem p5_34NodeAll : treeBlock 0 4 p5_34Check = true := p5_34NodeAll_0
theorem p5_34Roots : dagCheckRoots p5_34Mask p5_34Goal none (dagKnownCloses p5_34Goal p5_34Cuts) p5_34Witnesses (dagRef 4 p5_34States p5_34Moves p5_34Links 0) p5_34Stock 2 = true := p5_34RootAll
theorem p5_34Known : Known p5_34Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5_34Lower : Lower p5_34Mask p5_34Stock p5_34Goal 3 := by
  apply lowerDag _ _ _ _ p5_34Autos _ _ _ p5_34Known _ p5_34Roots p5_34NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p7_34Mask : Word := 0x228a2
abbrev p7_34Goal : Word := targetWord &&& p7_34Mask
def p7_34Stock := projectDAGStock p7_34Mask sBase [0, 1, 2, 7, 11]
def p7_34Fact : Bound := (p7_34Mask,p7_34Stock,4,p7_34Goal)
def p7_34Witnesses := unpackWitnesses p7_34Stock []
def p7_34Cuts : List Bound := [p5_34Fact, p6_34Fact]
def p7_34Links : DagLinks := dagLookupLinks 0xccc3 0x171a0c 4 2 5 2 0 3
def p7_34Data : Forest := fun i => decodeNode 1 6 0x38a18 i
def p7_34States := dagTrace p7_34Mask p7_34Stock 3 p7_34Data
def p7_34MoveCert : List (DagMoveRecord 256) := []
def p7_34Moves := dagMoves p7_34MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_34Autos : DagMovesOK p7_34Mask p7_34Goal 256 p7_34Moves := dagMovesOfCheck (by decide +kernel)
def p7_34Sample : DagSample := (0x68440a01028441a01,4)
def p7_34Tags := dagTraceTags p7_34Mask 4 (dagTagBases p7_34Stock 0xa5a05 0x69906 4) 3 p7_34Data
def p7_34Check := dagCheckNode p7_34Mask p7_34Goal none (dagKnownCloses p7_34Goal p7_34Cuts) 3 p7_34States p7_34Moves p7_34Links p7_34Sample p7_34Tags
def p7_34RootAt (token : Nat) : Bool :=
  let s := rootState p7_34Stock 3 token
  !dagAllowedRoot p7_34Witnesses s.2.1 || dagLocal p7_34Mask p7_34Goal none (dagKnownCloses p7_34Goal p7_34Cuts) s ||
  dagRef 3 p7_34States p7_34Moves p7_34Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_34RootAll_0 : treeBlock 0 32 p7_34RootAt = true := by decide +kernel
theorem p7_34RootAll : treeBlock 0 32 p7_34RootAt = true := p7_34RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_34NodeAll_0 : treeBlock 0 3 p7_34Check = true := by decide +kernel
theorem p7_34NodeAll : treeBlock 0 3 p7_34Check = true := p7_34NodeAll_0
theorem p7_34Roots : dagCheckRoots p7_34Mask p7_34Goal none (dagKnownCloses p7_34Goal p7_34Cuts) p7_34Witnesses (dagRef 3 p7_34States p7_34Moves p7_34Links 0) p7_34Stock 3 = true := p7_34RootAll
theorem p7_34Known : Known p7_34Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p6_34Lower) p5_34Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_34Lower : Lower p7_34Mask p7_34Stock p7_34Goal 4 := by
  apply lowerDag _ _ _ _ p7_34Autos _ _ _ p7_34Known _ p7_34Roots p7_34NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p7_34Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p9_34Mask : Word := 0x880022
abbrev p9_34Goal : Word := targetWord &&& p9_34Mask
def p9_34Stock := projectDAGStock p9_34Mask sBase [0, 3, 7, 11]
def p9_34Fact : Bound := (p9_34Mask,p9_34Stock,3,p9_34Goal)
def p9_34Witnesses := unpackWitnesses p9_34Stock []
def p9_34Cuts : List Bound := []
def p9_34Links : DagLinks := dagLookupLinks 0x20820804 0x74a4b05 6 3 4 3 0 4
def p9_34Data : Forest := fun i => decodeNode 1 5 0xa498a i
def p9_34States := dagTrace p9_34Mask p9_34Stock 2 p9_34Data
def p9_34MoveCert : List (DagMoveRecord 256) := []
def p9_34Moves := dagMoves p9_34MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_34Autos : DagMovesOK p9_34Mask p9_34Goal 256 p9_34Moves := dagMovesOfCheck (by decide +kernel)
def p9_34Sample : DagSample := (0x985c0a01,2)
def p9_34Tags := dagTraceTags p9_34Mask 2 (dagTagBases p9_34Stock 0x99 0x69 2) 2 p9_34Data
def p9_34Check := dagCheckNode p9_34Mask p9_34Goal none (dagKnownCloses p9_34Goal p9_34Cuts) 4 p9_34States p9_34Moves p9_34Links p9_34Sample p9_34Tags
def p9_34RootAt (token : Nat) : Bool :=
  let s := rootState p9_34Stock 2 token
  !dagAllowedRoot p9_34Witnesses s.2.1 || dagLocal p9_34Mask p9_34Goal none (dagKnownCloses p9_34Goal p9_34Cuts) s ||
  dagRef 4 p9_34States p9_34Moves p9_34Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_34RootAll_0 : treeBlock 0 16 p9_34RootAt = true := by decide +kernel
theorem p9_34RootAll : treeBlock 0 16 p9_34RootAt = true := p9_34RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_34NodeAll_0 : treeBlock 0 4 p9_34Check = true := by decide +kernel
theorem p9_34NodeAll : treeBlock 0 4 p9_34Check = true := p9_34NodeAll_0
theorem p9_34Roots : dagCheckRoots p9_34Mask p9_34Goal none (dagKnownCloses p9_34Goal p9_34Cuts) p9_34Witnesses (dagRef 4 p9_34States p9_34Moves p9_34Links 0) p9_34Stock 2 = true := p9_34RootAll
theorem p9_34Known : Known p9_34Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_34Lower : Lower p9_34Mask p9_34Stock p9_34Goal 3 := by
  apply lowerDag _ _ _ _ p9_34Autos _ _ _ p9_34Known _ p9_34Roots p9_34NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p13_34Mask : Word := 0x8a2022
abbrev p13_34Goal : Word := targetWord &&& p13_34Mask
def p13_34Stock := projectDAGStock p13_34Mask sBase [0, 2, 3, 7, 11]
def p13_34Fact : Bound := (p13_34Mask,p13_34Stock,4,p13_34Goal)
def p13_34Witnesses := unpackWitnesses p13_34Stock []
def p13_34Cuts : List Bound := [p5_34Fact, p9_34Fact]
def p13_34Links : DagLinks := dagLookupLinks 0xccc3 0x165889 4 2 5 2 0 3
def p13_34Data : Forest := fun i => decodeNode 1 6 0x32892 i
def p13_34States := dagTrace p13_34Mask p13_34Stock 3 p13_34Data
def p13_34MoveCert : List (DagMoveRecord 256) := []
def p13_34Moves := dagMoves p13_34MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_34Autos : DagMovesOK p13_34Mask p13_34Goal 256 p13_34Moves := dagMovesOfCheck (by decide +kernel)
def p13_34Sample : DagSample := (0x68440a01068040a11,4)
def p13_34Tags := dagTraceTags p13_34Mask 4 (dagTagBases p13_34Stock 0x96096 0x5a0a5 4) 3 p13_34Data
def p13_34Check := dagCheckNode p13_34Mask p13_34Goal none (dagKnownCloses p13_34Goal p13_34Cuts) 3 p13_34States p13_34Moves p13_34Links p13_34Sample p13_34Tags
def p13_34RootAt (token : Nat) : Bool :=
  let s := rootState p13_34Stock 3 token
  !dagAllowedRoot p13_34Witnesses s.2.1 || dagLocal p13_34Mask p13_34Goal none (dagKnownCloses p13_34Goal p13_34Cuts) s ||
  dagRef 3 p13_34States p13_34Moves p13_34Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_34RootAll_0 : treeBlock 0 32 p13_34RootAt = true := by decide +kernel
theorem p13_34RootAll : treeBlock 0 32 p13_34RootAt = true := p13_34RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_34NodeAll_0 : treeBlock 0 3 p13_34Check = true := by decide +kernel
theorem p13_34NodeAll : treeBlock 0 3 p13_34Check = true := p13_34NodeAll_0
theorem p13_34Roots : dagCheckRoots p13_34Mask p13_34Goal none (dagKnownCloses p13_34Goal p13_34Cuts) p13_34Witnesses (dagRef 3 p13_34States p13_34Moves p13_34Links 0) p13_34Stock 3 = true := p13_34RootAll
theorem p13_34Known : Known p13_34Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p9_34Lower) p5_34Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p13_34Lower : Lower p13_34Mask p13_34Stock p13_34Goal 4 := by
  apply lowerDag _ _ _ _ p13_34Autos _ _ _ p13_34Known _ p13_34Roots p13_34NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p13_34Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p11_34Mask : Word := 0x8808a2
abbrev p11_34Goal : Word := targetWord &&& p11_34Mask
def p11_34Stock := projectDAGStock p11_34Mask sBase [0, 1, 3, 7, 11]
def p11_34Fact : Bound := (p11_34Mask,p11_34Stock,4,p11_34Goal)
def p11_34Witnesses := unpackWitnesses p11_34Stock []
def p11_34Cuts : List Bound := [p9_34Fact, p10_34Fact]
def p11_34Links : DagLinks := dagLookupLinks 0xccc3 0x171a0c 4 2 5 2 0 3
def p11_34Data : Forest := fun i => decodeNode 1 6 0x38a18 i
def p11_34States := dagTrace p11_34Mask p11_34Stock 3 p11_34Data
def p11_34MoveCert : List (DagMoveRecord 256) := []
def p11_34Moves := dagMoves p11_34MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_34Autos : DagMovesOK p11_34Mask p11_34Goal 256 p11_34Moves := dagMovesOfCheck (by decide +kernel)
def p11_34Sample : DagSample := (0x985c0a010285c2601,4)
def p11_34Tags := dagTraceTags p11_34Mask 4 (dagTagBases p11_34Stock 0xa5a05 0x69906 4) 3 p11_34Data
def p11_34Check := dagCheckNode p11_34Mask p11_34Goal none (dagKnownCloses p11_34Goal p11_34Cuts) 3 p11_34States p11_34Moves p11_34Links p11_34Sample p11_34Tags
def p11_34RootAt (token : Nat) : Bool :=
  let s := rootState p11_34Stock 3 token
  !dagAllowedRoot p11_34Witnesses s.2.1 || dagLocal p11_34Mask p11_34Goal none (dagKnownCloses p11_34Goal p11_34Cuts) s ||
  dagRef 3 p11_34States p11_34Moves p11_34Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_34RootAll_0 : treeBlock 0 32 p11_34RootAt = true := by decide +kernel
theorem p11_34RootAll : treeBlock 0 32 p11_34RootAt = true := p11_34RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_34NodeAll_0 : treeBlock 0 3 p11_34Check = true := by decide +kernel
theorem p11_34NodeAll : treeBlock 0 3 p11_34Check = true := p11_34NodeAll_0
theorem p11_34Roots : dagCheckRoots p11_34Mask p11_34Goal none (dagKnownCloses p11_34Goal p11_34Cuts) p11_34Witnesses (dagRef 3 p11_34States p11_34Moves p11_34Links 0) p11_34Stock 3 = true := p11_34RootAll
theorem p11_34Known : Known p11_34Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p10_34Lower) p9_34Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_34Lower : Lower p11_34Mask p11_34Stock p11_34Goal 4 := by
  apply lowerDag _ _ _ _ p11_34Autos _ _ _ p11_34Known _ p11_34Roots p11_34NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p11_34Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p15_34Mask : Word := 0x8a28a2
abbrev p15_34Goal : Word := targetWord &&& p15_34Mask
def p15_34Stock := projectDAGStock p15_34Mask sBase [0, 1, 2, 3, 7, 11]
def p15_34Fact : Bound := (p15_34Mask,p15_34Stock,5,p15_34Goal)
def p15_34Witnesses := unpackWitnesses p15_34Stock []
def p15_34Cuts : List Bound := [p7_34Fact, p13_34Fact, p11_34Fact]
def p15_34Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p15_34Data : Forest := fun _ => (0,0)
def p15_34States := dagTrace p15_34Mask p15_34Stock 4 p15_34Data
def p15_34MoveCert : List (DagMoveRecord 256) := []
def p15_34Moves := dagMoves p15_34MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_34Autos : DagMovesOK p15_34Mask p15_34Goal 256 p15_34Moves := dagMovesOfCheck (by decide +kernel)
def p15_34Sample : DagSample := (0,0)
def p15_34Tags : Nat → List DagSignals := fun _ => []
def p15_34Check := dagCheckNode p15_34Mask p15_34Goal none (dagKnownCloses p15_34Goal p15_34Cuts) 0 p15_34States p15_34Moves p15_34Links p15_34Sample p15_34Tags
def p15_34RootAt (token : Nat) : Bool :=
  let s := rootState p15_34Stock 4 token
  !dagAllowedRoot p15_34Witnesses s.2.1 || dagLocal p15_34Mask p15_34Goal none (dagKnownCloses p15_34Goal p15_34Cuts) s ||
  dagRef 0 p15_34States p15_34Moves p15_34Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_34RootAll_0 : treeBlock 0 64 p15_34RootAt = true := by decide +kernel
theorem p15_34RootAll : treeBlock 0 64 p15_34RootAt = true := p15_34RootAll_0
theorem p15_34NodeAll : treeBlock 0 0 p15_34Check = true := rfl
theorem p15_34Roots : dagCheckRoots p15_34Mask p15_34Goal none (dagKnownCloses p15_34Goal p15_34Cuts) p15_34Witnesses (dagRef 0 p15_34States p15_34Moves p15_34Links 0) p15_34Stock 4 = true := p15_34RootAll
theorem p15_34Known : Known p15_34Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p11_34Lower) p13_34Lower) p7_34Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_34Lower : Lower p15_34Mask p15_34Stock p15_34Goal 5 := by
  apply lowerDag _ _ _ _ p15_34Autos _ _ _ p15_34Known _ p15_34Roots p15_34NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p15_34Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel

def p5_35Mask : Word := 0x23023
abbrev p5_35Goal : Word := targetWord &&& p5_35Mask
def p5_35Stock := projectDAGStock p5_35Mask sBase [0, 2, 6, 7, 11]
def p5_35Fact : Bound := (p5_35Mask,p5_35Stock,4,p5_35Goal)
def p5_35Witnesses := unpackWitnesses p5_35Stock []
def p5_35Cuts : List Bound := [p5_3Fact, p5_34Fact]
def p5_35Links : DagLinks := dagLookupLinks 0xccc3 0x2b689 4 2 4 2 0 3
def p5_35Data : Forest := fun i => decodeNode 1 5 0x5a92 i
def p5_35States := dagTrace p5_35Mask p5_35Stock 3 p5_35Data
def p5_35MoveCert : List (DagMoveRecord 256) := []
def p5_35Moves := dagMoves p5_35MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5_35Autos : DagMovesOK p5_35Mask p5_35Goal 256 p5_35Moves := dagMovesOfCheck (by decide +kernel)
def p5_35Sample : DagSample := (0x301a01000041a0c,4)
def p5_35Tags := dagTraceTags p5_35Mask 4 (dagTagBases p5_35Stock 0x6996 0x5a5a 4) 3 p5_35Data
def p5_35Check := dagCheckNode p5_35Mask p5_35Goal none (dagKnownCloses p5_35Goal p5_35Cuts) 3 p5_35States p5_35Moves p5_35Links p5_35Sample p5_35Tags
def p5_35RootAt (token : Nat) : Bool :=
  let s := rootState p5_35Stock 3 token
  !dagAllowedRoot p5_35Witnesses s.2.1 || dagLocal p5_35Mask p5_35Goal none (dagKnownCloses p5_35Goal p5_35Cuts) s ||
  dagRef 3 p5_35States p5_35Moves p5_35Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5_35RootAll_0 : treeBlock 0 32 p5_35RootAt = true := by decide +kernel
theorem p5_35RootAll : treeBlock 0 32 p5_35RootAt = true := p5_35RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5_35NodeAll_0 : treeBlock 0 3 p5_35Check = true := by decide +kernel
theorem p5_35NodeAll : treeBlock 0 3 p5_35Check = true := p5_35NodeAll_0
theorem p5_35Roots : dagCheckRoots p5_35Mask p5_35Goal none (dagKnownCloses p5_35Goal p5_35Cuts) p5_35Witnesses (dagRef 3 p5_35States p5_35Moves p5_35Links 0) p5_35Stock 3 = true := p5_35RootAll
theorem p5_35Known : Known p5_35Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p5_34Lower) p5_3Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5_35Lower : Lower p5_35Mask p5_35Stock p5_35Goal 4 := by
  apply lowerDag _ _ _ _ p5_35Autos _ _ _ p5_35Known _ p5_35Roots p5_35NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p5_35Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p7_35Mask : Word := 0x238e3
abbrev p7_35Goal : Word := targetWord &&& p7_35Mask
def p7_35Stock := projectDAGStock p7_35Mask sBase [0, 1, 2, 6, 7, 11]
def p7_35Fact : Bound := (p7_35Mask,p7_35Stock,6,p7_35Goal)
def p7_35Witnesses := unpackWitnesses p7_35Stock []
def p7_35Cuts : List Bound := [p7_3Fact, p7_34Fact, p5_35Fact, p6_35Fact, p5_3Fact, p6_34Fact]
def p7_35Links : DagLinks := dagLookupLinks 0xec1d83b0760ec1d83b0760ec1d83b0703dc3b0750ea0d41a0740661cc190710e20c03802f0de0b83702e05c0b81702e05c0b81686c0d0498518e20be3706c8d90301600c0170aa24c480d00010 0x6cca35051901cd31a678d32c518810c58e60c730c51781cbd8edc022d025631caf1a54d02908140289c1a4c0a2563920348c1444c721c6903287c1a3cca5d03ce01c6d94b40a1903cc3285d8e2d8a15050a31d4c1524c751638802a3c1f9c0f8d07a603b2c1b940d8906a40331c178c0b8505a202b0c0f84078103a001b 11 5 11 6 0 6
def p7_35Data : Forest := fun i => decodeNode 6 17 0x328b014598d2bc695628a58e498a2163ae8086c0924c711c6883404020200a1006878283d8e1c0d0e050731c371a18ca0c06863292c0f16070b6525028280f14ca086382e28101408c7430541b1d098e040a8207e003e001e800ec006e0036001a800cc005e002e0016800ac003e001e000e8006c0 i
def p7_35States := dagTrace p7_35Mask p7_35Stock 5 p7_35Data
def p7_35MoveCert : List (DagMoveRecord 256) := []
def p7_35Moves := dagMoves p7_35MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_35Autos : DagMovesOK p7_35Mask p7_35Goal 256 p7_35Moves := dagMovesOfCheck (by decide +kernel)
def p7_35Sample : DagSample := (0x11058040a060581c0a11058441a0c028041a0100018000c000041a11058181a07,15)
def p7_35Tags := dagTraceTags p7_35Mask 15 (dagTagBases p7_35Stock 0x230228c922651c50c11a0c8 0x1f4101458070051550154b8 15) 5 p7_35Data
def p7_35Check := dagCheckNode p7_35Mask p7_35Goal none (dagKnownCloses p7_35Goal p7_35Cuts) 55 p7_35States p7_35Moves p7_35Links p7_35Sample p7_35Tags
def p7_35RootAt (token : Nat) : Bool :=
  let s := rootState p7_35Stock 5 token
  !dagAllowedRoot p7_35Witnesses s.2.1 || dagLocal p7_35Mask p7_35Goal none (dagKnownCloses p7_35Goal p7_35Cuts) s ||
  dagRef 55 p7_35States p7_35Moves p7_35Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_35RootAll_0 : treeBlock 0 64 p7_35RootAt = true := by decide +kernel
theorem p7_35RootAll : treeBlock 0 64 p7_35RootAt = true := p7_35RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_35NodeAll_0 : treeBlock 0 16 p7_35Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_35NodeAll_16 : treeBlock 16 16 p7_35Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_35NodeAll_32 : treeBlock 32 16 p7_35Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_35NodeAll_48 : treeBlock 48 7 p7_35Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_35NodeAll_m1_0 : treeBlock 0 32 p7_35Check = true := @treeBlock_merge 0 16 16 p7_35Check p7_35NodeAll_0 p7_35NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_35NodeAll_m1_32 : treeBlock 32 23 p7_35Check = true := @treeBlock_merge 32 16 7 p7_35Check p7_35NodeAll_32 p7_35NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_35NodeAll_m2_0 : treeBlock 0 55 p7_35Check = true := @treeBlock_merge 0 32 23 p7_35Check p7_35NodeAll_m1_0 p7_35NodeAll_m1_32
theorem p7_35NodeAll : treeBlock 0 55 p7_35Check = true := p7_35NodeAll_m2_0
theorem p7_35Roots : dagCheckRoots p7_35Mask p7_35Goal none (dagKnownCloses p7_35Goal p7_35Cuts) p7_35Witnesses (dagRef 55 p7_35States p7_35Moves p7_35Links 0) p7_35Stock 5 = true := p7_35RootAll
theorem p7_35Known : Known p7_35Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p6_34Lower) p5_3Lower) p6_35Lower) p5_35Lower) p7_34Lower) p7_3Lower)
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
  · simp only [p7_35Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p9_35Mask : Word := 0x8c0023
abbrev p9_35Goal : Word := targetWord &&& p9_35Mask
def p9_35Stock := projectDAGStock p9_35Mask sBase [0, 3, 6, 7, 11]
def p9_35Fact : Bound := (p9_35Mask,p9_35Stock,4,p9_35Goal)
def p9_35Witnesses := unpackWitnesses p9_35Stock []
def p9_35Cuts : List Bound := [p9_3Fact, p9_34Fact]
def p9_35Links : DagLinks := dagLookupLinks 0xccc3 0x2b689 4 2 4 2 0 3
def p9_35Data : Forest := fun i => decodeNode 1 5 0x5a92 i
def p9_35States := dagTrace p9_35Mask p9_35Stock 3 p9_35Data
def p9_35MoveCert : List (DagMoveRecord 256) := []
def p9_35Moves := dagMoves p9_35MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_35Autos : DagMovesOK p9_35Mask p9_35Goal 256 p9_35Moves := dagMovesOfCheck (by decide +kernel)
def p9_35Sample : DagSample := (0x482601000042612,4)
def p9_35Tags := dagTraceTags p9_35Mask 4 (dagTagBases p9_35Stock 0x6996 0x5a5a 4) 3 p9_35Data
def p9_35Check := dagCheckNode p9_35Mask p9_35Goal none (dagKnownCloses p9_35Goal p9_35Cuts) 3 p9_35States p9_35Moves p9_35Links p9_35Sample p9_35Tags
def p9_35RootAt (token : Nat) : Bool :=
  let s := rootState p9_35Stock 3 token
  !dagAllowedRoot p9_35Witnesses s.2.1 || dagLocal p9_35Mask p9_35Goal none (dagKnownCloses p9_35Goal p9_35Cuts) s ||
  dagRef 3 p9_35States p9_35Moves p9_35Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_35RootAll_0 : treeBlock 0 32 p9_35RootAt = true := by decide +kernel
theorem p9_35RootAll : treeBlock 0 32 p9_35RootAt = true := p9_35RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_35NodeAll_0 : treeBlock 0 3 p9_35Check = true := by decide +kernel
theorem p9_35NodeAll : treeBlock 0 3 p9_35Check = true := p9_35NodeAll_0
theorem p9_35Roots : dagCheckRoots p9_35Mask p9_35Goal none (dagKnownCloses p9_35Goal p9_35Cuts) p9_35Witnesses (dagRef 3 p9_35States p9_35Moves p9_35Links 0) p9_35Stock 3 = true := p9_35RootAll
theorem p9_35Known : Known p9_35Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p9_34Lower) p9_3Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p9_35Lower : Lower p9_35Mask p9_35Stock p9_35Goal 4 := by
  apply lowerDag _ _ _ _ p9_35Autos _ _ _ p9_35Known _ p9_35Roots p9_35NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p9_35Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p11_35Mask : Word := 0x8c08e3
abbrev p11_35Goal : Word := targetWord &&& p11_35Mask
def p11_35Stock := projectDAGStock p11_35Mask sBase [0, 1, 3, 6, 7, 11]
def p11_35Fact : Bound := (p11_35Mask,p11_35Stock,6,p11_35Goal)
def p11_35Witnesses := unpackWitnesses p11_35Stock []
def p11_35Cuts : List Bound := [p11_3Fact, p11_34Fact, p9_35Fact, p10_35Fact, p9_3Fact, p10_34Fact]
def p11_35Links : DagLinks := dagLookupLinks 0xec1d83b0760ec1d83b0760ec1d83b0703dc3b0750ea0d41a0740661cc190710e20c03802f0de0b83702e05c0b81702e05c0b81686c0d0498518e20be3706c8d90301600c0170aa24c480d00010 0x6cca35051901cd31a678d32c518810c58e60c730c51781cbd8edc022d025631caf1a54d02908140289c1a4c0a2563920348c1444c721c6903287c1a3cca5d03ce01c6d94b40a1903cc3285d8e2d8a15050a31d4c1524c751638802a3c1f9c0f8d07a603b2c1b940d8906a40331c178c0b8505a202b0c0f84078103a001b 11 5 11 6 0 6
def p11_35Data : Forest := fun i => decodeNode 6 17 0x328b014598d2bc695628a58e498a2163ae8086c0924c711c6883404020200a1006878283d8e1c0d0e050731c371a18ca0c06863292c0f16070b6525028280f14ca086382e28101408c7430541b1d098e040a8207e003e001e800ec006e0036001a800cc005e002e0016800ac003e001e000e8006c0 i
def p11_35States := dagTrace p11_35Mask p11_35Stock 5 p11_35Data
def p11_35MoveCert : List (DagMoveRecord 256) := []
def p11_35Moves := dagMoves p11_35MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_35Autos : DagMovesOK p11_35Mask p11_35Goal 256 p11_35Moves := dagMovesOfCheck (by decide +kernel)
def p11_35Sample : DagSample := (0x17058040a060581c0a170585c2612028042601000180012000042617058182607,15)
def p11_35Tags := dagTraceTags p11_35Mask 15 (dagTagBases p11_35Stock 0x230228c922651c50c11a0c8 0x1f4101458070051550154b8 15) 5 p11_35Data
def p11_35Check := dagCheckNode p11_35Mask p11_35Goal none (dagKnownCloses p11_35Goal p11_35Cuts) 55 p11_35States p11_35Moves p11_35Links p11_35Sample p11_35Tags
def p11_35RootAt (token : Nat) : Bool :=
  let s := rootState p11_35Stock 5 token
  !dagAllowedRoot p11_35Witnesses s.2.1 || dagLocal p11_35Mask p11_35Goal none (dagKnownCloses p11_35Goal p11_35Cuts) s ||
  dagRef 55 p11_35States p11_35Moves p11_35Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_35RootAll_0 : treeBlock 0 64 p11_35RootAt = true := by decide +kernel
theorem p11_35RootAll : treeBlock 0 64 p11_35RootAt = true := p11_35RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_35NodeAll_0 : treeBlock 0 16 p11_35Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_35NodeAll_16 : treeBlock 16 16 p11_35Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_35NodeAll_32 : treeBlock 32 16 p11_35Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_35NodeAll_48 : treeBlock 48 7 p11_35Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_35NodeAll_m1_0 : treeBlock 0 32 p11_35Check = true := @treeBlock_merge 0 16 16 p11_35Check p11_35NodeAll_0 p11_35NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_35NodeAll_m1_32 : treeBlock 32 23 p11_35Check = true := @treeBlock_merge 32 16 7 p11_35Check p11_35NodeAll_32 p11_35NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_35NodeAll_m2_0 : treeBlock 0 55 p11_35Check = true := @treeBlock_merge 0 32 23 p11_35Check p11_35NodeAll_m1_0 p11_35NodeAll_m1_32
theorem p11_35NodeAll : treeBlock 0 55 p11_35Check = true := p11_35NodeAll_m2_0
theorem p11_35Roots : dagCheckRoots p11_35Mask p11_35Goal none (dagKnownCloses p11_35Goal p11_35Cuts) p11_35Witnesses (dagRef 55 p11_35States p11_35Moves p11_35Links 0) p11_35Stock 5 = true := p11_35RootAll
theorem p11_35Known : Known p11_35Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p10_34Lower) p9_3Lower) p10_35Lower) p9_35Lower) p11_34Lower) p11_3Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_35Lower : Lower p11_35Mask p11_35Stock p11_35Goal 6 := by
  apply lowerDag _ _ _ _ p11_35Autos _ _ _ p11_35Known _ p11_35Roots p11_35NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p11_35Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p15_35Mask : Word := 0x8e38e3
abbrev p15_35Goal : Word := targetWord &&& p15_35Mask
def p15_35Stock := projectDAGStock p15_35Mask sBase [0, 1, 2, 3, 6, 7, 11]
def p15_35Fact : Bound := (p15_35Mask,p15_35Stock,7,p15_35Goal)
def p15_35Witnesses := unpackWitnesses p15_35Stock []
def p15_35Cuts : List Bound := [p15_3Fact, p14_35Fact, p15_34Fact, p13_3Fact, p7_35Fact, p11_35Fact, p13_34Fact]
def p15_35Links : DagLinks := dagLookupLinks 0x30c29a21804 0x2e3931c639a18c8a6033 6 3 10 3 0 4
def p15_35Data : Forest := fun i => decodeNode 3 13 0x31c98e21cc0c60530198 i
def p15_35States := dagTrace p15_35Mask p15_35Stock 6 p15_35Data
def p15_35MoveCert : List (DagMoveRecord 256) := []
def p15_35Moves := dagMoves p15_35MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_35Autos : DagMovesOK p15_35Mask p15_35Goal 256 p15_35Moves := dagMovesOfCheck (by decide +kernel)
def p15_35Sample : DagSample := (0x1a0c0581c0006068040001028041606028441a0705844000c,11)
def p15_35Tags := dagTraceTags p15_35Mask 11 (dagTagBases p15_35Stock 0x297251100102d8a0e0 0x8ea4214100121109169 11) 6 p15_35Data
def p15_35Check := dagCheckNode p15_35Mask p15_35Goal none (dagKnownCloses p15_35Goal p15_35Cuts) 6 p15_35States p15_35Moves p15_35Links p15_35Sample p15_35Tags
def p15_35RootAt (token : Nat) : Bool :=
  let s := rootState p15_35Stock 6 token
  !dagAllowedRoot p15_35Witnesses s.2.1 || dagLocal p15_35Mask p15_35Goal none (dagKnownCloses p15_35Goal p15_35Cuts) s ||
  dagRef 6 p15_35States p15_35Moves p15_35Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_35RootAll_0 : treeBlock 0 64 p15_35RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_35RootAll_64 : treeBlock 64 64 p15_35RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_35RootAll_m1_0 : treeBlock 0 128 p15_35RootAt = true := @treeBlock_merge 0 64 64 p15_35RootAt p15_35RootAll_0 p15_35RootAll_64
theorem p15_35RootAll : treeBlock 0 128 p15_35RootAt = true := p15_35RootAll_m1_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_35NodeAll_0 : treeBlock 0 6 p15_35Check = true := by decide +kernel
theorem p15_35NodeAll : treeBlock 0 6 p15_35Check = true := p15_35NodeAll_0
theorem p15_35Roots : dagCheckRoots p15_35Mask p15_35Goal none (dagKnownCloses p15_35Goal p15_35Cuts) p15_35Witnesses (dagRef 6 p15_35States p15_35Moves p15_35Links 0) p15_35Stock 6 = true := p15_35RootAll
theorem p15_35Known : Known p15_35Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p13_34Lower) p11_35Lower) p7_35Lower) p13_3Lower) p15_34Lower) p14_35Lower) p15_3Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_35Lower : Lower p15_35Mask p15_35Stock p15_35Goal 7 := by
  apply lowerDag _ _ _ _ p15_35Autos _ _ _ p15_35Known _ p15_35Roots p15_35NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p15_35Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p20_3Mask : Word := 0x3003000
abbrev p20_3Goal : Word := targetWord &&& p20_3Mask
def p20_3Stock := projectDAGStock p20_3Mask sBase [2, 4, 6, 7]
def p20_3Fact : Bound := (p20_3Mask,p20_3Stock,3,p20_3Goal)
def p20_3Witnesses := unpackWitnesses p20_3Stock []
def p20_3Cuts : List Bound := []
def p20_3Links : DagLinks := dagLookupLinks 0x20820804 0x74a4b05 6 3 4 3 0 4
def p20_3Data : Forest := fun i => decodeNode 1 5 0xa498a i
def p20_3States := dagTrace p20_3Mask p20_3Stock 2 p20_3Data
def p20_3MoveCert : List (DagMoveRecord 256) := []
def p20_3Moves := dagMoves p20_3MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_3Autos : DagMovesOK p20_3Mask p20_3Goal 256 p20_3Moves := dagMovesOfCheck (by decide +kernel)
def p20_3Sample : DagSample := (0xc0641a0c,2)
def p20_3Tags := dagTraceTags p20_3Mask 2 (dagTagBases p20_3Stock 0x99 0x69 2) 2 p20_3Data
def p20_3Check := dagCheckNode p20_3Mask p20_3Goal none (dagKnownCloses p20_3Goal p20_3Cuts) 4 p20_3States p20_3Moves p20_3Links p20_3Sample p20_3Tags
def p20_3RootAt (token : Nat) : Bool :=
  let s := rootState p20_3Stock 2 token
  !dagAllowedRoot p20_3Witnesses s.2.1 || dagLocal p20_3Mask p20_3Goal none (dagKnownCloses p20_3Goal p20_3Cuts) s ||
  dagRef 4 p20_3States p20_3Moves p20_3Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_3RootAll_0 : treeBlock 0 16 p20_3RootAt = true := by decide +kernel
theorem p20_3RootAll : treeBlock 0 16 p20_3RootAt = true := p20_3RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_3NodeAll_0 : treeBlock 0 4 p20_3Check = true := by decide +kernel
theorem p20_3NodeAll : treeBlock 0 4 p20_3Check = true := p20_3NodeAll_0
theorem p20_3Roots : dagCheckRoots p20_3Mask p20_3Goal none (dagKnownCloses p20_3Goal p20_3Cuts) p20_3Witnesses (dagRef 4 p20_3States p20_3Moves p20_3Links 0) p20_3Stock 2 = true := p20_3RootAll
theorem p20_3Known : Known p20_3Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_3Lower : Lower p20_3Mask p20_3Stock p20_3Goal 3 := by
  apply lowerDag _ _ _ _ p20_3Autos _ _ _ p20_3Known _ p20_3Roots p20_3NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p21_3Mask : Word := 0x3003003
abbrev p21_3Goal : Word := targetWord &&& p21_3Mask
def p21_3Stock := projectDAGStock p21_3Mask sBase [0, 2, 4, 6, 7]
def p21_3Fact : Bound := (p21_3Mask,p21_3Stock,4,p21_3Goal)
def p21_3Witnesses := unpackWitnesses p21_3Stock []
def p21_3Cuts : List Bound := [p5_3Fact, p20_3Fact]
def p21_3Links : DagLinks := dagLookupLinks 0xccc3 0x16990a 4 2 5 2 0 3
def p21_3Data : Forest := fun i => decodeNode 1 6 0x34914 i
def p21_3States := dagTrace p21_3Mask p21_3Stock 3 p21_3Data
def p21_3MoveCert : List (DagMoveRecord 256) := []
def p21_3Moves := dagMoves p21_3MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_3Autos : DagMovesOK p21_3Mask p21_3Goal 256 p21_3Moves := dagMovesOfCheck (by decide +kernel)
def p21_3Sample : DagSample := (0x68300001000301a01,4)
def p21_3Tags := dagTraceTags p21_3Mask 4 (dagTagBases p21_3Stock 0x5a0a5 0x96096 4) 3 p21_3Data
def p21_3Check := dagCheckNode p21_3Mask p21_3Goal none (dagKnownCloses p21_3Goal p21_3Cuts) 3 p21_3States p21_3Moves p21_3Links p21_3Sample p21_3Tags
def p21_3RootAt (token : Nat) : Bool :=
  let s := rootState p21_3Stock 3 token
  !dagAllowedRoot p21_3Witnesses s.2.1 || dagLocal p21_3Mask p21_3Goal none (dagKnownCloses p21_3Goal p21_3Cuts) s ||
  dagRef 3 p21_3States p21_3Moves p21_3Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_3RootAll_0 : treeBlock 0 32 p21_3RootAt = true := by decide +kernel
theorem p21_3RootAll : treeBlock 0 32 p21_3RootAt = true := p21_3RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_3NodeAll_0 : treeBlock 0 3 p21_3Check = true := by decide +kernel
theorem p21_3NodeAll : treeBlock 0 3 p21_3Check = true := p21_3NodeAll_0
theorem p21_3Roots : dagCheckRoots p21_3Mask p21_3Goal none (dagKnownCloses p21_3Goal p21_3Cuts) p21_3Witnesses (dagRef 3 p21_3States p21_3Moves p21_3Links 0) p21_3Stock 3 = true := p21_3RootAll
theorem p21_3Known : Known p21_3Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p20_3Lower) p5_3Lower)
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
    rcases h with rfl | rfl <;> decide +kernel

def p21_34Mask : Word := 0x22022022
abbrev p21_34Goal : Word := targetWord &&& p21_34Mask
def p21_34Stock := projectDAGStock p21_34Mask sBase [0, 2, 4, 7, 11]
def p21_34Fact : Bound := (p21_34Mask,p21_34Stock,4,p21_34Goal)
def p21_34Witnesses := unpackWitnesses p21_34Stock []
def p21_34Cuts : List Bound := [p5_34Fact]
def p21_34Links : DagLinks := dagLookupLinks 0x882 0x198b 4 2 5 2 0 3
def p21_34Data : Forest := fun i => decodeNode 1 6 0x996 i
def p21_34States := dagTrace p21_34Mask p21_34Stock 3 p21_34Data
def p21_34MoveCert : List (DagMoveRecord 256) := []
def p21_34Moves := dagMoves p21_34MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_34Autos : DagMovesOK p21_34Mask p21_34Goal 256 p21_34Moves := dagMovesOfCheck (by decide +kernel)
def p21_34Sample : DagSample := (0x68041a11028041a19,4)
def p21_34Tags := dagTraceTags p21_34Mask 4 (dagTagBases p21_34Stock 0x4b14a 0x2d0d2 4) 3 p21_34Data
def p21_34Check := dagCheckNode p21_34Mask p21_34Goal none (dagKnownCloses p21_34Goal p21_34Cuts) 2 p21_34States p21_34Moves p21_34Links p21_34Sample p21_34Tags
def p21_34RootAt (token : Nat) : Bool :=
  let s := rootState p21_34Stock 3 token
  !dagAllowedRoot p21_34Witnesses s.2.1 || dagLocal p21_34Mask p21_34Goal none (dagKnownCloses p21_34Goal p21_34Cuts) s ||
  dagRef 2 p21_34States p21_34Moves p21_34Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_34RootAll_0 : treeBlock 0 32 p21_34RootAt = true := by decide +kernel
theorem p21_34RootAll : treeBlock 0 32 p21_34RootAt = true := p21_34RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_34NodeAll_0 : treeBlock 0 2 p21_34Check = true := by decide +kernel
theorem p21_34NodeAll : treeBlock 0 2 p21_34Check = true := p21_34NodeAll_0
theorem p21_34Roots : dagCheckRoots p21_34Mask p21_34Goal none (dagKnownCloses p21_34Goal p21_34Cuts) p21_34Witnesses (dagRef 2 p21_34States p21_34Moves p21_34Links 0) p21_34Stock 3 = true := p21_34RootAll
theorem p21_34Known : Known p21_34Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p5_34Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_34Lower : Lower p21_34Mask p21_34Stock p21_34Goal 4 := by
  apply lowerDag _ _ _ _ p21_34Autos _ _ _ p21_34Known _ p21_34Roots p21_34NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p21_34Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p20_35Mask : Word := 0x23023000
abbrev p20_35Goal : Word := targetWord &&& p20_35Mask
def p20_35Stock := projectDAGStock p20_35Mask sBase [2, 4, 6, 7, 11]
def p20_35Fact : Bound := (p20_35Mask,p20_35Stock,4,p20_35Goal)
def p20_35Witnesses := unpackWitnesses p20_35Stock []
def p20_35Cuts : List Bound := [p20_3Fact]
def p20_35Links : DagLinks := dagLookupLinks 0x882 0x78d 4 2 4 2 0 3
def p20_35Data : Forest := fun i => decodeNode 1 5 0x39a i
def p20_35States := dagTrace p20_35Mask p20_35Stock 3 p20_35Data
def p20_35MoveCert : List (DagMoveRecord 256) := []
def p20_35Moves := dagMoves p20_35MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_35Autos : DagMovesOK p20_35Mask p20_35Goal 256 p20_35Moves := dagMovesOfCheck (by decide +kernel)
def p20_35Sample : DagSample := (0x68301a190c0301a11,4)
def p20_35Tags := dagTraceTags p20_35Mask 4 (dagTagBases p20_35Stock 0x14a4b 0xd22d 4) 3 p20_35Data
def p20_35Check := dagCheckNode p20_35Mask p20_35Goal none (dagKnownCloses p20_35Goal p20_35Cuts) 2 p20_35States p20_35Moves p20_35Links p20_35Sample p20_35Tags
def p20_35RootAt (token : Nat) : Bool :=
  let s := rootState p20_35Stock 3 token
  !dagAllowedRoot p20_35Witnesses s.2.1 || dagLocal p20_35Mask p20_35Goal none (dagKnownCloses p20_35Goal p20_35Cuts) s ||
  dagRef 2 p20_35States p20_35Moves p20_35Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_35RootAll_0 : treeBlock 0 32 p20_35RootAt = true := by decide +kernel
theorem p20_35RootAll : treeBlock 0 32 p20_35RootAt = true := p20_35RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_35NodeAll_0 : treeBlock 0 2 p20_35Check = true := by decide +kernel
theorem p20_35NodeAll : treeBlock 0 2 p20_35Check = true := p20_35NodeAll_0
theorem p20_35Roots : dagCheckRoots p20_35Mask p20_35Goal none (dagKnownCloses p20_35Goal p20_35Cuts) p20_35Witnesses (dagRef 2 p20_35States p20_35Moves p20_35Links 0) p20_35Stock 3 = true := p20_35RootAll
theorem p20_35Known : Known p20_35Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p20_3Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p20_35Lower : Lower p20_35Mask p20_35Stock p20_35Goal 4 := by
  apply lowerDag _ _ _ _ p20_35Autos _ _ _ p20_35Known _ p20_35Roots p20_35NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p20_35Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p21_35Mask : Word := 0x23023023
abbrev p21_35Goal : Word := targetWord &&& p21_35Mask
def p21_35Stock := projectDAGStock p21_35Mask sBase [0, 2, 4, 6, 7, 11]
def p21_35Fact : Bound := (p21_35Mask,p21_35Stock,6,p21_35Goal)
def p21_35Witnesses := unpackWitnesses p21_35Stock []
def p21_35Cuts : List Bound := [p21_3Fact, p5_35Fact, p21_34Fact, p20_35Fact, p5_3Fact, p20_3Fact, p5_34Fact]
def p21_35Links : DagLinks := dagLookupLinks 0x760ec1d83b0760ec1d83b0741dc7b0750ea0d41a8340e61cc198330660cc198320e21c4188300de1bc1782e0da1b41682c0d0498528621c02784f01b1b41680c85902c34c698101810 0x66c733c519034c414640d31051801cc0145e04af051731cbb145a046dc516314af1454cd2908140289d944cc72566923348c1444072166900347d8f3c0a5d652e3286c0f358d19650c6345d942c0a15654a3284c0ea4c751054801c3c1f9c0f8d07a603b2c1b940d8906a40331c178c0b8505a202b0c0f84078103a001b 11 5 11 6 0 6
def p21_35Data : Forest := fun i => decodeNode 6 17 0xc515834a814520a24050e628631428c511c5083344020200a106507b1c3d9a1ccd0d050681c359a180d0c63c58292d9492ca0903c4e3421940d8d046502028119506ca0303a1b1d041502070107e003e001e800ec006e0036001a800cc005e002e0016800ac003e001e000e8006c0 i
def p21_35States := dagTrace p21_35Mask p21_35Stock 5 p21_35Data
def p21_35MoveCert : List (DagMoveRecord 256) := []
def p21_35Moves := dagMoves p21_35MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_35Autos : DagMovesOK p21_35Mask p21_35Goal 256 p21_35Moves := dagMovesOfCheck (by decide +kernel)
def p21_35Sample : DagSample := (0xa0c0c004001d028440001068640a0100030301d0683030190c0301a01028741a11,15)
def p21_35Tags := dagTraceTags p21_35Mask 15 (dagTagBases p21_35Stock 0xc21a7148150494a454a504 0x2481022569b08160112dd82 15) 5 p21_35Data
def p21_35Check := dagCheckNode p21_35Mask p21_35Goal none (dagKnownCloses p21_35Goal p21_35Cuts) 52 p21_35States p21_35Moves p21_35Links p21_35Sample p21_35Tags
def p21_35RootAt (token : Nat) : Bool :=
  let s := rootState p21_35Stock 5 token
  !dagAllowedRoot p21_35Witnesses s.2.1 || dagLocal p21_35Mask p21_35Goal none (dagKnownCloses p21_35Goal p21_35Cuts) s ||
  dagRef 52 p21_35States p21_35Moves p21_35Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_35RootAll_0 : treeBlock 0 64 p21_35RootAt = true := by decide +kernel
theorem p21_35RootAll : treeBlock 0 64 p21_35RootAt = true := p21_35RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_35NodeAll_0 : treeBlock 0 16 p21_35Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_35NodeAll_16 : treeBlock 16 16 p21_35Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_35NodeAll_32 : treeBlock 32 16 p21_35Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_35NodeAll_48 : treeBlock 48 4 p21_35Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_35NodeAll_m1_0 : treeBlock 0 32 p21_35Check = true := @treeBlock_merge 0 16 16 p21_35Check p21_35NodeAll_0 p21_35NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_35NodeAll_m1_32 : treeBlock 32 20 p21_35Check = true := @treeBlock_merge 32 16 4 p21_35Check p21_35NodeAll_32 p21_35NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_35NodeAll_m2_0 : treeBlock 0 52 p21_35Check = true := @treeBlock_merge 0 32 20 p21_35Check p21_35NodeAll_m1_0 p21_35NodeAll_m1_32
theorem p21_35NodeAll : treeBlock 0 52 p21_35Check = true := p21_35NodeAll_m2_0
theorem p21_35Roots : dagCheckRoots p21_35Mask p21_35Goal none (dagKnownCloses p21_35Goal p21_35Cuts) p21_35Witnesses (dagRef 52 p21_35States p21_35Moves p21_35Links 0) p21_35Stock 5 = true := p21_35RootAll
theorem p21_35Known : Known p21_35Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p5_34Lower) p20_3Lower) p5_3Lower) p20_35Lower) p21_34Lower) p5_35Lower) p21_3Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p21_35Lower : Lower p21_35Mask p21_35Stock p21_35Goal 6 := by
  apply lowerDag _ _ _ _ p21_35Autos _ _ _ p21_35Known _ p21_35Roots p21_35NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p21_35Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p23_35Mask : Word := 0x230238e3
abbrev p23_35Goal : Word := targetWord &&& p23_35Mask
def p23_35Stock := projectDAGStock p23_35Mask sBase [0, 1, 2, 4, 6, 7, 11]
def p23_35Fact : Bound := (p23_35Mask,p23_35Stock,7,p23_35Goal)
def p23_35Witnesses := unpackWitnesses p23_35Stock []
def p23_35Cuts : List Bound := [p7_35Fact, p21_35Fact]
def p23_35Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p23_35Data : Forest := fun _ => (0,0)
def p23_35States := dagTrace p23_35Mask p23_35Stock 6 p23_35Data
def p23_35MoveCert : List (DagMoveRecord 256) := []
def p23_35Moves := dagMoves p23_35MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_35Autos : DagMovesOK p23_35Mask p23_35Goal 256 p23_35Moves := dagMovesOfCheck (by decide +kernel)
def p23_35Sample : DagSample := (0,0)
def p23_35Tags : Nat → List DagSignals := fun _ => []
def p23_35Check := dagCheckNode p23_35Mask p23_35Goal none (dagKnownCloses p23_35Goal p23_35Cuts) 0 p23_35States p23_35Moves p23_35Links p23_35Sample p23_35Tags
def p23_35RootAt (token : Nat) : Bool :=
  let s := rootState p23_35Stock 6 token
  !dagAllowedRoot p23_35Witnesses s.2.1 || dagLocal p23_35Mask p23_35Goal none (dagKnownCloses p23_35Goal p23_35Cuts) s ||
  dagRef 0 p23_35States p23_35Moves p23_35Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_35RootAll_0 : treeBlock 0 64 p23_35RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_35RootAll_64 : treeBlock 64 64 p23_35RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_35RootAll_m1_0 : treeBlock 0 128 p23_35RootAt = true := @treeBlock_merge 0 64 64 p23_35RootAt p23_35RootAll_0 p23_35RootAll_64
theorem p23_35RootAll : treeBlock 0 128 p23_35RootAt = true := p23_35RootAll_m1_0
theorem p23_35NodeAll : treeBlock 0 0 p23_35Check = true := rfl
theorem p23_35Roots : dagCheckRoots p23_35Mask p23_35Goal none (dagKnownCloses p23_35Goal p23_35Cuts) p23_35Witnesses (dagRef 0 p23_35States p23_35Moves p23_35Links 0) p23_35Stock 6 = true := p23_35RootAll
theorem p23_35Known : Known p23_35Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p21_35Lower) p7_35Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_35Lower : Lower p23_35Mask p23_35Stock p23_35Goal 7 := by
  apply lowerDag _ _ _ _ p23_35Autos _ _ _ p23_35Known _ p23_35Roots p23_35NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p23_35Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p31_35Mask : Word := 0x238e38e3
abbrev p31_35Goal : Word := targetWord &&& p31_35Mask
def p31_35Stock := projectDAGStock p31_35Mask sBase [0, 1, 2, 3, 4, 6, 7, 11]
def p31_35Fact : Bound := (p31_35Mask,p31_35Stock,8,p31_35Goal)
def p31_35Witnesses := unpackWitnesses p31_35Stock []
def p31_35Cuts : List Bound := [p15_35Fact, p23_35Fact]
def p31_35Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p31_35Data : Forest := fun _ => (0,0)
def p31_35States := dagTrace p31_35Mask p31_35Stock 7 p31_35Data
def p31_35MoveCert : List (DagMoveRecord 256) := []
def p31_35Moves := dagMoves p31_35MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_35Autos : DagMovesOK p31_35Mask p31_35Goal 256 p31_35Moves := dagMovesOfCheck (by decide +kernel)
def p31_35Sample : DagSample := (0,0)
def p31_35Tags : Nat → List DagSignals := fun _ => []
def p31_35Check := dagCheckNode p31_35Mask p31_35Goal none (dagKnownCloses p31_35Goal p31_35Cuts) 0 p31_35States p31_35Moves p31_35Links p31_35Sample p31_35Tags
def p31_35RootAt (token : Nat) : Bool :=
  let s := rootState p31_35Stock 7 token
  !dagAllowedRoot p31_35Witnesses s.2.1 || dagLocal p31_35Mask p31_35Goal none (dagKnownCloses p31_35Goal p31_35Cuts) s ||
  dagRef 0 p31_35States p31_35Moves p31_35Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_35RootAll_0 : treeBlock 0 64 p31_35RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_35RootAll_64 : treeBlock 64 64 p31_35RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_35RootAll_128 : treeBlock 128 64 p31_35RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_35RootAll_192 : treeBlock 192 64 p31_35RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_35RootAll_m1_0 : treeBlock 0 128 p31_35RootAt = true := @treeBlock_merge 0 64 64 p31_35RootAt p31_35RootAll_0 p31_35RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_35RootAll_m1_128 : treeBlock 128 128 p31_35RootAt = true := @treeBlock_merge 128 64 64 p31_35RootAt p31_35RootAll_128 p31_35RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_35RootAll_m2_0 : treeBlock 0 256 p31_35RootAt = true := @treeBlock_merge 0 128 128 p31_35RootAt p31_35RootAll_m1_0 p31_35RootAll_m1_128
theorem p31_35RootAll : treeBlock 0 256 p31_35RootAt = true := p31_35RootAll_m2_0
theorem p31_35NodeAll : treeBlock 0 0 p31_35Check = true := rfl
theorem p31_35Roots : dagCheckRoots p31_35Mask p31_35Goal none (dagKnownCloses p31_35Goal p31_35Cuts) p31_35Witnesses (dagRef 0 p31_35States p31_35Moves p31_35Links 0) p31_35Stock 7 = true := p31_35RootAll
theorem p31_35Known : Known p31_35Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p23_35Lower) p15_35Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_35Lower : Lower p31_35Mask p31_35Stock p31_35Goal 8 := by
  apply lowerDag _ _ _ _ p31_35Autos _ _ _ p31_35Known _ p31_35Roots p31_35NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p31_35Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p38_35Mask : Word := 0x8c00238c0
abbrev p38_35Goal : Word := targetWord &&& p38_35Mask
def p38_35Stock := projectDAGStock p38_35Mask sBase [1, 2, 5, 6, 7, 11]
def p38_35Fact : Bound := (p38_35Mask,p38_35Stock,5,p38_35Goal)
def p38_35Witnesses := unpackWitnesses p38_35Stock []
def p38_35Cuts : List Bound := [p6_35Fact]
def p38_35Links : DagLinks := dagLookupLinks 0x80e58a24081004 0xc146072e5103461da0cc85601b 7 3 10 3 0 4
def p38_35Data : Forest := fun i => decodeNode 3 13 0x3972881a40ec06602b00d8 i
def p38_35States := dagTrace p38_35Mask p38_35Stock 4 p38_35Data
def p38_35MoveCert : List (DagMoveRecord 256) := []
def p38_35Moves := dagMoves p38_35MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_35Autos : DagMovesOK p38_35Mask p38_35Goal 256 p38_35Moves := dagMovesOfCheck (by decide +kernel)
def p38_35Sample : DagSample := (0x46110f81c3c0c0681c3c06058181a11068301607,9)
def p38_35Tags := dagTraceTags p38_35Mask 9 (dagTagBases p38_35Stock 0x208a12d0028cb9 0x212a6287404c09 9) 4 p38_35Data
def p38_35Check := dagCheckNode p38_35Mask p38_35Goal none (dagKnownCloses p38_35Goal p38_35Cuts) 7 p38_35States p38_35Moves p38_35Links p38_35Sample p38_35Tags
def p38_35RootAt (token : Nat) : Bool :=
  let s := rootState p38_35Stock 4 token
  !dagAllowedRoot p38_35Witnesses s.2.1 || dagLocal p38_35Mask p38_35Goal none (dagKnownCloses p38_35Goal p38_35Cuts) s ||
  dagRef 7 p38_35States p38_35Moves p38_35Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_35RootAll_0 : treeBlock 0 64 p38_35RootAt = true := by decide +kernel
theorem p38_35RootAll : treeBlock 0 64 p38_35RootAt = true := p38_35RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_35NodeAll_0 : treeBlock 0 7 p38_35Check = true := by decide +kernel
theorem p38_35NodeAll : treeBlock 0 7 p38_35Check = true := p38_35NodeAll_0
theorem p38_35Roots : dagCheckRoots p38_35Mask p38_35Goal none (dagKnownCloses p38_35Goal p38_35Cuts) p38_35Witnesses (dagRef 7 p38_35States p38_35Moves p38_35Links 0) p38_35Stock 4 = true := p38_35RootAll
theorem p38_35Known : Known p38_35Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p6_35Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p38_35Lower : Lower p38_35Mask p38_35Stock p38_35Goal 5 := by
  apply lowerDag _ _ _ _ p38_35Autos _ _ _ p38_35Known _ p38_35Roots p38_35NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p38_35Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p35_35Mask : Word := 0x8c00008e3
abbrev p35_35Goal : Word := targetWord &&& p35_35Mask
def p35_35Stock := projectDAGStock p35_35Mask sBase [0, 1, 5, 6, 7, 11]
def p35_35Fact : Bound := (p35_35Mask,p35_35Stock,4,p35_35Goal)
def p35_35Witnesses := unpackWitnesses p35_35Stock []
def p35_35Cuts : List Bound := []
def p35_35Links : DagLinks := dagLookupLinks 0x119 0x1e1b 3 1 5 2 0 2
def p35_35Data : Forest := fun i => decodeNode 1 6 0xe76 i
def p35_35States := dagTrace p35_35Mask p35_35Stock 3 p35_35Data
def p35_35MoveCert : List (DagMoveRecord 256) := []
def p35_35Moves := dagMoves p35_35MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_35Autos : DagMovesOK p35_35Mask p35_35Goal 256 p35_35Moves := dagMovesOfCheck (by decide +kernel)
def p35_35Sample : DagSample := (0x1607000183e07058180001,5)
def p35_35Tags := dagTraceTags p35_35Mask 5 (dagTagBases p35_35Stock 0x15503c1 0x24449249 5) 3 p35_35Data
def p35_35Check := dagCheckNode p35_35Mask p35_35Goal none (dagKnownCloses p35_35Goal p35_35Cuts) 2 p35_35States p35_35Moves p35_35Links p35_35Sample p35_35Tags
def p35_35RootAt (token : Nat) : Bool :=
  let s := rootState p35_35Stock 3 token
  !dagAllowedRoot p35_35Witnesses s.2.1 || dagLocal p35_35Mask p35_35Goal none (dagKnownCloses p35_35Goal p35_35Cuts) s ||
  dagRef 2 p35_35States p35_35Moves p35_35Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_35RootAll_0 : treeBlock 0 64 p35_35RootAt = true := by decide +kernel
theorem p35_35RootAll : treeBlock 0 64 p35_35RootAt = true := p35_35RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_35NodeAll_0 : treeBlock 0 2 p35_35Check = true := by decide +kernel
theorem p35_35NodeAll : treeBlock 0 2 p35_35Check = true := p35_35NodeAll_0
theorem p35_35Roots : dagCheckRoots p35_35Mask p35_35Goal none (dagKnownCloses p35_35Goal p35_35Cuts) p35_35Witnesses (dagRef 2 p35_35States p35_35Moves p35_35Links 0) p35_35Stock 3 = true := p35_35RootAll
theorem p35_35Known : Known p35_35Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p35_35Lower : Lower p35_35Mask p35_35Stock p35_35Goal 4 := by
  apply lowerDag _ _ _ _ p35_35Autos _ _ _ p35_35Known _ p35_35Roots p35_35NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p39_35Mask : Word := 0x8c00238e3
abbrev p39_35Goal : Word := targetWord &&& p39_35Mask
def p39_35Stock := projectDAGStock p39_35Mask sBase [0, 1, 2, 5, 6, 7, 11]
def p39_35Fact : Bound := (p39_35Mask,p39_35Stock,7,p39_35Goal)
def p39_35Witnesses := unpackWitnesses p39_35Stock []
def p39_35Cuts : List Bound := [p38_35Fact, p7_35Fact, p6_35Fact, p5_35Fact, p35_35Fact]
def p39_35Links : DagLinks := dagLookupLinks 0xa60a60a60a60a42a40a40a40a40a40a40a40a40a31a03a00a009e29c29b19a19a09a09739439319219209209028f18d28c18b18928908908908908908908908908908908818628518508508418408408137e37597326f46a56826355f45a55645605515415315125014f14874714614604604514504504324214203f33e13e03e03e03c23c03b13a13a034634028c1bd10b04c004 0x3098e60010bc051640d2d00e58010be0557004abb185f01cbc05178072eb12d6329b2053598d2a99a5c034b80516cca2d994da029b465164cd2c01a59328ae66960ca2b81256328ac06954072a99455620a468130102300e5134096081140a19b1ad4336a666b40cd2701b4a0349203d100721009543289a0694d8d20820430287e02148caa8994d03289e06d2007a71944d03468c6b30caa5994ca3288206ad2501932049334900811d8d6319545329886510c0d6131a4134080660fc101e01a3b0287c050e40d1b808380287c050f64b1b3103c31e76628e80a9c80eb80086e050d80a1a814366286a050c58d19b1a3404064050c40a19c962f01c5c038b40719496b192c60c40bcca9718a2d0081f282b18d95b1aaa63452684a0d0539a0260424a080900a91814220121b8705e4d85c9a9892c42c6a818a8fb101e3363a65270c50d81b1a03432024330e0c49b0e9352f25859880a99b1432926628480d88815100121f8723b0e06c9b0c93517258298d84b14886200e628180a8281404012060ee0819c082b80037 12 4 12 7 0 5
def p39_35Data : Forest := fun i => decodeNode 7 19 0xc72f0085e01ca0039398965814493298a65110ca211944002480068d188181942a63452654a0ca5419428036506509c0d13995263294c65098cd12820256354865490ca521942403548c688cd0119982304046050724b0d98f1b314360546c074d8041b02834c504c0a098201092c1725a1a4b033100632a0c62818020331b0463508c6810d0821a084340080841010020150402808024118d41b15036200666c0cca4198a03036060680c0481c9b0292c04c4008cd81194823140406c080a8100902c3903870064d80c9a8192c02c6c058a40b100131402054040a0080901077000ce0015c001b80 i
def p39_35States := dagTrace p39_35Mask p39_35Stock 6 p39_35Data
def p39_35MoveCert : List (DagMoveRecord 256) := []
def p39_35Moves := dagMoves p39_35MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_35Autos : DagMovesOK p39_35Mask p39_35Goal 256 p39_35Moves := dagMovesOfCheck (by decide +kernel)
def p39_35Sample : DagSample := (0x301a010681c0a010281846110f01816110f8041607028440006068303c0c0f81c1a11000041606,18)
def p39_35Tags := dagTraceTags p39_35Mask 18 (dagTagBases p39_35Stock 0x148470c2a28710000214b42a5254202 0x7581608b208520686180240140660c2 18) 6 p39_35Data
def p39_35Check := dagCheckNode p39_35Mask p39_35Goal none (dagKnownCloses p39_35Goal p39_35Cuts) 98 p39_35States p39_35Moves p39_35Links p39_35Sample p39_35Tags
def p39_35RootAt (token : Nat) : Bool :=
  let s := rootState p39_35Stock 6 token
  !dagAllowedRoot p39_35Witnesses s.2.1 || dagLocal p39_35Mask p39_35Goal none (dagKnownCloses p39_35Goal p39_35Cuts) s ||
  dagRef 98 p39_35States p39_35Moves p39_35Links 0 token s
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_35NodeAll_0 : treeBlock 0 16 p39_35Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_35NodeAll_16 : treeBlock 16 16 p39_35Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_35NodeAll_32 : treeBlock 32 16 p39_35Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_35NodeAll_48 : treeBlock 48 16 p39_35Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_35NodeAll_64 : treeBlock 64 16 p39_35Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_35NodeAll_80 : treeBlock 80 16 p39_35Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_35NodeAll_96 : treeBlock 96 2 p39_35Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_35NodeAll_m1_0 : treeBlock 0 32 p39_35Check = true := @treeBlock_merge 0 16 16 p39_35Check p39_35NodeAll_0 p39_35NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_35NodeAll_m1_32 : treeBlock 32 32 p39_35Check = true := @treeBlock_merge 32 16 16 p39_35Check p39_35NodeAll_32 p39_35NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_35NodeAll_m1_64 : treeBlock 64 32 p39_35Check = true := @treeBlock_merge 64 16 16 p39_35Check p39_35NodeAll_64 p39_35NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_35NodeAll_m2_0 : treeBlock 0 64 p39_35Check = true := @treeBlock_merge 0 32 32 p39_35Check p39_35NodeAll_m1_0 p39_35NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_35NodeAll_m2_64 : treeBlock 64 34 p39_35Check = true := @treeBlock_merge 64 32 2 p39_35Check p39_35NodeAll_m1_64 p39_35NodeAll_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_35NodeAll_m3_0 : treeBlock 0 98 p39_35Check = true := @treeBlock_merge 0 64 34 p39_35Check p39_35NodeAll_m2_0 p39_35NodeAll_m2_64
theorem p39_35NodeAll : treeBlock 0 98 p39_35Check = true := p39_35NodeAll_m3_0
theorem p39_35Roots : dagCheckRoots p39_35Mask p39_35Goal none (dagKnownCloses p39_35Goal p39_35Cuts) p39_35Witnesses (dagRef 98 p39_35States p39_35Moves p39_35Links 0) p39_35Stock 6 = true := p39_35RootAll
theorem p39_35Known : Known p39_35Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p35_35Lower) p5_35Lower) p6_35Lower) p7_35Lower) p38_35Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p39_35Lower : Lower p39_35Mask p39_35Stock p39_35Goal 7 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p47_35Mask : Word := 0x8c08e38e3
abbrev p47_35Goal : Word := targetWord &&& p47_35Mask
def p47_35Stock := projectDAGStock p47_35Mask sBase [0, 1, 2, 3, 5, 6, 7, 11]
def p47_35Fact : Bound := (p47_35Mask,p47_35Stock,8,p47_35Goal)
def p47_35Witnesses := unpackWitnesses p47_35Stock []
def p47_35Cuts : List Bound := [p15_35Fact, p39_35Fact]
def p47_35Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p47_35Data : Forest := fun _ => (0,0)
def p47_35States := dagTrace p47_35Mask p47_35Stock 7 p47_35Data
def p47_35MoveCert : List (DagMoveRecord 256) := []
def p47_35Moves := dagMoves p47_35MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_35Autos : DagMovesOK p47_35Mask p47_35Goal 256 p47_35Moves := dagMovesOfCheck (by decide +kernel)
def p47_35Sample : DagSample := (0,0)
def p47_35Tags : Nat → List DagSignals := fun _ => []
def p47_35Check := dagCheckNode p47_35Mask p47_35Goal none (dagKnownCloses p47_35Goal p47_35Cuts) 0 p47_35States p47_35Moves p47_35Links p47_35Sample p47_35Tags
def p47_35RootAt (token : Nat) : Bool :=
  let s := rootState p47_35Stock 7 token
  !dagAllowedRoot p47_35Witnesses s.2.1 || dagLocal p47_35Mask p47_35Goal none (dagKnownCloses p47_35Goal p47_35Cuts) s ||
  dagRef 0 p47_35States p47_35Moves p47_35Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_35RootAll_0 : treeBlock 0 64 p47_35RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_35RootAll_64 : treeBlock 64 64 p47_35RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_35RootAll_128 : treeBlock 128 64 p47_35RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_35RootAll_192 : treeBlock 192 64 p47_35RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_35RootAll_m1_0 : treeBlock 0 128 p47_35RootAt = true := @treeBlock_merge 0 64 64 p47_35RootAt p47_35RootAll_0 p47_35RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_35RootAll_m1_128 : treeBlock 128 128 p47_35RootAt = true := @treeBlock_merge 128 64 64 p47_35RootAt p47_35RootAll_128 p47_35RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_35RootAll_m2_0 : treeBlock 0 256 p47_35RootAt = true := @treeBlock_merge 0 128 128 p47_35RootAt p47_35RootAll_m1_0 p47_35RootAll_m1_128
theorem p47_35RootAll : treeBlock 0 256 p47_35RootAt = true := p47_35RootAll_m2_0
theorem p47_35NodeAll : treeBlock 0 0 p47_35Check = true := rfl
theorem p47_35Roots : dagCheckRoots p47_35Mask p47_35Goal none (dagKnownCloses p47_35Goal p47_35Cuts) p47_35Witnesses (dagRef 0 p47_35States p47_35Moves p47_35Links 0) p47_35Stock 7 = true := p47_35RootAll
theorem p47_35Known : Known p47_35Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p39_35Lower) p15_35Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p47_35Lower : Lower p47_35Mask p47_35Stock p47_35Goal 8 := by
  apply lowerDag _ _ _ _ p47_35Autos _ _ _ p47_35Known _ p47_35Roots p47_35NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p47_35Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p63_35Mask : Word := 0x8e38e38e3
abbrev p63_35Goal : Word := targetWord &&& p63_35Mask
def p63_35Stock := projectDAGStock p63_35Mask sBase [0, 1, 2, 3, 4, 5, 6, 7, 11]
def p63_35Fact : Bound := (p63_35Mask,p63_35Stock,9,p63_35Goal)
def p63_35Witnesses := unpackWitnesses p63_35Stock []
def p63_35Cuts : List Bound := [p31_35Fact, p47_35Fact]
def p63_35Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p63_35Data : Forest := fun _ => (0,0)
def p63_35States := dagTrace p63_35Mask p63_35Stock 8 p63_35Data
def p63_35MoveCert : List (DagMoveRecord 256) := []
def p63_35Moves := dagMoves p63_35MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_35Autos : DagMovesOK p63_35Mask p63_35Goal 256 p63_35Moves := dagMovesOfCheck (by decide +kernel)
def p63_35Sample : DagSample := (0,0)
def p63_35Tags : Nat → List DagSignals := fun _ => []
def p63_35Check := dagCheckNode p63_35Mask p63_35Goal none (dagKnownCloses p63_35Goal p63_35Cuts) 0 p63_35States p63_35Moves p63_35Links p63_35Sample p63_35Tags
def p63_35RootAt (token : Nat) : Bool :=
  let s := rootState p63_35Stock 8 token
  !dagAllowedRoot p63_35Witnesses s.2.1 || dagLocal p63_35Mask p63_35Goal none (dagKnownCloses p63_35Goal p63_35Cuts) s ||
  dagRef 0 p63_35States p63_35Moves p63_35Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_35RootAll_0 : treeBlock 0 64 p63_35RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_35RootAll_64 : treeBlock 64 64 p63_35RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_35RootAll_128 : treeBlock 128 64 p63_35RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_35RootAll_192 : treeBlock 192 64 p63_35RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_35RootAll_256 : treeBlock 256 64 p63_35RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_35RootAll_320 : treeBlock 320 64 p63_35RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_35RootAll_384 : treeBlock 384 64 p63_35RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_35RootAll_448 : treeBlock 448 64 p63_35RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_35RootAll_m1_0 : treeBlock 0 128 p63_35RootAt = true := @treeBlock_merge 0 64 64 p63_35RootAt p63_35RootAll_0 p63_35RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_35RootAll_m1_128 : treeBlock 128 128 p63_35RootAt = true := @treeBlock_merge 128 64 64 p63_35RootAt p63_35RootAll_128 p63_35RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_35RootAll_m1_256 : treeBlock 256 128 p63_35RootAt = true := @treeBlock_merge 256 64 64 p63_35RootAt p63_35RootAll_256 p63_35RootAll_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_35RootAll_m1_384 : treeBlock 384 128 p63_35RootAt = true := @treeBlock_merge 384 64 64 p63_35RootAt p63_35RootAll_384 p63_35RootAll_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_35RootAll_m2_0 : treeBlock 0 256 p63_35RootAt = true := @treeBlock_merge 0 128 128 p63_35RootAt p63_35RootAll_m1_0 p63_35RootAll_m1_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_35RootAll_m2_256 : treeBlock 256 256 p63_35RootAt = true := @treeBlock_merge 256 128 128 p63_35RootAt p63_35RootAll_m1_256 p63_35RootAll_m1_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_35RootAll_m3_0 : treeBlock 0 512 p63_35RootAt = true := @treeBlock_merge 0 256 256 p63_35RootAt p63_35RootAll_m2_0 p63_35RootAll_m2_256
theorem p63_35RootAll : treeBlock 0 512 p63_35RootAt = true := p63_35RootAll_m3_0
theorem p63_35NodeAll : treeBlock 0 0 p63_35Check = true := rfl
theorem p63_35Roots : dagCheckRoots p63_35Mask p63_35Goal none (dagKnownCloses p63_35Goal p63_35Cuts) p63_35Witnesses (dagRef 0 p63_35States p63_35Moves p63_35Links 0) p63_35Stock 8 = true := p63_35RootAll
theorem p63_35Known : Known p63_35Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p47_35Lower) p31_35Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_35Lower : Lower p63_35Mask p63_35Stock p63_35Goal 9 := by
  apply lowerDag _ _ _ _ p63_35Autos _ _ _ p63_35Known _ p63_35Roots p63_35NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p63_35Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p6_36Mask : Word := 0x24900
abbrev p6_36Goal : Word := targetWord &&& p6_36Mask
def p6_36Stock := projectDAGStock p6_36Mask sBase [1, 2, 8, 11]
def p6_36Fact : Bound := (p6_36Mask,p6_36Stock,3,p6_36Goal)
def p6_36Witnesses := unpackWitnesses p6_36Stock []
def p6_36Cuts : List Bound := []
def p6_36Links : DagLinks := dagLookupLinks 0x20820804 0x74a4b05 6 3 4 3 0 4
def p6_36Data : Forest := fun i => decodeNode 1 5 0xa498a i
def p6_36States := dagTrace p6_36Mask p6_36Stock 2 p6_36Data
def p6_36MoveCert : List (DagMoveRecord 256) := []
def p6_36Moves := dagMoves p6_36MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6_36Autos : DagMovesOK p6_36Mask p6_36Goal 256 p6_36Moves := dagMovesOfCheck (by decide +kernel)
def p6_36Sample : DagSample := (0x70441608,2)
def p6_36Tags := dagTraceTags p6_36Mask 2 (dagTagBases p6_36Stock 0x99 0x69 2) 2 p6_36Data
def p6_36Check := dagCheckNode p6_36Mask p6_36Goal none (dagKnownCloses p6_36Goal p6_36Cuts) 4 p6_36States p6_36Moves p6_36Links p6_36Sample p6_36Tags
def p6_36RootAt (token : Nat) : Bool :=
  let s := rootState p6_36Stock 2 token
  !dagAllowedRoot p6_36Witnesses s.2.1 || dagLocal p6_36Mask p6_36Goal none (dagKnownCloses p6_36Goal p6_36Cuts) s ||
  dagRef 4 p6_36States p6_36Moves p6_36Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6_36RootAll_0 : treeBlock 0 16 p6_36RootAt = true := by decide +kernel
theorem p6_36RootAll : treeBlock 0 16 p6_36RootAt = true := p6_36RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6_36NodeAll_0 : treeBlock 0 4 p6_36Check = true := by decide +kernel
theorem p6_36NodeAll : treeBlock 0 4 p6_36Check = true := p6_36NodeAll_0
theorem p6_36Roots : dagCheckRoots p6_36Mask p6_36Goal none (dagKnownCloses p6_36Goal p6_36Cuts) p6_36Witnesses (dagRef 4 p6_36States p6_36Moves p6_36Links 0) p6_36Stock 2 = true := p6_36RootAll
theorem p6_36Known : Known p6_36Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6_36Lower : Lower p6_36Mask p6_36Stock p6_36Goal 3 := by
  apply lowerDag _ _ _ _ p6_36Autos _ _ _ p6_36Known _ p6_36Roots p6_36NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p10_36Mask : Word := 0x900900
abbrev p10_36Goal : Word := targetWord &&& p10_36Mask
def p10_36Stock := projectDAGStock p10_36Mask sBase [1, 3, 8, 11]
def p10_36Fact : Bound := (p10_36Mask,p10_36Stock,3,p10_36Goal)
def p10_36Witnesses := unpackWitnesses p10_36Stock []
def p10_36Cuts : List Bound := []
def p10_36Links : DagLinks := dagLookupLinks 0x20820804 0x74a4b05 6 3 4 3 0 4
def p10_36Data : Forest := fun i => decodeNode 1 5 0xa498a i
def p10_36States := dagTrace p10_36Mask p10_36Stock 2 p10_36Data
def p10_36MoveCert : List (DagMoveRecord 256) := []
def p10_36Moves := dagMoves p10_36MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_36Autos : DagMovesOK p10_36Mask p10_36Goal 256 p10_36Moves := dagMovesOfCheck (by decide +kernel)
def p10_36Sample : DagSample := (0xa05c1608,2)
def p10_36Tags := dagTraceTags p10_36Mask 2 (dagTagBases p10_36Stock 0x99 0x69 2) 2 p10_36Data
def p10_36Check := dagCheckNode p10_36Mask p10_36Goal none (dagKnownCloses p10_36Goal p10_36Cuts) 4 p10_36States p10_36Moves p10_36Links p10_36Sample p10_36Tags
def p10_36RootAt (token : Nat) : Bool :=
  let s := rootState p10_36Stock 2 token
  !dagAllowedRoot p10_36Witnesses s.2.1 || dagLocal p10_36Mask p10_36Goal none (dagKnownCloses p10_36Goal p10_36Cuts) s ||
  dagRef 4 p10_36States p10_36Moves p10_36Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_36RootAll_0 : treeBlock 0 16 p10_36RootAt = true := by decide +kernel
theorem p10_36RootAll : treeBlock 0 16 p10_36RootAt = true := p10_36RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_36NodeAll_0 : treeBlock 0 4 p10_36Check = true := by decide +kernel
theorem p10_36NodeAll : treeBlock 0 4 p10_36Check = true := p10_36NodeAll_0
theorem p10_36Roots : dagCheckRoots p10_36Mask p10_36Goal none (dagKnownCloses p10_36Goal p10_36Cuts) p10_36Witnesses (dagRef 4 p10_36States p10_36Moves p10_36Links 0) p10_36Stock 2 = true := p10_36RootAll
theorem p10_36Known : Known p10_36Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_36Lower : Lower p10_36Mask p10_36Stock p10_36Goal 3 := by
  apply lowerDag _ _ _ _ p10_36Autos _ _ _ p10_36Known _ p10_36Roots p10_36NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p14_36Mask : Word := 0x924900
abbrev p14_36Goal : Word := targetWord &&& p14_36Mask
def p14_36Stock := projectDAGStock p14_36Mask sBase [1, 2, 3, 8, 11]
def p14_36Fact : Bound := (p14_36Mask,p14_36Stock,4,p14_36Goal)
def p14_36Witnesses := unpackWitnesses p14_36Stock []
def p14_36Cuts : List Bound := [p6_36Fact, p10_36Fact]
def p14_36Links : DagLinks := dagLookupLinks 0xccc3 0x165889 4 2 5 2 0 3
def p14_36Data : Forest := fun i => decodeNode 1 6 0x32892 i
def p14_36States := dagTrace p14_36Mask p14_36Stock 3 p14_36Data
def p14_36MoveCert : List (DagMoveRecord 256) := []
def p14_36Moves := dagMoves p14_36MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_36Autos : DagMovesOK p14_36Mask p14_36Goal 256 p14_36Moves := dagMovesOfCheck (by decide +kernel)
def p14_36Sample : DagSample := (0x70441608070201611,4)
def p14_36Tags := dagTraceTags p14_36Mask 4 (dagTagBases p14_36Stock 0x96096 0x5a0a5 4) 3 p14_36Data
def p14_36Check := dagCheckNode p14_36Mask p14_36Goal none (dagKnownCloses p14_36Goal p14_36Cuts) 3 p14_36States p14_36Moves p14_36Links p14_36Sample p14_36Tags
def p14_36RootAt (token : Nat) : Bool :=
  let s := rootState p14_36Stock 3 token
  !dagAllowedRoot p14_36Witnesses s.2.1 || dagLocal p14_36Mask p14_36Goal none (dagKnownCloses p14_36Goal p14_36Cuts) s ||
  dagRef 3 p14_36States p14_36Moves p14_36Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_36RootAll_0 : treeBlock 0 32 p14_36RootAt = true := by decide +kernel
theorem p14_36RootAll : treeBlock 0 32 p14_36RootAt = true := p14_36RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_36NodeAll_0 : treeBlock 0 3 p14_36Check = true := by decide +kernel
theorem p14_36NodeAll : treeBlock 0 3 p14_36Check = true := p14_36NodeAll_0
theorem p14_36Roots : dagCheckRoots p14_36Mask p14_36Goal none (dagKnownCloses p14_36Goal p14_36Cuts) p14_36Witnesses (dagRef 3 p14_36States p14_36Moves p14_36Links 0) p14_36Stock 3 = true := p14_36RootAll
theorem p14_36Known : Known p14_36Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p10_36Lower) p6_36Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p14_36Lower : Lower p14_36Mask p14_36Stock p14_36Goal 4 := by
  apply lowerDag _ _ _ _ p14_36Autos _ _ _ p14_36Known _ p14_36Roots p14_36NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p14_36Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p6_38Mask : Word := 0x26980
abbrev p6_38Goal : Word := targetWord &&& p6_38Mask
def p6_38Stock := projectDAGStock p6_38Mask sBase [1, 2, 7, 8, 11]
def p6_38Fact : Bound := (p6_38Mask,p6_38Stock,4,p6_38Goal)
def p6_38Witnesses := unpackWitnesses p6_38Stock []
def p6_38Cuts : List Bound := [p6_34Fact, p6_36Fact]
def p6_38Links : DagLinks := dagLookupLinks 0xccc3 0x14d911 4 2 5 2 0 3
def p6_38Data : Forest := fun i => decodeNode 1 6 0x26922 i
def p6_38States := dagTrace p6_38Mask p6_38Stock 3 p6_38Data
def p6_38MoveCert : List (DagMoveRecord 256) := []
def p6_38Moves := dagMoves p6_38MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6_38Autos : DagMovesOK p6_38Mask p6_38Goal 256 p6_38Moves := dagMovesOfCheck (by decide +kernel)
def p6_38Sample : DagSample := (0x58441a07068441607,4)
def p6_38Tags := dagTraceTags p6_38Mask 4 (dagTagBases p6_38Stock 0xa05a5 0x90669 4) 3 p6_38Data
def p6_38Check := dagCheckNode p6_38Mask p6_38Goal none (dagKnownCloses p6_38Goal p6_38Cuts) 3 p6_38States p6_38Moves p6_38Links p6_38Sample p6_38Tags
def p6_38RootAt (token : Nat) : Bool :=
  let s := rootState p6_38Stock 3 token
  !dagAllowedRoot p6_38Witnesses s.2.1 || dagLocal p6_38Mask p6_38Goal none (dagKnownCloses p6_38Goal p6_38Cuts) s ||
  dagRef 3 p6_38States p6_38Moves p6_38Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6_38RootAll_0 : treeBlock 0 32 p6_38RootAt = true := by decide +kernel
theorem p6_38RootAll : treeBlock 0 32 p6_38RootAt = true := p6_38RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6_38NodeAll_0 : treeBlock 0 3 p6_38Check = true := by decide +kernel
theorem p6_38NodeAll : treeBlock 0 3 p6_38Check = true := p6_38NodeAll_0
theorem p6_38Roots : dagCheckRoots p6_38Mask p6_38Goal none (dagKnownCloses p6_38Goal p6_38Cuts) p6_38Witnesses (dagRef 3 p6_38States p6_38Moves p6_38Links 0) p6_38Stock 3 = true := p6_38RootAll
theorem p6_38Known : Known p6_38Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p6_36Lower) p6_34Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6_38Lower : Lower p6_38Mask p6_38Stock p6_38Goal 4 := by
  apply lowerDag _ _ _ _ p6_38Autos _ _ _ p6_38Known _ p6_38Roots p6_38NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p6_38Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p7_38Mask : Word := 0x269a6
abbrev p7_38Goal : Word := targetWord &&& p7_38Mask
def p7_38Stock := projectDAGStock p7_38Mask sBase [0, 1, 2, 7, 8, 11]
def p7_38Fact : Bound := (p7_38Mask,p7_38Stock,6,p7_38Goal)
def p7_38Witnesses := unpackWitnesses p7_38Stock []
def p7_38Cuts : List Bound := [p7_34Fact, p6_38Fact, p5_34Fact, p6_36Fact]
def p7_38Links : DagLinks := dagLookupLinks 0xa20a20a20a20a20a20a20a20a20a20a20a20a20a20a20a20a20a019e19a29629419219018e18e08e08e08e08e08e08e08c18a18a08a08818808618608608608608608037e17e07c17c07a17817807617417406866235e25c15825044c24c04633492c4282261222220201010 0x460288a65110ca218144263482c51018a1fb183e01c7a650f0049d98e3a01c74c50d9881b98a3900870038e0c75b8083701c6c050d98a1ab1e3463466c50c8d018820300345e650b80d1680e2c03456038a80a14b14283283ec549cc75318e2502a4863a8c0a9131421328400684a4b0fb101e31d28628740a8e00f1b01d3403858020c98e9802a2e05058048a98e9401226068498a4880f100281e07e380f8681e8c03b1606e280d8481a880330e05e180b828168402b0603e08078080e8001b 12 5 12 7 0 6
def p7_38Data : Forest := fun i => decodeNode 6 17 0x28d9946aca34051a634cf14678a32c61881cc1945e04a76393628840436c758038ae284b1e218d10c5083404020200d1065078343c0e1e0d0e0387028371418ca0c63a5b1c2c1516c74a05456282194100d08c403b1d1c150e078703a381c1d8e8c0a860503012198e8a048506826290c0f060a0107e003e001e800ec006e0036001a800cc005e002e0016800ac003e001e000e8006c0 i
def p7_38States := dagTrace p7_38Mask p7_38Stock 5 p7_38Data
def p7_38MoveCert : List (DagMoveRecord 256) := []
def p7_38Moves := dagMoves p7_38MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_38Autos : DagMovesOK p7_38Mask p7_38Goal 256 p7_38Moves := dagMovesOfCheck (by decide +kernel)
def p7_38Sample : DagSample := (0x411068200a08058041c01068441c08028040a110681c0401070441607058440408058201a01,17)
def p7_38Tags := dagTraceTags p7_38Mask 17 (dagTagBases p7_38Stock 0x21250c4061968c24a1892c3241 0xc63514644440a728440354344 17) 5 p7_38Data
def p7_38Check := dagCheckNode p7_38Mask p7_38Goal none (dagKnownCloses p7_38Goal p7_38Cuts) 71 p7_38States p7_38Moves p7_38Links p7_38Sample p7_38Tags
def p7_38RootAt (token : Nat) : Bool :=
  let s := rootState p7_38Stock 5 token
  !dagAllowedRoot p7_38Witnesses s.2.1 || dagLocal p7_38Mask p7_38Goal none (dagKnownCloses p7_38Goal p7_38Cuts) s ||
  dagRef 71 p7_38States p7_38Moves p7_38Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_38RootAll_0 : treeBlock 0 64 p7_38RootAt = true := by decide +kernel
theorem p7_38RootAll : treeBlock 0 64 p7_38RootAt = true := p7_38RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_38NodeAll_0 : treeBlock 0 16 p7_38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_38NodeAll_16 : treeBlock 16 16 p7_38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_38NodeAll_32 : treeBlock 32 16 p7_38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_38NodeAll_48 : treeBlock 48 16 p7_38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_38NodeAll_64 : treeBlock 64 7 p7_38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_38NodeAll_m1_0 : treeBlock 0 32 p7_38Check = true := @treeBlock_merge 0 16 16 p7_38Check p7_38NodeAll_0 p7_38NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_38NodeAll_m1_32 : treeBlock 32 32 p7_38Check = true := @treeBlock_merge 32 16 16 p7_38Check p7_38NodeAll_32 p7_38NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_38NodeAll_m2_0 : treeBlock 0 64 p7_38Check = true := @treeBlock_merge 0 32 32 p7_38Check p7_38NodeAll_m1_0 p7_38NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_38NodeAll_m3_0 : treeBlock 0 71 p7_38Check = true := @treeBlock_merge 0 64 7 p7_38Check p7_38NodeAll_m2_0 p7_38NodeAll_64
theorem p7_38NodeAll : treeBlock 0 71 p7_38Check = true := p7_38NodeAll_m3_0
theorem p7_38Roots : dagCheckRoots p7_38Mask p7_38Goal none (dagKnownCloses p7_38Goal p7_38Cuts) p7_38Witnesses (dagRef 71 p7_38States p7_38Moves p7_38Links 0) p7_38Stock 5 = true := p7_38RootAll
theorem p7_38Known : Known p7_38Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p6_36Lower) p5_34Lower) p6_38Lower) p7_34Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_38Lower : Lower p7_38Mask p7_38Stock p7_38Goal 6 := by
  apply lowerDag _ _ _ _ p7_38Autos _ _ _ p7_38Known _ p7_38Roots p7_38NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p7_38Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

def p10_38Mask : Word := 0x980980
abbrev p10_38Goal : Word := targetWord &&& p10_38Mask
def p10_38Stock := projectDAGStock p10_38Mask sBase [1, 3, 7, 8, 11]
def p10_38Fact : Bound := (p10_38Mask,p10_38Stock,4,p10_38Goal)
def p10_38Witnesses := unpackWitnesses p10_38Stock []
def p10_38Cuts : List Bound := [p10_34Fact, p10_36Fact]
def p10_38Links : DagLinks := dagLookupLinks 0xccc3 0x14d911 4 2 5 2 0 3
def p10_38Data : Forest := fun i => decodeNode 1 6 0x26922 i
def p10_38States := dagTrace p10_38Mask p10_38Stock 3 p10_38Data
def p10_38MoveCert : List (DagMoveRecord 256) := []
def p10_38Moves := dagMoves p10_38MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_38Autos : DagMovesOK p10_38Mask p10_38Goal 256 p10_38Moves := dagMovesOfCheck (by decide +kernel)
def p10_38Sample : DagSample := (0x585c26070985c1607,4)
def p10_38Tags := dagTraceTags p10_38Mask 4 (dagTagBases p10_38Stock 0xa05a5 0x90669 4) 3 p10_38Data
def p10_38Check := dagCheckNode p10_38Mask p10_38Goal none (dagKnownCloses p10_38Goal p10_38Cuts) 3 p10_38States p10_38Moves p10_38Links p10_38Sample p10_38Tags
def p10_38RootAt (token : Nat) : Bool :=
  let s := rootState p10_38Stock 3 token
  !dagAllowedRoot p10_38Witnesses s.2.1 || dagLocal p10_38Mask p10_38Goal none (dagKnownCloses p10_38Goal p10_38Cuts) s ||
  dagRef 3 p10_38States p10_38Moves p10_38Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_38RootAll_0 : treeBlock 0 32 p10_38RootAt = true := by decide +kernel
theorem p10_38RootAll : treeBlock 0 32 p10_38RootAt = true := p10_38RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_38NodeAll_0 : treeBlock 0 3 p10_38Check = true := by decide +kernel
theorem p10_38NodeAll : treeBlock 0 3 p10_38Check = true := p10_38NodeAll_0
theorem p10_38Roots : dagCheckRoots p10_38Mask p10_38Goal none (dagKnownCloses p10_38Goal p10_38Cuts) p10_38Witnesses (dagRef 3 p10_38States p10_38Moves p10_38Links 0) p10_38Stock 3 = true := p10_38RootAll
theorem p10_38Known : Known p10_38Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p10_36Lower) p10_34Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p10_38Lower : Lower p10_38Mask p10_38Stock p10_38Goal 4 := by
  apply lowerDag _ _ _ _ p10_38Autos _ _ _ p10_38Known _ p10_38Roots p10_38NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p10_38Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p11_38Mask : Word := 0x9809a6
abbrev p11_38Goal : Word := targetWord &&& p11_38Mask
def p11_38Stock := projectDAGStock p11_38Mask sBase [0, 1, 3, 7, 8, 11]
def p11_38Fact : Bound := (p11_38Mask,p11_38Stock,6,p11_38Goal)
def p11_38Witnesses := unpackWitnesses p11_38Stock []
def p11_38Cuts : List Bound := [p11_34Fact, p10_38Fact, p9_34Fact, p10_36Fact]
def p11_38Links : DagLinks := dagLookupLinks 0xa20a20a20a20a20a20a20a20a20a20a20a20a20a20a20a20a20a019e19a29629419219018e18e08e08e08e08e08e08e08c18a18a08a08818808618608608608608608037e17e07c17c07a17817807617417406866235e25c15825044c24c04633492c4282261222220201010 0x460288a65110ca218144263482c51018a1fb183e01c7a650f0049d98e3a01c74c50d9881b98a3900870038e0c75b8083701c6c050d98a1ab1e3463466c50c8d018820300345e650b80d1680e2c03456038a80a14b14283283ec549cc75318e2502a4863a8c0a9131421328400684a4b0fb101e31d28628740a8e00f1b01d3403858020c98e9802a2e05058048a98e9401226068498a4880f100281e07e380f8681e8c03b1606e280d8481a880330e05e180b828168402b0603e08078080e8001b 12 5 12 7 0 6
def p11_38Data : Forest := fun i => decodeNode 6 17 0x28d9946aca34051a634cf14678a32c61881cc1945e04a76393628840436c758038ae284b1e218d10c5083404020200d1065078343c0e1e0d0e0387028371418ca0c63a5b1c2c1516c74a05456282194100d08c403b1d1c150e078703a381c1d8e8c0a860503012198e8a048506826290c0f060a0107e003e001e800ec006e0036001a800cc005e002e0016800ac003e001e000e8006c0 i
def p11_38States := dagTrace p11_38Mask p11_38Stock 5 p11_38Data
def p11_38MoveCert : List (DagMoveRecord 256) := []
def p11_38Moves := dagMoves p11_38MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_38Autos : DagMovesOK p11_38Mask p11_38Goal 256 p11_38Moves := dagMovesOfCheck (by decide +kernel)
def p11_38Sample : DagSample := (0x417098200a080580428010985c2808028040a170981c04010a05c16070585c0408058202601,17)
def p11_38Tags := dagTraceTags p11_38Mask 17 (dagTagBases p11_38Stock 0x21250c4061968c24a1892c3241 0xc63514644440a728440354344 17) 5 p11_38Data
def p11_38Check := dagCheckNode p11_38Mask p11_38Goal none (dagKnownCloses p11_38Goal p11_38Cuts) 71 p11_38States p11_38Moves p11_38Links p11_38Sample p11_38Tags
def p11_38RootAt (token : Nat) : Bool :=
  let s := rootState p11_38Stock 5 token
  !dagAllowedRoot p11_38Witnesses s.2.1 || dagLocal p11_38Mask p11_38Goal none (dagKnownCloses p11_38Goal p11_38Cuts) s ||
  dagRef 71 p11_38States p11_38Moves p11_38Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_38RootAll_0 : treeBlock 0 64 p11_38RootAt = true := by decide +kernel
theorem p11_38RootAll : treeBlock 0 64 p11_38RootAt = true := p11_38RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_38NodeAll_0 : treeBlock 0 16 p11_38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_38NodeAll_16 : treeBlock 16 16 p11_38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_38NodeAll_32 : treeBlock 32 16 p11_38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_38NodeAll_48 : treeBlock 48 16 p11_38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_38NodeAll_64 : treeBlock 64 7 p11_38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_38NodeAll_m1_0 : treeBlock 0 32 p11_38Check = true := @treeBlock_merge 0 16 16 p11_38Check p11_38NodeAll_0 p11_38NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_38NodeAll_m1_32 : treeBlock 32 32 p11_38Check = true := @treeBlock_merge 32 16 16 p11_38Check p11_38NodeAll_32 p11_38NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_38NodeAll_m2_0 : treeBlock 0 64 p11_38Check = true := @treeBlock_merge 0 32 32 p11_38Check p11_38NodeAll_m1_0 p11_38NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_38NodeAll_m3_0 : treeBlock 0 71 p11_38Check = true := @treeBlock_merge 0 64 7 p11_38Check p11_38NodeAll_m2_0 p11_38NodeAll_64
theorem p11_38NodeAll : treeBlock 0 71 p11_38Check = true := p11_38NodeAll_m3_0
theorem p11_38Roots : dagCheckRoots p11_38Mask p11_38Goal none (dagKnownCloses p11_38Goal p11_38Cuts) p11_38Witnesses (dagRef 71 p11_38States p11_38Moves p11_38Links 0) p11_38Stock 5 = true := p11_38RootAll
theorem p11_38Known : Known p11_38Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p10_36Lower) p9_34Lower) p10_38Lower) p11_34Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_38Lower : Lower p11_38Mask p11_38Stock p11_38Goal 6 := by
  apply lowerDag _ _ _ _ p11_38Autos _ _ _ p11_38Known _ p11_38Roots p11_38NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p11_38Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

def p15_38Mask : Word := 0x9a69a6
abbrev p15_38Goal : Word := targetWord &&& p15_38Mask
def p15_38Stock := projectDAGStock p15_38Mask sBase [0, 1, 2, 3, 7, 8, 11]
def p15_38Fact : Bound := (p15_38Mask,p15_38Stock,7,p15_38Goal)
def p15_38Witnesses := unpackWitnesses p15_38Stock []
def p15_38Cuts : List Bound := [p15_34Fact, p13_34Fact, p14_34Fact, p14_36Fact, p7_38Fact, p11_38Fact]
def p15_38Links : DagLinks := dagLookupLinks 0x80808080726260525049482c2104 0xcc72c10ccaa810b0aa81c90a232b7c75b14504902831cc863114c033 8 3 10 4 0 4
def p15_38Data : Forest := fun i => decodeNode 4 14 0x32a80a981c60a132b2c74b14204882811cc063014c0330 i
def p15_38States := dagTrace p15_38Mask p15_38Stock 6 p15_38Data
def p15_38MoveCert : List (DagMoveRecord 256) := []
def p15_38Moves := dagMoves p15_38MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_38Autos : DagMovesOK p15_38Mask p15_38Goal 256 p15_38Moves := dagMovesOfCheck (by decide +kernel)
def p15_38Sample : DagSample := (0xa01070201c110102016070681c1608010041611068040a11,11)
def p15_38Tags := dagTraceTags p15_38Mask 11 (dagTagBases p15_38Stock 0x4154846a0004157840a 0x1155c4022000c882a489 11) 6 p15_38Data
def p15_38Check := dagCheckNode p15_38Mask p15_38Goal none (dagKnownCloses p15_38Goal p15_38Cuts) 13 p15_38States p15_38Moves p15_38Links p15_38Sample p15_38Tags
def p15_38RootAt (token : Nat) : Bool :=
  let s := rootState p15_38Stock 6 token
  !dagAllowedRoot p15_38Witnesses s.2.1 || dagLocal p15_38Mask p15_38Goal none (dagKnownCloses p15_38Goal p15_38Cuts) s ||
  dagRef 13 p15_38States p15_38Moves p15_38Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_38RootAll_0 : treeBlock 0 64 p15_38RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_38RootAll_64 : treeBlock 64 64 p15_38RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_38RootAll_m1_0 : treeBlock 0 128 p15_38RootAt = true := @treeBlock_merge 0 64 64 p15_38RootAt p15_38RootAll_0 p15_38RootAll_64
theorem p15_38RootAll : treeBlock 0 128 p15_38RootAt = true := p15_38RootAll_m1_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_38NodeAll_0 : treeBlock 0 13 p15_38Check = true := by decide +kernel
theorem p15_38NodeAll : treeBlock 0 13 p15_38Check = true := p15_38NodeAll_0
theorem p15_38Roots : dagCheckRoots p15_38Mask p15_38Goal none (dagKnownCloses p15_38Goal p15_38Cuts) p15_38Witnesses (dagRef 13 p15_38States p15_38Moves p15_38Links 0) p15_38Stock 6 = true := p15_38RootAll
theorem p15_38Known : Known p15_38Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p11_38Lower) p7_38Lower) p14_36Lower) p14_34Lower) p13_34Lower) p15_34Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_38Lower : Lower p15_38Mask p15_38Stock p15_38Goal 7 := by
  apply lowerDag _ _ _ _ p15_38Autos _ _ _ p15_38Known _ p15_38Roots p15_38NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p15_38Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p22_34Mask : Word := 0x22022880
abbrev p22_34Goal : Word := targetWord &&& p22_34Mask
def p22_34Stock := projectDAGStock p22_34Mask sBase [1, 2, 4, 7, 11]
def p22_34Fact : Bound := (p22_34Mask,p22_34Stock,4,p22_34Goal)
def p22_34Witnesses := unpackWitnesses p22_34Stock []
def p22_34Cuts : List Bound := [p6_34Fact]
def p22_34Links : DagLinks := dagLookupLinks 0x882 0x198b 4 2 5 2 0 3
def p22_34Data : Forest := fun i => decodeNode 1 6 0x996 i
def p22_34States := dagTrace p22_34Mask p22_34Stock 3 p22_34Data
def p22_34MoveCert : List (DagMoveRecord 256) := []
def p22_34Moves := dagMoves p22_34MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_34Autos : DagMovesOK p22_34Mask p22_34Goal 256 p22_34Moves := dagMovesOfCheck (by decide +kernel)
def p22_34Sample : DagSample := (0x681c1a110581c1a19,4)
def p22_34Tags := dagTraceTags p22_34Mask 4 (dagTagBases p22_34Stock 0x4b14a 0x2d0d2 4) 3 p22_34Data
def p22_34Check := dagCheckNode p22_34Mask p22_34Goal none (dagKnownCloses p22_34Goal p22_34Cuts) 2 p22_34States p22_34Moves p22_34Links p22_34Sample p22_34Tags
def p22_34RootAt (token : Nat) : Bool :=
  let s := rootState p22_34Stock 3 token
  !dagAllowedRoot p22_34Witnesses s.2.1 || dagLocal p22_34Mask p22_34Goal none (dagKnownCloses p22_34Goal p22_34Cuts) s ||
  dagRef 2 p22_34States p22_34Moves p22_34Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_34RootAll_0 : treeBlock 0 32 p22_34RootAt = true := by decide +kernel
theorem p22_34RootAll : treeBlock 0 32 p22_34RootAt = true := p22_34RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_34NodeAll_0 : treeBlock 0 2 p22_34Check = true := by decide +kernel
theorem p22_34NodeAll : treeBlock 0 2 p22_34Check = true := p22_34NodeAll_0
theorem p22_34Roots : dagCheckRoots p22_34Mask p22_34Goal none (dagKnownCloses p22_34Goal p22_34Cuts) p22_34Witnesses (dagRef 2 p22_34States p22_34Moves p22_34Links 0) p22_34Stock 3 = true := p22_34RootAll
theorem p22_34Known : Known p22_34Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p6_34Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_34Lower : Lower p22_34Mask p22_34Stock p22_34Goal 4 := by
  apply lowerDag _ _ _ _ p22_34Autos _ _ _ p22_34Known _ p22_34Roots p22_34NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p22_34Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p18_36Mask : Word := 0x24000900
abbrev p18_36Goal : Word := targetWord &&& p18_36Mask
def p18_36Stock := projectDAGStock p18_36Mask sBase [1, 4, 8, 11]
def p18_36Fact : Bound := (p18_36Mask,p18_36Stock,3,p18_36Goal)
def p18_36Witnesses := unpackWitnesses p18_36Stock []
def p18_36Cuts : List Bound := []
def p18_36Links : DagLinks := dagLookupLinks 0x20820804 0x74a4b05 6 3 4 3 0 4
def p18_36Data : Forest := fun i => decodeNode 1 5 0xa498a i
def p18_36States := dagTrace p18_36Mask p18_36Stock 2 p18_36Data
def p18_36MoveCert : List (DagMoveRecord 256) := []
def p18_36Moves := dagMoves p18_36MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p18_36Autos : DagMovesOK p18_36Mask p18_36Goal 256 p18_36Moves := dagMovesOfCheck (by decide +kernel)
def p18_36Sample : DagSample := (0xd0741608,2)
def p18_36Tags := dagTraceTags p18_36Mask 2 (dagTagBases p18_36Stock 0x99 0x69 2) 2 p18_36Data
def p18_36Check := dagCheckNode p18_36Mask p18_36Goal none (dagKnownCloses p18_36Goal p18_36Cuts) 4 p18_36States p18_36Moves p18_36Links p18_36Sample p18_36Tags
def p18_36RootAt (token : Nat) : Bool :=
  let s := rootState p18_36Stock 2 token
  !dagAllowedRoot p18_36Witnesses s.2.1 || dagLocal p18_36Mask p18_36Goal none (dagKnownCloses p18_36Goal p18_36Cuts) s ||
  dagRef 4 p18_36States p18_36Moves p18_36Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p18_36RootAll_0 : treeBlock 0 16 p18_36RootAt = true := by decide +kernel
theorem p18_36RootAll : treeBlock 0 16 p18_36RootAt = true := p18_36RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p18_36NodeAll_0 : treeBlock 0 4 p18_36Check = true := by decide +kernel
theorem p18_36NodeAll : treeBlock 0 4 p18_36Check = true := p18_36NodeAll_0
theorem p18_36Roots : dagCheckRoots p18_36Mask p18_36Goal none (dagKnownCloses p18_36Goal p18_36Cuts) p18_36Witnesses (dagRef 4 p18_36States p18_36Moves p18_36Links 0) p18_36Stock 2 = true := p18_36RootAll
theorem p18_36Known : Known p18_36Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p18_36Lower : Lower p18_36Mask p18_36Stock p18_36Goal 3 := by
  apply lowerDag _ _ _ _ p18_36Autos _ _ _ p18_36Known _ p18_36Roots p18_36NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p22_36Mask : Word := 0x24024900
abbrev p22_36Goal : Word := targetWord &&& p22_36Mask
def p22_36Stock := projectDAGStock p22_36Mask sBase [1, 2, 4, 8, 11]
def p22_36Fact : Bound := (p22_36Mask,p22_36Stock,4,p22_36Goal)
def p22_36Witnesses := unpackWitnesses p22_36Stock []
def p22_36Cuts : List Bound := [p6_36Fact, p18_36Fact]
def p22_36Links : DagLinks := dagLookupLinks 0xccc3 0x165889 4 2 5 2 0 3
def p22_36Data : Forest := fun i => decodeNode 1 6 0x32892 i
def p22_36States := dagTrace p22_36Mask p22_36Stock 3 p22_36Data
def p22_36MoveCert : List (DagMoveRecord 256) := []
def p22_36Moves := dagMoves p22_36MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_36Autos : DagMovesOK p22_36Mask p22_36Goal 256 p22_36Moves := dagMovesOfCheck (by decide +kernel)
def p22_36Sample : DagSample := (0x70441608070201611,4)
def p22_36Tags := dagTraceTags p22_36Mask 4 (dagTagBases p22_36Stock 0x96096 0x5a0a5 4) 3 p22_36Data
def p22_36Check := dagCheckNode p22_36Mask p22_36Goal none (dagKnownCloses p22_36Goal p22_36Cuts) 3 p22_36States p22_36Moves p22_36Links p22_36Sample p22_36Tags
def p22_36RootAt (token : Nat) : Bool :=
  let s := rootState p22_36Stock 3 token
  !dagAllowedRoot p22_36Witnesses s.2.1 || dagLocal p22_36Mask p22_36Goal none (dagKnownCloses p22_36Goal p22_36Cuts) s ||
  dagRef 3 p22_36States p22_36Moves p22_36Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_36RootAll_0 : treeBlock 0 32 p22_36RootAt = true := by decide +kernel
theorem p22_36RootAll : treeBlock 0 32 p22_36RootAt = true := p22_36RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_36NodeAll_0 : treeBlock 0 3 p22_36Check = true := by decide +kernel
theorem p22_36NodeAll : treeBlock 0 3 p22_36Check = true := p22_36NodeAll_0
theorem p22_36Roots : dagCheckRoots p22_36Mask p22_36Goal none (dagKnownCloses p22_36Goal p22_36Cuts) p22_36Witnesses (dagRef 3 p22_36States p22_36Moves p22_36Links 0) p22_36Stock 3 = true := p22_36RootAll
theorem p22_36Known : Known p22_36Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p18_36Lower) p6_36Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_36Lower : Lower p22_36Mask p22_36Stock p22_36Goal 4 := by
  apply lowerDag _ _ _ _ p22_36Autos _ _ _ p22_36Known _ p22_36Roots p22_36NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p22_36Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p18_38Mask : Word := 0x26000980
abbrev p18_38Goal : Word := targetWord &&& p18_38Mask
def p18_38Stock := projectDAGStock p18_38Mask sBase [1, 4, 7, 8, 11]
def p18_38Fact : Bound := (p18_38Mask,p18_38Stock,4,p18_38Goal)
def p18_38Witnesses := unpackWitnesses p18_38Stock []
def p18_38Cuts : List Bound := [p18_36Fact]
def p18_38Links : DagLinks := dagLookupLinks 0x882 0x1d19 4 2 5 2 0 3
def p18_38Data : Forest := fun i => decodeNode 1 6 0xd32 i
def p18_38States := dagTrace p18_38Mask p18_38Stock 3 p18_38Data
def p18_38MoveCert : List (DagMoveRecord 256) := []
def p18_38Moves := dagMoves p18_38MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p18_38Autos : DagMovesOK p18_38Mask p18_38Goal 256 p18_38Moves := dagMovesOfCheck (by decide +kernel)
def p18_38Sample : DagSample := (0x5820161d0d0201607,4)
def p18_38Tags := dagTraceTags p18_38Mask 4 (dagTagBases p18_38Stock 0x4a14b 0xd202d 4) 3 p18_38Data
def p18_38Check := dagCheckNode p18_38Mask p18_38Goal none (dagKnownCloses p18_38Goal p18_38Cuts) 2 p18_38States p18_38Moves p18_38Links p18_38Sample p18_38Tags
def p18_38RootAt (token : Nat) : Bool :=
  let s := rootState p18_38Stock 3 token
  !dagAllowedRoot p18_38Witnesses s.2.1 || dagLocal p18_38Mask p18_38Goal none (dagKnownCloses p18_38Goal p18_38Cuts) s ||
  dagRef 2 p18_38States p18_38Moves p18_38Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p18_38RootAll_0 : treeBlock 0 32 p18_38RootAt = true := by decide +kernel
theorem p18_38RootAll : treeBlock 0 32 p18_38RootAt = true := p18_38RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p18_38NodeAll_0 : treeBlock 0 2 p18_38Check = true := by decide +kernel
theorem p18_38NodeAll : treeBlock 0 2 p18_38Check = true := p18_38NodeAll_0
theorem p18_38Roots : dagCheckRoots p18_38Mask p18_38Goal none (dagKnownCloses p18_38Goal p18_38Cuts) p18_38Witnesses (dagRef 2 p18_38States p18_38Moves p18_38Links 0) p18_38Stock 3 = true := p18_38RootAll
theorem p18_38Known : Known p18_38Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p18_36Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p18_38Lower : Lower p18_38Mask p18_38Stock p18_38Goal 4 := by
  apply lowerDag _ _ _ _ p18_38Autos _ _ _ p18_38Known _ p18_38Roots p18_38NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p18_38Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p22_38Mask : Word := 0x26026980
abbrev p22_38Goal : Word := targetWord &&& p22_38Mask
def p22_38Stock := projectDAGStock p22_38Mask sBase [1, 2, 4, 7, 8, 11]
def p22_38Fact : Bound := (p22_38Mask,p22_38Stock,6,p22_38Goal)
def p22_38Witnesses := unpackWitnesses p22_38Stock []
def p22_38Cuts : List Bound := [p22_34Fact, p22_36Fact, p6_38Fact, p18_38Fact, p6_34Fact, p18_36Fact]
def p22_38Links : DagLinks := dagLookupLinks 0x3b0760ec1d83b0760ec1d83b0741e43c0751ea0d41a8340e80cc390720621c41806f0de0b83702e05c0b81702d0da0b03602c05049c328a21be37c0e0d91ae25c0a8921a2140280100010 0x680a320698834cf1a640d310518010c0145e072fc517011bb145ac52c021601eaf1a54cd2965140409d8e4ccd2565123348d94440721c6903287c143cca9d650e01d6d9534c71903ac3285c142cca9503aa32a4c0ea40711c50831c3c1f9c0f8d07a603b2c1b940d8906a40331c178c0b8505a202b0c0f84078103a001b 11 5 11 6 0 6
def p22_38Data : Forest := fun i => decodeNode 6 17 0xa2cc694834a414520a23c510628758a360793c68833441942010106387b3439941ccd0d650681c371a18ca0c050632a299414074a6544b1c240e92ca08050432a180e8cca8503a281c171408c70307e003e001e800ec006e0036001a800cc005e002e0016800ac003e001e000e8006c0 i
def p22_38States := dagTrace p22_38Mask p22_38Stock 5 p22_38Data
def p22_38MoveCert : List (DagMoveRecord 256) := []
def p22_38Moves := dagMoves p22_38MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_38Autos : DagMovesOK p22_38Mask p22_38Goal 256 p22_38Moves := dagMovesOfCheck (by decide +kernel)
def p22_38Sample : DagSample := (0x3411068201c190681c1c11058741a1107020341905820341d0d0201611068641607,15)
def p22_38Tags := dagTraceTags p22_38Mask 15 (dagTagBases p22_38Stock 0x238a20a83086494a28228a9 0x112d4d852050161ec10225 15) 5 p22_38Data
def p22_38Check := dagCheckNode p22_38Mask p22_38Goal none (dagKnownCloses p22_38Goal p22_38Cuts) 53 p22_38States p22_38Moves p22_38Links p22_38Sample p22_38Tags
def p22_38RootAt (token : Nat) : Bool :=
  let s := rootState p22_38Stock 5 token
  !dagAllowedRoot p22_38Witnesses s.2.1 || dagLocal p22_38Mask p22_38Goal none (dagKnownCloses p22_38Goal p22_38Cuts) s ||
  dagRef 53 p22_38States p22_38Moves p22_38Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_38RootAll_0 : treeBlock 0 64 p22_38RootAt = true := by decide +kernel
theorem p22_38RootAll : treeBlock 0 64 p22_38RootAt = true := p22_38RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_38NodeAll_0 : treeBlock 0 16 p22_38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_38NodeAll_16 : treeBlock 16 16 p22_38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_38NodeAll_32 : treeBlock 32 16 p22_38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_38NodeAll_48 : treeBlock 48 5 p22_38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_38NodeAll_m1_0 : treeBlock 0 32 p22_38Check = true := @treeBlock_merge 0 16 16 p22_38Check p22_38NodeAll_0 p22_38NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_38NodeAll_m1_32 : treeBlock 32 21 p22_38Check = true := @treeBlock_merge 32 16 5 p22_38Check p22_38NodeAll_32 p22_38NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_38NodeAll_m2_0 : treeBlock 0 53 p22_38Check = true := @treeBlock_merge 0 32 21 p22_38Check p22_38NodeAll_m1_0 p22_38NodeAll_m1_32
theorem p22_38NodeAll : treeBlock 0 53 p22_38Check = true := p22_38NodeAll_m2_0
theorem p22_38Roots : dagCheckRoots p22_38Mask p22_38Goal none (dagKnownCloses p22_38Goal p22_38Cuts) p22_38Witnesses (dagRef 53 p22_38States p22_38Moves p22_38Links 0) p22_38Stock 5 = true := p22_38RootAll
theorem p22_38Known : Known p22_38Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p18_36Lower) p6_34Lower) p18_38Lower) p6_38Lower) p22_36Lower) p22_34Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p22_38Lower : Lower p22_38Mask p22_38Stock p22_38Goal 6 := by
  apply lowerDag _ _ _ _ p22_38Autos _ _ _ p22_38Known _ p22_38Roots p22_38NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p22_38Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p23_38Mask : Word := 0x260269a6
abbrev p23_38Goal : Word := targetWord &&& p23_38Mask
def p23_38Stock := projectDAGStock p23_38Mask sBase [0, 1, 2, 4, 7, 8, 11]
def p23_38Fact : Bound := (p23_38Mask,p23_38Stock,7,p23_38Goal)
def p23_38Witnesses := unpackWitnesses p23_38Stock []
def p23_38Cuts : List Bound := [p7_38Fact, p22_38Fact]
def p23_38Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p23_38Data : Forest := fun _ => (0,0)
def p23_38States := dagTrace p23_38Mask p23_38Stock 6 p23_38Data
def p23_38MoveCert : List (DagMoveRecord 256) := []
def p23_38Moves := dagMoves p23_38MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_38Autos : DagMovesOK p23_38Mask p23_38Goal 256 p23_38Moves := dagMovesOfCheck (by decide +kernel)
def p23_38Sample : DagSample := (0,0)
def p23_38Tags : Nat → List DagSignals := fun _ => []
def p23_38Check := dagCheckNode p23_38Mask p23_38Goal none (dagKnownCloses p23_38Goal p23_38Cuts) 0 p23_38States p23_38Moves p23_38Links p23_38Sample p23_38Tags
def p23_38RootAt (token : Nat) : Bool :=
  let s := rootState p23_38Stock 6 token
  !dagAllowedRoot p23_38Witnesses s.2.1 || dagLocal p23_38Mask p23_38Goal none (dagKnownCloses p23_38Goal p23_38Cuts) s ||
  dagRef 0 p23_38States p23_38Moves p23_38Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_38RootAll_0 : treeBlock 0 64 p23_38RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_38RootAll_64 : treeBlock 64 64 p23_38RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_38RootAll_m1_0 : treeBlock 0 128 p23_38RootAt = true := @treeBlock_merge 0 64 64 p23_38RootAt p23_38RootAll_0 p23_38RootAll_64
theorem p23_38RootAll : treeBlock 0 128 p23_38RootAt = true := p23_38RootAll_m1_0
theorem p23_38NodeAll : treeBlock 0 0 p23_38Check = true := rfl
theorem p23_38Roots : dagCheckRoots p23_38Mask p23_38Goal none (dagKnownCloses p23_38Goal p23_38Cuts) p23_38Witnesses (dagRef 0 p23_38States p23_38Moves p23_38Links 0) p23_38Stock 6 = true := p23_38RootAll
theorem p23_38Known : Known p23_38Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p22_38Lower) p7_38Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_38Lower : Lower p23_38Mask p23_38Stock p23_38Goal 7 := by
  apply lowerDag _ _ _ _ p23_38Autos _ _ _ p23_38Known _ p23_38Roots p23_38NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p23_38Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p31_38Mask : Word := 0x269a69a6
abbrev p31_38Goal : Word := targetWord &&& p31_38Mask
def p31_38Stock := projectDAGStock p31_38Mask sBase [0, 1, 2, 3, 4, 7, 8, 11]
def p31_38Fact : Bound := (p31_38Mask,p31_38Stock,8,p31_38Goal)
def p31_38Witnesses := unpackWitnesses p31_38Stock []
def p31_38Cuts : List Bound := [p15_38Fact, p23_38Fact]
def p31_38Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p31_38Data : Forest := fun _ => (0,0)
def p31_38States := dagTrace p31_38Mask p31_38Stock 7 p31_38Data
def p31_38MoveCert : List (DagMoveRecord 256) := []
def p31_38Moves := dagMoves p31_38MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_38Autos : DagMovesOK p31_38Mask p31_38Goal 256 p31_38Moves := dagMovesOfCheck (by decide +kernel)
def p31_38Sample : DagSample := (0,0)
def p31_38Tags : Nat → List DagSignals := fun _ => []
def p31_38Check := dagCheckNode p31_38Mask p31_38Goal none (dagKnownCloses p31_38Goal p31_38Cuts) 0 p31_38States p31_38Moves p31_38Links p31_38Sample p31_38Tags
def p31_38RootAt (token : Nat) : Bool :=
  let s := rootState p31_38Stock 7 token
  !dagAllowedRoot p31_38Witnesses s.2.1 || dagLocal p31_38Mask p31_38Goal none (dagKnownCloses p31_38Goal p31_38Cuts) s ||
  dagRef 0 p31_38States p31_38Moves p31_38Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_38RootAll_0 : treeBlock 0 64 p31_38RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_38RootAll_64 : treeBlock 64 64 p31_38RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_38RootAll_128 : treeBlock 128 64 p31_38RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_38RootAll_192 : treeBlock 192 64 p31_38RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_38RootAll_m1_0 : treeBlock 0 128 p31_38RootAt = true := @treeBlock_merge 0 64 64 p31_38RootAt p31_38RootAll_0 p31_38RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_38RootAll_m1_128 : treeBlock 128 128 p31_38RootAt = true := @treeBlock_merge 128 64 64 p31_38RootAt p31_38RootAll_128 p31_38RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_38RootAll_m2_0 : treeBlock 0 256 p31_38RootAt = true := @treeBlock_merge 0 128 128 p31_38RootAt p31_38RootAll_m1_0 p31_38RootAll_m1_128
theorem p31_38RootAll : treeBlock 0 256 p31_38RootAt = true := p31_38RootAll_m2_0
theorem p31_38NodeAll : treeBlock 0 0 p31_38Check = true := rfl
theorem p31_38Roots : dagCheckRoots p31_38Mask p31_38Goal none (dagKnownCloses p31_38Goal p31_38Cuts) p31_38Witnesses (dagRef 0 p31_38States p31_38Moves p31_38Links 0) p31_38Stock 7 = true := p31_38RootAll
theorem p31_38Known : Known p31_38Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p23_38Lower) p15_38Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_38Lower : Lower p31_38Mask p31_38Stock p31_38Goal 8 := by
  apply lowerDag _ _ _ _ p31_38Autos _ _ _ p31_38Known _ p31_38Roots p31_38NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p31_38Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p50_38Mask : Word := 0x9a6000980
abbrev p50_38Goal : Word := targetWord &&& p50_38Mask
def p50_38Stock := projectDAGStock p50_38Mask sBase [1, 4, 5, 7, 8, 11]
def p50_38Fact : Bound := (p50_38Mask,p50_38Stock,5,p50_38Goal)
def p50_38Witnesses := unpackWitnesses p50_38Stock []
def p50_38Cuts : List Bound := [p18_38Fact]
def p50_38Links : DagLinks := dagLookupLinks 0x80e58a24081004 0xc146072e5103461da0cc85601b 7 3 10 3 0 4
def p50_38Data : Forest := fun i => decodeNode 3 13 0x3972881a40ec06602b00d8 i
def p50_38States := dagTrace p50_38Mask p50_38Stock 4 p50_38Data
def p50_38MoveCert : List (DagMoveRecord 256) := []
def p50_38Moves := dagMoves p50_38MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_38Autos : DagMovesOK p50_38Mask p50_38Goal 256 p50_38Moves := dagMovesOfCheck (by decide +kernel)
def p50_38Sample : DagSample := (0x461d100203e190d0203e070581c341d0d0641608,9)
def p50_38Tags := dagTraceTags p50_38Mask 9 (dagTagBases p50_38Stock 0x208a12d0028cb9 0x212a6287404c09 9) 4 p50_38Data
def p50_38Check := dagCheckNode p50_38Mask p50_38Goal none (dagKnownCloses p50_38Goal p50_38Cuts) 7 p50_38States p50_38Moves p50_38Links p50_38Sample p50_38Tags
def p50_38RootAt (token : Nat) : Bool :=
  let s := rootState p50_38Stock 4 token
  !dagAllowedRoot p50_38Witnesses s.2.1 || dagLocal p50_38Mask p50_38Goal none (dagKnownCloses p50_38Goal p50_38Cuts) s ||
  dagRef 7 p50_38States p50_38Moves p50_38Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_38RootAll_0 : treeBlock 0 64 p50_38RootAt = true := by decide +kernel
theorem p50_38RootAll : treeBlock 0 64 p50_38RootAt = true := p50_38RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_38NodeAll_0 : treeBlock 0 7 p50_38Check = true := by decide +kernel
theorem p50_38NodeAll : treeBlock 0 7 p50_38Check = true := p50_38NodeAll_0
theorem p50_38Roots : dagCheckRoots p50_38Mask p50_38Goal none (dagKnownCloses p50_38Goal p50_38Cuts) p50_38Witnesses (dagRef 7 p50_38States p50_38Moves p50_38Links 0) p50_38Stock 4 = true := p50_38RootAll
theorem p50_38Known : Known p50_38Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p18_38Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p50_38Lower : Lower p50_38Mask p50_38Stock p50_38Goal 5 := by
  apply lowerDag _ _ _ _ p50_38Autos _ _ _ p50_38Known _ p50_38Roots p50_38NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p50_38Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p52_38Mask : Word := 0x9a6026000
abbrev p52_38Goal : Word := targetWord &&& p52_38Mask
def p52_38Stock := projectDAGStock p52_38Mask sBase [2, 4, 5, 7, 8, 11]
def p52_38Fact : Bound := (p52_38Mask,p52_38Stock,4,p52_38Goal)
def p52_38Witnesses := unpackWitnesses p52_38Stock []
def p52_38Cuts : List Bound := []
def p52_38Links : DagLinks := dagLookupLinks 0x119 0x5c2b 3 1 6 2 0 2
def p52_38Data : Forest := fun i => decodeNode 1 7 0x1cd6 i
def p52_38States := dagTrace p52_38Mask p52_38Stock 3 p52_38Data
def p52_38MoveCert : List (DagMoveRecord 256) := []
def p52_38Moves := dagMoves p52_38MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p52_38Autos : DagMovesOK p52_38Mask p52_38Goal 256 p52_38Moves := dagMovesOfCheck (by decide +kernel)
def p52_38Sample : DagSample := (0x341d06864461d0d0641a11,5)
def p52_38Tags := dagTraceTags p52_38Mask 5 (dagTagBases p52_38Stock 0x2a0503c1 0x9249249 5) 3 p52_38Data
def p52_38Check := dagCheckNode p52_38Mask p52_38Goal none (dagKnownCloses p52_38Goal p52_38Cuts) 2 p52_38States p52_38Moves p52_38Links p52_38Sample p52_38Tags
def p52_38RootAt (token : Nat) : Bool :=
  let s := rootState p52_38Stock 3 token
  !dagAllowedRoot p52_38Witnesses s.2.1 || dagLocal p52_38Mask p52_38Goal none (dagKnownCloses p52_38Goal p52_38Cuts) s ||
  dagRef 2 p52_38States p52_38Moves p52_38Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p52_38RootAll_0 : treeBlock 0 64 p52_38RootAt = true := by decide +kernel
theorem p52_38RootAll : treeBlock 0 64 p52_38RootAt = true := p52_38RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p52_38NodeAll_0 : treeBlock 0 2 p52_38Check = true := by decide +kernel
theorem p52_38NodeAll : treeBlock 0 2 p52_38Check = true := p52_38NodeAll_0
theorem p52_38Roots : dagCheckRoots p52_38Mask p52_38Goal none (dagKnownCloses p52_38Goal p52_38Cuts) p52_38Witnesses (dagRef 2 p52_38States p52_38Moves p52_38Links 0) p52_38Stock 3 = true := p52_38RootAll
theorem p52_38Known : Known p52_38Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p52_38Lower : Lower p52_38Mask p52_38Stock p52_38Goal 4 := by
  apply lowerDag _ _ _ _ p52_38Autos _ _ _ p52_38Known _ p52_38Roots p52_38NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p54_38Mask : Word := 0x9a6026980
abbrev p54_38Goal : Word := targetWord &&& p54_38Mask
def p54_38Stock := projectDAGStock p54_38Mask sBase [1, 2, 4, 5, 7, 8, 11]
def p54_38Fact : Bound := (p54_38Mask,p54_38Stock,7,p54_38Goal)
def p54_38Witnesses := unpackWitnesses p54_38Stock []
def p54_38Cuts : List Bound := [p50_38Fact, p22_38Fact, p18_38Fact, p6_38Fact, p52_38Fact]
def p54_38Links : DagLinks := dagLookupLinks 0xa60a60a60a60a60a42a40a40a40a40a40a40a40a22a11a019f19e19d19c19a29a09a09a09a09a09a09919639429319038d38b28928908908908908908908908908818718708708528418408408408408227e47957727256e46956546235f35695425315215114a74914814804714434404404314303d63d03b23b03a13a039138138037137037035234134034028c1bd0fc04b004 0x3080e60010bf261780d2e81a5b034b4069640d2fb1a58034be6615c0d2e80e58028b20395c042f00f5b012ba0397189ab18ed801dacc5154ca2d8145a31db203b60ca2b81456034aa069580a2a80e55620a665118102719a503289a63914102a1955231e9806d240d6201a5332886080d98a67194cb0369006b080d1b49a35634a4669041028b14d03299406d1c0d6001a4f63c9cc6934cd1f8204c32896051280724b1a483348e650c98a6319545329886510c0aa10144101e80038fc049e1943931c7c638e8c71f18e2f92c7ac40f0ca5d98f3a31470054dc021c99a3801c6e038d8cd1a9943204066638d64b56c963462066628c40a980043292c62038c007179942d3285c650bd8a171942d6343126ab18d95b1aaa6345266ca0cd13995263284a63c901091820a20401b8705a4d85c9a9792c42c6a818a8fb101e32a3a65070c78d81b1a02932010630e4661c179361d26a5a4b0ab101432a2665048c78881b100291e0103b0e06c9b0c93517258298d84b14886200e66c18ca8298f04008060ee0819c082b80037 12 4 12 7 0 5
def p54_38Data : Forest := fun i => decodeNode 7 19 0x72e8085d3309c03d140722313430288463b0407609944002880050cd88191952b32854668a18a53994a763c4cc6898cd13194250284a038958d1219a24328486548cca519942302a460508c079180e23012466387d880f1949e31e3c62878cd0e80e1c01c34668664b4a310143142925848070900e1062810650218d03b1b0463508c6810cd8219a0432a0865010c7820210404108080118d41b1503620066540cca0198f03036060520c0201e1c8293605258098801195023280463c080d810148200805870064d80c9a8192c02c6c058a40b10013360265404c78080401077000ce0015c001b80 i
def p54_38States := dagTrace p54_38Mask p54_38Stock 6 p54_38Data
def p54_38MoveCert : List (DagMoveRecord 256) := []
def p54_38Moves := dagMoves p54_38MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_38Autos : DagMovesOK p54_38Mask p54_38Goal 256 p54_38Moves := dagMovesOfCheck (by decide +kernel)
def p54_38Sample : DagSample := (0x681c1611058741c110706440080f864340811844341d070201a190581c3e07118741608068443419,18)
def p54_38Tags := dagTraceTags p54_38Mask 18 (dagTagBases p54_38Stock 0x1c30a05212287100000a9495080a14b4 0x1822c1d6060852068600501983098024 18) 6 p54_38Data
def p54_38Check := dagCheckNode p54_38Mask p54_38Goal none (dagKnownCloses p54_38Goal p54_38Cuts) 98 p54_38States p54_38Moves p54_38Links p54_38Sample p54_38Tags
def p54_38RootAt (token : Nat) : Bool :=
  let s := rootState p54_38Stock 6 token
  !dagAllowedRoot p54_38Witnesses s.2.1 || dagLocal p54_38Mask p54_38Goal none (dagKnownCloses p54_38Goal p54_38Cuts) s ||
  dagRef 98 p54_38States p54_38Moves p54_38Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_38RootAll_0 : treeBlock 0 64 p54_38RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_38RootAll_64 : treeBlock 64 64 p54_38RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_38RootAll_m1_0 : treeBlock 0 128 p54_38RootAt = true := @treeBlock_merge 0 64 64 p54_38RootAt p54_38RootAll_0 p54_38RootAll_64
theorem p54_38RootAll : treeBlock 0 128 p54_38RootAt = true := p54_38RootAll_m1_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_38NodeAll_0 : treeBlock 0 16 p54_38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_38NodeAll_16 : treeBlock 16 16 p54_38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_38NodeAll_32 : treeBlock 32 16 p54_38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_38NodeAll_48 : treeBlock 48 16 p54_38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_38NodeAll_64 : treeBlock 64 16 p54_38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_38NodeAll_80 : treeBlock 80 16 p54_38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_38NodeAll_96 : treeBlock 96 2 p54_38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_38NodeAll_m1_0 : treeBlock 0 32 p54_38Check = true := @treeBlock_merge 0 16 16 p54_38Check p54_38NodeAll_0 p54_38NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_38NodeAll_m1_32 : treeBlock 32 32 p54_38Check = true := @treeBlock_merge 32 16 16 p54_38Check p54_38NodeAll_32 p54_38NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_38NodeAll_m1_64 : treeBlock 64 32 p54_38Check = true := @treeBlock_merge 64 16 16 p54_38Check p54_38NodeAll_64 p54_38NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_38NodeAll_m2_0 : treeBlock 0 64 p54_38Check = true := @treeBlock_merge 0 32 32 p54_38Check p54_38NodeAll_m1_0 p54_38NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_38NodeAll_m2_64 : treeBlock 64 34 p54_38Check = true := @treeBlock_merge 64 32 2 p54_38Check p54_38NodeAll_m1_64 p54_38NodeAll_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_38NodeAll_m3_0 : treeBlock 0 98 p54_38Check = true := @treeBlock_merge 0 64 34 p54_38Check p54_38NodeAll_m2_0 p54_38NodeAll_m2_64
theorem p54_38NodeAll : treeBlock 0 98 p54_38Check = true := p54_38NodeAll_m3_0
theorem p54_38Roots : dagCheckRoots p54_38Mask p54_38Goal none (dagKnownCloses p54_38Goal p54_38Cuts) p54_38Witnesses (dagRef 98 p54_38States p54_38Moves p54_38Links 0) p54_38Stock 6 = true := p54_38RootAll
theorem p54_38Known : Known p54_38Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p52_38Lower) p6_38Lower) p18_38Lower) p22_38Lower) p50_38Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p54_38Lower : Lower p54_38Mask p54_38Stock p54_38Goal 7 := by
  apply lowerDag _ _ _ _ p54_38Autos _ _ _ p54_38Known _ p54_38Roots p54_38NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p54_38Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p55_38Mask : Word := 0x9a60269a6
abbrev p55_38Goal : Word := targetWord &&& p55_38Mask
def p55_38Stock := projectDAGStock p55_38Mask sBase [0, 1, 2, 4, 5, 7, 8, 11]
def p55_38Fact : Bound := (p55_38Mask,p55_38Stock,8,p55_38Goal)
def p55_38Witnesses := unpackWitnesses p55_38Stock []
def p55_38Cuts : List Bound := [p23_38Fact, p54_38Fact]
def p55_38Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p55_38Data : Forest := fun _ => (0,0)
def p55_38States := dagTrace p55_38Mask p55_38Stock 7 p55_38Data
def p55_38MoveCert : List (DagMoveRecord 256) := []
def p55_38Moves := dagMoves p55_38MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p55_38Autos : DagMovesOK p55_38Mask p55_38Goal 256 p55_38Moves := dagMovesOfCheck (by decide +kernel)
def p55_38Sample : DagSample := (0,0)
def p55_38Tags : Nat → List DagSignals := fun _ => []
def p55_38Check := dagCheckNode p55_38Mask p55_38Goal none (dagKnownCloses p55_38Goal p55_38Cuts) 0 p55_38States p55_38Moves p55_38Links p55_38Sample p55_38Tags
def p55_38RootAt (token : Nat) : Bool :=
  let s := rootState p55_38Stock 7 token
  !dagAllowedRoot p55_38Witnesses s.2.1 || dagLocal p55_38Mask p55_38Goal none (dagKnownCloses p55_38Goal p55_38Cuts) s ||
  dagRef 0 p55_38States p55_38Moves p55_38Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p55_38RootAll_0 : treeBlock 0 64 p55_38RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p55_38RootAll_64 : treeBlock 64 64 p55_38RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p55_38RootAll_128 : treeBlock 128 64 p55_38RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p55_38RootAll_192 : treeBlock 192 64 p55_38RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p55_38RootAll_m1_0 : treeBlock 0 128 p55_38RootAt = true := @treeBlock_merge 0 64 64 p55_38RootAt p55_38RootAll_0 p55_38RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p55_38RootAll_m1_128 : treeBlock 128 128 p55_38RootAt = true := @treeBlock_merge 128 64 64 p55_38RootAt p55_38RootAll_128 p55_38RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p55_38RootAll_m2_0 : treeBlock 0 256 p55_38RootAt = true := @treeBlock_merge 0 128 128 p55_38RootAt p55_38RootAll_m1_0 p55_38RootAll_m1_128
theorem p55_38RootAll : treeBlock 0 256 p55_38RootAt = true := p55_38RootAll_m2_0
theorem p55_38NodeAll : treeBlock 0 0 p55_38Check = true := rfl
theorem p55_38Roots : dagCheckRoots p55_38Mask p55_38Goal none (dagKnownCloses p55_38Goal p55_38Cuts) p55_38Witnesses (dagRef 0 p55_38States p55_38Moves p55_38Links 0) p55_38Stock 7 = true := p55_38RootAll
theorem p55_38Known : Known p55_38Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p54_38Lower) p23_38Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p55_38Lower : Lower p55_38Mask p55_38Stock p55_38Goal 8 := by
  apply lowerDag _ _ _ _ p55_38Autos _ _ _ p55_38Known _ p55_38Roots p55_38NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p55_38Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p63_38Mask : Word := 0x9a69a69a6
abbrev p63_38Goal : Word := targetWord &&& p63_38Mask
def p63_38Stock := projectDAGStock p63_38Mask sBase [0, 1, 2, 3, 4, 5, 7, 8, 11]
def p63_38Fact : Bound := (p63_38Mask,p63_38Stock,9,p63_38Goal)
def p63_38Witnesses := unpackWitnesses p63_38Stock []
def p63_38Cuts : List Bound := [p31_38Fact, p55_38Fact]
def p63_38Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p63_38Data : Forest := fun _ => (0,0)
def p63_38States := dagTrace p63_38Mask p63_38Stock 8 p63_38Data
def p63_38MoveCert : List (DagMoveRecord 256) := []
def p63_38Moves := dagMoves p63_38MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_38Autos : DagMovesOK p63_38Mask p63_38Goal 256 p63_38Moves := dagMovesOfCheck (by decide +kernel)
def p63_38Sample : DagSample := (0,0)
def p63_38Tags : Nat → List DagSignals := fun _ => []
def p63_38Check := dagCheckNode p63_38Mask p63_38Goal none (dagKnownCloses p63_38Goal p63_38Cuts) 0 p63_38States p63_38Moves p63_38Links p63_38Sample p63_38Tags
def p63_38RootAt (token : Nat) : Bool :=
  let s := rootState p63_38Stock 8 token
  !dagAllowedRoot p63_38Witnesses s.2.1 || dagLocal p63_38Mask p63_38Goal none (dagKnownCloses p63_38Goal p63_38Cuts) s ||
  dagRef 0 p63_38States p63_38Moves p63_38Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_38RootAll_0 : treeBlock 0 64 p63_38RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_38RootAll_64 : treeBlock 64 64 p63_38RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_38RootAll_128 : treeBlock 128 64 p63_38RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_38RootAll_192 : treeBlock 192 64 p63_38RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_38RootAll_256 : treeBlock 256 64 p63_38RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_38RootAll_320 : treeBlock 320 64 p63_38RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_38RootAll_384 : treeBlock 384 64 p63_38RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_38RootAll_448 : treeBlock 448 64 p63_38RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_38RootAll_m1_0 : treeBlock 0 128 p63_38RootAt = true := @treeBlock_merge 0 64 64 p63_38RootAt p63_38RootAll_0 p63_38RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_38RootAll_m1_128 : treeBlock 128 128 p63_38RootAt = true := @treeBlock_merge 128 64 64 p63_38RootAt p63_38RootAll_128 p63_38RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_38RootAll_m1_256 : treeBlock 256 128 p63_38RootAt = true := @treeBlock_merge 256 64 64 p63_38RootAt p63_38RootAll_256 p63_38RootAll_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_38RootAll_m1_384 : treeBlock 384 128 p63_38RootAt = true := @treeBlock_merge 384 64 64 p63_38RootAt p63_38RootAll_384 p63_38RootAll_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_38RootAll_m2_0 : treeBlock 0 256 p63_38RootAt = true := @treeBlock_merge 0 128 128 p63_38RootAt p63_38RootAll_m1_0 p63_38RootAll_m1_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_38RootAll_m2_256 : treeBlock 256 256 p63_38RootAt = true := @treeBlock_merge 256 128 128 p63_38RootAt p63_38RootAll_m1_256 p63_38RootAll_m1_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_38RootAll_m3_0 : treeBlock 0 512 p63_38RootAt = true := @treeBlock_merge 0 256 256 p63_38RootAt p63_38RootAll_m2_0 p63_38RootAll_m2_256
theorem p63_38RootAll : treeBlock 0 512 p63_38RootAt = true := p63_38RootAll_m3_0
theorem p63_38NodeAll : treeBlock 0 0 p63_38Check = true := rfl
theorem p63_38Roots : dagCheckRoots p63_38Mask p63_38Goal none (dagKnownCloses p63_38Goal p63_38Cuts) p63_38Witnesses (dagRef 0 p63_38States p63_38Moves p63_38Links 0) p63_38Stock 8 = true := p63_38RootAll
theorem p63_38Known : Known p63_38Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p55_38Lower) p31_38Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_38Lower : Lower p63_38Mask p63_38Stock p63_38Goal 9 := by
  apply lowerDag _ _ _ _ p63_38Autos _ _ _ p63_38Known _ p63_38Roots p63_38NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p63_38Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p63_39Mask : Word := 0x9e79e79e7
abbrev p63_39Goal : Word := targetWord &&& p63_39Mask
def p63_39Stock := projectDAGStock p63_39Mask sBase [0, 1, 2, 3, 4, 5, 6, 7, 8, 11]
def p63_39Fact : Bound := (p63_39Mask,p63_39Stock,10,p63_39Goal)
def p63_39Witnesses := unpackWitnesses p63_39Stock []
def p63_39Cuts : List Bound := [p63_35Fact, p63_38Fact]
def p63_39Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p63_39Data : Forest := fun _ => (0,0)
def p63_39States := dagTrace p63_39Mask p63_39Stock 9 p63_39Data
def p63_39MoveCert : List (DagMoveRecord 256) := []
def p63_39Moves := dagMoves p63_39MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_39Autos : DagMovesOK p63_39Mask p63_39Goal 256 p63_39Moves := dagMovesOfCheck (by decide +kernel)
def p63_39Sample : DagSample := (0,0)
def p63_39Tags : Nat → List DagSignals := fun _ => []
def p63_39Check := dagCheckNode p63_39Mask p63_39Goal none (dagKnownCloses p63_39Goal p63_39Cuts) 0 p63_39States p63_39Moves p63_39Links p63_39Sample p63_39Tags
def p63_39RootAt (token : Nat) : Bool :=
  let s := rootState p63_39Stock 9 token
  !dagAllowedRoot p63_39Witnesses s.2.1 || dagLocal p63_39Mask p63_39Goal none (dagKnownCloses p63_39Goal p63_39Cuts) s ||
  dagRef 0 p63_39States p63_39Moves p63_39Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_39RootAll_0 : treeBlock 0 64 p63_39RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_39RootAll_64 : treeBlock 64 64 p63_39RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_39RootAll_128 : treeBlock 128 64 p63_39RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_39RootAll_192 : treeBlock 192 64 p63_39RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_39RootAll_256 : treeBlock 256 64 p63_39RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_39RootAll_320 : treeBlock 320 64 p63_39RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_39RootAll_384 : treeBlock 384 64 p63_39RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_39RootAll_448 : treeBlock 448 64 p63_39RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_39RootAll_512 : treeBlock 512 64 p63_39RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_39RootAll_576 : treeBlock 576 64 p63_39RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_39RootAll_640 : treeBlock 640 64 p63_39RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_39RootAll_704 : treeBlock 704 64 p63_39RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_39RootAll_768 : treeBlock 768 64 p63_39RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_39RootAll_832 : treeBlock 832 64 p63_39RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_39RootAll_896 : treeBlock 896 64 p63_39RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_39RootAll_960 : treeBlock 960 64 p63_39RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_39RootAll_m1_0 : treeBlock 0 128 p63_39RootAt = true := @treeBlock_merge 0 64 64 p63_39RootAt p63_39RootAll_0 p63_39RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_39RootAll_m1_128 : treeBlock 128 128 p63_39RootAt = true := @treeBlock_merge 128 64 64 p63_39RootAt p63_39RootAll_128 p63_39RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_39RootAll_m1_256 : treeBlock 256 128 p63_39RootAt = true := @treeBlock_merge 256 64 64 p63_39RootAt p63_39RootAll_256 p63_39RootAll_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_39RootAll_m1_384 : treeBlock 384 128 p63_39RootAt = true := @treeBlock_merge 384 64 64 p63_39RootAt p63_39RootAll_384 p63_39RootAll_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_39RootAll_m1_512 : treeBlock 512 128 p63_39RootAt = true := @treeBlock_merge 512 64 64 p63_39RootAt p63_39RootAll_512 p63_39RootAll_576
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_39RootAll_m1_640 : treeBlock 640 128 p63_39RootAt = true := @treeBlock_merge 640 64 64 p63_39RootAt p63_39RootAll_640 p63_39RootAll_704
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_39RootAll_m1_768 : treeBlock 768 128 p63_39RootAt = true := @treeBlock_merge 768 64 64 p63_39RootAt p63_39RootAll_768 p63_39RootAll_832
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_39RootAll_m1_896 : treeBlock 896 128 p63_39RootAt = true := @treeBlock_merge 896 64 64 p63_39RootAt p63_39RootAll_896 p63_39RootAll_960
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_39RootAll_m2_0 : treeBlock 0 256 p63_39RootAt = true := @treeBlock_merge 0 128 128 p63_39RootAt p63_39RootAll_m1_0 p63_39RootAll_m1_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_39RootAll_m2_256 : treeBlock 256 256 p63_39RootAt = true := @treeBlock_merge 256 128 128 p63_39RootAt p63_39RootAll_m1_256 p63_39RootAll_m1_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_39RootAll_m2_512 : treeBlock 512 256 p63_39RootAt = true := @treeBlock_merge 512 128 128 p63_39RootAt p63_39RootAll_m1_512 p63_39RootAll_m1_640
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_39RootAll_m2_768 : treeBlock 768 256 p63_39RootAt = true := @treeBlock_merge 768 128 128 p63_39RootAt p63_39RootAll_m1_768 p63_39RootAll_m1_896
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_39RootAll_m3_0 : treeBlock 0 512 p63_39RootAt = true := @treeBlock_merge 0 256 256 p63_39RootAt p63_39RootAll_m2_0 p63_39RootAll_m2_256
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_39RootAll_m3_512 : treeBlock 512 512 p63_39RootAt = true := @treeBlock_merge 512 256 256 p63_39RootAt p63_39RootAll_m2_512 p63_39RootAll_m2_768
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_39RootAll_m4_0 : treeBlock 0 1024 p63_39RootAt = true := @treeBlock_merge 0 512 512 p63_39RootAt p63_39RootAll_m3_0 p63_39RootAll_m3_512
theorem p63_39RootAll : treeBlock 0 1024 p63_39RootAt = true := p63_39RootAll_m4_0
theorem p63_39NodeAll : treeBlock 0 0 p63_39Check = true := rfl
theorem p63_39Roots : dagCheckRoots p63_39Mask p63_39Goal none (dagKnownCloses p63_39Goal p63_39Cuts) p63_39Witnesses (dagRef 0 p63_39States p63_39Moves p63_39Links 0) p63_39Stock 9 = true := p63_39RootAll
theorem p63_39Known : Known p63_39Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p63_38Lower) p63_35Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p63_39Lower : Lower p63_39Mask p63_39Stock p63_39Goal 10 := by
  apply lowerDag _ _ _ _ p63_39Autos _ _ _ p63_39Known _ p63_39Roots p63_39NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p63_39Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def prootMask : Word := 0xfffffffff
abbrev prootGoal : Word := targetWord &&& prootMask
def prootStock := projectDAGStock prootMask sBase [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11]
def prootFact : Bound := (prootMask,prootStock,11,prootGoal)
def prootWitnesses := unpackWitnesses prootStock []
def prootCuts : List Bound := [p63_39Fact]
def prootLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def prootData : Forest := fun _ => (0,0)
def prootStates := dagTrace prootMask prootStock 10 prootData
def prootMoveCert : List (DagMoveRecord 256) := []
def prootMoves := dagMoves prootMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootAutos : DagMovesOK prootMask prootGoal 256 prootMoves := dagMovesOfCheck (by decide +kernel)
def prootSample : DagSample := (0,0)
def prootTags : Nat → List DagSignals := fun _ => []
def prootCheck := dagCheckNode prootMask prootGoal none (dagKnownCloses prootGoal prootCuts) 0 prootStates prootMoves prootLinks prootSample prootTags
def prootRootAt (token : Nat) : Bool :=
  let s := rootState prootStock 10 token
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
theorem prootRoots : dagCheckRoots prootMask prootGoal none (dagKnownCloses prootGoal prootCuts) prootWitnesses (dagRef 0 prootStates prootMoves prootLinks 0) prootStock 10 = true := prootRootAll
theorem prootKnown : Known prootCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p63_39Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootLower : Lower prootMask prootStock prootGoal 11 := by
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
    (C : PEqualNP.CircuitLowerBounds.Circuit) (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hrep : PEqualNP.Represents.Represents A C) : min ≤ C.size := by
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates hfan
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

def exampleCircuit : Circuit := ⟨[⟨.or, [1, 11]⟩, ⟨.or, [0, 12]⟩, ⟨.or, [2, 3]⟩, ⟨.or, [14, 7]⟩, ⟨.or, [4, 6]⟩, ⟨.or, [16, 9]⟩, ⟨.or, [15, 8]⟩, ⟨.or, [15, 12]⟩, ⟨.and, [18, 13]⟩, ⟨.or, [20, 17]⟩, ⟨.and, [21, 19]⟩], 22⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exactLower (C : PEqualNP.CircuitLowerBounds.Circuit) (hf : PEqualNP.MetaComplexity.Monotone2 C)
    (hr : PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 581342146 (6 * i.val + j.val)) C) : 11 ≤ C.size := by
  let raw : List (BitVec 36) := [0x3f, 0xfc0, 0x3f000, 0xfc0000, 0x3f000000, 0xfc0000000, 0x41041041, 0x82082082, 0x104104104, 0x208208208, 0x410410410, 0x820820820]
  let target : BitVec 36 := 0x22a693c2
  have lower : Lower (fullMask 36) (raw.map BitVec.toNat) target.toNat 11 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) prootLower
  have hf2 : PEqualNP.MetaComplexity.FanInTwo C := by
    intro g hg
    have h := hf g hg
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h ⊢
    exact ⟨by tauto, h.2⟩
  exact promLower raw target 11 _ (by decide +kernel) (by decide +kernel) lower C hf2 hr

end PEqualNP.Outside.V_meta_124099__k11

open PEqualNP.Outside.V_meta_124099__k11 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124099__k11 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C ∧
  C.size ≤ 11 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 581342146 (6 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.Monotone2 C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 12 C →
  PEqualNP.Represents.Represents (fun (i : Fin 6) (j : Fin 6) => Nat.testBit 581342146 (6 * i.val + j.val)) C →
  11 ≤ C.size) := by
  refine ⟨⟨exampleCircuit, ?_, ?_, ?_, ?_⟩, fun C hf _ hr => exactLower C hf hr⟩
  · simp [exampleCircuit, PEqualNP.MetaComplexity.Monotone2]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
