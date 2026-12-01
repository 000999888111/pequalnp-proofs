import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.V_meta_112230__k11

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
def targetWord : Word := 0xffffffffffffffe0ffffececff00a000

def p0b1a3a4aMask : Word := 0x22000000220000002200000022
abbrev p0b1a3a4aGoal : Word := targetWord &&& p0b1a3a4aMask
def p0b1a3a4aStock := projectDAGStock p0b1a3a4aMask sBase [2, 5, 6]
def p0b1a3a4aFact : Bound := (p0b1a3a4aMask,p0b1a3a4aStock,4,p0b1a3a4aGoal)
def p0b1a3a4aWitnesses := unpackWitnesses p0b1a3a4aStock [18977, 281093, 559621]
def p0b1a3a4aCuts : List Bound := []
def p0b1a3a4aLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p0b1a3a4aData : Forest := fun i => decodeNode 1 4 0xe i
def p0b1a3a4aStates := dagTrace p0b1a3a4aMask p0b1a3a4aStock 3 p0b1a3a4aData
def p0b1a3a4aMoveCert : List (DagMoveRecord 256) := []
def p0b1a3a4aMoves := dagMoves p0b1a3a4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a3a4aAutos : DagMovesOK p0b1a3a4aMask p0b1a3a4aGoal 256 p0b1a3a4aMoves := dagMovesOfCheck (by decide +kernel)
def p0b1a3a4aSample : DagSample := (0x209840a45108944261209140a25,6)
def p0b1a3a4aTags := dagTraceTags p0b1a3a4aMask 6 (dagTagBases p0b1a3a4aStock 0x36b5b 0x22311 6) 3 p0b1a3a4aData
def p0b1a3a4aCheck := dagCheckNode p0b1a3a4aMask p0b1a3a4aGoal none (dagKnownCloses p0b1a3a4aGoal p0b1a3a4aCuts) 1 p0b1a3a4aStates p0b1a3a4aMoves p0b1a3a4aLinks p0b1a3a4aSample p0b1a3a4aTags
def p0b1a3a4aRootAt (token : Nat) : Bool :=
  let s := rootState p0b1a3a4aStock 3 token
  !dagAllowedRoot p0b1a3a4aWitnesses s.2.1 || dagLocal p0b1a3a4aMask p0b1a3a4aGoal none (dagKnownCloses p0b1a3a4aGoal p0b1a3a4aCuts) s ||
  dagRef 1 p0b1a3a4aStates p0b1a3a4aMoves p0b1a3a4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a3a4aRootAll_0 : treeBlock 0 8 p0b1a3a4aRootAt = true := by decide +kernel
theorem p0b1a3a4aRootAll : treeBlock 0 8 p0b1a3a4aRootAt = true := p0b1a3a4aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a3a4aNodeAll_0 : treeBlock 0 1 p0b1a3a4aCheck = true := by decide +kernel
theorem p0b1a3a4aNodeAll : treeBlock 0 1 p0b1a3a4aCheck = true := p0b1a3a4aNodeAll_0
theorem p0b1a3a4aRoots : dagCheckRoots p0b1a3a4aMask p0b1a3a4aGoal none (dagKnownCloses p0b1a3a4aGoal p0b1a3a4aCuts) p0b1a3a4aWitnesses (dagRef 1 p0b1a3a4aStates p0b1a3a4aMoves p0b1a3a4aLinks 0) p0b1a3a4aStock 3 = true := p0b1a3a4aRootAll
theorem p0b1a3a4aKnown : Known p0b1a3a4aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a3a4aLower : Lower p0b1a3a4aMask p0b1a3a4aStock p0b1a3a4aGoal 4 := by
  apply lowerDag _ _ _ _ p0b1a3a4aAutos _ _ _ p0b1a3a4aKnown _ p0b1a3a4aRoots p0b1a3a4aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0b1a4aMask : Word := 0x2222000022220000222200002222
abbrev p0b1a4aGoal : Word := targetWord &&& p0b1a4aMask
def p0b1a4aStock := projectDAGStock p0b1a4aMask sBase [2, 3, 5, 6]
def p0b1a4aFact : Bound := (p0b1a4aMask,p0b1a4aStock,5,p0b1a4aGoal)
def p0b1a4aWitnesses := unpackWitnesses p0b1a4aStock [6665, 268805, 543237, 821765]
def p0b1a4aCuts : List Bound := [p0b1a3a4aFact]
def p0b1a4aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0b1a4aData : Forest := fun _ => (0,0)
def p0b1a4aStates := dagTrace p0b1a4aMask p0b1a4aStock 4 p0b1a4aData
def p0b1a4aMoveCert : List (DagMoveRecord 256) := []
def p0b1a4aMoves := dagMoves p0b1a4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a4aAutos : DagMovesOK p0b1a4aMask p0b1a4aGoal 256 p0b1a4aMoves := dagMovesOfCheck (by decide +kernel)
def p0b1a4aSample : DagSample := (0,0)
def p0b1a4aTags : Nat → List DagSignals := fun _ => []
def p0b1a4aCheck := dagCheckNode p0b1a4aMask p0b1a4aGoal none (dagKnownCloses p0b1a4aGoal p0b1a4aCuts) 0 p0b1a4aStates p0b1a4aMoves p0b1a4aLinks p0b1a4aSample p0b1a4aTags
def p0b1a4aRootAt (token : Nat) : Bool :=
  let s := rootState p0b1a4aStock 4 token
  !dagAllowedRoot p0b1a4aWitnesses s.2.1 || dagLocal p0b1a4aMask p0b1a4aGoal none (dagKnownCloses p0b1a4aGoal p0b1a4aCuts) s ||
  dagRef 0 p0b1a4aStates p0b1a4aMoves p0b1a4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a4aRootAll_0 : treeBlock 0 16 p0b1a4aRootAt = true := by decide +kernel
theorem p0b1a4aRootAll : treeBlock 0 16 p0b1a4aRootAt = true := p0b1a4aRootAll_0
theorem p0b1a4aNodeAll : treeBlock 0 0 p0b1a4aCheck = true := rfl
theorem p0b1a4aRoots : dagCheckRoots p0b1a4aMask p0b1a4aGoal none (dagKnownCloses p0b1a4aGoal p0b1a4aCuts) p0b1a4aWitnesses (dagRef 0 p0b1a4aStates p0b1a4aMoves p0b1a4aLinks 0) p0b1a4aStock 4 = true := p0b1a4aRootAll
theorem p0b1a4aKnown : Known p0b1a4aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1a3a4aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a4aLower : Lower p0b1a4aMask p0b1a4aStock p0b1a4aGoal 5 := by
  apply lowerDag _ _ _ _ p0b1a4aAutos _ _ _ p0b1a4aKnown _ p0b1a4aRoots p0b1a4aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0b1a4aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0b3a4aMask : Word := 0xaa000000aa000000aa000000aa
abbrev p0b3a4aGoal : Word := targetWord &&& p0b3a4aMask
def p0b3a4aStock := projectDAGStock p0b3a4aMask sBase [1, 2, 5, 6]
def p0b3a4aFact : Bound := (p0b3a4aMask,p0b3a4aStock,5,p0b3a4aGoal)
def p0b3a4aWitnesses := unpackWitnesses p0b3a4aStock [17953, 281121, 542211, 821765]
def p0b3a4aCuts : List Bound := [p0b1a3a4aFact]
def p0b3a4aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0b3a4aData : Forest := fun _ => (0,0)
def p0b3a4aStates := dagTrace p0b3a4aMask p0b3a4aStock 4 p0b3a4aData
def p0b3a4aMoveCert : List (DagMoveRecord 256) := []
def p0b3a4aMoves := dagMoves p0b3a4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b3a4aAutos : DagMovesOK p0b3a4aMask p0b3a4aGoal 256 p0b3a4aMoves := dagMovesOfCheck (by decide +kernel)
def p0b3a4aSample : DagSample := (0,0)
def p0b3a4aTags : Nat → List DagSignals := fun _ => []
def p0b3a4aCheck := dagCheckNode p0b3a4aMask p0b3a4aGoal none (dagKnownCloses p0b3a4aGoal p0b3a4aCuts) 0 p0b3a4aStates p0b3a4aMoves p0b3a4aLinks p0b3a4aSample p0b3a4aTags
def p0b3a4aRootAt (token : Nat) : Bool :=
  let s := rootState p0b3a4aStock 4 token
  !dagAllowedRoot p0b3a4aWitnesses s.2.1 || dagLocal p0b3a4aMask p0b3a4aGoal none (dagKnownCloses p0b3a4aGoal p0b3a4aCuts) s ||
  dagRef 0 p0b3a4aStates p0b3a4aMoves p0b3a4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b3a4aRootAll_0 : treeBlock 0 16 p0b3a4aRootAt = true := by decide +kernel
theorem p0b3a4aRootAll : treeBlock 0 16 p0b3a4aRootAt = true := p0b3a4aRootAll_0
theorem p0b3a4aNodeAll : treeBlock 0 0 p0b3a4aCheck = true := rfl
theorem p0b3a4aRoots : dagCheckRoots p0b3a4aMask p0b3a4aGoal none (dagKnownCloses p0b3a4aGoal p0b3a4aCuts) p0b3a4aWitnesses (dagRef 0 p0b3a4aStates p0b3a4aMoves p0b3a4aLinks 0) p0b3a4aStock 4 = true := p0b3a4aRootAll
theorem p0b3a4aKnown : Known p0b3a4aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1a3a4aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b3a4aLower : Lower p0b3a4aMask p0b3a4aStock p0b3a4aGoal 5 := by
  apply lowerDag _ _ _ _ p0b3a4aAutos _ _ _ p0b3a4aKnown _ p0b3a4aRoots p0b3a4aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0b3a4aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0b2a4aMask : Word := 0xa0a00000a0a00000a0a00000a0a
abbrev p0b2a4aGoal : Word := targetWord &&& p0b2a4aMask
def p0b2a4aStock := projectDAGStock p0b2a4aMask sBase [1, 3, 5, 6]
def p0b2a4aFact : Bound := (p0b2a4aMask,p0b2a4aStock,4,p0b2a4aGoal)
def p0b2a4aWitnesses := unpackWitnesses p0b2a4aStock [17953, 299585, 542211, 823817]
def p0b2a4aCuts : List Bound := []
def p0b2a4aLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p0b2a4aData : Forest := fun i => decodeNode 1 5 0x1e i
def p0b2a4aStates := dagTrace p0b2a4aMask p0b2a4aStock 3 p0b2a4aData
def p0b2a4aMoveCert : List (DagMoveRecord 256) := []
def p0b2a4aMoves := dagMoves p0b2a4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b2a4aAutos : DagMovesOK p0b2a4aMask p0b2a4aGoal 256 p0b2a4aMoves := dagMovesOfCheck (by decide +kernel)
def p0b2a4aSample : DagSample := (0x8261059245223149841623,5)
def p0b2a4aTags := dagTraceTags p0b2a4aMask 5 (dagTagBases p0b2a4aStock 0xd5d05 0x819e9 5) 3 p0b2a4aData
def p0b2a4aCheck := dagCheckNode p0b2a4aMask p0b2a4aGoal none (dagKnownCloses p0b2a4aGoal p0b2a4aCuts) 1 p0b2a4aStates p0b2a4aMoves p0b2a4aLinks p0b2a4aSample p0b2a4aTags
def p0b2a4aRootAt (token : Nat) : Bool :=
  let s := rootState p0b2a4aStock 3 token
  !dagAllowedRoot p0b2a4aWitnesses s.2.1 || dagLocal p0b2a4aMask p0b2a4aGoal none (dagKnownCloses p0b2a4aGoal p0b2a4aCuts) s ||
  dagRef 1 p0b2a4aStates p0b2a4aMoves p0b2a4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b2a4aRootAll_0 : treeBlock 0 16 p0b2a4aRootAt = true := by decide +kernel
theorem p0b2a4aRootAll : treeBlock 0 16 p0b2a4aRootAt = true := p0b2a4aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b2a4aNodeAll_0 : treeBlock 0 1 p0b2a4aCheck = true := by decide +kernel
theorem p0b2a4aNodeAll : treeBlock 0 1 p0b2a4aCheck = true := p0b2a4aNodeAll_0
theorem p0b2a4aRoots : dagCheckRoots p0b2a4aMask p0b2a4aGoal none (dagKnownCloses p0b2a4aGoal p0b2a4aCuts) p0b2a4aWitnesses (dagRef 1 p0b2a4aStates p0b2a4aMoves p0b2a4aLinks 0) p0b2a4aStock 3 = true := p0b2a4aRootAll
theorem p0b2a4aKnown : Known p0b2a4aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b2a4aLower : Lower p0b2a4aMask p0b2a4aStock p0b2a4aGoal 4 := by
  apply lowerDag _ _ _ _ p0b2a4aAutos _ _ _ p0b2a4aKnown _ p0b2a4aRoots p0b2a4aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0b1a4a5aMask : Word := 0x22220000000000002222
abbrev p0b1a4a5aGoal : Word := targetWord &&& p0b1a4a5aMask
def p0b1a4a5aStock := projectDAGStock p0b1a4a5aMask sBase [2, 3, 6]
def p0b1a4a5aFact : Bound := (p0b1a4a5aMask,p0b1a4a5aStock,4,p0b1a4a5aGoal)
def p0b1a4a5aWitnesses := unpackWitnesses p0b1a4a5aStock [6665, 268805, 559621]
def p0b1a4a5aCuts : List Bound := []
def p0b1a4a5aLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p0b1a4a5aData : Forest := fun i => decodeNode 1 4 0xe i
def p0b1a4a5aStates := dagTrace p0b1a4a5aMask p0b1a4a5aStock 3 p0b1a4a5aData
def p0b1a4a5aMoveCert : List (DagMoveRecord 256) := []
def p0b1a4a5aMoves := dagMoves p0b1a4a5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a4a5aAutos : DagMovesOK p0b1a4a5aMask p0b1a4a5aGoal 256 p0b1a4a5aMoves := dagMovesOfCheck (by decide +kernel)
def p0b1a4a5aSample : DagSample := (0x209240a45048341249209140a0d,6)
def p0b1a4a5aTags := dagTraceTags p0b1a4a5aMask 6 (dagTagBases p0b1a4a5aStock 0x36b5b 0x22311 6) 3 p0b1a4a5aData
def p0b1a4a5aCheck := dagCheckNode p0b1a4a5aMask p0b1a4a5aGoal none (dagKnownCloses p0b1a4a5aGoal p0b1a4a5aCuts) 1 p0b1a4a5aStates p0b1a4a5aMoves p0b1a4a5aLinks p0b1a4a5aSample p0b1a4a5aTags
def p0b1a4a5aRootAt (token : Nat) : Bool :=
  let s := rootState p0b1a4a5aStock 3 token
  !dagAllowedRoot p0b1a4a5aWitnesses s.2.1 || dagLocal p0b1a4a5aMask p0b1a4a5aGoal none (dagKnownCloses p0b1a4a5aGoal p0b1a4a5aCuts) s ||
  dagRef 1 p0b1a4a5aStates p0b1a4a5aMoves p0b1a4a5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a4a5aRootAll_0 : treeBlock 0 8 p0b1a4a5aRootAt = true := by decide +kernel
theorem p0b1a4a5aRootAll : treeBlock 0 8 p0b1a4a5aRootAt = true := p0b1a4a5aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a4a5aNodeAll_0 : treeBlock 0 1 p0b1a4a5aCheck = true := by decide +kernel
theorem p0b1a4a5aNodeAll : treeBlock 0 1 p0b1a4a5aCheck = true := p0b1a4a5aNodeAll_0
theorem p0b1a4a5aRoots : dagCheckRoots p0b1a4a5aMask p0b1a4a5aGoal none (dagKnownCloses p0b1a4a5aGoal p0b1a4a5aCuts) p0b1a4a5aWitnesses (dagRef 1 p0b1a4a5aStates p0b1a4a5aMoves p0b1a4a5aLinks 0) p0b1a4a5aStock 3 = true := p0b1a4a5aRootAll
theorem p0b1a4a5aKnown : Known p0b1a4a5aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a4a5aLower : Lower p0b1a4a5aMask p0b1a4a5aStock p0b1a4a5aGoal 4 := by
  apply lowerDag _ _ _ _ p0b1a4a5aAutos _ _ _ p0b1a4a5aKnown _ p0b1a4a5aRoots p0b1a4a5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0b1b4a5aMask : Word := 0x88880000000000008888
abbrev p0b1b4a5aGoal : Word := targetWord &&& p0b1b4a5aMask
def p0b1b4a5aStock := projectDAGStock p0b1b4a5aMask sBase [2, 3, 6]
def p0b1b4a5aFact : Bound := (p0b1b4a5aMask,p0b1b4a5aStock,4,p0b1b4a5aGoal)
def p0b1b4a5aWitnesses := unpackWitnesses p0b1b4a5aStock [7691, 269831, 560647]
def p0b1b4a5aCuts : List Bound := []
def p0b1b4a5aLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p0b1b4a5aData : Forest := fun i => decodeNode 1 4 0xe i
def p0b1b4a5aStates := dagTrace p0b1b4a5aMask p0b1b4a5aStock 3 p0b1b4a5aData
def p0b1b4a5aMoveCert : List (DagMoveRecord 256) := []
def p0b1b4a5aMoves := dagMoves p0b1b4a5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1b4a5aAutos : DagMovesOK p0b1b4a5aMask p0b1b4a5aGoal 256 p0b1b4a5aMoves := dagMovesOfCheck (by decide +kernel)
def p0b1b4a5aSample : DagSample := (0x2192c0e470583c164b2191c0e0f,6)
def p0b1b4a5aTags := dagTraceTags p0b1b4a5aMask 6 (dagTagBases p0b1b4a5aStock 0x36b5b 0x22311 6) 3 p0b1b4a5aData
def p0b1b4a5aCheck := dagCheckNode p0b1b4a5aMask p0b1b4a5aGoal none (dagKnownCloses p0b1b4a5aGoal p0b1b4a5aCuts) 1 p0b1b4a5aStates p0b1b4a5aMoves p0b1b4a5aLinks p0b1b4a5aSample p0b1b4a5aTags
def p0b1b4a5aRootAt (token : Nat) : Bool :=
  let s := rootState p0b1b4a5aStock 3 token
  !dagAllowedRoot p0b1b4a5aWitnesses s.2.1 || dagLocal p0b1b4a5aMask p0b1b4a5aGoal none (dagKnownCloses p0b1b4a5aGoal p0b1b4a5aCuts) s ||
  dagRef 1 p0b1b4a5aStates p0b1b4a5aMoves p0b1b4a5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1b4a5aRootAll_0 : treeBlock 0 8 p0b1b4a5aRootAt = true := by decide +kernel
theorem p0b1b4a5aRootAll : treeBlock 0 8 p0b1b4a5aRootAt = true := p0b1b4a5aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1b4a5aNodeAll_0 : treeBlock 0 1 p0b1b4a5aCheck = true := by decide +kernel
theorem p0b1b4a5aNodeAll : treeBlock 0 1 p0b1b4a5aCheck = true := p0b1b4a5aNodeAll_0
theorem p0b1b4a5aRoots : dagCheckRoots p0b1b4a5aMask p0b1b4a5aGoal none (dagKnownCloses p0b1b4a5aGoal p0b1b4a5aCuts) p0b1b4a5aWitnesses (dagRef 1 p0b1b4a5aStates p0b1b4a5aMoves p0b1b4a5aLinks 0) p0b1b4a5aStock 3 = true := p0b1b4a5aRootAll
theorem p0b1b4a5aKnown : Known p0b1b4a5aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1b4a5aLower : Lower p0b1b4a5aMask p0b1b4a5aStock p0b1b4a5aGoal 4 := by
  apply lowerDag _ _ _ _ p0b1b4a5aAutos _ _ _ p0b1b4a5aKnown _ p0b1b4a5aRoots p0b1b4a5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0b1b4aMask : Word := 0x8888000088880000888800008888
abbrev p0b1b4aGoal : Word := targetWord &&& p0b1b4aMask
def p0b1b4aStock := projectDAGStock p0b1b4aMask sBase [2, 3, 5, 6]
def p0b1b4aFact : Bound := (p0b1b4aMask,p0b1b4aStock,5,p0b1b4aGoal)
def p0b1b4aWitnesses := unpackWitnesses p0b1b4aStock [7691, 269831, 542211, 822791]
def p0b1b4aCuts : List Bound := [p0b1b4a5aFact]
def p0b1b4aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0b1b4aData : Forest := fun _ => (0,0)
def p0b1b4aStates := dagTrace p0b1b4aMask p0b1b4aStock 4 p0b1b4aData
def p0b1b4aMoveCert : List (DagMoveRecord 256) := []
def p0b1b4aMoves := dagMoves p0b1b4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1b4aAutos : DagMovesOK p0b1b4aMask p0b1b4aGoal 256 p0b1b4aMoves := dagMovesOfCheck (by decide +kernel)
def p0b1b4aSample : DagSample := (0,0)
def p0b1b4aTags : Nat → List DagSignals := fun _ => []
def p0b1b4aCheck := dagCheckNode p0b1b4aMask p0b1b4aGoal none (dagKnownCloses p0b1b4aGoal p0b1b4aCuts) 0 p0b1b4aStates p0b1b4aMoves p0b1b4aLinks p0b1b4aSample p0b1b4aTags
def p0b1b4aRootAt (token : Nat) : Bool :=
  let s := rootState p0b1b4aStock 4 token
  !dagAllowedRoot p0b1b4aWitnesses s.2.1 || dagLocal p0b1b4aMask p0b1b4aGoal none (dagKnownCloses p0b1b4aGoal p0b1b4aCuts) s ||
  dagRef 0 p0b1b4aStates p0b1b4aMoves p0b1b4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1b4aRootAll_0 : treeBlock 0 16 p0b1b4aRootAt = true := by decide +kernel
theorem p0b1b4aRootAll : treeBlock 0 16 p0b1b4aRootAt = true := p0b1b4aRootAll_0
theorem p0b1b4aNodeAll : treeBlock 0 0 p0b1b4aCheck = true := rfl
theorem p0b1b4aRoots : dagCheckRoots p0b1b4aMask p0b1b4aGoal none (dagKnownCloses p0b1b4aGoal p0b1b4aCuts) p0b1b4aWitnesses (dagRef 0 p0b1b4aStates p0b1b4aMoves p0b1b4aLinks 0) p0b1b4aStock 4 = true := p0b1b4aRootAll
theorem p0b1b4aKnown : Known p0b1b4aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1b4a5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1b4aLower : Lower p0b1b4aMask p0b1b4aStock p0b1b4aGoal 5 := by
  apply lowerDag _ _ _ _ p0b1b4aAutos _ _ _ p0b1b4aKnown _ p0b1b4aRoots p0b1b4aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0b1b4aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0b4a5aMask : Word := 0xaaaa000000000000aaaa
abbrev p0b4a5aGoal : Word := targetWord &&& p0b4a5aMask
def p0b4a5aStock := projectDAGStock p0b4a5aMask sBase [1, 2, 3, 6]
def p0b4a5aFact : Bound := (p0b4a5aMask,p0b4a5aStock,4,p0b4a5aGoal)
def p0b4a5aWitnesses := unpackWitnesses p0b4a5aStock [268809, 530949, 821765]
def p0b4a5aCuts : List Bound := [p0b1a4a5aFact]
def p0b4a5aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0b4a5aData : Forest := fun _ => (0,0)
def p0b4a5aStates := dagTrace p0b4a5aMask p0b4a5aStock 3 p0b4a5aData
def p0b4a5aMoveCert : List (DagMoveRecord 256) := []
def p0b4a5aMoves := dagMoves p0b4a5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b4a5aAutos : DagMovesOK p0b4a5aMask p0b4a5aGoal 256 p0b4a5aMoves := dagMovesOfCheck (by decide +kernel)
def p0b4a5aSample : DagSample := (0,0)
def p0b4a5aTags : Nat → List DagSignals := fun _ => []
def p0b4a5aCheck := dagCheckNode p0b4a5aMask p0b4a5aGoal none (dagKnownCloses p0b4a5aGoal p0b4a5aCuts) 0 p0b4a5aStates p0b4a5aMoves p0b4a5aLinks p0b4a5aSample p0b4a5aTags
def p0b4a5aRootAt (token : Nat) : Bool :=
  let s := rootState p0b4a5aStock 3 token
  !dagAllowedRoot p0b4a5aWitnesses s.2.1 || dagLocal p0b4a5aMask p0b4a5aGoal none (dagKnownCloses p0b4a5aGoal p0b4a5aCuts) s ||
  dagRef 0 p0b4a5aStates p0b4a5aMoves p0b4a5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b4a5aRootAll_0 : treeBlock 0 16 p0b4a5aRootAt = true := by decide +kernel
theorem p0b4a5aRootAll : treeBlock 0 16 p0b4a5aRootAt = true := p0b4a5aRootAll_0
theorem p0b4a5aNodeAll : treeBlock 0 0 p0b4a5aCheck = true := rfl
theorem p0b4a5aRoots : dagCheckRoots p0b4a5aMask p0b4a5aGoal none (dagKnownCloses p0b4a5aGoal p0b4a5aCuts) p0b4a5aWitnesses (dagRef 0 p0b4a5aStates p0b4a5aMoves p0b4a5aLinks 0) p0b4a5aStock 3 = true := p0b4a5aRootAll
theorem p0b4a5aKnown : Known p0b4a5aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1a4a5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b4a5aLower : Lower p0b4a5aMask p0b4a5aStock p0b4a5aGoal 4 := by
  apply lowerDag _ _ _ _ p0b4a5aAutos _ _ _ p0b4a5aKnown _ p0b4a5aRoots p0b4a5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0b4a5aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0b4a6aMask : Word := 0xaaaa0000aaaa
abbrev p0b4a6aGoal : Word := targetWord &&& p0b4a6aMask
def p0b4a6aStock := projectDAGStock p0b4a6aMask sBase [1, 2, 3, 5]
def p0b4a6aFact : Bound := (p0b4a6aMask,p0b4a6aStock,4,p0b4a6aGoal)
def p0b4a6aWitnesses := unpackWitnesses p0b4a6aStock [17953, 268809, 530949, 804355]
def p0b4a6aCuts : List Bound := []
def p0b4a6aLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p0b4a6aData : Forest := fun i => decodeNode 1 5 0x1e i
def p0b4a6aStates := dagTrace p0b4a6aMask p0b4a6aStock 3 p0b4a6aData
def p0b4a6aMoveCert : List (DagMoveRecord 256) := []
def p0b4a6aMoves := dagMoves p0b4a6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b4a6aAutos : DagMovesOK p0b4a6aMask p0b4a6aGoal 256 p0b4a6aMoves := dagMovesOfCheck (by decide +kernel)
def p0b4a6aSample : DagSample := (0x42250588c0e25058340e0d,5)
def p0b4a6aTags := dagTraceTags p0b4a6aMask 5 (dagTagBases p0b4a6aStock 0xe0ee8 0x828af 5) 3 p0b4a6aData
def p0b4a6aCheck := dagCheckNode p0b4a6aMask p0b4a6aGoal none (dagKnownCloses p0b4a6aGoal p0b4a6aCuts) 1 p0b4a6aStates p0b4a6aMoves p0b4a6aLinks p0b4a6aSample p0b4a6aTags
def p0b4a6aRootAt (token : Nat) : Bool :=
  let s := rootState p0b4a6aStock 3 token
  !dagAllowedRoot p0b4a6aWitnesses s.2.1 || dagLocal p0b4a6aMask p0b4a6aGoal none (dagKnownCloses p0b4a6aGoal p0b4a6aCuts) s ||
  dagRef 1 p0b4a6aStates p0b4a6aMoves p0b4a6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b4a6aRootAll_0 : treeBlock 0 16 p0b4a6aRootAt = true := by decide +kernel
theorem p0b4a6aRootAll : treeBlock 0 16 p0b4a6aRootAt = true := p0b4a6aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b4a6aNodeAll_0 : treeBlock 0 1 p0b4a6aCheck = true := by decide +kernel
theorem p0b4a6aNodeAll : treeBlock 0 1 p0b4a6aCheck = true := p0b4a6aNodeAll_0
theorem p0b4a6aRoots : dagCheckRoots p0b4a6aMask p0b4a6aGoal none (dagKnownCloses p0b4a6aGoal p0b4a6aCuts) p0b4a6aWitnesses (dagRef 1 p0b4a6aStates p0b4a6aMoves p0b4a6aLinks 0) p0b4a6aStock 3 = true := p0b4a6aRootAll
theorem p0b4a6aKnown : Known p0b4a6aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b4a6aLower : Lower p0b4a6aMask p0b4a6aStock p0b4a6aGoal 4 := by
  apply lowerDag _ _ _ _ p0b4a6aAutos _ _ _ p0b4a6aKnown _ p0b4a6aRoots p0b4a6aNodeAll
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
def p0b4aFact : Bound := (p0b4aMask,p0b4aStock,7,p0b4aGoal)
def p0b4aWitnesses := unpackWitnesses p0b4aStock [17953, 268809, 530949, 804355, 1083909]
def p0b4aCuts : List Bound := [p0b1a4aFact, p0b3a4aFact, p0b2a4aFact, p0b1a4a5aFact, p0b1b4aFact, p0b4a5aFact, p0b4a6aFact]
def p0b4aLinks : DagLinks := dagLookupLinks 0x10840e1 0x78708cdc98a001f 5 2 12 3 0 3
def p0b4aData : Forest := fun i => decodeNode 1 13 0xc3899bcc5203e i
def p0b4aStates := dagTrace p0b4aMask p0b4aStock 6 p0b4aData
def p0b4aMoveCert : List (DagMoveRecord 256) := []
def p0b4aMoves := dagMoves p0b4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b4aAutos : DagMovesOK p0b4aMask p0b4aGoal 256 p0b4aMoves := dagMovesOfCheck (by decide +kernel)
def p0b4aSample : DagSample := (0x4261219140e4510894422320984864b0583c164b148ac0a25058ac0a0d209140a45,15)
def p0b4aTags := dagTraceTags p0b4aMask 15 (dagTagBases p0b4aStock 0x73439c7007b1c4b85e8 0x2302984003a080ab1c8 15) 6 p0b4aData
def p0b4aCheck := dagCheckNode p0b4aMask p0b4aGoal none (dagKnownCloses p0b4aGoal p0b4aCuts) 4 p0b4aStates p0b4aMoves p0b4aLinks p0b4aSample p0b4aTags
def p0b4aRootAt (token : Nat) : Bool :=
  let s := rootState p0b4aStock 6 token
  !dagAllowedRoot p0b4aWitnesses s.2.1 || dagLocal p0b4aMask p0b4aGoal none (dagKnownCloses p0b4aGoal p0b4aCuts) s ||
  dagRef 4 p0b4aStates p0b4aMoves p0b4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b4aRootAll_0 : treeBlock 0 32 p0b4aRootAt = true := by decide +kernel
theorem p0b4aRootAll : treeBlock 0 32 p0b4aRootAt = true := p0b4aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b4aNodeAll_0 : treeBlock 0 4 p0b4aCheck = true := by decide +kernel
theorem p0b4aNodeAll : treeBlock 0 4 p0b4aCheck = true := p0b4aNodeAll_0
theorem p0b4aRoots : dagCheckRoots p0b4aMask p0b4aGoal none (dagKnownCloses p0b4aGoal p0b4aCuts) p0b4aWitnesses (dagRef 4 p0b4aStates p0b4aMoves p0b4aLinks 0) p0b4aStock 6 = true := p0b4aRootAll
theorem p0b4aKnown : Known p0b4aCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b4a6aLower) p0b4a5aLower) p0b1b4aLower) p0b1a4a5aLower) p0b2a4aLower) p0b3a4aLower) p0b1a4aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b4aLower : Lower p0b4aMask p0b4aStock p0b4aGoal 7 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p0a2b3a4aMask : Word := 0x50000000500000005000000050
abbrev p0a2b3a4aGoal : Word := targetWord &&& p0a2b3a4aMask
def p0a2b3a4aStock := projectDAGStock p0a2b3a4aMask sBase [1, 5, 6]
def p0a2b3a4aFact : Bound := (p0a2b3a4aMask,p0a2b3a4aStock,4,p0a2b3a4aGoal)
def p0a2b3a4aWitnesses := unpackWitnesses p0a2b3a4aStock [19492, 281606, 560134]
def p0a2b3a4aCuts : List Bound := []
def p0a2b3a4aLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p0a2b3a4aData : Forest := fun i => decodeNode 1 4 0xe i
def p0a2b3a4aStates := dagTrace p0a2b3a4aMask p0a2b3a4aStock 3 p0a2b3a4aData
def p0a2b3a4aMoveCert : List (DagMoveRecord 256) := []
def p0a2b3a4aMoves := dagMoves p0a2b3a4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b3a4aAutos : DagMovesOK p0a2b3a4aMask p0a2b3a4aGoal 256 p0a2b3a4aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2b3a4aSample : DagSample := (0x221900c46120984864221180c26,6)
def p0a2b3a4aTags := dagTraceTags p0a2b3a4aMask 6 (dagTagBases p0a2b3a4aStock 0x36b5b 0x22311 6) 3 p0a2b3a4aData
def p0a2b3a4aCheck := dagCheckNode p0a2b3a4aMask p0a2b3a4aGoal none (dagKnownCloses p0a2b3a4aGoal p0a2b3a4aCuts) 1 p0a2b3a4aStates p0a2b3a4aMoves p0a2b3a4aLinks p0a2b3a4aSample p0a2b3a4aTags
def p0a2b3a4aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2b3a4aStock 3 token
  !dagAllowedRoot p0a2b3a4aWitnesses s.2.1 || dagLocal p0a2b3a4aMask p0a2b3a4aGoal none (dagKnownCloses p0a2b3a4aGoal p0a2b3a4aCuts) s ||
  dagRef 1 p0a2b3a4aStates p0a2b3a4aMoves p0a2b3a4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b3a4aRootAll_0 : treeBlock 0 8 p0a2b3a4aRootAt = true := by decide +kernel
theorem p0a2b3a4aRootAll : treeBlock 0 8 p0a2b3a4aRootAt = true := p0a2b3a4aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b3a4aNodeAll_0 : treeBlock 0 1 p0a2b3a4aCheck = true := by decide +kernel
theorem p0a2b3a4aNodeAll : treeBlock 0 1 p0a2b3a4aCheck = true := p0a2b3a4aNodeAll_0
theorem p0a2b3a4aRoots : dagCheckRoots p0a2b3a4aMask p0a2b3a4aGoal none (dagKnownCloses p0a2b3a4aGoal p0a2b3a4aCuts) p0a2b3a4aWitnesses (dagRef 1 p0a2b3a4aStates p0a2b3a4aMoves p0a2b3a4aLinks 0) p0a2b3a4aStock 3 = true := p0a2b3a4aRootAll
theorem p0a2b3a4aKnown : Known p0a2b3a4aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b3a4aLower : Lower p0a2b3a4aMask p0a2b3a4aStock p0a2b3a4aGoal 4 := by
  apply lowerDag _ _ _ _ p0a2b3a4aAutos _ _ _ p0a2b3a4aKnown _ p0a2b3a4aRoots p0a2b3a4aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a2b4aMask : Word := 0x5050000050500000505000005050
abbrev p0a2b4aGoal : Word := targetWord &&& p0a2b4aMask
def p0a2b4aStock := projectDAGStock p0a2b4aMask sBase [1, 3, 5, 6]
def p0a2b4aFact : Bound := (p0a2b4aMask,p0a2b4aStock,5,p0a2b4aGoal)
def p0a2b4aWitnesses := unpackWitnesses p0a2b4aStock [19492, 301124, 543750, 822278]
def p0a2b4aCuts : List Bound := [p0a2b3a4aFact]
def p0a2b4aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a2b4aData : Forest := fun _ => (0,0)
def p0a2b4aStates := dagTrace p0a2b4aMask p0a2b4aStock 4 p0a2b4aData
def p0a2b4aMoveCert : List (DagMoveRecord 256) := []
def p0a2b4aMoves := dagMoves p0a2b4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b4aAutos : DagMovesOK p0a2b4aMask p0a2b4aGoal 256 p0a2b4aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2b4aSample : DagSample := (0,0)
def p0a2b4aTags : Nat → List DagSignals := fun _ => []
def p0a2b4aCheck := dagCheckNode p0a2b4aMask p0a2b4aGoal none (dagKnownCloses p0a2b4aGoal p0a2b4aCuts) 0 p0a2b4aStates p0a2b4aMoves p0a2b4aLinks p0a2b4aSample p0a2b4aTags
def p0a2b4aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2b4aStock 4 token
  !dagAllowedRoot p0a2b4aWitnesses s.2.1 || dagLocal p0a2b4aMask p0a2b4aGoal none (dagKnownCloses p0a2b4aGoal p0a2b4aCuts) s ||
  dagRef 0 p0a2b4aStates p0a2b4aMoves p0a2b4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b4aRootAll_0 : treeBlock 0 16 p0a2b4aRootAt = true := by decide +kernel
theorem p0a2b4aRootAll : treeBlock 0 16 p0a2b4aRootAt = true := p0a2b4aRootAll_0
theorem p0a2b4aNodeAll : treeBlock 0 0 p0a2b4aCheck = true := rfl
theorem p0a2b4aRoots : dagCheckRoots p0a2b4aMask p0a2b4aGoal none (dagKnownCloses p0a2b4aGoal p0a2b4aCuts) p0a2b4aWitnesses (dagRef 0 p0a2b4aStates p0a2b4aMoves p0a2b4aLinks 0) p0a2b4aStock 4 = true := p0a2b4aRootAll
theorem p0a2b4aKnown : Known p0a2b4aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2b3a4aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b4aLower : Lower p0a2b4aMask p0a2b4aStock p0a2b4aGoal 5 := by
  apply lowerDag _ _ _ _ p0a2b4aAutos _ _ _ p0a2b4aKnown _ p0a2b4aRoots p0a2b4aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a2b4aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p1a2b3a4aMask : Word := 0x30000000300000003000000030
abbrev p1a2b3a4aGoal : Word := targetWord &&& p1a2b3a4aMask
def p1a2b3a4aStock := projectDAGStock p1a2b3a4aMask sBase [0, 5, 6]
def p1a2b3a4aFact : Bound := (p1a2b3a4aMask,p1a2b3a4aStock,4,p1a2b3a4aGoal)
def p1a2b3a4aWitnesses := unpackWitnesses p1a2b3a4aStock [18980, 281093, 559621]
def p1a2b3a4aCuts : List Bound := []
def p1a2b3a4aLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p1a2b3a4aData : Forest := fun i => decodeNode 1 4 0xe i
def p1a2b3a4aStates := dagTrace p1a2b3a4aMask p1a2b3a4aStock 3 p1a2b3a4aData
def p1a2b3a4aMoveCert : List (DagMoveRecord 256) := []
def p1a2b3a4aMoves := dagMoves p1a2b3a4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2b3a4aAutos : DagMovesOK p1a2b3a4aMask p1a2b3a4aGoal 256 p1a2b3a4aMoves := dagMovesOfCheck (by decide +kernel)
def p1a2b3a4aSample : DagSample := (0x221900a45120944864221140a25,6)
def p1a2b3a4aTags := dagTraceTags p1a2b3a4aMask 6 (dagTagBases p1a2b3a4aStock 0x36b5b 0x22311 6) 3 p1a2b3a4aData
def p1a2b3a4aCheck := dagCheckNode p1a2b3a4aMask p1a2b3a4aGoal none (dagKnownCloses p1a2b3a4aGoal p1a2b3a4aCuts) 1 p1a2b3a4aStates p1a2b3a4aMoves p1a2b3a4aLinks p1a2b3a4aSample p1a2b3a4aTags
def p1a2b3a4aRootAt (token : Nat) : Bool :=
  let s := rootState p1a2b3a4aStock 3 token
  !dagAllowedRoot p1a2b3a4aWitnesses s.2.1 || dagLocal p1a2b3a4aMask p1a2b3a4aGoal none (dagKnownCloses p1a2b3a4aGoal p1a2b3a4aCuts) s ||
  dagRef 1 p1a2b3a4aStates p1a2b3a4aMoves p1a2b3a4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2b3a4aRootAll_0 : treeBlock 0 8 p1a2b3a4aRootAt = true := by decide +kernel
theorem p1a2b3a4aRootAll : treeBlock 0 8 p1a2b3a4aRootAt = true := p1a2b3a4aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2b3a4aNodeAll_0 : treeBlock 0 1 p1a2b3a4aCheck = true := by decide +kernel
theorem p1a2b3a4aNodeAll : treeBlock 0 1 p1a2b3a4aCheck = true := p1a2b3a4aNodeAll_0
theorem p1a2b3a4aRoots : dagCheckRoots p1a2b3a4aMask p1a2b3a4aGoal none (dagKnownCloses p1a2b3a4aGoal p1a2b3a4aCuts) p1a2b3a4aWitnesses (dagRef 1 p1a2b3a4aStates p1a2b3a4aMoves p1a2b3a4aLinks 0) p1a2b3a4aStock 3 = true := p1a2b3a4aRootAll
theorem p1a2b3a4aKnown : Known p1a2b3a4aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2b3a4aLower : Lower p1a2b3a4aMask p1a2b3a4aStock p1a2b3a4aGoal 4 := by
  apply lowerDag _ _ _ _ p1a2b3a4aAutos _ _ _ p1a2b3a4aKnown _ p1a2b3a4aRoots p1a2b3a4aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p1a2b4aMask : Word := 0x3030000030300000303000003030
abbrev p1a2b4aGoal : Word := targetWord &&& p1a2b4aMask
def p1a2b4aStock := projectDAGStock p1a2b4aMask sBase [0, 3, 5, 6]
def p1a2b4aFact : Bound := (p1a2b4aMask,p1a2b4aStock,5,p1a2b4aGoal)
def p1a2b4aWitnesses := unpackWitnesses p1a2b4aStock [6668, 268805, 543237, 821765]
def p1a2b4aCuts : List Bound := [p1a2b3a4aFact]
def p1a2b4aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p1a2b4aData : Forest := fun _ => (0,0)
def p1a2b4aStates := dagTrace p1a2b4aMask p1a2b4aStock 4 p1a2b4aData
def p1a2b4aMoveCert : List (DagMoveRecord 256) := []
def p1a2b4aMoves := dagMoves p1a2b4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2b4aAutos : DagMovesOK p1a2b4aMask p1a2b4aGoal 256 p1a2b4aMoves := dagMovesOfCheck (by decide +kernel)
def p1a2b4aSample : DagSample := (0,0)
def p1a2b4aTags : Nat → List DagSignals := fun _ => []
def p1a2b4aCheck := dagCheckNode p1a2b4aMask p1a2b4aGoal none (dagKnownCloses p1a2b4aGoal p1a2b4aCuts) 0 p1a2b4aStates p1a2b4aMoves p1a2b4aLinks p1a2b4aSample p1a2b4aTags
def p1a2b4aRootAt (token : Nat) : Bool :=
  let s := rootState p1a2b4aStock 4 token
  !dagAllowedRoot p1a2b4aWitnesses s.2.1 || dagLocal p1a2b4aMask p1a2b4aGoal none (dagKnownCloses p1a2b4aGoal p1a2b4aCuts) s ||
  dagRef 0 p1a2b4aStates p1a2b4aMoves p1a2b4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2b4aRootAll_0 : treeBlock 0 16 p1a2b4aRootAt = true := by decide +kernel
theorem p1a2b4aRootAll : treeBlock 0 16 p1a2b4aRootAt = true := p1a2b4aRootAll_0
theorem p1a2b4aNodeAll : treeBlock 0 0 p1a2b4aCheck = true := rfl
theorem p1a2b4aRoots : dagCheckRoots p1a2b4aMask p1a2b4aGoal none (dagKnownCloses p1a2b4aGoal p1a2b4aCuts) p1a2b4aWitnesses (dagRef 0 p1a2b4aStates p1a2b4aMoves p1a2b4aLinks 0) p1a2b4aStock 4 = true := p1a2b4aRootAll
theorem p1a2b4aKnown : Known p1a2b4aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p1a2b3a4aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2b4aLower : Lower p1a2b4aMask p1a2b4aStock p1a2b4aGoal 5 := by
  apply lowerDag _ _ _ _ p1a2b4aAutos _ _ _ p1a2b4aKnown _ p1a2b4aRoots p1a2b4aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p1a2b4aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p2b3a4aMask : Word := 0xf0000000f0000000f0000000f0
abbrev p2b3a4aGoal : Word := targetWord &&& p2b3a4aMask
def p2b3a4aStock := projectDAGStock p2b3a4aMask sBase [0, 1, 5, 6]
def p2b3a4aFact : Bound := (p2b3a4aMask,p2b3a4aStock,5,p2b3a4aGoal)
def p2b3a4aWitnesses := unpackWitnesses p2b3a4aStock [18980, 281636, 543237, 821765]
def p2b3a4aCuts : List Bound := [p0a2b3a4aFact]
def p2b3a4aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p2b3a4aData : Forest := fun _ => (0,0)
def p2b3a4aStates := dagTrace p2b3a4aMask p2b3a4aStock 4 p2b3a4aData
def p2b3a4aMoveCert : List (DagMoveRecord 256) := []
def p2b3a4aMoves := dagMoves p2b3a4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b3a4aAutos : DagMovesOK p2b3a4aMask p2b3a4aGoal 256 p2b3a4aMoves := dagMovesOfCheck (by decide +kernel)
def p2b3a4aSample : DagSample := (0,0)
def p2b3a4aTags : Nat → List DagSignals := fun _ => []
def p2b3a4aCheck := dagCheckNode p2b3a4aMask p2b3a4aGoal none (dagKnownCloses p2b3a4aGoal p2b3a4aCuts) 0 p2b3a4aStates p2b3a4aMoves p2b3a4aLinks p2b3a4aSample p2b3a4aTags
def p2b3a4aRootAt (token : Nat) : Bool :=
  let s := rootState p2b3a4aStock 4 token
  !dagAllowedRoot p2b3a4aWitnesses s.2.1 || dagLocal p2b3a4aMask p2b3a4aGoal none (dagKnownCloses p2b3a4aGoal p2b3a4aCuts) s ||
  dagRef 0 p2b3a4aStates p2b3a4aMoves p2b3a4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b3a4aRootAll_0 : treeBlock 0 16 p2b3a4aRootAt = true := by decide +kernel
theorem p2b3a4aRootAll : treeBlock 0 16 p2b3a4aRootAt = true := p2b3a4aRootAll_0
theorem p2b3a4aNodeAll : treeBlock 0 0 p2b3a4aCheck = true := rfl
theorem p2b3a4aRoots : dagCheckRoots p2b3a4aMask p2b3a4aGoal none (dagKnownCloses p2b3a4aGoal p2b3a4aCuts) p2b3a4aWitnesses (dagRef 0 p2b3a4aStates p2b3a4aMoves p2b3a4aLinks 0) p2b3a4aStock 4 = true := p2b3a4aRootAll
theorem p2b3a4aKnown : Known p2b3a4aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2b3a4aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b3a4aLower : Lower p2b3a4aMask p2b3a4aStock p2b3a4aGoal 5 := by
  apply lowerDag _ _ _ _ p2b3a4aAutos _ _ _ p2b3a4aKnown _ p2b3a4aRoots p2b3a4aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p2b3a4aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p1a2b4a5aMask : Word := 0x30300000000000003030
abbrev p1a2b4a5aGoal : Word := targetWord &&& p1a2b4a5aMask
def p1a2b4a5aStock := projectDAGStock p1a2b4a5aMask sBase [0, 3, 6]
def p1a2b4a5aFact : Bound := (p1a2b4a5aMask,p1a2b4a5aStock,4,p1a2b4a5aGoal)
def p1a2b4a5aWitnesses := unpackWitnesses p1a2b4a5aStock [6668, 268805, 559621]
def p1a2b4a5aCuts : List Bound := []
def p1a2b4a5aLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p1a2b4a5aData : Forest := fun i => decodeNode 1 4 0xe i
def p1a2b4a5aStates := dagTrace p1a2b4a5aMask p1a2b4a5aStock 3 p1a2b4a5aData
def p1a2b4a5aMoveCert : List (DagMoveRecord 256) := []
def p1a2b4a5aMoves := dagMoves p1a2b4a5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2b4a5aAutos : DagMovesOK p1a2b4a5aMask p1a2b4a5aGoal 256 p1a2b4a5aMoves := dagMovesOfCheck (by decide +kernel)
def p1a2b4a5aSample : DagSample := (0x221300a4506034184c221140a0d,6)
def p1a2b4a5aTags := dagTraceTags p1a2b4a5aMask 6 (dagTagBases p1a2b4a5aStock 0x36b5b 0x22311 6) 3 p1a2b4a5aData
def p1a2b4a5aCheck := dagCheckNode p1a2b4a5aMask p1a2b4a5aGoal none (dagKnownCloses p1a2b4a5aGoal p1a2b4a5aCuts) 1 p1a2b4a5aStates p1a2b4a5aMoves p1a2b4a5aLinks p1a2b4a5aSample p1a2b4a5aTags
def p1a2b4a5aRootAt (token : Nat) : Bool :=
  let s := rootState p1a2b4a5aStock 3 token
  !dagAllowedRoot p1a2b4a5aWitnesses s.2.1 || dagLocal p1a2b4a5aMask p1a2b4a5aGoal none (dagKnownCloses p1a2b4a5aGoal p1a2b4a5aCuts) s ||
  dagRef 1 p1a2b4a5aStates p1a2b4a5aMoves p1a2b4a5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2b4a5aRootAll_0 : treeBlock 0 8 p1a2b4a5aRootAt = true := by decide +kernel
theorem p1a2b4a5aRootAll : treeBlock 0 8 p1a2b4a5aRootAt = true := p1a2b4a5aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2b4a5aNodeAll_0 : treeBlock 0 1 p1a2b4a5aCheck = true := by decide +kernel
theorem p1a2b4a5aNodeAll : treeBlock 0 1 p1a2b4a5aCheck = true := p1a2b4a5aNodeAll_0
theorem p1a2b4a5aRoots : dagCheckRoots p1a2b4a5aMask p1a2b4a5aGoal none (dagKnownCloses p1a2b4a5aGoal p1a2b4a5aCuts) p1a2b4a5aWitnesses (dagRef 1 p1a2b4a5aStates p1a2b4a5aMoves p1a2b4a5aLinks 0) p1a2b4a5aStock 3 = true := p1a2b4a5aRootAll
theorem p1a2b4a5aKnown : Known p1a2b4a5aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2b4a5aLower : Lower p1a2b4a5aMask p1a2b4a5aStock p1a2b4a5aGoal 4 := by
  apply lowerDag _ _ _ _ p1a2b4a5aAutos _ _ _ p1a2b4a5aKnown _ p1a2b4a5aRoots p1a2b4a5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p2b4a5aMask : Word := 0xf0f0000000000000f0f0
abbrev p2b4a5aGoal : Word := targetWord &&& p2b4a5aMask
def p2b4a5aStock := projectDAGStock p2b4a5aMask sBase [0, 1, 3, 6]
def p2b4a5aFact : Bound := (p2b4a5aMask,p2b4a5aStock,5,p2b4a5aGoal)
def p2b4a5aWitnesses := unpackWitnesses p2b4a5aStock [6668, 298052, 530949, 821765]
def p2b4a5aCuts : List Bound := [p1a2b4a5aFact]
def p2b4a5aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p2b4a5aData : Forest := fun _ => (0,0)
def p2b4a5aStates := dagTrace p2b4a5aMask p2b4a5aStock 4 p2b4a5aData
def p2b4a5aMoveCert : List (DagMoveRecord 256) := []
def p2b4a5aMoves := dagMoves p2b4a5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b4a5aAutos : DagMovesOK p2b4a5aMask p2b4a5aGoal 256 p2b4a5aMoves := dagMovesOfCheck (by decide +kernel)
def p2b4a5aSample : DagSample := (0,0)
def p2b4a5aTags : Nat → List DagSignals := fun _ => []
def p2b4a5aCheck := dagCheckNode p2b4a5aMask p2b4a5aGoal none (dagKnownCloses p2b4a5aGoal p2b4a5aCuts) 0 p2b4a5aStates p2b4a5aMoves p2b4a5aLinks p2b4a5aSample p2b4a5aTags
def p2b4a5aRootAt (token : Nat) : Bool :=
  let s := rootState p2b4a5aStock 4 token
  !dagAllowedRoot p2b4a5aWitnesses s.2.1 || dagLocal p2b4a5aMask p2b4a5aGoal none (dagKnownCloses p2b4a5aGoal p2b4a5aCuts) s ||
  dagRef 0 p2b4a5aStates p2b4a5aMoves p2b4a5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b4a5aRootAll_0 : treeBlock 0 16 p2b4a5aRootAt = true := by decide +kernel
theorem p2b4a5aRootAll : treeBlock 0 16 p2b4a5aRootAt = true := p2b4a5aRootAll_0
theorem p2b4a5aNodeAll : treeBlock 0 0 p2b4a5aCheck = true := rfl
theorem p2b4a5aRoots : dagCheckRoots p2b4a5aMask p2b4a5aGoal none (dagKnownCloses p2b4a5aGoal p2b4a5aCuts) p2b4a5aWitnesses (dagRef 0 p2b4a5aStates p2b4a5aMoves p2b4a5aLinks 0) p2b4a5aStock 4 = true := p2b4a5aRootAll
theorem p2b4a5aKnown : Known p2b4a5aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p1a2b4a5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b4a5aLower : Lower p2b4a5aMask p2b4a5aStock p2b4a5aGoal 5 := by
  apply lowerDag _ _ _ _ p2b4a5aAutos _ _ _ p2b4a5aKnown _ p2b4a5aRoots p2b4a5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p2b4a5aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p2b4a6aMask : Word := 0xf0f00000f0f0
abbrev p2b4a6aGoal : Word := targetWord &&& p2b4a6aMask
def p2b4a6aStock := projectDAGStock p2b4a6aMask sBase [0, 1, 3, 5]
def p2b4a6aFact : Bound := (p2b4a6aMask,p2b4a6aStock,4,p2b4a6aGoal)
def p2b4a6aWitnesses := unpackWitnesses p2b4a6aStock [6668, 281636, 530949, 805381]
def p2b4a6aCuts : List Bound := []
def p2b4a6aLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p2b4a6aData : Forest := fun i => decodeNode 1 5 0x1e i
def p2b4a6aStates := dagTrace p2b4a6aMask p2b4a6aStock 3 p2b4a6aData
def p2b4a6aMoveCert : List (DagMoveRecord 256) := []
def p2b4a6aMoves := dagMoves p2b4a6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b4a6aAutos : DagMovesOK p2b4a6aMask p2b4a6aGoal 256 p2b4a6aMoves := dagMovesOfCheck (by decide +kernel)
def p2b4a6aSample : DagSample := (0x1c26120940e25070340e0d,5)
def p2b4a6aTags := dagTraceTags p2b4a6aMask 5 (dagTagBases p2b4a6aStock 0xe0e0f 0x44ae5 5) 3 p2b4a6aData
def p2b4a6aCheck := dagCheckNode p2b4a6aMask p2b4a6aGoal none (dagKnownCloses p2b4a6aGoal p2b4a6aCuts) 1 p2b4a6aStates p2b4a6aMoves p2b4a6aLinks p2b4a6aSample p2b4a6aTags
def p2b4a6aRootAt (token : Nat) : Bool :=
  let s := rootState p2b4a6aStock 3 token
  !dagAllowedRoot p2b4a6aWitnesses s.2.1 || dagLocal p2b4a6aMask p2b4a6aGoal none (dagKnownCloses p2b4a6aGoal p2b4a6aCuts) s ||
  dagRef 1 p2b4a6aStates p2b4a6aMoves p2b4a6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b4a6aRootAll_0 : treeBlock 0 16 p2b4a6aRootAt = true := by decide +kernel
theorem p2b4a6aRootAll : treeBlock 0 16 p2b4a6aRootAt = true := p2b4a6aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b4a6aNodeAll_0 : treeBlock 0 1 p2b4a6aCheck = true := by decide +kernel
theorem p2b4a6aNodeAll : treeBlock 0 1 p2b4a6aCheck = true := p2b4a6aNodeAll_0
theorem p2b4a6aRoots : dagCheckRoots p2b4a6aMask p2b4a6aGoal none (dagKnownCloses p2b4a6aGoal p2b4a6aCuts) p2b4a6aWitnesses (dagRef 1 p2b4a6aStates p2b4a6aMoves p2b4a6aLinks 0) p2b4a6aStock 3 = true := p2b4a6aRootAll
theorem p2b4a6aKnown : Known p2b4a6aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b4a6aLower : Lower p2b4a6aMask p2b4a6aStock p2b4a6aGoal 4 := by
  apply lowerDag _ _ _ _ p2b4a6aAutos _ _ _ p2b4a6aKnown _ p2b4a6aRoots p2b4a6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p2b4aMask : Word := 0xf0f00000f0f00000f0f00000f0f0
abbrev p2b4aGoal : Word := targetWord &&& p2b4aMask
def p2b4aStock := projectDAGStock p2b4aMask sBase [0, 1, 3, 5, 6]
def p2b4aFact : Bound := (p2b4aMask,p2b4aStock,7,p2b4aGoal)
def p2b4aWitnesses := unpackWitnesses p2b4aStock [6668, 281636, 530949, 805381, 1083909]
def p2b4aCuts : List Bound := [p0a2b4aFact, p1a2b4aFact, p2b3a4aFact, p2b4a5aFact, p2b4a6aFact]
def p2b4aLinks : DagLinks := dagLookupLinks 0x119 0x70e001f 3 1 12 2 0 2
def p2b4aData : Forest := fun i => decodeNode 1 13 0x30e203e i
def p2b4aStates := dagTrace p2b4aMask p2b4aStock 6 p2b4aData
def p2b4aMoveCert : List (DagMoveRecord 256) := []
def p2b4aMoves := dagMoves p2b4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b4aAutos : DagMovesOK p2b4aMask p2b4aGoal 256 p2b4aMoves := dagMovesOfCheck (by decide +kernel)
def p2b4aSample : DagSample := (0x221900c46221140e0f221300a250703c586c22118582e070b84825028340a45,14)
def p2b4aTags := dagTraceTags p2b4aMask 14 (dagTagBases p2b4aStock 0x3a6185706da52e0d87 0x2a2001500d85220503 14) 6 p2b4aData
def p2b4aCheck := dagCheckNode p2b4aMask p2b4aGoal none (dagKnownCloses p2b4aGoal p2b4aCuts) 2 p2b4aStates p2b4aMoves p2b4aLinks p2b4aSample p2b4aTags
def p2b4aRootAt (token : Nat) : Bool :=
  let s := rootState p2b4aStock 6 token
  !dagAllowedRoot p2b4aWitnesses s.2.1 || dagLocal p2b4aMask p2b4aGoal none (dagKnownCloses p2b4aGoal p2b4aCuts) s ||
  dagRef 2 p2b4aStates p2b4aMoves p2b4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b4aRootAll_0 : treeBlock 0 32 p2b4aRootAt = true := by decide +kernel
theorem p2b4aRootAll : treeBlock 0 32 p2b4aRootAt = true := p2b4aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b4aNodeAll_0 : treeBlock 0 2 p2b4aCheck = true := by decide +kernel
theorem p2b4aNodeAll : treeBlock 0 2 p2b4aCheck = true := p2b4aNodeAll_0
theorem p2b4aRoots : dagCheckRoots p2b4aMask p2b4aGoal none (dagKnownCloses p2b4aGoal p2b4aCuts) p2b4aWitnesses (dagRef 2 p2b4aStates p2b4aMoves p2b4aLinks 0) p2b4aStock 6 = true := p2b4aRootAll
theorem p2b4aKnown : Known p2b4aCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p2b4a6aLower) p2b4a5aLower) p2b3a4aLower) p1a2b4aLower) p0a2b4aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b4aLower : Lower p2b4aMask p2b4aStock p2b4aGoal 7 := by
  apply lowerDag _ _ _ _ p2b4aAutos _ _ _ p2b4aKnown _ p2b4aRoots p2b4aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p2b4aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p1a4a5aMask : Word := 0x33330000000000003333
abbrev p1a4a5aGoal : Word := targetWord &&& p1a4a5aMask
def p1a4a5aStock := projectDAGStock p1a4a5aMask sBase [0, 2, 3, 6]
def p1a4a5aFact : Bound := (p1a4a5aMask,p1a4a5aStock,5,p1a4a5aGoal)
def p1a4a5aWitnesses := unpackWitnesses p1a4a5aStock [6668, 268809, 530949, 821765]
def p1a4a5aCuts : List Bound := [p0b1a4a5aFact]
def p1a4a5aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p1a4a5aData : Forest := fun _ => (0,0)
def p1a4a5aStates := dagTrace p1a4a5aMask p1a4a5aStock 4 p1a4a5aData
def p1a4a5aMoveCert : List (DagMoveRecord 256) := []
def p1a4a5aMoves := dagMoves p1a4a5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a4a5aAutos : DagMovesOK p1a4a5aMask p1a4a5aGoal 256 p1a4a5aMoves := dagMovesOfCheck (by decide +kernel)
def p1a4a5aSample : DagSample := (0,0)
def p1a4a5aTags : Nat → List DagSignals := fun _ => []
def p1a4a5aCheck := dagCheckNode p1a4a5aMask p1a4a5aGoal none (dagKnownCloses p1a4a5aGoal p1a4a5aCuts) 0 p1a4a5aStates p1a4a5aMoves p1a4a5aLinks p1a4a5aSample p1a4a5aTags
def p1a4a5aRootAt (token : Nat) : Bool :=
  let s := rootState p1a4a5aStock 4 token
  !dagAllowedRoot p1a4a5aWitnesses s.2.1 || dagLocal p1a4a5aMask p1a4a5aGoal none (dagKnownCloses p1a4a5aGoal p1a4a5aCuts) s ||
  dagRef 0 p1a4a5aStates p1a4a5aMoves p1a4a5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a4a5aRootAll_0 : treeBlock 0 16 p1a4a5aRootAt = true := by decide +kernel
theorem p1a4a5aRootAll : treeBlock 0 16 p1a4a5aRootAt = true := p1a4a5aRootAll_0
theorem p1a4a5aNodeAll : treeBlock 0 0 p1a4a5aCheck = true := rfl
theorem p1a4a5aRoots : dagCheckRoots p1a4a5aMask p1a4a5aGoal none (dagKnownCloses p1a4a5aGoal p1a4a5aCuts) p1a4a5aWitnesses (dagRef 0 p1a4a5aStates p1a4a5aMoves p1a4a5aLinks 0) p1a4a5aStock 4 = true := p1a4a5aRootAll
theorem p1a4a5aKnown : Known p1a4a5aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1a4a5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a4a5aLower : Lower p1a4a5aMask p1a4a5aStock p1a4a5aGoal 5 := by
  apply lowerDag _ _ _ _ p1a4a5aAutos _ _ _ p1a4a5aKnown _ p1a4a5aRoots p1a4a5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p1a4a5aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p1b4a5aMask : Word := 0xcccc000000000000cccc
abbrev p1b4a5aGoal : Word := targetWord &&& p1b4a5aMask
def p1b4a5aStock := projectDAGStock p1b4a5aMask sBase [0, 2, 3, 6]
def p1b4a5aFact : Bound := (p1b4a5aMask,p1b4a5aStock,5,p1b4a5aGoal)
def p1b4a5aWitnesses := unpackWitnesses p1b4a5aStock [7694, 269835, 531975, 822278]
def p1b4a5aCuts : List Bound := [p0b1b4a5aFact]
def p1b4a5aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p1b4a5aData : Forest := fun _ => (0,0)
def p1b4a5aStates := dagTrace p1b4a5aMask p1b4a5aStock 4 p1b4a5aData
def p1b4a5aMoveCert : List (DagMoveRecord 256) := []
def p1b4a5aMoves := dagMoves p1b4a5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b4a5aAutos : DagMovesOK p1b4a5aMask p1b4a5aGoal 256 p1b4a5aMoves := dagMovesOfCheck (by decide +kernel)
def p1b4a5aSample : DagSample := (0,0)
def p1b4a5aTags : Nat → List DagSignals := fun _ => []
def p1b4a5aCheck := dagCheckNode p1b4a5aMask p1b4a5aGoal none (dagKnownCloses p1b4a5aGoal p1b4a5aCuts) 0 p1b4a5aStates p1b4a5aMoves p1b4a5aLinks p1b4a5aSample p1b4a5aTags
def p1b4a5aRootAt (token : Nat) : Bool :=
  let s := rootState p1b4a5aStock 4 token
  !dagAllowedRoot p1b4a5aWitnesses s.2.1 || dagLocal p1b4a5aMask p1b4a5aGoal none (dagKnownCloses p1b4a5aGoal p1b4a5aCuts) s ||
  dagRef 0 p1b4a5aStates p1b4a5aMoves p1b4a5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b4a5aRootAll_0 : treeBlock 0 16 p1b4a5aRootAt = true := by decide +kernel
theorem p1b4a5aRootAll : treeBlock 0 16 p1b4a5aRootAt = true := p1b4a5aRootAll_0
theorem p1b4a5aNodeAll : treeBlock 0 0 p1b4a5aCheck = true := rfl
theorem p1b4a5aRoots : dagCheckRoots p1b4a5aMask p1b4a5aGoal none (dagKnownCloses p1b4a5aGoal p1b4a5aCuts) p1b4a5aWitnesses (dagRef 0 p1b4a5aStates p1b4a5aMoves p1b4a5aLinks 0) p1b4a5aStock 4 = true := p1b4a5aRootAll
theorem p1b4a5aKnown : Known p1b4a5aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1b4a5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b4a5aLower : Lower p1b4a5aMask p1b4a5aStock p1b4a5aGoal 5 := by
  apply lowerDag _ _ _ _ p1b4a5aAutos _ _ _ p1b4a5aKnown _ p1b4a5aRoots p1b4a5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p1b4a5aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p4a5aMask : Word := 0xffff000000000000ffff
abbrev p4a5aGoal : Word := targetWord &&& p4a5aMask
def p4a5aStock := projectDAGStock p4a5aMask sBase [0, 1, 2, 3, 6]
def p4a5aFact : Bound := (p4a5aMask,p4a5aStock,7,p4a5aGoal)
def p4a5aWitnesses := unpackWitnesses p4a5aStock [6668, 298052, 530953, 793093, 1083909]
def p4a5aCuts : List Bound := [p1a4a5aFact, p2b4a5aFact, p0b4a5aFact, p1b4a5aFact, p0b1a4a5aFact]
def p4a5aLinks : DagLinks := dagLookupLinks 0x24489121d3870e0701 0x863c703c6c395c3849373933292d192c001f 7 3 12 4 0 4
def p4a5aData : Forest := fun i => decodeNode 3 15 0x31e503cb87270e0c9b9933325a64b080f8 i
def p4a5aStates := dagTrace p4a5aMask p4a5aStock 6 p4a5aData
def p4a5aMoveCert : List (DagMoveRecord 256) := []
def p4a5aMoves := dagMoves p4a5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4a5aAutos : DagMovesOK p4a5aMask p4a5aGoal 256 p4a5aMoves := dagMovesOfCheck (by decide +kernel)
def p4a5aSample : DagSample := (0x29148448071180c460383c8845211181c0f22118120d201201048,12)
def p4a5aTags := dagTraceTags p4a5aMask 12 (dagTagBases p4a5aStock 0xf6b497bfc3b88d4 0x46a215bd87b0884 12) 6 p4a5aData
def p4a5aCheck := dagCheckNode p4a5aMask p4a5aGoal none (dagKnownCloses p4a5aGoal p4a5aCuts) 9 p4a5aStates p4a5aMoves p4a5aLinks p4a5aSample p4a5aTags
def p4a5aRootAt (token : Nat) : Bool :=
  let s := rootState p4a5aStock 6 token
  !dagAllowedRoot p4a5aWitnesses s.2.1 || dagLocal p4a5aMask p4a5aGoal none (dagKnownCloses p4a5aGoal p4a5aCuts) s ||
  dagRef 9 p4a5aStates p4a5aMoves p4a5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4a5aRootAll_0 : treeBlock 0 32 p4a5aRootAt = true := by decide +kernel
theorem p4a5aRootAll : treeBlock 0 32 p4a5aRootAt = true := p4a5aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4a5aNodeAll_0 : treeBlock 0 9 p4a5aCheck = true := by decide +kernel
theorem p4a5aNodeAll : treeBlock 0 9 p4a5aCheck = true := p4a5aNodeAll_0
theorem p4a5aRoots : dagCheckRoots p4a5aMask p4a5aGoal none (dagKnownCloses p4a5aGoal p4a5aCuts) p4a5aWitnesses (dagRef 9 p4a5aStates p4a5aMoves p4a5aLinks 0) p4a5aStock 6 = true := p4a5aRootAll
theorem p4a5aKnown : Known p4a5aCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1a4a5aLower) p1b4a5aLower) p0b4a5aLower) p2b4a5aLower) p1a4a5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4a5aLower : Lower p4a5aMask p4a5aStock p4a5aGoal 7 := by
  apply lowerDag _ _ _ _ p4a5aAutos _ _ _ p4a5aKnown _ p4a5aRoots p4a5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p4a5aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p0a3a4aMask : Word := 0x55000000550000005500000055
abbrev p0a3a4aGoal : Word := targetWord &&& p0a3a4aMask
def p0a3a4aStock := projectDAGStock p0a3a4aMask sBase [1, 2, 5, 6]
def p0a3a4aFact : Bound := (p0a3a4aMask,p0a3a4aStock,5,p0a3a4aGoal)
def p0a3a4aWitnesses := unpackWitnesses p0a3a4aStock [17440, 298050, 541698, 822278]
def p0a3a4aCuts : List Bound := [p0a2b3a4aFact]
def p0a3a4aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a3a4aData : Forest := fun _ => (0,0)
def p0a3a4aStates := dagTrace p0a3a4aMask p0a3a4aStock 4 p0a3a4aData
def p0a3a4aMoveCert : List (DagMoveRecord 256) := []
def p0a3a4aMoves := dagMoves p0a3a4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a4aAutos : DagMovesOK p0a3a4aMask p0a3a4aGoal 256 p0a3a4aMoves := dagMovesOfCheck (by decide +kernel)
def p0a3a4aSample : DagSample := (0,0)
def p0a3a4aTags : Nat → List DagSignals := fun _ => []
def p0a3a4aCheck := dagCheckNode p0a3a4aMask p0a3a4aGoal none (dagKnownCloses p0a3a4aGoal p0a3a4aCuts) 0 p0a3a4aStates p0a3a4aMoves p0a3a4aLinks p0a3a4aSample p0a3a4aTags
def p0a3a4aRootAt (token : Nat) : Bool :=
  let s := rootState p0a3a4aStock 4 token
  !dagAllowedRoot p0a3a4aWitnesses s.2.1 || dagLocal p0a3a4aMask p0a3a4aGoal none (dagKnownCloses p0a3a4aGoal p0a3a4aCuts) s ||
  dagRef 0 p0a3a4aStates p0a3a4aMoves p0a3a4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a4aRootAll_0 : treeBlock 0 16 p0a3a4aRootAt = true := by decide +kernel
theorem p0a3a4aRootAll : treeBlock 0 16 p0a3a4aRootAt = true := p0a3a4aRootAll_0
theorem p0a3a4aNodeAll : treeBlock 0 0 p0a3a4aCheck = true := rfl
theorem p0a3a4aRoots : dagCheckRoots p0a3a4aMask p0a3a4aGoal none (dagKnownCloses p0a3a4aGoal p0a3a4aCuts) p0a3a4aWitnesses (dagRef 0 p0a3a4aStates p0a3a4aMoves p0a3a4aLinks 0) p0a3a4aStock 4 = true := p0a3a4aRootAll
theorem p0a3a4aKnown : Known p0a3a4aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2b3a4aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a4aLower : Lower p0a3a4aMask p0a3a4aStock p0a3a4aGoal 5 := by
  apply lowerDag _ _ _ _ p0a3a4aAutos _ _ _ p0a3a4aKnown _ p0a3a4aRoots p0a3a4aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a3a4aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p1a3a4aMask : Word := 0x33000000330000003300000033
abbrev p1a3a4aGoal : Word := targetWord &&& p1a3a4aMask
def p1a3a4aStock := projectDAGStock p1a3a4aMask sBase [0, 2, 5, 6]
def p1a3a4aFact : Bound := (p1a3a4aMask,p1a3a4aStock,5,p1a3a4aGoal)
def p1a3a4aWitnesses := unpackWitnesses p1a3a4aStock [18980, 281121, 543237, 821765]
def p1a3a4aCuts : List Bound := [p0b1a3a4aFact]
def p1a3a4aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p1a3a4aData : Forest := fun _ => (0,0)
def p1a3a4aStates := dagTrace p1a3a4aMask p1a3a4aStock 4 p1a3a4aData
def p1a3a4aMoveCert : List (DagMoveRecord 256) := []
def p1a3a4aMoves := dagMoves p1a3a4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a3a4aAutos : DagMovesOK p1a3a4aMask p1a3a4aGoal 256 p1a3a4aMoves := dagMovesOfCheck (by decide +kernel)
def p1a3a4aSample : DagSample := (0,0)
def p1a3a4aTags : Nat → List DagSignals := fun _ => []
def p1a3a4aCheck := dagCheckNode p1a3a4aMask p1a3a4aGoal none (dagKnownCloses p1a3a4aGoal p1a3a4aCuts) 0 p1a3a4aStates p1a3a4aMoves p1a3a4aLinks p1a3a4aSample p1a3a4aTags
def p1a3a4aRootAt (token : Nat) : Bool :=
  let s := rootState p1a3a4aStock 4 token
  !dagAllowedRoot p1a3a4aWitnesses s.2.1 || dagLocal p1a3a4aMask p1a3a4aGoal none (dagKnownCloses p1a3a4aGoal p1a3a4aCuts) s ||
  dagRef 0 p1a3a4aStates p1a3a4aMoves p1a3a4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a3a4aRootAll_0 : treeBlock 0 16 p1a3a4aRootAt = true := by decide +kernel
theorem p1a3a4aRootAll : treeBlock 0 16 p1a3a4aRootAt = true := p1a3a4aRootAll_0
theorem p1a3a4aNodeAll : treeBlock 0 0 p1a3a4aCheck = true := rfl
theorem p1a3a4aRoots : dagCheckRoots p1a3a4aMask p1a3a4aGoal none (dagKnownCloses p1a3a4aGoal p1a3a4aCuts) p1a3a4aWitnesses (dagRef 0 p1a3a4aStates p1a3a4aMoves p1a3a4aLinks 0) p1a3a4aStock 4 = true := p1a3a4aRootAll
theorem p1a3a4aKnown : Known p1a3a4aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1a3a4aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a3a4aLower : Lower p1a3a4aMask p1a3a4aStock p1a3a4aGoal 5 := by
  apply lowerDag _ _ _ _ p1a3a4aAutos _ _ _ p1a3a4aKnown _ p1a3a4aRoots p1a3a4aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p1a3a4aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p3a4aMask : Word := 0xff000000ff000000ff000000ff
abbrev p3a4aGoal : Word := targetWord &&& p3a4aMask
def p3a4aStock := projectDAGStock p3a4aMask sBase [0, 1, 2, 5, 6]
def p3a4aFact : Bound := (p3a4aMask,p3a4aStock,7,p3a4aGoal)
def p3a4aWitnesses := unpackWitnesses p3a4aStock [18980, 279584, 543265, 803842, 1083909]
def p3a4aCuts : List Bound := [p0a3a4aFact, p1a3a4aFact, p2b3a4aFact, p0b3a4aFact]
def p3a4aLinks : DagLinks := dagLookupLinks 0x244891220b970e0701 0x863c73286c395c3849373933292d192c001f 7 3 12 4 0 4
def p3a4aData : Forest := fun i => decodeNode 3 15 0x31e5328987270e0c9b9933325a64b080f8 i
def p3a4aStates := dagTrace p3a4aMask p3a4aStock 6 p3a4aData
def p3a4aMoveCert : List (DagMoveRecord 256) := []
def p3a4aMoves := dagMoves p3a4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3a4aAutos : DagMovesOK p3a4aMask p3a4aGoal 256 p3a4aMoves := dagMovesOfCheck (by decide +kernel)
def p3a4aSample : DagSample := (0x28948422209840e472211448251088c8446108948846101800422,12)
def p3a4aTags := dagTraceTags p3a4aMask 12 (dagTagBases p3a4aStock 0x396e6b9dc535be8 0x69406a9c4511b28 12) 6 p3a4aData
def p3a4aCheck := dagCheckNode p3a4aMask p3a4aGoal none (dagKnownCloses p3a4aGoal p3a4aCuts) 9 p3a4aStates p3a4aMoves p3a4aLinks p3a4aSample p3a4aTags
def p3a4aRootAt (token : Nat) : Bool :=
  let s := rootState p3a4aStock 6 token
  !dagAllowedRoot p3a4aWitnesses s.2.1 || dagLocal p3a4aMask p3a4aGoal none (dagKnownCloses p3a4aGoal p3a4aCuts) s ||
  dagRef 9 p3a4aStates p3a4aMoves p3a4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3a4aRootAll_0 : treeBlock 0 32 p3a4aRootAt = true := by decide +kernel
theorem p3a4aRootAll : treeBlock 0 32 p3a4aRootAt = true := p3a4aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3a4aNodeAll_0 : treeBlock 0 9 p3a4aCheck = true := by decide +kernel
theorem p3a4aNodeAll : treeBlock 0 9 p3a4aCheck = true := p3a4aNodeAll_0
theorem p3a4aRoots : dagCheckRoots p3a4aMask p3a4aGoal none (dagKnownCloses p3a4aGoal p3a4aCuts) p3a4aWitnesses (dagRef 9 p3a4aStates p3a4aMoves p3a4aLinks 0) p3a4aStock 6 = true := p3a4aRootAll
theorem p3a4aKnown : Known p3a4aCuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b3a4aLower) p2b3a4aLower) p1a3a4aLower) p0a3a4aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3a4aLower : Lower p3a4aMask p3a4aStock p3a4aGoal 7 := by
  apply lowerDag _ _ _ _ p3a4aAutos _ _ _ p3a4aKnown _ p3a4aRoots p3a4aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p3a4aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

def p1a4aMask : Word := 0x3333000033330000333300003333
abbrev p1a4aGoal : Word := targetWord &&& p1a4aMask
def p1a4aStock := projectDAGStock p1a4aMask sBase [0, 2, 3, 5, 6]
def p1a4aFact : Bound := (p1a4aMask,p1a4aStock,6,p1a4aGoal)
def p1a4aWitnesses := unpackWitnesses p1a4aStock [6668, 268809, 530949, 805381, 1083909]
def p1a4aCuts : List Bound := [p0b1a4aFact]
def p1a4aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p1a4aData : Forest := fun _ => (0,0)
def p1a4aStates := dagTrace p1a4aMask p1a4aStock 5 p1a4aData
def p1a4aMoveCert : List (DagMoveRecord 256) := []
def p1a4aMoves := dagMoves p1a4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a4aAutos : DagMovesOK p1a4aMask p1a4aGoal 256 p1a4aMoves := dagMovesOfCheck (by decide +kernel)
def p1a4aSample : DagSample := (0,0)
def p1a4aTags : Nat → List DagSignals := fun _ => []
def p1a4aCheck := dagCheckNode p1a4aMask p1a4aGoal none (dagKnownCloses p1a4aGoal p1a4aCuts) 0 p1a4aStates p1a4aMoves p1a4aLinks p1a4aSample p1a4aTags
def p1a4aRootAt (token : Nat) : Bool :=
  let s := rootState p1a4aStock 5 token
  !dagAllowedRoot p1a4aWitnesses s.2.1 || dagLocal p1a4aMask p1a4aGoal none (dagKnownCloses p1a4aGoal p1a4aCuts) s ||
  dagRef 0 p1a4aStates p1a4aMoves p1a4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a4aRootAll_0 : treeBlock 0 32 p1a4aRootAt = true := by decide +kernel
theorem p1a4aRootAll : treeBlock 0 32 p1a4aRootAt = true := p1a4aRootAll_0
theorem p1a4aNodeAll : treeBlock 0 0 p1a4aCheck = true := rfl
theorem p1a4aRoots : dagCheckRoots p1a4aMask p1a4aGoal none (dagKnownCloses p1a4aGoal p1a4aCuts) p1a4aWitnesses (dagRef 0 p1a4aStates p1a4aMoves p1a4aLinks 0) p1a4aStock 5 = true := p1a4aRootAll
theorem p1a4aKnown : Known p1a4aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1a4aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a4aLower : Lower p1a4aMask p1a4aStock p1a4aGoal 6 := by
  apply lowerDag _ _ _ _ p1a4aAutos _ _ _ p1a4aKnown _ p1a4aRoots p1a4aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p1a4aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p1b4aMask : Word := 0xcccc0000cccc0000cccc0000cccc
abbrev p1b4aGoal : Word := targetWord &&& p1b4aMask
def p1b4aStock := projectDAGStock p1b4aMask sBase [0, 2, 3, 5, 6]
def p1b4aFact : Bound := (p1b4aMask,p1b4aStock,6,p1b4aGoal)
def p1b4aWitnesses := unpackWitnesses p1b4aStock [7694, 269835, 531975, 803842, 1084422]
def p1b4aCuts : List Bound := [p0b1b4aFact]
def p1b4aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p1b4aData : Forest := fun _ => (0,0)
def p1b4aStates := dagTrace p1b4aMask p1b4aStock 5 p1b4aData
def p1b4aMoveCert : List (DagMoveRecord 256) := []
def p1b4aMoves := dagMoves p1b4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b4aAutos : DagMovesOK p1b4aMask p1b4aGoal 256 p1b4aMoves := dagMovesOfCheck (by decide +kernel)
def p1b4aSample : DagSample := (0,0)
def p1b4aTags : Nat → List DagSignals := fun _ => []
def p1b4aCheck := dagCheckNode p1b4aMask p1b4aGoal none (dagKnownCloses p1b4aGoal p1b4aCuts) 0 p1b4aStates p1b4aMoves p1b4aLinks p1b4aSample p1b4aTags
def p1b4aRootAt (token : Nat) : Bool :=
  let s := rootState p1b4aStock 5 token
  !dagAllowedRoot p1b4aWitnesses s.2.1 || dagLocal p1b4aMask p1b4aGoal none (dagKnownCloses p1b4aGoal p1b4aCuts) s ||
  dagRef 0 p1b4aStates p1b4aMoves p1b4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b4aRootAll_0 : treeBlock 0 32 p1b4aRootAt = true := by decide +kernel
theorem p1b4aRootAll : treeBlock 0 32 p1b4aRootAt = true := p1b4aRootAll_0
theorem p1b4aNodeAll : treeBlock 0 0 p1b4aCheck = true := rfl
theorem p1b4aRoots : dagCheckRoots p1b4aMask p1b4aGoal none (dagKnownCloses p1b4aGoal p1b4aCuts) p1b4aWitnesses (dagRef 0 p1b4aStates p1b4aMoves p1b4aLinks 0) p1b4aStock 5 = true := p1b4aRootAll
theorem p1b4aKnown : Known p1b4aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1b4aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b4aLower : Lower p1b4aMask p1b4aStock p1b4aGoal 6 := by
  apply lowerDag _ _ _ _ p1b4aAutos _ _ _ p1b4aKnown _ p1b4aRoots p1b4aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p1b4aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p4aMask : Word := 0xffff0000ffff0000ffff0000ffff
abbrev p4aGoal : Word := targetWord &&& p4aMask
def p4aStock := projectDAGStock p4aMask sBase [0, 1, 2, 3, 5, 6]
def p4aFact : Bound := (p4aMask,p4aStock,9,p4aGoal)
def p4aWitnesses := unpackWitnesses p4aStock [6668, 279584, 530953, 793093, 1065986, 1346053]
def p4aCuts : List Bound := [p0b4aFact, p2b4aFact, p4a5aFact, p3a4aFact, p1a4aFact, p1b4aFact]
def p4aLinks : DagLinks := dagLookupLinks 0x318ac4e1 0x23104f447e8abd1098a003f 5 2 12 3 0 3
def p4aData : Forest := fun i => decodeNode 2 14 0x3d12f457d1131440fc i
def p4aStates := dagTrace p4aMask p4aStock 8 p4aData
def p4aMoveCert : List (DagMoveRecord 256) := []
def p4aMoves := dagMoves p4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4aAutos : DagMovesOK p4aMask p4aGoal 256 p4aMoves := dagMovesOfCheck (by decide +kernel)
def p4aSample : DagSample := (0xe461488c580d21914502b0389c160f149a4502a2012082610703c142a108940e0f071388846,17)
def p4aTags := dagTraceTags p4aMask 17 (dagTagBases p4aStock 0x245869b582bdb5b0bf3a6efe6c 0x4182d3086b995209e586dae4c 17) 8 p4aData
def p4aCheck := dagCheckNode p4aMask p4aGoal none (dagKnownCloses p4aGoal p4aCuts) 5 p4aStates p4aMoves p4aLinks p4aSample p4aTags
def p4aRootAt (token : Nat) : Bool :=
  let s := rootState p4aStock 8 token
  !dagAllowedRoot p4aWitnesses s.2.1 || dagLocal p4aMask p4aGoal none (dagKnownCloses p4aGoal p4aCuts) s ||
  dagRef 5 p4aStates p4aMoves p4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4aRootAll_0 : treeBlock 0 64 p4aRootAt = true := by decide +kernel
theorem p4aRootAll : treeBlock 0 64 p4aRootAt = true := p4aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4aNodeAll_0 : treeBlock 0 5 p4aCheck = true := by decide +kernel
theorem p4aNodeAll : treeBlock 0 5 p4aCheck = true := p4aNodeAll_0
theorem p4aRoots : dagCheckRoots p4aMask p4aGoal none (dagKnownCloses p4aGoal p4aCuts) p4aWitnesses (dagRef 5 p4aStates p4aMoves p4aLinks 0) p4aStock 8 = true := p4aRootAll
theorem p4aKnown : Known p4aCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p1b4aLower) p1a4aLower) p3a4aLower) p4a5aLower) p2b4aLower) p0b4aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4aLower : Lower p4aMask p4aStock p4aGoal 9 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p0a1a2a3aMask : Word := 0x10001000100010001000100010001
abbrev p0a1a2a3aGoal : Word := targetWord &&& p0a1a2a3aMask
def p0a1a2a3aStock := projectDAGStock p0a1a2a3aMask sBase [4, 5, 6]
def p0a1a2a3aFact : Bound := (p0a1a2a3aMask,p0a1a2a3aStock,4,p0a1a2a3aGoal)
def p0a1a2a3aWitnesses := unpackWitnesses p0a1a2a3aStock [24608, 286736, 565264]
def p0a1a2a3aCuts : List Bound := []
def p0a1a2a3aLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p0a1a2a3aData : Forest := fun i => decodeNode 1 4 0xe i
def p0a1a2a3aStates := dagTrace p0a1a2a3aMask p0a1a2a3aStock 3 p0a1a2a3aData
def p0a1a2a3aMoveCert : List (DagMoveRecord 256) := []
def p0a1a2a3aMoves := dagMoves p0a1a2a3aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2a3aAutos : DagMovesOK p0a1a2a3aMask p0a1a2a3aGoal 256 p0a1a2a3aMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a2a3aSample : DagSample := (0x201802050100c04060201402030,6)
def p0a1a2a3aTags := dagTraceTags p0a1a2a3aMask 6 (dagTagBases p0a1a2a3aStock 0x36b5b 0x22311 6) 3 p0a1a2a3aData
def p0a1a2a3aCheck := dagCheckNode p0a1a2a3aMask p0a1a2a3aGoal none (dagKnownCloses p0a1a2a3aGoal p0a1a2a3aCuts) 1 p0a1a2a3aStates p0a1a2a3aMoves p0a1a2a3aLinks p0a1a2a3aSample p0a1a2a3aTags
def p0a1a2a3aRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a2a3aStock 3 token
  !dagAllowedRoot p0a1a2a3aWitnesses s.2.1 || dagLocal p0a1a2a3aMask p0a1a2a3aGoal none (dagKnownCloses p0a1a2a3aGoal p0a1a2a3aCuts) s ||
  dagRef 1 p0a1a2a3aStates p0a1a2a3aMoves p0a1a2a3aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2a3aRootAll_0 : treeBlock 0 8 p0a1a2a3aRootAt = true := by decide +kernel
theorem p0a1a2a3aRootAll : treeBlock 0 8 p0a1a2a3aRootAt = true := p0a1a2a3aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2a3aNodeAll_0 : treeBlock 0 1 p0a1a2a3aCheck = true := by decide +kernel
theorem p0a1a2a3aNodeAll : treeBlock 0 1 p0a1a2a3aCheck = true := p0a1a2a3aNodeAll_0
theorem p0a1a2a3aRoots : dagCheckRoots p0a1a2a3aMask p0a1a2a3aGoal none (dagKnownCloses p0a1a2a3aGoal p0a1a2a3aCuts) p0a1a2a3aWitnesses (dagRef 1 p0a1a2a3aStates p0a1a2a3aMoves p0a1a2a3aLinks 0) p0a1a2a3aStock 3 = true := p0a1a2a3aRootAll
theorem p0a1a2a3aKnown : Known p0a1a2a3aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2a3aLower : Lower p0a1a2a3aMask p0a1a2a3aStock p0a1a2a3aGoal 4 := by
  apply lowerDag _ _ _ _ p0a1a2a3aAutos _ _ _ p0a1a2a3aKnown _ p0a1a2a3aRoots p0a1a2a3aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a1a2aMask : Word := 0x1010101010101010101010101010101
abbrev p0a1a2aGoal : Word := targetWord &&& p0a1a2aMask
def p0a1a2aStock := projectDAGStock p0a1a2aMask sBase [3, 4, 5, 6]
def p0a1a2aFact : Bound := (p0a1a2aMask,p0a1a2aStock,5,p0a1a2aGoal)
def p0a1a2aWitnesses := unpackWitnesses p0a1a2aStock [12304, 274440, 548880, 823304]
def p0a1a2aCuts : List Bound := [p0a1a2a3aFact]
def p0a1a2aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a1a2aData : Forest := fun _ => (0,0)
def p0a1a2aStates := dagTrace p0a1a2aMask p0a1a2aStock 4 p0a1a2aData
def p0a1a2aMoveCert : List (DagMoveRecord 256) := []
def p0a1a2aMoves := dagMoves p0a1a2aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2aAutos : DagMovesOK p0a1a2aMask p0a1a2aGoal 256 p0a1a2aMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a2aSample : DagSample := (0,0)
def p0a1a2aTags : Nat → List DagSignals := fun _ => []
def p0a1a2aCheck := dagCheckNode p0a1a2aMask p0a1a2aGoal none (dagKnownCloses p0a1a2aGoal p0a1a2aCuts) 0 p0a1a2aStates p0a1a2aMoves p0a1a2aLinks p0a1a2aSample p0a1a2aTags
def p0a1a2aRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a2aStock 4 token
  !dagAllowedRoot p0a1a2aWitnesses s.2.1 || dagLocal p0a1a2aMask p0a1a2aGoal none (dagKnownCloses p0a1a2aGoal p0a1a2aCuts) s ||
  dagRef 0 p0a1a2aStates p0a1a2aMoves p0a1a2aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2aRootAll_0 : treeBlock 0 16 p0a1a2aRootAt = true := by decide +kernel
theorem p0a1a2aRootAll : treeBlock 0 16 p0a1a2aRootAt = true := p0a1a2aRootAll_0
theorem p0a1a2aNodeAll : treeBlock 0 0 p0a1a2aCheck = true := rfl
theorem p0a1a2aRoots : dagCheckRoots p0a1a2aMask p0a1a2aGoal none (dagKnownCloses p0a1a2aGoal p0a1a2aCuts) p0a1a2aWitnesses (dagRef 0 p0a1a2aStates p0a1a2aMoves p0a1a2aLinks 0) p0a1a2aStock 4 = true := p0a1a2aRootAll
theorem p0a1a2aKnown : Known p0a1a2aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a2a3aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2aLower : Lower p0a1a2aMask p0a1a2aStock p0a1a2aGoal 5 := by
  apply lowerDag _ _ _ _ p0a1a2aAutos _ _ _ p0a1a2aKnown _ p0a1a2aRoots p0a1a2aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a1a2aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a2a3aMask : Word := 0x50005000500050005000500050005
abbrev p0a2a3aGoal : Word := targetWord &&& p0a2a3aMask
def p0a2a3aStock := projectDAGStock p0a2a3aMask sBase [1, 4, 5, 6]
def p0a2a3aFact : Bound := (p0a2a3aMask,p0a2a3aStock,5,p0a2a3aGoal)
def p0a2a3aWitnesses := unpackWitnesses p0a2a3aStock [17440, 286752, 541698, 827408]
def p0a2a3aCuts : List Bound := [p0a1a2a3aFact]
def p0a2a3aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a2a3aData : Forest := fun _ => (0,0)
def p0a2a3aStates := dagTrace p0a2a3aMask p0a2a3aStock 4 p0a2a3aData
def p0a2a3aMoveCert : List (DagMoveRecord 256) := []
def p0a2a3aMoves := dagMoves p0a2a3aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3aAutos : DagMovesOK p0a2a3aMask p0a2a3aGoal 256 p0a2a3aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2a3aSample : DagSample := (0,0)
def p0a2a3aTags : Nat → List DagSignals := fun _ => []
def p0a2a3aCheck := dagCheckNode p0a2a3aMask p0a2a3aGoal none (dagKnownCloses p0a2a3aGoal p0a2a3aCuts) 0 p0a2a3aStates p0a2a3aMoves p0a2a3aLinks p0a2a3aSample p0a2a3aTags
def p0a2a3aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2a3aStock 4 token
  !dagAllowedRoot p0a2a3aWitnesses s.2.1 || dagLocal p0a2a3aMask p0a2a3aGoal none (dagKnownCloses p0a2a3aGoal p0a2a3aCuts) s ||
  dagRef 0 p0a2a3aStates p0a2a3aMoves p0a2a3aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3aRootAll_0 : treeBlock 0 16 p0a2a3aRootAt = true := by decide +kernel
theorem p0a2a3aRootAll : treeBlock 0 16 p0a2a3aRootAt = true := p0a2a3aRootAll_0
theorem p0a2a3aNodeAll : treeBlock 0 0 p0a2a3aCheck = true := rfl
theorem p0a2a3aRoots : dagCheckRoots p0a2a3aMask p0a2a3aGoal none (dagKnownCloses p0a2a3aGoal p0a2a3aCuts) p0a2a3aWitnesses (dagRef 0 p0a2a3aStates p0a2a3aMoves p0a2a3aLinks 0) p0a2a3aStock 4 = true := p0a2a3aRootAll
theorem p0a2a3aKnown : Known p0a2a3aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a2a3aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3aLower : Lower p0a2a3aMask p0a2a3aStock p0a2a3aGoal 5 := by
  apply lowerDag _ _ _ _ p0a2a3aAutos _ _ _ p0a2a3aKnown _ p0a2a3aRoots p0a2a3aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a2a3aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a2a4aMask : Word := 0x505000005050000050500000505
abbrev p0a2a4aGoal : Word := targetWord &&& p0a2a4aMask
def p0a2a4aStock := projectDAGStock p0a2a4aMask sBase [1, 3, 5, 6]
def p0a2a4aFact : Bound := (p0a2a4aMask,p0a2a4aStock,4,p0a2a4aGoal)
def p0a2a4aWitnesses := unpackWitnesses p0a2a4aStock [17440, 299072, 541698, 823304]
def p0a2a4aCuts : List Bound := []
def p0a2a4aLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p0a2a4aData : Forest := fun i => decodeNode 1 5 0x1e i
def p0a2a4aStates := dagTrace p0a2a4aMask p0a2a4aStock 3 p0a2a4aData
def p0a2a4aMoveCert : List (DagMoveRecord 256) := []
def p0a2a4aMoves := dagMoves p0a2a4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a4aAutos : DagMovesOK p0a2a4aMask p0a2a4aGoal 256 p0a2a4aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2a4aSample : DagSample := (0x8060051205022141801422,5)
def p0a2a4aTags := dagTraceTags p0a2a4aMask 5 (dagTagBases p0a2a4aStock 0xd5d05 0x819e9 5) 3 p0a2a4aData
def p0a2a4aCheck := dagCheckNode p0a2a4aMask p0a2a4aGoal none (dagKnownCloses p0a2a4aGoal p0a2a4aCuts) 1 p0a2a4aStates p0a2a4aMoves p0a2a4aLinks p0a2a4aSample p0a2a4aTags
def p0a2a4aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2a4aStock 3 token
  !dagAllowedRoot p0a2a4aWitnesses s.2.1 || dagLocal p0a2a4aMask p0a2a4aGoal none (dagKnownCloses p0a2a4aGoal p0a2a4aCuts) s ||
  dagRef 1 p0a2a4aStates p0a2a4aMoves p0a2a4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a4aRootAll_0 : treeBlock 0 16 p0a2a4aRootAt = true := by decide +kernel
theorem p0a2a4aRootAll : treeBlock 0 16 p0a2a4aRootAt = true := p0a2a4aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a4aNodeAll_0 : treeBlock 0 1 p0a2a4aCheck = true := by decide +kernel
theorem p0a2a4aNodeAll : treeBlock 0 1 p0a2a4aCheck = true := p0a2a4aNodeAll_0
theorem p0a2a4aRoots : dagCheckRoots p0a2a4aMask p0a2a4aGoal none (dagKnownCloses p0a2a4aGoal p0a2a4aCuts) p0a2a4aWitnesses (dagRef 1 p0a2a4aStates p0a2a4aMoves p0a2a4aLinks 0) p0a2a4aStock 3 = true := p0a2a4aRootAll
theorem p0a2a4aKnown : Known p0a2a4aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a4aLower : Lower p0a2a4aMask p0a2a4aStock p0a2a4aGoal 4 := by
  apply lowerDag _ _ _ _ p0a2a4aAutos _ _ _ p0a2a4aKnown _ p0a2a4aRoots p0a2a4aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a1a2a5aMask : Word := 0x10101010000000001010101
abbrev p0a1a2a5aGoal : Word := targetWord &&& p0a1a2a5aMask
def p0a1a2a5aStock := projectDAGStock p0a1a2a5aMask sBase [3, 4, 6]
def p0a1a2a5aFact : Bound := (p0a1a2a5aMask,p0a1a2a5aStock,4,p0a1a2a5aGoal)
def p0a1a2a5aWitnesses := unpackWitnesses p0a1a2a5aStock [12304, 274440, 561160]
def p0a1a2a5aCuts : List Bound := []
def p0a1a2a5aLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p0a1a2a5aData : Forest := fun i => decodeNode 1 4 0xe i
def p0a1a2a5aStates := dagTrace p0a1a2a5aMask p0a1a2a5aStock 3 p0a1a2a5aData
def p0a1a2a5aMoveCert : List (DagMoveRecord 256) := []
def p0a1a2a5aMoves := dagMoves p0a1a2a5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2a5aAutos : DagMovesOK p0a1a2a5aMask p0a1a2a5aGoal 256 p0a1a2a5aMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a2a5aSample : DagSample := (0x201401048080602050201201018,6)
def p0a1a2a5aTags := dagTraceTags p0a1a2a5aMask 6 (dagTagBases p0a1a2a5aStock 0x36b5b 0x22311 6) 3 p0a1a2a5aData
def p0a1a2a5aCheck := dagCheckNode p0a1a2a5aMask p0a1a2a5aGoal none (dagKnownCloses p0a1a2a5aGoal p0a1a2a5aCuts) 1 p0a1a2a5aStates p0a1a2a5aMoves p0a1a2a5aLinks p0a1a2a5aSample p0a1a2a5aTags
def p0a1a2a5aRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a2a5aStock 3 token
  !dagAllowedRoot p0a1a2a5aWitnesses s.2.1 || dagLocal p0a1a2a5aMask p0a1a2a5aGoal none (dagKnownCloses p0a1a2a5aGoal p0a1a2a5aCuts) s ||
  dagRef 1 p0a1a2a5aStates p0a1a2a5aMoves p0a1a2a5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2a5aRootAll_0 : treeBlock 0 8 p0a1a2a5aRootAt = true := by decide +kernel
theorem p0a1a2a5aRootAll : treeBlock 0 8 p0a1a2a5aRootAt = true := p0a1a2a5aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2a5aNodeAll_0 : treeBlock 0 1 p0a1a2a5aCheck = true := by decide +kernel
theorem p0a1a2a5aNodeAll : treeBlock 0 1 p0a1a2a5aCheck = true := p0a1a2a5aNodeAll_0
theorem p0a1a2a5aRoots : dagCheckRoots p0a1a2a5aMask p0a1a2a5aGoal none (dagKnownCloses p0a1a2a5aGoal p0a1a2a5aCuts) p0a1a2a5aWitnesses (dagRef 1 p0a1a2a5aStates p0a1a2a5aMoves p0a1a2a5aLinks 0) p0a1a2a5aStock 3 = true := p0a1a2a5aRootAll
theorem p0a1a2a5aKnown : Known p0a1a2a5aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2a5aLower : Lower p0a1a2a5aMask p0a1a2a5aStock p0a1a2a5aGoal 4 := by
  apply lowerDag _ _ _ _ p0a1a2a5aAutos _ _ _ p0a1a2a5aKnown _ p0a1a2a5aRoots p0a1a2a5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a1b2a5aMask : Word := 0x40404040000000004040404
abbrev p0a1b2a5aGoal : Word := targetWord &&& p0a1b2a5aMask
def p0a1b2a5aStock := projectDAGStock p0a1b2a5aMask sBase [3, 4, 6]
def p0a1b2a5aFact : Bound := (p0a1b2a5aMask,p0a1b2a5aStock,4,p0a1b2a5aGoal)
def p0a1b2a5aWitnesses := unpackWitnesses p0a1b2a5aStock [13330, 275466, 562186]
def p0a1b2a5aCuts : List Bound := []
def p0a1b2a5aLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p0a1b2a5aData : Forest := fun i => decodeNode 1 4 0xe i
def p0a1b2a5aStates := dagTrace p0a1b2a5aMask p0a1b2a5aStock 3 p0a1b2a5aData
def p0a1b2a5aMoveCert : List (DagMoveRecord 256) := []
def p0a1b2a5aMoves := dagMoves p0a1b2a5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1b2a5aAutos : DagMovesOK p0a1b2a5aMask p0a1b2a5aGoal 256 p0a1b2a5aMoves := dagMovesOfCheck (by decide +kernel)
def p0a1b2a5aSample : DagSample := (0x21148144a09068245221128141a,6)
def p0a1b2a5aTags := dagTraceTags p0a1b2a5aMask 6 (dagTagBases p0a1b2a5aStock 0x36b5b 0x22311 6) 3 p0a1b2a5aData
def p0a1b2a5aCheck := dagCheckNode p0a1b2a5aMask p0a1b2a5aGoal none (dagKnownCloses p0a1b2a5aGoal p0a1b2a5aCuts) 1 p0a1b2a5aStates p0a1b2a5aMoves p0a1b2a5aLinks p0a1b2a5aSample p0a1b2a5aTags
def p0a1b2a5aRootAt (token : Nat) : Bool :=
  let s := rootState p0a1b2a5aStock 3 token
  !dagAllowedRoot p0a1b2a5aWitnesses s.2.1 || dagLocal p0a1b2a5aMask p0a1b2a5aGoal none (dagKnownCloses p0a1b2a5aGoal p0a1b2a5aCuts) s ||
  dagRef 1 p0a1b2a5aStates p0a1b2a5aMoves p0a1b2a5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1b2a5aRootAll_0 : treeBlock 0 8 p0a1b2a5aRootAt = true := by decide +kernel
theorem p0a1b2a5aRootAll : treeBlock 0 8 p0a1b2a5aRootAt = true := p0a1b2a5aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1b2a5aNodeAll_0 : treeBlock 0 1 p0a1b2a5aCheck = true := by decide +kernel
theorem p0a1b2a5aNodeAll : treeBlock 0 1 p0a1b2a5aCheck = true := p0a1b2a5aNodeAll_0
theorem p0a1b2a5aRoots : dagCheckRoots p0a1b2a5aMask p0a1b2a5aGoal none (dagKnownCloses p0a1b2a5aGoal p0a1b2a5aCuts) p0a1b2a5aWitnesses (dagRef 1 p0a1b2a5aStates p0a1b2a5aMoves p0a1b2a5aLinks 0) p0a1b2a5aStock 3 = true := p0a1b2a5aRootAll
theorem p0a1b2a5aKnown : Known p0a1b2a5aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1b2a5aLower : Lower p0a1b2a5aMask p0a1b2a5aStock p0a1b2a5aGoal 4 := by
  apply lowerDag _ _ _ _ p0a1b2a5aAutos _ _ _ p0a1b2a5aKnown _ p0a1b2a5aRoots p0a1b2a5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a1b2aMask : Word := 0x4040404040404040404040404040404
abbrev p0a1b2aGoal : Word := targetWord &&& p0a1b2aMask
def p0a1b2aStock := projectDAGStock p0a1b2aMask sBase [3, 4, 5, 6]
def p0a1b2aFact : Bound := (p0a1b2aMask,p0a1b2aStock,5,p0a1b2aGoal)
def p0a1b2aWitnesses := unpackWitnesses p0a1b2aStock [13330, 275466, 541698, 824330]
def p0a1b2aCuts : List Bound := [p0a1b2a5aFact]
def p0a1b2aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a1b2aData : Forest := fun _ => (0,0)
def p0a1b2aStates := dagTrace p0a1b2aMask p0a1b2aStock 4 p0a1b2aData
def p0a1b2aMoveCert : List (DagMoveRecord 256) := []
def p0a1b2aMoves := dagMoves p0a1b2aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1b2aAutos : DagMovesOK p0a1b2aMask p0a1b2aGoal 256 p0a1b2aMoves := dagMovesOfCheck (by decide +kernel)
def p0a1b2aSample : DagSample := (0,0)
def p0a1b2aTags : Nat → List DagSignals := fun _ => []
def p0a1b2aCheck := dagCheckNode p0a1b2aMask p0a1b2aGoal none (dagKnownCloses p0a1b2aGoal p0a1b2aCuts) 0 p0a1b2aStates p0a1b2aMoves p0a1b2aLinks p0a1b2aSample p0a1b2aTags
def p0a1b2aRootAt (token : Nat) : Bool :=
  let s := rootState p0a1b2aStock 4 token
  !dagAllowedRoot p0a1b2aWitnesses s.2.1 || dagLocal p0a1b2aMask p0a1b2aGoal none (dagKnownCloses p0a1b2aGoal p0a1b2aCuts) s ||
  dagRef 0 p0a1b2aStates p0a1b2aMoves p0a1b2aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1b2aRootAll_0 : treeBlock 0 16 p0a1b2aRootAt = true := by decide +kernel
theorem p0a1b2aRootAll : treeBlock 0 16 p0a1b2aRootAt = true := p0a1b2aRootAll_0
theorem p0a1b2aNodeAll : treeBlock 0 0 p0a1b2aCheck = true := rfl
theorem p0a1b2aRoots : dagCheckRoots p0a1b2aMask p0a1b2aGoal none (dagKnownCloses p0a1b2aGoal p0a1b2aCuts) p0a1b2aWitnesses (dagRef 0 p0a1b2aStates p0a1b2aMoves p0a1b2aLinks 0) p0a1b2aStock 4 = true := p0a1b2aRootAll
theorem p0a1b2aKnown : Known p0a1b2aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1b2a5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1b2aLower : Lower p0a1b2aMask p0a1b2aStock p0a1b2aGoal 5 := by
  apply lowerDag _ _ _ _ p0a1b2aAutos _ _ _ p0a1b2aKnown _ p0a1b2aRoots p0a1b2aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a1b2aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a2a5aMask : Word := 0x50505050000000005050505
abbrev p0a2a5aGoal : Word := targetWord &&& p0a2a5aMask
def p0a2a5aStock := projectDAGStock p0a2a5aMask sBase [1, 3, 4, 6]
def p0a2a5aFact : Bound := (p0a2a5aMask,p0a2a5aStock,4,p0a2a5aGoal)
def p0a2a5aWitnesses := unpackWitnesses p0a2a5aStock [274448, 536584, 823304]
def p0a2a5aCuts : List Bound := [p0a1a2a5aFact]
def p0a2a5aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a2a5aData : Forest := fun _ => (0,0)
def p0a2a5aStates := dagTrace p0a2a5aMask p0a2a5aStock 3 p0a2a5aData
def p0a2a5aMoveCert : List (DagMoveRecord 256) := []
def p0a2a5aMoves := dagMoves p0a2a5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a5aAutos : DagMovesOK p0a2a5aMask p0a2a5aGoal 256 p0a2a5aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2a5aSample : DagSample := (0,0)
def p0a2a5aTags : Nat → List DagSignals := fun _ => []
def p0a2a5aCheck := dagCheckNode p0a2a5aMask p0a2a5aGoal none (dagKnownCloses p0a2a5aGoal p0a2a5aCuts) 0 p0a2a5aStates p0a2a5aMoves p0a2a5aLinks p0a2a5aSample p0a2a5aTags
def p0a2a5aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2a5aStock 3 token
  !dagAllowedRoot p0a2a5aWitnesses s.2.1 || dagLocal p0a2a5aMask p0a2a5aGoal none (dagKnownCloses p0a2a5aGoal p0a2a5aCuts) s ||
  dagRef 0 p0a2a5aStates p0a2a5aMoves p0a2a5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a5aRootAll_0 : treeBlock 0 16 p0a2a5aRootAt = true := by decide +kernel
theorem p0a2a5aRootAll : treeBlock 0 16 p0a2a5aRootAt = true := p0a2a5aRootAll_0
theorem p0a2a5aNodeAll : treeBlock 0 0 p0a2a5aCheck = true := rfl
theorem p0a2a5aRoots : dagCheckRoots p0a2a5aMask p0a2a5aGoal none (dagKnownCloses p0a2a5aGoal p0a2a5aCuts) p0a2a5aWitnesses (dagRef 0 p0a2a5aStates p0a2a5aMoves p0a2a5aLinks 0) p0a2a5aStock 3 = true := p0a2a5aRootAll
theorem p0a2a5aKnown : Known p0a2a5aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a2a5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a5aLower : Lower p0a2a5aMask p0a2a5aStock p0a2a5aGoal 4 := by
  apply lowerDag _ _ _ _ p0a2a5aAutos _ _ _ p0a2a5aKnown _ p0a2a5aRoots p0a2a5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a2a5aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a2a6aMask : Word := 0x505050505050505
abbrev p0a2a6aGoal : Word := targetWord &&& p0a2a6aMask
def p0a2a6aStock := projectDAGStock p0a2a6aMask sBase [1, 3, 4, 5]
def p0a2a6aFact : Bound := (p0a2a6aMask,p0a2a6aStock,4,p0a2a6aGoal)
def p0a2a6aWitnesses := unpackWitnesses p0a2a6aStock [17440, 274448, 536584, 803842]
def p0a2a6aCuts : List Bound := []
def p0a2a6aLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p0a2a6aData : Forest := fun i => decodeNode 1 5 0x1e i
def p0a2a6aStates := dagTrace p0a2a6aMask p0a2a6aStock 3 p0a2a6aData
def p0a2a6aMoveCert : List (DagMoveRecord 256) := []
def p0a2a6aMoves := dagMoves p0a2a6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a6aAutos : DagMovesOK p0a2a6aMask p0a2a6aGoal 256 p0a2a6aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2a6aSample : DagSample := (0x4030050882418090c01418,5)
def p0a2a6aTags := dagTraceTags p0a2a6aMask 5 (dagTagBases p0a2a6aStock 0xd5ca8 0x8192f 5) 3 p0a2a6aData
def p0a2a6aCheck := dagCheckNode p0a2a6aMask p0a2a6aGoal none (dagKnownCloses p0a2a6aGoal p0a2a6aCuts) 1 p0a2a6aStates p0a2a6aMoves p0a2a6aLinks p0a2a6aSample p0a2a6aTags
def p0a2a6aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2a6aStock 3 token
  !dagAllowedRoot p0a2a6aWitnesses s.2.1 || dagLocal p0a2a6aMask p0a2a6aGoal none (dagKnownCloses p0a2a6aGoal p0a2a6aCuts) s ||
  dagRef 1 p0a2a6aStates p0a2a6aMoves p0a2a6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a6aRootAll_0 : treeBlock 0 16 p0a2a6aRootAt = true := by decide +kernel
theorem p0a2a6aRootAll : treeBlock 0 16 p0a2a6aRootAt = true := p0a2a6aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a6aNodeAll_0 : treeBlock 0 1 p0a2a6aCheck = true := by decide +kernel
theorem p0a2a6aNodeAll : treeBlock 0 1 p0a2a6aCheck = true := p0a2a6aNodeAll_0
theorem p0a2a6aRoots : dagCheckRoots p0a2a6aMask p0a2a6aGoal none (dagKnownCloses p0a2a6aGoal p0a2a6aCuts) p0a2a6aWitnesses (dagRef 1 p0a2a6aStates p0a2a6aMoves p0a2a6aLinks 0) p0a2a6aStock 3 = true := p0a2a6aRootAll
theorem p0a2a6aKnown : Known p0a2a6aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a6aLower : Lower p0a2a6aMask p0a2a6aStock p0a2a6aGoal 4 := by
  apply lowerDag _ _ _ _ p0a2a6aAutos _ _ _ p0a2a6aKnown _ p0a2a6aRoots p0a2a6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a2aMask : Word := 0x5050505050505050505050505050505
abbrev p0a2aGoal : Word := targetWord &&& p0a2aMask
def p0a2aStock := projectDAGStock p0a2aMask sBase [1, 3, 4, 5, 6]
def p0a2aFact : Bound := (p0a2aMask,p0a2aStock,7,p0a2aGoal)
def p0a2aWitnesses := unpackWitnesses p0a2aStock [17440, 274448, 536584, 803842, 1085448]
def p0a2aCuts : List Bound := [p0a1a2aFact, p0a2a3aFact, p0a2a4aFact, p0a1a2a5aFact, p0a1b2aFact, p0a2a5aFact, p0a2a6aFact]
def p0a2aLinks : DagLinks := dagLookupLinks 0x10840e1 0x787098dcb10001f 5 2 12 3 0 3
def p0a2aData : Forest := fun i => decodeNode 1 13 0xc38b1bd88203e i
def p0a2aStates := dagTrace p0a2aMask p0a2aStock 6 p0a2aData
def p0a2aMoveCert : List (DagMoveRecord 256) := []
def p0a2aMoves := dagMoves p0a2aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2aAutos : DagMovesOK p0a2aMask p0a2aGoal 256 p0a2aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2aSample : DagSample := (0x4060211402450100c0402220180844a05068144a080c0502a050a82018201402050,15)
def p0a2aTags := dagTraceTags p0a2aMask 15 (dagTagBases p0a2aStock 0x73439c70e29c0ee05d8 0x23029820409406c31c8 15) 6 p0a2aData
def p0a2aCheck := dagCheckNode p0a2aMask p0a2aGoal none (dagKnownCloses p0a2aGoal p0a2aCuts) 4 p0a2aStates p0a2aMoves p0a2aLinks p0a2aSample p0a2aTags
def p0a2aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2aStock 6 token
  !dagAllowedRoot p0a2aWitnesses s.2.1 || dagLocal p0a2aMask p0a2aGoal none (dagKnownCloses p0a2aGoal p0a2aCuts) s ||
  dagRef 4 p0a2aStates p0a2aMoves p0a2aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2aRootAll_0 : treeBlock 0 32 p0a2aRootAt = true := by decide +kernel
theorem p0a2aRootAll : treeBlock 0 32 p0a2aRootAt = true := p0a2aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2aNodeAll_0 : treeBlock 0 4 p0a2aCheck = true := by decide +kernel
theorem p0a2aNodeAll : treeBlock 0 4 p0a2aCheck = true := p0a2aNodeAll_0
theorem p0a2aRoots : dagCheckRoots p0a2aMask p0a2aGoal none (dagKnownCloses p0a2aGoal p0a2aCuts) p0a2aWitnesses (dagRef 4 p0a2aStates p0a2aMoves p0a2aLinks 0) p0a2aStock 6 = true := p0a2aRootAll
theorem p0a2aKnown : Known p0a2aCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a6aLower) p0a2a5aLower) p0a1b2aLower) p0a1a2a5aLower) p0a2a4aLower) p0a2a3aLower) p0a1a2aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2aLower : Lower p0a2aMask p0a2aStock p0a2aGoal 7 := by
  apply lowerDag _ _ _ _ p0a2aAutos _ _ _ p0a2aKnown _ p0a2aRoots p0a2aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a2aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p0a1a2b3aMask : Word := 0x100010001000100010001000100010
abbrev p0a1a2b3aGoal : Word := targetWord &&& p0a1a2b3aMask
def p0a1a2b3aStock := projectDAGStock p0a1a2b3aMask sBase [4, 5, 6]
def p0a1a2b3aFact : Bound := (p0a1a2b3aMask,p0a1a2b3aStock,4,p0a1a2b3aGoal)
def p0a1a2b3aWitnesses := unpackWitnesses p0a1a2b3aStock [26660, 288788, 567316]
def p0a1a2b3aCuts : List Bound := []
def p0a1a2b3aLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p0a1a2b3aData : Forest := fun i => decodeNode 1 4 0xe i
def p0a1a2b3aStates := dagTrace p0a1a2b3aMask p0a1a2b3aStock 3 p0a1a2b3aData
def p0a1a2b3aMoveCert : List (DagMoveRecord 256) := []
def p0a1a2b3aMoves := dagMoves p0a1a2b3aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2b3aAutos : DagMovesOK p0a1a2b3aMask p0a1a2b3aGoal 256 p0a1a2b3aMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a2b3aSample : DagSample := (0x221902854120d04864221502834,6)
def p0a1a2b3aTags := dagTraceTags p0a1a2b3aMask 6 (dagTagBases p0a1a2b3aStock 0x36b5b 0x22311 6) 3 p0a1a2b3aData
def p0a1a2b3aCheck := dagCheckNode p0a1a2b3aMask p0a1a2b3aGoal none (dagKnownCloses p0a1a2b3aGoal p0a1a2b3aCuts) 1 p0a1a2b3aStates p0a1a2b3aMoves p0a1a2b3aLinks p0a1a2b3aSample p0a1a2b3aTags
def p0a1a2b3aRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a2b3aStock 3 token
  !dagAllowedRoot p0a1a2b3aWitnesses s.2.1 || dagLocal p0a1a2b3aMask p0a1a2b3aGoal none (dagKnownCloses p0a1a2b3aGoal p0a1a2b3aCuts) s ||
  dagRef 1 p0a1a2b3aStates p0a1a2b3aMoves p0a1a2b3aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2b3aRootAll_0 : treeBlock 0 8 p0a1a2b3aRootAt = true := by decide +kernel
theorem p0a1a2b3aRootAll : treeBlock 0 8 p0a1a2b3aRootAt = true := p0a1a2b3aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2b3aNodeAll_0 : treeBlock 0 1 p0a1a2b3aCheck = true := by decide +kernel
theorem p0a1a2b3aNodeAll : treeBlock 0 1 p0a1a2b3aCheck = true := p0a1a2b3aNodeAll_0
theorem p0a1a2b3aRoots : dagCheckRoots p0a1a2b3aMask p0a1a2b3aGoal none (dagKnownCloses p0a1a2b3aGoal p0a1a2b3aCuts) p0a1a2b3aWitnesses (dagRef 1 p0a1a2b3aStates p0a1a2b3aMoves p0a1a2b3aLinks 0) p0a1a2b3aStock 3 = true := p0a1a2b3aRootAll
theorem p0a1a2b3aKnown : Known p0a1a2b3aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2b3aLower : Lower p0a1a2b3aMask p0a1a2b3aStock p0a1a2b3aGoal 4 := by
  apply lowerDag _ _ _ _ p0a1a2b3aAutos _ _ _ p0a1a2b3aKnown _ p0a1a2b3aRoots p0a1a2b3aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a1a2bMask : Word := 0x10101010101010101010101010101010
abbrev p0a1a2bGoal : Word := targetWord &&& p0a1a2bMask
def p0a1a2bStock := projectDAGStock p0a1a2bMask sBase [3, 4, 5, 6]
def p0a1a2bFact : Bound := (p0a1a2bMask,p0a1a2bStock,5,p0a1a2bGoal)
def p0a1a2bWitnesses := unpackWitnesses p0a1a2bStock [14356, 276492, 550932, 825356]
def p0a1a2bCuts : List Bound := [p0a1a2b3aFact]
def p0a1a2bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a1a2bData : Forest := fun _ => (0,0)
def p0a1a2bStates := dagTrace p0a1a2bMask p0a1a2bStock 4 p0a1a2bData
def p0a1a2bMoveCert : List (DagMoveRecord 256) := []
def p0a1a2bMoves := dagMoves p0a1a2bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2bAutos : DagMovesOK p0a1a2bMask p0a1a2bGoal 256 p0a1a2bMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a2bSample : DagSample := (0,0)
def p0a1a2bTags : Nat → List DagSignals := fun _ => []
def p0a1a2bCheck := dagCheckNode p0a1a2bMask p0a1a2bGoal none (dagKnownCloses p0a1a2bGoal p0a1a2bCuts) 0 p0a1a2bStates p0a1a2bMoves p0a1a2bLinks p0a1a2bSample p0a1a2bTags
def p0a1a2bRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a2bStock 4 token
  !dagAllowedRoot p0a1a2bWitnesses s.2.1 || dagLocal p0a1a2bMask p0a1a2bGoal none (dagKnownCloses p0a1a2bGoal p0a1a2bCuts) s ||
  dagRef 0 p0a1a2bStates p0a1a2bMoves p0a1a2bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2bRootAll_0 : treeBlock 0 16 p0a1a2bRootAt = true := by decide +kernel
theorem p0a1a2bRootAll : treeBlock 0 16 p0a1a2bRootAt = true := p0a1a2bRootAll_0
theorem p0a1a2bNodeAll : treeBlock 0 0 p0a1a2bCheck = true := rfl
theorem p0a1a2bRoots : dagCheckRoots p0a1a2bMask p0a1a2bGoal none (dagKnownCloses p0a1a2bGoal p0a1a2bCuts) p0a1a2bWitnesses (dagRef 0 p0a1a2bStates p0a1a2bMoves p0a1a2bLinks 0) p0a1a2bStock 4 = true := p0a1a2bRootAll
theorem p0a1a2bKnown : Known p0a1a2bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a2b3aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2bLower : Lower p0a1a2bMask p0a1a2bStock p0a1a2bGoal 5 := by
  apply lowerDag _ _ _ _ p0a1a2bAutos _ _ _ p0a1a2bKnown _ p0a1a2bRoots p0a1a2bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a1a2bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a2b3aMask : Word := 0x500050005000500050005000500050
abbrev p0a2b3aGoal : Word := targetWord &&& p0a2b3aMask
def p0a2b3aStock := projectDAGStock p0a2b3aMask sBase [1, 4, 5, 6]
def p0a2b3aFact : Bound := (p0a2b3aMask,p0a2b3aStock,5,p0a2b3aGoal)
def p0a2b3aWitnesses := unpackWitnesses p0a2b3aStock [19492, 288804, 543750, 822278]
def p0a2b3aCuts : List Bound := [p0a1a2b3aFact]
def p0a2b3aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a2b3aData : Forest := fun _ => (0,0)
def p0a2b3aStates := dagTrace p0a2b3aMask p0a2b3aStock 4 p0a2b3aData
def p0a2b3aMoveCert : List (DagMoveRecord 256) := []
def p0a2b3aMoves := dagMoves p0a2b3aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b3aAutos : DagMovesOK p0a2b3aMask p0a2b3aGoal 256 p0a2b3aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2b3aSample : DagSample := (0,0)
def p0a2b3aTags : Nat → List DagSignals := fun _ => []
def p0a2b3aCheck := dagCheckNode p0a2b3aMask p0a2b3aGoal none (dagKnownCloses p0a2b3aGoal p0a2b3aCuts) 0 p0a2b3aStates p0a2b3aMoves p0a2b3aLinks p0a2b3aSample p0a2b3aTags
def p0a2b3aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2b3aStock 4 token
  !dagAllowedRoot p0a2b3aWitnesses s.2.1 || dagLocal p0a2b3aMask p0a2b3aGoal none (dagKnownCloses p0a2b3aGoal p0a2b3aCuts) s ||
  dagRef 0 p0a2b3aStates p0a2b3aMoves p0a2b3aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b3aRootAll_0 : treeBlock 0 16 p0a2b3aRootAt = true := by decide +kernel
theorem p0a2b3aRootAll : treeBlock 0 16 p0a2b3aRootAt = true := p0a2b3aRootAll_0
theorem p0a2b3aNodeAll : treeBlock 0 0 p0a2b3aCheck = true := rfl
theorem p0a2b3aRoots : dagCheckRoots p0a2b3aMask p0a2b3aGoal none (dagKnownCloses p0a2b3aGoal p0a2b3aCuts) p0a2b3aWitnesses (dagRef 0 p0a2b3aStates p0a2b3aMoves p0a2b3aLinks 0) p0a2b3aStock 4 = true := p0a2b3aRootAll
theorem p0a2b3aKnown : Known p0a2b3aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a2b3aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b3aLower : Lower p0a2b3aMask p0a2b3aStock p0a2b3aGoal 5 := by
  apply lowerDag _ _ _ _ p0a2b3aAutos _ _ _ p0a2b3aKnown _ p0a2b3aRoots p0a2b3aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a2b3aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a1a2b5aMask : Word := 0x101010100000000010101010
abbrev p0a1a2b5aGoal : Word := targetWord &&& p0a1a2b5aMask
def p0a1a2b5aStock := projectDAGStock p0a1a2b5aMask sBase [3, 4, 6]
def p0a1a2b5aFact : Bound := (p0a1a2b5aMask,p0a1a2b5aStock,4,p0a1a2b5aGoal)
def p0a1a2b5aWitnesses := unpackWitnesses p0a1a2b5aStock [14356, 276492, 563212]
def p0a1a2b5aCuts : List Bound := []
def p0a1a2b5aLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p0a1a2b5aData : Forest := fun i => decodeNode 1 4 0xe i
def p0a1a2b5aStates := dagTrace p0a1a2b5aMask p0a1a2b5aStock 3 p0a1a2b5aData
def p0a1a2b5aMoveCert : List (DagMoveRecord 256) := []
def p0a1a2b5aMoves := dagMoves p0a1a2b5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2b5aAutos : DagMovesOK p0a1a2b5aMask p0a1a2b5aGoal 256 p0a1a2b5aMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a2b5aSample : DagSample := (0x22150184c0a070285422130181c,6)
def p0a1a2b5aTags := dagTraceTags p0a1a2b5aMask 6 (dagTagBases p0a1a2b5aStock 0x36b5b 0x22311 6) 3 p0a1a2b5aData
def p0a1a2b5aCheck := dagCheckNode p0a1a2b5aMask p0a1a2b5aGoal none (dagKnownCloses p0a1a2b5aGoal p0a1a2b5aCuts) 1 p0a1a2b5aStates p0a1a2b5aMoves p0a1a2b5aLinks p0a1a2b5aSample p0a1a2b5aTags
def p0a1a2b5aRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a2b5aStock 3 token
  !dagAllowedRoot p0a1a2b5aWitnesses s.2.1 || dagLocal p0a1a2b5aMask p0a1a2b5aGoal none (dagKnownCloses p0a1a2b5aGoal p0a1a2b5aCuts) s ||
  dagRef 1 p0a1a2b5aStates p0a1a2b5aMoves p0a1a2b5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2b5aRootAll_0 : treeBlock 0 8 p0a1a2b5aRootAt = true := by decide +kernel
theorem p0a1a2b5aRootAll : treeBlock 0 8 p0a1a2b5aRootAt = true := p0a1a2b5aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2b5aNodeAll_0 : treeBlock 0 1 p0a1a2b5aCheck = true := by decide +kernel
theorem p0a1a2b5aNodeAll : treeBlock 0 1 p0a1a2b5aCheck = true := p0a1a2b5aNodeAll_0
theorem p0a1a2b5aRoots : dagCheckRoots p0a1a2b5aMask p0a1a2b5aGoal none (dagKnownCloses p0a1a2b5aGoal p0a1a2b5aCuts) p0a1a2b5aWitnesses (dagRef 1 p0a1a2b5aStates p0a1a2b5aMoves p0a1a2b5aLinks 0) p0a1a2b5aStock 3 = true := p0a1a2b5aRootAll
theorem p0a1a2b5aKnown : Known p0a1a2b5aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2b5aLower : Lower p0a1a2b5aMask p0a1a2b5aStock p0a1a2b5aGoal 4 := by
  apply lowerDag _ _ _ _ p0a1a2b5aAutos _ _ _ p0a1a2b5aKnown _ p0a1a2b5aRoots p0a1a2b5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a2b5aMask : Word := 0x505050500000000050505050
abbrev p0a2b5aGoal : Word := targetWord &&& p0a2b5aMask
def p0a2b5aStock := projectDAGStock p0a2b5aMask sBase [1, 3, 4, 6]
def p0a2b5aFact : Bound := (p0a2b5aMask,p0a2b5aStock,5,p0a2b5aGoal)
def p0a2b5aWitnesses := unpackWitnesses p0a2b5aStock [35908, 276500, 538636, 822278]
def p0a2b5aCuts : List Bound := [p0a1a2b5aFact]
def p0a2b5aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a2b5aData : Forest := fun _ => (0,0)
def p0a2b5aStates := dagTrace p0a2b5aMask p0a2b5aStock 4 p0a2b5aData
def p0a2b5aMoveCert : List (DagMoveRecord 256) := []
def p0a2b5aMoves := dagMoves p0a2b5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b5aAutos : DagMovesOK p0a2b5aMask p0a2b5aGoal 256 p0a2b5aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2b5aSample : DagSample := (0,0)
def p0a2b5aTags : Nat → List DagSignals := fun _ => []
def p0a2b5aCheck := dagCheckNode p0a2b5aMask p0a2b5aGoal none (dagKnownCloses p0a2b5aGoal p0a2b5aCuts) 0 p0a2b5aStates p0a2b5aMoves p0a2b5aLinks p0a2b5aSample p0a2b5aTags
def p0a2b5aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2b5aStock 4 token
  !dagAllowedRoot p0a2b5aWitnesses s.2.1 || dagLocal p0a2b5aMask p0a2b5aGoal none (dagKnownCloses p0a2b5aGoal p0a2b5aCuts) s ||
  dagRef 0 p0a2b5aStates p0a2b5aMoves p0a2b5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b5aRootAll_0 : treeBlock 0 16 p0a2b5aRootAt = true := by decide +kernel
theorem p0a2b5aRootAll : treeBlock 0 16 p0a2b5aRootAt = true := p0a2b5aRootAll_0
theorem p0a2b5aNodeAll : treeBlock 0 0 p0a2b5aCheck = true := rfl
theorem p0a2b5aRoots : dagCheckRoots p0a2b5aMask p0a2b5aGoal none (dagKnownCloses p0a2b5aGoal p0a2b5aCuts) p0a2b5aWitnesses (dagRef 0 p0a2b5aStates p0a2b5aMoves p0a2b5aLinks 0) p0a2b5aStock 4 = true := p0a2b5aRootAll
theorem p0a2b5aKnown : Known p0a2b5aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a2b5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b5aLower : Lower p0a2b5aMask p0a2b5aStock p0a2b5aGoal 5 := by
  apply lowerDag _ _ _ _ p0a2b5aAutos _ _ _ p0a2b5aKnown _ p0a2b5aRoots p0a2b5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a2b5aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a2b6aMask : Word := 0x5050505050505050
abbrev p0a2b6aGoal : Word := targetWord &&& p0a2b6aMask
def p0a2b6aStock := projectDAGStock p0a2b6aMask sBase [1, 3, 4, 5]
def p0a2b6aFact : Bound := (p0a2b6aMask,p0a2b6aStock,4,p0a2b6aGoal)
def p0a2b6aWitnesses := unpackWitnesses p0a2b6aStock [19492, 276500, 538636, 805894]
def p0a2b6aCuts : List Bound := []
def p0a2b6aLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p0a2b6aData : Forest := fun i => decodeNode 1 5 0x1e i
def p0a2b6aStates := dagTrace p0a2b6aMask p0a2b6aStock 3 p0a2b6aData
def p0a2b6aMoveCert : List (DagMoveRecord 256) := []
def p0a2b6aMoves := dagMoves p0a2b6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b6aAutos : DagMovesOK p0a2b6aMask p0a2b6aGoal 256 p0a2b6aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2b6aSample : DagSample := (0x4834070982c1c0b0d01c1c,5)
def p0a2b6aTags := dagTraceTags p0a2b6aMask 5 (dagTagBases p0a2b6aStock 0xd5ca8 0x8192f 5) 3 p0a2b6aData
def p0a2b6aCheck := dagCheckNode p0a2b6aMask p0a2b6aGoal none (dagKnownCloses p0a2b6aGoal p0a2b6aCuts) 1 p0a2b6aStates p0a2b6aMoves p0a2b6aLinks p0a2b6aSample p0a2b6aTags
def p0a2b6aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2b6aStock 3 token
  !dagAllowedRoot p0a2b6aWitnesses s.2.1 || dagLocal p0a2b6aMask p0a2b6aGoal none (dagKnownCloses p0a2b6aGoal p0a2b6aCuts) s ||
  dagRef 1 p0a2b6aStates p0a2b6aMoves p0a2b6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b6aRootAll_0 : treeBlock 0 16 p0a2b6aRootAt = true := by decide +kernel
theorem p0a2b6aRootAll : treeBlock 0 16 p0a2b6aRootAt = true := p0a2b6aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b6aNodeAll_0 : treeBlock 0 1 p0a2b6aCheck = true := by decide +kernel
theorem p0a2b6aNodeAll : treeBlock 0 1 p0a2b6aCheck = true := p0a2b6aNodeAll_0
theorem p0a2b6aRoots : dagCheckRoots p0a2b6aMask p0a2b6aGoal none (dagKnownCloses p0a2b6aGoal p0a2b6aCuts) p0a2b6aWitnesses (dagRef 1 p0a2b6aStates p0a2b6aMoves p0a2b6aLinks 0) p0a2b6aStock 3 = true := p0a2b6aRootAll
theorem p0a2b6aKnown : Known p0a2b6aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b6aLower : Lower p0a2b6aMask p0a2b6aStock p0a2b6aGoal 4 := by
  apply lowerDag _ _ _ _ p0a2b6aAutos _ _ _ p0a2b6aKnown _ p0a2b6aRoots p0a2b6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a2bMask : Word := 0x50505050505050505050505050505050
abbrev p0a2bGoal : Word := targetWord &&& p0a2bMask
def p0a2bStock := projectDAGStock p0a2bMask sBase [1, 3, 4, 5, 6]
def p0a2bFact : Bound := (p0a2bMask,p0a2bStock,7,p0a2bGoal)
def p0a2bWitnesses := unpackWitnesses p0a2bStock [19492, 276500, 538636, 805894, 1084422]
def p0a2bCuts : List Bound := [p0a1a2bFact, p0a2b3aFact, p0a2b4aFact, p0a2b5aFact, p0a2b6aFact]
def p0a2bLinks : DagLinks := dagLookupLinks 0x119 0x70e001f 3 1 12 2 0 2
def p0a2bData : Forest := fun i => decodeNode 1 13 0x30e203e i
def p0a2bStates := dagTrace p0a2bMask p0a2bStock 6 p0a2bData
def p0a2bMoveCert : List (DagMoveRecord 256) := []
def p0a2bMoves := dagMoves p0a2bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2bAutos : DagMovesOK p0a2bMask p0a2bGoal 256 p0a2bMoves := dagMovesOfCheck (by decide +kernel)
def p0a2bSample : DagSample := (0x88640a1504834160b88846221501c1e161b01c2e221302c1e120982834060700c46,15)
def p0a2bTags := dagTraceTags p0a2bMask 15 (dagTagBases p0a2bStock 0x66a1b198cc584f90d59 0x4620311080504e10151 15) 6 p0a2bData
def p0a2bCheck := dagCheckNode p0a2bMask p0a2bGoal none (dagKnownCloses p0a2bGoal p0a2bCuts) 2 p0a2bStates p0a2bMoves p0a2bLinks p0a2bSample p0a2bTags
def p0a2bRootAt (token : Nat) : Bool :=
  let s := rootState p0a2bStock 6 token
  !dagAllowedRoot p0a2bWitnesses s.2.1 || dagLocal p0a2bMask p0a2bGoal none (dagKnownCloses p0a2bGoal p0a2bCuts) s ||
  dagRef 2 p0a2bStates p0a2bMoves p0a2bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2bRootAll_0 : treeBlock 0 32 p0a2bRootAt = true := by decide +kernel
theorem p0a2bRootAll : treeBlock 0 32 p0a2bRootAt = true := p0a2bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2bNodeAll_0 : treeBlock 0 2 p0a2bCheck = true := by decide +kernel
theorem p0a2bNodeAll : treeBlock 0 2 p0a2bCheck = true := p0a2bNodeAll_0
theorem p0a2bRoots : dagCheckRoots p0a2bMask p0a2bGoal none (dagKnownCloses p0a2bGoal p0a2bCuts) p0a2bWitnesses (dagRef 2 p0a2bStates p0a2bMoves p0a2bLinks 0) p0a2bStock 6 = true := p0a2bRootAll
theorem p0a2bKnown : Known p0a2bCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2b6aLower) p0a2b5aLower) p0a2b4aLower) p0a2b3aLower) p0a1a2bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2bLower : Lower p0a2bMask p0a2bStock p0a2bGoal 7 := by
  apply lowerDag _ _ _ _ p0a2bAutos _ _ _ p0a2bKnown _ p0a2bRoots p0a2bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a2bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p0a1a3aMask : Word := 0x110011001100110011001100110011
abbrev p0a1a3aGoal : Word := targetWord &&& p0a1a3aMask
def p0a1a3aStock := projectDAGStock p0a1a3aMask sBase [2, 4, 5, 6]
def p0a1a3aFact : Bound := (p0a1a3aMask,p0a1a3aStock,4,p0a1a3aGoal)
def p0a1a3aWitnesses := unpackWitnesses p0a1a3aStock [286752, 548880, 827408]
def p0a1a3aCuts : List Bound := [p0a1a2a3aFact]
def p0a1a3aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a1a3aData : Forest := fun _ => (0,0)
def p0a1a3aStates := dagTrace p0a1a3aMask p0a1a3aStock 3 p0a1a3aData
def p0a1a3aMoveCert : List (DagMoveRecord 256) := []
def p0a1a3aMoves := dagMoves p0a1a3aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a3aAutos : DagMovesOK p0a1a3aMask p0a1a3aGoal 256 p0a1a3aMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a3aSample : DagSample := (0,0)
def p0a1a3aTags : Nat → List DagSignals := fun _ => []
def p0a1a3aCheck := dagCheckNode p0a1a3aMask p0a1a3aGoal none (dagKnownCloses p0a1a3aGoal p0a1a3aCuts) 0 p0a1a3aStates p0a1a3aMoves p0a1a3aLinks p0a1a3aSample p0a1a3aTags
def p0a1a3aRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a3aStock 3 token
  !dagAllowedRoot p0a1a3aWitnesses s.2.1 || dagLocal p0a1a3aMask p0a1a3aGoal none (dagKnownCloses p0a1a3aGoal p0a1a3aCuts) s ||
  dagRef 0 p0a1a3aStates p0a1a3aMoves p0a1a3aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a3aRootAll_0 : treeBlock 0 16 p0a1a3aRootAt = true := by decide +kernel
theorem p0a1a3aRootAll : treeBlock 0 16 p0a1a3aRootAt = true := p0a1a3aRootAll_0
theorem p0a1a3aNodeAll : treeBlock 0 0 p0a1a3aCheck = true := rfl
theorem p0a1a3aRoots : dagCheckRoots p0a1a3aMask p0a1a3aGoal none (dagKnownCloses p0a1a3aGoal p0a1a3aCuts) p0a1a3aWitnesses (dagRef 0 p0a1a3aStates p0a1a3aMoves p0a1a3aLinks 0) p0a1a3aStock 3 = true := p0a1a3aRootAll
theorem p0a1a3aKnown : Known p0a1a3aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a2a3aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a3aLower : Lower p0a1a3aMask p0a1a3aStock p0a1a3aGoal 4 := by
  apply lowerDag _ _ _ _ p0a1a3aAutos _ _ _ p0a1a3aKnown _ p0a1a3aRoots p0a1a3aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a1a3aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a3aMask : Word := 0x550055005500550055005500550055
abbrev p0a3aGoal : Word := targetWord &&& p0a3aMask
def p0a3aStock := projectDAGStock p0a3aMask sBase [1, 2, 4, 5, 6]
def p0a3aFact : Bound := (p0a3aMask,p0a3aStock,7,p0a3aGoal)
def p0a3aWitnesses := unpackWitnesses p0a3aStock [17440, 298050, 548896, 803842, 1084422]
def p0a3aCuts : List Bound := [p0a2a3aFact, p0a3a4aFact, p0a1a3aFact, p0a2b3aFact, p0a1a2a3aFact]
def p0a3aLinks : DagLinks := dagLookupLinks 0x2448912243a70e0701 0x862870286c395c3849373933292d192c001f 7 3 12 4 0 4
def p0a3aData : Forest := fun i => decodeNode 3 15 0x3144028987270e0c9b9933325a64b080f8 i
def p0a3aStates := dagTrace p0a3aMask p0a3aStock 6 p0a3aData
def p0a3aMoveCert : List (DagMoveRecord 256) := []
def p0a3aMoves := dagMoves p0a3aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3aAutos : DagMovesOK p0a3aMask p0a3aGoal 256 p0a3aMoves := dagMovesOfCheck (by decide +kernel)
def p0a3aSample : DagSample := (0x221902050210888846101804834211182834211484022031180422,12)
def p0a3aTags := dagTraceTags p0a3aMask 12 (dagTagBases p0a3aStock 0xdaaad545897232f 0xb280c441095222b 12) 6 p0a3aData
def p0a3aCheck := dagCheckNode p0a3aMask p0a3aGoal none (dagKnownCloses p0a3aGoal p0a3aCuts) 9 p0a3aStates p0a3aMoves p0a3aLinks p0a3aSample p0a3aTags
def p0a3aRootAt (token : Nat) : Bool :=
  let s := rootState p0a3aStock 6 token
  !dagAllowedRoot p0a3aWitnesses s.2.1 || dagLocal p0a3aMask p0a3aGoal none (dagKnownCloses p0a3aGoal p0a3aCuts) s ||
  dagRef 9 p0a3aStates p0a3aMoves p0a3aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3aRootAll_0 : treeBlock 0 32 p0a3aRootAt = true := by decide +kernel
theorem p0a3aRootAll : treeBlock 0 32 p0a3aRootAt = true := p0a3aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3aNodeAll_0 : treeBlock 0 9 p0a3aCheck = true := by decide +kernel
theorem p0a3aNodeAll : treeBlock 0 9 p0a3aCheck = true := p0a3aNodeAll_0
theorem p0a3aRoots : dagCheckRoots p0a3aMask p0a3aGoal none (dagKnownCloses p0a3aGoal p0a3aCuts) p0a3aWitnesses (dagRef 9 p0a3aStates p0a3aMoves p0a3aLinks 0) p0a3aStock 6 = true := p0a3aRootAll
theorem p0a3aKnown : Known p0a3aCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a2a3aLower) p0a2b3aLower) p0a1a3aLower) p0a3a4aLower) p0a2a3aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3aLower : Lower p0a3aMask p0a3aStock p0a3aGoal 7 := by
  apply lowerDag _ _ _ _ p0a3aAutos _ _ _ p0a3aKnown _ p0a3aRoots p0a3aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a3aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p0a4aMask : Word := 0x5555000055550000555500005555
abbrev p0a4aGoal : Word := targetWord &&& p0a4aMask
def p0a4aStock := projectDAGStock p0a4aMask sBase [1, 2, 3, 5, 6]
def p0a4aFact : Bound := (p0a4aMask,p0a4aStock,6,p0a4aGoal)
def p0a4aWitnesses := unpackWitnesses p0a4aStock [17440, 298050, 561216, 803842, 1084422]
def p0a4aCuts : List Bound := [p0a2b4aFact]
def p0a4aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a4aData : Forest := fun _ => (0,0)
def p0a4aStates := dagTrace p0a4aMask p0a4aStock 5 p0a4aData
def p0a4aMoveCert : List (DagMoveRecord 256) := []
def p0a4aMoves := dagMoves p0a4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a4aAutos : DagMovesOK p0a4aMask p0a4aGoal 256 p0a4aMoves := dagMovesOfCheck (by decide +kernel)
def p0a4aSample : DagSample := (0,0)
def p0a4aTags : Nat → List DagSignals := fun _ => []
def p0a4aCheck := dagCheckNode p0a4aMask p0a4aGoal none (dagKnownCloses p0a4aGoal p0a4aCuts) 0 p0a4aStates p0a4aMoves p0a4aLinks p0a4aSample p0a4aTags
def p0a4aRootAt (token : Nat) : Bool :=
  let s := rootState p0a4aStock 5 token
  !dagAllowedRoot p0a4aWitnesses s.2.1 || dagLocal p0a4aMask p0a4aGoal none (dagKnownCloses p0a4aGoal p0a4aCuts) s ||
  dagRef 0 p0a4aStates p0a4aMoves p0a4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a4aRootAll_0 : treeBlock 0 32 p0a4aRootAt = true := by decide +kernel
theorem p0a4aRootAll : treeBlock 0 32 p0a4aRootAt = true := p0a4aRootAll_0
theorem p0a4aNodeAll : treeBlock 0 0 p0a4aCheck = true := rfl
theorem p0a4aRoots : dagCheckRoots p0a4aMask p0a4aGoal none (dagKnownCloses p0a4aGoal p0a4aCuts) p0a4aWitnesses (dagRef 0 p0a4aStates p0a4aMoves p0a4aLinks 0) p0a4aStock 5 = true := p0a4aRootAll
theorem p0a4aKnown : Known p0a4aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2b4aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a4aLower : Lower p0a4aMask p0a4aStock p0a4aGoal 6 := by
  apply lowerDag _ _ _ _ p0a4aAutos _ _ _ p0a4aKnown _ p0a4aRoots p0a4aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a4aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a1bMask : Word := 0x44444444444444444444444444444444
abbrev p0a1bGoal : Word := targetWord &&& p0a1bMask
def p0a1bStock := projectDAGStock p0a1bMask sBase [2, 3, 4, 5, 6]
def p0a1bFact : Bound := (p0a1bMask,p0a1bStock,6,p0a1bGoal)
def p0a1bWitnesses := unpackWitnesses p0a1bStock [35906, 275474, 537610, 803842, 1084422]
def p0a1bCuts : List Bound := [p0a1b2aFact]
def p0a1bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a1bData : Forest := fun _ => (0,0)
def p0a1bStates := dagTrace p0a1bMask p0a1bStock 5 p0a1bData
def p0a1bMoveCert : List (DagMoveRecord 256) := []
def p0a1bMoves := dagMoves p0a1bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1bAutos : DagMovesOK p0a1bMask p0a1bGoal 256 p0a1bMoves := dagMovesOfCheck (by decide +kernel)
def p0a1bSample : DagSample := (0,0)
def p0a1bTags : Nat → List DagSignals := fun _ => []
def p0a1bCheck := dagCheckNode p0a1bMask p0a1bGoal none (dagKnownCloses p0a1bGoal p0a1bCuts) 0 p0a1bStates p0a1bMoves p0a1bLinks p0a1bSample p0a1bTags
def p0a1bRootAt (token : Nat) : Bool :=
  let s := rootState p0a1bStock 5 token
  !dagAllowedRoot p0a1bWitnesses s.2.1 || dagLocal p0a1bMask p0a1bGoal none (dagKnownCloses p0a1bGoal p0a1bCuts) s ||
  dagRef 0 p0a1bStates p0a1bMoves p0a1bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1bRootAll_0 : treeBlock 0 32 p0a1bRootAt = true := by decide +kernel
theorem p0a1bRootAll : treeBlock 0 32 p0a1bRootAt = true := p0a1bRootAll_0
theorem p0a1bNodeAll : treeBlock 0 0 p0a1bCheck = true := rfl
theorem p0a1bRoots : dagCheckRoots p0a1bMask p0a1bGoal none (dagKnownCloses p0a1bGoal p0a1bCuts) p0a1bWitnesses (dagRef 0 p0a1bStates p0a1bMoves p0a1bLinks 0) p0a1bStock 5 = true := p0a1bRootAll
theorem p0a1bKnown : Known p0a1bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1b2aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1bLower : Lower p0a1bMask p0a1bStock p0a1bGoal 6 := by
  apply lowerDag _ _ _ _ p0a1bAutos _ _ _ p0a1bKnown _ p0a1bRoots p0a1bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a1bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a1b5aMask : Word := 0x444444440000000044444444
abbrev p0a1b5aGoal : Word := targetWord &&& p0a1b5aMask
def p0a1b5aStock := projectDAGStock p0a1b5aMask sBase [2, 3, 4, 6]
def p0a1b5aFact : Bound := (p0a1b5aMask,p0a1b5aStock,5,p0a1b5aGoal)
def p0a1b5aWitnesses := unpackWitnesses p0a1b5aStock [35906, 275474, 537610, 822278]
def p0a1b5aCuts : List Bound := [p0a1b2a5aFact]
def p0a1b5aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a1b5aData : Forest := fun _ => (0,0)
def p0a1b5aStates := dagTrace p0a1b5aMask p0a1b5aStock 4 p0a1b5aData
def p0a1b5aMoveCert : List (DagMoveRecord 256) := []
def p0a1b5aMoves := dagMoves p0a1b5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1b5aAutos : DagMovesOK p0a1b5aMask p0a1b5aGoal 256 p0a1b5aMoves := dagMovesOfCheck (by decide +kernel)
def p0a1b5aSample : DagSample := (0,0)
def p0a1b5aTags : Nat → List DagSignals := fun _ => []
def p0a1b5aCheck := dagCheckNode p0a1b5aMask p0a1b5aGoal none (dagKnownCloses p0a1b5aGoal p0a1b5aCuts) 0 p0a1b5aStates p0a1b5aMoves p0a1b5aLinks p0a1b5aSample p0a1b5aTags
def p0a1b5aRootAt (token : Nat) : Bool :=
  let s := rootState p0a1b5aStock 4 token
  !dagAllowedRoot p0a1b5aWitnesses s.2.1 || dagLocal p0a1b5aMask p0a1b5aGoal none (dagKnownCloses p0a1b5aGoal p0a1b5aCuts) s ||
  dagRef 0 p0a1b5aStates p0a1b5aMoves p0a1b5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1b5aRootAll_0 : treeBlock 0 16 p0a1b5aRootAt = true := by decide +kernel
theorem p0a1b5aRootAll : treeBlock 0 16 p0a1b5aRootAt = true := p0a1b5aRootAll_0
theorem p0a1b5aNodeAll : treeBlock 0 0 p0a1b5aCheck = true := rfl
theorem p0a1b5aRoots : dagCheckRoots p0a1b5aMask p0a1b5aGoal none (dagKnownCloses p0a1b5aGoal p0a1b5aCuts) p0a1b5aWitnesses (dagRef 0 p0a1b5aStates p0a1b5aMoves p0a1b5aLinks 0) p0a1b5aStock 4 = true := p0a1b5aRootAll
theorem p0a1b5aKnown : Known p0a1b5aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1b2a5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1b5aLower : Lower p0a1b5aMask p0a1b5aStock p0a1b5aGoal 5 := by
  apply lowerDag _ _ _ _ p0a1b5aAutos _ _ _ p0a1b5aKnown _ p0a1b5aRoots p0a1b5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a1b5aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a5aMask : Word := 0x555555550000000055555555
abbrev p0a5aGoal : Word := targetWord &&& p0a5aMask
def p0a5aStock := projectDAGStock p0a5aMask sBase [1, 2, 3, 4, 6]
def p0a5aFact : Bound := (p0a5aMask,p0a5aStock,6,p0a5aGoal)
def p0a5aWitnesses := unpackWitnesses p0a5aStock [35908, 298050, 536592, 798728, 1084422]
def p0a5aCuts : List Bound := [p0a1b5aFact]
def p0a5aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a5aData : Forest := fun _ => (0,0)
def p0a5aStates := dagTrace p0a5aMask p0a5aStock 5 p0a5aData
def p0a5aMoveCert : List (DagMoveRecord 256) := []
def p0a5aMoves := dagMoves p0a5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a5aAutos : DagMovesOK p0a5aMask p0a5aGoal 256 p0a5aMoves := dagMovesOfCheck (by decide +kernel)
def p0a5aSample : DagSample := (0,0)
def p0a5aTags : Nat → List DagSignals := fun _ => []
def p0a5aCheck := dagCheckNode p0a5aMask p0a5aGoal none (dagKnownCloses p0a5aGoal p0a5aCuts) 0 p0a5aStates p0a5aMoves p0a5aLinks p0a5aSample p0a5aTags
def p0a5aRootAt (token : Nat) : Bool :=
  let s := rootState p0a5aStock 5 token
  !dagAllowedRoot p0a5aWitnesses s.2.1 || dagLocal p0a5aMask p0a5aGoal none (dagKnownCloses p0a5aGoal p0a5aCuts) s ||
  dagRef 0 p0a5aStates p0a5aMoves p0a5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a5aRootAll_0 : treeBlock 0 32 p0a5aRootAt = true := by decide +kernel
theorem p0a5aRootAll : treeBlock 0 32 p0a5aRootAt = true := p0a5aRootAll_0
theorem p0a5aNodeAll : treeBlock 0 0 p0a5aCheck = true := rfl
theorem p0a5aRoots : dagCheckRoots p0a5aMask p0a5aGoal none (dagKnownCloses p0a5aGoal p0a5aCuts) p0a5aWitnesses (dagRef 0 p0a5aStates p0a5aMoves p0a5aLinks 0) p0a5aStock 5 = true := p0a5aRootAll
theorem p0a5aKnown : Known p0a5aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1b5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a5aLower : Lower p0a5aMask p0a5aStock p0a5aGoal 6 := by
  apply lowerDag _ _ _ _ p0a5aAutos _ _ _ p0a5aKnown _ p0a5aRoots p0a5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a5aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a1aMask : Word := 0x11111111111111111111111111111111
abbrev p0a1aGoal : Word := targetWord &&& p0a1aMask
def p0a1aStock := projectDAGStock p0a1aMask sBase [2, 3, 4, 5, 6]
def p0a1aFact : Bound := (p0a1aMask,p0a1aStock,5,p0a1aGoal)
def p0a1aWitnesses := unpackWitnesses p0a1aStock [274448, 536584, 811024, 1085448]
def p0a1aCuts : List Bound := [p0a1a2aFact]
def p0a1aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a1aData : Forest := fun _ => (0,0)
def p0a1aStates := dagTrace p0a1aMask p0a1aStock 4 p0a1aData
def p0a1aMoveCert : List (DagMoveRecord 256) := []
def p0a1aMoves := dagMoves p0a1aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1aAutos : DagMovesOK p0a1aMask p0a1aGoal 256 p0a1aMoves := dagMovesOfCheck (by decide +kernel)
def p0a1aSample : DagSample := (0,0)
def p0a1aTags : Nat → List DagSignals := fun _ => []
def p0a1aCheck := dagCheckNode p0a1aMask p0a1aGoal none (dagKnownCloses p0a1aGoal p0a1aCuts) 0 p0a1aStates p0a1aMoves p0a1aLinks p0a1aSample p0a1aTags
def p0a1aRootAt (token : Nat) : Bool :=
  let s := rootState p0a1aStock 4 token
  !dagAllowedRoot p0a1aWitnesses s.2.1 || dagLocal p0a1aMask p0a1aGoal none (dagKnownCloses p0a1aGoal p0a1aCuts) s ||
  dagRef 0 p0a1aStates p0a1aMoves p0a1aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1aRootAll_0 : treeBlock 0 32 p0a1aRootAt = true := by decide +kernel
theorem p0a1aRootAll : treeBlock 0 32 p0a1aRootAt = true := p0a1aRootAll_0
theorem p0a1aNodeAll : treeBlock 0 0 p0a1aCheck = true := rfl
theorem p0a1aRoots : dagCheckRoots p0a1aMask p0a1aGoal none (dagKnownCloses p0a1aGoal p0a1aCuts) p0a1aWitnesses (dagRef 0 p0a1aStates p0a1aMoves p0a1aLinks 0) p0a1aStock 4 = true := p0a1aRootAll
theorem p0a1aKnown : Known p0a1aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a2aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1aLower : Lower p0a1aMask p0a1aStock p0a1aGoal 5 := by
  apply lowerDag _ _ _ _ p0a1aAutos _ _ _ p0a1aKnown _ p0a1aRoots p0a1aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a1aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0aMask : Word := 0x55555555555555555555555555555555
abbrev p0aGoal : Word := targetWord &&& p0aMask
def p0aStock := projectDAGStock p0aMask sBase [1, 2, 3, 4, 5, 6]
def p0aFact : Bound := (p0aMask,p0aStock,9,p0aGoal)
def p0aWitnesses := unpackWitnesses p0aStock [17440, 298050, 536592, 798728, 1065986, 1346566]
def p0aCuts : List Bound := [p0a2aFact, p0a2bFact, p0a3aFact, p0a4aFact, p0a1bFact, p0a5aFact, p0a1b5aFact, p0a1aFact, p0a1a2aFact, p0a2a6aFact]
def p0aLinks : DagLinks := dagLookupLinks 0x9a1342684c19632c2584b09612c2584a1941246394618c1146194308610c218430825042083d4728e41b93706e0dc1b83706a4c155328246a794d20fb1a42c80d001 0x5c640b8c51498d2d014589349cc69318d2c4a05894094c5152532b31a5493198c83398d6901f50c48992993a50253144cc4294c84ca508e19b44f446d870c2508d19b18314924a0fa53604a0ba9354cc691812a27a234c38864a0fb1360620b893648c6cfbd39e7a23ac4e7129c818d1b7a234c383d26c58c5197a2b0f445d886b30fd561ca8c384d2849190d131ba06293cc4073d14d7a218f442d25853d1497a210c431d8703250c549b8892c0cc6c100a810040003f 11 4 13 6 0 5
def p0aData : Forest := fun i => decodeNode 6 19 0x628ac05112501d31a2e9315007ca312134a026c4244c848c940902512f44224a03b10477a70cf441989c3253867a20ac3815e8a23d10462188c3f11872230e044a10864310c6e218a4431008f450de881bd10249604f4505e880b10c161c029430526e0a4b0131b0202a04010080fc0 i
def p0aStates := dagTrace p0aMask p0aStock 8 p0aData
def p0aMoveCert : List (DagMoveRecord 256) := []
def p0aMoves := dagMoves p0aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aAutos : DagMovesOK p0aMask p0aGoal 256 p0aMoves := dagMovesOfCheck (by decide +kernel)
def p0aSample : DagSample := (0x5048161a04830090c82c2a160a828300a14088640b118842205128141a221501c2a14060203021128281c091484864100885060221208060120d01c2e090684826211482c56,31)
def p0aTags := dagTraceTags p0aMask 31 (dagTagBases p0aStock 0x307516e1bf514774330db0579836c2600310a1a8e3d2a1f 0x291061720087241b40b01388360441bf18a5a8c3d281b 31) 8 p0aData
def p0aCheck := dagCheckNode p0aMask p0aGoal none (dagKnownCloses p0aGoal p0aCuts) 47 p0aStates p0aMoves p0aLinks p0aSample p0aTags
def p0aRootAt (token : Nat) : Bool :=
  let s := rootState p0aStock 8 token
  !dagAllowedRoot p0aWitnesses s.2.1 || dagLocal p0aMask p0aGoal none (dagKnownCloses p0aGoal p0aCuts) s ||
  dagRef 47 p0aStates p0aMoves p0aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aRootAll_0 : treeBlock 0 64 p0aRootAt = true := by decide +kernel
theorem p0aRootAll : treeBlock 0 64 p0aRootAt = true := p0aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_0 : treeBlock 0 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_16 : treeBlock 16 16 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_32 : treeBlock 32 15 p0aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m1_0 : treeBlock 0 32 p0aCheck = true := @treeBlock_merge 0 16 16 p0aCheck p0aNodeAll_0 p0aNodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_m2_0 : treeBlock 0 47 p0aCheck = true := @treeBlock_merge 0 32 15 p0aCheck p0aNodeAll_m1_0 p0aNodeAll_32
theorem p0aNodeAll : treeBlock 0 47 p0aCheck = true := p0aNodeAll_m2_0
theorem p0aRoots : dagCheckRoots p0aMask p0aGoal none (dagKnownCloses p0aGoal p0aCuts) p0aWitnesses (dagRef 47 p0aStates p0aMoves p0aLinks 0) p0aStock 8 = true := p0aRootAll
theorem p0aKnown : Known p0aCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a6aLower) p0a1a2aLower) p0a1aLower) p0a1b5aLower) p0a5aLower) p0a1bLower) p0a4aLower) p0a3aLower) p0a2bLower) p0a2aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aLower : Lower p0aMask p0aStock p0aGoal 9 := by
  apply lowerDag _ _ _ _ p0aAutos _ _ _ p0aKnown _ p0aRoots p0aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p0b1b2a5aMask : Word := 0x80808080000000008080808
abbrev p0b1b2a5aGoal : Word := targetWord &&& p0b1b2a5aMask
def p0b1b2a5aStock := projectDAGStock p0b1b2a5aMask sBase [3, 4, 6]
def p0b1b2a5aFact : Bound := (p0b1b2a5aMask,p0b1b2a5aStock,4,p0b1b2a5aGoal)
def p0b1b2a5aWitnesses := unpackWitnesses p0b1b2a5aStock [13843, 275979, 562699]
def p0b1b2a5aCuts : List Bound := []
def p0b1b2a5aLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p0b1b2a5aData : Forest := fun i => decodeNode 1 4 0xe i
def p0b1b2a5aStates := dagTrace p0b1b2a5aMask p0b1b2a5aStock 3 p0b1b2a5aData
def p0b1b2a5aMoveCert : List (DagMoveRecord 256) := []
def p0b1b2a5aMoves := dagMoves p0b1b2a5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1b2a5aAutos : DagMovesOK p0b1b2a5aMask p0b1b2a5aGoal 256 p0b1b2a5aMoves := dagMovesOfCheck (by decide +kernel)
def p0b1b2a5aSample : DagSample := (0x2194c164b0986c26532192c161b,6)
def p0b1b2a5aTags := dagTraceTags p0b1b2a5aMask 6 (dagTagBases p0b1b2a5aStock 0x36b5b 0x22311 6) 3 p0b1b2a5aData
def p0b1b2a5aCheck := dagCheckNode p0b1b2a5aMask p0b1b2a5aGoal none (dagKnownCloses p0b1b2a5aGoal p0b1b2a5aCuts) 1 p0b1b2a5aStates p0b1b2a5aMoves p0b1b2a5aLinks p0b1b2a5aSample p0b1b2a5aTags
def p0b1b2a5aRootAt (token : Nat) : Bool :=
  let s := rootState p0b1b2a5aStock 3 token
  !dagAllowedRoot p0b1b2a5aWitnesses s.2.1 || dagLocal p0b1b2a5aMask p0b1b2a5aGoal none (dagKnownCloses p0b1b2a5aGoal p0b1b2a5aCuts) s ||
  dagRef 1 p0b1b2a5aStates p0b1b2a5aMoves p0b1b2a5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1b2a5aRootAll_0 : treeBlock 0 8 p0b1b2a5aRootAt = true := by decide +kernel
theorem p0b1b2a5aRootAll : treeBlock 0 8 p0b1b2a5aRootAt = true := p0b1b2a5aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1b2a5aNodeAll_0 : treeBlock 0 1 p0b1b2a5aCheck = true := by decide +kernel
theorem p0b1b2a5aNodeAll : treeBlock 0 1 p0b1b2a5aCheck = true := p0b1b2a5aNodeAll_0
theorem p0b1b2a5aRoots : dagCheckRoots p0b1b2a5aMask p0b1b2a5aGoal none (dagKnownCloses p0b1b2a5aGoal p0b1b2a5aCuts) p0b1b2a5aWitnesses (dagRef 1 p0b1b2a5aStates p0b1b2a5aMoves p0b1b2a5aLinks 0) p0b1b2a5aStock 3 = true := p0b1b2a5aRootAll
theorem p0b1b2a5aKnown : Known p0b1b2a5aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1b2a5aLower : Lower p0b1b2a5aMask p0b1b2a5aStock p0b1b2a5aGoal 4 := by
  apply lowerDag _ _ _ _ p0b1b2a5aAutos _ _ _ p0b1b2a5aKnown _ p0b1b2a5aRoots p0b1b2a5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0b1b5aMask : Word := 0x888888880000000088888888
abbrev p0b1b5aGoal : Word := targetWord &&& p0b1b5aMask
def p0b1b5aStock := projectDAGStock p0b1b5aMask sBase [2, 3, 4, 6]
def p0b1b5aFact : Bound := (p0b1b5aMask,p0b1b5aStock,5,p0b1b5aGoal)
def p0b1b5aWitnesses := unpackWitnesses p0b1b5aStock [7691, 269831, 538123, 822791]
def p0b1b5aCuts : List Bound := [p0b1b2a5aFact]
def p0b1b5aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0b1b5aData : Forest := fun _ => (0,0)
def p0b1b5aStates := dagTrace p0b1b5aMask p0b1b5aStock 4 p0b1b5aData
def p0b1b5aMoveCert : List (DagMoveRecord 256) := []
def p0b1b5aMoves := dagMoves p0b1b5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1b5aAutos : DagMovesOK p0b1b5aMask p0b1b5aGoal 256 p0b1b5aMoves := dagMovesOfCheck (by decide +kernel)
def p0b1b5aSample : DagSample := (0,0)
def p0b1b5aTags : Nat → List DagSignals := fun _ => []
def p0b1b5aCheck := dagCheckNode p0b1b5aMask p0b1b5aGoal none (dagKnownCloses p0b1b5aGoal p0b1b5aCuts) 0 p0b1b5aStates p0b1b5aMoves p0b1b5aLinks p0b1b5aSample p0b1b5aTags
def p0b1b5aRootAt (token : Nat) : Bool :=
  let s := rootState p0b1b5aStock 4 token
  !dagAllowedRoot p0b1b5aWitnesses s.2.1 || dagLocal p0b1b5aMask p0b1b5aGoal none (dagKnownCloses p0b1b5aGoal p0b1b5aCuts) s ||
  dagRef 0 p0b1b5aStates p0b1b5aMoves p0b1b5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1b5aRootAll_0 : treeBlock 0 16 p0b1b5aRootAt = true := by decide +kernel
theorem p0b1b5aRootAll : treeBlock 0 16 p0b1b5aRootAt = true := p0b1b5aRootAll_0
theorem p0b1b5aNodeAll : treeBlock 0 0 p0b1b5aCheck = true := rfl
theorem p0b1b5aRoots : dagCheckRoots p0b1b5aMask p0b1b5aGoal none (dagKnownCloses p0b1b5aGoal p0b1b5aCuts) p0b1b5aWitnesses (dagRef 0 p0b1b5aStates p0b1b5aMoves p0b1b5aLinks 0) p0b1b5aStock 4 = true := p0b1b5aRootAll
theorem p0b1b5aKnown : Known p0b1b5aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1b2a5aLower)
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
  · simp only [p0b1b5aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p1b2a5aMask : Word := 0xc0c0c0c000000000c0c0c0c
abbrev p1b2a5aGoal : Word := targetWord &&& p1b2a5aMask
def p1b2a5aStock := projectDAGStock p1b2a5aMask sBase [0, 3, 4, 6]
def p1b2a5aFact : Bound := (p1b2a5aMask,p1b2a5aStock,4,p1b2a5aGoal)
def p1b2a5aWitnesses := unpackWitnesses p1b2a5aStock [275474, 537610, 824330]
def p1b2a5aCuts : List Bound := [p0a1b2a5aFact]
def p1b2a5aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p1b2a5aData : Forest := fun _ => (0,0)
def p1b2a5aStates := dagTrace p1b2a5aMask p1b2a5aStock 3 p1b2a5aData
def p1b2a5aMoveCert : List (DagMoveRecord 256) := []
def p1b2a5aMoves := dagMoves p1b2a5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b2a5aAutos : DagMovesOK p1b2a5aMask p1b2a5aGoal 256 p1b2a5aMoves := dagMovesOfCheck (by decide +kernel)
def p1b2a5aSample : DagSample := (0,0)
def p1b2a5aTags : Nat → List DagSignals := fun _ => []
def p1b2a5aCheck := dagCheckNode p1b2a5aMask p1b2a5aGoal none (dagKnownCloses p1b2a5aGoal p1b2a5aCuts) 0 p1b2a5aStates p1b2a5aMoves p1b2a5aLinks p1b2a5aSample p1b2a5aTags
def p1b2a5aRootAt (token : Nat) : Bool :=
  let s := rootState p1b2a5aStock 3 token
  !dagAllowedRoot p1b2a5aWitnesses s.2.1 || dagLocal p1b2a5aMask p1b2a5aGoal none (dagKnownCloses p1b2a5aGoal p1b2a5aCuts) s ||
  dagRef 0 p1b2a5aStates p1b2a5aMoves p1b2a5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b2a5aRootAll_0 : treeBlock 0 16 p1b2a5aRootAt = true := by decide +kernel
theorem p1b2a5aRootAll : treeBlock 0 16 p1b2a5aRootAt = true := p1b2a5aRootAll_0
theorem p1b2a5aNodeAll : treeBlock 0 0 p1b2a5aCheck = true := rfl
theorem p1b2a5aRoots : dagCheckRoots p1b2a5aMask p1b2a5aGoal none (dagKnownCloses p1b2a5aGoal p1b2a5aCuts) p1b2a5aWitnesses (dagRef 0 p1b2a5aStates p1b2a5aMoves p1b2a5aLinks 0) p1b2a5aStock 3 = true := p1b2a5aRootAll
theorem p1b2a5aKnown : Known p1b2a5aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1b2a5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b2a5aLower : Lower p1b2a5aMask p1b2a5aStock p1b2a5aGoal 4 := by
  apply lowerDag _ _ _ _ p1b2a5aAutos _ _ _ p1b2a5aKnown _ p1b2a5aRoots p1b2a5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p1b2a5aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p1b5aMask : Word := 0xcccccccc00000000cccccccc
abbrev p1b5aGoal : Word := targetWord &&& p1b5aMask
def p1b5aStock := projectDAGStock p1b5aMask sBase [0, 2, 3, 4, 6]
def p1b5aFact : Bound := (p1b5aMask,p1b5aStock,7,p1b5aGoal)
def p1b5aWitnesses := unpackWitnesses p1b5aStock [7694, 269835, 531975, 799754, 1084422]
def p1b5aCuts : List Bound := [p0a1b5aFact, p1b4a5aFact, p0b1b5aFact, p1b2a5aFact, p0a1b2a5aFact]
def p1b5aLinks : DagLinks := dagLookupLinks 0x2448912243a70e0701 0x8634731c6c395c384637363326211620001f 7 3 12 4 0 4
def p1b5aData : Forest := fun i => decodeNode 3 15 0x31a431c987270e0b1b96332c42588080f8 i
def p1b5aStates := dagTrace p1b5aMask p1b5aStock 6 p1b5aData
def p1b5aMoveCert : List (DagMoveRecord 256) := []
def p1b5aMoves := dagMoves p1b5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b5aAutos : DagMovesOK p1b5aMask p1b5aGoal 256 p1b5aMoves := dagMovesOfCheck (by decide +kernel)
def p1b5aSample : DagSample := (0x592c1c460906826530703c844a21118865307078160f031180e0f,12)
def p1b5aTags := dagTraceTags p1b5aMask 12 (dagTagBases p1b5aStock 0xd72318acd4af995 0x70300c8c48b915 12) 6 p1b5aData
def p1b5aCheck := dagCheckNode p1b5aMask p1b5aGoal none (dagKnownCloses p1b5aGoal p1b5aCuts) 9 p1b5aStates p1b5aMoves p1b5aLinks p1b5aSample p1b5aTags
def p1b5aRootAt (token : Nat) : Bool :=
  let s := rootState p1b5aStock 6 token
  !dagAllowedRoot p1b5aWitnesses s.2.1 || dagLocal p1b5aMask p1b5aGoal none (dagKnownCloses p1b5aGoal p1b5aCuts) s ||
  dagRef 9 p1b5aStates p1b5aMoves p1b5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b5aRootAll_0 : treeBlock 0 32 p1b5aRootAt = true := by decide +kernel
theorem p1b5aRootAll : treeBlock 0 32 p1b5aRootAt = true := p1b5aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b5aNodeAll_0 : treeBlock 0 9 p1b5aCheck = true := by decide +kernel
theorem p1b5aNodeAll : treeBlock 0 9 p1b5aCheck = true := p1b5aNodeAll_0
theorem p1b5aRoots : dagCheckRoots p1b5aMask p1b5aGoal none (dagKnownCloses p1b5aGoal p1b5aCuts) p1b5aWitnesses (dagRef 9 p1b5aStates p1b5aMoves p1b5aLinks 0) p1b5aStock 6 = true := p1b5aRootAll
theorem p1b5aKnown : Known p1b5aCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1b2a5aLower) p1b2a5aLower) p0b1b5aLower) p1b4a5aLower) p0a1b5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b5aLower : Lower p1b5aMask p1b5aStock p1b5aGoal 7 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p5aMask : Word := 0xffffffff00000000ffffffff
abbrev p5aGoal : Word := targetWord &&& p5aMask
def p5aStock := projectDAGStock p5aMask sBase [0, 1, 2, 3, 4, 6]
def p5aFact : Bound := (p5aMask,p5aStock,8,p5aGoal)
def p5aWitnesses := unpackWitnesses p5aStock [6668, 298052, 530953, 793093, 1060872, 1346053]
def p5aCuts : List Bound := [p1b5aFact]
def p5aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p5aData : Forest := fun _ => (0,0)
def p5aStates := dagTrace p5aMask p5aStock 7 p5aData
def p5aMoveCert : List (DagMoveRecord 256) := []
def p5aMoves := dagMoves p5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5aAutos : DagMovesOK p5aMask p5aGoal 256 p5aMoves := dagMovesOfCheck (by decide +kernel)
def p5aSample : DagSample := (0,0)
def p5aTags : Nat → List DagSignals := fun _ => []
def p5aCheck := dagCheckNode p5aMask p5aGoal none (dagKnownCloses p5aGoal p5aCuts) 0 p5aStates p5aMoves p5aLinks p5aSample p5aTags
def p5aRootAt (token : Nat) : Bool :=
  let s := rootState p5aStock 7 token
  !dagAllowedRoot p5aWitnesses s.2.1 || dagLocal p5aMask p5aGoal none (dagKnownCloses p5aGoal p5aCuts) s ||
  dagRef 0 p5aStates p5aMoves p5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5aRootAll_0 : treeBlock 0 64 p5aRootAt = true := by decide +kernel
theorem p5aRootAll : treeBlock 0 64 p5aRootAt = true := p5aRootAll_0
theorem p5aNodeAll : treeBlock 0 0 p5aCheck = true := rfl
theorem p5aRoots : dagCheckRoots p5aMask p5aGoal none (dagKnownCloses p5aGoal p5aCuts) p5aWitnesses (dagRef 0 p5aStates p5aMoves p5aLinks 0) p5aStock 7 = true := p5aRootAll
theorem p5aKnown : Known p5aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p1b5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5aLower : Lower p5aMask p5aStock p5aGoal 8 := by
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

def p3aMask : Word := 0xff00ff00ff00ff00ff00ff00ff00ff
abbrev p3aGoal : Word := targetWord &&& p3aMask
def p3aStock := projectDAGStock p3aMask sBase [0, 1, 2, 4, 5, 6]
def p3aFact : Bound := (p3aMask,p3aStock,8,p3aGoal)
def p3aWitnesses := unpackWitnesses p3aStock [18980, 279584, 543265, 811040, 1065986, 1346053]
def p3aCuts : List Bound := [p0a3aFact]
def p3aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p3aData : Forest := fun _ => (0,0)
def p3aStates := dagTrace p3aMask p3aStock 7 p3aData
def p3aMoveCert : List (DagMoveRecord 256) := []
def p3aMoves := dagMoves p3aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3aAutos : DagMovesOK p3aMask p3aGoal 256 p3aMoves := dagMovesOfCheck (by decide +kernel)
def p3aSample : DagSample := (0,0)
def p3aTags : Nat → List DagSignals := fun _ => []
def p3aCheck := dagCheckNode p3aMask p3aGoal none (dagKnownCloses p3aGoal p3aCuts) 0 p3aStates p3aMoves p3aLinks p3aSample p3aTags
def p3aRootAt (token : Nat) : Bool :=
  let s := rootState p3aStock 7 token
  !dagAllowedRoot p3aWitnesses s.2.1 || dagLocal p3aMask p3aGoal none (dagKnownCloses p3aGoal p3aCuts) s ||
  dagRef 0 p3aStates p3aMoves p3aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3aRootAll_0 : treeBlock 0 64 p3aRootAt = true := by decide +kernel
theorem p3aRootAll : treeBlock 0 64 p3aRootAt = true := p3aRootAll_0
theorem p3aNodeAll : treeBlock 0 0 p3aCheck = true := rfl
theorem p3aRoots : dagCheckRoots p3aMask p3aGoal none (dagKnownCloses p3aGoal p3aCuts) p3aWitnesses (dagRef 0 p3aStates p3aMoves p3aLinks 0) p3aStock 7 = true := p3aRootAll
theorem p3aKnown : Known p3aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a3aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3aLower : Lower p3aMask p3aStock p3aGoal 8 := by
  apply lowerDag _ _ _ _ p3aAutos _ _ _ p3aKnown _ p3aRoots p3aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p3aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p1bMask : Word := 0xcccccccccccccccccccccccccccccccc
abbrev p1bGoal : Word := targetWord &&& p1bMask
def p1bStock := projectDAGStock p1bMask sBase [0, 2, 3, 4, 5, 6]
def p1bFact : Bound := (p1bMask,p1bStock,8,p1bGoal)
def p1bWitnesses := unpackWitnesses p1bStock [7694, 269835, 531975, 799754, 1065986, 1346566]
def p1bCuts : List Bound := [p1b5aFact]
def p1bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p1bData : Forest := fun _ => (0,0)
def p1bStates := dagTrace p1bMask p1bStock 7 p1bData
def p1bMoveCert : List (DagMoveRecord 256) := []
def p1bMoves := dagMoves p1bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1bAutos : DagMovesOK p1bMask p1bGoal 256 p1bMoves := dagMovesOfCheck (by decide +kernel)
def p1bSample : DagSample := (0,0)
def p1bTags : Nat → List DagSignals := fun _ => []
def p1bCheck := dagCheckNode p1bMask p1bGoal none (dagKnownCloses p1bGoal p1bCuts) 0 p1bStates p1bMoves p1bLinks p1bSample p1bTags
def p1bRootAt (token : Nat) : Bool :=
  let s := rootState p1bStock 7 token
  !dagAllowedRoot p1bWitnesses s.2.1 || dagLocal p1bMask p1bGoal none (dagKnownCloses p1bGoal p1bCuts) s ||
  dagRef 0 p1bStates p1bMoves p1bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1bRootAll_0 : treeBlock 0 64 p1bRootAt = true := by decide +kernel
theorem p1bRootAll : treeBlock 0 64 p1bRootAt = true := p1bRootAll_0
theorem p1bNodeAll : treeBlock 0 0 p1bCheck = true := rfl
theorem p1bRoots : dagCheckRoots p1bMask p1bGoal none (dagKnownCloses p1bGoal p1bCuts) p1bWitnesses (dagRef 0 p1bStates p1bMoves p1bLinks 0) p1bStock 7 = true := p1bRootAll
theorem p1bKnown : Known p1bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p1b5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1bLower : Lower p1bMask p1bStock p1bGoal 8 := by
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

def p2bMask : Word := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
abbrev p2bGoal : Word := targetWord &&& p2bMask
def p2bStock := projectDAGStock p2bMask sBase [0, 1, 3, 4, 5, 6]
def p2bFact : Bound := (p2bMask,p2bStock,8,p2bGoal)
def p2bWitnesses := unpackWitnesses p2bStock [6668, 281636, 530949, 800780, 1067525, 1346053]
def p2bCuts : List Bound := [p0a2bFact]
def p2bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p2bData : Forest := fun _ => (0,0)
def p2bStates := dagTrace p2bMask p2bStock 7 p2bData
def p2bMoveCert : List (DagMoveRecord 256) := []
def p2bMoves := dagMoves p2bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2bAutos : DagMovesOK p2bMask p2bGoal 256 p2bMoves := dagMovesOfCheck (by decide +kernel)
def p2bSample : DagSample := (0,0)
def p2bTags : Nat → List DagSignals := fun _ => []
def p2bCheck := dagCheckNode p2bMask p2bGoal none (dagKnownCloses p2bGoal p2bCuts) 0 p2bStates p2bMoves p2bLinks p2bSample p2bTags
def p2bRootAt (token : Nat) : Bool :=
  let s := rootState p2bStock 7 token
  !dagAllowedRoot p2bWitnesses s.2.1 || dagLocal p2bMask p2bGoal none (dagKnownCloses p2bGoal p2bCuts) s ||
  dagRef 0 p2bStates p2bMoves p2bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2bRootAll_0 : treeBlock 0 64 p2bRootAt = true := by decide +kernel
theorem p2bRootAll : treeBlock 0 64 p2bRootAt = true := p2bRootAll_0
theorem p2bNodeAll : treeBlock 0 0 p2bCheck = true := rfl
theorem p2bRoots : dagCheckRoots p2bMask p2bGoal none (dagKnownCloses p2bGoal p2bCuts) p2bWitnesses (dagRef 0 p2bStates p2bMoves p2bLinks 0) p2bStock 7 = true := p2bRootAll
theorem p2bKnown : Known p2bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2bLower : Lower p2bMask p2bStock p2bGoal 8 := by
  apply lowerDag _ _ _ _ p2bAutos _ _ _ p2bKnown _ p2bRoots p2bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p2bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0b1a2a3aMask : Word := 0x20002000200020002000200020002
abbrev p0b1a2a3aGoal : Word := targetWord &&& p0b1a2a3aMask
def p0b1a2a3aStock := projectDAGStock p0b1a2a3aMask sBase [4, 5, 6]
def p0b1a2a3aFact : Bound := (p0b1a2a3aMask,p0b1a2a3aStock,4,p0b1a2a3aGoal)
def p0b1a2a3aWitnesses := unpackWitnesses p0b1a2a3aStock [25121, 287249, 565777]
def p0b1a2a3aCuts : List Bound := []
def p0b1a2a3aLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p0b1a2a3aData : Forest := fun i => decodeNode 1 4 0xe i
def p0b1a2a3aStates := dagTrace p0b1a2a3aMask p0b1a2a3aStock 3 p0b1a2a3aData
def p0b1a2a3aMoveCert : List (DagMoveRecord 256) := []
def p0b1a2a3aMoves := dagMoves p0b1a2a3aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a2a3aAutos : DagMovesOK p0b1a2a3aMask p0b1a2a3aGoal 256 p0b1a2a3aMoves := dagMovesOfCheck (by decide +kernel)
def p0b1a2a3aSample : DagSample := (0x209842251108c44261209442231,6)
def p0b1a2a3aTags := dagTraceTags p0b1a2a3aMask 6 (dagTagBases p0b1a2a3aStock 0x36b5b 0x22311 6) 3 p0b1a2a3aData
def p0b1a2a3aCheck := dagCheckNode p0b1a2a3aMask p0b1a2a3aGoal none (dagKnownCloses p0b1a2a3aGoal p0b1a2a3aCuts) 1 p0b1a2a3aStates p0b1a2a3aMoves p0b1a2a3aLinks p0b1a2a3aSample p0b1a2a3aTags
def p0b1a2a3aRootAt (token : Nat) : Bool :=
  let s := rootState p0b1a2a3aStock 3 token
  !dagAllowedRoot p0b1a2a3aWitnesses s.2.1 || dagLocal p0b1a2a3aMask p0b1a2a3aGoal none (dagKnownCloses p0b1a2a3aGoal p0b1a2a3aCuts) s ||
  dagRef 1 p0b1a2a3aStates p0b1a2a3aMoves p0b1a2a3aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a2a3aRootAll_0 : treeBlock 0 8 p0b1a2a3aRootAt = true := by decide +kernel
theorem p0b1a2a3aRootAll : treeBlock 0 8 p0b1a2a3aRootAt = true := p0b1a2a3aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a2a3aNodeAll_0 : treeBlock 0 1 p0b1a2a3aCheck = true := by decide +kernel
theorem p0b1a2a3aNodeAll : treeBlock 0 1 p0b1a2a3aCheck = true := p0b1a2a3aNodeAll_0
theorem p0b1a2a3aRoots : dagCheckRoots p0b1a2a3aMask p0b1a2a3aGoal none (dagKnownCloses p0b1a2a3aGoal p0b1a2a3aCuts) p0b1a2a3aWitnesses (dagRef 1 p0b1a2a3aStates p0b1a2a3aMoves p0b1a2a3aLinks 0) p0b1a2a3aStock 3 = true := p0b1a2a3aRootAll
theorem p0b1a2a3aKnown : Known p0b1a2a3aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a2a3aLower : Lower p0b1a2a3aMask p0b1a2a3aStock p0b1a2a3aGoal 4 := by
  apply lowerDag _ _ _ _ p0b1a2a3aAutos _ _ _ p0b1a2a3aKnown _ p0b1a2a3aRoots p0b1a2a3aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0b1a2aMask : Word := 0x2020202020202020202020202020202
abbrev p0b1a2aGoal : Word := targetWord &&& p0b1a2aMask
def p0b1a2aStock := projectDAGStock p0b1a2aMask sBase [3, 4, 5, 6]
def p0b1a2aFact : Bound := (p0b1a2aMask,p0b1a2aStock,5,p0b1a2aGoal)
def p0b1a2aWitnesses := unpackWitnesses p0b1a2aStock [12817, 274953, 549393, 823817]
def p0b1a2aCuts : List Bound := [p0b1a2a3aFact]
def p0b1a2aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0b1a2aData : Forest := fun _ => (0,0)
def p0b1a2aStates := dagTrace p0b1a2aMask p0b1a2aStock 4 p0b1a2aData
def p0b1a2aMoveCert : List (DagMoveRecord 256) := []
def p0b1a2aMoves := dagMoves p0b1a2aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a2aAutos : DagMovesOK p0b1a2aMask p0b1a2aGoal 256 p0b1a2aMoves := dagMovesOfCheck (by decide +kernel)
def p0b1a2aSample : DagSample := (0,0)
def p0b1a2aTags : Nat → List DagSignals := fun _ => []
def p0b1a2aCheck := dagCheckNode p0b1a2aMask p0b1a2aGoal none (dagKnownCloses p0b1a2aGoal p0b1a2aCuts) 0 p0b1a2aStates p0b1a2aMoves p0b1a2aLinks p0b1a2aSample p0b1a2aTags
def p0b1a2aRootAt (token : Nat) : Bool :=
  let s := rootState p0b1a2aStock 4 token
  !dagAllowedRoot p0b1a2aWitnesses s.2.1 || dagLocal p0b1a2aMask p0b1a2aGoal none (dagKnownCloses p0b1a2aGoal p0b1a2aCuts) s ||
  dagRef 0 p0b1a2aStates p0b1a2aMoves p0b1a2aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a2aRootAll_0 : treeBlock 0 16 p0b1a2aRootAt = true := by decide +kernel
theorem p0b1a2aRootAll : treeBlock 0 16 p0b1a2aRootAt = true := p0b1a2aRootAll_0
theorem p0b1a2aNodeAll : treeBlock 0 0 p0b1a2aCheck = true := rfl
theorem p0b1a2aRoots : dagCheckRoots p0b1a2aMask p0b1a2aGoal none (dagKnownCloses p0b1a2aGoal p0b1a2aCuts) p0b1a2aWitnesses (dagRef 0 p0b1a2aStates p0b1a2aMoves p0b1a2aLinks 0) p0b1a2aStock 4 = true := p0b1a2aRootAll
theorem p0b1a2aKnown : Known p0b1a2aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1a2a3aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a2aLower : Lower p0b1a2aMask p0b1a2aStock p0b1a2aGoal 5 := by
  apply lowerDag _ _ _ _ p0b1a2aAutos _ _ _ p0b1a2aKnown _ p0b1a2aRoots p0b1a2aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0b1a2aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0b1aMask : Word := 0x22222222222222222222222222222222
abbrev p0b1aGoal : Word := targetWord &&& p0b1aMask
def p0b1aStock := projectDAGStock p0b1aMask sBase [2, 3, 4, 5, 6]
def p0b1aFact : Bound := (p0b1aMask,p0b1aStock,6,p0b1aGoal)
def p0b1aWitnesses := unpackWitnesses p0b1aStock [6665, 268805, 537097, 805381, 1083909]
def p0b1aCuts : List Bound := [p0b1a2aFact]
def p0b1aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0b1aData : Forest := fun _ => (0,0)
def p0b1aStates := dagTrace p0b1aMask p0b1aStock 5 p0b1aData
def p0b1aMoveCert : List (DagMoveRecord 256) := []
def p0b1aMoves := dagMoves p0b1aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1aAutos : DagMovesOK p0b1aMask p0b1aGoal 256 p0b1aMoves := dagMovesOfCheck (by decide +kernel)
def p0b1aSample : DagSample := (0,0)
def p0b1aTags : Nat → List DagSignals := fun _ => []
def p0b1aCheck := dagCheckNode p0b1aMask p0b1aGoal none (dagKnownCloses p0b1aGoal p0b1aCuts) 0 p0b1aStates p0b1aMoves p0b1aLinks p0b1aSample p0b1aTags
def p0b1aRootAt (token : Nat) : Bool :=
  let s := rootState p0b1aStock 5 token
  !dagAllowedRoot p0b1aWitnesses s.2.1 || dagLocal p0b1aMask p0b1aGoal none (dagKnownCloses p0b1aGoal p0b1aCuts) s ||
  dagRef 0 p0b1aStates p0b1aMoves p0b1aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1aRootAll_0 : treeBlock 0 32 p0b1aRootAt = true := by decide +kernel
theorem p0b1aRootAll : treeBlock 0 32 p0b1aRootAt = true := p0b1aRootAll_0
theorem p0b1aNodeAll : treeBlock 0 0 p0b1aCheck = true := rfl
theorem p0b1aRoots : dagCheckRoots p0b1aMask p0b1aGoal none (dagKnownCloses p0b1aGoal p0b1aCuts) p0b1aWitnesses (dagRef 0 p0b1aStates p0b1aMoves p0b1aLinks 0) p0b1aStock 5 = true := p0b1aRootAll
theorem p0b1aKnown : Known p0b1aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1a2aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1aLower : Lower p0b1aMask p0b1aStock p0b1aGoal 6 := by
  apply lowerDag _ _ _ _ p0b1aAutos _ _ _ p0b1aKnown _ p0b1aRoots p0b1aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0b1aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p1aMask : Word := 0x33333333333333333333333333333333
abbrev p1aGoal : Word := targetWord &&& p1aMask
def p1aStock := projectDAGStock p1aMask sBase [0, 2, 3, 4, 5, 6]
def p1aFact : Bound := (p1aMask,p1aStock,7,p1aGoal)
def p1aWitnesses := unpackWitnesses p1aStock [6668, 268809, 530949, 798728, 1067525, 1346053]
def p1aCuts : List Bound := [p0b1aFact]
def p1aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p1aData : Forest := fun _ => (0,0)
def p1aStates := dagTrace p1aMask p1aStock 6 p1aData
def p1aMoveCert : List (DagMoveRecord 256) := []
def p1aMoves := dagMoves p1aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1aAutos : DagMovesOK p1aMask p1aGoal 256 p1aMoves := dagMovesOfCheck (by decide +kernel)
def p1aSample : DagSample := (0,0)
def p1aTags : Nat → List DagSignals := fun _ => []
def p1aCheck := dagCheckNode p1aMask p1aGoal none (dagKnownCloses p1aGoal p1aCuts) 0 p1aStates p1aMoves p1aLinks p1aSample p1aTags
def p1aRootAt (token : Nat) : Bool :=
  let s := rootState p1aStock 6 token
  !dagAllowedRoot p1aWitnesses s.2.1 || dagLocal p1aMask p1aGoal none (dagKnownCloses p1aGoal p1aCuts) s ||
  dagRef 0 p1aStates p1aMoves p1aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1aRootAll_0 : treeBlock 0 64 p1aRootAt = true := by decide +kernel
theorem p1aRootAll : treeBlock 0 64 p1aRootAt = true := p1aRootAll_0
theorem p1aNodeAll : treeBlock 0 0 p1aCheck = true := rfl
theorem p1aRoots : dagCheckRoots p1aMask p1aGoal none (dagKnownCloses p1aGoal p1aCuts) p1aWitnesses (dagRef 0 p1aStates p1aMoves p1aLinks 0) p1aStock 6 = true := p1aRootAll
theorem p1aKnown : Known p1aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1aLower : Lower p1aMask p1aStock p1aGoal 7 := by
  apply lowerDag _ _ _ _ p1aAutos _ _ _ p1aKnown _ p1aRoots p1aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p1aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0b2a6aMask : Word := 0xa0a0a0a0a0a0a0a
abbrev p0b2a6aGoal : Word := targetWord &&& p0b2a6aMask
def p0b2a6aStock := projectDAGStock p0b2a6aMask sBase [1, 3, 4, 5]
def p0b2a6aFact : Bound := (p0b2a6aMask,p0b2a6aStock,4,p0b2a6aGoal)
def p0b2a6aWitnesses := unpackWitnesses p0b2a6aStock [17953, 274961, 537097, 804355]
def p0b2a6aCuts : List Bound := []
def p0b2a6aLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p0b2a6aData : Forest := fun i => decodeNode 1 5 0x1e i
def p0b2a6aStates := dagTrace p0b2a6aMask p0b2a6aStock 3 p0b2a6aData
def p0b2a6aMoveCert : List (DagMoveRecord 256) := []
def p0b2a6aMoves := dagMoves p0b2a6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b2a6aAutos : DagMovesOK p0b2a6aMask p0b2a6aGoal 256 p0b2a6aMoves := dagMovesOfCheck (by decide +kernel)
def p0b2a6aSample : DagSample := (0x42310588c2619098c41619,5)
def p0b2a6aTags := dagTraceTags p0b2a6aMask 5 (dagTagBases p0b2a6aStock 0xd5ca8 0x8192f 5) 3 p0b2a6aData
def p0b2a6aCheck := dagCheckNode p0b2a6aMask p0b2a6aGoal none (dagKnownCloses p0b2a6aGoal p0b2a6aCuts) 1 p0b2a6aStates p0b2a6aMoves p0b2a6aLinks p0b2a6aSample p0b2a6aTags
def p0b2a6aRootAt (token : Nat) : Bool :=
  let s := rootState p0b2a6aStock 3 token
  !dagAllowedRoot p0b2a6aWitnesses s.2.1 || dagLocal p0b2a6aMask p0b2a6aGoal none (dagKnownCloses p0b2a6aGoal p0b2a6aCuts) s ||
  dagRef 1 p0b2a6aStates p0b2a6aMoves p0b2a6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b2a6aRootAll_0 : treeBlock 0 16 p0b2a6aRootAt = true := by decide +kernel
theorem p0b2a6aRootAll : treeBlock 0 16 p0b2a6aRootAt = true := p0b2a6aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b2a6aNodeAll_0 : treeBlock 0 1 p0b2a6aCheck = true := by decide +kernel
theorem p0b2a6aNodeAll : treeBlock 0 1 p0b2a6aCheck = true := p0b2a6aNodeAll_0
theorem p0b2a6aRoots : dagCheckRoots p0b2a6aMask p0b2a6aGoal none (dagKnownCloses p0b2a6aGoal p0b2a6aCuts) p0b2a6aWitnesses (dagRef 1 p0b2a6aStates p0b2a6aMoves p0b2a6aLinks 0) p0b2a6aStock 3 = true := p0b2a6aRootAll
theorem p0b2a6aKnown : Known p0b2a6aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b2a6aLower : Lower p0b2a6aMask p0b2a6aStock p0b2a6aGoal 4 := by
  apply lowerDag _ _ _ _ p0b2a6aAutos _ _ _ p0b2a6aKnown _ p0b2a6aRoots p0b2a6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0b6aMask : Word := 0xaaaaaaaaaaaaaaaa
abbrev p0b6aGoal : Word := targetWord &&& p0b6aMask
def p0b6aStock := projectDAGStock p0b6aMask sBase [1, 2, 3, 4, 5]
def p0b6aFact : Bound := (p0b6aMask,p0b6aStock,5,p0b6aGoal)
def p0b6aWitnesses := unpackWitnesses p0b6aStock [17953, 268809, 530949, 799241, 1066499]
def p0b6aCuts : List Bound := [p0b2a6aFact]
def p0b6aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0b6aData : Forest := fun _ => (0,0)
def p0b6aStates := dagTrace p0b6aMask p0b6aStock 4 p0b6aData
def p0b6aMoveCert : List (DagMoveRecord 256) := []
def p0b6aMoves := dagMoves p0b6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b6aAutos : DagMovesOK p0b6aMask p0b6aGoal 256 p0b6aMoves := dagMovesOfCheck (by decide +kernel)
def p0b6aSample : DagSample := (0,0)
def p0b6aTags : Nat → List DagSignals := fun _ => []
def p0b6aCheck := dagCheckNode p0b6aMask p0b6aGoal none (dagKnownCloses p0b6aGoal p0b6aCuts) 0 p0b6aStates p0b6aMoves p0b6aLinks p0b6aSample p0b6aTags
def p0b6aRootAt (token : Nat) : Bool :=
  let s := rootState p0b6aStock 4 token
  !dagAllowedRoot p0b6aWitnesses s.2.1 || dagLocal p0b6aMask p0b6aGoal none (dagKnownCloses p0b6aGoal p0b6aCuts) s ||
  dagRef 0 p0b6aStates p0b6aMoves p0b6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b6aRootAll_0 : treeBlock 0 32 p0b6aRootAt = true := by decide +kernel
theorem p0b6aRootAll : treeBlock 0 32 p0b6aRootAt = true := p0b6aRootAll_0
theorem p0b6aNodeAll : treeBlock 0 0 p0b6aCheck = true := rfl
theorem p0b6aRoots : dagCheckRoots p0b6aMask p0b6aGoal none (dagKnownCloses p0b6aGoal p0b6aCuts) p0b6aWitnesses (dagRef 0 p0b6aStates p0b6aMoves p0b6aLinks 0) p0b6aStock 4 = true := p0b6aRootAll
theorem p0b6aKnown : Known p0b6aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b2a6aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b6aLower : Lower p0b6aMask p0b6aStock p0b6aGoal 5 := by
  apply lowerDag _ _ _ _ p0b6aAutos _ _ _ p0b6aKnown _ p0b6aRoots p0b6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0b6aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p6aMask : Word := 0xffffffffffffffff
abbrev p6aGoal : Word := targetWord &&& p6aMask
def p6aStock := projectDAGStock p6aMask sBase [0, 1, 2, 3, 4, 5]
def p6aFact : Bound := (p6aMask,p6aStock,6,p6aGoal)
def p6aWitnesses := unpackWitnesses p6aStock [6668, 279584, 530953, 793093, 1060872, 1328130]
def p6aCuts : List Bound := [p0b6aFact]
def p6aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p6aData : Forest := fun _ => (0,0)
def p6aStates := dagTrace p6aMask p6aStock 5 p6aData
def p6aMoveCert : List (DagMoveRecord 256) := []
def p6aMoves := dagMoves p6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6aAutos : DagMovesOK p6aMask p6aGoal 256 p6aMoves := dagMovesOfCheck (by decide +kernel)
def p6aSample : DagSample := (0,0)
def p6aTags : Nat → List DagSignals := fun _ => []
def p6aCheck := dagCheckNode p6aMask p6aGoal none (dagKnownCloses p6aGoal p6aCuts) 0 p6aStates p6aMoves p6aLinks p6aSample p6aTags
def p6aRootAt (token : Nat) : Bool :=
  let s := rootState p6aStock 5 token
  !dagAllowedRoot p6aWitnesses s.2.1 || dagLocal p6aMask p6aGoal none (dagKnownCloses p6aGoal p6aCuts) s ||
  dagRef 0 p6aStates p6aMoves p6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6aRootAll_0 : treeBlock 0 64 p6aRootAt = true := by decide +kernel
theorem p6aRootAll : treeBlock 0 64 p6aRootAt = true := p6aRootAll_0
theorem p6aNodeAll : treeBlock 0 0 p6aCheck = true := rfl
theorem p6aRoots : dagCheckRoots p6aMask p6aGoal none (dagKnownCloses p6aGoal p6aCuts) p6aWitnesses (dagRef 0 p6aStates p6aMoves p6aLinks 0) p6aStock 5 = true := p6aRootAll
theorem p6aKnown : Known p6aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b6aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6aLower : Lower p6aMask p6aStock p6aGoal 6 := by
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
    rcases h with rfl <;> decide +kernel

def p2aMask : Word := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
abbrev p2aGoal : Word := targetWord &&& p2aMask
def p2aStock := projectDAGStock p2aMask sBase [0, 1, 3, 4, 5, 6]
def p2aFact : Bound := (p2aMask,p2aStock,7,p2aGoal)
def p2aWitnesses := unpackWitnesses p2aStock [279584, 536592, 798728, 1065986, 1347592]
def p2aCuts : List Bound := [p0a2aFact]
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
theorem p2aKnown : Known p2aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2aLower)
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

def p0b1a3aMask : Word := 0x220022002200220022002200220022
abbrev p0b1a3aGoal : Word := targetWord &&& p0b1a3aMask
def p0b1a3aStock := projectDAGStock p0b1a3aMask sBase [2, 4, 5, 6]
def p0b1a3aFact : Bound := (p0b1a3aMask,p0b1a3aStock,5,p0b1a3aGoal)
def p0b1a3aWitnesses := unpackWitnesses p0b1a3aStock [18977, 287265, 543237, 821765]
def p0b1a3aCuts : List Bound := [p0b1a2a3aFact]
def p0b1a3aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0b1a3aData : Forest := fun _ => (0,0)
def p0b1a3aStates := dagTrace p0b1a3aMask p0b1a3aStock 4 p0b1a3aData
def p0b1a3aMoveCert : List (DagMoveRecord 256) := []
def p0b1a3aMoves := dagMoves p0b1a3aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a3aAutos : DagMovesOK p0b1a3aMask p0b1a3aGoal 256 p0b1a3aMoves := dagMovesOfCheck (by decide +kernel)
def p0b1a3aSample : DagSample := (0,0)
def p0b1a3aTags : Nat → List DagSignals := fun _ => []
def p0b1a3aCheck := dagCheckNode p0b1a3aMask p0b1a3aGoal none (dagKnownCloses p0b1a3aGoal p0b1a3aCuts) 0 p0b1a3aStates p0b1a3aMoves p0b1a3aLinks p0b1a3aSample p0b1a3aTags
def p0b1a3aRootAt (token : Nat) : Bool :=
  let s := rootState p0b1a3aStock 4 token
  !dagAllowedRoot p0b1a3aWitnesses s.2.1 || dagLocal p0b1a3aMask p0b1a3aGoal none (dagKnownCloses p0b1a3aGoal p0b1a3aCuts) s ||
  dagRef 0 p0b1a3aStates p0b1a3aMoves p0b1a3aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a3aRootAll_0 : treeBlock 0 16 p0b1a3aRootAt = true := by decide +kernel
theorem p0b1a3aRootAll : treeBlock 0 16 p0b1a3aRootAt = true := p0b1a3aRootAll_0
theorem p0b1a3aNodeAll : treeBlock 0 0 p0b1a3aCheck = true := rfl
theorem p0b1a3aRoots : dagCheckRoots p0b1a3aMask p0b1a3aGoal none (dagKnownCloses p0b1a3aGoal p0b1a3aCuts) p0b1a3aWitnesses (dagRef 0 p0b1a3aStates p0b1a3aMoves p0b1a3aLinks 0) p0b1a3aStock 4 = true := p0b1a3aRootAll
theorem p0b1a3aKnown : Known p0b1a3aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1a2a3aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a3aLower : Lower p0b1a3aMask p0b1a3aStock p0b1a3aGoal 5 := by
  apply lowerDag _ _ _ _ p0b1a3aAutos _ _ _ p0b1a3aKnown _ p0b1a3aRoots p0b1a3aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0b1a3aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p1a3aMask : Word := 0x330033003300330033003300330033
abbrev p1a3aGoal : Word := targetWord &&& p1a3aMask
def p1a3aStock := projectDAGStock p1a3aMask sBase [0, 2, 4, 5, 6]
def p1a3aFact : Bound := (p1a3aMask,p1a3aStock,6,p1a3aGoal)
def p1a3aWitnesses := unpackWitnesses p1a3aStock [18980, 281121, 548896, 805381, 1083909]
def p1a3aCuts : List Bound := [p0b1a3aFact]
def p1a3aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p1a3aData : Forest := fun _ => (0,0)
def p1a3aStates := dagTrace p1a3aMask p1a3aStock 5 p1a3aData
def p1a3aMoveCert : List (DagMoveRecord 256) := []
def p1a3aMoves := dagMoves p1a3aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a3aAutos : DagMovesOK p1a3aMask p1a3aGoal 256 p1a3aMoves := dagMovesOfCheck (by decide +kernel)
def p1a3aSample : DagSample := (0,0)
def p1a3aTags : Nat → List DagSignals := fun _ => []
def p1a3aCheck := dagCheckNode p1a3aMask p1a3aGoal none (dagKnownCloses p1a3aGoal p1a3aCuts) 0 p1a3aStates p1a3aMoves p1a3aLinks p1a3aSample p1a3aTags
def p1a3aRootAt (token : Nat) : Bool :=
  let s := rootState p1a3aStock 5 token
  !dagAllowedRoot p1a3aWitnesses s.2.1 || dagLocal p1a3aMask p1a3aGoal none (dagKnownCloses p1a3aGoal p1a3aCuts) s ||
  dagRef 0 p1a3aStates p1a3aMoves p1a3aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a3aRootAll_0 : treeBlock 0 32 p1a3aRootAt = true := by decide +kernel
theorem p1a3aRootAll : treeBlock 0 32 p1a3aRootAt = true := p1a3aRootAll_0
theorem p1a3aNodeAll : treeBlock 0 0 p1a3aCheck = true := rfl
theorem p1a3aRoots : dagCheckRoots p1a3aMask p1a3aGoal none (dagKnownCloses p1a3aGoal p1a3aCuts) p1a3aWitnesses (dagRef 0 p1a3aStates p1a3aMoves p1a3aLinks 0) p1a3aStock 5 = true := p1a3aRootAll
theorem p1a3aKnown : Known p1a3aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1a3aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a3aLower : Lower p1a3aMask p1a3aStock p1a3aGoal 6 := by
  apply lowerDag _ _ _ _ p1a3aAutos _ _ _ p1a3aKnown _ p1a3aRoots p1a3aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p1a3aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0b2a3aMask : Word := 0xa000a000a000a000a000a000a000a
abbrev p0b2a3aGoal : Word := targetWord &&& p0b2a3aMask
def p0b2a3aStock := projectDAGStock p0b2a3aMask sBase [1, 4, 5, 6]
def p0b2a3aFact : Bound := (p0b2a3aMask,p0b2a3aStock,5,p0b2a3aGoal)
def p0b2a3aWitnesses := unpackWitnesses p0b2a3aStock [17953, 287265, 542211, 827921]
def p0b2a3aCuts : List Bound := [p0b1a2a3aFact]
def p0b2a3aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0b2a3aData : Forest := fun _ => (0,0)
def p0b2a3aStates := dagTrace p0b2a3aMask p0b2a3aStock 4 p0b2a3aData
def p0b2a3aMoveCert : List (DagMoveRecord 256) := []
def p0b2a3aMoves := dagMoves p0b2a3aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b2a3aAutos : DagMovesOK p0b2a3aMask p0b2a3aGoal 256 p0b2a3aMoves := dagMovesOfCheck (by decide +kernel)
def p0b2a3aSample : DagSample := (0,0)
def p0b2a3aTags : Nat → List DagSignals := fun _ => []
def p0b2a3aCheck := dagCheckNode p0b2a3aMask p0b2a3aGoal none (dagKnownCloses p0b2a3aGoal p0b2a3aCuts) 0 p0b2a3aStates p0b2a3aMoves p0b2a3aLinks p0b2a3aSample p0b2a3aTags
def p0b2a3aRootAt (token : Nat) : Bool :=
  let s := rootState p0b2a3aStock 4 token
  !dagAllowedRoot p0b2a3aWitnesses s.2.1 || dagLocal p0b2a3aMask p0b2a3aGoal none (dagKnownCloses p0b2a3aGoal p0b2a3aCuts) s ||
  dagRef 0 p0b2a3aStates p0b2a3aMoves p0b2a3aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b2a3aRootAll_0 : treeBlock 0 16 p0b2a3aRootAt = true := by decide +kernel
theorem p0b2a3aRootAll : treeBlock 0 16 p0b2a3aRootAt = true := p0b2a3aRootAll_0
theorem p0b2a3aNodeAll : treeBlock 0 0 p0b2a3aCheck = true := rfl
theorem p0b2a3aRoots : dagCheckRoots p0b2a3aMask p0b2a3aGoal none (dagKnownCloses p0b2a3aGoal p0b2a3aCuts) p0b2a3aWitnesses (dagRef 0 p0b2a3aStates p0b2a3aMoves p0b2a3aLinks 0) p0b2a3aStock 4 = true := p0b2a3aRootAll
theorem p0b2a3aKnown : Known p0b2a3aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1a2a3aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b2a3aLower : Lower p0b2a3aMask p0b2a3aStock p0b2a3aGoal 5 := by
  apply lowerDag _ _ _ _ p0b2a3aAutos _ _ _ p0b2a3aKnown _ p0b2a3aRoots p0b2a3aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0b2a3aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0b1a2a5aMask : Word := 0x20202020000000002020202
abbrev p0b1a2a5aGoal : Word := targetWord &&& p0b1a2a5aMask
def p0b1a2a5aStock := projectDAGStock p0b1a2a5aMask sBase [3, 4, 6]
def p0b1a2a5aFact : Bound := (p0b1a2a5aMask,p0b1a2a5aStock,4,p0b1a2a5aGoal)
def p0b1a2a5aWitnesses := unpackWitnesses p0b1a2a5aStock [12817, 274953, 561673]
def p0b1a2a5aCuts : List Bound := []
def p0b1a2a5aLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p0b1a2a5aData : Forest := fun i => decodeNode 1 4 0xe i
def p0b1a2a5aStates := dagTrace p0b1a2a5aMask p0b1a2a5aStock 3 p0b1a2a5aData
def p0b1a2a5aMoveCert : List (DagMoveRecord 256) := []
def p0b1a2a5aMoves := dagMoves p0b1a2a5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a2a5aAutos : DagMovesOK p0b1a2a5aMask p0b1a2a5aGoal 256 p0b1a2a5aMoves := dagMovesOfCheck (by decide +kernel)
def p0b1a2a5aSample : DagSample := (0x209441249088642251209241219,6)
def p0b1a2a5aTags := dagTraceTags p0b1a2a5aMask 6 (dagTagBases p0b1a2a5aStock 0x36b5b 0x22311 6) 3 p0b1a2a5aData
def p0b1a2a5aCheck := dagCheckNode p0b1a2a5aMask p0b1a2a5aGoal none (dagKnownCloses p0b1a2a5aGoal p0b1a2a5aCuts) 1 p0b1a2a5aStates p0b1a2a5aMoves p0b1a2a5aLinks p0b1a2a5aSample p0b1a2a5aTags
def p0b1a2a5aRootAt (token : Nat) : Bool :=
  let s := rootState p0b1a2a5aStock 3 token
  !dagAllowedRoot p0b1a2a5aWitnesses s.2.1 || dagLocal p0b1a2a5aMask p0b1a2a5aGoal none (dagKnownCloses p0b1a2a5aGoal p0b1a2a5aCuts) s ||
  dagRef 1 p0b1a2a5aStates p0b1a2a5aMoves p0b1a2a5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a2a5aRootAll_0 : treeBlock 0 8 p0b1a2a5aRootAt = true := by decide +kernel
theorem p0b1a2a5aRootAll : treeBlock 0 8 p0b1a2a5aRootAt = true := p0b1a2a5aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a2a5aNodeAll_0 : treeBlock 0 1 p0b1a2a5aCheck = true := by decide +kernel
theorem p0b1a2a5aNodeAll : treeBlock 0 1 p0b1a2a5aCheck = true := p0b1a2a5aNodeAll_0
theorem p0b1a2a5aRoots : dagCheckRoots p0b1a2a5aMask p0b1a2a5aGoal none (dagKnownCloses p0b1a2a5aGoal p0b1a2a5aCuts) p0b1a2a5aWitnesses (dagRef 1 p0b1a2a5aStates p0b1a2a5aMoves p0b1a2a5aLinks 0) p0b1a2a5aStock 3 = true := p0b1a2a5aRootAll
theorem p0b1a2a5aKnown : Known p0b1a2a5aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a2a5aLower : Lower p0b1a2a5aMask p0b1a2a5aStock p0b1a2a5aGoal 4 := by
  apply lowerDag _ _ _ _ p0b1a2a5aAutos _ _ _ p0b1a2a5aKnown _ p0b1a2a5aRoots p0b1a2a5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0b1b2aMask : Word := 0x8080808080808080808080808080808
abbrev p0b1b2aGoal : Word := targetWord &&& p0b1b2aMask
def p0b1b2aStock := projectDAGStock p0b1b2aMask sBase [3, 4, 5, 6]
def p0b1b2aFact : Bound := (p0b1b2aMask,p0b1b2aStock,5,p0b1b2aGoal)
def p0b1b2aWitnesses := unpackWitnesses p0b1b2aStock [13843, 275979, 542211, 824843]
def p0b1b2aCuts : List Bound := [p0b1b2a5aFact]
def p0b1b2aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0b1b2aData : Forest := fun _ => (0,0)
def p0b1b2aStates := dagTrace p0b1b2aMask p0b1b2aStock 4 p0b1b2aData
def p0b1b2aMoveCert : List (DagMoveRecord 256) := []
def p0b1b2aMoves := dagMoves p0b1b2aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1b2aAutos : DagMovesOK p0b1b2aMask p0b1b2aGoal 256 p0b1b2aMoves := dagMovesOfCheck (by decide +kernel)
def p0b1b2aSample : DagSample := (0,0)
def p0b1b2aTags : Nat → List DagSignals := fun _ => []
def p0b1b2aCheck := dagCheckNode p0b1b2aMask p0b1b2aGoal none (dagKnownCloses p0b1b2aGoal p0b1b2aCuts) 0 p0b1b2aStates p0b1b2aMoves p0b1b2aLinks p0b1b2aSample p0b1b2aTags
def p0b1b2aRootAt (token : Nat) : Bool :=
  let s := rootState p0b1b2aStock 4 token
  !dagAllowedRoot p0b1b2aWitnesses s.2.1 || dagLocal p0b1b2aMask p0b1b2aGoal none (dagKnownCloses p0b1b2aGoal p0b1b2aCuts) s ||
  dagRef 0 p0b1b2aStates p0b1b2aMoves p0b1b2aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1b2aRootAll_0 : treeBlock 0 16 p0b1b2aRootAt = true := by decide +kernel
theorem p0b1b2aRootAll : treeBlock 0 16 p0b1b2aRootAt = true := p0b1b2aRootAll_0
theorem p0b1b2aNodeAll : treeBlock 0 0 p0b1b2aCheck = true := rfl
theorem p0b1b2aRoots : dagCheckRoots p0b1b2aMask p0b1b2aGoal none (dagKnownCloses p0b1b2aGoal p0b1b2aCuts) p0b1b2aWitnesses (dagRef 0 p0b1b2aStates p0b1b2aMoves p0b1b2aLinks 0) p0b1b2aStock 4 = true := p0b1b2aRootAll
theorem p0b1b2aKnown : Known p0b1b2aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1b2a5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1b2aLower : Lower p0b1b2aMask p0b1b2aStock p0b1b2aGoal 5 := by
  apply lowerDag _ _ _ _ p0b1b2aAutos _ _ _ p0b1b2aKnown _ p0b1b2aRoots p0b1b2aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0b1b2aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0b2a5aMask : Word := 0xa0a0a0a000000000a0a0a0a
abbrev p0b2a5aGoal : Word := targetWord &&& p0b2a5aMask
def p0b2a5aStock := projectDAGStock p0b2a5aMask sBase [1, 3, 4, 6]
def p0b2a5aFact : Bound := (p0b2a5aMask,p0b2a5aStock,4,p0b2a5aGoal)
def p0b2a5aWitnesses := unpackWitnesses p0b2a5aStock [274961, 537097, 823817]
def p0b2a5aCuts : List Bound := [p0b1a2a5aFact]
def p0b2a5aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0b2a5aData : Forest := fun _ => (0,0)
def p0b2a5aStates := dagTrace p0b2a5aMask p0b2a5aStock 3 p0b2a5aData
def p0b2a5aMoveCert : List (DagMoveRecord 256) := []
def p0b2a5aMoves := dagMoves p0b2a5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b2a5aAutos : DagMovesOK p0b2a5aMask p0b2a5aGoal 256 p0b2a5aMoves := dagMovesOfCheck (by decide +kernel)
def p0b2a5aSample : DagSample := (0,0)
def p0b2a5aTags : Nat → List DagSignals := fun _ => []
def p0b2a5aCheck := dagCheckNode p0b2a5aMask p0b2a5aGoal none (dagKnownCloses p0b2a5aGoal p0b2a5aCuts) 0 p0b2a5aStates p0b2a5aMoves p0b2a5aLinks p0b2a5aSample p0b2a5aTags
def p0b2a5aRootAt (token : Nat) : Bool :=
  let s := rootState p0b2a5aStock 3 token
  !dagAllowedRoot p0b2a5aWitnesses s.2.1 || dagLocal p0b2a5aMask p0b2a5aGoal none (dagKnownCloses p0b2a5aGoal p0b2a5aCuts) s ||
  dagRef 0 p0b2a5aStates p0b2a5aMoves p0b2a5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b2a5aRootAll_0 : treeBlock 0 16 p0b2a5aRootAt = true := by decide +kernel
theorem p0b2a5aRootAll : treeBlock 0 16 p0b2a5aRootAt = true := p0b2a5aRootAll_0
theorem p0b2a5aNodeAll : treeBlock 0 0 p0b2a5aCheck = true := rfl
theorem p0b2a5aRoots : dagCheckRoots p0b2a5aMask p0b2a5aGoal none (dagKnownCloses p0b2a5aGoal p0b2a5aCuts) p0b2a5aWitnesses (dagRef 0 p0b2a5aStates p0b2a5aMoves p0b2a5aLinks 0) p0b2a5aStock 3 = true := p0b2a5aRootAll
theorem p0b2a5aKnown : Known p0b2a5aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1a2a5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b2a5aLower : Lower p0b2a5aMask p0b2a5aStock p0b2a5aGoal 4 := by
  apply lowerDag _ _ _ _ p0b2a5aAutos _ _ _ p0b2a5aKnown _ p0b2a5aRoots p0b2a5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0b2a5aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0b2aMask : Word := 0xa0a0a0a0a0a0a0a0a0a0a0a0a0a0a0a
abbrev p0b2aGoal : Word := targetWord &&& p0b2aMask
def p0b2aStock := projectDAGStock p0b2aMask sBase [1, 3, 4, 5, 6]
def p0b2aFact : Bound := (p0b2aMask,p0b2aStock,7,p0b2aGoal)
def p0b2aWitnesses := unpackWitnesses p0b2aStock [17953, 274961, 537097, 804355, 1085961]
def p0b2aCuts : List Bound := [p0b1a2aFact, p0b2a3aFact, p0b2a4aFact, p0b1a2a5aFact, p0b1b2aFact, p0b2a5aFact, p0b2a6aFact]
def p0b2aLinks : DagLinks := dagLookupLinks 0x10840e1 0x787098dcb10001f 5 2 12 3 0 3
def p0b2aData : Forest := fun i => decodeNode 1 13 0xc38b1bd88203e i
def p0b2aStates := dagTrace p0b2aMask p0b2aStock 6 p0b2aData
def p0b2aMoveCert : List (DagMoveRecord 256) := []
def p0b2aMoves := dagMoves p0b2aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b2aAutos : DagMovesOK p0b2aMask p0b2aGoal 256 p0b2aMoves := dagMovesOfCheck (by decide +kernel)
def p0b2aSample : DagSample := (0x4261219442651108c4422320984864b0586c164b088c4522b058ac2219209442251,15)
def p0b2aTags := dagTraceTags p0b2aMask 15 (dagTagBases p0b2aStock 0x73439c70e29c0ee05d8 0x23029820409406c31c8 15) 6 p0b2aData
def p0b2aCheck := dagCheckNode p0b2aMask p0b2aGoal none (dagKnownCloses p0b2aGoal p0b2aCuts) 4 p0b2aStates p0b2aMoves p0b2aLinks p0b2aSample p0b2aTags
def p0b2aRootAt (token : Nat) : Bool :=
  let s := rootState p0b2aStock 6 token
  !dagAllowedRoot p0b2aWitnesses s.2.1 || dagLocal p0b2aMask p0b2aGoal none (dagKnownCloses p0b2aGoal p0b2aCuts) s ||
  dagRef 4 p0b2aStates p0b2aMoves p0b2aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b2aRootAll_0 : treeBlock 0 32 p0b2aRootAt = true := by decide +kernel
theorem p0b2aRootAll : treeBlock 0 32 p0b2aRootAt = true := p0b2aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b2aNodeAll_0 : treeBlock 0 4 p0b2aCheck = true := by decide +kernel
theorem p0b2aNodeAll : treeBlock 0 4 p0b2aCheck = true := p0b2aNodeAll_0
theorem p0b2aRoots : dagCheckRoots p0b2aMask p0b2aGoal none (dagKnownCloses p0b2aGoal p0b2aCuts) p0b2aWitnesses (dagRef 4 p0b2aStates p0b2aMoves p0b2aLinks 0) p0b2aStock 6 = true := p0b2aRootAll
theorem p0b2aKnown : Known p0b2aCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b2a6aLower) p0b2a5aLower) p0b1b2aLower) p0b1a2a5aLower) p0b2a4aLower) p0b2a3aLower) p0b1a2aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b2aLower : Lower p0b2aMask p0b2aStock p0b2aGoal 7 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p0bMask : Word := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
abbrev p0bGoal : Word := targetWord &&& p0bMask
def p0bStock := projectDAGStock p0bMask sBase [1, 2, 3, 4, 5, 6]
def p0bFact : Bound := (p0bMask,p0bStock,8,p0bGoal)
def p0bWitnesses := unpackWitnesses p0bStock [17953, 268809, 530949, 799241, 1066499, 1346053]
def p0bCuts : List Bound := [p0b2aFact]
def p0bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0bData : Forest := fun _ => (0,0)
def p0bStates := dagTrace p0bMask p0bStock 7 p0bData
def p0bMoveCert : List (DagMoveRecord 256) := []
def p0bMoves := dagMoves p0bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0bAutos : DagMovesOK p0bMask p0bGoal 256 p0bMoves := dagMovesOfCheck (by decide +kernel)
def p0bSample : DagSample := (0,0)
def p0bTags : Nat → List DagSignals := fun _ => []
def p0bCheck := dagCheckNode p0bMask p0bGoal none (dagKnownCloses p0bGoal p0bCuts) 0 p0bStates p0bMoves p0bLinks p0bSample p0bTags
def p0bRootAt (token : Nat) : Bool :=
  let s := rootState p0bStock 7 token
  !dagAllowedRoot p0bWitnesses s.2.1 || dagLocal p0bMask p0bGoal none (dagKnownCloses p0bGoal p0bCuts) s ||
  dagRef 0 p0bStates p0bMoves p0bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0bRootAll_0 : treeBlock 0 64 p0bRootAt = true := by decide +kernel
theorem p0bRootAll : treeBlock 0 64 p0bRootAt = true := p0bRootAll_0
theorem p0bNodeAll : treeBlock 0 0 p0bCheck = true := rfl
theorem p0bRoots : dagCheckRoots p0bMask p0bGoal none (dagKnownCloses p0bGoal p0bCuts) p0bWitnesses (dagRef 0 p0bStates p0bMoves p0bLinks 0) p0bStock 7 = true := p0bRootAll
theorem p0bKnown : Known p0bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b2aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0bLower : Lower p0bMask p0bStock p0bGoal 8 := by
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
    rcases h with rfl <;> decide +kernel

def p1a2bMask : Word := 0x30303030303030303030303030303030
abbrev p1a2bGoal : Word := targetWord &&& p1a2bMask
def p1a2bStock := projectDAGStock p1a2bMask sBase [0, 3, 4, 5, 6]
def p1a2bFact : Bound := (p1a2bMask,p1a2bStock,6,p1a2bGoal)
def p1a2bWitnesses := unpackWitnesses p1a2bStock [6668, 268805, 538636, 805381, 1083909]
def p1a2bCuts : List Bound := [p0a1a2bFact]
def p1a2bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p1a2bData : Forest := fun _ => (0,0)
def p1a2bStates := dagTrace p1a2bMask p1a2bStock 5 p1a2bData
def p1a2bMoveCert : List (DagMoveRecord 256) := []
def p1a2bMoves := dagMoves p1a2bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2bAutos : DagMovesOK p1a2bMask p1a2bGoal 256 p1a2bMoves := dagMovesOfCheck (by decide +kernel)
def p1a2bSample : DagSample := (0,0)
def p1a2bTags : Nat → List DagSignals := fun _ => []
def p1a2bCheck := dagCheckNode p1a2bMask p1a2bGoal none (dagKnownCloses p1a2bGoal p1a2bCuts) 0 p1a2bStates p1a2bMoves p1a2bLinks p1a2bSample p1a2bTags
def p1a2bRootAt (token : Nat) : Bool :=
  let s := rootState p1a2bStock 5 token
  !dagAllowedRoot p1a2bWitnesses s.2.1 || dagLocal p1a2bMask p1a2bGoal none (dagKnownCloses p1a2bGoal p1a2bCuts) s ||
  dagRef 0 p1a2bStates p1a2bMoves p1a2bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2bRootAll_0 : treeBlock 0 32 p1a2bRootAt = true := by decide +kernel
theorem p1a2bRootAll : treeBlock 0 32 p1a2bRootAt = true := p1a2bRootAll_0
theorem p1a2bNodeAll : treeBlock 0 0 p1a2bCheck = true := rfl
theorem p1a2bRoots : dagCheckRoots p1a2bMask p1a2bGoal none (dagKnownCloses p1a2bGoal p1a2bCuts) p1a2bWitnesses (dagRef 0 p1a2bStates p1a2bMoves p1a2bLinks 0) p1a2bStock 5 = true := p1a2bRootAll
theorem p1a2bKnown : Known p1a2bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a2bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2bLower : Lower p1a2bMask p1a2bStock p1a2bGoal 6 := by
  apply lowerDag _ _ _ _ p1a2bAutos _ _ _ p1a2bKnown _ p1a2bRoots p1a2bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p1a2bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0b1a5aMask : Word := 0x222222220000000022222222
abbrev p0b1a5aGoal : Word := targetWord &&& p0b1a5aMask
def p0b1a5aStock := projectDAGStock p0b1a5aMask sBase [2, 3, 4, 6]
def p0b1a5aFact : Bound := (p0b1a5aMask,p0b1a5aStock,5,p0b1a5aGoal)
def p0b1a5aWitnesses := unpackWitnesses p0b1a5aStock [6665, 268805, 537097, 821765]
def p0b1a5aCuts : List Bound := [p0b1a2a5aFact]
def p0b1a5aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0b1a5aData : Forest := fun _ => (0,0)
def p0b1a5aStates := dagTrace p0b1a5aMask p0b1a5aStock 4 p0b1a5aData
def p0b1a5aMoveCert : List (DagMoveRecord 256) := []
def p0b1a5aMoves := dagMoves p0b1a5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a5aAutos : DagMovesOK p0b1a5aMask p0b1a5aGoal 256 p0b1a5aMoves := dagMovesOfCheck (by decide +kernel)
def p0b1a5aSample : DagSample := (0,0)
def p0b1a5aTags : Nat → List DagSignals := fun _ => []
def p0b1a5aCheck := dagCheckNode p0b1a5aMask p0b1a5aGoal none (dagKnownCloses p0b1a5aGoal p0b1a5aCuts) 0 p0b1a5aStates p0b1a5aMoves p0b1a5aLinks p0b1a5aSample p0b1a5aTags
def p0b1a5aRootAt (token : Nat) : Bool :=
  let s := rootState p0b1a5aStock 4 token
  !dagAllowedRoot p0b1a5aWitnesses s.2.1 || dagLocal p0b1a5aMask p0b1a5aGoal none (dagKnownCloses p0b1a5aGoal p0b1a5aCuts) s ||
  dagRef 0 p0b1a5aStates p0b1a5aMoves p0b1a5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a5aRootAll_0 : treeBlock 0 16 p0b1a5aRootAt = true := by decide +kernel
theorem p0b1a5aRootAll : treeBlock 0 16 p0b1a5aRootAt = true := p0b1a5aRootAll_0
theorem p0b1a5aNodeAll : treeBlock 0 0 p0b1a5aCheck = true := rfl
theorem p0b1a5aRoots : dagCheckRoots p0b1a5aMask p0b1a5aGoal none (dagKnownCloses p0b1a5aGoal p0b1a5aCuts) p0b1a5aWitnesses (dagRef 0 p0b1a5aStates p0b1a5aMoves p0b1a5aLinks 0) p0b1a5aStock 4 = true := p0b1a5aRootAll
theorem p0b1a5aKnown : Known p0b1a5aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1a2a5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a5aLower : Lower p0b1a5aMask p0b1a5aStock p0b1a5aGoal 5 := by
  apply lowerDag _ _ _ _ p0b1a5aAutos _ _ _ p0b1a5aKnown _ p0b1a5aRoots p0b1a5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0b1a5aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p1a5aMask : Word := 0x333333330000000033333333
abbrev p1a5aGoal : Word := targetWord &&& p1a5aMask
def p1a5aStock := projectDAGStock p1a5aMask sBase [0, 2, 3, 4, 6]
def p1a5aFact : Bound := (p1a5aMask,p1a5aStock,6,p1a5aGoal)
def p1a5aWitnesses := unpackWitnesses p1a5aStock [6668, 268809, 530949, 798728, 1083909]
def p1a5aCuts : List Bound := [p0b1a5aFact]
def p1a5aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p1a5aData : Forest := fun _ => (0,0)
def p1a5aStates := dagTrace p1a5aMask p1a5aStock 5 p1a5aData
def p1a5aMoveCert : List (DagMoveRecord 256) := []
def p1a5aMoves := dagMoves p1a5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a5aAutos : DagMovesOK p1a5aMask p1a5aGoal 256 p1a5aMoves := dagMovesOfCheck (by decide +kernel)
def p1a5aSample : DagSample := (0,0)
def p1a5aTags : Nat → List DagSignals := fun _ => []
def p1a5aCheck := dagCheckNode p1a5aMask p1a5aGoal none (dagKnownCloses p1a5aGoal p1a5aCuts) 0 p1a5aStates p1a5aMoves p1a5aLinks p1a5aSample p1a5aTags
def p1a5aRootAt (token : Nat) : Bool :=
  let s := rootState p1a5aStock 5 token
  !dagAllowedRoot p1a5aWitnesses s.2.1 || dagLocal p1a5aMask p1a5aGoal none (dagKnownCloses p1a5aGoal p1a5aCuts) s ||
  dagRef 0 p1a5aStates p1a5aMoves p1a5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a5aRootAll_0 : treeBlock 0 32 p1a5aRootAt = true := by decide +kernel
theorem p1a5aRootAll : treeBlock 0 32 p1a5aRootAt = true := p1a5aRootAll_0
theorem p1a5aNodeAll : treeBlock 0 0 p1a5aCheck = true := rfl
theorem p1a5aRoots : dagCheckRoots p1a5aMask p1a5aGoal none (dagKnownCloses p1a5aGoal p1a5aCuts) p1a5aWitnesses (dagRef 0 p1a5aStates p1a5aMoves p1a5aLinks 0) p1a5aStock 5 = true := p1a5aRootAll
theorem p1a5aKnown : Known p1a5aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1a5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a5aLower : Lower p1a5aMask p1a5aStock p1a5aGoal 6 := by
  apply lowerDag _ _ _ _ p1a5aAutos _ _ _ p1a5aKnown _ p1a5aRoots p1a5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p1a5aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p1a2aMask : Word := 0x3030303030303030303030303030303
abbrev p1a2aGoal : Word := targetWord &&& p1a2aMask
def p1a2aStock := projectDAGStock p1a2aMask sBase [0, 3, 4, 5, 6]
def p1a2aFact : Bound := (p1a2aMask,p1a2aStock,5,p1a2aGoal)
def p1a2aWitnesses := unpackWitnesses p1a2aStock [274448, 536584, 811024, 1085448]
def p1a2aCuts : List Bound := [p0a1a2aFact]
def p1a2aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p1a2aData : Forest := fun _ => (0,0)
def p1a2aStates := dagTrace p1a2aMask p1a2aStock 4 p1a2aData
def p1a2aMoveCert : List (DagMoveRecord 256) := []
def p1a2aMoves := dagMoves p1a2aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2aAutos : DagMovesOK p1a2aMask p1a2aGoal 256 p1a2aMoves := dagMovesOfCheck (by decide +kernel)
def p1a2aSample : DagSample := (0,0)
def p1a2aTags : Nat → List DagSignals := fun _ => []
def p1a2aCheck := dagCheckNode p1a2aMask p1a2aGoal none (dagKnownCloses p1a2aGoal p1a2aCuts) 0 p1a2aStates p1a2aMoves p1a2aLinks p1a2aSample p1a2aTags
def p1a2aRootAt (token : Nat) : Bool :=
  let s := rootState p1a2aStock 4 token
  !dagAllowedRoot p1a2aWitnesses s.2.1 || dagLocal p1a2aMask p1a2aGoal none (dagKnownCloses p1a2aGoal p1a2aCuts) s ||
  dagRef 0 p1a2aStates p1a2aMoves p1a2aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2aRootAll_0 : treeBlock 0 32 p1a2aRootAt = true := by decide +kernel
theorem p1a2aRootAll : treeBlock 0 32 p1a2aRootAt = true := p1a2aRootAll_0
theorem p1a2aNodeAll : treeBlock 0 0 p1a2aCheck = true := rfl
theorem p1a2aRoots : dagCheckRoots p1a2aMask p1a2aGoal none (dagKnownCloses p1a2aGoal p1a2aCuts) p1a2aWitnesses (dagRef 0 p1a2aStates p1a2aMoves p1a2aLinks 0) p1a2aStock 4 = true := p1a2aRootAll
theorem p1a2aKnown : Known p1a2aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a2aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2aLower : Lower p1a2aMask p1a2aStock p1a2aGoal 5 := by
  apply lowerDag _ _ _ _ p1a2aAutos _ _ _ p1a2aKnown _ p1a2aRoots p1a2aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p1a2aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0b3aMask : Word := 0xaa00aa00aa00aa00aa00aa00aa00aa
abbrev p0b3aGoal : Word := targetWord &&& p0b3aMask
def p0b3aStock := projectDAGStock p0b3aMask sBase [1, 2, 4, 5, 6]
def p0b3aFact : Bound := (p0b3aMask,p0b3aStock,6,p0b3aGoal)
def p0b3aWitnesses := unpackWitnesses p0b3aStock [17953, 281121, 549409, 804355, 1083909]
def p0b3aCuts : List Bound := [p0b1a3aFact]
def p0b3aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0b3aData : Forest := fun _ => (0,0)
def p0b3aStates := dagTrace p0b3aMask p0b3aStock 5 p0b3aData
def p0b3aMoveCert : List (DagMoveRecord 256) := []
def p0b3aMoves := dagMoves p0b3aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b3aAutos : DagMovesOK p0b3aMask p0b3aGoal 256 p0b3aMoves := dagMovesOfCheck (by decide +kernel)
def p0b3aSample : DagSample := (0,0)
def p0b3aTags : Nat → List DagSignals := fun _ => []
def p0b3aCheck := dagCheckNode p0b3aMask p0b3aGoal none (dagKnownCloses p0b3aGoal p0b3aCuts) 0 p0b3aStates p0b3aMoves p0b3aLinks p0b3aSample p0b3aTags
def p0b3aRootAt (token : Nat) : Bool :=
  let s := rootState p0b3aStock 5 token
  !dagAllowedRoot p0b3aWitnesses s.2.1 || dagLocal p0b3aMask p0b3aGoal none (dagKnownCloses p0b3aGoal p0b3aCuts) s ||
  dagRef 0 p0b3aStates p0b3aMoves p0b3aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b3aRootAll_0 : treeBlock 0 32 p0b3aRootAt = true := by decide +kernel
theorem p0b3aRootAll : treeBlock 0 32 p0b3aRootAt = true := p0b3aRootAll_0
theorem p0b3aNodeAll : treeBlock 0 0 p0b3aCheck = true := rfl
theorem p0b3aRoots : dagCheckRoots p0b3aMask p0b3aGoal none (dagKnownCloses p0b3aGoal p0b3aCuts) p0b3aWitnesses (dagRef 0 p0b3aStates p0b3aMoves p0b3aLinks 0) p0b3aStock 5 = true := p0b3aRootAll
theorem p0b3aKnown : Known p0b3aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1a3aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b3aLower : Lower p0b3aMask p0b3aStock p0b3aGoal 6 := by
  apply lowerDag _ _ _ _ p0b3aAutos _ _ _ p0b3aKnown _ p0b3aRoots p0b3aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0b3aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p2b3aMask : Word := 0xf000f000f000f000f000f000f000f0
abbrev p2b3aGoal : Word := targetWord &&& p2b3aMask
def p2b3aStock := projectDAGStock p2b3aMask sBase [0, 1, 4, 5, 6]
def p2b3aFact : Bound := (p2b3aMask,p2b3aStock,6,p2b3aGoal)
def p2b3aWitnesses := unpackWitnesses p2b3aStock [18980, 281636, 550948, 805381, 1083909]
def p2b3aCuts : List Bound := [p0a2b3aFact]
def p2b3aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p2b3aData : Forest := fun _ => (0,0)
def p2b3aStates := dagTrace p2b3aMask p2b3aStock 5 p2b3aData
def p2b3aMoveCert : List (DagMoveRecord 256) := []
def p2b3aMoves := dagMoves p2b3aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b3aAutos : DagMovesOK p2b3aMask p2b3aGoal 256 p2b3aMoves := dagMovesOfCheck (by decide +kernel)
def p2b3aSample : DagSample := (0,0)
def p2b3aTags : Nat → List DagSignals := fun _ => []
def p2b3aCheck := dagCheckNode p2b3aMask p2b3aGoal none (dagKnownCloses p2b3aGoal p2b3aCuts) 0 p2b3aStates p2b3aMoves p2b3aLinks p2b3aSample p2b3aTags
def p2b3aRootAt (token : Nat) : Bool :=
  let s := rootState p2b3aStock 5 token
  !dagAllowedRoot p2b3aWitnesses s.2.1 || dagLocal p2b3aMask p2b3aGoal none (dagKnownCloses p2b3aGoal p2b3aCuts) s ||
  dagRef 0 p2b3aStates p2b3aMoves p2b3aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b3aRootAll_0 : treeBlock 0 32 p2b3aRootAt = true := by decide +kernel
theorem p2b3aRootAll : treeBlock 0 32 p2b3aRootAt = true := p2b3aRootAll_0
theorem p2b3aNodeAll : treeBlock 0 0 p2b3aCheck = true := rfl
theorem p2b3aRoots : dagCheckRoots p2b3aMask p2b3aGoal none (dagKnownCloses p2b3aGoal p2b3aCuts) p2b3aWitnesses (dagRef 0 p2b3aStates p2b3aMoves p2b3aLinks 0) p2b3aStock 5 = true := p2b3aRootAll
theorem p2b3aKnown : Known p2b3aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2b3aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b3aLower : Lower p2b3aMask p2b3aStock p2b3aGoal 6 := by
  apply lowerDag _ _ _ _ p2b3aAutos _ _ _ p2b3aKnown _ p2b3aRoots p2b3aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p2b3aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p2b6aMask : Word := 0xf0f0f0f0f0f0f0f0
abbrev p2b6aGoal : Word := targetWord &&& p2b6aMask
def p2b6aStock := projectDAGStock p2b6aMask sBase [0, 1, 3, 4, 5]
def p2b6aFact : Bound := (p2b6aMask,p2b6aStock,5,p2b6aGoal)
def p2b6aWitnesses := unpackWitnesses p2b6aStock [6668, 281636, 530949, 800780, 1067525]
def p2b6aCuts : List Bound := [p0a2b6aFact]
def p2b6aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p2b6aData : Forest := fun _ => (0,0)
def p2b6aStates := dagTrace p2b6aMask p2b6aStock 4 p2b6aData
def p2b6aMoveCert : List (DagMoveRecord 256) := []
def p2b6aMoves := dagMoves p2b6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b6aAutos : DagMovesOK p2b6aMask p2b6aGoal 256 p2b6aMoves := dagMovesOfCheck (by decide +kernel)
def p2b6aSample : DagSample := (0,0)
def p2b6aTags : Nat → List DagSignals := fun _ => []
def p2b6aCheck := dagCheckNode p2b6aMask p2b6aGoal none (dagKnownCloses p2b6aGoal p2b6aCuts) 0 p2b6aStates p2b6aMoves p2b6aLinks p2b6aSample p2b6aTags
def p2b6aRootAt (token : Nat) : Bool :=
  let s := rootState p2b6aStock 4 token
  !dagAllowedRoot p2b6aWitnesses s.2.1 || dagLocal p2b6aMask p2b6aGoal none (dagKnownCloses p2b6aGoal p2b6aCuts) s ||
  dagRef 0 p2b6aStates p2b6aMoves p2b6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b6aRootAll_0 : treeBlock 0 32 p2b6aRootAt = true := by decide +kernel
theorem p2b6aRootAll : treeBlock 0 32 p2b6aRootAt = true := p2b6aRootAll_0
theorem p2b6aNodeAll : treeBlock 0 0 p2b6aCheck = true := rfl
theorem p2b6aRoots : dagCheckRoots p2b6aMask p2b6aGoal none (dagKnownCloses p2b6aGoal p2b6aCuts) p2b6aWitnesses (dagRef 0 p2b6aStates p2b6aMoves p2b6aLinks 0) p2b6aStock 4 = true := p2b6aRootAll
theorem p2b6aKnown : Known p2b6aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2b6aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b6aLower : Lower p2b6aMask p2b6aStock p2b6aGoal 5 := by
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

def prootMask : Word := 0xffffffffffffffffffffffffffffffff
abbrev prootGoal : Word := targetWord &&& prootMask
def prootStock := projectDAGStock prootMask sBase [0, 1, 2, 3, 4, 5, 6]
def prootFact : Bound := (prootMask,prootStock,11,prootGoal)
def prootWitnesses := unpackWitnesses prootStock [6668, 279584, 530953, 793093, 1060872, 1328130, 1608197]
def prootCuts : List Bound := [p4aFact, p0aFact, p5aFact, p3aFact, p1bFact, p2bFact, p1b5aFact, p0a2aFact, p1aFact, p6aFact, p2aFact, p1a3aFact, p0bFact, p1a2bFact, p1a5aFact, p1a2aFact, p0b3aFact, p2b3aFact, p0b6aFact, p2b6aFact]
def prootLinks : DagLinks := dagLookupLinks 0x23a11c18d8c6863411a08d046823411a08d046823411a08d046823411828b1454628313189844862050d3859424a121090840c202101080838c1c20e1070830c146083031810c08204101180840420030008003fc5fc2fd17e83f41fa0fb27d0be45f02f807b8bcd1dacea3739b985ca2e50720b901c62e217103845be4da56c135c5a86ce667033819c0ce067033819c0ce067033819c0cd166833419a0cd065932498e4c526192fd1786bc05d12e81704b805c02e016e2b705a92d416a0b235812bc55e0ae15522a09488a224eaa5252268e34072000fa67d03d91ec0ee87613a11d00e807133719b80dc06c23601a88d045ae28c91347ea34b14d886036c1290888314036001 0x140340a0014500ca278c993e0349d3264f8cd270c993664c9a3264c0d2270c51360289e31b4c8cfa7406d386289a0144d98a268651329349849a41b131fd28102c4c806264aa5025c0812cc58966203fa562540812a0409401a498d524cca9229409249a442562492691a6348c01a48b13a2529d0e94c904a147990a380850c9588d31a4580d2152b1186348b19a42313228081066548132a401921fc691129347e1aa4424da1d2690c636821a54280d9f4ca90804c7c32441c941fd89b04c3d817a2c03d11fd886fcc3f7d61cbe30e1d129cb4c4c7a3302cb131ec06cb0c4c783302bb131dcca8aa940791aa3d5571e52b2d8941504a03c4945de4a09e9404e7a226b0e1ad89cec04e6a4a03a8151d0068e755c7232b388d59b5ec8e0c4c6f626370169b5e92aa95a6a4a7360d59aeab8d4c4e587ad2bbd61a409cd004a5b9282624b19eab8c8f4a55627331959946acc925a637a22a31694d8b0c4c42614a13025017cc84bc042527ad2e8169700acb7250517a725a4b16a4a2b3250587a2abbd115589eacc4b55621aa30fd4d87aa4c395161c251881406949e3484e92824b0e11d2589d2504861c26c9413189c92c3846496252501364a090c384c92825bd112989c93250487a222a4b11d8708c92c4792822a4b11a4a08a92c3c92d9dc964de4a066c5b3262c97313c9189c3ac381949608995440c408804e4301b21006cda4a05ac4f236270e30e0612581e62041027a000dcfc0367d55d3daae1e4944ee4a07495b2b4ac98253c992823c9401b4960b9880e46ac70354379289b4940bd89e34c38164961ad574d2ab8672513292818bd6cadeb260f4f2f7a212a50854c401c3142eaae96d570b24b65725a2a92b94c958a24a24f250267ad12a56850c404925123928113d3c85e9640f451f7a20f31384cc403b2511c9280dbd3c69e882492c0d3100cc944624a02ef4f167a20aa53c51286269421249606188046ab8212510f92807253c35258186200b92885494025e9e10f44074a783250c152840892c03310010d2c046280007f 13 4 13 8 0 5
def prootData : Forest := fun i => decodeNode 8 21 0x3289e19a4798da2006d1062887314430ca219269069347f0203a3101b8080d00346832a3324d18989cc29426132130810984c68c06345f19a2f810175268aa9365449a2a18d95006ca804c5392828b0f545e8aa0f4450621a830fd41872a0c385001b1f5570e92b275251399281c8138d40a85e0342faae161958b06ac58c4c2b626150168a1e924e35627aae1331389809c4a04a25aae1199588c6ac4725a227a2113108892844494022321110108880b442056219281049447e4a03ef451f7a20fb12c7d8863ec3f1f61e8fb0e47d8703e34a1f1a40fc9406e4a02f250147a20a3138524a026f4413928074940352581a04e0c01b06006c3009e160370b00d85d5742aab8152510a92805256c286ac143540a92884c94026aba1155c0892884494021eb610f4f087a20455741eab80f25b0792d03c95c1e4ac0f2510792803bd681d2b40f25106928033d3c19e960cf45067a20331381a4a20b250057a782bd10164a209250047a7823d101129e08943044a10224b012ab8072510292801253c09258046200292880c94005e9e02f44014a780a50c052840292c01310008d2c046280207f00 i
def prootStates := dagTrace prootMask prootStock 10 prootData
def prootMoveCert : List (DagMoveRecord 256) := []
def prootMoves := dagMoves prootMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootAutos : DagMovesOK prootMask prootGoal 256 prootMoves := dagMovesOfCheck (by decide +kernel)
def prootSample : DagSample := (0x40222183c4838060780c660b1480c4e121805069161142c342199c161f20980124905924862b141b05860090c8582a098c48860149242a55038341048140e01c1a0309882490894480502191842230586c180d058ac506022118241a,41)
def prootTags := dagTraceTags prootMask 41 (dagTagBases prootStock 0x7ebb1d1e1aa6d3f850986850293321728bc97a1cad3c206224b78626031d681b70b8678 0x200a410160a8701a44088084029020110cb69381e1fb0156604938e6513152803f0b86e8 41) 10 prootData
def prootCheck := dagCheckNode prootMask prootGoal none (dagKnownCloses prootGoal prootCuts) 161 prootStates prootMoves prootLinks prootSample prootTags
def prootRootAt (token : Nat) : Bool :=
  let s := rootState prootStock 10 token
  !dagAllowedRoot prootWitnesses s.2.1 || dagLocal prootMask prootGoal none (dagKnownCloses prootGoal prootCuts) s ||
  dagRef 161 prootStates prootMoves prootLinks 0 token s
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
theorem prootNodeAll_160 : treeBlock 160 1 prootCheck = true := by decide +kernel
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
theorem prootNodeAll_m2_0 : treeBlock 0 64 prootCheck = true := @treeBlock_merge 0 32 32 prootCheck prootNodeAll_m1_0 prootNodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_64 : treeBlock 64 64 prootCheck = true := @treeBlock_merge 64 32 32 prootCheck prootNodeAll_m1_64 prootNodeAll_m1_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m2_128 : treeBlock 128 33 prootCheck = true := @treeBlock_merge 128 32 1 prootCheck prootNodeAll_m1_128 prootNodeAll_160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m3_0 : treeBlock 0 128 prootCheck = true := @treeBlock_merge 0 64 64 prootCheck prootNodeAll_m2_0 prootNodeAll_m2_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m4_0 : treeBlock 0 161 prootCheck = true := @treeBlock_merge 0 128 33 prootCheck prootNodeAll_m3_0 prootNodeAll_m2_128
theorem prootNodeAll : treeBlock 0 161 prootCheck = true := prootNodeAll_m4_0
theorem prootRoots : dagCheckRoots prootMask prootGoal none (dagKnownCloses prootGoal prootCuts) prootWitnesses (dagRef 161 prootStates prootMoves prootLinks 0) prootStock 10 = true := prootRootAll
theorem prootKnown : Known prootCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p2b6aLower) p0b6aLower) p2b3aLower) p0b3aLower) p1a2aLower) p1a5aLower) p1a2bLower) p0bLower) p1a3aLower) p2aLower) p6aLower) p1aLower) p0a2aLower) p1b5aLower) p2bLower) p1bLower) p3aLower) p5aLower) p0aLower) p4aLower)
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

open PEqualNP.CircuitLowerBounds

def exampleCircuit : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [7, 4]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [9, 8]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [11, 8]⟩, ⟨.or, [3, 5]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [15, 6]⟩, ⟨.and, [14, 16]⟩], 17⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exactLower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938462891525520174430068736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let raw : List (BitVec 128) := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000]
  let target : BitVec 128 := 0xffffffffffffffe0ffffececff00a000
  have lower : Lower (fullMask 128) (raw.map BitVec.toNat) target.toNat 11 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) prootLower
  exact hcsLower (n := 7) raw target 11 _ (by decide +kernel) (by decide +kernel) lower t h

end PEqualNP.Outside.V_meta_112230__k11

open PEqualNP.Outside.V_meta_112230__k11 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_112230__k11 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938462891525520174430068736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282366920938462891525520174430068736 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨⟨exampleCircuit, by simp [exampleCircuit, PEqualNP.MetaComplexity.FanInTwo],
    by decide +kernel, by decide +kernel⟩, exactLower⟩
