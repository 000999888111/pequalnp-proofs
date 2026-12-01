import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.V_meta_123720__k9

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
def targetWord : Word := 0xb394a4

def p17_5Mask : Word := 0x500005
abbrev p17_5Goal : Word := targetWord &&& p17_5Mask
def p17_5Stock := projectDAGStock p17_5Mask sBase [0, 4, 5, 7]
def p17_5Fact : Bound := (p17_5Mask,p17_5Stock,3,p17_5Goal)
def p17_5Witnesses := unpackWitnesses p17_5Stock []
def p17_5Cuts : List Bound := []
def p17_5Links : DagLinks := dagLookupLinks 0x20820804 0x74a4b05 6 3 4 3 0 4
def p17_5Data : Forest := fun i => decodeNode 1 5 0xa498a i
def p17_5States := dagTrace p17_5Mask p17_5Stock 2 p17_5Data
def p17_5MoveCert : List (DagMoveRecord 256) := []
def p17_5Moves := dagMoves p17_5MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p17_5Autos : DagMovesOK p17_5Mask p17_5Goal 256 p17_5Moves := dagMovesOfCheck (by decide +kernel)
def p17_5Sample : DagSample := (0xb0500002,2)
def p17_5Tags := dagTraceTags p17_5Mask 2 (dagTagBases p17_5Stock 0x69 0x99 2) 2 p17_5Data
def p17_5Check := dagCheckNode p17_5Mask p17_5Goal none (dagKnownCloses p17_5Goal p17_5Cuts) 4 p17_5States p17_5Moves p17_5Links p17_5Sample p17_5Tags
def p17_5RootAt (token : Nat) : Bool :=
  let s := rootState p17_5Stock 2 token
  !dagAllowedRoot p17_5Witnesses s.2.1 || dagLocal p17_5Mask p17_5Goal none (dagKnownCloses p17_5Goal p17_5Cuts) s ||
  dagRef 4 p17_5States p17_5Moves p17_5Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p17_5RootAll_0 : treeBlock 0 16 p17_5RootAt = true := by decide +kernel
theorem p17_5RootAll : treeBlock 0 16 p17_5RootAt = true := p17_5RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p17_5NodeAll_0 : treeBlock 0 4 p17_5Check = true := by decide +kernel
theorem p17_5NodeAll : treeBlock 0 4 p17_5Check = true := p17_5NodeAll_0
theorem p17_5Roots : dagCheckRoots p17_5Mask p17_5Goal none (dagKnownCloses p17_5Goal p17_5Cuts) p17_5Witnesses (dagRef 4 p17_5States p17_5Moves p17_5Links 0) p17_5Stock 2 = true := p17_5RootAll
theorem p17_5Known : Known p17_5Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p17_5Lower : Lower p17_5Mask p17_5Stock p17_5Goal 3 := by
  apply lowerDag _ _ _ _ p17_5Autos _ _ _ p17_5Known _ p17_5Roots p17_5NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p25_5Mask : Word := 0x528005
abbrev p25_5Goal : Word := targetWord &&& p25_5Mask
def p25_5Stock := projectDAGStock p25_5Mask sBase [0, 3, 4, 5, 7]
def p25_5Fact : Bound := (p25_5Mask,p25_5Stock,4,p25_5Goal)
def p25_5Witnesses := unpackWitnesses p25_5Stock []
def p25_5Cuts : List Bound := [p17_5Fact]
def p25_5Links : DagLinks := dagLookupLinks 0x882 0x1a8d 4 2 5 2 0 3
def p25_5Data : Forest := fun i => decodeNode 1 6 0xa9a i
def p25_5States := dagTrace p25_5Mask p25_5Stock 3 p25_5Data
def p25_5MoveCert : List (DagMoveRecord 256) := []
def p25_5Moves := dagMoves p25_5MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_5Autos : DagMovesOK p25_5Mask p25_5Goal 256 p25_5Moves := dagMovesOfCheck (by decide +kernel)
def p25_5Sample : DagSample := (0xb0082c1400008000f,4)
def p25_5Tags := dagTraceTags p25_5Mask 4 (dagTagBases p25_5Stock 0xa541a 0xc3c03 4) 3 p25_5Data
def p25_5Check := dagCheckNode p25_5Mask p25_5Goal none (dagKnownCloses p25_5Goal p25_5Cuts) 2 p25_5States p25_5Moves p25_5Links p25_5Sample p25_5Tags
def p25_5RootAt (token : Nat) : Bool :=
  let s := rootState p25_5Stock 3 token
  !dagAllowedRoot p25_5Witnesses s.2.1 || dagLocal p25_5Mask p25_5Goal none (dagKnownCloses p25_5Goal p25_5Cuts) s ||
  dagRef 2 p25_5States p25_5Moves p25_5Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_5RootAll_0 : treeBlock 0 32 p25_5RootAt = true := by decide +kernel
theorem p25_5RootAll : treeBlock 0 32 p25_5RootAt = true := p25_5RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_5NodeAll_0 : treeBlock 0 2 p25_5Check = true := by decide +kernel
theorem p25_5NodeAll : treeBlock 0 2 p25_5Check = true := p25_5NodeAll_0
theorem p25_5Roots : dagCheckRoots p25_5Mask p25_5Goal none (dagKnownCloses p25_5Goal p25_5Cuts) p25_5Witnesses (dagRef 2 p25_5States p25_5Moves p25_5Links 0) p25_5Stock 3 = true := p25_5RootAll
theorem p25_5Known : Known p25_5Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p17_5Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_5Lower : Lower p25_5Mask p25_5Stock p25_5Goal 4 := by
  apply lowerDag _ _ _ _ p25_5Autos _ _ _ p25_5Known _ p25_5Roots p25_5NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p25_5Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p17_6Mask : Word := 0x600006
abbrev p17_6Goal : Word := targetWord &&& p17_6Mask
def p17_6Stock := projectDAGStock p17_6Mask sBase [0, 4, 6, 7]
def p17_6Fact : Bound := (p17_6Mask,p17_6Stock,3,p17_6Goal)
def p17_6Witnesses := unpackWitnesses p17_6Stock []
def p17_6Cuts : List Bound := []
def p17_6Links : DagLinks := dagLookupLinks 0x20820804 0x74a4b05 6 3 4 3 0 4
def p17_6Data : Forest := fun i => decodeNode 1 5 0xa498a i
def p17_6States := dagTrace p17_6Mask p17_6Stock 2 p17_6Data
def p17_6MoveCert : List (DagMoveRecord 256) := []
def p17_6Moves := dagMoves p17_6MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p17_6Autos : DagMovesOK p17_6Mask p17_6Goal 256 p17_6Moves := dagMovesOfCheck (by decide +kernel)
def p17_6Sample : DagSample := (0xb0540202,2)
def p17_6Tags := dagTraceTags p17_6Mask 2 (dagTagBases p17_6Stock 0x69 0x99 2) 2 p17_6Data
def p17_6Check := dagCheckNode p17_6Mask p17_6Goal none (dagKnownCloses p17_6Goal p17_6Cuts) 4 p17_6States p17_6Moves p17_6Links p17_6Sample p17_6Tags
def p17_6RootAt (token : Nat) : Bool :=
  let s := rootState p17_6Stock 2 token
  !dagAllowedRoot p17_6Witnesses s.2.1 || dagLocal p17_6Mask p17_6Goal none (dagKnownCloses p17_6Goal p17_6Cuts) s ||
  dagRef 4 p17_6States p17_6Moves p17_6Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p17_6RootAll_0 : treeBlock 0 16 p17_6RootAt = true := by decide +kernel
theorem p17_6RootAll : treeBlock 0 16 p17_6RootAt = true := p17_6RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p17_6NodeAll_0 : treeBlock 0 4 p17_6Check = true := by decide +kernel
theorem p17_6NodeAll : treeBlock 0 4 p17_6Check = true := p17_6NodeAll_0
theorem p17_6Roots : dagCheckRoots p17_6Mask p17_6Goal none (dagKnownCloses p17_6Goal p17_6Cuts) p17_6Witnesses (dagRef 4 p17_6States p17_6Moves p17_6Links 0) p17_6Stock 2 = true := p17_6RootAll
theorem p17_6Known : Known p17_6Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p17_6Lower : Lower p17_6Mask p17_6Stock p17_6Goal 3 := by
  apply lowerDag _ _ _ _ p17_6Autos _ _ _ p17_6Known _ p17_6Roots p17_6NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p17_7Mask : Word := 0x700007
abbrev p17_7Goal : Word := targetWord &&& p17_7Mask
def p17_7Stock := projectDAGStock p17_7Mask sBase [0, 4, 5, 6, 7]
def p17_7Fact : Bound := (p17_7Mask,p17_7Stock,4,p17_7Goal)
def p17_7Witnesses := unpackWitnesses p17_7Stock []
def p17_7Cuts : List Bound := [p17_5Fact, p17_6Fact]
def p17_7Links : DagLinks := dagLookupLinks 0xccc3 0x14d911 4 2 5 2 0 3
def p17_7Data : Forest := fun i => decodeNode 1 6 0x26922 i
def p17_7States := dagTrace p17_7Mask p17_7Stock 3 p17_7Data
def p17_7MoveCert : List (DagMoveRecord 256) := []
def p17_7Moves := dagMoves p17_7MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p17_7Autos : DagMovesOK p17_7Mask p17_7Goal 256 p17_7Moves := dagMovesOfCheck (by decide +kernel)
def p17_7Sample : DagSample := (0x502c02000082c14,4)
def p17_7Tags := dagTraceTags p17_7Mask 4 (dagTagBases p17_7Stock 0x60996 0x50a5a 4) 3 p17_7Data
def p17_7Check := dagCheckNode p17_7Mask p17_7Goal none (dagKnownCloses p17_7Goal p17_7Cuts) 3 p17_7States p17_7Moves p17_7Links p17_7Sample p17_7Tags
def p17_7RootAt (token : Nat) : Bool :=
  let s := rootState p17_7Stock 3 token
  !dagAllowedRoot p17_7Witnesses s.2.1 || dagLocal p17_7Mask p17_7Goal none (dagKnownCloses p17_7Goal p17_7Cuts) s ||
  dagRef 3 p17_7States p17_7Moves p17_7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p17_7RootAll_0 : treeBlock 0 32 p17_7RootAt = true := by decide +kernel
theorem p17_7RootAll : treeBlock 0 32 p17_7RootAt = true := p17_7RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p17_7NodeAll_0 : treeBlock 0 3 p17_7Check = true := by decide +kernel
theorem p17_7NodeAll : treeBlock 0 3 p17_7Check = true := p17_7NodeAll_0
theorem p17_7Roots : dagCheckRoots p17_7Mask p17_7Goal none (dagKnownCloses p17_7Goal p17_7Cuts) p17_7Witnesses (dagRef 3 p17_7States p17_7Moves p17_7Links 0) p17_7Stock 3 = true := p17_7RootAll
theorem p17_7Known : Known p17_7Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p17_6Lower) p17_5Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p17_7Lower : Lower p17_7Mask p17_7Stock p17_7Goal 4 := by
  apply lowerDag _ _ _ _ p17_7Autos _ _ _ p17_7Known _ p17_7Roots p17_7NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p17_7Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p25_6Mask : Word := 0x630006
abbrev p25_6Goal : Word := targetWord &&& p25_6Mask
def p25_6Stock := projectDAGStock p25_6Mask sBase [0, 3, 4, 6, 7]
def p25_6Fact : Bound := (p25_6Mask,p25_6Stock,4,p25_6Goal)
def p25_6Witnesses := unpackWitnesses p25_6Stock []
def p25_6Cuts : List Bound := [p17_6Fact]
def p25_6Links : DagLinks := dagLookupLinks 0x882 0x1a8d 4 2 5 2 0 3
def p25_6Data : Forest := fun i => decodeNode 1 6 0xa9a i
def p25_6States := dagTrace p25_6Mask p25_6Stock 3 p25_6Data
def p25_6MoveCert : List (DagMoveRecord 256) := []
def p25_6Moves := dagMoves p25_6MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_6Autos : DagMovesOK p25_6Mask p25_6Goal 256 p25_6Moves := dagMovesOfCheck (by decide +kernel)
def p25_6Sample : DagSample := (0xb0082c15008080210,4)
def p25_6Tags := dagTraceTags p25_6Mask 4 (dagTagBases p25_6Stock 0xa541a 0xc3c03 4) 3 p25_6Data
def p25_6Check := dagCheckNode p25_6Mask p25_6Goal none (dagKnownCloses p25_6Goal p25_6Cuts) 2 p25_6States p25_6Moves p25_6Links p25_6Sample p25_6Tags
def p25_6RootAt (token : Nat) : Bool :=
  let s := rootState p25_6Stock 3 token
  !dagAllowedRoot p25_6Witnesses s.2.1 || dagLocal p25_6Mask p25_6Goal none (dagKnownCloses p25_6Goal p25_6Cuts) s ||
  dagRef 2 p25_6States p25_6Moves p25_6Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_6RootAll_0 : treeBlock 0 32 p25_6RootAt = true := by decide +kernel
theorem p25_6RootAll : treeBlock 0 32 p25_6RootAt = true := p25_6RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_6NodeAll_0 : treeBlock 0 2 p25_6Check = true := by decide +kernel
theorem p25_6NodeAll : treeBlock 0 2 p25_6Check = true := p25_6NodeAll_0
theorem p25_6Roots : dagCheckRoots p25_6Mask p25_6Goal none (dagKnownCloses p25_6Goal p25_6Cuts) p25_6Witnesses (dagRef 2 p25_6States p25_6Moves p25_6Links 0) p25_6Stock 3 = true := p25_6RootAll
theorem p25_6Known : Known p25_6Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p17_6Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_6Lower : Lower p25_6Mask p25_6Stock p25_6Goal 4 := by
  apply lowerDag _ _ _ _ p25_6Autos _ _ _ p25_6Known _ p25_6Roots p25_6NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p25_6Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p25_7Mask : Word := 0x738007
abbrev p25_7Goal : Word := targetWord &&& p25_7Mask
def p25_7Stock := projectDAGStock p25_7Mask sBase [0, 3, 4, 5, 6, 7]
def p25_7Fact : Bound := (p25_7Mask,p25_7Stock,5,p25_7Goal)
def p25_7Witnesses := unpackWitnesses p25_7Stock []
def p25_7Cuts : List Bound := [p25_5Fact, p17_7Fact, p25_6Fact]
def p25_7Links : DagLinks := dagLookupLinks 0xcc61 0xb1a41e025 4 2 10 2 0 3
def p25_7Data : Forest := fun i => decodeNode 1 11 0x18d41e84a i
def p25_7States := dagTrace p25_7Mask p25_7Stock 4 p25_7Data
def p25_7MoveCert : List (DagMoveRecord 256) := []
def p25_7Moves := dagMoves p25_7MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_7Autos : DagMovesOK p25_7Mask p25_7Goal 256 p25_7Moves := dagMovesOfCheck (by decide +kernel)
def p25_7Sample : DagSample := (0x2c140b00800020b044000f,5)
def p25_7Tags := dagTraceTags p25_7Mask 5 (dagTagBases p25_7Stock 0x1c08c06c 0x3402e805 5) 4 p25_7Data
def p25_7Check := dagCheckNode p25_7Mask p25_7Goal none (dagKnownCloses p25_7Goal p25_7Cuts) 3 p25_7States p25_7Moves p25_7Links p25_7Sample p25_7Tags
def p25_7RootAt (token : Nat) : Bool :=
  let s := rootState p25_7Stock 4 token
  !dagAllowedRoot p25_7Witnesses s.2.1 || dagLocal p25_7Mask p25_7Goal none (dagKnownCloses p25_7Goal p25_7Cuts) s ||
  dagRef 3 p25_7States p25_7Moves p25_7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_7RootAll_0 : treeBlock 0 64 p25_7RootAt = true := by decide +kernel
theorem p25_7RootAll : treeBlock 0 64 p25_7RootAt = true := p25_7RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_7NodeAll_0 : treeBlock 0 3 p25_7Check = true := by decide +kernel
theorem p25_7NodeAll : treeBlock 0 3 p25_7Check = true := p25_7NodeAll_0
theorem p25_7Roots : dagCheckRoots p25_7Mask p25_7Goal none (dagKnownCloses p25_7Goal p25_7Cuts) p25_7Witnesses (dagRef 3 p25_7States p25_7Moves p25_7Links 0) p25_7Stock 4 = true := p25_7RootAll
theorem p25_7Known : Known p25_7Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p25_6Lower) p17_7Lower) p25_5Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_7Lower : Lower p25_7Mask p25_7Stock p25_7Goal 5 := by
  apply lowerDag _ _ _ _ p25_7Autos _ _ _ p25_7Known _ p25_7Roots p25_7NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p25_7Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel

def p19_5Mask : Word := 0x5000a5
abbrev p19_5Goal : Word := targetWord &&& p19_5Mask
def p19_5Stock := projectDAGStock p19_5Mask sBase [0, 1, 4, 5, 7]
def p19_5Fact : Bound := (p19_5Mask,p19_5Stock,4,p19_5Goal)
def p19_5Witnesses := unpackWitnesses p19_5Stock []
def p19_5Cuts : List Bound := [p17_5Fact]
def p19_5Links : DagLinks := dagLookupLinks 0x882 0x1a8d 4 2 5 2 0 3
def p19_5Data : Forest := fun i => decodeNode 1 6 0xa9a i
def p19_5States := dagTrace p19_5Mask p19_5Stock 3 p19_5Data
def p19_5MoveCert : List (DagMoveRecord 256) := []
def p19_5Moves := dagMoves p19_5MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_5Autos : DagMovesOK p19_5Mask p19_5Goal 256 p19_5Moves := dagMovesOfCheck (by decide +kernel)
def p19_5Sample : DagSample := (0xb0082c14000080005,4)
def p19_5Tags := dagTraceTags p19_5Mask 4 (dagTagBases p19_5Stock 0xa541a 0xc3c03 4) 3 p19_5Data
def p19_5Check := dagCheckNode p19_5Mask p19_5Goal none (dagKnownCloses p19_5Goal p19_5Cuts) 2 p19_5States p19_5Moves p19_5Links p19_5Sample p19_5Tags
def p19_5RootAt (token : Nat) : Bool :=
  let s := rootState p19_5Stock 3 token
  !dagAllowedRoot p19_5Witnesses s.2.1 || dagLocal p19_5Mask p19_5Goal none (dagKnownCloses p19_5Goal p19_5Cuts) s ||
  dagRef 2 p19_5States p19_5Moves p19_5Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_5RootAll_0 : treeBlock 0 32 p19_5RootAt = true := by decide +kernel
theorem p19_5RootAll : treeBlock 0 32 p19_5RootAt = true := p19_5RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_5NodeAll_0 : treeBlock 0 2 p19_5Check = true := by decide +kernel
theorem p19_5NodeAll : treeBlock 0 2 p19_5Check = true := p19_5NodeAll_0
theorem p19_5Roots : dagCheckRoots p19_5Mask p19_5Goal none (dagKnownCloses p19_5Goal p19_5Cuts) p19_5Witnesses (dagRef 2 p19_5States p19_5Moves p19_5Links 0) p19_5Stock 3 = true := p19_5RootAll
theorem p19_5Known : Known p19_5Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p17_5Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_5Lower : Lower p19_5Mask p19_5Stock p19_5Goal 4 := by
  apply lowerDag _ _ _ _ p19_5Autos _ _ _ p19_5Known _ p19_5Roots p19_5NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p19_5Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p18_6Mask : Word := 0x6000c0
abbrev p18_6Goal : Word := targetWord &&& p18_6Mask
def p18_6Stock := projectDAGStock p18_6Mask sBase [1, 4, 6, 7]
def p18_6Fact : Bound := (p18_6Mask,p18_6Stock,3,p18_6Goal)
def p18_6Witnesses := unpackWitnesses p18_6Stock []
def p18_6Cuts : List Bound := []
def p18_6Links : DagLinks := dagLookupLinks 0x20820804 0x74a4b05 6 3 4 3 0 4
def p18_6Data : Forest := fun i => decodeNode 1 5 0xa498a i
def p18_6States := dagTrace p18_6Mask p18_6Stock 2 p18_6Data
def p18_6MoveCert : List (DagMoveRecord 256) := []
def p18_6Moves := dagMoves p18_6MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p18_6Autos : DagMovesOK p18_6Mask p18_6Goal 256 p18_6Moves := dagMovesOfCheck (by decide +kernel)
def p18_6Sample : DagSample := (0xb0540c07,2)
def p18_6Tags := dagTraceTags p18_6Mask 2 (dagTagBases p18_6Stock 0x69 0x99 2) 2 p18_6Data
def p18_6Check := dagCheckNode p18_6Mask p18_6Goal none (dagKnownCloses p18_6Goal p18_6Cuts) 4 p18_6States p18_6Moves p18_6Links p18_6Sample p18_6Tags
def p18_6RootAt (token : Nat) : Bool :=
  let s := rootState p18_6Stock 2 token
  !dagAllowedRoot p18_6Witnesses s.2.1 || dagLocal p18_6Mask p18_6Goal none (dagKnownCloses p18_6Goal p18_6Cuts) s ||
  dagRef 4 p18_6States p18_6Moves p18_6Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p18_6RootAll_0 : treeBlock 0 16 p18_6RootAt = true := by decide +kernel
theorem p18_6RootAll : treeBlock 0 16 p18_6RootAt = true := p18_6RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p18_6NodeAll_0 : treeBlock 0 4 p18_6Check = true := by decide +kernel
theorem p18_6NodeAll : treeBlock 0 4 p18_6Check = true := p18_6NodeAll_0
theorem p18_6Roots : dagCheckRoots p18_6Mask p18_6Goal none (dagKnownCloses p18_6Goal p18_6Cuts) p18_6Witnesses (dagRef 4 p18_6States p18_6Moves p18_6Links 0) p18_6Stock 2 = true := p18_6RootAll
theorem p18_6Known : Known p18_6Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p18_6Lower : Lower p18_6Mask p18_6Stock p18_6Goal 3 := by
  apply lowerDag _ _ _ _ p18_6Autos _ _ _ p18_6Known _ p18_6Roots p18_6NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p19_6Mask : Word := 0x6000c6
abbrev p19_6Goal : Word := targetWord &&& p19_6Mask
def p19_6Stock := projectDAGStock p19_6Mask sBase [0, 1, 4, 6, 7]
def p19_6Fact : Bound := (p19_6Mask,p19_6Stock,4,p19_6Goal)
def p19_6Witnesses := unpackWitnesses p19_6Stock []
def p19_6Cuts : List Bound := [p17_6Fact, p18_6Fact]
def p19_6Links : DagLinks := dagLookupLinks 0xccc3 0x171a0c 4 2 5 2 0 3
def p19_6Data : Forest := fun i => decodeNode 1 6 0x38a18 i
def p19_6States := dagTrace p19_6Mask p19_6Stock 3 p19_6Data
def p19_6MoveCert : List (DagMoveRecord 256) := []
def p19_6Moves := dagMoves p19_6MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_6Autos : DagMovesOK p19_6Mask p19_6Goal 256 p19_6Moves := dagMovesOfCheck (by decide +kernel)
def p19_6Sample : DagSample := (0xb0540202008542c02,4)
def p19_6Tags := dagTraceTags p19_6Mask 4 (dagTagBases p19_6Stock 0x5aa05 0x96906 4) 3 p19_6Data
def p19_6Check := dagCheckNode p19_6Mask p19_6Goal none (dagKnownCloses p19_6Goal p19_6Cuts) 3 p19_6States p19_6Moves p19_6Links p19_6Sample p19_6Tags
def p19_6RootAt (token : Nat) : Bool :=
  let s := rootState p19_6Stock 3 token
  !dagAllowedRoot p19_6Witnesses s.2.1 || dagLocal p19_6Mask p19_6Goal none (dagKnownCloses p19_6Goal p19_6Cuts) s ||
  dagRef 3 p19_6States p19_6Moves p19_6Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_6RootAll_0 : treeBlock 0 32 p19_6RootAt = true := by decide +kernel
theorem p19_6RootAll : treeBlock 0 32 p19_6RootAt = true := p19_6RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_6NodeAll_0 : treeBlock 0 3 p19_6Check = true := by decide +kernel
theorem p19_6NodeAll : treeBlock 0 3 p19_6Check = true := p19_6NodeAll_0
theorem p19_6Roots : dagCheckRoots p19_6Mask p19_6Goal none (dagKnownCloses p19_6Goal p19_6Cuts) p19_6Witnesses (dagRef 3 p19_6States p19_6Moves p19_6Links 0) p19_6Stock 3 = true := p19_6RootAll
theorem p19_6Known : Known p19_6Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p18_6Lower) p17_6Lower)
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
    rcases h with rfl | rfl <;> decide +kernel

def p18_7Mask : Word := 0x7000e0
abbrev p18_7Goal : Word := targetWord &&& p18_7Mask
def p18_7Stock := projectDAGStock p18_7Mask sBase [1, 4, 5, 6, 7]
def p18_7Fact : Bound := (p18_7Mask,p18_7Stock,4,p18_7Goal)
def p18_7Witnesses := unpackWitnesses p18_7Stock []
def p18_7Cuts : List Bound := [p18_6Fact]
def p18_7Links : DagLinks := dagLookupLinks 0x882 0x1d19 4 2 5 2 0 3
def p18_7Data : Forest := fun i => decodeNode 1 6 0xd32 i
def p18_7States := dagTrace p18_7Mask p18_7Stock 3 p18_7Data
def p18_7MoveCert : List (DagMoveRecord 256) := []
def p18_7Moves := dagMoves p18_7MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p18_7Autos : DagMovesOK p18_7Mask p18_7Goal 256 p18_7Moves := dagMovesOfCheck (by decide +kernel)
def p18_7Sample : DagSample := (0x301c0c150b01c0c05,4)
def p18_7Tags := dagTraceTags p18_7Mask 4 (dagTagBases p18_7Stock 0xa414b 0x2d02d 4) 3 p18_7Data
def p18_7Check := dagCheckNode p18_7Mask p18_7Goal none (dagKnownCloses p18_7Goal p18_7Cuts) 2 p18_7States p18_7Moves p18_7Links p18_7Sample p18_7Tags
def p18_7RootAt (token : Nat) : Bool :=
  let s := rootState p18_7Stock 3 token
  !dagAllowedRoot p18_7Witnesses s.2.1 || dagLocal p18_7Mask p18_7Goal none (dagKnownCloses p18_7Goal p18_7Cuts) s ||
  dagRef 2 p18_7States p18_7Moves p18_7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p18_7RootAll_0 : treeBlock 0 32 p18_7RootAt = true := by decide +kernel
theorem p18_7RootAll : treeBlock 0 32 p18_7RootAt = true := p18_7RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p18_7NodeAll_0 : treeBlock 0 2 p18_7Check = true := by decide +kernel
theorem p18_7NodeAll : treeBlock 0 2 p18_7Check = true := p18_7NodeAll_0
theorem p18_7Roots : dagCheckRoots p18_7Mask p18_7Goal none (dagKnownCloses p18_7Goal p18_7Cuts) p18_7Witnesses (dagRef 2 p18_7States p18_7Moves p18_7Links 0) p18_7Stock 3 = true := p18_7RootAll
theorem p18_7Known : Known p18_7Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p18_6Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p18_7Lower : Lower p18_7Mask p18_7Stock p18_7Goal 4 := by
  apply lowerDag _ _ _ _ p18_7Autos _ _ _ p18_7Known _ p18_7Roots p18_7NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p18_7Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p19_7Mask : Word := 0x7000e7
abbrev p19_7Goal : Word := targetWord &&& p19_7Mask
def p19_7Stock := projectDAGStock p19_7Mask sBase [0, 1, 4, 5, 6, 7]
def p19_7Fact : Bound := (p19_7Mask,p19_7Stock,6,p19_7Goal)
def p19_7Witnesses := unpackWitnesses p19_7Stock []
def p19_7Cuts : List Bound := [p19_5Fact, p19_6Fact, p17_7Fact, p18_7Fact, p17_5Fact, p18_6Fact]
def p19_7Links : DagLinks := dagLookupLinks 0x760ec1d83b0760ec1d83b0760ec1d83b0703dc3b0750ea0d41a0730e60cc190710e20c03802f0de0bc1706e05c0b81702e05a1b03602c050498518e20be3706c8d902e254490d2022144088100810 0x6eca36051981cd71a698d33c69901cc58e60c730c51781cbd8edc022d025631caf2054cd2906940289c1a4c0a2563920348c1444c721c5103347c143cc75d054e0286d8eb40a99038c6285c142cc755054a31d4d8e240a91650831c3c1f9c0f8d07a603b2c1b940d8906a40331c178c0b8505a202b0c0f84078103a001b 11 5 11 6 0 6
def p19_7Data : Forest := fun i => decodeNode 6 17 0x6516028b31a578d2ac69481c998e4b8a2163ae808680928c713c808334401a200a1006878283d8e1c0d0e050731c371418cd0c050631d2c15160a0b63a502a280e158a08050431d1c150ec746638302a199408c70107e003e001e800ec006e0036001a800cc005e002e0016800ac003e001e000e8006c0 i
def p19_7States := dagTrace p19_7Mask p19_7Stock 5 p19_7Data
def p19_7MoveCert : List (DagMoveRecord 256) := []
def p19_7Moves := dagMoves p19_7MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_7Autos : DagMovesOK p19_7Mask p19_7Goal 256 p19_7Moves := dagMovesOfCheck (by decide +kernel)
def p19_7Sample : DagSample := (0x150300802050301c02150b0500c15008082c02000140014000082c15030142c07,15)
def p19_7Tags := dagTraceTags p19_7Mask 15 (dagTagBases p19_7Stock 0x1464c50424651c50c11a0c8 0x122bd828070091548154b8 15) 5 p19_7Data
def p19_7Check := dagCheckNode p19_7Mask p19_7Goal none (dagKnownCloses p19_7Goal p19_7Cuts) 56 p19_7States p19_7Moves p19_7Links p19_7Sample p19_7Tags
def p19_7RootAt (token : Nat) : Bool :=
  let s := rootState p19_7Stock 5 token
  !dagAllowedRoot p19_7Witnesses s.2.1 || dagLocal p19_7Mask p19_7Goal none (dagKnownCloses p19_7Goal p19_7Cuts) s ||
  dagRef 56 p19_7States p19_7Moves p19_7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_7RootAll_0 : treeBlock 0 64 p19_7RootAt = true := by decide +kernel
theorem p19_7RootAll : treeBlock 0 64 p19_7RootAt = true := p19_7RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_7NodeAll_0 : treeBlock 0 16 p19_7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_7NodeAll_16 : treeBlock 16 16 p19_7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_7NodeAll_32 : treeBlock 32 16 p19_7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_7NodeAll_48 : treeBlock 48 8 p19_7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_7NodeAll_m1_0 : treeBlock 0 32 p19_7Check = true := @treeBlock_merge 0 16 16 p19_7Check p19_7NodeAll_0 p19_7NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_7NodeAll_m1_32 : treeBlock 32 24 p19_7Check = true := @treeBlock_merge 32 16 8 p19_7Check p19_7NodeAll_32 p19_7NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_7NodeAll_m2_0 : treeBlock 0 56 p19_7Check = true := @treeBlock_merge 0 32 24 p19_7Check p19_7NodeAll_m1_0 p19_7NodeAll_m1_32
theorem p19_7NodeAll : treeBlock 0 56 p19_7Check = true := p19_7NodeAll_m2_0
theorem p19_7Roots : dagCheckRoots p19_7Mask p19_7Goal none (dagKnownCloses p19_7Goal p19_7Cuts) p19_7Witnesses (dagRef 56 p19_7States p19_7Moves p19_7Links 0) p19_7Stock 5 = true := p19_7RootAll
theorem p19_7Known : Known p19_7Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p18_6Lower) p17_5Lower) p18_7Lower) p17_7Lower) p19_6Lower) p19_5Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_7Lower : Lower p19_7Mask p19_7Stock p19_7Goal 6 := by
  apply lowerDag _ _ _ _ p19_7Autos _ _ _ p19_7Known _ p19_7Roots p19_7NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p19_7Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p27_6Mask : Word := 0x6300c6
abbrev p27_6Goal : Word := targetWord &&& p27_6Mask
def p27_6Stock := projectDAGStock p27_6Mask sBase [0, 1, 3, 4, 6, 7]
def p27_6Fact : Bound := (p27_6Mask,p27_6Stock,5,p27_6Goal)
def p27_6Witnesses := unpackWitnesses p27_6Stock []
def p27_6Cuts : List Bound := [p19_6Fact, p25_6Fact]
def p27_6Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p27_6Data : Forest := fun _ => (0,0)
def p27_6States := dagTrace p27_6Mask p27_6Stock 4 p27_6Data
def p27_6MoveCert : List (DagMoveRecord 256) := []
def p27_6Moves := dagMoves p27_6MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_6Autos : DagMovesOK p27_6Mask p27_6Goal 256 p27_6Moves := dagMovesOfCheck (by decide +kernel)
def p27_6Sample : DagSample := (0,0)
def p27_6Tags : Nat → List DagSignals := fun _ => []
def p27_6Check := dagCheckNode p27_6Mask p27_6Goal none (dagKnownCloses p27_6Goal p27_6Cuts) 0 p27_6States p27_6Moves p27_6Links p27_6Sample p27_6Tags
def p27_6RootAt (token : Nat) : Bool :=
  let s := rootState p27_6Stock 4 token
  !dagAllowedRoot p27_6Witnesses s.2.1 || dagLocal p27_6Mask p27_6Goal none (dagKnownCloses p27_6Goal p27_6Cuts) s ||
  dagRef 0 p27_6States p27_6Moves p27_6Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_6RootAll_0 : treeBlock 0 64 p27_6RootAt = true := by decide +kernel
theorem p27_6RootAll : treeBlock 0 64 p27_6RootAt = true := p27_6RootAll_0
theorem p27_6NodeAll : treeBlock 0 0 p27_6Check = true := rfl
theorem p27_6Roots : dagCheckRoots p27_6Mask p27_6Goal none (dagKnownCloses p27_6Goal p27_6Cuts) p27_6Witnesses (dagRef 0 p27_6States p27_6Moves p27_6Links 0) p27_6Stock 4 = true := p27_6RootAll
theorem p27_6Known : Known p27_6Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p25_6Lower) p19_6Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_6Lower : Lower p27_6Mask p27_6Stock p27_6Goal 5 := by
  apply lowerDag _ _ _ _ p27_6Autos _ _ _ p27_6Known _ p27_6Roots p27_6NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p27_6Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p26_6Mask : Word := 0x6300c0
abbrev p26_6Goal : Word := targetWord &&& p26_6Mask
def p26_6Stock := projectDAGStock p26_6Mask sBase [1, 3, 4, 6, 7]
def p26_6Fact : Bound := (p26_6Mask,p26_6Stock,4,p26_6Goal)
def p26_6Witnesses := unpackWitnesses p26_6Stock []
def p26_6Cuts : List Bound := [p18_6Fact]
def p26_6Links : DagLinks := dagLookupLinks 0x882 0x1a8d 4 2 5 2 0 3
def p26_6Data : Forest := fun i => decodeNode 1 6 0xa9a i
def p26_6States := dagTrace p26_6Mask p26_6Stock 3 p26_6Data
def p26_6MoveCert : List (DagMoveRecord 256) := []
def p26_6Moves := dagMoves p26_6MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_6Autos : DagMovesOK p26_6Mask p26_6Goal 256 p26_6Moves := dagMovesOfCheck (by decide +kernel)
def p26_6Sample : DagSample := (0xb01c2c150301c0c10,4)
def p26_6Tags := dagTraceTags p26_6Mask 4 (dagTagBases p26_6Stock 0xa541a 0xc3c03 4) 3 p26_6Data
def p26_6Check := dagCheckNode p26_6Mask p26_6Goal none (dagKnownCloses p26_6Goal p26_6Cuts) 2 p26_6States p26_6Moves p26_6Links p26_6Sample p26_6Tags
def p26_6RootAt (token : Nat) : Bool :=
  let s := rootState p26_6Stock 3 token
  !dagAllowedRoot p26_6Witnesses s.2.1 || dagLocal p26_6Mask p26_6Goal none (dagKnownCloses p26_6Goal p26_6Cuts) s ||
  dagRef 2 p26_6States p26_6Moves p26_6Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_6RootAll_0 : treeBlock 0 32 p26_6RootAt = true := by decide +kernel
theorem p26_6RootAll : treeBlock 0 32 p26_6RootAt = true := p26_6RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_6NodeAll_0 : treeBlock 0 2 p26_6Check = true := by decide +kernel
theorem p26_6NodeAll : treeBlock 0 2 p26_6Check = true := p26_6NodeAll_0
theorem p26_6Roots : dagCheckRoots p26_6Mask p26_6Goal none (dagKnownCloses p26_6Goal p26_6Cuts) p26_6Witnesses (dagRef 2 p26_6States p26_6Moves p26_6Links 0) p26_6Stock 3 = true := p26_6RootAll
theorem p26_6Known : Known p26_6Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p18_6Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_6Lower : Lower p26_6Mask p26_6Stock p26_6Goal 4 := by
  apply lowerDag _ _ _ _ p26_6Autos _ _ _ p26_6Known _ p26_6Roots p26_6NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p26_6Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p27_7Mask : Word := 0x7380e7
abbrev p27_7Goal : Word := targetWord &&& p27_7Mask
def p27_7Stock := projectDAGStock p27_7Mask sBase [0, 1, 3, 4, 5, 6, 7]
def p27_7Fact : Bound := (p27_7Mask,p27_7Stock,7,p27_7Goal)
def p27_7Witnesses := unpackWitnesses p27_7Stock []
def p27_7Cuts : List Bound := [p25_7Fact, p19_7Fact, p27_6Fact, p25_5Fact, p17_7Fact, p26_6Fact, p18_7Fact, p19_5Fact, p25_6Fact]
def p27_7Links : DagLinks := dagLookupLinks 0x184308610c2184308610c2184308610c2184308610c037c6f0dc2b636c2c9590aa9542a0d31a4344688510a2140678cf09e138668cc1963286504918e518628c41845009f8b96702d4d73ac2544a09312514a088d102023c4744e096619419821004 0x4231c8463910ca22b12400108002114c92000e446208663304049f8044232882c510007203143f0107e638f8041f0083e01c7c038f98a1c98e3d32878050ec0a1d31a3963070c68dd8a1b314353345e650d24b1998f2e31c6403c9c04528043133458c60c18a1481a2f6295cc50b5881618ca8029560249002153142903450668980413b14260284a638900a11b142292c4263c80078fb141d0343cc50740d0e1941c62036c78698d0cb14183402e65058100ab191462926c5049880899b103341e06c380a468088c00816c64298a44b14086200e66c180d82b1004328060f6081ac082d8003b 11 4 12 7 0 5
def p27_7Data : Forest := fun i => decodeNode 6 18 0x324c5882f319bcca2d628b18a2a31c958a1e3286c0a1b028698d19630618d176285d8a163345a4b1431e5007943344d8a12629458a1162044c651012458a1003440cd0f628380a0e31c340a0d628324b0a31e28078a628218a070341d880563c118d0462810d0043281010046320d8a436280d88033360ccd030360c0a430110c0203632098a42628098802336080d8262004ca0107b001ac005b000ec0 i
def p27_7States := dagTrace p27_7Mask p27_7Stock 6 p27_7Data
def p27_7MoveCert : List (DagMoveRecord 256) := []
def p27_7Moves := dagMoves p27_7MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_7Autos : DagMovesOK p27_7Mask p27_7Goal 256 p27_7Moves := dagMovesOfCheck (by decide +kernel)
def p27_7Sample : DagSample := (0x5000070b0140215030502c150301c2c070b0082c1400014020203014021000008000f0b0440c10,18)
def p27_7Tags := dagTraceTags p27_7Mask 18 (dagTagBases p27_7Stock 0x10e4a14046a1a49c4000017632800248 0x97021a1c7008c25c0800000a08740dc 18) 6 p27_7Data
def p27_7Check := dagCheckNode p27_7Mask p27_7Goal none (dagKnownCloses p27_7Goal p27_7Cuts) 70 p27_7States p27_7Moves p27_7Links p27_7Sample p27_7Tags
def p27_7RootAt (token : Nat) : Bool :=
  let s := rootState p27_7Stock 6 token
  !dagAllowedRoot p27_7Witnesses s.2.1 || dagLocal p27_7Mask p27_7Goal none (dagKnownCloses p27_7Goal p27_7Cuts) s ||
  dagRef 70 p27_7States p27_7Moves p27_7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_7RootAll_0 : treeBlock 0 64 p27_7RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_7RootAll_64 : treeBlock 64 64 p27_7RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_7RootAll_m1_0 : treeBlock 0 128 p27_7RootAt = true := @treeBlock_merge 0 64 64 p27_7RootAt p27_7RootAll_0 p27_7RootAll_64
theorem p27_7RootAll : treeBlock 0 128 p27_7RootAt = true := p27_7RootAll_m1_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_7NodeAll_0 : treeBlock 0 16 p27_7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_7NodeAll_16 : treeBlock 16 16 p27_7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_7NodeAll_32 : treeBlock 32 16 p27_7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_7NodeAll_48 : treeBlock 48 16 p27_7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_7NodeAll_64 : treeBlock 64 6 p27_7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_7NodeAll_m1_0 : treeBlock 0 32 p27_7Check = true := @treeBlock_merge 0 16 16 p27_7Check p27_7NodeAll_0 p27_7NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_7NodeAll_m1_32 : treeBlock 32 32 p27_7Check = true := @treeBlock_merge 32 16 16 p27_7Check p27_7NodeAll_32 p27_7NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_7NodeAll_m2_0 : treeBlock 0 64 p27_7Check = true := @treeBlock_merge 0 32 32 p27_7Check p27_7NodeAll_m1_0 p27_7NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_7NodeAll_m3_0 : treeBlock 0 70 p27_7Check = true := @treeBlock_merge 0 64 6 p27_7Check p27_7NodeAll_m2_0 p27_7NodeAll_64
theorem p27_7NodeAll : treeBlock 0 70 p27_7Check = true := p27_7NodeAll_m3_0
theorem p27_7Roots : dagCheckRoots p27_7Mask p27_7Goal none (dagKnownCloses p27_7Goal p27_7Cuts) p27_7Witnesses (dagRef 70 p27_7States p27_7Moves p27_7Links 0) p27_7Stock 6 = true := p27_7RootAll
theorem p27_7Known : Known p27_7Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p25_6Lower) p19_5Lower) p18_7Lower) p26_6Lower) p17_7Lower) p25_5Lower) p27_6Lower) p19_7Lower) p25_7Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_7Lower : Lower p27_7Mask p27_7Stock p27_7Goal 7 := by
  apply lowerDag _ _ _ _ p27_7Autos _ _ _ p27_7Known _ p27_7Roots p27_7NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p27_7Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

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

def p24_12Mask : Word := 0xc60000
abbrev p24_12Goal : Word := targetWord &&& p24_12Mask
def p24_12Stock := projectDAGStock p24_12Mask sBase [3, 4, 7, 8]
def p24_12Fact : Bound := (p24_12Mask,p24_12Stock,3,p24_12Goal)
def p24_12Witnesses := unpackWitnesses p24_12Stock []
def p24_12Cuts : List Bound := []
def p24_12Links : DagLinks := dagLookupLinks 0x20820804 0x74a4b05 6 3 4 3 0 4
def p24_12Data : Forest := fun i => decodeNode 1 5 0xa498a i
def p24_12States := dagTrace p24_12Mask p24_12Stock 2 p24_12Data
def p24_12MoveCert : List (DagMoveRecord 256) := []
def p24_12Moves := dagMoves p24_12MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p24_12Autos : DagMovesOK p24_12Mask p24_12Goal 256 p24_12Moves := dagMovesOfCheck (by decide +kernel)
def p24_12Sample : DagSample := (0xb05c2411,2)
def p24_12Tags := dagTraceTags p24_12Mask 2 (dagTagBases p24_12Stock 0x99 0x69 2) 2 p24_12Data
def p24_12Check := dagCheckNode p24_12Mask p24_12Goal none (dagKnownCloses p24_12Goal p24_12Cuts) 4 p24_12States p24_12Moves p24_12Links p24_12Sample p24_12Tags
def p24_12RootAt (token : Nat) : Bool :=
  let s := rootState p24_12Stock 2 token
  !dagAllowedRoot p24_12Witnesses s.2.1 || dagLocal p24_12Mask p24_12Goal none (dagKnownCloses p24_12Goal p24_12Cuts) s ||
  dagRef 4 p24_12States p24_12Moves p24_12Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p24_12RootAll_0 : treeBlock 0 16 p24_12RootAt = true := by decide +kernel
theorem p24_12RootAll : treeBlock 0 16 p24_12RootAt = true := p24_12RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p24_12NodeAll_0 : treeBlock 0 4 p24_12Check = true := by decide +kernel
theorem p24_12NodeAll : treeBlock 0 4 p24_12Check = true := p24_12NodeAll_0
theorem p24_12Roots : dagCheckRoots p24_12Mask p24_12Goal none (dagKnownCloses p24_12Goal p24_12Cuts) p24_12Witnesses (dagRef 4 p24_12States p24_12Moves p24_12Links 0) p24_12Stock 2 = true := p24_12RootAll
theorem p24_12Known : Known p24_12Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p24_12Lower : Lower p24_12Mask p24_12Stock p24_12Goal 3 := by
  apply lowerDag _ _ _ _ p24_12Autos _ _ _ p24_12Known _ p24_12Roots p24_12NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p26_12Mask : Word := 0xc60180
abbrev p26_12Goal : Word := targetWord &&& p26_12Mask
def p26_12Stock := projectDAGStock p26_12Mask sBase [1, 3, 4, 7, 8]
def p26_12Fact : Bound := (p26_12Mask,p26_12Stock,4,p26_12Goal)
def p26_12Witnesses := unpackWitnesses p26_12Stock []
def p26_12Cuts : List Bound := [p18_12Fact, p24_12Fact]
def p26_12Links : DagLinks := dagLookupLinks 0xccc3 0x171a0c 4 2 5 2 0 3
def p26_12Data : Forest := fun i => decodeNode 1 6 0x38a18 i
def p26_12States := dagTrace p26_12Mask p26_12Stock 3 p26_12Data
def p26_12MoveCert : List (DagMoveRecord 256) := []
def p26_12Moves := dagMoves p26_12MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_12Autos : DagMovesOK p26_12Mask p26_12Goal 256 p26_12Moves := dagMovesOfCheck (by decide +kernel)
def p26_12Sample : DagSample := (0xb05c10070405c2c07,4)
def p26_12Tags := dagTraceTags p26_12Mask 4 (dagTagBases p26_12Stock 0xa5a05 0x69906 4) 3 p26_12Data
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
theorem p26_12Known : Known p26_12Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p24_12Lower) p18_12Lower)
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

def p24_13Mask : Word := 0xd68000
abbrev p24_13Goal : Word := targetWord &&& p24_13Mask
def p24_13Stock := projectDAGStock p24_13Mask sBase [3, 4, 5, 7, 8]
def p24_13Fact : Bound := (p24_13Mask,p24_13Stock,4,p24_13Goal)
def p24_13Witnesses := unpackWitnesses p24_13Stock []
def p24_13Cuts : List Bound := [p24_12Fact]
def p24_13Links : DagLinks := dagLookupLinks 0x882 0x1d19 4 2 5 2 0 3
def p24_13Data : Forest := fun i => decodeNode 1 6 0xd32 i
def p24_13States := dagTrace p24_13Mask p24_13Stock 3 p24_13Data
def p24_13MoveCert : List (DagMoveRecord 256) := []
def p24_13Moves := dagMoves p24_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p24_13Autos : DagMovesOK p24_13Mask p24_13Goal 256 p24_13Moves := dagMovesOfCheck (by decide +kernel)
def p24_13Sample : DagSample := (0x904424170b044240f,4)
def p24_13Tags := dagTraceTags p24_13Mask 4 (dagTagBases p24_13Stock 0x4a14b 0xd202d 4) 3 p24_13Data
def p24_13Check := dagCheckNode p24_13Mask p24_13Goal none (dagKnownCloses p24_13Goal p24_13Cuts) 2 p24_13States p24_13Moves p24_13Links p24_13Sample p24_13Tags
def p24_13RootAt (token : Nat) : Bool :=
  let s := rootState p24_13Stock 3 token
  !dagAllowedRoot p24_13Witnesses s.2.1 || dagLocal p24_13Mask p24_13Goal none (dagKnownCloses p24_13Goal p24_13Cuts) s ||
  dagRef 2 p24_13States p24_13Moves p24_13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p24_13RootAll_0 : treeBlock 0 32 p24_13RootAt = true := by decide +kernel
theorem p24_13RootAll : treeBlock 0 32 p24_13RootAt = true := p24_13RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p24_13NodeAll_0 : treeBlock 0 2 p24_13Check = true := by decide +kernel
theorem p24_13NodeAll : treeBlock 0 2 p24_13Check = true := p24_13NodeAll_0
theorem p24_13Roots : dagCheckRoots p24_13Mask p24_13Goal none (dagKnownCloses p24_13Goal p24_13Cuts) p24_13Witnesses (dagRef 2 p24_13States p24_13Moves p24_13Links 0) p24_13Stock 3 = true := p24_13RootAll
theorem p24_13Known : Known p24_13Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p24_12Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p24_13Lower : Lower p24_13Mask p24_13Stock p24_13Goal 4 := by
  apply lowerDag _ _ _ _ p24_13Autos _ _ _ p24_13Known _ p24_13Roots p24_13NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p24_13Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p26_13Mask : Word := 0xd681a0
abbrev p26_13Goal : Word := targetWord &&& p26_13Mask
def p26_13Stock := projectDAGStock p26_13Mask sBase [1, 3, 4, 5, 7, 8]
def p26_13Fact : Bound := (p26_13Mask,p26_13Stock,5,p26_13Goal)
def p26_13Witnesses := unpackWitnesses p26_13Stock []
def p26_13Cuts : List Bound := [p26_12Fact, p18_13Fact, p24_13Fact]
def p26_13Links : DagLinks := dagLookupLinks 0xcc61 0x9d4d34 4 2 6 2 0 3
def p26_13Data : Forest := fun i => decodeNode 1 7 0xecde8 i
def p26_13States := dagTrace p26_13Mask p26_13Stock 4 p26_13Data
def p26_13MoveCert : List (DagMoveRecord 256) := []
def p26_13Moves := dagMoves p26_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_13Autos : DagMovesOK p26_13Mask p26_13Goal 256 p26_13Moves := dagMovesOfCheck (by decide +kernel)
def p26_13Sample : DagSample := (0x2c170b01c10170b0501005,5)
def p26_13Tags := dagTraceTags p26_13Mask 5 (dagTagBases p26_13Stock 0x2881d809 0xba06805 5) 4 p26_13Data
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
theorem p26_13Known : Known p26_13Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p24_13Lower) p18_13Lower) p26_12Lower)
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

def p18_14Mask : Word := 0xe001c0
abbrev p18_14Goal : Word := targetWord &&& p18_14Mask
def p18_14Stock := projectDAGStock p18_14Mask sBase [1, 4, 6, 7, 8]
def p18_14Fact : Bound := (p18_14Mask,p18_14Stock,4,p18_14Goal)
def p18_14Witnesses := unpackWitnesses p18_14Stock []
def p18_14Cuts : List Bound := [p18_6Fact, p18_12Fact]
def p18_14Links : DagLinks := dagLookupLinks 0xccc3 0x2b689 4 2 4 2 0 3
def p18_14Data : Forest := fun i => decodeNode 1 5 0x5a92 i
def p18_14States := dagTrace p18_14Mask p18_14Stock 3 p18_14Data
def p18_14MoveCert : List (DagMoveRecord 256) := []
def p18_14Moves := dagMoves p18_14MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p18_14Autos : DagMovesOK p18_14Mask p18_14Goal 256 p18_14Moves := dagMovesOfCheck (by decide +kernel)
def p18_14Sample : DagSample := (0x30542c070301c2c15,4)
def p18_14Tags := dagTraceTags p18_14Mask 4 (dagTagBases p18_14Stock 0x6996 0x5a5a 4) 3 p18_14Data
def p18_14Check := dagCheckNode p18_14Mask p18_14Goal none (dagKnownCloses p18_14Goal p18_14Cuts) 3 p18_14States p18_14Moves p18_14Links p18_14Sample p18_14Tags
def p18_14RootAt (token : Nat) : Bool :=
  let s := rootState p18_14Stock 3 token
  !dagAllowedRoot p18_14Witnesses s.2.1 || dagLocal p18_14Mask p18_14Goal none (dagKnownCloses p18_14Goal p18_14Cuts) s ||
  dagRef 3 p18_14States p18_14Moves p18_14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p18_14RootAll_0 : treeBlock 0 32 p18_14RootAt = true := by decide +kernel
theorem p18_14RootAll : treeBlock 0 32 p18_14RootAt = true := p18_14RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p18_14NodeAll_0 : treeBlock 0 3 p18_14Check = true := by decide +kernel
theorem p18_14NodeAll : treeBlock 0 3 p18_14Check = true := p18_14NodeAll_0
theorem p18_14Roots : dagCheckRoots p18_14Mask p18_14Goal none (dagKnownCloses p18_14Goal p18_14Cuts) p18_14Witnesses (dagRef 3 p18_14States p18_14Moves p18_14Links 0) p18_14Stock 3 = true := p18_14RootAll
theorem p18_14Known : Known p18_14Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p18_12Lower) p18_6Lower)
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
    rcases h with rfl | rfl <;> decide +kernel

def p24_14Mask : Word := 0xe70000
abbrev p24_14Goal : Word := targetWord &&& p24_14Mask
def p24_14Stock := projectDAGStock p24_14Mask sBase [3, 4, 6, 7, 8]
def p24_14Fact : Bound := (p24_14Mask,p24_14Stock,4,p24_14Goal)
def p24_14Witnesses := unpackWitnesses p24_14Stock []
def p24_14Cuts : List Bound := [p24_12Fact]
def p24_14Links : DagLinks := dagLookupLinks 0x882 0x1d19 4 2 5 2 0 3
def p24_14Data : Forest := fun i => decodeNode 1 6 0xd32 i
def p24_14States := dagTrace p24_14Mask p24_14Stock 3 p24_14Data
def p24_14MoveCert : List (DagMoveRecord 256) := []
def p24_14Moves := dagMoves p24_14MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p24_14Autos : DagMovesOK p24_14Mask p24_14Goal 256 p24_14Moves := dagMovesOfCheck (by decide +kernel)
def p24_14Sample : DagSample := (0x904424170b0442410,4)
def p24_14Tags := dagTraceTags p24_14Mask 4 (dagTagBases p24_14Stock 0x4a14b 0xd202d 4) 3 p24_14Data
def p24_14Check := dagCheckNode p24_14Mask p24_14Goal none (dagKnownCloses p24_14Goal p24_14Cuts) 2 p24_14States p24_14Moves p24_14Links p24_14Sample p24_14Tags
def p24_14RootAt (token : Nat) : Bool :=
  let s := rootState p24_14Stock 3 token
  !dagAllowedRoot p24_14Witnesses s.2.1 || dagLocal p24_14Mask p24_14Goal none (dagKnownCloses p24_14Goal p24_14Cuts) s ||
  dagRef 2 p24_14States p24_14Moves p24_14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p24_14RootAll_0 : treeBlock 0 32 p24_14RootAt = true := by decide +kernel
theorem p24_14RootAll : treeBlock 0 32 p24_14RootAt = true := p24_14RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p24_14NodeAll_0 : treeBlock 0 2 p24_14Check = true := by decide +kernel
theorem p24_14NodeAll : treeBlock 0 2 p24_14Check = true := p24_14NodeAll_0
theorem p24_14Roots : dagCheckRoots p24_14Mask p24_14Goal none (dagKnownCloses p24_14Goal p24_14Cuts) p24_14Witnesses (dagRef 2 p24_14States p24_14Moves p24_14Links 0) p24_14Stock 3 = true := p24_14RootAll
theorem p24_14Known : Known p24_14Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p24_12Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p24_14Lower : Lower p24_14Mask p24_14Stock p24_14Goal 4 := by
  apply lowerDag _ _ _ _ p24_14Autos _ _ _ p24_14Known _ p24_14Roots p24_14NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p24_14Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p26_14Mask : Word := 0xe701c0
abbrev p26_14Goal : Word := targetWord &&& p26_14Mask
def p26_14Stock := projectDAGStock p26_14Mask sBase [1, 3, 4, 6, 7, 8]
def p26_14Fact : Bound := (p26_14Mask,p26_14Stock,6,p26_14Goal)
def p26_14Witnesses := unpackWitnesses p26_14Stock []
def p26_14Cuts : List Bound := [p26_6Fact, p26_12Fact, p18_14Fact, p24_14Fact, p18_6Fact, p24_12Fact]
def p26_14Links : DagLinks := dagLookupLinks 0xec1d83b0760ec1d83b0760ec1d83b0703dc3b0750ea0d41a0740661cc190710e20c03802f0de0b83702e05c0b81702e05c0b81686c0d0498518e20be3706c8d90301600c0170aa24c480d00010 0x6cca35051901cd31a678d32c518810c58e60c730c51781cbd8edc022d025631caf1a54d02908140289c1a4c0a2563920348c1444c721c6903287c1a3cca5d03ce01c6d94b40a1903cc3285d8e2d8a15050a31d4c1524c751638802a3c1f9c0f8d07a603b2c1b940d8906a40331c178c0b8505a202b0c0f84078103a001b 11 5 11 6 0 6
def p26_14Data : Forest := fun i => decodeNode 6 17 0x328b014598d2bc695628a58e498a2163ae8086c0924c711c6883404020200a1006878283d8e1c0d0e050731c371a18ca0c06863292c0f16070b6525028280f14ca086382e28101408c7430541b1d098e040a8207e003e001e800ec006e0036001a800cc005e002e0016800ac003e001e000e8006c0 i
def p26_14States := dagTrace p26_14Mask p26_14Stock 5 p26_14Data
def p26_14MoveCert : List (DagMoveRecord 256) := []
def p26_14Moves := dagMoves p26_14MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_14Autos : DagMovesOK p26_14Mask p26_14Goal 256 p26_14Moves := dagMovesOfCheck (by decide +kernel)
def p26_14Sample : DagSample := (0xc170901c10100904410170905c2c150401c2c07030400c150301c2c17090402c11,15)
def p26_14Tags := dagTraceTags p26_14Mask 15 (dagTagBases p26_14Stock 0x230228c922651c50c11a0c8 0x1f4101458070051550154b8 15) 5 p26_14Data
def p26_14Check := dagCheckNode p26_14Mask p26_14Goal none (dagKnownCloses p26_14Goal p26_14Cuts) 55 p26_14States p26_14Moves p26_14Links p26_14Sample p26_14Tags
def p26_14RootAt (token : Nat) : Bool :=
  let s := rootState p26_14Stock 5 token
  !dagAllowedRoot p26_14Witnesses s.2.1 || dagLocal p26_14Mask p26_14Goal none (dagKnownCloses p26_14Goal p26_14Cuts) s ||
  dagRef 55 p26_14States p26_14Moves p26_14Links 0 token s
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
theorem p26_14NodeAll_48 : treeBlock 48 7 p26_14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_14NodeAll_m1_0 : treeBlock 0 32 p26_14Check = true := @treeBlock_merge 0 16 16 p26_14Check p26_14NodeAll_0 p26_14NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_14NodeAll_m1_32 : treeBlock 32 23 p26_14Check = true := @treeBlock_merge 32 16 7 p26_14Check p26_14NodeAll_32 p26_14NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_14NodeAll_m2_0 : treeBlock 0 55 p26_14Check = true := @treeBlock_merge 0 32 23 p26_14Check p26_14NodeAll_m1_0 p26_14NodeAll_m1_32
theorem p26_14NodeAll : treeBlock 0 55 p26_14Check = true := p26_14NodeAll_m2_0
theorem p26_14Roots : dagCheckRoots p26_14Mask p26_14Goal none (dagKnownCloses p26_14Goal p26_14Cuts) p26_14Witnesses (dagRef 55 p26_14States p26_14Moves p26_14Links 0) p26_14Stock 5 = true := p26_14RootAll
theorem p26_14Known : Known p26_14Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p24_12Lower) p18_6Lower) p24_14Lower) p18_14Lower) p26_12Lower) p26_6Lower)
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

def p18_15Mask : Word := 0xf001e0
abbrev p18_15Goal : Word := targetWord &&& p18_15Mask
def p18_15Stock := projectDAGStock p18_15Mask sBase [1, 4, 5, 6, 7, 8]
def p18_15Fact : Bound := (p18_15Mask,p18_15Stock,5,p18_15Goal)
def p18_15Witnesses := unpackWitnesses p18_15Stock []
def p18_15Cuts : List Bound := [p18_7Fact, p18_14Fact, p18_13Fact]
def p18_15Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p18_15Data : Forest := fun _ => (0,0)
def p18_15States := dagTrace p18_15Mask p18_15Stock 4 p18_15Data
def p18_15MoveCert : List (DagMoveRecord 256) := []
def p18_15Moves := dagMoves p18_15MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p18_15Autos : DagMovesOK p18_15Mask p18_15Goal 256 p18_15Moves := dagMovesOfCheck (by decide +kernel)
def p18_15Sample : DagSample := (0,0)
def p18_15Tags : Nat → List DagSignals := fun _ => []
def p18_15Check := dagCheckNode p18_15Mask p18_15Goal none (dagKnownCloses p18_15Goal p18_15Cuts) 0 p18_15States p18_15Moves p18_15Links p18_15Sample p18_15Tags
def p18_15RootAt (token : Nat) : Bool :=
  let s := rootState p18_15Stock 4 token
  !dagAllowedRoot p18_15Witnesses s.2.1 || dagLocal p18_15Mask p18_15Goal none (dagKnownCloses p18_15Goal p18_15Cuts) s ||
  dagRef 0 p18_15States p18_15Moves p18_15Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p18_15RootAll_0 : treeBlock 0 64 p18_15RootAt = true := by decide +kernel
theorem p18_15RootAll : treeBlock 0 64 p18_15RootAt = true := p18_15RootAll_0
theorem p18_15NodeAll : treeBlock 0 0 p18_15Check = true := rfl
theorem p18_15Roots : dagCheckRoots p18_15Mask p18_15Goal none (dagKnownCloses p18_15Goal p18_15Cuts) p18_15Witnesses (dagRef 0 p18_15States p18_15Moves p18_15Links 0) p18_15Stock 4 = true := p18_15RootAll
theorem p18_15Known : Known p18_15Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p18_13Lower) p18_14Lower) p18_7Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p18_15Lower : Lower p18_15Mask p18_15Stock p18_15Goal 5 := by
  apply lowerDag _ _ _ _ p18_15Autos _ _ _ p18_15Known _ p18_15Roots p18_15NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p18_15Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel

def p26_15Mask : Word := 0xf781e0
abbrev p26_15Goal : Word := targetWord &&& p26_15Mask
def p26_15Stock := projectDAGStock p26_15Mask sBase [1, 3, 4, 5, 6, 7, 8]
def p26_15Fact : Bound := (p26_15Mask,p26_15Stock,7,p26_15Goal)
def p26_15Witnesses := unpackWitnesses p26_15Stock []
def p26_15Cuts : List Bound := [p26_13Fact, p26_14Fact, p26_12Fact, p24_13Fact, p18_15Fact, p18_7Fact, p26_6Fact, p18_13Fact]
def p26_15Links : DagLinks := dagLookupLinks 0x5c0b81702e05c0b81702e05c0b81702e05c0b81702e05b1b43646c8581b015c6b0d51a834c698530a614c298530a4348288cf2969286504828e318628c41845082013f17a4f41d1b826e2d49993125c69dd292413cc744e096620c1a821004 0x860210cc72198e3e01c8463904041f8083e01084020f98a2098e4131c80048fcc79f18a3d01a78010ecc71d194390286e638d4071c31a376246cc68d58a1998e3202868020ccca1880e323296263ac00217b14220345cc50940d108142c31c40050a58a168082c328526307c0715b152a6205264ca0c51380f260123c020958d1218e2331c45258858a901949f31d3c63874020e18e1c62036c80698c0cb14183342e650580d0ac96143352664a48c748815100281f8703a4b06b1b0c3351664a28c74498e080360e054180a02c960431c060ee081d8083a80073 11 4 12 7 0 5
def p26_15Data : Forest := fun i => decodeNode 6 18 0x31cc8042a31c80092031e7cc51f01a7c021f31c78ca1c028718d19624618d176285c04143284cca5131d440211628418a0f01030ca0b62a29880a32628c50a01e28048a63424c70931c224b0762a1cca4731d1cc7070081d8805640118c0462810cd04328100d0492c0ccd433250cc74302a0c0a03c380a4b0263608cd4232508c74231c080d8202a080a0292c04c701077001d80075001cc0 i
def p26_15States := dagTrace p26_15Mask p26_15Stock 6 p26_15Data
def p26_15MoveCert : List (DagMoveRecord 256) := []
def p26_15Moves := dagMoves p26_15MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_15Autos : DagMovesOK p26_15Mask p26_15Goal 256 p26_15Moves := dagMovesOfCheck (by decide +kernel)
def p26_15Sample : DagSample := (0x901c24150b0400c110401c2c07030542c170b0542c110904010170304010050905c240f0b0500c05,18)
def p26_15Tags := dagTraceTags p26_15Mask 18 (dagTagBases p26_15Stock 0x4489c4018aa00005d0e4a306923011 0x320dc25c084821000009702c02306871 18) 6 p26_15Data
def p26_15Check := dagCheckNode p26_15Mask p26_15Goal none (dagKnownCloses p26_15Goal p26_15Cuts) 68 p26_15States p26_15Moves p26_15Links p26_15Sample p26_15Tags
def p26_15RootAt (token : Nat) : Bool :=
  let s := rootState p26_15Stock 6 token
  !dagAllowedRoot p26_15Witnesses s.2.1 || dagLocal p26_15Mask p26_15Goal none (dagKnownCloses p26_15Goal p26_15Cuts) s ||
  dagRef 68 p26_15States p26_15Moves p26_15Links 0 token s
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
theorem p26_15NodeAll_64 : treeBlock 64 4 p26_15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_15NodeAll_m1_0 : treeBlock 0 32 p26_15Check = true := @treeBlock_merge 0 16 16 p26_15Check p26_15NodeAll_0 p26_15NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_15NodeAll_m1_32 : treeBlock 32 32 p26_15Check = true := @treeBlock_merge 32 16 16 p26_15Check p26_15NodeAll_32 p26_15NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_15NodeAll_m2_0 : treeBlock 0 64 p26_15Check = true := @treeBlock_merge 0 32 32 p26_15Check p26_15NodeAll_m1_0 p26_15NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_15NodeAll_m3_0 : treeBlock 0 68 p26_15Check = true := @treeBlock_merge 0 64 4 p26_15Check p26_15NodeAll_m2_0 p26_15NodeAll_64
theorem p26_15NodeAll : treeBlock 0 68 p26_15Check = true := p26_15NodeAll_m3_0
theorem p26_15Roots : dagCheckRoots p26_15Mask p26_15Goal none (dagKnownCloses p26_15Goal p26_15Cuts) p26_15Witnesses (dagRef 68 p26_15States p26_15Moves p26_15Links 0) p26_15Stock 6 = true := p26_15RootAll
theorem p26_15Known : Known p26_15Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p18_13Lower) p26_6Lower) p18_7Lower) p18_15Lower) p24_13Lower) p26_12Lower) p26_14Lower) p26_13Lower)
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

def p17_13Mask : Word := 0xd0000d
abbrev p17_13Goal : Word := targetWord &&& p17_13Mask
def p17_13Stock := projectDAGStock p17_13Mask sBase [0, 4, 5, 7, 8]
def p17_13Fact : Bound := (p17_13Mask,p17_13Stock,4,p17_13Goal)
def p17_13Witnesses := unpackWitnesses p17_13Stock []
def p17_13Cuts : List Bound := [p17_5Fact, p17_12Fact]
def p17_13Links : DagLinks := dagLookupLinks 0xccc3 0x2b689 4 2 4 2 0 3
def p17_13Data : Forest := fun i => decodeNode 1 5 0x5a92 i
def p17_13States := dagTrace p17_13Mask p17_13Stock 3 p17_13Data
def p17_13MoveCert : List (DagMoveRecord 256) := []
def p17_13Moves := dagMoves p17_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p17_13Autos : DagMovesOK p17_13Mask p17_13Goal 256 p17_13Moves := dagMovesOfCheck (by decide +kernel)
def p17_13Sample : DagSample := (0x502c02000082c14,4)
def p17_13Tags := dagTraceTags p17_13Mask 4 (dagTagBases p17_13Stock 0x6996 0x5a5a 4) 3 p17_13Data
def p17_13Check := dagCheckNode p17_13Mask p17_13Goal none (dagKnownCloses p17_13Goal p17_13Cuts) 3 p17_13States p17_13Moves p17_13Links p17_13Sample p17_13Tags
def p17_13RootAt (token : Nat) : Bool :=
  let s := rootState p17_13Stock 3 token
  !dagAllowedRoot p17_13Witnesses s.2.1 || dagLocal p17_13Mask p17_13Goal none (dagKnownCloses p17_13Goal p17_13Cuts) s ||
  dagRef 3 p17_13States p17_13Moves p17_13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p17_13RootAll_0 : treeBlock 0 32 p17_13RootAt = true := by decide +kernel
theorem p17_13RootAll : treeBlock 0 32 p17_13RootAt = true := p17_13RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p17_13NodeAll_0 : treeBlock 0 3 p17_13Check = true := by decide +kernel
theorem p17_13NodeAll : treeBlock 0 3 p17_13Check = true := p17_13NodeAll_0
theorem p17_13Roots : dagCheckRoots p17_13Mask p17_13Goal none (dagKnownCloses p17_13Goal p17_13Cuts) p17_13Witnesses (dagRef 3 p17_13States p17_13Moves p17_13Links 0) p17_13Stock 3 = true := p17_13RootAll
theorem p17_13Known : Known p17_13Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p17_12Lower) p17_5Lower)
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
    rcases h with rfl | rfl <;> decide +kernel

def p19_13Mask : Word := 0xd001ad
abbrev p19_13Goal : Word := targetWord &&& p19_13Mask
def p19_13Stock := projectDAGStock p19_13Mask sBase [0, 1, 4, 5, 7, 8]
def p19_13Fact : Bound := (p19_13Mask,p19_13Stock,6,p19_13Goal)
def p19_13Witnesses := unpackWitnesses p19_13Stock []
def p19_13Cuts : List Bound := [p19_5Fact, p19_12Fact, p17_13Fact, p18_13Fact, p17_5Fact, p18_12Fact]
def p19_13Links : DagLinks := dagLookupLinks 0xec1d83b0760ec1d83b0760ec1d83b0703dc3b0750ea0d41a0740661cc190710e20c03802f0de0b83702e05c0b81702e05c0b81686c0d0498518e20be3706c8d90301600c0170aa24c480d00010 0x6cca35051901cd31a678d32c518810c58e60c730c51781cbd8edc022d025631caf1a54d02908140289c1a4c0a2563920348c1444c721c6903287c1a3cca5d03ce01c6d94b40a1903cc3285d8e2d8a15050a31d4c1524c751638802a3c1f9c0f8d07a603b2c1b940d8906a40331c178c0b8505a202b0c0f84078103a001b 11 5 11 6 0 6
def p19_13Data : Forest := fun i => decodeNode 6 17 0x328b014598d2bc695628a58e498a2163ae8086c0924c711c6883404020200a1006878283d8e1c0d0e050731c371a18ca0c06863292c0f16070b6525028280f14ca086382e28101408c7430541b1d098e040a8207e003e001e800ec006e0036001a800cc005e002e0016800ac003e001e000e8006c0 i
def p19_13States := dagTrace p19_13Mask p19_13Stock 5 p19_13Data
def p19_13MoveCert : List (DagMoveRecord 256) := []
def p19_13Moves := dagMoves p19_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_13Autos : DagMovesOK p19_13Mask p19_13Goal 256 p19_13Moves := dagMovesOfCheck (by decide +kernel)
def p19_13Sample : DagSample := (0x170400806050401c06170405c2c14018082c02000140014000082c17040142c07,15)
def p19_13Tags := dagTraceTags p19_13Mask 15 (dagTagBases p19_13Stock 0x230228c922651c50c11a0c8 0x1f4101458070051550154b8 15) 5 p19_13Data
def p19_13Check := dagCheckNode p19_13Mask p19_13Goal none (dagKnownCloses p19_13Goal p19_13Cuts) 55 p19_13States p19_13Moves p19_13Links p19_13Sample p19_13Tags
def p19_13RootAt (token : Nat) : Bool :=
  let s := rootState p19_13Stock 5 token
  !dagAllowedRoot p19_13Witnesses s.2.1 || dagLocal p19_13Mask p19_13Goal none (dagKnownCloses p19_13Goal p19_13Cuts) s ||
  dagRef 55 p19_13States p19_13Moves p19_13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_13RootAll_0 : treeBlock 0 64 p19_13RootAt = true := by decide +kernel
theorem p19_13RootAll : treeBlock 0 64 p19_13RootAt = true := p19_13RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_13NodeAll_0 : treeBlock 0 16 p19_13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_13NodeAll_16 : treeBlock 16 16 p19_13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_13NodeAll_32 : treeBlock 32 16 p19_13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_13NodeAll_48 : treeBlock 48 7 p19_13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_13NodeAll_m1_0 : treeBlock 0 32 p19_13Check = true := @treeBlock_merge 0 16 16 p19_13Check p19_13NodeAll_0 p19_13NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_13NodeAll_m1_32 : treeBlock 32 23 p19_13Check = true := @treeBlock_merge 32 16 7 p19_13Check p19_13NodeAll_32 p19_13NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_13NodeAll_m2_0 : treeBlock 0 55 p19_13Check = true := @treeBlock_merge 0 32 23 p19_13Check p19_13NodeAll_m1_0 p19_13NodeAll_m1_32
theorem p19_13NodeAll : treeBlock 0 55 p19_13Check = true := p19_13NodeAll_m2_0
theorem p19_13Roots : dagCheckRoots p19_13Mask p19_13Goal none (dagKnownCloses p19_13Goal p19_13Cuts) p19_13Witnesses (dagRef 55 p19_13States p19_13Moves p19_13Links 0) p19_13Stock 5 = true := p19_13RootAll
theorem p19_13Known : Known p19_13Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p18_12Lower) p17_5Lower) p18_13Lower) p17_13Lower) p19_12Lower) p19_5Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_13Lower : Lower p19_13Mask p19_13Stock p19_13Goal 6 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p27_15Mask : Word := 0xf781ef
abbrev p27_15Goal : Word := targetWord &&& p27_15Mask
def p27_15Stock := projectDAGStock p27_15Mask sBase [0, 1, 3, 4, 5, 6, 7, 8]
def p27_15Fact : Bound := (p27_15Mask,p27_15Stock,8,p27_15Goal)
def p27_15Witnesses := unpackWitnesses p27_15Stock []
def p27_15Cuts : List Bound := [p27_7Fact, p26_15Fact, p19_13Fact]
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
theorem p27_15Known : Known p27_15Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p19_13Lower) p26_15Lower) p27_7Lower)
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
    rcases h with rfl | rfl | rfl <;> decide +kernel

def p25_22Mask : Word := 0x16b0016
abbrev p25_22Goal : Word := targetWord &&& p25_22Mask
def p25_22Stock := projectDAGStock p25_22Mask sBase [0, 3, 4, 6, 7, 9]
def p25_22Fact : Bound := (p25_22Mask,p25_22Stock,5,p25_22Goal)
def p25_22Witnesses := unpackWitnesses p25_22Stock []
def p25_22Cuts : List Bound := [p25_6Fact]
def p25_22Links : DagLinks := dagLookupLinks 0x80e58a24081004 0xc073628b8d2028607d01e207401b 7 3 11 3 0 4
def p25_22Data : Forest := fun i => decodeNode 3 14 0x3145c69014403e00f003a00d8 i
def p25_22States := dagTrace p25_22Mask p25_22Stock 4 p25_22Data
def p25_22MoveCert : List (DagMoveRecord 256) := []
def p25_22Moves := dagMoves p25_22MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_22Autos : DagMovesOK p25_22Mask p25_22Goal 256 p25_22Moves := dagMovesOfCheck (by decide +kernel)
def p25_22Sample : DagSample := (0x30150984408020080826100b0440215008402c02,9)
def p25_22Tags := dagTraceTags p25_22Mask 9 (dagTagBases p25_22Stock 0xe98b4113461 0x3a009134252066 9) 4 p25_22Data
def p25_22Check := dagCheckNode p25_22Mask p25_22Goal none (dagKnownCloses p25_22Goal p25_22Cuts) 7 p25_22States p25_22Moves p25_22Links p25_22Sample p25_22Tags
def p25_22RootAt (token : Nat) : Bool :=
  let s := rootState p25_22Stock 4 token
  !dagAllowedRoot p25_22Witnesses s.2.1 || dagLocal p25_22Mask p25_22Goal none (dagKnownCloses p25_22Goal p25_22Cuts) s ||
  dagRef 7 p25_22States p25_22Moves p25_22Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_22RootAll_0 : treeBlock 0 64 p25_22RootAt = true := by decide +kernel
theorem p25_22RootAll : treeBlock 0 64 p25_22RootAt = true := p25_22RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_22NodeAll_0 : treeBlock 0 7 p25_22Check = true := by decide +kernel
theorem p25_22NodeAll : treeBlock 0 7 p25_22Check = true := p25_22NodeAll_0
theorem p25_22Roots : dagCheckRoots p25_22Mask p25_22Goal none (dagKnownCloses p25_22Goal p25_22Cuts) p25_22Witnesses (dagRef 7 p25_22States p25_22Moves p25_22Links 0) p25_22Stock 4 = true := p25_22RootAll
theorem p25_22Known : Known p25_22Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p25_6Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_22Lower : Lower p25_22Mask p25_22Stock p25_22Goal 5 := by
  apply lowerDag _ _ _ _ p25_22Autos _ _ _ p25_22Known _ p25_22Roots p25_22NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p25_22Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p26_22Mask : Word := 0x16b02c0
abbrev p26_22Goal : Word := targetWord &&& p26_22Mask
def p26_22Stock := projectDAGStock p26_22Mask sBase [1, 3, 4, 6, 7, 9]
def p26_22Fact : Bound := (p26_22Mask,p26_22Stock,5,p26_22Goal)
def p26_22Witnesses := unpackWitnesses p26_22Stock []
def p26_22Cuts : List Bound := [p26_6Fact]
def p26_22Links : DagLinks := dagLookupLinks 0x80e58a24081004 0xc073628b8d2028607d01e207401b 7 3 11 3 0 4
def p26_22Data : Forest := fun i => decodeNode 3 14 0x3145c69014403e00f003a00d8 i
def p26_22States := dagTrace p26_22Mask p26_22Stock 4 p26_22Data
def p26_22MoveCert : List (DagMoveRecord 256) := []
def p26_22Moves := dagMoves p26_22MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_22Autos : DagMovesOK p26_22Mask p26_22Goal 256 p26_22Moves := dagMovesOfCheck (by decide +kernel)
def p26_22Sample : DagSample := (0x30150984412070301c26100b0440c15030402c07,9)
def p26_22Tags := dagTraceTags p26_22Mask 9 (dagTagBases p26_22Stock 0xe98b4113461 0x3a009134252066 9) 4 p26_22Data
def p26_22Check := dagCheckNode p26_22Mask p26_22Goal none (dagKnownCloses p26_22Goal p26_22Cuts) 7 p26_22States p26_22Moves p26_22Links p26_22Sample p26_22Tags
def p26_22RootAt (token : Nat) : Bool :=
  let s := rootState p26_22Stock 4 token
  !dagAllowedRoot p26_22Witnesses s.2.1 || dagLocal p26_22Mask p26_22Goal none (dagKnownCloses p26_22Goal p26_22Cuts) s ||
  dagRef 7 p26_22States p26_22Moves p26_22Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_22RootAll_0 : treeBlock 0 64 p26_22RootAt = true := by decide +kernel
theorem p26_22RootAll : treeBlock 0 64 p26_22RootAt = true := p26_22RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_22NodeAll_0 : treeBlock 0 7 p26_22Check = true := by decide +kernel
theorem p26_22NodeAll : treeBlock 0 7 p26_22Check = true := p26_22NodeAll_0
theorem p26_22Roots : dagCheckRoots p26_22Mask p26_22Goal none (dagKnownCloses p26_22Goal p26_22Cuts) p26_22Witnesses (dagRef 7 p26_22States p26_22Moves p26_22Links 0) p26_22Stock 4 = true := p26_22RootAll
theorem p26_22Known : Known p26_22Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p26_6Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_22Lower : Lower p26_22Mask p26_22Stock p26_22Goal 5 := by
  apply lowerDag _ _ _ _ p26_22Autos _ _ _ p26_22Known _ p26_22Roots p26_22NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p26_22Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p25_21Mask : Word := 0x15a8015
abbrev p25_21Goal : Word := targetWord &&& p25_21Mask
def p25_21Stock := projectDAGStock p25_21Mask sBase [0, 3, 4, 5, 7, 9]
def p25_21Fact : Bound := (p25_21Mask,p25_21Stock,5,p25_21Goal)
def p25_21Witnesses := unpackWitnesses p25_21Stock []
def p25_21Cuts : List Bound := [p25_5Fact]
def p25_21Links : DagLinks := dagLookupLinks 0x80e58a24081004 0xc073628b8d2028607d01e207401b 7 3 11 3 0 4
def p25_21Data : Forest := fun i => decodeNode 3 14 0x3145c69014403e00f003a00d8 i
def p25_21States := dagTrace p25_21Mask p25_21Stock 4 p25_21Data
def p25_21MoveCert : List (DagMoveRecord 256) := []
def p25_21Moves := dagMoves p25_21MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_21Autos : DagMovesOK p25_21Mask p25_21Goal 256 p25_21Moves := dagMovesOfCheck (by decide +kernel)
def p25_21Sample : DagSample := (0x301409844080200008260f0b04400140003c2c02,9)
def p25_21Tags := dagTraceTags p25_21Mask 9 (dagTagBases p25_21Stock 0xe98b4113461 0x3a009134252066 9) 4 p25_21Data
def p25_21Check := dagCheckNode p25_21Mask p25_21Goal none (dagKnownCloses p25_21Goal p25_21Cuts) 7 p25_21States p25_21Moves p25_21Links p25_21Sample p25_21Tags
def p25_21RootAt (token : Nat) : Bool :=
  let s := rootState p25_21Stock 4 token
  !dagAllowedRoot p25_21Witnesses s.2.1 || dagLocal p25_21Mask p25_21Goal none (dagKnownCloses p25_21Goal p25_21Cuts) s ||
  dagRef 7 p25_21States p25_21Moves p25_21Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_21RootAll_0 : treeBlock 0 64 p25_21RootAt = true := by decide +kernel
theorem p25_21RootAll : treeBlock 0 64 p25_21RootAt = true := p25_21RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_21NodeAll_0 : treeBlock 0 7 p25_21Check = true := by decide +kernel
theorem p25_21NodeAll : treeBlock 0 7 p25_21Check = true := p25_21NodeAll_0
theorem p25_21Roots : dagCheckRoots p25_21Mask p25_21Goal none (dagKnownCloses p25_21Goal p25_21Cuts) p25_21Witnesses (dagRef 7 p25_21States p25_21Moves p25_21Links 0) p25_21Stock 4 = true := p25_21RootAll
theorem p25_21Known : Known p25_21Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p25_5Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_21Lower : Lower p25_21Mask p25_21Stock p25_21Goal 5 := by
  apply lowerDag _ _ _ _ p25_21Autos _ _ _ p25_21Known _ p25_21Roots p25_21NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p25_21Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p25_23Mask : Word := 0x17b8017
abbrev p25_23Goal : Word := targetWord &&& p25_23Mask
def p25_23Stock := projectDAGStock p25_23Mask sBase [0, 3, 4, 5, 6, 7, 9]
def p25_23Fact : Bound := (p25_23Mask,p25_23Stock,6,p25_23Goal)
def p25_23Witnesses := unpackWitnesses p25_23Stock []
def p25_23Cuts : List Bound := [p25_7Fact, p25_21Fact]
def p25_23Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p25_23Data : Forest := fun _ => (0,0)
def p25_23States := dagTrace p25_23Mask p25_23Stock 5 p25_23Data
def p25_23MoveCert : List (DagMoveRecord 256) := []
def p25_23Moves := dagMoves p25_23MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_23Autos : DagMovesOK p25_23Mask p25_23Goal 256 p25_23Moves := dagMovesOfCheck (by decide +kernel)
def p25_23Sample : DagSample := (0,0)
def p25_23Tags : Nat → List DagSignals := fun _ => []
def p25_23Check := dagCheckNode p25_23Mask p25_23Goal none (dagKnownCloses p25_23Goal p25_23Cuts) 0 p25_23States p25_23Moves p25_23Links p25_23Sample p25_23Tags
def p25_23RootAt (token : Nat) : Bool :=
  let s := rootState p25_23Stock 5 token
  !dagAllowedRoot p25_23Witnesses s.2.1 || dagLocal p25_23Mask p25_23Goal none (dagKnownCloses p25_23Goal p25_23Cuts) s ||
  dagRef 0 p25_23States p25_23Moves p25_23Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_23RootAll_0 : treeBlock 0 64 p25_23RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_23RootAll_64 : treeBlock 64 64 p25_23RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_23RootAll_m1_0 : treeBlock 0 128 p25_23RootAt = true := @treeBlock_merge 0 64 64 p25_23RootAt p25_23RootAll_0 p25_23RootAll_64
theorem p25_23RootAll : treeBlock 0 128 p25_23RootAt = true := p25_23RootAll_m1_0
theorem p25_23NodeAll : treeBlock 0 0 p25_23Check = true := rfl
theorem p25_23Roots : dagCheckRoots p25_23Mask p25_23Goal none (dagKnownCloses p25_23Goal p25_23Cuts) p25_23Witnesses (dagRef 0 p25_23States p25_23Moves p25_23Links 0) p25_23Stock 5 = true := p25_23RootAll
theorem p25_23Known : Known p25_23Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p25_21Lower) p25_7Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_23Lower : Lower p25_23Mask p25_23Stock p25_23Goal 6 := by
  apply lowerDag _ _ _ _ p25_23Autos _ _ _ p25_23Known _ p25_23Roots p25_23NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p25_23Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p19_21Mask : Word := 0x15002b5
abbrev p19_21Goal : Word := targetWord &&& p19_21Mask
def p19_21Stock := projectDAGStock p19_21Mask sBase [0, 1, 4, 5, 7, 9]
def p19_21Fact : Bound := (p19_21Mask,p19_21Stock,5,p19_21Goal)
def p19_21Witnesses := unpackWitnesses p19_21Stock []
def p19_21Cuts : List Bound := [p19_5Fact]
def p19_21Links : DagLinks := dagLookupLinks 0x80e58a24081004 0xc073628b8d2028607d01e207401b 7 3 11 3 0 4
def p19_21Data : Forest := fun i => decodeNode 3 14 0x3145c69014403e00f003a00d8 i
def p19_21States := dagTrace p19_21Mask p19_21Stock 4 p19_21Data
def p19_21MoveCert : List (DagMoveRecord 256) := []
def p19_21Moves := dagMoves p19_21MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_21Autos : DagMovesOK p19_21Mask p19_21Goal 256 p19_21Moves := dagMovesOfCheck (by decide +kernel)
def p19_21Sample : DagSample := (0x30140481c08020000812050b01c0014000142c02,9)
def p19_21Tags := dagTraceTags p19_21Mask 9 (dagTagBases p19_21Stock 0xe98b4113461 0x3a009134252066 9) 4 p19_21Data
def p19_21Check := dagCheckNode p19_21Mask p19_21Goal none (dagKnownCloses p19_21Goal p19_21Cuts) 7 p19_21States p19_21Moves p19_21Links p19_21Sample p19_21Tags
def p19_21RootAt (token : Nat) : Bool :=
  let s := rootState p19_21Stock 4 token
  !dagAllowedRoot p19_21Witnesses s.2.1 || dagLocal p19_21Mask p19_21Goal none (dagKnownCloses p19_21Goal p19_21Cuts) s ||
  dagRef 7 p19_21States p19_21Moves p19_21Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_21RootAll_0 : treeBlock 0 64 p19_21RootAt = true := by decide +kernel
theorem p19_21RootAll : treeBlock 0 64 p19_21RootAt = true := p19_21RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_21NodeAll_0 : treeBlock 0 7 p19_21Check = true := by decide +kernel
theorem p19_21NodeAll : treeBlock 0 7 p19_21Check = true := p19_21NodeAll_0
theorem p19_21Roots : dagCheckRoots p19_21Mask p19_21Goal none (dagKnownCloses p19_21Goal p19_21Cuts) p19_21Witnesses (dagRef 7 p19_21States p19_21Moves p19_21Links 0) p19_21Stock 4 = true := p19_21RootAll
theorem p19_21Known : Known p19_21Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p19_5Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_21Lower : Lower p19_21Mask p19_21Stock p19_21Goal 5 := by
  apply lowerDag _ _ _ _ p19_21Autos _ _ _ p19_21Known _ p19_21Roots p19_21NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p19_21Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p19_19Mask : Word := 0x1300273
abbrev p19_19Goal : Word := targetWord &&& p19_19Mask
def p19_19Stock := projectDAGStock p19_19Mask sBase [0, 1, 4, 5, 6, 9]
def p19_19Fact : Bound := (p19_19Mask,p19_19Stock,4,p19_19Goal)
def p19_19Witnesses := unpackWitnesses p19_19Stock []
def p19_19Cuts : List Bound := []
def p19_19Links : DagLinks := dagLookupLinks 0x119 0x681e 3 1 6 2 0 2
def p19_19Data : Forest := fun i => decodeNode 1 7 0x28bc i
def p19_19States := dagTrace p19_19Mask p19_19Stock 3 p19_19Data
def p19_19MoveCert : List (DagMoveRecord 256) := []
def p19_19Moves := dagMoves p19_19MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_19Autos : DagMovesOK p19_19Mask p19_19Goal 256 p19_19Moves := dagMovesOfCheck (by decide +kernel)
def p19_19Sample : DagSample := (0xc150c0503015000500c05,5)
def p19_19Tags := dagTraceTags p19_19Mask 5 (dagTagBases p19_19Stock 0x145f820 0x19113222 5) 3 p19_19Data
def p19_19Check := dagCheckNode p19_19Mask p19_19Goal none (dagKnownCloses p19_19Goal p19_19Cuts) 2 p19_19States p19_19Moves p19_19Links p19_19Sample p19_19Tags
def p19_19RootAt (token : Nat) : Bool :=
  let s := rootState p19_19Stock 3 token
  !dagAllowedRoot p19_19Witnesses s.2.1 || dagLocal p19_19Mask p19_19Goal none (dagKnownCloses p19_19Goal p19_19Cuts) s ||
  dagRef 2 p19_19States p19_19Moves p19_19Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_19RootAll_0 : treeBlock 0 64 p19_19RootAt = true := by decide +kernel
theorem p19_19RootAll : treeBlock 0 64 p19_19RootAt = true := p19_19RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_19NodeAll_0 : treeBlock 0 2 p19_19Check = true := by decide +kernel
theorem p19_19NodeAll : treeBlock 0 2 p19_19Check = true := p19_19NodeAll_0
theorem p19_19Roots : dagCheckRoots p19_19Mask p19_19Goal none (dagKnownCloses p19_19Goal p19_19Cuts) p19_19Witnesses (dagRef 2 p19_19States p19_19Moves p19_19Links 0) p19_19Stock 3 = true := p19_19RootAll
theorem p19_19Known : Known p19_19Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_19Lower : Lower p19_19Mask p19_19Stock p19_19Goal 4 := by
  apply lowerDag _ _ _ _ p19_19Autos _ _ _ p19_19Known _ p19_19Roots p19_19NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p19_23Mask : Word := 0x17002f7
abbrev p19_23Goal : Word := targetWord &&& p19_23Mask
def p19_23Stock := projectDAGStock p19_23Mask sBase [0, 1, 4, 5, 6, 7, 9]
def p19_23Fact : Bound := (p19_23Mask,p19_23Stock,7,p19_23Goal)
def p19_23Witnesses := unpackWitnesses p19_23Stock []
def p19_23Cuts : List Bound := [p19_21Fact, p19_7Fact, p19_5Fact, p19_6Fact, p19_19Fact]
def p19_23Links : DagLinks := dagLookupLinks 0xb40b40b40b40b40b40b22b20b20b20b20b20b20b20b20b20b20b20b20b20b02af1af0af0ad2aa3a82a71a43a139e39e09e09c29b19a19a09a09739529239119018f18e18e08e08c28a28918728618608608518418408408408408408408408408408408408408408408408047d37a37196d46856626155d45b25655515505415224f34f04f04964814714614514324304213b73a13a03a03a03a03a039139039037236135134134028c1cc0fd04b004 0xe6639c807360146b01cca039ac0a3600e63028c803988043880f70012ce039b589b598ee301dd6c51b0ca3801464028c603980043400f6f012dcc699c0a369936b31ec6023b24d32b126c628d6651a80a34b1a68634ce0519e4d3318ee401dcd26995893249a63328c4051858d3018a60634bf28179892601a4a01cba651700a2300e533349c069140a2db14da329b2651600a6b8145601e9003b100720809559408406900071e00854636a6c6b498d2481551012a12811c0d27b1b4e6359ac6928caa0008cc93496c8128cd2481a489408e069198da2b1ac463486653080a5f81a3e02882628f40a20b204033478068fe4b1f3103d3297862aecc51d0043703472c50d80a1a8143931c70038c00a1bc96366206a652d0c79998a3201d62010c00a170082f01c5a020bc0a170142d0285926aad9095320a96405066a9ccd1301aa5034480548c0a510141d01243870818a4fb101e3353a62a18c50e01b1b029340503c04820089000833870618a4bb10163352a63c14c50a01b1302924050440748009090111e0103b0e06b148c6201665228c78498a080290e03a180482808840080607e080f8081e8003b 12 4 12 7 0 5
def p19_23Data : Forest := fun i => decodeNode 7 19 0x31cdc039b807ad01457012a6c6948c9a73144c32898051318d25b1a4a9349126911892249a4332884051098d20b1a3d9405ac48b4ca160142c62954652a8ca15014aa0285403caa5014b1b2863550c68a004944a0276364cc6a998d1349a256404a668940d12ca02403448c6c8d8d51b1a23329460528d900f19a1e92c36c406cca4d98a9b314360106cc70b00e1692c26c404cca4998f133142603a4c020981412028100501c0a0349a8464208c8211900219a843340806a100d020150402908050130e01b14836200666a0cc54181b03029060500f0e01314826200466a08c78101b02029040500807410090200805870058a40b10013290263c04c5008148101d020240404408040103f0007c000f4001d80 i
def p19_23States := dagTrace p19_23Mask p19_23Stock 6 p19_23Data
def p19_23MoveCert : List (DagMoveRecord 256) := []
def p19_23Moves := dagMoves p19_23MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_23Autos : DagMovesOK p19_23Mask p19_23Goal 256 p19_23Moves := dagMovesOfCheck (by decide +kernel)
def p19_23Sample : DagSample := (0x30080202008542c14008141205020083015000502c15000080c050b01c12070c0502c02030540005,18)
def p19_23Tags := dagTraceTags p19_23Mask 18 (dagTagBases p19_23Stock 0xc22d085021c924c70a0c1c70884 0x1c1810493a04200a04452c84149aa81 18) 6 p19_23Data
def p19_23Check := dagCheckNode p19_23Mask p19_23Goal none (dagKnownCloses p19_23Goal p19_23Cuts) 116 p19_23States p19_23Moves p19_23Links p19_23Sample p19_23Tags
def p19_23RootAt (token : Nat) : Bool :=
  let s := rootState p19_23Stock 6 token
  !dagAllowedRoot p19_23Witnesses s.2.1 || dagLocal p19_23Mask p19_23Goal none (dagKnownCloses p19_23Goal p19_23Cuts) s ||
  dagRef 116 p19_23States p19_23Moves p19_23Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_23RootAll_0 : treeBlock 0 64 p19_23RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_23RootAll_64 : treeBlock 64 64 p19_23RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_23RootAll_m1_0 : treeBlock 0 128 p19_23RootAt = true := @treeBlock_merge 0 64 64 p19_23RootAt p19_23RootAll_0 p19_23RootAll_64
theorem p19_23RootAll : treeBlock 0 128 p19_23RootAt = true := p19_23RootAll_m1_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_23NodeAll_0 : treeBlock 0 16 p19_23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_23NodeAll_16 : treeBlock 16 16 p19_23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_23NodeAll_32 : treeBlock 32 16 p19_23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_23NodeAll_48 : treeBlock 48 16 p19_23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_23NodeAll_64 : treeBlock 64 16 p19_23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_23NodeAll_80 : treeBlock 80 16 p19_23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_23NodeAll_96 : treeBlock 96 16 p19_23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_23NodeAll_112 : treeBlock 112 4 p19_23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_23NodeAll_m1_0 : treeBlock 0 32 p19_23Check = true := @treeBlock_merge 0 16 16 p19_23Check p19_23NodeAll_0 p19_23NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_23NodeAll_m1_32 : treeBlock 32 32 p19_23Check = true := @treeBlock_merge 32 16 16 p19_23Check p19_23NodeAll_32 p19_23NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_23NodeAll_m1_64 : treeBlock 64 32 p19_23Check = true := @treeBlock_merge 64 16 16 p19_23Check p19_23NodeAll_64 p19_23NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_23NodeAll_m1_96 : treeBlock 96 20 p19_23Check = true := @treeBlock_merge 96 16 4 p19_23Check p19_23NodeAll_96 p19_23NodeAll_112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_23NodeAll_m2_0 : treeBlock 0 64 p19_23Check = true := @treeBlock_merge 0 32 32 p19_23Check p19_23NodeAll_m1_0 p19_23NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_23NodeAll_m2_64 : treeBlock 64 52 p19_23Check = true := @treeBlock_merge 64 32 20 p19_23Check p19_23NodeAll_m1_64 p19_23NodeAll_m1_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_23NodeAll_m3_0 : treeBlock 0 116 p19_23Check = true := @treeBlock_merge 0 64 52 p19_23Check p19_23NodeAll_m2_0 p19_23NodeAll_m2_64
theorem p19_23NodeAll : treeBlock 0 116 p19_23Check = true := p19_23NodeAll_m3_0
theorem p19_23Roots : dagCheckRoots p19_23Mask p19_23Goal none (dagKnownCloses p19_23Goal p19_23Cuts) p19_23Witnesses (dagRef 116 p19_23States p19_23Moves p19_23Links 0) p19_23Stock 6 = true := p19_23RootAll
theorem p19_23Known : Known p19_23Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p19_19Lower) p19_6Lower) p19_5Lower) p19_7Lower) p19_21Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_23Lower : Lower p19_23Mask p19_23Stock p19_23Goal 7 := by
  apply lowerDag _ _ _ _ p19_23Autos _ _ _ p19_23Known _ p19_23Roots p19_23NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p19_23Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p27_23Mask : Word := 0x17b82f7
abbrev p27_23Goal : Word := targetWord &&& p27_23Mask
def p27_23Stock := projectDAGStock p27_23Mask sBase [0, 1, 3, 4, 5, 6, 7, 9]
def p27_23Fact : Bound := (p27_23Mask,p27_23Stock,8,p27_23Goal)
def p27_23Witnesses := unpackWitnesses p27_23Stock []
def p27_23Cuts : List Bound := [p27_7Fact, p25_22Fact, p26_22Fact, p25_23Fact, p19_23Fact, p25_21Fact, p25_5Fact, p27_6Fact]
def p27_23Links : DagLinks := dagLookupLinks 0x8844221108844203007134582b150a443001 0xe628d934c634b63ca0409010a04090108f447641663e56204342331e2042101e007b 9 4 12 4 0 5
def p27_23Data : Forest := fun i => decodeNode 4 16 0x62899347634763c604030102f441641163e16201342131e1042101e107b0 i
def p27_23States := dagTrace p27_23Mask p27_23Stock 7 p27_23Data
def p27_23MoveCert : List (DagMoveRecord 256) := []
def p27_23Moves := dagMoves p27_23MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_23Autos : DagMovesOK p27_23Mask p27_23Goal 256 p27_23Moves := dagMovesOfCheck (by decide +kernel)
def p27_23Sample : DagSample := (0xc070b01c2c020c05400020080830140b04400050481c0c0500840080209840120503040000f,17)
def p27_23Tags := dagTraceTags p27_23Mask 17 (dagTagBases p27_23Stock 0x76a40405405451200008af03885810 0x124e3080210c41101730000022018c1931 17) 7 p27_23Data
def p27_23Check := dagCheckNode p27_23Mask p27_23Goal none (dagKnownCloses p27_23Goal p27_23Cuts) 15 p27_23States p27_23Moves p27_23Links p27_23Sample p27_23Tags
def p27_23RootAt (token : Nat) : Bool :=
  let s := rootState p27_23Stock 7 token
  !dagAllowedRoot p27_23Witnesses s.2.1 || dagLocal p27_23Mask p27_23Goal none (dagKnownCloses p27_23Goal p27_23Cuts) s ||
  dagRef 15 p27_23States p27_23Moves p27_23Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_23RootAll_0 : treeBlock 0 64 p27_23RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_23RootAll_64 : treeBlock 64 64 p27_23RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_23RootAll_128 : treeBlock 128 64 p27_23RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_23RootAll_192 : treeBlock 192 64 p27_23RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_23RootAll_m1_0 : treeBlock 0 128 p27_23RootAt = true := @treeBlock_merge 0 64 64 p27_23RootAt p27_23RootAll_0 p27_23RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_23RootAll_m1_128 : treeBlock 128 128 p27_23RootAt = true := @treeBlock_merge 128 64 64 p27_23RootAt p27_23RootAll_128 p27_23RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_23RootAll_m2_0 : treeBlock 0 256 p27_23RootAt = true := @treeBlock_merge 0 128 128 p27_23RootAt p27_23RootAll_m1_0 p27_23RootAll_m1_128
theorem p27_23RootAll : treeBlock 0 256 p27_23RootAt = true := p27_23RootAll_m2_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_23NodeAll_0 : treeBlock 0 15 p27_23Check = true := by decide +kernel
theorem p27_23NodeAll : treeBlock 0 15 p27_23Check = true := p27_23NodeAll_0
theorem p27_23Roots : dagCheckRoots p27_23Mask p27_23Goal none (dagKnownCloses p27_23Goal p27_23Cuts) p27_23Witnesses (dagRef 15 p27_23States p27_23Moves p27_23Links 0) p27_23Stock 7 = true := p27_23RootAll
theorem p27_23Known : Known p27_23Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p27_6Lower) p25_5Lower) p25_21Lower) p19_23Lower) p25_23Lower) p26_22Lower) p25_22Lower) p27_7Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_23Lower : Lower p27_23Mask p27_23Stock p27_23Goal 8 := by
  apply lowerDag _ _ _ _ p27_23Autos _ _ _ p27_23Known _ p27_23Roots p27_23NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p27_23Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p27_31Mask : Word := 0x1ff83ff
abbrev p27_31Goal : Word := targetWord &&& p27_31Mask
def p27_31Stock := projectDAGStock p27_31Mask sBase [0, 1, 3, 4, 5, 6, 7, 8, 9]
def p27_31Fact : Bound := (p27_31Mask,p27_31Stock,9,p27_31Goal)
def p27_31Witnesses := unpackWitnesses p27_31Stock []
def p27_31Cuts : List Bound := [p27_15Fact, p27_23Fact]
def p27_31Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p27_31Data : Forest := fun _ => (0,0)
def p27_31States := dagTrace p27_31Mask p27_31Stock 8 p27_31Data
def p27_31MoveCert : List (DagMoveRecord 256) := []
def p27_31Moves := dagMoves p27_31MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_31Autos : DagMovesOK p27_31Mask p27_31Goal 256 p27_31Moves := dagMovesOfCheck (by decide +kernel)
def p27_31Sample : DagSample := (0,0)
def p27_31Tags : Nat → List DagSignals := fun _ => []
def p27_31Check := dagCheckNode p27_31Mask p27_31Goal none (dagKnownCloses p27_31Goal p27_31Cuts) 0 p27_31States p27_31Moves p27_31Links p27_31Sample p27_31Tags
def p27_31RootAt (token : Nat) : Bool :=
  let s := rootState p27_31Stock 8 token
  !dagAllowedRoot p27_31Witnesses s.2.1 || dagLocal p27_31Mask p27_31Goal none (dagKnownCloses p27_31Goal p27_31Cuts) s ||
  dagRef 0 p27_31States p27_31Moves p27_31Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_31RootAll_0 : treeBlock 0 64 p27_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_31RootAll_64 : treeBlock 64 64 p27_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_31RootAll_128 : treeBlock 128 64 p27_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_31RootAll_192 : treeBlock 192 64 p27_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_31RootAll_256 : treeBlock 256 64 p27_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_31RootAll_320 : treeBlock 320 64 p27_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_31RootAll_384 : treeBlock 384 64 p27_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_31RootAll_448 : treeBlock 448 64 p27_31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_31RootAll_m1_0 : treeBlock 0 128 p27_31RootAt = true := @treeBlock_merge 0 64 64 p27_31RootAt p27_31RootAll_0 p27_31RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_31RootAll_m1_128 : treeBlock 128 128 p27_31RootAt = true := @treeBlock_merge 128 64 64 p27_31RootAt p27_31RootAll_128 p27_31RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_31RootAll_m1_256 : treeBlock 256 128 p27_31RootAt = true := @treeBlock_merge 256 64 64 p27_31RootAt p27_31RootAll_256 p27_31RootAll_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_31RootAll_m1_384 : treeBlock 384 128 p27_31RootAt = true := @treeBlock_merge 384 64 64 p27_31RootAt p27_31RootAll_384 p27_31RootAll_448
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_31RootAll_m2_0 : treeBlock 0 256 p27_31RootAt = true := @treeBlock_merge 0 128 128 p27_31RootAt p27_31RootAll_m1_0 p27_31RootAll_m1_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_31RootAll_m2_256 : treeBlock 256 256 p27_31RootAt = true := @treeBlock_merge 256 128 128 p27_31RootAt p27_31RootAll_m1_256 p27_31RootAll_m1_384
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_31RootAll_m3_0 : treeBlock 0 512 p27_31RootAt = true := @treeBlock_merge 0 256 256 p27_31RootAt p27_31RootAll_m2_0 p27_31RootAll_m2_256
theorem p27_31RootAll : treeBlock 0 512 p27_31RootAt = true := p27_31RootAll_m3_0
theorem p27_31NodeAll : treeBlock 0 0 p27_31Check = true := rfl
theorem p27_31Roots : dagCheckRoots p27_31Mask p27_31Goal none (dagKnownCloses p27_31Goal p27_31Cuts) p27_31Witnesses (dagRef 0 p27_31States p27_31Moves p27_31Links 0) p27_31Stock 8 = true := p27_31RootAll
theorem p27_31Known : Known p27_31Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p27_23Lower) p27_15Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_31Lower : Lower p27_31Mask p27_31Stock p27_31Goal 9 := by
  apply lowerDag _ _ _ _ p27_31Autos _ _ _ p27_31Known _ p27_31Roots p27_31NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p27_31Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def prootMask : Word := 0x1ffffff
abbrev prootGoal : Word := targetWord &&& prootMask
def prootStock := projectDAGStock prootMask sBase [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
def prootFact : Bound := (prootMask,prootStock,9,prootGoal)
def prootWitnesses := unpackWitnesses prootStock []
def prootCuts : List Bound := [p27_31Fact]
def prootLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def prootData : Forest := fun _ => (0,0)
def prootStates := dagTrace prootMask prootStock 8 prootData
def prootMoveCert : List (DagMoveRecord 256) := []
def prootMoves := dagMoves prootMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootAutos : DagMovesOK prootMask prootGoal 256 prootMoves := dagMovesOfCheck (by decide +kernel)
def prootSample : DagSample := (0,0)
def prootTags : Nat → List DagSignals := fun _ => []
def prootCheck := dagCheckNode prootMask prootGoal none (dagKnownCloses prootGoal prootCuts) 0 prootStates prootMoves prootLinks prootSample prootTags
def prootRootAt (token : Nat) : Bool :=
  let s := rootState prootStock 8 token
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
theorem prootRoots : dagCheckRoots prootMask prootGoal none (dagKnownCloses prootGoal prootCuts) prootWitnesses (dagRef 0 prootStates prootMoves prootLinks 0) prootStock 8 = true := prootRootAll
theorem prootKnown : Known prootCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p27_31Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootLower : Lower prootMask prootStock prootGoal 9 := by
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

def exampleCircuit : Circuit := ⟨[⟨.or, [0, 7]⟩, ⟨.and, [3, 6]⟩, ⟨.or, [11, 4]⟩, ⟨.or, [10, 9]⟩, ⟨.or, [5, 12]⟩, ⟨.or, [7, 14]⟩, ⟨.and, [13, 14]⟩, ⟨.not, [16]⟩, ⟨.and, [17, 15]⟩], 18⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exactLower (C : PEqualNP.CircuitLowerBounds.Circuit) (hf : PEqualNP.MetaComplexity.FanInTwo C)
    (hr : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768996 (5 * i.val + j.val)) C) : 9 ≤ C.size := by
  let raw : List (BitVec 25) := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210]
  let target : BitVec 25 := 0xb394a4
  have lower : Lower (fullMask 25) (raw.map BitVec.toNat) target.toNat 9 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) prootLower
  exact promLower raw target 9 _ (by decide +kernel) (by decide +kernel) lower C hf hr

end PEqualNP.Outside.V_meta_123720__k9

open PEqualNP.Outside.V_meta_123720__k9 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_123720__k9 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768996 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 11768996 (5 * i.val + j.val)) C →
  9 ≤ C.size) := by
  refine ⟨⟨exampleCircuit, ?_, ?_, ?_, ?_⟩, fun C hf _ hr => exactLower C hf hr⟩
  · simp [exampleCircuit, PEqualNP.MetaComplexity.FanInTwo]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
