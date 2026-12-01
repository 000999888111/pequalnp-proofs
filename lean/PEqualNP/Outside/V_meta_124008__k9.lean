import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.V_meta_124008__k9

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
def targetWord : Word := 0x1779c83

def p3_5Mask : Word := 0xa5
abbrev p3_5Goal : Word := targetWord &&& p3_5Mask
def p3_5Stock := projectDAGStock p3_5Mask sBase [0, 1, 5, 7]
def p3_5Fact : Bound := (p3_5Mask,p3_5Stock,3,p3_5Goal)
def p3_5Witnesses := unpackWitnesses p3_5Stock []
def p3_5Cuts : List Bound := []
def p3_5Links : DagLinks := dagLookupLinks 0x20820804 0x74a4b05 6 3 4 3 0 4
def p3_5Data : Forest := fun i => decodeNode 1 5 0xa498a i
def p3_5States := dagTrace p3_5Mask p3_5Stock 2 p3_5Data
def p3_5MoveCert : List (DagMoveRecord 256) := []
def p3_5Moves := dagMoves p3_5MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3_5Autos : DagMovesOK p3_5Mask p3_5Goal 256 p3_5Moves := dagMovesOfCheck (by decide +kernel)
def p3_5Sample : DagSample := (0x281c0400,2)
def p3_5Tags := dagTraceTags p3_5Mask 2 (dagTagBases p3_5Stock 0x99 0x69 2) 2 p3_5Data
def p3_5Check := dagCheckNode p3_5Mask p3_5Goal none (dagKnownCloses p3_5Goal p3_5Cuts) 4 p3_5States p3_5Moves p3_5Links p3_5Sample p3_5Tags
def p3_5RootAt (token : Nat) : Bool :=
  let s := rootState p3_5Stock 2 token
  !dagAllowedRoot p3_5Witnesses s.2.1 || dagLocal p3_5Mask p3_5Goal none (dagKnownCloses p3_5Goal p3_5Cuts) s ||
  dagRef 4 p3_5States p3_5Moves p3_5Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3_5RootAll_0 : treeBlock 0 16 p3_5RootAt = true := by decide +kernel
theorem p3_5RootAll : treeBlock 0 16 p3_5RootAt = true := p3_5RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3_5NodeAll_0 : treeBlock 0 4 p3_5Check = true := by decide +kernel
theorem p3_5NodeAll : treeBlock 0 4 p3_5Check = true := p3_5NodeAll_0
theorem p3_5Roots : dagCheckRoots p3_5Mask p3_5Goal none (dagKnownCloses p3_5Goal p3_5Cuts) p3_5Witnesses (dagRef 4 p3_5States p3_5Moves p3_5Links 0) p3_5Stock 2 = true := p3_5RootAll
theorem p3_5Known : Known p3_5Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3_5Lower : Lower p3_5Mask p3_5Stock p3_5Goal 3 := by
  apply lowerDag _ _ _ _ p3_5Autos _ _ _ p3_5Known _ p3_5Roots p3_5NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p7_5Mask : Word := 0x14a5
abbrev p7_5Goal : Word := targetWord &&& p7_5Mask
def p7_5Stock := projectDAGStock p7_5Mask sBase [0, 1, 2, 5, 7]
def p7_5Fact : Bound := (p7_5Mask,p7_5Stock,4,p7_5Goal)
def p7_5Witnesses := unpackWitnesses p7_5Stock []
def p7_5Cuts : List Bound := [p3_5Fact]
def p7_5Links : DagLinks := dagLookupLinks 0x882 0x198b 4 2 5 2 0 3
def p7_5Data : Forest := fun i => decodeNode 1 6 0x996 i
def p7_5States := dagTrace p7_5Mask p7_5Stock 3 p7_5Data
def p7_5MoveCert : List (DagMoveRecord 256) := []
def p7_5Moves := dagMoves p7_5MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_5Autos : DagMovesOK p7_5Mask p7_5Goal 256 p7_5Moves := dagMovesOfCheck (by decide +kernel)
def p7_5Sample : DagSample := (0x28000a07010000a0a,4)
def p7_5Tags := dagTraceTags p7_5Mask 4 (dagTagBases p7_5Stock 0x4b14a 0x2d0d2 4) 3 p7_5Data
def p7_5Check := dagCheckNode p7_5Mask p7_5Goal none (dagKnownCloses p7_5Goal p7_5Cuts) 2 p7_5States p7_5Moves p7_5Links p7_5Sample p7_5Tags
def p7_5RootAt (token : Nat) : Bool :=
  let s := rootState p7_5Stock 3 token
  !dagAllowedRoot p7_5Witnesses s.2.1 || dagLocal p7_5Mask p7_5Goal none (dagKnownCloses p7_5Goal p7_5Cuts) s ||
  dagRef 2 p7_5States p7_5Moves p7_5Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_5RootAll_0 : treeBlock 0 32 p7_5RootAt = true := by decide +kernel
theorem p7_5RootAll : treeBlock 0 32 p7_5RootAt = true := p7_5RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_5NodeAll_0 : treeBlock 0 2 p7_5Check = true := by decide +kernel
theorem p7_5NodeAll : treeBlock 0 2 p7_5Check = true := p7_5NodeAll_0
theorem p7_5Roots : dagCheckRoots p7_5Mask p7_5Goal none (dagKnownCloses p7_5Goal p7_5Cuts) p7_5Witnesses (dagRef 2 p7_5States p7_5Moves p7_5Links 0) p7_5Stock 3 = true := p7_5RootAll
theorem p7_5Known : Known p7_5Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p3_5Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_5Lower : Lower p7_5Mask p7_5Stock p7_5Goal 4 := by
  apply lowerDag _ _ _ _ p7_5Autos _ _ _ p7_5Known _ p7_5Roots p7_5NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p7_5Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p7_21Mask : Word := 0x56b5
abbrev p7_21Goal : Word := targetWord &&& p7_21Mask
def p7_21Stock := projectDAGStock p7_21Mask sBase [0, 1, 2, 5, 7, 9]
def p7_21Fact : Bound := (p7_21Mask,p7_21Stock,5,p7_21Goal)
def p7_21Witnesses := unpackWitnesses p7_21Stock []
def p7_21Cuts : List Bound := [p7_5Fact]
def p7_21Links : DagLinks := dagLookupLinks 0x80e58a24081004 0xc1460a2e5103460fa07883a01b 7 3 10 3 0 4
def p7_21Data : Forest := fun i => decodeNode 3 13 0x5172881a407c03c01d00d8 i
def p7_21States := dagTrace p7_21Mask p7_21Stock 4 p7_21Data
def p7_21MoveCert : List (DagMoveRecord 256) := []
def p7_21Moves := dagMoves p7_21MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_21Autos : DagMovesOK p7_21Mask p7_21Goal 256 p7_21Moves := dagMovesOfCheck (by decide +kernel)
def p7_21Sample : DagSample := (0x1c0c020001207010001c0a028280407010300a00,9)
def p7_21Tags := dagTraceTags p7_21Mask 9 (dagTagBases p7_21Stock 0x1465cc6888a1 0x3a02604c4092a6 9) 4 p7_21Data
def p7_21Check := dagCheckNode p7_21Mask p7_21Goal none (dagKnownCloses p7_21Goal p7_21Cuts) 7 p7_21States p7_21Moves p7_21Links p7_21Sample p7_21Tags
def p7_21RootAt (token : Nat) : Bool :=
  let s := rootState p7_21Stock 4 token
  !dagAllowedRoot p7_21Witnesses s.2.1 || dagLocal p7_21Mask p7_21Goal none (dagKnownCloses p7_21Goal p7_21Cuts) s ||
  dagRef 7 p7_21States p7_21Moves p7_21Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_21RootAll_0 : treeBlock 0 64 p7_21RootAt = true := by decide +kernel
theorem p7_21RootAll : treeBlock 0 64 p7_21RootAt = true := p7_21RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_21NodeAll_0 : treeBlock 0 7 p7_21Check = true := by decide +kernel
theorem p7_21NodeAll : treeBlock 0 7 p7_21Check = true := p7_21NodeAll_0
theorem p7_21Roots : dagCheckRoots p7_21Mask p7_21Goal none (dagKnownCloses p7_21Goal p7_21Cuts) p7_21Witnesses (dagRef 7 p7_21States p7_21Moves p7_21Links 0) p7_21Stock 4 = true := p7_21RootAll
theorem p7_21Known : Known p7_21Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p7_5Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_21Lower : Lower p7_21Mask p7_21Stock p7_21Goal 5 := by
  apply lowerDag _ _ _ _ p7_21Autos _ _ _ p7_21Known _ p7_21Roots p7_21NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p7_21Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p19_5Mask : Word := 0x5000a5
abbrev p19_5Goal : Word := targetWord &&& p19_5Mask
def p19_5Stock := projectDAGStock p19_5Mask sBase [0, 1, 4, 5, 7]
def p19_5Fact : Bound := (p19_5Mask,p19_5Stock,4,p19_5Goal)
def p19_5Witnesses := unpackWitnesses p19_5Stock []
def p19_5Cuts : List Bound := [p3_5Fact]
def p19_5Links : DagLinks := dagLookupLinks 0x882 0x198b 4 2 5 2 0 3
def p19_5Data : Forest := fun i => decodeNode 1 6 0x996 i
def p19_5States := dagTrace p19_5Mask p19_5Stock 3 p19_5Data
def p19_5MoveCert : List (DagMoveRecord 256) := []
def p19_5Moves := dagMoves p19_5MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_5Autos : DagMovesOK p19_5Mask p19_5Goal 256 p19_5Moves := dagMovesOfCheck (by decide +kernel)
def p19_5Sample : DagSample := (0x28000a07010000a14,4)
def p19_5Tags := dagTraceTags p19_5Mask 4 (dagTagBases p19_5Stock 0x4b14a 0x2d0d2 4) 3 p19_5Data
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
theorem p19_5Known : Known p19_5Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p3_5Lower)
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

def p23_21Mask : Word := 0x15056b5
abbrev p23_21Goal : Word := targetWord &&& p23_21Mask
def p23_21Stock := projectDAGStock p23_21Mask sBase [0, 1, 2, 4, 5, 7, 9]
def p23_21Fact : Bound := (p23_21Mask,p23_21Stock,6,p23_21Goal)
def p23_21Witnesses := unpackWitnesses p23_21Stock []
def p23_21Cuts : List Bound := [p7_21Fact, p19_5Fact]
def p23_21Links : DagLinks := dagLookupLinks 0x9 0x37 2 1 6 1 0 2
def p23_21Data : Forest := fun i => decodeNode 1 7 0x6e i
def p23_21States := dagTrace p23_21Mask p23_21Stock 5 p23_21Data
def p23_21MoveCert : List (DagMoveRecord 256) := []
def p23_21Moves := dagMoves p23_21MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_21Autos : DagMovesOK p23_21Mask p23_21Goal 256 p23_21Moves := dagMovesOfCheck (by decide +kernel)
def p23_21Sample : DagSample := (0x7030040c070280a0a028000400010581207020000a14,10)
def p23_21Tags := dagTraceTags p23_21Mask 10 (dagTagBases p23_21Stock 0xc30f3027c001032 0x28646061002801951a 10) 5 p23_21Data
def p23_21Check := dagCheckNode p23_21Mask p23_21Goal none (dagKnownCloses p23_21Goal p23_21Cuts) 1 p23_21States p23_21Moves p23_21Links p23_21Sample p23_21Tags
def p23_21RootAt (token : Nat) : Bool :=
  let s := rootState p23_21Stock 5 token
  !dagAllowedRoot p23_21Witnesses s.2.1 || dagLocal p23_21Mask p23_21Goal none (dagKnownCloses p23_21Goal p23_21Cuts) s ||
  dagRef 1 p23_21States p23_21Moves p23_21Links 0 token s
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_21NodeAll_0 : treeBlock 0 1 p23_21Check = true := by decide +kernel
theorem p23_21NodeAll : treeBlock 0 1 p23_21Check = true := p23_21NodeAll_0
theorem p23_21Roots : dagCheckRoots p23_21Mask p23_21Goal none (dagKnownCloses p23_21Goal p23_21Cuts) p23_21Witnesses (dagRef 1 p23_21States p23_21Moves p23_21Links 0) p23_21Stock 5 = true := p23_21RootAll
theorem p23_21Known : Known p23_21Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p19_5Lower) p7_21Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_21Lower : Lower p23_21Mask p23_21Stock p23_21Goal 6 := by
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
    rcases h with rfl | rfl <;> decide +kernel

def p19_13Mask : Word := 0xd001ad
abbrev p19_13Goal : Word := targetWord &&& p19_13Mask
def p19_13Stock := projectDAGStock p19_13Mask sBase [0, 1, 4, 5, 7, 8]
def p19_13Fact : Bound := (p19_13Mask,p19_13Stock,5,p19_13Goal)
def p19_13Witnesses := unpackWitnesses p19_13Stock []
def p19_13Cuts : List Bound := [p19_5Fact]
def p19_13Links : DagLinks := dagLookupLinks 0x80e58a24081004 0xc1460a2e5103460fa07883a01b 7 3 10 3 0 4
def p19_13Data : Forest := fun i => decodeNode 3 13 0x5172881a407c03c01d00d8 i
def p19_13States := dagTrace p19_13Mask p19_13Stock 4 p19_13Data
def p19_13MoveCert : List (DagMoveRecord 256) := []
def p19_13Moves := dagMoves p19_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_13Autos : DagMovesOK p19_13Mask p19_13Goal 256 p19_13Moves := dagMovesOfCheck (by decide +kernel)
def p19_13Sample : DagSample := (0x2e16018001007010002e14028500407010580a00,9)
def p19_13Tags := dagTraceTags p19_13Mask 9 (dagTagBases p19_13Stock 0x1465cc6888a1 0x3a02604c4092a6 9) 4 p19_13Data
def p19_13Check := dagCheckNode p19_13Mask p19_13Goal none (dagKnownCloses p19_13Goal p19_13Cuts) 7 p19_13States p19_13Moves p19_13Links p19_13Sample p19_13Tags
def p19_13RootAt (token : Nat) : Bool :=
  let s := rootState p19_13Stock 4 token
  !dagAllowedRoot p19_13Witnesses s.2.1 || dagLocal p19_13Mask p19_13Goal none (dagKnownCloses p19_13Goal p19_13Cuts) s ||
  dagRef 7 p19_13States p19_13Moves p19_13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_13RootAll_0 : treeBlock 0 64 p19_13RootAt = true := by decide +kernel
theorem p19_13RootAll : treeBlock 0 64 p19_13RootAt = true := p19_13RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_13NodeAll_0 : treeBlock 0 7 p19_13Check = true := by decide +kernel
theorem p19_13NodeAll : treeBlock 0 7 p19_13Check = true := p19_13NodeAll_0
theorem p19_13Roots : dagCheckRoots p19_13Mask p19_13Goal none (dagKnownCloses p19_13Goal p19_13Cuts) p19_13Witnesses (dagRef 7 p19_13States p19_13Moves p19_13Links 0) p19_13Stock 4 = true := p19_13RootAll
theorem p19_13Known : Known p19_13Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p19_5Lower)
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
    rcases h with rfl <;> decide +kernel

def p19_29Mask : Word := 0x1d003bd
abbrev p19_29Goal : Word := targetWord &&& p19_29Mask
def p19_29Stock := projectDAGStock p19_29Mask sBase [0, 1, 4, 5, 7, 8, 9]
def p19_29Fact : Bound := (p19_29Mask,p19_29Stock,6,p19_29Goal)
def p19_29Witnesses := unpackWitnesses p19_29Stock []
def p19_29Cuts : List Bound := [p19_13Fact]
def p19_29Links : DagLinks := dagLookupLinks 0xd34d34c6da65924796383 0x301cbc7281c9ca231c70d1b2850d133430d083e10f403b 6 2 10 4 0 3
def p19_29Data : Forest := fun i => decodeNode 4 14 0x1c9c7201c7ca1b1c30d0f2820d0b3410d043e00f403b0 i
def p19_29States := dagTrace p19_29Mask p19_29Stock 5 p19_29Data
def p19_29MoveCert : List (DagMoveRecord 256) := []
def p19_29Moves := dagMoves p19_29MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_29Autos : DagMovesOK p19_29Mask p19_29Goal 256 p19_29Moves := dagMovesOfCheck (by decide +kernel)
def p19_29Sample : DagSample := (0x481c06000401c04000280004160101c0a14020002e18,10)
def p19_29Tags := dagTraceTags p19_29Mask 10 (dagTagBases p19_29Stock 0x10029859815a2162 0x2026045809001a915a 10) 5 p19_29Data
def p19_29Check := dagCheckNode p19_29Mask p19_29Goal none (dagKnownCloses p19_29Goal p19_29Cuts) 13 p19_29States p19_29Moves p19_29Links p19_29Sample p19_29Tags
def p19_29RootAt (token : Nat) : Bool :=
  let s := rootState p19_29Stock 5 token
  !dagAllowedRoot p19_29Witnesses s.2.1 || dagLocal p19_29Mask p19_29Goal none (dagKnownCloses p19_29Goal p19_29Cuts) s ||
  dagRef 13 p19_29States p19_29Moves p19_29Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_29RootAll_0 : treeBlock 0 64 p19_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_29RootAll_64 : treeBlock 64 64 p19_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_29RootAll_m1_0 : treeBlock 0 128 p19_29RootAt = true := @treeBlock_merge 0 64 64 p19_29RootAt p19_29RootAll_0 p19_29RootAll_64
theorem p19_29RootAll : treeBlock 0 128 p19_29RootAt = true := p19_29RootAll_m1_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_29NodeAll_0 : treeBlock 0 13 p19_29Check = true := by decide +kernel
theorem p19_29NodeAll : treeBlock 0 13 p19_29Check = true := p19_29NodeAll_0
theorem p19_29Roots : dagCheckRoots p19_29Mask p19_29Goal none (dagKnownCloses p19_29Goal p19_29Cuts) p19_29Witnesses (dagRef 13 p19_29States p19_29Moves p19_29Links 0) p19_29Stock 5 = true := p19_29RootAll
theorem p19_29Known : Known p19_29Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p19_13Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_29Lower : Lower p19_29Mask p19_29Stock p19_29Goal 6 := by
  apply lowerDag _ _ _ _ p19_29Autos _ _ _ p19_29Known _ p19_29Roots p19_29NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p19_29Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p7_13Mask : Word := 0x35ad
abbrev p7_13Goal : Word := targetWord &&& p7_13Mask
def p7_13Stock := projectDAGStock p7_13Mask sBase [0, 1, 2, 5, 7, 8]
def p7_13Fact : Bound := (p7_13Mask,p7_13Stock,5,p7_13Goal)
def p7_13Witnesses := unpackWitnesses p7_13Stock []
def p7_13Cuts : List Bound := [p7_5Fact]
def p7_13Links : DagLinks := dagLookupLinks 0x80e58a24081004 0xc1460a2e5103460fa07883a01b 7 3 10 3 0 4
def p7_13Data : Forest := fun i => decodeNode 3 13 0x5172881a407c03c01d00d8 i
def p7_13States := dagTrace p7_13Mask p7_13Stock 4 p7_13Data
def p7_13MoveCert : List (DagMoveRecord 256) := []
def p7_13Moves := dagMoves p7_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_13Autos : DagMovesOK p7_13Mask p7_13Goal 256 p7_13Moves := dagMovesOfCheck (by decide +kernel)
def p7_13Sample : DagSample := (0x1a0c018001007010001a0a028280407010300a00,9)
def p7_13Tags := dagTraceTags p7_13Mask 9 (dagTagBases p7_13Stock 0x1465cc6888a1 0x3a02604c4092a6 9) 4 p7_13Data
def p7_13Check := dagCheckNode p7_13Mask p7_13Goal none (dagKnownCloses p7_13Goal p7_13Cuts) 7 p7_13States p7_13Moves p7_13Links p7_13Sample p7_13Tags
def p7_13RootAt (token : Nat) : Bool :=
  let s := rootState p7_13Stock 4 token
  !dagAllowedRoot p7_13Witnesses s.2.1 || dagLocal p7_13Mask p7_13Goal none (dagKnownCloses p7_13Goal p7_13Cuts) s ||
  dagRef 7 p7_13States p7_13Moves p7_13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_13RootAll_0 : treeBlock 0 64 p7_13RootAt = true := by decide +kernel
theorem p7_13RootAll : treeBlock 0 64 p7_13RootAt = true := p7_13RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p7_13NodeAll_0 : treeBlock 0 7 p7_13Check = true := by decide +kernel
theorem p7_13NodeAll : treeBlock 0 7 p7_13Check = true := p7_13NodeAll_0
theorem p7_13Roots : dagCheckRoots p7_13Mask p7_13Goal none (dagKnownCloses p7_13Goal p7_13Cuts) p7_13Witnesses (dagRef 7 p7_13States p7_13Moves p7_13Links 0) p7_13Stock 4 = true := p7_13RootAll
theorem p7_13Known : Known p7_13Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p7_5Lower)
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

def p23_29Mask : Word := 0x1d077bd
abbrev p23_29Goal : Word := targetWord &&& p23_29Mask
def p23_29Stock := projectDAGStock p23_29Mask sBase [0, 1, 2, 4, 5, 7, 8, 9]
def p23_29Fact : Bound := (p23_29Mask,p23_29Stock,7,p23_29Goal)
def p23_29Witnesses := unpackWitnesses p23_29Stock []
def p23_29Cuts : List Bound := [p23_21Fact, p19_29Fact, p7_13Fact]
def p23_29Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p23_29Data : Forest := fun _ => (0,0)
def p23_29States := dagTrace p23_29Mask p23_29Stock 6 p23_29Data
def p23_29MoveCert : List (DagMoveRecord 256) := []
def p23_29Moves := dagMoves p23_29MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_29Autos : DagMovesOK p23_29Mask p23_29Goal 256 p23_29Moves := dagMovesOfCheck (by decide +kernel)
def p23_29Sample : DagSample := (0,0)
def p23_29Tags : Nat → List DagSignals := fun _ => []
def p23_29Check := dagCheckNode p23_29Mask p23_29Goal none (dagKnownCloses p23_29Goal p23_29Cuts) 0 p23_29States p23_29Moves p23_29Links p23_29Sample p23_29Tags
def p23_29RootAt (token : Nat) : Bool :=
  let s := rootState p23_29Stock 6 token
  !dagAllowedRoot p23_29Witnesses s.2.1 || dagLocal p23_29Mask p23_29Goal none (dagKnownCloses p23_29Goal p23_29Cuts) s ||
  dagRef 0 p23_29States p23_29Moves p23_29Links 0 token s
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
theorem p23_29NodeAll : treeBlock 0 0 p23_29Check = true := rfl
theorem p23_29Roots : dagCheckRoots p23_29Mask p23_29Goal none (dagKnownCloses p23_29Goal p23_29Cuts) p23_29Witnesses (dagRef 0 p23_29States p23_29Moves p23_29Links 0) p23_29Stock 6 = true := p23_29RootAll
theorem p23_29Known : Known p23_29Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p7_13Lower) p19_29Lower) p23_21Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p23_29Lower : Lower p23_29Mask p23_29Stock p23_29Goal 7 := by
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
    rcases h with rfl | rfl | rfl <;> decide +kernel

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

def p29_28Mask : Word := 0x1ce701c
abbrev p29_28Goal : Word := targetWord &&& p29_28Mask
def p29_28Stock := projectDAGStock p29_28Mask sBase [0, 2, 3, 4, 7, 8, 9]
def p29_28Fact : Bound := (p29_28Mask,p29_28Stock,6,p29_28Goal)
def p29_28Witnesses := unpackWitnesses p29_28Stock []
def p29_28Cuts : List Bound := [p25_28Fact]
def p29_28Links : DagLinks := dagLookupLinks 0xd34d34c6da65796383 0x5028a051207271440347050cca141a2628306841b442e803d 6 2 11 4 0 3
def p29_28Data : Forest := fun i => decodeNode 3 14 0x146c5101a3050d942068b14106843680ba01e8 i
def p29_28States := dagTrace p29_28Mask p29_28Stock 5 p29_28Data
def p29_28MoveCert : List (DagMoveRecord 256) := []
def p29_28Moves := dagMoves p29_28MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_28Autos : DagMovesOK p29_28Mask p29_28Goal 256 p29_28Moves := dagMovesOfCheck (by decide +kernel)
def p29_28Sample : DagSample := (0x10580411098482e12070602e160b8601a1209844040c,10)
def p29_28Tags := dagTraceTags p29_28Mask 10 (dagTagBases p29_28Stock 0x28313138e1c600400 0xa2173011608209301 10) 5 p29_28Data
def p29_28Check := dagCheckNode p29_28Mask p29_28Goal none (dagKnownCloses p29_28Goal p29_28Cuts) 11 p29_28States p29_28Moves p29_28Links p29_28Sample p29_28Tags
def p29_28RootAt (token : Nat) : Bool :=
  let s := rootState p29_28Stock 5 token
  !dagAllowedRoot p29_28Witnesses s.2.1 || dagLocal p29_28Mask p29_28Goal none (dagKnownCloses p29_28Goal p29_28Cuts) s ||
  dagRef 11 p29_28States p29_28Moves p29_28Links 0 token s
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
theorem p29_28NodeAll_0 : treeBlock 0 11 p29_28Check = true := by decide +kernel
theorem p29_28NodeAll : treeBlock 0 11 p29_28Check = true := p29_28NodeAll_0
theorem p29_28Roots : dagCheckRoots p29_28Mask p29_28Goal none (dagKnownCloses p29_28Goal p29_28Cuts) p29_28Witnesses (dagRef 11 p29_28States p29_28Moves p29_28Links 0) p29_28Stock 5 = true := p29_28RootAll
theorem p29_28Known : Known p29_28Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p25_28Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_28Lower : Lower p29_28Mask p29_28Stock p29_28Goal 6 := by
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
    rcases h with rfl <;> decide +kernel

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

def p25_29Mask : Word := 0x1de801d
abbrev p25_29Goal : Word := targetWord &&& p25_29Mask
def p25_29Stock := projectDAGStock p25_29Mask sBase [0, 3, 4, 5, 7, 8, 9]
def p25_29Fact : Bound := (p25_29Mask,p25_29Stock,6,p25_29Goal)
def p25_29Witnesses := unpackWitnesses p25_29Stock []
def p25_29Cuts : List Bound := [p25_28Fact, p24_25Fact]
def p25_29Links : DagLinks := dagLookupLinks 0x9 0x76 2 1 7 1 0 2
def p25_29Data : Forest := fun i => decodeNode 1 8 0xec i
def p25_29States := dagTrace p25_29Mask p25_29Stock 5 p25_29Data
def p25_29MoveCert : List (DagMoveRecord 256) := []
def p25_29Moves := dagMoves p25_29MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_29Autos : DagMovesOK p25_29Mask p25_29Goal 256 p25_29Moves := dagMovesOfCheck (by decide +kernel)
def p25_29Sample : DagSample := (0x2e16020500614010502e120984826110203c060f0103c0800018000400,13)
def p25_29Tags := dagTraceTags p25_29Mask 13 (dagTagBases p25_29Stock 0x30104071ff8003f0007 0x2392a242090004400180e3f 13) 5 p25_29Data
def p25_29Check := dagCheckNode p25_29Mask p25_29Goal none (dagKnownCloses p25_29Goal p25_29Cuts) 1 p25_29States p25_29Moves p25_29Links p25_29Sample p25_29Tags
def p25_29RootAt (token : Nat) : Bool :=
  let s := rootState p25_29Stock 5 token
  !dagAllowedRoot p25_29Witnesses s.2.1 || dagLocal p25_29Mask p25_29Goal none (dagKnownCloses p25_29Goal p25_29Cuts) s ||
  dagRef 1 p25_29States p25_29Moves p25_29Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_29RootAll_0 : treeBlock 0 64 p25_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_29RootAll_64 : treeBlock 64 64 p25_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_29RootAll_m1_0 : treeBlock 0 128 p25_29RootAt = true := @treeBlock_merge 0 64 64 p25_29RootAt p25_29RootAll_0 p25_29RootAll_64
theorem p25_29RootAll : treeBlock 0 128 p25_29RootAt = true := p25_29RootAll_m1_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_29NodeAll_0 : treeBlock 0 1 p25_29Check = true := by decide +kernel
theorem p25_29NodeAll : treeBlock 0 1 p25_29Check = true := p25_29NodeAll_0
theorem p25_29Roots : dagCheckRoots p25_29Mask p25_29Goal none (dagKnownCloses p25_29Goal p25_29Cuts) p25_29Witnesses (dagRef 1 p25_29States p25_29Moves p25_29Links 0) p25_29Stock 5 = true := p25_29RootAll
theorem p25_29Known : Known p25_29Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p24_25Lower) p25_28Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p25_29Lower : Lower p25_29Mask p25_29Stock p25_29Goal 6 := by
  apply lowerDag _ _ _ _ p25_29Autos _ _ _ p25_29Known _ p25_29Roots p25_29NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p25_29Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p28_29Mask : Word := 0x1def400
abbrev p28_29Goal : Word := targetWord &&& p28_29Mask
def p28_29Stock := projectDAGStock p28_29Mask sBase [2, 3, 4, 5, 7, 8, 9]
def p28_29Fact : Bound := (p28_29Mask,p28_29Stock,5,p28_29Goal)
def p28_29Witnesses := unpackWitnesses p28_29Stock []
def p28_29Cuts : List Bound := [p24_25Fact]
def p28_29Links : DagLinks := dagLookupLinks 0x9 0x66 2 1 7 1 0 2
def p28_29Data : Forest := fun i => decodeNode 1 8 0xcc i
def p28_29States := dagTrace p28_29Mask p28_29Stock 4 p28_29Data
def p28_29MoveCert : List (DagMoveRecord 256) := []
def p28_29Moves := dagMoves p28_29MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_29Autos : DagMovesOK p28_29Mask p28_29Goal 256 p28_29Moves := dagMovesOfCheck (by decide +kernel)
def p28_29Sample : DagSample := (0x70501a140b84826120703c1a0f070281a0a,8)
def p28_29Tags := dagTraceTags p28_29Mask 8 (dagTagBases p28_29Stock 0x3000cfc03c03 0x9a6500002010cf 8) 4 p28_29Data
def p28_29Check := dagCheckNode p28_29Mask p28_29Goal none (dagKnownCloses p28_29Goal p28_29Cuts) 1 p28_29States p28_29Moves p28_29Links p28_29Sample p28_29Tags
def p28_29RootAt (token : Nat) : Bool :=
  let s := rootState p28_29Stock 4 token
  !dagAllowedRoot p28_29Witnesses s.2.1 || dagLocal p28_29Mask p28_29Goal none (dagKnownCloses p28_29Goal p28_29Cuts) s ||
  dagRef 1 p28_29States p28_29Moves p28_29Links 0 token s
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
theorem p28_29NodeAll_0 : treeBlock 0 1 p28_29Check = true := by decide +kernel
theorem p28_29NodeAll : treeBlock 0 1 p28_29Check = true := p28_29NodeAll_0
theorem p28_29Roots : dagCheckRoots p28_29Mask p28_29Goal none (dagKnownCloses p28_29Goal p28_29Cuts) p28_29Witnesses (dagRef 1 p28_29States p28_29Moves p28_29Links 0) p28_29Stock 4 = true := p28_29RootAll
theorem p28_29Known : Known p28_29Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p24_25Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p28_29Lower : Lower p28_29Mask p28_29Stock p28_29Goal 5 := by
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
    rcases h with rfl <;> decide +kernel

def p29_29Mask : Word := 0x1def41d
abbrev p29_29Goal : Word := targetWord &&& p29_29Mask
def p29_29Stock := projectDAGStock p29_29Mask sBase [0, 2, 3, 4, 5, 7, 8, 9]
def p29_29Fact : Bound := (p29_29Mask,p29_29Stock,7,p29_29Goal)
def p29_29Witnesses := unpackWitnesses p29_29Stock []
def p29_29Cuts : List Bound := [p29_28Fact, p25_29Fact, p28_29Fact]
def p29_29Links : DagLinks := dagLookupLinks 0xcc61 0x58a16500ed 4 2 11 2 0 3
def p29_29Data : Forest := fun i => decodeNode 1 12 0xc516511da i
def p29_29States := dagTrace p29_29Mask p29_29Stock 6 p29_29Data
def p29_29MoveCert : List (DagMoveRecord 256) := []
def p29_29Moves := dagMoves p29_29MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_29Autos : DagMovesOK p29_29Mask p29_29Goal 256 p29_29Moves := dagMovesOfCheck (by decide +kernel)
def p29_29Sample : DagSample := (0x1c0c068300416010442e12098480800018001c18068482e140983c0400,13)
def p29_29Tags := dagTraceTags p29_29Mask 13 (dagTagBases p29_29Stock 0x80623c0006720a0e2b000061 0x86924b0c02000082020b030661 13) 6 p29_29Data
def p29_29Check := dagCheckNode p29_29Mask p29_29Goal none (dagKnownCloses p29_29Goal p29_29Cuts) 3 p29_29States p29_29Moves p29_29Links p29_29Sample p29_29Tags
def p29_29RootAt (token : Nat) : Bool :=
  let s := rootState p29_29Stock 6 token
  !dagAllowedRoot p29_29Witnesses s.2.1 || dagLocal p29_29Mask p29_29Goal none (dagKnownCloses p29_29Goal p29_29Cuts) s ||
  dagRef 3 p29_29States p29_29Moves p29_29Links 0 token s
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
theorem p29_29NodeAll_0 : treeBlock 0 3 p29_29Check = true := by decide +kernel
theorem p29_29NodeAll : treeBlock 0 3 p29_29Check = true := p29_29NodeAll_0
theorem p29_29Roots : dagCheckRoots p29_29Mask p29_29Goal none (dagKnownCloses p29_29Goal p29_29Cuts) p29_29Witnesses (dagRef 3 p29_29States p29_29Moves p29_29Links 0) p29_29Stock 6 = true := p29_29RootAll
theorem p29_29Known : Known p29_29Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p28_29Lower) p25_29Lower) p29_28Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p29_29Lower : Lower p29_29Mask p29_29Stock p29_29Goal 7 := by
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
    rcases h with rfl | rfl | rfl <;> decide +kernel

def p26_25Mask : Word := 0x19c8320
abbrev p26_25Goal : Word := targetWord &&& p26_25Mask
def p26_25Stock := projectDAGStock p26_25Mask sBase [1, 3, 4, 5, 8, 9]
def p26_25Fact : Bound := (p26_25Mask,p26_25Stock,5,p26_25Goal)
def p26_25Witnesses := unpackWitnesses p26_25Stock []
def p26_25Cuts : List Bound := [p24_25Fact]
def p26_25Links : DagLinks := dagLookupLinks 0x4080e58a24081004 0x7071b285ca103430f883610b801e 7 3 10 4 0 4
def p26_25Data : Forest := fun i => decodeNode 3 13 0x7365172881a40f806c02e00f0 i
def p26_25States := dagTrace p26_25Mask p26_25Stock 4 p26_25Data
def p26_25MoveCert : List (DagMoveRecord 256) := []
def p26_25Moves := dagMoves p26_25MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_25Autos : DagMovesOK p26_25Mask p26_25Goal 256 p26_25Moves := dagMovesOfCheck (by decide +kernel)
def p26_25Sample : DagSample := (0x1218040480a140b8480a0f0983c2e180b8502612,9)
def p26_25Tags := dagTraceTags p26_25Mask 9 (dagTagBases p26_25Stock 0x208a12d5197200 0x212a62809813d0 9) 4 p26_25Data
def p26_25Check := dagCheckNode p26_25Mask p26_25Goal none (dagKnownCloses p26_25Goal p26_25Cuts) 8 p26_25States p26_25Moves p26_25Links p26_25Sample p26_25Tags
def p26_25RootAt (token : Nat) : Bool :=
  let s := rootState p26_25Stock 4 token
  !dagAllowedRoot p26_25Witnesses s.2.1 || dagLocal p26_25Mask p26_25Goal none (dagKnownCloses p26_25Goal p26_25Cuts) s ||
  dagRef 8 p26_25States p26_25Moves p26_25Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_25RootAll_0 : treeBlock 0 64 p26_25RootAt = true := by decide +kernel
theorem p26_25RootAll : treeBlock 0 64 p26_25RootAt = true := p26_25RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_25NodeAll_0 : treeBlock 0 8 p26_25Check = true := by decide +kernel
theorem p26_25NodeAll : treeBlock 0 8 p26_25Check = true := p26_25NodeAll_0
theorem p26_25Roots : dagCheckRoots p26_25Mask p26_25Goal none (dagKnownCloses p26_25Goal p26_25Cuts) p26_25Witnesses (dagRef 8 p26_25States p26_25Moves p26_25Links 0) p26_25Stock 4 = true := p26_25RootAll
theorem p26_25Known : Known p26_25Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p24_25Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_25Lower : Lower p26_25Mask p26_25Stock p26_25Goal 5 := by
  apply lowerDag _ _ _ _ p26_25Autos _ _ _ p26_25Known _ p26_25Roots p26_25NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p26_25Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p30_25Mask : Word := 0x19ce720
abbrev p30_25Goal : Word := targetWord &&& p30_25Mask
def p30_25Stock := projectDAGStock p30_25Mask sBase [1, 2, 3, 4, 5, 8, 9]
def p30_25Fact : Bound := (p30_25Mask,p30_25Stock,6,p30_25Goal)
def p30_25Witnesses := unpackWitnesses p30_25Stock []
def p30_25Cuts : List Bound := [p26_25Fact]
def p30_25Links : DagLinks := dagLookupLinks 0xd34d34c6da65796383 0x5028a051207271440347050cca141a2628306841b442e803d 6 2 11 4 0 3
def p30_25Data : Forest := fun i => decodeNode 3 14 0x146c5101a3050d942068b14106843680ba01e8 i
def p30_25States := dagTrace p30_25Mask p30_25Stock 5 p30_25Data
def p30_25MoveCert : List (DagMoveRecord 256) := []
def p30_25Moves := dagMoves p30_25MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_25Autos : DagMovesOK p30_25Mask p30_25Goal 256 p30_25Moves := dagMovesOfCheck (by decide +kernel)
def p30_25Sample : DagSample := (0x28500a0f098482e12070602e140b8601a120983c0a0a,10)
def p30_25Tags := dagTraceTags p30_25Mask 10 (dagTagBases p30_25Stock 0x28313138e1c600400 0xa2173011608209301 10) 5 p30_25Data
def p30_25Check := dagCheckNode p30_25Mask p30_25Goal none (dagKnownCloses p30_25Goal p30_25Cuts) 11 p30_25States p30_25Moves p30_25Links p30_25Sample p30_25Tags
def p30_25RootAt (token : Nat) : Bool :=
  let s := rootState p30_25Stock 5 token
  !dagAllowedRoot p30_25Witnesses s.2.1 || dagLocal p30_25Mask p30_25Goal none (dagKnownCloses p30_25Goal p30_25Cuts) s ||
  dagRef 11 p30_25States p30_25Moves p30_25Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_25RootAll_0 : treeBlock 0 64 p30_25RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_25RootAll_64 : treeBlock 64 64 p30_25RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_25RootAll_m1_0 : treeBlock 0 128 p30_25RootAt = true := @treeBlock_merge 0 64 64 p30_25RootAt p30_25RootAll_0 p30_25RootAll_64
theorem p30_25RootAll : treeBlock 0 128 p30_25RootAt = true := p30_25RootAll_m1_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_25NodeAll_0 : treeBlock 0 11 p30_25Check = true := by decide +kernel
theorem p30_25NodeAll : treeBlock 0 11 p30_25Check = true := p30_25NodeAll_0
theorem p30_25Roots : dagCheckRoots p30_25Mask p30_25Goal none (dagKnownCloses p30_25Goal p30_25Cuts) p30_25Witnesses (dagRef 11 p30_25States p30_25Moves p30_25Links 0) p30_25Stock 5 = true := p30_25RootAll
theorem p30_25Known : Known p30_25Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p26_25Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_25Lower : Lower p30_25Mask p30_25Stock p30_25Goal 6 := by
  apply lowerDag _ _ _ _ p30_25Autos _ _ _ p30_25Known _ p30_25Roots p30_25NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p30_25Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p26_29Mask : Word := 0x1de83a0
abbrev p26_29Goal : Word := targetWord &&& p26_29Mask
def p26_29Stock := projectDAGStock p26_29Mask sBase [1, 3, 4, 5, 7, 8, 9]
def p26_29Fact : Bound := (p26_29Mask,p26_29Stock,6,p26_29Goal)
def p26_29Witnesses := unpackWitnesses p26_29Stock []
def p26_29Cuts : List Bound := [p26_25Fact, p24_28Fact]
def p26_29Links : DagLinks := dagLookupLinks 0x9 0x6e 2 1 7 1 0 2
def p26_29Data : Forest := fun i => decodeNode 1 8 0xdc i
def p26_29States := dagTrace p26_29Mask p26_29Stock 5 p26_29Data
def p26_29MoveCert : List (DagMoveRecord 256) := []
def p26_29Moves := dagMoves p26_29MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_29Autos : DagMovesOK p26_29Mask p26_29Goal 256 p26_29Moves := dagMovesOfCheck (by decide +kernel)
def p26_29Sample : DagSample := (0x1216040582e14028502e1209848121104044260f0283c12070401c0a07,13)
def p26_29Tags := dagTraceTags p26_29Mask 13 (dagTagBases p26_29Stock 0x30186730c78003f0007 0x4351a440001049400121a6f 13) 5 p26_29Data
def p26_29Check := dagCheckNode p26_29Mask p26_29Goal none (dagKnownCloses p26_29Goal p26_29Cuts) 1 p26_29States p26_29Moves p26_29Links p26_29Sample p26_29Tags
def p26_29RootAt (token : Nat) : Bool :=
  let s := rootState p26_29Stock 5 token
  !dagAllowedRoot p26_29Witnesses s.2.1 || dagLocal p26_29Mask p26_29Goal none (dagKnownCloses p26_29Goal p26_29Cuts) s ||
  dagRef 1 p26_29States p26_29Moves p26_29Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_29RootAll_0 : treeBlock 0 64 p26_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_29RootAll_64 : treeBlock 64 64 p26_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_29RootAll_m1_0 : treeBlock 0 128 p26_29RootAt = true := @treeBlock_merge 0 64 64 p26_29RootAt p26_29RootAll_0 p26_29RootAll_64
theorem p26_29RootAll : treeBlock 0 128 p26_29RootAt = true := p26_29RootAll_m1_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_29NodeAll_0 : treeBlock 0 1 p26_29Check = true := by decide +kernel
theorem p26_29NodeAll : treeBlock 0 1 p26_29Check = true := p26_29NodeAll_0
theorem p26_29Roots : dagCheckRoots p26_29Mask p26_29Goal none (dagKnownCloses p26_29Goal p26_29Cuts) p26_29Witnesses (dagRef 1 p26_29States p26_29Moves p26_29Links 0) p26_29Stock 5 = true := p26_29RootAll
theorem p26_29Known : Known p26_29Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p24_28Lower) p26_25Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p26_29Lower : Lower p26_29Mask p26_29Stock p26_29Goal 6 := by
  apply lowerDag _ _ _ _ p26_29Autos _ _ _ p26_29Known _ p26_29Roots p26_29NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p26_29Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p30_29Mask : Word := 0x1def7a0
abbrev p30_29Goal : Word := targetWord &&& p30_29Mask
def p30_29Stock := projectDAGStock p30_29Mask sBase [1, 2, 3, 4, 5, 7, 8, 9]
def p30_29Fact : Bound := (p30_29Mask,p30_29Stock,7,p30_29Goal)
def p30_29Witnesses := unpackWitnesses p30_29Stock []
def p30_29Cuts : List Bound := [p30_25Fact, p26_29Fact, p28_29Fact]
def p30_29Links : DagLinks := dagLookupLinks 0xcc61 0x58a16500dd 4 2 11 2 0 3
def p30_29Data : Forest := fun i => decodeNode 1 12 0xc516511ba i
def p30_29States := dagTrace p30_29Mask p30_29Stock 6 p30_29Data
def p30_29MoveCert : List (DagMoveRecord 256) := []
def p30_29Moves := dagMoves p30_29MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_29Autos : DagMovesOK p30_29Mask p30_29Goal 256 p30_29Moves := dagMovesOfCheck (by decide +kernel)
def p30_29Sample : DagSample := (0x1c0a068280a140283c2e120984812070401c1c18068482e16098440a07,13)
def p30_29Tags := dagTraceTags p30_29Mask 13 (dagTagBases p30_29Stock 0x806200cfe0020a0e2b000061 0x86924b0000601082020b030661 13) 6 p30_29Data
def p30_29Check := dagCheckNode p30_29Mask p30_29Goal none (dagKnownCloses p30_29Goal p30_29Cuts) 3 p30_29States p30_29Moves p30_29Links p30_29Sample p30_29Tags
def p30_29RootAt (token : Nat) : Bool :=
  let s := rootState p30_29Stock 6 token
  !dagAllowedRoot p30_29Witnesses s.2.1 || dagLocal p30_29Mask p30_29Goal none (dagKnownCloses p30_29Goal p30_29Cuts) s ||
  dagRef 3 p30_29States p30_29Moves p30_29Links 0 token s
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_29NodeAll_0 : treeBlock 0 3 p30_29Check = true := by decide +kernel
theorem p30_29NodeAll : treeBlock 0 3 p30_29Check = true := p30_29NodeAll_0
theorem p30_29Roots : dagCheckRoots p30_29Mask p30_29Goal none (dagKnownCloses p30_29Goal p30_29Cuts) p30_29Witnesses (dagRef 3 p30_29States p30_29Moves p30_29Links 0) p30_29Stock 6 = true := p30_29RootAll
theorem p30_29Known : Known p30_29Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p28_29Lower) p26_29Lower) p30_25Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p30_29Lower : Lower p30_29Mask p30_29Stock p30_29Goal 7 := by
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
    rcases h with rfl | rfl | rfl <;> decide +kernel

def p11_5Mask : Word := 0x280a5
abbrev p11_5Goal : Word := targetWord &&& p11_5Mask
def p11_5Stock := projectDAGStock p11_5Mask sBase [0, 1, 3, 5, 7]
def p11_5Fact : Bound := (p11_5Mask,p11_5Stock,4,p11_5Goal)
def p11_5Witnesses := unpackWitnesses p11_5Stock []
def p11_5Cuts : List Bound := [p3_5Fact]
def p11_5Links : DagLinks := dagLookupLinks 0x882 0x198b 4 2 5 2 0 3
def p11_5Data : Forest := fun i => decodeNode 1 6 0x996 i
def p11_5States := dagTrace p11_5Mask p11_5Stock 3 p11_5Data
def p11_5MoveCert : List (DagMoveRecord 256) := []
def p11_5Moves := dagMoves p11_5MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_5Autos : DagMovesOK p11_5Mask p11_5Goal 256 p11_5Moves := dagMovesOfCheck (by decide +kernel)
def p11_5Sample : DagSample := (0x28000a07010000a0f,4)
def p11_5Tags := dagTraceTags p11_5Mask 4 (dagTagBases p11_5Stock 0x4b14a 0x2d0d2 4) 3 p11_5Data
def p11_5Check := dagCheckNode p11_5Mask p11_5Goal none (dagKnownCloses p11_5Goal p11_5Cuts) 2 p11_5States p11_5Moves p11_5Links p11_5Sample p11_5Tags
def p11_5RootAt (token : Nat) : Bool :=
  let s := rootState p11_5Stock 3 token
  !dagAllowedRoot p11_5Witnesses s.2.1 || dagLocal p11_5Mask p11_5Goal none (dagKnownCloses p11_5Goal p11_5Cuts) s ||
  dagRef 2 p11_5States p11_5Moves p11_5Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_5RootAll_0 : treeBlock 0 32 p11_5RootAt = true := by decide +kernel
theorem p11_5RootAll : treeBlock 0 32 p11_5RootAt = true := p11_5RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_5NodeAll_0 : treeBlock 0 2 p11_5Check = true := by decide +kernel
theorem p11_5NodeAll : treeBlock 0 2 p11_5Check = true := p11_5NodeAll_0
theorem p11_5Roots : dagCheckRoots p11_5Mask p11_5Goal none (dagKnownCloses p11_5Goal p11_5Cuts) p11_5Witnesses (dagRef 2 p11_5States p11_5Moves p11_5Links 0) p11_5Stock 3 = true := p11_5RootAll
theorem p11_5Known : Known p11_5Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p3_5Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_5Lower : Lower p11_5Mask p11_5Stock p11_5Goal 4 := by
  apply lowerDag _ _ _ _ p11_5Autos _ _ _ p11_5Known _ p11_5Roots p11_5NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p11_5Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p15_13Mask : Word := 0x6b5ad
abbrev p15_13Goal : Word := targetWord &&& p15_13Mask
def p15_13Stock := projectDAGStock p15_13Mask sBase [0, 1, 2, 3, 5, 7, 8]
def p15_13Fact : Bound := (p15_13Mask,p15_13Stock,6,p15_13Goal)
def p15_13Witnesses := unpackWitnesses p15_13Stock []
def p15_13Cuts : List Bound := [p7_13Fact, p11_5Fact]
def p15_13Links : DagLinks := dagLookupLinks 0x9 0x37 2 1 6 1 0 2
def p15_13Data : Forest := fun i => decodeNode 1 7 0x6e i
def p15_13States := dagTrace p15_13Mask p15_13Stock 5 p15_13Data
def p15_13MoveCert : List (DagMoveRecord 256) := []
def p15_13Moves := dagMoves p15_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_13Autos : DagMovesOK p15_13Mask p15_13Goal 256 p15_13Moves := dagMovesOfCheck (by decide +kernel)
def p15_13Sample : DagSample := (0x6830040c068280a0a028000400010441007018000a0f,10)
def p15_13Tags := dagTraceTags p15_13Mask 10 (dagTagBases p15_13Stock 0xc30f3027c001032 0x28646061002801951a 10) 5 p15_13Data
def p15_13Check := dagCheckNode p15_13Mask p15_13Goal none (dagKnownCloses p15_13Goal p15_13Cuts) 1 p15_13States p15_13Moves p15_13Links p15_13Sample p15_13Tags
def p15_13RootAt (token : Nat) : Bool :=
  let s := rootState p15_13Stock 5 token
  !dagAllowedRoot p15_13Witnesses s.2.1 || dagLocal p15_13Mask p15_13Goal none (dagKnownCloses p15_13Goal p15_13Cuts) s ||
  dagRef 1 p15_13States p15_13Moves p15_13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_13RootAll_0 : treeBlock 0 64 p15_13RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_13RootAll_64 : treeBlock 64 64 p15_13RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_13RootAll_m1_0 : treeBlock 0 128 p15_13RootAt = true := @treeBlock_merge 0 64 64 p15_13RootAt p15_13RootAll_0 p15_13RootAll_64
theorem p15_13RootAll : treeBlock 0 128 p15_13RootAt = true := p15_13RootAll_m1_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_13NodeAll_0 : treeBlock 0 1 p15_13Check = true := by decide +kernel
theorem p15_13NodeAll : treeBlock 0 1 p15_13Check = true := p15_13NodeAll_0
theorem p15_13Roots : dagCheckRoots p15_13Mask p15_13Goal none (dagKnownCloses p15_13Goal p15_13Cuts) p15_13Witnesses (dagRef 1 p15_13States p15_13Moves p15_13Links 0) p15_13Stock 5 = true := p15_13RootAll
theorem p15_13Known : Known p15_13Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p11_5Lower) p7_13Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_13Lower : Lower p15_13Mask p15_13Stock p15_13Goal 6 := by
  apply lowerDag _ _ _ _ p15_13Autos _ _ _ p15_13Known _ p15_13Roots p15_13NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p15_13Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def p11_21Mask : Word := 0xa82b5
abbrev p11_21Goal : Word := targetWord &&& p11_21Mask
def p11_21Stock := projectDAGStock p11_21Mask sBase [0, 1, 3, 5, 7, 9]
def p11_21Fact : Bound := (p11_21Mask,p11_21Stock,5,p11_21Goal)
def p11_21Witnesses := unpackWitnesses p11_21Stock []
def p11_21Cuts : List Bound := [p11_5Fact]
def p11_21Links : DagLinks := dagLookupLinks 0x80e58a24081004 0xc1460a2e5103460fa07883a01b 7 3 10 3 0 4
def p11_21Data : Forest := fun i => decodeNode 3 13 0x5172881a407c03c01d00d8 i
def p11_21States := dagTrace p11_21Mask p11_21Stock 4 p11_21Data
def p11_21MoveCert : List (DagMoveRecord 256) := []
def p11_21Moves := dagMoves p11_21MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_21Autos : DagMovesOK p11_21Mask p11_21Goal 256 p11_21Moves := dagMovesOfCheck (by decide +kernel)
def p11_21Sample : DagSample := (0x261102000120701000260f0283c0407010440a00,9)
def p11_21Tags := dagTraceTags p11_21Mask 9 (dagTagBases p11_21Stock 0x1465cc6888a1 0x3a02604c4092a6 9) 4 p11_21Data
def p11_21Check := dagCheckNode p11_21Mask p11_21Goal none (dagKnownCloses p11_21Goal p11_21Cuts) 7 p11_21States p11_21Moves p11_21Links p11_21Sample p11_21Tags
def p11_21RootAt (token : Nat) : Bool :=
  let s := rootState p11_21Stock 4 token
  !dagAllowedRoot p11_21Witnesses s.2.1 || dagLocal p11_21Mask p11_21Goal none (dagKnownCloses p11_21Goal p11_21Cuts) s ||
  dagRef 7 p11_21States p11_21Moves p11_21Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_21RootAll_0 : treeBlock 0 64 p11_21RootAt = true := by decide +kernel
theorem p11_21RootAll : treeBlock 0 64 p11_21RootAt = true := p11_21RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_21NodeAll_0 : treeBlock 0 7 p11_21Check = true := by decide +kernel
theorem p11_21NodeAll : treeBlock 0 7 p11_21Check = true := p11_21NodeAll_0
theorem p11_21Roots : dagCheckRoots p11_21Mask p11_21Goal none (dagKnownCloses p11_21Goal p11_21Cuts) p11_21Witnesses (dagRef 7 p11_21States p11_21Moves p11_21Links 0) p11_21Stock 4 = true := p11_21RootAll
theorem p11_21Known : Known p11_21Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p11_5Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_21Lower : Lower p11_21Mask p11_21Stock p11_21Goal 5 := by
  apply lowerDag _ _ _ _ p11_21Autos _ _ _ p11_21Known _ p11_21Roots p11_21NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p11_21Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p11_29Mask : Word := 0xe83bd
abbrev p11_29Goal : Word := targetWord &&& p11_29Mask
def p11_29Stock := projectDAGStock p11_29Mask sBase [0, 1, 3, 5, 7, 8, 9]
def p11_29Fact : Bound := (p11_29Mask,p11_29Stock,6,p11_29Goal)
def p11_29Witnesses := unpackWitnesses p11_29Stock []
def p11_29Cuts : List Bound := [p11_21Fact]
def p11_29Links : DagLinks := dagLookupLinks 0xd34d34c6da65924796383 0x301cbc7281c9ca231c70d1b2850d133430d085e117405b 6 2 10 4 0 3
def p11_29Data : Forest := fun i => decodeNode 4 14 0x1c9c7201c7ca1b1c30d0f2820d0b3410d045e017405b0 i
def p11_29States := dagTrace p11_29Mask p11_29Stock 5 p11_29Data
def p11_29MoveCert : List (DagMoveRecord 256) := []
def p11_29Moves := dagMoves p11_29MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_29Autos : DagMovesOK p11_29Mask p11_29Goal 256 p11_29Moves := dagMovesOfCheck (by decide +kernel)
def p11_29Sample : DagSample := (0x481c08000401c04000280004110101c0a0f018002612,10)
def p11_29Tags := dagTraceTags p11_29Mask 10 (dagTagBases p11_29Stock 0x69859815a2162 0x3012085809001a915a 10) 5 p11_29Data
def p11_29Check := dagCheckNode p11_29Mask p11_29Goal none (dagKnownCloses p11_29Goal p11_29Cuts) 13 p11_29States p11_29Moves p11_29Links p11_29Sample p11_29Tags
def p11_29RootAt (token : Nat) : Bool :=
  let s := rootState p11_29Stock 5 token
  !dagAllowedRoot p11_29Witnesses s.2.1 || dagLocal p11_29Mask p11_29Goal none (dagKnownCloses p11_29Goal p11_29Cuts) s ||
  dagRef 13 p11_29States p11_29Moves p11_29Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_29RootAll_0 : treeBlock 0 64 p11_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_29RootAll_64 : treeBlock 64 64 p11_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_29RootAll_m1_0 : treeBlock 0 128 p11_29RootAt = true := @treeBlock_merge 0 64 64 p11_29RootAt p11_29RootAll_0 p11_29RootAll_64
theorem p11_29RootAll : treeBlock 0 128 p11_29RootAt = true := p11_29RootAll_m1_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_29NodeAll_0 : treeBlock 0 13 p11_29Check = true := by decide +kernel
theorem p11_29NodeAll : treeBlock 0 13 p11_29Check = true := p11_29NodeAll_0
theorem p11_29Roots : dagCheckRoots p11_29Mask p11_29Goal none (dagKnownCloses p11_29Goal p11_29Cuts) p11_29Witnesses (dagRef 13 p11_29States p11_29Moves p11_29Links 0) p11_29Stock 5 = true := p11_29RootAll
theorem p11_29Known : Known p11_29Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p11_21Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_29Lower : Lower p11_29Mask p11_29Stock p11_29Goal 6 := by
  apply lowerDag _ _ _ _ p11_29Autos _ _ _ p11_29Known _ p11_29Roots p11_29NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p11_29Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p15_29Mask : Word := 0xef7bd
abbrev p15_29Goal : Word := targetWord &&& p15_29Mask
def p15_29Stock := projectDAGStock p15_29Mask sBase [0, 1, 2, 3, 5, 7, 8, 9]
def p15_29Fact : Bound := (p15_29Mask,p15_29Stock,7,p15_29Goal)
def p15_29Witnesses := unpackWitnesses p15_29Stock []
def p15_29Cuts : List Bound := [p15_13Fact, p11_29Fact, p7_21Fact]
def p15_29Links : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p15_29Data : Forest := fun _ => (0,0)
def p15_29States := dagTrace p15_29Mask p15_29Stock 6 p15_29Data
def p15_29MoveCert : List (DagMoveRecord 256) := []
def p15_29Moves := dagMoves p15_29MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_29Autos : DagMovesOK p15_29Mask p15_29Goal 256 p15_29Moves := dagMovesOfCheck (by decide +kernel)
def p15_29Sample : DagSample := (0,0)
def p15_29Tags : Nat → List DagSignals := fun _ => []
def p15_29Check := dagCheckNode p15_29Mask p15_29Goal none (dagKnownCloses p15_29Goal p15_29Cuts) 0 p15_29States p15_29Moves p15_29Links p15_29Sample p15_29Tags
def p15_29RootAt (token : Nat) : Bool :=
  let s := rootState p15_29Stock 6 token
  !dagAllowedRoot p15_29Witnesses s.2.1 || dagLocal p15_29Mask p15_29Goal none (dagKnownCloses p15_29Goal p15_29Cuts) s ||
  dagRef 0 p15_29States p15_29Moves p15_29Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_29RootAll_0 : treeBlock 0 64 p15_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_29RootAll_64 : treeBlock 64 64 p15_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_29RootAll_128 : treeBlock 128 64 p15_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_29RootAll_192 : treeBlock 192 64 p15_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_29RootAll_m1_0 : treeBlock 0 128 p15_29RootAt = true := @treeBlock_merge 0 64 64 p15_29RootAt p15_29RootAll_0 p15_29RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_29RootAll_m1_128 : treeBlock 128 128 p15_29RootAt = true := @treeBlock_merge 128 64 64 p15_29RootAt p15_29RootAll_128 p15_29RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_29RootAll_m2_0 : treeBlock 0 256 p15_29RootAt = true := @treeBlock_merge 0 128 128 p15_29RootAt p15_29RootAll_m1_0 p15_29RootAll_m1_128
theorem p15_29RootAll : treeBlock 0 256 p15_29RootAt = true := p15_29RootAll_m2_0
theorem p15_29NodeAll : treeBlock 0 0 p15_29Check = true := rfl
theorem p15_29Roots : dagCheckRoots p15_29Mask p15_29Goal none (dagKnownCloses p15_29Goal p15_29Cuts) p15_29Witnesses (dagRef 0 p15_29States p15_29Moves p15_29Links 0) p15_29Stock 6 = true := p15_29RootAll
theorem p15_29Known : Known p15_29Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p7_21Lower) p11_29Lower) p15_13Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p15_29Lower : Lower p15_29Mask p15_29Stock p15_29Goal 7 := by
  apply lowerDag _ _ _ _ p15_29Autos _ _ _ p15_29Known _ p15_29Roots p15_29NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p15_29Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel

def p27_21Mask : Word := 0x15a82b5
abbrev p27_21Goal : Word := targetWord &&& p27_21Mask
def p27_21Stock := projectDAGStock p27_21Mask sBase [0, 1, 3, 4, 5, 7, 9]
def p27_21Fact : Bound := (p27_21Mask,p27_21Stock,6,p27_21Goal)
def p27_21Witnesses := unpackWitnesses p27_21Stock []
def p27_21Cuts : List Bound := [p11_21Fact, p19_5Fact]
def p27_21Links : DagLinks := dagLookupLinks 0x9 0x37 2 1 6 1 0 2
def p27_21Data : Forest := fun i => decodeNode 1 7 0x6e i
def p27_21States := dagTrace p27_21Mask p27_21Stock 5 p27_21Data
def p27_21MoveCert : List (DagMoveRecord 256) := []
def p27_21Moves := dagMoves p27_21MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_21Autos : DagMovesOK p27_21Mask p27_21Goal 256 p27_21Moves := dagMovesOfCheck (by decide +kernel)
def p27_21Sample : DagSample := (0x984404110983c0a0f028000400010581207020000a14,10)
def p27_21Tags := dagTraceTags p27_21Mask 10 (dagTagBases p27_21Stock 0xc30f3027c001032 0x28646061002801951a 10) 5 p27_21Data
def p27_21Check := dagCheckNode p27_21Mask p27_21Goal none (dagKnownCloses p27_21Goal p27_21Cuts) 1 p27_21States p27_21Moves p27_21Links p27_21Sample p27_21Tags
def p27_21RootAt (token : Nat) : Bool :=
  let s := rootState p27_21Stock 5 token
  !dagAllowedRoot p27_21Witnesses s.2.1 || dagLocal p27_21Mask p27_21Goal none (dagKnownCloses p27_21Goal p27_21Cuts) s ||
  dagRef 1 p27_21States p27_21Moves p27_21Links 0 token s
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_21NodeAll_0 : treeBlock 0 1 p27_21Check = true := by decide +kernel
theorem p27_21NodeAll : treeBlock 0 1 p27_21Check = true := p27_21NodeAll_0
theorem p27_21Roots : dagCheckRoots p27_21Mask p27_21Goal none (dagKnownCloses p27_21Goal p27_21Cuts) p27_21Witnesses (dagRef 1 p27_21States p27_21Moves p27_21Links 0) p27_21Stock 5 = true := p27_21RootAll
theorem p27_21Known : Known p27_21Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p19_5Lower) p11_21Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_21Lower : Lower p27_21Mask p27_21Stock p27_21Goal 6 := by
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
    rcases h with rfl | rfl <;> decide +kernel

def p27_25Mask : Word := 0x19c8339
abbrev p27_25Goal : Word := targetWord &&& p27_25Mask
def p27_25Stock := projectDAGStock p27_25Mask sBase [0, 1, 3, 4, 5, 8, 9]
def p27_25Fact : Bound := (p27_25Mask,p27_25Stock,6,p27_25Goal)
def p27_25Witnesses := unpackWitnesses p27_25Stock []
def p27_25Cuts : List Bound := [p26_25Fact]
def p27_25Links : DagLinks := dagLookupLinks 0xd34d34c6da65796383 0x5028a051207271440347050cca141a2628306841b842f003e 6 2 11 4 0 3
def p27_25Data : Forest := fun i => decodeNode 3 14 0x146c5101a3050d942068b14106843700bc01f0 i
def p27_25States := dagTrace p27_25Mask p27_25Stock 5 p27_25Data
def p27_25MoveCert : List (DagMoveRecord 256) := []
def p27_25Moves := dagMoves p27_25MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_25Autos : DagMovesOK p27_25Mask p27_25Goal 256 p27_25Moves := dagMovesOfCheck (by decide +kernel)
def p27_25Sample : DagSample := (0x28500a0f098482e12020602e140b86006120983c0a00,10)
def p27_25Tags := dagTraceTags p27_25Mask 10 (dagTagBases p27_25Stock 0x28313138e1c600001 0xa21730116082c0424 10) 5 p27_25Data
def p27_25Check := dagCheckNode p27_25Mask p27_25Goal none (dagKnownCloses p27_25Goal p27_25Cuts) 11 p27_25States p27_25Moves p27_25Links p27_25Sample p27_25Tags
def p27_25RootAt (token : Nat) : Bool :=
  let s := rootState p27_25Stock 5 token
  !dagAllowedRoot p27_25Witnesses s.2.1 || dagLocal p27_25Mask p27_25Goal none (dagKnownCloses p27_25Goal p27_25Cuts) s ||
  dagRef 11 p27_25States p27_25Moves p27_25Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_25RootAll_0 : treeBlock 0 64 p27_25RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_25RootAll_64 : treeBlock 64 64 p27_25RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_25RootAll_m1_0 : treeBlock 0 128 p27_25RootAt = true := @treeBlock_merge 0 64 64 p27_25RootAt p27_25RootAll_0 p27_25RootAll_64
theorem p27_25RootAll : treeBlock 0 128 p27_25RootAt = true := p27_25RootAll_m1_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_25NodeAll_0 : treeBlock 0 11 p27_25Check = true := by decide +kernel
theorem p27_25NodeAll : treeBlock 0 11 p27_25Check = true := p27_25NodeAll_0
theorem p27_25Roots : dagCheckRoots p27_25Mask p27_25Goal none (dagKnownCloses p27_25Goal p27_25Cuts) p27_25Witnesses (dagRef 11 p27_25States p27_25Moves p27_25Links 0) p27_25Stock 5 = true := p27_25RootAll
theorem p27_25Known : Known p27_25Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p26_25Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_25Lower : Lower p27_25Mask p27_25Stock p27_25Goal 6 := by
  apply lowerDag _ _ _ _ p27_25Autos _ _ _ p27_25Known _ p27_25Roots p27_25NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p27_25Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p27_28Mask : Word := 0x1ce039c
abbrev p27_28Goal : Word := targetWord &&& p27_28Mask
def p27_28Stock := projectDAGStock p27_28Mask sBase [0, 1, 3, 4, 7, 8, 9]
def p27_28Fact : Bound := (p27_28Mask,p27_28Stock,6,p27_28Goal)
def p27_28Witnesses := unpackWitnesses p27_28Stock []
def p27_28Cuts : List Bound := [p25_28Fact]
def p27_28Links : DagLinks := dagLookupLinks 0xd34d34c6da65796383 0x5028a051207271440347050cca141a2628306841b442e803d 6 2 11 4 0 3
def p27_28Data : Forest := fun i => decodeNode 3 14 0x146c5101a3050d942068b14106843680ba01e8 i
def p27_28States := dagTrace p27_28Mask p27_28Stock 5 p27_28Data
def p27_28MoveCert : List (DagMoveRecord 256) := []
def p27_28Moves := dagMoves p27_28MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_28Autos : DagMovesOK p27_28Mask p27_28Goal 256 p27_28Moves := dagMovesOfCheck (by decide +kernel)
def p27_28Sample : DagSample := (0x10580411098482e12048602e160b8601012098440407,10)
def p27_28Tags := dagTraceTags p27_28Mask 10 (dagTagBases p27_28Stock 0x28313138e1c600400 0xa2173011608209301 10) 5 p27_28Data
def p27_28Check := dagCheckNode p27_28Mask p27_28Goal none (dagKnownCloses p27_28Goal p27_28Cuts) 11 p27_28States p27_28Moves p27_28Links p27_28Sample p27_28Tags
def p27_28RootAt (token : Nat) : Bool :=
  let s := rootState p27_28Stock 5 token
  !dagAllowedRoot p27_28Witnesses s.2.1 || dagLocal p27_28Mask p27_28Goal none (dagKnownCloses p27_28Goal p27_28Cuts) s ||
  dagRef 11 p27_28States p27_28Moves p27_28Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_28RootAll_0 : treeBlock 0 64 p27_28RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_28RootAll_64 : treeBlock 64 64 p27_28RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_28RootAll_m1_0 : treeBlock 0 128 p27_28RootAt = true := @treeBlock_merge 0 64 64 p27_28RootAt p27_28RootAll_0 p27_28RootAll_64
theorem p27_28RootAll : treeBlock 0 128 p27_28RootAt = true := p27_28RootAll_m1_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_28NodeAll_0 : treeBlock 0 11 p27_28Check = true := by decide +kernel
theorem p27_28NodeAll : treeBlock 0 11 p27_28Check = true := p27_28NodeAll_0
theorem p27_28Roots : dagCheckRoots p27_28Mask p27_28Goal none (dagKnownCloses p27_28Goal p27_28Cuts) p27_28Witnesses (dagRef 11 p27_28States p27_28Moves p27_28Links 0) p27_28Stock 5 = true := p27_28RootAll
theorem p27_28Known : Known p27_28Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p25_28Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_28Lower : Lower p27_28Mask p27_28Stock p27_28Goal 6 := by
  apply lowerDag _ _ _ _ p27_28Autos _ _ _ p27_28Known _ p27_28Roots p27_28NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p27_28Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p27_13Mask : Word := 0xd681ad
abbrev p27_13Goal : Word := targetWord &&& p27_13Mask
def p27_13Stock := projectDAGStock p27_13Mask sBase [0, 1, 3, 4, 5, 7, 8]
def p27_13Fact : Bound := (p27_13Mask,p27_13Stock,6,p27_13Goal)
def p27_13Witnesses := unpackWitnesses p27_13Stock []
def p27_13Cuts : List Bound := [p19_13Fact, p11_5Fact]
def p27_13Links : DagLinks := dagLookupLinks 0x9 0x3b 2 1 6 1 0 2
def p27_13Data : Forest := fun i => decodeNode 1 7 0x76 i
def p27_13States := dagTrace p27_13Mask p27_13Stock 5 p27_13Data
def p27_13MoveCert : List (DagMoveRecord 256) := []
def p27_13Moves := dagMoves p27_13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_13Autos : DagMovesOK p27_13Mask p27_13Goal 256 p27_13Moves := dagMovesOfCheck (by decide +kernel)
def p27_13Sample : DagSample := (0x10580a140b8442e0f028000400010441007018000a0f,10)
def p27_13Tags := dagTraceTags p27_13Mask 10 (dagTagBases p27_13Stock 0xa3173c00c901032 0xc686121300004961a 10) 5 p27_13Data
def p27_13Check := dagCheckNode p27_13Mask p27_13Goal none (dagKnownCloses p27_13Goal p27_13Cuts) 1 p27_13States p27_13Moves p27_13Links p27_13Sample p27_13Tags
def p27_13RootAt (token : Nat) : Bool :=
  let s := rootState p27_13Stock 5 token
  !dagAllowedRoot p27_13Witnesses s.2.1 || dagLocal p27_13Mask p27_13Goal none (dagKnownCloses p27_13Goal p27_13Cuts) s ||
  dagRef 1 p27_13States p27_13Moves p27_13Links 0 token s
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
theorem p27_13NodeAll_0 : treeBlock 0 1 p27_13Check = true := by decide +kernel
theorem p27_13NodeAll : treeBlock 0 1 p27_13Check = true := p27_13NodeAll_0
theorem p27_13Roots : dagCheckRoots p27_13Mask p27_13Goal none (dagKnownCloses p27_13Goal p27_13Cuts) p27_13Witnesses (dagRef 1 p27_13States p27_13Moves p27_13Links 0) p27_13Stock 5 = true := p27_13RootAll
theorem p27_13Known : Known p27_13Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p11_5Lower) p19_13Lower)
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
    rcases h with rfl | rfl <;> decide +kernel

def p11_25Mask : Word := 0xc8339
abbrev p11_25Goal : Word := targetWord &&& p11_25Mask
def p11_25Stock := projectDAGStock p11_25Mask sBase [0, 1, 3, 5, 8, 9]
def p11_25Fact : Bound := (p11_25Mask,p11_25Stock,4,p11_25Goal)
def p11_25Witnesses := unpackWitnesses p11_25Stock []
def p11_25Cuts : List Bound := []
def p11_25Links : DagLinks := dagLookupLinks 0x119 0x681d 3 1 6 2 0 2
def p11_25Data : Forest := fun i => decodeNode 1 7 0x28ba i
def p11_25States := dagTrace p11_25Mask p11_25Stock 3 p11_25Data
def p11_25MoveCert : List (DagMoveRecord 256) := []
def p11_25Moves := dagMoves p11_25MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_25Autos : DagMovesOK p11_25Mask p11_25Goal 256 p11_25Moves := dagMovesOfCheck (by decide +kernel)
def p11_25Sample : DagSample := (0x6120983c26120283c0600,5)
def p11_25Tags := dagTraceTags p11_25Mask 5 (dagTagBases p11_25Stock 0x145f801 0x19113051 5) 3 p11_25Data
def p11_25Check := dagCheckNode p11_25Mask p11_25Goal none (dagKnownCloses p11_25Goal p11_25Cuts) 2 p11_25States p11_25Moves p11_25Links p11_25Sample p11_25Tags
def p11_25RootAt (token : Nat) : Bool :=
  let s := rootState p11_25Stock 3 token
  !dagAllowedRoot p11_25Witnesses s.2.1 || dagLocal p11_25Mask p11_25Goal none (dagKnownCloses p11_25Goal p11_25Cuts) s ||
  dagRef 2 p11_25States p11_25Moves p11_25Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_25RootAll_0 : treeBlock 0 64 p11_25RootAt = true := by decide +kernel
theorem p11_25RootAll : treeBlock 0 64 p11_25RootAt = true := p11_25RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_25NodeAll_0 : treeBlock 0 2 p11_25Check = true := by decide +kernel
theorem p11_25NodeAll : treeBlock 0 2 p11_25Check = true := p11_25NodeAll_0
theorem p11_25Roots : dagCheckRoots p11_25Mask p11_25Goal none (dagKnownCloses p11_25Goal p11_25Cuts) p11_25Witnesses (dagRef 2 p11_25States p11_25Moves p11_25Links 0) p11_25Stock 3 = true := p11_25RootAll
theorem p11_25Known : Known p11_25Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_25Lower : Lower p11_25Mask p11_25Stock p11_25Goal 4 := by
  apply lowerDag _ _ _ _ p11_25Autos _ _ _ p11_25Known _ p11_25Roots p11_25NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p11_28Mask : Word := 0xe039c
abbrev p11_28Goal : Word := targetWord &&& p11_28Mask
def p11_28Stock := projectDAGStock p11_28Mask sBase [0, 1, 3, 7, 8, 9]
def p11_28Fact : Bound := (p11_28Mask,p11_28Stock,4,p11_28Goal)
def p11_28Witnesses := unpackWitnesses p11_28Stock []
def p11_28Cuts : List Bound := []
def p11_28Links : DagLinks := dagLookupLinks 0x119 0x681e 3 1 6 2 0 2
def p11_28Data : Forest := fun i => decodeNode 1 7 0x28bc i
def p11_28States := dagTrace p11_28Mask p11_28Stock 3 p11_28Data
def p11_28MoveCert : List (DagMoveRecord 256) := []
def p11_28Moves := dagMoves p11_28MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_28Autos : DagMovesOK p11_28Mask p11_28Goal 256 p11_28Moves := dagMovesOfCheck (by decide +kernel)
def p11_28Sample : DagSample := (0x1012098442612010441007,5)
def p11_28Tags := dagTraceTags p11_28Mask 5 (dagTagBases p11_28Stock 0x145f820 0x19113222 5) 3 p11_28Data
def p11_28Check := dagCheckNode p11_28Mask p11_28Goal none (dagKnownCloses p11_28Goal p11_28Cuts) 2 p11_28States p11_28Moves p11_28Links p11_28Sample p11_28Tags
def p11_28RootAt (token : Nat) : Bool :=
  let s := rootState p11_28Stock 3 token
  !dagAllowedRoot p11_28Witnesses s.2.1 || dagLocal p11_28Mask p11_28Goal none (dagKnownCloses p11_28Goal p11_28Cuts) s ||
  dagRef 2 p11_28States p11_28Moves p11_28Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_28RootAll_0 : treeBlock 0 64 p11_28RootAt = true := by decide +kernel
theorem p11_28RootAll : treeBlock 0 64 p11_28RootAt = true := p11_28RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_28NodeAll_0 : treeBlock 0 2 p11_28Check = true := by decide +kernel
theorem p11_28NodeAll : treeBlock 0 2 p11_28Check = true := p11_28NodeAll_0
theorem p11_28Roots : dagCheckRoots p11_28Mask p11_28Goal none (dagKnownCloses p11_28Goal p11_28Cuts) p11_28Witnesses (dagRef 2 p11_28States p11_28Moves p11_28Links 0) p11_28Stock 3 = true := p11_28RootAll
theorem p11_28Known : Known p11_28Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p11_28Lower : Lower p11_28Mask p11_28Stock p11_28Goal 4 := by
  apply lowerDag _ _ _ _ p11_28Autos _ _ _ p11_28Known _ p11_28Roots p11_28NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p19_25Mask : Word := 0x1900339
abbrev p19_25Goal : Word := targetWord &&& p19_25Mask
def p19_25Stock := projectDAGStock p19_25Mask sBase [0, 1, 4, 5, 8, 9]
def p19_25Fact : Bound := (p19_25Mask,p19_25Stock,4,p19_25Goal)
def p19_25Witnesses := unpackWitnesses p19_25Stock []
def p19_25Cuts : List Bound := []
def p19_25Links : DagLinks := dagLookupLinks 0x119 0x682d 3 1 6 2 0 2
def p19_25Data : Forest := fun i => decodeNode 1 7 0x28da i
def p19_25States := dagTrace p19_25Mask p19_25Stock 3 p19_25Data
def p19_25MoveCert : List (DagMoveRecord 256) := []
def p19_25Moves := dagMoves p19_25MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_25Autos : DagMovesOK p19_25Mask p19_25Goal 256 p19_25Moves := dagMovesOfCheck (by decide +kernel)
def p19_25Sample : DagSample := (0x8180b8502e18028500800,5)
def p19_25Tags := dagTraceTags p19_25Mask 5 (dagTagBases p19_25Stock 0x2805f801 0x22c13051 5) 3 p19_25Data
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

def p19_28Mask : Word := 0x1c0039c
abbrev p19_28Goal : Word := targetWord &&& p19_28Mask
def p19_28Stock := projectDAGStock p19_28Mask sBase [0, 1, 4, 7, 8, 9]
def p19_28Fact : Bound := (p19_28Mask,p19_28Stock,4,p19_28Goal)
def p19_28Witnesses := unpackWitnesses p19_28Stock []
def p19_28Cuts : List Bound := []
def p19_28Links : DagLinks := dagLookupLinks 0x119 0x682e 3 1 6 2 0 2
def p19_28Data : Forest := fun i => decodeNode 1 7 0x28dc i
def p19_28States := dagTrace p19_28Mask p19_28Stock 3 p19_28Data
def p19_28MoveCert : List (DagMoveRecord 256) := []
def p19_28Moves := dagMoves p19_28MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_28Autos : DagMovesOK p19_28Mask p19_28Goal 256 p19_28Moves := dagMovesOfCheck (by decide +kernel)
def p19_28Sample : DagSample := (0x12180b8582e18010581207,5)
def p19_28Tags := dagTraceTags p19_28Mask 5 (dagTagBases p19_28Stock 0x2805f820 0x22c13222 5) 3 p19_28Data
def p19_28Check := dagCheckNode p19_28Mask p19_28Goal none (dagKnownCloses p19_28Goal p19_28Cuts) 2 p19_28States p19_28Moves p19_28Links p19_28Sample p19_28Tags
def p19_28RootAt (token : Nat) : Bool :=
  let s := rootState p19_28Stock 3 token
  !dagAllowedRoot p19_28Witnesses s.2.1 || dagLocal p19_28Mask p19_28Goal none (dagKnownCloses p19_28Goal p19_28Cuts) s ||
  dagRef 2 p19_28States p19_28Moves p19_28Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_28RootAll_0 : treeBlock 0 64 p19_28RootAt = true := by decide +kernel
theorem p19_28RootAll : treeBlock 0 64 p19_28RootAt = true := p19_28RootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_28NodeAll_0 : treeBlock 0 2 p19_28Check = true := by decide +kernel
theorem p19_28NodeAll : treeBlock 0 2 p19_28Check = true := p19_28NodeAll_0
theorem p19_28Roots : dagCheckRoots p19_28Mask p19_28Goal none (dagKnownCloses p19_28Goal p19_28Cuts) p19_28Witnesses (dagRef 2 p19_28States p19_28Moves p19_28Links 0) p19_28Stock 3 = true := p19_28RootAll
theorem p19_28Known : Known p19_28Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p19_28Lower : Lower p19_28Mask p19_28Stock p19_28Goal 4 := by
  apply lowerDag _ _ _ _ p19_28Autos _ _ _ p19_28Known _ p19_28Roots p19_28NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p27_29Mask : Word := 0x1de83bd
abbrev p27_29Goal : Word := targetWord &&& p27_29Mask
def p27_29Stock := projectDAGStock p27_29Mask sBase [0, 1, 3, 4, 5, 7, 8, 9]
def p27_29Fact : Bound := (p27_29Mask,p27_29Stock,8,p27_29Goal)
def p27_29Witnesses := unpackWitnesses p27_29Stock []
def p27_29Cuts : List Bound := [p27_21Fact, p19_29Fact, p27_25Fact, p27_28Fact, p25_29Fact, p26_29Fact, p27_13Fact, p11_29Fact, p11_5Fact, p24_25Fact, p19_5Fact, p24_28Fact, p11_25Fact, p11_28Fact, p19_25Fact, p19_28Fact]
def p27_29Links : DagLinks := dagLookupLinks 0xdc83720dc83720dc83720dc83720dc83720dc07700dc036e1db076c0da87681d987660d983641d887601d803600d7875c1d7035a1d607561d583560d507521d4074e1d3834e0d3074a1d207461d183460d107421d083401cf873e0cf073c0ce87381cd87341cc87320cc83301cb872e0cb072c0ca87281c987241c887220c883220c883220c883220c883220c883220c883220c883220c883220c883220c883220c883220c883220c883220c883220c883220c883220c883220c883220c883220c883220c883220c883220c883220c883220c883220c8071e1c5930e4c28b081c10b021c006fc2be86f24bb8aee0bb82ee0bb82ee0bb82ee0bb82ee0bb82ee0bb82ee0bb82ee0bb82ec1ba86e24b692d62b506d02b386cc1b20ac61af92ba2ae82ba0ae82ba0ae82b81ad0aae3ab06a44a80a9e1a68a943a4868a4a18a860a182860a182860a182860a182860a182860a182860a182860a1067c49d127029b0a66399066219692524938a4a2910e421908242090824209082420908242090063e18f063a18e063618d063218b8a2a2898a22288061e1868a162848a0e283060a182060618089fe27e89f627d05f217b89ea27989e227789dc17609d617489ce2720dc237005be16e0db046a8da2467899c1660996164898e263058a1610d7e35e0d7045a8d62457895a2560554254854e252894054f093254b0d263490522147891a2460514244850e242890053f08f253c04ee13a0ce2334a0c662e98ae6289896624888e222888621e987621c886e21a885e6168856214884e210983e20e883620c88019 0x14a010a5008528042940394a628a480e5240429265148010a40085200429003948628a380e51c0428e6514601ca300e5180228c6514501ca280e5140228a66944620a231a510cd28862944334a199a50cca286c6942620a131a508cd28462942634a099a504ca2832693f3349fb1a4fd8aa7cc413c31ea000f4fccaa7863b3e3149e8094f24d2720213b6289d3144e40d26c651366289c18e4d40a26e639386299bb104d8c766803d356349a0084c80d264c693262a98b104bcc7a6603d3232a9798ecc4c52600252f934960084b98a25ac512c034948144a58a256639280289518e4ad8a654c412931d9380f4a18d24e021230349318a4880724cc69250349080e4900a24a62b243149100948c02244651210088e81a480c5238039206408f82046c0723c0691f3158f18a47004a3a0111c3348d8044680d235259196298c310c558822f259143298b18ac54c5228c51113148a31a44cc5225269113348819443d8a21c0690e92c86b14c3188612c410b92c84194c28c5612629086288298a4224d20e62906940829a0410ca206c690264080ca63fc13200098fe034800263fc131fc068fd3347c18e3f0cd1f6050fa6407cb143e18d1ee080f70287b3143d4cd1e8650f3334790143c5901e0c68ef634770203b80d1dac68ec3347581a3a98d1ce050e8040730143a58a1d0068e704073014394cd1c8068e53287100e38c0d1c2038e431c718143880d1c2050e06346f99a378cd1bb280db3406c99a3724d1b6680da9406c99a360cd5ae628d60126a99ab50c75a6628d293668994b424d99e66cce32866b14330cd596628ca01264b14b14ca19063cc793563496314c7188054c36346101a3040d181280be0405e01a2fe4d17c680bd9405e19a2ee4d974652b93355c18a2dc0496c66ab531d5a18a2ce4d96406cb1028583142bccd55c628ad01256314aa00a15603caa93554c962a0c714e054a533452020298d0146068a63345299a2880d148680a33345101a284c513a068a03294f98aa78c513a0509c0124d98a25c0d13466a993154c18a25c0d12c024953294a18a24c0492466a913144800923cca91c03c8a3284681a230cd1100508b9344549a21c0d113280889344381a21b0e10a0508462841994a08c750262a803143fe1c1f80a0fac687c3353d98e9e8c54f2628783363b81b1db0e0eac6c7403639e1c1ca4d8e206c7094c37b2c1b8d60da6986c3343582c1a8130d20806864033b14198d30ca6506404c31820189900c2c686034c2f99a178130ba0805c6342db14168d30b26685804c2b8141598d0aac50543402999a148100a20505094c27c9a1399009ac684c34c259a01281009206848628239941198a08a680446282199a10a53083268406401fb1a0f81307a0803c6281d9940e810072068386281b8200d98a06a0683464019b1a0c8d30626683004c178200b8ca05a0802c334158200a8d00520802863413b1409a5004b2682434c1199a08813042080206280f8200798d03a0801c6340db14068d0032080180ff0b87f0583f42a1f6140f7098778483b8221da100eb0787383837c1a1bc0c0dd0586d82835c1217e080be0385e8182ec0a16e0407f0183f0081f4020f600077 14 5 12 9 0 6
def p27_29Data : Forest := fun i => decodeNode 9 21 0x3144e8ca26ac512d32894194488cd2386691463488b1a4224d20a03ccf32a6718a3380499d268cd6286631432c0d196c52c66206318eb198d18a020c501e591952c4c5162024b1934583142bd8a15c068ae62954b102a4c7552c68a80105431a280c553c6289e0084f1942740213ac809a3154c18a26002130668970084bc962198a50cc428692c4298aa14c510ac688331441c9a208cd1046508262840c961fd8a4fec427f92c3f18a9f8c50fd2687c3143e4a01ecd00f66507b6343d3201c6530e00986c04c3581a1a8cd0d2668680283432019d8a0cec686602832b14190cd0c66506333431014189900c2c68616343001a17d8d0bc6685d0342e31a16d8a0b2068590402c014160ca0aa638530282981a1480a0a4c68513342899a1425009f2684d34026ca0130cd09866a4b3142580912ccd49463a4a3142549b124ca49126c473362399411d8a08c66a46314230091198a48a63c4593522496110c7088054446342181a10c0d085280419341f9a00fe5007c6683e9361e9948f0cd4766283b0121d99a8e8c74746283a9361c81b0e40a072c50383351c18a0e004870c523701e1bc9a8da4b06c6383602a1b19a0cccd064680313341801a0c0c505e6522e3151718a0b80a05c0242e3141699a8b0c54586282c034160090b0ca4566282b0121599a8a8c50540242a32a1480f0a00d04e6682693412c9a09250047268220341161c0840a042c50203291018e880c544062820c380f81407d8d03c66a1e31d0f18a878c503c66c1d0360e61c06d8d83606c1bc380d49b0680d835298196580c9ac064d3032668190580c82606410032c80186280c1a6060ca030098180400c32005d8d02e698173340b82605c1002ec68166280b1a6058cd02c098160280b31a0558a02a680153340a8200540a02b298149340a3200518d028698143400a02004c0d026c501232809314044d0022c5010334084a603e4d01ec800f6340782603c1001ec500e328070200340d01ac500c0400631402c0d016c800a634051a6028cd0140980a040051940241001266808040041a001c1000ec6806628034a00164d00a69805334028260141000ac50040400231a00c10006c6802628011a0004100021fe000fe0007e8003ec001ee000ef000770003b4001d6000e70006f800378001ba000db0006b8002fc0017c000bd0005d8002dc000fe0007e0003e8001ec000ee00 i
def p27_29States := dagTrace p27_29Mask p27_29Stock 7 p27_29Data
def p27_29MoveCert : List (DagMoveRecord 256) := []
def p27_29Moves := dagMoves p27_29MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29Autos : DagMovesOK p27_29Mask p27_29Goal 256 p27_29Moves := dagMovesOfCheck (by decide +kernel)
def p27_29Sample : DagSample := (0x811040500a120103c2607010602616028580616048480812028442e0f0b81c2e000980012000286026140105004120400010180b84408070181c0618098600400020001207028500612020600a0f0401c2e180180004070b84826110b858260f040481218010440a000281c0416098482e14,51)
def p27_29Tags := dagTraceTags p27_29Mask 51 (dagTagBases p27_29Stock 0x40042304808040c010010220a2e5007084b162805da0692111478072314848b60f01201436882010030848040001c20602010 0x8a61a09640a84811c0ec13aa045000602008121088200090018000e01000940214024020014098543180cc06c4a500c7663024 51) 7 p27_29Data
def p27_29Check := dagCheckNode p27_29Mask p27_29Goal none (dagKnownCloses p27_29Goal p27_29Cuts) 331 p27_29States p27_29Moves p27_29Links p27_29Sample p27_29Tags
def p27_29RootAt (token : Nat) : Bool :=
  let s := rootState p27_29Stock 7 token
  !dagAllowedRoot p27_29Witnesses s.2.1 || dagLocal p27_29Mask p27_29Goal none (dagKnownCloses p27_29Goal p27_29Cuts) s ||
  dagRef 331 p27_29States p27_29Moves p27_29Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29RootAll_0 : treeBlock 0 64 p27_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29RootAll_64 : treeBlock 64 64 p27_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29RootAll_128 : treeBlock 128 64 p27_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29RootAll_192 : treeBlock 192 64 p27_29RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29RootAll_m1_0 : treeBlock 0 128 p27_29RootAt = true := @treeBlock_merge 0 64 64 p27_29RootAt p27_29RootAll_0 p27_29RootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29RootAll_m1_128 : treeBlock 128 128 p27_29RootAt = true := @treeBlock_merge 128 64 64 p27_29RootAt p27_29RootAll_128 p27_29RootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29RootAll_m2_0 : treeBlock 0 256 p27_29RootAt = true := @treeBlock_merge 0 128 128 p27_29RootAt p27_29RootAll_m1_0 p27_29RootAll_m1_128
theorem p27_29RootAll : treeBlock 0 256 p27_29RootAt = true := p27_29RootAll_m2_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_0 : treeBlock 0 16 p27_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_16 : treeBlock 16 16 p27_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_32 : treeBlock 32 16 p27_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_48 : treeBlock 48 16 p27_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_64 : treeBlock 64 16 p27_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_80 : treeBlock 80 16 p27_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_96 : treeBlock 96 16 p27_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_112 : treeBlock 112 16 p27_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_128 : treeBlock 128 16 p27_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_144 : treeBlock 144 16 p27_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_160 : treeBlock 160 16 p27_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_176 : treeBlock 176 16 p27_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_192 : treeBlock 192 16 p27_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_208 : treeBlock 208 16 p27_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_224 : treeBlock 224 16 p27_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_240 : treeBlock 240 16 p27_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_256 : treeBlock 256 16 p27_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_272 : treeBlock 272 16 p27_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_288 : treeBlock 288 16 p27_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_304 : treeBlock 304 16 p27_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_320 : treeBlock 320 11 p27_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_m1_0 : treeBlock 0 32 p27_29Check = true := @treeBlock_merge 0 16 16 p27_29Check p27_29NodeAll_0 p27_29NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_m1_32 : treeBlock 32 32 p27_29Check = true := @treeBlock_merge 32 16 16 p27_29Check p27_29NodeAll_32 p27_29NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_m1_64 : treeBlock 64 32 p27_29Check = true := @treeBlock_merge 64 16 16 p27_29Check p27_29NodeAll_64 p27_29NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_m1_96 : treeBlock 96 32 p27_29Check = true := @treeBlock_merge 96 16 16 p27_29Check p27_29NodeAll_96 p27_29NodeAll_112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_m1_128 : treeBlock 128 32 p27_29Check = true := @treeBlock_merge 128 16 16 p27_29Check p27_29NodeAll_128 p27_29NodeAll_144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_m1_160 : treeBlock 160 32 p27_29Check = true := @treeBlock_merge 160 16 16 p27_29Check p27_29NodeAll_160 p27_29NodeAll_176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_m1_192 : treeBlock 192 32 p27_29Check = true := @treeBlock_merge 192 16 16 p27_29Check p27_29NodeAll_192 p27_29NodeAll_208
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_m1_224 : treeBlock 224 32 p27_29Check = true := @treeBlock_merge 224 16 16 p27_29Check p27_29NodeAll_224 p27_29NodeAll_240
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_m1_256 : treeBlock 256 32 p27_29Check = true := @treeBlock_merge 256 16 16 p27_29Check p27_29NodeAll_256 p27_29NodeAll_272
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_m1_288 : treeBlock 288 32 p27_29Check = true := @treeBlock_merge 288 16 16 p27_29Check p27_29NodeAll_288 p27_29NodeAll_304
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_m2_0 : treeBlock 0 64 p27_29Check = true := @treeBlock_merge 0 32 32 p27_29Check p27_29NodeAll_m1_0 p27_29NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_m2_64 : treeBlock 64 64 p27_29Check = true := @treeBlock_merge 64 32 32 p27_29Check p27_29NodeAll_m1_64 p27_29NodeAll_m1_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_m2_128 : treeBlock 128 64 p27_29Check = true := @treeBlock_merge 128 32 32 p27_29Check p27_29NodeAll_m1_128 p27_29NodeAll_m1_160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_m2_192 : treeBlock 192 64 p27_29Check = true := @treeBlock_merge 192 32 32 p27_29Check p27_29NodeAll_m1_192 p27_29NodeAll_m1_224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_m2_256 : treeBlock 256 64 p27_29Check = true := @treeBlock_merge 256 32 32 p27_29Check p27_29NodeAll_m1_256 p27_29NodeAll_m1_288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_m3_0 : treeBlock 0 128 p27_29Check = true := @treeBlock_merge 0 64 64 p27_29Check p27_29NodeAll_m2_0 p27_29NodeAll_m2_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_m3_128 : treeBlock 128 128 p27_29Check = true := @treeBlock_merge 128 64 64 p27_29Check p27_29NodeAll_m2_128 p27_29NodeAll_m2_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_m3_256 : treeBlock 256 75 p27_29Check = true := @treeBlock_merge 256 64 11 p27_29Check p27_29NodeAll_m2_256 p27_29NodeAll_320
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_m4_0 : treeBlock 0 256 p27_29Check = true := @treeBlock_merge 0 128 128 p27_29Check p27_29NodeAll_m3_0 p27_29NodeAll_m3_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29NodeAll_m5_0 : treeBlock 0 331 p27_29Check = true := @treeBlock_merge 0 256 75 p27_29Check p27_29NodeAll_m4_0 p27_29NodeAll_m3_256
theorem p27_29NodeAll : treeBlock 0 331 p27_29Check = true := p27_29NodeAll_m5_0
theorem p27_29Roots : dagCheckRoots p27_29Mask p27_29Goal none (dagKnownCloses p27_29Goal p27_29Cuts) p27_29Witnesses (dagRef 331 p27_29States p27_29Moves p27_29Links 0) p27_29Stock 7 = true := p27_29RootAll
theorem p27_29Known : Known p27_29Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p19_28Lower) p19_25Lower) p11_28Lower) p11_25Lower) p24_28Lower) p19_5Lower) p24_25Lower) p11_5Lower) p11_29Lower) p27_13Lower) p26_29Lower) p25_29Lower) p27_28Lower) p27_25Lower) p19_29Lower) p27_21Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p27_29Lower : Lower p27_29Mask p27_29Stock p27_29Goal 8 := by
  apply lowerDag _ _ _ _ p27_29Autos _ _ _ p27_29Known _ p27_29Roots p27_29NodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p27_29Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p31_29Mask : Word := 0x1def7bd
abbrev p31_29Goal : Word := targetWord &&& p31_29Mask
def p31_29Stock := projectDAGStock p31_29Mask sBase [0, 1, 2, 3, 4, 5, 7, 8, 9]
def p31_29Fact : Bound := (p31_29Mask,p31_29Stock,9,p31_29Goal)
def p31_29Witnesses := unpackWitnesses p31_29Stock []
def p31_29Cuts : List Bound := [p23_29Fact, p29_29Fact, p30_29Fact, p15_29Fact, p23_21Fact, p30_25Fact, p29_28Fact, p15_13Fact, p27_29Fact, p7_13Fact, p27_25Fact, p27_28Fact, p28_29Fact]
def p31_29Links : DagLinks := dagLookupLinks 0x3e01f00f807c03e01f00f807c03e01f00f807c03e01f00f807c03e01f00f807c03e01f00f807c03e01f00f807c03e01f00f807c03e01f00f807c03e01ef1f70fb47d83eb1f50fa47d03e71f30f947c83e31f10f883c41e20f08f78fbc1de0ef07783bc1dd1ed1f647b21d90ec0f54fa83d31e90f483a23d01e807403a01d00e78f387967cb0e5872c3943c73e3871c38e1c70e387187867c21e107083823be3de8ef07763bb0dd0ee47721b90dc86e43703b71da1ecc7643af3d786b875a3aa3d506a47521a81d29e943483a40d206903481a31d01e8033e39f0cf867c33e19e1ce8e7433a19a3cc8e643321981cc066032a7950ca0e4c7261921c9063cf1c38e0c7063831c18e0c7063831a38d0c51e247121890c486243121890c486243121872c296143065812c086043021810bf95fc2fa57b2bc95dcaea5732b895bcade16d2b595a4ad21690b485a42d03671b2958cab8f5b1ac95606ac54f7a6952ca925463a21508a8053979b1cd466833229814a5e503262928c8ca38f1a28c1458a267112879434a0cf0338093f8df84fa27c13d4de64f12780bbc5d0ee6272138c5c42db76c935c9aa4d32681b3898eec52619300d72eb72583abc55a4ac155128dd442a024f8a74934696449223cd16887441a1fd0f867843a21c4cd8a6753129754b0a535272925488a3f51d28d5460a2b513288542b811406a02500a8005 0x9b8084e0042700393701c9b8144e007270051380289c0144e24d26e039370289b8144de4d26a039369309918e4d40726a021349309918e4d404264039310109a3184c8ca2660213293498b144bc042600392f01c9801a4bc072606692f3289700c4b00725b2612931c9600e4b0042572612931c960084a4072500212b630949944a804253269286289300849c0724c039270349300e49ccd24c651250188e8144900a23d2611d31c9200848c0a240651219309018e488042440512033490b18480ca23e0211f0288e99a4798c23a6511c0108e01445807236039156308b19446c0a2360511931c8c318464ca2340511a01c8d014464ca232c51183308b81445c0a22c651166288a9984500a2280511031c89814420c72260690d31c8901a444c72240510d3288881a440cd2100510f3288381a43e4d20c0810d3288701a4364d2140810c3288581a4324d2140810b93485020420ca212069089348302041e5020c069043407f1a0414cd206650fe9408299a4130e1fd26cfd92c7cb1540ccda046550102a761943b4ca200638eb3347631a400ca1ff870fe6367cb14bf5881f866cfb31e7d00f3e7101e8038f89347bb143da4d1e6020f59347a1a03cc041e0680ea01c779943c8071dc668f131c7831abbd8a5dcc40ed3297618ebacc51d003cea340749943a00d1cc080e00407381a3940a1c1280e73347361c3824d9bf258db62a7299b390ca9c6054ce028678143880719a068ce634711943870e1c0c6cdb6296fb10378cd9ba63cdc01e6de20358071b5268d96286c49a354041af268d63406a808348d0198038d13286a00e340cd1a6638d263568b14b418819e652ce31d6698a32807998680cb3286501a3258d16e080c96286418e31c0d16a080c601c629942d010188c68bf3406231430ccd182038bd3406118e304ca178080bb3286019a3018817e66abe3295d98f2f4c517403cbc0125db1a2e404174068b9010599942e0d0170c40b73355b194accc796a628b201e5a0092cd90162020b2040588082b410160038af6344a0142bd8d15c668ab0285719a2a80a15b870ac93549c962518d95666caa03654815298d0150638a76344f99429d8d148650a20345361c2964d53d2589f6365219b2840d946054a2334508142830e13f26c9a6354f310274cd93806c9b01e4d49a26a50132038989344bc9a258ca12b8709493647b1aa4d8812466c910364800f23e4d11f8808e01c46ca0232501166508a64044b1a1f58a110c807c628439a02180d10ac807e6284219a20c10105298819404049a1fe500fd268783403b0261f6500f92687a34c390201ee500f46687104c3781a1e64d0f06807504c3701a1d0130e00806d0343bc9a1d8d00ea0987404039ca01c8cd0e209870040378261b8100da0686cf4435e211a9908d26846833433b1a9998a4cac405b3343218f18e4d0c4c82616203018f17c078bcc825d6292e31016ccd0b403c59f442c62115d908ac084550342a31a94d8a4a4c40480342880f1424d09ec824e6202698f13007896c824a62924b10120cd08e03c4663522b149118808663c370402131a9058a480c403c3401f80f0f98d47ac403c3341d98f0e807872c82386201b9a00d8c786a03c34f4419ca10c9908626843003417fa20ba5085ac842c334158210aa4d052c6a2862913b100980784b2802464111b148898804203c2094c0fca007a4d03acb01c6400db1a068d6032698183400b82c0581302a0681493409b1a048d30226801093407b1a0381301a0800c64005b1a028d30120980894003c9a018d300a098041fb018ed8086ec022f6000fb 13 4 12 9 0 5
def p31_29Data : Forest := fun i => decodeNode 9 21 0x12690b93483c98408041f6c60f60107b49a3d58a1e8668e93287480c3a64c1c8020dd6306c0083624d1aec50d63346599432c06196020c8028630143098c17e650bf0285eb182dcca16e050b5028558142898a13c6609e0284eb1424ccc12605092034438142100d0fe6687d9343d81a1ea4d0f3268779343b0201d80d0e9268739403901a1c8cd0d587069336349951a40a8d265065c383231b191880c866c6431e3200f193100c7268626283149a1864d0c0680600103000e178c70bac6a5c6292e310170ca4b863a5c3142e1a016cca0b60685b3342be1c158cd8ac6545602a2b19414b0e0a2c6c516202899b144c78a203c51c402849a13d8a09f2684e934269a01340409a0384b31c2531a9258a492c40493292498e924c5092680483282401a1218a08c638460342300e114ca088c50423342118e104ca080c403d3351e9948f4c507a0243d6341e01a0ec04076c40383351c1948e0c5070024386401b8200d80406c038356341999a0cb0e06326a313361881b0c40a862638306341761c0b64d45a66c2d02a1699a0b00a0598702b93615b100accd85606c2b01e15ca00a407053268289341399409f0e04d26c266201319b0980d84c03c26c401200e0925004728022328113200858d042c80203401001a0819003e6681f0400fca607a5003d2681e9400ec9a076500392681c9400d99a06e4d0346801a9340c1a006013030080189400b99a05c1302e0801704c0b0200580d02de8815c420ab21054d082a668156350a3148518802863c1493409b2084d8802663c1301e09b208498a424c40123340900f04bd102388411642088210440d022c6a1062908310040078212680f64107b1003cc781e03c0f641073148398801c6680e01e0731a8358a41ac400d31e06b1a8318a418c400c01e0631a82d880166680b31e0580f02d90414c400a3400518f02807815e880994204b21024d081206809f44044a102190810668080420449a01d8d40ec52076200380f01e5000cc8206629033100180780d2980594002c9a0159600ac8005634029ac014d300a68005058028260140d00b26804634021a6010d0009268036340182600c10006c8002634011a60081300528001934009a6004130023f6001db000dd8005ec001f600 i
def p31_29States := dagTrace p31_29Mask p31_29Stock 8 p31_29Data
def p31_29MoveCert : List (DagMoveRecord 256) := []
def p31_29Moves := dagMoves p31_29MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29Autos : DagMovesOK p31_29Mask p31_29Goal 256 p31_29Moves := dagMovesOfCheck (by decide +kernel)
def p31_29Sample : DagSample := (0xa18010600a12040580412040600a16018500414028440a0004848081201860040f04844080f0b80026070b81c26000281c26120b8501207020002e16020600a14018480a0f0b8480407010002e1809844260f018001007068481c1802828040c,43)
def p31_29Tags := dagTraceTags p31_29Mask 43 (dagTagBases p31_29Stock 0x620200081042818020501024826941244068b2529316bc2009c104285b82071900000000000c0000d2020800102420220 0xcd5680c4150451252709104000180689801028010000289090000002a0018000000000032d9c412280924c7402a621 43) 8 p31_29Data
def p31_29Check := dagCheckNode p31_29Mask p31_29Goal none (dagKnownCloses p31_29Goal p31_29Cuts) 313 p31_29States p31_29Moves p31_29Links p31_29Sample p31_29Tags
def p31_29RootAt (token : Nat) : Bool :=
  let s := rootState p31_29Stock 8 token
  !dagAllowedRoot p31_29Witnesses s.2.1 || dagLocal p31_29Mask p31_29Goal none (dagKnownCloses p31_29Goal p31_29Cuts) s ||
  dagRef 313 p31_29States p31_29Moves p31_29Links 0 token s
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29NodeAll_0 : treeBlock 0 16 p31_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29NodeAll_16 : treeBlock 16 16 p31_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29NodeAll_32 : treeBlock 32 16 p31_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29NodeAll_48 : treeBlock 48 16 p31_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29NodeAll_64 : treeBlock 64 16 p31_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29NodeAll_80 : treeBlock 80 16 p31_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29NodeAll_96 : treeBlock 96 16 p31_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29NodeAll_112 : treeBlock 112 16 p31_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29NodeAll_128 : treeBlock 128 16 p31_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29NodeAll_144 : treeBlock 144 16 p31_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29NodeAll_160 : treeBlock 160 16 p31_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29NodeAll_176 : treeBlock 176 16 p31_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29NodeAll_192 : treeBlock 192 16 p31_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29NodeAll_208 : treeBlock 208 16 p31_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29NodeAll_224 : treeBlock 224 16 p31_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29NodeAll_240 : treeBlock 240 16 p31_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29NodeAll_256 : treeBlock 256 16 p31_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29NodeAll_272 : treeBlock 272 16 p31_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29NodeAll_288 : treeBlock 288 16 p31_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29NodeAll_304 : treeBlock 304 9 p31_29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29NodeAll_m1_0 : treeBlock 0 32 p31_29Check = true := @treeBlock_merge 0 16 16 p31_29Check p31_29NodeAll_0 p31_29NodeAll_16
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29NodeAll_m1_32 : treeBlock 32 32 p31_29Check = true := @treeBlock_merge 32 16 16 p31_29Check p31_29NodeAll_32 p31_29NodeAll_48
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29NodeAll_m1_64 : treeBlock 64 32 p31_29Check = true := @treeBlock_merge 64 16 16 p31_29Check p31_29NodeAll_64 p31_29NodeAll_80
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29NodeAll_m1_96 : treeBlock 96 32 p31_29Check = true := @treeBlock_merge 96 16 16 p31_29Check p31_29NodeAll_96 p31_29NodeAll_112
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29NodeAll_m1_128 : treeBlock 128 32 p31_29Check = true := @treeBlock_merge 128 16 16 p31_29Check p31_29NodeAll_128 p31_29NodeAll_144
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29NodeAll_m1_160 : treeBlock 160 32 p31_29Check = true := @treeBlock_merge 160 16 16 p31_29Check p31_29NodeAll_160 p31_29NodeAll_176
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29NodeAll_m1_192 : treeBlock 192 32 p31_29Check = true := @treeBlock_merge 192 16 16 p31_29Check p31_29NodeAll_192 p31_29NodeAll_208
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29NodeAll_m1_224 : treeBlock 224 32 p31_29Check = true := @treeBlock_merge 224 16 16 p31_29Check p31_29NodeAll_224 p31_29NodeAll_240
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29NodeAll_m1_256 : treeBlock 256 32 p31_29Check = true := @treeBlock_merge 256 16 16 p31_29Check p31_29NodeAll_256 p31_29NodeAll_272
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29NodeAll_m1_288 : treeBlock 288 25 p31_29Check = true := @treeBlock_merge 288 16 9 p31_29Check p31_29NodeAll_288 p31_29NodeAll_304
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29NodeAll_m2_0 : treeBlock 0 64 p31_29Check = true := @treeBlock_merge 0 32 32 p31_29Check p31_29NodeAll_m1_0 p31_29NodeAll_m1_32
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29NodeAll_m2_64 : treeBlock 64 64 p31_29Check = true := @treeBlock_merge 64 32 32 p31_29Check p31_29NodeAll_m1_64 p31_29NodeAll_m1_96
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29NodeAll_m2_128 : treeBlock 128 64 p31_29Check = true := @treeBlock_merge 128 32 32 p31_29Check p31_29NodeAll_m1_128 p31_29NodeAll_m1_160
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29NodeAll_m2_192 : treeBlock 192 64 p31_29Check = true := @treeBlock_merge 192 32 32 p31_29Check p31_29NodeAll_m1_192 p31_29NodeAll_m1_224
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29NodeAll_m2_256 : treeBlock 256 57 p31_29Check = true := @treeBlock_merge 256 32 25 p31_29Check p31_29NodeAll_m1_256 p31_29NodeAll_m1_288
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29NodeAll_m3_0 : treeBlock 0 128 p31_29Check = true := @treeBlock_merge 0 64 64 p31_29Check p31_29NodeAll_m2_0 p31_29NodeAll_m2_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29NodeAll_m3_128 : treeBlock 128 128 p31_29Check = true := @treeBlock_merge 128 64 64 p31_29Check p31_29NodeAll_m2_128 p31_29NodeAll_m2_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29NodeAll_m4_0 : treeBlock 0 256 p31_29Check = true := @treeBlock_merge 0 128 128 p31_29Check p31_29NodeAll_m3_0 p31_29NodeAll_m3_128
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p31_29NodeAll_m5_0 : treeBlock 0 313 p31_29Check = true := @treeBlock_merge 0 256 57 p31_29Check p31_29NodeAll_m4_0 p31_29NodeAll_m2_256
theorem p31_29NodeAll : treeBlock 0 313 p31_29Check = true := p31_29NodeAll_m5_0
theorem p31_29Roots : dagCheckRoots p31_29Mask p31_29Goal none (dagKnownCloses p31_29Goal p31_29Cuts) p31_29Witnesses (dagRef 313 p31_29States p31_29Moves p31_29Links 0) p31_29Stock 8 = true := p31_29RootAll
theorem p31_29Known : Known p31_29Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p28_29Lower) p27_28Lower) p27_25Lower) p7_13Lower) p27_29Lower) p15_13Lower) p29_28Lower) p30_25Lower) p23_21Lower) p15_29Lower) p30_29Lower) p29_29Lower) p23_29Lower)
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def prootMask : Word := 0x1ffffff
abbrev prootGoal : Word := targetWord &&& prootMask
def prootStock := projectDAGStock prootMask sBase [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
def prootFact : Bound := (prootMask,prootStock,9,prootGoal)
def prootWitnesses := unpackWitnesses prootStock []
def prootCuts : List Bound := [p31_29Fact]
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
theorem prootKnown : Known prootCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p31_29Lower)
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

def exampleCircuit : Circuit := ⟨[⟨.and, [0, 7]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [1, 9]⟩, ⟨.not, [11]⟩, ⟨.or, [3, 13]⟩, ⟨.not, [12]⟩, ⟨.or, [15, 4]⟩, ⟨.or, [7, 16]⟩, ⟨.and, [14, 17]⟩], 18⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exactLower (C : PEqualNP.CircuitLowerBounds.Circuit) (hf : PEqualNP.MetaComplexity.FanInTwo C)
    (hr : PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24616067 (5 * i.val + j.val)) C) : 9 ≤ C.size := by
  let raw : List (BitVec 25) := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210]
  let target : BitVec 25 := 0x1779c83
  have lower : Lower (fullMask 25) (raw.map BitVec.toNat) target.toNat 9 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) prootLower
  exact promLower raw target 9 _ (by decide +kernel) (by decide +kernel) lower C hf hr

end PEqualNP.Outside.V_meta_124008__k9

open PEqualNP.Outside.V_meta_124008__k9 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_124008__k9 : (∃ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C ∧
  C.size ≤ 9 ∧
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24616067 (5 * i.val + j.val)) C) ∧
(∀ C : PEqualNP.CircuitLowerBounds.Circuit,
  PEqualNP.MetaComplexity.FanInTwo C →
  PEqualNP.MetaComplexity.NestedCover.ReadsBack 10 C →
  PEqualNP.Represents.Represents (fun (i : Fin 5) (j : Fin 5) => Nat.testBit 24616067 (5 * i.val + j.val)) C →
  9 ≤ C.size) := by
  refine ⟨⟨exampleCircuit, ?_, ?_, ?_, ?_⟩, fun C hf _ hr => exactLower C hf hr⟩
  · simp [exampleCircuit, PEqualNP.MetaComplexity.FanInTwo]
  · unfold PEqualNP.MetaComplexity.NestedCover.ReadsBack
    decide +kernel
  · decide +kernel
  · unfold PEqualNP.Represents.Represents
    decide +kernel
