import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.L_meta_121376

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


def sBase : List Word := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000, 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]
def targetWord : Word := 0xfffffffffffffffeffffffffffffffeefffffffffffffefefffeffeefefe0000

def p0a1a2a4a6aMask : Word := 0x1010000010100000000000000000000010100000101
abbrev p0a1a2a4a6aGoal : Word := targetWord &&& p0a1a2a4a6aMask
def p0a1a2a4a6aStock := projectDAGStock p0a1a2a4a6aMask sBase [3, 5, 7]
def p0a1a2a4a6aFact : Bound := (p0a1a2a4a6aMask,p0a1a2a4a6aStock,4,p0a1a2a4a6aGoal)
def p0a1a2a4a6aWitnesses := unpackWitnesses p0a1a2a4a6aStock [20512, 282632, 593928]
def p0a1a2a4a6aCuts : List Bound := []
def p0a1a2a4a6aLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p0a1a2a4a6aData : Forest := fun i => decodeNode 1 4 0xe i
def p0a1a2a4a6aStates := dagTrace p0a1a2a4a6aMask p0a1a2a4a6aStock 3 p0a1a2a4a6aData
def p0a1a2a4a6aMoveCert : List (DagMoveRecord 256) := []
def p0a1a2a4a6aMoves := dagMoves p0a1a2a4a6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2a4a6aAutos : DagMovesOK p0a1a2a4a6aMask p0a1a2a4a6aGoal 256 p0a1a2a4a6aMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a2a4a6aSample : DagSample := (0x402801088100a040a0402201028,6)
def p0a1a2a4a6aTags := dagTraceTags p0a1a2a4a6aMask 6 (dagTagBases p0a1a2a4a6aStock 0x36b5b 0x22311 6) 3 p0a1a2a4a6aData
def p0a1a2a4a6aCheck := dagCheckNode p0a1a2a4a6aMask p0a1a2a4a6aGoal none (dagKnownCloses p0a1a2a4a6aGoal p0a1a2a4a6aCuts) 1 p0a1a2a4a6aStates p0a1a2a4a6aMoves p0a1a2a4a6aLinks p0a1a2a4a6aSample p0a1a2a4a6aTags
def p0a1a2a4a6aRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a2a4a6aStock 3 token
  !dagAllowedRoot p0a1a2a4a6aWitnesses s.2.1 || dagLocal p0a1a2a4a6aMask p0a1a2a4a6aGoal none (dagKnownCloses p0a1a2a4a6aGoal p0a1a2a4a6aCuts) s ||
  dagRef 1 p0a1a2a4a6aStates p0a1a2a4a6aMoves p0a1a2a4a6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2a4a6aRootAll_0 : treeBlock 0 8 p0a1a2a4a6aRootAt = true := by decide +kernel
theorem p0a1a2a4a6aRootAll : treeBlock 0 8 p0a1a2a4a6aRootAt = true := p0a1a2a4a6aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2a4a6aNodeAll_0 : treeBlock 0 1 p0a1a2a4a6aCheck = true := by decide +kernel
theorem p0a1a2a4a6aNodeAll : treeBlock 0 1 p0a1a2a4a6aCheck = true := p0a1a2a4a6aNodeAll_0
theorem p0a1a2a4a6aRoots : dagCheckRoots p0a1a2a4a6aMask p0a1a2a4a6aGoal none (dagKnownCloses p0a1a2a4a6aGoal p0a1a2a4a6aCuts) p0a1a2a4a6aWitnesses (dagRef 1 p0a1a2a4a6aStates p0a1a2a4a6aMoves p0a1a2a4a6aLinks 0) p0a1a2a4a6aStock 3 = true := p0a1a2a4a6aRootAll
theorem p0a1a2a4a6aKnown : Known p0a1a2a4a6aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2a4a6aLower : Lower p0a1a2a4a6aMask p0a1a2a4a6aStock p0a1a2a4a6aGoal 4 := by
  apply lowerDag _ _ _ _ p0a1a2a4a6aAutos _ _ _ p0a1a2a4a6aKnown _ p0a1a2a4a6aRoots p0a1a2a4a6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a1a2a4aMask : Word := 0x10100000101000001010000010100000101000001010000010100000101
abbrev p0a1a2a4aGoal : Word := targetWord &&& p0a1a2a4aMask
def p0a1a2a4aStock := projectDAGStock p0a1a2a4aMask sBase [3, 5, 6, 7]
def p0a1a2a4aFact : Bound := (p0a1a2a4aMask,p0a1a2a4aStock,5,p0a1a2a4aGoal)
def p0a1a2a4aWitnesses := unpackWitnesses p0a1a2a4aStock [20512, 282632, 573472, 856072]
def p0a1a2a4aCuts : List Bound := [p0a1a2a4a6aFact]
def p0a1a2a4aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a1a2a4aData : Forest := fun _ => (0,0)
def p0a1a2a4aStates := dagTrace p0a1a2a4aMask p0a1a2a4aStock 4 p0a1a2a4aData
def p0a1a2a4aMoveCert : List (DagMoveRecord 256) := []
def p0a1a2a4aMoves := dagMoves p0a1a2a4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2a4aAutos : DagMovesOK p0a1a2a4aMask p0a1a2a4aGoal 256 p0a1a2a4aMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a2a4aSample : DagSample := (0,0)
def p0a1a2a4aTags : Nat → List DagSignals := fun _ => []
def p0a1a2a4aCheck := dagCheckNode p0a1a2a4aMask p0a1a2a4aGoal none (dagKnownCloses p0a1a2a4aGoal p0a1a2a4aCuts) 0 p0a1a2a4aStates p0a1a2a4aMoves p0a1a2a4aLinks p0a1a2a4aSample p0a1a2a4aTags
def p0a1a2a4aRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a2a4aStock 4 token
  !dagAllowedRoot p0a1a2a4aWitnesses s.2.1 || dagLocal p0a1a2a4aMask p0a1a2a4aGoal none (dagKnownCloses p0a1a2a4aGoal p0a1a2a4aCuts) s ||
  dagRef 0 p0a1a2a4aStates p0a1a2a4aMoves p0a1a2a4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2a4aRootAll_0 : treeBlock 0 16 p0a1a2a4aRootAt = true := by decide +kernel
theorem p0a1a2a4aRootAll : treeBlock 0 16 p0a1a2a4aRootAt = true := p0a1a2a4aRootAll_0
theorem p0a1a2a4aNodeAll : treeBlock 0 0 p0a1a2a4aCheck = true := rfl
theorem p0a1a2a4aRoots : dagCheckRoots p0a1a2a4aMask p0a1a2a4aGoal none (dagKnownCloses p0a1a2a4aGoal p0a1a2a4aCuts) p0a1a2a4aWitnesses (dagRef 0 p0a1a2a4aStates p0a1a2a4aMoves p0a1a2a4aLinks 0) p0a1a2a4aStock 4 = true := p0a1a2a4aRootAll
theorem p0a1a2a4aKnown : Known p0a1a2a4aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a2a4a6aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2a4aLower : Lower p0a1a2a4aMask p0a1a2a4aStock p0a1a2a4aGoal 5 := by
  apply lowerDag _ _ _ _ p0a1a2a4aAutos _ _ _ p0a1a2a4aKnown _ p0a1a2a4aRoots p0a1a2a4aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a1a2a4aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a1a3a4aMask : Word := 0x1100000011000000110000001100000011000000110000001100000011
abbrev p0a1a3a4aGoal : Word := targetWord &&& p0a1a3a4aMask
def p0a1a3a4aStock := projectDAGStock p0a1a3a4aMask sBase [2, 5, 6, 7]
def p0a1a3a4aFact : Bound := (p0a1a3a4aMask,p0a1a3a4aStock,4,p0a1a3a4aGoal)
def p0a1a3a4aWitnesses := unpackWitnesses p0a1a3a4aStock [34880, 311360, 559108, 868384]
def p0a1a3a4aCuts : List Bound := []
def p0a1a3a4aLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p0a1a3a4aData : Forest := fun i => decodeNode 1 5 0x1e i
def p0a1a3a4aStates := dagTrace p0a1a3a4aMask p0a1a3a4aStock 3 p0a1a3a4aData
def p0a1a3a4aMoveCert : List (DagMoveRecord 256) := []
def p0a1a3a4aMoves := dagMoves p0a1a3a4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a3a4aAutos : DagMovesOK p0a1a3a4aMask p0a1a3a4aGoal 256 p0a1a3a4aMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a3a4aSample : DagSample := (0x422804060421118060601104844,6)
def p0a1a3a4aTags := dagTraceTags p0a1a3a4aMask 6 (dagTagBases p0a1a3a4aStock 0x81fd0b 0xb86469 6) 3 p0a1a3a4aData
def p0a1a3a4aCheck := dagCheckNode p0a1a3a4aMask p0a1a3a4aGoal none (dagKnownCloses p0a1a3a4aGoal p0a1a3a4aCuts) 1 p0a1a3a4aStates p0a1a3a4aMoves p0a1a3a4aLinks p0a1a3a4aSample p0a1a3a4aTags
def p0a1a3a4aRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a3a4aStock 3 token
  !dagAllowedRoot p0a1a3a4aWitnesses s.2.1 || dagLocal p0a1a3a4aMask p0a1a3a4aGoal none (dagKnownCloses p0a1a3a4aGoal p0a1a3a4aCuts) s ||
  dagRef 1 p0a1a3a4aStates p0a1a3a4aMoves p0a1a3a4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a3a4aRootAll_0 : treeBlock 0 16 p0a1a3a4aRootAt = true := by decide +kernel
theorem p0a1a3a4aRootAll : treeBlock 0 16 p0a1a3a4aRootAt = true := p0a1a3a4aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a3a4aNodeAll_0 : treeBlock 0 1 p0a1a3a4aCheck = true := by decide +kernel
theorem p0a1a3a4aNodeAll : treeBlock 0 1 p0a1a3a4aCheck = true := p0a1a3a4aNodeAll_0
theorem p0a1a3a4aRoots : dagCheckRoots p0a1a3a4aMask p0a1a3a4aGoal none (dagKnownCloses p0a1a3a4aGoal p0a1a3a4aCuts) p0a1a3a4aWitnesses (dagRef 1 p0a1a3a4aStates p0a1a3a4aMoves p0a1a3a4aLinks 0) p0a1a3a4aStock 3 = true := p0a1a3a4aRootAll
theorem p0a1a3a4aKnown : Known p0a1a3a4aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a3a4aLower : Lower p0a1a3a4aMask p0a1a3a4aStock p0a1a3a4aGoal 4 := by
  apply lowerDag _ _ _ _ p0a1a3a4aAutos _ _ _ p0a1a3a4aKnown _ p0a1a3a4aRoots p0a1a3a4aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a1a4a6aMask : Word := 0x11110000111100000000000000000000111100001111
abbrev p0a1a4a6aGoal : Word := targetWord &&& p0a1a4a6aMask
def p0a1a4a6aStock := projectDAGStock p0a1a4a6aMask sBase [2, 3, 5, 7]
def p0a1a4a6aFact : Bound := (p0a1a4a6aMask,p0a1a4a6aStock,4,p0a1a4a6aGoal)
def p0a1a4a6aWitnesses := unpackWitnesses p0a1a4a6aStock [282656, 544776, 856072]
def p0a1a4a6aCuts : List Bound := [p0a1a2a4a6aFact]
def p0a1a4a6aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a1a4a6aData : Forest := fun _ => (0,0)
def p0a1a4a6aStates := dagTrace p0a1a4a6aMask p0a1a4a6aStock 3 p0a1a4a6aData
def p0a1a4a6aMoveCert : List (DagMoveRecord 256) := []
def p0a1a4a6aMoves := dagMoves p0a1a4a6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a4a6aAutos : DagMovesOK p0a1a4a6aMask p0a1a4a6aGoal 256 p0a1a4a6aMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a4a6aSample : DagSample := (0,0)
def p0a1a4a6aTags : Nat → List DagSignals := fun _ => []
def p0a1a4a6aCheck := dagCheckNode p0a1a4a6aMask p0a1a4a6aGoal none (dagKnownCloses p0a1a4a6aGoal p0a1a4a6aCuts) 0 p0a1a4a6aStates p0a1a4a6aMoves p0a1a4a6aLinks p0a1a4a6aSample p0a1a4a6aTags
def p0a1a4a6aRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a4a6aStock 3 token
  !dagAllowedRoot p0a1a4a6aWitnesses s.2.1 || dagLocal p0a1a4a6aMask p0a1a4a6aGoal none (dagKnownCloses p0a1a4a6aGoal p0a1a4a6aCuts) s ||
  dagRef 0 p0a1a4a6aStates p0a1a4a6aMoves p0a1a4a6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a4a6aRootAll_0 : treeBlock 0 16 p0a1a4a6aRootAt = true := by decide +kernel
theorem p0a1a4a6aRootAll : treeBlock 0 16 p0a1a4a6aRootAt = true := p0a1a4a6aRootAll_0
theorem p0a1a4a6aNodeAll : treeBlock 0 0 p0a1a4a6aCheck = true := rfl
theorem p0a1a4a6aRoots : dagCheckRoots p0a1a4a6aMask p0a1a4a6aGoal none (dagKnownCloses p0a1a4a6aGoal p0a1a4a6aCuts) p0a1a4a6aWitnesses (dagRef 0 p0a1a4a6aStates p0a1a4a6aMoves p0a1a4a6aLinks 0) p0a1a4a6aStock 3 = true := p0a1a4a6aRootAll
theorem p0a1a4a6aKnown : Known p0a1a4a6aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a2a4a6aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a4a6aLower : Lower p0a1a4a6aMask p0a1a4a6aStock p0a1a4a6aGoal 4 := by
  apply lowerDag _ _ _ _ p0a1a4a6aAutos _ _ _ p0a1a4a6aKnown _ p0a1a4a6aRoots p0a1a4a6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a1a4a6aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a1a4a7aMask : Word := 0x1111000011110000111100001111
abbrev p0a1a4a7aGoal : Word := targetWord &&& p0a1a4a7aMask
def p0a1a4a7aStock := projectDAGStock p0a1a4a7aMask sBase [2, 3, 5, 6]
def p0a1a4a7aFact : Bound := (p0a1a4a7aMask,p0a1a4a7aStock,4,p0a1a4a7aGoal)
def p0a1a4a7aWitnesses := unpackWitnesses p0a1a4a7aStock [34880, 282656, 544776, 821252]
def p0a1a4a7aCuts : List Bound := []
def p0a1a4a7aLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p0a1a4a7aData : Forest := fun i => decodeNode 1 5 0x1e i
def p0a1a4a7aStates := dagTrace p0a1a4a7aMask p0a1a4a7aStock 3 p0a1a4a7aData
def p0a1a4a7aMoveCert : List (DagMoveRecord 256) := []
def p0a1a4a7aMoves := dagMoves p0a1a4a7aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a4a7aAutos : DagMovesOK p0a1a4a7aMask p0a1a4a7aGoal 256 p0a1a4a7aMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a4a7aSample : DagSample := (0x8060061104828121801828,5)
def p0a1a4a7aTags := dagTraceTags p0a1a4a7aMask 5 (dagTagBases p0a1a4a7aStock 0xd5ca8 0x8192f 5) 3 p0a1a4a7aData
def p0a1a4a7aCheck := dagCheckNode p0a1a4a7aMask p0a1a4a7aGoal none (dagKnownCloses p0a1a4a7aGoal p0a1a4a7aCuts) 1 p0a1a4a7aStates p0a1a4a7aMoves p0a1a4a7aLinks p0a1a4a7aSample p0a1a4a7aTags
def p0a1a4a7aRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a4a7aStock 3 token
  !dagAllowedRoot p0a1a4a7aWitnesses s.2.1 || dagLocal p0a1a4a7aMask p0a1a4a7aGoal none (dagKnownCloses p0a1a4a7aGoal p0a1a4a7aCuts) s ||
  dagRef 1 p0a1a4a7aStates p0a1a4a7aMoves p0a1a4a7aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a4a7aRootAll_0 : treeBlock 0 16 p0a1a4a7aRootAt = true := by decide +kernel
theorem p0a1a4a7aRootAll : treeBlock 0 16 p0a1a4a7aRootAt = true := p0a1a4a7aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a4a7aNodeAll_0 : treeBlock 0 1 p0a1a4a7aCheck = true := by decide +kernel
theorem p0a1a4a7aNodeAll : treeBlock 0 1 p0a1a4a7aCheck = true := p0a1a4a7aNodeAll_0
theorem p0a1a4a7aRoots : dagCheckRoots p0a1a4a7aMask p0a1a4a7aGoal none (dagKnownCloses p0a1a4a7aGoal p0a1a4a7aCuts) p0a1a4a7aWitnesses (dagRef 1 p0a1a4a7aStates p0a1a4a7aMoves p0a1a4a7aLinks 0) p0a1a4a7aStock 3 = true := p0a1a4a7aRootAll
theorem p0a1a4a7aKnown : Known p0a1a4a7aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a4a7aLower : Lower p0a1a4a7aMask p0a1a4a7aStock p0a1a4a7aGoal 4 := by
  apply lowerDag _ _ _ _ p0a1a4a7aAutos _ _ _ p0a1a4a7aKnown _ p0a1a4a7aRoots p0a1a4a7aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a1a2b4a6aMask : Word := 0x10100000101000000000000000000000101000001010
abbrev p0a1a2b4a6aGoal : Word := targetWord &&& p0a1a2b4a6aMask
def p0a1a2b4a6aStock := projectDAGStock p0a1a2b4a6aMask sBase [3, 5, 7]
def p0a1a2b4a6aFact : Bound := (p0a1a2b4a6aMask,p0a1a2b4a6aStock,4,p0a1a2b4a6aGoal)
def p0a1a2b4a6aWitnesses := unpackWitnesses p0a1a2b4a6aStock [22564, 284684, 595980]
def p0a1a2b4a6aCuts : List Bound := []
def p0a1a2b4a6aLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p0a1a2b4a6aData : Forest := fun i => decodeNode 1 4 0xe i
def p0a1a2b4a6aStates := dagTrace p0a1a2b4a6aMask p0a1a2b4a6aStock 3 p0a1a2b4a6aData
def p0a1a2b4a6aMoveCert : List (DagMoveRecord 256) := []
def p0a1a2b4a6aMoves := dagMoves p0a1a2b4a6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2b4a6aAutos : DagMovesOK p0a1a2b4a6aMask p0a1a2b4a6aGoal 256 p0a1a2b4a6aMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a2b4a6aSample : DagSample := (0x42290188c120b048a442230182c,6)
def p0a1a2b4a6aTags := dagTraceTags p0a1a2b4a6aMask 6 (dagTagBases p0a1a2b4a6aStock 0x36b5b 0x22311 6) 3 p0a1a2b4a6aData
def p0a1a2b4a6aCheck := dagCheckNode p0a1a2b4a6aMask p0a1a2b4a6aGoal none (dagKnownCloses p0a1a2b4a6aGoal p0a1a2b4a6aCuts) 1 p0a1a2b4a6aStates p0a1a2b4a6aMoves p0a1a2b4a6aLinks p0a1a2b4a6aSample p0a1a2b4a6aTags
def p0a1a2b4a6aRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a2b4a6aStock 3 token
  !dagAllowedRoot p0a1a2b4a6aWitnesses s.2.1 || dagLocal p0a1a2b4a6aMask p0a1a2b4a6aGoal none (dagKnownCloses p0a1a2b4a6aGoal p0a1a2b4a6aCuts) s ||
  dagRef 1 p0a1a2b4a6aStates p0a1a2b4a6aMoves p0a1a2b4a6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2b4a6aRootAll_0 : treeBlock 0 8 p0a1a2b4a6aRootAt = true := by decide +kernel
theorem p0a1a2b4a6aRootAll : treeBlock 0 8 p0a1a2b4a6aRootAt = true := p0a1a2b4a6aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2b4a6aNodeAll_0 : treeBlock 0 1 p0a1a2b4a6aCheck = true := by decide +kernel
theorem p0a1a2b4a6aNodeAll : treeBlock 0 1 p0a1a2b4a6aCheck = true := p0a1a2b4a6aNodeAll_0
theorem p0a1a2b4a6aRoots : dagCheckRoots p0a1a2b4a6aMask p0a1a2b4a6aGoal none (dagKnownCloses p0a1a2b4a6aGoal p0a1a2b4a6aCuts) p0a1a2b4a6aWitnesses (dagRef 1 p0a1a2b4a6aStates p0a1a2b4a6aMoves p0a1a2b4a6aLinks 0) p0a1a2b4a6aStock 3 = true := p0a1a2b4a6aRootAll
theorem p0a1a2b4a6aKnown : Known p0a1a2b4a6aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2b4a6aLower : Lower p0a1a2b4a6aMask p0a1a2b4a6aStock p0a1a2b4a6aGoal 4 := by
  apply lowerDag _ _ _ _ p0a1a2b4a6aAutos _ _ _ p0a1a2b4a6aKnown _ p0a1a2b4a6aRoots p0a1a2b4a6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a1a2b4aMask : Word := 0x101000001010000010100000101000001010000010100000101000001010
abbrev p0a1a2b4aGoal : Word := targetWord &&& p0a1a2b4aMask
def p0a1a2b4aStock := projectDAGStock p0a1a2b4aMask sBase [3, 5, 6, 7]
def p0a1a2b4aFact : Bound := (p0a1a2b4aMask,p0a1a2b4aStock,5,p0a1a2b4aGoal)
def p0a1a2b4aWitnesses := unpackWitnesses p0a1a2b4aStock [22564, 284684, 559108, 858124]
def p0a1a2b4aCuts : List Bound := [p0a1a2b4a6aFact]
def p0a1a2b4aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a1a2b4aData : Forest := fun _ => (0,0)
def p0a1a2b4aStates := dagTrace p0a1a2b4aMask p0a1a2b4aStock 4 p0a1a2b4aData
def p0a1a2b4aMoveCert : List (DagMoveRecord 256) := []
def p0a1a2b4aMoves := dagMoves p0a1a2b4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2b4aAutos : DagMovesOK p0a1a2b4aMask p0a1a2b4aGoal 256 p0a1a2b4aMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a2b4aSample : DagSample := (0,0)
def p0a1a2b4aTags : Nat → List DagSignals := fun _ => []
def p0a1a2b4aCheck := dagCheckNode p0a1a2b4aMask p0a1a2b4aGoal none (dagKnownCloses p0a1a2b4aGoal p0a1a2b4aCuts) 0 p0a1a2b4aStates p0a1a2b4aMoves p0a1a2b4aLinks p0a1a2b4aSample p0a1a2b4aTags
def p0a1a2b4aRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a2b4aStock 4 token
  !dagAllowedRoot p0a1a2b4aWitnesses s.2.1 || dagLocal p0a1a2b4aMask p0a1a2b4aGoal none (dagKnownCloses p0a1a2b4aGoal p0a1a2b4aCuts) s ||
  dagRef 0 p0a1a2b4aStates p0a1a2b4aMoves p0a1a2b4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2b4aRootAll_0 : treeBlock 0 16 p0a1a2b4aRootAt = true := by decide +kernel
theorem p0a1a2b4aRootAll : treeBlock 0 16 p0a1a2b4aRootAt = true := p0a1a2b4aRootAll_0
theorem p0a1a2b4aNodeAll : treeBlock 0 0 p0a1a2b4aCheck = true := rfl
theorem p0a1a2b4aRoots : dagCheckRoots p0a1a2b4aMask p0a1a2b4aGoal none (dagKnownCloses p0a1a2b4aGoal p0a1a2b4aCuts) p0a1a2b4aWitnesses (dagRef 0 p0a1a2b4aStates p0a1a2b4aMoves p0a1a2b4aLinks 0) p0a1a2b4aStock 4 = true := p0a1a2b4aRootAll
theorem p0a1a2b4aKnown : Known p0a1a2b4aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a2b4a6aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2b4aLower : Lower p0a1a2b4aMask p0a1a2b4aStock p0a1a2b4aGoal 5 := by
  apply lowerDag _ _ _ _ p0a1a2b4aAutos _ _ _ p0a1a2b4aKnown _ p0a1a2b4aRoots p0a1a2b4aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a1a2b4aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a1a4aMask : Word := 0x111100001111000011110000111100001111000011110000111100001111
abbrev p0a1a4aGoal : Word := targetWord &&& p0a1a4aMask
def p0a1a4aStock := projectDAGStock p0a1a4aMask sBase [2, 3, 5, 6, 7]
def p0a1a4aFact : Bound := (p0a1a4aMask,p0a1a4aStock,7,p0a1a4aGoal)
def p0a1a4aWitnesses := unpackWitnesses p0a1a4aStock [34880, 282656, 544776, 821252, 1118216]
def p0a1a4aCuts : List Bound := [p0a1a2a4aFact, p0a1a3a4aFact, p0a1a2a4a6aFact, p0a1a4a6aFact, p0a1a4a7aFact, p0a1a2b4aFact]
def p0a1a4aLinks : DagLinks := dagLookupLinks 0x4081020408100781 0x7c386637562146203337231f1314001f 7 3 12 4 0 4
def p0a1a4aData : Forest := fun i => decodeNode 1 13 0xc38b1bd886c4133798fcc5203e i
def p0a1a4aStates := dagTrace p0a1a4aMask p0a1a4aStock 6 p0a1a4aData
def p0a1a4aMoveCert : List (DagMoveRecord 256) := []
def p0a1a4aMoves := dagMoves p0a1a4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a4aAutos : DagMovesOK p0a1a4aMask p0a1a4aGoal 256 p0a1a4aMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a4aSample : DagSample := (0x6032090c842281806024180804420181088c6031108c4060b048a42413040600613100a0042204028,18)
def p0a1a4aTags := dagTraceTags p0a1a4aMask 18 (dagTagBases p0a1a4aStock 0x38746dece0e8d5c12ac17e8 0x2c704de8800051482a885c8 18) 6 p0a1a4aData
def p0a1a4aCheck := dagCheckNode p0a1a4aMask p0a1a4aGoal none (dagKnownCloses p0a1a4aGoal p0a1a4aCuts) 8 p0a1a4aStates p0a1a4aMoves p0a1a4aLinks p0a1a4aSample p0a1a4aTags
def p0a1a4aRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a4aStock 6 token
  !dagAllowedRoot p0a1a4aWitnesses s.2.1 || dagLocal p0a1a4aMask p0a1a4aGoal none (dagKnownCloses p0a1a4aGoal p0a1a4aCuts) s ||
  dagRef 8 p0a1a4aStates p0a1a4aMoves p0a1a4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a4aRootAll_0 : treeBlock 0 32 p0a1a4aRootAt = true := by decide +kernel
theorem p0a1a4aRootAll : treeBlock 0 32 p0a1a4aRootAt = true := p0a1a4aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a4aNodeAll_0 : treeBlock 0 8 p0a1a4aCheck = true := by decide +kernel
theorem p0a1a4aNodeAll : treeBlock 0 8 p0a1a4aCheck = true := p0a1a4aNodeAll_0
theorem p0a1a4aRoots : dagCheckRoots p0a1a4aMask p0a1a4aGoal none (dagKnownCloses p0a1a4aGoal p0a1a4aCuts) p0a1a4aWitnesses (dagRef 8 p0a1a4aStates p0a1a4aMoves p0a1a4aLinks 0) p0a1a4aStock 6 = true := p0a1a4aRootAll
theorem p0a1a4aKnown : Known p0a1a4aCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a2b4aLower) p0a1a4a7aLower) p0a1a4a6aLower) p0a1a2a4a6aLower) p0a1a3a4aLower) p0a1a2a4aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a4aLower : Lower p0a1a4aMask p0a1a4aStock p0a1a4aGoal 7 := by
  apply lowerDag _ _ _ _ p0a1a4aAutos _ _ _ p0a1a4aKnown _ p0a1a4aRoots p0a1a4aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a1a4aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p0a1a3a5a7aMask : Word := 0x1100110000000000110011
abbrev p0a1a3a5a7aGoal : Word := targetWord &&& p0a1a3a5a7aMask
def p0a1a3a5a7aStock := projectDAGStock p0a1a3a5a7aMask sBase [2, 4, 6]
def p0a1a3a5a7aFact : Bound := (p0a1a3a5a7aMask,p0a1a3a5a7aStock,4,p0a1a3a5a7aGoal)
def p0a1a3a5a7aWitnesses := unpackWitnesses p0a1a3a5a7aStock [10256, 272388, 559108]
def p0a1a3a5a7aCuts : List Bound := []
def p0a1a3a5a7aLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p0a1a3a5a7aData : Forest := fun i => decodeNode 1 4 0xe i
def p0a1a3a5a7aStates := dagTrace p0a1a3a5a7aMask p0a1a3a5a7aStock 3 p0a1a3a5a7aData
def p0a1a3a5a7aMoveCert : List (DagMoveRecord 256) := []
def p0a1a3a5a7aMoves := dagMoves p0a1a3a5a7aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a3a5a7aAutos : DagMovesOK p0a1a3a5a7aMask p0a1a3a5a7aGoal 256 p0a1a3a5a7aMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a3a5a7aSample : DagSample := (0x201400844080502050201100814,6)
def p0a1a3a5a7aTags := dagTraceTags p0a1a3a5a7aMask 6 (dagTagBases p0a1a3a5a7aStock 0x36b5b 0x22311 6) 3 p0a1a3a5a7aData
def p0a1a3a5a7aCheck := dagCheckNode p0a1a3a5a7aMask p0a1a3a5a7aGoal none (dagKnownCloses p0a1a3a5a7aGoal p0a1a3a5a7aCuts) 1 p0a1a3a5a7aStates p0a1a3a5a7aMoves p0a1a3a5a7aLinks p0a1a3a5a7aSample p0a1a3a5a7aTags
def p0a1a3a5a7aRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a3a5a7aStock 3 token
  !dagAllowedRoot p0a1a3a5a7aWitnesses s.2.1 || dagLocal p0a1a3a5a7aMask p0a1a3a5a7aGoal none (dagKnownCloses p0a1a3a5a7aGoal p0a1a3a5a7aCuts) s ||
  dagRef 1 p0a1a3a5a7aStates p0a1a3a5a7aMoves p0a1a3a5a7aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a3a5a7aRootAll_0 : treeBlock 0 8 p0a1a3a5a7aRootAt = true := by decide +kernel
theorem p0a1a3a5a7aRootAll : treeBlock 0 8 p0a1a3a5a7aRootAt = true := p0a1a3a5a7aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a3a5a7aNodeAll_0 : treeBlock 0 1 p0a1a3a5a7aCheck = true := by decide +kernel
theorem p0a1a3a5a7aNodeAll : treeBlock 0 1 p0a1a3a5a7aCheck = true := p0a1a3a5a7aNodeAll_0
theorem p0a1a3a5a7aRoots : dagCheckRoots p0a1a3a5a7aMask p0a1a3a5a7aGoal none (dagKnownCloses p0a1a3a5a7aGoal p0a1a3a5a7aCuts) p0a1a3a5a7aWitnesses (dagRef 1 p0a1a3a5a7aStates p0a1a3a5a7aMoves p0a1a3a5a7aLinks 0) p0a1a3a5a7aStock 3 = true := p0a1a3a5a7aRootAll
theorem p0a1a3a5a7aKnown : Known p0a1a3a5a7aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a3a5a7aLower : Lower p0a1a3a5a7aMask p0a1a3a5a7aStock p0a1a3a5a7aGoal 4 := by
  apply lowerDag _ _ _ _ p0a1a3a5a7aAutos _ _ _ p0a1a3a5a7aKnown _ p0a1a3a5a7aRoots p0a1a3a5a7aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a1a3a5aMask : Word := 0x110011000000000011001100000000001100110000000000110011
abbrev p0a1a3a5aGoal : Word := targetWord &&& p0a1a3a5aMask
def p0a1a3a5aStock := projectDAGStock p0a1a3a5aMask sBase [2, 4, 6, 7]
def p0a1a3a5aFact : Bound := (p0a1a3a5aMask,p0a1a3a5aStock,5,p0a1a3a5aGoal)
def p0a1a3a5aWitnesses := unpackWitnesses p0a1a3a5aStock [10256, 272388, 559108, 860176]
def p0a1a3a5aCuts : List Bound := [p0a1a3a5a7aFact]
def p0a1a3a5aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a1a3a5aData : Forest := fun _ => (0,0)
def p0a1a3a5aStates := dagTrace p0a1a3a5aMask p0a1a3a5aStock 4 p0a1a3a5aData
def p0a1a3a5aMoveCert : List (DagMoveRecord 256) := []
def p0a1a3a5aMoves := dagMoves p0a1a3a5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a3a5aAutos : DagMovesOK p0a1a3a5aMask p0a1a3a5aGoal 256 p0a1a3a5aMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a3a5aSample : DagSample := (0,0)
def p0a1a3a5aTags : Nat → List DagSignals := fun _ => []
def p0a1a3a5aCheck := dagCheckNode p0a1a3a5aMask p0a1a3a5aGoal none (dagKnownCloses p0a1a3a5aGoal p0a1a3a5aCuts) 0 p0a1a3a5aStates p0a1a3a5aMoves p0a1a3a5aLinks p0a1a3a5aSample p0a1a3a5aTags
def p0a1a3a5aRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a3a5aStock 4 token
  !dagAllowedRoot p0a1a3a5aWitnesses s.2.1 || dagLocal p0a1a3a5aMask p0a1a3a5aGoal none (dagKnownCloses p0a1a3a5aGoal p0a1a3a5aCuts) s ||
  dagRef 0 p0a1a3a5aStates p0a1a3a5aMoves p0a1a3a5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a3a5aRootAll_0 : treeBlock 0 16 p0a1a3a5aRootAt = true := by decide +kernel
theorem p0a1a3a5aRootAll : treeBlock 0 16 p0a1a3a5aRootAt = true := p0a1a3a5aRootAll_0
theorem p0a1a3a5aNodeAll : treeBlock 0 0 p0a1a3a5aCheck = true := rfl
theorem p0a1a3a5aRoots : dagCheckRoots p0a1a3a5aMask p0a1a3a5aGoal none (dagKnownCloses p0a1a3a5aGoal p0a1a3a5aCuts) p0a1a3a5aWitnesses (dagRef 0 p0a1a3a5aStates p0a1a3a5aMoves p0a1a3a5aLinks 0) p0a1a3a5aStock 4 = true := p0a1a3a5aRootAll
theorem p0a1a3a5aKnown : Known p0a1a3a5aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a3a5a7aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a3a5aLower : Lower p0a1a3a5aMask p0a1a3a5aStock p0a1a3a5aGoal 5 := by
  apply lowerDag _ _ _ _ p0a1a3a5aAutos _ _ _ p0a1a3a5aKnown _ p0a1a3a5aRoots p0a1a3a5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a1a3a5aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a1a2a5aMask : Word := 0x1010101000000000101010100000000010101010000000001010101
abbrev p0a1a2a5aGoal : Word := targetWord &&& p0a1a2a5aMask
def p0a1a2a5aStock := projectDAGStock p0a1a2a5aMask sBase [3, 4, 6, 7]
def p0a1a2a5aFact : Bound := (p0a1a2a5aMask,p0a1a2a5aStock,4,p0a1a2a5aGoal)
def p0a1a2a5aWitnesses := unpackWitnesses p0a1a2a5aStock [69760, 303168, 565264, 856072]
def p0a1a2a5aCuts : List Bound := []
def p0a1a2a5aLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p0a1a2a5aData : Forest := fun i => decodeNode 1 5 0x1e i
def p0a1a2a5aStates := dagTrace p0a1a2a5aMask p0a1a2a5aStock 3 p0a1a2a5aData
def p0a1a2a5aMoveCert : List (DagMoveRecord 256) := []
def p0a1a2a5aMoves := dagMoves p0a1a2a5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2a5aAutos : DagMovesOK p0a1a2a5aMask p0a1a2a5aGoal 256 p0a1a2a5aMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a2a5aSample : DagSample := (0x10090242203090241403050,5)
def p0a1a2a5aTags := dagTraceTags p0a1a2a5aMask 5 (dagTagBases p0a1a2a5aStock 0xe0ee8 0x828af 5) 3 p0a1a2a5aData
def p0a1a2a5aCheck := dagCheckNode p0a1a2a5aMask p0a1a2a5aGoal none (dagKnownCloses p0a1a2a5aGoal p0a1a2a5aCuts) 1 p0a1a2a5aStates p0a1a2a5aMoves p0a1a2a5aLinks p0a1a2a5aSample p0a1a2a5aTags
def p0a1a2a5aRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a2a5aStock 3 token
  !dagAllowedRoot p0a1a2a5aWitnesses s.2.1 || dagLocal p0a1a2a5aMask p0a1a2a5aGoal none (dagKnownCloses p0a1a2a5aGoal p0a1a2a5aCuts) s ||
  dagRef 1 p0a1a2a5aStates p0a1a2a5aMoves p0a1a2a5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2a5aRootAll_0 : treeBlock 0 16 p0a1a2a5aRootAt = true := by decide +kernel
theorem p0a1a2a5aRootAll : treeBlock 0 16 p0a1a2a5aRootAt = true := p0a1a2a5aRootAll_0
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

def p0a1a5a6aMask : Word := 0x1111111100000000000000000000000011111111
abbrev p0a1a5a6aGoal : Word := targetWord &&& p0a1a5a6aMask
def p0a1a5a6aStock := projectDAGStock p0a1a5a6aMask sBase [2, 3, 4, 7]
def p0a1a5a6aFact : Bound := (p0a1a5a6aMask,p0a1a5a6aStock,4,p0a1a5a6aGoal)
def p0a1a5a6aWitnesses := unpackWitnesses p0a1a5a6aStock [10256, 331904, 534532, 856072]
def p0a1a5a6aCuts : List Bound := []
def p0a1a5a6aLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p0a1a5a6aData : Forest := fun i => decodeNode 1 5 0x1e i
def p0a1a5a6aStates := dagTrace p0a1a5a6aMask p0a1a5a6aStock 3 p0a1a5a6aData
def p0a1a5a6aMoveCert : List (DagMoveRecord 256) := []
def p0a1a5a6aMoves := dagMoves p0a1a5a6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a5a6aAutos : DagMovesOK p0a1a5a6aMask p0a1a5a6aGoal 256 p0a1a5a6aMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a5a6aSample : DagSample := (0x100900622030140c2401814,5)
def p0a1a5a6aTags := dagTraceTags p0a1a5a6aMask 5 (dagTagBases p0a1a5a6aStock 0xd5d05 0x819e9 5) 3 p0a1a5a6aData
def p0a1a5a6aCheck := dagCheckNode p0a1a5a6aMask p0a1a5a6aGoal none (dagKnownCloses p0a1a5a6aGoal p0a1a5a6aCuts) 1 p0a1a5a6aStates p0a1a5a6aMoves p0a1a5a6aLinks p0a1a5a6aSample p0a1a5a6aTags
def p0a1a5a6aRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a5a6aStock 3 token
  !dagAllowedRoot p0a1a5a6aWitnesses s.2.1 || dagLocal p0a1a5a6aMask p0a1a5a6aGoal none (dagKnownCloses p0a1a5a6aGoal p0a1a5a6aCuts) s ||
  dagRef 1 p0a1a5a6aStates p0a1a5a6aMoves p0a1a5a6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a5a6aRootAll_0 : treeBlock 0 16 p0a1a5a6aRootAt = true := by decide +kernel
theorem p0a1a5a6aRootAll : treeBlock 0 16 p0a1a5a6aRootAt = true := p0a1a5a6aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a5a6aNodeAll_0 : treeBlock 0 1 p0a1a5a6aCheck = true := by decide +kernel
theorem p0a1a5a6aNodeAll : treeBlock 0 1 p0a1a5a6aCheck = true := p0a1a5a6aNodeAll_0
theorem p0a1a5a6aRoots : dagCheckRoots p0a1a5a6aMask p0a1a5a6aGoal none (dagKnownCloses p0a1a5a6aGoal p0a1a5a6aCuts) p0a1a5a6aWitnesses (dagRef 1 p0a1a5a6aStates p0a1a5a6aMoves p0a1a5a6aLinks 0) p0a1a5a6aStock 3 = true := p0a1a5a6aRootAll
theorem p0a1a5a6aKnown : Known p0a1a5a6aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a5a6aLower : Lower p0a1a5a6aMask p0a1a5a6aStock p0a1a5a6aGoal 4 := by
  apply lowerDag _ _ _ _ p0a1a5a6aAutos _ _ _ p0a1a5a6aKnown _ p0a1a5a6aRoots p0a1a5a6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a1a5a7aMask : Word := 0x111111110000000011111111
abbrev p0a1a5a7aGoal : Word := targetWord &&& p0a1a5a7aMask
def p0a1a5a7aStock := projectDAGStock p0a1a5a7aMask sBase [2, 3, 4, 6]
def p0a1a5a7aFact : Bound := (p0a1a5a7aMask,p0a1a5a7aStock,4,p0a1a5a7aGoal)
def p0a1a5a7aWitnesses := unpackWitnesses p0a1a5a7aStock [10256, 534532, 821252]
def p0a1a5a7aCuts : List Bound := [p0a1a3a5a7aFact]
def p0a1a5a7aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a1a5a7aData : Forest := fun _ => (0,0)
def p0a1a5a7aStates := dagTrace p0a1a5a7aMask p0a1a5a7aStock 3 p0a1a5a7aData
def p0a1a5a7aMoveCert : List (DagMoveRecord 256) := []
def p0a1a5a7aMoves := dagMoves p0a1a5a7aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a5a7aAutos : DagMovesOK p0a1a5a7aMask p0a1a5a7aGoal 256 p0a1a5a7aMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a5a7aSample : DagSample := (0,0)
def p0a1a5a7aTags : Nat → List DagSignals := fun _ => []
def p0a1a5a7aCheck := dagCheckNode p0a1a5a7aMask p0a1a5a7aGoal none (dagKnownCloses p0a1a5a7aGoal p0a1a5a7aCuts) 0 p0a1a5a7aStates p0a1a5a7aMoves p0a1a5a7aLinks p0a1a5a7aSample p0a1a5a7aTags
def p0a1a5a7aRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a5a7aStock 3 token
  !dagAllowedRoot p0a1a5a7aWitnesses s.2.1 || dagLocal p0a1a5a7aMask p0a1a5a7aGoal none (dagKnownCloses p0a1a5a7aGoal p0a1a5a7aCuts) s ||
  dagRef 0 p0a1a5a7aStates p0a1a5a7aMoves p0a1a5a7aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a5a7aRootAll_0 : treeBlock 0 16 p0a1a5a7aRootAt = true := by decide +kernel
theorem p0a1a5a7aRootAll : treeBlock 0 16 p0a1a5a7aRootAt = true := p0a1a5a7aRootAll_0
theorem p0a1a5a7aNodeAll : treeBlock 0 0 p0a1a5a7aCheck = true := rfl
theorem p0a1a5a7aRoots : dagCheckRoots p0a1a5a7aMask p0a1a5a7aGoal none (dagKnownCloses p0a1a5a7aGoal p0a1a5a7aCuts) p0a1a5a7aWitnesses (dagRef 0 p0a1a5a7aStates p0a1a5a7aMoves p0a1a5a7aLinks 0) p0a1a5a7aStock 3 = true := p0a1a5a7aRootAll
theorem p0a1a5a7aKnown : Known p0a1a5a7aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a3a5a7aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a5a7aLower : Lower p0a1a5a7aMask p0a1a5a7aStock p0a1a5a7aGoal 4 := by
  apply lowerDag _ _ _ _ p0a1a5a7aAutos _ _ _ p0a1a5a7aKnown _ p0a1a5a7aRoots p0a1a5a7aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a1a5a7aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a1a3b5a7aMask : Word := 0x110011000000000011001100
abbrev p0a1a3b5a7aGoal : Word := targetWord &&& p0a1a3b5a7aMask
def p0a1a3b5a7aStock := projectDAGStock p0a1a3b5a7aMask sBase [2, 4, 6]
def p0a1a3b5a7aFact : Bound := (p0a1a3b5a7aMask,p0a1a3b5a7aStock,4,p0a1a3b5a7aGoal)
def p0a1a3b5a7aWitnesses := unpackWitnesses p0a1a3b5a7aStock [14360, 276492, 563212]
def p0a1a3b5a7aCuts : List Bound := []
def p0a1a3b5a7aLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p0a1a3b5a7aData : Forest := fun i => decodeNode 1 4 0xe i
def p0a1a3b5a7aStates := dagTrace p0a1a3b5a7aMask p0a1a3b5a7aStock 3 p0a1a3b5a7aData
def p0a1a3b5a7aMoveCert : List (DagMoveRecord 256) := []
def p0a1a3b5a7aMoves := dagMoves p0a1a3b5a7aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a3b5a7aAutos : DagMovesOK p0a1a3b5a7aMask p0a1a3b5a7aGoal 256 p0a1a3b5a7aMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a3b5a7aSample : DagSample := (0x24160184c0c070305824130181c,6)
def p0a1a3b5a7aTags := dagTraceTags p0a1a3b5a7aMask 6 (dagTagBases p0a1a3b5a7aStock 0x36b5b 0x22311 6) 3 p0a1a3b5a7aData
def p0a1a3b5a7aCheck := dagCheckNode p0a1a3b5a7aMask p0a1a3b5a7aGoal none (dagKnownCloses p0a1a3b5a7aGoal p0a1a3b5a7aCuts) 1 p0a1a3b5a7aStates p0a1a3b5a7aMoves p0a1a3b5a7aLinks p0a1a3b5a7aSample p0a1a3b5a7aTags
def p0a1a3b5a7aRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a3b5a7aStock 3 token
  !dagAllowedRoot p0a1a3b5a7aWitnesses s.2.1 || dagLocal p0a1a3b5a7aMask p0a1a3b5a7aGoal none (dagKnownCloses p0a1a3b5a7aGoal p0a1a3b5a7aCuts) s ||
  dagRef 1 p0a1a3b5a7aStates p0a1a3b5a7aMoves p0a1a3b5a7aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a3b5a7aRootAll_0 : treeBlock 0 8 p0a1a3b5a7aRootAt = true := by decide +kernel
theorem p0a1a3b5a7aRootAll : treeBlock 0 8 p0a1a3b5a7aRootAt = true := p0a1a3b5a7aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a3b5a7aNodeAll_0 : treeBlock 0 1 p0a1a3b5a7aCheck = true := by decide +kernel
theorem p0a1a3b5a7aNodeAll : treeBlock 0 1 p0a1a3b5a7aCheck = true := p0a1a3b5a7aNodeAll_0
theorem p0a1a3b5a7aRoots : dagCheckRoots p0a1a3b5a7aMask p0a1a3b5a7aGoal none (dagKnownCloses p0a1a3b5a7aGoal p0a1a3b5a7aCuts) p0a1a3b5a7aWitnesses (dagRef 1 p0a1a3b5a7aStates p0a1a3b5a7aMoves p0a1a3b5a7aLinks 0) p0a1a3b5a7aStock 3 = true := p0a1a3b5a7aRootAll
theorem p0a1a3b5a7aKnown : Known p0a1a3b5a7aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a3b5a7aLower : Lower p0a1a3b5a7aMask p0a1a3b5a7aStock p0a1a3b5a7aGoal 4 := by
  apply lowerDag _ _ _ _ p0a1a3b5a7aAutos _ _ _ p0a1a3b5a7aKnown _ p0a1a3b5a7aRoots p0a1a3b5a7aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a1a3b5aMask : Word := 0x11001100000000001100110000000000110011000000000011001100
abbrev p0a1a3b5aGoal : Word := targetWord &&& p0a1a3b5aMask
def p0a1a3b5aStock := projectDAGStock p0a1a3b5aMask sBase [2, 4, 6, 7]
def p0a1a3b5aFact : Bound := (p0a1a3b5aMask,p0a1a3b5aStock,5,p0a1a3b5aGoal)
def p0a1a3b5aWitnesses := unpackWitnesses p0a1a3b5aStock [14360, 276492, 563212, 856072]
def p0a1a3b5aCuts : List Bound := [p0a1a3b5a7aFact]
def p0a1a3b5aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a1a3b5aData : Forest := fun _ => (0,0)
def p0a1a3b5aStates := dagTrace p0a1a3b5aMask p0a1a3b5aStock 4 p0a1a3b5aData
def p0a1a3b5aMoveCert : List (DagMoveRecord 256) := []
def p0a1a3b5aMoves := dagMoves p0a1a3b5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a3b5aAutos : DagMovesOK p0a1a3b5aMask p0a1a3b5aGoal 256 p0a1a3b5aMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a3b5aSample : DagSample := (0,0)
def p0a1a3b5aTags : Nat → List DagSignals := fun _ => []
def p0a1a3b5aCheck := dagCheckNode p0a1a3b5aMask p0a1a3b5aGoal none (dagKnownCloses p0a1a3b5aGoal p0a1a3b5aCuts) 0 p0a1a3b5aStates p0a1a3b5aMoves p0a1a3b5aLinks p0a1a3b5aSample p0a1a3b5aTags
def p0a1a3b5aRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a3b5aStock 4 token
  !dagAllowedRoot p0a1a3b5aWitnesses s.2.1 || dagLocal p0a1a3b5aMask p0a1a3b5aGoal none (dagKnownCloses p0a1a3b5aGoal p0a1a3b5aCuts) s ||
  dagRef 0 p0a1a3b5aStates p0a1a3b5aMoves p0a1a3b5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a3b5aRootAll_0 : treeBlock 0 16 p0a1a3b5aRootAt = true := by decide +kernel
theorem p0a1a3b5aRootAll : treeBlock 0 16 p0a1a3b5aRootAt = true := p0a1a3b5aRootAll_0
theorem p0a1a3b5aNodeAll : treeBlock 0 0 p0a1a3b5aCheck = true := rfl
theorem p0a1a3b5aRoots : dagCheckRoots p0a1a3b5aMask p0a1a3b5aGoal none (dagKnownCloses p0a1a3b5aGoal p0a1a3b5aCuts) p0a1a3b5aWitnesses (dagRef 0 p0a1a3b5aStates p0a1a3b5aMoves p0a1a3b5aLinks 0) p0a1a3b5aStock 4 = true := p0a1a3b5aRootAll
theorem p0a1a3b5aKnown : Known p0a1a3b5aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a3b5a7aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a3b5aLower : Lower p0a1a3b5aMask p0a1a3b5aStock p0a1a3b5aGoal 5 := by
  apply lowerDag _ _ _ _ p0a1a3b5aAutos _ _ _ p0a1a3b5aKnown _ p0a1a3b5aRoots p0a1a3b5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a1a3b5aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a1a5aMask : Word := 0x11111111000000001111111100000000111111110000000011111111
abbrev p0a1a5aGoal : Word := targetWord &&& p0a1a5aMask
def p0a1a5aStock := projectDAGStock p0a1a5aMask sBase [2, 3, 4, 6, 7]
def p0a1a5aFact : Bound := (p0a1a5aMask,p0a1a5aStock,7,p0a1a5aGoal)
def p0a1a5aWitnesses := unpackWitnesses p0a1a5aStock [10256, 331904, 534532, 821252, 1118216]
def p0a1a5aCuts : List Bound := [p0a1a3a5aFact, p0a1a2a5aFact, p0a1a5a6aFact, p0a1a3a5a7aFact, p0a1a5a7aFact, p0a1a3b5aFact]
def p0a1a5aLinks : DagLinks := dagLookupLinks 0x4081020408100781 0x792c662b56214620302b201f1008001f 7 3 12 4 0 4
def p0a1a5aData : Forest := fun i => decodeNode 1 13 0x92cb15d886c4102b80fc02203e i
def p0a1a5aStates := dagTrace p0a1a5aMask p0a1a5aStock 6 p0a1a5aData
def p0a1a5aMoveCert : List (DagMoveRecord 256) := []
def p0a1a5aMoves := dagMoves p0a1a5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a5aAutos : DagMovesOK p0a1a5aMask p0a1a5aGoal 256 p0a1a5aMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a5aSample : DagSample := (0x6031108c460241089040220905040240904c6032090c8060703058422302090062308050021102014,18)
def p0a1a5aTags := dagTraceTags p0a1a5aMask 18 (dagTagBases p0a1a5aStock 0x3eb38c5d18d8d509fa304ab 0x3ea20a5c1000510572140aa 18) 6 p0a1a5aData
def p0a1a5aCheck := dagCheckNode p0a1a5aMask p0a1a5aGoal none (dagKnownCloses p0a1a5aGoal p0a1a5aCuts) 8 p0a1a5aStates p0a1a5aMoves p0a1a5aLinks p0a1a5aSample p0a1a5aTags
def p0a1a5aRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a5aStock 6 token
  !dagAllowedRoot p0a1a5aWitnesses s.2.1 || dagLocal p0a1a5aMask p0a1a5aGoal none (dagKnownCloses p0a1a5aGoal p0a1a5aCuts) s ||
  dagRef 8 p0a1a5aStates p0a1a5aMoves p0a1a5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a5aRootAll_0 : treeBlock 0 32 p0a1a5aRootAt = true := by decide +kernel
theorem p0a1a5aRootAll : treeBlock 0 32 p0a1a5aRootAt = true := p0a1a5aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a5aNodeAll_0 : treeBlock 0 8 p0a1a5aCheck = true := by decide +kernel
theorem p0a1a5aNodeAll : treeBlock 0 8 p0a1a5aCheck = true := p0a1a5aNodeAll_0
theorem p0a1a5aRoots : dagCheckRoots p0a1a5aMask p0a1a5aGoal none (dagKnownCloses p0a1a5aGoal p0a1a5aCuts) p0a1a5aWitnesses (dagRef 8 p0a1a5aStates p0a1a5aMoves p0a1a5aLinks 0) p0a1a5aStock 6 = true := p0a1a5aRootAll
theorem p0a1a5aKnown : Known p0a1a5aCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a3b5aLower) p0a1a5a7aLower) p0a1a3a5a7aLower) p0a1a5a6aLower) p0a1a2a5aLower) p0a1a3a5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a5aLower : Lower p0a1a5aMask p0a1a5aStock p0a1a5aGoal 7 := by
  apply lowerDag _ _ _ _ p0a1a5aAutos _ _ _ p0a1a5aKnown _ p0a1a5aRoots p0a1a5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a1a5aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p0a1a2a6aMask : Word := 0x10101010101010100000000000000000101010101010101
abbrev p0a1a2a6aGoal : Word := targetWord &&& p0a1a2a6aMask
def p0a1a2a6aStock := projectDAGStock p0a1a2a6aMask sBase [3, 4, 5, 7]
def p0a1a2a6aFact : Bound := (p0a1a2a6aMask,p0a1a2a6aStock,5,p0a1a2a6aGoal)
def p0a1a2a6aWitnesses := unpackWitnesses p0a1a2a6aStock [20512, 336000, 544776, 856072]
def p0a1a2a6aCuts : List Bound := [p0a1a2a4a6aFact]
def p0a1a2a6aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a1a2a6aData : Forest := fun _ => (0,0)
def p0a1a2a6aStates := dagTrace p0a1a2a6aMask p0a1a2a6aStock 4 p0a1a2a6aData
def p0a1a2a6aMoveCert : List (DagMoveRecord 256) := []
def p0a1a2a6aMoves := dagMoves p0a1a2a6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2a6aAutos : DagMovesOK p0a1a2a6aMask p0a1a2a6aGoal 256 p0a1a2a6aMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a2a6aSample : DagSample := (0,0)
def p0a1a2a6aTags : Nat → List DagSignals := fun _ => []
def p0a1a2a6aCheck := dagCheckNode p0a1a2a6aMask p0a1a2a6aGoal none (dagKnownCloses p0a1a2a6aGoal p0a1a2a6aCuts) 0 p0a1a2a6aStates p0a1a2a6aMoves p0a1a2a6aLinks p0a1a2a6aSample p0a1a2a6aTags
def p0a1a2a6aRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a2a6aStock 4 token
  !dagAllowedRoot p0a1a2a6aWitnesses s.2.1 || dagLocal p0a1a2a6aMask p0a1a2a6aGoal none (dagKnownCloses p0a1a2a6aGoal p0a1a2a6aCuts) s ||
  dagRef 0 p0a1a2a6aStates p0a1a2a6aMoves p0a1a2a6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2a6aRootAll_0 : treeBlock 0 16 p0a1a2a6aRootAt = true := by decide +kernel
theorem p0a1a2a6aRootAll : treeBlock 0 16 p0a1a2a6aRootAt = true := p0a1a2a6aRootAll_0
theorem p0a1a2a6aNodeAll : treeBlock 0 0 p0a1a2a6aCheck = true := rfl
theorem p0a1a2a6aRoots : dagCheckRoots p0a1a2a6aMask p0a1a2a6aGoal none (dagKnownCloses p0a1a2a6aGoal p0a1a2a6aCuts) p0a1a2a6aWitnesses (dagRef 0 p0a1a2a6aStates p0a1a2a6aMoves p0a1a2a6aLinks 0) p0a1a2a6aStock 4 = true := p0a1a2a6aRootAll
theorem p0a1a2a6aKnown : Known p0a1a2a6aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a2a4a6aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2a6aLower : Lower p0a1a2a6aMask p0a1a2a6aStock p0a1a2a6aGoal 5 := by
  apply lowerDag _ _ _ _ p0a1a2a6aAutos _ _ _ p0a1a2a6aKnown _ p0a1a2a6aRoots p0a1a2a6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a1a2a6aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a1a3a6aMask : Word := 0x1100110011001100000000000000000011001100110011
abbrev p0a1a3a6aGoal : Word := targetWord &&& p0a1a3a6aMask
def p0a1a3a6aStock := projectDAGStock p0a1a3a6aMask sBase [2, 4, 5, 7]
def p0a1a3a6aFact : Bound := (p0a1a3a6aMask,p0a1a3a6aStock,4,p0a1a3a6aGoal)
def p0a1a3a6aWitnesses := unpackWitnesses p0a1a3a6aStock [10256, 272388, 606336, 860176]
def p0a1a3a6aCuts : List Bound := []
def p0a1a3a6aLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p0a1a3a6aData : Forest := fun i => decodeNode 1 5 0x1e i
def p0a1a3a6aStates := dagTrace p0a1a3a6aMask p0a1a3a6aStock 3 p0a1a3a6aData
def p0a1a3a6aMoveCert : List (DagMoveRecord 256) := []
def p0a1a3a6aMoves := dagMoves p0a1a3a6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a3a6aAutos : DagMovesOK p0a1a3a6aMask p0a1a3a6aGoal 256 p0a1a3a6aMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a3a6aSample : DagSample := (0x48a0402406014182404814,5)
def p0a1a3a6aTags := dagTraceTags p0a1a3a6aMask 5 (dagTagBases p0a1a3a6aStock 0xd41e5 0x45cd1 5) 3 p0a1a3a6aData
def p0a1a3a6aCheck := dagCheckNode p0a1a3a6aMask p0a1a3a6aGoal none (dagKnownCloses p0a1a3a6aGoal p0a1a3a6aCuts) 1 p0a1a3a6aStates p0a1a3a6aMoves p0a1a3a6aLinks p0a1a3a6aSample p0a1a3a6aTags
def p0a1a3a6aRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a3a6aStock 3 token
  !dagAllowedRoot p0a1a3a6aWitnesses s.2.1 || dagLocal p0a1a3a6aMask p0a1a3a6aGoal none (dagKnownCloses p0a1a3a6aGoal p0a1a3a6aCuts) s ||
  dagRef 1 p0a1a3a6aStates p0a1a3a6aMoves p0a1a3a6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a3a6aRootAll_0 : treeBlock 0 16 p0a1a3a6aRootAt = true := by decide +kernel
theorem p0a1a3a6aRootAll : treeBlock 0 16 p0a1a3a6aRootAt = true := p0a1a3a6aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a3a6aNodeAll_0 : treeBlock 0 1 p0a1a3a6aCheck = true := by decide +kernel
theorem p0a1a3a6aNodeAll : treeBlock 0 1 p0a1a3a6aCheck = true := p0a1a3a6aNodeAll_0
theorem p0a1a3a6aRoots : dagCheckRoots p0a1a3a6aMask p0a1a3a6aGoal none (dagKnownCloses p0a1a3a6aGoal p0a1a3a6aCuts) p0a1a3a6aWitnesses (dagRef 1 p0a1a3a6aStates p0a1a3a6aMoves p0a1a3a6aLinks 0) p0a1a3a6aStock 3 = true := p0a1a3a6aRootAll
theorem p0a1a3a6aKnown : Known p0a1a3a6aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a3a6aLower : Lower p0a1a3a6aMask p0a1a3a6aStock p0a1a3a6aGoal 4 := by
  apply lowerDag _ _ _ _ p0a1a3a6aAutos _ _ _ p0a1a3a6aKnown _ p0a1a3a6aRoots p0a1a3a6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a1a2b6aMask : Word := 0x101010101010101000000000000000001010101010101010
abbrev p0a1a2b6aGoal : Word := targetWord &&& p0a1a2b6aMask
def p0a1a2b6aStock := projectDAGStock p0a1a2b6aMask sBase [3, 4, 5, 7]
def p0a1a2b6aFact : Bound := (p0a1a2b6aMask,p0a1a2b6aStock,5,p0a1a2b6aGoal)
def p0a1a2b6aWitnesses := unpackWitnesses p0a1a2b6aStock [22564, 272388, 546828, 858124]
def p0a1a2b6aCuts : List Bound := [p0a1a2b4a6aFact]
def p0a1a2b6aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a1a2b6aData : Forest := fun _ => (0,0)
def p0a1a2b6aStates := dagTrace p0a1a2b6aMask p0a1a2b6aStock 4 p0a1a2b6aData
def p0a1a2b6aMoveCert : List (DagMoveRecord 256) := []
def p0a1a2b6aMoves := dagMoves p0a1a2b6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2b6aAutos : DagMovesOK p0a1a2b6aMask p0a1a2b6aGoal 256 p0a1a2b6aMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a2b6aSample : DagSample := (0,0)
def p0a1a2b6aTags : Nat → List DagSignals := fun _ => []
def p0a1a2b6aCheck := dagCheckNode p0a1a2b6aMask p0a1a2b6aGoal none (dagKnownCloses p0a1a2b6aGoal p0a1a2b6aCuts) 0 p0a1a2b6aStates p0a1a2b6aMoves p0a1a2b6aLinks p0a1a2b6aSample p0a1a2b6aTags
def p0a1a2b6aRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a2b6aStock 4 token
  !dagAllowedRoot p0a1a2b6aWitnesses s.2.1 || dagLocal p0a1a2b6aMask p0a1a2b6aGoal none (dagKnownCloses p0a1a2b6aGoal p0a1a2b6aCuts) s ||
  dagRef 0 p0a1a2b6aStates p0a1a2b6aMoves p0a1a2b6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2b6aRootAll_0 : treeBlock 0 16 p0a1a2b6aRootAt = true := by decide +kernel
theorem p0a1a2b6aRootAll : treeBlock 0 16 p0a1a2b6aRootAt = true := p0a1a2b6aRootAll_0
theorem p0a1a2b6aNodeAll : treeBlock 0 0 p0a1a2b6aCheck = true := rfl
theorem p0a1a2b6aRoots : dagCheckRoots p0a1a2b6aMask p0a1a2b6aGoal none (dagKnownCloses p0a1a2b6aGoal p0a1a2b6aCuts) p0a1a2b6aWitnesses (dagRef 0 p0a1a2b6aStates p0a1a2b6aMoves p0a1a2b6aLinks 0) p0a1a2b6aStock 4 = true := p0a1a2b6aRootAll
theorem p0a1a2b6aKnown : Known p0a1a2b6aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a2b4a6aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2b6aLower : Lower p0a1a2b6aMask p0a1a2b6aStock p0a1a2b6aGoal 5 := by
  apply lowerDag _ _ _ _ p0a1a2b6aAutos _ _ _ p0a1a2b6aKnown _ p0a1a2b6aRoots p0a1a2b6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a1a2b6aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a1a6aMask : Word := 0x111111111111111100000000000000001111111111111111
abbrev p0a1a6aGoal : Word := targetWord &&& p0a1a6aMask
def p0a1a6aStock := projectDAGStock p0a1a6aMask sBase [2, 3, 4, 5, 7]
def p0a1a6aFact : Bound := (p0a1a6aMask,p0a1a6aStock,7,p0a1a6aGoal)
def p0a1a6aWitnesses := unpackWitnesses p0a1a6aStock [10256, 282656, 534532, 806920, 1118216]
def p0a1a6aCuts : List Bound := [p0a1a2a6aFact, p0a1a3a6aFact, p0a1a2a4a6aFact, p0a1a4a6aFact, p0a1a5a6aFact, p0a1a2b6aFact]
def p0a1a6aLinks : DagLinks := dagLookupLinks 0x4081020408100781 0x7c396c385937492c3337232b1314001f 7 3 12 4 0 4
def p0a1a6aData : Forest := fun i => decodeNode 1 13 0xc39e1c64df259337995cc5203e i
def p0a1a6aStates := dagTrace p0a1a6aMask p0a1a6aStock 6 p0a1a6aData
def p0a1a6aMoveCert : List (DagMoveRecord 256) := []
def p0a1a6aMoves := dagMoves p0a1a6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a6aAutos : DagMovesOK p0a1a6aMask p0a1a6aGoal 256 p0a1a6aMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a6aSample : DagSample := (0x1228060900c24060380c0e0201408240482c180d048340623108a40c07100900607040a0402201028,18)
def p0a1a6aTags := dagTraceTags p0a1a6aMask 18 (dagTagBases p0a1a6aStock 0x388d699d15fb38192ac17e8 0x52d1c11fa20282a605c8 18) 6 p0a1a6aData
def p0a1a6aCheck := dagCheckNode p0a1a6aMask p0a1a6aGoal none (dagKnownCloses p0a1a6aGoal p0a1a6aCuts) 8 p0a1a6aStates p0a1a6aMoves p0a1a6aLinks p0a1a6aSample p0a1a6aTags
def p0a1a6aRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a6aStock 6 token
  !dagAllowedRoot p0a1a6aWitnesses s.2.1 || dagLocal p0a1a6aMask p0a1a6aGoal none (dagKnownCloses p0a1a6aGoal p0a1a6aCuts) s ||
  dagRef 8 p0a1a6aStates p0a1a6aMoves p0a1a6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a6aRootAll_0 : treeBlock 0 32 p0a1a6aRootAt = true := by decide +kernel
theorem p0a1a6aRootAll : treeBlock 0 32 p0a1a6aRootAt = true := p0a1a6aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a6aNodeAll_0 : treeBlock 0 8 p0a1a6aCheck = true := by decide +kernel
theorem p0a1a6aNodeAll : treeBlock 0 8 p0a1a6aCheck = true := p0a1a6aNodeAll_0
theorem p0a1a6aRoots : dagCheckRoots p0a1a6aMask p0a1a6aGoal none (dagKnownCloses p0a1a6aGoal p0a1a6aCuts) p0a1a6aWitnesses (dagRef 8 p0a1a6aStates p0a1a6aMoves p0a1a6aLinks 0) p0a1a6aStock 6 = true := p0a1a6aRootAll
theorem p0a1a6aKnown : Known p0a1a6aCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a2b6aLower) p0a1a5a6aLower) p0a1a4a6aLower) p0a1a2a4a6aLower) p0a1a3a6aLower) p0a1a2a6aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a6aLower : Lower p0a1a6aMask p0a1a6aStock p0a1a6aGoal 7 := by
  apply lowerDag _ _ _ _ p0a1a6aAutos _ _ _ p0a1a6aKnown _ p0a1a6aRoots p0a1a6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a1a6aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p0a1a3a7aMask : Word := 0x110011001100110011001100110011
abbrev p0a1a3a7aGoal : Word := targetWord &&& p0a1a3a7aMask
def p0a1a3a7aStock := projectDAGStock p0a1a3a7aMask sBase [2, 4, 5, 6]
def p0a1a3a7aFact : Bound := (p0a1a3a7aMask,p0a1a3a7aStock,5,p0a1a3a7aGoal)
def p0a1a3a7aWitnesses := unpackWitnesses p0a1a3a7aStock [10256, 272388, 573504, 821252]
def p0a1a3a7aCuts : List Bound := [p0a1a3a5a7aFact]
def p0a1a3a7aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a1a3a7aData : Forest := fun _ => (0,0)
def p0a1a3a7aStates := dagTrace p0a1a3a7aMask p0a1a3a7aStock 4 p0a1a3a7aData
def p0a1a3a7aMoveCert : List (DagMoveRecord 256) := []
def p0a1a3a7aMoves := dagMoves p0a1a3a7aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a3a7aAutos : DagMovesOK p0a1a3a7aMask p0a1a3a7aGoal 256 p0a1a3a7aMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a3a7aSample : DagSample := (0,0)
def p0a1a3a7aTags : Nat → List DagSignals := fun _ => []
def p0a1a3a7aCheck := dagCheckNode p0a1a3a7aMask p0a1a3a7aGoal none (dagKnownCloses p0a1a3a7aGoal p0a1a3a7aCuts) 0 p0a1a3a7aStates p0a1a3a7aMoves p0a1a3a7aLinks p0a1a3a7aSample p0a1a3a7aTags
def p0a1a3a7aRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a3a7aStock 4 token
  !dagAllowedRoot p0a1a3a7aWitnesses s.2.1 || dagLocal p0a1a3a7aMask p0a1a3a7aGoal none (dagKnownCloses p0a1a3a7aGoal p0a1a3a7aCuts) s ||
  dagRef 0 p0a1a3a7aStates p0a1a3a7aMoves p0a1a3a7aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a3a7aRootAll_0 : treeBlock 0 16 p0a1a3a7aRootAt = true := by decide +kernel
theorem p0a1a3a7aRootAll : treeBlock 0 16 p0a1a3a7aRootAt = true := p0a1a3a7aRootAll_0
theorem p0a1a3a7aNodeAll : treeBlock 0 0 p0a1a3a7aCheck = true := rfl
theorem p0a1a3a7aRoots : dagCheckRoots p0a1a3a7aMask p0a1a3a7aGoal none (dagKnownCloses p0a1a3a7aGoal p0a1a3a7aCuts) p0a1a3a7aWitnesses (dagRef 0 p0a1a3a7aStates p0a1a3a7aMoves p0a1a3a7aLinks 0) p0a1a3a7aStock 4 = true := p0a1a3a7aRootAll
theorem p0a1a3a7aKnown : Known p0a1a3a7aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a3a5a7aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a3a7aLower : Lower p0a1a3a7aMask p0a1a3a7aStock p0a1a3a7aGoal 5 := by
  apply lowerDag _ _ _ _ p0a1a3a7aAutos _ _ _ p0a1a3a7aKnown _ p0a1a3a7aRoots p0a1a3a7aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a1a3a7aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a1a2a7aMask : Word := 0x1010101010101010101010101010101
abbrev p0a1a2a7aGoal : Word := targetWord &&& p0a1a2a7aMask
def p0a1a2a7aStock := projectDAGStock p0a1a2a7aMask sBase [3, 4, 5, 6]
def p0a1a2a7aFact : Bound := (p0a1a2a7aMask,p0a1a2a7aStock,4,p0a1a2a7aGoal)
def p0a1a2a7aWitnesses := unpackWitnesses p0a1a2a7aStock [20512, 303168, 544776, 827408]
def p0a1a2a7aCuts : List Bound := []
def p0a1a2a7aLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p0a1a2a7aData : Forest := fun i => decodeNode 1 5 0x1e i
def p0a1a2a7aStates := dagTrace p0a1a2a7aMask p0a1a2a7aStock 3 p0a1a2a7aData
def p0a1a2a7aMoveCert : List (DagMoveRecord 256) := []
def p0a1a2a7aMoves := dagMoves p0a1a2a7aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2a7aAutos : DagMovesOK p0a1a2a7aMask p0a1a2a7aGoal 256 p0a1a2a7aMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a2a7aSample : DagSample := (0x80600c1406028181803028,5)
def p0a1a2a7aTags := dagTraceTags p0a1a2a7aMask 5 (dagTagBases p0a1a2a7aStock 0xd5d05 0x819e9 5) 3 p0a1a2a7aData
def p0a1a2a7aCheck := dagCheckNode p0a1a2a7aMask p0a1a2a7aGoal none (dagKnownCloses p0a1a2a7aGoal p0a1a2a7aCuts) 1 p0a1a2a7aStates p0a1a2a7aMoves p0a1a2a7aLinks p0a1a2a7aSample p0a1a2a7aTags
def p0a1a2a7aRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a2a7aStock 3 token
  !dagAllowedRoot p0a1a2a7aWitnesses s.2.1 || dagLocal p0a1a2a7aMask p0a1a2a7aGoal none (dagKnownCloses p0a1a2a7aGoal p0a1a2a7aCuts) s ||
  dagRef 1 p0a1a2a7aStates p0a1a2a7aMoves p0a1a2a7aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2a7aRootAll_0 : treeBlock 0 16 p0a1a2a7aRootAt = true := by decide +kernel
theorem p0a1a2a7aRootAll : treeBlock 0 16 p0a1a2a7aRootAt = true := p0a1a2a7aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2a7aNodeAll_0 : treeBlock 0 1 p0a1a2a7aCheck = true := by decide +kernel
theorem p0a1a2a7aNodeAll : treeBlock 0 1 p0a1a2a7aCheck = true := p0a1a2a7aNodeAll_0
theorem p0a1a2a7aRoots : dagCheckRoots p0a1a2a7aMask p0a1a2a7aGoal none (dagKnownCloses p0a1a2a7aGoal p0a1a2a7aCuts) p0a1a2a7aWitnesses (dagRef 1 p0a1a2a7aStates p0a1a2a7aMoves p0a1a2a7aLinks 0) p0a1a2a7aStock 3 = true := p0a1a2a7aRootAll
theorem p0a1a2a7aKnown : Known p0a1a2a7aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2a7aLower : Lower p0a1a2a7aMask p0a1a2a7aStock p0a1a2a7aGoal 4 := by
  apply lowerDag _ _ _ _ p0a1a2a7aAutos _ _ _ p0a1a2a7aKnown _ p0a1a2a7aRoots p0a1a2a7aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a1a3b7aMask : Word := 0x11001100110011001100110011001100
abbrev p0a1a3b7aGoal : Word := targetWord &&& p0a1a3b7aMask
def p0a1a3b7aStock := projectDAGStock p0a1a3b7aMask sBase [2, 4, 5, 6]
def p0a1a3b7aFact : Bound := (p0a1a3b7aMask,p0a1a3b7aStock,5,p0a1a3b7aGoal)
def p0a1a3b7aWitnesses := unpackWitnesses p0a1a3b7aStock [14360, 276492, 544776, 825356]
def p0a1a3b7aCuts : List Bound := [p0a1a3b5a7aFact]
def p0a1a3b7aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a1a3b7aData : Forest := fun _ => (0,0)
def p0a1a3b7aStates := dagTrace p0a1a3b7aMask p0a1a3b7aStock 4 p0a1a3b7aData
def p0a1a3b7aMoveCert : List (DagMoveRecord 256) := []
def p0a1a3b7aMoves := dagMoves p0a1a3b7aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a3b7aAutos : DagMovesOK p0a1a3b7aMask p0a1a3b7aGoal 256 p0a1a3b7aMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a3b7aSample : DagSample := (0,0)
def p0a1a3b7aTags : Nat → List DagSignals := fun _ => []
def p0a1a3b7aCheck := dagCheckNode p0a1a3b7aMask p0a1a3b7aGoal none (dagKnownCloses p0a1a3b7aGoal p0a1a3b7aCuts) 0 p0a1a3b7aStates p0a1a3b7aMoves p0a1a3b7aLinks p0a1a3b7aSample p0a1a3b7aTags
def p0a1a3b7aRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a3b7aStock 4 token
  !dagAllowedRoot p0a1a3b7aWitnesses s.2.1 || dagLocal p0a1a3b7aMask p0a1a3b7aGoal none (dagKnownCloses p0a1a3b7aGoal p0a1a3b7aCuts) s ||
  dagRef 0 p0a1a3b7aStates p0a1a3b7aMoves p0a1a3b7aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a3b7aRootAll_0 : treeBlock 0 16 p0a1a3b7aRootAt = true := by decide +kernel
theorem p0a1a3b7aRootAll : treeBlock 0 16 p0a1a3b7aRootAt = true := p0a1a3b7aRootAll_0
theorem p0a1a3b7aNodeAll : treeBlock 0 0 p0a1a3b7aCheck = true := rfl
theorem p0a1a3b7aRoots : dagCheckRoots p0a1a3b7aMask p0a1a3b7aGoal none (dagKnownCloses p0a1a3b7aGoal p0a1a3b7aCuts) p0a1a3b7aWitnesses (dagRef 0 p0a1a3b7aStates p0a1a3b7aMoves p0a1a3b7aLinks 0) p0a1a3b7aStock 4 = true := p0a1a3b7aRootAll
theorem p0a1a3b7aKnown : Known p0a1a3b7aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a3b5a7aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a3b7aLower : Lower p0a1a3b7aMask p0a1a3b7aStock p0a1a3b7aGoal 5 := by
  apply lowerDag _ _ _ _ p0a1a3b7aAutos _ _ _ p0a1a3b7aKnown _ p0a1a3b7aRoots p0a1a3b7aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a1a3b7aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a1a7aMask : Word := 0x11111111111111111111111111111111
abbrev p0a1a7aGoal : Word := targetWord &&& p0a1a7aMask
def p0a1a7aStock := projectDAGStock p0a1a7aMask sBase [2, 3, 4, 5, 6]
def p0a1a7aFact : Bound := (p0a1a7aMask,p0a1a7aStock,7,p0a1a7aGoal)
def p0a1a7aWitnesses := unpackWitnesses p0a1a7aStock [10256, 282656, 534532, 806920, 1083396]
def p0a1a7aCuts : List Bound := [p0a1a3a7aFact, p0a1a2a7aFact, p0a1a4a7aFact, p0a1a3a5a7aFact, p0a1a5a7aFact, p0a1a3b7aFact]
def p0a1a7aLinks : DagLinks := dagLookupLinks 0x4081020408100781 0x7c396c38563746203037201f1008001f 7 3 12 4 0 4
def p0a1a7aData : Forest := fun i => decodeNode 1 13 0xc39e1c58dec4103780fc02203e i
def p0a1a7aStates := dagTrace p0a1a7aMask p0a1a7aStock 6 p0a1a7aData
def p0a1a7aMoveCert : List (DagMoveRecord 256) := []
def p0a1a7aMoves := dagMoves p0a1a7aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a7aAutos : DagMovesOK p0a1a7aMask p0a1a7aGoal 256 p0a1a7aMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a7aSample : DagSample := (0x1818048600c1406034120d0402810180301c180e03038061309058120b08060060b02050201100814,18)
def p0a1a7aTags := dagTraceTags p0a1a7aMask 18 (dagTagBases p0a1a7aStock 0x388d6dece0e74505fa064ab 0x52de882c7042172120a9 18) 6 p0a1a7aData
def p0a1a7aCheck := dagCheckNode p0a1a7aMask p0a1a7aGoal none (dagKnownCloses p0a1a7aGoal p0a1a7aCuts) 8 p0a1a7aStates p0a1a7aMoves p0a1a7aLinks p0a1a7aSample p0a1a7aTags
def p0a1a7aRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a7aStock 6 token
  !dagAllowedRoot p0a1a7aWitnesses s.2.1 || dagLocal p0a1a7aMask p0a1a7aGoal none (dagKnownCloses p0a1a7aGoal p0a1a7aCuts) s ||
  dagRef 8 p0a1a7aStates p0a1a7aMoves p0a1a7aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a7aRootAll_0 : treeBlock 0 32 p0a1a7aRootAt = true := by decide +kernel
theorem p0a1a7aRootAll : treeBlock 0 32 p0a1a7aRootAt = true := p0a1a7aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a7aNodeAll_0 : treeBlock 0 8 p0a1a7aCheck = true := by decide +kernel
theorem p0a1a7aNodeAll : treeBlock 0 8 p0a1a7aCheck = true := p0a1a7aNodeAll_0
theorem p0a1a7aRoots : dagCheckRoots p0a1a7aMask p0a1a7aGoal none (dagKnownCloses p0a1a7aGoal p0a1a7aCuts) p0a1a7aWitnesses (dagRef 8 p0a1a7aStates p0a1a7aMoves p0a1a7aLinks 0) p0a1a7aStock 6 = true := p0a1a7aRootAll
theorem p0a1a7aKnown : Known p0a1a7aCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a3b7aLower) p0a1a5a7aLower) p0a1a3a5a7aLower) p0a1a4a7aLower) p0a1a2a7aLower) p0a1a3a7aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a7aLower : Lower p0a1a7aMask p0a1a7aStock p0a1a7aGoal 7 := by
  apply lowerDag _ _ _ _ p0a1a7aAutos _ _ _ p0a1a7aKnown _ p0a1a7aRoots p0a1a7aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a1a7aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p0a1a2aMask : Word := 0x101010101010101010101010101010101010101010101010101010101010101
abbrev p0a1a2aGoal : Word := targetWord &&& p0a1a2aMask
def p0a1a2aStock := projectDAGStock p0a1a2aMask sBase [3, 4, 5, 6, 7]
def p0a1a2aFact : Bound := (p0a1a2aMask,p0a1a2aStock,6,p0a1a2aGoal)
def p0a1a2aWitnesses := unpackWitnesses p0a1a2aStock [20512, 303168, 544776, 827408, 1118216]
def p0a1a2aCuts : List Bound := [p0a1a2a4aFact]
def p0a1a2aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a1a2aData : Forest := fun _ => (0,0)
def p0a1a2aStates := dagTrace p0a1a2aMask p0a1a2aStock 5 p0a1a2aData
def p0a1a2aMoveCert : List (DagMoveRecord 256) := []
def p0a1a2aMoves := dagMoves p0a1a2aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2aAutos : DagMovesOK p0a1a2aMask p0a1a2aGoal 256 p0a1a2aMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a2aSample : DagSample := (0,0)
def p0a1a2aTags : Nat → List DagSignals := fun _ => []
def p0a1a2aCheck := dagCheckNode p0a1a2aMask p0a1a2aGoal none (dagKnownCloses p0a1a2aGoal p0a1a2aCuts) 0 p0a1a2aStates p0a1a2aMoves p0a1a2aLinks p0a1a2aSample p0a1a2aTags
def p0a1a2aRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a2aStock 5 token
  !dagAllowedRoot p0a1a2aWitnesses s.2.1 || dagLocal p0a1a2aMask p0a1a2aGoal none (dagKnownCloses p0a1a2aGoal p0a1a2aCuts) s ||
  dagRef 0 p0a1a2aStates p0a1a2aMoves p0a1a2aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2aRootAll_0 : treeBlock 0 32 p0a1a2aRootAt = true := by decide +kernel
theorem p0a1a2aRootAll : treeBlock 0 32 p0a1a2aRootAt = true := p0a1a2aRootAll_0
theorem p0a1a2aNodeAll : treeBlock 0 0 p0a1a2aCheck = true := rfl
theorem p0a1a2aRoots : dagCheckRoots p0a1a2aMask p0a1a2aGoal none (dagKnownCloses p0a1a2aGoal p0a1a2aCuts) p0a1a2aWitnesses (dagRef 0 p0a1a2aStates p0a1a2aMoves p0a1a2aLinks 0) p0a1a2aStock 5 = true := p0a1a2aRootAll
theorem p0a1a2aKnown : Known p0a1a2aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a2a4aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2aLower : Lower p0a1a2aMask p0a1a2aStock p0a1a2aGoal 6 := by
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

def p0a1a2bMask : Word := 0x1010101010101010101010101010101010101010101010101010101010101010
abbrev p0a1a2bGoal : Word := targetWord &&& p0a1a2bMask
def p0a1a2bStock := projectDAGStock p0a1a2bMask sBase [3, 4, 5, 6, 7]
def p0a1a2bFact : Bound := (p0a1a2bMask,p0a1a2bStock,6,p0a1a2bGoal)
def p0a1a2bWitnesses := unpackWitnesses p0a1a2bStock [22564, 272388, 546828, 821252, 1120268]
def p0a1a2bCuts : List Bound := [p0a1a2b4aFact]
def p0a1a2bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a1a2bData : Forest := fun _ => (0,0)
def p0a1a2bStates := dagTrace p0a1a2bMask p0a1a2bStock 5 p0a1a2bData
def p0a1a2bMoveCert : List (DagMoveRecord 256) := []
def p0a1a2bMoves := dagMoves p0a1a2bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2bAutos : DagMovesOK p0a1a2bMask p0a1a2bGoal 256 p0a1a2bMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a2bSample : DagSample := (0,0)
def p0a1a2bTags : Nat → List DagSignals := fun _ => []
def p0a1a2bCheck := dagCheckNode p0a1a2bMask p0a1a2bGoal none (dagKnownCloses p0a1a2bGoal p0a1a2bCuts) 0 p0a1a2bStates p0a1a2bMoves p0a1a2bLinks p0a1a2bSample p0a1a2bTags
def p0a1a2bRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a2bStock 5 token
  !dagAllowedRoot p0a1a2bWitnesses s.2.1 || dagLocal p0a1a2bMask p0a1a2bGoal none (dagKnownCloses p0a1a2bGoal p0a1a2bCuts) s ||
  dagRef 0 p0a1a2bStates p0a1a2bMoves p0a1a2bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2bRootAll_0 : treeBlock 0 32 p0a1a2bRootAt = true := by decide +kernel
theorem p0a1a2bRootAll : treeBlock 0 32 p0a1a2bRootAt = true := p0a1a2bRootAll_0
theorem p0a1a2bNodeAll : treeBlock 0 0 p0a1a2bCheck = true := rfl
theorem p0a1a2bRoots : dagCheckRoots p0a1a2bMask p0a1a2bGoal none (dagKnownCloses p0a1a2bGoal p0a1a2bCuts) p0a1a2bWitnesses (dagRef 0 p0a1a2bStates p0a1a2bMoves p0a1a2bLinks 0) p0a1a2bStock 5 = true := p0a1a2bRootAll
theorem p0a1a2bKnown : Known p0a1a2bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a2b4aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2bLower : Lower p0a1a2bMask p0a1a2bStock p0a1a2bGoal 6 := by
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

def p0a1a3aMask : Word := 0x11001100110011001100110011001100110011001100110011001100110011
abbrev p0a1a3aGoal : Word := targetWord &&& p0a1a3aMask
def p0a1a3aStock := projectDAGStock p0a1a3aMask sBase [2, 4, 5, 6, 7]
def p0a1a3aFact : Bound := (p0a1a3aMask,p0a1a3aStock,6,p0a1a3aGoal)
def p0a1a3aWitnesses := unpackWitnesses p0a1a3aStock [10256, 272388, 573504, 821252, 1122320]
def p0a1a3aCuts : List Bound := [p0a1a3a5aFact]
def p0a1a3aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a1a3aData : Forest := fun _ => (0,0)
def p0a1a3aStates := dagTrace p0a1a3aMask p0a1a3aStock 5 p0a1a3aData
def p0a1a3aMoveCert : List (DagMoveRecord 256) := []
def p0a1a3aMoves := dagMoves p0a1a3aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a3aAutos : DagMovesOK p0a1a3aMask p0a1a3aGoal 256 p0a1a3aMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a3aSample : DagSample := (0,0)
def p0a1a3aTags : Nat → List DagSignals := fun _ => []
def p0a1a3aCheck := dagCheckNode p0a1a3aMask p0a1a3aGoal none (dagKnownCloses p0a1a3aGoal p0a1a3aCuts) 0 p0a1a3aStates p0a1a3aMoves p0a1a3aLinks p0a1a3aSample p0a1a3aTags
def p0a1a3aRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a3aStock 5 token
  !dagAllowedRoot p0a1a3aWitnesses s.2.1 || dagLocal p0a1a3aMask p0a1a3aGoal none (dagKnownCloses p0a1a3aGoal p0a1a3aCuts) s ||
  dagRef 0 p0a1a3aStates p0a1a3aMoves p0a1a3aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a3aRootAll_0 : treeBlock 0 32 p0a1a3aRootAt = true := by decide +kernel
theorem p0a1a3aRootAll : treeBlock 0 32 p0a1a3aRootAt = true := p0a1a3aRootAll_0
theorem p0a1a3aNodeAll : treeBlock 0 0 p0a1a3aCheck = true := rfl
theorem p0a1a3aRoots : dagCheckRoots p0a1a3aMask p0a1a3aGoal none (dagKnownCloses p0a1a3aGoal p0a1a3aCuts) p0a1a3aWitnesses (dagRef 0 p0a1a3aStates p0a1a3aMoves p0a1a3aLinks 0) p0a1a3aStock 5 = true := p0a1a3aRootAll
theorem p0a1a3aKnown : Known p0a1a3aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a3a5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a3aLower : Lower p0a1a3aMask p0a1a3aStock p0a1a3aGoal 6 := by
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

def p0a1aMask : Word := 0x1111111111111111111111111111111111111111111111111111111111111111
abbrev p0a1aGoal : Word := targetWord &&& p0a1aMask
def p0a1aStock := projectDAGStock p0a1aMask sBase [2, 3, 4, 5, 6, 7]
def p0a1aFact : Bound := (p0a1aMask,p0a1aStock,9,p0a1aGoal)
def p0a1aWitnesses := unpackWitnesses p0a1aStock [10256, 282656, 534532, 806920, 1083396, 1380360]
def p0a1aCuts : List Bound := [p0a1a4aFact, p0a1a5aFact, p0a1a6aFact, p0a1a7aFact, p0a1a2aFact, p0a1a2bFact, p0a1a3aFact]
def p0a1aLinks : DagLinks := dagLookupLinks 0x148b4c1 0xf1478a2c5081003f 5 2 10 3 0 3
def p0a1aData : Forest := fun i => decodeNode 2 12 0xc52c510210fc i
def p0a1aStates := dagTrace p0a1aMask p0a1aStock 8 p0a1aData
def p0a1aMoveCert : List (DagMoveRecord 256) := []
def p0a1aMoves := dagMoves p0a1aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1aAutos : DagMovesOK p0a1aMask p0a1aGoal 256 p0a1aMoves := dagMovesOfCheck (by decide +kernel)
def p0a1aSample : DagSample := (0xc0708060081402090180e108a420111088c02050184c0c0e048a46034040604028090c8100a02014,18)
def p0a1aTags := dagTraceTags p0a1aMask 18 (dagTagBases p0a1aStock 0x151b189344c36ae2a18961a1f41 0x50a108240814ae081806101740 18) 8 p0a1aData
def p0a1aCheck := dagCheckNode p0a1aMask p0a1aGoal none (dagKnownCloses p0a1aGoal p0a1aCuts) 4 p0a1aStates p0a1aMoves p0a1aLinks p0a1aSample p0a1aTags
def p0a1aRootAt (token : Nat) : Bool :=
  let s := rootState p0a1aStock 8 token
  !dagAllowedRoot p0a1aWitnesses s.2.1 || dagLocal p0a1aMask p0a1aGoal none (dagKnownCloses p0a1aGoal p0a1aCuts) s ||
  dagRef 4 p0a1aStates p0a1aMoves p0a1aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1aRootAll_0 : treeBlock 0 64 p0a1aRootAt = true := by decide +kernel
theorem p0a1aRootAll : treeBlock 0 64 p0a1aRootAt = true := p0a1aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1aNodeAll_0 : treeBlock 0 4 p0a1aCheck = true := by decide +kernel
theorem p0a1aNodeAll : treeBlock 0 4 p0a1aCheck = true := p0a1aNodeAll_0
theorem p0a1aRoots : dagCheckRoots p0a1aMask p0a1aGoal none (dagKnownCloses p0a1aGoal p0a1aCuts) p0a1aWitnesses (dagRef 4 p0a1aStates p0a1aMoves p0a1aLinks 0) p0a1aStock 8 = true := p0a1aRootAll
theorem p0a1aKnown : Known p0a1aCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a3aLower) p0a1a2bLower) p0a1a2aLower) p0a1a7aLower) p0a1a6aLower) p0a1a5aLower) p0a1a4aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1aLower : Lower p0a1aMask p0a1aStock p0a1aGoal 9 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p0a2a3a4a6aMask : Word := 0x50000000500000000000000000000000500000005
abbrev p0a2a3a4a6aGoal : Word := targetWord &&& p0a2a3a4a6aMask
def p0a2a3a4a6aStock := projectDAGStock p0a2a3a4a6aMask sBase [1, 5, 7]
def p0a2a3a4a6aFact : Bound := (p0a2a3a4a6aMask,p0a2a3a4a6aStock,4,p0a2a3a4a6aGoal)
def p0a2a3a4a6aWitnesses := unpackWitnesses p0a2a3a4a6aStock [17440, 279554, 590850]
def p0a2a3a4a6aCuts : List Bound := []
def p0a2a3a4a6aLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p0a2a3a4a6aData : Forest := fun i => decodeNode 1 4 0xe i
def p0a2a3a4a6aStates := dagTrace p0a2a3a4a6aMask p0a2a3a4a6aStock 3 p0a2a3a4a6aData
def p0a2a3a4a6aMoveCert : List (DagMoveRecord 256) := []
def p0a2a3a4a6aMoves := dagMoves p0a2a3a4a6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3a4a6aAutos : DagMovesOK p0a2a3a4a6aMask p0a2a3a4a6aGoal 256 p0a2a3a4a6aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2a3a4a6aSample : DagSample := (0x4028004821008840a0402080422,6)
def p0a2a3a4a6aTags := dagTraceTags p0a2a3a4a6aMask 6 (dagTagBases p0a2a3a4a6aStock 0x36b5b 0x22311 6) 3 p0a2a3a4a6aData
def p0a2a3a4a6aCheck := dagCheckNode p0a2a3a4a6aMask p0a2a3a4a6aGoal none (dagKnownCloses p0a2a3a4a6aGoal p0a2a3a4a6aCuts) 1 p0a2a3a4a6aStates p0a2a3a4a6aMoves p0a2a3a4a6aLinks p0a2a3a4a6aSample p0a2a3a4a6aTags
def p0a2a3a4a6aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2a3a4a6aStock 3 token
  !dagAllowedRoot p0a2a3a4a6aWitnesses s.2.1 || dagLocal p0a2a3a4a6aMask p0a2a3a4a6aGoal none (dagKnownCloses p0a2a3a4a6aGoal p0a2a3a4a6aCuts) s ||
  dagRef 1 p0a2a3a4a6aStates p0a2a3a4a6aMoves p0a2a3a4a6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3a4a6aRootAll_0 : treeBlock 0 8 p0a2a3a4a6aRootAt = true := by decide +kernel
theorem p0a2a3a4a6aRootAll : treeBlock 0 8 p0a2a3a4a6aRootAt = true := p0a2a3a4a6aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3a4a6aNodeAll_0 : treeBlock 0 1 p0a2a3a4a6aCheck = true := by decide +kernel
theorem p0a2a3a4a6aNodeAll : treeBlock 0 1 p0a2a3a4a6aCheck = true := p0a2a3a4a6aNodeAll_0
theorem p0a2a3a4a6aRoots : dagCheckRoots p0a2a3a4a6aMask p0a2a3a4a6aGoal none (dagKnownCloses p0a2a3a4a6aGoal p0a2a3a4a6aCuts) p0a2a3a4a6aWitnesses (dagRef 1 p0a2a3a4a6aStates p0a2a3a4a6aMoves p0a2a3a4a6aLinks 0) p0a2a3a4a6aStock 3 = true := p0a2a3a4a6aRootAll
theorem p0a2a3a4a6aKnown : Known p0a2a3a4a6aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3a4a6aLower : Lower p0a2a3a4a6aMask p0a2a3a4a6aStock p0a2a3a4a6aGoal 4 := by
  apply lowerDag _ _ _ _ p0a2a3a4a6aAutos _ _ _ p0a2a3a4a6aKnown _ p0a2a3a4a6aRoots p0a2a3a4a6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a2a3a4aMask : Word := 0x500000005000000050000000500000005000000050000000500000005
abbrev p0a2a3a4aGoal : Word := targetWord &&& p0a2a3a4aMask
def p0a2a3a4aStock := projectDAGStock p0a2a3a4aMask sBase [1, 5, 6, 7]
def p0a2a3a4aFact : Bound := (p0a2a3a4aMask,p0a2a3a4aStock,5,p0a2a3a4aGoal)
def p0a2a3a4aWitnesses := unpackWitnesses p0a2a3a4aStock [17440, 279554, 558082, 852994]
def p0a2a3a4aCuts : List Bound := [p0a2a3a4a6aFact]
def p0a2a3a4aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a2a3a4aData : Forest := fun _ => (0,0)
def p0a2a3a4aStates := dagTrace p0a2a3a4aMask p0a2a3a4aStock 4 p0a2a3a4aData
def p0a2a3a4aMoveCert : List (DagMoveRecord 256) := []
def p0a2a3a4aMoves := dagMoves p0a2a3a4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3a4aAutos : DagMovesOK p0a2a3a4aMask p0a2a3a4aGoal 256 p0a2a3a4aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2a3a4aSample : DagSample := (0,0)
def p0a2a3a4aTags : Nat → List DagSignals := fun _ => []
def p0a2a3a4aCheck := dagCheckNode p0a2a3a4aMask p0a2a3a4aGoal none (dagKnownCloses p0a2a3a4aGoal p0a2a3a4aCuts) 0 p0a2a3a4aStates p0a2a3a4aMoves p0a2a3a4aLinks p0a2a3a4aSample p0a2a3a4aTags
def p0a2a3a4aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2a3a4aStock 4 token
  !dagAllowedRoot p0a2a3a4aWitnesses s.2.1 || dagLocal p0a2a3a4aMask p0a2a3a4aGoal none (dagKnownCloses p0a2a3a4aGoal p0a2a3a4aCuts) s ||
  dagRef 0 p0a2a3a4aStates p0a2a3a4aMoves p0a2a3a4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3a4aRootAll_0 : treeBlock 0 16 p0a2a3a4aRootAt = true := by decide +kernel
theorem p0a2a3a4aRootAll : treeBlock 0 16 p0a2a3a4aRootAt = true := p0a2a3a4aRootAll_0
theorem p0a2a3a4aNodeAll : treeBlock 0 0 p0a2a3a4aCheck = true := rfl
theorem p0a2a3a4aRoots : dagCheckRoots p0a2a3a4aMask p0a2a3a4aGoal none (dagKnownCloses p0a2a3a4aGoal p0a2a3a4aCuts) p0a2a3a4aWitnesses (dagRef 0 p0a2a3a4aStates p0a2a3a4aMoves p0a2a3a4aLinks 0) p0a2a3a4aStock 4 = true := p0a2a3a4aRootAll
theorem p0a2a3a4aKnown : Known p0a2a3a4aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a3a4a6aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3a4aLower : Lower p0a2a3a4aMask p0a2a3a4aStock p0a2a3a4aGoal 5 := by
  apply lowerDag _ _ _ _ p0a2a3a4aAutos _ _ _ p0a2a3a4aKnown _ p0a2a3a4aRoots p0a2a3a4aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a2a3a4aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a2a4a6aMask : Word := 0x5050000050500000000000000000000050500000505
abbrev p0a2a4a6aGoal : Word := targetWord &&& p0a2a4a6aMask
def p0a2a4a6aStock := projectDAGStock p0a2a4a6aMask sBase [1, 3, 5, 7]
def p0a2a4a6aFact : Bound := (p0a2a4a6aMask,p0a2a4a6aStock,5,p0a2a4a6aGoal)
def p0a2a4a6aWitnesses := unpackWitnesses p0a2a4a6aStock [17440, 282656, 541698, 852994]
def p0a2a4a6aCuts : List Bound := [p0a1a2a4a6aFact]
def p0a2a4a6aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a2a4a6aData : Forest := fun _ => (0,0)
def p0a2a4a6aStates := dagTrace p0a2a4a6aMask p0a2a4a6aStock 4 p0a2a4a6aData
def p0a2a4a6aMoveCert : List (DagMoveRecord 256) := []
def p0a2a4a6aMoves := dagMoves p0a2a4a6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a4a6aAutos : DagMovesOK p0a2a4a6aMask p0a2a4a6aGoal 256 p0a2a4a6aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2a4a6aSample : DagSample := (0,0)
def p0a2a4a6aTags : Nat → List DagSignals := fun _ => []
def p0a2a4a6aCheck := dagCheckNode p0a2a4a6aMask p0a2a4a6aGoal none (dagKnownCloses p0a2a4a6aGoal p0a2a4a6aCuts) 0 p0a2a4a6aStates p0a2a4a6aMoves p0a2a4a6aLinks p0a2a4a6aSample p0a2a4a6aTags
def p0a2a4a6aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2a4a6aStock 4 token
  !dagAllowedRoot p0a2a4a6aWitnesses s.2.1 || dagLocal p0a2a4a6aMask p0a2a4a6aGoal none (dagKnownCloses p0a2a4a6aGoal p0a2a4a6aCuts) s ||
  dagRef 0 p0a2a4a6aStates p0a2a4a6aMoves p0a2a4a6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a4a6aRootAll_0 : treeBlock 0 16 p0a2a4a6aRootAt = true := by decide +kernel
theorem p0a2a4a6aRootAll : treeBlock 0 16 p0a2a4a6aRootAt = true := p0a2a4a6aRootAll_0
theorem p0a2a4a6aNodeAll : treeBlock 0 0 p0a2a4a6aCheck = true := rfl
theorem p0a2a4a6aRoots : dagCheckRoots p0a2a4a6aMask p0a2a4a6aGoal none (dagKnownCloses p0a2a4a6aGoal p0a2a4a6aCuts) p0a2a4a6aWitnesses (dagRef 0 p0a2a4a6aStates p0a2a4a6aMoves p0a2a4a6aLinks 0) p0a2a4a6aStock 4 = true := p0a2a4a6aRootAll
theorem p0a2a4a6aKnown : Known p0a2a4a6aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a2a4a6aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a4a6aLower : Lower p0a2a4a6aMask p0a2a4a6aStock p0a2a4a6aGoal 5 := by
  apply lowerDag _ _ _ _ p0a2a4a6aAutos _ _ _ p0a2a4a6aKnown _ p0a2a4a6aRoots p0a2a4a6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a2a4a6aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a2a3a4a7aMask : Word := 0x5000000050000000500000005
abbrev p0a2a3a4a7aGoal : Word := targetWord &&& p0a2a3a4a7aMask
def p0a2a3a4a7aStock := projectDAGStock p0a2a3a4a7aMask sBase [1, 5, 6]
def p0a2a3a4a7aFact : Bound := (p0a2a3a4a7aMask,p0a2a3a4a7aStock,4,p0a2a3a4a7aGoal)
def p0a2a3a4a7aWitnesses := unpackWitnesses p0a2a3a4a7aStock [17440, 279554, 558082]
def p0a2a3a4a7aCuts : List Bound := []
def p0a2a3a4a7aLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p0a2a3a4a7aData : Forest := fun i => decodeNode 1 4 0xe i
def p0a2a3a4a7aStates := dagTrace p0a2a3a4a7aMask p0a2a3a4a7aStock 3 p0a2a3a4a7aData
def p0a2a3a4a7aMoveCert : List (DagMoveRecord 256) := []
def p0a2a3a4a7aMoves := dagMoves p0a2a3a4a7aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3a4a7aAutos : DagMovesOK p0a2a3a4a7aMask p0a2a3a4a7aGoal 256 p0a2a3a4a7aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2a3a4a7aSample : DagSample := (0x201800442100884060201080422,6)
def p0a2a3a4a7aTags := dagTraceTags p0a2a3a4a7aMask 6 (dagTagBases p0a2a3a4a7aStock 0x36b5b 0x22311 6) 3 p0a2a3a4a7aData
def p0a2a3a4a7aCheck := dagCheckNode p0a2a3a4a7aMask p0a2a3a4a7aGoal none (dagKnownCloses p0a2a3a4a7aGoal p0a2a3a4a7aCuts) 1 p0a2a3a4a7aStates p0a2a3a4a7aMoves p0a2a3a4a7aLinks p0a2a3a4a7aSample p0a2a3a4a7aTags
def p0a2a3a4a7aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2a3a4a7aStock 3 token
  !dagAllowedRoot p0a2a3a4a7aWitnesses s.2.1 || dagLocal p0a2a3a4a7aMask p0a2a3a4a7aGoal none (dagKnownCloses p0a2a3a4a7aGoal p0a2a3a4a7aCuts) s ||
  dagRef 1 p0a2a3a4a7aStates p0a2a3a4a7aMoves p0a2a3a4a7aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3a4a7aRootAll_0 : treeBlock 0 8 p0a2a3a4a7aRootAt = true := by decide +kernel
theorem p0a2a3a4a7aRootAll : treeBlock 0 8 p0a2a3a4a7aRootAt = true := p0a2a3a4a7aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3a4a7aNodeAll_0 : treeBlock 0 1 p0a2a3a4a7aCheck = true := by decide +kernel
theorem p0a2a3a4a7aNodeAll : treeBlock 0 1 p0a2a3a4a7aCheck = true := p0a2a3a4a7aNodeAll_0
theorem p0a2a3a4a7aRoots : dagCheckRoots p0a2a3a4a7aMask p0a2a3a4a7aGoal none (dagKnownCloses p0a2a3a4a7aGoal p0a2a3a4a7aCuts) p0a2a3a4a7aWitnesses (dagRef 1 p0a2a3a4a7aStates p0a2a3a4a7aMoves p0a2a3a4a7aLinks 0) p0a2a3a4a7aStock 3 = true := p0a2a3a4a7aRootAll
theorem p0a2a3a4a7aKnown : Known p0a2a3a4a7aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3a4a7aLower : Lower p0a2a3a4a7aMask p0a2a3a4a7aStock p0a2a3a4a7aGoal 4 := by
  apply lowerDag _ _ _ _ p0a2a3a4a7aAutos _ _ _ p0a2a3a4a7aKnown _ p0a2a3a4a7aRoots p0a2a3a4a7aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a2a4a7aMask : Word := 0x505000005050000050500000505
abbrev p0a2a4a7aGoal : Word := targetWord &&& p0a2a4a7aMask
def p0a2a4a7aStock := projectDAGStock p0a2a4a7aMask sBase [1, 3, 5, 6]
def p0a2a4a7aFact : Bound := (p0a2a4a7aMask,p0a2a4a7aStock,5,p0a2a4a7aGoal)
def p0a2a4a7aWitnesses := unpackWitnesses p0a2a4a7aStock [17440, 282656, 541698, 820226]
def p0a2a4a7aCuts : List Bound := [p0a2a3a4a7aFact]
def p0a2a4a7aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a2a4a7aData : Forest := fun _ => (0,0)
def p0a2a4a7aStates := dagTrace p0a2a4a7aMask p0a2a4a7aStock 4 p0a2a4a7aData
def p0a2a4a7aMoveCert : List (DagMoveRecord 256) := []
def p0a2a4a7aMoves := dagMoves p0a2a4a7aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a4a7aAutos : DagMovesOK p0a2a4a7aMask p0a2a4a7aGoal 256 p0a2a4a7aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2a4a7aSample : DagSample := (0,0)
def p0a2a4a7aTags : Nat → List DagSignals := fun _ => []
def p0a2a4a7aCheck := dagCheckNode p0a2a4a7aMask p0a2a4a7aGoal none (dagKnownCloses p0a2a4a7aGoal p0a2a4a7aCuts) 0 p0a2a4a7aStates p0a2a4a7aMoves p0a2a4a7aLinks p0a2a4a7aSample p0a2a4a7aTags
def p0a2a4a7aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2a4a7aStock 4 token
  !dagAllowedRoot p0a2a4a7aWitnesses s.2.1 || dagLocal p0a2a4a7aMask p0a2a4a7aGoal none (dagKnownCloses p0a2a4a7aGoal p0a2a4a7aCuts) s ||
  dagRef 0 p0a2a4a7aStates p0a2a4a7aMoves p0a2a4a7aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a4a7aRootAll_0 : treeBlock 0 16 p0a2a4a7aRootAt = true := by decide +kernel
theorem p0a2a4a7aRootAll : treeBlock 0 16 p0a2a4a7aRootAt = true := p0a2a4a7aRootAll_0
theorem p0a2a4a7aNodeAll : treeBlock 0 0 p0a2a4a7aCheck = true := rfl
theorem p0a2a4a7aRoots : dagCheckRoots p0a2a4a7aMask p0a2a4a7aGoal none (dagKnownCloses p0a2a4a7aGoal p0a2a4a7aCuts) p0a2a4a7aWitnesses (dagRef 0 p0a2a4a7aStates p0a2a4a7aMoves p0a2a4a7aLinks 0) p0a2a4a7aStock 4 = true := p0a2a4a7aRootAll
theorem p0a2a4a7aKnown : Known p0a2a4a7aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a3a4a7aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a4a7aLower : Lower p0a2a4a7aMask p0a2a4a7aStock p0a2a4a7aGoal 5 := by
  apply lowerDag _ _ _ _ p0a2a4a7aAutos _ _ _ p0a2a4a7aKnown _ p0a2a4a7aRoots p0a2a4a7aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a2a4a7aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a2a4a5aMask : Word := 0x505000000000000050500000000000005050000000000000505
abbrev p0a2a4a5aGoal : Word := targetWord &&& p0a2a4a5aMask
def p0a2a4a5aStock := projectDAGStock p0a2a4a5aMask sBase [1, 3, 6, 7]
def p0a2a4a5aFact : Bound := (p0a2a4a5aMask,p0a2a4a5aStock,4,p0a2a4a5aGoal)
def p0a2a4a5aWitnesses := unpackWitnesses p0a2a4a5aStock [33856, 331904, 558082, 852994]
def p0a2a4a5aCuts : List Bound := []
def p0a2a4a5aLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p0a2a4a5aData : Forest := fun i => decodeNode 1 5 0x1e i
def p0a2a4a5aStates := dagTrace p0a2a4a5aMask p0a2a4a5aStock 3 p0a2a4a5aData
def p0a2a4a5aMoveCert : List (DagMoveRecord 256) := []
def p0a2a4a5aMoves := dagMoves p0a2a4a5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a4a5aAutos : DagMovesOK p0a2a4a5aMask p0a2a4a5aGoal 256 p0a2a4a5aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2a4a5aSample : DagSample := (0x9088402081482241081442,5)
def p0a2a4a5aTags := dagTraceTags p0a2a4a5aMask 5 (dagTagBases p0a2a4a5aStock 0xe0e0f 0x44ae5 5) 3 p0a2a4a5aData
def p0a2a4a5aCheck := dagCheckNode p0a2a4a5aMask p0a2a4a5aGoal none (dagKnownCloses p0a2a4a5aGoal p0a2a4a5aCuts) 1 p0a2a4a5aStates p0a2a4a5aMoves p0a2a4a5aLinks p0a2a4a5aSample p0a2a4a5aTags
def p0a2a4a5aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2a4a5aStock 3 token
  !dagAllowedRoot p0a2a4a5aWitnesses s.2.1 || dagLocal p0a2a4a5aMask p0a2a4a5aGoal none (dagKnownCloses p0a2a4a5aGoal p0a2a4a5aCuts) s ||
  dagRef 1 p0a2a4a5aStates p0a2a4a5aMoves p0a2a4a5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a4a5aRootAll_0 : treeBlock 0 16 p0a2a4a5aRootAt = true := by decide +kernel
theorem p0a2a4a5aRootAll : treeBlock 0 16 p0a2a4a5aRootAt = true := p0a2a4a5aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a4a5aNodeAll_0 : treeBlock 0 1 p0a2a4a5aCheck = true := by decide +kernel
theorem p0a2a4a5aNodeAll : treeBlock 0 1 p0a2a4a5aCheck = true := p0a2a4a5aNodeAll_0
theorem p0a2a4a5aRoots : dagCheckRoots p0a2a4a5aMask p0a2a4a5aGoal none (dagKnownCloses p0a2a4a5aGoal p0a2a4a5aCuts) p0a2a4a5aWitnesses (dagRef 1 p0a2a4a5aStates p0a2a4a5aMoves p0a2a4a5aLinks 0) p0a2a4a5aStock 3 = true := p0a2a4a5aRootAll
theorem p0a2a4a5aKnown : Known p0a2a4a5aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a4a5aLower : Lower p0a2a4a5aMask p0a2a4a5aStock p0a2a4a5aGoal 4 := by
  apply lowerDag _ _ _ _ p0a2a4a5aAutos _ _ _ p0a2a4a5aKnown _ p0a2a4a5aRoots p0a2a4a5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a2a4aMask : Word := 0x50500000505000005050000050500000505000005050000050500000505
abbrev p0a2a4aGoal : Word := targetWord &&& p0a2a4aMask
def p0a2a4aStock := projectDAGStock p0a2a4aMask sBase [1, 3, 5, 6, 7]
def p0a2a4aFact : Bound := (p0a2a4aMask,p0a2a4aStock,7,p0a2a4aGoal)
def p0a2a4aWitnesses := unpackWitnesses p0a2a4aStock [17440, 282656, 541698, 820226, 1115138]
def p0a2a4aCuts : List Bound := [p0a1a2a4aFact, p0a2a3a4aFact, p0a2a4a6aFact, p0a2a4a7aFact, p0a2a4a5aFact]
def p0a2a4aLinks : DagLinks := dagLookupLinks 0x119 0x1c4001f 3 1 11 2 0 2
def p0a2a4aData : Forest := fun i => decodeNode 1 12 0xc4103e i
def p0a2a4aStates := dagTrace p0a2a4aMask p0a2a4aStock 6 p0a2a4aData
def p0a2a4aMoveCert : List (DagMoveRecord 256) := []
def p0a2a4aMoves := dagMoves p0a2a4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a4aAutos : DagMovesOK p0a2a4aMask p0a2a4aGoal 256 p0a2a4aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2a4aSample : DagSample := (0x4028100820512840a01018040282432090682412980c8012080442100880422,14)
def p0a2a4aTags := dagTraceTags p0a2a4aMask 14 (dagTagBases p0a2a4aStock 0x34982bd274327c182f 0x301003c0702238080d 14) 6 p0a2a4aData
def p0a2a4aCheck := dagCheckNode p0a2a4aMask p0a2a4aGoal none (dagKnownCloses p0a2a4aGoal p0a2a4aCuts) 2 p0a2a4aStates p0a2a4aMoves p0a2a4aLinks p0a2a4aSample p0a2a4aTags
def p0a2a4aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2a4aStock 6 token
  !dagAllowedRoot p0a2a4aWitnesses s.2.1 || dagLocal p0a2a4aMask p0a2a4aGoal none (dagKnownCloses p0a2a4aGoal p0a2a4aCuts) s ||
  dagRef 2 p0a2a4aStates p0a2a4aMoves p0a2a4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a4aRootAll_0 : treeBlock 0 32 p0a2a4aRootAt = true := by decide +kernel
theorem p0a2a4aRootAll : treeBlock 0 32 p0a2a4aRootAt = true := p0a2a4aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a4aNodeAll_0 : treeBlock 0 2 p0a2a4aCheck = true := by decide +kernel
theorem p0a2a4aNodeAll : treeBlock 0 2 p0a2a4aCheck = true := p0a2a4aNodeAll_0
theorem p0a2a4aRoots : dagCheckRoots p0a2a4aMask p0a2a4aGoal none (dagKnownCloses p0a2a4aGoal p0a2a4aCuts) p0a2a4aWitnesses (dagRef 2 p0a2a4aStates p0a2a4aMoves p0a2a4aLinks 0) p0a2a4aStock 6 = true := p0a2a4aRootAll
theorem p0a2a4aKnown : Known p0a2a4aCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a4a5aLower) p0a2a4a7aLower) p0a2a4a6aLower) p0a2a3a4aLower) p0a1a2a4aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a4aLower : Lower p0a2a4aMask p0a2a4aStock p0a2a4aGoal 7 := by
  apply lowerDag _ _ _ _ p0a2a4aAutos _ _ _ p0a2a4aKnown _ p0a2a4aRoots p0a2a4aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a2a4aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p0a2a3a5a6aMask : Word := 0x5000500000000000000000000000000050005
abbrev p0a2a3a5a6aGoal : Word := targetWord &&& p0a2a3a5a6aMask
def p0a2a3a5a6aStock := projectDAGStock p0a2a3a5a6aMask sBase [1, 4, 7]
def p0a2a3a5a6aFact : Bound := (p0a2a3a5a6aMask,p0a2a3a5a6aStock,4,p0a2a3a5a6aGoal)
def p0a2a3a5a6aWitnesses := unpackWitnesses p0a2a3a5a6aStock [9232, 271362, 590850]
def p0a2a3a5a6aCuts : List Bound := []
def p0a2a3a5a6aLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p0a2a3a5a6aData : Forest := fun i => decodeNode 1 4 0xe i
def p0a2a3a5a6aStates := dagTrace p0a2a3a5a6aMask p0a2a3a5a6aStock 3 p0a2a3a5a6aData
def p0a2a3a5a6aMoveCert : List (DagMoveRecord 256) := []
def p0a2a3a5a6aMoves := dagMoves p0a2a3a5a6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3a5a6aAutos : DagMovesOK p0a2a3a5a6aMask p0a2a3a5a6aGoal 256 p0a2a3a5a6aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2a3a5a6aSample : DagSample := (0x402400482080482090402080412,6)
def p0a2a3a5a6aTags := dagTraceTags p0a2a3a5a6aMask 6 (dagTagBases p0a2a3a5a6aStock 0x36b5b 0x22311 6) 3 p0a2a3a5a6aData
def p0a2a3a5a6aCheck := dagCheckNode p0a2a3a5a6aMask p0a2a3a5a6aGoal none (dagKnownCloses p0a2a3a5a6aGoal p0a2a3a5a6aCuts) 1 p0a2a3a5a6aStates p0a2a3a5a6aMoves p0a2a3a5a6aLinks p0a2a3a5a6aSample p0a2a3a5a6aTags
def p0a2a3a5a6aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2a3a5a6aStock 3 token
  !dagAllowedRoot p0a2a3a5a6aWitnesses s.2.1 || dagLocal p0a2a3a5a6aMask p0a2a3a5a6aGoal none (dagKnownCloses p0a2a3a5a6aGoal p0a2a3a5a6aCuts) s ||
  dagRef 1 p0a2a3a5a6aStates p0a2a3a5a6aMoves p0a2a3a5a6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3a5a6aRootAll_0 : treeBlock 0 8 p0a2a3a5a6aRootAt = true := by decide +kernel
theorem p0a2a3a5a6aRootAll : treeBlock 0 8 p0a2a3a5a6aRootAt = true := p0a2a3a5a6aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3a5a6aNodeAll_0 : treeBlock 0 1 p0a2a3a5a6aCheck = true := by decide +kernel
theorem p0a2a3a5a6aNodeAll : treeBlock 0 1 p0a2a3a5a6aCheck = true := p0a2a3a5a6aNodeAll_0
theorem p0a2a3a5a6aRoots : dagCheckRoots p0a2a3a5a6aMask p0a2a3a5a6aGoal none (dagKnownCloses p0a2a3a5a6aGoal p0a2a3a5a6aCuts) p0a2a3a5a6aWitnesses (dagRef 1 p0a2a3a5a6aStates p0a2a3a5a6aMoves p0a2a3a5a6aLinks 0) p0a2a3a5a6aStock 3 = true := p0a2a3a5a6aRootAll
theorem p0a2a3a5a6aKnown : Known p0a2a3a5a6aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3a5a6aLower : Lower p0a2a3a5a6aMask p0a2a3a5a6aStock p0a2a3a5a6aGoal 4 := by
  apply lowerDag _ _ _ _ p0a2a3a5a6aAutos _ _ _ p0a2a3a5a6aKnown _ p0a2a3a5a6aRoots p0a2a3a5a6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a2a3a5aMask : Word := 0x50005000000000005000500000000000500050000000000050005
abbrev p0a2a3a5aGoal : Word := targetWord &&& p0a2a3a5aMask
def p0a2a3a5aStock := projectDAGStock p0a2a3a5aMask sBase [1, 4, 6, 7]
def p0a2a3a5aFact : Bound := (p0a2a3a5aMask,p0a2a3a5aStock,5,p0a2a3a5aGoal)
def p0a2a3a5aWitnesses := unpackWitnesses p0a2a3a5aStock [9232, 271362, 558082, 852994]
def p0a2a3a5aCuts : List Bound := [p0a2a3a5a6aFact]
def p0a2a3a5aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a2a3a5aData : Forest := fun _ => (0,0)
def p0a2a3a5aStates := dagTrace p0a2a3a5aMask p0a2a3a5aStock 4 p0a2a3a5aData
def p0a2a3a5aMoveCert : List (DagMoveRecord 256) := []
def p0a2a3a5aMoves := dagMoves p0a2a3a5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3a5aAutos : DagMovesOK p0a2a3a5aMask p0a2a3a5aGoal 256 p0a2a3a5aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2a3a5aSample : DagSample := (0,0)
def p0a2a3a5aTags : Nat → List DagSignals := fun _ => []
def p0a2a3a5aCheck := dagCheckNode p0a2a3a5aMask p0a2a3a5aGoal none (dagKnownCloses p0a2a3a5aGoal p0a2a3a5aCuts) 0 p0a2a3a5aStates p0a2a3a5aMoves p0a2a3a5aLinks p0a2a3a5aSample p0a2a3a5aTags
def p0a2a3a5aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2a3a5aStock 4 token
  !dagAllowedRoot p0a2a3a5aWitnesses s.2.1 || dagLocal p0a2a3a5aMask p0a2a3a5aGoal none (dagKnownCloses p0a2a3a5aGoal p0a2a3a5aCuts) s ||
  dagRef 0 p0a2a3a5aStates p0a2a3a5aMoves p0a2a3a5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3a5aRootAll_0 : treeBlock 0 16 p0a2a3a5aRootAt = true := by decide +kernel
theorem p0a2a3a5aRootAll : treeBlock 0 16 p0a2a3a5aRootAt = true := p0a2a3a5aRootAll_0
theorem p0a2a3a5aNodeAll : treeBlock 0 0 p0a2a3a5aCheck = true := rfl
theorem p0a2a3a5aRoots : dagCheckRoots p0a2a3a5aMask p0a2a3a5aGoal none (dagKnownCloses p0a2a3a5aGoal p0a2a3a5aCuts) p0a2a3a5aWitnesses (dagRef 0 p0a2a3a5aStates p0a2a3a5aMoves p0a2a3a5aLinks 0) p0a2a3a5aStock 4 = true := p0a2a3a5aRootAll
theorem p0a2a3a5aKnown : Known p0a2a3a5aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a3a5a6aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3a5aLower : Lower p0a2a3a5aMask p0a2a3a5aStock p0a2a3a5aGoal 5 := by
  apply lowerDag _ _ _ _ p0a2a3a5aAutos _ _ _ p0a2a3a5aKnown _ p0a2a3a5aRoots p0a2a3a5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a2a3a5aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a2a5a6aMask : Word := 0x505050500000000000000000000000005050505
abbrev p0a2a5a6aGoal : Word := targetWord &&& p0a2a5a6aMask
def p0a2a5a6aStock := projectDAGStock p0a2a5a6aMask sBase [1, 3, 4, 7]
def p0a2a5a6aFact : Bound := (p0a2a5a6aMask,p0a2a5a6aStock,5,p0a2a5a6aGoal)
def p0a2a5a6aWitnesses := unpackWitnesses p0a2a5a6aStock [9232, 331904, 533506, 852994]
def p0a2a5a6aCuts : List Bound := [p0a2a3a5a6aFact]
def p0a2a5a6aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a2a5a6aData : Forest := fun _ => (0,0)
def p0a2a5a6aStates := dagTrace p0a2a5a6aMask p0a2a5a6aStock 4 p0a2a5a6aData
def p0a2a5a6aMoveCert : List (DagMoveRecord 256) := []
def p0a2a5a6aMoves := dagMoves p0a2a5a6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a5a6aAutos : DagMovesOK p0a2a5a6aMask p0a2a5a6aGoal 256 p0a2a5a6aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2a5a6aSample : DagSample := (0,0)
def p0a2a5a6aTags : Nat → List DagSignals := fun _ => []
def p0a2a5a6aCheck := dagCheckNode p0a2a5a6aMask p0a2a5a6aGoal none (dagKnownCloses p0a2a5a6aGoal p0a2a5a6aCuts) 0 p0a2a5a6aStates p0a2a5a6aMoves p0a2a5a6aLinks p0a2a5a6aSample p0a2a5a6aTags
def p0a2a5a6aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2a5a6aStock 4 token
  !dagAllowedRoot p0a2a5a6aWitnesses s.2.1 || dagLocal p0a2a5a6aMask p0a2a5a6aGoal none (dagKnownCloses p0a2a5a6aGoal p0a2a5a6aCuts) s ||
  dagRef 0 p0a2a5a6aStates p0a2a5a6aMoves p0a2a5a6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a5a6aRootAll_0 : treeBlock 0 16 p0a2a5a6aRootAt = true := by decide +kernel
theorem p0a2a5a6aRootAll : treeBlock 0 16 p0a2a5a6aRootAt = true := p0a2a5a6aRootAll_0
theorem p0a2a5a6aNodeAll : treeBlock 0 0 p0a2a5a6aCheck = true := rfl
theorem p0a2a5a6aRoots : dagCheckRoots p0a2a5a6aMask p0a2a5a6aGoal none (dagKnownCloses p0a2a5a6aGoal p0a2a5a6aCuts) p0a2a5a6aWitnesses (dagRef 0 p0a2a5a6aStates p0a2a5a6aMoves p0a2a5a6aLinks 0) p0a2a5a6aStock 4 = true := p0a2a5a6aRootAll
theorem p0a2a5a6aKnown : Known p0a2a5a6aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a3a5a6aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a5a6aLower : Lower p0a2a5a6aMask p0a2a5a6aStock p0a2a5a6aGoal 5 := by
  apply lowerDag _ _ _ _ p0a2a5a6aAutos _ _ _ p0a2a5a6aKnown _ p0a2a5a6aRoots p0a2a5a6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a2a5a6aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a2a3a5a7aMask : Word := 0x500050000000000050005
abbrev p0a2a3a5a7aGoal : Word := targetWord &&& p0a2a3a5a7aMask
def p0a2a3a5a7aStock := projectDAGStock p0a2a3a5a7aMask sBase [1, 4, 6]
def p0a2a3a5a7aFact : Bound := (p0a2a3a5a7aMask,p0a2a3a5a7aStock,4,p0a2a3a5a7aGoal)
def p0a2a3a5a7aWitnesses := unpackWitnesses p0a2a3a5a7aStock [9232, 271362, 558082]
def p0a2a3a5a7aCuts : List Bound := []
def p0a2a3a5a7aLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p0a2a3a5a7aData : Forest := fun i => decodeNode 1 4 0xe i
def p0a2a3a5a7aStates := dagTrace p0a2a3a5a7aMask p0a2a3a5a7aStock 3 p0a2a3a5a7aData
def p0a2a3a5a7aMoveCert : List (DagMoveRecord 256) := []
def p0a2a3a5a7aMoves := dagMoves p0a2a3a5a7aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3a5a7aAutos : DagMovesOK p0a2a3a5a7aMask p0a2a3a5a7aGoal 256 p0a2a3a5a7aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2a3a5a7aSample : DagSample := (0x201400442080482050201080412,6)
def p0a2a3a5a7aTags := dagTraceTags p0a2a3a5a7aMask 6 (dagTagBases p0a2a3a5a7aStock 0x36b5b 0x22311 6) 3 p0a2a3a5a7aData
def p0a2a3a5a7aCheck := dagCheckNode p0a2a3a5a7aMask p0a2a3a5a7aGoal none (dagKnownCloses p0a2a3a5a7aGoal p0a2a3a5a7aCuts) 1 p0a2a3a5a7aStates p0a2a3a5a7aMoves p0a2a3a5a7aLinks p0a2a3a5a7aSample p0a2a3a5a7aTags
def p0a2a3a5a7aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2a3a5a7aStock 3 token
  !dagAllowedRoot p0a2a3a5a7aWitnesses s.2.1 || dagLocal p0a2a3a5a7aMask p0a2a3a5a7aGoal none (dagKnownCloses p0a2a3a5a7aGoal p0a2a3a5a7aCuts) s ||
  dagRef 1 p0a2a3a5a7aStates p0a2a3a5a7aMoves p0a2a3a5a7aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3a5a7aRootAll_0 : treeBlock 0 8 p0a2a3a5a7aRootAt = true := by decide +kernel
theorem p0a2a3a5a7aRootAll : treeBlock 0 8 p0a2a3a5a7aRootAt = true := p0a2a3a5a7aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3a5a7aNodeAll_0 : treeBlock 0 1 p0a2a3a5a7aCheck = true := by decide +kernel
theorem p0a2a3a5a7aNodeAll : treeBlock 0 1 p0a2a3a5a7aCheck = true := p0a2a3a5a7aNodeAll_0
theorem p0a2a3a5a7aRoots : dagCheckRoots p0a2a3a5a7aMask p0a2a3a5a7aGoal none (dagKnownCloses p0a2a3a5a7aGoal p0a2a3a5a7aCuts) p0a2a3a5a7aWitnesses (dagRef 1 p0a2a3a5a7aStates p0a2a3a5a7aMoves p0a2a3a5a7aLinks 0) p0a2a3a5a7aStock 3 = true := p0a2a3a5a7aRootAll
theorem p0a2a3a5a7aKnown : Known p0a2a3a5a7aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3a5a7aLower : Lower p0a2a3a5a7aMask p0a2a3a5a7aStock p0a2a3a5a7aGoal 4 := by
  apply lowerDag _ _ _ _ p0a2a3a5a7aAutos _ _ _ p0a2a3a5a7aKnown _ p0a2a3a5a7aRoots p0a2a3a5a7aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a2a3b5a7aMask : Word := 0x50005000000000005000500
abbrev p0a2a3b5a7aGoal : Word := targetWord &&& p0a2a3b5a7aMask
def p0a2a3b5a7aStock := projectDAGStock p0a2a3b5a7aMask sBase [1, 4, 6]
def p0a2a3b5a7aFact : Bound := (p0a2a3b5a7aMask,p0a2a3b5a7aStock,4,p0a2a3b5a7aGoal)
def p0a2a3b5a7aWitnesses := unpackWitnesses p0a2a3b5a7aStock [13336, 275466, 562186]
def p0a2a3b5a7aCuts : List Bound := []
def p0a2a3b5a7aLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p0a2a3b5a7aData : Forest := fun i => decodeNode 1 4 0xe i
def p0a2a3b5a7aStates := dagTrace p0a2a3b5a7aMask p0a2a3b5a7aStock 3 p0a2a3b5a7aData
def p0a2a3b5a7aMoveCert : List (DagMoveRecord 256) := []
def p0a2a3b5a7aMoves := dagMoves p0a2a3b5a7aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3b5a7aAutos : DagMovesOK p0a2a3b5a7aMask p0a2a3b5a7aGoal 256 p0a2a3b5a7aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2a3b5a7aSample : DagSample := (0x24160144a0c068305824128141a,6)
def p0a2a3b5a7aTags := dagTraceTags p0a2a3b5a7aMask 6 (dagTagBases p0a2a3b5a7aStock 0x36b5b 0x22311 6) 3 p0a2a3b5a7aData
def p0a2a3b5a7aCheck := dagCheckNode p0a2a3b5a7aMask p0a2a3b5a7aGoal none (dagKnownCloses p0a2a3b5a7aGoal p0a2a3b5a7aCuts) 1 p0a2a3b5a7aStates p0a2a3b5a7aMoves p0a2a3b5a7aLinks p0a2a3b5a7aSample p0a2a3b5a7aTags
def p0a2a3b5a7aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2a3b5a7aStock 3 token
  !dagAllowedRoot p0a2a3b5a7aWitnesses s.2.1 || dagLocal p0a2a3b5a7aMask p0a2a3b5a7aGoal none (dagKnownCloses p0a2a3b5a7aGoal p0a2a3b5a7aCuts) s ||
  dagRef 1 p0a2a3b5a7aStates p0a2a3b5a7aMoves p0a2a3b5a7aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3b5a7aRootAll_0 : treeBlock 0 8 p0a2a3b5a7aRootAt = true := by decide +kernel
theorem p0a2a3b5a7aRootAll : treeBlock 0 8 p0a2a3b5a7aRootAt = true := p0a2a3b5a7aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3b5a7aNodeAll_0 : treeBlock 0 1 p0a2a3b5a7aCheck = true := by decide +kernel
theorem p0a2a3b5a7aNodeAll : treeBlock 0 1 p0a2a3b5a7aCheck = true := p0a2a3b5a7aNodeAll_0
theorem p0a2a3b5a7aRoots : dagCheckRoots p0a2a3b5a7aMask p0a2a3b5a7aGoal none (dagKnownCloses p0a2a3b5a7aGoal p0a2a3b5a7aCuts) p0a2a3b5a7aWitnesses (dagRef 1 p0a2a3b5a7aStates p0a2a3b5a7aMoves p0a2a3b5a7aLinks 0) p0a2a3b5a7aStock 3 = true := p0a2a3b5a7aRootAll
theorem p0a2a3b5a7aKnown : Known p0a2a3b5a7aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3b5a7aLower : Lower p0a2a3b5a7aMask p0a2a3b5a7aStock p0a2a3b5a7aGoal 4 := by
  apply lowerDag _ _ _ _ p0a2a3b5a7aAutos _ _ _ p0a2a3b5a7aKnown _ p0a2a3b5a7aRoots p0a2a3b5a7aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a2a3b5aMask : Word := 0x5000500000000000500050000000000050005000000000005000500
abbrev p0a2a3b5aGoal : Word := targetWord &&& p0a2a3b5aMask
def p0a2a3b5aStock := projectDAGStock p0a2a3b5aMask sBase [1, 4, 6, 7]
def p0a2a3b5aFact : Bound := (p0a2a3b5aMask,p0a2a3b5aStock,5,p0a2a3b5aGoal)
def p0a2a3b5aWitnesses := unpackWitnesses p0a2a3b5aStock [13336, 275466, 562186, 856072]
def p0a2a3b5aCuts : List Bound := [p0a2a3b5a7aFact]
def p0a2a3b5aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a2a3b5aData : Forest := fun _ => (0,0)
def p0a2a3b5aStates := dagTrace p0a2a3b5aMask p0a2a3b5aStock 4 p0a2a3b5aData
def p0a2a3b5aMoveCert : List (DagMoveRecord 256) := []
def p0a2a3b5aMoves := dagMoves p0a2a3b5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3b5aAutos : DagMovesOK p0a2a3b5aMask p0a2a3b5aGoal 256 p0a2a3b5aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2a3b5aSample : DagSample := (0,0)
def p0a2a3b5aTags : Nat → List DagSignals := fun _ => []
def p0a2a3b5aCheck := dagCheckNode p0a2a3b5aMask p0a2a3b5aGoal none (dagKnownCloses p0a2a3b5aGoal p0a2a3b5aCuts) 0 p0a2a3b5aStates p0a2a3b5aMoves p0a2a3b5aLinks p0a2a3b5aSample p0a2a3b5aTags
def p0a2a3b5aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2a3b5aStock 4 token
  !dagAllowedRoot p0a2a3b5aWitnesses s.2.1 || dagLocal p0a2a3b5aMask p0a2a3b5aGoal none (dagKnownCloses p0a2a3b5aGoal p0a2a3b5aCuts) s ||
  dagRef 0 p0a2a3b5aStates p0a2a3b5aMoves p0a2a3b5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3b5aRootAll_0 : treeBlock 0 16 p0a2a3b5aRootAt = true := by decide +kernel
theorem p0a2a3b5aRootAll : treeBlock 0 16 p0a2a3b5aRootAt = true := p0a2a3b5aRootAll_0
theorem p0a2a3b5aNodeAll : treeBlock 0 0 p0a2a3b5aCheck = true := rfl
theorem p0a2a3b5aRoots : dagCheckRoots p0a2a3b5aMask p0a2a3b5aGoal none (dagKnownCloses p0a2a3b5aGoal p0a2a3b5aCuts) p0a2a3b5aWitnesses (dagRef 0 p0a2a3b5aStates p0a2a3b5aMoves p0a2a3b5aLinks 0) p0a2a3b5aStock 4 = true := p0a2a3b5aRootAll
theorem p0a2a3b5aKnown : Known p0a2a3b5aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a3b5a7aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3b5aLower : Lower p0a2a3b5aMask p0a2a3b5aStock p0a2a3b5aGoal 5 := by
  apply lowerDag _ _ _ _ p0a2a3b5aAutos _ _ _ p0a2a3b5aKnown _ p0a2a3b5aRoots p0a2a3b5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a2a3b5aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a2a5a7aMask : Word := 0x50505050000000005050505
abbrev p0a2a5a7aGoal : Word := targetWord &&& p0a2a5a7aMask
def p0a2a5a7aStock := projectDAGStock p0a2a5a7aMask sBase [1, 3, 4, 6]
def p0a2a5a7aFact : Bound := (p0a2a5a7aMask,p0a2a5a7aStock,4,p0a2a5a7aGoal)
def p0a2a5a7aWitnesses := unpackWitnesses p0a2a5a7aStock [9232, 533506, 820226]
def p0a2a5a7aCuts : List Bound := [p0a2a3a5a7aFact]
def p0a2a5a7aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a2a5a7aData : Forest := fun _ => (0,0)
def p0a2a5a7aStates := dagTrace p0a2a5a7aMask p0a2a5a7aStock 3 p0a2a5a7aData
def p0a2a5a7aMoveCert : List (DagMoveRecord 256) := []
def p0a2a5a7aMoves := dagMoves p0a2a5a7aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a5a7aAutos : DagMovesOK p0a2a5a7aMask p0a2a5a7aGoal 256 p0a2a5a7aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2a5a7aSample : DagSample := (0,0)
def p0a2a5a7aTags : Nat → List DagSignals := fun _ => []
def p0a2a5a7aCheck := dagCheckNode p0a2a5a7aMask p0a2a5a7aGoal none (dagKnownCloses p0a2a5a7aGoal p0a2a5a7aCuts) 0 p0a2a5a7aStates p0a2a5a7aMoves p0a2a5a7aLinks p0a2a5a7aSample p0a2a5a7aTags
def p0a2a5a7aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2a5a7aStock 3 token
  !dagAllowedRoot p0a2a5a7aWitnesses s.2.1 || dagLocal p0a2a5a7aMask p0a2a5a7aGoal none (dagKnownCloses p0a2a5a7aGoal p0a2a5a7aCuts) s ||
  dagRef 0 p0a2a5a7aStates p0a2a5a7aMoves p0a2a5a7aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a5a7aRootAll_0 : treeBlock 0 16 p0a2a5a7aRootAt = true := by decide +kernel
theorem p0a2a5a7aRootAll : treeBlock 0 16 p0a2a5a7aRootAt = true := p0a2a5a7aRootAll_0
theorem p0a2a5a7aNodeAll : treeBlock 0 0 p0a2a5a7aCheck = true := rfl
theorem p0a2a5a7aRoots : dagCheckRoots p0a2a5a7aMask p0a2a5a7aGoal none (dagKnownCloses p0a2a5a7aGoal p0a2a5a7aCuts) p0a2a5a7aWitnesses (dagRef 0 p0a2a5a7aStates p0a2a5a7aMoves p0a2a5a7aLinks 0) p0a2a5a7aStock 3 = true := p0a2a5a7aRootAll
theorem p0a2a5a7aKnown : Known p0a2a5a7aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a3a5a7aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a5a7aLower : Lower p0a2a5a7aMask p0a2a5a7aStock p0a2a5a7aGoal 4 := by
  apply lowerDag _ _ _ _ p0a2a5a7aAutos _ _ _ p0a2a5a7aKnown _ p0a2a5a7aRoots p0a2a5a7aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a2a5a7aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a2a5aMask : Word := 0x5050505000000000505050500000000050505050000000005050505
abbrev p0a2a5aGoal : Word := targetWord &&& p0a2a5aMask
def p0a2a5aStock := projectDAGStock p0a2a5aMask sBase [1, 3, 4, 6, 7]
def p0a2a5aFact : Bound := (p0a2a5aMask,p0a2a5aStock,7,p0a2a5aGoal)
def p0a2a5aWitnesses := unpackWitnesses p0a2a5aStock [9232, 331904, 533506, 820226, 1115138]
def p0a2a5aCuts : List Bound := [p0a2a3a5aFact, p0a2a5a6aFact, p0a1a2a5aFact, p0a2a3a5a7aFact, p0a2a3b5aFact, p0a2a4a5aFact, p0a2a5a7aFact]
def p0a2a5aLinks : DagLinks := dagLookupLinks 0x10840e1 0x788101f202001f 5 2 11 3 0 3
def p0a2a5aData : Forest := fun i => decodeNode 1 12 0xc4103f01103e i
def p0a2a5aStates := dagTrace p0a2a5aMask p0a2a5aStock 6 p0a2a5aData
def p0a2a5aMoveCert : List (DagMoveRecord 256) := []
def p0a2a5aMoves := dagMoves p0a2a5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a5aAutos : DagMovesOK p0a2a5aMask p0a2a5aGoal 256 p0a2a5aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2a5aSample : DagSample := (0x180c84024100820c048141208241008824160904a012083058243200442080480412,15)
def p0a2a5aTags := dagTraceTags p0a2a5aMask 15 (dagTagBases p0a2a5aStock 0x732881b8ba4e0ec1c67 0x71008190284866c0425 15) 6 p0a2a5aData
def p0a2a5aCheck := dagCheckNode p0a2a5aMask p0a2a5aGoal none (dagKnownCloses p0a2a5aGoal p0a2a5aCuts) 4 p0a2a5aStates p0a2a5aMoves p0a2a5aLinks p0a2a5aSample p0a2a5aTags
def p0a2a5aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2a5aStock 6 token
  !dagAllowedRoot p0a2a5aWitnesses s.2.1 || dagLocal p0a2a5aMask p0a2a5aGoal none (dagKnownCloses p0a2a5aGoal p0a2a5aCuts) s ||
  dagRef 4 p0a2a5aStates p0a2a5aMoves p0a2a5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a5aRootAll_0 : treeBlock 0 32 p0a2a5aRootAt = true := by decide +kernel
theorem p0a2a5aRootAll : treeBlock 0 32 p0a2a5aRootAt = true := p0a2a5aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a5aNodeAll_0 : treeBlock 0 4 p0a2a5aCheck = true := by decide +kernel
theorem p0a2a5aNodeAll : treeBlock 0 4 p0a2a5aCheck = true := p0a2a5aNodeAll_0
theorem p0a2a5aRoots : dagCheckRoots p0a2a5aMask p0a2a5aGoal none (dagKnownCloses p0a2a5aGoal p0a2a5aCuts) p0a2a5aWitnesses (dagRef 4 p0a2a5aStates p0a2a5aMoves p0a2a5aLinks 0) p0a2a5aStock 6 = true := p0a2a5aRootAll
theorem p0a2a5aKnown : Known p0a2a5aCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a5a7aLower) p0a2a4a5aLower) p0a2a3b5aLower) p0a2a3a5a7aLower) p0a1a2a5aLower) p0a2a5a6aLower) p0a2a3a5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a5aLower : Lower p0a2a5aMask p0a2a5aStock p0a2a5aGoal 7 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p0a2a3a7aMask : Word := 0x50005000500050005000500050005
abbrev p0a2a3a7aGoal : Word := targetWord &&& p0a2a3a7aMask
def p0a2a3a7aStock := projectDAGStock p0a2a3a7aMask sBase [1, 4, 5, 6]
def p0a2a3a7aFact : Bound := (p0a2a3a7aMask,p0a2a3a7aStock,5,p0a2a3a7aGoal)
def p0a2a3a7aWitnesses := unpackWitnesses p0a2a3a7aStock [9232, 271362, 541698, 820226]
def p0a2a3a7aCuts : List Bound := [p0a2a3a4a7aFact]
def p0a2a3a7aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a2a3a7aData : Forest := fun _ => (0,0)
def p0a2a3a7aStates := dagTrace p0a2a3a7aMask p0a2a3a7aStock 4 p0a2a3a7aData
def p0a2a3a7aMoveCert : List (DagMoveRecord 256) := []
def p0a2a3a7aMoves := dagMoves p0a2a3a7aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3a7aAutos : DagMovesOK p0a2a3a7aMask p0a2a3a7aGoal 256 p0a2a3a7aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2a3a7aSample : DagSample := (0,0)
def p0a2a3a7aTags : Nat → List DagSignals := fun _ => []
def p0a2a3a7aCheck := dagCheckNode p0a2a3a7aMask p0a2a3a7aGoal none (dagKnownCloses p0a2a3a7aGoal p0a2a3a7aCuts) 0 p0a2a3a7aStates p0a2a3a7aMoves p0a2a3a7aLinks p0a2a3a7aSample p0a2a3a7aTags
def p0a2a3a7aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2a3a7aStock 4 token
  !dagAllowedRoot p0a2a3a7aWitnesses s.2.1 || dagLocal p0a2a3a7aMask p0a2a3a7aGoal none (dagKnownCloses p0a2a3a7aGoal p0a2a3a7aCuts) s ||
  dagRef 0 p0a2a3a7aStates p0a2a3a7aMoves p0a2a3a7aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3a7aRootAll_0 : treeBlock 0 16 p0a2a3a7aRootAt = true := by decide +kernel
theorem p0a2a3a7aRootAll : treeBlock 0 16 p0a2a3a7aRootAt = true := p0a2a3a7aRootAll_0
theorem p0a2a3a7aNodeAll : treeBlock 0 0 p0a2a3a7aCheck = true := rfl
theorem p0a2a3a7aRoots : dagCheckRoots p0a2a3a7aMask p0a2a3a7aGoal none (dagKnownCloses p0a2a3a7aGoal p0a2a3a7aCuts) p0a2a3a7aWitnesses (dagRef 0 p0a2a3a7aStates p0a2a3a7aMoves p0a2a3a7aLinks 0) p0a2a3a7aStock 4 = true := p0a2a3a7aRootAll
theorem p0a2a3a7aKnown : Known p0a2a3a7aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a3a4a7aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3a7aLower : Lower p0a2a3a7aMask p0a2a3a7aStock p0a2a3a7aGoal 5 := by
  apply lowerDag _ _ _ _ p0a2a3a7aAutos _ _ _ p0a2a3a7aKnown _ p0a2a3a7aRoots p0a2a3a7aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a2a3a7aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a2a3b7aMask : Word := 0x5000500050005000500050005000500
abbrev p0a2a3b7aGoal : Word := targetWord &&& p0a2a3b7aMask
def p0a2a3b7aStock := projectDAGStock p0a2a3b7aMask sBase [1, 4, 5, 6]
def p0a2a3b7aFact : Bound := (p0a2a3b7aMask,p0a2a3b7aStock,5,p0a2a3b7aGoal)
def p0a2a3b7aWitnesses := unpackWitnesses p0a2a3b7aStock [13336, 275466, 544776, 824330]
def p0a2a3b7aCuts : List Bound := [p0a2a3b5a7aFact]
def p0a2a3b7aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a2a3b7aData : Forest := fun _ => (0,0)
def p0a2a3b7aStates := dagTrace p0a2a3b7aMask p0a2a3b7aStock 4 p0a2a3b7aData
def p0a2a3b7aMoveCert : List (DagMoveRecord 256) := []
def p0a2a3b7aMoves := dagMoves p0a2a3b7aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3b7aAutos : DagMovesOK p0a2a3b7aMask p0a2a3b7aGoal 256 p0a2a3b7aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2a3b7aSample : DagSample := (0,0)
def p0a2a3b7aTags : Nat → List DagSignals := fun _ => []
def p0a2a3b7aCheck := dagCheckNode p0a2a3b7aMask p0a2a3b7aGoal none (dagKnownCloses p0a2a3b7aGoal p0a2a3b7aCuts) 0 p0a2a3b7aStates p0a2a3b7aMoves p0a2a3b7aLinks p0a2a3b7aSample p0a2a3b7aTags
def p0a2a3b7aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2a3b7aStock 4 token
  !dagAllowedRoot p0a2a3b7aWitnesses s.2.1 || dagLocal p0a2a3b7aMask p0a2a3b7aGoal none (dagKnownCloses p0a2a3b7aGoal p0a2a3b7aCuts) s ||
  dagRef 0 p0a2a3b7aStates p0a2a3b7aMoves p0a2a3b7aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3b7aRootAll_0 : treeBlock 0 16 p0a2a3b7aRootAt = true := by decide +kernel
theorem p0a2a3b7aRootAll : treeBlock 0 16 p0a2a3b7aRootAt = true := p0a2a3b7aRootAll_0
theorem p0a2a3b7aNodeAll : treeBlock 0 0 p0a2a3b7aCheck = true := rfl
theorem p0a2a3b7aRoots : dagCheckRoots p0a2a3b7aMask p0a2a3b7aGoal none (dagKnownCloses p0a2a3b7aGoal p0a2a3b7aCuts) p0a2a3b7aWitnesses (dagRef 0 p0a2a3b7aStates p0a2a3b7aMoves p0a2a3b7aLinks 0) p0a2a3b7aStock 4 = true := p0a2a3b7aRootAll
theorem p0a2a3b7aKnown : Known p0a2a3b7aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a3b5a7aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3b7aLower : Lower p0a2a3b7aMask p0a2a3b7aStock p0a2a3b7aGoal 5 := by
  apply lowerDag _ _ _ _ p0a2a3b7aAutos _ _ _ p0a2a3b7aKnown _ p0a2a3b7aRoots p0a2a3b7aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a2a3b7aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a2a6a7aMask : Word := 0x505050505050505
abbrev p0a2a6a7aGoal : Word := targetWord &&& p0a2a6a7aMask
def p0a2a6a7aStock := projectDAGStock p0a2a6a7aMask sBase [1, 3, 4, 5]
def p0a2a6a7aFact : Bound := (p0a2a6a7aMask,p0a2a6a7aStock,4,p0a2a6a7aGoal)
def p0a2a6a7aWitnesses := unpackWitnesses p0a2a6a7aStock [9232, 282656, 533506, 803842]
def p0a2a6a7aCuts : List Bound := []
def p0a2a6a7aLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p0a2a6a7aData : Forest := fun i => decodeNode 1 5 0x1e i
def p0a2a6a7aStates := dagTrace p0a2a6a7aMask p0a2a6a7aStock 3 p0a2a6a7aData
def p0a2a6a7aMoveCert : List (DagMoveRecord 256) := []
def p0a2a6a7aMoves := dagMoves p0a2a6a7aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a6a7aAutos : DagMovesOK p0a2a6a7aMask p0a2a6a7aGoal 256 p0a2a6a7aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2a6a7aSample : DagSample := (0x30281008814220c0481412,5)
def p0a2a6a7aTags := dagTraceTags p0a2a6a7aMask 5 (dagTagBases p0a2a6a7aStock 0xe0e0f 0x44ae5 5) 3 p0a2a6a7aData
def p0a2a6a7aCheck := dagCheckNode p0a2a6a7aMask p0a2a6a7aGoal none (dagKnownCloses p0a2a6a7aGoal p0a2a6a7aCuts) 1 p0a2a6a7aStates p0a2a6a7aMoves p0a2a6a7aLinks p0a2a6a7aSample p0a2a6a7aTags
def p0a2a6a7aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2a6a7aStock 3 token
  !dagAllowedRoot p0a2a6a7aWitnesses s.2.1 || dagLocal p0a2a6a7aMask p0a2a6a7aGoal none (dagKnownCloses p0a2a6a7aGoal p0a2a6a7aCuts) s ||
  dagRef 1 p0a2a6a7aStates p0a2a6a7aMoves p0a2a6a7aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a6a7aRootAll_0 : treeBlock 0 16 p0a2a6a7aRootAt = true := by decide +kernel
theorem p0a2a6a7aRootAll : treeBlock 0 16 p0a2a6a7aRootAt = true := p0a2a6a7aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a6a7aNodeAll_0 : treeBlock 0 1 p0a2a6a7aCheck = true := by decide +kernel
theorem p0a2a6a7aNodeAll : treeBlock 0 1 p0a2a6a7aCheck = true := p0a2a6a7aNodeAll_0
theorem p0a2a6a7aRoots : dagCheckRoots p0a2a6a7aMask p0a2a6a7aGoal none (dagKnownCloses p0a2a6a7aGoal p0a2a6a7aCuts) p0a2a6a7aWitnesses (dagRef 1 p0a2a6a7aStates p0a2a6a7aMoves p0a2a6a7aLinks 0) p0a2a6a7aStock 3 = true := p0a2a6a7aRootAll
theorem p0a2a6a7aKnown : Known p0a2a6a7aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a6a7aLower : Lower p0a2a6a7aMask p0a2a6a7aStock p0a2a6a7aGoal 4 := by
  apply lowerDag _ _ _ _ p0a2a6a7aAutos _ _ _ p0a2a6a7aKnown _ p0a2a6a7aRoots p0a2a6a7aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a2a7aMask : Word := 0x5050505050505050505050505050505
abbrev p0a2a7aGoal : Word := targetWord &&& p0a2a7aMask
def p0a2a7aStock := projectDAGStock p0a2a7aMask sBase [1, 3, 4, 5, 6]
def p0a2a7aFact : Bound := (p0a2a7aMask,p0a2a7aStock,7,p0a2a7aGoal)
def p0a2a7aWitnesses := unpackWitnesses p0a2a7aStock [9232, 282656, 533506, 803842, 1082370]
def p0a2a7aCuts : List Bound := [p0a2a3a7aFact, p0a2a4a7aFact, p0a1a2a7aFact, p0a2a3a5a7aFact, p0a2a3b7aFact, p0a2a5a7aFact, p0a2a6a7aFact]
def p0a2a7aLinks : DagLinks := dagLookupLinks 0x10840e1 0x787080dc804001f 5 2 12 3 0 3
def p0a2a7aData : Forest := fun i => decodeNode 1 13 0xc3881bc02203e i
def p0a2a7aStates := dagTrace p0a2a7aMask p0a2a7aStock 6 p0a2a7aData
def p0a2a7aMoveCert : List (DagMoveRecord 256) := []
def p0a2a7aMoves := dagMoves p0a2a7aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a7aAutos : DagMovesOK p0a2a7aMask p0a2a7aGoal 256 p0a2a7aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2a7aSample : DagSample := (0x4060241081442100a040222018090580c0683058180e004220c0e00412201080442,15)
def p0a2a7aTags := dagTraceTags p0a2a7aMask 15 (dagTagBases p0a2a7aStock 0x73439c7007b04f43497 0x2302984003a18e41015 15) 6 p0a2a7aData
def p0a2a7aCheck := dagCheckNode p0a2a7aMask p0a2a7aGoal none (dagKnownCloses p0a2a7aGoal p0a2a7aCuts) 4 p0a2a7aStates p0a2a7aMoves p0a2a7aLinks p0a2a7aSample p0a2a7aTags
def p0a2a7aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2a7aStock 6 token
  !dagAllowedRoot p0a2a7aWitnesses s.2.1 || dagLocal p0a2a7aMask p0a2a7aGoal none (dagKnownCloses p0a2a7aGoal p0a2a7aCuts) s ||
  dagRef 4 p0a2a7aStates p0a2a7aMoves p0a2a7aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a7aRootAll_0 : treeBlock 0 32 p0a2a7aRootAt = true := by decide +kernel
theorem p0a2a7aRootAll : treeBlock 0 32 p0a2a7aRootAt = true := p0a2a7aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a7aNodeAll_0 : treeBlock 0 4 p0a2a7aCheck = true := by decide +kernel
theorem p0a2a7aNodeAll : treeBlock 0 4 p0a2a7aCheck = true := p0a2a7aNodeAll_0
theorem p0a2a7aRoots : dagCheckRoots p0a2a7aMask p0a2a7aGoal none (dagKnownCloses p0a2a7aGoal p0a2a7aCuts) p0a2a7aWitnesses (dagRef 4 p0a2a7aStates p0a2a7aMoves p0a2a7aLinks 0) p0a2a7aStock 6 = true := p0a2a7aRootAll
theorem p0a2a7aKnown : Known p0a2a7aCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a6a7aLower) p0a2a5a7aLower) p0a2a3b7aLower) p0a2a3a5a7aLower) p0a1a2a7aLower) p0a2a4a7aLower) p0a2a3a7aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a7aLower : Lower p0a2a7aMask p0a2a7aStock p0a2a7aGoal 7 := by
  apply lowerDag _ _ _ _ p0a2a7aAutos _ _ _ p0a2a7aKnown _ p0a2a7aRoots p0a2a7aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a2a7aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p0a2a3a6aMask : Word := 0x500050005000500000000000000000005000500050005
abbrev p0a2a3a6aGoal : Word := targetWord &&& p0a2a3a6aMask
def p0a2a3a6aStock := projectDAGStock p0a2a3a6aMask sBase [1, 4, 5, 7]
def p0a2a3a6aFact : Bound := (p0a2a3a6aMask,p0a2a3a6aStock,5,p0a2a3a6aGoal)
def p0a2a3a6aWitnesses := unpackWitnesses p0a2a3a6aStock [9232, 271362, 541698, 852994]
def p0a2a3a6aCuts : List Bound := [p0a2a3a4a6aFact]
def p0a2a3a6aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a2a3a6aData : Forest := fun _ => (0,0)
def p0a2a3a6aStates := dagTrace p0a2a3a6aMask p0a2a3a6aStock 4 p0a2a3a6aData
def p0a2a3a6aMoveCert : List (DagMoveRecord 256) := []
def p0a2a3a6aMoves := dagMoves p0a2a3a6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3a6aAutos : DagMovesOK p0a2a3a6aMask p0a2a3a6aGoal 256 p0a2a3a6aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2a3a6aSample : DagSample := (0,0)
def p0a2a3a6aTags : Nat → List DagSignals := fun _ => []
def p0a2a3a6aCheck := dagCheckNode p0a2a3a6aMask p0a2a3a6aGoal none (dagKnownCloses p0a2a3a6aGoal p0a2a3a6aCuts) 0 p0a2a3a6aStates p0a2a3a6aMoves p0a2a3a6aLinks p0a2a3a6aSample p0a2a3a6aTags
def p0a2a3a6aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2a3a6aStock 4 token
  !dagAllowedRoot p0a2a3a6aWitnesses s.2.1 || dagLocal p0a2a3a6aMask p0a2a3a6aGoal none (dagKnownCloses p0a2a3a6aGoal p0a2a3a6aCuts) s ||
  dagRef 0 p0a2a3a6aStates p0a2a3a6aMoves p0a2a3a6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3a6aRootAll_0 : treeBlock 0 16 p0a2a3a6aRootAt = true := by decide +kernel
theorem p0a2a3a6aRootAll : treeBlock 0 16 p0a2a3a6aRootAt = true := p0a2a3a6aRootAll_0
theorem p0a2a3a6aNodeAll : treeBlock 0 0 p0a2a3a6aCheck = true := rfl
theorem p0a2a3a6aRoots : dagCheckRoots p0a2a3a6aMask p0a2a3a6aGoal none (dagKnownCloses p0a2a3a6aGoal p0a2a3a6aCuts) p0a2a3a6aWitnesses (dagRef 0 p0a2a3a6aStates p0a2a3a6aMoves p0a2a3a6aLinks 0) p0a2a3a6aStock 4 = true := p0a2a3a6aRootAll
theorem p0a2a3a6aKnown : Known p0a2a3a6aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a3a4a6aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3a6aLower : Lower p0a2a3a6aMask p0a2a3a6aStock p0a2a3a6aGoal 5 := by
  apply lowerDag _ _ _ _ p0a2a3a6aAutos _ _ _ p0a2a3a6aKnown _ p0a2a3a6aRoots p0a2a3a6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a2a3a6aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a2a6aMask : Word := 0x50505050505050500000000000000000505050505050505
abbrev p0a2a6aGoal : Word := targetWord &&& p0a2a6aMask
def p0a2a6aStock := projectDAGStock p0a2a6aMask sBase [1, 3, 4, 5, 7]
def p0a2a6aFact : Bound := (p0a2a6aMask,p0a2a6aStock,7,p0a2a6aGoal)
def p0a2a6aWitnesses := unpackWitnesses p0a2a6aStock [9232, 282656, 533506, 803842, 1115138]
def p0a2a6aCuts : List Bound := [p0a1a2a6aFact, p0a2a3a6aFact, p0a2a4a6aFact, p0a2a5a6aFact, p0a2a6a7aFact]
def p0a2a6aLinks : DagLinks := dagLookupLinks 0x119 0x70e001f 3 1 12 2 0 2
def p0a2a6aData : Forest := fun i => decodeNode 1 13 0x30e203e i
def p0a2a6aStates := dagTrace p0a2a6aMask p0a2a6aStock 6 p0a2a6aData
def p0a2a6aMoveCert : List (DagMoveRecord 256) := []
def p0a2a6aMoves := dagMoves p0a2a6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a6aAutos : DagMovesOK p0a2a6aMask p0a2a6aGoal 256 p0a2a6aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2a6aSample : DagSample := (0x40280108840208141a4024004220c06860b04022060380c0e04022010480482,14)
def p0a2a6aTags := dagTraceTags p0a2a6aMask 14 (dagTagBases p0a2a6aStock 0x3a6185706da52e0d87 0x2a2001500d85220503 14) 6 p0a2a6aData
def p0a2a6aCheck := dagCheckNode p0a2a6aMask p0a2a6aGoal none (dagKnownCloses p0a2a6aGoal p0a2a6aCuts) 2 p0a2a6aStates p0a2a6aMoves p0a2a6aLinks p0a2a6aSample p0a2a6aTags
def p0a2a6aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2a6aStock 6 token
  !dagAllowedRoot p0a2a6aWitnesses s.2.1 || dagLocal p0a2a6aMask p0a2a6aGoal none (dagKnownCloses p0a2a6aGoal p0a2a6aCuts) s ||
  dagRef 2 p0a2a6aStates p0a2a6aMoves p0a2a6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a6aRootAll_0 : treeBlock 0 32 p0a2a6aRootAt = true := by decide +kernel
theorem p0a2a6aRootAll : treeBlock 0 32 p0a2a6aRootAt = true := p0a2a6aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a6aNodeAll_0 : treeBlock 0 2 p0a2a6aCheck = true := by decide +kernel
theorem p0a2a6aNodeAll : treeBlock 0 2 p0a2a6aCheck = true := p0a2a6aNodeAll_0
theorem p0a2a6aRoots : dagCheckRoots p0a2a6aMask p0a2a6aGoal none (dagKnownCloses p0a2a6aGoal p0a2a6aCuts) p0a2a6aWitnesses (dagRef 2 p0a2a6aStates p0a2a6aMoves p0a2a6aLinks 0) p0a2a6aStock 6 = true := p0a2a6aRootAll
theorem p0a2a6aKnown : Known p0a2a6aCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a6a7aLower) p0a2a5a6aLower) p0a2a4a6aLower) p0a2a3a6aLower) p0a1a2a6aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a6aLower : Lower p0a2a6aMask p0a2a6aStock p0a2a6aGoal 7 := by
  apply lowerDag _ _ _ _ p0a2a6aAutos _ _ _ p0a2a6aKnown _ p0a2a6aRoots p0a2a6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a2a6aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p0a2a3bMask : Word := 0x500050005000500050005000500050005000500050005000500050005000500
abbrev p0a2a3bGoal : Word := targetWord &&& p0a2a3bMask
def p0a2a3bStock := projectDAGStock p0a2a3bMask sBase [1, 4, 5, 6, 7]
def p0a2a3bFact : Bound := (p0a2a3bMask,p0a2a3bStock,6,p0a2a3bGoal)
def p0a2a3bWitnesses := unpackWitnesses p0a2a3bStock [13336, 275466, 544776, 824330, 1118216]
def p0a2a3bCuts : List Bound := [p0a2a3b5aFact]
def p0a2a3bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a2a3bData : Forest := fun _ => (0,0)
def p0a2a3bStates := dagTrace p0a2a3bMask p0a2a3bStock 5 p0a2a3bData
def p0a2a3bMoveCert : List (DagMoveRecord 256) := []
def p0a2a3bMoves := dagMoves p0a2a3bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3bAutos : DagMovesOK p0a2a3bMask p0a2a3bGoal 256 p0a2a3bMoves := dagMovesOfCheck (by decide +kernel)
def p0a2a3bSample : DagSample := (0,0)
def p0a2a3bTags : Nat → List DagSignals := fun _ => []
def p0a2a3bCheck := dagCheckNode p0a2a3bMask p0a2a3bGoal none (dagKnownCloses p0a2a3bGoal p0a2a3bCuts) 0 p0a2a3bStates p0a2a3bMoves p0a2a3bLinks p0a2a3bSample p0a2a3bTags
def p0a2a3bRootAt (token : Nat) : Bool :=
  let s := rootState p0a2a3bStock 5 token
  !dagAllowedRoot p0a2a3bWitnesses s.2.1 || dagLocal p0a2a3bMask p0a2a3bGoal none (dagKnownCloses p0a2a3bGoal p0a2a3bCuts) s ||
  dagRef 0 p0a2a3bStates p0a2a3bMoves p0a2a3bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3bRootAll_0 : treeBlock 0 32 p0a2a3bRootAt = true := by decide +kernel
theorem p0a2a3bRootAll : treeBlock 0 32 p0a2a3bRootAt = true := p0a2a3bRootAll_0
theorem p0a2a3bNodeAll : treeBlock 0 0 p0a2a3bCheck = true := rfl
theorem p0a2a3bRoots : dagCheckRoots p0a2a3bMask p0a2a3bGoal none (dagKnownCloses p0a2a3bGoal p0a2a3bCuts) p0a2a3bWitnesses (dagRef 0 p0a2a3bStates p0a2a3bMoves p0a2a3bLinks 0) p0a2a3bStock 5 = true := p0a2a3bRootAll
theorem p0a2a3bKnown : Known p0a2a3bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a3b5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3bLower : Lower p0a2a3bMask p0a2a3bStock p0a2a3bGoal 6 := by
  apply lowerDag _ _ _ _ p0a2a3bAutos _ _ _ p0a2a3bKnown _ p0a2a3bRoots p0a2a3bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a2a3bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a2a3aMask : Word := 0x5000500050005000500050005000500050005000500050005000500050005
abbrev p0a2a3aGoal : Word := targetWord &&& p0a2a3aMask
def p0a2a3aStock := projectDAGStock p0a2a3aMask sBase [1, 4, 5, 6, 7]
def p0a2a3aFact : Bound := (p0a2a3aMask,p0a2a3aStock,6,p0a2a3aGoal)
def p0a2a3aWitnesses := unpackWitnesses p0a2a3aStock [9232, 271362, 541698, 820226, 1115138]
def p0a2a3aCuts : List Bound := [p0a2a3a4aFact]
def p0a2a3aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a2a3aData : Forest := fun _ => (0,0)
def p0a2a3aStates := dagTrace p0a2a3aMask p0a2a3aStock 5 p0a2a3aData
def p0a2a3aMoveCert : List (DagMoveRecord 256) := []
def p0a2a3aMoves := dagMoves p0a2a3aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3aAutos : DagMovesOK p0a2a3aMask p0a2a3aGoal 256 p0a2a3aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2a3aSample : DagSample := (0,0)
def p0a2a3aTags : Nat → List DagSignals := fun _ => []
def p0a2a3aCheck := dagCheckNode p0a2a3aMask p0a2a3aGoal none (dagKnownCloses p0a2a3aGoal p0a2a3aCuts) 0 p0a2a3aStates p0a2a3aMoves p0a2a3aLinks p0a2a3aSample p0a2a3aTags
def p0a2a3aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2a3aStock 5 token
  !dagAllowedRoot p0a2a3aWitnesses s.2.1 || dagLocal p0a2a3aMask p0a2a3aGoal none (dagKnownCloses p0a2a3aGoal p0a2a3aCuts) s ||
  dagRef 0 p0a2a3aStates p0a2a3aMoves p0a2a3aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3aRootAll_0 : treeBlock 0 32 p0a2a3aRootAt = true := by decide +kernel
theorem p0a2a3aRootAll : treeBlock 0 32 p0a2a3aRootAt = true := p0a2a3aRootAll_0
theorem p0a2a3aNodeAll : treeBlock 0 0 p0a2a3aCheck = true := rfl
theorem p0a2a3aRoots : dagCheckRoots p0a2a3aMask p0a2a3aGoal none (dagKnownCloses p0a2a3aGoal p0a2a3aCuts) p0a2a3aWitnesses (dagRef 0 p0a2a3aStates p0a2a3aMoves p0a2a3aLinks 0) p0a2a3aStock 5 = true := p0a2a3aRootAll
theorem p0a2a3aKnown : Known p0a2a3aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a3a4aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a3aLower : Lower p0a2a3aMask p0a2a3aStock p0a2a3aGoal 6 := by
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

def p0a2aMask : Word := 0x505050505050505050505050505050505050505050505050505050505050505
abbrev p0a2aGoal : Word := targetWord &&& p0a2aMask
def p0a2aStock := projectDAGStock p0a2aMask sBase [1, 3, 4, 5, 6, 7]
def p0a2aFact : Bound := (p0a2aMask,p0a2aStock,9,p0a2aGoal)
def p0a2aWitnesses := unpackWitnesses p0a2aStock [9232, 282656, 533506, 803842, 1082370, 1377282]
def p0a2aCuts : List Bound := [p0a2a4aFact, p0a2a5aFact, p0a2a7aFact, p0a2a6aFact, p0a1a2aFact, p0a2a3bFact, p0a2a3aFact]
def p0a2aLinks : DagLinks := dagLookupLinks 0x315a44e1 0x262931478a204481003f 5 2 10 3 0 3
def p0a2aData : Forest := fun i => decodeNode 2 12 0xc52c510450210fc i
def p0a2aStates := dagTrace p0a2aMask p0a2aStock 8 p0a2aData
def p0a2aMoveCert : List (DagMoveRecord 256) := []
def p0a2aMoves := dagMoves p0a2aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2aAutos : DagMovesOK p0a2aMask p0a2aGoal 256 p0a2aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2aSample : DagSample := (0xc06980c2181c060b00120980e00512830380506890c8180c860386034040a01018004222412980c8,18)
def p0a2aTags := dagTraceTags p0a2aMask 18 (dagTagBases p0a2aStock 0x5c4c5992b35372c6e083d0f2a86 0x44085112330362c4c083c082a04 18) 8 p0a2aData
def p0a2aCheck := dagCheckNode p0a2aMask p0a2aGoal none (dagKnownCloses p0a2aGoal p0a2aCuts) 5 p0a2aStates p0a2aMoves p0a2aLinks p0a2aSample p0a2aTags
def p0a2aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2aStock 8 token
  !dagAllowedRoot p0a2aWitnesses s.2.1 || dagLocal p0a2aMask p0a2aGoal none (dagKnownCloses p0a2aGoal p0a2aCuts) s ||
  dagRef 5 p0a2aStates p0a2aMoves p0a2aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2aRootAll_0 : treeBlock 0 64 p0a2aRootAt = true := by decide +kernel
theorem p0a2aRootAll : treeBlock 0 64 p0a2aRootAt = true := p0a2aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2aNodeAll_0 : treeBlock 0 5 p0a2aCheck = true := by decide +kernel
theorem p0a2aNodeAll : treeBlock 0 5 p0a2aCheck = true := p0a2aNodeAll_0
theorem p0a2aRoots : dagCheckRoots p0a2aMask p0a2aGoal none (dagKnownCloses p0a2aGoal p0a2aCuts) p0a2aWitnesses (dagRef 5 p0a2aStates p0a2aMoves p0a2aLinks 0) p0a2aStock 8 = true := p0a2aRootAll
theorem p0a2aKnown : Known p0a2aCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a3aLower) p0a2a3bLower) p0a1a2aLower) p0a2a6aLower) p0a2a7aLower) p0a2a5aLower) p0a2a4aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2aLower : Lower p0a2aMask p0a2aStock p0a2aGoal 9 := by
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

def p0a3a4a7aMask : Word := 0x55000000550000005500000055
abbrev p0a3a4a7aGoal : Word := targetWord &&& p0a3a4a7aMask
def p0a3a4a7aStock := projectDAGStock p0a3a4a7aMask sBase [1, 2, 5, 6]
def p0a3a4a7aFact : Bound := (p0a3a4a7aMask,p0a3a4a7aStock,5,p0a3a4a7aGoal)
def p0a3a4a7aWitnesses := unpackWitnesses p0a3a4a7aStock [17440, 297024, 541698, 820226]
def p0a3a4a7aCuts : List Bound := [p0a2a3a4a7aFact]
def p0a3a4a7aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a3a4a7aData : Forest := fun _ => (0,0)
def p0a3a4a7aStates := dagTrace p0a3a4a7aMask p0a3a4a7aStock 4 p0a3a4a7aData
def p0a3a4a7aMoveCert : List (DagMoveRecord 256) := []
def p0a3a4a7aMoves := dagMoves p0a3a4a7aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a4a7aAutos : DagMovesOK p0a3a4a7aMask p0a3a4a7aGoal 256 p0a3a4a7aMoves := dagMovesOfCheck (by decide +kernel)
def p0a3a4a7aSample : DagSample := (0,0)
def p0a3a4a7aTags : Nat → List DagSignals := fun _ => []
def p0a3a4a7aCheck := dagCheckNode p0a3a4a7aMask p0a3a4a7aGoal none (dagKnownCloses p0a3a4a7aGoal p0a3a4a7aCuts) 0 p0a3a4a7aStates p0a3a4a7aMoves p0a3a4a7aLinks p0a3a4a7aSample p0a3a4a7aTags
def p0a3a4a7aRootAt (token : Nat) : Bool :=
  let s := rootState p0a3a4a7aStock 4 token
  !dagAllowedRoot p0a3a4a7aWitnesses s.2.1 || dagLocal p0a3a4a7aMask p0a3a4a7aGoal none (dagKnownCloses p0a3a4a7aGoal p0a3a4a7aCuts) s ||
  dagRef 0 p0a3a4a7aStates p0a3a4a7aMoves p0a3a4a7aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a4a7aRootAll_0 : treeBlock 0 16 p0a3a4a7aRootAt = true := by decide +kernel
theorem p0a3a4a7aRootAll : treeBlock 0 16 p0a3a4a7aRootAt = true := p0a3a4a7aRootAll_0
theorem p0a3a4a7aNodeAll : treeBlock 0 0 p0a3a4a7aCheck = true := rfl
theorem p0a3a4a7aRoots : dagCheckRoots p0a3a4a7aMask p0a3a4a7aGoal none (dagKnownCloses p0a3a4a7aGoal p0a3a4a7aCuts) p0a3a4a7aWitnesses (dagRef 0 p0a3a4a7aStates p0a3a4a7aMoves p0a3a4a7aLinks 0) p0a3a4a7aStock 4 = true := p0a3a4a7aRootAll
theorem p0a3a4a7aKnown : Known p0a3a4a7aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a3a4a7aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a4a7aLower : Lower p0a3a4a7aMask p0a3a4a7aStock p0a3a4a7aGoal 5 := by
  apply lowerDag _ _ _ _ p0a3a4a7aAutos _ _ _ p0a3a4a7aKnown _ p0a3a4a7aRoots p0a3a4a7aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a3a4a7aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a2b3a4a6aMask : Word := 0x500000005000000000000000000000005000000050
abbrev p0a2b3a4a6aGoal : Word := targetWord &&& p0a2b3a4a6aMask
def p0a2b3a4a6aStock := projectDAGStock p0a2b3a4a6aMask sBase [1, 5, 7]
def p0a2b3a4a6aFact : Bound := (p0a2b3a4a6aMask,p0a2b3a4a6aStock,4,p0a2b3a4a6aGoal)
def p0a2b3a4a6aWitnesses := unpackWitnesses p0a2b3a4a6aStock [19492, 281606, 592902]
def p0a2b3a4a6aCuts : List Bound := []
def p0a2b3a4a6aLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p0a2b3a4a6aData : Forest := fun i => decodeNode 1 4 0xe i
def p0a2b3a4a6aStates := dagTrace p0a2b3a4a6aMask p0a2b3a4a6aStock 3 p0a2b3a4a6aData
def p0a2b3a4a6aMoveCert : List (DagMoveRecord 256) := []
def p0a2b3a4a6aMoves := dagMoves p0a2b3a4a6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b3a4a6aAutos : DagMovesOK p0a2b3a4a6aMask p0a2b3a4a6aGoal 256 p0a2b3a4a6aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2b3a4a6aSample : DagSample := (0x422900c861209848a4422180c26,6)
def p0a2b3a4a6aTags := dagTraceTags p0a2b3a4a6aMask 6 (dagTagBases p0a2b3a4a6aStock 0x36b5b 0x22311 6) 3 p0a2b3a4a6aData
def p0a2b3a4a6aCheck := dagCheckNode p0a2b3a4a6aMask p0a2b3a4a6aGoal none (dagKnownCloses p0a2b3a4a6aGoal p0a2b3a4a6aCuts) 1 p0a2b3a4a6aStates p0a2b3a4a6aMoves p0a2b3a4a6aLinks p0a2b3a4a6aSample p0a2b3a4a6aTags
def p0a2b3a4a6aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2b3a4a6aStock 3 token
  !dagAllowedRoot p0a2b3a4a6aWitnesses s.2.1 || dagLocal p0a2b3a4a6aMask p0a2b3a4a6aGoal none (dagKnownCloses p0a2b3a4a6aGoal p0a2b3a4a6aCuts) s ||
  dagRef 1 p0a2b3a4a6aStates p0a2b3a4a6aMoves p0a2b3a4a6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b3a4a6aRootAll_0 : treeBlock 0 8 p0a2b3a4a6aRootAt = true := by decide +kernel
theorem p0a2b3a4a6aRootAll : treeBlock 0 8 p0a2b3a4a6aRootAt = true := p0a2b3a4a6aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b3a4a6aNodeAll_0 : treeBlock 0 1 p0a2b3a4a6aCheck = true := by decide +kernel
theorem p0a2b3a4a6aNodeAll : treeBlock 0 1 p0a2b3a4a6aCheck = true := p0a2b3a4a6aNodeAll_0
theorem p0a2b3a4a6aRoots : dagCheckRoots p0a2b3a4a6aMask p0a2b3a4a6aGoal none (dagKnownCloses p0a2b3a4a6aGoal p0a2b3a4a6aCuts) p0a2b3a4a6aWitnesses (dagRef 1 p0a2b3a4a6aStates p0a2b3a4a6aMoves p0a2b3a4a6aLinks 0) p0a2b3a4a6aStock 3 = true := p0a2b3a4a6aRootAll
theorem p0a2b3a4a6aKnown : Known p0a2b3a4a6aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b3a4a6aLower : Lower p0a2b3a4a6aMask p0a2b3a4a6aStock p0a2b3a4a6aGoal 4 := by
  apply lowerDag _ _ _ _ p0a2b3a4a6aAutos _ _ _ p0a2b3a4a6aKnown _ p0a2b3a4a6aRoots p0a2b3a4a6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a2b3a4aMask : Word := 0x5000000050000000500000005000000050000000500000005000000050
abbrev p0a2b3a4aGoal : Word := targetWord &&& p0a2b3a4aMask
def p0a2b3a4aStock := projectDAGStock p0a2b3a4aMask sBase [1, 5, 6, 7]
def p0a2b3a4aFact : Bound := (p0a2b3a4aMask,p0a2b3a4aStock,5,p0a2b3a4aGoal)
def p0a2b3a4aWitnesses := unpackWitnesses p0a2b3a4aStock [19492, 281606, 559108, 855046]
def p0a2b3a4aCuts : List Bound := [p0a2b3a4a6aFact]
def p0a2b3a4aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a2b3a4aData : Forest := fun _ => (0,0)
def p0a2b3a4aStates := dagTrace p0a2b3a4aMask p0a2b3a4aStock 4 p0a2b3a4aData
def p0a2b3a4aMoveCert : List (DagMoveRecord 256) := []
def p0a2b3a4aMoves := dagMoves p0a2b3a4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b3a4aAutos : DagMovesOK p0a2b3a4aMask p0a2b3a4aGoal 256 p0a2b3a4aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2b3a4aSample : DagSample := (0,0)
def p0a2b3a4aTags : Nat → List DagSignals := fun _ => []
def p0a2b3a4aCheck := dagCheckNode p0a2b3a4aMask p0a2b3a4aGoal none (dagKnownCloses p0a2b3a4aGoal p0a2b3a4aCuts) 0 p0a2b3a4aStates p0a2b3a4aMoves p0a2b3a4aLinks p0a2b3a4aSample p0a2b3a4aTags
def p0a2b3a4aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2b3a4aStock 4 token
  !dagAllowedRoot p0a2b3a4aWitnesses s.2.1 || dagLocal p0a2b3a4aMask p0a2b3a4aGoal none (dagKnownCloses p0a2b3a4aGoal p0a2b3a4aCuts) s ||
  dagRef 0 p0a2b3a4aStates p0a2b3a4aMoves p0a2b3a4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b3a4aRootAll_0 : treeBlock 0 16 p0a2b3a4aRootAt = true := by decide +kernel
theorem p0a2b3a4aRootAll : treeBlock 0 16 p0a2b3a4aRootAt = true := p0a2b3a4aRootAll_0
theorem p0a2b3a4aNodeAll : treeBlock 0 0 p0a2b3a4aCheck = true := rfl
theorem p0a2b3a4aRoots : dagCheckRoots p0a2b3a4aMask p0a2b3a4aGoal none (dagKnownCloses p0a2b3a4aGoal p0a2b3a4aCuts) p0a2b3a4aWitnesses (dagRef 0 p0a2b3a4aStates p0a2b3a4aMoves p0a2b3a4aLinks 0) p0a2b3a4aStock 4 = true := p0a2b3a4aRootAll
theorem p0a2b3a4aKnown : Known p0a2b3a4aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2b3a4a6aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b3a4aLower : Lower p0a2b3a4aMask p0a2b3a4aStock p0a2b3a4aGoal 5 := by
  apply lowerDag _ _ _ _ p0a2b3a4aAutos _ _ _ p0a2b3a4aKnown _ p0a2b3a4aRoots p0a2b3a4aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a2b3a4aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a3a4a5aMask : Word := 0x55000000000000005500000000000000550000000000000055
abbrev p0a3a4a5aGoal : Word := targetWord &&& p0a3a4a5aMask
def p0a3a4a5aStock := projectDAGStock p0a3a4a5aMask sBase [1, 2, 6, 7]
def p0a3a4a5aFact : Bound := (p0a3a4a5aMask,p0a3a4a5aStock,4,p0a3a4a5aGoal)
def p0a3a4a5aWitnesses := unpackWitnesses p0a3a4a5aStock [33856, 297024, 558082, 852994]
def p0a3a4a5aCuts : List Bound := []
def p0a3a4a5aLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p0a3a4a5aData : Forest := fun i => decodeNode 1 5 0x1e i
def p0a3a4a5aStates := dagTrace p0a3a4a5aMask p0a3a4a5aStock 3 p0a3a4a5aData
def p0a3a4a5aMoveCert : List (DagMoveRecord 256) := []
def p0a3a4a5aMoves := dagMoves p0a3a4a5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a4a5aAutos : DagMovesOK p0a3a4a5aMask p0a3a4a5aGoal 256 p0a3a4a5aMoves := dagMovesOfCheck (by decide +kernel)
def p0a3a4a5aSample : DagSample := (0x10844201098044422080c42,5)
def p0a3a4a5aTags := dagTraceTags p0a3a4a5aMask 5 (dagTagBases p0a3a4a5aStock 0x1768b 0xb3261 5) 3 p0a3a4a5aData
def p0a3a4a5aCheck := dagCheckNode p0a3a4a5aMask p0a3a4a5aGoal none (dagKnownCloses p0a3a4a5aGoal p0a3a4a5aCuts) 1 p0a3a4a5aStates p0a3a4a5aMoves p0a3a4a5aLinks p0a3a4a5aSample p0a3a4a5aTags
def p0a3a4a5aRootAt (token : Nat) : Bool :=
  let s := rootState p0a3a4a5aStock 3 token
  !dagAllowedRoot p0a3a4a5aWitnesses s.2.1 || dagLocal p0a3a4a5aMask p0a3a4a5aGoal none (dagKnownCloses p0a3a4a5aGoal p0a3a4a5aCuts) s ||
  dagRef 1 p0a3a4a5aStates p0a3a4a5aMoves p0a3a4a5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a4a5aRootAll_0 : treeBlock 0 16 p0a3a4a5aRootAt = true := by decide +kernel
theorem p0a3a4a5aRootAll : treeBlock 0 16 p0a3a4a5aRootAt = true := p0a3a4a5aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a4a5aNodeAll_0 : treeBlock 0 1 p0a3a4a5aCheck = true := by decide +kernel
theorem p0a3a4a5aNodeAll : treeBlock 0 1 p0a3a4a5aCheck = true := p0a3a4a5aNodeAll_0
theorem p0a3a4a5aRoots : dagCheckRoots p0a3a4a5aMask p0a3a4a5aGoal none (dagKnownCloses p0a3a4a5aGoal p0a3a4a5aCuts) p0a3a4a5aWitnesses (dagRef 1 p0a3a4a5aStates p0a3a4a5aMoves p0a3a4a5aLinks 0) p0a3a4a5aStock 3 = true := p0a3a4a5aRootAll
theorem p0a3a4a5aKnown : Known p0a3a4a5aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a4a5aLower : Lower p0a3a4a5aMask p0a3a4a5aStock p0a3a4a5aGoal 4 := by
  apply lowerDag _ _ _ _ p0a3a4a5aAutos _ _ _ p0a3a4a5aKnown _ p0a3a4a5aRoots p0a3a4a5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a3a4a6aMask : Word := 0x550000005500000000000000000000005500000055
abbrev p0a3a4a6aGoal : Word := targetWord &&& p0a3a4a6aMask
def p0a3a4a6aStock := projectDAGStock p0a3a4a6aMask sBase [1, 2, 5, 7]
def p0a3a4a6aFact : Bound := (p0a3a4a6aMask,p0a3a4a6aStock,4,p0a3a4a6aGoal)
def p0a3a4a6aWitnesses := unpackWitnesses p0a3a4a6aStock [17440, 541698, 852994]
def p0a3a4a6aCuts : List Bound := [p0a2a3a4a6aFact]
def p0a3a4a6aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a3a4a6aData : Forest := fun _ => (0,0)
def p0a3a4a6aStates := dagTrace p0a3a4a6aMask p0a3a4a6aStock 3 p0a3a4a6aData
def p0a3a4a6aMoveCert : List (DagMoveRecord 256) := []
def p0a3a4a6aMoves := dagMoves p0a3a4a6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a4a6aAutos : DagMovesOK p0a3a4a6aMask p0a3a4a6aGoal 256 p0a3a4a6aMoves := dagMovesOfCheck (by decide +kernel)
def p0a3a4a6aSample : DagSample := (0,0)
def p0a3a4a6aTags : Nat → List DagSignals := fun _ => []
def p0a3a4a6aCheck := dagCheckNode p0a3a4a6aMask p0a3a4a6aGoal none (dagKnownCloses p0a3a4a6aGoal p0a3a4a6aCuts) 0 p0a3a4a6aStates p0a3a4a6aMoves p0a3a4a6aLinks p0a3a4a6aSample p0a3a4a6aTags
def p0a3a4a6aRootAt (token : Nat) : Bool :=
  let s := rootState p0a3a4a6aStock 3 token
  !dagAllowedRoot p0a3a4a6aWitnesses s.2.1 || dagLocal p0a3a4a6aMask p0a3a4a6aGoal none (dagKnownCloses p0a3a4a6aGoal p0a3a4a6aCuts) s ||
  dagRef 0 p0a3a4a6aStates p0a3a4a6aMoves p0a3a4a6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a4a6aRootAll_0 : treeBlock 0 16 p0a3a4a6aRootAt = true := by decide +kernel
theorem p0a3a4a6aRootAll : treeBlock 0 16 p0a3a4a6aRootAt = true := p0a3a4a6aRootAll_0
theorem p0a3a4a6aNodeAll : treeBlock 0 0 p0a3a4a6aCheck = true := rfl
theorem p0a3a4a6aRoots : dagCheckRoots p0a3a4a6aMask p0a3a4a6aGoal none (dagKnownCloses p0a3a4a6aGoal p0a3a4a6aCuts) p0a3a4a6aWitnesses (dagRef 0 p0a3a4a6aStates p0a3a4a6aMoves p0a3a4a6aLinks 0) p0a3a4a6aStock 3 = true := p0a3a4a6aRootAll
theorem p0a3a4a6aKnown : Known p0a3a4a6aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a3a4a6aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a4a6aLower : Lower p0a3a4a6aMask p0a3a4a6aStock p0a3a4a6aGoal 4 := by
  apply lowerDag _ _ _ _ p0a3a4a6aAutos _ _ _ p0a3a4a6aKnown _ p0a3a4a6aRoots p0a3a4a6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a3a4a6aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a3a4aMask : Word := 0x5500000055000000550000005500000055000000550000005500000055
abbrev p0a3a4aGoal : Word := targetWord &&& p0a3a4aMask
def p0a3a4aStock := projectDAGStock p0a3a4aMask sBase [1, 2, 5, 6, 7]
def p0a3a4aFact : Bound := (p0a3a4aMask,p0a3a4aStock,7,p0a3a4aGoal)
def p0a3a4aWitnesses := unpackWitnesses p0a3a4aStock [17440, 297024, 541698, 820226, 1115138]
def p0a3a4aCuts : List Bound := [p0a2a3a4aFact, p0a3a4a7aFact, p0a1a3a4aFact, p0a2a3a4a6aFact, p0a2b3a4aFact, p0a3a4a5aFact, p0a3a4a6aFact]
def p0a3a4aLinks : DagLinks := dagLookupLinks 0x10840e1 0x788101f202001f 5 2 11 3 0 3
def p0a3a4aData : Forest := fun i => decodeNode 1 12 0xc4103f01103e i
def p0a3a4aStates := dagTrace p0a3a4aMask p0a3a4aStock 6 p0a3a4aData
def p0a3a4aMoveCert : List (DagMoveRecord 256) := []
def p0a3a4aMoves := dagMoves p0a3a4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a4aAutos : DagMovesOK p0a3a4aMask p0a3a4aGoal 256 p0a3a4aMoves := dagMovesOfCheck (by decide +kernel)
def p0a3a4aSample : DagSample := (0x180c4201808042120880c221028040604221908a4423100c86201100442100880422,15)
def p0a3a4aTags := dagTraceTags p0a3a4aMask 15 (dagTagBases p0a3a4aStock 0x42f0e258bd0e07c1c97 0x40e0e0102c086780415 15) 6 p0a3a4aData
def p0a3a4aCheck := dagCheckNode p0a3a4aMask p0a3a4aGoal none (dagKnownCloses p0a3a4aGoal p0a3a4aCuts) 4 p0a3a4aStates p0a3a4aMoves p0a3a4aLinks p0a3a4aSample p0a3a4aTags
def p0a3a4aRootAt (token : Nat) : Bool :=
  let s := rootState p0a3a4aStock 6 token
  !dagAllowedRoot p0a3a4aWitnesses s.2.1 || dagLocal p0a3a4aMask p0a3a4aGoal none (dagKnownCloses p0a3a4aGoal p0a3a4aCuts) s ||
  dagRef 4 p0a3a4aStates p0a3a4aMoves p0a3a4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a4aRootAll_0 : treeBlock 0 32 p0a3a4aRootAt = true := by decide +kernel
theorem p0a3a4aRootAll : treeBlock 0 32 p0a3a4aRootAt = true := p0a3a4aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a4aNodeAll_0 : treeBlock 0 4 p0a3a4aCheck = true := by decide +kernel
theorem p0a3a4aNodeAll : treeBlock 0 4 p0a3a4aCheck = true := p0a3a4aNodeAll_0
theorem p0a3a4aRoots : dagCheckRoots p0a3a4aMask p0a3a4aGoal none (dagKnownCloses p0a3a4aGoal p0a3a4aCuts) p0a3a4aWitnesses (dagRef 4 p0a3a4aStates p0a3a4aMoves p0a3a4aLinks 0) p0a3a4aStock 6 = true := p0a3a4aRootAll
theorem p0a3a4aKnown : Known p0a3a4aCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a3a4a6aLower) p0a3a4a5aLower) p0a2b3a4aLower) p0a2a3a4a6aLower) p0a1a3a4aLower) p0a3a4a7aLower) p0a2a3a4aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a4aLower : Lower p0a3a4aMask p0a3a4aStock p0a3a4aGoal 7 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p0a3a5a6aMask : Word := 0x55005500000000000000000000000000550055
abbrev p0a3a5a6aGoal : Word := targetWord &&& p0a3a5a6aMask
def p0a3a5a6aStock := projectDAGStock p0a3a5a6aMask sBase [1, 2, 4, 7]
def p0a3a5a6aFact : Bound := (p0a3a5a6aMask,p0a3a5a6aStock,5,p0a3a5a6aGoal)
def p0a3a5a6aWitnesses := unpackWitnesses p0a3a5a6aStock [9232, 272400, 533506, 852994]
def p0a3a5a6aCuts : List Bound := [p0a2a3a5a6aFact]
def p0a3a5a6aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a3a5a6aData : Forest := fun _ => (0,0)
def p0a3a5a6aStates := dagTrace p0a3a5a6aMask p0a3a5a6aStock 4 p0a3a5a6aData
def p0a3a5a6aMoveCert : List (DagMoveRecord 256) := []
def p0a3a5a6aMoves := dagMoves p0a3a5a6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a5a6aAutos : DagMovesOK p0a3a5a6aMask p0a3a5a6aGoal 256 p0a3a5a6aMoves := dagMovesOfCheck (by decide +kernel)
def p0a3a5a6aSample : DagSample := (0,0)
def p0a3a5a6aTags : Nat → List DagSignals := fun _ => []
def p0a3a5a6aCheck := dagCheckNode p0a3a5a6aMask p0a3a5a6aGoal none (dagKnownCloses p0a3a5a6aGoal p0a3a5a6aCuts) 0 p0a3a5a6aStates p0a3a5a6aMoves p0a3a5a6aLinks p0a3a5a6aSample p0a3a5a6aTags
def p0a3a5a6aRootAt (token : Nat) : Bool :=
  let s := rootState p0a3a5a6aStock 4 token
  !dagAllowedRoot p0a3a5a6aWitnesses s.2.1 || dagLocal p0a3a5a6aMask p0a3a5a6aGoal none (dagKnownCloses p0a3a5a6aGoal p0a3a5a6aCuts) s ||
  dagRef 0 p0a3a5a6aStates p0a3a5a6aMoves p0a3a5a6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a5a6aRootAll_0 : treeBlock 0 16 p0a3a5a6aRootAt = true := by decide +kernel
theorem p0a3a5a6aRootAll : treeBlock 0 16 p0a3a5a6aRootAt = true := p0a3a5a6aRootAll_0
theorem p0a3a5a6aNodeAll : treeBlock 0 0 p0a3a5a6aCheck = true := rfl
theorem p0a3a5a6aRoots : dagCheckRoots p0a3a5a6aMask p0a3a5a6aGoal none (dagKnownCloses p0a3a5a6aGoal p0a3a5a6aCuts) p0a3a5a6aWitnesses (dagRef 0 p0a3a5a6aStates p0a3a5a6aMoves p0a3a5a6aLinks 0) p0a3a5a6aStock 4 = true := p0a3a5a6aRootAll
theorem p0a3a5a6aKnown : Known p0a3a5a6aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a3a5a6aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a5a6aLower : Lower p0a3a5a6aMask p0a3a5a6aStock p0a3a5a6aGoal 5 := by
  apply lowerDag _ _ _ _ p0a3a5a6aAutos _ _ _ p0a3a5a6aKnown _ p0a3a5a6aRoots p0a3a5a6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a3a5a6aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a2b3a6aMask : Word := 0x5000500050005000000000000000000050005000500050
abbrev p0a2b3a6aGoal : Word := targetWord &&& p0a2b3a6aMask
def p0a2b3a6aStock := projectDAGStock p0a2b3a6aMask sBase [1, 4, 5, 7]
def p0a2b3a6aFact : Bound := (p0a2b3a6aMask,p0a2b3a6aStock,5,p0a2b3a6aGoal)
def p0a2b3a6aWitnesses := unpackWitnesses p0a2b3a6aStock [19492, 272388, 543750, 855046]
def p0a2b3a6aCuts : List Bound := [p0a2b3a4a6aFact]
def p0a2b3a6aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a2b3a6aData : Forest := fun _ => (0,0)
def p0a2b3a6aStates := dagTrace p0a2b3a6aMask p0a2b3a6aStock 4 p0a2b3a6aData
def p0a2b3a6aMoveCert : List (DagMoveRecord 256) := []
def p0a2b3a6aMoves := dagMoves p0a2b3a6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b3a6aAutos : DagMovesOK p0a2b3a6aMask p0a2b3a6aGoal 256 p0a2b3a6aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2b3a6aSample : DagSample := (0,0)
def p0a2b3a6aTags : Nat → List DagSignals := fun _ => []
def p0a2b3a6aCheck := dagCheckNode p0a2b3a6aMask p0a2b3a6aGoal none (dagKnownCloses p0a2b3a6aGoal p0a2b3a6aCuts) 0 p0a2b3a6aStates p0a2b3a6aMoves p0a2b3a6aLinks p0a2b3a6aSample p0a2b3a6aTags
def p0a2b3a6aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2b3a6aStock 4 token
  !dagAllowedRoot p0a2b3a6aWitnesses s.2.1 || dagLocal p0a2b3a6aMask p0a2b3a6aGoal none (dagKnownCloses p0a2b3a6aGoal p0a2b3a6aCuts) s ||
  dagRef 0 p0a2b3a6aStates p0a2b3a6aMoves p0a2b3a6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b3a6aRootAll_0 : treeBlock 0 16 p0a2b3a6aRootAt = true := by decide +kernel
theorem p0a2b3a6aRootAll : treeBlock 0 16 p0a2b3a6aRootAt = true := p0a2b3a6aRootAll_0
theorem p0a2b3a6aNodeAll : treeBlock 0 0 p0a2b3a6aCheck = true := rfl
theorem p0a2b3a6aRoots : dagCheckRoots p0a2b3a6aMask p0a2b3a6aGoal none (dagKnownCloses p0a2b3a6aGoal p0a2b3a6aCuts) p0a2b3a6aWitnesses (dagRef 0 p0a2b3a6aStates p0a2b3a6aMoves p0a2b3a6aLinks 0) p0a2b3a6aStock 4 = true := p0a2b3a6aRootAll
theorem p0a2b3a6aKnown : Known p0a2b3a6aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2b3a4a6aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b3a6aLower : Lower p0a2b3a6aMask p0a2b3a6aStock p0a2b3a6aGoal 5 := by
  apply lowerDag _ _ _ _ p0a2b3a6aAutos _ _ _ p0a2b3a6aKnown _ p0a2b3a6aRoots p0a2b3a6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a2b3a6aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a3a6a7aMask : Word := 0x55005500550055
abbrev p0a3a6a7aGoal : Word := targetWord &&& p0a3a6a7aMask
def p0a3a6a7aStock := projectDAGStock p0a3a6a7aMask sBase [1, 2, 4, 5]
def p0a3a6a7aFact : Bound := (p0a3a6a7aMask,p0a3a6a7aStock,4,p0a3a6a7aGoal)
def p0a3a6a7aWitnesses := unpackWitnesses p0a3a6a7aStock [9232, 272400, 533506, 803842]
def p0a3a6a7aCuts : List Bound := []
def p0a3a6a7aLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p0a3a6a7aData : Forest := fun i => decodeNode 1 5 0x1e i
def p0a3a6a7aStates := dagTrace p0a3a6a7aMask p0a3a6a7aStock 3 p0a3a6a7aData
def p0a3a6a7aMoveCert : List (DagMoveRecord 256) := []
def p0a3a6a7aMoves := dagMoves p0a3a6a7aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a6a7aAutos : DagMovesOK p0a3a6a7aMask p0a3a6a7aGoal 256 p0a3a6a7aMoves := dagMovesOfCheck (by decide +kernel)
def p0a3a6a7aSample : DagSample := (0x4814080486014120880c12,5)
def p0a3a6a7aTags := dagTraceTags p0a3a6a7aMask 5 (dagTagBases p0a3a6a7aStock 0x1768b 0xb3261 5) 3 p0a3a6a7aData
def p0a3a6a7aCheck := dagCheckNode p0a3a6a7aMask p0a3a6a7aGoal none (dagKnownCloses p0a3a6a7aGoal p0a3a6a7aCuts) 1 p0a3a6a7aStates p0a3a6a7aMoves p0a3a6a7aLinks p0a3a6a7aSample p0a3a6a7aTags
def p0a3a6a7aRootAt (token : Nat) : Bool :=
  let s := rootState p0a3a6a7aStock 3 token
  !dagAllowedRoot p0a3a6a7aWitnesses s.2.1 || dagLocal p0a3a6a7aMask p0a3a6a7aGoal none (dagKnownCloses p0a3a6a7aGoal p0a3a6a7aCuts) s ||
  dagRef 1 p0a3a6a7aStates p0a3a6a7aMoves p0a3a6a7aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a6a7aRootAll_0 : treeBlock 0 16 p0a3a6a7aRootAt = true := by decide +kernel
theorem p0a3a6a7aRootAll : treeBlock 0 16 p0a3a6a7aRootAt = true := p0a3a6a7aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a6a7aNodeAll_0 : treeBlock 0 1 p0a3a6a7aCheck = true := by decide +kernel
theorem p0a3a6a7aNodeAll : treeBlock 0 1 p0a3a6a7aCheck = true := p0a3a6a7aNodeAll_0
theorem p0a3a6a7aRoots : dagCheckRoots p0a3a6a7aMask p0a3a6a7aGoal none (dagKnownCloses p0a3a6a7aGoal p0a3a6a7aCuts) p0a3a6a7aWitnesses (dagRef 1 p0a3a6a7aStates p0a3a6a7aMoves p0a3a6a7aLinks 0) p0a3a6a7aStock 3 = true := p0a3a6a7aRootAll
theorem p0a3a6a7aKnown : Known p0a3a6a7aCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a6a7aLower : Lower p0a3a6a7aMask p0a3a6a7aStock p0a3a6a7aGoal 4 := by
  apply lowerDag _ _ _ _ p0a3a6a7aAutos _ _ _ p0a3a6a7aKnown _ p0a3a6a7aRoots p0a3a6a7aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a3a6aMask : Word := 0x5500550055005500000000000000000055005500550055
abbrev p0a3a6aGoal : Word := targetWord &&& p0a3a6aMask
def p0a3a6aStock := projectDAGStock p0a3a6aMask sBase [1, 2, 4, 5, 7]
def p0a3a6aFact : Bound := (p0a3a6aMask,p0a3a6aStock,7,p0a3a6aGoal)
def p0a3a6aWitnesses := unpackWitnesses p0a3a6aStock [9232, 272400, 533506, 803842, 1115138]
def p0a3a6aCuts : List Bound := [p0a2a3a6aFact, p0a3a5a6aFact, p0a1a3a6aFact, p0a2a3a4a6aFact, p0a2b3a6aFact, p0a3a4a6aFact, p0a3a6a7aFact]
def p0a3a6aLinks : DagLinks := dagLookupLinks 0x10840e1 0x787080dc804001f 5 2 12 3 0 3
def p0a3a6aData : Forest := fun i => decodeNode 1 13 0xc3881bc02203e i
def p0a3a6aStates := dagTrace p0a3a6aMask p0a3a6aStock 6 p0a3a6aData
def p0a3a6aMoveCert : List (DagMoveRecord 256) := []
def p0a3a6aMoves := dagMoves p0a3a6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a6aAutos : DagMovesOK p0a3a6aMask p0a3a6aGoal 256 p0a3a6aMoves := dagMovesOfCheck (by decide +kernel)
def p0a3a6aSample : DagSample := (0x2090422080c82180d020124028100901209848a4120d00c26080500412402080482,15)
def p0a3a6aTags := dagTraceTags p0a3a6aMask 15 (dagTagBases p0a3a6aStock 0x734315e134b047c3497 0x230211c130218781015 15) 6 p0a3a6aData
def p0a3a6aCheck := dagCheckNode p0a3a6aMask p0a3a6aGoal none (dagKnownCloses p0a3a6aGoal p0a3a6aCuts) 4 p0a3a6aStates p0a3a6aMoves p0a3a6aLinks p0a3a6aSample p0a3a6aTags
def p0a3a6aRootAt (token : Nat) : Bool :=
  let s := rootState p0a3a6aStock 6 token
  !dagAllowedRoot p0a3a6aWitnesses s.2.1 || dagLocal p0a3a6aMask p0a3a6aGoal none (dagKnownCloses p0a3a6aGoal p0a3a6aCuts) s ||
  dagRef 4 p0a3a6aStates p0a3a6aMoves p0a3a6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a6aRootAll_0 : treeBlock 0 32 p0a3a6aRootAt = true := by decide +kernel
theorem p0a3a6aRootAll : treeBlock 0 32 p0a3a6aRootAt = true := p0a3a6aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a6aNodeAll_0 : treeBlock 0 4 p0a3a6aCheck = true := by decide +kernel
theorem p0a3a6aNodeAll : treeBlock 0 4 p0a3a6aCheck = true := p0a3a6aNodeAll_0
theorem p0a3a6aRoots : dagCheckRoots p0a3a6aMask p0a3a6aGoal none (dagKnownCloses p0a3a6aGoal p0a3a6aCuts) p0a3a6aWitnesses (dagRef 4 p0a3a6aStates p0a3a6aMoves p0a3a6aLinks 0) p0a3a6aStock 6 = true := p0a3a6aRootAll
theorem p0a3a6aKnown : Known p0a3a6aCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a3a6a7aLower) p0a3a4a6aLower) p0a2b3a6aLower) p0a2a3a4a6aLower) p0a1a3a6aLower) p0a3a5a6aLower) p0a2a3a6aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a6aLower : Lower p0a3a6aMask p0a3a6aStock p0a3a6aGoal 7 := by
  apply lowerDag _ _ _ _ p0a3a6aAutos _ _ _ p0a3a6aKnown _ p0a3a6aRoots p0a3a6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a3a6aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p0a3a5a7aMask : Word := 0x5500550000000000550055
abbrev p0a3a5a7aGoal : Word := targetWord &&& p0a3a5a7aMask
def p0a3a5a7aStock := projectDAGStock p0a3a5a7aMask sBase [1, 2, 4, 6]
def p0a3a5a7aFact : Bound := (p0a3a5a7aMask,p0a3a5a7aStock,5,p0a3a5a7aGoal)
def p0a3a5a7aWitnesses := unpackWitnesses p0a3a5a7aStock [9232, 272400, 533506, 820226]
def p0a3a5a7aCuts : List Bound := [p0a1a3a5a7aFact]
def p0a3a5a7aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a3a5a7aData : Forest := fun _ => (0,0)
def p0a3a5a7aStates := dagTrace p0a3a5a7aMask p0a3a5a7aStock 4 p0a3a5a7aData
def p0a3a5a7aMoveCert : List (DagMoveRecord 256) := []
def p0a3a5a7aMoves := dagMoves p0a3a5a7aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a5a7aAutos : DagMovesOK p0a3a5a7aMask p0a3a5a7aGoal 256 p0a3a5a7aMoves := dagMovesOfCheck (by decide +kernel)
def p0a3a5a7aSample : DagSample := (0,0)
def p0a3a5a7aTags : Nat → List DagSignals := fun _ => []
def p0a3a5a7aCheck := dagCheckNode p0a3a5a7aMask p0a3a5a7aGoal none (dagKnownCloses p0a3a5a7aGoal p0a3a5a7aCuts) 0 p0a3a5a7aStates p0a3a5a7aMoves p0a3a5a7aLinks p0a3a5a7aSample p0a3a5a7aTags
def p0a3a5a7aRootAt (token : Nat) : Bool :=
  let s := rootState p0a3a5a7aStock 4 token
  !dagAllowedRoot p0a3a5a7aWitnesses s.2.1 || dagLocal p0a3a5a7aMask p0a3a5a7aGoal none (dagKnownCloses p0a3a5a7aGoal p0a3a5a7aCuts) s ||
  dagRef 0 p0a3a5a7aStates p0a3a5a7aMoves p0a3a5a7aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a5a7aRootAll_0 : treeBlock 0 16 p0a3a5a7aRootAt = true := by decide +kernel
theorem p0a3a5a7aRootAll : treeBlock 0 16 p0a3a5a7aRootAt = true := p0a3a5a7aRootAll_0
theorem p0a3a5a7aNodeAll : treeBlock 0 0 p0a3a5a7aCheck = true := rfl
theorem p0a3a5a7aRoots : dagCheckRoots p0a3a5a7aMask p0a3a5a7aGoal none (dagKnownCloses p0a3a5a7aGoal p0a3a5a7aCuts) p0a3a5a7aWitnesses (dagRef 0 p0a3a5a7aStates p0a3a5a7aMoves p0a3a5a7aLinks 0) p0a3a5a7aStock 4 = true := p0a3a5a7aRootAll
theorem p0a3a5a7aKnown : Known p0a3a5a7aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a3a5a7aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a5a7aLower : Lower p0a3a5a7aMask p0a3a5a7aStock p0a3a5a7aGoal 5 := by
  apply lowerDag _ _ _ _ p0a3a5a7aAutos _ _ _ p0a3a5a7aKnown _ p0a3a5a7aRoots p0a3a5a7aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a3a5a7aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a3a5aMask : Word := 0x550055000000000055005500000000005500550000000000550055
abbrev p0a3a5aGoal : Word := targetWord &&& p0a3a5aMask
def p0a3a5aStock := projectDAGStock p0a3a5aMask sBase [1, 2, 4, 6, 7]
def p0a3a5aFact : Bound := (p0a3a5aMask,p0a3a5aStock,7,p0a3a5aGoal)
def p0a3a5aWitnesses := unpackWitnesses p0a3a5aStock [9232, 272400, 533506, 820226, 1115138]
def p0a3a5aCuts : List Bound := [p0a1a3a5aFact, p0a2a3a5aFact, p0a3a5a6aFact, p0a3a5a7aFact, p0a3a4a5aFact]
def p0a3a5aLinks : DagLinks := dagLookupLinks 0x119 0x1c4001f 3 1 11 2 0 2
def p0a3a5aData : Forest := fun i => decodeNode 1 12 0xc4103e i
def p0a3a5aStates := dagTrace p0a3a5aMask p0a3a5aStock 6 p0a3a5aData
def p0a3a5aMoveCert : List (DagMoveRecord 256) := []
def p0a3a5aMoves := dagMoves p0a3a5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a5aAutos : DagMovesOK p0a3a5aMask p0a3a5aGoal 256 p0a3a5aMoves := dagMovesOfCheck (by decide +kernel)
def p0a3a5aSample : DagSample := (0x603108050201082050080502090423110894422180c86201100442080480412,14)
def p0a3a5aTags := dagTraceTags p0a3a5aMask 14 (dagTagBases p0a3a5aStock 0x21f0f2317438be0837 0x20e0e02070203c0015 14) 6 p0a3a5aData
def p0a3a5aCheck := dagCheckNode p0a3a5aMask p0a3a5aGoal none (dagKnownCloses p0a3a5aGoal p0a3a5aCuts) 2 p0a3a5aStates p0a3a5aMoves p0a3a5aLinks p0a3a5aSample p0a3a5aTags
def p0a3a5aRootAt (token : Nat) : Bool :=
  let s := rootState p0a3a5aStock 6 token
  !dagAllowedRoot p0a3a5aWitnesses s.2.1 || dagLocal p0a3a5aMask p0a3a5aGoal none (dagKnownCloses p0a3a5aGoal p0a3a5aCuts) s ||
  dagRef 2 p0a3a5aStates p0a3a5aMoves p0a3a5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a5aRootAll_0 : treeBlock 0 32 p0a3a5aRootAt = true := by decide +kernel
theorem p0a3a5aRootAll : treeBlock 0 32 p0a3a5aRootAt = true := p0a3a5aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a5aNodeAll_0 : treeBlock 0 2 p0a3a5aCheck = true := by decide +kernel
theorem p0a3a5aNodeAll : treeBlock 0 2 p0a3a5aCheck = true := p0a3a5aNodeAll_0
theorem p0a3a5aRoots : dagCheckRoots p0a3a5aMask p0a3a5aGoal none (dagKnownCloses p0a3a5aGoal p0a3a5aCuts) p0a3a5aWitnesses (dagRef 2 p0a3a5aStates p0a3a5aMoves p0a3a5aLinks 0) p0a3a5aStock 6 = true := p0a3a5aRootAll
theorem p0a3a5aKnown : Known p0a3a5aCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a3a4a5aLower) p0a3a5a7aLower) p0a3a5a6aLower) p0a2a3a5aLower) p0a1a3a5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a5aLower : Lower p0a3a5aMask p0a3a5aStock p0a3a5aGoal 7 := by
  apply lowerDag _ _ _ _ p0a3a5aAutos _ _ _ p0a3a5aKnown _ p0a3a5aRoots p0a3a5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a3a5aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p0a3a7aMask : Word := 0x550055005500550055005500550055
abbrev p0a3a7aGoal : Word := targetWord &&& p0a3a7aMask
def p0a3a7aStock := projectDAGStock p0a3a7aMask sBase [1, 2, 4, 5, 6]
def p0a3a7aFact : Bound := (p0a3a7aMask,p0a3a7aStock,7,p0a3a7aGoal)
def p0a3a7aWitnesses := unpackWitnesses p0a3a7aStock [9232, 272400, 533506, 803842, 1082370]
def p0a3a7aCuts : List Bound := [p0a1a3a7aFact, p0a2a3a7aFact, p0a3a4a7aFact, p0a3a5a7aFact, p0a3a6a7aFact]
def p0a3a7aLinks : DagLinks := dagLookupLinks 0x119 0x70e001f 3 1 12 2 0 2
def p0a3a7aData : Forest := fun i => decodeNode 1 13 0x30e203e i
def p0a3a7aStates := dagTrace p0a3a7aMask p0a3a7aStock 6 p0a3a7aData
def p0a3a7aMoveCert : List (DagMoveRecord 256) := []
def p0a3a7aMoves := dagMoves p0a3a7aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a7aAutos : DagMovesOK p0a3a7aMask p0a3a7aGoal 256 p0a3a7aMoves := dagMovesOfCheck (by decide +kernel)
def p0a3a7aSample : DagSample := (0x201406034080482050201108060121904834201080c26120982014010480442,14)
def p0a3a7aTags := dagTraceTags p0a3a7aMask 14 (dagTagBases p0a3a7aStock 0x27a14763c464b7083b 0x23204321c040360013 14) 6 p0a3a7aData
def p0a3a7aCheck := dagCheckNode p0a3a7aMask p0a3a7aGoal none (dagKnownCloses p0a3a7aGoal p0a3a7aCuts) 2 p0a3a7aStates p0a3a7aMoves p0a3a7aLinks p0a3a7aSample p0a3a7aTags
def p0a3a7aRootAt (token : Nat) : Bool :=
  let s := rootState p0a3a7aStock 6 token
  !dagAllowedRoot p0a3a7aWitnesses s.2.1 || dagLocal p0a3a7aMask p0a3a7aGoal none (dagKnownCloses p0a3a7aGoal p0a3a7aCuts) s ||
  dagRef 2 p0a3a7aStates p0a3a7aMoves p0a3a7aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a7aRootAll_0 : treeBlock 0 32 p0a3a7aRootAt = true := by decide +kernel
theorem p0a3a7aRootAll : treeBlock 0 32 p0a3a7aRootAt = true := p0a3a7aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a7aNodeAll_0 : treeBlock 0 2 p0a3a7aCheck = true := by decide +kernel
theorem p0a3a7aNodeAll : treeBlock 0 2 p0a3a7aCheck = true := p0a3a7aNodeAll_0
theorem p0a3a7aRoots : dagCheckRoots p0a3a7aMask p0a3a7aGoal none (dagKnownCloses p0a3a7aGoal p0a3a7aCuts) p0a3a7aWitnesses (dagRef 2 p0a3a7aStates p0a3a7aMoves p0a3a7aLinks 0) p0a3a7aStock 6 = true := p0a3a7aRootAll
theorem p0a3a7aKnown : Known p0a3a7aCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a3a6a7aLower) p0a3a5a7aLower) p0a3a4a7aLower) p0a2a3a7aLower) p0a1a3a7aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3a7aLower : Lower p0a3a7aMask p0a3a7aStock p0a3a7aGoal 7 := by
  apply lowerDag _ _ _ _ p0a3a7aAutos _ _ _ p0a3a7aKnown _ p0a3a7aRoots p0a3a7aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a3a7aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p0a2b3aMask : Word := 0x50005000500050005000500050005000500050005000500050005000500050
abbrev p0a2b3aGoal : Word := targetWord &&& p0a2b3aMask
def p0a2b3aStock := projectDAGStock p0a2b3aMask sBase [1, 4, 5, 6, 7]
def p0a2b3aFact : Bound := (p0a2b3aMask,p0a2b3aStock,6,p0a2b3aGoal)
def p0a2b3aWitnesses := unpackWitnesses p0a2b3aStock [19492, 272388, 543750, 821252, 1117190]
def p0a2b3aCuts : List Bound := [p0a2b3a4aFact]
def p0a2b3aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a2b3aData : Forest := fun _ => (0,0)
def p0a2b3aStates := dagTrace p0a2b3aMask p0a2b3aStock 5 p0a2b3aData
def p0a2b3aMoveCert : List (DagMoveRecord 256) := []
def p0a2b3aMoves := dagMoves p0a2b3aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b3aAutos : DagMovesOK p0a2b3aMask p0a2b3aGoal 256 p0a2b3aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2b3aSample : DagSample := (0,0)
def p0a2b3aTags : Nat → List DagSignals := fun _ => []
def p0a2b3aCheck := dagCheckNode p0a2b3aMask p0a2b3aGoal none (dagKnownCloses p0a2b3aGoal p0a2b3aCuts) 0 p0a2b3aStates p0a2b3aMoves p0a2b3aLinks p0a2b3aSample p0a2b3aTags
def p0a2b3aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2b3aStock 5 token
  !dagAllowedRoot p0a2b3aWitnesses s.2.1 || dagLocal p0a2b3aMask p0a2b3aGoal none (dagKnownCloses p0a2b3aGoal p0a2b3aCuts) s ||
  dagRef 0 p0a2b3aStates p0a2b3aMoves p0a2b3aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b3aRootAll_0 : treeBlock 0 32 p0a2b3aRootAt = true := by decide +kernel
theorem p0a2b3aRootAll : treeBlock 0 32 p0a2b3aRootAt = true := p0a2b3aRootAll_0
theorem p0a2b3aNodeAll : treeBlock 0 0 p0a2b3aCheck = true := rfl
theorem p0a2b3aRoots : dagCheckRoots p0a2b3aMask p0a2b3aGoal none (dagKnownCloses p0a2b3aGoal p0a2b3aCuts) p0a2b3aWitnesses (dagRef 0 p0a2b3aStates p0a2b3aMoves p0a2b3aLinks 0) p0a2b3aStock 5 = true := p0a2b3aRootAll
theorem p0a2b3aKnown : Known p0a2b3aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2b3a4aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b3aLower : Lower p0a2b3aMask p0a2b3aStock p0a2b3aGoal 6 := by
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

def p0a3aMask : Word := 0x55005500550055005500550055005500550055005500550055005500550055
abbrev p0a3aGoal : Word := targetWord &&& p0a3aMask
def p0a3aStock := projectDAGStock p0a3aMask sBase [1, 2, 4, 5, 6, 7]
def p0a3aFact : Bound := (p0a3aMask,p0a3aStock,9,p0a3aGoal)
def p0a3aWitnesses := unpackWitnesses p0a3aStock [9232, 272400, 533506, 803842, 1082370, 1377282]
def p0a3aCuts : List Bound := [p0a3a4aFact, p0a3a6aFact, p0a3a5aFact, p0a3a7aFact, p0a1a3aFact, p0a2b3aFact, p0a2a3aFact]
def p0a3aLinks : DagLinks := dagLookupLinks 0x315a44e1 0x262931478a204481003f 5 2 10 3 0 3
def p0a3aData : Forest := fun i => decodeNode 2 12 0xc52c510450210fc i
def p0a3aStates := dagTrace p0a3aMask p0a3aStock 8 p0a3aData
def p0a3aMoveCert : List (DagMoveRecord 256) := []
def p0a3aMoves := dagMoves p0a3aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3aAutos : DagMovesOK p0a3aMask p0a3aGoal 256 p0a3aMoves := dagMovesOfCheck (by decide +kernel)
def p0a3aSample : DagSample := (0x10580c820814180e0421110882122900c460108860326034060341018060b0120d108a46030980c4,18)
def p0a3aTags := dagTraceTags p0a3aMask 18 (dagTagBases p0a3aStock 0x5625ce4a312df281d88b1371702 0x1c21c4083025e081504f0330600 18) 8 p0a3aData
def p0a3aCheck := dagCheckNode p0a3aMask p0a3aGoal none (dagKnownCloses p0a3aGoal p0a3aCuts) 5 p0a3aStates p0a3aMoves p0a3aLinks p0a3aSample p0a3aTags
def p0a3aRootAt (token : Nat) : Bool :=
  let s := rootState p0a3aStock 8 token
  !dagAllowedRoot p0a3aWitnesses s.2.1 || dagLocal p0a3aMask p0a3aGoal none (dagKnownCloses p0a3aGoal p0a3aCuts) s ||
  dagRef 5 p0a3aStates p0a3aMoves p0a3aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3aRootAll_0 : treeBlock 0 64 p0a3aRootAt = true := by decide +kernel
theorem p0a3aRootAll : treeBlock 0 64 p0a3aRootAt = true := p0a3aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3aNodeAll_0 : treeBlock 0 5 p0a3aCheck = true := by decide +kernel
theorem p0a3aNodeAll : treeBlock 0 5 p0a3aCheck = true := p0a3aNodeAll_0
theorem p0a3aRoots : dagCheckRoots p0a3aMask p0a3aGoal none (dagKnownCloses p0a3aGoal p0a3aCuts) p0a3aWitnesses (dagRef 5 p0a3aStates p0a3aMoves p0a3aLinks 0) p0a3aStock 8 = true := p0a3aRootAll
theorem p0a3aKnown : Known p0a3aCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a3aLower) p0a2b3aLower) p0a1a3aLower) p0a3a7aLower) p0a3a5aLower) p0a3a6aLower) p0a3a4aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3aLower : Lower p0a3aMask p0a3aStock p0a3aGoal 9 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p0a4a7aMask : Word := 0x5555000055550000555500005555
abbrev p0a4a7aGoal : Word := targetWord &&& p0a4a7aMask
def p0a4a7aStock := projectDAGStock p0a4a7aMask sBase [1, 2, 3, 5, 6]
def p0a4a7aFact : Bound := (p0a4a7aMask,p0a4a7aStock,6,p0a4a7aGoal)
def p0a4a7aWitnesses := unpackWitnesses p0a4a7aStock [17440, 297024, 544800, 803842, 1082370]
def p0a4a7aCuts : List Bound := [p0a2a4a7aFact]
def p0a4a7aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a4a7aData : Forest := fun _ => (0,0)
def p0a4a7aStates := dagTrace p0a4a7aMask p0a4a7aStock 5 p0a4a7aData
def p0a4a7aMoveCert : List (DagMoveRecord 256) := []
def p0a4a7aMoves := dagMoves p0a4a7aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a4a7aAutos : DagMovesOK p0a4a7aMask p0a4a7aGoal 256 p0a4a7aMoves := dagMovesOfCheck (by decide +kernel)
def p0a4a7aSample : DagSample := (0,0)
def p0a4a7aTags : Nat → List DagSignals := fun _ => []
def p0a4a7aCheck := dagCheckNode p0a4a7aMask p0a4a7aGoal none (dagKnownCloses p0a4a7aGoal p0a4a7aCuts) 0 p0a4a7aStates p0a4a7aMoves p0a4a7aLinks p0a4a7aSample p0a4a7aTags
def p0a4a7aRootAt (token : Nat) : Bool :=
  let s := rootState p0a4a7aStock 5 token
  !dagAllowedRoot p0a4a7aWitnesses s.2.1 || dagLocal p0a4a7aMask p0a4a7aGoal none (dagKnownCloses p0a4a7aGoal p0a4a7aCuts) s ||
  dagRef 0 p0a4a7aStates p0a4a7aMoves p0a4a7aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a4a7aRootAll_0 : treeBlock 0 32 p0a4a7aRootAt = true := by decide +kernel
theorem p0a4a7aRootAll : treeBlock 0 32 p0a4a7aRootAt = true := p0a4a7aRootAll_0
theorem p0a4a7aNodeAll : treeBlock 0 0 p0a4a7aCheck = true := rfl
theorem p0a4a7aRoots : dagCheckRoots p0a4a7aMask p0a4a7aGoal none (dagKnownCloses p0a4a7aGoal p0a4a7aCuts) p0a4a7aWitnesses (dagRef 0 p0a4a7aStates p0a4a7aMoves p0a4a7aLinks 0) p0a4a7aStock 5 = true := p0a4a7aRootAll
theorem p0a4a7aKnown : Known p0a4a7aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a4a7aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a4a7aLower : Lower p0a4a7aMask p0a4a7aStock p0a4a7aGoal 6 := by
  apply lowerDag _ _ _ _ p0a4a7aAutos _ _ _ p0a4a7aKnown _ p0a4a7aRoots p0a4a7aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a4a7aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a2b4a6aMask : Word := 0x50500000505000000000000000000000505000005050
abbrev p0a2b4a6aGoal : Word := targetWord &&& p0a2b4a6aMask
def p0a2b4a6aStock := projectDAGStock p0a2b4a6aMask sBase [1, 3, 5, 7]
def p0a2b4a6aFact : Bound := (p0a2b4a6aMask,p0a2b4a6aStock,5,p0a2b4a6aGoal)
def p0a2b4a6aWitnesses := unpackWitnesses p0a2b4a6aStock [19492, 284708, 543750, 855046]
def p0a2b4a6aCuts : List Bound := [p0a1a2b4a6aFact]
def p0a2b4a6aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a2b4a6aData : Forest := fun _ => (0,0)
def p0a2b4a6aStates := dagTrace p0a2b4a6aMask p0a2b4a6aStock 4 p0a2b4a6aData
def p0a2b4a6aMoveCert : List (DagMoveRecord 256) := []
def p0a2b4a6aMoves := dagMoves p0a2b4a6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b4a6aAutos : DagMovesOK p0a2b4a6aMask p0a2b4a6aGoal 256 p0a2b4a6aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2b4a6aSample : DagSample := (0,0)
def p0a2b4a6aTags : Nat → List DagSignals := fun _ => []
def p0a2b4a6aCheck := dagCheckNode p0a2b4a6aMask p0a2b4a6aGoal none (dagKnownCloses p0a2b4a6aGoal p0a2b4a6aCuts) 0 p0a2b4a6aStates p0a2b4a6aMoves p0a2b4a6aLinks p0a2b4a6aSample p0a2b4a6aTags
def p0a2b4a6aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2b4a6aStock 4 token
  !dagAllowedRoot p0a2b4a6aWitnesses s.2.1 || dagLocal p0a2b4a6aMask p0a2b4a6aGoal none (dagKnownCloses p0a2b4a6aGoal p0a2b4a6aCuts) s ||
  dagRef 0 p0a2b4a6aStates p0a2b4a6aMoves p0a2b4a6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b4a6aRootAll_0 : treeBlock 0 16 p0a2b4a6aRootAt = true := by decide +kernel
theorem p0a2b4a6aRootAll : treeBlock 0 16 p0a2b4a6aRootAt = true := p0a2b4a6aRootAll_0
theorem p0a2b4a6aNodeAll : treeBlock 0 0 p0a2b4a6aCheck = true := rfl
theorem p0a2b4a6aRoots : dagCheckRoots p0a2b4a6aMask p0a2b4a6aGoal none (dagKnownCloses p0a2b4a6aGoal p0a2b4a6aCuts) p0a2b4a6aWitnesses (dagRef 0 p0a2b4a6aStates p0a2b4a6aMoves p0a2b4a6aLinks 0) p0a2b4a6aStock 4 = true := p0a2b4a6aRootAll
theorem p0a2b4a6aKnown : Known p0a2b4a6aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a2b4a6aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b4a6aLower : Lower p0a2b4a6aMask p0a2b4a6aStock p0a2b4a6aGoal 5 := by
  apply lowerDag _ _ _ _ p0a2b4a6aAutos _ _ _ p0a2b4a6aKnown _ p0a2b4a6aRoots p0a2b4a6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a2b4a6aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a2b4aMask : Word := 0x505000005050000050500000505000005050000050500000505000005050
abbrev p0a2b4aGoal : Word := targetWord &&& p0a2b4aMask
def p0a2b4aStock := projectDAGStock p0a2b4aMask sBase [1, 3, 5, 6, 7]
def p0a2b4aFact : Bound := (p0a2b4aMask,p0a2b4aStock,6,p0a2b4aGoal)
def p0a2b4aWitnesses := unpackWitnesses p0a2b4aStock [19492, 284708, 543750, 821252, 1117190]
def p0a2b4aCuts : List Bound := [p0a1a2b4aFact]
def p0a2b4aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a2b4aData : Forest := fun _ => (0,0)
def p0a2b4aStates := dagTrace p0a2b4aMask p0a2b4aStock 5 p0a2b4aData
def p0a2b4aMoveCert : List (DagMoveRecord 256) := []
def p0a2b4aMoves := dagMoves p0a2b4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b4aAutos : DagMovesOK p0a2b4aMask p0a2b4aGoal 256 p0a2b4aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2b4aSample : DagSample := (0,0)
def p0a2b4aTags : Nat → List DagSignals := fun _ => []
def p0a2b4aCheck := dagCheckNode p0a2b4aMask p0a2b4aGoal none (dagKnownCloses p0a2b4aGoal p0a2b4aCuts) 0 p0a2b4aStates p0a2b4aMoves p0a2b4aLinks p0a2b4aSample p0a2b4aTags
def p0a2b4aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2b4aStock 5 token
  !dagAllowedRoot p0a2b4aWitnesses s.2.1 || dagLocal p0a2b4aMask p0a2b4aGoal none (dagKnownCloses p0a2b4aGoal p0a2b4aCuts) s ||
  dagRef 0 p0a2b4aStates p0a2b4aMoves p0a2b4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b4aRootAll_0 : treeBlock 0 32 p0a2b4aRootAt = true := by decide +kernel
theorem p0a2b4aRootAll : treeBlock 0 32 p0a2b4aRootAt = true := p0a2b4aRootAll_0
theorem p0a2b4aNodeAll : treeBlock 0 0 p0a2b4aCheck = true := rfl
theorem p0a2b4aRoots : dagCheckRoots p0a2b4aMask p0a2b4aGoal none (dagKnownCloses p0a2b4aGoal p0a2b4aCuts) p0a2b4aWitnesses (dagRef 0 p0a2b4aStates p0a2b4aMoves p0a2b4aLinks 0) p0a2b4aStock 5 = true := p0a2b4aRootAll
theorem p0a2b4aKnown : Known p0a2b4aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a2b4aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b4aLower : Lower p0a2b4aMask p0a2b4aStock p0a2b4aGoal 6 := by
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

def p0a4a5aMask : Word := 0x5555000000000000555500000000000055550000000000005555
abbrev p0a4a5aGoal : Word := targetWord &&& p0a4a5aMask
def p0a4a5aStock := projectDAGStock p0a4a5aMask sBase [1, 2, 3, 6, 7]
def p0a4a5aFact : Bound := (p0a4a5aMask,p0a4a5aStock,5,p0a4a5aGoal)
def p0a4a5aWitnesses := unpackWitnesses p0a4a5aStock [33856, 297024, 594048, 820226, 1115138]
def p0a4a5aCuts : List Bound := [p0a2a4a5aFact]
def p0a4a5aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a4a5aData : Forest := fun _ => (0,0)
def p0a4a5aStates := dagTrace p0a4a5aMask p0a4a5aStock 4 p0a4a5aData
def p0a4a5aMoveCert : List (DagMoveRecord 256) := []
def p0a4a5aMoves := dagMoves p0a4a5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a4a5aAutos : DagMovesOK p0a4a5aMask p0a4a5aGoal 256 p0a4a5aMoves := dagMovesOfCheck (by decide +kernel)
def p0a4a5aSample : DagSample := (0,0)
def p0a4a5aTags : Nat → List DagSignals := fun _ => []
def p0a4a5aCheck := dagCheckNode p0a4a5aMask p0a4a5aGoal none (dagKnownCloses p0a4a5aGoal p0a4a5aCuts) 0 p0a4a5aStates p0a4a5aMoves p0a4a5aLinks p0a4a5aSample p0a4a5aTags
def p0a4a5aRootAt (token : Nat) : Bool :=
  let s := rootState p0a4a5aStock 4 token
  !dagAllowedRoot p0a4a5aWitnesses s.2.1 || dagLocal p0a4a5aMask p0a4a5aGoal none (dagKnownCloses p0a4a5aGoal p0a4a5aCuts) s ||
  dagRef 0 p0a4a5aStates p0a4a5aMoves p0a4a5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a4a5aRootAll_0 : treeBlock 0 32 p0a4a5aRootAt = true := by decide +kernel
theorem p0a4a5aRootAll : treeBlock 0 32 p0a4a5aRootAt = true := p0a4a5aRootAll_0
theorem p0a4a5aNodeAll : treeBlock 0 0 p0a4a5aCheck = true := rfl
theorem p0a4a5aRoots : dagCheckRoots p0a4a5aMask p0a4a5aGoal none (dagKnownCloses p0a4a5aGoal p0a4a5aCuts) p0a4a5aWitnesses (dagRef 0 p0a4a5aStates p0a4a5aMoves p0a4a5aLinks 0) p0a4a5aStock 4 = true := p0a4a5aRootAll
theorem p0a4a5aKnown : Known p0a4a5aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a4a5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a4a5aLower : Lower p0a4a5aMask p0a4a5aStock p0a4a5aGoal 5 := by
  apply lowerDag _ _ _ _ p0a4a5aAutos _ _ _ p0a4a5aKnown _ p0a4a5aRoots p0a4a5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a4a5aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a4a6aMask : Word := 0x55550000555500000000000000000000555500005555
abbrev p0a4a6aGoal : Word := targetWord &&& p0a4a6aMask
def p0a4a6aStock := projectDAGStock p0a4a6aMask sBase [1, 2, 3, 5, 7]
def p0a4a6aFact : Bound := (p0a4a6aMask,p0a4a6aStock,5,p0a4a6aGoal)
def p0a4a6aWitnesses := unpackWitnesses p0a4a6aStock [17440, 544800, 803842, 1115138]
def p0a4a6aCuts : List Bound := [p0a2a4a6aFact]
def p0a4a6aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a4a6aData : Forest := fun _ => (0,0)
def p0a4a6aStates := dagTrace p0a4a6aMask p0a4a6aStock 4 p0a4a6aData
def p0a4a6aMoveCert : List (DagMoveRecord 256) := []
def p0a4a6aMoves := dagMoves p0a4a6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a4a6aAutos : DagMovesOK p0a4a6aMask p0a4a6aGoal 256 p0a4a6aMoves := dagMovesOfCheck (by decide +kernel)
def p0a4a6aSample : DagSample := (0,0)
def p0a4a6aTags : Nat → List DagSignals := fun _ => []
def p0a4a6aCheck := dagCheckNode p0a4a6aMask p0a4a6aGoal none (dagKnownCloses p0a4a6aGoal p0a4a6aCuts) 0 p0a4a6aStates p0a4a6aMoves p0a4a6aLinks p0a4a6aSample p0a4a6aTags
def p0a4a6aRootAt (token : Nat) : Bool :=
  let s := rootState p0a4a6aStock 4 token
  !dagAllowedRoot p0a4a6aWitnesses s.2.1 || dagLocal p0a4a6aMask p0a4a6aGoal none (dagKnownCloses p0a4a6aGoal p0a4a6aCuts) s ||
  dagRef 0 p0a4a6aStates p0a4a6aMoves p0a4a6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a4a6aRootAll_0 : treeBlock 0 32 p0a4a6aRootAt = true := by decide +kernel
theorem p0a4a6aRootAll : treeBlock 0 32 p0a4a6aRootAt = true := p0a4a6aRootAll_0
theorem p0a4a6aNodeAll : treeBlock 0 0 p0a4a6aCheck = true := rfl
theorem p0a4a6aRoots : dagCheckRoots p0a4a6aMask p0a4a6aGoal none (dagKnownCloses p0a4a6aGoal p0a4a6aCuts) p0a4a6aWitnesses (dagRef 0 p0a4a6aStates p0a4a6aMoves p0a4a6aLinks 0) p0a4a6aStock 4 = true := p0a4a6aRootAll
theorem p0a4a6aKnown : Known p0a4a6aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a4a6aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a4a6aLower : Lower p0a4a6aMask p0a4a6aStock p0a4a6aGoal 5 := by
  apply lowerDag _ _ _ _ p0a4a6aAutos _ _ _ p0a4a6aKnown _ p0a4a6aRoots p0a4a6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a4a6aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a4aMask : Word := 0x555500005555000055550000555500005555000055550000555500005555
abbrev p0a4aGoal : Word := targetWord &&& p0a4aMask
def p0a4aStock := projectDAGStock p0a4aMask sBase [1, 2, 3, 5, 6, 7]
def p0a4aFact : Bound := (p0a4aMask,p0a4aStock,9,p0a4aGoal)
def p0a4aWitnesses := unpackWitnesses p0a4aStock [17440, 297024, 544800, 803842, 1082370, 1377282]
def p0a4aCuts : List Bound := [p0a1a4aFact, p0a2a4aFact, p0a3a4aFact, p0a4a7aFact, p0a2b4a6aFact, p0a2b4aFact, p0a4a5aFact, p0a4a6aFact, p0a2a4a6aFact]
def p0a4aLinks : DagLinks := dagLookupLinks 0x200802007c5f07c1f07c1f07c1f07c1f070d84589243cce13089306001 0xa80a26f446b0e16636a4942094d8a505c9359bd118c38949420c4d8b105432a83d39ef447313926346bd118c385bd114643498810f443b10ccc382a50c89371a4b4492c08ca8003f 10 4 13 5 0 5
def p0a4aData : Forest := fun i => decodeNode 5 18 0x144e4a087a21e4a0662099e9c57a21589c57a20d87037a208c86231009e8816218587014a18526e14968525811950407e0 i
def p0a4aStates := dagTrace p0a4aMask p0a4aStock 8 p0a4aData
def p0a4aMoveCert : List (DagMoveRecord 256) := []
def p0a4aMoves := dagMoves p0a4aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a4aAutos : DagMovesOK p0a4aMask p0a4aGoal 256 p0a4aMoves := dagMovesOfCheck (by decide +kernel)
def p0a4aSample : DagSample := (0x10888122810082240a10844603801c2e60310144a241289068052284060120b048262011180c86030908c44229048a4,21)
def p0a4aTags := dagTraceTags p0a4aMask 21 (dagTagBases p0a4aStock 0x39443e1bd3c562e1c97a402c1ce45a48 0x2b403c2ac38400e08978032818e05200 21) 8 p0a4aData
def p0a4aCheck := dagCheckNode p0a4aMask p0a4aGoal none (dagKnownCloses p0a4aGoal p0a4aCuts) 22 p0a4aStates p0a4aMoves p0a4aLinks p0a4aSample p0a4aTags
def p0a4aRootAt (token : Nat) : Bool :=
  let s := rootState p0a4aStock 8 token
  !dagAllowedRoot p0a4aWitnesses s.2.1 || dagLocal p0a4aMask p0a4aGoal none (dagKnownCloses p0a4aGoal p0a4aCuts) s ||
  dagRef 22 p0a4aStates p0a4aMoves p0a4aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a4aRootAll_0 : treeBlock 0 64 p0a4aRootAt = true := by decide +kernel
theorem p0a4aRootAll : treeBlock 0 64 p0a4aRootAt = true := p0a4aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a4aNodeAll_0 : treeBlock 0 16 p0a4aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a4aNodeAll_16 : treeBlock 16 6 p0a4aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a4aNodeAll_m1_0 : treeBlock 0 22 p0a4aCheck = true := @treeBlock_merge 0 16 6 p0a4aCheck p0a4aNodeAll_0 p0a4aNodeAll_16
theorem p0a4aNodeAll : treeBlock 0 22 p0a4aCheck = true := p0a4aNodeAll_m1_0
theorem p0a4aRoots : dagCheckRoots p0a4aMask p0a4aGoal none (dagKnownCloses p0a4aGoal p0a4aCuts) p0a4aWitnesses (dagRef 22 p0a4aStates p0a4aMoves p0a4aLinks 0) p0a4aStock 8 = true := p0a4aRootAll
theorem p0a4aKnown : Known p0a4aCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a4a6aLower) p0a4a6aLower) p0a4a5aLower) p0a2b4aLower) p0a2b4a6aLower) p0a4a7aLower) p0a3a4aLower) p0a2a4aLower) p0a1a4aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a4aLower : Lower p0a4aMask p0a4aStock p0a4aGoal 9 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p0a5a6aMask : Word := 0x5555555500000000000000000000000055555555
abbrev p0a5a6aGoal : Word := targetWord &&& p0a5a6aMask
def p0a5a6aStock := projectDAGStock p0a5a6aMask sBase [1, 2, 3, 4, 7]
def p0a5a6aFact : Bound := (p0a5a6aMask,p0a5a6aStock,6,p0a5a6aGoal)
def p0a5a6aWitnesses := unpackWitnesses p0a5a6aStock [9232, 272400, 594048, 795650, 1115138]
def p0a5a6aCuts : List Bound := [p0a2a5a6aFact]
def p0a5a6aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a5a6aData : Forest := fun _ => (0,0)
def p0a5a6aStates := dagTrace p0a5a6aMask p0a5a6aStock 5 p0a5a6aData
def p0a5a6aMoveCert : List (DagMoveRecord 256) := []
def p0a5a6aMoves := dagMoves p0a5a6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a5a6aAutos : DagMovesOK p0a5a6aMask p0a5a6aGoal 256 p0a5a6aMoves := dagMovesOfCheck (by decide +kernel)
def p0a5a6aSample : DagSample := (0,0)
def p0a5a6aTags : Nat → List DagSignals := fun _ => []
def p0a5a6aCheck := dagCheckNode p0a5a6aMask p0a5a6aGoal none (dagKnownCloses p0a5a6aGoal p0a5a6aCuts) 0 p0a5a6aStates p0a5a6aMoves p0a5a6aLinks p0a5a6aSample p0a5a6aTags
def p0a5a6aRootAt (token : Nat) : Bool :=
  let s := rootState p0a5a6aStock 5 token
  !dagAllowedRoot p0a5a6aWitnesses s.2.1 || dagLocal p0a5a6aMask p0a5a6aGoal none (dagKnownCloses p0a5a6aGoal p0a5a6aCuts) s ||
  dagRef 0 p0a5a6aStates p0a5a6aMoves p0a5a6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a5a6aRootAll_0 : treeBlock 0 32 p0a5a6aRootAt = true := by decide +kernel
theorem p0a5a6aRootAll : treeBlock 0 32 p0a5a6aRootAt = true := p0a5a6aRootAll_0
theorem p0a5a6aNodeAll : treeBlock 0 0 p0a5a6aCheck = true := rfl
theorem p0a5a6aRoots : dagCheckRoots p0a5a6aMask p0a5a6aGoal none (dagKnownCloses p0a5a6aGoal p0a5a6aCuts) p0a5a6aWitnesses (dagRef 0 p0a5a6aStates p0a5a6aMoves p0a5a6aLinks 0) p0a5a6aStock 5 = true := p0a5a6aRootAll
theorem p0a5a6aKnown : Known p0a5a6aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a5a6aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a5a6aLower : Lower p0a5a6aMask p0a5a6aStock p0a5a6aGoal 6 := by
  apply lowerDag _ _ _ _ p0a5a6aAutos _ _ _ p0a5a6aKnown _ p0a5a6aRoots p0a5a6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a5a6aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a3b5a7aMask : Word := 0x550055000000000055005500
abbrev p0a3b5a7aGoal : Word := targetWord &&& p0a3b5a7aMask
def p0a3b5a7aStock := projectDAGStock p0a3b5a7aMask sBase [1, 2, 4, 6]
def p0a3b5a7aFact : Bound := (p0a3b5a7aMask,p0a3b5a7aStock,5,p0a3b5a7aGoal)
def p0a3b5a7aWitnesses := unpackWitnesses p0a3b5a7aStock [13336, 276504, 537610, 824330]
def p0a3b5a7aCuts : List Bound := [p0a1a3b5a7aFact]
def p0a3b5a7aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a3b5a7aData : Forest := fun _ => (0,0)
def p0a3b5a7aStates := dagTrace p0a3b5a7aMask p0a3b5a7aStock 4 p0a3b5a7aData
def p0a3b5a7aMoveCert : List (DagMoveRecord 256) := []
def p0a3b5a7aMoves := dagMoves p0a3b5a7aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3b5a7aAutos : DagMovesOK p0a3b5a7aMask p0a3b5a7aGoal 256 p0a3b5a7aMoves := dagMovesOfCheck (by decide +kernel)
def p0a3b5a7aSample : DagSample := (0,0)
def p0a3b5a7aTags : Nat → List DagSignals := fun _ => []
def p0a3b5a7aCheck := dagCheckNode p0a3b5a7aMask p0a3b5a7aGoal none (dagKnownCloses p0a3b5a7aGoal p0a3b5a7aCuts) 0 p0a3b5a7aStates p0a3b5a7aMoves p0a3b5a7aLinks p0a3b5a7aSample p0a3b5a7aTags
def p0a3b5a7aRootAt (token : Nat) : Bool :=
  let s := rootState p0a3b5a7aStock 4 token
  !dagAllowedRoot p0a3b5a7aWitnesses s.2.1 || dagLocal p0a3b5a7aMask p0a3b5a7aGoal none (dagKnownCloses p0a3b5a7aGoal p0a3b5a7aCuts) s ||
  dagRef 0 p0a3b5a7aStates p0a3b5a7aMoves p0a3b5a7aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3b5a7aRootAll_0 : treeBlock 0 16 p0a3b5a7aRootAt = true := by decide +kernel
theorem p0a3b5a7aRootAll : treeBlock 0 16 p0a3b5a7aRootAt = true := p0a3b5a7aRootAll_0
theorem p0a3b5a7aNodeAll : treeBlock 0 0 p0a3b5a7aCheck = true := rfl
theorem p0a3b5a7aRoots : dagCheckRoots p0a3b5a7aMask p0a3b5a7aGoal none (dagKnownCloses p0a3b5a7aGoal p0a3b5a7aCuts) p0a3b5a7aWitnesses (dagRef 0 p0a3b5a7aStates p0a3b5a7aMoves p0a3b5a7aLinks 0) p0a3b5a7aStock 4 = true := p0a3b5a7aRootAll
theorem p0a3b5a7aKnown : Known p0a3b5a7aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a3b5a7aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3b5a7aLower : Lower p0a3b5a7aMask p0a3b5a7aStock p0a3b5a7aGoal 5 := by
  apply lowerDag _ _ _ _ p0a3b5a7aAutos _ _ _ p0a3b5a7aKnown _ p0a3b5a7aRoots p0a3b5a7aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a3b5a7aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a3b5aMask : Word := 0x55005500000000005500550000000000550055000000000055005500
abbrev p0a3b5aGoal : Word := targetWord &&& p0a3b5aMask
def p0a3b5aStock := projectDAGStock p0a3b5aMask sBase [1, 2, 4, 6, 7]
def p0a3b5aFact : Bound := (p0a3b5aMask,p0a3b5aStock,6,p0a3b5aGoal)
def p0a3b5aWitnesses := unpackWitnesses p0a3b5aStock [13336, 276504, 537610, 824330, 1118216]
def p0a3b5aCuts : List Bound := [p0a1a3b5aFact]
def p0a3b5aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a3b5aData : Forest := fun _ => (0,0)
def p0a3b5aStates := dagTrace p0a3b5aMask p0a3b5aStock 5 p0a3b5aData
def p0a3b5aMoveCert : List (DagMoveRecord 256) := []
def p0a3b5aMoves := dagMoves p0a3b5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3b5aAutos : DagMovesOK p0a3b5aMask p0a3b5aGoal 256 p0a3b5aMoves := dagMovesOfCheck (by decide +kernel)
def p0a3b5aSample : DagSample := (0,0)
def p0a3b5aTags : Nat → List DagSignals := fun _ => []
def p0a3b5aCheck := dagCheckNode p0a3b5aMask p0a3b5aGoal none (dagKnownCloses p0a3b5aGoal p0a3b5aCuts) 0 p0a3b5aStates p0a3b5aMoves p0a3b5aLinks p0a3b5aSample p0a3b5aTags
def p0a3b5aRootAt (token : Nat) : Bool :=
  let s := rootState p0a3b5aStock 5 token
  !dagAllowedRoot p0a3b5aWitnesses s.2.1 || dagLocal p0a3b5aMask p0a3b5aGoal none (dagKnownCloses p0a3b5aGoal p0a3b5aCuts) s ||
  dagRef 0 p0a3b5aStates p0a3b5aMoves p0a3b5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3b5aRootAll_0 : treeBlock 0 32 p0a3b5aRootAt = true := by decide +kernel
theorem p0a3b5aRootAll : treeBlock 0 32 p0a3b5aRootAt = true := p0a3b5aRootAll_0
theorem p0a3b5aNodeAll : treeBlock 0 0 p0a3b5aCheck = true := rfl
theorem p0a3b5aRoots : dagCheckRoots p0a3b5aMask p0a3b5aGoal none (dagKnownCloses p0a3b5aGoal p0a3b5aCuts) p0a3b5aWitnesses (dagRef 0 p0a3b5aStates p0a3b5aMoves p0a3b5aLinks 0) p0a3b5aStock 5 = true := p0a3b5aRootAll
theorem p0a3b5aKnown : Known p0a3b5aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a3b5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3b5aLower : Lower p0a3b5aMask p0a3b5aStock p0a3b5aGoal 6 := by
  apply lowerDag _ _ _ _ p0a3b5aAutos _ _ _ p0a3b5aKnown _ p0a3b5aRoots p0a3b5aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a3b5aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a5a7aMask : Word := 0x555555550000000055555555
abbrev p0a5a7aGoal : Word := targetWord &&& p0a5a7aMask
def p0a5a7aStock := projectDAGStock p0a5a7aMask sBase [1, 2, 3, 4, 6]
def p0a5a7aFact : Bound := (p0a5a7aMask,p0a5a7aStock,5,p0a5a7aGoal)
def p0a5a7aWitnesses := unpackWitnesses p0a5a7aStock [9232, 272400, 795650, 1082370]
def p0a5a7aCuts : List Bound := [p0a3a5a7aFact]
def p0a5a7aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a5a7aData : Forest := fun _ => (0,0)
def p0a5a7aStates := dagTrace p0a5a7aMask p0a5a7aStock 4 p0a5a7aData
def p0a5a7aMoveCert : List (DagMoveRecord 256) := []
def p0a5a7aMoves := dagMoves p0a5a7aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a5a7aAutos : DagMovesOK p0a5a7aMask p0a5a7aGoal 256 p0a5a7aMoves := dagMovesOfCheck (by decide +kernel)
def p0a5a7aSample : DagSample := (0,0)
def p0a5a7aTags : Nat → List DagSignals := fun _ => []
def p0a5a7aCheck := dagCheckNode p0a5a7aMask p0a5a7aGoal none (dagKnownCloses p0a5a7aGoal p0a5a7aCuts) 0 p0a5a7aStates p0a5a7aMoves p0a5a7aLinks p0a5a7aSample p0a5a7aTags
def p0a5a7aRootAt (token : Nat) : Bool :=
  let s := rootState p0a5a7aStock 4 token
  !dagAllowedRoot p0a5a7aWitnesses s.2.1 || dagLocal p0a5a7aMask p0a5a7aGoal none (dagKnownCloses p0a5a7aGoal p0a5a7aCuts) s ||
  dagRef 0 p0a5a7aStates p0a5a7aMoves p0a5a7aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a5a7aRootAll_0 : treeBlock 0 32 p0a5a7aRootAt = true := by decide +kernel
theorem p0a5a7aRootAll : treeBlock 0 32 p0a5a7aRootAt = true := p0a5a7aRootAll_0
theorem p0a5a7aNodeAll : treeBlock 0 0 p0a5a7aCheck = true := rfl
theorem p0a5a7aRoots : dagCheckRoots p0a5a7aMask p0a5a7aGoal none (dagKnownCloses p0a5a7aGoal p0a5a7aCuts) p0a5a7aWitnesses (dagRef 0 p0a5a7aStates p0a5a7aMoves p0a5a7aLinks 0) p0a5a7aStock 4 = true := p0a5a7aRootAll
theorem p0a5a7aKnown : Known p0a5a7aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a3a5a7aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a5a7aLower : Lower p0a5a7aMask p0a5a7aStock p0a5a7aGoal 5 := by
  apply lowerDag _ _ _ _ p0a5a7aAutos _ _ _ p0a5a7aKnown _ p0a5a7aRoots p0a5a7aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a5a7aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a5aMask : Word := 0x55555555000000005555555500000000555555550000000055555555
abbrev p0a5aGoal : Word := targetWord &&& p0a5aMask
def p0a5aStock := projectDAGStock p0a5aMask sBase [1, 2, 3, 4, 6, 7]
def p0a5aFact : Bound := (p0a5aMask,p0a5aStock,9,p0a5aGoal)
def p0a5aWitnesses := unpackWitnesses p0a5aStock [9232, 272400, 594048, 795650, 1082370, 1377282]
def p0a5aCuts : List Bound := [p0a1a5aFact, p0a2a5aFact, p0a3a5aFact, p0a5a6aFact, p0a3b5a7aFact, p0a3b5aFact, p0a4a5aFact, p0a5a7aFact, p0a3a5a7aFact]
def p0a5aLinks : DagLinks := dagLookupLinks 0x2008020080200801f17c1f07c1f07c1f07499458d333d0e13089306001 0xa80726f446b0e29250825362941724d66f44630e16936949420c4d8b1060f4e7bd11cc4e518a929346bd118c385b0e14637498810f443b10ccc382a50c89371a4b4492c098a8003f 10 4 13 5 0 5
def p0a5aData : Forest := fun i => decodeNode 5 18 0xe424a087a21e4a0662099e9c57a21589c57a20d870361c08c6e231009e8816218587014a18526e14968525813150407e0 i
def p0a5aStates := dagTrace p0a5aMask p0a5aStock 8 p0a5aData
def p0a5aMoveCert : List (DagMoveRecord 256) := []
def p0a5aMoves := dagMoves p0a5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a5aAutos : DagMovesOK p0a5aMask p0a5aGoal 256 p0a5aMoves := dagMovesOfCheck (by decide +kernel)
def p0a5aSample : DagSample := (0xc22108140c24108442011180d0422201c1e05128904a422190894081400c860804980c460320301c6030830982416108c4,22)
def p0a5aTags := dagTraceTags p0a5aMask 22 (dagTagBases p0a5aStock 0xa635b47326b651a5a0f03659354407988 0x5631a43106aa00a528701653340406100 22) 8 p0a5aData
def p0a5aCheck := dagCheckNode p0a5aMask p0a5aGoal none (dagKnownCloses p0a5aGoal p0a5aCuts) 22 p0a5aStates p0a5aMoves p0a5aLinks p0a5aSample p0a5aTags
def p0a5aRootAt (token : Nat) : Bool :=
  let s := rootState p0a5aStock 8 token
  !dagAllowedRoot p0a5aWitnesses s.2.1 || dagLocal p0a5aMask p0a5aGoal none (dagKnownCloses p0a5aGoal p0a5aCuts) s ||
  dagRef 22 p0a5aStates p0a5aMoves p0a5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a5aRootAll_0 : treeBlock 0 64 p0a5aRootAt = true := by decide +kernel
theorem p0a5aRootAll : treeBlock 0 64 p0a5aRootAt = true := p0a5aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a5aNodeAll_0 : treeBlock 0 16 p0a5aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a5aNodeAll_16 : treeBlock 16 6 p0a5aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a5aNodeAll_m1_0 : treeBlock 0 22 p0a5aCheck = true := @treeBlock_merge 0 16 6 p0a5aCheck p0a5aNodeAll_0 p0a5aNodeAll_16
theorem p0a5aNodeAll : treeBlock 0 22 p0a5aCheck = true := p0a5aNodeAll_m1_0
theorem p0a5aRoots : dagCheckRoots p0a5aMask p0a5aGoal none (dagKnownCloses p0a5aGoal p0a5aCuts) p0a5aWitnesses (dagRef 22 p0a5aStates p0a5aMoves p0a5aLinks 0) p0a5aStock 8 = true := p0a5aRootAll
theorem p0a5aKnown : Known p0a5aCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a3a5a7aLower) p0a5a7aLower) p0a4a5aLower) p0a3b5aLower) p0a3b5a7aLower) p0a5a6aLower) p0a3a5aLower) p0a2a5aLower) p0a1a5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a5aLower : Lower p0a5aMask p0a5aStock p0a5aGoal 9 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p0a2b6aMask : Word := 0x505050505050505000000000000000005050505050505050
abbrev p0a2b6aGoal : Word := targetWord &&& p0a2b6aMask
def p0a2b6aStock := projectDAGStock p0a2b6aMask sBase [1, 3, 4, 5, 7]
def p0a2b6aFact : Bound := (p0a2b6aMask,p0a2b6aStock,6,p0a2b6aGoal)
def p0a2b6aWitnesses := unpackWitnesses p0a2b6aStock [19492, 284708, 534532, 805894, 1117190]
def p0a2b6aCuts : List Bound := [p0a1a2b6aFact]
def p0a2b6aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a2b6aData : Forest := fun _ => (0,0)
def p0a2b6aStates := dagTrace p0a2b6aMask p0a2b6aStock 5 p0a2b6aData
def p0a2b6aMoveCert : List (DagMoveRecord 256) := []
def p0a2b6aMoves := dagMoves p0a2b6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b6aAutos : DagMovesOK p0a2b6aMask p0a2b6aGoal 256 p0a2b6aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2b6aSample : DagSample := (0,0)
def p0a2b6aTags : Nat → List DagSignals := fun _ => []
def p0a2b6aCheck := dagCheckNode p0a2b6aMask p0a2b6aGoal none (dagKnownCloses p0a2b6aGoal p0a2b6aCuts) 0 p0a2b6aStates p0a2b6aMoves p0a2b6aLinks p0a2b6aSample p0a2b6aTags
def p0a2b6aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2b6aStock 5 token
  !dagAllowedRoot p0a2b6aWitnesses s.2.1 || dagLocal p0a2b6aMask p0a2b6aGoal none (dagKnownCloses p0a2b6aGoal p0a2b6aCuts) s ||
  dagRef 0 p0a2b6aStates p0a2b6aMoves p0a2b6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b6aRootAll_0 : treeBlock 0 32 p0a2b6aRootAt = true := by decide +kernel
theorem p0a2b6aRootAll : treeBlock 0 32 p0a2b6aRootAt = true := p0a2b6aRootAll_0
theorem p0a2b6aNodeAll : treeBlock 0 0 p0a2b6aCheck = true := rfl
theorem p0a2b6aRoots : dagCheckRoots p0a2b6aMask p0a2b6aGoal none (dagKnownCloses p0a2b6aGoal p0a2b6aCuts) p0a2b6aWitnesses (dagRef 0 p0a2b6aStates p0a2b6aMoves p0a2b6aLinks 0) p0a2b6aStock 5 = true := p0a2b6aRootAll
theorem p0a2b6aKnown : Known p0a2b6aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a2b6aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b6aLower : Lower p0a2b6aMask p0a2b6aStock p0a2b6aGoal 6 := by
  apply lowerDag _ _ _ _ p0a2b6aAutos _ _ _ p0a2b6aKnown _ p0a2b6aRoots p0a2b6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a2b6aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a6a7aMask : Word := 0x5555555555555555
abbrev p0a6a7aGoal : Word := targetWord &&& p0a6a7aMask
def p0a6a7aStock := projectDAGStock p0a6a7aMask sBase [1, 2, 3, 4, 5]
def p0a6a7aFact : Bound := (p0a6a7aMask,p0a6a7aStock,5,p0a6a7aGoal)
def p0a6a7aWitnesses := unpackWitnesses p0a6a7aStock [9232, 272400, 544800, 795650, 1065986]
def p0a6a7aCuts : List Bound := [p0a2a6a7aFact]
def p0a6a7aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a6a7aData : Forest := fun _ => (0,0)
def p0a6a7aStates := dagTrace p0a6a7aMask p0a6a7aStock 4 p0a6a7aData
def p0a6a7aMoveCert : List (DagMoveRecord 256) := []
def p0a6a7aMoves := dagMoves p0a6a7aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a6a7aAutos : DagMovesOK p0a6a7aMask p0a6a7aGoal 256 p0a6a7aMoves := dagMovesOfCheck (by decide +kernel)
def p0a6a7aSample : DagSample := (0,0)
def p0a6a7aTags : Nat → List DagSignals := fun _ => []
def p0a6a7aCheck := dagCheckNode p0a6a7aMask p0a6a7aGoal none (dagKnownCloses p0a6a7aGoal p0a6a7aCuts) 0 p0a6a7aStates p0a6a7aMoves p0a6a7aLinks p0a6a7aSample p0a6a7aTags
def p0a6a7aRootAt (token : Nat) : Bool :=
  let s := rootState p0a6a7aStock 4 token
  !dagAllowedRoot p0a6a7aWitnesses s.2.1 || dagLocal p0a6a7aMask p0a6a7aGoal none (dagKnownCloses p0a6a7aGoal p0a6a7aCuts) s ||
  dagRef 0 p0a6a7aStates p0a6a7aMoves p0a6a7aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a6a7aRootAll_0 : treeBlock 0 32 p0a6a7aRootAt = true := by decide +kernel
theorem p0a6a7aRootAll : treeBlock 0 32 p0a6a7aRootAt = true := p0a6a7aRootAll_0
theorem p0a6a7aNodeAll : treeBlock 0 0 p0a6a7aCheck = true := rfl
theorem p0a6a7aRoots : dagCheckRoots p0a6a7aMask p0a6a7aGoal none (dagKnownCloses p0a6a7aGoal p0a6a7aCuts) p0a6a7aWitnesses (dagRef 0 p0a6a7aStates p0a6a7aMoves p0a6a7aLinks 0) p0a6a7aStock 4 = true := p0a6a7aRootAll
theorem p0a6a7aKnown : Known p0a6a7aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a6a7aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a6a7aLower : Lower p0a6a7aMask p0a6a7aStock p0a6a7aGoal 5 := by
  apply lowerDag _ _ _ _ p0a6a7aAutos _ _ _ p0a6a7aKnown _ p0a6a7aRoots p0a6a7aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a6a7aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a6aMask : Word := 0x555555555555555500000000000000005555555555555555
abbrev p0a6aGoal : Word := targetWord &&& p0a6aMask
def p0a6aStock := projectDAGStock p0a6aMask sBase [1, 2, 3, 4, 5, 7]
def p0a6aFact : Bound := (p0a6aMask,p0a6aStock,9,p0a6aGoal)
def p0a6aWitnesses := unpackWitnesses p0a6aStock [9232, 272400, 544800, 795650, 1065986, 1377282]
def p0a6aCuts : List Bound := [p0a1a6aFact, p0a2a6aFact, p0a3a6aFact, p0a5a6aFact, p0a2b4a6aFact, p0a2b6aFact, p0a6a7aFact, p0a4a6aFact, p0a2a4a6aFact]
def p0a6aLinks : DagLinks := dagLookupLinks 0x2007c5f07c1f07c1f07c1f07c1f07c1f0785c26115348ce43089306001 0xa80a1664c9bd11ac38a4942294d7a4d543429bd118c384990a52508b135c9368bd3a0f447b139c94e6bd118c385b0e149374a4b10f453bd10cc432b0e089431a4dc492c08d08003f 10 4 13 5 0 5
def p0a6aData : Forest := fun i => decodeNode 5 18 0x14564a077a21a4a057a711e8846271129c47a20d870361c0926e249609e8a17a205886161c05286149b8525811a10407e0 i
def p0a6aStates := dagTrace p0a6aMask p0a6aStock 8 p0a6aData
def p0a6aMoveCert : List (DagMoveRecord 256) := []
def p0a6aMoves := dagMoves p0a6aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a6aAutos : DagMovesOK p0a6aMask p0a6aGoal 256 p0a6aMoves := dagMovesOfCheck (by decide +kernel)
def p0a6aSample : DagSample := (0x30281804830980722840281205048224224108a40c0703012052282012030986038182c0141a4221860344223048a0120d03038,23)
def p0a6aTags := dagTraceTags p0a6aMask 23 (dagTagBases p0a6aStock 0xc6456454397656ba770a5241311d291e60 0x6014270196e06b2360e1045e117080a40 23) 8 p0a6aData
def p0a6aCheck := dagCheckNode p0a6aMask p0a6aGoal none (dagKnownCloses p0a6aGoal p0a6aCuts) 22 p0a6aStates p0a6aMoves p0a6aLinks p0a6aSample p0a6aTags
def p0a6aRootAt (token : Nat) : Bool :=
  let s := rootState p0a6aStock 8 token
  !dagAllowedRoot p0a6aWitnesses s.2.1 || dagLocal p0a6aMask p0a6aGoal none (dagKnownCloses p0a6aGoal p0a6aCuts) s ||
  dagRef 22 p0a6aStates p0a6aMoves p0a6aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a6aRootAll_0 : treeBlock 0 64 p0a6aRootAt = true := by decide +kernel
theorem p0a6aRootAll : treeBlock 0 64 p0a6aRootAt = true := p0a6aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a6aNodeAll_0 : treeBlock 0 16 p0a6aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a6aNodeAll_16 : treeBlock 16 6 p0a6aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a6aNodeAll_m1_0 : treeBlock 0 22 p0a6aCheck = true := @treeBlock_merge 0 16 6 p0a6aCheck p0a6aNodeAll_0 p0a6aNodeAll_16
theorem p0a6aNodeAll : treeBlock 0 22 p0a6aCheck = true := p0a6aNodeAll_m1_0
theorem p0a6aRoots : dagCheckRoots p0a6aMask p0a6aGoal none (dagKnownCloses p0a6aGoal p0a6aCuts) p0a6aWitnesses (dagRef 22 p0a6aStates p0a6aMoves p0a6aLinks 0) p0a6aStock 8 = true := p0a6aRootAll
theorem p0a6aKnown : Known p0a6aCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a4a6aLower) p0a4a6aLower) p0a6a7aLower) p0a2b6aLower) p0a2b4a6aLower) p0a5a6aLower) p0a3a6aLower) p0a2a6aLower) p0a1a6aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a6aLower : Lower p0a6aMask p0a6aStock p0a6aGoal 9 := by
  apply lowerDag _ _ _ _ p0a6aAutos _ _ _ p0a6aKnown _ p0a6aRoots p0a6aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a6aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p0a3b7aMask : Word := 0x55005500550055005500550055005500
abbrev p0a3b7aGoal : Word := targetWord &&& p0a3b7aMask
def p0a3b7aStock := projectDAGStock p0a3b7aMask sBase [1, 2, 4, 5, 6]
def p0a3b7aFact : Bound := (p0a3b7aMask,p0a3b7aStock,6,p0a3b7aGoal)
def p0a3b7aWitnesses := unpackWitnesses p0a3b7aStock [13336, 276504, 537610, 806920, 1086474]
def p0a3b7aCuts : List Bound := [p0a1a3b7aFact]
def p0a3b7aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a3b7aData : Forest := fun _ => (0,0)
def p0a3b7aStates := dagTrace p0a3b7aMask p0a3b7aStock 5 p0a3b7aData
def p0a3b7aMoveCert : List (DagMoveRecord 256) := []
def p0a3b7aMoves := dagMoves p0a3b7aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3b7aAutos : DagMovesOK p0a3b7aMask p0a3b7aGoal 256 p0a3b7aMoves := dagMovesOfCheck (by decide +kernel)
def p0a3b7aSample : DagSample := (0,0)
def p0a3b7aTags : Nat → List DagSignals := fun _ => []
def p0a3b7aCheck := dagCheckNode p0a3b7aMask p0a3b7aGoal none (dagKnownCloses p0a3b7aGoal p0a3b7aCuts) 0 p0a3b7aStates p0a3b7aMoves p0a3b7aLinks p0a3b7aSample p0a3b7aTags
def p0a3b7aRootAt (token : Nat) : Bool :=
  let s := rootState p0a3b7aStock 5 token
  !dagAllowedRoot p0a3b7aWitnesses s.2.1 || dagLocal p0a3b7aMask p0a3b7aGoal none (dagKnownCloses p0a3b7aGoal p0a3b7aCuts) s ||
  dagRef 0 p0a3b7aStates p0a3b7aMoves p0a3b7aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3b7aRootAll_0 : treeBlock 0 32 p0a3b7aRootAt = true := by decide +kernel
theorem p0a3b7aRootAll : treeBlock 0 32 p0a3b7aRootAt = true := p0a3b7aRootAll_0
theorem p0a3b7aNodeAll : treeBlock 0 0 p0a3b7aCheck = true := rfl
theorem p0a3b7aRoots : dagCheckRoots p0a3b7aMask p0a3b7aGoal none (dagKnownCloses p0a3b7aGoal p0a3b7aCuts) p0a3b7aWitnesses (dagRef 0 p0a3b7aStates p0a3b7aMoves p0a3b7aLinks 0) p0a3b7aStock 5 = true := p0a3b7aRootAll
theorem p0a3b7aKnown : Known p0a3b7aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a3b7aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3b7aLower : Lower p0a3b7aMask p0a3b7aStock p0a3b7aGoal 6 := by
  apply lowerDag _ _ _ _ p0a3b7aAutos _ _ _ p0a3b7aKnown _ p0a3b7aRoots p0a3b7aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a3b7aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a7aMask : Word := 0x55555555555555555555555555555555
abbrev p0a7aGoal : Word := targetWord &&& p0a7aMask
def p0a7aStock := projectDAGStock p0a7aMask sBase [1, 2, 3, 4, 5, 6]
def p0a7aFact : Bound := (p0a7aMask,p0a7aStock,9,p0a7aGoal)
def p0a7aWitnesses := unpackWitnesses p0a7aStock [9232, 272400, 544800, 795650, 1065986, 1344514]
def p0a7aCuts : List Bound := [p0a1a7aFact, p0a2a7aFact, p0a3a7aFact, p0a4a7aFact, p0a3b5a7aFact, p0a3b7aFact, p0a6a7aFact, p0a5a7aFact, p0a3a5a7aFact]
def p0a7aLinks : DagLinks := dagLookupLinks 0x200802007c5f07c1f07c1f07c1f07c1f0785c264d724d0f430c9306001 0xa8071694c9bd11ac38a4942294d7a4d66f44630e252508b135c9365190a2f4e83d11ec4e72539af44630e129425b0e14637498810f453bd10cc432b0e089431a4dc492c09908003f 10 4 13 5 0 5
def p0a7aData : Forest := fun i => decodeNode 5 18 0xe4e4a077a21a4a057a711e8846271129c47a20d870361c08c6e231009e8a17a205886161c05286149b8525813210407e0 i
def p0a7aStates := dagTrace p0a7aMask p0a7aStock 8 p0a7aData
def p0a7aMoveCert : List (DagMoveRecord 256) := []
def p0a7aMoves := dagMoves p0a7aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a7aAutos : DagMovesOK p0a7aMask p0a7aGoal 256 p0a7aMoves := dagMovesOfCheck (by decide +kernel)
def p0a7aSample : DagSample := (0x3028180484860241401c46240a0301c120a04814050683038100a06070031184822241606034080480c262412860382413090680c1604834,25)
def p0a7aTags := dagTraceTags p0a7aMask 25 (dagTagBases p0a7aStock 0xe0345d4a755552e9c9c3b88f82a1292908ce0 0x500458c33511c228c94f308b8a61882108840 25) 8 p0a7aData
def p0a7aCheck := dagCheckNode p0a7aMask p0a7aGoal none (dagKnownCloses p0a7aGoal p0a7aCuts) 22 p0a7aStates p0a7aMoves p0a7aLinks p0a7aSample p0a7aTags
def p0a7aRootAt (token : Nat) : Bool :=
  let s := rootState p0a7aStock 8 token
  !dagAllowedRoot p0a7aWitnesses s.2.1 || dagLocal p0a7aMask p0a7aGoal none (dagKnownCloses p0a7aGoal p0a7aCuts) s ||
  dagRef 22 p0a7aStates p0a7aMoves p0a7aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a7aRootAll_0 : treeBlock 0 64 p0a7aRootAt = true := by decide +kernel
theorem p0a7aRootAll : treeBlock 0 64 p0a7aRootAt = true := p0a7aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a7aNodeAll_0 : treeBlock 0 16 p0a7aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a7aNodeAll_16 : treeBlock 16 6 p0a7aCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a7aNodeAll_m1_0 : treeBlock 0 22 p0a7aCheck = true := @treeBlock_merge 0 16 6 p0a7aCheck p0a7aNodeAll_0 p0a7aNodeAll_16
theorem p0a7aNodeAll : treeBlock 0 22 p0a7aCheck = true := p0a7aNodeAll_m1_0
theorem p0a7aRoots : dagCheckRoots p0a7aMask p0a7aGoal none (dagKnownCloses p0a7aGoal p0a7aCuts) p0a7aWitnesses (dagRef 22 p0a7aStates p0a7aMoves p0a7aLinks 0) p0a7aStock 8 = true := p0a7aRootAll
theorem p0a7aKnown : Known p0a7aCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a3a5a7aLower) p0a5a7aLower) p0a6a7aLower) p0a3b7aLower) p0a3b5a7aLower) p0a4a7aLower) p0a3a7aLower) p0a2a7aLower) p0a1a7aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a7aLower : Lower p0a7aMask p0a7aStock p0a7aGoal 9 := by
  apply lowerDag _ _ _ _ p0a7aAutos _ _ _ p0a7aKnown _ p0a7aRoots p0a7aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a7aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p0aMask : Word := 0x5555555555555555555555555555555555555555555555555555555555555555
abbrev p0aGoal : Word := targetWord &&& p0aMask
def p0aStock := projectDAGStock p0aMask sBase [1, 2, 3, 4, 5, 6, 7]
def p0aFact : Bound := (p0aMask,p0aStock,11,p0aGoal)
def p0aWitnesses := unpackWitnesses p0aStock [9232, 272400, 544800, 795650, 1065986, 1344514, 1639426]
def p0aCuts : List Bound := [p0a1aFact, p0a2aFact, p0a3aFact, p0a4aFact, p0a5aFact, p0a6aFact, p0a7aFact]
def p0aLinks : DagLinks := dagLookupLinks 0x9 0x7f 2 1 7 1 0 2
def p0aData : Forest := fun i => decodeNode 1 8 0xfe i
def p0aStates := dagTrace p0aMask p0aStock 10 p0aData
def p0aMoveCert : List (DagMoveRecord 256) := []
def p0aMoves := dagMoves p0aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aAutos : DagMovesOK p0aMask p0aGoal 256 p0aMoves := dagMovesOfCheck (by decide +kernel)
def p0aSample : DagSample := (0x10882030583098070a81c2c0c160806020108482c24320905803218301a6032060700c0e10894,17)
def p0aTags := dagTraceTags p0aMask 17 (dagTagBases p0aStock 0x502a41d983506642b9e7692243a230 0x400240d900104240b1e34b6242b020 17) 10 p0aData
def p0aCheck := dagCheckNode p0aMask p0aGoal none (dagKnownCloses p0aGoal p0aCuts) 1 p0aStates p0aMoves p0aLinks p0aSample p0aTags
def p0aRootAt (token : Nat) : Bool :=
  let s := rootState p0aStock 10 token
  !dagAllowedRoot p0aWitnesses s.2.1 || dagLocal p0aMask p0aGoal none (dagKnownCloses p0aGoal p0aCuts) s ||
  dagRef 1 p0aStates p0aMoves p0aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aRootAll_0 : treeBlock 0 64 p0aRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aRootAll_64 : treeBlock 64 64 p0aRootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aRootAll_m1_0 : treeBlock 0 128 p0aRootAt = true := @treeBlock_merge 0 64 64 p0aRootAt p0aRootAll_0 p0aRootAll_64
theorem p0aRootAll : treeBlock 0 128 p0aRootAt = true := p0aRootAll_m1_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aNodeAll_0 : treeBlock 0 1 p0aCheck = true := by decide +kernel
theorem p0aNodeAll : treeBlock 0 1 p0aCheck = true := p0aNodeAll_0
theorem p0aRoots : dagCheckRoots p0aMask p0aGoal none (dagKnownCloses p0aGoal p0aCuts) p0aWitnesses (dagRef 1 p0aStates p0aMoves p0aLinks 0) p0aStock 10 = true := p0aRootAll
theorem p0aKnown : Known p0aCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a7aLower) p0a6aLower) p0a5aLower) p0a4aLower) p0a3aLower) p0a2aLower) p0a1aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aLower : Lower p0aMask p0aStock p0aGoal 11 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def prootMask : Word := 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff
abbrev prootGoal : Word := targetWord &&& prootMask
def prootStock := projectDAGStock prootMask sBase [0, 1, 2, 3, 4, 5, 6, 7]
def prootFact : Bound := (prootMask,prootStock,12,prootGoal)
def prootWitnesses := unpackWitnesses prootStock [8720, 271376, 534544, 806944, 1057281, 1327617, 1606145, 1901057]
def prootCuts : List Bound := [p0aFact]
def prootLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def prootData : Forest := fun _ => (0,0)
def prootStates := dagTrace prootMask prootStock 11 prootData
def prootMoveCert : List (DagMoveRecord 256) := []
def prootMoves := dagMoves prootMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootAutos : DagMovesOK prootMask prootGoal 256 prootMoves := dagMovesOfCheck (by decide +kernel)
def prootSample : DagSample := (0,0)
def prootTags : Nat → List DagSignals := fun _ => []
def prootCheck := dagCheckNode prootMask prootGoal none (dagKnownCloses prootGoal prootCuts) 0 prootStates prootMoves prootLinks prootSample prootTags
def prootRootAt (token : Nat) : Bool :=
  let s := rootState prootStock 11 token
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
theorem prootRootAll_m1_0 : treeBlock 0 128 prootRootAt = true := @treeBlock_merge 0 64 64 prootRootAt prootRootAll_0 prootRootAll_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m1_128 : treeBlock 128 128 prootRootAt = true := @treeBlock_merge 128 64 64 prootRootAt prootRootAll_128 prootRootAll_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootRootAll_m2_0 : treeBlock 0 256 prootRootAt = true := @treeBlock_merge 0 128 128 prootRootAt prootRootAll_m1_0 prootRootAll_m1_128
theorem prootRootAll : treeBlock 0 256 prootRootAt = true := prootRootAll_m2_0
theorem prootNodeAll : treeBlock 0 0 prootCheck = true := rfl
theorem prootRoots : dagCheckRoots prootMask prootGoal none (dagKnownCloses prootGoal prootCuts) prootWitnesses (dagRef 0 prootStates prootMoves prootLinks 0) prootStock 11 = true := prootRootAll
theorem prootKnown : Known prootCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0aLower)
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
    rcases h with rfl <;> decide +kernel

open PEqualNP.CircuitLowerBounds

def exampleCircuit : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [8, 2]⟩, ⟨.or, [8, 3]⟩, ⟨.or, [4, 5]⟩, ⟨.or, [4, 6]⟩, ⟨.and, [9, 12]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [10, 14]⟩, ⟨.or, [13, 15]⟩, ⟨.or, [6, 7]⟩, ⟨.and, [11, 17]⟩, ⟨.or, [16, 18]⟩], 19⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exactLower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 8 (fun x : Fin 8 → Bool => decide (∃ i < ([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) t) : 12 ≤ t := by
  let raw : List (BitVec 256) := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000ffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000ffffffffffffffff0000000000000000, 0xffffffffffffffffffffffffffffffff00000000000000000000000000000000]
  let target : BitVec 256 := 0xfffffffffffffffeffffffffffffffeefffffffffffffefefffeffeefefe0000
  have lower : Lower (fullMask 256) (raw.map BitVec.toNat) target.toNat 12 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) prootLower
  exact hcsLower (n := 8) raw target 12 _ (by decide +kernel) (by decide +kernel) lower t h

end PEqualNP.Outside.L_meta_121376

open PEqualNP.Outside.L_meta_121376 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_121376 : (∀ (gates : List PEqualNP.CircuitLowerBounds.Gate) (o : ℕ), (∀ g ∈ gates, (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.not) ∧ g.inputs.length ≤ 2) → (∀ i j : Fin gates.length, (gates.get i).op = PEqualNP.CircuitLowerBounds.GateOp.not → (gates.get j).op = PEqualNP.CircuitLowerBounds.GateOp.not → i = j) → (∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates, o⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) → ∃ (gates' : List PEqualNP.CircuitLowerBounds.Gate) (o' : ℕ), (∀ g ∈ gates', (g.op = PEqualNP.CircuitLowerBounds.GateOp.and ∨ g.op = PEqualNP.CircuitLowerBounds.GateOp.or) ∧ g.inputs.length ≤ 2) ∧ gates'.length ≤ gates.length ∧ ∀ x : Fin 8 → Bool, PEqualNP.CircuitLowerBounds.Circuit.eval ⟨gates', o'⟩ (List.ofFn x) = decide (∃ i < ([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7] : List ℕ).length / 2, (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i) 0) false = true ∧ (List.ofFn x).getD (([0, 4, 1, 4, 2, 4, 0, 5, 1, 5, 3, 5, 0, 6, 1, 6, 2, 6, 4, 6, 5, 6, 0, 7, 1, 7, 3, 7, 4, 7, 5, 7] : List ℕ).getD (2 * i + 1) 0) false = true)) := by
  intro gates o hg _ hev
  refine ⟨exampleCircuit.gates, exampleCircuit.output, ?_, ?_, ?_⟩
  · simp [exampleCircuit]
  · have e : exampleCircuit.gates.length = 12 := rfl
    rw [e]
    refine exactLower gates.length ⟨⟨gates, o⟩, ?_, le_refl _, hev⟩
    intro g h
    have := hg g h
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using this
  · decide +kernel
