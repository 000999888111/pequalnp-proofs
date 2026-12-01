import Mathlib
import PEqualNP.Defs


namespace PEqualNP.Outside.V_meta_112644__k11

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
def targetWord : Word := 0xffffececfca0eca0ffa0000000000000

def p0a1a2b4bMask : Word := 0x10100000101000001010000010100000
abbrev p0a1a2b4bGoal : Word := targetWord &&& p0a1a2b4bMask
def p0a1a2b4bStock := projectDAGStock p0a1a2b4bMask sBase [3, 5, 6]
def p0a1a2b4bFact : Bound := (p0a1a2b4bMask,p0a1a2b4bStock,4,p0a1a2b4bGoal)
def p0a1a2b4bWitnesses := unpackWitnesses p0a1a2b4bStock [30772, 292892, 571420]
def p0a1a2b4bCuts : List Bound := []
def p0a1a2b4bLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p0a1a2b4bData : Forest := fun i => decodeNode 1 4 0xe i
def p0a1a2b4bStates := dagTrace p0a1a2b4bMask p0a1a2b4bStock 3 p0a1a2b4bData
def p0a1a2b4bMoveCert : List (DagMoveRecord 256) := []
def p0a1a2b4bMoves := dagMoves p0a1a2b4bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2b4bAutos : DagMovesOK p0a1a2b4bMask p0a1a2b4bGoal 256 p0a1a2b4bMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a2b4bSample : DagSample := (0x2a1d0385c1a0f068742a170383c,6)
def p0a1a2b4bTags := dagTraceTags p0a1a2b4bMask 6 (dagTagBases p0a1a2b4bStock 0x36b5b 0x22311 6) 3 p0a1a2b4bData
def p0a1a2b4bCheck := dagCheckNode p0a1a2b4bMask p0a1a2b4bGoal none (dagKnownCloses p0a1a2b4bGoal p0a1a2b4bCuts) 1 p0a1a2b4bStates p0a1a2b4bMoves p0a1a2b4bLinks p0a1a2b4bSample p0a1a2b4bTags
def p0a1a2b4bRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a2b4bStock 3 token
  !dagAllowedRoot p0a1a2b4bWitnesses s.2.1 || dagLocal p0a1a2b4bMask p0a1a2b4bGoal none (dagKnownCloses p0a1a2b4bGoal p0a1a2b4bCuts) s ||
  dagRef 1 p0a1a2b4bStates p0a1a2b4bMoves p0a1a2b4bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2b4bRootAll_0 : treeBlock 0 8 p0a1a2b4bRootAt = true := by decide +kernel
theorem p0a1a2b4bRootAll : treeBlock 0 8 p0a1a2b4bRootAt = true := p0a1a2b4bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2b4bNodeAll_0 : treeBlock 0 1 p0a1a2b4bCheck = true := by decide +kernel
theorem p0a1a2b4bNodeAll : treeBlock 0 1 p0a1a2b4bCheck = true := p0a1a2b4bNodeAll_0
theorem p0a1a2b4bRoots : dagCheckRoots p0a1a2b4bMask p0a1a2b4bGoal none (dagKnownCloses p0a1a2b4bGoal p0a1a2b4bCuts) p0a1a2b4bWitnesses (dagRef 1 p0a1a2b4bStates p0a1a2b4bMoves p0a1a2b4bLinks 0) p0a1a2b4bStock 3 = true := p0a1a2b4bRootAll
theorem p0a1a2b4bKnown : Known p0a1a2b4bCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a2b4bLower : Lower p0a1a2b4bMask p0a1a2b4bStock p0a1a2b4bGoal 4 := by
  apply lowerDag _ _ _ _ p0a1a2b4bAutos _ _ _ p0a1a2b4bKnown _ p0a1a2b4bRoots p0a1a2b4bNodeAll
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
def p0a1a2bWitnesses := unpackWitnesses p0a1a2bStock [30772, 292908, 555036, 833564]
def p0a1a2bCuts : List Bound := [p0a1a2b4bFact]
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
theorem p0a1a2bKnown : Known p0a1a2bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a2b4bLower)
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

def p1a2b3a4bMask : Word := 0x300000003000000030000000300000
abbrev p1a2b3a4bGoal : Word := targetWord &&& p1a2b3a4bMask
def p1a2b3a4bStock := projectDAGStock p1a2b3a4bMask sBase [0, 5, 6]
def p1a2b3a4bFact : Bound := (p1a2b3a4bMask,p1a2b3a4bStock,4,p1a2b3a4bGoal)
def p1a2b3a4bWitnesses := unpackWitnesses p1a2b3a4bStock [27188, 289301, 567829]
def p1a2b3a4bCuts : List Bound := []
def p1a2b3a4bLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p1a2b3a4bData : Forest := fun i => decodeNode 1 4 0xe i
def p1a2b3a4bStates := dagTrace p1a2b3a4bMask p1a2b3a4bStock 3 p1a2b3a4bData
def p1a2b3a4bMoveCert : List (DagMoveRecord 256) := []
def p1a2b3a4bMoves := dagMoves p1a2b3a4bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2b3a4bAutos : DagMovesOK p1a2b3a4bMask p1a2b3a4bGoal 256 p1a2b3a4bMoves := dagMovesOfCheck (by decide +kernel)
def p1a2b3a4bSample : DagSample := (0x2a1d02a551a0d468742a1542a35,6)
def p1a2b3a4bTags := dagTraceTags p1a2b3a4bMask 6 (dagTagBases p1a2b3a4bStock 0x36b5b 0x22311 6) 3 p1a2b3a4bData
def p1a2b3a4bCheck := dagCheckNode p1a2b3a4bMask p1a2b3a4bGoal none (dagKnownCloses p1a2b3a4bGoal p1a2b3a4bCuts) 1 p1a2b3a4bStates p1a2b3a4bMoves p1a2b3a4bLinks p1a2b3a4bSample p1a2b3a4bTags
def p1a2b3a4bRootAt (token : Nat) : Bool :=
  let s := rootState p1a2b3a4bStock 3 token
  !dagAllowedRoot p1a2b3a4bWitnesses s.2.1 || dagLocal p1a2b3a4bMask p1a2b3a4bGoal none (dagKnownCloses p1a2b3a4bGoal p1a2b3a4bCuts) s ||
  dagRef 1 p1a2b3a4bStates p1a2b3a4bMoves p1a2b3a4bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2b3a4bRootAll_0 : treeBlock 0 8 p1a2b3a4bRootAt = true := by decide +kernel
theorem p1a2b3a4bRootAll : treeBlock 0 8 p1a2b3a4bRootAt = true := p1a2b3a4bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2b3a4bNodeAll_0 : treeBlock 0 1 p1a2b3a4bCheck = true := by decide +kernel
theorem p1a2b3a4bNodeAll : treeBlock 0 1 p1a2b3a4bCheck = true := p1a2b3a4bNodeAll_0
theorem p1a2b3a4bRoots : dagCheckRoots p1a2b3a4bMask p1a2b3a4bGoal none (dagKnownCloses p1a2b3a4bGoal p1a2b3a4bCuts) p1a2b3a4bWitnesses (dagRef 1 p1a2b3a4bStates p1a2b3a4bMoves p1a2b3a4bLinks 0) p1a2b3a4bStock 3 = true := p1a2b3a4bRootAll
theorem p1a2b3a4bKnown : Known p1a2b3a4bCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2b3a4bLower : Lower p1a2b3a4bMask p1a2b3a4bStock p1a2b3a4bGoal 4 := by
  apply lowerDag _ _ _ _ p1a2b3a4bAutos _ _ _ p1a2b3a4bKnown _ p1a2b3a4bRoots p1a2b3a4bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p1a2b3aMask : Word := 0x300030003000300030003000300030
abbrev p1a2b3aGoal : Word := targetWord &&& p1a2b3aMask
def p1a2b3aStock := projectDAGStock p1a2b3aMask sBase [0, 4, 5, 6]
def p1a2b3aFact : Bound := (p1a2b3aMask,p1a2b3aStock,5,p1a2b3aGoal)
def p1a2b3aWitnesses := unpackWitnesses p1a2b3aStock [27188, 289317, 551445, 821765]
def p1a2b3aCuts : List Bound := [p1a2b3a4bFact]
def p1a2b3aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p1a2b3aData : Forest := fun _ => (0,0)
def p1a2b3aStates := dagTrace p1a2b3aMask p1a2b3aStock 4 p1a2b3aData
def p1a2b3aMoveCert : List (DagMoveRecord 256) := []
def p1a2b3aMoves := dagMoves p1a2b3aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2b3aAutos : DagMovesOK p1a2b3aMask p1a2b3aGoal 256 p1a2b3aMoves := dagMovesOfCheck (by decide +kernel)
def p1a2b3aSample : DagSample := (0,0)
def p1a2b3aTags : Nat → List DagSignals := fun _ => []
def p1a2b3aCheck := dagCheckNode p1a2b3aMask p1a2b3aGoal none (dagKnownCloses p1a2b3aGoal p1a2b3aCuts) 0 p1a2b3aStates p1a2b3aMoves p1a2b3aLinks p1a2b3aSample p1a2b3aTags
def p1a2b3aRootAt (token : Nat) : Bool :=
  let s := rootState p1a2b3aStock 4 token
  !dagAllowedRoot p1a2b3aWitnesses s.2.1 || dagLocal p1a2b3aMask p1a2b3aGoal none (dagKnownCloses p1a2b3aGoal p1a2b3aCuts) s ||
  dagRef 0 p1a2b3aStates p1a2b3aMoves p1a2b3aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2b3aRootAll_0 : treeBlock 0 16 p1a2b3aRootAt = true := by decide +kernel
theorem p1a2b3aRootAll : treeBlock 0 16 p1a2b3aRootAt = true := p1a2b3aRootAll_0
theorem p1a2b3aNodeAll : treeBlock 0 0 p1a2b3aCheck = true := rfl
theorem p1a2b3aRoots : dagCheckRoots p1a2b3aMask p1a2b3aGoal none (dagKnownCloses p1a2b3aGoal p1a2b3aCuts) p1a2b3aWitnesses (dagRef 0 p1a2b3aStates p1a2b3aMoves p1a2b3aLinks 0) p1a2b3aStock 4 = true := p1a2b3aRootAll
theorem p1a2b3aKnown : Known p1a2b3aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p1a2b3a4bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2b3aLower : Lower p1a2b3aMask p1a2b3aStock p1a2b3aGoal 5 := by
  apply lowerDag _ _ _ _ p1a2b3aAutos _ _ _ p1a2b3aKnown _ p1a2b3aRoots p1a2b3aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p1a2b3aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p1a2b4bMask : Word := 0x30300000303000003030000030300000
abbrev p1a2b4bGoal : Word := targetWord &&& p1a2b4bMask
def p1a2b4bStock := projectDAGStock p1a2b4bMask sBase [0, 3, 5, 6]
def p1a2b4bFact : Bound := (p1a2b4bMask,p1a2b4bStock,5,p1a2b4bGoal)
def p1a2b4bWitnesses := unpackWitnesses p1a2b4bStock [27188, 292916, 551445, 829973]
def p1a2b4bCuts : List Bound := [p0a1a2b4bFact]
def p1a2b4bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p1a2b4bData : Forest := fun _ => (0,0)
def p1a2b4bStates := dagTrace p1a2b4bMask p1a2b4bStock 4 p1a2b4bData
def p1a2b4bMoveCert : List (DagMoveRecord 256) := []
def p1a2b4bMoves := dagMoves p1a2b4bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2b4bAutos : DagMovesOK p1a2b4bMask p1a2b4bGoal 256 p1a2b4bMoves := dagMovesOfCheck (by decide +kernel)
def p1a2b4bSample : DagSample := (0,0)
def p1a2b4bTags : Nat → List DagSignals := fun _ => []
def p1a2b4bCheck := dagCheckNode p1a2b4bMask p1a2b4bGoal none (dagKnownCloses p1a2b4bGoal p1a2b4bCuts) 0 p1a2b4bStates p1a2b4bMoves p1a2b4bLinks p1a2b4bSample p1a2b4bTags
def p1a2b4bRootAt (token : Nat) : Bool :=
  let s := rootState p1a2b4bStock 4 token
  !dagAllowedRoot p1a2b4bWitnesses s.2.1 || dagLocal p1a2b4bMask p1a2b4bGoal none (dagKnownCloses p1a2b4bGoal p1a2b4bCuts) s ||
  dagRef 0 p1a2b4bStates p1a2b4bMoves p1a2b4bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2b4bRootAll_0 : treeBlock 0 16 p1a2b4bRootAt = true := by decide +kernel
theorem p1a2b4bRootAll : treeBlock 0 16 p1a2b4bRootAt = true := p1a2b4bRootAll_0
theorem p1a2b4bNodeAll : treeBlock 0 0 p1a2b4bCheck = true := rfl
theorem p1a2b4bRoots : dagCheckRoots p1a2b4bMask p1a2b4bGoal none (dagKnownCloses p1a2b4bGoal p1a2b4bCuts) p1a2b4bWitnesses (dagRef 0 p1a2b4bStates p1a2b4bMoves p1a2b4bLinks 0) p1a2b4bStock 4 = true := p1a2b4bRootAll
theorem p1a2b4bKnown : Known p1a2b4bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a2b4bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2b4bLower : Lower p1a2b4bMask p1a2b4bStock p1a2b4bGoal 5 := by
  apply lowerDag _ _ _ _ p1a2b4bAutos _ _ _ p1a2b4bKnown _ p1a2b4bRoots p1a2b4bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p1a2b4bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p1a2b3a5bMask : Word := 0x300030000000000030003000000000
abbrev p1a2b3a5bGoal : Word := targetWord &&& p1a2b3a5bMask
def p1a2b3a5bStock := projectDAGStock p1a2b3a5bMask sBase [0, 4, 6]
def p1a2b3a5bFact : Bound := (p1a2b3a5bMask,p1a2b3a5bStock,4,p1a2b3a5bGoal)
def p1a2b3a5bWitnesses := unpackWitnesses p1a2b3a5bStock [27188, 289317, 576037]
def p1a2b3a5bCuts : List Bound := []
def p1a2b3a5bLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p1a2b3a5bData : Forest := fun i => decodeNode 1 4 0xe i
def p1a2b3a5bStates := dagTrace p1a2b3a5bMask p1a2b3a5bStock 3 p1a2b3a5bData
def p1a2b3a5bMoveCert : List (DagMoveRecord 256) := []
def p1a2b3a5bMoves := dagMoves p1a2b3a5bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2b3a5bAutos : DagMovesOK p1a2b3a5bMask p1a2b3a5bGoal 256 p1a2b3a5bMoves := dagMovesOfCheck (by decide +kernel)
def p1a2b3a5bSample : DagSample := (0x321d04a651a0d46874321944a35,6)
def p1a2b3a5bTags := dagTraceTags p1a2b3a5bMask 6 (dagTagBases p1a2b3a5bStock 0x36b5b 0x22311 6) 3 p1a2b3a5bData
def p1a2b3a5bCheck := dagCheckNode p1a2b3a5bMask p1a2b3a5bGoal none (dagKnownCloses p1a2b3a5bGoal p1a2b3a5bCuts) 1 p1a2b3a5bStates p1a2b3a5bMoves p1a2b3a5bLinks p1a2b3a5bSample p1a2b3a5bTags
def p1a2b3a5bRootAt (token : Nat) : Bool :=
  let s := rootState p1a2b3a5bStock 3 token
  !dagAllowedRoot p1a2b3a5bWitnesses s.2.1 || dagLocal p1a2b3a5bMask p1a2b3a5bGoal none (dagKnownCloses p1a2b3a5bGoal p1a2b3a5bCuts) s ||
  dagRef 1 p1a2b3a5bStates p1a2b3a5bMoves p1a2b3a5bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2b3a5bRootAll_0 : treeBlock 0 8 p1a2b3a5bRootAt = true := by decide +kernel
theorem p1a2b3a5bRootAll : treeBlock 0 8 p1a2b3a5bRootAt = true := p1a2b3a5bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2b3a5bNodeAll_0 : treeBlock 0 1 p1a2b3a5bCheck = true := by decide +kernel
theorem p1a2b3a5bNodeAll : treeBlock 0 1 p1a2b3a5bCheck = true := p1a2b3a5bNodeAll_0
theorem p1a2b3a5bRoots : dagCheckRoots p1a2b3a5bMask p1a2b3a5bGoal none (dagKnownCloses p1a2b3a5bGoal p1a2b3a5bCuts) p1a2b3a5bWitnesses (dagRef 1 p1a2b3a5bStates p1a2b3a5bMoves p1a2b3a5bLinks 0) p1a2b3a5bStock 3 = true := p1a2b3a5bRootAll
theorem p1a2b3a5bKnown : Known p1a2b3a5bCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2b3a5bLower : Lower p1a2b3a5bMask p1a2b3a5bStock p1a2b3a5bGoal 4 := by
  apply lowerDag _ _ _ _ p1a2b3a5bAutos _ _ _ p1a2b3a5bKnown _ p1a2b3a5bRoots p1a2b3a5bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p1a2b5bMask : Word := 0x30303030000000003030303000000000
abbrev p1a2b5bGoal : Word := targetWord &&& p1a2b5bMask
def p1a2b5bStock := projectDAGStock p1a2b5bMask sBase [0, 3, 4, 6]
def p1a2b5bFact : Bound := (p1a2b5bMask,p1a2b5bStock,5,p1a2b5bGoal)
def p1a2b5bWitnesses := unpackWitnesses p1a2b5bStock [27188, 292916, 551461, 838181]
def p1a2b5bCuts : List Bound := [p1a2b3a5bFact]
def p1a2b5bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p1a2b5bData : Forest := fun _ => (0,0)
def p1a2b5bStates := dagTrace p1a2b5bMask p1a2b5bStock 4 p1a2b5bData
def p1a2b5bMoveCert : List (DagMoveRecord 256) := []
def p1a2b5bMoves := dagMoves p1a2b5bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2b5bAutos : DagMovesOK p1a2b5bMask p1a2b5bGoal 256 p1a2b5bMoves := dagMovesOfCheck (by decide +kernel)
def p1a2b5bSample : DagSample := (0,0)
def p1a2b5bTags : Nat → List DagSignals := fun _ => []
def p1a2b5bCheck := dagCheckNode p1a2b5bMask p1a2b5bGoal none (dagKnownCloses p1a2b5bGoal p1a2b5bCuts) 0 p1a2b5bStates p1a2b5bMoves p1a2b5bLinks p1a2b5bSample p1a2b5bTags
def p1a2b5bRootAt (token : Nat) : Bool :=
  let s := rootState p1a2b5bStock 4 token
  !dagAllowedRoot p1a2b5bWitnesses s.2.1 || dagLocal p1a2b5bMask p1a2b5bGoal none (dagKnownCloses p1a2b5bGoal p1a2b5bCuts) s ||
  dagRef 0 p1a2b5bStates p1a2b5bMoves p1a2b5bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2b5bRootAll_0 : treeBlock 0 16 p1a2b5bRootAt = true := by decide +kernel
theorem p1a2b5bRootAll : treeBlock 0 16 p1a2b5bRootAt = true := p1a2b5bRootAll_0
theorem p1a2b5bNodeAll : treeBlock 0 0 p1a2b5bCheck = true := rfl
theorem p1a2b5bRoots : dagCheckRoots p1a2b5bMask p1a2b5bGoal none (dagKnownCloses p1a2b5bGoal p1a2b5bCuts) p1a2b5bWitnesses (dagRef 0 p1a2b5bStates p1a2b5bMoves p1a2b5bLinks 0) p1a2b5bStock 4 = true := p1a2b5bRootAll
theorem p1a2b5bKnown : Known p1a2b5bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p1a2b3a5bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2b5bLower : Lower p1a2b5bMask p1a2b5bStock p1a2b5bGoal 5 := by
  apply lowerDag _ _ _ _ p1a2b5bAutos _ _ _ p1a2b5bKnown _ p1a2b5bRoots p1a2b5bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p1a2b5bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p1a2bMask : Word := 0x30303030303030303030303030303030
abbrev p1a2bGoal : Word := targetWord &&& p1a2bMask
def p1a2bStock := projectDAGStock p1a2bMask sBase [0, 3, 4, 5, 6]
def p1a2bFact : Bound := (p1a2bMask,p1a2bStock,7,p1a2bGoal)
def p1a2bWitnesses := unpackWitnesses p1a2bStock [27188, 292916, 551461, 813589, 1083909]
def p1a2bCuts : List Bound := [p0a1a2bFact, p1a2b3aFact, p1a2b4bFact, p1a2b5bFact]
def p1a2bLinks : DagLinks := dagLookupLinks 0xcc61 0x2c3970e001f 4 2 12 2 0 3
def p1a2bData : Forest := fun i => decodeNode 1 13 0x61cf0e203e i
def p1a2bStates := dagTrace p1a2bMask p1a2bStock 6 p1a2bData
def p1a2bMoveCert : List (DagMoveRecord 256) := []
def p1a2bMoves := dagMoves p1a2bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2bAutos : DagMovesOK p1a2bMask p1a2bGoal 256 p1a2bMoves := dagMovesOfCheck (by decide +kernel)
def p1a2bSample : DagSample := (0x4a652a170385c0e8f4984d1a0f04a352a1d0985c1a0d40a45,11)
def p1a2bTags := dagTraceTags p1a2bMask 11 (dagTagBases p1a2bStock 0x74d974ef9f24d3 0x24c864ea8e2491 11) 6 p1a2bData
def p1a2bCheck := dagCheckNode p1a2bMask p1a2bGoal none (dagKnownCloses p1a2bGoal p1a2bCuts) 3 p1a2bStates p1a2bMoves p1a2bLinks p1a2bSample p1a2bTags
def p1a2bRootAt (token : Nat) : Bool :=
  let s := rootState p1a2bStock 6 token
  !dagAllowedRoot p1a2bWitnesses s.2.1 || dagLocal p1a2bMask p1a2bGoal none (dagKnownCloses p1a2bGoal p1a2bCuts) s ||
  dagRef 3 p1a2bStates p1a2bMoves p1a2bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2bRootAll_0 : treeBlock 0 32 p1a2bRootAt = true := by decide +kernel
theorem p1a2bRootAll : treeBlock 0 32 p1a2bRootAt = true := p1a2bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2bNodeAll_0 : treeBlock 0 3 p1a2bCheck = true := by decide +kernel
theorem p1a2bNodeAll : treeBlock 0 3 p1a2bCheck = true := p1a2bNodeAll_0
theorem p1a2bRoots : dagCheckRoots p1a2bMask p1a2bGoal none (dagKnownCloses p1a2bGoal p1a2bCuts) p1a2bWitnesses (dagRef 3 p1a2bStates p1a2bMoves p1a2bLinks 0) p1a2bStock 6 = true := p1a2bRootAll
theorem p1a2bKnown : Known p1a2bCuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p1a2b5bLower) p1a2b4bLower) p1a2b3aLower) p0a1a2bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2bLower : Lower p1a2bMask p1a2bStock p1a2bGoal 7 := by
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
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

def p0a1a4bMask : Word := 0x11110000111100001111000011110000
abbrev p0a1a4bGoal : Word := targetWord &&& p0a1a4bMask
def p0a1a4bStock := projectDAGStock p0a1a4bMask sBase [2, 3, 5, 6]
def p0a1a4bFact : Bound := (p0a1a4bMask,p0a1a4bStock,5,p0a1a4bGoal)
def p0a1a4bWitnesses := unpackWitnesses p0a1a4bStock [47192, 290864, 552984, 833564]
def p0a1a4bCuts : List Bound := [p0a1a2b4bFact]
def p0a1a4bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a1a4bData : Forest := fun _ => (0,0)
def p0a1a4bStates := dagTrace p0a1a4bMask p0a1a4bStock 4 p0a1a4bData
def p0a1a4bMoveCert : List (DagMoveRecord 256) := []
def p0a1a4bMoves := dagMoves p0a1a4bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a4bAutos : DagMovesOK p0a1a4bMask p0a1a4bGoal 256 p0a1a4bMoves := dagMovesOfCheck (by decide +kernel)
def p0a1a4bSample : DagSample := (0,0)
def p0a1a4bTags : Nat → List DagSignals := fun _ => []
def p0a1a4bCheck := dagCheckNode p0a1a4bMask p0a1a4bGoal none (dagKnownCloses p0a1a4bGoal p0a1a4bCuts) 0 p0a1a4bStates p0a1a4bMoves p0a1a4bLinks p0a1a4bSample p0a1a4bTags
def p0a1a4bRootAt (token : Nat) : Bool :=
  let s := rootState p0a1a4bStock 4 token
  !dagAllowedRoot p0a1a4bWitnesses s.2.1 || dagLocal p0a1a4bMask p0a1a4bGoal none (dagKnownCloses p0a1a4bGoal p0a1a4bCuts) s ||
  dagRef 0 p0a1a4bStates p0a1a4bMoves p0a1a4bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a4bRootAll_0 : treeBlock 0 16 p0a1a4bRootAt = true := by decide +kernel
theorem p0a1a4bRootAll : treeBlock 0 16 p0a1a4bRootAt = true := p0a1a4bRootAll_0
theorem p0a1a4bNodeAll : treeBlock 0 0 p0a1a4bCheck = true := rfl
theorem p0a1a4bRoots : dagCheckRoots p0a1a4bMask p0a1a4bGoal none (dagKnownCloses p0a1a4bGoal p0a1a4bCuts) p0a1a4bWitnesses (dagRef 0 p0a1a4bStates p0a1a4bMoves p0a1a4bLinks 0) p0a1a4bStock 4 = true := p0a1a4bRootAll
theorem p0a1a4bKnown : Known p0a1a4bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a2b4bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1a4bLower : Lower p0a1a4bMask p0a1a4bStock p0a1a4bGoal 5 := by
  apply lowerDag _ _ _ _ p0a1a4bAutos _ _ _ p0a1a4bKnown _ p0a1a4bRoots p0a1a4bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a1a4bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0b1a3a4bMask : Word := 0x220000002200000022000000220000
abbrev p0b1a3a4bGoal : Word := targetWord &&& p0b1a3a4bMask
def p0b1a3a4bStock := projectDAGStock p0b1a3a4bMask sBase [2, 5, 6]
def p0b1a3a4bFact : Bound := (p0b1a3a4bMask,p0b1a3a4bStock,4,p0b1a3a4bGoal)
def p0b1a3a4bWitnesses := unpackWitnesses p0b1a3a4bStock [27185, 289301, 567829]
def p0b1a3a4bCuts : List Bound := []
def p0b1a3a4bLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p0b1a3a4bData : Forest := fun i => decodeNode 1 4 0xe i
def p0b1a3a4bStates := dagTrace p0b1a3a4bMask p0b1a3a4bStock 3 p0b1a3a4bData
def p0b1a3a4bMoveCert : List (DagMoveRecord 256) := []
def p0b1a3a4bMoves := dagMoves p0b1a3a4bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a3a4bAutos : DagMovesOK p0b1a3a4bMask p0b1a3a4bGoal 256 p0b1a3a4bMoves := dagMovesOfCheck (by decide +kernel)
def p0b1a3a4bSample : DagSample := (0x289c42a55188d46271289542a35,6)
def p0b1a3a4bTags := dagTraceTags p0b1a3a4bMask 6 (dagTagBases p0b1a3a4bStock 0x36b5b 0x22311 6) 3 p0b1a3a4bData
def p0b1a3a4bCheck := dagCheckNode p0b1a3a4bMask p0b1a3a4bGoal none (dagKnownCloses p0b1a3a4bGoal p0b1a3a4bCuts) 1 p0b1a3a4bStates p0b1a3a4bMoves p0b1a3a4bLinks p0b1a3a4bSample p0b1a3a4bTags
def p0b1a3a4bRootAt (token : Nat) : Bool :=
  let s := rootState p0b1a3a4bStock 3 token
  !dagAllowedRoot p0b1a3a4bWitnesses s.2.1 || dagLocal p0b1a3a4bMask p0b1a3a4bGoal none (dagKnownCloses p0b1a3a4bGoal p0b1a3a4bCuts) s ||
  dagRef 1 p0b1a3a4bStates p0b1a3a4bMoves p0b1a3a4bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a3a4bRootAll_0 : treeBlock 0 8 p0b1a3a4bRootAt = true := by decide +kernel
theorem p0b1a3a4bRootAll : treeBlock 0 8 p0b1a3a4bRootAt = true := p0b1a3a4bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a3a4bNodeAll_0 : treeBlock 0 1 p0b1a3a4bCheck = true := by decide +kernel
theorem p0b1a3a4bNodeAll : treeBlock 0 1 p0b1a3a4bCheck = true := p0b1a3a4bNodeAll_0
theorem p0b1a3a4bRoots : dagCheckRoots p0b1a3a4bMask p0b1a3a4bGoal none (dagKnownCloses p0b1a3a4bGoal p0b1a3a4bCuts) p0b1a3a4bWitnesses (dagRef 1 p0b1a3a4bStates p0b1a3a4bMoves p0b1a3a4bLinks 0) p0b1a3a4bStock 3 = true := p0b1a3a4bRootAll
theorem p0b1a3a4bKnown : Known p0b1a3a4bCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a3a4bLower : Lower p0b1a3a4bMask p0b1a3a4bStock p0b1a3a4bGoal 4 := by
  apply lowerDag _ _ _ _ p0b1a3a4bAutos _ _ _ p0b1a3a4bKnown _ p0b1a3a4bRoots p0b1a3a4bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p1a3a4bMask : Word := 0x330000003300000033000000330000
abbrev p1a3a4bGoal : Word := targetWord &&& p1a3a4bMask
def p1a3a4bStock := projectDAGStock p1a3a4bMask sBase [0, 2, 5, 6]
def p1a3a4bFact : Bound := (p1a3a4bMask,p1a3a4bStock,5,p1a3a4bGoal)
def p1a3a4bWitnesses := unpackWitnesses p1a3a4bStock [27188, 289329, 551445, 829973]
def p1a3a4bCuts : List Bound := [p0b1a3a4bFact]
def p1a3a4bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p1a3a4bData : Forest := fun _ => (0,0)
def p1a3a4bStates := dagTrace p1a3a4bMask p1a3a4bStock 4 p1a3a4bData
def p1a3a4bMoveCert : List (DagMoveRecord 256) := []
def p1a3a4bMoves := dagMoves p1a3a4bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a3a4bAutos : DagMovesOK p1a3a4bMask p1a3a4bGoal 256 p1a3a4bMoves := dagMovesOfCheck (by decide +kernel)
def p1a3a4bSample : DagSample := (0,0)
def p1a3a4bTags : Nat → List DagSignals := fun _ => []
def p1a3a4bCheck := dagCheckNode p1a3a4bMask p1a3a4bGoal none (dagKnownCloses p1a3a4bGoal p1a3a4bCuts) 0 p1a3a4bStates p1a3a4bMoves p1a3a4bLinks p1a3a4bSample p1a3a4bTags
def p1a3a4bRootAt (token : Nat) : Bool :=
  let s := rootState p1a3a4bStock 4 token
  !dagAllowedRoot p1a3a4bWitnesses s.2.1 || dagLocal p1a3a4bMask p1a3a4bGoal none (dagKnownCloses p1a3a4bGoal p1a3a4bCuts) s ||
  dagRef 0 p1a3a4bStates p1a3a4bMoves p1a3a4bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a3a4bRootAll_0 : treeBlock 0 16 p1a3a4bRootAt = true := by decide +kernel
theorem p1a3a4bRootAll : treeBlock 0 16 p1a3a4bRootAt = true := p1a3a4bRootAll_0
theorem p1a3a4bNodeAll : treeBlock 0 0 p1a3a4bCheck = true := rfl
theorem p1a3a4bRoots : dagCheckRoots p1a3a4bMask p1a3a4bGoal none (dagKnownCloses p1a3a4bGoal p1a3a4bCuts) p1a3a4bWitnesses (dagRef 0 p1a3a4bStates p1a3a4bMoves p1a3a4bLinks 0) p1a3a4bStock 4 = true := p1a3a4bRootAll
theorem p1a3a4bKnown : Known p1a3a4bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1a3a4bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a3a4bLower : Lower p1a3a4bMask p1a3a4bStock p1a3a4bGoal 5 := by
  apply lowerDag _ _ _ _ p1a3a4bAutos _ _ _ p1a3a4bKnown _ p1a3a4bRoots p1a3a4bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p1a3a4bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0b1a4bMask : Word := 0x22220000222200002222000022220000
abbrev p0b1a4bGoal : Word := targetWord &&& p0b1a4bMask
def p0b1a4bStock := projectDAGStock p0b1a4bMask sBase [2, 3, 5, 6]
def p0b1a4bFact : Bound := (p0b1a4bMask,p0b1a4bStock,5,p0b1a4bGoal)
def p0b1a4bWitnesses := unpackWitnesses p0b1a4bStock [27185, 291377, 551445, 829973]
def p0b1a4bCuts : List Bound := [p0b1a3a4bFact]
def p0b1a4bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0b1a4bData : Forest := fun _ => (0,0)
def p0b1a4bStates := dagTrace p0b1a4bMask p0b1a4bStock 4 p0b1a4bData
def p0b1a4bMoveCert : List (DagMoveRecord 256) := []
def p0b1a4bMoves := dagMoves p0b1a4bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a4bAutos : DagMovesOK p0b1a4bMask p0b1a4bGoal 256 p0b1a4bMoves := dagMovesOfCheck (by decide +kernel)
def p0b1a4bSample : DagSample := (0,0)
def p0b1a4bTags : Nat → List DagSignals := fun _ => []
def p0b1a4bCheck := dagCheckNode p0b1a4bMask p0b1a4bGoal none (dagKnownCloses p0b1a4bGoal p0b1a4bCuts) 0 p0b1a4bStates p0b1a4bMoves p0b1a4bLinks p0b1a4bSample p0b1a4bTags
def p0b1a4bRootAt (token : Nat) : Bool :=
  let s := rootState p0b1a4bStock 4 token
  !dagAllowedRoot p0b1a4bWitnesses s.2.1 || dagLocal p0b1a4bMask p0b1a4bGoal none (dagKnownCloses p0b1a4bGoal p0b1a4bCuts) s ||
  dagRef 0 p0b1a4bStates p0b1a4bMoves p0b1a4bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a4bRootAll_0 : treeBlock 0 16 p0b1a4bRootAt = true := by decide +kernel
theorem p0b1a4bRootAll : treeBlock 0 16 p0b1a4bRootAt = true := p0b1a4bRootAll_0
theorem p0b1a4bNodeAll : treeBlock 0 0 p0b1a4bCheck = true := rfl
theorem p0b1a4bRoots : dagCheckRoots p0b1a4bMask p0b1a4bGoal none (dagKnownCloses p0b1a4bGoal p0b1a4bCuts) p0b1a4bWitnesses (dagRef 0 p0b1a4bStates p0b1a4bMoves p0b1a4bLinks 0) p0b1a4bStock 4 = true := p0b1a4bRootAll
theorem p0b1a4bKnown : Known p0b1a4bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1a3a4bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a4bLower : Lower p0b1a4bMask p0b1a4bStock p0b1a4bGoal 5 := by
  apply lowerDag _ _ _ _ p0b1a4bAutos _ _ _ p0b1a4bKnown _ p0b1a4bRoots p0b1a4bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0b1a4bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p1a4bMask : Word := 0x33330000333300003333000033330000
abbrev p1a4bGoal : Word := targetWord &&& p1a4bMask
def p1a4bStock := projectDAGStock p1a4bMask sBase [0, 2, 3, 5, 6]
def p1a4bFact : Bound := (p1a4bMask,p1a4bStock,7,p1a4bGoal)
def p1a4bWitnesses := unpackWitnesses p1a4bStock [27188, 289329, 553008, 813589, 1092117]
def p1a4bCuts : List Bound := [p0a1a4bFact, p1a2b4bFact, p1a3a4bFact, p0b1a4bFact]
def p1a4bLinks : DagLinks := dagLookupLinks 0x244891220b970e0701 0x833c76286c395c3849373933292d192c001f 7 3 12 4 0 4
def p1a4bData : Forest := fun i => decodeNode 3 15 0x19e5628987270e0c9b9933325a64b080f8 i
def p1a4bStates := dagTrace p1a4bMask p1a4bStock 6 p1a4bData
def p1a4bMoveCert : List (DagMoveRecord 256) := []
def p1a4bMoves := dagMoves p1a4bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a4bAutos : DagMovesOK p1a4bMask p1a4bGoal 256 p1a4bMoves := dagMovesOfCheck (by decide +kernel)
def p1a4bSample : DagSample := (0xa8d4b038289c43a5d2a1546835188e4b05c188d4a85c181c03038,12)
def p1a4bTags := dagTraceTags p1a4bMask 12 (dagTagBases p1a4bStock 0x396e6b5359dcbe8 0x69406a5119c4b28 12) 6 p1a4bData
def p1a4bCheck := dagCheckNode p1a4bMask p1a4bGoal none (dagKnownCloses p1a4bGoal p1a4bCuts) 9 p1a4bStates p1a4bMoves p1a4bLinks p1a4bSample p1a4bTags
def p1a4bRootAt (token : Nat) : Bool :=
  let s := rootState p1a4bStock 6 token
  !dagAllowedRoot p1a4bWitnesses s.2.1 || dagLocal p1a4bMask p1a4bGoal none (dagKnownCloses p1a4bGoal p1a4bCuts) s ||
  dagRef 9 p1a4bStates p1a4bMoves p1a4bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a4bRootAll_0 : treeBlock 0 32 p1a4bRootAt = true := by decide +kernel
theorem p1a4bRootAll : treeBlock 0 32 p1a4bRootAt = true := p1a4bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a4bNodeAll_0 : treeBlock 0 9 p1a4bCheck = true := by decide +kernel
theorem p1a4bNodeAll : treeBlock 0 9 p1a4bCheck = true := p1a4bNodeAll_0
theorem p1a4bRoots : dagCheckRoots p1a4bMask p1a4bGoal none (dagKnownCloses p1a4bGoal p1a4bCuts) p1a4bWitnesses (dagRef 9 p1a4bStates p1a4bMoves p1a4bLinks 0) p1a4bStock 6 = true := p1a4bRootAll
theorem p1a4bKnown : Known p1a4bCuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1a4bLower) p1a3a4bLower) p1a2b4bLower) p0a1a4bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a4bLower : Lower p1a4bMask p1a4bStock p1a4bGoal 7 := by
  apply lowerDag _ _ _ _ p1a4bAutos _ _ _ p1a4bKnown _ p1a4bRoots p1a4bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p1a4bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

def p0a1aMask : Word := 0x11111111111111111111111111111111
abbrev p0a1aGoal : Word := targetWord &&& p0a1aMask
def p0a1aStock := projectDAGStock p0a1aMask sBase [2, 3, 4, 5, 6]
def p0a1aFact : Bound := (p0a1aMask,p0a1aStock,6,p0a1aGoal)
def p0a1aWitnesses := unpackWitnesses p0a1aStock [47192, 290864, 553000, 815128, 1095708]
def p0a1aCuts : List Bound := [p0a1a2bFact]
def p0a1aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a1aData : Forest := fun _ => (0,0)
def p0a1aStates := dagTrace p0a1aMask p0a1aStock 5 p0a1aData
def p0a1aMoveCert : List (DagMoveRecord 256) := []
def p0a1aMoves := dagMoves p0a1aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1aAutos : DagMovesOK p0a1aMask p0a1aGoal 256 p0a1aMoves := dagMovesOfCheck (by decide +kernel)
def p0a1aSample : DagSample := (0,0)
def p0a1aTags : Nat → List DagSignals := fun _ => []
def p0a1aCheck := dagCheckNode p0a1aMask p0a1aGoal none (dagKnownCloses p0a1aGoal p0a1aCuts) 0 p0a1aStates p0a1aMoves p0a1aLinks p0a1aSample p0a1aTags
def p0a1aRootAt (token : Nat) : Bool :=
  let s := rootState p0a1aStock 5 token
  !dagAllowedRoot p0a1aWitnesses s.2.1 || dagLocal p0a1aMask p0a1aGoal none (dagKnownCloses p0a1aGoal p0a1aCuts) s ||
  dagRef 0 p0a1aStates p0a1aMoves p0a1aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1aRootAll_0 : treeBlock 0 32 p0a1aRootAt = true := by decide +kernel
theorem p0a1aRootAll : treeBlock 0 32 p0a1aRootAt = true := p0a1aRootAll_0
theorem p0a1aNodeAll : treeBlock 0 0 p0a1aCheck = true := rfl
theorem p0a1aRoots : dagCheckRoots p0a1aMask p0a1aGoal none (dagKnownCloses p0a1aGoal p0a1aCuts) p0a1aWitnesses (dagRef 0 p0a1aStates p0a1aMoves p0a1aLinks 0) p0a1aStock 5 = true := p0a1aRootAll
theorem p0a1aKnown : Known p0a1aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a2bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1aLower : Lower p0a1aMask p0a1aStock p0a1aGoal 6 := by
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

def p0b1a3aMask : Word := 0x220022002200220022002200220022
abbrev p0b1a3aGoal : Word := targetWord &&& p0b1a3aMask
def p0b1a3aStock := projectDAGStock p0b1a3aMask sBase [2, 4, 5, 6]
def p0b1a3aFact : Bound := (p0b1a3aMask,p0b1a3aStock,5,p0b1a3aGoal)
def p0b1a3aWitnesses := unpackWitnesses p0b1a3aStock [27185, 289317, 551445, 821765]
def p0b1a3aCuts : List Bound := [p0b1a3a4bFact]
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
theorem p0b1a3aKnown : Known p0b1a3aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1a3a4bLower)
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

def p0b1aMask : Word := 0x22222222222222222222222222222222
abbrev p0b1aGoal : Word := targetWord &&& p0b1aMask
def p0b1aStock := projectDAGStock p0b1aMask sBase [2, 3, 4, 5, 6]
def p0b1aFact : Bound := (p0b1aMask,p0b1aStock,6,p0b1aGoal)
def p0b1aWitnesses := unpackWitnesses p0b1aStock [27185, 291377, 551461, 813589, 1083909]
def p0b1aCuts : List Bound := [p0b1a3aFact]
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
theorem p0b1aKnown : Known p0b1aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1a3aLower)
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

def p1a3aMask : Word := 0x330033003300330033003300330033
abbrev p1a3aGoal : Word := targetWord &&& p1a3aMask
def p1a3aStock := projectDAGStock p1a3aMask sBase [0, 2, 4, 5, 6]
def p1a3aFact : Bound := (p1a3aMask,p1a3aStock,6,p1a3aGoal)
def p1a3aWitnesses := unpackWitnesses p1a3aStock [27188, 289329, 551461, 813589, 1083909]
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

def p0b1a3a5bMask : Word := 0x220022000000000022002200000000
abbrev p0b1a3a5bGoal : Word := targetWord &&& p0b1a3a5bMask
def p0b1a3a5bStock := projectDAGStock p0b1a3a5bMask sBase [2, 4, 6]
def p0b1a3a5bFact : Bound := (p0b1a3a5bMask,p0b1a3a5bStock,4,p0b1a3a5bGoal)
def p0b1a3a5bWitnesses := unpackWitnesses p0b1a3a5bStock [27185, 289317, 576037]
def p0b1a3a5bCuts : List Bound := []
def p0b1a3a5bLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p0b1a3a5bData : Forest := fun i => decodeNode 1 4 0xe i
def p0b1a3a5bStates := dagTrace p0b1a3a5bMask p0b1a3a5bStock 3 p0b1a3a5bData
def p0b1a3a5bMoveCert : List (DagMoveRecord 256) := []
def p0b1a3a5bMoves := dagMoves p0b1a3a5bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a3a5bAutos : DagMovesOK p0b1a3a5bMask p0b1a3a5bGoal 256 p0b1a3a5bMoves := dagMovesOfCheck (by decide +kernel)
def p0b1a3a5bSample : DagSample := (0x309c44a65188d46271309944a35,6)
def p0b1a3a5bTags := dagTraceTags p0b1a3a5bMask 6 (dagTagBases p0b1a3a5bStock 0x36b5b 0x22311 6) 3 p0b1a3a5bData
def p0b1a3a5bCheck := dagCheckNode p0b1a3a5bMask p0b1a3a5bGoal none (dagKnownCloses p0b1a3a5bGoal p0b1a3a5bCuts) 1 p0b1a3a5bStates p0b1a3a5bMoves p0b1a3a5bLinks p0b1a3a5bSample p0b1a3a5bTags
def p0b1a3a5bRootAt (token : Nat) : Bool :=
  let s := rootState p0b1a3a5bStock 3 token
  !dagAllowedRoot p0b1a3a5bWitnesses s.2.1 || dagLocal p0b1a3a5bMask p0b1a3a5bGoal none (dagKnownCloses p0b1a3a5bGoal p0b1a3a5bCuts) s ||
  dagRef 1 p0b1a3a5bStates p0b1a3a5bMoves p0b1a3a5bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a3a5bRootAll_0 : treeBlock 0 8 p0b1a3a5bRootAt = true := by decide +kernel
theorem p0b1a3a5bRootAll : treeBlock 0 8 p0b1a3a5bRootAt = true := p0b1a3a5bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a3a5bNodeAll_0 : treeBlock 0 1 p0b1a3a5bCheck = true := by decide +kernel
theorem p0b1a3a5bNodeAll : treeBlock 0 1 p0b1a3a5bCheck = true := p0b1a3a5bNodeAll_0
theorem p0b1a3a5bRoots : dagCheckRoots p0b1a3a5bMask p0b1a3a5bGoal none (dagKnownCloses p0b1a3a5bGoal p0b1a3a5bCuts) p0b1a3a5bWitnesses (dagRef 1 p0b1a3a5bStates p0b1a3a5bMoves p0b1a3a5bLinks 0) p0b1a3a5bStock 3 = true := p0b1a3a5bRootAll
theorem p0b1a3a5bKnown : Known p0b1a3a5bCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a3a5bLower : Lower p0b1a3a5bMask p0b1a3a5bStock p0b1a3a5bGoal 4 := by
  apply lowerDag _ _ _ _ p0b1a3a5bAutos _ _ _ p0b1a3a5bKnown _ p0b1a3a5bRoots p0b1a3a5bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0b1a5bMask : Word := 0x22222222000000002222222200000000
abbrev p0b1a5bGoal : Word := targetWord &&& p0b1a5bMask
def p0b1a5bStock := projectDAGStock p0b1a5bMask sBase [2, 3, 4, 6]
def p0b1a5bFact : Bound := (p0b1a5bMask,p0b1a5bStock,5,p0b1a5bGoal)
def p0b1a5bWitnesses := unpackWitnesses p0b1a5bStock [27185, 291377, 551461, 838181]
def p0b1a5bCuts : List Bound := [p0b1a3a5bFact]
def p0b1a5bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0b1a5bData : Forest := fun _ => (0,0)
def p0b1a5bStates := dagTrace p0b1a5bMask p0b1a5bStock 4 p0b1a5bData
def p0b1a5bMoveCert : List (DagMoveRecord 256) := []
def p0b1a5bMoves := dagMoves p0b1a5bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a5bAutos : DagMovesOK p0b1a5bMask p0b1a5bGoal 256 p0b1a5bMoves := dagMovesOfCheck (by decide +kernel)
def p0b1a5bSample : DagSample := (0,0)
def p0b1a5bTags : Nat → List DagSignals := fun _ => []
def p0b1a5bCheck := dagCheckNode p0b1a5bMask p0b1a5bGoal none (dagKnownCloses p0b1a5bGoal p0b1a5bCuts) 0 p0b1a5bStates p0b1a5bMoves p0b1a5bLinks p0b1a5bSample p0b1a5bTags
def p0b1a5bRootAt (token : Nat) : Bool :=
  let s := rootState p0b1a5bStock 4 token
  !dagAllowedRoot p0b1a5bWitnesses s.2.1 || dagLocal p0b1a5bMask p0b1a5bGoal none (dagKnownCloses p0b1a5bGoal p0b1a5bCuts) s ||
  dagRef 0 p0b1a5bStates p0b1a5bMoves p0b1a5bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a5bRootAll_0 : treeBlock 0 16 p0b1a5bRootAt = true := by decide +kernel
theorem p0b1a5bRootAll : treeBlock 0 16 p0b1a5bRootAt = true := p0b1a5bRootAll_0
theorem p0b1a5bNodeAll : treeBlock 0 0 p0b1a5bCheck = true := rfl
theorem p0b1a5bRoots : dagCheckRoots p0b1a5bMask p0b1a5bGoal none (dagKnownCloses p0b1a5bGoal p0b1a5bCuts) p0b1a5bWitnesses (dagRef 0 p0b1a5bStates p0b1a5bMoves p0b1a5bLinks 0) p0b1a5bStock 4 = true := p0b1a5bRootAll
theorem p0b1a5bKnown : Known p0b1a5bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1a3a5bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1a5bLower : Lower p0b1a5bMask p0b1a5bStock p0b1a5bGoal 5 := by
  apply lowerDag _ _ _ _ p0b1a5bAutos _ _ _ p0b1a5bKnown _ p0b1a5bRoots p0b1a5bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0b1a5bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p1a5bMask : Word := 0x33333333000000003333333300000000
abbrev p1a5bGoal : Word := targetWord &&& p1a5bMask
def p1a5bStock := projectDAGStock p1a5bMask sBase [0, 2, 3, 4, 6]
def p1a5bFact : Bound := (p1a5bMask,p1a5bStock,6,p1a5bGoal)
def p1a5bWitnesses := unpackWitnesses p1a5bStock [27188, 289329, 553008, 813605, 1100325]
def p1a5bCuts : List Bound := [p0b1a5bFact]
def p1a5bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p1a5bData : Forest := fun _ => (0,0)
def p1a5bStates := dagTrace p1a5bMask p1a5bStock 5 p1a5bData
def p1a5bMoveCert : List (DagMoveRecord 256) := []
def p1a5bMoves := dagMoves p1a5bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a5bAutos : DagMovesOK p1a5bMask p1a5bGoal 256 p1a5bMoves := dagMovesOfCheck (by decide +kernel)
def p1a5bSample : DagSample := (0,0)
def p1a5bTags : Nat → List DagSignals := fun _ => []
def p1a5bCheck := dagCheckNode p1a5bMask p1a5bGoal none (dagKnownCloses p1a5bGoal p1a5bCuts) 0 p1a5bStates p1a5bMoves p1a5bLinks p1a5bSample p1a5bTags
def p1a5bRootAt (token : Nat) : Bool :=
  let s := rootState p1a5bStock 5 token
  !dagAllowedRoot p1a5bWitnesses s.2.1 || dagLocal p1a5bMask p1a5bGoal none (dagKnownCloses p1a5bGoal p1a5bCuts) s ||
  dagRef 0 p1a5bStates p1a5bMoves p1a5bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a5bRootAll_0 : treeBlock 0 32 p1a5bRootAt = true := by decide +kernel
theorem p1a5bRootAll : treeBlock 0 32 p1a5bRootAt = true := p1a5bRootAll_0
theorem p1a5bNodeAll : treeBlock 0 0 p1a5bCheck = true := rfl
theorem p1a5bRoots : dagCheckRoots p1a5bMask p1a5bGoal none (dagKnownCloses p1a5bGoal p1a5bCuts) p1a5bWitnesses (dagRef 0 p1a5bStates p1a5bMoves p1a5bLinks 0) p1a5bStock 5 = true := p1a5bRootAll
theorem p1a5bKnown : Known p1a5bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1a5bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a5bLower : Lower p1a5bMask p1a5bStock p1a5bGoal 6 := by
  apply lowerDag _ _ _ _ p1a5bAutos _ _ _ p1a5bKnown _ p1a5bRoots p1a5bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p1a5bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p1a2b3bMask : Word := 0x30003000300030003000300030003000
abbrev p1a2b3bGoal : Word := targetWord &&& p1a2b3bMask
def p1a2b3bStock := projectDAGStock p1a2b3bMask sBase [0, 4, 5, 6]
def p1a2b3bFact : Bound := (p1a2b3bMask,p1a2b3bStock,4,p1a2b3bGoal)
def p1a2b3bWitnesses := unpackWitnesses p1a2b3bStock [39500, 292908, 555036, 825869]
def p1a2b3bCuts : List Bound := []
def p1a2b3bLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p1a2b3bData : Forest := fun i => decodeNode 1 5 0x1e i
def p1a2b3bStates := dagTrace p1a2b3bMask p1a2b3bStock 3 p1a2b3bData
def p1a2b3bMoveCert : List (DagMoveRecord 256) := []
def p1a2b3bMoves := dagMoves p1a2b3bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2b3bAutos : DagMovesOK p1a2b3bMask p1a2b3bGoal 256 p1a2b3bMoves := dagMovesOfCheck (by decide +kernel)
def p1a2b3bSample : DagSample := (0x985c169343a5c168f03a3c,5)
def p1a2b3bTags := dagTraceTags p1a2b3bMask 5 (dagTagBases p1a2b3bStock 0xe0ee8 0x828af 5) 3 p1a2b3bData
def p1a2b3bCheck := dagCheckNode p1a2b3bMask p1a2b3bGoal none (dagKnownCloses p1a2b3bGoal p1a2b3bCuts) 1 p1a2b3bStates p1a2b3bMoves p1a2b3bLinks p1a2b3bSample p1a2b3bTags
def p1a2b3bRootAt (token : Nat) : Bool :=
  let s := rootState p1a2b3bStock 3 token
  !dagAllowedRoot p1a2b3bWitnesses s.2.1 || dagLocal p1a2b3bMask p1a2b3bGoal none (dagKnownCloses p1a2b3bGoal p1a2b3bCuts) s ||
  dagRef 1 p1a2b3bStates p1a2b3bMoves p1a2b3bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2b3bRootAll_0 : treeBlock 0 16 p1a2b3bRootAt = true := by decide +kernel
theorem p1a2b3bRootAll : treeBlock 0 16 p1a2b3bRootAt = true := p1a2b3bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2b3bNodeAll_0 : treeBlock 0 1 p1a2b3bCheck = true := by decide +kernel
theorem p1a2b3bNodeAll : treeBlock 0 1 p1a2b3bCheck = true := p1a2b3bNodeAll_0
theorem p1a2b3bRoots : dagCheckRoots p1a2b3bMask p1a2b3bGoal none (dagKnownCloses p1a2b3bGoal p1a2b3bCuts) p1a2b3bWitnesses (dagRef 1 p1a2b3bStates p1a2b3bMoves p1a2b3bLinks 0) p1a2b3bStock 3 = true := p1a2b3bRootAll
theorem p1a2b3bKnown : Known p1a2b3bCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a2b3bLower : Lower p1a2b3bMask p1a2b3bStock p1a2b3bGoal 4 := by
  apply lowerDag _ _ _ _ p1a2b3bAutos _ _ _ p1a2b3bKnown _ p1a2b3bRoots p1a2b3bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p1a3bMask : Word := 0x33003300330033003300330033003300
abbrev p1a3bGoal : Word := targetWord &&& p1a3bMask
def p1a3bStock := projectDAGStock p1a3bMask sBase [0, 2, 4, 5, 6]
def p1a3bFact : Bound := (p1a3bMask,p1a3bStock,5,p1a3bGoal)
def p1a3bWitnesses := unpackWitnesses p1a3bStock [39500, 301641, 553000, 815128, 1088013]
def p1a3bCuts : List Bound := [p1a2b3bFact]
def p1a3bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p1a3bData : Forest := fun _ => (0,0)
def p1a3bStates := dagTrace p1a3bMask p1a3bStock 4 p1a3bData
def p1a3bMoveCert : List (DagMoveRecord 256) := []
def p1a3bMoves := dagMoves p1a3bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a3bAutos : DagMovesOK p1a3bMask p1a3bGoal 256 p1a3bMoves := dagMovesOfCheck (by decide +kernel)
def p1a3bSample : DagSample := (0,0)
def p1a3bTags : Nat → List DagSignals := fun _ => []
def p1a3bCheck := dagCheckNode p1a3bMask p1a3bGoal none (dagKnownCloses p1a3bGoal p1a3bCuts) 0 p1a3bStates p1a3bMoves p1a3bLinks p1a3bSample p1a3bTags
def p1a3bRootAt (token : Nat) : Bool :=
  let s := rootState p1a3bStock 4 token
  !dagAllowedRoot p1a3bWitnesses s.2.1 || dagLocal p1a3bMask p1a3bGoal none (dagKnownCloses p1a3bGoal p1a3bCuts) s ||
  dagRef 0 p1a3bStates p1a3bMoves p1a3bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a3bRootAll_0 : treeBlock 0 32 p1a3bRootAt = true := by decide +kernel
theorem p1a3bRootAll : treeBlock 0 32 p1a3bRootAt = true := p1a3bRootAll_0
theorem p1a3bNodeAll : treeBlock 0 0 p1a3bCheck = true := rfl
theorem p1a3bRoots : dagCheckRoots p1a3bMask p1a3bGoal none (dagKnownCloses p1a3bGoal p1a3bCuts) p1a3bWitnesses (dagRef 0 p1a3bStates p1a3bMoves p1a3bLinks 0) p1a3bStock 4 = true := p1a3bRootAll
theorem p1a3bKnown : Known p1a3bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p1a2b3bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a3bLower : Lower p1a3bMask p1a3bStock p1a3bGoal 5 := by
  apply lowerDag _ _ _ _ p1a3bAutos _ _ _ p1a3bKnown _ p1a3bRoots p1a3bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p1a3bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p1a3a5bMask : Word := 0x330033000000000033003300000000
abbrev p1a3a5bGoal : Word := targetWord &&& p1a3a5bMask
def p1a3a5bStock := projectDAGStock p1a3a5bMask sBase [0, 2, 4, 6]
def p1a3a5bFact : Bound := (p1a3a5bMask,p1a3a5bStock,5,p1a3a5bGoal)
def p1a3a5bWitnesses := unpackWitnesses p1a3a5bStock [27188, 289329, 551461, 838181]
def p1a3a5bCuts : List Bound := [p0b1a3a5bFact]
def p1a3a5bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p1a3a5bData : Forest := fun _ => (0,0)
def p1a3a5bStates := dagTrace p1a3a5bMask p1a3a5bStock 4 p1a3a5bData
def p1a3a5bMoveCert : List (DagMoveRecord 256) := []
def p1a3a5bMoves := dagMoves p1a3a5bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a3a5bAutos : DagMovesOK p1a3a5bMask p1a3a5bGoal 256 p1a3a5bMoves := dagMovesOfCheck (by decide +kernel)
def p1a3a5bSample : DagSample := (0,0)
def p1a3a5bTags : Nat → List DagSignals := fun _ => []
def p1a3a5bCheck := dagCheckNode p1a3a5bMask p1a3a5bGoal none (dagKnownCloses p1a3a5bGoal p1a3a5bCuts) 0 p1a3a5bStates p1a3a5bMoves p1a3a5bLinks p1a3a5bSample p1a3a5bTags
def p1a3a5bRootAt (token : Nat) : Bool :=
  let s := rootState p1a3a5bStock 4 token
  !dagAllowedRoot p1a3a5bWitnesses s.2.1 || dagLocal p1a3a5bMask p1a3a5bGoal none (dagKnownCloses p1a3a5bGoal p1a3a5bCuts) s ||
  dagRef 0 p1a3a5bStates p1a3a5bMoves p1a3a5bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a3a5bRootAll_0 : treeBlock 0 16 p1a3a5bRootAt = true := by decide +kernel
theorem p1a3a5bRootAll : treeBlock 0 16 p1a3a5bRootAt = true := p1a3a5bRootAll_0
theorem p1a3a5bNodeAll : treeBlock 0 0 p1a3a5bCheck = true := rfl
theorem p1a3a5bRoots : dagCheckRoots p1a3a5bMask p1a3a5bGoal none (dagKnownCloses p1a3a5bGoal p1a3a5bCuts) p1a3a5bWitnesses (dagRef 0 p1a3a5bStates p1a3a5bMoves p1a3a5bLinks 0) p1a3a5bStock 4 = true := p1a3a5bRootAll
theorem p1a3a5bKnown : Known p1a3a5bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1a3a5bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a3a5bLower : Lower p1a3a5bMask p1a3a5bStock p1a3a5bGoal 5 := by
  apply lowerDag _ _ _ _ p1a3a5bAutos _ _ _ p1a3a5bKnown _ p1a3a5bRoots p1a3a5bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p1a3a5bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p1a3b6bMask : Word := 0x33003300330033000000000000000000
abbrev p1a3b6bGoal : Word := targetWord &&& p1a3b6bMask
def p1a3b6bStock := projectDAGStock p1a3b6bMask sBase [0, 2, 4, 5]
def p1a3b6bFact : Bound := (p1a3b6bMask,p1a3b6bStock,4,p1a3b6bGoal)
def p1a3b6bWitnesses := unpackWitnesses p1a3b6bStock [39500, 301641, 571468, 847960]
def p1a3b6bCuts : List Bound := []
def p1a3b6bLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p1a3b6bData : Forest := fun i => decodeNode 1 5 0x1e i
def p1a3b6bStates := dagTrace p1a3b6bMask p1a3b6bStock 3 p1a3b6bData
def p1a3b6bMoveCert : List (DagMoveRecord 256) := []
def p1a3b6bMoves := dagMoves p1a3b6bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a3b6bAutos : DagMovesOK p1a3b6bMask p1a3b6bGoal 256 p1a3b6bMoves := dagMovesOfCheck (by decide +kernel)
def p1a3b6bSample : DagSample := (0x349e0b05c34934d85c36134b24d,6)
def p1a3b6bTags := dagTraceTags p1a3b6bMask 6 (dagTagBases p1a3b6bStock 0x8347cb 0xb911a9 6) 3 p1a3b6bData
def p1a3b6bCheck := dagCheckNode p1a3b6bMask p1a3b6bGoal none (dagKnownCloses p1a3b6bGoal p1a3b6bCuts) 1 p1a3b6bStates p1a3b6bMoves p1a3b6bLinks p1a3b6bSample p1a3b6bTags
def p1a3b6bRootAt (token : Nat) : Bool :=
  let s := rootState p1a3b6bStock 3 token
  !dagAllowedRoot p1a3b6bWitnesses s.2.1 || dagLocal p1a3b6bMask p1a3b6bGoal none (dagKnownCloses p1a3b6bGoal p1a3b6bCuts) s ||
  dagRef 1 p1a3b6bStates p1a3b6bMoves p1a3b6bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a3b6bRootAll_0 : treeBlock 0 16 p1a3b6bRootAt = true := by decide +kernel
theorem p1a3b6bRootAll : treeBlock 0 16 p1a3b6bRootAt = true := p1a3b6bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a3b6bNodeAll_0 : treeBlock 0 1 p1a3b6bCheck = true := by decide +kernel
theorem p1a3b6bNodeAll : treeBlock 0 1 p1a3b6bCheck = true := p1a3b6bNodeAll_0
theorem p1a3b6bRoots : dagCheckRoots p1a3b6bMask p1a3b6bGoal none (dagKnownCloses p1a3b6bGoal p1a3b6bCuts) p1a3b6bWitnesses (dagRef 1 p1a3b6bStates p1a3b6bMoves p1a3b6bLinks 0) p1a3b6bStock 3 = true := p1a3b6bRootAll
theorem p1a3b6bKnown : Known p1a3b6bCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a3b6bLower : Lower p1a3b6bMask p1a3b6bStock p1a3b6bGoal 4 := by
  apply lowerDag _ _ _ _ p1a3b6bAutos _ _ _ p1a3b6bKnown _ p1a3b6bRoots p1a3b6bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p1a6bMask : Word := 0x33333333333333330000000000000000
abbrev p1a6bGoal : Word := targetWord &&& p1a6bMask
def p1a6bStock := projectDAGStock p1a6bMask sBase [0, 2, 3, 4, 5]
def p1a6bFact : Bound := (p1a6bMask,p1a6bStock,5,p1a6bGoal)
def p1a6bWitnesses := unpackWitnesses p1a6bStock [35396, 297537, 571476, 833612, 1106000]
def p1a6bCuts : List Bound := [p1a3b6bFact]
def p1a6bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p1a6bData : Forest := fun _ => (0,0)
def p1a6bStates := dagTrace p1a6bMask p1a6bStock 4 p1a6bData
def p1a6bMoveCert : List (DagMoveRecord 256) := []
def p1a6bMoves := dagMoves p1a6bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a6bAutos : DagMovesOK p1a6bMask p1a6bGoal 256 p1a6bMoves := dagMovesOfCheck (by decide +kernel)
def p1a6bSample : DagSample := (0,0)
def p1a6bTags : Nat → List DagSignals := fun _ => []
def p1a6bCheck := dagCheckNode p1a6bMask p1a6bGoal none (dagKnownCloses p1a6bGoal p1a6bCuts) 0 p1a6bStates p1a6bMoves p1a6bLinks p1a6bSample p1a6bTags
def p1a6bRootAt (token : Nat) : Bool :=
  let s := rootState p1a6bStock 4 token
  !dagAllowedRoot p1a6bWitnesses s.2.1 || dagLocal p1a6bMask p1a6bGoal none (dagKnownCloses p1a6bGoal p1a6bCuts) s ||
  dagRef 0 p1a6bStates p1a6bMoves p1a6bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a6bRootAll_0 : treeBlock 0 32 p1a6bRootAt = true := by decide +kernel
theorem p1a6bRootAll : treeBlock 0 32 p1a6bRootAt = true := p1a6bRootAll_0
theorem p1a6bNodeAll : treeBlock 0 0 p1a6bCheck = true := rfl
theorem p1a6bRoots : dagCheckRoots p1a6bMask p1a6bGoal none (dagKnownCloses p1a6bGoal p1a6bCuts) p1a6bWitnesses (dagRef 0 p1a6bStates p1a6bMoves p1a6bLinks 0) p1a6bStock 4 = true := p1a6bRootAll
theorem p1a6bKnown : Known p1a6bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p1a3b6bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1a6bLower : Lower p1a6bMask p1a6bStock p1a6bGoal 5 := by
  apply lowerDag _ _ _ _ p1a6bAutos _ _ _ p1a6bKnown _ p1a6bRoots p1a6bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p1a6bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p1aMask : Word := 0x33333333333333333333333333333333
abbrev p1aGoal : Word := targetWord &&& p1aMask
def p1aStock := projectDAGStock p1aMask sBase [0, 2, 3, 4, 5, 6]
def p1aFact : Bound := (p1aMask,p1aStock,9,p1aGoal)
def p1aWitnesses := unpackWitnesses p1aStock [27188, 289329, 553008, 813605, 1075733, 1346053]
def p1aCuts : List Bound := [p1a2bFact, p1a4bFact, p0a1aFact, p0b1aFact, p1a3aFact, p1a5bFact, p1a3bFact, p1a3a5bFact, p0b1a3aFact, p0b1a5bFact, p1a6bFact]
def p1aLinks : DagLinks := dagLookupLinks 0x88888888888888735b515049410f01 0xaf44992c8314dc38c636b634af449f448f447f456f445c3f4c38364326201008003f 8 3 12 4 0 4
def p1aData : Forest := fun i => decodeNode 3 15 0x30e331b6634de897d11fa22f453e8870fce1c16432c40402081f8 i
def p1aStates := dagTrace p1aMask p1aStock 8 p1aData
def p1aMoveCert : List (DagMoveRecord 256) := []
def p1aMoves := dagMoves p1aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1aAutos : DagMovesOK p1aMask p1aGoal 256 p1aMoves := dagMovesOfCheck (by decide +kernel)
def p1aSample : DagSample := (0x2611468382c0e01a452c9e44a652c974385c2a1144a45349e462392a1d0d85c26134b25c0e8d46874361f06235349b44a352c1e06038361b43a5d,26)
def p1aTags := dagTraceTags p1aMask 26 (dagTagBases p1aStock 0x9fef6adb0e3fe6b3df75acdcaf97cffce7bca73 0xaaaf2a911d1f66b99d36ec9eabd5cee4c79c671 26) 8 p1aData
def p1aCheck := dagCheckNode p1aMask p1aGoal none (dagKnownCloses p1aGoal p1aCuts) 14 p1aStates p1aMoves p1aLinks p1aSample p1aTags
def p1aRootAt (token : Nat) : Bool :=
  let s := rootState p1aStock 8 token
  !dagAllowedRoot p1aWitnesses s.2.1 || dagLocal p1aMask p1aGoal none (dagKnownCloses p1aGoal p1aCuts) s ||
  dagRef 14 p1aStates p1aMoves p1aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1aRootAll_0 : treeBlock 0 64 p1aRootAt = true := by decide +kernel
theorem p1aRootAll : treeBlock 0 64 p1aRootAt = true := p1aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1aNodeAll_0 : treeBlock 0 14 p1aCheck = true := by decide +kernel
theorem p1aNodeAll : treeBlock 0 14 p1aCheck = true := p1aNodeAll_0
theorem p1aRoots : dagCheckRoots p1aMask p1aGoal none (dagKnownCloses p1aGoal p1aCuts) p1aWitnesses (dagRef 14 p1aStates p1aMoves p1aLinks 0) p1aStock 8 = true := p1aRootAll
theorem p1aKnown : Known p1aCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p1a6bLower) p0b1a5bLower) p0b1a3aLower) p1a3a5bLower) p1a3bLower) p1a5bLower) p1a3aLower) p0b1aLower) p0a1aLower) p1a4bLower) p1a2bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1aLower : Lower p1aMask p1aStock p1aGoal 9 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p0a2b3bMask : Word := 0x50005000500050005000500050005000
abbrev p0a2b3bGoal : Word := targetWord &&& p0a2b3bMask
def p0a2b3bStock := projectDAGStock p0a2b3bMask sBase [1, 4, 5, 6]
def p0a2b3bFact : Bound := (p0a2b3bMask,p0a2b3bStock,4,p0a2b3bGoal)
def p0a2b3bWitnesses := unpackWitnesses p0a2b3bStock [40012, 292908, 555036, 826382]
def p0a2b3bCuts : List Bound := []
def p0a2b3bLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p0a2b3bData : Forest := fun i => decodeNode 1 5 0x1e i
def p0a2b3bStates := dagTrace p0a2b3bMask p0a2b3bStock 3 p0a2b3bData
def p0a2b3bMoveCert : List (DagMoveRecord 256) := []
def p0a2b3bMoves := dagMoves p0a2b3bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b3bAutos : DagMovesOK p0a2b3bMask p0a2b3bGoal 256 p0a2b3bMoves := dagMovesOfCheck (by decide +kernel)
def p0a2b3bSample : DagSample := (0x985c171383c5c170f03c3c,5)
def p0a2b3bTags := dagTraceTags p0a2b3bMask 5 (dagTagBases p0a2b3bStock 0xe0ee8 0x828af 5) 3 p0a2b3bData
def p0a2b3bCheck := dagCheckNode p0a2b3bMask p0a2b3bGoal none (dagKnownCloses p0a2b3bGoal p0a2b3bCuts) 1 p0a2b3bStates p0a2b3bMoves p0a2b3bLinks p0a2b3bSample p0a2b3bTags
def p0a2b3bRootAt (token : Nat) : Bool :=
  let s := rootState p0a2b3bStock 3 token
  !dagAllowedRoot p0a2b3bWitnesses s.2.1 || dagLocal p0a2b3bMask p0a2b3bGoal none (dagKnownCloses p0a2b3bGoal p0a2b3bCuts) s ||
  dagRef 1 p0a2b3bStates p0a2b3bMoves p0a2b3bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b3bRootAll_0 : treeBlock 0 16 p0a2b3bRootAt = true := by decide +kernel
theorem p0a2b3bRootAll : treeBlock 0 16 p0a2b3bRootAt = true := p0a2b3bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b3bNodeAll_0 : treeBlock 0 1 p0a2b3bCheck = true := by decide +kernel
theorem p0a2b3bNodeAll : treeBlock 0 1 p0a2b3bCheck = true := p0a2b3bNodeAll_0
theorem p0a2b3bRoots : dagCheckRoots p0a2b3bMask p0a2b3bGoal none (dagKnownCloses p0a2b3bGoal p0a2b3bCuts) p0a2b3bWitnesses (dagRef 1 p0a2b3bStates p0a2b3bMoves p0a2b3bLinks 0) p0a2b3bStock 3 = true := p0a2b3bRootAll
theorem p0a2b3bKnown : Known p0a2b3bCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b3bLower : Lower p0a2b3bMask p0a2b3bStock p0a2b3bGoal 4 := by
  apply lowerDag _ _ _ _ p0a2b3bAutos _ _ _ p0a2b3bKnown _ p0a2b3bRoots p0a2b3bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a2b4bMask : Word := 0x50500000505000005050000050500000
abbrev p0a2b4bGoal : Word := targetWord &&& p0a2b4bMask
def p0a2b4bStock := projectDAGStock p0a2b4bMask sBase [1, 3, 5, 6]
def p0a2b4bFact : Bound := (p0a2b4bMask,p0a2b4bStock,4,p0a2b4bGoal)
def p0a2b4bWitnesses := unpackWitnesses p0a2b4bStock [292916, 555036, 833564]
def p0a2b4bCuts : List Bound := [p0a1a2b4bFact]
def p0a2b4bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a2b4bData : Forest := fun _ => (0,0)
def p0a2b4bStates := dagTrace p0a2b4bMask p0a2b4bStock 3 p0a2b4bData
def p0a2b4bMoveCert : List (DagMoveRecord 256) := []
def p0a2b4bMoves := dagMoves p0a2b4bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b4bAutos : DagMovesOK p0a2b4bMask p0a2b4bGoal 256 p0a2b4bMoves := dagMovesOfCheck (by decide +kernel)
def p0a2b4bSample : DagSample := (0,0)
def p0a2b4bTags : Nat → List DagSignals := fun _ => []
def p0a2b4bCheck := dagCheckNode p0a2b4bMask p0a2b4bGoal none (dagKnownCloses p0a2b4bGoal p0a2b4bCuts) 0 p0a2b4bStates p0a2b4bMoves p0a2b4bLinks p0a2b4bSample p0a2b4bTags
def p0a2b4bRootAt (token : Nat) : Bool :=
  let s := rootState p0a2b4bStock 3 token
  !dagAllowedRoot p0a2b4bWitnesses s.2.1 || dagLocal p0a2b4bMask p0a2b4bGoal none (dagKnownCloses p0a2b4bGoal p0a2b4bCuts) s ||
  dagRef 0 p0a2b4bStates p0a2b4bMoves p0a2b4bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b4bRootAll_0 : treeBlock 0 16 p0a2b4bRootAt = true := by decide +kernel
theorem p0a2b4bRootAll : treeBlock 0 16 p0a2b4bRootAt = true := p0a2b4bRootAll_0
theorem p0a2b4bNodeAll : treeBlock 0 0 p0a2b4bCheck = true := rfl
theorem p0a2b4bRoots : dagCheckRoots p0a2b4bMask p0a2b4bGoal none (dagKnownCloses p0a2b4bGoal p0a2b4bCuts) p0a2b4bWitnesses (dagRef 0 p0a2b4bStates p0a2b4bMoves p0a2b4bLinks 0) p0a2b4bStock 3 = true := p0a2b4bRootAll
theorem p0a2b4bKnown : Known p0a2b4bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1a2b4bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b4bLower : Lower p0a2b4bMask p0a2b4bStock p0a2b4bGoal 4 := by
  apply lowerDag _ _ _ _ p0a2b4bAutos _ _ _ p0a2b4bKnown _ p0a2b4bRoots p0a2b4bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a2b4bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a2b5bMask : Word := 0x50505050000000005050505000000000
abbrev p0a2b5bGoal : Word := targetWord &&& p0a2b5bMask
def p0a2b5bStock := projectDAGStock p0a2b5bMask sBase [1, 3, 4, 6]
def p0a2b5bFact : Bound := (p0a2b5bMask,p0a2b5bStock,4,p0a2b5bGoal)
def p0a2b5bWitnesses := unpackWitnesses p0a2b5bStock [52324, 292916, 555052, 838694]
def p0a2b5bCuts : List Bound := []
def p0a2b5bLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p0a2b5bData : Forest := fun i => decodeNode 1 5 0x1e i
def p0a2b5bStates := dagTrace p0a2b5bMask p0a2b5bStock 3 p0a2b5bData
def p0a2b5bMoveCert : List (DagMoveRecord 256) := []
def p0a2b5bMoves := dagMoves p0a2b5bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b5bAutos : DagMovesOK p0a2b5bMask p0a2b5bGoal 256 p0a2b5bMoves := dagMovesOfCheck (by decide +kernel)
def p0a2b5bSample : DagSample := (0xc874171986c3c1b1d05c3c,5)
def p0a2b5bTags := dagTraceTags p0a2b5bMask 5 (dagTagBases p0a2b5bStock 0xd5ca8 0x8192f 5) 3 p0a2b5bData
def p0a2b5bCheck := dagCheckNode p0a2b5bMask p0a2b5bGoal none (dagKnownCloses p0a2b5bGoal p0a2b5bCuts) 1 p0a2b5bStates p0a2b5bMoves p0a2b5bLinks p0a2b5bSample p0a2b5bTags
def p0a2b5bRootAt (token : Nat) : Bool :=
  let s := rootState p0a2b5bStock 3 token
  !dagAllowedRoot p0a2b5bWitnesses s.2.1 || dagLocal p0a2b5bMask p0a2b5bGoal none (dagKnownCloses p0a2b5bGoal p0a2b5bCuts) s ||
  dagRef 1 p0a2b5bStates p0a2b5bMoves p0a2b5bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b5bRootAll_0 : treeBlock 0 16 p0a2b5bRootAt = true := by decide +kernel
theorem p0a2b5bRootAll : treeBlock 0 16 p0a2b5bRootAt = true := p0a2b5bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b5bNodeAll_0 : treeBlock 0 1 p0a2b5bCheck = true := by decide +kernel
theorem p0a2b5bNodeAll : treeBlock 0 1 p0a2b5bCheck = true := p0a2b5bNodeAll_0
theorem p0a2b5bRoots : dagCheckRoots p0a2b5bMask p0a2b5bGoal none (dagKnownCloses p0a2b5bGoal p0a2b5bCuts) p0a2b5bWitnesses (dagRef 1 p0a2b5bStates p0a2b5bMoves p0a2b5bLinks 0) p0a2b5bStock 3 = true := p0a2b5bRootAll
theorem p0a2b5bKnown : Known p0a2b5bCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2b5bLower : Lower p0a2b5bMask p0a2b5bStock p0a2b5bGoal 4 := by
  apply lowerDag _ _ _ _ p0a2b5bAutos _ _ _ p0a2b5bKnown _ p0a2b5bRoots p0a2b5bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a1b2b4bMask : Word := 0x40400000404000004040000040400000
abbrev p0a1b2b4bGoal : Word := targetWord &&& p0a1b2b4bMask
def p0a1b2b4bStock := projectDAGStock p0a1b2b4bMask sBase [3, 5, 6]
def p0a1b2b4bFact : Bound := (p0a1b2b4bMask,p0a1b2b4bStock,4,p0a1b2b4bGoal)
def p0a1b2b4bWitnesses := unpackWitnesses p0a1b2b4bStock [31798, 293918, 572446]
def p0a1b2b4bCuts : List Bound := []
def p0a1b2b4bLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p0a1b2b4bData : Forest := fun i => decodeNode 1 4 0xe i
def p0a1b2b4bStates := dagTrace p0a1b2b4bMask p0a1b2b4bStock 3 p0a1b2b4bData
def p0a1b2b4bMoveCert : List (DagMoveRecord 256) := []
def p0a1b2b4bMoves := dagMoves p0a1b2b4bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1b2b4bAutos : DagMovesOK p0a1b2b4bMask p0a1b2b4bGoal 256 p0a1b2b4bMoves := dagMovesOfCheck (by decide +kernel)
def p0a1b2b4bSample : DagSample := (0x2b1d83c5e1b0f86c762b1783c3e,6)
def p0a1b2b4bTags := dagTraceTags p0a1b2b4bMask 6 (dagTagBases p0a1b2b4bStock 0x36b5b 0x22311 6) 3 p0a1b2b4bData
def p0a1b2b4bCheck := dagCheckNode p0a1b2b4bMask p0a1b2b4bGoal none (dagKnownCloses p0a1b2b4bGoal p0a1b2b4bCuts) 1 p0a1b2b4bStates p0a1b2b4bMoves p0a1b2b4bLinks p0a1b2b4bSample p0a1b2b4bTags
def p0a1b2b4bRootAt (token : Nat) : Bool :=
  let s := rootState p0a1b2b4bStock 3 token
  !dagAllowedRoot p0a1b2b4bWitnesses s.2.1 || dagLocal p0a1b2b4bMask p0a1b2b4bGoal none (dagKnownCloses p0a1b2b4bGoal p0a1b2b4bCuts) s ||
  dagRef 1 p0a1b2b4bStates p0a1b2b4bMoves p0a1b2b4bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1b2b4bRootAll_0 : treeBlock 0 8 p0a1b2b4bRootAt = true := by decide +kernel
theorem p0a1b2b4bRootAll : treeBlock 0 8 p0a1b2b4bRootAt = true := p0a1b2b4bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1b2b4bNodeAll_0 : treeBlock 0 1 p0a1b2b4bCheck = true := by decide +kernel
theorem p0a1b2b4bNodeAll : treeBlock 0 1 p0a1b2b4bCheck = true := p0a1b2b4bNodeAll_0
theorem p0a1b2b4bRoots : dagCheckRoots p0a1b2b4bMask p0a1b2b4bGoal none (dagKnownCloses p0a1b2b4bGoal p0a1b2b4bCuts) p0a1b2b4bWitnesses (dagRef 1 p0a1b2b4bStates p0a1b2b4bMoves p0a1b2b4bLinks 0) p0a1b2b4bStock 3 = true := p0a1b2b4bRootAll
theorem p0a1b2b4bKnown : Known p0a1b2b4bCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1b2b4bLower : Lower p0a1b2b4bMask p0a1b2b4bStock p0a1b2b4bGoal 4 := by
  apply lowerDag _ _ _ _ p0a1b2b4bAutos _ _ _ p0a1b2b4bKnown _ p0a1b2b4bRoots p0a1b2b4bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a1b2bMask : Word := 0x40404040404040404040404040404040
abbrev p0a1b2bGoal : Word := targetWord &&& p0a1b2bMask
def p0a1b2bStock := projectDAGStock p0a1b2bMask sBase [3, 4, 5, 6]
def p0a1b2bFact : Bound := (p0a1b2bMask,p0a1b2bStock,5,p0a1b2bGoal)
def p0a1b2bWitnesses := unpackWitnesses p0a1b2bStock [31798, 293934, 556062, 826382]
def p0a1b2bCuts : List Bound := [p0a1b2b4bFact]
def p0a1b2bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a1b2bData : Forest := fun _ => (0,0)
def p0a1b2bStates := dagTrace p0a1b2bMask p0a1b2bStock 4 p0a1b2bData
def p0a1b2bMoveCert : List (DagMoveRecord 256) := []
def p0a1b2bMoves := dagMoves p0a1b2bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1b2bAutos : DagMovesOK p0a1b2bMask p0a1b2bGoal 256 p0a1b2bMoves := dagMovesOfCheck (by decide +kernel)
def p0a1b2bSample : DagSample := (0,0)
def p0a1b2bTags : Nat → List DagSignals := fun _ => []
def p0a1b2bCheck := dagCheckNode p0a1b2bMask p0a1b2bGoal none (dagKnownCloses p0a1b2bGoal p0a1b2bCuts) 0 p0a1b2bStates p0a1b2bMoves p0a1b2bLinks p0a1b2bSample p0a1b2bTags
def p0a1b2bRootAt (token : Nat) : Bool :=
  let s := rootState p0a1b2bStock 4 token
  !dagAllowedRoot p0a1b2bWitnesses s.2.1 || dagLocal p0a1b2bMask p0a1b2bGoal none (dagKnownCloses p0a1b2bGoal p0a1b2bCuts) s ||
  dagRef 0 p0a1b2bStates p0a1b2bMoves p0a1b2bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1b2bRootAll_0 : treeBlock 0 16 p0a1b2bRootAt = true := by decide +kernel
theorem p0a1b2bRootAll : treeBlock 0 16 p0a1b2bRootAt = true := p0a1b2bRootAll_0
theorem p0a1b2bNodeAll : treeBlock 0 0 p0a1b2bCheck = true := rfl
theorem p0a1b2bRoots : dagCheckRoots p0a1b2bMask p0a1b2bGoal none (dagKnownCloses p0a1b2bGoal p0a1b2bCuts) p0a1b2bWitnesses (dagRef 0 p0a1b2bStates p0a1b2bMoves p0a1b2bLinks 0) p0a1b2bStock 4 = true := p0a1b2bRootAll
theorem p0a1b2bKnown : Known p0a1b2bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1b2b4bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1b2bLower : Lower p0a1b2bMask p0a1b2bStock p0a1b2bGoal 5 := by
  apply lowerDag _ _ _ _ p0a1b2bAutos _ _ _ p0a1b2bKnown _ p0a1b2bRoots p0a1b2bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a1b2bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a2bMask : Word := 0x50505050505050505050505050505050
abbrev p0a2bGoal : Word := targetWord &&& p0a2bMask
def p0a2bStock := projectDAGStock p0a2bMask sBase [1, 3, 4, 5, 6]
def p0a2bFact : Bound := (p0a2bMask,p0a2bStock,7,p0a2bGoal)
def p0a2bWitnesses := unpackWitnesses p0a2bStock [40012, 292916, 555052, 817180, 1088526]
def p0a2bCuts : List Bound := [p0a1a2bFact, p0a2b3bFact, p0a1a2b4bFact, p0a2b4bFact, p0a2b5bFact, p0a1b2bFact]
def p0a2bLinks : DagLinks := dagLookupLinks 0x4081020408100781 0x7c396c385933492c333323271314001f 7 3 12 4 0 4
def p0a2bData : Forest := fun i => decodeNode 1 13 0xc39e1c64cf259333993cc5203e i
def p0a2bStates := dagTrace p0a2bMask p0a2bStock 6 p0a2bData
def p0a2bMoveCert : List (DagMoveRecord 256) := []
def p0a2bMoves := dagMoves p0a2bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2bAutos : DagMovesOK p0a2bMask p0a2bGoal 256 p0a2bMoves := dagMovesOfCheck (by decide +kernel)
def p0a2bSample : DagSample := (0x687417198d84e17138c87423198984e1a0f0385c170f8c866261704c6623138383c,15)
def p0a2bTags := dagTraceTags p0a2bMask 15 (dagTagBases p0a2bStock 0x7f5ecd6b13a4cf5bb36 0x171af9690305cb4aa26 15) 6 p0a2bData
def p0a2bCheck := dagCheckNode p0a2bMask p0a2bGoal none (dagKnownCloses p0a2bGoal p0a2bCuts) 8 p0a2bStates p0a2bMoves p0a2bLinks p0a2bSample p0a2bTags
def p0a2bRootAt (token : Nat) : Bool :=
  let s := rootState p0a2bStock 6 token
  !dagAllowedRoot p0a2bWitnesses s.2.1 || dagLocal p0a2bMask p0a2bGoal none (dagKnownCloses p0a2bGoal p0a2bCuts) s ||
  dagRef 8 p0a2bStates p0a2bMoves p0a2bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2bRootAll_0 : treeBlock 0 32 p0a2bRootAt = true := by decide +kernel
theorem p0a2bRootAll : treeBlock 0 32 p0a2bRootAt = true := p0a2bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2bNodeAll_0 : treeBlock 0 8 p0a2bCheck = true := by decide +kernel
theorem p0a2bNodeAll : treeBlock 0 8 p0a2bCheck = true := p0a2bNodeAll_0
theorem p0a2bRoots : dagCheckRoots p0a2bMask p0a2bGoal none (dagKnownCloses p0a2bGoal p0a2bCuts) p0a2bWitnesses (dagRef 8 p0a2bStates p0a2bMoves p0a2bLinks 0) p0a2bStock 6 = true := p0a2bRootAll
theorem p0a2bKnown : Known p0a2bCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1b2bLower) p0a2b5bLower) p0a2b4bLower) p0a1a2b4bLower) p0a2b3bLower) p0a1a2bLower)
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p0aMask : Word := 0x55555555555555555555555555555555
abbrev p0aGoal : Word := targetWord &&& p0aMask
def p0aStock := projectDAGStock p0aMask sBase [1, 2, 3, 4, 5, 6]
def p0aFact : Bound := (p0aMask,p0aStock,8,p0aGoal)
def p0aWitnesses := unpackWitnesses p0aStock [37960, 309336, 553008, 815144, 1077272, 1348618]
def p0aCuts : List Bound := [p0a2bFact]
def p0aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0aData : Forest := fun _ => (0,0)
def p0aStates := dagTrace p0aMask p0aStock 7 p0aData
def p0aMoveCert : List (DagMoveRecord 256) := []
def p0aMoves := dagMoves p0aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aAutos : DagMovesOK p0aMask p0aGoal 256 p0aMoves := dagMovesOfCheck (by decide +kernel)
def p0aSample : DagSample := (0,0)
def p0aTags : Nat → List DagSignals := fun _ => []
def p0aCheck := dagCheckNode p0aMask p0aGoal none (dagKnownCloses p0aGoal p0aCuts) 0 p0aStates p0aMoves p0aLinks p0aSample p0aTags
def p0aRootAt (token : Nat) : Bool :=
  let s := rootState p0aStock 7 token
  !dagAllowedRoot p0aWitnesses s.2.1 || dagLocal p0aMask p0aGoal none (dagKnownCloses p0aGoal p0aCuts) s ||
  dagRef 0 p0aStates p0aMoves p0aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aRootAll_0 : treeBlock 0 64 p0aRootAt = true := by decide +kernel
theorem p0aRootAll : treeBlock 0 64 p0aRootAt = true := p0aRootAll_0
theorem p0aNodeAll : treeBlock 0 0 p0aCheck = true := rfl
theorem p0aRoots : dagCheckRoots p0aMask p0aGoal none (dagKnownCloses p0aGoal p0aCuts) p0aWitnesses (dagRef 0 p0aStates p0aMoves p0aLinks 0) p0aStock 7 = true := p0aRootAll
theorem p0aKnown : Known p0aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0aLower : Lower p0aMask p0aStock p0aGoal 8 := by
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
    rcases h with rfl <;> decide +kernel

def p0b3a5bMask : Word := 0xaa00aa0000000000aa00aa00000000
abbrev p0b3a5bGoal : Word := targetWord &&& p0b3a5bMask
def p0b3a5bStock := projectDAGStock p0b3a5bMask sBase [1, 2, 4, 6]
def p0b3a5bFact : Bound := (p0b3a5bMask,p0b3a5bStock,5,p0b3a5bGoal)
def p0b3a5bWitnesses := unpackWitnesses p0b3a5bStock [50785, 289329, 551461, 837155]
def p0b3a5bCuts : List Bound := [p0b1a3a5bFact]
def p0b3a5bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0b3a5bData : Forest := fun _ => (0,0)
def p0b3a5bStates := dagTrace p0b3a5bMask p0b3a5bStock 4 p0b3a5bData
def p0b3a5bMoveCert : List (DagMoveRecord 256) := []
def p0b3a5bMoves := dagMoves p0b3a5bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b3a5bAutos : DagMovesOK p0b3a5bMask p0b3a5bGoal 256 p0b3a5bMoves := dagMovesOfCheck (by decide +kernel)
def p0b3a5bSample : DagSample := (0,0)
def p0b3a5bTags : Nat → List DagSignals := fun _ => []
def p0b3a5bCheck := dagCheckNode p0b3a5bMask p0b3a5bGoal none (dagKnownCloses p0b3a5bGoal p0b3a5bCuts) 0 p0b3a5bStates p0b3a5bMoves p0b3a5bLinks p0b3a5bSample p0b3a5bTags
def p0b3a5bRootAt (token : Nat) : Bool :=
  let s := rootState p0b3a5bStock 4 token
  !dagAllowedRoot p0b3a5bWitnesses s.2.1 || dagLocal p0b3a5bMask p0b3a5bGoal none (dagKnownCloses p0b3a5bGoal p0b3a5bCuts) s ||
  dagRef 0 p0b3a5bStates p0b3a5bMoves p0b3a5bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b3a5bRootAll_0 : treeBlock 0 16 p0b3a5bRootAt = true := by decide +kernel
theorem p0b3a5bRootAll : treeBlock 0 16 p0b3a5bRootAt = true := p0b3a5bRootAll_0
theorem p0b3a5bNodeAll : treeBlock 0 0 p0b3a5bCheck = true := rfl
theorem p0b3a5bRoots : dagCheckRoots p0b3a5bMask p0b3a5bGoal none (dagKnownCloses p0b3a5bGoal p0b3a5bCuts) p0b3a5bWitnesses (dagRef 0 p0b3a5bStates p0b3a5bMoves p0b3a5bLinks 0) p0b3a5bStock 4 = true := p0b3a5bRootAll
theorem p0b3a5bKnown : Known p0b3a5bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1a3a5bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b3a5bLower : Lower p0b3a5bMask p0b3a5bStock p0b3a5bGoal 5 := by
  apply lowerDag _ _ _ _ p0b3a5bAutos _ _ _ p0b3a5bKnown _ p0b3a5bRoots p0b3a5bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0b3a5bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0b1b3a4bMask : Word := 0x880000008800000088000000880000
abbrev p0b1b3a4bGoal : Word := targetWord &&& p0b1b3a4bMask
def p0b1b3a4bStock := projectDAGStock p0b1b3a4bMask sBase [2, 5, 6]
def p0b1b3a4bFact : Bound := (p0b1b3a4bMask,p0b1b3a4bStock,4,p0b1b3a4bGoal)
def p0b1b3a4bWitnesses := unpackWitnesses p0b1b3a4bStock [28211, 290327, 568855]
def p0b1b3a4bCuts : List Bound := []
def p0b1b3a4bLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p0b1b3a4bData : Forest := fun i => decodeNode 1 4 0xe i
def p0b1b3a4bStates := dagTrace p0b1b3a4bMask p0b1b3a4bStock 3 p0b1b3a4bData
def p0b1b3a4bMoveCert : List (DagMoveRecord 256) := []
def p0b1b3a4bMoves := dagMoves p0b1b3a4bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1b3a4bAutos : DagMovesOK p0b1b3a4bMask p0b1b3a4bGoal 256 p0b1b3a4bMoves := dagMovesOfCheck (by decide +kernel)
def p0b1b3a4bSample : DagSample := (0x299cc2e57198dc66732995c2e37,6)
def p0b1b3a4bTags := dagTraceTags p0b1b3a4bMask 6 (dagTagBases p0b1b3a4bStock 0x36b5b 0x22311 6) 3 p0b1b3a4bData
def p0b1b3a4bCheck := dagCheckNode p0b1b3a4bMask p0b1b3a4bGoal none (dagKnownCloses p0b1b3a4bGoal p0b1b3a4bCuts) 1 p0b1b3a4bStates p0b1b3a4bMoves p0b1b3a4bLinks p0b1b3a4bSample p0b1b3a4bTags
def p0b1b3a4bRootAt (token : Nat) : Bool :=
  let s := rootState p0b1b3a4bStock 3 token
  !dagAllowedRoot p0b1b3a4bWitnesses s.2.1 || dagLocal p0b1b3a4bMask p0b1b3a4bGoal none (dagKnownCloses p0b1b3a4bGoal p0b1b3a4bCuts) s ||
  dagRef 1 p0b1b3a4bStates p0b1b3a4bMoves p0b1b3a4bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1b3a4bRootAll_0 : treeBlock 0 8 p0b1b3a4bRootAt = true := by decide +kernel
theorem p0b1b3a4bRootAll : treeBlock 0 8 p0b1b3a4bRootAt = true := p0b1b3a4bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1b3a4bNodeAll_0 : treeBlock 0 1 p0b1b3a4bCheck = true := by decide +kernel
theorem p0b1b3a4bNodeAll : treeBlock 0 1 p0b1b3a4bCheck = true := p0b1b3a4bNodeAll_0
theorem p0b1b3a4bRoots : dagCheckRoots p0b1b3a4bMask p0b1b3a4bGoal none (dagKnownCloses p0b1b3a4bGoal p0b1b3a4bCuts) p0b1b3a4bWitnesses (dagRef 1 p0b1b3a4bStates p0b1b3a4bMoves p0b1b3a4bLinks 0) p0b1b3a4bStock 3 = true := p0b1b3a4bRootAll
theorem p0b1b3a4bKnown : Known p0b1b3a4bCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1b3a4bLower : Lower p0b1b3a4bMask p0b1b3a4bStock p0b1b3a4bGoal 4 := by
  apply lowerDag _ _ _ _ p0b1b3a4bAutos _ _ _ p0b1b3a4bKnown _ p0b1b3a4bRoots p0b1b3a4bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0b1b3aMask : Word := 0x880088008800880088008800880088
abbrev p0b1b3aGoal : Word := targetWord &&& p0b1b3aMask
def p0b1b3aStock := projectDAGStock p0b1b3aMask sBase [2, 4, 5, 6]
def p0b1b3aFact : Bound := (p0b1b3aMask,p0b1b3aStock,5,p0b1b3aGoal)
def p0b1b3aWitnesses := unpackWitnesses p0b1b3aStock [28211, 290343, 552471, 822791]
def p0b1b3aCuts : List Bound := [p0b1b3a4bFact]
def p0b1b3aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0b1b3aData : Forest := fun _ => (0,0)
def p0b1b3aStates := dagTrace p0b1b3aMask p0b1b3aStock 4 p0b1b3aData
def p0b1b3aMoveCert : List (DagMoveRecord 256) := []
def p0b1b3aMoves := dagMoves p0b1b3aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1b3aAutos : DagMovesOK p0b1b3aMask p0b1b3aGoal 256 p0b1b3aMoves := dagMovesOfCheck (by decide +kernel)
def p0b1b3aSample : DagSample := (0,0)
def p0b1b3aTags : Nat → List DagSignals := fun _ => []
def p0b1b3aCheck := dagCheckNode p0b1b3aMask p0b1b3aGoal none (dagKnownCloses p0b1b3aGoal p0b1b3aCuts) 0 p0b1b3aStates p0b1b3aMoves p0b1b3aLinks p0b1b3aSample p0b1b3aTags
def p0b1b3aRootAt (token : Nat) : Bool :=
  let s := rootState p0b1b3aStock 4 token
  !dagAllowedRoot p0b1b3aWitnesses s.2.1 || dagLocal p0b1b3aMask p0b1b3aGoal none (dagKnownCloses p0b1b3aGoal p0b1b3aCuts) s ||
  dagRef 0 p0b1b3aStates p0b1b3aMoves p0b1b3aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1b3aRootAll_0 : treeBlock 0 16 p0b1b3aRootAt = true := by decide +kernel
theorem p0b1b3aRootAll : treeBlock 0 16 p0b1b3aRootAt = true := p0b1b3aRootAll_0
theorem p0b1b3aNodeAll : treeBlock 0 0 p0b1b3aCheck = true := rfl
theorem p0b1b3aRoots : dagCheckRoots p0b1b3aMask p0b1b3aGoal none (dagKnownCloses p0b1b3aGoal p0b1b3aCuts) p0b1b3aWitnesses (dagRef 0 p0b1b3aStates p0b1b3aMoves p0b1b3aLinks 0) p0b1b3aStock 4 = true := p0b1b3aRootAll
theorem p0b1b3aKnown : Known p0b1b3aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1b3a4bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1b3aLower : Lower p0b1b3aMask p0b1b3aStock p0b1b3aGoal 5 := by
  apply lowerDag _ _ _ _ p0b1b3aAutos _ _ _ p0b1b3aKnown _ p0b1b3aRoots p0b1b3aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0b1b3aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0b3a4bMask : Word := 0xaa000000aa000000aa000000aa0000
abbrev p0b3a4bGoal : Word := targetWord &&& p0b3a4bMask
def p0b3a4bStock := projectDAGStock p0b3a4bMask sBase [1, 2, 5, 6]
def p0b3a4bFact : Bound := (p0b3a4bMask,p0b3a4bStock,4,p0b3a4bGoal)
def p0b3a4bWitnesses := unpackWitnesses p0b3a4bStock [289329, 551445, 829973]
def p0b3a4bCuts : List Bound := [p0b1a3a4bFact]
def p0b3a4bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0b3a4bData : Forest := fun _ => (0,0)
def p0b3a4bStates := dagTrace p0b3a4bMask p0b3a4bStock 3 p0b3a4bData
def p0b3a4bMoveCert : List (DagMoveRecord 256) := []
def p0b3a4bMoves := dagMoves p0b3a4bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b3a4bAutos : DagMovesOK p0b3a4bMask p0b3a4bGoal 256 p0b3a4bMoves := dagMovesOfCheck (by decide +kernel)
def p0b3a4bSample : DagSample := (0,0)
def p0b3a4bTags : Nat → List DagSignals := fun _ => []
def p0b3a4bCheck := dagCheckNode p0b3a4bMask p0b3a4bGoal none (dagKnownCloses p0b3a4bGoal p0b3a4bCuts) 0 p0b3a4bStates p0b3a4bMoves p0b3a4bLinks p0b3a4bSample p0b3a4bTags
def p0b3a4bRootAt (token : Nat) : Bool :=
  let s := rootState p0b3a4bStock 3 token
  !dagAllowedRoot p0b3a4bWitnesses s.2.1 || dagLocal p0b3a4bMask p0b3a4bGoal none (dagKnownCloses p0b3a4bGoal p0b3a4bCuts) s ||
  dagRef 0 p0b3a4bStates p0b3a4bMoves p0b3a4bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b3a4bRootAll_0 : treeBlock 0 16 p0b3a4bRootAt = true := by decide +kernel
theorem p0b3a4bRootAll : treeBlock 0 16 p0b3a4bRootAt = true := p0b3a4bRootAll_0
theorem p0b3a4bNodeAll : treeBlock 0 0 p0b3a4bCheck = true := rfl
theorem p0b3a4bRoots : dagCheckRoots p0b3a4bMask p0b3a4bGoal none (dagKnownCloses p0b3a4bGoal p0b3a4bCuts) p0b3a4bWitnesses (dagRef 0 p0b3a4bStates p0b3a4bMoves p0b3a4bLinks 0) p0b3a4bStock 3 = true := p0b3a4bRootAll
theorem p0b3a4bKnown : Known p0b3a4bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1a3a4bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b3a4bLower : Lower p0b3a4bMask p0b3a4bStock p0b3a4bGoal 4 := by
  apply lowerDag _ _ _ _ p0b3a4bAutos _ _ _ p0b3a4bKnown _ p0b3a4bRoots p0b3a4bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0b3a4bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0b3aMask : Word := 0xaa00aa00aa00aa00aa00aa00aa00aa
abbrev p0b3aGoal : Word := targetWord &&& p0b3aMask
def p0b3aStock := projectDAGStock p0b3aMask sBase [1, 2, 4, 5, 6]
def p0b3aFact : Bound := (p0b3aMask,p0b3aStock,7,p0b3aGoal)
def p0b3aWitnesses := unpackWitnesses p0b3aStock [50785, 289329, 551461, 813589, 1083909]
def p0b3aCuts : List Bound := [p0b1a3aFact, p0b3a5bFact, p0b1b3aFact, p0b3a4bFact, p0b1a3a4bFact]
def p0b3aLinks : DagLinks := dagLookupLinks 0x24489121d3870e0701 0x893c763c6c395c384337333323151314001f 7 3 12 4 0 4
def p0b3aData : Forest := fun i => decodeNode 3 15 0x49e563cb87270e099b9333262a4c5080f8 i
def p0b3aStates := dagTrace p0b3aMask p0b3aStock 6 p0b3aData
def p0b3aMoveCert : List (DagMoveRecord 256) := []
def p0b3aMoves := dagMoves p0b3aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b3aAutos : DagMovesOK p0b3aMask p0b3aGoal 256 p0b3aMoves := dagMovesOfCheck (by decide +kernel)
def p0b3aSample : DagSample := (0x189c44e63219144663198dcc2712198c4e373098c2a35209140a45,12)
def p0b3aTags := dagTraceTags p0b3aMask 12 (dagTagBases p0b3aStock 0xf6bdfc8d42975b8 0x26add88844157b0 12) 6 p0b3aData
def p0b3aCheck := dagCheckNode p0b3aMask p0b3aGoal none (dagKnownCloses p0b3aGoal p0b3aCuts) 9 p0b3aStates p0b3aMoves p0b3aLinks p0b3aSample p0b3aTags
def p0b3aRootAt (token : Nat) : Bool :=
  let s := rootState p0b3aStock 6 token
  !dagAllowedRoot p0b3aWitnesses s.2.1 || dagLocal p0b3aMask p0b3aGoal none (dagKnownCloses p0b3aGoal p0b3aCuts) s ||
  dagRef 9 p0b3aStates p0b3aMoves p0b3aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b3aRootAll_0 : treeBlock 0 32 p0b3aRootAt = true := by decide +kernel
theorem p0b3aRootAll : treeBlock 0 32 p0b3aRootAt = true := p0b3aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b3aNodeAll_0 : treeBlock 0 9 p0b3aCheck = true := by decide +kernel
theorem p0b3aNodeAll : treeBlock 0 9 p0b3aCheck = true := p0b3aNodeAll_0
theorem p0b3aRoots : dagCheckRoots p0b3aMask p0b3aGoal none (dagKnownCloses p0b3aGoal p0b3aCuts) p0b3aWitnesses (dagRef 9 p0b3aStates p0b3aMoves p0b3aLinks 0) p0b3aStock 6 = true := p0b3aRootAll
theorem p0b3aKnown : Known p0b3aCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1a3a4bLower) p0b3a4bLower) p0b1b3aLower) p0b3a5bLower) p0b1a3aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b3aLower : Lower p0b3aMask p0b3aStock p0b3aGoal 7 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p3aMask : Word := 0xff00ff00ff00ff00ff00ff00ff00ff
abbrev p3aGoal : Word := targetWord &&& p3aMask
def p3aStock := projectDAGStock p3aMask sBase [0, 1, 2, 4, 5, 6]
def p3aFact : Bound := (p3aMask,p3aStock,8,p3aGoal)
def p3aWitnesses := unpackWitnesses p3aStock [27188, 312416, 551473, 813605, 1075733, 1346053]
def p3aCuts : List Bound := [p0b3aFact]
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
theorem p3aKnown : Known p3aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b3aLower)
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

def p2bMask : Word := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0
abbrev p2bGoal : Word := targetWord &&& p2bMask
def p2bStock := projectDAGStock p2bMask sBase [0, 1, 3, 4, 5, 6]
def p2bFact : Bound := (p2bMask,p2bStock,8,p2bGoal)
def p2bWitnesses := unpackWitnesses p2bStock [27188, 302156, 555060, 813605, 1075733, 1346053]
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

def p0b1b2a4bMask : Word := 0x8080000080800000808000008080000
abbrev p0b1b2a4bGoal : Word := targetWord &&& p0b1b2a4bMask
def p0b1b2a4bStock := projectDAGStock p0b1b2a4bMask sBase [3, 5, 6]
def p0b1b2a4bFact : Bound := (p0b1b2a4bMask,p0b1b2a4bStock,4,p0b1b2a4bGoal)
def p0b1b2a4bWitnesses := unpackWitnesses p0b1b2a4bStock [30259, 292379, 570907]
def p0b1b2a4bCuts : List Bound := []
def p0b1b2a4bLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p0b1b2a4bData : Forest := fun i => decodeNode 1 4 0xe i
def p0b1b2a4bStates := dagTrace p0b1b2a4bMask p0b1b2a4bStock 3 p0b1b2a4bData
def p0b1b2a4bMoveCert : List (DagMoveRecord 256) := []
def p0b1b2a4bMoves := dagMoves p0b1b2a4bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1b2a4bAutos : DagMovesOK p0b1b2a4bMask p0b1b2a4bGoal 256 p0b1b2a4bMoves := dagMovesOfCheck (by decide +kernel)
def p0b1b2a4bSample : DagSample := (0x299cc365b198ec66732996c363b,6)
def p0b1b2a4bTags := dagTraceTags p0b1b2a4bMask 6 (dagTagBases p0b1b2a4bStock 0x36b5b 0x22311 6) 3 p0b1b2a4bData
def p0b1b2a4bCheck := dagCheckNode p0b1b2a4bMask p0b1b2a4bGoal none (dagKnownCloses p0b1b2a4bGoal p0b1b2a4bCuts) 1 p0b1b2a4bStates p0b1b2a4bMoves p0b1b2a4bLinks p0b1b2a4bSample p0b1b2a4bTags
def p0b1b2a4bRootAt (token : Nat) : Bool :=
  let s := rootState p0b1b2a4bStock 3 token
  !dagAllowedRoot p0b1b2a4bWitnesses s.2.1 || dagLocal p0b1b2a4bMask p0b1b2a4bGoal none (dagKnownCloses p0b1b2a4bGoal p0b1b2a4bCuts) s ||
  dagRef 1 p0b1b2a4bStates p0b1b2a4bMoves p0b1b2a4bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1b2a4bRootAll_0 : treeBlock 0 8 p0b1b2a4bRootAt = true := by decide +kernel
theorem p0b1b2a4bRootAll : treeBlock 0 8 p0b1b2a4bRootAt = true := p0b1b2a4bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1b2a4bNodeAll_0 : treeBlock 0 1 p0b1b2a4bCheck = true := by decide +kernel
theorem p0b1b2a4bNodeAll : treeBlock 0 1 p0b1b2a4bCheck = true := p0b1b2a4bNodeAll_0
theorem p0b1b2a4bRoots : dagCheckRoots p0b1b2a4bMask p0b1b2a4bGoal none (dagKnownCloses p0b1b2a4bGoal p0b1b2a4bCuts) p0b1b2a4bWitnesses (dagRef 1 p0b1b2a4bStates p0b1b2a4bMoves p0b1b2a4bLinks 0) p0b1b2a4bStock 3 = true := p0b1b2a4bRootAll
theorem p0b1b2a4bKnown : Known p0b1b2a4bCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1b2a4bLower : Lower p0b1b2a4bMask p0b1b2a4bStock p0b1b2a4bGoal 4 := by
  apply lowerDag _ _ _ _ p0b1b2a4bAutos _ _ _ p0b1b2a4bKnown _ p0b1b2a4bRoots p0b1b2a4bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0b2a4bMask : Word := 0xa0a00000a0a00000a0a00000a0a0000
abbrev p0b2a4bGoal : Word := targetWord &&& p0b2a4bMask
def p0b2a4bStock := projectDAGStock p0b2a4bMask sBase [1, 3, 5, 6]
def p0b2a4bFact : Bound := (p0b2a4bMask,p0b2a4bStock,5,p0b2a4bGoal)
def p0b2a4bWitnesses := unpackWitnesses p0b2a4bStock [46681, 291377, 553497, 833051]
def p0b2a4bCuts : List Bound := [p0b1b2a4bFact]
def p0b2a4bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0b2a4bData : Forest := fun _ => (0,0)
def p0b2a4bStates := dagTrace p0b2a4bMask p0b2a4bStock 4 p0b2a4bData
def p0b2a4bMoveCert : List (DagMoveRecord 256) := []
def p0b2a4bMoves := dagMoves p0b2a4bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b2a4bAutos : DagMovesOK p0b2a4bMask p0b2a4bGoal 256 p0b2a4bMoves := dagMovesOfCheck (by decide +kernel)
def p0b2a4bSample : DagSample := (0,0)
def p0b2a4bTags : Nat → List DagSignals := fun _ => []
def p0b2a4bCheck := dagCheckNode p0b2a4bMask p0b2a4bGoal none (dagKnownCloses p0b2a4bGoal p0b2a4bCuts) 0 p0b2a4bStates p0b2a4bMoves p0b2a4bLinks p0b2a4bSample p0b2a4bTags
def p0b2a4bRootAt (token : Nat) : Bool :=
  let s := rootState p0b2a4bStock 4 token
  !dagAllowedRoot p0b2a4bWitnesses s.2.1 || dagLocal p0b2a4bMask p0b2a4bGoal none (dagKnownCloses p0b2a4bGoal p0b2a4bCuts) s ||
  dagRef 0 p0b2a4bStates p0b2a4bMoves p0b2a4bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b2a4bRootAll_0 : treeBlock 0 16 p0b2a4bRootAt = true := by decide +kernel
theorem p0b2a4bRootAll : treeBlock 0 16 p0b2a4bRootAt = true := p0b2a4bRootAll_0
theorem p0b2a4bNodeAll : treeBlock 0 0 p0b2a4bCheck = true := rfl
theorem p0b2a4bRoots : dagCheckRoots p0b2a4bMask p0b2a4bGoal none (dagKnownCloses p0b2a4bGoal p0b2a4bCuts) p0b2a4bWitnesses (dagRef 0 p0b2a4bStates p0b2a4bMoves p0b2a4bLinks 0) p0b2a4bStock 4 = true := p0b2a4bRootAll
theorem p0b2a4bKnown : Known p0b2a4bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1b2a4bLower)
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
  · simp only [p0b2a4bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0b1b4bMask : Word := 0x88880000888800008888000088880000
abbrev p0b1b4bGoal : Word := targetWord &&& p0b1b4bMask
def p0b1b4bStock := projectDAGStock p0b1b4bMask sBase [2, 3, 5, 6]
def p0b1b4bFact : Bound := (p0b1b4bMask,p0b1b4bStock,5,p0b1b4bGoal)
def p0b1b4bWitnesses := unpackWitnesses p0b1b4bStock [28211, 292403, 552471, 830999]
def p0b1b4bCuts : List Bound := [p0b1b2a4bFact]
def p0b1b4bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0b1b4bData : Forest := fun _ => (0,0)
def p0b1b4bStates := dagTrace p0b1b4bMask p0b1b4bStock 4 p0b1b4bData
def p0b1b4bMoveCert : List (DagMoveRecord 256) := []
def p0b1b4bMoves := dagMoves p0b1b4bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1b4bAutos : DagMovesOK p0b1b4bMask p0b1b4bGoal 256 p0b1b4bMoves := dagMovesOfCheck (by decide +kernel)
def p0b1b4bSample : DagSample := (0,0)
def p0b1b4bTags : Nat → List DagSignals := fun _ => []
def p0b1b4bCheck := dagCheckNode p0b1b4bMask p0b1b4bGoal none (dagKnownCloses p0b1b4bGoal p0b1b4bCuts) 0 p0b1b4bStates p0b1b4bMoves p0b1b4bLinks p0b1b4bSample p0b1b4bTags
def p0b1b4bRootAt (token : Nat) : Bool :=
  let s := rootState p0b1b4bStock 4 token
  !dagAllowedRoot p0b1b4bWitnesses s.2.1 || dagLocal p0b1b4bMask p0b1b4bGoal none (dagKnownCloses p0b1b4bGoal p0b1b4bCuts) s ||
  dagRef 0 p0b1b4bStates p0b1b4bMoves p0b1b4bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1b4bRootAll_0 : treeBlock 0 16 p0b1b4bRootAt = true := by decide +kernel
theorem p0b1b4bRootAll : treeBlock 0 16 p0b1b4bRootAt = true := p0b1b4bRootAll_0
theorem p0b1b4bNodeAll : treeBlock 0 0 p0b1b4bCheck = true := rfl
theorem p0b1b4bRoots : dagCheckRoots p0b1b4bMask p0b1b4bGoal none (dagKnownCloses p0b1b4bGoal p0b1b4bCuts) p0b1b4bWitnesses (dagRef 0 p0b1b4bStates p0b1b4bMoves p0b1b4bLinks 0) p0b1b4bStock 4 = true := p0b1b4bRootAll
theorem p0b1b4bKnown : Known p0b1b4bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1b2a4bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b1b4bLower : Lower p0b1b4bMask p0b1b4bStock p0b1b4bGoal 5 := by
  apply lowerDag _ _ _ _ p0b1b4bAutos _ _ _ p0b1b4bKnown _ p0b1b4bRoots p0b1b4bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0b1b4bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0b4bMask : Word := 0xaaaa0000aaaa0000aaaa0000aaaa0000
abbrev p0b4bGoal : Word := targetWord &&& p0b4bMask
def p0b4bStock := projectDAGStock p0b4bMask sBase [1, 2, 3, 5, 6]
def p0b4bFact : Bound := (p0b4bMask,p0b4bStock,7,p0b4bGoal)
def p0b4bWitnesses := unpackWitnesses p0b4bStock [46681, 289329, 553521, 813589, 1092117]
def p0b4bCuts : List Bound := [p0b1a4bFact, p0b2a4bFact, p0b1b4bFact, p0b3a4bFact, p0b1a3a4bFact]
def p0b4bLinks : DagLinks := dagLookupLinks 0x2448912243a70e0701 0x862873286c395c3849373933292d192c001f 7 3 12 4 0 4
def p0b4bData : Forest := fun i => decodeNode 3 15 0x3144328987270e0c9b9933325a64b080f8 i
def p0b4bStates := dagTrace p0b4bMask p0b4bStock 6 p0b4bData
def p0b4bMoveCert : List (DagMoveRecord 256) := []
def p0b4bMoves := dagMoves p0b4bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b4bAutos : DagMovesOK p0b4bMask p0b4bGoal 256 p0b4bMoves := dagMovesOfCheck (by decide +kernel)
def p0b4bSample : DagSample := (0x299cc6239189c4b2392996cb25d2c96c363b0d96ca657198e462350a9542a35,14)
def p0b4bTags := dagTraceTags p0b4bMask 14 (dagTagBases p0b4bStock 0x2bb2f1357e8045e2f0 0x279060305e0000e278 14) 6 p0b4bData
def p0b4bCheck := dagCheckNode p0b4bMask p0b4bGoal none (dagKnownCloses p0b4bGoal p0b4bCuts) 9 p0b4bStates p0b4bMoves p0b4bLinks p0b4bSample p0b4bTags
def p0b4bRootAt (token : Nat) : Bool :=
  let s := rootState p0b4bStock 6 token
  !dagAllowedRoot p0b4bWitnesses s.2.1 || dagLocal p0b4bMask p0b4bGoal none (dagKnownCloses p0b4bGoal p0b4bCuts) s ||
  dagRef 9 p0b4bStates p0b4bMoves p0b4bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b4bRootAll_0 : treeBlock 0 32 p0b4bRootAt = true := by decide +kernel
theorem p0b4bRootAll : treeBlock 0 32 p0b4bRootAt = true := p0b4bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b4bNodeAll_0 : treeBlock 0 9 p0b4bCheck = true := by decide +kernel
theorem p0b4bNodeAll : treeBlock 0 9 p0b4bCheck = true := p0b4bNodeAll_0
theorem p0b4bRoots : dagCheckRoots p0b4bMask p0b4bGoal none (dagKnownCloses p0b4bGoal p0b4bCuts) p0b4bWitnesses (dagRef 9 p0b4bStates p0b4bMoves p0b4bLinks 0) p0b4bStock 6 = true := p0b4bRootAll
theorem p0b4bKnown : Known p0b4bCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1a3a4bLower) p0b3a4bLower) p0b1b4bLower) p0b2a4bLower) p0b1a4bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b4bLower : Lower p0b4bMask p0b4bStock p0b4bGoal 7 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p4bMask : Word := 0xffff0000ffff0000ffff0000ffff0000
abbrev p4bGoal : Word := targetWord &&& p4bMask
def p4bStock := projectDAGStock p4bMask sBase [0, 1, 2, 3, 5, 6]
def p4bFact : Bound := (p4bMask,p4bStock,8,p4bGoal)
def p4bWitnesses := unpackWitnesses p4bStock [27188, 308312, 551473, 815152, 1075733, 1354261]
def p4bCuts : List Bound := [p0b4bFact]
def p4bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p4bData : Forest := fun _ => (0,0)
def p4bStates := dagTrace p4bMask p4bStock 7 p4bData
def p4bMoveCert : List (DagMoveRecord 256) := []
def p4bMoves := dagMoves p4bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4bAutos : DagMovesOK p4bMask p4bGoal 256 p4bMoves := dagMovesOfCheck (by decide +kernel)
def p4bSample : DagSample := (0,0)
def p4bTags : Nat → List DagSignals := fun _ => []
def p4bCheck := dagCheckNode p4bMask p4bGoal none (dagKnownCloses p4bGoal p4bCuts) 0 p4bStates p4bMoves p4bLinks p4bSample p4bTags
def p4bRootAt (token : Nat) : Bool :=
  let s := rootState p4bStock 7 token
  !dagAllowedRoot p4bWitnesses s.2.1 || dagLocal p4bMask p4bGoal none (dagKnownCloses p4bGoal p4bCuts) s ||
  dagRef 0 p4bStates p4bMoves p4bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4bRootAll_0 : treeBlock 0 64 p4bRootAt = true := by decide +kernel
theorem p4bRootAll : treeBlock 0 64 p4bRootAt = true := p4bRootAll_0
theorem p4bNodeAll : treeBlock 0 0 p4bCheck = true := rfl
theorem p4bRoots : dagCheckRoots p4bMask p4bGoal none (dagKnownCloses p4bGoal p4bCuts) p4bWitnesses (dagRef 0 p4bStates p4bMoves p4bLinks 0) p4bStock 7 = true := p4bRootAll
theorem p4bKnown : Known p4bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b4bLower)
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
    rcases h with rfl <;> decide +kernel

def p0bMask : Word := 0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa
abbrev p0bGoal : Word := targetWord &&& p0bMask
def p0bStock := projectDAGStock p0bMask sBase [1, 2, 3, 4, 5, 6]
def p0bFact : Bound := (p0bMask,p0bStock,8,p0bGoal)
def p0bWitnesses := unpackWitnesses p0bStock [38473, 289329, 553521, 813605, 1075733, 1346053]
def p0bCuts : List Bound := [p0b3aFact]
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
theorem p0bKnown : Known p0bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b3aLower)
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

def p0b5bMask : Word := 0xaaaaaaaa00000000aaaaaaaa00000000
abbrev p0b5bGoal : Word := targetWord &&& p0b5bMask
def p0b5bStock := projectDAGStock p0b5bMask sBase [1, 2, 3, 4, 6]
def p0b5bFact : Bound := (p0b5bMask,p0b5bStock,6,p0b5bGoal)
def p0b5bWitnesses := unpackWitnesses p0b5bStock [50785, 289329, 553521, 813605, 1099299]
def p0b5bCuts : List Bound := [p0b1a5bFact]
def p0b5bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0b5bData : Forest := fun _ => (0,0)
def p0b5bStates := dagTrace p0b5bMask p0b5bStock 5 p0b5bData
def p0b5bMoveCert : List (DagMoveRecord 256) := []
def p0b5bMoves := dagMoves p0b5bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b5bAutos : DagMovesOK p0b5bMask p0b5bGoal 256 p0b5bMoves := dagMovesOfCheck (by decide +kernel)
def p0b5bSample : DagSample := (0,0)
def p0b5bTags : Nat → List DagSignals := fun _ => []
def p0b5bCheck := dagCheckNode p0b5bMask p0b5bGoal none (dagKnownCloses p0b5bGoal p0b5bCuts) 0 p0b5bStates p0b5bMoves p0b5bLinks p0b5bSample p0b5bTags
def p0b5bRootAt (token : Nat) : Bool :=
  let s := rootState p0b5bStock 5 token
  !dagAllowedRoot p0b5bWitnesses s.2.1 || dagLocal p0b5bMask p0b5bGoal none (dagKnownCloses p0b5bGoal p0b5bCuts) s ||
  dagRef 0 p0b5bStates p0b5bMoves p0b5bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b5bRootAll_0 : treeBlock 0 32 p0b5bRootAt = true := by decide +kernel
theorem p0b5bRootAll : treeBlock 0 32 p0b5bRootAt = true := p0b5bRootAll_0
theorem p0b5bNodeAll : treeBlock 0 0 p0b5bCheck = true := rfl
theorem p0b5bRoots : dagCheckRoots p0b5bMask p0b5bGoal none (dagKnownCloses p0b5bGoal p0b5bCuts) p0b5bWitnesses (dagRef 0 p0b5bStates p0b5bMoves p0b5bLinks 0) p0b5bStock 5 = true := p0b5bRootAll
theorem p0b5bKnown : Known p0b5bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1a5bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0b5bLower : Lower p0b5bMask p0b5bStock p0b5bGoal 6 := by
  apply lowerDag _ _ _ _ p0b5bAutos _ _ _ p0b5bKnown _ p0b5bRoots p0b5bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0b5bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p5bMask : Word := 0xffffffff00000000ffffffff00000000
abbrev p5bGoal : Word := targetWord &&& p5bMask
def p5bStock := projectDAGStock p5bMask sBase [0, 1, 2, 3, 4, 6]
def p5bFact : Bound := (p5bMask,p5bStock,7,p5bGoal)
def p5bWitnesses := unpackWitnesses p5bStock [27188, 312416, 551473, 815152, 1075749, 1360930]
def p5bCuts : List Bound := [p0b5bFact]
def p5bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p5bData : Forest := fun _ => (0,0)
def p5bStates := dagTrace p5bMask p5bStock 6 p5bData
def p5bMoveCert : List (DagMoveRecord 256) := []
def p5bMoves := dagMoves p5bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5bAutos : DagMovesOK p5bMask p5bGoal 256 p5bMoves := dagMovesOfCheck (by decide +kernel)
def p5bSample : DagSample := (0,0)
def p5bTags : Nat → List DagSignals := fun _ => []
def p5bCheck := dagCheckNode p5bMask p5bGoal none (dagKnownCloses p5bGoal p5bCuts) 0 p5bStates p5bMoves p5bLinks p5bSample p5bTags
def p5bRootAt (token : Nat) : Bool :=
  let s := rootState p5bStock 6 token
  !dagAllowedRoot p5bWitnesses s.2.1 || dagLocal p5bMask p5bGoal none (dagKnownCloses p5bGoal p5bCuts) s ||
  dagRef 0 p5bStates p5bMoves p5bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5bRootAll_0 : treeBlock 0 64 p5bRootAt = true := by decide +kernel
theorem p5bRootAll : treeBlock 0 64 p5bRootAt = true := p5bRootAll_0
theorem p5bNodeAll : treeBlock 0 0 p5bCheck = true := rfl
theorem p5bRoots : dagCheckRoots p5bMask p5bGoal none (dagKnownCloses p5bGoal p5bCuts) p5bWitnesses (dagRef 0 p5bStates p5bMoves p5bLinks 0) p5bStock 6 = true := p5bRootAll
theorem p5bKnown : Known p5bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b5bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5bLower : Lower p5bMask p5bStock p5bGoal 7 := by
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

def p2b3a5bMask : Word := 0xf000f00000000000f000f000000000
abbrev p2b3a5bGoal : Word := targetWord &&& p2b3a5bMask
def p2b3a5bStock := projectDAGStock p2b3a5bMask sBase [0, 1, 4, 6]
def p2b3a5bFact : Bound := (p2b3a5bMask,p2b3a5bStock,5,p2b3a5bGoal)
def p2b3a5bWitnesses := unpackWitnesses p2b3a5bStock [27188, 314468, 551461, 838181]
def p2b3a5bCuts : List Bound := [p1a2b3a5bFact]
def p2b3a5bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p2b3a5bData : Forest := fun _ => (0,0)
def p2b3a5bStates := dagTrace p2b3a5bMask p2b3a5bStock 4 p2b3a5bData
def p2b3a5bMoveCert : List (DagMoveRecord 256) := []
def p2b3a5bMoves := dagMoves p2b3a5bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b3a5bAutos : DagMovesOK p2b3a5bMask p2b3a5bGoal 256 p2b3a5bMoves := dagMovesOfCheck (by decide +kernel)
def p2b3a5bSample : DagSample := (0,0)
def p2b3a5bTags : Nat → List DagSignals := fun _ => []
def p2b3a5bCheck := dagCheckNode p2b3a5bMask p2b3a5bGoal none (dagKnownCloses p2b3a5bGoal p2b3a5bCuts) 0 p2b3a5bStates p2b3a5bMoves p2b3a5bLinks p2b3a5bSample p2b3a5bTags
def p2b3a5bRootAt (token : Nat) : Bool :=
  let s := rootState p2b3a5bStock 4 token
  !dagAllowedRoot p2b3a5bWitnesses s.2.1 || dagLocal p2b3a5bMask p2b3a5bGoal none (dagKnownCloses p2b3a5bGoal p2b3a5bCuts) s ||
  dagRef 0 p2b3a5bStates p2b3a5bMoves p2b3a5bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b3a5bRootAll_0 : treeBlock 0 16 p2b3a5bRootAt = true := by decide +kernel
theorem p2b3a5bRootAll : treeBlock 0 16 p2b3a5bRootAt = true := p2b3a5bRootAll_0
theorem p2b3a5bNodeAll : treeBlock 0 0 p2b3a5bCheck = true := rfl
theorem p2b3a5bRoots : dagCheckRoots p2b3a5bMask p2b3a5bGoal none (dagKnownCloses p2b3a5bGoal p2b3a5bCuts) p2b3a5bWitnesses (dagRef 0 p2b3a5bStates p2b3a5bMoves p2b3a5bLinks 0) p2b3a5bStock 4 = true := p2b3a5bRootAll
theorem p2b3a5bKnown : Known p2b3a5bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p1a2b3a5bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b3a5bLower : Lower p2b3a5bMask p2b3a5bStock p2b3a5bGoal 5 := by
  apply lowerDag _ _ _ _ p2b3a5bAutos _ _ _ p2b3a5bKnown _ p2b3a5bRoots p2b3a5bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p2b3a5bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p1b2b3a4bMask : Word := 0xc0000000c0000000c0000000c00000
abbrev p1b2b3a4bGoal : Word := targetWord &&& p1b2b3a4bMask
def p1b2b3a4bStock := projectDAGStock p1b2b3a4bMask sBase [0, 5, 6]
def p1b2b3a4bFact : Bound := (p1b2b3a4bMask,p1b2b3a4bStock,4,p1b2b3a4bGoal)
def p1b2b3a4bWitnesses := unpackWitnesses p1b2b3a4bStock [28214, 290327, 568855]
def p1b2b3a4bCuts : List Bound := []
def p1b2b3a4bLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p1b2b3a4bData : Forest := fun i => decodeNode 1 4 0xe i
def p1b2b3a4bStates := dagTrace p1b2b3a4bMask p1b2b3a4bStock 3 p1b2b3a4bData
def p1b2b3a4bMoveCert : List (DagMoveRecord 256) := []
def p1b2b3a4bMoves := dagMoves p1b2b3a4bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b2b3a4bAutos : DagMovesOK p1b2b3a4bMask p1b2b3a4bGoal 256 p1b2b3a4bMoves := dagMovesOfCheck (by decide +kernel)
def p1b2b3a4bSample : DagSample := (0x2b1d82e571b0dc6c762b15c2e37,6)
def p1b2b3a4bTags := dagTraceTags p1b2b3a4bMask 6 (dagTagBases p1b2b3a4bStock 0x36b5b 0x22311 6) 3 p1b2b3a4bData
def p1b2b3a4bCheck := dagCheckNode p1b2b3a4bMask p1b2b3a4bGoal none (dagKnownCloses p1b2b3a4bGoal p1b2b3a4bCuts) 1 p1b2b3a4bStates p1b2b3a4bMoves p1b2b3a4bLinks p1b2b3a4bSample p1b2b3a4bTags
def p1b2b3a4bRootAt (token : Nat) : Bool :=
  let s := rootState p1b2b3a4bStock 3 token
  !dagAllowedRoot p1b2b3a4bWitnesses s.2.1 || dagLocal p1b2b3a4bMask p1b2b3a4bGoal none (dagKnownCloses p1b2b3a4bGoal p1b2b3a4bCuts) s ||
  dagRef 1 p1b2b3a4bStates p1b2b3a4bMoves p1b2b3a4bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b2b3a4bRootAll_0 : treeBlock 0 8 p1b2b3a4bRootAt = true := by decide +kernel
theorem p1b2b3a4bRootAll : treeBlock 0 8 p1b2b3a4bRootAt = true := p1b2b3a4bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b2b3a4bNodeAll_0 : treeBlock 0 1 p1b2b3a4bCheck = true := by decide +kernel
theorem p1b2b3a4bNodeAll : treeBlock 0 1 p1b2b3a4bCheck = true := p1b2b3a4bNodeAll_0
theorem p1b2b3a4bRoots : dagCheckRoots p1b2b3a4bMask p1b2b3a4bGoal none (dagKnownCloses p1b2b3a4bGoal p1b2b3a4bCuts) p1b2b3a4bWitnesses (dagRef 1 p1b2b3a4bStates p1b2b3a4bMoves p1b2b3a4bLinks 0) p1b2b3a4bStock 3 = true := p1b2b3a4bRootAll
theorem p1b2b3a4bKnown : Known p1b2b3a4bCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b2b3a4bLower : Lower p1b2b3a4bMask p1b2b3a4bStock p1b2b3a4bGoal 4 := by
  apply lowerDag _ _ _ _ p1b2b3a4bAutos _ _ _ p1b2b3a4bKnown _ p1b2b3a4bRoots p1b2b3a4bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p1b2b3aMask : Word := 0xc000c000c000c000c000c000c000c0
abbrev p1b2b3aGoal : Word := targetWord &&& p1b2b3aMask
def p1b2b3aStock := projectDAGStock p1b2b3aMask sBase [0, 4, 5, 6]
def p1b2b3aFact : Bound := (p1b2b3aMask,p1b2b3aStock,5,p1b2b3aGoal)
def p1b2b3aWitnesses := unpackWitnesses p1b2b3aStock [28214, 290343, 552471, 822791]
def p1b2b3aCuts : List Bound := [p1b2b3a4bFact]
def p1b2b3aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p1b2b3aData : Forest := fun _ => (0,0)
def p1b2b3aStates := dagTrace p1b2b3aMask p1b2b3aStock 4 p1b2b3aData
def p1b2b3aMoveCert : List (DagMoveRecord 256) := []
def p1b2b3aMoves := dagMoves p1b2b3aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b2b3aAutos : DagMovesOK p1b2b3aMask p1b2b3aGoal 256 p1b2b3aMoves := dagMovesOfCheck (by decide +kernel)
def p1b2b3aSample : DagSample := (0,0)
def p1b2b3aTags : Nat → List DagSignals := fun _ => []
def p1b2b3aCheck := dagCheckNode p1b2b3aMask p1b2b3aGoal none (dagKnownCloses p1b2b3aGoal p1b2b3aCuts) 0 p1b2b3aStates p1b2b3aMoves p1b2b3aLinks p1b2b3aSample p1b2b3aTags
def p1b2b3aRootAt (token : Nat) : Bool :=
  let s := rootState p1b2b3aStock 4 token
  !dagAllowedRoot p1b2b3aWitnesses s.2.1 || dagLocal p1b2b3aMask p1b2b3aGoal none (dagKnownCloses p1b2b3aGoal p1b2b3aCuts) s ||
  dagRef 0 p1b2b3aStates p1b2b3aMoves p1b2b3aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b2b3aRootAll_0 : treeBlock 0 16 p1b2b3aRootAt = true := by decide +kernel
theorem p1b2b3aRootAll : treeBlock 0 16 p1b2b3aRootAt = true := p1b2b3aRootAll_0
theorem p1b2b3aNodeAll : treeBlock 0 0 p1b2b3aCheck = true := rfl
theorem p1b2b3aRoots : dagCheckRoots p1b2b3aMask p1b2b3aGoal none (dagKnownCloses p1b2b3aGoal p1b2b3aCuts) p1b2b3aWitnesses (dagRef 0 p1b2b3aStates p1b2b3aMoves p1b2b3aLinks 0) p1b2b3aStock 4 = true := p1b2b3aRootAll
theorem p1b2b3aKnown : Known p1b2b3aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p1b2b3a4bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b2b3aLower : Lower p1b2b3aMask p1b2b3aStock p1b2b3aGoal 5 := by
  apply lowerDag _ _ _ _ p1b2b3aAutos _ _ _ p1b2b3aKnown _ p1b2b3aRoots p1b2b3aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p1b2b3aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p2b3a4bMask : Word := 0xf0000000f0000000f0000000f00000
abbrev p2b3a4bGoal : Word := targetWord &&& p2b3a4bMask
def p2b3a4bStock := projectDAGStock p2b3a4bMask sBase [0, 1, 5, 6]
def p2b3a4bFact : Bound := (p2b3a4bMask,p2b3a4bStock,4,p2b3a4bGoal)
def p2b3a4bWitnesses := unpackWitnesses p2b3a4bStock [27188, 551445, 829973]
def p2b3a4bCuts : List Bound := [p1a2b3a4bFact]
def p2b3a4bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p2b3a4bData : Forest := fun _ => (0,0)
def p2b3a4bStates := dagTrace p2b3a4bMask p2b3a4bStock 3 p2b3a4bData
def p2b3a4bMoveCert : List (DagMoveRecord 256) := []
def p2b3a4bMoves := dagMoves p2b3a4bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b3a4bAutos : DagMovesOK p2b3a4bMask p2b3a4bGoal 256 p2b3a4bMoves := dagMovesOfCheck (by decide +kernel)
def p2b3a4bSample : DagSample := (0,0)
def p2b3a4bTags : Nat → List DagSignals := fun _ => []
def p2b3a4bCheck := dagCheckNode p2b3a4bMask p2b3a4bGoal none (dagKnownCloses p2b3a4bGoal p2b3a4bCuts) 0 p2b3a4bStates p2b3a4bMoves p2b3a4bLinks p2b3a4bSample p2b3a4bTags
def p2b3a4bRootAt (token : Nat) : Bool :=
  let s := rootState p2b3a4bStock 3 token
  !dagAllowedRoot p2b3a4bWitnesses s.2.1 || dagLocal p2b3a4bMask p2b3a4bGoal none (dagKnownCloses p2b3a4bGoal p2b3a4bCuts) s ||
  dagRef 0 p2b3a4bStates p2b3a4bMoves p2b3a4bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b3a4bRootAll_0 : treeBlock 0 16 p2b3a4bRootAt = true := by decide +kernel
theorem p2b3a4bRootAll : treeBlock 0 16 p2b3a4bRootAt = true := p2b3a4bRootAll_0
theorem p2b3a4bNodeAll : treeBlock 0 0 p2b3a4bCheck = true := rfl
theorem p2b3a4bRoots : dagCheckRoots p2b3a4bMask p2b3a4bGoal none (dagKnownCloses p2b3a4bGoal p2b3a4bCuts) p2b3a4bWitnesses (dagRef 0 p2b3a4bStates p2b3a4bMoves p2b3a4bLinks 0) p2b3a4bStock 3 = true := p2b3a4bRootAll
theorem p2b3a4bKnown : Known p2b3a4bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p1a2b3a4bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b3a4bLower : Lower p2b3a4bMask p2b3a4bStock p2b3a4bGoal 4 := by
  apply lowerDag _ _ _ _ p2b3a4bAutos _ _ _ p2b3a4bKnown _ p2b3a4bRoots p2b3a4bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p2b3a4bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p2b3aMask : Word := 0xf000f000f000f000f000f000f000f0
abbrev p2b3aGoal : Word := targetWord &&& p2b3aMask
def p2b3aStock := projectDAGStock p2b3aMask sBase [0, 1, 4, 5, 6]
def p2b3aFact : Bound := (p2b3aMask,p2b3aStock,7,p2b3aGoal)
def p2b3aWitnesses := unpackWitnesses p2b3aStock [27188, 314468, 551461, 813589, 1083909]
def p2b3aCuts : List Bound := [p1a2b3aFact, p2b3a5bFact, p1b2b3aFact, p2b3a4bFact, p1a2b3a4bFact]
def p2b3aLinks : DagLinks := dagLookupLinks 0x24489121d3870e0701 0x893c763c6c395c384037303320091008001f 7 3 12 4 0 4
def p2b3aData : Forest := fun i => decodeNode 3 15 0x49e563cb87270e081b90332012402080f8 i
def p2b3aStates := dagTrace p2b3aMask p2b3aStock 6 p2b3aData
def p2b3aMoveCert : List (DagMoveRecord 256) := []
def p2b3aMoves := dagMoves p2b3aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b3aAutos : DagMovesOK p2b3aMask p2b3aGoal 256 p2b3aMoves := dagMovesOfCheck (by decide +kernel)
def p2b3aSample : DagSample := (0x1a1d04e66231144c661b0dcc874231984e37321982a35221140a45,12)
def p2b3aTags := dagTraceTags p2b3aMask 12 (dagTagBases p2b3aStock 0xf6bdfc8d45b8297 0x26add88847b0415 12) 6 p2b3aData
def p2b3aCheck := dagCheckNode p2b3aMask p2b3aGoal none (dagKnownCloses p2b3aGoal p2b3aCuts) 9 p2b3aStates p2b3aMoves p2b3aLinks p2b3aSample p2b3aTags
def p2b3aRootAt (token : Nat) : Bool :=
  let s := rootState p2b3aStock 6 token
  !dagAllowedRoot p2b3aWitnesses s.2.1 || dagLocal p2b3aMask p2b3aGoal none (dagKnownCloses p2b3aGoal p2b3aCuts) s ||
  dagRef 9 p2b3aStates p2b3aMoves p2b3aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b3aRootAll_0 : treeBlock 0 32 p2b3aRootAt = true := by decide +kernel
theorem p2b3aRootAll : treeBlock 0 32 p2b3aRootAt = true := p2b3aRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b3aNodeAll_0 : treeBlock 0 9 p2b3aCheck = true := by decide +kernel
theorem p2b3aNodeAll : treeBlock 0 9 p2b3aCheck = true := p2b3aNodeAll_0
theorem p2b3aRoots : dagCheckRoots p2b3aMask p2b3aGoal none (dagKnownCloses p2b3aGoal p2b3aCuts) p2b3aWitnesses (dagRef 9 p2b3aStates p2b3aMoves p2b3aLinks 0) p2b3aStock 6 = true := p2b3aRootAll
theorem p2b3aKnown : Known p2b3aCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p1a2b3a4bLower) p2b3a4bLower) p1b2b3aLower) p2b3a5bLower) p1a2b3aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b3aLower : Lower p2b3aMask p2b3aStock p2b3aGoal 7 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def p0a2a6bMask : Word := 0x5050505050505050000000000000000
abbrev p0a2a6bGoal : Word := targetWord &&& p0a2a6bMask
def p0a2a6bStock := projectDAGStock p0a2a6bMask sBase [1, 3, 4, 5]
def p0a2a6bFact : Bound := (p0a2a6bMask,p0a2a6bStock,4,p0a2a6bGoal)
def p0a2a6bWitnesses := unpackWitnesses p0a2a6bStock [37960, 300098, 581728, 836674]
def p0a2a6bCuts : List Bound := []
def p0a2a6bLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p0a2a6bData : Forest := fun i => decodeNode 1 5 0x1e i
def p0a2a6bStates := dagTrace p0a2a6bMask p0a2a6bStock 3 p0a2a6bData
def p0a2a6bMoveCert : List (DagMoveRecord 256) := []
def p0a2a6bMoves := dagMoves p0a2a6bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a6bAutos : DagMovesOK p0a2a6bMask p0a2a6bGoal 256 p0a2a6bMoves := dagMovesOfCheck (by decide +kernel)
def p0a2a6bSample : DagSample := (0xb07030188a4622c128a44a,5)
def p0a2a6bTags := dagTraceTags p0a2a6bMask 5 (dagTagBases p0a2a6bStock 0xe406f 0x45e45 5) 3 p0a2a6bData
def p0a2a6bCheck := dagCheckNode p0a2a6bMask p0a2a6bGoal none (dagKnownCloses p0a2a6bGoal p0a2a6bCuts) 1 p0a2a6bStates p0a2a6bMoves p0a2a6bLinks p0a2a6bSample p0a2a6bTags
def p0a2a6bRootAt (token : Nat) : Bool :=
  let s := rootState p0a2a6bStock 3 token
  !dagAllowedRoot p0a2a6bWitnesses s.2.1 || dagLocal p0a2a6bMask p0a2a6bGoal none (dagKnownCloses p0a2a6bGoal p0a2a6bCuts) s ||
  dagRef 1 p0a2a6bStates p0a2a6bMoves p0a2a6bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a6bRootAll_0 : treeBlock 0 16 p0a2a6bRootAt = true := by decide +kernel
theorem p0a2a6bRootAll : treeBlock 0 16 p0a2a6bRootAt = true := p0a2a6bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a6bNodeAll_0 : treeBlock 0 1 p0a2a6bCheck = true := by decide +kernel
theorem p0a2a6bNodeAll : treeBlock 0 1 p0a2a6bCheck = true := p0a2a6bNodeAll_0
theorem p0a2a6bRoots : dagCheckRoots p0a2a6bMask p0a2a6bGoal none (dagKnownCloses p0a2a6bGoal p0a2a6bCuts) p0a2a6bWitnesses (dagRef 1 p0a2a6bStates p0a2a6bMoves p0a2a6bLinks 0) p0a2a6bStock 3 = true := p0a2a6bRootAll
theorem p0a2a6bKnown : Known p0a2a6bCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a6bLower : Lower p0a2a6bMask p0a2a6bStock p0a2a6bGoal 4 := by
  apply lowerDag _ _ _ _ p0a2a6bAutos _ _ _ p0a2a6bKnown _ p0a2a6bRoots p0a2a6bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def p0a6bMask : Word := 0x55555555555555550000000000000000
abbrev p0a6bGoal : Word := targetWord &&& p0a6bMask
def p0a6bStock := projectDAGStock p0a6bMask sBase [1, 2, 3, 4, 5]
def p0a6bFact : Bound := (p0a6bMask,p0a6bStock,5,p0a6bGoal)
def p0a6bWitnesses := unpackWitnesses p0a6bStock [37960, 309336, 562242, 833612, 1098818]
def p0a6bCuts : List Bound := [p0a2a6bFact]
def p0a6bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a6bData : Forest := fun _ => (0,0)
def p0a6bStates := dagTrace p0a6bMask p0a6bStock 4 p0a6bData
def p0a6bMoveCert : List (DagMoveRecord 256) := []
def p0a6bMoves := dagMoves p0a6bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a6bAutos : DagMovesOK p0a6bMask p0a6bGoal 256 p0a6bMoves := dagMovesOfCheck (by decide +kernel)
def p0a6bSample : DagSample := (0,0)
def p0a6bTags : Nat → List DagSignals := fun _ => []
def p0a6bCheck := dagCheckNode p0a6bMask p0a6bGoal none (dagKnownCloses p0a6bGoal p0a6bCuts) 0 p0a6bStates p0a6bMoves p0a6bLinks p0a6bSample p0a6bTags
def p0a6bRootAt (token : Nat) : Bool :=
  let s := rootState p0a6bStock 4 token
  !dagAllowedRoot p0a6bWitnesses s.2.1 || dagLocal p0a6bMask p0a6bGoal none (dagKnownCloses p0a6bGoal p0a6bCuts) s ||
  dagRef 0 p0a6bStates p0a6bMoves p0a6bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a6bRootAll_0 : treeBlock 0 32 p0a6bRootAt = true := by decide +kernel
theorem p0a6bRootAll : treeBlock 0 32 p0a6bRootAt = true := p0a6bRootAll_0
theorem p0a6bNodeAll : treeBlock 0 0 p0a6bCheck = true := rfl
theorem p0a6bRoots : dagCheckRoots p0a6bMask p0a6bGoal none (dagKnownCloses p0a6bGoal p0a6bCuts) p0a6bWitnesses (dagRef 0 p0a6bStates p0a6bMoves p0a6bLinks 0) p0a6bStock 4 = true := p0a6bRootAll
theorem p0a6bKnown : Known p0a6bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a6bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a6bLower : Lower p0a6bMask p0a6bStock p0a6bGoal 5 := by
  apply lowerDag _ _ _ _ p0a6bAutos _ _ _ p0a6bKnown _ p0a6bRoots p0a6bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a6bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p3b6bMask : Word := 0xff00ff00ff00ff000000000000000000
abbrev p3b6bGoal : Word := targetWord &&& p3b6bMask
def p3b6bStock := projectDAGStock p3b6bMask sBase [0, 1, 2, 4, 5]
def p3b6bFact : Bound := (p3b6bMask,p3b6bStock,5,p3b6bGoal)
def p3b6bWitnesses := unpackWitnesses p3b6bStock [39500, 300104, 563785, 833612, 1110104]
def p3b6bCuts : List Bound := [p1a3b6bFact]
def p3b6bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p3b6bData : Forest := fun _ => (0,0)
def p3b6bStates := dagTrace p3b6bMask p3b6bStock 4 p3b6bData
def p3b6bMoveCert : List (DagMoveRecord 256) := []
def p3b6bMoves := dagMoves p3b6bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b6bAutos : DagMovesOK p3b6bMask p3b6bGoal 256 p3b6bMoves := dagMovesOfCheck (by decide +kernel)
def p3b6bSample : DagSample := (0,0)
def p3b6bTags : Nat → List DagSignals := fun _ => []
def p3b6bCheck := dagCheckNode p3b6bMask p3b6bGoal none (dagKnownCloses p3b6bGoal p3b6bCuts) 0 p3b6bStates p3b6bMoves p3b6bLinks p3b6bSample p3b6bTags
def p3b6bRootAt (token : Nat) : Bool :=
  let s := rootState p3b6bStock 4 token
  !dagAllowedRoot p3b6bWitnesses s.2.1 || dagLocal p3b6bMask p3b6bGoal none (dagKnownCloses p3b6bGoal p3b6bCuts) s ||
  dagRef 0 p3b6bStates p3b6bMoves p3b6bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b6bRootAll_0 : treeBlock 0 32 p3b6bRootAt = true := by decide +kernel
theorem p3b6bRootAll : treeBlock 0 32 p3b6bRootAt = true := p3b6bRootAll_0
theorem p3b6bNodeAll : treeBlock 0 0 p3b6bCheck = true := rfl
theorem p3b6bRoots : dagCheckRoots p3b6bMask p3b6bGoal none (dagKnownCloses p3b6bGoal p3b6bCuts) p3b6bWitnesses (dagRef 0 p3b6bStates p3b6bMoves p3b6bLinks 0) p3b6bStock 4 = true := p3b6bRootAll
theorem p3b6bKnown : Known p3b6bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p1a3b6bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3b6bLower : Lower p3b6bMask p3b6bStock p3b6bGoal 5 := by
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

def p6bMask : Word := 0xffffffffffffffff0000000000000000
abbrev p6bGoal : Word := targetWord &&& p6bMask
def p6bStock := projectDAGStock p6bMask sBase [0, 1, 2, 3, 4, 5]
def p6bFact : Bound := (p6bMask,p6bStock,7,p6bGoal)
def p6bWitnesses := unpackWitnesses p6bStock [35396, 300104, 559681, 824386, 1095756, 1360962]
def p6bCuts : List Bound := [p0a6bFact, p1a6bFact, p3b6bFact]
def p6bLinks : DagLinks := dagLookupLinks 0x9 0x3f 2 1 6 1 0 2
def p6bData : Forest := fun i => decodeNode 1 7 0x7e i
def p6bStates := dagTrace p6bMask p6bStock 6 p6bData
def p6bMoveCert : List (DagMoveRecord 256) := []
def p6bMoves := dagMoves p6bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6bAutos : DagMovesOK p6bMask p6bGoal 256 p6bMoves := dagMovesOfCheck (by decide +kernel)
def p6bSample : DagSample := (0x2b11cac62341c0a65526170ac4a2c1c0d84d30994b25b2998cd2792192cb05c321988c47,16)
def p6bTags := dagTraceTags p6bMask 16 (dagTagBases p6bStock 0x62b23a540d5c9987c46b91f9 0x2192d6642b54cd03d42910f8 16) 6 p6bData
def p6bCheck := dagCheckNode p6bMask p6bGoal none (dagKnownCloses p6bGoal p6bCuts) 1 p6bStates p6bMoves p6bLinks p6bSample p6bTags
def p6bRootAt (token : Nat) : Bool :=
  let s := rootState p6bStock 6 token
  !dagAllowedRoot p6bWitnesses s.2.1 || dagLocal p6bMask p6bGoal none (dagKnownCloses p6bGoal p6bCuts) s ||
  dagRef 1 p6bStates p6bMoves p6bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6bRootAll_0 : treeBlock 0 64 p6bRootAt = true := by decide +kernel
theorem p6bRootAll : treeBlock 0 64 p6bRootAt = true := p6bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6bNodeAll_0 : treeBlock 0 1 p6bCheck = true := by decide +kernel
theorem p6bNodeAll : treeBlock 0 1 p6bCheck = true := p6bNodeAll_0
theorem p6bRoots : dagCheckRoots p6bMask p6bGoal none (dagKnownCloses p6bGoal p6bCuts) p6bWitnesses (dagRef 1 p6bStates p6bMoves p6bLinks 0) p6bStock 6 = true := p6bRootAll
theorem p6bKnown : Known p6bCuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p3b6bLower) p1a6bLower) p0a6bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p6bLower : Lower p6bMask p6bStock p6bGoal 7 := by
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
    rcases h with rfl | rfl | rfl <;> decide +kernel

def p4b5a6bMask : Word := 0xffff00000000000000000000
abbrev p4b5a6bGoal : Word := targetWord &&& p4b5a6bMask
def p4b5a6bStock := projectDAGStock p4b5a6bMask sBase [0, 1, 2, 3]
def p4b5a6bFact : Bound := (p4b5a6bMask,p4b5a6bStock,4,p4b5a6bGoal)
def p4b5a6bWitnesses := unpackWitnesses p4b5a6bStock [43604, 308312, 567889, 832594]
def p4b5a6bCuts : List Bound := []
def p4b5a6bLinks : DagLinks := dagLookupLinks 0x9 0xf 2 1 4 1 0 2
def p4b5a6bData : Forest := fun i => decodeNode 1 5 0x1e i
def p4b5a6bStates := dagTrace p4b5a6bMask p4b5a6bStock 3 p4b5a6bData
def p4b5a6bMoveCert : List (DagMoveRecord 256) := []
def p4b5a6bMoves := dagMoves p4b5a6bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4b5a6bAutos : DagMovesOK p4b5a6bMask p4b5a6bGoal 256 p4b5a6bMoves := dagMovesOfCheck (by decide +kernel)
def p4b5a6bSample : DagSample := (0xb05c29968ac552b170a655,5)
def p4b5a6bTags := dagTraceTags p4b5a6bMask 5 (dagTagBases p4b5a6bStock 0xd5d05 0x819e9 5) 3 p4b5a6bData
def p4b5a6bCheck := dagCheckNode p4b5a6bMask p4b5a6bGoal none (dagKnownCloses p4b5a6bGoal p4b5a6bCuts) 1 p4b5a6bStates p4b5a6bMoves p4b5a6bLinks p4b5a6bSample p4b5a6bTags
def p4b5a6bRootAt (token : Nat) : Bool :=
  let s := rootState p4b5a6bStock 3 token
  !dagAllowedRoot p4b5a6bWitnesses s.2.1 || dagLocal p4b5a6bMask p4b5a6bGoal none (dagKnownCloses p4b5a6bGoal p4b5a6bCuts) s ||
  dagRef 1 p4b5a6bStates p4b5a6bMoves p4b5a6bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4b5a6bRootAll_0 : treeBlock 0 16 p4b5a6bRootAt = true := by decide +kernel
theorem p4b5a6bRootAll : treeBlock 0 16 p4b5a6bRootAt = true := p4b5a6bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4b5a6bNodeAll_0 : treeBlock 0 1 p4b5a6bCheck = true := by decide +kernel
theorem p4b5a6bNodeAll : treeBlock 0 1 p4b5a6bCheck = true := p4b5a6bNodeAll_0
theorem p4b5a6bRoots : dagCheckRoots p4b5a6bMask p4b5a6bGoal none (dagKnownCloses p4b5a6bGoal p4b5a6bCuts) p4b5a6bWitnesses (dagRef 1 p4b5a6bStates p4b5a6bMoves p4b5a6bLinks 0) p4b5a6bStock 3 = true := p4b5a6bRootAll
theorem p4b5a6bKnown : Known p4b5a6bCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4b5a6bLower : Lower p4b5a6bMask p4b5a6bStock p4b5a6bGoal 4 := by
  apply lowerDag _ _ _ _ p4b5a6bAutos _ _ _ p4b5a6bKnown _ p4b5a6bRoots p4b5a6bNodeAll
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
def p4b5aFact : Bound := (p4b5aMask,p4b5aStock,5,p4b5aGoal)
def p4b5aWitnesses := unpackWitnesses p4b5aStock [43604, 308312, 567889, 832594, 1092117]
def p4b5aCuts : List Bound := [p4b5a6bFact]
def p4b5aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p4b5aData : Forest := fun _ => (0,0)
def p4b5aStates := dagTrace p4b5aMask p4b5aStock 4 p4b5aData
def p4b5aMoveCert : List (DagMoveRecord 256) := []
def p4b5aMoves := dagMoves p4b5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4b5aAutos : DagMovesOK p4b5aMask p4b5aGoal 256 p4b5aMoves := dagMovesOfCheck (by decide +kernel)
def p4b5aSample : DagSample := (0,0)
def p4b5aTags : Nat → List DagSignals := fun _ => []
def p4b5aCheck := dagCheckNode p4b5aMask p4b5aGoal none (dagKnownCloses p4b5aGoal p4b5aCuts) 0 p4b5aStates p4b5aMoves p4b5aLinks p4b5aSample p4b5aTags
def p4b5aRootAt (token : Nat) : Bool :=
  let s := rootState p4b5aStock 4 token
  !dagAllowedRoot p4b5aWitnesses s.2.1 || dagLocal p4b5aMask p4b5aGoal none (dagKnownCloses p4b5aGoal p4b5aCuts) s ||
  dagRef 0 p4b5aStates p4b5aMoves p4b5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4b5aRootAll_0 : treeBlock 0 32 p4b5aRootAt = true := by decide +kernel
theorem p4b5aRootAll : treeBlock 0 32 p4b5aRootAt = true := p4b5aRootAll_0
theorem p4b5aNodeAll : treeBlock 0 0 p4b5aCheck = true := rfl
theorem p4b5aRoots : dagCheckRoots p4b5aMask p4b5aGoal none (dagKnownCloses p4b5aGoal p4b5aCuts) p4b5aWitnesses (dagRef 0 p4b5aStates p4b5aMoves p4b5aLinks 0) p4b5aStock 4 = true := p4b5aRootAll
theorem p4b5aKnown : Known p4b5aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p4b5a6bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4b5aLower : Lower p4b5aMask p4b5aStock p4b5aGoal 5 := by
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

def p5aMask : Word := 0xffffffff00000000ffffffff
abbrev p5aGoal : Word := targetWord &&& p5aMask
def p5aStock := projectDAGStock p5aMask sBase [0, 1, 2, 3, 4, 6]
def p5aFact : Bound := (p5aMask,p5aStock,6,p5aGoal)
def p5aWitnesses := unpackWitnesses p5aStock [35396, 300104, 559681, 824386, 1095756, 1346053]
def p5aCuts : List Bound := [p4b5aFact]
def p5aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p5aData : Forest := fun _ => (0,0)
def p5aStates := dagTrace p5aMask p5aStock 5 p5aData
def p5aMoveCert : List (DagMoveRecord 256) := []
def p5aMoves := dagMoves p5aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5aAutos : DagMovesOK p5aMask p5aGoal 256 p5aMoves := dagMovesOfCheck (by decide +kernel)
def p5aSample : DagSample := (0,0)
def p5aTags : Nat → List DagSignals := fun _ => []
def p5aCheck := dagCheckNode p5aMask p5aGoal none (dagKnownCloses p5aGoal p5aCuts) 0 p5aStates p5aMoves p5aLinks p5aSample p5aTags
def p5aRootAt (token : Nat) : Bool :=
  let s := rootState p5aStock 5 token
  !dagAllowedRoot p5aWitnesses s.2.1 || dagLocal p5aMask p5aGoal none (dagKnownCloses p5aGoal p5aCuts) s ||
  dagRef 0 p5aStates p5aMoves p5aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5aRootAll_0 : treeBlock 0 64 p5aRootAt = true := by decide +kernel
theorem p5aRootAll : treeBlock 0 64 p5aRootAt = true := p5aRootAll_0
theorem p5aNodeAll : treeBlock 0 0 p5aCheck = true := rfl
theorem p5aRoots : dagCheckRoots p5aMask p5aGoal none (dagKnownCloses p5aGoal p5aCuts) p5aWitnesses (dagRef 0 p5aStates p5aMoves p5aLinks 0) p5aStock 5 = true := p5aRootAll
theorem p5aKnown : Known p5aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p4b5aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5aLower : Lower p5aMask p5aStock p5aGoal 6 := by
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

def p0a1b2a4bMask : Word := 0x4040000040400000404000004040000
abbrev p0a1b2a4bGoal : Word := targetWord &&& p0a1b2a4bMask
def p0a1b2a4bStock := projectDAGStock p0a1b2a4bMask sBase [3, 5, 6]
def p0a1b2a4bFact : Bound := (p0a1b2a4bMask,p0a1b2a4bStock,4,p0a1b2a4bGoal)
def p0a1b2a4bWitnesses := unpackWitnesses p0a1b2a4bStock [29746, 291866, 570394]
def p0a1b2a4bCuts : List Bound := []
def p0a1b2a4bLinks : DagLinks := dagLookupLinks 0x9 0x7 2 1 3 1 0 2
def p0a1b2a4bData : Forest := fun i => decodeNode 1 4 0xe i
def p0a1b2a4bStates := dagTrace p0a1b2a4bMask p0a1b2a4bStock 3 p0a1b2a4bData
def p0a1b2a4bMoveCert : List (DagMoveRecord 256) := []
def p0a1b2a4bMoves := dagMoves p0a1b2a4bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1b2a4bAutos : DagMovesOK p0a1b2a4bMask p0a1b2a4bGoal 256 p0a1b2a4bMoves := dagMovesOfCheck (by decide +kernel)
def p0a1b2a4bSample : DagSample := (0x291c8345a190e8647229168343a,6)
def p0a1b2a4bTags := dagTraceTags p0a1b2a4bMask 6 (dagTagBases p0a1b2a4bStock 0x36b5b 0x22311 6) 3 p0a1b2a4bData
def p0a1b2a4bCheck := dagCheckNode p0a1b2a4bMask p0a1b2a4bGoal none (dagKnownCloses p0a1b2a4bGoal p0a1b2a4bCuts) 1 p0a1b2a4bStates p0a1b2a4bMoves p0a1b2a4bLinks p0a1b2a4bSample p0a1b2a4bTags
def p0a1b2a4bRootAt (token : Nat) : Bool :=
  let s := rootState p0a1b2a4bStock 3 token
  !dagAllowedRoot p0a1b2a4bWitnesses s.2.1 || dagLocal p0a1b2a4bMask p0a1b2a4bGoal none (dagKnownCloses p0a1b2a4bGoal p0a1b2a4bCuts) s ||
  dagRef 1 p0a1b2a4bStates p0a1b2a4bMoves p0a1b2a4bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1b2a4bRootAll_0 : treeBlock 0 8 p0a1b2a4bRootAt = true := by decide +kernel
theorem p0a1b2a4bRootAll : treeBlock 0 8 p0a1b2a4bRootAt = true := p0a1b2a4bRootAll_0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1b2a4bNodeAll_0 : treeBlock 0 1 p0a1b2a4bCheck = true := by decide +kernel
theorem p0a1b2a4bNodeAll : treeBlock 0 1 p0a1b2a4bCheck = true := p0a1b2a4bNodeAll_0
theorem p0a1b2a4bRoots : dagCheckRoots p0a1b2a4bMask p0a1b2a4bGoal none (dagKnownCloses p0a1b2a4bGoal p0a1b2a4bCuts) p0a1b2a4bWitnesses (dagRef 1 p0a1b2a4bStates p0a1b2a4bMoves p0a1b2a4bLinks 0) p0a1b2a4bStock 3 = true := p0a1b2a4bRootAll
theorem p0a1b2a4bKnown : Known p0a1b2a4bCuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a1b2a4bLower : Lower p0a1b2a4bMask p0a1b2a4bStock p0a1b2a4bGoal 4 := by
  apply lowerDag _ _ _ _ p0a1b2a4bAutos _ _ _ p0a1b2a4bKnown _ p0a1b2a4bRoots p0a1b2a4bNodeAll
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
def p0a1b2aWitnesses := unpackWitnesses p0a1b2aStock [29746, 291882, 554010, 824330]
def p0a1b2aCuts : List Bound := [p0a1b2a4bFact]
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
theorem p0a1b2aKnown : Known p0a1b2aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1b2a4bLower)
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

def p0a2aMask : Word := 0x5050505050505050505050505050505
abbrev p0a2aGoal : Word := targetWord &&& p0a2aMask
def p0a2aStock := projectDAGStock p0a2aMask sBase [1, 3, 4, 5, 6]
def p0a2aFact : Bound := (p0a2aMask,p0a2aStock,6,p0a2aGoal)
def p0a2aWitnesses := unpackWitnesses p0a2aStock [37960, 290864, 553000, 815128, 1086474]
def p0a2aCuts : List Bound := [p0a1b2aFact]
def p0a2aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a2aData : Forest := fun _ => (0,0)
def p0a2aStates := dagTrace p0a2aMask p0a2aStock 5 p0a2aData
def p0a2aMoveCert : List (DagMoveRecord 256) := []
def p0a2aMoves := dagMoves p0a2aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2aAutos : DagMovesOK p0a2aMask p0a2aGoal 256 p0a2aMoves := dagMovesOfCheck (by decide +kernel)
def p0a2aSample : DagSample := (0,0)
def p0a2aTags : Nat → List DagSignals := fun _ => []
def p0a2aCheck := dagCheckNode p0a2aMask p0a2aGoal none (dagKnownCloses p0a2aGoal p0a2aCuts) 0 p0a2aStates p0a2aMoves p0a2aLinks p0a2aSample p0a2aTags
def p0a2aRootAt (token : Nat) : Bool :=
  let s := rootState p0a2aStock 5 token
  !dagAllowedRoot p0a2aWitnesses s.2.1 || dagLocal p0a2aMask p0a2aGoal none (dagKnownCloses p0a2aGoal p0a2aCuts) s ||
  dagRef 0 p0a2aStates p0a2aMoves p0a2aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2aRootAll_0 : treeBlock 0 32 p0a2aRootAt = true := by decide +kernel
theorem p0a2aRootAll : treeBlock 0 32 p0a2aRootAt = true := p0a2aRootAll_0
theorem p0a2aNodeAll : treeBlock 0 0 p0a2aCheck = true := rfl
theorem p0a2aRoots : dagCheckRoots p0a2aMask p0a2aGoal none (dagKnownCloses p0a2aGoal p0a2aCuts) p0a2aWitnesses (dagRef 0 p0a2aStates p0a2aMoves p0a2aLinks 0) p0a2aStock 5 = true := p0a2aRootAll
theorem p0a2aKnown : Known p0a2aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1b2aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2aLower : Lower p0a2aMask p0a2aStock p0a2aGoal 6 := by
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
    rcases h with rfl <;> decide +kernel

def p2aMask : Word := 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f
abbrev p2aGoal : Word := targetWord &&& p2aMask
def p2aStock := projectDAGStock p2aMask sBase [0, 1, 3, 4, 5, 6]
def p2aFact : Bound := (p2aMask,p2aStock,6,p2aGoal)
def p2aWitnesses := unpackWitnesses p2aStock [300104, 553008, 815144, 1077272, 1348618]
def p2aCuts : List Bound := [p0a2aFact]
def p2aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p2aData : Forest := fun _ => (0,0)
def p2aStates := dagTrace p2aMask p2aStock 5 p2aData
def p2aMoveCert : List (DagMoveRecord 256) := []
def p2aMoves := dagMoves p2aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2aAutos : DagMovesOK p2aMask p2aGoal 256 p2aMoves := dagMovesOfCheck (by decide +kernel)
def p2aSample : DagSample := (0,0)
def p2aTags : Nat → List DagSignals := fun _ => []
def p2aCheck := dagCheckNode p2aMask p2aGoal none (dagKnownCloses p2aGoal p2aCuts) 0 p2aStates p2aMoves p2aLinks p2aSample p2aTags
def p2aRootAt (token : Nat) : Bool :=
  let s := rootState p2aStock 5 token
  !dagAllowedRoot p2aWitnesses s.2.1 || dagLocal p2aMask p2aGoal none (dagKnownCloses p2aGoal p2aCuts) s ||
  dagRef 0 p2aStates p2aMoves p2aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2aRootAll_0 : treeBlock 0 64 p2aRootAt = true := by decide +kernel
theorem p2aRootAll : treeBlock 0 64 p2aRootAt = true := p2aRootAll_0
theorem p2aNodeAll : treeBlock 0 0 p2aCheck = true := rfl
theorem p2aRoots : dagCheckRoots p2aMask p2aGoal none (dagKnownCloses p2aGoal p2aCuts) p2aWitnesses (dagRef 0 p2aStates p2aMoves p2aLinks 0) p2aStock 5 = true := p2aRootAll
theorem p2aKnown : Known p2aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2aLower : Lower p2aMask p2aStock p2aGoal 6 := by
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

def p0b1b2aMask : Word := 0x8080808080808080808080808080808
abbrev p0b1b2aGoal : Word := targetWord &&& p0b1b2aMask
def p0b1b2aStock := projectDAGStock p0b1b2aMask sBase [3, 4, 5, 6]
def p0b1b2aFact : Bound := (p0b1b2aMask,p0b1b2aStock,5,p0b1b2aGoal)
def p0b1b2aWitnesses := unpackWitnesses p0b1b2aStock [30259, 292395, 554523, 824843]
def p0b1b2aCuts : List Bound := [p0b1b2a4bFact]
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
theorem p0b1b2aKnown : Known p0b1b2aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1b2a4bLower)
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

def p0b1bMask : Word := 0x88888888888888888888888888888888
abbrev p0b1bGoal : Word := targetWord &&& p0b1bMask
def p0b1bStock := projectDAGStock p0b1bMask sBase [2, 3, 4, 5, 6]
def p0b1bFact : Bound := (p0b1bMask,p0b1bStock,6,p0b1bGoal)
def p0b1bWitnesses := unpackWitnesses p0b1bStock [28211, 292403, 552487, 814615, 1084935]
def p0b1bCuts : List Bound := [p0b1b2aFact]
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
theorem p0b1bKnown : Known p0b1bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1b2aLower)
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

def p1bMask : Word := 0xcccccccccccccccccccccccccccccccc
abbrev p1bGoal : Word := targetWord &&& p1bMask
def p1bStock := projectDAGStock p1bMask sBase [0, 2, 3, 4, 5, 6]
def p1bFact : Bound := (p1bMask,p1bStock,7,p1bGoal)
def p1bWitnesses := unpackWitnesses p1bStock [28214, 290355, 554034, 814631, 1076759, 1347079]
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

def p2b5bMask : Word := 0xf0f0f0f000000000f0f0f0f000000000
abbrev p2b5bGoal : Word := targetWord &&& p2b5bMask
def p2b5bStock := projectDAGStock p2b5bMask sBase [0, 1, 3, 4, 6]
def p2b5bFact : Bound := (p2b5bMask,p2b5bStock,6,p2b5bGoal)
def p2b5bWitnesses := unpackWitnesses p2b5bStock [27188, 314468, 555060, 813605, 1100325]
def p2b5bCuts : List Bound := [p1a2b5bFact]
def p2b5bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p2b5bData : Forest := fun _ => (0,0)
def p2b5bStates := dagTrace p2b5bMask p2b5bStock 5 p2b5bData
def p2b5bMoveCert : List (DagMoveRecord 256) := []
def p2b5bMoves := dagMoves p2b5bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b5bAutos : DagMovesOK p2b5bMask p2b5bGoal 256 p2b5bMoves := dagMovesOfCheck (by decide +kernel)
def p2b5bSample : DagSample := (0,0)
def p2b5bTags : Nat → List DagSignals := fun _ => []
def p2b5bCheck := dagCheckNode p2b5bMask p2b5bGoal none (dagKnownCloses p2b5bGoal p2b5bCuts) 0 p2b5bStates p2b5bMoves p2b5bLinks p2b5bSample p2b5bTags
def p2b5bRootAt (token : Nat) : Bool :=
  let s := rootState p2b5bStock 5 token
  !dagAllowedRoot p2b5bWitnesses s.2.1 || dagLocal p2b5bMask p2b5bGoal none (dagKnownCloses p2b5bGoal p2b5bCuts) s ||
  dagRef 0 p2b5bStates p2b5bMoves p2b5bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b5bRootAll_0 : treeBlock 0 32 p2b5bRootAt = true := by decide +kernel
theorem p2b5bRootAll : treeBlock 0 32 p2b5bRootAt = true := p2b5bRootAll_0
theorem p2b5bNodeAll : treeBlock 0 0 p2b5bCheck = true := rfl
theorem p2b5bRoots : dagCheckRoots p2b5bMask p2b5bGoal none (dagKnownCloses p2b5bGoal p2b5bCuts) p2b5bWitnesses (dagRef 0 p2b5bStates p2b5bMoves p2b5bLinks 0) p2b5bStock 5 = true := p2b5bRootAll
theorem p2b5bKnown : Known p2b5bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p1a2b5bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b5bLower : Lower p2b5bMask p2b5bStock p2b5bGoal 6 := by
  apply lowerDag _ _ _ _ p2b5bAutos _ _ _ p2b5bKnown _ p2b5bRoots p2b5bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p2b5bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p5a6bMask : Word := 0xffffffff0000000000000000
abbrev p5a6bGoal : Word := targetWord &&& p5a6bMask
def p5a6bStock := projectDAGStock p5a6bMask sBase [0, 1, 2, 3, 4]
def p5a6bFact : Bound := (p5a6bMask,p5a6bStock,5,p5a6bGoal)
def p5a6bWitnesses := unpackWitnesses p5a6bStock [35396, 300104, 559681, 824386, 1095756]
def p5a6bCuts : List Bound := [p4b5a6bFact]
def p5a6bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p5a6bData : Forest := fun _ => (0,0)
def p5a6bStates := dagTrace p5a6bMask p5a6bStock 4 p5a6bData
def p5a6bMoveCert : List (DagMoveRecord 256) := []
def p5a6bMoves := dagMoves p5a6bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5a6bAutos : DagMovesOK p5a6bMask p5a6bGoal 256 p5a6bMoves := dagMovesOfCheck (by decide +kernel)
def p5a6bSample : DagSample := (0,0)
def p5a6bTags : Nat → List DagSignals := fun _ => []
def p5a6bCheck := dagCheckNode p5a6bMask p5a6bGoal none (dagKnownCloses p5a6bGoal p5a6bCuts) 0 p5a6bStates p5a6bMoves p5a6bLinks p5a6bSample p5a6bTags
def p5a6bRootAt (token : Nat) : Bool :=
  let s := rootState p5a6bStock 4 token
  !dagAllowedRoot p5a6bWitnesses s.2.1 || dagLocal p5a6bMask p5a6bGoal none (dagKnownCloses p5a6bGoal p5a6bCuts) s ||
  dagRef 0 p5a6bStates p5a6bMoves p5a6bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5a6bRootAll_0 : treeBlock 0 32 p5a6bRootAt = true := by decide +kernel
theorem p5a6bRootAll : treeBlock 0 32 p5a6bRootAt = true := p5a6bRootAll_0
theorem p5a6bNodeAll : treeBlock 0 0 p5a6bCheck = true := rfl
theorem p5a6bRoots : dagCheckRoots p5a6bMask p5a6bGoal none (dagKnownCloses p5a6bGoal p5a6bCuts) p5a6bWitnesses (dagRef 0 p5a6bStates p5a6bMoves p5a6bLinks 0) p5a6bStock 4 = true := p5a6bRootAll
theorem p5a6bKnown : Known p5a6bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p4b5a6bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p5a6bLower : Lower p5a6bMask p5a6bStock p5a6bGoal 5 := by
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

def p1b2bMask : Word := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c0
abbrev p1b2bGoal : Word := targetWord &&& p1b2bMask
def p1b2bStock := projectDAGStock p1b2bMask sBase [0, 3, 4, 5, 6]
def p1b2bFact : Bound := (p1b2bMask,p1b2bStock,6,p1b2bGoal)
def p1b2bWitnesses := unpackWitnesses p1b2bStock [28214, 293942, 552487, 814615, 1084935]
def p1b2bCuts : List Bound := [p0a1b2bFact]
def p1b2bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p1b2bData : Forest := fun _ => (0,0)
def p1b2bStates := dagTrace p1b2bMask p1b2bStock 5 p1b2bData
def p1b2bMoveCert : List (DagMoveRecord 256) := []
def p1b2bMoves := dagMoves p1b2bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b2bAutos : DagMovesOK p1b2bMask p1b2bGoal 256 p1b2bMoves := dagMovesOfCheck (by decide +kernel)
def p1b2bSample : DagSample := (0,0)
def p1b2bTags : Nat → List DagSignals := fun _ => []
def p1b2bCheck := dagCheckNode p1b2bMask p1b2bGoal none (dagKnownCloses p1b2bGoal p1b2bCuts) 0 p1b2bStates p1b2bMoves p1b2bLinks p1b2bSample p1b2bTags
def p1b2bRootAt (token : Nat) : Bool :=
  let s := rootState p1b2bStock 5 token
  !dagAllowedRoot p1b2bWitnesses s.2.1 || dagLocal p1b2bMask p1b2bGoal none (dagKnownCloses p1b2bGoal p1b2bCuts) s ||
  dagRef 0 p1b2bStates p1b2bMoves p1b2bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b2bRootAll_0 : treeBlock 0 32 p1b2bRootAt = true := by decide +kernel
theorem p1b2bRootAll : treeBlock 0 32 p1b2bRootAt = true := p1b2bRootAll_0
theorem p1b2bNodeAll : treeBlock 0 0 p1b2bCheck = true := rfl
theorem p1b2bRoots : dagCheckRoots p1b2bMask p1b2bGoal none (dagKnownCloses p1b2bGoal p1b2bCuts) p1b2bWitnesses (dagRef 0 p1b2bStates p1b2bMoves p1b2bLinks 0) p1b2bStock 5 = true := p1b2bRootAll
theorem p1b2bKnown : Known p1b2bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1b2bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b2bLower : Lower p1b2bMask p1b2bStock p1b2bGoal 6 := by
  apply lowerDag _ _ _ _ p1b2bAutos _ _ _ p1b2bKnown _ p1b2bRoots p1b2bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p1b2bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p0a3bMask : Word := 0x55005500550055005500550055005500
abbrev p0a3bGoal : Word := targetWord &&& p0a3bMask
def p0a3bStock := projectDAGStock p0a3bMask sBase [1, 2, 4, 5, 6]
def p0a3bFact : Bound := (p0a3bMask,p0a3bStock,5,p0a3bGoal)
def p0a3bWitnesses := unpackWitnesses p0a3bStock [37960, 309336, 553000, 815128, 1086474]
def p0a3bCuts : List Bound := [p0a2b3bFact]
def p0a3bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a3bData : Forest := fun _ => (0,0)
def p0a3bStates := dagTrace p0a3bMask p0a3bStock 4 p0a3bData
def p0a3bMoveCert : List (DagMoveRecord 256) := []
def p0a3bMoves := dagMoves p0a3bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3bAutos : DagMovesOK p0a3bMask p0a3bGoal 256 p0a3bMoves := dagMovesOfCheck (by decide +kernel)
def p0a3bSample : DagSample := (0,0)
def p0a3bTags : Nat → List DagSignals := fun _ => []
def p0a3bCheck := dagCheckNode p0a3bMask p0a3bGoal none (dagKnownCloses p0a3bGoal p0a3bCuts) 0 p0a3bStates p0a3bMoves p0a3bLinks p0a3bSample p0a3bTags
def p0a3bRootAt (token : Nat) : Bool :=
  let s := rootState p0a3bStock 4 token
  !dagAllowedRoot p0a3bWitnesses s.2.1 || dagLocal p0a3bMask p0a3bGoal none (dagKnownCloses p0a3bGoal p0a3bCuts) s ||
  dagRef 0 p0a3bStates p0a3bMoves p0a3bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3bRootAll_0 : treeBlock 0 32 p0a3bRootAt = true := by decide +kernel
theorem p0a3bRootAll : treeBlock 0 32 p0a3bRootAt = true := p0a3bRootAll_0
theorem p0a3bNodeAll : treeBlock 0 0 p0a3bCheck = true := rfl
theorem p0a3bRoots : dagCheckRoots p0a3bMask p0a3bGoal none (dagKnownCloses p0a3bGoal p0a3bCuts) p0a3bWitnesses (dagRef 0 p0a3bStates p0a3bMoves p0a3bLinks 0) p0a3bStock 4 = true := p0a3bRootAll
theorem p0a3bKnown : Known p0a3bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2b3bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a3bLower : Lower p0a3bMask p0a3bStock p0a3bGoal 5 := by
  apply lowerDag _ _ _ _ p0a3bAutos _ _ _ p0a3bKnown _ p0a3bRoots p0a3bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a3bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p3bMask : Word := 0xff00ff00ff00ff00ff00ff00ff00ff00
abbrev p3bGoal : Word := targetWord &&& p3bMask
def p3bStock := projectDAGStock p3bMask sBase [0, 1, 2, 4, 5, 6]
def p3bFact : Bound := (p3bMask,p3bStock,6,p3bGoal)
def p3bWitnesses := unpackWitnesses p3bStock [39500, 300104, 563785, 815144, 1077272, 1348618]
def p3bCuts : List Bound := [p0a3bFact]
def p3bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p3bData : Forest := fun _ => (0,0)
def p3bStates := dagTrace p3bMask p3bStock 5 p3bData
def p3bMoveCert : List (DagMoveRecord 256) := []
def p3bMoves := dagMoves p3bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3bAutos : DagMovesOK p3bMask p3bGoal 256 p3bMoves := dagMovesOfCheck (by decide +kernel)
def p3bSample : DagSample := (0,0)
def p3bTags : Nat → List DagSignals := fun _ => []
def p3bCheck := dagCheckNode p3bMask p3bGoal none (dagKnownCloses p3bGoal p3bCuts) 0 p3bStates p3bMoves p3bLinks p3bSample p3bTags
def p3bRootAt (token : Nat) : Bool :=
  let s := rootState p3bStock 5 token
  !dagAllowedRoot p3bWitnesses s.2.1 || dagLocal p3bMask p3bGoal none (dagKnownCloses p3bGoal p3bCuts) s ||
  dagRef 0 p3bStates p3bMoves p3bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3bRootAll_0 : treeBlock 0 64 p3bRootAt = true := by decide +kernel
theorem p3bRootAll : treeBlock 0 64 p3bRootAt = true := p3bRootAll_0
theorem p3bNodeAll : treeBlock 0 0 p3bCheck = true := rfl
theorem p3bRoots : dagCheckRoots p3bMask p3bGoal none (dagKnownCloses p3bGoal p3bCuts) p3bWitnesses (dagRef 0 p3bStates p3bMoves p3bLinks 0) p3bStock 5 = true := p3bRootAll
theorem p3bKnown : Known p3bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a3bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3bLower : Lower p3bMask p3bStock p3bGoal 6 := by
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

def p0a2a4bMask : Word := 0x5050000050500000505000005050000
abbrev p0a2a4bGoal : Word := targetWord &&& p0a2a4bMask
def p0a2a4bStock := projectDAGStock p0a2a4bMask sBase [1, 3, 5, 6]
def p0a2a4bFact : Bound := (p0a2a4bMask,p0a2a4bStock,5,p0a2a4bGoal)
def p0a2a4bWitnesses := unpackWitnesses p0a2a4bStock [46168, 290864, 552984, 832538]
def p0a2a4bCuts : List Bound := [p0a1b2a4bFact]
def p0a2a4bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p0a2a4bData : Forest := fun _ => (0,0)
def p0a2a4bStates := dagTrace p0a2a4bMask p0a2a4bStock 4 p0a2a4bData
def p0a2a4bMoveCert : List (DagMoveRecord 256) := []
def p0a2a4bMoves := dagMoves p0a2a4bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a4bAutos : DagMovesOK p0a2a4bMask p0a2a4bGoal 256 p0a2a4bMoves := dagMovesOfCheck (by decide +kernel)
def p0a2a4bSample : DagSample := (0,0)
def p0a2a4bTags : Nat → List DagSignals := fun _ => []
def p0a2a4bCheck := dagCheckNode p0a2a4bMask p0a2a4bGoal none (dagKnownCloses p0a2a4bGoal p0a2a4bCuts) 0 p0a2a4bStates p0a2a4bMoves p0a2a4bLinks p0a2a4bSample p0a2a4bTags
def p0a2a4bRootAt (token : Nat) : Bool :=
  let s := rootState p0a2a4bStock 4 token
  !dagAllowedRoot p0a2a4bWitnesses s.2.1 || dagLocal p0a2a4bMask p0a2a4bGoal none (dagKnownCloses p0a2a4bGoal p0a2a4bCuts) s ||
  dagRef 0 p0a2a4bStates p0a2a4bMoves p0a2a4bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a4bRootAll_0 : treeBlock 0 16 p0a2a4bRootAt = true := by decide +kernel
theorem p0a2a4bRootAll : treeBlock 0 16 p0a2a4bRootAt = true := p0a2a4bRootAll_0
theorem p0a2a4bNodeAll : treeBlock 0 0 p0a2a4bCheck = true := rfl
theorem p0a2a4bRoots : dagCheckRoots p0a2a4bMask p0a2a4bGoal none (dagKnownCloses p0a2a4bGoal p0a2a4bCuts) p0a2a4bWitnesses (dagRef 0 p0a2a4bStates p0a2a4bMoves p0a2a4bLinks 0) p0a2a4bStock 4 = true := p0a2a4bRootAll
theorem p0a2a4bKnown : Known p0a2a4bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1b2a4bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p0a2a4bLower : Lower p0a2a4bMask p0a2a4bStock p0a2a4bGoal 5 := by
  apply lowerDag _ _ _ _ p0a2a4bAutos _ _ _ p0a2a4bKnown _ p0a2a4bRoots p0a2a4bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p0a2a4bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p2a4bMask : Word := 0xf0f00000f0f00000f0f00000f0f0000
abbrev p2a4bGoal : Word := targetWord &&& p2a4bMask
def p2a4bStock := projectDAGStock p2a4bMask sBase [0, 1, 3, 5, 6]
def p2a4bFact : Bound := (p2a4bMask,p2a4bStock,5,p2a4bGoal)
def p2a4bWitnesses := unpackWitnesses p2a4bStock [308312, 553008, 815128, 1094682]
def p2a4bCuts : List Bound := [p0a2a4bFact]
def p2a4bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p2a4bData : Forest := fun _ => (0,0)
def p2a4bStates := dagTrace p2a4bMask p2a4bStock 4 p2a4bData
def p2a4bMoveCert : List (DagMoveRecord 256) := []
def p2a4bMoves := dagMoves p2a4bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2a4bAutos : DagMovesOK p2a4bMask p2a4bGoal 256 p2a4bMoves := dagMovesOfCheck (by decide +kernel)
def p2a4bSample : DagSample := (0,0)
def p2a4bTags : Nat → List DagSignals := fun _ => []
def p2a4bCheck := dagCheckNode p2a4bMask p2a4bGoal none (dagKnownCloses p2a4bGoal p2a4bCuts) 0 p2a4bStates p2a4bMoves p2a4bLinks p2a4bSample p2a4bTags
def p2a4bRootAt (token : Nat) : Bool :=
  let s := rootState p2a4bStock 4 token
  !dagAllowedRoot p2a4bWitnesses s.2.1 || dagLocal p2a4bMask p2a4bGoal none (dagKnownCloses p2a4bGoal p2a4bCuts) s ||
  dagRef 0 p2a4bStates p2a4bMoves p2a4bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2a4bRootAll_0 : treeBlock 0 32 p2a4bRootAt = true := by decide +kernel
theorem p2a4bRootAll : treeBlock 0 32 p2a4bRootAt = true := p2a4bRootAll_0
theorem p2a4bNodeAll : treeBlock 0 0 p2a4bCheck = true := rfl
theorem p2a4bRoots : dagCheckRoots p2a4bMask p2a4bGoal none (dagKnownCloses p2a4bGoal p2a4bCuts) p2a4bWitnesses (dagRef 0 p2a4bStates p2a4bMoves p2a4bLinks 0) p2a4bStock 4 = true := p2a4bRootAll
theorem p2a4bKnown : Known p2a4bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a4bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2a4bLower : Lower p2a4bMask p2a4bStock p2a4bGoal 5 := by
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

def p3a5bMask : Word := 0xff00ff0000000000ff00ff00000000
abbrev p3a5bGoal : Word := targetWord &&& p3a5bMask
def p3a5bStock := projectDAGStock p3a5bMask sBase [0, 1, 2, 4, 6]
def p3a5bFact : Bound := (p3a5bMask,p3a5bStock,6,p3a5bGoal)
def p3a5bWitnesses := unpackWitnesses p3a5bStock [27188, 312416, 551473, 813605, 1098786]
def p3a5bCuts : List Bound := [p0b3a5bFact]
def p3a5bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p3a5bData : Forest := fun _ => (0,0)
def p3a5bStates := dagTrace p3a5bMask p3a5bStock 5 p3a5bData
def p3a5bMoveCert : List (DagMoveRecord 256) := []
def p3a5bMoves := dagMoves p3a5bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3a5bAutos : DagMovesOK p3a5bMask p3a5bGoal 256 p3a5bMoves := dagMovesOfCheck (by decide +kernel)
def p3a5bSample : DagSample := (0,0)
def p3a5bTags : Nat → List DagSignals := fun _ => []
def p3a5bCheck := dagCheckNode p3a5bMask p3a5bGoal none (dagKnownCloses p3a5bGoal p3a5bCuts) 0 p3a5bStates p3a5bMoves p3a5bLinks p3a5bSample p3a5bTags
def p3a5bRootAt (token : Nat) : Bool :=
  let s := rootState p3a5bStock 5 token
  !dagAllowedRoot p3a5bWitnesses s.2.1 || dagLocal p3a5bMask p3a5bGoal none (dagKnownCloses p3a5bGoal p3a5bCuts) s ||
  dagRef 0 p3a5bStates p3a5bMoves p3a5bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3a5bRootAll_0 : treeBlock 0 32 p3a5bRootAt = true := by decide +kernel
theorem p3a5bRootAll : treeBlock 0 32 p3a5bRootAt = true := p3a5bRootAll_0
theorem p3a5bNodeAll : treeBlock 0 0 p3a5bCheck = true := rfl
theorem p3a5bRoots : dagCheckRoots p3a5bMask p3a5bGoal none (dagKnownCloses p3a5bGoal p3a5bCuts) p3a5bWitnesses (dagRef 0 p3a5bStates p3a5bMoves p3a5bLinks 0) p3a5bStock 5 = true := p3a5bRootAll
theorem p3a5bKnown : Known p3a5bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b3a5bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p3a5bLower : Lower p3a5bMask p3a5bStock p3a5bGoal 6 := by
  apply lowerDag _ _ _ _ p3a5bAutos _ _ _ p3a5bKnown _ p3a5bRoots p3a5bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p3a5bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p1b3aMask : Word := 0xcc00cc00cc00cc00cc00cc00cc00cc
abbrev p1b3aGoal : Word := targetWord &&& p1b3aMask
def p1b3aStock := projectDAGStock p1b3aMask sBase [0, 2, 4, 5, 6]
def p1b3aFact : Bound := (p1b3aMask,p1b3aStock,6,p1b3aGoal)
def p1b3aWitnesses := unpackWitnesses p1b3aStock [28214, 290355, 552487, 814615, 1084935]
def p1b3aCuts : List Bound := [p0b1b3aFact]
def p1b3aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p1b3aData : Forest := fun _ => (0,0)
def p1b3aStates := dagTrace p1b3aMask p1b3aStock 5 p1b3aData
def p1b3aMoveCert : List (DagMoveRecord 256) := []
def p1b3aMoves := dagMoves p1b3aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b3aAutos : DagMovesOK p1b3aMask p1b3aGoal 256 p1b3aMoves := dagMovesOfCheck (by decide +kernel)
def p1b3aSample : DagSample := (0,0)
def p1b3aTags : Nat → List DagSignals := fun _ => []
def p1b3aCheck := dagCheckNode p1b3aMask p1b3aGoal none (dagKnownCloses p1b3aGoal p1b3aCuts) 0 p1b3aStates p1b3aMoves p1b3aLinks p1b3aSample p1b3aTags
def p1b3aRootAt (token : Nat) : Bool :=
  let s := rootState p1b3aStock 5 token
  !dagAllowedRoot p1b3aWitnesses s.2.1 || dagLocal p1b3aMask p1b3aGoal none (dagKnownCloses p1b3aGoal p1b3aCuts) s ||
  dagRef 0 p1b3aStates p1b3aMoves p1b3aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b3aRootAll_0 : treeBlock 0 32 p1b3aRootAt = true := by decide +kernel
theorem p1b3aRootAll : treeBlock 0 32 p1b3aRootAt = true := p1b3aRootAll_0
theorem p1b3aNodeAll : treeBlock 0 0 p1b3aCheck = true := rfl
theorem p1b3aRoots : dagCheckRoots p1b3aMask p1b3aGoal none (dagKnownCloses p1b3aGoal p1b3aCuts) p1b3aWitnesses (dagRef 0 p1b3aStates p1b3aMoves p1b3aLinks 0) p1b3aStock 5 = true := p1b3aRootAll
theorem p1b3aKnown : Known p1b3aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1b3aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b3aLower : Lower p1b3aMask p1b3aStock p1b3aGoal 6 := by
  apply lowerDag _ _ _ _ p1b3aAutos _ _ _ p1b3aKnown _ p1b3aRoots p1b3aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p1b3aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p4b6bMask : Word := 0xffff0000ffff00000000000000000000
abbrev p4b6bGoal : Word := targetWord &&& p4b6bMask
def p4b6bStock := projectDAGStock p4b6bMask sBase [0, 1, 2, 3, 5]
def p4b6bFact : Bound := (p4b6bMask,p4b6bStock,5,p4b6bGoal)
def p4b6bWitnesses := unpackWitnesses p4b6bStock [43604, 308312, 567889, 832594, 1106000]
def p4b6bCuts : List Bound := [p4b5a6bFact]
def p4b6bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p4b6bData : Forest := fun _ => (0,0)
def p4b6bStates := dagTrace p4b6bMask p4b6bStock 4 p4b6bData
def p4b6bMoveCert : List (DagMoveRecord 256) := []
def p4b6bMoves := dagMoves p4b6bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4b6bAutos : DagMovesOK p4b6bMask p4b6bGoal 256 p4b6bMoves := dagMovesOfCheck (by decide +kernel)
def p4b6bSample : DagSample := (0,0)
def p4b6bTags : Nat → List DagSignals := fun _ => []
def p4b6bCheck := dagCheckNode p4b6bMask p4b6bGoal none (dagKnownCloses p4b6bGoal p4b6bCuts) 0 p4b6bStates p4b6bMoves p4b6bLinks p4b6bSample p4b6bTags
def p4b6bRootAt (token : Nat) : Bool :=
  let s := rootState p4b6bStock 4 token
  !dagAllowedRoot p4b6bWitnesses s.2.1 || dagLocal p4b6bMask p4b6bGoal none (dagKnownCloses p4b6bGoal p4b6bCuts) s ||
  dagRef 0 p4b6bStates p4b6bMoves p4b6bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4b6bRootAll_0 : treeBlock 0 32 p4b6bRootAt = true := by decide +kernel
theorem p4b6bRootAll : treeBlock 0 32 p4b6bRootAt = true := p4b6bRootAll_0
theorem p4b6bNodeAll : treeBlock 0 0 p4b6bCheck = true := rfl
theorem p4b6bRoots : dagCheckRoots p4b6bMask p4b6bGoal none (dagKnownCloses p4b6bGoal p4b6bCuts) p4b6bWitnesses (dagRef 0 p4b6bStates p4b6bMoves p4b6bLinks 0) p4b6bStock 4 = true := p4b6bRootAll
theorem p4b6bKnown : Known p4b6bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p4b5a6bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p4b6bLower : Lower p4b6bMask p4b6bStock p4b6bGoal 5 := by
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

def p1b4bMask : Word := 0xcccc0000cccc0000cccc0000cccc0000
abbrev p1b4bGoal : Word := targetWord &&& p1b4bMask
def p1b4bStock := projectDAGStock p1b4bMask sBase [0, 2, 3, 5, 6]
def p1b4bFact : Bound := (p1b4bMask,p1b4bStock,6,p1b4bGoal)
def p1b4bWitnesses := unpackWitnesses p1b4bStock [28214, 290355, 554034, 814615, 1093143]
def p1b4bCuts : List Bound := [p0b1b4bFact]
def p1b4bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p1b4bData : Forest := fun _ => (0,0)
def p1b4bStates := dagTrace p1b4bMask p1b4bStock 5 p1b4bData
def p1b4bMoveCert : List (DagMoveRecord 256) := []
def p1b4bMoves := dagMoves p1b4bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b4bAutos : DagMovesOK p1b4bMask p1b4bGoal 256 p1b4bMoves := dagMovesOfCheck (by decide +kernel)
def p1b4bSample : DagSample := (0,0)
def p1b4bTags : Nat → List DagSignals := fun _ => []
def p1b4bCheck := dagCheckNode p1b4bMask p1b4bGoal none (dagKnownCloses p1b4bGoal p1b4bCuts) 0 p1b4bStates p1b4bMoves p1b4bLinks p1b4bSample p1b4bTags
def p1b4bRootAt (token : Nat) : Bool :=
  let s := rootState p1b4bStock 5 token
  !dagAllowedRoot p1b4bWitnesses s.2.1 || dagLocal p1b4bMask p1b4bGoal none (dagKnownCloses p1b4bGoal p1b4bCuts) s ||
  dagRef 0 p1b4bStates p1b4bMoves p1b4bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b4bRootAll_0 : treeBlock 0 32 p1b4bRootAt = true := by decide +kernel
theorem p1b4bRootAll : treeBlock 0 32 p1b4bRootAt = true := p1b4bRootAll_0
theorem p1b4bNodeAll : treeBlock 0 0 p1b4bCheck = true := rfl
theorem p1b4bRoots : dagCheckRoots p1b4bMask p1b4bGoal none (dagKnownCloses p1b4bGoal p1b4bCuts) p1b4bWitnesses (dagRef 0 p1b4bStates p1b4bMoves p1b4bLinks 0) p1b4bStock 5 = true := p1b4bRootAll
theorem p1b4bKnown : Known p1b4bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0b1b4bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b4bLower : Lower p1b4bMask p1b4bStock p1b4bGoal 6 := by
  apply lowerDag _ _ _ _ p1b4bAutos _ _ _ p1b4bKnown _ p1b4bRoots p1b4bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p1b4bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p2a6bMask : Word := 0xf0f0f0f0f0f0f0f0000000000000000
abbrev p2a6bGoal : Word := targetWord &&& p2a6bMask
def p2a6bStock := projectDAGStock p2a6bMask sBase [0, 1, 3, 4, 5]
def p2a6bFact : Bound := (p2a6bMask,p2a6bStock,4,p2a6bGoal)
def p2a6bWitnesses := unpackWitnesses p2a6bStock [300104, 562242, 843872, 1098818]
def p2a6bCuts : List Bound := [p0a2a6bFact]
def p2a6bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p2a6bData : Forest := fun _ => (0,0)
def p2a6bStates := dagTrace p2a6bMask p2a6bStock 3 p2a6bData
def p2a6bMoveCert : List (DagMoveRecord 256) := []
def p2a6bMoves := dagMoves p2a6bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2a6bAutos : DagMovesOK p2a6bMask p2a6bGoal 256 p2a6bMoves := dagMovesOfCheck (by decide +kernel)
def p2a6bSample : DagSample := (0,0)
def p2a6bTags : Nat → List DagSignals := fun _ => []
def p2a6bCheck := dagCheckNode p2a6bMask p2a6bGoal none (dagKnownCloses p2a6bGoal p2a6bCuts) 0 p2a6bStates p2a6bMoves p2a6bLinks p2a6bSample p2a6bTags
def p2a6bRootAt (token : Nat) : Bool :=
  let s := rootState p2a6bStock 3 token
  !dagAllowedRoot p2a6bWitnesses s.2.1 || dagLocal p2a6bMask p2a6bGoal none (dagKnownCloses p2a6bGoal p2a6bCuts) s ||
  dagRef 0 p2a6bStates p2a6bMoves p2a6bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2a6bRootAll_0 : treeBlock 0 32 p2a6bRootAt = true := by decide +kernel
theorem p2a6bRootAll : treeBlock 0 32 p2a6bRootAt = true := p2a6bRootAll_0
theorem p2a6bNodeAll : treeBlock 0 0 p2a6bCheck = true := rfl
theorem p2a6bRoots : dagCheckRoots p2a6bMask p2a6bGoal none (dagKnownCloses p2a6bGoal p2a6bCuts) p2a6bWitnesses (dagRef 0 p2a6bStates p2a6bMoves p2a6bLinks 0) p2a6bStock 3 = true := p2a6bRootAll
theorem p2a6bKnown : Known p2a6bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2a6bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2a6bLower : Lower p2a6bMask p2a6bStock p2a6bGoal 4 := by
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

def p1b2aMask : Word := 0xc0c0c0c0c0c0c0c0c0c0c0c0c0c0c0c
abbrev p1b2aGoal : Word := targetWord &&& p1b2aMask
def p1b2aStock := projectDAGStock p1b2aMask sBase [0, 3, 4, 5, 6]
def p1b2aFact : Bound := (p1b2aMask,p1b2aStock,5,p1b2aGoal)
def p1b2aWitnesses := unpackWitnesses p1b2aStock [291890, 554026, 816154, 1086474]
def p1b2aCuts : List Bound := [p0a1b2aFact]
def p1b2aLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p1b2aData : Forest := fun _ => (0,0)
def p1b2aStates := dagTrace p1b2aMask p1b2aStock 4 p1b2aData
def p1b2aMoveCert : List (DagMoveRecord 256) := []
def p1b2aMoves := dagMoves p1b2aMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b2aAutos : DagMovesOK p1b2aMask p1b2aGoal 256 p1b2aMoves := dagMovesOfCheck (by decide +kernel)
def p1b2aSample : DagSample := (0,0)
def p1b2aTags : Nat → List DagSignals := fun _ => []
def p1b2aCheck := dagCheckNode p1b2aMask p1b2aGoal none (dagKnownCloses p1b2aGoal p1b2aCuts) 0 p1b2aStates p1b2aMoves p1b2aLinks p1b2aSample p1b2aTags
def p1b2aRootAt (token : Nat) : Bool :=
  let s := rootState p1b2aStock 4 token
  !dagAllowedRoot p1b2aWitnesses s.2.1 || dagLocal p1b2aMask p1b2aGoal none (dagKnownCloses p1b2aGoal p1b2aCuts) s ||
  dagRef 0 p1b2aStates p1b2aMoves p1b2aLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b2aRootAll_0 : treeBlock 0 32 p1b2aRootAt = true := by decide +kernel
theorem p1b2aRootAll : treeBlock 0 32 p1b2aRootAt = true := p1b2aRootAll_0
theorem p1b2aNodeAll : treeBlock 0 0 p1b2aCheck = true := rfl
theorem p1b2aRoots : dagCheckRoots p1b2aMask p1b2aGoal none (dagKnownCloses p1b2aGoal p1b2aCuts) p1b2aWitnesses (dagRef 0 p1b2aStates p1b2aMoves p1b2aLinks 0) p1b2aStock 4 = true := p1b2aRootAll
theorem p1b2aKnown : Known p1b2aCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a1b2aLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p1b2aLower : Lower p1b2aMask p1b2aStock p1b2aGoal 5 := by
  apply lowerDag _ _ _ _ p1b2aAutos _ _ _ p1b2aKnown _ p1b2aRoots p1b2aNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p1b2aCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p2b4bMask : Word := 0xf0f00000f0f00000f0f00000f0f00000
abbrev p2b4bGoal : Word := targetWord &&& p2b4bMask
def p2b4bStock := projectDAGStock p2b4bMask sBase [0, 1, 3, 5, 6]
def p2b4bFact : Bound := (p2b4bMask,p2b4bStock,5,p2b4bGoal)
def p2b4bWitnesses := unpackWitnesses p2b4bStock [27188, 555060, 813589, 1092117]
def p2b4bCuts : List Bound := [p1a2b4bFact]
def p2b4bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p2b4bData : Forest := fun _ => (0,0)
def p2b4bStates := dagTrace p2b4bMask p2b4bStock 4 p2b4bData
def p2b4bMoveCert : List (DagMoveRecord 256) := []
def p2b4bMoves := dagMoves p2b4bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b4bAutos : DagMovesOK p2b4bMask p2b4bGoal 256 p2b4bMoves := dagMovesOfCheck (by decide +kernel)
def p2b4bSample : DagSample := (0,0)
def p2b4bTags : Nat → List DagSignals := fun _ => []
def p2b4bCheck := dagCheckNode p2b4bMask p2b4bGoal none (dagKnownCloses p2b4bGoal p2b4bCuts) 0 p2b4bStates p2b4bMoves p2b4bLinks p2b4bSample p2b4bTags
def p2b4bRootAt (token : Nat) : Bool :=
  let s := rootState p2b4bStock 4 token
  !dagAllowedRoot p2b4bWitnesses s.2.1 || dagLocal p2b4bMask p2b4bGoal none (dagKnownCloses p2b4bGoal p2b4bCuts) s ||
  dagRef 0 p2b4bStates p2b4bMoves p2b4bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b4bRootAll_0 : treeBlock 0 32 p2b4bRootAt = true := by decide +kernel
theorem p2b4bRootAll : treeBlock 0 32 p2b4bRootAt = true := p2b4bRootAll_0
theorem p2b4bNodeAll : treeBlock 0 0 p2b4bCheck = true := rfl
theorem p2b4bRoots : dagCheckRoots p2b4bMask p2b4bGoal none (dagKnownCloses p2b4bGoal p2b4bCuts) p2b4bWitnesses (dagRef 0 p2b4bStates p2b4bMoves p2b4bLinks 0) p2b4bStock 4 = true := p2b4bRootAll
theorem p2b4bKnown : Known p2b4bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p1a2b4bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b4bLower : Lower p2b4bMask p2b4bStock p2b4bGoal 5 := by
  apply lowerDag _ _ _ _ p2b4bAutos _ _ _ p2b4bKnown _ p2b4bRoots p2b4bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p2b4bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def p2b3bMask : Word := 0xf000f000f000f000f000f000f000f000
abbrev p2b3bGoal : Word := targetWord &&& p2b3bMask
def p2b3bStock := projectDAGStock p2b3bMask sBase [0, 1, 4, 5, 6]
def p2b3bFact : Bound := (p2b3bMask,p2b3bStock,5,p2b3bGoal)
def p2b3bWitnesses := unpackWitnesses p2b3bStock [39500, 302156, 555052, 817180, 1088013]
def p2b3bCuts : List Bound := [p0a2b3bFact]
def p2b3bLinks : DagLinks := dagLookupLinks 0x0 0x0 2 1 1 1 0 1
def p2b3bData : Forest := fun _ => (0,0)
def p2b3bStates := dagTrace p2b3bMask p2b3bStock 4 p2b3bData
def p2b3bMoveCert : List (DagMoveRecord 256) := []
def p2b3bMoves := dagMoves p2b3bMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b3bAutos : DagMovesOK p2b3bMask p2b3bGoal 256 p2b3bMoves := dagMovesOfCheck (by decide +kernel)
def p2b3bSample : DagSample := (0,0)
def p2b3bTags : Nat → List DagSignals := fun _ => []
def p2b3bCheck := dagCheckNode p2b3bMask p2b3bGoal none (dagKnownCloses p2b3bGoal p2b3bCuts) 0 p2b3bStates p2b3bMoves p2b3bLinks p2b3bSample p2b3bTags
def p2b3bRootAt (token : Nat) : Bool :=
  let s := rootState p2b3bStock 4 token
  !dagAllowedRoot p2b3bWitnesses s.2.1 || dagLocal p2b3bMask p2b3bGoal none (dagKnownCloses p2b3bGoal p2b3bCuts) s ||
  dagRef 0 p2b3bStates p2b3bMoves p2b3bLinks 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b3bRootAll_0 : treeBlock 0 32 p2b3bRootAt = true := by decide +kernel
theorem p2b3bRootAll : treeBlock 0 32 p2b3bRootAt = true := p2b3bRootAll_0
theorem p2b3bNodeAll : treeBlock 0 0 p2b3bCheck = true := rfl
theorem p2b3bRoots : dagCheckRoots p2b3bMask p2b3bGoal none (dagKnownCloses p2b3bGoal p2b3bCuts) p2b3bWitnesses (dagRef 0 p2b3bStates p2b3bMoves p2b3bLinks 0) p2b3bStock 4 = true := p2b3bRootAll
theorem p2b3bKnown : Known p2b3bCuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p0a2b3bLower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem p2b3bLower : Lower p2b3bMask p2b3bStock p2b3bGoal 5 := by
  apply lowerDag _ _ _ _ p2b3bAutos _ _ _ p2b3bKnown _ p2b3bRoots p2b3bNodeAll
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · intro c h; cases h
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [p2b3bCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def prootMask : Word := 0xffffffffffffffffffffffffffffffff
abbrev prootGoal : Word := targetWord &&& prootMask
def prootStock := projectDAGStock prootMask sBase [0, 1, 2, 3, 4, 5, 6]
def prootFact : Bound := (prootMask,prootStock,11,prootGoal)
def prootWitnesses := unpackWitnesses prootStock [27188, 300104, 551473, 815152, 1075749, 1337877, 1608197]
def prootCuts : List Bound := [p1aFact, p0aFact, p3aFact, p2bFact, p4bFact, p0bFact, p5bFact, p2b3aFact, p6bFact, p5aFact, p2aFact, p1bFact, p0a2aFact, p2b5bFact, p5a6bFact, p1b2bFact, p0a2bFact, p3bFact, p0b3aFact, p0b4bFact, p2a4bFact, p3a5bFact, p3b6bFact, p1b3aFact, p4b6bFact, p1b4bFact, p0b5bFact, p2a6bFact, p1b2aFact, p0a3bFact, p2b4bFact, p0b1bFact, p1a5bFact, p2b3bFact, p4b5aFact]
def prootLinks : DagLinks := dagLookupLinks 0xcf033a1ce07361cd07340cd03302cb0b282c987241c903240c80b1c2c703182c603142c487120c483120c483120c407100c403100c403100c4030a3c2830a0c2830a0c2830a0c2830a0c2830a0c2830a0c2830a0c2830a0c2830a0c2830a0c2830a0c2830a0c283081c203023bf0efc0bf02fa1bd0ef21bb0ee82ba02e80ba02e80ba02e80ba02e80b88ee20b882de2b782dc1b702dc0b702dc0b702da1b682d81b48ed01b30ac25b082c20b082c01af86be0af82b26ac82b01ab86ac1aa86aa0aa06a42a3328c0a2868819f1a7c09f027a19e827a09e067619d827609d066c49a86662988a60197865e095925039402465910642190823a48e063808d863608d062e38a0e2238692143850210284020a382820628182060808a0017f09fa17e81f817e01f807e01f807d85f227a91e627791d077401ca37205c427101c407009be16d91a8768119a363998a2610d7a55e817625d0572156b13ee4d911514294f2c34c0b3026348e51fa0707189c5c3139c4070ba426400c8001 0x358019ac31cd63126b18d354639a8024d549869803355281a400cd10066a18c351261a631cd44a0690c7349279a6634d261f688cfb45265a0c3cd061f6798c72c03592024cf61e670c73200499ec4ccd18e638093186319ac48ce4a0628033106319af4acc3256180333187d8400ccb498e4992b20c4d9694cc731e6500d3252818c628c76246425031463988628c77a5618c7319e898ac3fc461c61a4cb0867d82c3eba7a25cc942bde893ec3890496458c99d862980c38ae61c5f31322864d1201abf624db30f6fa4a17af44bb61c5c252ef127f6a931ad4964d992e64c4f1e6208800d3a8022ed89974028ac9284f3d12398710e632743105c80a6e12996e93486193591902d929b6a94c9831ec2806ac4c814694d8400d5a24d20c03504326b319a511936ccc532e33181007594942c5e8960c4aac9284ebd123587100632af014d72552b5881592509c7a24630e1fcc6542940a04a7543d52a989348c3da14a655bd528de9154c54ab7ab55315aa587151250a7625d330e69587149256a37ab510cda85ea9409559e9284ebd127c0533d2509c7a24ec94271e88fc3309b6263e8091f066134640963144a98a1ec66130f54996264a0c71e804926628791984c495a5c6852431c780124b4946564a128f4b937a24930fa44c94ee00c8e92846bd12400531e9408e928463d12364a118f447e4aa43c94201e88f693e8b00ec53d121589306c3d894a1442501f4cacf4632879283fbd11f1294f293e847a541b12a198710b256847ab41b15a09870f063c8119b404941fde88fd2507d7a5be3d11ee4a0f4f4b797a23c30f9dc638e92507600ebaa501d24a0d725563928303d5539e8878c38354aa9624fc992583e3261618a3980d9c8038cb251629282c3d2d35e8888c4f3b61c17a52cad27e4a92c1e1930a8c51c409ee00376f00eb73155b58a898c386c32a35d571924a0d4f445f62babb1255187a96c38694a1b425099d282cc9403a4961a195ca8c66486201d00d0a002196ab8c92565e7abab3d2529e88c7251629282ebd2d25e888ec4f3961c19a52ca527e4692c1c193098c518409ec155c5f92baf4945764a0aaf4a5c625aa31296d8708494f5a49a9c24b0c8cae5c64b593199118806c034b155c5792b2b494155eaca8c565361c1fa5354926ea29353749618995ca0c7a426205019b278cd0680349d2514d928263d3d2de9694f45497a222b13cf98866cc38304a596a4fc8125832326487aaa3bd11198aa8ac383d4a12255710e4ac84c5741624a03120fd87a7cc383d4ad1e4944ee4a074f4b397a21c312cdd87e6cc3835aae1a495cce4a064f57317a5983d10600485f55c2e7ab96bd10b2aba5755c2a92b94c940a1e944e31c17012134944964a048f4b237a211312c8587e40c381f9288f494075e9638f441b6258d30fc658703064a173190b4944564a028f4b137a2094944464a020f4f0f7a5873d1435e8818c4b0b61f8530e02529e109430749603192c14c7e0863303310010068040100007f 14 5 13 8 0 6
def prootData : Forest := fun i => decodeNode 8 21 0x18d34d2819c940c831a6330fb1126586c3eb66264ca50255e9526c3e924a64300d211280fc9407b7a53cbd11e187ef0c38784993c0cf9e187ce8c386e624b449419de88ce93f676263280a190052c694c6049a2ea53561298b093455314a8c94141e88a0c4a50014a7255135880992504a7ab213159098708525041625a0b0e50587083256407ab200cd901ea87c9553e0149e4940ea4a06ef44376261a9900c989857256291a114c944a24a050f4b287a21430f8a0c9450029264a012c940924a042f442100e8fbd10792843c9401e9280eb0e0724ac36f561b62b0db0e06c66c372501a7a20d494065e9632f44199280c3d2c61e8830c3e1818e0c0074592802b2501401b0980704c09e240371200e893154458a82265411aae083d104128620942104a088250042ab81f2560f9288749403809e1d55c0d92b86c944364a01ac4b0d61c06a4d434c661b55c0c92b06494031eac18c560c61c0624dc3126a183360c19a0649442e4a016f4f0b7a585bd142de8816f550a7a2053154298701555c0992b04b15c2589212c480961e84b0e0252b41325108928043d2c21e8810c4b0861f8430e022ab80f2570792803bd5c1de960ef4407aae033d5c19e880d55d05aae02c95c164a00af4a0518e02c944124a008f4b047a202312c1187e08c380492881c9400de9606f440362581b0fc0d8700664a0331901c9440a4a004f4b027a2014944064a002f4f017a580bd1405e8802c4b0161f80b0e00529e029430149600992c04c7e0263301310008068040100207f00 i
def prootStates := dagTrace prootMask prootStock 10 prootData
def prootMoveCert : List (DagMoveRecord 256) := []
def prootMoves := dagMoves prootMoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootAutos : DagMovesOK prootMask prootGoal 256 prootMoves := dagMovesOfCheck (by decide +kernel)
def prootSample : DagSample := (0x68702b1dc82710d12c66700f9fc285c24168b26a150e4d83e148f03e4f188eca870048e4483c0e1705a392b188984a2c16cb239160f8566b170ec1a4536188b25d198e82e5729188d8650b8dc6637181c05c382492cc2651b0dcb07829168144a,43)
def prootTags := dagTraceTags prootMask 43 (dagTagBases prootStock 0x1ff14b9772dfb3decf57ee77bbf3a73ce17fdefcc0ce8c718255c6156b0775d95ba269375738 0xc3443c330da21d28752ec6f472b07b8e15f96ff88cb8c55f2e59217120431da5964e9157330 43) 10 prootData
def prootCheck := dagCheckNode prootMask prootGoal none (dagKnownCloses prootGoal prootCuts) 215 prootStates prootMoves prootLinks prootSample prootTags
def prootRootAt (token : Nat) : Bool :=
  let s := rootState prootStock 10 token
  !dagAllowedRoot prootWitnesses s.2.1 || dagLocal prootMask prootGoal none (dagKnownCloses prootGoal prootCuts) s ||
  dagRef 215 prootStates prootMoves prootLinks 0 token s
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
theorem prootNodeAll_208 : treeBlock 208 7 prootCheck = true := by decide +kernel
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
theorem prootNodeAll_m1_192 : treeBlock 192 23 prootCheck = true := @treeBlock_merge 192 16 7 prootCheck prootNodeAll_192 prootNodeAll_208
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
theorem prootNodeAll_m3_0 : treeBlock 0 128 prootCheck = true := @treeBlock_merge 0 64 64 prootCheck prootNodeAll_m2_0 prootNodeAll_m2_64
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m3_128 : treeBlock 128 87 prootCheck = true := @treeBlock_merge 128 64 23 prootCheck prootNodeAll_m2_128 prootNodeAll_m1_192
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem prootNodeAll_m4_0 : treeBlock 0 215 prootCheck = true := @treeBlock_merge 0 128 87 prootCheck prootNodeAll_m3_0 prootNodeAll_m3_128
theorem prootNodeAll : treeBlock 0 215 prootCheck = true := prootNodeAll_m4_0
theorem prootRoots : dagCheckRoots prootMask prootGoal none (dagKnownCloses prootGoal prootCuts) prootWitnesses (dagRef 215 prootStates prootMoves prootLinks 0) prootStock 10 = true := prootRootAll
theorem prootKnown : Known prootCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) p4b5aLower) p2b3bLower) p1a5bLower) p0b1bLower) p2b4bLower) p0a3bLower) p1b2aLower) p2a6bLower) p0b5bLower) p1b4bLower) p4b6bLower) p1b3aLower) p3b6bLower) p3a5bLower) p2a4bLower) p0b4bLower) p0b3aLower) p3bLower) p0a2bLower) p1b2bLower) p5a6bLower) p2b5bLower) p0a2aLower) p1bLower) p2aLower) p5aLower) p6bLower) p2b3aLower) p5bLower) p0bLower) p4bLower) p2bLower) p3aLower) p0aLower) p1aLower)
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

open PEqualNP.CircuitLowerBounds

def exampleCircuit : Circuit := ⟨[⟨.and, [0, 2]⟩, ⟨.or, [7, 1]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 6]⟩, ⟨.and, [2, 6]⟩, ⟨.or, [11, 5]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [10, 13]⟩, ⟨.and, [5, 6]⟩, ⟨.or, [9, 15]⟩, ⟨.and, [14, 16]⟩], 17⟩

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem exactLower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281980048777511850855830055456604160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t) : 11 ≤ t := by
  let raw : List (BitVec 128) := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000]
  let target : BitVec 128 := 0xffffececfca0eca0ffa0000000000000
  have lower : Lower (fullMask 128) (raw.map BitVec.toNat) target.toNat 11 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) prootLower
  exact hcsLower (n := 7) raw target 11 _ (by decide +kernel) (by decide +kernel) lower t h

end PEqualNP.Outside.V_meta_112644__k11

open PEqualNP.Outside.V_meta_112644__k11 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.V_meta_112644__k11 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281980048777511850855830055456604160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340281980048777511850855830055456604160 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t :=
  ⟨⟨exampleCircuit, by simp [exampleCircuit, PEqualNP.MetaComplexity.FanInTwo],
    by decide +kernel, by decide +kernel⟩, exactLower⟩
