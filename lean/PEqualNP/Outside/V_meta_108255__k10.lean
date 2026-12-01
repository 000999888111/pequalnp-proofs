import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_108255__k10_aux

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
    rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨f, good, rectangle⟩ := kw
  let label := fun p n => f (chartRow chart p) (chartRow chart (12+n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q/12) (q % 12) = w),
    rectW (chartWord chart w))
  have partition : Part (ws.map part) := by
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
      have bit := rectW_tb (chartWord chart w) (q/12) (q % 12) hp hn
        ((chartWordBit chart w (by omega)).trans h.1)
        ((chartWordBit chart w (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := avOK1_sound partition
  simpa only [rectOK1, List.map_map, Function.comp_def, part] using hw

theorem tightChart {goal mask : Word} {chart : RowChart} {ws : List Word} {fuel : Nat}
    (ok : ChartOK goal chart) (tight : ws.length = fuel + 1)
    (viable : WordViable mask goal (fuel,ws,[])) : rectOK1 (ws.map (chartWord chart)) = true := by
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
           chart.any (fun c => !rectOK1 (ws.map (chartWord c)))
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
    have noChart : chart.any (fun c => !rectOK1 (ws.map (chartWord c))) = false := by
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

def f7Base : List Word := [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc, 0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00, 0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000, 0xffffffffffffffff0000000000000000]
def f7Mask : Word := 0xffffffffffffffffffffffffffffffff
def f7Goal : Word := 0xffffffeef0c0c0c0ff00000000000000
def f7Stock : List Word := f7Base
def f7Witnesses := unpackWitnesses f7Stock [49760, 298052, 560194, 815152, 1077288, 1339416, 1608710]
def f7Cuts : List Bound := []
def f7Chart : Option RowChart := some ⟨[92, 93, 58, 59, 60, 61, 62, 63, 70, 71, 78, 79, 96, 100, 84, 85, 76, 77, 42, 43, 44, 45, 46, 47], rfl⟩
def f7Sample : DagSample := (0x8661159a03c462c98444461a9849a61321b0c874199845e6115988a462261a05e3a189846e462198894622a1c0563a169843a3c15984b63a179183e5c2d9703e3a1b8e85c462d0e82c46281c0a2610711890682a9849261141a06070161a08a65229844a6532198c870291185c3a321a094461b0e83c5c0f0f0a846170f02c562915898461b0f0c8622d1703c3e170f86c3e0e970363a269703a5d2c974aa5721188aa5c11188c8612c9703a3d26974aa5d2a9588a4620984c070301a042610e0f03c3a26170a85c0e170a85630188b05c0793c363b158ec663b2593c9a4f07138343a150e8643a25138984e0391c3239148e462392191c8a47321940c460c0e05038180e0844622118c061, 119)
def f7Links : DagLinks := dagLookupLinks 0xc6880c6880c6880c6880c6880c6880c6880c6880c6880c6880c6880c6880c6880c6880c6880c6880c6880c6880c6880c6880c6880c6880c6880c6880c6880c6880c6801c6781c6701c6700c6700c6700c6700c6700c6700c6700c6700c6700c6681c6601c6581c6580c6580c6580c6580c6580c6580c6580c6580c6580c6580c6580c6580c6501c6481c6401c6400c6400c6400c6400c6400c6400c6400c6400c6400c6400c6400c6400c6400c6400c6400c6400c6400c6400c6400c6400c6400c6400c6400c6400c6400c6400c6400c6400c6400c6400c6400c6400c6400c6400c6400c6400c6400c6400c6381c6380c6380c6380c6203c6102c6002c5f81c5f80c5f80c5f80c5f80c5f80c5f80c5f80c5f80c5f80c5f80c5f80c5f80c5f80c5f80c5f80c5f80c5f80c5f80c5f80c5f80c5f80c5f80c5f80c5f80c5f80c5f80c5f80c5f80c5f80c5f80c5f01c5e81c5e80c5e80c5e80c5e80c5e80c5e80c5e80c5e80c5e80c5e80c5e80c5e80c5e80c5e80c5e80c5e80c5e80c5e01c5e00c5e00c5e00c5d81c5d01c5d00c5d00c5d00c5d00c5d00c5d00c5d00c5d00c5d00c5d00c5d00c5d00c5d00c5d00c5d00c5d00c5d00c5d00c5d00c5d00c5d00c5d00c5d00c5d00c5d00c5d00c5d00c5d00c5d00c5d00c5d00c5d00c5d00c5d00c5d00c5d00c5d00c5d00c5d00c5d00c5c81c5c80c5c80c5c80c5c80c5c80c5c80c5c80c5c80c5c80c5c80c5c01c5b81c5b80c5b80c5b01c5a81c5a80c5a80c5a80c5903c5900c5900c5900c5900c5900c5900c5900c5900c5900c5900c5900c5900c5881c5801c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5800c5781c5701c5681c5601c5581c5501c5481c5480c5480c5480c5480c5401c5400c5400c5283c5280c5201c5200c5200c5200c5181c5180c5180c5180c5180c5180c5180c5180c5101c5100c5100c5100c5100c5100c5100c5100c5081c5080c5080c5080c5080c5080c5080c5080c5080c5080c5080c5080c5080c5080c5080c5080c5080c5080c5080c5080c5080c5080c5080c5080c5080c5080c5080c5080c5080c5080c5001c5000c5000c5000c5000c5000c5000c5000c5000c5000c5000c5000c5000c5000c5000c5000c5000c4f81c4f01c4f00c4f00c4f00c4e81c4d03c4c81c4b82c4a82c4903c4900c4900c4900c4900c4881c4801c4781c4780c4780c4780c4780c4780c4780c4780c4780c4780c4780c4780c4780c4780c4780c4780c4780c4780c4780c4780c4780c4780c4780c4780c4701c4681c4680c4680c4601c4600c4600c4600c4600c4600c4581c4580c4580c4580c4580c4580c4580c4580c4580c4501c4500c4500c4500c4500c4500c4500c4500c4481c4382c4380c4380c4380c4380c4380c4380c4380c4380c4380c4380c4301c4281c4182c4082c4080c4001c3f02c3f00c3f00c3f00c3f00c3f00c3e81c3d82c3d01c3d00c3d00c3d00c3d00c3d00c3d00c3d00c3d00c3c81c3c80c3c80c3c80c3c80c3c80c3c80c3c80c3c80c3c80c3c01c3c00c3c00c3c00c3c00c3c00c3c00c3b81c3b01c3a02c3a00c3a00c3a00c3a00c3a00c3a00c3981c3901c3881c3880c3801c3800c3800c3800c3800c3800c3800c3800c3800c3800c3800c3800c3800c3800c3800c3781c3780c3780c3780c3780c3780c3780c3780c3780c3780c3780c3780c3780c3780c3780c3780c3780c3780c3701c3700c3700c3700c3700c3700c3700c3700c3700c3700c3700c3700c3700c3700c3700c3700c3700c3700c3700c3700c3700c3700c3700c3700c3700c3700c3700c3700c3700c3681c3601c3581c3501c3500c3500c3481c3401c3381c3184c3082c2f82c2e82c2e80c2e80c2e80c2e80c2e80c2e80c2e80c2e80c2e80c2e80c2e80c2e80c2e80c2e80c2e80c2e80c2e80c2e80c2e80c2e80c2e80c2e80c2e80c2e01c2d81c2c82c2c80c2c80c2c80c2c80c2c80c2c01c2c00c2c00c2c00c2c00c2c00c2c00c2c00c2c00c2c00c2c00c2c00c2c00c2c00c2c00c2c00c2c00c2c00c2b81c2b80c2b80c2b80c2b80c2b80c2b80c2b80c2b80c2b80c2b80c2b80c2b80c2b80c2b80c2b80c2b80c2b80c2b80c2b80c2b80c2b80c2b80c2b80c2b80c2b80c2b80c2b80c2b80c2b80c2b80c2b80c2b80c2b80c2b80c2b80c2b80c2b80c2b80c2b80c2b80c2b01c2b00c2b00c2b00c2b00c2b00c2b00c2b00c2b00c2b00c2b00c2983c2980c2901c2900c2900c2900c2900c2900c2881c2801c2702c2700c2700c2700c2700c2700c2681c2680c2680c2680c2680c2680c2680c2680c2680c2680c2680c2680c2680c2680c2680c2680c2680c2680c2601c2600c2600c2600c2600c2600c2600c2600c2600c2600c2600c2600c2600c2600c2600c2600c2600c2600c2600c2600c2600c2600c2600c2600c2600c2600c2600c2600c2600c2600c2600c2600c2600c2600c2600c2600c2600c2600c2600c2600c2581c2580c2580c2501c2481c2382c2380c2380c2301c2281c2201c2181c2101c2081c2001c1f81c1f01c1e81c1e01c1d02c1d00c1c81c1c80c1c80c1c80c1c80c1c80c1c80c1c80c1c80c1c80c1c01c1c00c1c00c1c00c1c00c1c00c1c00c1b81c1b01c1b00c1b00c1b00c1a81c1a01c1981c1980c1980c1901c1900c1900c1900c1900c1900c1881c1880c1880c1880c1880c1880c1880c1880c1880c1880c1880c1703c1700c1681c1680c1680c1680c1680c1680c1680c1680c1680c1680c1680c1680c1680c1680c1680c1680c1680c1680c1680c1680c1680c1680c1680c1680c1484c1480c1480c1480c1480c1480c1480c1480c1480c1480c1480c1480c1480c1480c1480c1480c1401c1400c1400c1400c1400c1400c1400c1400c1400c1400c1400c1400c1400c1381c1301c1300c1300c1281c1182c1101c1081c1080c1080c0f82c0c86c0c01c0b02c0a02c0883c0801c0800c0800c0781c0780c0780c0780c0780c0780c0780c0780c0682c0484c0480c0480c0480c0480c0480c0480c0480c0480c0480c0382c0380c0380c0380c0380c0380c0282c0280c0280c0201c0102c0081c0001c0000c0000c0000c0000c0000c0000c0000c0000bfe83bfe80bfe80bfe80bfe80bfe80bfe80bfe01bfe00bfe00bfe00bfd81bfd01bfc81bfc01bfb81bfb01bfa81bf884bf782bf701bf681bf503bf383bf282bf201bf004bee04bed81beb84beb01bea81be805be408be381be380be105bdf04bde81bde01bdd81bdd01bdc81bdc01bda04bd981bd901bd881bd801bd781bd701bd602bd581bd501bd304bd281bd201bd181bd101bd081bd001bcf81bce03bcd81bcd01bcc81bcb82bcb01bc983bc803bc506bc402bc302bc281bc201bc102bc081bc001bbf81bbe82bbe01bbd81bbb84bbb01bba81bba01bb981bb901bb881bb801bb683bb601bb581bb501bb402bb381bb203bb083bad86bac82bab82baa82baa01ba981ba882ba801ba781ba682ba405ba302ba202ba181ba101ba002b9f81b9f01b9d83b9d01b9c81b9c01b9b02b9a81b9a01b9981b9882b9703b9406b9283b9201b8f06b8d83b8d01b8a06b8883b8801b8683b8601b8581b8501b8500b8402b8283b7f86b7e82b7d82b7c03b7b81b7b01b7a81b7a80b7a80b7a80b7a80b7a80b7a80b7a80b7a80b7a80b7a80b7a80b7a80b7a80b7a80b7a80b7a80b7a01b7a00b7a00b7a00b7a00b7a00b7a00b7a00b7a00b7a00b7a00b7a00b7a00b7981b7980b7901b7900b7900b7900b7900b7900b7900b7900b7900b7900b7900b7900b7900b7881b7880b7880b7880b7880b7880b7880b7880b7880b7880b7880b7880b7880b7880b7880b7801b7800b7781b7780b7780b7780b7780b7780b7701b7700b7700b7700b7700b7700b7700b7700b7700b7700b7700b7681b7680b7680b7601b7581b7501b7500b7500b7481b7480b7480b7284b7280b7280b7201b7181b7180b7180b7082b7080b7001b7000b7000b7000b6f81b6f80b6e82b6e80b6e01b6e00b6e00b6e00b6e00b6e00b6e00b6e00b6e00b6d81b6d01b6d00b6d00b6d00b6d00b6d00b6d00b6d00b6c81b6c80b6c80b6c80b6c80b6c80b6c80b6c80b6c80b6c01b6c00b6c00b6c00b6c00b6b81b6b80b6b80b6b80b6b80b6b80b6b80b6b01b6b00b6b00b6b00b6b00b6a02b6883b6880b6801b6800b6702b6602b6600b6600b6600b6600b6600b6581b6384b5f88b5e82b5d82b5c03b5b81b5b80b5b80b5a03b5981b5980b5980b5980b5980b5901b5881b5684b5601b5581b5501b5500b5500b5481b5382b5301b5104b5081b5001b4f02b4e81b4a88b4a01b4a00b4a00b4902b4802b4683b4601b4581b4580b4580b4580b4580b4580b4482b4401b4302b4281b4201b4181b4180b4180b4180b4180b4180b4180b4180b4180b4180b4082b3f82b3e82b3e80b3e80b3e01b3d81b3c82b3c01b3c00b3c00b3c00b3b81b3b80b3b80b3b80b3b80b3b80b3b80b3b80b3b80b3b80b3b80b3b80b3b80b3b80b3b80b3b01b3b00b3b00b3b00b3b00b3b00b3b00b3b00b3b00b3b00b3b00b3b00b3b00b3b00b3b00b3a81b3a80b3a80b3a80b3a80b3a01b3a00b3a00b3a00b3a00b3981b3980b3901b3881b3880b3880b3801b3800b3800b3800b3800b3800b3781b3780b3780b3780b3780b3701b3700b3681b3680b3680b3680b3680b3680b3680b3680b3680b3680b3680b3680b3680b3680b3680b3680b3601b3600b3600b3600b3581b3501b3500b3500b3500b3500b3481b3480b3401b3381b3380b3380b3380b3380b3380b3380b3301b3300b3300b3300b3300b3300b3281b3280b3280b3280b3280b3280b3201b3200b3181b3180b3180b3180b3180b3180b3180b3180b3180b3180b3180b3082b3001b2f81b2f80b2f80b2f80b2f80b2f80b2f80b2f80b2f01b2f00b2f00b2f00b2f00b2e81b2e80b2e80b2e80b2e80b2e80b2e80b2e80b2e01b2e00b2d81b2d80b2d01b2d00b2d00b2d00b2d00b2d00b2d00b2d00b2d00b2d00b2d00b2d00b2d00b2d00b2d00b2d00b2c81b2c80b2c80b2c80b2c01b2c00b2c00b2c00b2b81b2b01b2a81b2a01b2a00b2a00b2981b2980b2980b2980b2980b2980b2980b2980b2980b2980b2980b2980b2901b2900b2900b2900b2900b2900b2900b2881b2801b2800b2800b2800b2781b2780b2780b2780b2780b2701b2681b2680b2680b2680b2601b2502b2500b2481b2480b2401b2381b2380b2380b2380b2380b2380b2301b2104b1e06b1d02b1c02b1a83b1a01b1a00b1a00b1a00b1a00b1a00b1a00b1981b1901b1881b1703b1700b1700b1681b1680b1601b1600b1600b1600b1600b1600b1600b1600b1600b1502b1500b1402b1302b1300b1281b1280b1280b1201b1200b1102b1081b1080b0f82b0e82b0e80b0e01b0e00b0e00b0d81b0d80b0d01b0d00b0c81b0c80b0c80b0c80b0c01b0c00b0c00b0c00b0c00b0c00b0c00b0c00b0c00b0c00b0c00b0b81b0b80b0b01b0a81b0a80b0a80b0a80b0a80b0a80b0a80b0a80b0a80b0a80b0a80b0a01b0a00b0a00b0a00b0981b0980b0882b0880b0880b0801b0800b0800b0800b0781b0701b0681b0601b0581b0501b0481b0382b0203b0102b0002aff02afe81afe01afd02afd00afc81afc01afb81afa82af982af882af801af781af682af680af601af581af501af402af381af301af202af181af101af002aef02aee81aee01aed81aed01aec81aeb03ae904ae587ae403ae283ae084ae080ae080ae001adf81adf01ade81ade01add81adc82adb82ada82ad982ad901ad783ad701ad602ad581ad482ad401ad381ad301ad281ad201ad102ad002acf81ace82acd03acb04ac983ac980ac803ac683ac680ac503ac383ac203ac200ac083abf03abe81abe01abc83abc80abc01abc00abb81abb80abb01aba81aba01ab981ab901ab783ab780ab701ab700ab681ab680ab601ab581ab501ab402ab381ab203ab200ab200ab181ab180ab180ab101aaf83aaf01aaf00aaf00aae02aad02aac81aac01aac00aab81aab80aab80aab80aab80aab01aaa81aa982aa882aa703aa700aa681aa680aa601aa600aa600aa483aa480aa382aa301aa104aa002a9f81a9f01a9d04a9d00a9c81a9b82a9b80a9b01a9904a9900a9881a9782a9701a9602a9600a9581a9501a9500a9383a9184a8e07a8e00a8e00a8e00a8e00a8e00a8e00a8d81a8d01a8c02a8a04a8981a8980a8901a8900a8900a8900a8900a8881a8801a8781a8701a8681a8601a8600a8600a8600a8600a8600a8600a8600a8600a8600a8600a8600a8600a8600a8600a8600a8600a8600a8600a8600a8600a8600a8600a8502a8481a8480a8480a8480a8480a8480a8480a8401a8400a8400a8400a8400a8381a8203a8181a8101a8081a8080a7e84a7e80a7e80a7e80a7e80a7e80a7e80a7e80a7e80a7e80a7e80a7e80a7e80a7e80a7e80a7e01a7e00a7e00a7d81a7d80a7d01a7c81a7c01a7b81a7b80a7b01a7a02a7981a7882a7880a7801a7781a7701a7700a7700a7602a7600a7502a7481a7401a7400a7400a7400a7400a7400a7302a7104a6e06a6d81a6c82a6b82a6a82a6982a6882a6684a6680a6680a6680a6680a6680a6680a6680a6680a6601a6502a6500a6481a6480a6401a6381a6301a6300a6300a6300a6300a6300a6281a6280a6280a6280a6280a6280a6280a6280a6280a6280a6280a6280a6280a6280a6280a6280a6280a6280a6280a6280a6280a6280a6280a6280a6280a6280a6280a6280a6280a6280a6280a6201a6200a6200a6200a6200a6200a6200a6200a6200a6102a6081a6080a6080a6080a6080a6080a6080a6080a6001a6000a6000a5f81a5f80a5f01a5e81a5e01a5e00a5e00a5e00a5e00a5d81a5d80a5d80a5d80a5d80a5d01a5b83a5b01a5a81a5a01a5a00a5804a5702a5583a5501a5481a5480a5480a5480a5480a5480a5480a5480a5480a5480a5401a5400a5381a5380a5301a5202a5181a5082a5080a5080a4d07a4c81a4c80a4c80a4b82a4b80a4a82a4a01a4981a4901a4900a4900a4900a4900a4900a4802a4604a4306a4202a4181a4082a3f82a3e03a3d02a3c02a3a04a3a00a3a00a3a00a3a00a3a00a3a00a3a00a3a00a3981a3882a3782a3780a3701a3681a3680a3601a3581a3580a3580a3580a3501a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3500a3481a3401a3400a3400a3400a3400a3400a3400a3400a3400a3400a3400a3400a3400a3400a3400a3381a3380a3380a3380a3380a3380a3380a3380a3380a3380a3380a3380a3301a3300a3281a3201a3200a3200a3181a3082a3001a2f81a2f01a2e81a2e80a2e80a2d82a2b84a2886a2703a2583a2403a2283a2280a2280a2280a2280a2280a2280a2280a2280a2280a2201a2200a2200a2200a2181a2082a1f03a1f00a1f00a1e81a1e01a1e00a1e00a1d81a1d01a1d00a1c02a1c00a1c00a1c00a1b81a1a03a1981a1980a1882a1880a1880a1880a1880a1880a1880a1880a1782a1780a1701a1700a1700a1602a1581a1501a1500a1402a1283a1280a1182a1101a1100a1100a0f83a0f01a0e81a0e80a0e80a0e80a0e80a0e80a0e80a0d03a0d00a0d00a0d00a0c81a0c80a0c80a0c01a0b81a0b80a0b80a0b80a0b80a0b80a0b80a0b80a0b01a0b00a0b00a0b00a0b00a0b00a0b00a0b00a0b00a0a81a0a01a0981a0901a0900a0900a0881a0880a0880a0801a0781a0780a0780a0701a0700a0700a0681a0680a0680a0680a0582a0403a0381a0203a0181a0003a00009ff029fb089fa029f9029f8029f4089f3029f3009f2029ee089ed029ec819ec019eb819ea039e7859e5849e4829e0889de849dd829d9889d7849d7809d3889d1849d0829cc889ca849ca809c6889c5829c3849c1849c0829bf039b90c9b8029b8009b5859b3849b2829b1829b1019b0029af819af809af019ae819aa099a9029a7049a6819a6019a1899a1809a1809a1019a08199f8299d0599b04999049940a992049910298c0a98a0498a0098608984049828397e0997c0497c0097808977029758397501973839738097282972809728096e0996c0496a839698296901967839628a9628096201961819618095d8895c8295c0195b8195886956849550395383952829520194d8994c8294b82947099460294600941899400393f8193f0193e0293d0293c8193b8293b8093b0193a0293a0093981939019340a934009340093302932819300592e0492c049270a925049240291f0a91d0491d009190891704915839110990f0490f0090b0890a0290883907039068190680905829058090580901098ff048fd838fc828fc018fa838f58a8f5808f5018f4818f4808f0888ef828ef018ee818eb868e9848e8038e6838e5828e5018e0898df828de828da098d9028d9008d4898d2848d1828d1018cf048ce818ce018cd818cd018cd008cb048c8068c6048c3068c2028c1028ba0e8b6878b5828b4038b2048b1028b1008af048ad838a80b8a6048a6008a2088a0838a00189f8189e8289d8289d0189c0289c0089b8189a8289a8089a01899818948a894808948089480893828930189183890828900188f8188f0188e0288a088898188980885888850188402880878800187f8187f8087f0187e8187d0387c8187a84878058728b871038708186e8486e0186c8386a8486a0186981867848670186583863848628285f8685f0185e8185b868540f854008540085381853808530185281852018520084f8584f8084f8084d84849888478483e1383b8583984838038330a8310482f8382a8a8288482605824048228381d0b81b0481a818160981404813818110580c89801967f6177de307da877da017d7067d6027d4837d3827d0867cf827cd057cb047c40e7c2837c1037c0027bf027bc067bb027b8857b6847af8e7ae037ac837ab037a8067a7027a6027a3857a1057991079685796017900c78f8178f0178d8378d8078d8078d8078d0178c8178c8078a8478a0178804787817878078682786807858278482784807840178302781837800377f8177d8477c8277c0177b8177a8277a8077a8077688774847740177204771817718077082770807708076f8276e8276e8076e0176d0276b8376a0376981767847668276601765027648176382763807638075f8875f0175e0275c8375c0175b0275a8175a80759827598075882758017578175780757017570075700757007570075681756017560075483753827530175281752017520074e0874d8174c0374b8174b807478874584742867418273f8473d8473c037358d733847320372b8d72b017298372803727817220b720837200171e0471c8371b8271b0171904718817170371583715017148171284712017108370f0370e0270b8570b0170a8170a0170a0070589703056fb8f6fb806fb806fb016fb006fa816fa806fa016f7856f5846f3846ed0d6ec026ea046e38d6e2826e2806df076dd046dc816dc806d78a6d6826d4846d2846d2016d1026d0026ce046cd816cc036ca046c9816c9016c40a6c3026c2026c0836bf036bd046bc816bc016bb816bb016b6896b5826b5016b5006b0896ae846ac846aa846a9036a8026a6836a6016a4836a2846a1826a00369f8169f016998b698036970269681696806960169502694026928369182691016900268f8168f8068f0168f0068f0068b0868904687046850468383682036808367f8267e0367d8167b8467a826790367881678016728b671036700266e0466d8166d8066d0166c0266b026698366882668016670266681666016660066581665806658066188661016600265e0465d8165d8065d0165d0065c8165c8065c8065b8265b8065b8065a036578565682655826530565202651816510164f8364d0564b0464a81649826490164802647816470164681646806428864201641026400263e8363d8263c0363b0263a026398163882638016378163780637806378063780633886338063380633806338063301632026320063181631016308162f0362e0262d8162d0162c8162c806288862801626836260162502621086208162080620016200061f0261e8161d8261c8261c0161b0261b00619836190161704615836148261401612046110260f8360e0360d8160d0160b0460a0260883607036060260385603016028160201602005fe875fc055f60c5f6005f6005f5025f5005f4025f4005f3815f3015f1045ed085ec025eb025e9835e9015e7835e7015e7005e6025e5815e5015e5005e3045e3005dd0c5dd005dd005d70c5d7005d7005d7005d7005d2895d1825d1015d0815ce845cd825cd015cc815cc015cb815cb805cb015cb005ca815ca805c9825c8825c7825c6035c4045c3815c2035c0045bf025be025bd815bd015b8895b6845b6015ae105ad025ab045aa025a7855a5845a4035a30259f8759e8259d8259b0559a02599025958759482593825910558f8358c8658b8258a8258903588815838a5810557a8d57a01579815788257801577025768157582574035720456c8b56c0156a8356903568025668356582565015640256302562815610355e065578d556825518a5500354f0254a0a5488354801543895428254182539115320e51bad51a82518845180151604515025148151284512805118251082510805100150f8150f8050f0150d8350d8050d0150c0250a8350a015078550505504025038150184501804fd884fd014fc024f60c4f5814f5014f2854f2804f1824f0824f0014ef814ed054ec024eb024e9044e8024e7024e6024e4834de0d4dd024dc814db824db804d7884d5054ce8d4ce804ce804ce804ce804ce804ce014cd814cd804cd014cc024ca044c5894c4824c3824c3014c3004c2024c2004c0044bf814bf804be824be014bd814bd804bd014bd004bc814bb824bb804ba034ba004b9814b8824b8014b8004b7814b7014b5044b4024b3814b1844b1014b0024b0004af024af004ae814ae014ae004ad814ac034ac004ab814aa824a8054a8004a6834a6014a3854a1054a00249f8149d0549c0249b02499044980249781495844958049188491014900248a0c4890248489483824830148281480054800047f0247e0247d0247b834750d4748147401473024730046f0846c854660d466004658146501465004650046500465004650046481463824618445d0945c0245b0245904458814580145800457024570045700456024558145501455004548145480454014530245300453004518345180451014500244f8144f0144f0044e8144e0144d8144c8244a8444982449804490144900448814488044880447824478044682446804460144581445014448144401444004438144282442804428044103441004400243f8143f0143f0043e8143e8043e0143e0043e0043d8143d0143b8343b8043984439014388143801437814378043701437004370043681436804350343500434814338243282432804318243180430824308042f0342e8142c0542a04428834280142585425014240242283422014218141f0541e8141d8241c0341b0241885418014178141682415824110940e064078d4070140681405824050140402403814030140281402013fd0a3fd003fc023f68b3f6013f10a3f1003f0813eb8a3eb803eb803eb013ea813ea013e9023e8023e30a3e2813dd8a3dd013dc023dc003db023db003db003db003d60a3d5813d5013d5003d4813d4013d3813d2823d2803d2803d2803d1033d0023cf813cf013ce813ce803ce013ce003ce003ce003cd813cd803cd013cd003cc813cb823cb013ca813ca013c8833c8013c7813c6823c5823c5013c4023c3813c3013c3003c2813c2013c2003c2003c2003c2003c1813c0823c0803c0013c0003bf813bf013be813be013bd813bd803b9883ab1d3a3103949d3871b37a1a372103629f3569834a9833b1f32f97327903181f30c18300182f09f2e4982d2a42c7172bf102b3972a49e285be27227250c32471323d93232172289321d172131420b101ff971ed251cdbf1c1191b5181a69d19c1518d9d183151799316b9c160171581014c9713f9a1213d117931089e0e8c00db1b0bc3e0b2930a51b0863e07c93073130699305b9c03c3f032930289402090000c000001 0x1bc03186f01891bc09306ea30f1ba6c3c6e930f1ba83346e98cd1ba43346e08041bbe3286ef0c71bb80106ef8cd1bba31c6ef0cd1bba3286ee00d1bb601c6edb0f1b8a0286ed00a1bb4c3c6e100a1bb231c6ec0c71bb23286eb8ca1bb2c3c6ec18c1bae3306df0041b7a0106eb0041ba00106e78041b9c0106e68041b980106ea8041baac3c6ea00a1ba601c6e90041ba8c3c6e9b0f1ba4c3c6de8041b7ac3c6de8cd1b7ac3c6e580f1ba063c6e78cf1b9c03c6e880c9ba0c3c6e680c1b9ec3c6e600c1b9cc3c6e698c1b983306e5b0f1b9401c6e500a1b920286e4b0f1b8a6286e10ca1b903186e180f1b883346e400a1b8e01c6e3b0f1b8c9306e28c61b8cc3c6e20c61b8a6286e2b0f1b886246e19891b8693c6e10071b843286e080d1b7a0106e01891b7e6246e024f1b7e9306df0cd1b7c93c6de80c1b7ac3c6de0041b7601062d00d18b203461d00a18700286d0bd21b40f485fe004196af486dd00a1b7201c6dc0041b563486dd0cd1b543486dc8cd1b523486dc0cd17bcf486b63d21b6e0346db00417bcf486da80d17c00286d40cf9ab633668e80f97c00085ef3d21ab4f486da00a1b660105ef3d21b640286d89891b606246d798917be0345f000a186403461924d186203461800a186293462880d18a293462800d189e03462824d1b620346d80cd1b5e0346d39921b5c01061500d181c0106d680a1b5a018619a4d1b580285ef80d1b4c33e6a20cd9a3403e5ef802196a6406d580d1b540286d48041b5002861380d1b4ef486d300d1b4ac486d22521b4af486d23d21a323486750121a2833e67180f993e03262600a984c01e6060049a303486c7bd21b4633c6c73d21b4433c6c6bd21b4693c6d118f1b18f486058041b423486d00121b3e9486cf1921b363486cc0121b3ef486cd0cf1b3cf486cc8cf17bcf486ce8d21b380486cebd21b38f486cdbd21b3493c6cc98f1b30f485ef3d21b26f486c93d21b2ef486cb3d21b2af486ca3d21b2e9486cb1921b2a3486ca0121b2601c6c900419d204868b8d21ac69486a89921a660486b12521aa064869f8d21b2201c6c800417bc0086c7a521b1c6486c68d21b180486b63121b166486c50d21b120486c400a1ab4c486c3a521b0c3486c28121b0801c6c18121b043406c08cd1b003286048071afe0106bf0cd5afa3296be0c75af203e66180c989402a6120079af60126bd0d21af233e65a80c9af002a6bb8079aec0126ba80d1ae80286b98071ae40105ef3d21aeaf486ba3d21ae6f486b93d217bcf486b8a521ae06486b78d21adc0486b8bd21ae0f486b7bd21adcf4865a80c1ada0106b6bd2199c03c5ef00217bcf486b63121ad66486b50d21ad20486b63d21ad6f486b53d21ad2f486b400a1ad0f485ef3d21ace6486b30d21aca0486b3bd21accf486b2bd2188a0346b200a1ac8f4868b0d21a2633c6740121a9e64869f0d21a640486b18cf9ac403e66100c9ac202a61180798100126b0bd21a7a03c6b01921abe0486b03d21abef486af0ca1aba0286af3d21abaf486ae0031ab8f486ad80717bc0085ef3d21ab4c486aca521ab03486ab8121ab4f486acbd21ab0f486abbd21aac01c6ab3d217bcf486aaa521aa83486a98121aaaf486aa3d21aa6f4860e00a1aa401c6a93d21a2a3486890cf19ce0486a7a521a783486988121aa233e6a800f998203262200a9a9c01e6038049a9ef4869d8cf1a9cf4869d00f1a9a9486a60121a9af486a63d21a9631c6a50071a96f486a53d21a9262460f00d1a929346a40c7188603460d80a1a8c01c6a4bd218340286a43d21a8e63c6a33d21a8a00c6a2bd21a880285ef00217bcf486a1a521a846486a08121a86f486a13d21a82f486018071a80010601007180201c6a03d21a283486730121a7c94869e1921a6004868a0cf9a7e03e66000c988402a60c8079a7201269f3d21a7663c69780f18800346898cf99ca03e65f80c9a7a02a60c0079a7001269e3d21a7693c69700f182c0286890cf99c803e65f00c987e02a69d0079a6e01269cbd21a7093c69b98f17bcf4869b2521a6a64869a0d21a6cf4869abd21a68f486888d219c60486992521a626486980d21a6633e67180f993e03269680a9a5801e6958049a64f486978cf1a62f486970cf1a60f48697a4f1a5c63c696bd21a58f48695bd21a5201c6950071a52f486938071a5001c693bd21a4c0105ef3d217bcf485ef3d21a4a048692bd21a483346910ca17e601c68f80417e40105ee8041a48f48691a4f1a403285f80041a44f4869098f1a4033468fbd217ba01068cbd21a3c32868e80a1a3833468d8ca182603468d98d187a0346090071a3403468c1931a3264068cbd21a30c486710121a2c94868a9921a283486888121a2833e6880ca5a1831d68b80f997a03261e00a982201e67f0049a2cf486898cf1a2af486890cf1a28f48689a4f1a2463c688bd21a1c3286850c719fa0106470041a123286840ca1a20f48687a4f1a1c3346838c71a0c3286870cd1a0801c6868cd1a1a3246080071a103346863d21a1663c6850cd1a0e3286828cd1a143346848cc187602867e0041a1033e6838cd9a0c3266828c699c203e65e00c9a0802a6818079a060346810d019fe3286808d01a003346810cd1a0232867d8041a0032867f8cd19fcf4867e80d191c01067e8cd191c03c67e00a19f803467d81019f46405f780419f4c485f700419f203c5f680419a003c5f600419f2f485f580419a001067c00419f0f4867b80a17f403467b3d219ea32867a8cc19e80105ee80419e8f485ee80419e60345fb00d17ea0286793d219e23346788c919e00105ee80419e0f485ee80417ce01c67780417cc01c5f280717c80105ee80419def485ee80419dc00c6773d217bc0085ef3d217bcf485ef3d219da348676bd219d4f4866e80d18b203467600a19b002861c00a19ae03466e00d19ac01c67580d19d46406753d219c434867425219ce6486730d219c60486748cf99c603e65a80c99b602a66a80799a60126743d219ca33c673bd219c833c6733d219ca93c67218f19c6f486713d219c23286708cd19c003466f80a17f801066d00d19a802862ca4d19bc03462ca4f19ba63c66ba4d19b801c66dbd219b433061c18a19b202866b98919b093c61c18f19ae93466b00719aaf4866a0c919a6f485fe00417f803c66900719a2010668004199e0106693d219a2348668012199e01c643004190a010642804190801064180419040105f8804193ef4864080418b203461c00a17f80106400c7199c01065300d18fe01065280d18fc01063e804199a01062c80d199801063d80418f40105f480d1996028665004194602863c804194402863c00418ee010664804187002866400418ea01063a00417d002865080d18e601063900a18e402866380d198c010662804198801064f99018e001064fbd218de01064880418dc01063680418d80105f1804197a34865a81218d601066125219826486600d218d40106618cf996a03e65200a994001e64d00499200116348041984f4865f8cf18d0010660bd2197c33c6338041980f4865fa4f197c63c633004192e0105fe004192c01064a80417ba01065c804197af4865c004197832865d804197833465d004197603465d00a193c01c65c8cf99703365f500f992801065b80719260105ee804196c01c64900417ba0105ee80417ba010647804191c01064e807191a01064e0071918010645804193601c5ee804196803465800a195001065abd21966028657807194e01065900d195c0285f50041962028656807195601065a0cf996633665900f996203465600719540106580cf995e33665700f995a03465600a195201065580d1954028654807195033e6538cd97d403e62ca4d17d203465331218b294865299219429346523d219140105ee80418706285f400a1942624651b12194494861c19219429346503d219120105ee804191001064fbd217d601064f004193a03464e00a19360105ee8041934f4864c8cd19303285fe00417ba01064b8d217f804864b00d192a02864a00719263306490c9192201c6483d2190e01c647004191e348647012191a03464600a191601c645007191201c6440cf97d633664380f990c01c64280417ba00864225219066486410d217e20486380d2190233464000617ba00863fb1218fc64863e8d218f804863d98f18f43285f480a17ba00863cb1218f094863b8d218ec04863aa4f18e831c5f400718e6624639a4d18e401c5ee80218e204863830f58de33663100f98dcf48636a4f18d863c5f180f18d6c3e63530f58d2c3c63418c98ce33263080f98cc0325ee80218ca34863200d18c60286310cf98c233663000a58be01d62f0cc18ba3245ee80218b801c62e00418b601862d8c717ba01062ca4f18b463c6263d218a86246270d218b293462c18d18ae03462998918ac02862b00a18aa93e6290c6589a03e62300d98a2624628189189e3246199891866934619a4d18a8934629a4d18a4034628a4d18a093462780a18546345ef80d17be93062731218983406273d2189a034613a4d1898f48624a521878048624252188a6486220d21884048625a4f988e93260f0ca588631962500f97f4029624bd21890f4862080f188ef4862300a188af4862000f1888f4861f80f1886f4860d18a1884f48620a4f188063c61f8cf187c034609a4d187a01c61e3d2187601c61d80a17d20345fb24d186693461d24f187063c6133d2186462461898918603245f000a17c0624617989185234861ca4d187062861b80a185c62461b007186c01c61a98f985a32661400f983e0366161891828048615989183a34061a00d1866624619a4d1866624619a4d1864934618a4d1860034617a4d185c93461680a185893e615a4c984e33e60d0cd982603e5fb00a585401e61518d18529486130d01852f4861400a184e624613a4d184cf486111921822048611a52184264860e0d2183204861298f984063260f18a983632661200f97ea01d611bd2183003c6113d21842f4860b80f1840f4860f807183cf4860ea4c183431860e3d2182c03c60dbd2183462860cbd2183093c60b98f182c33c60a80a1828c4860998918269346090071822f4860800718200345f400a17ec9346063d217f803c60780a17ec3346070c9181a0346061901818f485f700d18160405f380617cc0185f280618003485f98121810948603992180c348601812181433e5ff8cc97f432a5fa8c7981203e5f680d9810f486028cf180403c603bd2180833c60080f180cf48602a4f180863c601bd2180493c60098f1800f485f600417fef485f580417fc3345fe8ca17f80105fd80417f601c5f480d17ec9345fd3d217f293c5f400a17f0c485fbb0f17ec6245fb24d17eaf485fa18f17e6f485f900d17e20105f90cd17e203c5f800a17e00345f78d217d403c5f7bd217dc3345f600f17daf485f580c17d403c5f60cf97d63365f500f97d293c5f418f17cef485f324f17ca63c5f180417c80405f180f17ba0105f100d17c46245f080a17c26305ef00217c00285ef80d17bcf485ee804146664c5ee01217b60285ed00717b201035881017b00285eb80717ac01031500d17aa0285ea00717a60105e8007179801027619294666424998d2901004a3c080f8d6003631480a8b180125e900717a20102c58070b140105e800a179601054e19294646422750d2900e04a3c000f8d5e03631400a979e0125e700a179a0105e600a179601c54d99294626424990d289d204a5e500f8d6203631500a8b160125e480a179001c4af802102e00827880212be02840b80709e20105e3810178c0345e280a178801c5e180417809545de99517763545db0150d5a0405e100d153464a508990926234a4030128efc03e5e080d8c4e02a2c48049780c545de19517743545da8150c4a0345df80a153264a508190926034a4028128efa03e35600d977c02a2c4004977ac545de25517723545da01509d864a509990925e34a4020128ef803e35580d8c4802a2c38049776c545dd25517726545d98150b0a01c5dc004153064a50799089d434a4018128ef603e35500d8c4602a5db804976cc545daa5517686545d98d5152e64a507190925c34a27481289d003e5d900d976202a5d8004975e0245d700416bef485d6a52175804835480d1612f485d5b12175404831100a141b2545d200c15432545d48d21750048537bd294bcf495373d209d6c414968d2974e33e401012974c03e3bd00c8d5002a3108078b080125d28120b0601054b19517486405d180d17440285d0804174065454a992173e3545cf01515280245ce804173863c35381017360105cd18c0c400345cc80417300105c88c7125864a4008d28ef033e3530cd8c3e32a2c10c7952804a275810972e0115cb1890b0201c2c00c7172a0405ca00d17260105c90c9172202454999294166424958d2972004a27400f8d4e03631000a971e0192c080492bc31427800212bc024278004171c04c5c680d17180285c580717140105c325517066545c00d516f605450399317126403bb8120ee603c5bab12952464a5c4190925434a4500cd4ffe04a5c380f8d2a03630f00a8afe0125c33d517046545bf8d516f405430e00d170a0285ba312952264a503190925234a44f0cd4ffc04a3bb00f8d260365c200a8afc0125c1bd517049545bf0d516f205427619297026424940d28ffa04a3ba80f8d2403630d80a8afa0125c03d516fe9545bf19516f005444f8d00af601c5be804152064a50299089d434a4a30cd4ff804a3ba00f8d2203630d00a96f80125bdbd516f49545bc99516f035454799294086424938d289d204a3b980f8d280365bb80a96ec0125babd516e89545af31216e69485b901216e200c56db0f15d293030c81016e063c2bd0100f86c4a5b7b0f89ce93530c98d55d06255470d294043424930128af40355b725516da6545b60d516d6054546995124a3543fd01216d40345b480416c60485b40ca0c2e0345b380a16c0c3e54619293ea6424920d296cc32a3fd8128ee203e34780d96ca02a2bc80496c80105b1a52151664a4fa190924634a3fd01289d003e34800d96c402a5b080496bec4c54519516bcc405b025216bef545af31516ba9545ae19516b63545ad01516b29345ac18d16ae3345ab00d16aa0245aa00616a600c56a30f15ce93030b01016a23285a700a1326c3c5a931289d6c4252924c924434a3fc8128ee003e34700a8c2a01e2bb80496a23285a680a0aec0402ba80416a0c4a573189551034a4f90d08ff004a3b780f969e03634680a8c2801e5a70ca169a0285a63128e50c3e273a4d4c2c635572989550e34a4f88d0924004a2bb00d56966545a50d516920543fb00316900485a380a0edc00c5a300c0c240285a280416883245a180916840185a080d168001059f80d167c03454319293de64248f8d28fec04a3b700f89ce03659e80a967802959d80a16740122778c51672034277803167004c59b810166c02859a8071668010598315165a6545950d5164a0544f599316666403b68120ed203c58fa52950a64a599190923c34a4398ca4fea04a59880f8d180362fe80a8ae60125983d516586545948d51648054345010165e03458f252950864a4f5190923a34a4390ca4fe804a3b600f965c0362fe00a8ae4012596bd51658c545940d51646054276192965664248e0d28fe604a3b580f8d120362fd00a8ae20125953d51652c5459419516440544388cd0ade01c593804150664a4f499089d434a49f0ca4fe404a3b500f8d100362fc80a964c012592bd51648c54591995164435454119293d064248d8d289d204a3b480f96420362fd80a964001258fbd5163cc5458eb12160e94858e01215b493c57224c0d0e04058d80316346302b700d0f7294a58ca4f8d0e93657198c89cc6295408d293cc34248d0128adc02958c315162e65458b0d5162a05454019512323543f80121628040589804161a0485890cd0d0a04058880d161493e53f99293b064248c0d296203363f88128ece03e58780d8bf002a2b6804961c010586b1214fc64a4eb990922e34a3f801289d003e58600d8bee02a585804961294c53e995160e9345853121612f54584315160e954583195160a354582015160694058118a160232858000a15a693c57124c0d0804057f80915fc01857e80315f631c57c00712ec93057e25289d6942526189922c34a3f78128ecc03e34180d8bec01e2b580495f631c57b8070ad40342b480415f494a57098c94f634a4ea8d08fdc04a3b280f8d0403657c80a8bea01e57c0c715ee01c57b2528e3c93e34224d95c063227318a54f434a4ea0d0922804a2b500a55eaf5457a19515e635457901515be93057881015e004856f24c15de6405770d015da04057600315d601c57500415ba624574b1015b69405740100be0034573b1015a89405730d015923285728100bde03457231015b493433d81015c603457131015a69345708cd158e32833d01015c00342f60100cfe0342f98100be403456fb1295bcc3e53c99293a26424898d290e03355658ca8fd804a3b200f95ba03631b00d4bd403456200a8ad001256e3d515b6c5456d25515b265453c19215b035456b81515ac32856a80a15a8c48569a5215a4048568a5615a06285678ca159c028566806159800c565a500cf00402f480a158601c56518c0ace0342b30041592c3e564252958e63e53b8d293a03425630c98fd604a3b180f8cfc03656280a8be201e34031015889402ff24d158601c561252958293e273a4d89cc62953b0d2939e3424888128ace029560195157e35455f0150fd200c55e81215780283b0803157603c33b00d157401055c8c9157002455b806156c04055a804156804055981014ea64a4e6990922034a3f48128ec203e55900d956203555800d09cc02a55780489dc31455700d09dc00c4af80a155a01c55600414946403af80f155603455500a154e0542b1807155201055199294906422750d28fd004a3b000f8ce80362f380a95500125538d5154464a523990921e34a2748128ebe03e55300d954a02a552004954264c5518d51544054550c951540c4854fa5209d664c4d4192153c34854e812132e63c4bd98c10806242d018912be02854e00715360102760021534c5454ca55153035454b81514da64c537990121c3543f38150e6c03c54531254fa94953a193541a64252319054dc6403af012952c03e33980d8bcc02a2b1004952a05854a00915260102760021524f54548a551520354547815151c034546c951518948545812151525454498d151033454380d150c00c276002150af545423151506354541015150202854049514fec4853f01214fb25453e18a14f632853d00a14f29302f181014f2c4053c25614ee3283380100bc403453b00a14ea00c276002148d25453a3d514e6c4853925214e234853801214def4a5123d254dcf48536b1294d893e53598f921a34a5350cf91943353f301294d203e3ae80c8cde02a2f08078ac201253400714ce01c4b401509d80085330d314ca3405320cd0ac001c53180414c4c54530a5514c035452f8151492658523195149464c27619212183544848d20fca0543f081214aac54528255148635451e01514bc64e52319294ba6424d498f93386364cc98c930062a4be98992d662052e0d2909231d4238c654b604a3ad80f8cdc0362f000a8b4e01d2d10064abe01252d01614b204052c00d14ae01c52b00414ab254527a52148434851d812133663433601014a803452299294a664252918d921634a4230c64fc804a3ad00f94a20362ef80a8abc012528495149ec485208d214740484bf98a0bba03452700a148864a526990949862a4850d2908a3193f18128eb203e33580d949602a2ae8049494f54524bd21490354523815148d254522b12148894851f8d21470048521c951484c48520a5214720484240ca0ab601c520004147e64a51f19093306324be189921234a45a8c74fc404a3ac00f8cd40362ee00a947a01251e4951476c4851d25214723482d300a147064a51b990921034a3f081289d003e51b00d946a02a3c68075468012515c95146604c51900714620102758021458f48518255145e6545170d5145a05451649613f49484ef192120c3544e10d2120433c3ef81513640483ed00f1457250509313541ac49509b10541094d501a5253d864d4f399252ac34d4838d292a03494828d2145433e4088134fc004a4058124fbc04851480f8eae03233480a8bb601e2ad004943325050025353f294a4fe25253f09484f219353ba64a4f019253b86484e50d3538234a4e30d253803485140cf936e04d4d881293660494d8012144e03e3ab00c8cd002a2ed0078ab20125133d1544af44512310d41ac3f50630e5414c38511a50d44493f4fb24dd3e69334f824b53dc92c510990d44063f4ec98dd3ac6334e998ad3a46274e7188539862050f8d0d43c33f50e8cf919233745f8ccd13832b4488c9d0de31f4300c6d05831540c0c5143804350d80fd43403e3cf00dcf380333aa80c8d7002b33380a8c8a02731a807cbb201e2da806cb360132ac0048a1000f27f80249e400850cc9514300584b3810142e03450b00a142a01c50a00409d6008509bd51424f48508a5514206545078d5141c054506c950e6a03050649512bc0485058041414f482758021412f545043d2140ec54503195140a354502015140725450100a14032545003d513fe6484ff0d213fa0484fe495137c34833180d13f60284fd3d293f2f494fc3d213b663e4820d2937e33e4e28cf537a33c3ee812935e03e3aa00c93ee02a2ec0078aae0124fb3d513ea6484fa01213e72544f90ca13e20284f849513de00c4f73d209d60084f6bd513d8f484f5b1513d49544f48d513d00544f3c9513cc01c4f2c9513c8f544f1a5213c43484f081213c12544dd8d20ba60284ef80713bcf4a4eebd253b8f484eda4f920634a4de0cf938833d4dd0cf0fb804a4d700f8ea603233100a93b401e2ab00493b2f544ec25213ae0484eb49513aa31c4ea00713a72544e89890ba80344e949513a29344e80c70cc20342e900a139e01c4e7495139a00c4e63d209d60084e5c951394f544e4a5213906484e3812138d2544e2b1213889482aa00713860104e13d29382f494e03d2137e93e4df24f537a93c4de18f937663d4dd18f120434a3ed812935a03e3a900c8cc002a2e880793720124dc495136ef544db252136a6484da0d213672544d93d29362f494d83d2135e93e4d718f920234a4d68cf8fb404a38980c935802a4d580793540124d418a13532544d4195134e3544d301512bc0242a9804134af544d225513463544d101509d863c4d0c9513409484cf8d2133c0484cd9900ba00344ce80a13392544cdb120aa401c4cd00413266404cb98a131601c4ccc9513303484c5007132e6544cb0d5132a0544ca0071326c484c925209d664c4c8812132031c4c78070b9e0344c7003106c6242a880a131a64a4c618f89ce6362e798a931634a4c50d0920004a2a88075312f544c4315130e3544c301509d86304c2c951308c484c18d213040484bf98d0cbe0404c080d13012544bfa520aa001c4bf00412ec6344bd98a12da01c4bec9512f83484b600712f66544bd0d512f20544bc00712eec484bb25209d664c4ba81212e831c4b98070cbc0404b90c712e201c4b800310686242a780a12de64a4b718f8cbc63627318a92da34a4b60d091fe04a2a780752d00544b5c9512ce04027619512d43544b481512d09544b399012cc04827580a12ca01c4b200412c601c4b10040a9c0104b080412c001c4af80212bcf444ae80a102e01c4ae00412b66403a700f12b40344ac80a12aa05427619292b06424a78d28fae04a3a780f8cb80362e680a8a5e0124aa01512aef544ab3d212a60544aa99512a864a4a9990929c34a2748128e9c03e4a900d92a202a29700492943404a10cd0a5601c49b80412a12544a68d012923344a08ca0a5401c49b004129e6544a7015129a64045e8d21298048292804129663c4478cf0cb604032d00d128633429200712720104a519292926424a418c928e34a4640d0928c3324338ca908831a3eb0128e9a03e4a280d8b9802a296804928863042f0cc0b960342e500a128634029180712700104a119292826424a0189927e34a4638d0912833649f0c9908631a3ea8128e9803e32c80d927a02a296004907e32449e00f127603049d0030a9831c49c81012700342828c6126e64a49b1908f5834a49a8cf8cb63362e58ca926804a463010908401a272804501a00e49980a102e01c49900409d4008498b151260954497995125c054487195125a64039a00f125802449580409d40084953d51252954494195124e05449300d124b254492252124604849118d124233449000d123e00c275002123cf5448eb15123865448d815123402848cc951230c4848b812122c62848a8ca1228028489a4c0b8e040489b10122432832b0100b8c03448880a122000c275002121e0544873d2521a64247b8cd51dc3293ea0128e9403e32a80d8b8a02a46d8049219254485b1212149484848d21210048483bd2920cf49482bd2120893e48198f920433e47f0cd51ec3294768c74fa604a48080f8e9203232a00a8b8801e46d004920001c47f80709d400847f19011e83344758ca11fa04846c00411f834047d8cd11f432847c80411f063c4750ca0ca604032900d11ee64a47b19091ea63247a0d091de32a4748ca51d03284720c68fa404a3a400f91e60362e180a91ae0124790cd11e201047818c11de3402e100d0b8202847719291da64247618991d63424750cd91d23354740cd11c631a3e88128e8e03e32880d91ce02a46b00491cc34047280411c864047198d11c434c4708d011c033446a80711be01041481511bc03c46e80c11b800c27500211b664a46d1908a5234a46c8cf8ca63362e10ca91b004246b80d51ac02946a80691a804046980d11a4c54468a5511a065446781511966542750d20fa0048290804119c0104498cd119a0344330ca1198028465c9511946404628120a4001028f804119325446200f0a3c0104640cd118e328461812118c01028e0040b2c01c46299291886424618d28fa004a27400f918403646080a8a440123c20044a340104600ca116201045fc95116001045b0ca117a31c457004117c65445e8d5117805445d8d0117433445c8ca11700103278100b7e03441c8c9116401045b99289d664245b0d2916a31a3e78128e8603e32700d8b7c02a28b8049168024459803116402845899291606424578d28e1233e3278cd8b7e32a457012908201a272804515af544562551156654455015113ec4044c18f09d433c4548101151254453a52114c64845281211486404498d0114604045100a114200c4503d5113ec5444f255113263c4328ca0b7a03444e80a10e0c404320cd0a780402de00d113063c29d810113925444db120a74034449010113401c44cb0f913064a44b990912a34a4318ca8f9a04a3a100f8c980362dd80a912c01e28b004912a63c44a0ca0a4e040449b120a320344490cc110e010448c95110c0104478c71106010448195111e354447015111a33444600411160484450ca11120102dd00d111000c443992910c6424428d2910833e2738cd8b7432a44181289ca0114413d51102c5444019510fe054438a4d10d66302750cc10fc03443ec9510f8c4843d99210f404843c98d10cc33443c00d10e093043b98f0a6a0404328cd0c9604043b00d10ea02843a00310e6f5443931510e295443618c10e0c404320d00c9404029a00d10d663029980d10df2544372520a6402843080d10da01c43624f90d664a43519090d034a4310cd8f9604a3a000f8c920362dc00a90d201e28a00490d06304338d00a4c0344332520a30028432a4f10c86304318cf10c43244308c910aa01043049510a801042f0c710a201042f99510bc35442e81510b834042d80410b404842c8ca10b001032401010ae01042b00310aa64a42a19090a634a4290cf8c903362730ca90a204a27280450a005427618909d4324427c95109cc48426a52109804842418a109602842500a109325442419210803282890071062010423c95108cc48422a520a2201c418004106c3282880071068328287807108864042198d107e31c421007105a01041c8c7108201c2860100a16034420195107e35441f015107a34c41e0d010763342850071074010275993107234841c0120a1201041b804106c63c323810106a01041a18c0b6e034419804106400c2980c7106264a418190905e34a4170cf8c8e3362db8ca905a04a272804503a00c416495103800c414815103600c41599509d435441501510526543e40031050c48413a52104c04841280a0e7a00c41224f104603c4110041042c3c41000c103e01040f009103a64a40e190903634a3e40128e7a03e40d00d903202a27280489d800840c3d209d600840b80209da314276803102c02840a80709e201040a19009d003c35b80d0c680284080d509d864a409990901834a4050128f3403e35b00d8c6602a2ca804901e3544093d51022f484070d510206542c98070b28010407992901c6422750d2901204a3cc80f8d6a03631900a901a012406195101725440519510123543cb01209ce04032080f09cc0342d880c0b3c0242728070a0801840400a100e01c27880409d2008403315100a95440219510063543f399510046403bc80f100202440000409d20083ffbd50ffc9543fe9950ff83543e08100f860343fda520ff40483e000d0ff26343fc0cd0fee0343fb00309d20083fabd50fe8c543f99950fe43543db00d0f720283f8b120fe00483da80a0fde6283f70ca0fda0283f624c0f6e0403f63100fd63283df8100f680343f500a0fd200c2748020fd03543f3bd24fcc6423ea0d28e6c03e3df00d8f6602a3d70048fcb2543f23120fc69483f10d20fc20483f03d28fbef493ef3d20fba93e3ee18f8fa634a3ed8cf8fb403e39a80c8f7a02a3d90078f5a0123de0100fb201c3d880d0fb001c2748020fae6543eb0d00faa3343d40070f580103ea1928fa66423e90cd4fa232939a00f8f760363d800a8a520123e80120f4e0103e78ca0f9c0103e698f0f540403dd00d0f980103e598c0f520343d780a0f940103d30070f920103e400309d20083e38100f8c0343e280a0f8801c3e1b128f84c3e3e0a528f809423db98d4f7e6253df0d28f7a3423de0c94f7604a3d500d4f740293dca528f7093e3dba4d8f6c64a3da9908f686323d98d28f643423d88c64f6004a3d480a4f5e01d3d71928f5a6423d60d28f5633e3d50cd8f5232a3d40128f4e0423d30068f4a0403d200d09f60542748020f46c543d12550f426543d00d50f3e65427481209e001035a00d0c620283cfc950f3d2542c90040f3a0283c58070f392543c50070f200283cd8070f346543cc8d50f100103c780a0f0e01c3cb0040ef200c3c30040f306543cb8d50f2c0543ca8100f280343c980a0f2401c2738100c8003c27300d0b600302ce8090f1801c3c899289d66423c80d28f1e04a3c700f8d6603631800a8f1a01a2c880489ca01c2808060a360102838030f180283c59928f146423c48d28f1004e3c38128f0c0423c280f8d6403632200c8c5e02a2da0098b4a01e2d08068a360123c200389fc0083c18090f040183778c70f020283c00070efe0103770c709d00083bf3150efa9543be1950ef63543768040ebc6543bd1900ef203c3760040dd631c3bc00909e00103750c709d00083bbbd50eec9543ba9950ee83543b98150e4e0343748040ee40343740040ee29483738040ee06343b78cd0e4c04039400d0dcc0103728c70edc00c3720c709d00083b6bd50ed8c543b59950ed43543b48150e380283718040ed00283710040ecec483708040ecc6283b28ca0e3603438f00a0dc00103b224c0e3a04036f8040ec8c403b18ca0e4a04038d00d0ec402836f0040dba31c3b08030db831c2740020ec03543af8150db601036d0040ebcf493ae9908e9434a39b0128e4803638c80a8eb801d3860048df801136c8040eb72543ad3120eb29483ac0d20db00103abbd28eacf493aabd20ea893e3a998f8e9234a3a90cf8e6a04a39180a8e3001e3858048df601136b8040dac01036a8040ea201c36a0040da60103a80070da40103688c70da031c2740020e9e6543a70150e0c0103a68d00e983343828070e960103a51928e926423a40cd4e8e32939a0128e4403638b80a8e2401d3a30048e8a0113a20040a380103a18ca0e0801c3848040e8463c3840100e060103810070e820103a018c0e0e0343808040e0001c39f8040dfe01037f0070e7c01037e8c70e7a00c2740020e7865439d8d50df20103888ca0df031c39d0100e7203439c00a0e6e01c39b1928e6a64239a0d28e6603639900d4e6203439800a8e5e02939700a0e5a01d3960048e560113950040e2001c37b8040e52c4a39430f8e4e94e39324f8e3a6353929894e4834a3918d08e4404a38400d4dec31c39080a0e4001c3878070dea01038fa528e3c93e38ea4d8e3864e38d98f8e3463238c8d28e3034238b8128e0e02937a0c70e2c02838a8070de601038a1928e266423890d28e2204a38800d8e1e02a3868048de40113788040de031c3870070e1a0283620030e1864a3859908e1434a3848cf8e103363838ca8e0c04e3828128a3804238200f8e0603638100c8e0202a3800098dfe01e37f0068dfa00837e1928df664237d0d28df204e37c0128dee03637b00c8dea02a37a0098de601e3790074de201c3780068d84008377bd14ddcf44376b10cdd8c3f375b0e4dd4c38374a50cdd093f373a4dcdcc933372a4b4dc892c371990cdc463f37098dcdc063336f98acdbc62736e9884db862036d8d0cdb433f36c8cf8db033736b8cd8dac33336a8cacda83273698c7cda431b3688c54da0314367810cd9c03f36680f8a380372a000ccd9802b365809cd9401f364806cd90013363803cd8c0093628020d8831c36180a0d8431c27d0120d8202436000609d000835fbd50d7c95435e9950d7835435b81009d203c35da520d7464035c8d00d6804027400f0c5803431700a0c6cc4031580d0d712542d20070b2001035bb150d6c35435a8150d68c483598070d640103588100d6001c35780409ce0083573150d5a9543561950d563543550150d38c4834db0f0d529403398d50d503403538100d4c0182738020d4af543521950d463543510150d36c3e34a24d4d4263533e9894ce434a3330d08cb004a35000d4d3e64834f0cd0d3a03434e3d28d36c4a34824d4d3463533e1894ce234a3320d08d3233632b8128d3003634b80d4d2c03427b80d09ce00834abd50d28c543499950d243543488150d20c483479920d1c32834680a09de03c2738020d18f54345b150d149543448d50d1005433da4c0d0e6403433120d0a94833d24c0d086403418c70d0401c34098c0cf2624340a500d006302fa3100cfe6242f62500cfe93433f0070cfac4a33e30f8cf694a33d24f8cf29362f9a4d4bd49343380d28cc234232b0128a7803532500a4cf001e33b80f0cec0342738020ceac5433a0150ce6f493393128ce2c3e2f198d4ce06253378d08caa04a29d80d4cdd254336b120cd89483359920cd4048334bd28cd0f49333bd20ccc94a332a4f8cc893233198f8cc433e2ea0ca4cc231932a0128cc003e29d00a4cbe93032f0d009ce00832eb150cb83542938d00cb604032d00d0cb202832c3128caec3e2e398d4cac62532a8d28ca834232980d4ca40293288074ca0c4828c80d0c9e0403270070c9a33c28ab100c9833c29aa500c9693032518c0c923243240100a183403238100c8c03c2738020c8b2543208040c8831c3200040c866543210d50c820543200120c7e02831f00709cc03427280709de00c31ebd50c78c5431d9950c7435431a00d09d203031cb120c7063431b8cd0c6203427400c0c6c9303168100c5c03431b3100c5604031ac950b4601c2c78040c689543198d50c64054318a520c6001c3178040be894031724f0c5a93031618f0c5663031500d0c5201c31400409cc008313b150c4c9543129950c483543118150c10948303a4f0c446402f30d50c4234031000d0c3e0182730020c3cf5430ea550c3865430d8d50c3405430ca4d0be063c30c2520c2e64830b24d0bde63c30a8cd0c2803430980c0c240282730020c22f543083150c1e3543070150c0e93e306a4d8bdc6322fd98a4bca34a2eb8d08b9204a30600a4c16c483050ca0c120283043d28c0e94a30324d8bda6322fb98a4bc834a2ea8d08c0a32a2e40128c0802a30180a4c040282ffa4c0bd6630300b128c00c3e2f61898be66252f51890bc634a2ea0d08b8e04a29a80d4bfec402ff18909ea0282730020bfaf542fe3150bf69542fd0d50bf20542fc3120bee9482fb0c70bea01c2fa2500be46302f9b100be49402f88070be0c4a2f7b0f8bdc94a2f6a4f8bd89362f5a4d4bd49342f10d28ba43422e30128b7803529a00a4bd201e27700c09cc0082f42550bce0542f33d24bca94a2f224f8bc69362f118c8bc23422e28128a660292f04950bbec482ef2520bba6482ee0120bb6f4a2ed3d24bb2f482ec24f8bae64a2eb18f8baa6322ea18a8ba633e2e90c98b8804a2e880f8a6401d2e818f0b9e3342730020b9c9542e68d50a4c3342e60100b960342e500a0b9294a2e424f8b8e9362e318c8b8a34a2e20d08b860352e100a4b8201d2e02520a300282df80d0b7c01c29aa500b7a63c2de18c0b7633c2dd00d0b72330289a4d0b703302858cd0b6e0342db00c09cc0082dac950b620102da0c70b600102d99950b643542d88150b600482d780a0b5c01c2738100b5a01c27280709dc00c2d60d509d86242748090b572542d53120b529482d40d20b4c6282740090b480282d180a0b4f2542d31920b1a01c2c70040b4a0102d218f0b466302d000a0b452542cf0040b4231c2ce8040b406542cf8d50b3c0542759930b3a0482ce00709ce04027300d09ca01c2cdc950b346542750c60b2801c2748060b326282cb0c70b2401c2740060b3063c2c80070b2e6302c78070b1c01c2cb0d20b2a6542ca0d50b260542c90d20b2202828d8040a2a3402c80cf0a263342c78cc0b1c3242c68090b180282c58070b140102728020b12c542c42550b0e6542c30d50b0a0542b11950b086402a20cf0b060402c10090b0201c2c000309ca0082bfbd50afc9542be9950af83542bd8150af43342bca520af03482bb98d0aec3342ba80d0ae80182728020ae6f542b93150ae26542b80d50ade0542b70ca0adac482b60d20ad66282b50ca0ad20282b424c0a6a3402b43100a7834029a0cd0ace3282b300a0aca0182728020ac83542b18150a240242850060ac4f492b09908a9634a2a30cf8a763362998ca8a5604a2900108ac001a2afc950abcc482aea520ab83482ad8120a220182ad3d28ab2f492ac3d20aae93e2ab18f8a9434a2aa8cf8a8a33229d0ca8a6431e2950128aa803e28f00d8aa601c2a900f0aa231c2880090aa00302a78c70a1e0242a700409ca0082a69950a9800c2a59928a946422a20cf8a923362a40ca8a5204a28e8108a1c01a2970044a5200e2a38ca0a360102a31928a8a6422a20d28a863362a10ca8a8231d2940128a1a01a2a00048a4401128d0040a7e63c29f3128a7ac3e29a98d4a7862529d8d28a7434229c8cc8a4e04a28c8108a1800e29c18c0a6e94a29b24f8a6a93629a18c8a6634a2990d08a623262930128a300422858038a6000c27980409ca0082979950a5c3542968100a580342959928a546422948d28a5033e2938cd8a4c32a2928108a4803529180a4a1401a2910d20a42f4a2900d28a3e33d28f0cd8a3a04a28e00f8a3603d28d00f0a3202a28c0078a2e02828b18f0a2a34028a18c0a263342891928a2264228818c8a1e6262870d28a1a33e2860cd8a1632a2850128a1204227680609ca0082844950a0a01c2820040a0e31c2808040a0c6542828d50a080542818100a040342808120a0002827381009cc03427680309ff25427d81509fc31c27d01209ee03427a80a09e601027e99509f835427481509f635427401209f434827c80a09f093c27b80d09ce01027b30f09ea02827300409e832427980409ca01027600209e4f4827580209d400827880209e0008277b0e09dc92c2768c509d864a27599089d434a27481289d003e27380d89cc02a27280487cc9561f2a55076294e19099586406541220d584863540f60d2833834209f8cd816c31e27201389c604a27101089c203e27000d89be03226f00a89ba02926e00a09b602626d00789b201d26c00709ae01a26b00489aa01126a00409a600e252c9408bef441feb0e076094e1a1a4b04ca6200f58d2833634209f0cd816a31e0280c509a402926880749a001126780240820082675570910c59266b158998c55265b15088495926525589929552642550788659263995898c65526299507c864a1d419085e43592620d589863552610d5063e34a1040164982056260015497e05412101283d403e0cd00d827a02a05a004897cf4423eb12497ac4123cb0f486e94925e250486693d1f199587dc6551f1195074e64e25d990897464125c990070e63d18f0d589703411710cf44820560f4812896e04125b00f83ec03d0de80f033203609e00a81660121f0a55874c94e1d2a53063a6561200d583d034a0f38d2033034209d8cd816431e25a8168968056259810896403e25880d896003225780a895c0262568094958024255807895401a2548048950011253804094c00e252c9408bcf441fe30e07c094a1a124b063864a132188047e34a0cb8d082743360588c7809e31425200949460112510024082008250d570910f592503d5893ef5524f3d50922c4a213a56493a95624e25549369541c0996493465624c99549306541ef992874864216c0d6492e35624b0d5492a35418d8d285a63350d60164928056249815492405411f01283cc03e0c700d827202a0580048922f5a23e3d28920c4e23cb12891ec3820f24f491c93520b24c47bc6561d1993891a6351b998c46343562460cd458433111e81583ca04a0c6810891603624500d49120340ac80c427002a057804891125a243c95890d25023db0f884a94d242a528908949241a5207ba6561bf99349046491cf990863235616b0d3490234911e015835404d24001288fe04923f01203c803e0c600d826e02a05700488fb25623e3d588f6f4e23d31688f2c5623c30e083a93d23ba4d48289311ee195873c64e1bb98f48ec63623a98d48e86341b898c46303561690d048e63362390cd48e23341600cc44760560f1812831604223800d88de03523700d02ae03109b00a815a0121eda55873a94e18b99584743560f10d283143420c48d0026a3360560c788da05a23601588d604e23501288d203623400c88ce02a23300988ca01e23200688c601223100388c200d23000308bf25022f3d107f6c381ed25287389421a0a4b062c64a131988047234a0f08cf82683360558c7809c31422e80348b800902080208b755c2213d648b4f5622cbd548b0f54213b1648aec5622b31548aac54225a5286d465922a19588a665522919507b264a1cd99085723592288d588a03552278d5062a34a1590ca42a4059227015889a055226015047004a0f000f831003609400a8154012225b16886cc4a20e30f889494e219a52889294220b24f889092c1ec195873464e22398a46b662518a0d5888c3291508c9446e0560ef812830e04209380d888a02a22200a488602807d00941520122214968883256220494084ac4d21fb12887cc4921eb12086a93e1eb99586d064d21e192472c6421898d5856e34d21d8d2446c0560a8013487404a21c81248700480ef00f830c03609300a815001221bc95886cc5621ab138836c3e21a2568866956219250882893e218a4b07ac6561ca99386be63121818a885e62921718a06b26251890d585623352168ca88583292158ca053e32511a81583ba04a0c2810824a03621500a885202921400a01f0025053804884ef5a2133d5884af4e2123d28846f4420d24c883293120c24c07aa6561ca19386cc64121118f462235615a8d0484233d11a01583b804a210010829c041096010083e03d0c100d824802a053004883cf5620ebd28838c5620db128834c4220cb104830c4020ba56882c95620aa53882894a209a4b07a86561c999388246291ab98946203561680d045603352088ca88203292078ca053a32511981583b604a0c0810834c0410c001002460360a580d424403420700a881a02920600a01ec02505280487a69561c9253861e6561190d583b434a0bf8d082423360900cd014831e2058168814056204813881004a203810880c03e20280a8808026201807880401a200804880000e1ff80347fc00c1fec9407f8f441fdb0e07a494a1c8a50868092c18719284c46201188d283b233e0bf0cd814631e0268c507f400d1fc80240820081fc5570788f591fbbd54702c591fb31546d49591faa5547da64a1dc990852e3591fa0d587e63551f90d5061a34a07901647e20561f801547de05411801283b003e0be80d823e02a05100487dd2551f6a56877094e1c525286f69421bb24f86c69361af24c86a292c1f6193870e64a1f599086e663e1f518d86b66321f498806183561470ca45143251f40c7450231911781583ae04a0be010823c03607480a41c20251f380741b201905080487cd2511f2c9407c8f4f1f1bd2c7c4f491f0bd147c0f441efb13c7bcc4b1eeb10c7b8c3f1edb0e47b4c381eca53c7b094b1eba50c7ac93f1eaa4dc7a89331e9a4b47a492c1e8990c7a06421e798fc79c6371e698cc79862b1e5989c7946211e4988066a34f1980d2c61634a1768d0c5cc33f1678cdc58c3331578cac54a3271e40c7c78e31b13b0c544c231412a013c49c04b11701284060430fe80fc3ac03e0d280dc2f60360b000cc29402b08e80a82040271e3007c78a01b068004c14001203b803c0c8009026002078925a1e1c9587852551e0c9507812501bfb13477ec4a1df312477ac481b4253477894a1dda5247749481dc99687706561c498f86f46361ba98c86c462a1ae98986a06201850d5852a34d1db8d2876c3491da8d2051a31d1448c6445a056078013476804a1d981247640480ea80f82f403608e00a81d001d070006413e0121d8c9447612501d7bd3c75cf4b1d6bd28758f491d5bd20754f451d4bd10750c4f1d3b12c74cc391d2b0e074894f1d1a52c7449431d0a4fc74093e1cfa4dc73c9331cea4b473892c1cd993c73464b1cc990c73063f1cb98f872c6371ca98cc72862b1c9989c7246211c8988066834f1978d2c61234a1c80d0c71e33f1c70cf85d63371728ccc59c32b1628c9c55c31f1520c6c4ea3151300c504a604f126812c45804a1c6810c71803f1c580f84020370fe00cc3a80320d200ac2f202a0af809c29201f08d807820201b067804c13c01203b003c0c600902580207149561c4a53871065a1c3995870c6421b898f870a6361ac98c87086201840d5870631d13f8c644560560e981282f004208d00d870401d06b806413a0121c0bd68700f561bfbd386fcf4a1bebd106cc9411be24f46f66561bd193860e3561498d046f233d11501583a404a07701046f003d0ba80d823202a04e00486eef4a1bb25586ea94e1ba19686e66561b919386e264a1b818d86ae6321b7988060c3561440c946dc31d13e8c644520560e881282e804208c00d86da01e1b600746d601c06a80641360121b531686d2c561b431386cec4a1b331086cac3e1b230e06c66561b1193860a3561488cd46c233111401583a004a0b981081d80351b000c422a02a04d00486bec4a1af25586ba94e1ae19686b66561ad19386b264a1ac19086ae63e1ab18806083561438c946aa31d13d8c6444e0560e781282e404208a00d86a801e1a980746a401c06980641320121a8a5586a094e181995844c3560e70d282e23420898cd813031e1a7816869c0561a6813869804a1a5810869403e1a480d86900321a3807868c01a1a2804868800e1a1c940684f441a0b0e068092c18119284be6201128d2839a33e0b80cd822432a04b8c7809431419f812867c04219e802408200819e55705e4f5919dbd545b0c5919d315457295919ca55452e65919c195866e65519b195066a64a19a190865c34a06701646660561990154662054112012839803e0b780d822202a0430048660956197a53865c65a17519385c864a165190858863e15518d854663214618a850c62613a188065a34e1710d286583421958d046543401610cf86523361940cd464e3341508cc864c32a1408c9864a314111815839604a0b70108220036042807818601d04200700ea019192004864601119100400dc00d190c94464125018fbd3c63cf4b18ebd14638f4418db13c634c4b18cb10c630c3f18bb0e462cc3818aa53c62894b189a50c62493f188a4dc620933187a4b461c92c186993c61864b1859928614643184990861063f18398dc60c63318298ac60862718198846046201808d0c60033f17f8cdc5fc33517e8ccc5f832b17d8ca45f432717c8c7c5f031b17b8c545ec314127813c49804b11101284000430fd80fc39403e0d100dc2da0360af00cc28e02b08780a8200027073807c1be01b17a804c5e8012179803c0c400902480205e525a178c9585e125016b31345dec4915ba5345dc949176995852a64d17619245d66421750d585923361548ca844205606601345d204a17401245ce0480e480f82d803608700a8106012061004410401017325585ca94e172195850a6261718d685c43561708d0858033e1700cd853e33216f8ca85bc32916e8ca04fe32616e0c504400560e401282d604208680d810201e16d80485b401116c80400d800d16c3d685aef5616b3d385aaf4a16a3d105a6c5a169312856a941168a4f45a0931167995859c64e149990459a63e16618f459663c1650d5859234e1540ca850831a10f815838e04a1640108194041047810058e03d0b400d821802a040004858c956162a5385886561618d685843561608d3858034a15f8cd853a33215f0ca84fa32615e8c5043c0560e301282ce04208580d80fe01e15e004857601115d00400d400d15cb168570c5615bb13856cc4a15ab108568c3e159b0e056495a158a52856093e157995855c64e14898d455a63215618c45566301550d5855234e1540d0850631a10e815838a04a0b3010854e03606400d411803415300c421002a03f004854a95615225385466561510d685423561500d3853e34a14f0d0853a33e14e0ca84f632614d8c504380560e201282ca04208380d80fa01e14d004853201114c00400d000d14ba56852c95614aa53852894a149a50852493e148a4d8520932147a4b051c656146993851835610d815838604a0b2010820c03606300a451602503e0048514956144a53851093e143a4c850c656142992850864214198d850435a1408d5850034e13f8d284fc34213e8cf84f833613d8cc84f431410d015838404a0b1810820a03603d807818201d03d00704f201213c00444ee01003300344ec95613aa5384e865610c8d5838234a0b10d0820833603c8c780f031c13981684e405613881384e004a13781084dc03e13680d84d803213580a84d402613480484d000e13380344cc00c132c9404c8f44131b0e04c492c13099284c064212f988043034a0e00cf82c23360818ca809031412f01284ba00d12e002408200812dd570410f5912d3d54358c5912cb1542a495912c25541e465912b99584ac65512a99504a864a129990819c3591290d584a23551280d5049e34a12581283f403e0d000d828a02a060004849c956126a5384986561258d683fc34e0fc8d2833e3420ae8cf828833607f8cc81ca32a06f0c9817e31e03a0c680c231412501383ec04a12481082b203e12400d81f403212380a81b202612300780dc01a1228020489251121c940484f4f120bd2c480f4511fbd1047cc4f11eb12c478c4311db0fc474c3911cb0e047094f11ba52c46c94311aa4fc468937119a4cc46492d118a4b046064f117992c45c64a116990c45864211598fc45463711498cc45062b113989c44c621112988044834f1118d2c44434a1108d0c44033f10f8cdc43c33310e8cac43832710d8c7c43431b10c8c5443031410b810c42c03f0de80f842a03710a00d842603310900ac42202a108009c41e01f107006c41a013106004841600f1050024412008104496840f2561034940354c4d102b1242a094d1022524406656078193440464910099084003560660d343fe3490ff01583f003e0cf00d828602a05f00483fa9560fe25383f66560fd0d683f23560fc0d3833a3420ae0cf828433607f0cc81c832a06e8c9817a31e0398c680c03140fb81683ec0560fa81082ae03e0fa00d81f00320f980a83e40290f880a01ae0260f800783de01d0f700700d801a0f680203d92510f5c9403d4f4f0f4bd2c3d0f450f3bd103ccc4f0f2b12c3c8c430f1b0fc3c4c390f0b0e03c094f0efa52c3bc9430eea4fc3b89370eda4cc3b492d0eca4b03b064f0eb992c3ac64a0ea990c3a86420e998fc3a46370e898cc3a062b0e7989c39c6210e6988039834f0e58d2c39434a0e48d0c39033f0e38cdc38c3330e28cac3883270e18c7c38431b0e08c543803140df813c37c04b0de81283780370dd80d83740330dc80ac37002a0db809c36c01f0da807436801b0d9804c3640120d880443600100d7803c35c0090d68020358f5a0d5bd58354f4e0d4bd28350f440a7250434e93d0d324c434a6560d219381dc6410d198f43443560650d0434233d0d0016833e0560cf013833a04a0ad80c828202a07e80981c601e06e006817801203900380be0080ce49443372500cd3d3c332f4b0cc3d1432ef440cb313c32ac4b0ca3128326c430c930fc322c3e0c830e431ec380c7253c31a94b0c6250c31693f0c524b431292c0c4193c30e64b0c3190c30a63f0c218dc2586350c198cc30462b0c0989c3006250bf98842fc6200be8d3c2f834b0bd8d282f43430bc8d082f033f0bb8cdc2ec3330ba8cac2e83270b98c7c2e431b0b88c542e03140b7813c2dc04b0b681282d80430b580fc2d403704780d42d20330b400ac2ce0270b3007c2ca01b0b2004c2c600f0b100242c20080b025582be94e0af19582ba3560ae0d282b63420a00cd817631e0ad01682b20560ac01382ae04a0ab00d81ec0320aa80a81aa0260aa00780d401a0a980202a4c5a0a8b1582a0c4e0a7b12829cc420a6b0f8298c380a5a4f82946560a499381d86350a418c428e3560640cd428c3310a281682880560a1813828404a0a0810828003e07e00981c401e06d806817401203880380bc00809fc94427d25009ebd3c278f4b09dbd14274f4409cb13c270c4b09bb10c26cc3f09ab0e4268c38099a53c26494b098a528260943097a4fc25c93e096a4dc258936095a4cc25492d094a4b025064f093992c24c64309298fc24863709198cc244632090988424062008f8d3c23c34b08e8d2823834308d8d0823433f08c8cdc23033308b8cac22c32708a8c7c22831b0898c54224314088813c22004b087812821c04308680fc21803708580cc21402b04600a4212027084007c20e01b083004c20a00f0820024206008081255820294e08019581fe35607f0d281fa34207e0cd817231e07d81681f405607c81381f004a07b81081ec03e07a80a81a602607a00780d001a07980201e495a078a5581e094e077a5281dc942076a4f81d8936075a4c81d492c07499581d064e0738d5818c3290730c941ca05607201281c604207100d8170012070a5581c094e06f99581bc35606e8d281b834206d8cd816e31e06d01681b205606c01381ae04a06b01081aa03e06a00d81a603206900780cc01a06880201a0956067a53819c65a066995819864e065992819464206498f819063606398c818c62a06298981886200618d5818434e0608c9818005a05f815817c04e05e812817804205d80f817403605c80c817002a05b80980e000e02e802016d25105ac940168f4f059bd2c164f45058bd10160c4f057b12c15cc43056b0fc158c39055b0e015494f054a52c150943053a4fc14c937052a4cc14892d051a4b014464f050992c14064a04f990c13c64204e98fc13863704d98cc13462b04c989c13062104b988012c34f04a8d2c12834a0498d0c12433f0488cf81203370478cd811c3330468cac11832a0458c9c11431f0448c6c1103150438c5010c04f042812c10804a041810c10404204080fc10003703f80cc0fc02b03e809c0f801f03d806c0f401a03c80240f000803ba5580ec94e03a99580e83560398d280e43420388cd80e031e03781680dc05603681380d804a03581080d403e03480d80d003203380a80cc02603280200c8956031a5380c46560308d580c034a02f8d080bc33602e8c780b805a02d81580b404e02c81280b004202b80f80ac03602a80c80a802a02980980a401e02880680a1250027bd1009cc38026a4b009864a02599080946200248d28090314023812808c03e02280d808802a0218048084009020802008125101fc94007cf4f01ebd2c078f4501dbd10074c4f01cb12c070c4301bb0fc06cc3901ab0e006894f019a52c064943018a4fc060937017a4cc05c92d016a4b005864f015992c05464a014990c05064201398fc04c63701298cc04862b011989c044621010988004034f00f8d2c03c34a00e8d0c03833f00d8cdc03433300c8cac03032700b8c7c02c31b00a8c54028314009813c02404b008812802004300780fc01c03e00680dc01803600580cc01402b00480a8010027003807c00c01b002804c008012001803c004009000802000007f 20 7 13 12 1 9
def f7Data : Forest := fun i => decodeNode 12 25 0x930dc519a6bf0cd35f4651afa034d7c61e6ae30f3515879a10630d081986840043311879972c3ccb461e65830f32a00658d4c3cc6961e63430f319cc618ce330c6761e63100a318187988e028c2c61e61030f3079879836624c1b49e60a0ca304c06981493cbf74985fba4f2fbd8797d8010bdd0085e58cd2e90669746334ba201a5c40042e200696e0028b3200859900a2c680695c0334adf01a56f8042b4c03158c028ac201a54b80a2a5c02152e028a877a453c80d29d9e914e8f48a7349e53598f29ac6914be048a5f7a452a3d22939e91492f48a487a451fa4f28fcc7947ef48a384a451699228b469145a048a2d00e51600428b003944e010a274a4512992289469144a048a253245120d22890091448028a234a45110d2288809144401ca210245100d0287c66943e328a1f00850f8cd687865343c31da1e00950f0d2287467d43602aa1b00f50d804a86de91430f48a177a450b3d22855e91424f48a117a45083d2283de91418f48a087a4503bd22819e9140af48a037a45003d227fde913fcf489fc19f4fc80fa7e5e913f0f489f67a44fabd227cde913e4f489f000e4f83d227b1e913d6f489ea7a44f4bd2279de913c8f489e37a44f13d2278067d3ba03e9dd7a44ee3d2276de913b2f489d87a44eb3d22755e913a4f489d131e4e8bd22741e9139c0289ce7a44e53d22725e91390f489c401f4e0bd2270005537cf489bd49e4de807a6ede9137493c9ba31e4dd3d226dde9136cf489b519f4d8bd226c1e9135ef489ae49e4d718f26b9e9135af489ac7a44d58072635e9131601c96f7a44b6804259de912a8f4894a49e4a53d22508c792843349407a449b8ca249405124033491931a48980d2445e9121cc4890e01f4833d22415e91208f4890349e48198f240de91204f488f749e47b8cd23d46491e0f488ee31e4770cd23b06611d633e8e919b4748c9a3a46351d202a8e901a4740cd238c6511c63288e219a470bd2236c6691b20348d702046b312232de9118af488b10144513d2226066112af4888701a43abd221ac6490d0f488557a4418bd22075e9101e0287f701a3f53d21f9c67cfbef487de7a43eebd21f71278fb863c7dc7a43edbd21f50668fa40347d10143e880d1f0cc78f8201c7c07a43df0cc1eec050f7293c7b649a3da8071ed5e90f663247b07a43d73d21e2c690f1204878900e3c30041de4020eea0107740143b78041dbc020ed601076a01a3b10041d88020ec201076019f3ab3d21d55e90ea8f4875349e3a998f1d4de90e9433474801a3a380a1d1c67ce8a33674500e3a18071d05e90e6c33e73219b39900f9cc8068e6033e72f19b39780f9cbc068e5c02872e01a39600a1cb0038e5833e72b19b395b121ca0c90e50f4872462438ea521c75268e36f487197a438a0041c4c068e240287120083893d21c30668e1632870b1a438380d1c18050e0c01c7051983820c91c08038dfaf486fc1a437d0121be8068df20286f900e37c8071bdc038dea33e6f201f3790071bc0020de09486ee3243770d21bb8668dda0186ec6243751921ba8690dd40486ea31e3740ca1b9d890dc89486e41a43720121b91278dc431c6e149a36f8071b7c090db8c3d6da19b36d3d21b65278db263c6d961f36c30f5b61878db06326d819936c00c9b60690da00346cf0143678cf9b3866cd9c0296ce00eb670cc1b34648d960106c418e36118f1aa9268d3863469c01a34e00a1a6527cd2e93467e49a33e80d19f5268cf893467b01433dbd219c8068ce4f4867049f33400f99a1e90ccef486667a433280a1995e90cc8f486637a43313d21985278cc263c66119e33080d1960038caef4865501432924f188d268c106286080143040071814c7cc0603460149a2f9a4d17c5268be00345f049a2f7a4d17b8050bdc93e5eb4992f598d17a9e90bca0285e549a2f1bd21788c7cbb403e5da7a42ecbd21761e90baef485d600e2eb3d21755260baaf485d47a42e998a174de90ba493c5d231e2e90cf1748050b92c485c849a2e3807171de90b8a0345c20142ba8c9159c068accf485620202b08cf956407cab2f485587a42abbd21559278aac63c5567a42aaa4f1554c78aaaf4854b7a42a30cd1514650a8a01054500e2a0bd214ed278a76c4853661e29b24d14d5e90a6663c5337a42958cd1498078a4c0345247a42908cd1485e90a3e33e51b19b28d80f946d278a3463c5197a428924f1448c78a2404050b01e28518913e0c609ec0284f001a277bd213b00209d20484e501427200713900209c80284e200e27100413880509c001c4e000827000713700209b80284da00926c80a13600209b00284d600e26b00f93540509a801c4d402026780d133c05099e01c4cf00826780d133406c998c544cb01426500a93258a89909544c862a262a551314ca898a0104c4009261b1513092a89846544c21aa26100d93000549800124c001225f80412fd29097c0484be62425e81212f46909760484bb19f25d00f92e80909726404b701a25b80a12dc02096e6544b61aa25b01512d802096a63c4b400825998c12c80209620104af008a5698912b00809560344ab0082558c912a804895204a4a800ca5401312880689440284a200e2510041288c8094064249f01f24fbd5127805093a02a49c7aa24da55126cc84932f544984aa24c195126002092e0124967aa24aa551254ca892a354495015249804924dea89249544924a4248812124401892063c48d61f2452551224ca891235448902a24480d121c02090e3284850142428ca92100549080104824a424080a91fc0248fe94847c7aa23db1511ed2a88f665447b1aa23d81511ed2688f463447a19a23d00d11e80488f201847900623cb1291d46508e8c4a47201b2390ca11c40508e2c4a46f32a2370d511b80a88dc04846c01423580c11a80208d232446801223400611980688ca01046501a23180d11880548c202946101423080491840688bc04c45c02022e00a11700388b801045c32022d190916407c8b2f5445801a22b80d9159ea88aac54455321229bd511498a88a46544520082288049141ea889ec5444f32a2278d5113c06c89a01244d7aa226315113189089604844b00622498c111d27c888c5444332a2218d5110c0a88860404410082208cd10fc06887e33643e01b21f00410f189087603643900921cb1210d9ea886ac544354aa21a99510d46a886a0544354a021a18a10d065086802843401221900610c801886494a42f18e21725290b005485831c42b00e215a5290a5ea88506544281aa21401510a008084e0484263202128d0109408084a00c42400e211804108988083e04041f62020f0d0107808083cc4041d01a20eb10107066883803441c62520cb0f906406c832f5441862a20c2551060ca883035441802a20c0ca105c05082ec484164a420b01210592b082a62841519420a80a105403082800c4144a020918c104587c82094a41031f2080c9904005482094040f00e207a52903527c81a65440c1aa206015103009081402840901e204004101c64880c02440600c202010100c02080604040102020000d8ffc06a7fe0343ff0091ff80d0fec0387f20103f901a1fb80a0fd80207e80123f31aa1f900d8fc00547e00123f01aa1f70150fba4a87dac483ed4a41f68d20fb40907da01c3e70081f3b150f952a87ca3543e502a1f280f8f8c0b07c40243e20081f13d50f812a87c03543e002a1f000d0f7e4a87bc9483de0241ef4950f74c687ba3343dd01a1ee8030f71ea87b4c543da1aa1ed0150f680507b32543d86241ec0120f624a87ae6283d71941eb80a0f5d8807aa9583d51941ea80a0f540187a8f543d26241e92520f486907a40483d27a51e8bd20f458947a293e3d131f1e88cf8f4407c7a201c3ce00e1e60d30f206807903343c80081e43150f152a878a3543c502a1e29938f08c8478434a3c20251e10160f040807820343c100e1e08040f064a87800343bf3211df18d8ef806c77d2543bd6241de80a0ef0c8477662a3bb0151ddbd50ee9e907743543ba02a1dd4950ee58907729483b992a1dc3120ee12907700103b73251db1908ed802476d2543b56241daa520ed469076a64a3b33211d980d8ecc0547660123b30261d90070ec80207649543b032a1d80d50ec00a87612583af9281d70cf8eb807c75c33e3ad01f1d6bd14eb1e88758c433ac4a19d624fceb0c8675863f3ac1a19d60cfceb067c7580433ac01f9d600f8eb24a87560583ab01a1d580a0eac0387560103ab7aa1d4bd20ea52a87526543a91aa1d48150ea64a87512543a70081d3bd20e99ea874af483a562a1d29950e946a874a0543a592a1d200a0e924a8746f543a33241d18d20e8c0907472543a20141d13d28e85e92742f483a10151d0bd50e80c907400483a092a1cf8ca0e7c05073f25439e0061cf3d20e75ea8738f4839c62a1ce2550e706a873805439c92a1cd8070e6e4a8734f5439a4a41cd0d20e6809073525439900e1ccbd28e61e92730f4839849f1cc0078e61ea872e9483970241cbc950e5863872c01c39692a1cac950e5126872831c39400e1ca4950e4c018726f4839292a1c8bd50e452907226483910241c8c950e418907209483900081c83d28e3de9271ef4838f49f1c7a4f4e3d27871e63e38f31e9c798f0e3c02471f25438e7aa1c72520e38c9071c34838e92a1c6bd28e31e92718f4838c49f1c618f8e3067c71802a38c00f1c60048e324a87146543891aa1c48150e25ea87049543821aa1c10150e0a4a87009483801a41c00120e000506fb25437b6241bd8040dea4a86ec34837632a1ba8d50dd40a86ea01c3746241b9a520dcc0906e631c37200e1b90030dc0c946d863e36c1a51b60d08db1ea86d6c5436b1aa1b58150dae4a86d2c483691a41b48120da40686cd2543634a41b18040d8a4a86bc34835e32a1ae8d50d740a86ba01c35c6241ada520d6c0906b631c35a00e1ad0c70d600386b000c3573251a998f8d4c6946a634235392a1a88d50d400a86a095434f3201a70120d3803869601034b00e1a48040d2402068e01c3450041a03d10cfc05067a01033d32019e00d0cec0506746423377aa19abd20cd4ca866864a33232119900d8cc805466525433032a1978150cbcc8065c04832e31e1969928cacc8465663232b1a51958cc8cac06c65663032a1a01949928ca0c846506263281a51940c98ca005465003c3260181930030c9808064a0343253251919908c8c67c64604a3230141910040c898a864095432032a1900150c80c8063e02431e00818f3d50c712a863865431c02a18e00d0c6e4a863494831a02418d18d0c6466863203431900618c3d50c598a862c65431602a18b00a0c564a8628c4831402418a18a0c4c6506260283136201888ca0c4405062200c31002a1873d24c30c8461925430b624185a520c2c69061604830b7a51853d24c29e9061493e30a31f1850cf8c2807c61401c30700e1829900c0809060434030119a1808ca0c0402060263c30032517f9908bfcc645fe3422ff01b17f8cd0bf80205fc6302fd1a017e9928bf0c845f86262fc1a117e0cd8bf066a5f83342fc01517e0d00bec0205f66402f931a17c8d30be46805f23342f900817c80f0be00605f000c2f832517a9908bd467c5ea0422f501a97a80a4bd40345ea0402f401a17a3150bcd2a85e66542f302a1798040bc40685e00282ef92a1771900bba4a85d83342eb1941758040bacc945d06422e81a517400d8ba00545d03282e792a1731950b906a85c80542e41a01718cd0b8c6505c60102e332516f0d28b786345bc0242dd00616e80a0b70c945b46422da1a516d0128b69ea85b29542d932a16c8150b640805b12542d74a416b9920b5c0905ae6402d602016b00a0b540185aaf542d462a16a2550b500505a52542cf6241678070b3587c59864a2cc3211660078b30c785963282cb6241650cc0b264a858c6542c41aa1620150b106685860102c30241610ca0b0402058200c2be32515d9908aec69457633e2bb02515dbd50ae98a85746542ba02a15d00d0ae64a8570c482b832415c0120ae0c6856e0342b731e15b00d0ad405056800c2b47aa159b150acd2a8566c402b192a157a520abc03855a93e2ac3251561908ab003c5586302ab1a0155a520aa92785526302a919e1548c90aa46485512542a532a1518d50a8c0a85463402a20081510120a846505400102a000814f0030a70c945326422991a514c8cf8a6409453205429892a14b3120a5929052c04829601414980a0a464a851c64828e92a1453120a2929051464028731a1438070a1c03850c6542831aa1418150a0c69850434028219a1410040a0869050204828100814018f09fc0204fc63027d00813e00309ecc944f06422781a513c0cf89e00944f125427632a13a01509d0ca84e6c482724a413901209c80504e293c27001e13800409bd8784dc03026e00813680909b0c944ce6422671a513380d899c0544cef4826100412f80a09700384b864025b32112b3d50951e904a865425332512899089440244a265425092a12719509306a849802824500e122b15090d2a84866542431aa12199009080484820102417aa11fa5508fcca847e35423f4a411e81208f4c6847833423c01a11e00308edea8472c5423932a11c8d508e589046e04823731411b0ca08d805046cc4023419411a00a08d00184663542317a491799088be4a845cc4822e4a41170d208b809045cf4a22d7a4916bd208b527c45a63e22d19f11680f88b403845401c22832a1128d0089066844864a2233211118cd488c6524460482221941108040884c7844001021f31810f004087402043600c21a02010b80d085c05042e01c21762510ab0f885529442a94221531290a8d2885468442a32521502510a80a485529442493e21249b1091928848c844246322121a51090d0884863242404a21200e9091928834c8441a34a20d19f1068cd883465441a04a20d021106806883408041803420c62a104a550824ca841235420992a10249508080503fd2541fd00e0fe19507ec6a83f66541f81aa0fc01507e00803ee0341f70140fb80707dcc943e434a1f20250f900f87c80343e40281f03250f799087bc6943de04e1ef0250f781087bc07c3de00e1ef0120f700607b80503da01c1ed0080f6b1507ad2a83d66541eb1aa0f599007a80783d40241e97aa0f3a55079cca83ce3541e702a0f380d07992903ca6341e419a0f2003078dea83c2c541e132a0f08d507840a83c20281e06240ef98a07786503bcc401dc1940ee00a07700183b63541d902a0ecbd2475cc843ae01d1d792a0eb31207592903ac3481d67a50eabd24755e903aa93e1d531f0ea8cf87540383a401c1d032a0e681507346803983341cc0080e6192872cc843963351cb1948e5804872c0223960101cb1940e498f072002038e6301c60080e2804070c0183846541c01aa0e001006fc06837e0281bf00e0df99286f8c8437c34a1be01b0df00d46f806837c02a1be0148df00a06f803a37c0121be0088df00406f9894378c3e1bc4a70de24f86f0c4a37834a1bc1a10de01286f005037601c1bb4a50dca4f86e526c37264e1b931f0dc98c86e46943723421b90250dc80a06e003837064a1b63210db0d286d809436c0361b60150db00706d405036864a1b33210d98d286cc67c3663361b31950d981386cc09436603e1b301b0d980c86cc0543660261b300f0d980686cc01036664a1b23210d90d286c809c36404a1b201b0d900c86c80543640261b200f0d900746c803836401a1b27a28d8bd106c5886362c3f1b161c8d8b0e06c528636293f1b149b8d8a4cc6c525a36292c1b13218d898fc6c4c6e3626331b13158d8989c6c4c423626201b11a18d88cfc6c467c3623371b119b0d88ccc6c46563623271b118f8d88c6c6c462a3623141b10218d880fc6c407c36202b1b10138d8807c6c40363620131b10078d880246c401036231c1b00140d80c706bc04835e0181af7aa0d6a5506b4ca835a3541ad4a40d599006a86803552541a562a0d08d506840a8342c4819f00e0cf004067808033a01c19d0080ceb15066d2a833665419b1aa0cd815066d28033434019a0200cc8060665ea832e6541971aa0cb815065cc6a32a0351953240ca0cd064c068326f4a1926250c918d464866c32403619201a8c900d0649ea831ec5418f32a0c78d5063c0a831ec4818d3240c68ca0630050318f5418962a0c4a5506246a83120541893200c4312061d29030e64018618e0c3007061928030863018449a0c10070609894302c3e1814a50c0a4f860526c30201e18101e0c000d06018a82fc05417e7a48be31285f187c2f862517c1a10be49505ed8902f694817b3240bd81205ede942f4f4917a7a40bd25285e927c2f493217a31f0bd0cf85e86322f403e17a4980ba0d005cd8a82e03541700200b780d05bc0502dec4a16e61f0b718945b86942dc34216e01a8b700a45b803a2dcc4816d0200b600705b06782d633c1694980b398c059c6482ce0401660200b200f058e4a82c031c15d32a0ad8d5056c0a82b60481590140ac0070561ea82a6c5415332a0a98d5054d8902a263415019a0a831005324a82949541461aa0a3015051929028801c1430080a1a4f050926028463c1423180a100d050003828001014062a09f25504f8ca827c35413e02a09f19004f468027a03413c00c09e3d504e92a827465413a1aa09d01504e926827294813832409c24d04dc66826e03413701809b00a04d9ea8268c541341aa09a01504d126c2640291326240988ca04c0050260f4a12f4a5097a4d84bc65425e02a12f01489780a04bd89425ac3e12d62009618904b1ea8252c541294aa0948d504a40a8252c481274a40938c7049803824c9401256200922500490038248c4a12361f091a52848d27c24693612349a891a4d048c03c24695412002a0903d2447929423c93e11e49b08f18c847868423d25411d62408ea520474c9023a04811d7a508e3d24471e9023893e11c32508e18f8470c6423862a11c19f08e0c9847007c23863c11a19a08ca5504486a822404011101a08880a044529422093e11049b08818c844069422034211001a88800a444003a22094810f01a0870070438c7821a63010d19e08680d043066021633010901a08300c04164a820431c0ff32a07e0d503f00a81f80480fa01407c80703e40381ee3540f392a078b1203c52901e23480f192a07499203a40201ca63c0e4318071c9503846381bc6540db1aa06d815036c0901b201c0d892a068195033cc5019863c0cb3180648d2030cca81823540c102a0608d202fc05017c33c0bd19805d8c902e40481720280b700e05b80402dd8a816a9540b532a05a8d502d40a816a6400b402005a00902cc03816600c0b37aa058a5502c4ca81623540b102a0588cd02c129015e3480af31a0570cd02b806815c0180ad7aa055b1502acca81563540ab02a0558ca02a98901523480a93140540ca02a0050150c400a619405300a029803014a3540a302a051bd24284c8414201a0a192a05031202812901403480a00240503d2827de9213ef4809f49f04f98f827c67c13e03e09f00e04f00f027463813803009b18e04d0040264ca812e00c09632504a990825466c12a32a0951940499928248c8412434a09219b0490ca824863a12401209231e048b12824187c1206250901a50480d0824066412063008e4a5046a4f823526c11a63208d1a50468d0823464c11a00c08a32a0438d5021c08010c034086325042990821469410a33e08519b0428ca821408410a0350850148428d20211e9410634a08319e8418cd820c09410603e08301e84180f020c05410601e08301404118f020468010263007f19a03f99281ecc840f663207b31303d8d281ec67c0f633607b19503d81281ec0840f725407718e03a19501c06a80e005407002003780d01bc0900dc02806d92a0320c70184ca80ba35405d1aa02e0d201680500b493c05901a02cb0f015c0500ae324055008029bd2013001009000804761c02324b011462808864a0423210210d2810809408403e04201b02100a810802408404e041025020810810407c08203604101902080a8104052082028041013020807810403a08201c04100d020804810402208201004100702080a410003a08001104000482055700fd8ac07ec5503f62a01fa5580fd2aa07e95403f32b01f99540fcca807e35603f1aa81f8d500fc0ac07e05503f02a01fbd100f988207c94103e32101f19040f8c8007c34103e02081f00f80f80b407a05603d02101e80f80f406c07a03203d01501e80980f404a07a02403d00f01e80680f402407a01103d00801e80380f64a007802503c00881e00240f2ab8076f5603b7aa81dbd500ed2ac07695503b4aa01d99580eccaa07665403b1ab01d8d540ec6a807605603b02a81d81500edeb4074c4e03a61c01d24d40e8c6a07433503a01b01d00d40e806807525a03992b01cc9400e52940729490394a401c99240e469207204a03902481c81200e64ac070f560387a701c31680e18ac070c3803849a81c18d80e0c6a07063403819b01c0cd40e066807003603801a81c00d00e00b406e05603702701b81280dc06c06e03203701501b80980dc03c06e01a03700901b80380dc01a06e00c03792801b3d100d801a06c009036aae01abd580d5eaa06af5403562b01ab1540d58a806a65603532a81a99500d46ac06a3550351aa01a81580d40aa06a05403562d01a25380d128406892c03431481a0ca40d005406802903401401a49680ce4ac067250033625019b1240cd8900666490331a481981280cc09206604803392b01931580c989c06495a0324ab01925080c925806462a03231481918a00c865406432903219401900a80c80520640280327ad018bd580c5e9c062f4a0317a201898f40c467a06204203101e818bd580c1e94060c5603062501831080c1882060c400304ad01825580c129c06094a03049601818a40c065406032903019401800a80c005206002803002d01781580bc09c05e04a02f02101780f80bc05405e02602f00f01780680bc02405e00e02f00681780300be4a005cf4402e61c01700340b801205d55c02d7aa816b1540b52aa05a35602d1aa8168d500b40ac05a05502d02a016c9540b12b405864e02c32101618d80b0c4005831d02c00e81649440ae4a0056f4f02b7a5815bd240ade8a056f4402b627815b12c0ad886056c3f02b61c815b0e00ad29e05694b02b4a1815a4fc0ad26e05693302b496815a4b00acc8605664202b31f81598dc0acc6605662b02b31381598840acc4005631f02b18d815807c0ac03605725a02a92b01549540aa4a805525002a62501531240a989005494a02a4a481525200a8cb405465602a1a50150d240a869005404a02a02481501200aa4a20532500297a7814bd2c0a5e94052f490297a4014bd140a5e88052c4f029625814b0e40a587005294f0294a5814a50c0a527e05293e02949b814a4cc0a525a05292c029327814992c0a4c8605263f02931f01498dc0a4c6605262b02931381498840a4c4005234302919f8148cf80a408605203f02901f014a5580a129c05065a02832b01419080a0c6c05062002818e81400740a1eb404ef560277a7013bd2809de8804e93d02732b013993809c67a04e03d0277a5013255809929c04c65a02632b0131938098c9404c6360263100130c7409803c04c01d02600e01331680958ac04ac4e025625012b10809587c04ac3802532b012993809466204a031025625012255809129c04865a02432b0121938090c9404864202431f012188009063a04801e02400e81200700912ac04694e02302d011815808c09c04604a02302101180f808c06c04603202300f011806808c02404600e0239280113d1008987004492c022025011010808801204555c0217aa810b1540852aa04265602132a8109950084c9404264202102b01081540840a80429560204a7010196808069c0403420201a08100d0008066c04033502019a0100ca808062804001202000881000400824a203f25001f7a780fbd2c07de8a03ef4401f62780fb12c07d88603ec3f01f61c80fb0e007d29e03e94b01f4a180fa4fc07d26e03e93301f49680fa4b007cc9e03e64b01f32500f990c07cc8403e63f01f31b80f98cc07cc5603e62701f31080f988007c68603e33f01f19b80f8cd407c66603e32b01f19480f8c9c07c63e03e31b01f18a80f8c5007c02603e01201f00780fc96807a4ac03d25001e62480f2524078cac03c64901e32100f0d5807809403c04901e02400f255807529c03a65601d1ad00e8d5807468403a33601d19500e8ca407465003a31401d00900e804407402003af5a01c7ab00e3d38071e94038f4401c62d00e312807127a03893101c32b00e1938070c7c03863d01c31e00e0d5807069c03804201c01e80e255806d29c03665601b1ad00d8d5806c69c03634a01b19b00d8ca806c62803601201b00880d804006d8b4034c5601a62700d3128069884034c3e01a61c00d256806929403493e01a32b00d1938068c6403463101a31800d0d5806869c03434201a01b00d00c40692ac03294e01932b00c8d680646ac03234e0191a500c8d0806467c03232a01918a00c80480640220320100194ad00c255806129c03094a0184a100c24f806126c03093201849600c1958060c9c03035601801280c255805d29c02e93e01749900b995805cc9402e64201731b00b8d6805c6ac02e34e0171a500b8d0805c67c02e33601719900b8c5005c02402e01101700800ba55805929c02c65601602d00b015805809c02c04a01602100b00f805806c02c03201601500b009805802402c00e01600680b003005a4a002af4401561c00aa4b0054c9402a64201531000a812805401a02a009015aae00a3d540518aa02895501432b00a1954050ca802864a01432100a0d580506aa0283540141a500a255804d29c0266560131ad009813804c084026036013015009807804c0100272510129280093d3c049e96024f450127a2009313c049896024c4301261f80930e404987002494f0124a5809250c04927e02493701249980924b404925802464f0123258091928048c8602464201231f80918dc048c6602462b0123138091884048c4002434f0121a58090d2804868602433f01219b8090ccc04865602432701218f8090c6c04862a02431401202180900fc04806e02403601201980900ac04805402402701200f809006c048026024012012007809002404801002525a01192b008c94004589202294901132b0089924044c840223560111a480881580452ac02094e01032b0080d680406ac02034e01002d008015804008402003601001500800a404005002001e01000e808007004001002125100f928007bd3c03de9601ef4500f7a2007b13c03d89601ec4300f61f807b0e403d87001e94f00f4a5807a50c03d27e01e93700f499807a4b403d25801e64f00f325807992803cc8601e64200f31f80798dc03cc6601e62b00f313807988403cc4001e34f00f1a58078d2803c68601e33f00f19b8078ccc03c65601e32700f18f8078c6c03c62a01e31400f027807812c03c09401e03700f01b00780cc03c05601e02a00f013807807c03c03a01e01b00f009807804803c02201e01000f007807802403c01001ef5a00e7ab0073d38039e9401cf4400e49e80724c4038cac01c64e00e31e8070d5803867a01c05a00e02b007013803809401d25100d928006bd3c035e9601af4500d7a2006b13c03589601ac4a00d621806b0fc03587c01ac3900d61c006a53c03529601a94300d49f806a4b403525801a64f00d325806990c034c7e01a63700d31980698ac034c4e01a62500d310806988003469e01a34b00d1a50068d0c03468401a33f00d19b8068ccc03465601a32700d18f8068c6c03462a01a31400d027806812c03409401a04300d01f80680dc03406601a02b00d013806807c03403601a01300d007806802403401001a95600c4a700619580306ac01834a00c1a100601680300ac01804e00c02500600d803005401801e00c004006316802d8ac016c4e00b625005b10802d87c016c3800b49f005995802cc9c01663100b1ab0058cc402c0b401605600b027005812802c08401603e00b9288054940029e9e014f4b00a7a28053d1002989e014c4b00a62180530fc029872014c3800a4a7805252c02929401494300a49f80524f802926e01493600a49980524b402925801464f00a325805190c028c7e01463700a31980518c8028c4201462000a1a78050d2c02869401434300a1a10050cfc02866e01433300a1958050c9c02863e01431b00a18a8050c5002809e01404b00a025005010c02807e01403700a01980500ac02804e01401f00a00d805004c02801e01400900a004005255802529c0126560091ab0048d2802468401233600902d004815802409c01204a00902100480f802405401201e009004004a5680212ac01094e0084a5004250802127c01093600849900424b0020cac01064e0081ab0040c940200ac01004a00802100400d80212ac00e94e00732b0038d5801c69400e34200719b003816801c0ac00e04e007025003810801c07c00e036007019003807801c01000e9560064a70031968018cac00c64e0063250031908018c7c00c63600631900318a8018c4c00c6200061ab0030d3801864c00c05a00602b003013801809400c04200601f00300d801806400c02a00601300349440164a000af4f0057a5802bd14015e8800ac4f005625802b10c01587e00ac3900561c002a53c01529600a94300549f802a4dc01526600a92d005496002993c014c9600a64a0053218029908014c7e00a63700531980298ac014c4e00a6210053100028d3c01469600a34a0051a18028cfc01467c00a33700519b0028ccc01465600a32a0051938028c7c01463600a31500518a002813c01409600a04a005021802810801407e00a03700501980280ac01404e00a01f00500d802806801401200a0080054ab0022538010cac0083560041a50020d0801066c00831e00402d002015801009c00804a00402100200f801006c00803200401500200980100100089560034a7001995800c6ac00634a0031a10018cd800c63c00605a00302b001813800c09400604200301f00180d800c06400602a003013001807800c0340072500027a200130e000925800464a002321001188000869400431400202500100f800806c00402a0020090010024008010005251001928000bd3c005e96002f450017a2000b13c005896002c4300161f800b0e400587000294f0014a5800a50c00527e002937001499800a4b400525800264f0013258009928004c8600264200131f80098dc004c6600262b0013138009884004c4000234f0011a58008d2800468600233f00119b8008ccc00465600232700118f8008c6c00462a002314001027800812c00409400204300101f80080f800406e00203600101980080ac00405400202700100f800806c004026002012001007800802400401000207f000 i
def f7Tags := dagTraceTags f7Mask 119 (dagTagBases f7Stock 0x1fffbeae5fffed5d8bfeff3f8e38f1f5ffdfe35bffb546e85a1f84e38e5c80410d5ea0414eebff4f93f5c71c3841060abd0940dd17fc9e17cfffb870530104e5205a5fefbd3f0bd8e38f18a06ba33e4016cbae8d0608dfff1a34b308280131c000007172403f03f81 0x12718e122dc6ec4d82f6fe370c30e1d37ce3518073b44660180e0461864c9a24c95ef2408f6b774d837545142872362ffb1b40ad277c1c074f7db0604f4d2cdd28fdbf77b55f0fc861870ba1eba7fe4006f75e8500081f7d1226b39e7fe131c00003f4fe403f03f00 119) 9 f7Data
def f7States := dagTrace f7Mask f7Stock 9 f7Data
def f7MoveCert : List (DagMoveRecord 128) := []
def f7Moves := dagMoves f7MoveCert
theorem f7Autos : DagMovesOK f7Mask f7Goal 128 f7Moves := dagMovesOfCheck (by decide +kernel)
def f7Check := dagCheckNode f7Mask f7Goal f7Chart (dagKnownCloses f7Goal f7Cuts) 3553 f7States f7Moves f7Links f7Sample f7Tags
def f7RootAt (token : Nat) : Bool :=
  let s := rootState f7Stock 9 token
  !dagAllowedRoot f7Witnesses s.2.1 || dagLocal f7Mask f7Goal f7Chart (dagKnownCloses f7Goal f7Cuts) s ||
  dagRef 3553 f7States f7Moves f7Links 0 token s

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7RootAll : treeBlock 0 128 f7RootAt = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_0 : treeBlock 0 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_32 : treeBlock 32 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_64 : treeBlock 64 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_96 : treeBlock 96 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_128 : treeBlock 128 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_160 : treeBlock 160 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_192 : treeBlock 192 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_224 : treeBlock 224 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_256 : treeBlock 256 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_288 : treeBlock 288 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_320 : treeBlock 320 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_352 : treeBlock 352 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_384 : treeBlock 384 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_416 : treeBlock 416 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_448 : treeBlock 448 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_480 : treeBlock 480 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_512 : treeBlock 512 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_544 : treeBlock 544 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_576 : treeBlock 576 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_608 : treeBlock 608 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_640 : treeBlock 640 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_672 : treeBlock 672 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_704 : treeBlock 704 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_736 : treeBlock 736 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_768 : treeBlock 768 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_800 : treeBlock 800 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_832 : treeBlock 832 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_864 : treeBlock 864 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_896 : treeBlock 896 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_928 : treeBlock 928 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_960 : treeBlock 960 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_992 : treeBlock 992 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1024 : treeBlock 1024 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1056 : treeBlock 1056 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1088 : treeBlock 1088 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1120 : treeBlock 1120 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1152 : treeBlock 1152 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1184 : treeBlock 1184 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1216 : treeBlock 1216 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1248 : treeBlock 1248 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1280 : treeBlock 1280 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1312 : treeBlock 1312 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1344 : treeBlock 1344 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1376 : treeBlock 1376 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1408 : treeBlock 1408 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1440 : treeBlock 1440 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1472 : treeBlock 1472 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1504 : treeBlock 1504 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1536 : treeBlock 1536 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1568 : treeBlock 1568 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1600 : treeBlock 1600 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1632 : treeBlock 1632 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1664 : treeBlock 1664 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1696 : treeBlock 1696 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1728 : treeBlock 1728 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1760 : treeBlock 1760 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1792 : treeBlock 1792 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1824 : treeBlock 1824 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1856 : treeBlock 1856 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1888 : treeBlock 1888 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1920 : treeBlock 1920 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1952 : treeBlock 1952 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_1984 : treeBlock 1984 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2016 : treeBlock 2016 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2048 : treeBlock 2048 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2080 : treeBlock 2080 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2112 : treeBlock 2112 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2144 : treeBlock 2144 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2176 : treeBlock 2176 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2208 : treeBlock 2208 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2240 : treeBlock 2240 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2272 : treeBlock 2272 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2304 : treeBlock 2304 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2336 : treeBlock 2336 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2368 : treeBlock 2368 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2400 : treeBlock 2400 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2432 : treeBlock 2432 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2464 : treeBlock 2464 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2496 : treeBlock 2496 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2528 : treeBlock 2528 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2560 : treeBlock 2560 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2592 : treeBlock 2592 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2624 : treeBlock 2624 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2656 : treeBlock 2656 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2688 : treeBlock 2688 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2720 : treeBlock 2720 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2752 : treeBlock 2752 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2784 : treeBlock 2784 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2816 : treeBlock 2816 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2848 : treeBlock 2848 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2880 : treeBlock 2880 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2912 : treeBlock 2912 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2944 : treeBlock 2944 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_2976 : treeBlock 2976 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_3008 : treeBlock 3008 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_3040 : treeBlock 3040 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_3072 : treeBlock 3072 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_3104 : treeBlock 3104 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_3136 : treeBlock 3136 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_3168 : treeBlock 3168 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_3200 : treeBlock 3200 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_3232 : treeBlock 3232 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_3264 : treeBlock 3264 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_3296 : treeBlock 3296 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_3328 : treeBlock 3328 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_3360 : treeBlock 3360 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_3392 : treeBlock 3392 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_3424 : treeBlock 3424 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_3456 : treeBlock 3456 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_3488 : treeBlock 3488 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_3520 : treeBlock 3520 32 f7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Blk_3552 : treeBlock 3552 1 f7Check = true := by decide +kernel
theorem f7Mrg_0_0 : treeBlock 0 64 f7Check = true := @treeBlock_merge 0 32 32 f7Check f7Blk_0 f7Blk_32
theorem f7Mrg_0_64 : treeBlock 64 64 f7Check = true := @treeBlock_merge 64 32 32 f7Check f7Blk_64 f7Blk_96
theorem f7Mrg_0_128 : treeBlock 128 64 f7Check = true := @treeBlock_merge 128 32 32 f7Check f7Blk_128 f7Blk_160
theorem f7Mrg_0_192 : treeBlock 192 64 f7Check = true := @treeBlock_merge 192 32 32 f7Check f7Blk_192 f7Blk_224
theorem f7Mrg_0_256 : treeBlock 256 64 f7Check = true := @treeBlock_merge 256 32 32 f7Check f7Blk_256 f7Blk_288
theorem f7Mrg_0_320 : treeBlock 320 64 f7Check = true := @treeBlock_merge 320 32 32 f7Check f7Blk_320 f7Blk_352
theorem f7Mrg_0_384 : treeBlock 384 64 f7Check = true := @treeBlock_merge 384 32 32 f7Check f7Blk_384 f7Blk_416
theorem f7Mrg_0_448 : treeBlock 448 64 f7Check = true := @treeBlock_merge 448 32 32 f7Check f7Blk_448 f7Blk_480
theorem f7Mrg_0_512 : treeBlock 512 64 f7Check = true := @treeBlock_merge 512 32 32 f7Check f7Blk_512 f7Blk_544
theorem f7Mrg_0_576 : treeBlock 576 64 f7Check = true := @treeBlock_merge 576 32 32 f7Check f7Blk_576 f7Blk_608
theorem f7Mrg_0_640 : treeBlock 640 64 f7Check = true := @treeBlock_merge 640 32 32 f7Check f7Blk_640 f7Blk_672
theorem f7Mrg_0_704 : treeBlock 704 64 f7Check = true := @treeBlock_merge 704 32 32 f7Check f7Blk_704 f7Blk_736
theorem f7Mrg_0_768 : treeBlock 768 64 f7Check = true := @treeBlock_merge 768 32 32 f7Check f7Blk_768 f7Blk_800
theorem f7Mrg_0_832 : treeBlock 832 64 f7Check = true := @treeBlock_merge 832 32 32 f7Check f7Blk_832 f7Blk_864
theorem f7Mrg_0_896 : treeBlock 896 64 f7Check = true := @treeBlock_merge 896 32 32 f7Check f7Blk_896 f7Blk_928
theorem f7Mrg_0_960 : treeBlock 960 64 f7Check = true := @treeBlock_merge 960 32 32 f7Check f7Blk_960 f7Blk_992
theorem f7Mrg_0_1024 : treeBlock 1024 64 f7Check = true := @treeBlock_merge 1024 32 32 f7Check f7Blk_1024 f7Blk_1056
theorem f7Mrg_0_1088 : treeBlock 1088 64 f7Check = true := @treeBlock_merge 1088 32 32 f7Check f7Blk_1088 f7Blk_1120
theorem f7Mrg_0_1152 : treeBlock 1152 64 f7Check = true := @treeBlock_merge 1152 32 32 f7Check f7Blk_1152 f7Blk_1184
theorem f7Mrg_0_1216 : treeBlock 1216 64 f7Check = true := @treeBlock_merge 1216 32 32 f7Check f7Blk_1216 f7Blk_1248
theorem f7Mrg_0_1280 : treeBlock 1280 64 f7Check = true := @treeBlock_merge 1280 32 32 f7Check f7Blk_1280 f7Blk_1312
theorem f7Mrg_0_1344 : treeBlock 1344 64 f7Check = true := @treeBlock_merge 1344 32 32 f7Check f7Blk_1344 f7Blk_1376
theorem f7Mrg_0_1408 : treeBlock 1408 64 f7Check = true := @treeBlock_merge 1408 32 32 f7Check f7Blk_1408 f7Blk_1440
theorem f7Mrg_0_1472 : treeBlock 1472 64 f7Check = true := @treeBlock_merge 1472 32 32 f7Check f7Blk_1472 f7Blk_1504
theorem f7Mrg_0_1536 : treeBlock 1536 64 f7Check = true := @treeBlock_merge 1536 32 32 f7Check f7Blk_1536 f7Blk_1568
theorem f7Mrg_0_1600 : treeBlock 1600 64 f7Check = true := @treeBlock_merge 1600 32 32 f7Check f7Blk_1600 f7Blk_1632
theorem f7Mrg_0_1664 : treeBlock 1664 64 f7Check = true := @treeBlock_merge 1664 32 32 f7Check f7Blk_1664 f7Blk_1696
theorem f7Mrg_0_1728 : treeBlock 1728 64 f7Check = true := @treeBlock_merge 1728 32 32 f7Check f7Blk_1728 f7Blk_1760
theorem f7Mrg_0_1792 : treeBlock 1792 64 f7Check = true := @treeBlock_merge 1792 32 32 f7Check f7Blk_1792 f7Blk_1824
theorem f7Mrg_0_1856 : treeBlock 1856 64 f7Check = true := @treeBlock_merge 1856 32 32 f7Check f7Blk_1856 f7Blk_1888
theorem f7Mrg_0_1920 : treeBlock 1920 64 f7Check = true := @treeBlock_merge 1920 32 32 f7Check f7Blk_1920 f7Blk_1952
theorem f7Mrg_0_1984 : treeBlock 1984 64 f7Check = true := @treeBlock_merge 1984 32 32 f7Check f7Blk_1984 f7Blk_2016
theorem f7Mrg_0_2048 : treeBlock 2048 64 f7Check = true := @treeBlock_merge 2048 32 32 f7Check f7Blk_2048 f7Blk_2080
theorem f7Mrg_0_2112 : treeBlock 2112 64 f7Check = true := @treeBlock_merge 2112 32 32 f7Check f7Blk_2112 f7Blk_2144
theorem f7Mrg_0_2176 : treeBlock 2176 64 f7Check = true := @treeBlock_merge 2176 32 32 f7Check f7Blk_2176 f7Blk_2208
theorem f7Mrg_0_2240 : treeBlock 2240 64 f7Check = true := @treeBlock_merge 2240 32 32 f7Check f7Blk_2240 f7Blk_2272
theorem f7Mrg_0_2304 : treeBlock 2304 64 f7Check = true := @treeBlock_merge 2304 32 32 f7Check f7Blk_2304 f7Blk_2336
theorem f7Mrg_0_2368 : treeBlock 2368 64 f7Check = true := @treeBlock_merge 2368 32 32 f7Check f7Blk_2368 f7Blk_2400
theorem f7Mrg_0_2432 : treeBlock 2432 64 f7Check = true := @treeBlock_merge 2432 32 32 f7Check f7Blk_2432 f7Blk_2464
theorem f7Mrg_0_2496 : treeBlock 2496 64 f7Check = true := @treeBlock_merge 2496 32 32 f7Check f7Blk_2496 f7Blk_2528
theorem f7Mrg_0_2560 : treeBlock 2560 64 f7Check = true := @treeBlock_merge 2560 32 32 f7Check f7Blk_2560 f7Blk_2592
theorem f7Mrg_0_2624 : treeBlock 2624 64 f7Check = true := @treeBlock_merge 2624 32 32 f7Check f7Blk_2624 f7Blk_2656
theorem f7Mrg_0_2688 : treeBlock 2688 64 f7Check = true := @treeBlock_merge 2688 32 32 f7Check f7Blk_2688 f7Blk_2720
theorem f7Mrg_0_2752 : treeBlock 2752 64 f7Check = true := @treeBlock_merge 2752 32 32 f7Check f7Blk_2752 f7Blk_2784
theorem f7Mrg_0_2816 : treeBlock 2816 64 f7Check = true := @treeBlock_merge 2816 32 32 f7Check f7Blk_2816 f7Blk_2848
theorem f7Mrg_0_2880 : treeBlock 2880 64 f7Check = true := @treeBlock_merge 2880 32 32 f7Check f7Blk_2880 f7Blk_2912
theorem f7Mrg_0_2944 : treeBlock 2944 64 f7Check = true := @treeBlock_merge 2944 32 32 f7Check f7Blk_2944 f7Blk_2976
theorem f7Mrg_0_3008 : treeBlock 3008 64 f7Check = true := @treeBlock_merge 3008 32 32 f7Check f7Blk_3008 f7Blk_3040
theorem f7Mrg_0_3072 : treeBlock 3072 64 f7Check = true := @treeBlock_merge 3072 32 32 f7Check f7Blk_3072 f7Blk_3104
theorem f7Mrg_0_3136 : treeBlock 3136 64 f7Check = true := @treeBlock_merge 3136 32 32 f7Check f7Blk_3136 f7Blk_3168
theorem f7Mrg_0_3200 : treeBlock 3200 64 f7Check = true := @treeBlock_merge 3200 32 32 f7Check f7Blk_3200 f7Blk_3232
theorem f7Mrg_0_3264 : treeBlock 3264 64 f7Check = true := @treeBlock_merge 3264 32 32 f7Check f7Blk_3264 f7Blk_3296
theorem f7Mrg_0_3328 : treeBlock 3328 64 f7Check = true := @treeBlock_merge 3328 32 32 f7Check f7Blk_3328 f7Blk_3360
theorem f7Mrg_0_3392 : treeBlock 3392 64 f7Check = true := @treeBlock_merge 3392 32 32 f7Check f7Blk_3392 f7Blk_3424
theorem f7Mrg_0_3456 : treeBlock 3456 64 f7Check = true := @treeBlock_merge 3456 32 32 f7Check f7Blk_3456 f7Blk_3488
theorem f7Mrg_0_3520 : treeBlock 3520 33 f7Check = true := @treeBlock_merge 3520 32 1 f7Check f7Blk_3520 f7Blk_3552
theorem f7Mrg_1_0 : treeBlock 0 128 f7Check = true := @treeBlock_merge 0 64 64 f7Check f7Mrg_0_0 f7Mrg_0_64
theorem f7Mrg_1_128 : treeBlock 128 128 f7Check = true := @treeBlock_merge 128 64 64 f7Check f7Mrg_0_128 f7Mrg_0_192
theorem f7Mrg_1_256 : treeBlock 256 128 f7Check = true := @treeBlock_merge 256 64 64 f7Check f7Mrg_0_256 f7Mrg_0_320
theorem f7Mrg_1_384 : treeBlock 384 128 f7Check = true := @treeBlock_merge 384 64 64 f7Check f7Mrg_0_384 f7Mrg_0_448
theorem f7Mrg_1_512 : treeBlock 512 128 f7Check = true := @treeBlock_merge 512 64 64 f7Check f7Mrg_0_512 f7Mrg_0_576
theorem f7Mrg_1_640 : treeBlock 640 128 f7Check = true := @treeBlock_merge 640 64 64 f7Check f7Mrg_0_640 f7Mrg_0_704
theorem f7Mrg_1_768 : treeBlock 768 128 f7Check = true := @treeBlock_merge 768 64 64 f7Check f7Mrg_0_768 f7Mrg_0_832
theorem f7Mrg_1_896 : treeBlock 896 128 f7Check = true := @treeBlock_merge 896 64 64 f7Check f7Mrg_0_896 f7Mrg_0_960
theorem f7Mrg_1_1024 : treeBlock 1024 128 f7Check = true := @treeBlock_merge 1024 64 64 f7Check f7Mrg_0_1024 f7Mrg_0_1088
theorem f7Mrg_1_1152 : treeBlock 1152 128 f7Check = true := @treeBlock_merge 1152 64 64 f7Check f7Mrg_0_1152 f7Mrg_0_1216
theorem f7Mrg_1_1280 : treeBlock 1280 128 f7Check = true := @treeBlock_merge 1280 64 64 f7Check f7Mrg_0_1280 f7Mrg_0_1344
theorem f7Mrg_1_1408 : treeBlock 1408 128 f7Check = true := @treeBlock_merge 1408 64 64 f7Check f7Mrg_0_1408 f7Mrg_0_1472
theorem f7Mrg_1_1536 : treeBlock 1536 128 f7Check = true := @treeBlock_merge 1536 64 64 f7Check f7Mrg_0_1536 f7Mrg_0_1600
theorem f7Mrg_1_1664 : treeBlock 1664 128 f7Check = true := @treeBlock_merge 1664 64 64 f7Check f7Mrg_0_1664 f7Mrg_0_1728
theorem f7Mrg_1_1792 : treeBlock 1792 128 f7Check = true := @treeBlock_merge 1792 64 64 f7Check f7Mrg_0_1792 f7Mrg_0_1856
theorem f7Mrg_1_1920 : treeBlock 1920 128 f7Check = true := @treeBlock_merge 1920 64 64 f7Check f7Mrg_0_1920 f7Mrg_0_1984
theorem f7Mrg_1_2048 : treeBlock 2048 128 f7Check = true := @treeBlock_merge 2048 64 64 f7Check f7Mrg_0_2048 f7Mrg_0_2112
theorem f7Mrg_1_2176 : treeBlock 2176 128 f7Check = true := @treeBlock_merge 2176 64 64 f7Check f7Mrg_0_2176 f7Mrg_0_2240
theorem f7Mrg_1_2304 : treeBlock 2304 128 f7Check = true := @treeBlock_merge 2304 64 64 f7Check f7Mrg_0_2304 f7Mrg_0_2368
theorem f7Mrg_1_2432 : treeBlock 2432 128 f7Check = true := @treeBlock_merge 2432 64 64 f7Check f7Mrg_0_2432 f7Mrg_0_2496
theorem f7Mrg_1_2560 : treeBlock 2560 128 f7Check = true := @treeBlock_merge 2560 64 64 f7Check f7Mrg_0_2560 f7Mrg_0_2624
theorem f7Mrg_1_2688 : treeBlock 2688 128 f7Check = true := @treeBlock_merge 2688 64 64 f7Check f7Mrg_0_2688 f7Mrg_0_2752
theorem f7Mrg_1_2816 : treeBlock 2816 128 f7Check = true := @treeBlock_merge 2816 64 64 f7Check f7Mrg_0_2816 f7Mrg_0_2880
theorem f7Mrg_1_2944 : treeBlock 2944 128 f7Check = true := @treeBlock_merge 2944 64 64 f7Check f7Mrg_0_2944 f7Mrg_0_3008
theorem f7Mrg_1_3072 : treeBlock 3072 128 f7Check = true := @treeBlock_merge 3072 64 64 f7Check f7Mrg_0_3072 f7Mrg_0_3136
theorem f7Mrg_1_3200 : treeBlock 3200 128 f7Check = true := @treeBlock_merge 3200 64 64 f7Check f7Mrg_0_3200 f7Mrg_0_3264
theorem f7Mrg_1_3328 : treeBlock 3328 128 f7Check = true := @treeBlock_merge 3328 64 64 f7Check f7Mrg_0_3328 f7Mrg_0_3392
theorem f7Mrg_1_3456 : treeBlock 3456 97 f7Check = true := @treeBlock_merge 3456 64 33 f7Check f7Mrg_0_3456 f7Mrg_0_3520
theorem f7Mrg_2_0 : treeBlock 0 256 f7Check = true := @treeBlock_merge 0 128 128 f7Check f7Mrg_1_0 f7Mrg_1_128
theorem f7Mrg_2_256 : treeBlock 256 256 f7Check = true := @treeBlock_merge 256 128 128 f7Check f7Mrg_1_256 f7Mrg_1_384
theorem f7Mrg_2_512 : treeBlock 512 256 f7Check = true := @treeBlock_merge 512 128 128 f7Check f7Mrg_1_512 f7Mrg_1_640
theorem f7Mrg_2_768 : treeBlock 768 256 f7Check = true := @treeBlock_merge 768 128 128 f7Check f7Mrg_1_768 f7Mrg_1_896
theorem f7Mrg_2_1024 : treeBlock 1024 256 f7Check = true := @treeBlock_merge 1024 128 128 f7Check f7Mrg_1_1024 f7Mrg_1_1152
theorem f7Mrg_2_1280 : treeBlock 1280 256 f7Check = true := @treeBlock_merge 1280 128 128 f7Check f7Mrg_1_1280 f7Mrg_1_1408
theorem f7Mrg_2_1536 : treeBlock 1536 256 f7Check = true := @treeBlock_merge 1536 128 128 f7Check f7Mrg_1_1536 f7Mrg_1_1664
theorem f7Mrg_2_1792 : treeBlock 1792 256 f7Check = true := @treeBlock_merge 1792 128 128 f7Check f7Mrg_1_1792 f7Mrg_1_1920
theorem f7Mrg_2_2048 : treeBlock 2048 256 f7Check = true := @treeBlock_merge 2048 128 128 f7Check f7Mrg_1_2048 f7Mrg_1_2176
theorem f7Mrg_2_2304 : treeBlock 2304 256 f7Check = true := @treeBlock_merge 2304 128 128 f7Check f7Mrg_1_2304 f7Mrg_1_2432
theorem f7Mrg_2_2560 : treeBlock 2560 256 f7Check = true := @treeBlock_merge 2560 128 128 f7Check f7Mrg_1_2560 f7Mrg_1_2688
theorem f7Mrg_2_2816 : treeBlock 2816 256 f7Check = true := @treeBlock_merge 2816 128 128 f7Check f7Mrg_1_2816 f7Mrg_1_2944
theorem f7Mrg_2_3072 : treeBlock 3072 256 f7Check = true := @treeBlock_merge 3072 128 128 f7Check f7Mrg_1_3072 f7Mrg_1_3200
theorem f7Mrg_2_3328 : treeBlock 3328 225 f7Check = true := @treeBlock_merge 3328 128 97 f7Check f7Mrg_1_3328 f7Mrg_1_3456
theorem f7Mrg_3_0 : treeBlock 0 512 f7Check = true := @treeBlock_merge 0 256 256 f7Check f7Mrg_2_0 f7Mrg_2_256
theorem f7Mrg_3_512 : treeBlock 512 512 f7Check = true := @treeBlock_merge 512 256 256 f7Check f7Mrg_2_512 f7Mrg_2_768
theorem f7Mrg_3_1024 : treeBlock 1024 512 f7Check = true := @treeBlock_merge 1024 256 256 f7Check f7Mrg_2_1024 f7Mrg_2_1280
theorem f7Mrg_3_1536 : treeBlock 1536 512 f7Check = true := @treeBlock_merge 1536 256 256 f7Check f7Mrg_2_1536 f7Mrg_2_1792
theorem f7Mrg_3_2048 : treeBlock 2048 512 f7Check = true := @treeBlock_merge 2048 256 256 f7Check f7Mrg_2_2048 f7Mrg_2_2304
theorem f7Mrg_3_2560 : treeBlock 2560 512 f7Check = true := @treeBlock_merge 2560 256 256 f7Check f7Mrg_2_2560 f7Mrg_2_2816
theorem f7Mrg_3_3072 : treeBlock 3072 481 f7Check = true := @treeBlock_merge 3072 256 225 f7Check f7Mrg_2_3072 f7Mrg_2_3328
theorem f7Mrg_4_0 : treeBlock 0 1024 f7Check = true := @treeBlock_merge 0 512 512 f7Check f7Mrg_3_0 f7Mrg_3_512
theorem f7Mrg_4_1024 : treeBlock 1024 1024 f7Check = true := @treeBlock_merge 1024 512 512 f7Check f7Mrg_3_1024 f7Mrg_3_1536
theorem f7Mrg_4_2048 : treeBlock 2048 1024 f7Check = true := @treeBlock_merge 2048 512 512 f7Check f7Mrg_3_2048 f7Mrg_3_2560
theorem f7Mrg_5_0 : treeBlock 0 2048 f7Check = true := @treeBlock_merge 0 1024 1024 f7Check f7Mrg_4_0 f7Mrg_4_1024
theorem f7Mrg_5_2048 : treeBlock 2048 1505 f7Check = true := @treeBlock_merge 2048 1024 481 f7Check f7Mrg_4_2048 f7Mrg_3_3072
theorem f7Mrg_6_0 : treeBlock 0 3553 f7Check = true := @treeBlock_merge 0 2048 1505 f7Check f7Mrg_5_0 f7Mrg_5_2048

theorem f7Roots : dagCheckRoots f7Mask f7Goal f7Chart (dagKnownCloses f7Goal f7Cuts) f7Witnesses (dagRef 3553 f7States f7Moves f7Links 0) f7Stock 9 = true := f7RootAll
theorem f7Known : Known f7Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7Lower : Lower f7Mask f7Stock f7Goal 10 := by
  apply lowerDag (width := 128) _ _ _ _ f7Autos _ _ _ f7Known _ f7Roots f7Mrg_6_0
  · unfold Masked fullMask; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · intro b h; cases h

def f7Fn (x : Fin 7 → Bool) : Bool :=
  (340282365569340964575619615647254708224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)
def f7Raw : List (BitVec 128) :=
  [0xaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaaa, 0xcccccccccccccccccccccccccccccccc,
   0xf0f0f0f0f0f0f0f0f0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00ff00ff00ff00ff00,
   0xffff0000ffff0000ffff0000ffff0000, 0xffffffff00000000ffffffff00000000,
   0xffffffffffffffff0000000000000000]

def f7Target : BitVec 128 := 0xffffffeef0c0c0c0ff00000000000000

theorem hcsCheckPow_of_forall {p : Nat → Bool} {k s : Nat}
    (h : ∀ i, s ≤ i → i < s + 2 ^ k → p i = true) : hcsCheckPow p k s = true := by
  induction k generalizing s with
  | zero => exact h s (Nat.le_refl _) (by omega)
  | succ k ih =>
    simp only [hcsCheckPow, Bool.and_eq_true]
    exact ⟨ih (fun i h1 h2 => h i h1 (by rw [Nat.pow_succ]; omega)),
           ih (fun i h1 h2 => h i (by omega) (by rw [Nat.pow_succ]; omega))⟩

theorem tableIndex_7 (x : Fin 7 → Bool) :
    PEqualNP.MetaComplexity.tableIndex x =
      (if x 0 then 1 else 0) + (if x 1 then 2 else 0) + (if x 2 then 4 else 0) +
      (if x 3 then 8 else 0) + (if x 4 then 16 else 0) + (if x 5 then 32 else 0) +
      (if x 6 then 64 else 0) := by
  simp [PEqualNP.MetaComplexity.tableIndex, Fin.sum_univ_succ]
  omega

theorem tableIndex_7_lt (x : Fin 7 → Bool) : PEqualNP.MetaComplexity.tableIndex x < 128 := by
  rw [tableIndex_7]
  split_ifs <;> omega

theorem tableIndex_7_testBit (r : Nat) (hr : r < 128) :
    PEqualNP.MetaComplexity.tableIndex (fun j : Fin 7 => r.testBit j.val) = r := by
  rw [tableIndex_7]
  have h : ∀ k < 128,
      (if k.testBit 0 then 1 else 0) + (if k.testBit 1 then 2 else 0) +
      (if k.testBit 2 then 4 else 0) + (if k.testBit 3 then 8 else 0) +
      (if k.testBit 4 then 16 else 0) + (if k.testBit 5 then 32 else 0) +
      (if k.testBit 6 then 64 else 0) = k := by
    decide +kernel
  exact h r hr

theorem f7Raw_ok :
    hcsCheckPow (fun r => (f7Raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin 7 => r.testBit j.val) 7 0 = true := by
  decide +kernel

theorem f7Goal_ok :
    hcsCheckPow (fun r => f7Target.getLsbD r == f7Fn (fun j : Fin 7 => r.testBit j.val)) 7 0 = true := by
  apply hcsCheckPow_of_forall
  intro r _ hr
  have hr' : r < 128 := by simpa using hr
  simp only [f7Fn, tableIndex_7_testBit r hr', beq_iff_eq, f7Target]
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem f7ExactLower (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize 7 f7Fn t) : 10 ≤ t := by
  have lower : Lower (fullMask 128) (f7Raw.map BitVec.toNat) f7Target.toNat 10 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) f7Lower
  exact hcsLower (n := 7) f7Raw f7Target 10 f7Fn f7Raw_ok f7Goal_ok lower t h

open PEqualNP.CircuitLowerBounds

def c10 : Circuit :=
  { gates := [
      { op := .or,  inputs := [0, 3] },
      { op := .and, inputs := [2, 6] },
      { op := .or,  inputs := [8, 5] },
      { op := .and, inputs := [3, 4] },
      { op := .or,  inputs := [7, 4] },
      { op := .and, inputs := [11, 5] },
      { op := .or,  inputs := [1, 12] },
      { op := .and, inputs := [13, 6] },
      { op := .or,  inputs := [10, 14] },
      { op := .and, inputs := [15, 9] }
    ],
    output := 16 }

theorem c10_fan : PEqualNP.MetaComplexity.FanInTwo c10 := by
  simp [c10, PEqualNP.MetaComplexity.FanInTwo]

theorem c10_eval_vec : (c10.gates.foldl hcsStep f7Raw).getD c10.output 0 = f7Target := by
  decide +kernel

theorem tableIndex_7_bit (x : Fin 7 → Bool) (j : Fin 7) :
    (PEqualNP.MetaComplexity.tableIndex x).testBit j.val = x j := by
  rw [tableIndex_7]
  have hb : ∀ b0 b1 b2 b3 b4 b5 b6 : Bool,
      ((if b0 then 1 else 0) + (if b1 then 2 else 0) + (if b2 then 4 else 0) +
       (if b3 then 8 else 0) + (if b4 then 16 else 0) + (if b5 then 32 else 0) +
       (if b6 then 64 else 0)).testBit j.val =
        match j.val with
        | 0 => b0 | 1 => b1 | 2 => b2 | 3 => b3 | 4 => b4 | 5 => b5 | _ => b6 := by
    fin_cases j <;> decide +kernel
  have hj := hb (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) (x 6)
  rw [hj]
  fin_cases j <;> rfl

theorem eval_c10 (x : Fin 7 → Bool) : c10.eval (List.ofFn x) = f7Fn x := by
  let idx := PEqualNP.MetaComplexity.tableIndex x
  have hlt : idx < 128 := tableIndex_7_lt x
  have hbank : f7Raw.map (fun v => v.getLsbD idx) = List.ofFn x := by
    have h1 : (f7Raw.map (fun v => v.getLsbD idx) == List.ofFn fun j : Fin 7 => idx.testBit j.val) = true :=
      hcsCheckPow_spec f7Raw_ok (Nat.zero_le idx) (show idx < 0 + 2 ^ 7 by omega)
    rw [beq_iff_eq.mp h1]
    congr 1
    funext j
    exact tableIndex_7_bit x j
  have hbits := hcsFoldBits f7Raw ⟨idx, hlt⟩ c10.gates c10_fan
  change (c10.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (List.ofFn x)).getD c10.output false = f7Fn x
  rw [← hbank, ← hbits, ← hcsGetDBit, c10_eval_vec]
  rfl

end PEqualNP.Outside.V_meta_108255__k10_aux

open PEqualNP.Outside.V_meta_108255__k10_aux in
theorem PEqualNP.Outside.V_meta_108255__k10 : (PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365569340964575619615647254708224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 10 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => (340282365569340964575619615647254708224 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 10 ≤ t) :=
  ⟨⟨c10, by simp [c10, PEqualNP.MetaComplexity.FanInTwo], by decide +kernel, eval_c10⟩, f7ExactLower⟩
