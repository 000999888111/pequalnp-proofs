import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60697

def dagForceWord {α : Type} (word : Nat) (cont : Nat → α) : α :=
  Nat.rec (cont 0) (fun k _ => cont (k + 1)) word

theorem dagForceWordEq {α : Type} (word : Nat) (cont : Nat → α) :
    dagForceWord word cont = cont word := by cases word <;> rfl

def dagForceWords (words : List Nat) (cont : List Nat → Bool) : Bool :=
  (List.rec (motive := fun _ => (List Nat → Bool) → Bool) (fun k => k [])
    (fun w _ next k => dagForceWord w (fun v => next (fun rest => k (v :: rest)))) words) cont

theorem dagForceWordsEq (words : List Nat) (cont : List Nat → Bool) :
    dagForceWords words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w ws ih =>
    change dagForceWord w (fun v => dagForceWords ws (fun rest => cont (v :: rest))) = _
    rw [dagForceWordEq, ih]

def dagForceList {α : Type} (words : List Nat) (cont : List Nat → α) : α :=
  (List.rec (motive := fun _ => (List Nat → α) → α) (fun k => k [])
    (fun w _ next k => next (fun rest => k (w :: rest))) words) cont

theorem dagForceListEq {α : Type} (words : List Nat) (cont : List Nat → α) :
    dagForceList words cont = cont words := by
  induction words generalizing cont with
  | nil => rfl
  | cons w rest ih => exact ih (fun tail => cont (w :: tail))

def unpack (packed width index : Nat) : Nat :=
  (packed >>> (width * index)) &&& ((1 <<< width) - 1)

def decodeNode (parentWidth width packed index : Nat) : Nat × Nat :=
  dagForceWord (unpack packed width index) (fun entry =>
    (entry &&& ((1 <<< parentWidth) - 1), entry >>> parentWidth))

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

def rootWords (base : List Nat) (token : Nat) : List Nat :=
  List.rec (motive := fun _ => Nat → List Nat) (fun _ => [])
    (fun word _ next bits =>
      let tail := next (bits >>> 1)
      if bits &&& 1 == 0 then tail else word :: tail) base token

def rootState (base : List Nat) (fuel token : Nat) : (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (fuel, rootWords base token, [])

def insertWord (w : Nat) (ws : List Nat) : List Nat :=
  List.rec [w] (fun a tail next => if w ≤ a then w :: a :: tail else a :: next) ws


inductive ChunkTree where
  | leaf (v : Nat) : ChunkTree
  | node (l r : ChunkTree) : ChunkTree

def chunkGet : ChunkTree → Nat → Nat → Nat
  | .leaf v, _, _ => v
  | .node l _, 0, _ => match l with | .leaf v => v | _ => 0
  | .node l r, d + 1, i =>
    if Nat.beq ((i >>> d) &&& 1) 0 then chunkGet l d i else chunkGet r d i

def chunkUnpack (t : ChunkTree) (depth chunkBits width index : Nat) : Nat :=
  dagForceWord (index >>> chunkBits) (fun ci =>
    dagForceWord (chunkGet t depth ci) (fun chunk =>
      dagForceWord (index &&& ((1 <<< chunkBits) - 1)) (fun off =>
        unpack chunk width off)))

def chunkDecodeNode (t : ChunkTree) (depth chunkBits parentWidth width index : Nat) : Nat × Nat :=
  dagForceWord (chunkUnpack t depth chunkBits width index) (fun entry =>
    (entry &&& ((1 <<< parentWidth) - 1), entry >>> parentWidth))

def childState (mask token : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, history) := state
  let keep := token % 4
  let op := (token / 4) % 3
  let a := token / (4 * 3 * 16)
  let b := (token / (4 * 3)) % 16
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

def gateToken (a b op keep : Nat) : Nat := ((a * 16 + b) * 3 + op) * 4 + keep

def stockWord (mask : Nat) (stock : List Nat) (needed : List Nat) (word : Nat) : List Nat :=
  let v := word &&& mask
  if v == 0 || v == mask || stock.contains v || needed.contains v then needed
  else v :: needed

def recipeStart (mask : Nat) (stock words : List Nat) : List Nat :=
  (List.rec (motive := fun _ => List Nat → List Nat) id
    (fun word _ next seen => next (stockWord mask stock seen word)) words) []

def recipeClosure (mask : Nat) (stock : List Nat) (history : List (Nat × Nat × Nat))
    (start : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) id
    (fun (out, a, b) _ next seen =>
      next (if seen.contains (out &&& mask) then stockWord mask stock (stockWord mask stock seen a) b else seen))
    history start

def recipeNeeded (mask : Nat) (stock words : List Nat) (history : List (Nat × Nat × Nat)) :
    List Nat :=
  recipeClosure mask stock history (recipeStart mask stock words)

def maskFlat (mask word : Nat) : Bool :=
  let v := word &&& mask
  v == 0 || v == mask

def flatCount (mask : Nat) (words : List Nat) : Nat :=
  List.rec 0 (fun word _ count => if maskFlat mask word then count + 1 else count) words

def availableB (mask : Nat) (bank : List Nat) (w : Nat) : Bool :=
  w == 0 || w == mask || bank.contains w

def recipeGate (mask : Nat) (bank : List Nat) (w a b : Nat) : Bool :=
  availableB mask bank a &&
    ((w == mask ^^^ a) || (availableB mask bank b && (w == a &&& b || w == a ||| b)))

def replayRecipes (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      let v := w &&& mask
      if needed.contains v && !availableB mask bank v &&
          recipeGate mask bank v (a &&& mask) (b &&& mask) then
        v :: next (v :: bank)
      else next bank) recipes bank

def boundCloses (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) : Bool :=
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

def knownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => boundCloses target state bound || later) bounds

def AvailableWord (mask : Nat) (bank : List Nat) (word : Nat) : Prop :=
  word = 0 ∨ word = mask ∨ word ∈ bank

def GateWord (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  (∃ a, AvailableWord mask bank a ∧ out = mask ^^^ a) ∨
  (∃ a b, AvailableWord mask bank a ∧ AvailableWord mask bank b ∧
    (out = a &&& b ∨ out = a ||| b))

def WordBuilds (mask : Nat) (roots : List Nat) : List Nat → Prop
  | [] => True
  | w :: ws => GateWord mask roots w ∧ WordBuilds mask (w :: roots) ws

def Lower (mask : Nat) (roots : List Nat) (target : Nat) (minimum : Nat) : Prop :=
  ∀ values, WordBuilds mask roots values →
    AvailableWord mask (values ++ roots) target → minimum ≤ values.length

def Known (bounds : List (Nat × List Nat × Nat × Nat)) : Prop :=
  ∀ bound ∈ bounds, Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1

theorem restrictWord (mask : Nat) (word : Nat) : word &&& mask &&& mask = word &&& mask := by
  simp

theorem projectGate {mask cut : Nat} (submask : mask &&& cut = cut)
    {roots : List Nat} {out : Nat} (gate : GateWord mask roots out) :
    GateWord cut (roots.map (· &&& cut)) (out &&& cut) := by
  have av {word : Nat} (ha : AvailableWord mask roots word) :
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
    {roots values : List Nat} (builds : WordBuilds mask roots values) :
    WordBuilds cut (roots.map (· &&& cut)) (values.map (· &&& cut)) := by
  induction values generalizing roots with
  | nil => trivial
  | cons w ws ih =>
    exact ⟨projectGate submask builds.1, ih builds.2⟩

theorem availableWeaken {mask : Nat} {small big : List Nat} {w : Nat}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (av : AvailableWord mask small w) : AvailableWord mask big w := by
  rcases av with rfl | rfl | h
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exact sub w h

theorem gateWeaken {mask : Nat} {small big : List Nat} {out : Nat}
    (sub : ∀ x ∈ small, AvailableWord mask big x)
    (gate : GateWord mask small out) : GateWord mask big out := by
  rcases gate with ⟨a, ha, rfl⟩ | ⟨a, b, ha, hb, eq⟩
  · exact Or.inl ⟨a, availableWeaken sub ha, rfl⟩
  · exact Or.inr ⟨a, b, availableWeaken sub ha, availableWeaken sub hb, eq⟩

theorem extendKnown {bound : (Nat × List Nat × Nat × Nat)} {bounds : List (Nat × List Nat × Nat × Nat)}
    (old : Known bounds)
    (new : Lower bound.1 bound.2.1 bound.2.2.2 bound.2.2.1) :
    Known (bound :: bounds) := by
  intro x h
  rcases List.mem_cons.mp h with rfl | h
  · exact new
  · exact old _ h

def AgreesAt (i j : Nat) (word : Nat) : Prop :=
  word.testBit i = word.testBit j

theorem agreesAvailable {i j mask : Nat} {bank : List Nat} {word : Nat}
    (m : AgreesAt i j mask) (all : ∀ w ∈ bank, AgreesAt i j w)
    (av : AvailableWord mask bank word) : AgreesAt i j word := by
  rcases av with rfl | rfl | h
  · simp [AgreesAt]
  · exact m
  · exact all _ h

theorem agreesGate {i j mask : Nat} {bank : List Nat} {word : Nat}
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

theorem agreesBuilds {i j mask : Nat} {roots values : List Nat} {word : Nat}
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

theorem buildsMap {m n : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots : List Nat} {bank : List Nat}
    (supply : ∀ v ∈ roots, AvailableWord n bank (f v))
    {values : List Nat} (h : WordBuilds m roots values) :
    WordBuilds n bank (values.map f) := by
  have av {bank roots : List Nat} {v : Nat}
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

theorem lowerMap {m n : Nat} (f : Nat → Nat)
    (zero : f 0 = 0) (ones : f m = n)
    (invert : ∀ a, f (m ^^^ a) = n ^^^ f a)
    (meet : ∀ a b, f (a &&& b) = f a &&& f b)
    (join : ∀ a b, f (a ||| b) = f a ||| f b)
    {roots bank : List Nat} {goal : Nat} {minimum : Nat}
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

theorem buildsWeaken {mask : Nat} {small big values : List Nat}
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

theorem gateBuildsIndex {mask : Nat} (bank values : List Nat)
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

theorem lowerWeaken {mask goal minimum : Nat} {old new : List Nat}
    (lower : Lower mask old goal minimum) (supply : ∀ w ∈ new, AvailableWord mask old w) :
    Lower mask new goal minimum := by
  apply lowerMap id rfl rfl (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) supply
  exact lower

def properWord (mask word : Nat) : Prop := word ≠ 0 ∧ word ≠ mask

def binWord (isOr : Bool) (a b : Nat) : Nat :=
  if isOr then a ||| b else a &&& b

theorem binWord_comm (d : Bool) (a b : Nat) : binWord d a b = binWord d b a := by
  cases d <;> simp [binWord, Nat.land_comm, Nat.lor_comm]

variable {mask : Nat} {target : Nat}

def LiveWord (mask : Nat) (target : Nat) : Nat → Nat → Finset (Nat) → Prop
  | 0,t,S => t=0 ∧ S={target} ∧ properWord mask target
  | k+1,t,S =>
    (∃ (u : Nat) (U : Finset (Nat)) (a : Nat), t=u+1 ∧ S=insert a U ∧ properWord mask a ∧
      (mask ^^^ a) ∉ insert a U ∧ LiveWord mask target k u (insert ((mask ^^^ a)) U)) ∨
    (∃ (U : Finset (Nat)) (a b : Nat) (d : Bool), S=insert a (insert b U) ∧ properWord mask a ∧ properWord mask b ∧ a ≠ b ∧
      binWord d a b ∉ insert a (insert b U) ∧ LiveWord mask target k t (insert (binWord d a b) U))
theorem LiveWord.stop {target : Nat} (hp : properWord mask target) : LiveWord mask target 0 0 {target} := ⟨rfl,rfl,hp⟩
theorem LiveWord.unary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
    (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)) :
    LiveWord mask target (k+1) (t+1) (insert a U) :=
  Or.inl ⟨t,U,a,rfl,rfl,ha,hfresh,tail⟩
theorem LiveWord.binary {target : Nat} {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
    (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
    (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)) :
    LiveWord mask target (k+1) t (insert a (insert b U)) :=
  Or.inr ⟨U,a,b,d,rfl,ha,hb,hab,hfresh,tail⟩
theorem LiveWord.ind {target : Nat} {motive : ∀ (k t : Nat) (S : Finset (Nat)), LiveWord mask target k t S → Prop}
    (stop : ∀ (hp : properWord mask target), motive 0 0 {target} (LiveWord.stop hp))
    (unary : ∀ {k t : Nat} {U : Finset (Nat)} {a : Nat} (ha : properWord mask a)
      (hfresh : (mask ^^^ a) ∉ insert a U) (tail : LiveWord mask target k t (insert ((mask ^^^ a)) U)),
      motive k t (insert ((mask ^^^ a)) U) tail → motive (k+1) (t+1) (insert a U) (LiveWord.unary ha hfresh tail))
    (binary : ∀ {k t : Nat} {U : Finset (Nat)} {a b : Nat} {d : Bool}
      (ha : properWord mask a) (hb : properWord mask b) (hab : a ≠ b)
      (hfresh : binWord d a b ∉ insert a (insert b U)) (tail : LiveWord mask target k t (insert (binWord d a b) U)),
      motive k t (insert (binWord d a b) U) tail →
      motive (k+1) t (insert a (insert b U)) (LiveWord.binary ha hb hab hfresh tail))
    {k t : Nat} {S : Finset (Nat)} (h : LiveWord mask target k t S) : motive k t S h := by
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

def wordRep (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  w ∈ ws ∨ ¬properWord mask w

def wordWitness (mask : Nat) (ws : List Nat) (w : Nat) : Prop :=
  (∃ a ∈ ws, properWord mask a ∧ w = mask ^^^ a) ∨
  ∃ d a b, a ∈ ws ∧ b ∈ ws ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ w = binWord d a b

theorem pullWord {w : List (Nat)} {z : Nat} {k t S} (h : LiveWord mask target k t S)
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

theorem maskedAvailable {bank : List Nat} {word : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (aw : AvailableWord mask bank word) :
    Masked mask word := by
  rcases aw with rfl | rfl | hw
  · simp [Masked]
  · simp [Masked]
  · exact all _ hw

theorem maskedGate {bank : List Nat} {out : Nat}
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

def binaryWitness (mask : Nat) (bank : List Nat) (out : Nat) : Prop :=
  ∃ d a b, a ∈ bank ∧ b ∈ bank ∧ properWord mask a ∧ properWord mask b ∧
    a ≠ b ∧ out = binWord d a b

theorem classifyBinary {bank : List Nat}
    (all : ∀ w ∈ bank, Masked mask w) (d : Bool) {a b : Nat}
    (ha : AvailableWord mask bank a) (hb : AvailableWord mask bank b) :
    wordRep mask bank (binWord d a b) ∨ binaryWitness mask bank (binWord d a b) := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : AvailableWord mask bank w) :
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

theorem classifyWord {bank : List Nat} {out : Nat}
    (all : ∀ w ∈ bank, Masked mask w) (gate : GateWord mask bank out) :
    wordRep mask bank out ∨ wordWitness mask bank out := by
  have c0 : wordRep mask bank 0 := Or.inr fun h => h.1 rfl
  have cm : wordRep mask bank mask := Or.inr fun h => h.2 rfl
  have classify {w : Nat} (hw : AvailableWord mask bank w) :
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

theorem extractWordLive {roots values : List Nat}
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

theorem insertWordMem {x w : Nat} {ws : List Nat} :
    x ∈ insertWord w ws ↔ x = w ∨ x ∈ ws := by
  induction ws with
  | nil => simp [insertWord]
  | cons a tail ih =>
    change x ∈ (if w ≤ a then w :: a :: tail else a :: insertWord w tail) ↔ _
    split <;> simp [ih, or_assoc, or_left_comm]

theorem insertWordNodup {w : Nat} {ws : List Nat} (nd : ws.Nodup) (fresh : w ∉ ws) :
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

theorem insertWordSet (w : Nat) (ws : List Nat) :
    (insertWord w ws).toFinset = insert w ws.toFinset := by
  ext x
  simp [insertWordMem]

theorem eraseWordSet {ws : List Nat} (nd : ws.Nodup) (w : Nat) :
    (ws.erase w).toFinset = ws.toFinset.erase w := by
  ext x
  simp [nd.mem_erase_iff, and_comm]

theorem gateTokenFields {a b op keep : Nat} (hb : b < 16) (ho : op < 3) (hk : keep < 4) :
    gateToken a b op keep % 4 = keep ∧
    gateToken a b op keep / 4 % 3 = op ∧
    gateToken a b op keep / (4 * 3 * 16) = a ∧
    gateToken a b op keep / (4 * 3) % 16 = b := by
  unfold gateToken
  omega

def keepWord (save : Bool) (w : Nat) (ws : List Nat) : List Nat :=
  if save then ws else ws.erase w

theorem keepNodup {ws : List Nat} (nd : ws.Nodup) (save : Bool) (w : Nat) :
    (keepWord save w ws).Nodup := by
  cases save
  · exact nd.erase _
  · exact nd

theorem keepSubset (save : Bool) (w : Nat) (ws : List Nat) :
    ∀ v ∈ keepWord save w ws, v ∈ ws := by
  cases save
  · exact fun _ h => List.mem_of_mem_erase h
  · exact fun _ h => h

theorem keepSet {ws : List Nat} (nd : ws.Nodup) {w : Nat} {U : Finset Nat}
    (eq : ws.toFinset = insert w U) :
    (keepWord (decide (w ∈ U)) w ws).toFinset = U := by
  by_cases hw : w ∈ U
  · simp [keepWord, hw, eq, Finset.insert_eq_of_mem hw]
  · simp [keepWord, hw, eraseWordSet nd, eq]

theorem keepPairSet {ws : List Nat} (nd : ws.Nodup) {a b : Nat} {U : Finset Nat}
    (ab : a ≠ b) (eq : ws.toFinset = insert a (insert b U)) :
    (keepWord (decide (b ∈ U)) b (keepWord (decide (a ∈ U)) a ws)).toFinset = U := by
  have x : decide (a ∈ insert b U) = decide (a ∈ U) := by simp [ab]
  have h := keepSet nd eq
  rw [x] at h
  exact keepSet (keepNodup nd _ _) h

theorem getWord {ws : List Nat} {x : Nat} (h : x ∈ ws) :
    ws.getD (ws.idxOf x) 0 = x := by
  have inb := List.idxOf_lt_length_iff.mpr h
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem inb] using
    List.getElem_idxOf inb

theorem unaryChild {mask fuel a : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x : Nat} {keep : Nat}
    (ha : a < ws.length) (ha16 : a < 16) (hf : fuel ≠ 0) (hk : keep < 2)
    (hx : ws.getD a 0 = x) (p : properWord mask (mask ^^^ x)) (fresh : mask ^^^ x ∉ ws) :
    childState mask (gateToken a a 2 keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (mask ^^^ x) (keepWord (keep.testBit 0) x ws),
        (mask ^^^ x, x, x) :: history) := by
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) ha16 (by decide : 2 < 3) (by omega : keep < 4)
  simp only [childState, ke, op, aa, bb, hx]
  simp [hf, Nat.not_le_of_lt ha, Nat.not_le_of_lt hk, p.1, p.2, fresh, keepWord]

theorem binaryChild {mask fuel a b : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x y : Nat} {keep : Nat}
    (d : Bool) (hab : a < b) (hb : b < ws.length) (hb16 : b < 16)
    (hf : fuel ≠ 0) (hk : keep < 4)
    (hx : ws.getD a 0 = x) (hy : ws.getD b 0 = y)
    (p : properWord mask (binWord d x y)) (fresh : binWord d x y ∉ ws) :
    childState mask (gateToken a b (if d then 1 else 0) keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (binWord d x y)
        (keepWord (keep.testBit 1) y (keepWord (keep.testBit 0) x ws)),
        (binWord d x y, x, y) :: history) := by
  have oh : (if d then 1 else 0) < 3 := by cases d <;> decide
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) hb16 oh hk
  simp only [childState, ke, op, aa, bb, hx, hy]
  cases d <;>
    simp_all [Nat.not_le_of_lt hab, Nat.not_le_of_lt hb, keepWord, binWord, properWord]

def WordViable (mask : Nat) (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  state.2.1.Nodup ∧ ∃ k t, k ≤ state.1 ∧ LiveWord mask target k t state.2.1.toFinset

def HasChild (mask : Nat) (state child : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  ∃ a b op keep, a < state.2.1.length ∧
    ((a = b ∧ op = 2 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4)) ∧
    childState mask (gateToken a b op keep) state = some child

theorem unaryProgress {mask fuel k t : Nat} {x target : Nat} {U : Finset Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 16) (hk : k + 1 ≤ fuel)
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
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (fuel - 1, insertWord (mask ^^^ x) rest, (mask ^^^ x, x, x) :: history)
  refine ⟨child, ⟨a, a, 2, keep, ha, Or.inl ⟨rfl, rfl, keepLt⟩, ?_⟩, ?_⟩
  · have eq := unaryChild (fuel := fuel) (history := history) ha (by omega) (by omega) keepLt hx p fn
    rw [keepBit] at eq
    exact eq
  · refine ⟨insertWordNodup (keepNodup nd save x) (fun h => fn (keepSubset save x ws _ h)),
      k, t, by change k ≤ fuel - 1; omega, ?_⟩
    change LiveWord mask target k t (insertWord (mask ^^^ x) rest).toFinset
    rw [insertWordSet, keepSet nd he]
    exact tail

theorem binaryProgress {mask fuel k t : Nat} {x y target : Nat} {d : Bool} {U : Finset Nat}
    {ws : List Nat} {history : List (Nat × Nat × Nat)}
    (nd : ws.Nodup) (wide : ws.length ≤ 16) (hk : k + 1 ≤ fuel)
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
  let child : (Nat × List Nat × List (Nat × Nat × Nat)) := (fuel - 1, insertWord v rest, (v, x, y) :: history)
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

theorem wordProgress {mask : Nat} {target : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (width : state.2.1.length ≤ 16) (h : WordViable mask target state) :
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

theorem rootWordSublist (base : List Nat) (token : Nat) : (rootWords base token).Sublist base := by
  induction base generalizing token with
  | nil => exact List.Sublist.slnil
  | cons w ws ih =>
    change (if token &&& 1 == 0 then rootWords ws (token >>> 1)
      else w :: rootWords ws (token >>> 1)).Sublist (w :: ws)
    split
    · exact (ih _).cons _
    · exact (ih _).cons₂ _

theorem rootToken (base : List Nat) (S : Finset Nat) :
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

theorem liveAgrees {i j k t : Nat} {S : Finset Nat}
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

theorem gateOfAvailable {bank : List Nat} {w : Nat}
    (av : AvailableWord mask bank w) : GateWord mask bank w :=
  Or.inr ⟨w, 0, av, Or.inl rfl, Or.inr (by simp)⟩

theorem toNatAvailable (bank : List (BitVec rows)) (i : Nat) :
    AvailableWord (fullMask rows) (bank.map BitVec.toNat) (bank.getD i 0).toNat := by
  rw [List.getD_eq_getElem?_getD]
  cases h : bank[i]? with
  | none => exact Or.inl rfl
  | some a => exact Or.inr (Or.inr (List.mem_map_of_mem (List.mem_of_getElem? h)))

def buildable (m g : Nat) : Nat → Finset (Nat) → Prop
  | 0, s => g ∈ s
  | n+1, s => buildable m g n s ∨
    (∃ a ∈ s, buildable m g n (insert (m ^^^ a) s)) ∨
    (∃ a ∈ s, ∃ b ∈ s, ∃ d, buildable m g n (insert (binWord d a b) s))

theorem supplyPool {m g : Nat} {n s q} (sub : s ⊆ q) (h : buildable m g n s) : buildable m g n q := by
  induction n generalizing s q with
  | zero => exact sub h
  | succ n ih =>
    rcases h with h | ⟨a,ha,h⟩ | ⟨a,ha,b,hb,d,h⟩
    · exact Or.inl (ih sub h)
    · exact Or.inr (Or.inl ⟨a,sub ha,ih (Finset.insert_subset_insert _ sub) h⟩)
    · exact Or.inr (Or.inr ⟨a,sub ha,b,sub hb,d,ih (Finset.insert_subset_insert _ sub) h⟩)

theorem supplyMore {m g : Nat} {n l s} (le : n ≤ l) (h : buildable m g n s) : buildable m g l s := by
  induction le with
  | refl => exact h
  | step _ ih => exact Or.inl ih

abbrev maskedFlat (m a : Nat) : Prop := a &&& m = 0 ∨ a &&& m = m


def flatSet (m : Nat) (s : Finset (Nat)) := s.filter (maskedFlat m)
def visibleWords (m : Nat) (s : Finset (Nat)) := s.image fun w => w &&& m

theorem flIns {m a : Nat} {s : Finset (Nat)} (ha : a ∉ s) :
    (flatSet m (insert a s)).card = (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases f : maskedFlat m a <;> simp [flatSet,Finset.filter_insert,f,ha]

theorem flLe (m a : Nat) (s : Finset (Nat)) :
    (flatSet m (insert a s)).card ≤ (flatSet m s).card + (if maskedFlat m a then 1 else 0) := by
  by_cases old : a ∈ s
  · rw [Finset.insert_eq_of_mem old]
    omega
  · rw [flIns old]

theorem prIns (m a : Nat) (s : Finset (Nat)) :
    visibleWords m (insert a s) = insert (a &&& m) (visibleWords m s) := Finset.image_insert ..

theorem cofNot {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
    (mask ^^^ a) &&& m = m ^^^ (a &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  have h := congrArg (fun w : Nat => w.testBit i) sub
  simp only [Nat.testBit_and, Nat.testBit_xor] at h ⊢
  cases he : m.testBit i
  · simp
  · have hm : mask.testBit i = true := by simpa [he] using h
    simp [hm]

theorem cofBinary (m a b : Nat) (d : Bool) :
    binWord d a b &&& m = binWord d (a &&& m) (b &&& m) := by
  apply Nat.eq_of_testBit_eq
  intro i
  cases d <;> simp only [binWord, Bool.false_eq_true, ite_false, ite_true, Nat.testBit_and, Nat.testBit_or] <;>
    cases m.testBit i <;> simp

theorem flNot {mask m : Nat} (sub : mask &&& m = m) (a : Nat) :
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

theorem flBoth {m a b : Nat} {d : Bool} (ha : maskedFlat m a) (hb : maskedFlat m b) :
    maskedFlat m (binWord d a b) := by
  unfold maskedFlat at *
  rw [cofBinary]
  rcases ha with ha | ha <;> rcases hb with hb | hb <;> cases d <;>
    simp [binWord, ha, hb]

theorem simpleBin {m a b : Nat} {d : Bool} (h : maskedFlat m a ∨ maskedFlat m b) :
    binWord d a b &&& m = 0 ∨ binWord d a b &&& m = m ∨
      binWord d a b &&& m = a &&& m ∨ binWord d a b &&& m = b &&& m := by
  rw [cofBinary]
  have top1 (x : Nat) : m &&& (x &&& m) = x &&& m := by
    rw [Nat.land_comm x m, ← Nat.land_assoc]
    simp
  have top2 (x : Nat) : m ||| (x &&& m) = m := by
    apply Nat.eq_of_testBit_eq
    intro i
    simp only [Nat.testBit_or, Nat.testBit_and]
    cases x.testBit i <;> cases m.testBit i <;> rfl
  have right1 (x : Nat) : (x &&& m) &&& m = x &&& m := restrictWord m x
  have right2 (x : Nat) : (x &&& m) ||| m = m := by rw [Nat.lor_comm, top2]
  rcases h with (ha|ha)|(hb|hb) <;> cases d <;>
    simp [binWord, *, top1, top2, right1, right2]

def projectedStock (m : Nat) (s : Finset (Nat)) := insert 0 (insert m (visibleWords m s))

theorem maskedBuild {goal : Nat} {k t s} (run : LiveWord mask goal k t s) (m : Nat) (submask : mask &&& m = m) (properGoal : ¬ maskedFlat m goal) :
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

theorem availableB_spec {mask : Nat} {bank : List Nat} {v : Nat} :
    availableB mask bank v = true ↔ AvailableWord mask bank v := by
  simp [availableB, AvailableWord, or_assoc]

theorem recipeGate_spec {mask : Nat} {bank : List Nat} {v a b : Nat}
    (h : recipeGate mask bank v a b = true) : GateWord mask bank v := by
  simp only [recipeGate, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq, availableB_spec] at h
  rcases h with ⟨ha, first | ⟨hb, second⟩⟩
  · exact Or.inl ⟨a, ha, first⟩
  · exact Or.inr ⟨a, b, ha, hb, second⟩

theorem replayRecipesBuilds (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : WordBuilds mask bank (replayRecipes mask needed recipes bank) := by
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

theorem flatCountCard (mask : Nat) {words : List Nat} (nodup : words.Nodup) :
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

theorem buildsAppend {mask : Nat} {roots first second : List Nat}
    (left : WordBuilds mask roots first)
    (right : WordBuilds mask (first ++ roots) second) :
    WordBuilds mask roots (first ++ second) := by
  induction first generalizing roots with
  | nil => exact right
  | cons w ws ih =>
    refine ⟨left.1, ih left.2 ?_⟩
    have same (bank other vals : List Nat) (perm : bank.Perm other)
        (h : WordBuilds mask bank vals) : WordBuilds mask other vals := by
      induction vals generalizing bank other with
      | nil => trivial
      | cons v vs ih =>
        exact ⟨gateWeaken (fun x hx => Or.inr (Or.inr (perm.mem_iff.mp hx))) h.1,
          ih _ _ (perm.cons v) h.2⟩
    exact same _ _ _ (List.perm_middle (a := w) (l₁ := ws) (l₂ := roots)).symm right

theorem buildableWords {mask goal n : Nat} {pool : Finset Nat} {bank : List Nat}
    (h : buildable mask goal n pool) (supply : ∀ w ∈ pool, AvailableWord mask bank w) :
    ∃ values, values.length ≤ n ∧ WordBuilds mask bank values ∧
      AvailableWord mask (values ++ bank) goal := by
  induction n generalizing pool bank with
  | zero => exact ⟨[], Nat.le_refl _, trivial, supply _ h⟩
  | succ n ih =>
    have add {w : Nat} (g : GateWord mask bank w)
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

theorem boundClosesSound {state : (Nat × List Nat × List (Nat × Nat × Nat))} {bound : (Nat × List Nat × Nat × Nat)}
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

theorem knownClosesSound {bounds : List (Nat × List Nat × Nat × Nat)} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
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

theorem kw_step (goal : Nat) (D D' : Finset Nat) (u v w : ℕ) (c : ℕ → ℕ → Bool) (f : ℕ → ℕ → ℕ)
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

def KWPartition (goal : Nat) (ws : Finset Nat) : Prop :=
  ∃ f : Nat → Nat → Nat,
    (∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ ws ∧ (f e i).testBit e = true ∧ (f e i).testBit i = false) ∧
    (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true →
      goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i)

theorem kwFromLive {mask goal : Nat} {k : Nat} {S : Finset Nat}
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

theorem liveDirected {mask goal : Nat} {k : Nat} {S : Finset Nat}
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
def chartRow (chart : ({ rows : List Nat // rows.length = 24 })) (i : Nat) : Nat :=
  chart.val.getD i 0

def chartBits (w : Nat) (rows : List Nat) : Nat :=
  List.rec 0 (fun r _ packed => ((w >>> r) &&& 1) ||| (packed <<< 1)) rows

theorem chartBitsBit (w : Nat) (rows : List Nat) (i : Nat) (hi : i < rows.length) :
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

def chartWord (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) : Nat := chartBits w chart.val

def ChartOK (mask goal : Nat) (chart : ({ rows : List Nat // rows.length = 24 })) : Prop :=
  (∀ i : Fin 12, goal.testBit (chartRow chart i.val) = true) ∧
  (∀ i : Fin 12, goal.testBit (chartRow chart (12+i.val)) = false) ∧
  (∀ i : Fin 12, mask.testBit (chartRow chart (12+i.val)) = true)

def chartCheck (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) : Bool :=
  chart.all fun c => @decide (ChartOK mask goal c) (by unfold ChartOK; infer_instance)

theorem chartOfCheck {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    (ok : chartCheck mask goal chart = true) (c : ({ rows : List Nat // rows.length = 24 })) (eq : chart = some c) :
    ChartOK mask goal c := by
  subst chart
  unfold ChartOK
  exact of_decide_eq_true ok

theorem chartWordBit (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) {i : Nat} (hi : i < 24) :
    (chartWord chart w).testBit i = w.testBit (chartRow chart i) := by
  exact chartBitsBit w chart.val i (by rw [chart.property]; exact hi)

theorem chartPos {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} (ok : ChartOK mask goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart i) = true := ok.1 ⟨i,hi⟩

theorem chartNeg {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} (ok : ChartOK mask goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart (12+i)) = false := ok.2.1 ⟨i,hi⟩

theorem chartMaskNeg {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} (ok : ChartOK mask goal chart) {i : Nat} (hi : i < 12) :
    mask.testBit (chartRow chart (12+i)) = true := ok.2.2 ⟨i,hi⟩

theorem chartRectangles {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat}
    (ok : ChartOK mask goal chart) (nd : ws.Nodup) (kw : KWPartition goal ws.toFinset) :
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

theorem tightChart {goal mask : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat} {fuel : Nat}
    (ok : ChartOK mask goal chart) (tight : ws.length = fuel + 1)
    (viable : WordViable mask goal (fuel,ws,[])) : PackedRect.rectOK1 (ws.map (chartWord chart)) = true := by
  obtain ⟨nd,k,t,cap,live⟩ := viable
  change k ≤ fuel at cap
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change (ws : List Nat).length + t ≤ k + 1 at card
  have ht : t = 0 := by omega
  have hk : ws.toFinset.card = k + 1 := by
    have q : ws.toFinset.card = ws.length := List.toFinset_card_of_nodup nd
    omega
  subst t
  exact chartRectangles ok nd (kwFromLive live hk)

-- dagForceWord moved to top

def fastFlatCount (mask : Nat) (words : List Nat) : Nat :=
  List.rec 0 (fun word _ count =>
    dagForceWord (word &&& mask) (fun v =>
      if Nat.beq v 0 || Nat.beq v mask then count + 1 else count)) words

theorem fastFlatCountEq (mask : Nat) (words : List Nat) :
    fastFlatCount mask words = flatCount mask words := by
  induction words with
  | nil => rfl
  | cons w ws ih =>
    change dagForceWord (w &&& mask) (fun v => if Nat.beq v 0 || Nat.beq v mask then fastFlatCount mask ws + 1 else fastFlatCount mask ws) =
      if maskFlat mask w then flatCount mask ws + 1 else flatCount mask ws
    simp [dagForceWordEq, maskFlat, ih]

def fastAddWordCPS (mask : Nat) (stock : List Nat) (seen : List Nat) (word : Nat)
    (k : List Nat → Bool) : Bool :=
  dagForceWord (word &&& mask) (fun v =>
    if Nat.beq v 0 || Nat.beq v mask || stock.contains v || seen.contains v then k seen
    else k (v :: seen))

theorem fastAddWordCPS_eq (mask : Nat) (stock seen : List Nat) (word : Nat) (k : List Nat → Bool) :
    fastAddWordCPS mask stock seen word k = k (stockWord mask stock seen word) := by
  simp only [fastAddWordCPS, stockWord, dagForceWordEq]
  split <;> simp_all

def fastRecipeStartCPS (mask : Nat) (stock : List Nat) :
    List Nat → List Nat → (List Nat → Bool) → Bool
  | [], seen, k => k seen
  | w :: ws, seen, k =>
    fastAddWordCPS mask stock seen w (fun seen' => fastRecipeStartCPS mask stock ws seen' k)

theorem fastRecipeStartCPS_eq (mask : Nat) (stock words : List Nat) (k : List Nat → Bool) :
    fastRecipeStartCPS mask stock words [] k = k (recipeStart mask stock words) := by
  suffices ∀ seen,
      fastRecipeStartCPS mask stock words seen k =
      k ((List.rec (motive := fun _ => List Nat → List Nat) id
        (fun word _ next s => next (stockWord mask stock s word)) words) seen) from this []
  induction words with
  | nil => intro _; rfl
  | cons w ws ih =>
    intro seen
    simp only [fastRecipeStartCPS, fastAddWordCPS_eq]
    exact ih _

def fastRecipeClosureCPS (mask : Nat) (stock : List Nat) :
    List (Nat × Nat × Nat) → List Nat → (List Nat → Bool) → Bool
  | [], seen, k => k seen
  | (out, a, b) :: hs, seen, k =>
    dagForceWord (out &&& mask) (fun ov =>
      if seen.contains ov then
        fastAddWordCPS mask stock seen a (fun s1 =>
          fastAddWordCPS mask stock s1 b (fun s2 =>
            fastRecipeClosureCPS mask stock hs s2 k))
      else
        fastRecipeClosureCPS mask stock hs seen k)

theorem fastRecipeClosureCPS_eq (mask : Nat) (stock : List Nat)
    (history : List (Nat × Nat × Nat)) (start : List Nat) (k : List Nat → Bool) :
    fastRecipeClosureCPS mask stock history start k = k (recipeClosure mask stock history start) := by
  induction history generalizing start with
  | nil => rfl
  | cons h hs ih =>
    rcases h with ⟨out, a, b⟩
    simp only [fastRecipeClosureCPS, dagForceWordEq, fastAddWordCPS_eq, recipeClosure]
    split <;> exact ih _

def fastReplayRecipes (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) : List Nat :=
  List.rec (motive := fun _ => List Nat → List Nat) (fun _ => [])
    (fun (w, a, b) _ next bank =>
      dagForceWord (w &&& mask) (fun v =>
        if needed.contains v && !availableB mask bank v then
          dagForceWord (a &&& mask) (fun av =>
            dagForceWord (b &&& mask) (fun bv =>
              if recipeGate mask bank v av bv then v :: next (v :: bank) else next bank))
        else next bank)) recipes bank

theorem fastReplayRecipesEq (mask : Nat) (needed : List Nat) (recipes : List (Nat × Nat × Nat))
    (bank : List Nat) :
    fastReplayRecipes mask needed recipes bank = replayRecipes mask needed recipes bank := by
  induction recipes generalizing bank with
  | nil => rfl
  | cons h hs ih =>
    rcases h with ⟨w, a, b⟩
    change dagForceWord (w &&& mask) (fun v =>
      if needed.contains v && !availableB mask bank v then
        dagForceWord (a &&& mask) (fun av =>
          dagForceWord (b &&& mask) (fun bv =>
            if recipeGate mask bank v av bv then v :: fastReplayRecipes mask needed hs (v :: bank)
            else fastReplayRecipes mask needed hs bank))
      else fastReplayRecipes mask needed hs bank) = _
    rw [dagForceWordEq]
    change (if needed.contains (w &&& mask) && !availableB mask bank (w &&& mask) then _ else _) =
      (if needed.contains (w &&& mask) && !availableB mask bank (w &&& mask) &&
          recipeGate mask bank (w &&& mask) (a &&& mask) (b &&& mask) then
        (w &&& mask) :: replayRecipes mask needed hs ((w &&& mask) :: bank)
       else replayRecipes mask needed hs bank)
    by_cases h1 : (needed.contains (w &&& mask) && !availableB mask bank (w &&& mask)) = true
    · simp only [h1, ↓reduceIte, Bool.true_and, dagForceWordEq, ih]
    · simp only [h1, Bool.false_eq_true, ↓reduceIte, Bool.false_and, ih]

def dagBoundCloses (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) : Bool :=
  let (mask, stock, lower, goal) := bound
  let (fuel, ws, history) := state
  (target &&& mask) == goal && goal != 0 && goal != mask &&
    dagForceWord (fuel - fastFlatCount mask ws) (fun remaining =>
      if Nat.blt remaining lower then
        fastRecipeStartCPS mask stock ws [] (fun start =>
          if Nat.blt (start.length + remaining) lower then
            fastRecipeClosureCPS mask stock history start (fun needed =>
              if Nat.blt (needed.length + remaining) lower then
                dagForceList (fastReplayRecipes mask needed history.reverse stock) (fun replay =>
                  Nat.blt (replay.length + remaining) lower &&
                    dagForceList (replay ++ stock) (fun fullBank =>
                      ws.all (fun w => dagForceWord (w &&& mask) (fun v => availableB mask fullBank v))))
              else false)
          else false)
      else false)

theorem dagBoundClosesEq (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) :
    dagBoundCloses target state bound = boundCloses target state bound := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨mask, stock, lower, goal⟩ := bound
  have hblt : ∀ a b : Nat, Nat.blt a b = decide (a < b) := by
    intro a b
    by_cases h : a < b
    · simp [Nat.blt_eq.mpr h, h]
    · have hf : Nat.blt a b = false := Bool.eq_false_iff.mpr (fun ht => h (Nat.blt_eq.mp ht))
      simp [hf, h]
  simp [dagBoundCloses, boundCloses, dagForceListEq, dagForceWordEq,
    fastFlatCountEq, fastRecipeStartCPS_eq, fastRecipeClosureCPS_eq, fastReplayRecipesEq, hblt]

def dagKnownCloses (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  List.rec false (fun bound _ later => dagBoundCloses target state bound || later) bounds

theorem dagKnownClosesEq (target : Nat) (bounds : List (Nat × List Nat × Nat × Nat)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) :
    dagKnownCloses target bounds state = knownCloses target bounds state := by
  induction bounds with
  | nil => rfl
  | cons bound bounds ih =>
    change (dagBoundCloses target state bound || dagKnownCloses target bounds state) =
      (boundCloses target state bound || knownCloses target bounds state)
    rw [dagBoundClosesEq, ih]


def childStateFast (mask token : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) :
    Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, history) := state
  dagForceWord (token % 4) (fun keep =>
    dagForceWord ((token / 4) % 3) (fun op =>
      dagForceWord (token / (4 * 3 * 16)) (fun a =>
        dagForceWord ((token / (4 * 3)) % 16) (fun b =>
          if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
          else
            dagForceWord (ws.getD a 0) (fun x =>
              dagForceWord (ws.getD b 0) (fun y =>
                dagForceWord (if op == 0 then x &&& y else if op == 1 then x ||| y else mask ^^^ x) (fun w =>
                  if w == 0 || w == mask || ws.contains w then none
                  else
                    let rest := if keep.testBit 0 then ws else ws.erase x
                    let rest := if op == 2 || keep.testBit 1 then rest else rest.erase y
                    dagForceWord (fuel - 1) (fun fuel' =>
                      some (fuel', insertWord w rest, (w, x, y) :: history)))))))))

def dagTrace (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ previous j =>
      let (parent, token) := forest j
      dagForceWord parent (fun parent =>
        dagForceWord token (fun token =>
          if Nat.beq parent 0 then
            if Nat.blt token (2 ^ stock.length) then some (rootState stock fuel token) else none
          else (previous (parent - 1)).bind (childStateFast mask token)))) (fuel + 1)) i

def dagRefP (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (lookup : Nat → Option Nat) (token : Nat)
    (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  match lookup token with
  | none => false
  | some destination =>
    dagForceWord destination (fun destination =>
      Nat.blt destination count &&
        match states destination with
        | none => false
        | some saved =>
          saved.1 == state.1 && saved.2.1 == state.2.1)

def dagRef (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Option (Nat → Option Nat)) (parent : Nat) :
    Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool :=
  match links parent with
  | none => fun _ _ => false
  | some lookup => dagRefP count states lookup

def dagPartition (directed : Bool) (ws : List Nat) : Nat → Nat → Bool :=
  List.rec
    (fun p n => Nat.beq p 0 || Nat.beq n 0)
    (fun w _ rest p n =>
      Nat.beq p 0 || Nat.beq n 0 ||
      dagForceWord (p &&& w) (fun up =>
        dagForceWord (n &&& w) (fun down =>
          rest up down &&
            dagForceWord (p ^^^ up) (fun offP =>
              dagForceWord (if directed then n else n ^^^ down) (rest offP))))) ws

theorem dagOffBits {v w : Nat} {i : Nat} (bit : (v ^^^ (v &&& w)).testBit i = true) :
    v.testBit i = true ∧ w.testBit i = false := by
  rw [Nat.testBit_xor, Nat.testBit_and] at bit
  cases hv : v.testBit i <;> cases hw : w.testBit i <;> simp [hv, hw] at bit ⊢

theorem dagPartitionSound {directed : Bool} {ws : List Nat} {positive negative : Nat}
    (fail : dagPartition directed ws positive negative = false) :
    ∃ p n, positive.testBit p = true ∧ negative.testBit n = true ∧
      ∀ w ∈ ws, if directed then w.testBit p = true → w.testBit n = true
                  else w.testBit p = w.testBit n := by
  have nonempty {w : Nat} (hn : w ≠ 0) : ∃ j, w.testBit j = true := by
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

theorem dagPartitionLive {mask goal : Nat} {ws : List Nat} {k t : Nat} {directed : Bool}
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


def dagForceCache (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => (List (Nat × Nat) → Bool) → Bool) (fun k => k [])
    (fun tag _ next k =>
      dagForceWord tag.1 (fun up => dagForceWord tag.2 (fun down =>
        next (fun tail => k ((up,down)::tail))))) tags) use

theorem dagForceCacheEq (tags : List (Nat × Nat)) (use : List (Nat × Nat) → Bool) :
    dagForceCache tags use = use tags := by
  induction tags generalizing use with
  | nil => rfl
  | cons tag rest ih =>
    obtain ⟨a,b⟩ := tag
    change dagForceWord a (fun up => dagForceWord b (fun down =>
      dagForceCache rest (fun tail => use ((up,down)::tail)))) = _
    simp only [dagForceWordEq, ih]

def dagSignalContrast (directed : Bool) (full : Nat) (tag : (Nat × Nat)) : Nat :=
  if directed then tag.1 &&& (tag.2 ^^^ full) else tag.1 ^^^ tag.2

def dagCountStep (acc : (Nat × Nat × Nat)) (column : Nat) : (Nat × Nat × Nat) :=
  (acc.1 ||| column, acc.2.1 ||| (acc.1 &&& column), acc.2.2 ||| (acc.2.1 &&& column))

def dagCountSigns (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : Bool :=
  (List.rec (motive := fun _ => ((Nat × Nat × Nat) → Bool) → Bool) (fun k => k (0,0,0))
    (fun tag _ more k =>
      dagForceWord (dagSignalContrast directed full tag) (fun column =>
        more (fun acc =>
          dagForceWord (acc.1 ||| column) (fun once =>
            dagForceWord (acc.2.1 ||| (acc.1 &&& column)) (fun twice =>
              dagForceWord (acc.2.2 ||| (acc.2.1 &&& column)) (fun thrice => k (once,twice,thrice)))))))
    tags) use

theorem dagCountSignsEq (directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : dagCountSigns directed full tags use =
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

def dagHighest (value : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ offset => offset)
    (fun i next w offset =>
      let shift := 1 <<< i
      dagForceWord (w >>> shift) (fun upper =>
        if Nat.beq upper 0 then next w offset else next upper (offset+shift))) 8) value 0

def dagSampleMiss (sample : (Nat × Nat)) (full : Nat) (normal tight : (Nat × Nat × Nat))
    (x y out : (Nat × Nat)) (directed : Bool) (op keep : Nat) : List Nat :=
  let counts := if directed then tight else normal
  dagForceWord (if keep.testBit 0 then 0 else dagSignalContrast directed full x) (fun dx =>
    dagForceWord (if Nat.beq op 2 || keep.testBit 1 then 0 else dagSignalContrast directed full y) (fun dy =>
      dagForceWord (dagSignalContrast directed full out) (fun dout =>
        let rest := counts.2.2 ||| (counts.2.1 ^^^ (counts.2.1 &&& dx &&& dy)) |||
          (counts.1 ^^^ (counts.1 &&& (dx ||| dy)))
        dagForceWord ((rest ||| dout) ^^^ full) (fun missing =>
          if Nat.beq missing 0 then [] else [unpack sample.1 10 (dagHighest missing)]))))

def dagPairReject (mask goal : Nat) (directed : Bool) (ws : List Nat) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    let p := code &&& 31
    let n := code >>> 5
    goal.testBit p && mask.testBit n && !goal.testBit n &&
      ws.all (fun w => if directed then !(w.testBit p) || w.testBit n
                       else w.testBit p == w.testBit n)

theorem dagPairsOpen {mask goal : Nat} {ws : List Nat} {pairs : List Nat} {k t : Nat} {directed : Bool}
    (masked : Masked mask goal) (live : LiveWord mask goal k t ws.toFinset)
    (noNot : directed = true → t = 0) : dagPairReject mask goal directed ws pairs = false := by
  apply Bool.eq_false_iff.mpr
  intro close
  obtain ⟨code,_,check⟩ := List.any_eq_true.mp close
  simp only [Bool.and_eq_true, Bool.not_eq_true, List.all_eq_true] at check
  obtain ⟨⟨⟨hp, mn⟩, hn⟩, bank⟩ := check
  have neg : goal.testBit (code >>> 5) = false := by simpa using hn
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


-- Fast forced PackedRect operations (avoid call-by-name exponential blowup in kernel)
def dagOrS (x s : ℕ) : ℕ := dagForceWord x (fun v => Nat.lor v (Nat.shiftRight v s))
def dagOrSL (x s : ℕ) : ℕ := dagForceWord x (fun v => Nat.lor v (Nat.shiftLeft v s))

theorem dagOrS_eq (x s : ℕ) : dagOrS x s = PackedRect.orS x s := by
  simp [dagOrS, dagForceWordEq, PackedRect.orS]

theorem dagOrSL_eq (x s : ℕ) : dagOrSL x s = PackedRect.orSL x s := by
  simp [dagOrSL, dagForceWordEq, PackedRect.orSL]

def dagRowsOf (p : ℕ) : ℕ :=
  Nat.land (dagOrS (dagOrS (dagOrS (dagOrS p 6) 3) 1) 1) PackedRect.rowM

def dagColsOf (p : ℕ) : ℕ :=
  Nat.land (dagOrS (dagOrS (dagOrS (dagOrS p 96) 48) 24) 12) 4095

def dagHullC (p : ℕ) : ℕ :=
  dagForceWord p (fun p =>
    Nat.land (dagOrSL (dagOrSL (dagOrSL (dagOrSL (dagRowsOf p) 6) 3) 1) 1)
      (dagOrSL (dagOrSL (dagOrSL (dagOrSL (dagColsOf p) 96) 48) 24) 12))

def dagHull (p : ℕ) : ℕ := dagHullC (Nat.land p PackedRect.full)

def dagPriv (t a : ℕ) : ℕ := dagHull (Nat.land a (Nat.xor t PackedRect.full))

def dagTw : List ℕ → ℕ → ℕ → ℕ
  | [], _, t => t
  | a :: l, o, t =>
    dagForceWord (Nat.lor o a) (fun o' =>
      dagForceWord (Nat.lor t (Nat.land o a)) (fun t' => dagTw l o' t'))

def dagHullsOK (t : ℕ) : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: l, acc =>
    dagForceWord (dagPriv t a) (fun p =>
      Nat.beq (Nat.land p a) p &&
        (Nat.beq (Nat.land acc p) 0 &&
          dagForceWord (Nat.lor acc p) (fun acc' => dagHullsOK t l acc')))

def dagRectW (x : ℕ) : ℕ :=
  dagForceWord x (fun x =>
    dagForceWord (Nat.xor (Nat.shiftRight x 12) 4095) (fun J =>
      PackedRect.rect x J 12))

def dagAvOK1 (as : List ℕ) : Bool :=
  dagForceWord (dagTw as 0 0) (fun t => dagHullsOK t as 0)

def dagRectOK1 (l : List ℕ) : Bool :=
  dagForceWords (l.map dagRectW) dagAvOK1

theorem dagHull_eq (p : ℕ) : dagHull p = PackedRect.hull p := by
  simp [dagHull, dagHullC, dagRowsOf, dagColsOf, dagOrS_eq, dagOrSL_eq,
    dagForceWordEq, PackedRect.hull, PackedRect.hullC, PackedRect.rowsOf, PackedRect.colsOf]

theorem dagPriv_eq (t a : ℕ) : dagPriv t a = PackedRect.priv t a := by
  simp [dagPriv, dagHull_eq, PackedRect.priv]

theorem dagTw_eq (as : List ℕ) (o t : ℕ) : dagTw as o t = PackedRect.tw as o t := by
  induction as generalizing o t with
  | nil => rfl
  | cons a l ih => simp [dagTw, dagForceWordEq, PackedRect.tw, ih]

theorem dagHullsOK_eq (t : ℕ) (as : List ℕ) (acc : ℕ) :
    dagHullsOK t as acc = PackedRect.hullsOK t as acc := by
  induction as generalizing acc with
  | nil => rfl
  | cons a l ih => simp [dagHullsOK, dagForceWordEq, dagPriv_eq, PackedRect.hullsOK, ih]

theorem dagAvOK1_eq (as : List ℕ) : dagAvOK1 as = PackedRect.avOK1 as := by
  simp [dagAvOK1, dagForceWordEq, dagTw_eq, dagHullsOK_eq, PackedRect.avOK1]

theorem dagRectW_eq (x : ℕ) : dagRectW x = PackedRect.rectW x := by
  simp [dagRectW, dagForceWordEq, PackedRect.rectW]

theorem dagRectOK1_eq (l : List ℕ) : dagRectOK1 l = PackedRect.rectOK1 l := by
  have hm : l.map dagRectW = l.map PackedRect.rectW := by
    apply List.map_congr_left; intro x _; exact dagRectW_eq x
  simp [dagRectOK1, dagForceWordsEq, dagAvOK1_eq, hm, PackedRect.rectOK1]

-- 1-NOT De Morgan tree pruner for near-tight states (ws.length == fuel)
theorem masked_not_and {mask a b : Nat} (ha : Masked mask a) (hb : Masked mask b) :
    mask ^^^ (a &&& b) = (mask ^^^ a) ||| (mask ^^^ b) := by
  apply Nat.eq_of_testBit_eq; intro i
  have hma := congrArg (fun n => n.testBit i) ha
  have hmb := congrArg (fun n => n.testBit i) hb
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] at hma hmb ⊢
  cases hm : mask.testBit i <;> cases h1 : a.testBit i <;> cases h2 : b.testBit i <;> simp_all

theorem masked_not_or {mask a b : Nat} (ha : Masked mask a) (hb : Masked mask b) :
    mask ^^^ (a ||| b) = (mask ^^^ a) &&& (mask ^^^ b) := by
  apply Nat.eq_of_testBit_eq; intro i
  have hma := congrArg (fun n => n.testBit i) ha
  have hmb := congrArg (fun n => n.testBit i) hb
  simp only [Nat.testBit_and, Nat.testBit_or, Nat.testBit_xor] at hma hmb ⊢
  cases hm : mask.testBit i <;> cases h1 : a.testBit i <;> cases h2 : b.testBit i <;> simp_all

theorem masked_binWord {mask a b : Nat} (d : Bool) (ha : Masked mask a) (hb : Masked mask b) :
    Masked mask (binWord d a b) := by
  apply Nat.eq_of_testBit_eq; intro i
  have hma := congrArg (fun n => n.testBit i) ha
  have hmb := congrArg (fun n => n.testBit i) hb
  cases d <;> simp only [binWord, Nat.testBit_and, Nat.testBit_or] at hma hmb ⊢ <;>
    cases hm : mask.testBit i <;> cases h1 : a.testBit i <;> cases h2 : b.testBit i <;> simp_all

theorem chartRectanglesSigned {mask goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })}
    {ws : List Nat} {A : Finset Nat}
    (ok : ChartOK mask goal chart) (nd : ws.Nodup)
    (f : Nat → Nat → Nat)
    (good : ∀ e i, goal.testBit e = true → goal.testBit i = false →
      f e i ∈ ws.toFinset ∧
      (if f e i ∈ A then mask ^^^ f e i else f e i).testBit e = true ∧
      (if f e i ∈ A then mask ^^^ f e i else f e i).testBit i = false)
    (rectangle : ∀ e i e' i', goal.testBit e = true → goal.testBit e' = true →
      goal.testBit i = false → goal.testBit i' = false → f e i = f e' i' → f e i' = f e i) :
    PackedRect.avOK1 (ws.map (fun w => PackedRect.rectW (chartWord chart (if w ∈ A then mask ^^^ w else w)))) = true := by
  let label := fun p n => f (chartRow chart p) (chartRow chart (12+n))
  let part := fun w => ((fun q : Nat => q < 144 ∧ label (q/12) (q % 12) = w),
    PackedRect.rectW (chartWord chart (if w ∈ A then mask ^^^ w else w)))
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
      change f (chartRow chart (q / 12)) (chartRow chart (12 + q % 12)) = w at same
      simp only [same] at h
      have bit := PackedRect.rectW_tb (chartWord chart (if w ∈ A then mask ^^^ w else w)) (q/12) (q % 12) hp hn
        ((chartWordBit chart _ (by omega)).trans h.1)
        ((chartWordBit chart _ (by omega)).trans h.2)
      rwa [Nat.div_add_mod] at bit
  have hw := PackedRect.avOK1_sound partition
  simpa only [List.map_map, Function.comp_def, part] using hw

theorem oneNotDecomp {mask goal : Nat} (goalMask : Masked mask goal) :
    ∀ {k : Nat} {S : Finset Nat},
      (∀ w ∈ S, Masked mask w) →
      LiveWord mask goal k 1 S →
      S.card = k →
      ∃ (A : Finset Nat) (u : Nat) (f : Nat → Nat → Nat),
        A ⊆ S ∧
        (∀ p n, goal.testBit p = true → goal.testBit n = false → mask.testBit n = true →
          (∀ w ∈ S, w.testBit p = true → w.testBit n = true) →
          u.testBit p = false ∧ u.testBit n = true) ∧
        (∀ p n, u.testBit p = false → u.testBit n = true →
          ∃ w ∈ A, w.testBit p = false ∧ w.testBit n = true) ∧
        (∀ e i, goal.testBit e = true → goal.testBit i = false →
          f e i ∈ S ∧
          (if f e i ∈ A then mask ^^^ f e i else f e i).testBit e = true ∧
          (if f e i ∈ A then mask ^^^ f e i else f e i).testBit i = false) ∧
        (∀ e i e' i', goal.testBit e = true → goal.testBit e' = true →
          goal.testBit i = false → goal.testBit i' = false →
          f e i = f e' i' → f e i' = f e i) := by
  intro k
  induction k with
  | zero =>
    intro S _ live _
    exact absurd live.1 (by decide)
  | succ k ih =>
    intro S allM live tight
    rcases live with ⟨u0, U, a, hu, rfl, pa, fresh, tail⟩ | ⟨U, a, b, op, rfl, pa, pb, ab, fresh, tail⟩
    · have hu0 : u0 = 0 := by omega
      subst hu0
      have tailSize := (liveWordSize tail).2
      change (insert (mask ^^^ a) U).card + 0 ≤ k + 1 at tailSize
      have wU : mask ^^^ a ∉ U := fun h => fresh (Finset.mem_insert_of_mem h)
      rw [Finset.card_insert_of_notMem wU] at tailSize
      have aU : a ∉ U := by
        intro h; rw [Finset.insert_eq_of_mem h] at tight; omega
      have tailCard : (insert (mask ^^^ a) U).card = k + 1 := by
        rw [Finset.card_insert_of_notMem wU]
        rw [Finset.card_insert_of_notMem aU] at tight
        omega
      obtain ⟨f0, hf0, hr0⟩ := kwFromLive tail tailCard
      refine ⟨{a}, a, fun e i => if f0 e i = mask ^^^ a then a else f0 e i, ?_, ?_, ?_, ?_, ?_⟩
      · intro x hx; rw [Finset.mem_singleton.mp hx]; exact Finset.mem_insert_self ..
      · intro p n hp hn mn allS
        obtain ⟨z, hz, zp, zn⟩ := liveDirected tail hp hn
        rcases Finset.mem_insert.mp hz with rfl | hU
        · have mp := positiveInMask goalMask hp
          rw [Nat.testBit_xor, mp] at zp
          rw [Nat.testBit_xor, mn] at zn
          constructor
          · cases h : a.testBit p <;> simp [h] at zp ⊢
          · cases h : a.testBit n <;> simp [h] at zn ⊢
        · have := allS z (Finset.mem_insert_of_mem hU) zp
          rw [this] at zn; exact Bool.noConfusion zn
      · intro p n hp hn
        exact ⟨a, Finset.mem_singleton_self a, hp, hn⟩
      · intro e i he hi
        obtain ⟨hm, he1, hi0⟩ := hf0 e i he hi
        dsimp only
        by_cases hfa : f0 e i = mask ^^^ a
        · simp only [hfa, ↓reduceIte, Finset.mem_singleton]
          exact ⟨Finset.mem_insert_self .., hfa ▸ he1, hfa ▸ hi0⟩
        · have hmU : f0 e i ∈ U := (Finset.mem_insert.mp hm).resolve_left hfa
          have hneA : f0 e i ≠ a := fun eq => aU (eq ▸ hmU)
          simp only [hfa, ↓reduceIte, Finset.mem_singleton, hneA]
          exact ⟨Finset.mem_insert_of_mem hmU, he1, hi0⟩
      · intro e i e' i' he he' hi hi' heq
        dsimp only at heq ⊢
        have hm1 := (hf0 e i he hi).1
        have hm2 := (hf0 e' i' he' hi').1
        have hsame : f0 e i = f0 e' i' := by
          by_cases h1 : f0 e i = mask ^^^ a <;> by_cases h2 : f0 e' i' = mask ^^^ a
          · exact h1.trans h2.symm
          · simp only [h1, h2, ↓reduceIte] at heq
            exact absurd (heq ▸ (Finset.mem_insert.mp hm2).resolve_left h2) aU
          · simp only [h1, h2, ↓reduceIte] at heq
            exact absurd (heq.symm ▸ (Finset.mem_insert.mp hm1).resolve_left h1) aU
          · simpa only [h1, h2, ↓reduceIte] using heq
        have h3 := hr0 e i e' i' he he' hi hi' hsame
        rw [h3]
    · let w := binWord op a b
      have wU : w ∉ U := fun h => fresh (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
      have wA : w ≠ a := fun eq => fresh (Finset.mem_insert.mpr (Or.inl eq))
      have wB : w ≠ b := fun eq => fresh (Finset.mem_insert_of_mem (Finset.mem_insert.mpr (Or.inl eq)))
      have tailSize := (liveWordSize tail).2
      change (insert w U).card + 1 ≤ k + 1 at tailSize
      rw [Finset.card_insert_of_notMem wU] at tailSize
      have aU : a ∉ U := by
        intro h; rw [Finset.insert_eq_of_mem (Finset.mem_insert_of_mem h)] at tight
        have := Finset.card_insert_le b U; omega
      have bU : b ∉ U := by
        intro h; rw [Finset.insert_eq_of_mem h] at tight
        have := Finset.card_insert_le a U; omega
      have tailCard : (insert w U).card = k := by
        rw [Finset.card_insert_of_notMem wU]
        rw [Finset.card_insert_of_notMem (by simp [ab, aU]), Finset.card_insert_of_notMem bU] at tight
        omega
      have haM : Masked mask a := allM a (Finset.mem_insert_self ..)
      have hbM : Masked mask b := allM b (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
      have tailM : ∀ z ∈ insert w U, Masked mask z := by
        intro z hz
        rcases Finset.mem_insert.mp hz with rfl | hU
        · exact masked_binWord op haM hbM
        · exact allM z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU))
      obtain ⟨A', u, f', hAsub, hu1, hu2, hf', hr'⟩ := ih tailM tail tailCard
      have haS : a ∈ insert a (insert b U) := Finset.mem_insert_self ..
      have hbS : b ∈ insert a (insert b U) := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
      have haNotT : a ∉ insert w U := by simp [wA.symm, aU]
      have hbNotT : b ∉ insert w U := by simp [wB.symm, bU]
      have hOther : ∀ x ∈ insert w U, x ≠ w → x ∈ insert a (insert b U) := fun x hx hn =>
        Finset.mem_insert_of_mem (Finset.mem_insert_of_mem ((Finset.mem_insert.mp hx).resolve_left hn))
      have hMonoStep : ∀ p n, (∀ z ∈ insert a (insert b U), z.testBit p = true → z.testBit n = true) →
          ∀ z ∈ insert w U, z.testBit p = true → z.testBit n = true := by
        intro p n allS z hz zp
        rcases Finset.mem_insert.mp hz with rfl | hU
        · have ha' := allS a haS
          have hb' := allS b hbS
          cases op
          · simp only [w, binWord, Bool.false_eq_true, ↓reduceIte, Nat.testBit_and, Bool.and_eq_true] at zp ⊢
            exact ⟨ha' zp.1, hb' zp.2⟩
          · simp only [w, binWord, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true] at zp ⊢
            exact zp.imp ha' hb'
        · exact allS z (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hU)) zp
      by_cases hwA : w ∈ A'
      · -- Binary gate is INSIDE the NOT -> De Morgan flips AND <-> OR and puts a, b in A
        let A := insert a (insert b (A'.erase w))
        have hAsubS : A ⊆ insert a (insert b U) := by
          intro x hx
          rcases Finset.mem_insert.mp hx with rfl | hx
          · exact haS
          · rcases Finset.mem_insert.mp hx with rfl | hx
            · exact hbS
            · have hm := Finset.mem_erase.mp hx
              exact hOther x (hAsub hm.2) hm.1
        have hSignEq : ∀ x ∈ insert w U, x ≠ w → (x ∈ A ↔ x ∈ A') := by
          intro x hx hxw
          have hxa : x ≠ a := fun eq => haNotT (eq ▸ hx)
          have hxb : x ≠ b := fun eq => hbNotT (eq ▸ hx)
          simp [A, hxa, hxb, hxw]
        have haA : a ∈ A := Finset.mem_insert_self ..
        have hbA : b ∈ A := Finset.mem_insert_of_mem (Finset.mem_insert_self ..)
        let c : Nat → Nat → Bool :=
          if op then (fun _ i => !((mask ^^^ a).testBit i)) else (fun e _ => (mask ^^^ a).testBit e)
        let g : Nat → Nat → Nat := fun e i => if f' e i = w then (cond (c e i) a b) else f' e i
        refine ⟨A, u, g, hAsubS, ?_, ?_, ?_, ?_⟩
        · intro p n hp hn mn allS
          exact hu1 p n hp hn mn (hMonoStep p n allS)
        · intro p n hp hn
          obtain ⟨z, hzA, zp, zn⟩ := hu2 p n hp hn
          by_cases hzw : z = w
          · subst hzw
            cases op
            · simp only [w, binWord, Bool.false_eq_true, ↓reduceIte, Nat.testBit_and, Bool.and_eq_true, Bool.and_eq_false_iff] at zp zn
              rcases zp with h1 | h1
              · exact ⟨a, haA, h1, zn.1⟩
              · exact ⟨b, hbA, h1, zn.2⟩
            · simp only [w, binWord, ↓reduceIte, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_false_iff] at zp zn
              rcases zn with h2 | h2
              · exact ⟨a, haA, zp.1, h2⟩
              · exact ⟨b, hbA, zp.2, h2⟩
          · exact ⟨z, Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hzw, hzA⟩)), zp, zn⟩
        · intro e i he hi
          obtain ⟨hm, he1, hi0⟩ := hf' e i he hi
          by_cases hfw : f' e i = w
          · rw [hfw, if_pos hwA] at he1 hi0
            cases op
            · have hdm : mask ^^^ w = (mask ^^^ a) ||| (mask ^^^ b) := masked_not_and haM hbM
              rw [hdm] at he1 hi0
              by_cases hc : c e i = true
              · have hge : g e i = a := by simp [g, hfw, hc]
                rw [hge, if_pos haA]
                exact ⟨haS, or_cu _ _ e i he1 hi0 (by simpa [c] using hc)⟩
              · have hcf : c e i = false := Bool.eq_false_iff.mpr hc
                have hge : g e i = b := by simp [g, hfw, hcf]
                rw [hge, if_pos hbA]
                exact ⟨hbS, or_cv _ _ e i he1 hi0 (by simpa [c] using hcf)⟩
            · have hdm : mask ^^^ w = (mask ^^^ a) &&& (mask ^^^ b) := masked_not_or haM hbM
              rw [hdm] at he1 hi0
              by_cases hc : c e i = true
              · have hge : g e i = a := by simp [g, hfw, hc]
                rw [hge, if_pos haA]
                exact ⟨haS, and_cu _ _ e i he1 hi0 (by simpa [c] using hc)⟩
              · have hcf : c e i = false := Bool.eq_false_iff.mpr hc
                have hge : g e i = b := by simp [g, hfw, hcf]
                rw [hge, if_pos hbA]
                exact ⟨hbS, and_cv _ _ e i he1 hi0 (by simpa [c] using hcf)⟩
          · have hge : g e i = f' e i := by simp [g, hfw]
            rw [hge]
            have hse := hSignEq (f' e i) hm hfw
            refine ⟨hOther _ hm hfw, ?_, ?_⟩
            · by_cases hx : f' e i ∈ A' <;> simp [hse, hx] at he1 ⊢ <;> exact he1
            · by_cases hx : f' e i ∈ A' <;> simp [hse, hx] at hi0 ⊢ <;> exact hi0
        · intro e i e' i' he he' hi hi' heq
          have hc_rect : ∀ a1 b1 a2 b2, c a1 b1 = c a2 b2 → c a1 b2 = c a1 b1 := by
            cases op <;> intro a1 b1 a2 b2 h <;> simp [c] at h ⊢ <;> try exact h.symm
          have h1m := (hf' e i he hi).1
          have h2m := (hf' e' i' he' hi').1
          by_cases h1 : f' e i = w
          · by_cases h2 : f' e' i' = w
            · have h3 : f' e i' = w := (hr' e i e' i' he he' hi hi' (h1.trans h2.symm)).trans h1
              have hcc : c e i = c e' i' := by
                simp only [g, h1, h2, ↓reduceIte] at heq
                cases hc1 : c e i <;> cases hc2 : c e' i' <;> simp [hc1, hc2] at heq ⊢
                · exact absurd heq.symm ab
                · exact absurd heq ab
              simp only [g, h3, h1, ↓reduceIte, hc_rect _ _ _ _ hcc]
            · exfalso
              simp only [g, h1, h2, ↓reduceIte] at heq
              cases hc1 : c e i <;> simp [hc1] at heq
              · exact hbNotT (heq ▸ h2m)
              · exact haNotT (heq ▸ h2m)
          · by_cases h2 : f' e' i' = w
            · exfalso
              simp only [g, h1, h2, ↓reduceIte] at heq
              cases hc2 : c e' i' <;> simp [hc2] at heq
              · exact hbNotT (heq.symm ▸ h1m)
              · exact haNotT (heq.symm ▸ h1m)
            · simp only [g, h1, h2, ↓reduceIte] at heq
              have h3 := hr' e i e' i' he he' hi hi' heq
              have h3n : f' e i' ≠ w := by rw [h3]; exact h1
              simp only [g, h1, h3n, ↓reduceIte, h3]
      · -- Binary gate is OUTSIDE the NOT -> A = A', split w into a, b positively
        have hAsubS : A' ⊆ insert a (insert b U) := fun x hx =>
          hOther x (hAsub hx) (fun eq => hwA (eq ▸ hx))
        have haNotA : a ∉ A' := fun h => haNotT (hAsub h)
        have hbNotA : b ∉ A' := fun h => hbNotT (hAsub h)
        let c : Nat → Nat → Bool :=
          if op then (fun e _ => a.testBit e) else (fun _ i => !(a.testBit i))
        let g : Nat → Nat → Nat := fun e i => if f' e i = w then (cond (c e i) a b) else f' e i
        refine ⟨A', u, g, hAsubS, ?_, hu2, ?_, ?_⟩
        · intro p n hp hn mn allS
          exact hu1 p n hp hn mn (hMonoStep p n allS)
        · intro e i he hi
          obtain ⟨hm, he1, hi0⟩ := hf' e i he hi
          by_cases hfw : f' e i = w
          · rw [hfw, if_neg hwA] at he1 hi0
            cases op
            · by_cases hc : c e i = true
              · have hge : g e i = a := by simp [g, hfw, hc]
                rw [hge, if_neg haNotA]
                exact ⟨haS, and_cu a b e i he1 hi0 (by simpa [c] using hc)⟩
              · have hcf : c e i = false := Bool.eq_false_iff.mpr hc
                have hge : g e i = b := by simp [g, hfw, hcf]
                rw [hge, if_neg hbNotA]
                exact ⟨hbS, and_cv a b e i he1 hi0 (by simpa [c] using hcf)⟩
            · by_cases hc : c e i = true
              · have hge : g e i = a := by simp [g, hfw, hc]
                rw [hge, if_neg haNotA]
                exact ⟨haS, or_cu a b e i he1 hi0 (by simpa [c] using hc)⟩
              · have hcf : c e i = false := Bool.eq_false_iff.mpr hc
                have hge : g e i = b := by simp [g, hfw, hcf]
                rw [hge, if_neg hbNotA]
                exact ⟨hbS, or_cv a b e i he1 hi0 (by simpa [c] using hcf)⟩
          · have hge : g e i = f' e i := by simp [g, hfw]
            rw [hge]
            exact ⟨hOther _ hm hfw, he1, hi0⟩
        · intro e i e' i' he he' hi hi' heq
          have hc_rect : ∀ a1 b1 a2 b2, c a1 b1 = c a2 b2 → c a1 b2 = c a1 b1 := by
            cases op <;> intro a1 b1 a2 b2 h <;> simp [c] at h ⊢ <;> try exact h.symm
          have h1m := (hf' e i he hi).1
          have h2m := (hf' e' i' he' hi').1
          by_cases h1 : f' e i = w
          · by_cases h2 : f' e' i' = w
            · have h3 : f' e i' = w := (hr' e i e' i' he he' hi hi' (h1.trans h2.symm)).trans h1
              have hcc : c e i = c e' i' := by
                simp only [g, h1, h2, ↓reduceIte] at heq
                cases hc1 : c e i <;> cases hc2 : c e' i' <;> simp [hc1, hc2] at heq ⊢
                · exact absurd heq.symm ab
                · exact absurd heq ab
              simp only [g, h3, h1, ↓reduceIte, hc_rect _ _ _ _ hcc]
            · exfalso
              simp only [g, h1, h2, ↓reduceIte] at heq
              cases hc1 : c e i <;> simp [hc1] at heq
              · exact hbNotT (heq ▸ h2m)
              · exact haNotT (heq ▸ h2m)
          · by_cases h2 : f' e' i' = w
            · exfalso
              simp only [g, h1, h2, ↓reduceIte] at heq
              cases hc2 : c e' i' <;> simp [hc2] at heq
              · exact hbNotT (heq.symm ▸ h1m)
              · exact haNotT (heq.symm ▸ h1m)
            · simp only [g, h1, h2, ↓reduceIte] at heq
              have h3 := hr' e i e' i' he he' hi hi' heq
              have h3n : f' e i' ≠ w := by rw [h3]; exact h1
              simp only [g, h1, h3n, ↓reduceIte, h3]

def dagOneNotPrep (mask : Nat) (c : { rows : List Nat // rows.length = 24 }) :
    List Nat → List (Nat × Nat × Nat × Nat)
  | [] => []
  | w :: ws =>
    let rest := dagOneNotPrep mask c ws
    let rAll := match rest with | [] => 0 | (_, _, a, _) :: _ => a
    let rNeg := match rest with | [] => 0 | (_, _, _, n) :: _ => n
    dagForceWord (dagRectW (chartWord c w)) (fun pk =>
      dagForceWord (dagRectW (chartWord c (mask ^^^ w))) (fun nk =>
        dagForceWord (Nat.lor rAll (Nat.lor pk nk)) (fun a' =>
          dagForceWord (Nat.lor rNeg nk) (fun n' =>
            (pk, nk, a', n') :: rest))))

def dagOneNotCovP : List (Nat × Nat × Nat × Nat) → Nat → (Nat → Bool) → Bool
  | [], acc, k => k acc
  | (pk, _, _, _) :: rest, acc, k =>
    dagForceWord (Nat.lor acc pk) (fun acc' => dagOneNotCovP rest acc' k)

def dagOneNotBnb (H : Nat) : List (Nat × Nat × Nat × Nat) → Nat → Nat → List Nat → Bool
  | [], covAll, covNeg, acc =>
    Nat.beq (Nat.land covAll PackedRect.full) PackedRect.full &&
      Nat.beq (Nat.land covNeg H) H &&
      dagAvOK1 acc
  | (pk, nk, remAll, remNeg) :: rest, covAll, covNeg, acc =>
    Nat.beq (Nat.land (Nat.lor covAll remAll) PackedRect.full) PackedRect.full &&
      Nat.beq (Nat.land (Nat.lor covNeg remNeg) H) H &&
      (dagForceWord (Nat.lor covAll pk) (fun ca => dagOneNotBnb H rest ca covNeg (pk :: acc)) ||
       dagForceWord (Nat.lor covAll nk) (fun ca =>
         dagForceWord (Nat.lor covNeg nk) (fun cn => dagOneNotBnb H rest ca cn (nk :: acc))))

def dagOneNotPrepCPS (mask : Nat) (c : { rows : List Nat // rows.length = 24 }) :
    List Nat → (List (Nat × Nat × Nat × Nat) → Bool) → Bool
  | [], k => k []
  | w :: ws, k =>
    dagOneNotPrepCPS mask c ws (fun rest =>
      let rAll := match rest with | [] => 0 | (_, _, a, _) :: _ => a
      let rNeg := match rest with | [] => 0 | (_, _, _, n) :: _ => n
      dagForceWord (dagRectW (chartWord c w)) (fun pk =>
        dagForceWord (dagRectW (chartWord c (mask ^^^ w))) (fun nk =>
          dagForceWord (Nat.lor rAll (Nat.lor pk nk)) (fun a' =>
            dagForceWord (Nat.lor rNeg nk) (fun n' =>
              k ((pk, nk, a', n') :: rest))))))

theorem dagOneNotPrepCPS_eq (mask : Nat) (c : { rows : List Nat // rows.length = 24 })
    (ws : List Nat) (k : List (Nat × Nat × Nat × Nat) → Bool) :
    dagOneNotPrepCPS mask c ws k = k (dagOneNotPrep mask c ws) := by
  induction ws generalizing k with
  | nil => rfl
  | cons w ws ih =>
    simp only [dagOneNotPrepCPS, dagOneNotPrep, ih, dagForceWordEq]

def dagOneNotOK (mask : Nat) (c : { rows : List Nat // rows.length = 24 }) (ws : List Nat) : Bool :=
  dagOneNotPrepCPS mask c ws (fun prep =>
    dagOneNotCovP prep 0 (fun covP =>
      dagForceWord (Nat.xor (Nat.land covP PackedRect.full) PackedRect.full) (fun u =>
        if Nat.beq u 0 then true
        else dagForceWord (dagHull u) (fun H => dagOneNotBnb H prep 0 0 []))))

theorem dagOneNotPrep_rem (mask : Nat) (c : { rows : List Nat // rows.length = 24 }) (ws : List Nat) :
    (∀ w ∈ ws, ∀ q,
      ((PackedRect.rectW (chartWord c w)).testBit q = true ∨
       (PackedRect.rectW (chartWord c (mask ^^^ w))).testBit q = true) →
      (match dagOneNotPrep mask c ws with | [] => 0 | (_, _, a, _) :: _ => a).testBit q = true) ∧
    (∀ w ∈ ws, ∀ q,
      (PackedRect.rectW (chartWord c (mask ^^^ w))).testBit q = true →
      (match dagOneNotPrep mask c ws with | [] => 0 | (_, _, _, n) :: _ => n).testBit q = true) := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    constructor
    · intro x hx q hq
      simp only [dagOneNotPrep, dagForceWordEq, dagRectW_eq, PackedRect.tb_lor, Bool.or_eq_true]
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr hq
      · exact Or.inl (ih.1 x hx q hq)
    · intro x hx q hq
      simp only [dagOneNotPrep, dagForceWordEq, dagRectW_eq, PackedRect.tb_lor, Bool.or_eq_true]
      rcases List.mem_cons.mp hx with rfl | hx
      · exact Or.inr hq
      · exact Or.inl (ih.2 x hx q hq)

theorem dagOneNotCovP_eq (mask : Nat) (c : { rows : List Nat // rows.length = 24 })
    (ws : List Nat) (acc : Nat) (k : Nat → Bool) :
    dagOneNotCovP (dagOneNotPrep mask c ws) acc k =
      k (ws.foldl (fun a w => Nat.lor a (PackedRect.rectW (chartWord c w))) acc) := by
  induction ws generalizing acc with
  | nil => rfl
  | cons w ws ih =>
    simp only [dagOneNotPrep, dagForceWordEq, dagRectW_eq, dagOneNotCovP, List.foldl_cons]
    exact ih _

theorem foldl_lor_tb (c : { rows : List Nat // rows.length = 24 }) (ws : List Nat) (acc q : Nat) :
    (ws.foldl (fun a w => Nat.lor a (PackedRect.rectW (chartWord c w))) acc).testBit q = true ↔
      acc.testBit q = true ∨ ∃ w ∈ ws, (PackedRect.rectW (chartWord c w)).testBit q = true := by
  induction ws generalizing acc with
  | nil => simp
  | cons w ws ih =>
    simp only [List.foldl_cons, ih, PackedRect.tb_lor, Bool.or_eq_true, List.mem_cons]
    constructor
    · rintro ((h | h) | ⟨x, hx, hq⟩)
      · exact Or.inl h
      · exact Or.inr ⟨w, Or.inl rfl, h⟩
      · exact Or.inr ⟨x, Or.inr hx, hq⟩
    · rintro (h | ⟨x, rfl | hx, hq⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr hq)
      · exact Or.inr ⟨x, hx, hq⟩

theorem dagOneNotBnb_sound (mask : Nat) (c : { rows : List Nat // rows.length = 24 })
    (A : Finset Nat) (H : Nat) :
    ∀ (ws : List Nat) (covAll covNeg : Nat) (acc : List Nat),
      (∀ q, q < 144 → covAll.testBit q = true ∨
        ∃ w ∈ ws, (PackedRect.rectW (chartWord c (if w ∈ A then mask ^^^ w else w))).testBit q = true) →
      (∀ q, H.testBit q = true → covNeg.testBit q = true ∨
        ∃ w ∈ ws, w ∈ A ∧ (PackedRect.rectW (chartWord c (mask ^^^ w))).testBit q = true) →
      dagAvOK1 (ws.reverse.map (fun w => PackedRect.rectW (chartWord c (if w ∈ A then mask ^^^ w else w))) ++ acc) = true →
      dagOneNotBnb H (dagOneNotPrep mask c ws) covAll covNeg acc = true := by
  intro ws
  induction ws with
  | nil =>
    intro covAll covNeg acc hAll hNeg hAv
    simp only [dagOneNotPrep, dagOneNotBnb, Bool.and_eq_true]
    have h1 : Nat.land covAll PackedRect.full = PackedRect.full := by
      apply Nat.eq_of_testBit_eq; intro q
      rw [PackedRect.tb_land, PackedRect.full_tb]
      by_cases hq : q < 144
      · rcases hAll q hq with hc | ⟨_, hm, _⟩
        · simp [hq, hc]
        · simp at hm
      · simp [hq]
    have h2 : Nat.land covNeg H = H := by
      apply Nat.eq_of_testBit_eq; intro q
      rw [PackedRect.tb_land]
      cases hq : H.testBit q
      · simp
      · simp only [Bool.and_true]
        rcases hNeg q hq with hc | ⟨_, hm, _⟩
        · exact hc
        · simp at hm
    simp only [List.reverse_nil, List.map_nil, List.nil_append] at hAv
    exact ⟨⟨by rw [h1]; exact Nat.beq_refl _, by rw [h2]; exact Nat.beq_refl _⟩, hAv⟩
  | cons w ws ih =>
    intro covAll covNeg acc hAll hNeg hAv
    have hrem := dagOneNotPrep_rem mask c (w :: ws)
    simp only [dagOneNotPrep, dagForceWordEq, dagRectW_eq, dagOneNotBnb, Bool.and_eq_true]
    have h1 : Nat.land (Nat.lor covAll (Nat.lor (match dagOneNotPrep mask c ws with | [] => 0 | (_, _, a, _) :: _ => a)
        (Nat.lor (PackedRect.rectW (chartWord c w)) (PackedRect.rectW (chartWord c (mask ^^^ w)))))) PackedRect.full = PackedRect.full := by
      apply Nat.eq_of_testBit_eq; intro q
      rw [PackedRect.tb_land, PackedRect.full_tb]
      by_cases hq : q < 144
      · simp only [hq, decide_true, Bool.and_true]
        rw [PackedRect.tb_lor, Bool.or_eq_true]
        rcases hAll q hq with hc | ⟨x, hx, hxq⟩
        · exact Or.inl hc
        · right
          have hr1 := hrem.1 x hx q
          simp only [dagOneNotPrep, dagForceWordEq, dagRectW_eq] at hr1
          apply hr1
          by_cases hxA : x ∈ A
          · right; simpa [hxA] using hxq
          · left; simpa [hxA] using hxq
      · simp [hq]
    have h2 : Nat.land (Nat.lor covNeg (Nat.lor (match dagOneNotPrep mask c ws with | [] => 0 | (_, _, _, n) :: _ => n)
        (PackedRect.rectW (chartWord c (mask ^^^ w))))) H = H := by
      apply Nat.eq_of_testBit_eq; intro q
      rw [PackedRect.tb_land]
      cases hq : H.testBit q
      · simp
      · simp only [Bool.and_true]
        rw [PackedRect.tb_lor, Bool.or_eq_true]
        rcases hNeg q hq with hc | ⟨x, hx, _, hxq⟩
        · exact Or.inl hc
        · right
          have hr2 := hrem.2 x hx q hxq
          simpa only [dagOneNotPrep, dagForceWordEq, dagRectW_eq] using hr2
    refine ⟨⟨by rw [h1]; exact Nat.beq_refl _, by rw [h2]; exact Nat.beq_refl _⟩, ?_⟩
    simp only [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, List.append_assoc,
      List.singleton_append] at hAv
    rw [Bool.or_eq_true]
    by_cases hwA : w ∈ A
    · right
      apply ih (Nat.lor covAll (PackedRect.rectW (chartWord c (mask ^^^ w))))
        (Nat.lor covNeg (PackedRect.rectW (chartWord c (mask ^^^ w))))
        (PackedRect.rectW (chartWord c (mask ^^^ w)) :: acc)
      · intro q hq
        rcases hAll q hq with hc | ⟨x, hx, hxq⟩
        · left; rw [PackedRect.tb_lor, hc]; rfl
        · rcases List.mem_cons.mp hx with rfl | hx
          · left; rw [PackedRect.tb_lor, if_pos hwA] at *; simp [hxq]
          · right; exact ⟨x, hx, hxq⟩
      · intro q hq
        rcases hNeg q hq with hc | ⟨x, hx, hxA, hxq⟩
        · left; rw [PackedRect.tb_lor, hc]; rfl
        · rcases List.mem_cons.mp hx with rfl | hx
          · left; rw [PackedRect.tb_lor, hxq]; simp
          · right; exact ⟨x, hx, hxA, hxq⟩
      · simpa [hwA] using hAv
    · left
      apply ih (Nat.lor covAll (PackedRect.rectW (chartWord c w)))
        covNeg (PackedRect.rectW (chartWord c w) :: acc)
      · intro q hq
        rcases hAll q hq with hc | ⟨x, hx, hxq⟩
        · left; rw [PackedRect.tb_lor, hc]; rfl
        · rcases List.mem_cons.mp hx with rfl | hx
          · left; rw [PackedRect.tb_lor, if_neg hwA] at *; simp [hxq]
          · right; exact ⟨x, hx, hxq⟩
      · intro q hq
        rcases hNeg q hq with hc | ⟨x, hx, hxA, hxq⟩
        · exact Or.inl hc
        · rcases List.mem_cons.mp hx with rfl | hx
          · exact absurd hxA hwA
          · right; exact ⟨x, hx, hxA, hxq⟩
      · simpa [hwA] using hAv

theorem nearTightOneNot {mask goal : Nat} {c : { rows : List Nat // rows.length = 24 }}
    {ws : List Nat} {fuel : Nat}
    (goalMask : Masked mask goal) (ok : ChartOK mask goal c)
    (allM : ∀ w ∈ ws, Masked mask w) (near : ws.length = fuel)
    (viable : WordViable mask goal (fuel, ws, [])) :
    dagOneNotOK mask c ws = true := by
  obtain ⟨nd, k, t, cap, live⟩ := viable
  change k ≤ fuel at cap
  have card := (liveWordSize live).2
  rw [List.toFinset_card_of_nodup nd] at card
  change ws.length + t ≤ k + 1 at card
  unfold dagOneNotOK
  rw [dagOneNotPrepCPS_eq, dagOneNotCovP_eq]
  simp only [dagForceWordEq, dagHull_eq]
  set covP := ws.foldl (fun a w => Nat.lor a (PackedRect.rectW (chartWord c w))) 0
  set u := Nat.xor (Nat.land covP PackedRect.full) PackedRect.full
  by_cases hu0 : Nat.beq u 0 = true
  · simp [hu0]
  · simp only [hu0, Bool.false_eq_true, ↓reduceIte]
    have huNe : u ≠ 0 := fun h => hu0 (by rw [h]; rfl)
    have hExU : ∃ q, u.testBit q = true := by
      by_contra! hall; apply huNe; apply Nat.eq_of_testBit_eq; intro q; simp [hall q]
    obtain ⟨q0, hq0⟩ := hExU
    have hq0Info : q0 < 144 ∧ ∀ w ∈ ws, (PackedRect.rectW (chartWord c w)).testBit q0 = false := by
      have htb : u.testBit q0 = true := hq0
      simp only [u, PackedRect.tb_xor, PackedRect.tb_land, PackedRect.full_tb] at htb
      by_cases hlt : q0 < 144
      · simp only [hlt, decide_true, Bool.and_true] at htb
        have hcf : covP.testBit q0 = false := by cases hc : covP.testBit q0 <;> simp_all
        refine ⟨hlt, fun w hw => ?_⟩
        by_contra hwt
        have hwt' : (PackedRect.rectW (chartWord c w)).testBit q0 = true := by
          cases h : (PackedRect.rectW (chartWord c w)).testBit q0 <;> simp_all
        have hct := (foldl_lor_tb c ws 0 q0).mpr (Or.inr ⟨w, hw, hwt'⟩)
        rw [hcf] at hct; exact Bool.noConfusion hct
      · simp [hlt] at htb
    have ht1 : t = 1 := by
      by_contra hnt
      have ht0 : t = 0 := by omega
      subst ht0
      have hp0 := chartPos ok (show q0 / 12 < 12 by omega)
      have hn0 := chartNeg ok (Nat.mod_lt q0 (by decide : 0 < 12))
      obtain ⟨w, hw, wp, wn⟩ := liveDirected live hp0 hn0
      have hbit := PackedRect.rectW_tb (chartWord c w) (q0 / 12) (q0 % 12) (by omega)
        (Nat.mod_lt _ (by decide)) ((chartWordBit c w (by omega)).trans wp)
        ((chartWordBit c w (by omega)).trans wn)
      rw [Nat.div_add_mod] at hbit
      have hf := hq0Info.2 w (List.mem_toFinset.mp hw)
      rw [hbit] at hf; exact Bool.noConfusion hf
    subst ht1
    have hk : k = fuel := by omega
    subst hk
    have hcard : ws.toFinset.card = k := by rw [List.toFinset_card_of_nodup nd]; omega
    have allMF : ∀ w ∈ ws.toFinset, Masked mask w := fun w hw => allM w (List.mem_toFinset.mp hw)
    obtain ⟨A, uW, f, hAsub, hu1, hu2, hf, hr⟩ := oneNotDecomp goalMask allMF live hcard
    apply dagOneNotBnb_sound mask c A (PackedRect.hull u) ws 0 0 []
    · intro q hq
      right
      have hp : q / 12 < 12 := by omega
      have hn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      obtain ⟨hfm, hfe, hfi⟩ := hf _ _ (chartPos ok hp) (chartNeg ok hn)
      refine ⟨f (chartRow c (q / 12)) (chartRow c (12 + q % 12)), List.mem_toFinset.mp hfm, ?_⟩
      have hbit := PackedRect.rectW_tb (chartWord c _) (q / 12) (q % 12) hp hn
        ((chartWordBit c _ (by omega)).trans hfe)
        ((chartWordBit c _ (by omega)).trans hfi)
      rwa [Nat.div_add_mod] at hbit
    · intro q hq
      right
      obtain ⟨hq144, i0, e0, hi0, he0, ha, hb⟩ := PackedRect.hull_spec u q hq
      have unsep (r c_idx : Nat) (hr12 : r < 12) (hc12 : c_idx < 12)
          (hu_rc : u.testBit (12 * r + c_idx) = true) :
          ∀ w ∈ ws.toFinset, w.testBit (chartRow c r) = true → w.testBit (chartRow c (12 + c_idx)) = true := by
        intro w hw wp
        by_contra hwn
        have hwnf : w.testBit (chartRow c (12 + c_idx)) = false := by
          cases h : w.testBit (chartRow c (12 + c_idx)) <;> simp_all
        have hbit := PackedRect.rectW_tb (chartWord c w) r c_idx hr12 hc12
          ((chartWordBit c w (by omega)).trans wp) ((chartWordBit c w (by omega)).trans hwnf)
        have hct := (foldl_lor_tb c ws 0 (12 * r + c_idx)).mpr (Or.inr ⟨w, List.mem_toFinset.mp hw, hbit⟩)
        change covP.testBit (12 * r + c_idx) = true at hct
        have htb := hu_rc
        simp only [u, PackedRect.tb_xor, PackedRect.tb_land, PackedRect.full_tb, hct,
          show 12 * r + c_idx < 144 by omega, decide_true, Bool.and_true, Bool.xor_self] at htb
        exact Bool.noConfusion htb
      have hqp : q / 12 < 12 := by omega
      have hqn : q % 12 < 12 := Nat.mod_lt _ (by decide)
      have hup := (hu1 _ _ (chartPos ok hqp) (chartNeg ok hi0) (chartMaskNeg ok hi0) (unsep _ _ hqp hi0 ha)).1
      have hun := (hu1 _ _ (chartPos ok he0) (chartNeg ok hqn) (chartMaskNeg ok hqn) (unsep _ _ he0 hqn hb)).2
      obtain ⟨w, hwA, hwp, hwn⟩ := hu2 _ _ hup hun
      have hwS : w ∈ ws := List.mem_toFinset.mp (hAsub hwA)
      refine ⟨w, hwS, hwA, ?_⟩
      have hmp := positiveInMask goalMask (chartPos ok hqp)
      have hmn := chartMaskNeg ok hqn
      have hnp : (mask ^^^ w).testBit (chartRow c (q / 12)) = true := by
        rw [Nat.testBit_xor, hmp, hwp]; rfl
      have hnn : (mask ^^^ w).testBit (chartRow c (12 + q % 12)) = false := by
        rw [Nat.testBit_xor, hmn, hwn]; rfl
      have hbit := PackedRect.rectW_tb (chartWord c (mask ^^^ w)) (q / 12) (q % 12) hqp hqn
        ((chartWordBit c _ (by omega)).trans hnp) ((chartWordBit c _ (by omega)).trans hnn)
      rwa [Nat.div_add_mod] at hbit
    · simp only [List.append_nil, dagAvOK1_eq]
      have hfRev : ∀ e i, goal.testBit e = true → goal.testBit i = false →
          f e i ∈ ws.reverse.toFinset ∧
          (if f e i ∈ A then mask ^^^ f e i else f e i).testBit e = true ∧
          (if f e i ∈ A then mask ^^^ f e i else f e i).testBit i = false := by
        intro e i he hi
        obtain ⟨hm, h1, h2⟩ := hf e i he hi
        exact ⟨by simpa using hm, h1, h2⟩
      exact chartRectanglesSigned ok (List.nodup_reverse.mpr nd) f hfRev hr

def dagOptCountSigns (need directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) : Bool :=
  if need then dagCountSigns directed full tags use else use (0, 0, 0)

theorem dagOptCountSignsEq (need directed : Bool) (full : Nat) (tags : List (Nat × Nat))
    (use : (Nat × Nat × Nat) → Bool) :
    dagOptCountSigns need directed full tags use =
      use (if need then tags.foldr (fun tag acc => dagCountStep acc (dagSignalContrast directed full tag)) (0, 0, 0) else (0, 0, 0)) := by
  cases need <;> simp [dagOptCountSigns, dagCountSignsEq]

def dagLocalNoPart (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  let (fuel,ws,_) := state
  dagForceWord ws.length (fun m =>
    m > fuel + 1 ||
      (!ws.contains goal &&
        (fuel == 0 ||
          (if m == fuel + 1 then
             chart.any (fun c => !dagRectOK1 (ws.map (chartWord c)))
           else if m == fuel then
             chart.any (fun c => !dagOneNotOK mask c ws)
           else false) ||
          cut state)))

def dagLocal (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  let (fuel,ws,_) := state
  ws.length > fuel + 1 ||
    (!ws.contains goal &&
      (fuel == 0 ||
        (if ws.length == fuel + 1 then
           chart.any (fun c => !dagRectOK1 (ws.map (chartWord c)))
         else if ws.length == fuel then
           chart.any (fun c => !dagOneNotOK mask c ws)
         else false) ||
        cut state ||
        (if ws.length == fuel + 1 then !dagPartition true ws goal (mask ^^^ goal)
         else !dagPartition false ws goal (mask ^^^ goal))))

def dagSizeFloor (n op keep : Nat) : Nat :=
  (n - (if keep.testBit 0 then 0 else 1) -
    (if op == 2 || keep.testBit 1 then 0 else 1)) + 1

def dagTooWide (n fuel token : Nat) : Bool :=
  dagSizeFloor n (token / 4 % 3) (token % 4) > (fuel-1) + 1

def dagKept (ws : List Nat) (op keep x y : Nat) : List Nat :=
  keepWord (op == 2 || keep.testBit 1) y (keepWord (keep.testBit 0) x ws)

def dagGateWord (mask op x y : Nat) : Nat :=
  if Nat.beq op 0 then x &&& y else if Nat.beq op 1 then x ||| y else mask ^^^ x

def dagDirectChild (mask : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (a b op keep x y out : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (fuel, ws, history) := state
  if fuel == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b) then none
  else if out == 0 || out == mask || ws.contains out then none
  else
    some (fuel-1, insertWord out (dagKept ws op keep x y), (out,x,y) :: history)

theorem dagDirectChildEq {mask a b op keep : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (hb : b < 16) (hop : op < 3) (hk : keep < 4) :
    let x := state.2.1.getD a 0
    let y := state.2.1.getD b 0
    dagDirectChild mask state a b op keep x y (dagGateWord mask op x y) =
      childState mask (gateToken a b op keep) state := by
  obtain ⟨fuel,ws,history⟩ := state
  obtain ⟨keepEq,opEq,aEq,bEq⟩ := gateTokenFields (a := a) hb hop hk
  simp only [childState, keepEq, opEq, aEq, bEq]
  rfl


def dagTagBases (stock : List Nat) (positive negative width : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun w _ next i => (w, unpack positive width i, unpack negative width i) :: next (i+1)) stock) 0

def dagTagRoot (bank : List (Nat × (Nat × Nat))) (token : Nat) : List (Nat × (Nat × Nat)) :=
  (List.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun tag _ next k =>
      if Nat.beq (k &&& 1) 0 then next (k >>> 1) else tag :: next (k >>> 1)) bank) token

def dagTagKeep (keep : Bool) (w : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  if keep then bank
  else List.rec [] (fun tag tail next => if Nat.beq tag.1 w then tail else tag :: next) bank

def dagTagInsert (tag : (Nat × (Nat × Nat))) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  List.rec [tag] (fun old tail next => if Nat.ble tag.1 old.1 then tag :: old :: tail else old :: next) bank

def dagTagStep (mask full token : Nat) (bank : List (Nat × (Nat × Nat))) : List (Nat × (Nat × Nat)) :=
  dagForceWord (token % 4) (fun keep =>
    dagForceWord (token / 4 % 3) (fun op =>
      dagForceWord (token / (4*3*16)) (fun a =>
        dagForceWord (token / (4*3) % 16) (fun b =>
          let x := bank.getD a (0,0,0)
          let y := bank.getD b (0,0,0)
          dagForceWord (dagGateWord mask op x.1 y.1) (fun w =>
            dagForceWord (dagGateWord full op x.2.1 y.2.1) (fun up =>
              dagForceWord (dagGateWord full op x.2.2 y.2.2) (fun down =>
                dagTagInsert (w, up, down)
                  (dagTagKeep (op == 2 || keep.testBit 1) y.1 (dagTagKeep (keep.testBit 0) x.1 bank)))))))))

def dagTraceTags (mask width : Nat) (root : List (Nat × (Nat × Nat))) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : List (Nat × Nat) :=
  dagForceWord (fullMask width) (fun full =>
    let tags := (Nat.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
      (fun _ previous j =>
        let (parent, token) := forest j
        dagForceWord parent (fun parent =>
          dagForceWord token (fun token =>
            if Nat.beq parent 0 then dagTagRoot root token
            else dagTagStep mask full token (previous (parent-1))))) (fuel+1)) i
    List.rec [] (fun tag _ rest => tag.2 :: rest) tags)

def dagPackWords (ws : List Nat) : Nat :=
  List.rec 0 (fun w _ tail => (w &&& fullMask 32) ||| (tail <<< 32)) ws

def dagLaneMarks (n : Nat) : Nat :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 32)) n

def dagOmitted (a b : Nat) (left right : Bool) : Nat :=
  (if left then 0 else 1 <<< (32*a)) ||| (if right then 0 else 1 <<< (32*b))

def dagPackedPair (mask goal packed marks erased out : Nat) (directed : Bool) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    dagForceWord code (fun code =>
      dagForceWord (code &&& 31) (fun p =>
        dagForceWord (code >>> 5) (fun n =>
          let up := (packed >>> p) &&& marks
          let down := (packed >>> n) &&& marks
          let contrast := if directed then up &&& (down ^^^ marks) else up ^^^ down
          let gateOK := if directed then !out.testBit p || out.testBit n else out.testBit p == out.testBit n
          goal.testBit p && mask.testBit n && !goal.testBit n && Nat.blt p 32 && Nat.blt n 32 &&
            gateOK && Nat.beq (contrast &&& (marks ^^^ erased)) 0)))

theorem dagPackBits {ws : List Nat} {i row : Nat} (inside : i < ws.length) (width : row < 32) :
    (dagPackWords ws).testBit (32*i+row) = (ws.getD i 0).testBit row := by
  induction ws generalizing i with
  | nil => simp at inside
  | cons w ws ih =>
    change ((w &&& fullMask 32) ||| (dagPackWords ws <<< 32)).testBit (32*i+row) = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    cases i with
    | zero => rw [fullMask, Nat.testBit_two_pow_sub_one]; simp [width, Nat.not_le.mpr width]
    | succ i =>
      have hi : i < ws.length := by simpa using inside
      have crossed : 32 ≤ 32*i.succ+row := by omega
      have offset : 32*i.succ+row-32 = 32*i+row := by omega
      have past : ¬ 32*i.succ+row < 32 := by omega
      rw [fullMask, Nat.testBit_two_pow_sub_one]; simp [crossed, offset, past, ih hi]

theorem dagMarkBits {length i : Nat} (inside : i < length) :
    (dagLaneMarks length).testBit (32*i) = true := by
  induction length generalizing i with
  | zero => omega
  | succ length ih =>
    change (1 ||| (dagLaneMarks length <<< 32)).testBit (32*i) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < length := by omega
      have crossed : 32 ≤ 32*i.succ := by omega
      have offset : 32*i.succ-32 = 32*i := by omega
      simp [crossed, offset, ih hi]


def dagZipTags : List Nat → List (Nat × Nat) → List (Nat × (Nat × Nat))
  | w :: ws, t :: ts => (w, t) :: dagZipTags ws ts
  | _, _ => []

def dagUnzipTags : List (Nat × (Nat × Nat)) → List (Nat × Nat)
  | (_, t) :: rest => t :: dagUnzipTags rest
  | [] => []

def dagNextTags (ws : List Nat) (tags : List (Nat × Nat)) (op keep x y out : Nat)
    (tag : Nat × Nat) : List (Nat × Nat) :=
  dagUnzipTags (dagTagInsert (out, tag)
    (dagTagKeep (op == 2 || keep.testBit 1) y
      (dagTagKeep (keep.testBit 0) x (dagZipTags ws tags))))

def dagCheckChildren (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (refFast : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (refSlow : (Nat × List Nat × List (Nat × Nat × Nat)) → List (Nat × Nat) → Bool)
    (state : (Nat × List Nat × List (Nat × Nat × Nat)))
    (sample : (Nat × Nat)) (tags : List (Nat × Nat)) : Bool :=
  (state.2.1.length ≤ 16) && !state.2.1.contains goal &&
  dagForceWord state.2.1.length (fun n =>
  dagForceWord state.1 (fun fuel =>
  dagForceWord ((fuel - 1) + 1) (fun fuel1p1 =>
  dagForceWord (dagPackWords state.2.1) (fun packed =>
    dagForceWord (dagLaneMarks n) (fun marks =>
      dagForceCache tags (fun tags =>
    dagForceWord (fullMask sample.2) (fun full =>
      dagOptCountSigns (Nat.ble n fuel) false full tags (fun normal =>
        dagOptCountSigns (Nat.ble fuel (n + 1)) true full tags (fun tight =>
          let visit := fun a b op retains x y (xs ys : Nat × Nat) =>
            dagForceWord (dagGateWord mask op x y) (fun out =>
              if Nat.beq out 0 || Nat.beq out mask || state.2.1.contains out then true
              else
                dagForceWord (dagGateWord full op xs.1 ys.1) (fun up =>
                  dagForceWord (dagGateWord full op xs.2 ys.2) (fun down =>
                    treeBlock 0 retains (fun keep =>
                      dagForceWord (dagSizeFloor n op keep) (fun sf =>
                        if Nat.blt fuel1p1 sf then true else
                          let directed := Nat.beq sf fuel1p1
                          let hitPair := match dagSampleMiss sample full normal tight xs ys (up,down) directed op keep with
                            | [] => false
                            | pairs => dagForceWord (dagOmitted a b (keep.testBit 0) (Nat.beq op 2 || keep.testBit 1)) (fun erased =>
                                dagPackedPair mask goal packed marks erased out directed pairs)
                          if hitPair then true
                          else match dagDirectChild mask state a b op keep x y out with
                          | none => true
                          | some (fuel', ws, history) => dagForceList ws (fun forced =>
                            dagForceWord fuel' (fun fuel' =>
                              let child := (fuel', forced, history)
                              dagForceWord (gateToken a b op keep) (fun token =>
                                refFast token child) || dagLocalNoPart mask goal chart cut child ||
                                refSlow child (dagNextTags state.2.1 tags op keep x y out (up, down)))))))))
          dagForceWord (if Nat.blt n fuel then 2 else if Nat.beq n fuel then 1 else 0) (fun uRetains =>
            dagForceWord (if Nat.blt n fuel then 4 else if Nat.beq n fuel then 3 else if Nat.beq n (fuel + 1) then 1 else 0) (fun bRetains =>
              treeBlock 0 n (fun a =>
                dagForceWord (state.2.1.getD a 0) (fun x =>
                  let xs := tags.getD a (0,0)
                  (if Nat.beq uRetains 0 then true else visit a a 2 uRetains x x xs xs) &&
                  (if Nat.beq bRetains 0 then true else
                    treeBlock (a+1) (n-(a+1)) (fun b =>
                      dagForceWord (state.2.1.getD b 0) (fun y =>
                        let ys := tags.getD b (0,0)
                        visit a b 0 bRetains x y xs ys && visit a b 1 bRetains x y xs ys))))))))))))))))

def dagClose (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (sample : (Nat × Nat)) :
    Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → List (Nat × Nat) → Bool
  | 0, _, _ => false
  | d + 1, state, tags =>
    dagCheckChildren mask goal chart cut (fun _ _ => false)
      (dagClose mask goal chart cut sample d) state sample tags

def dagStateOK (mask : Nat) (ws : List Nat) : Bool :=
  (ws.dedup.length == ws.length) && ws.all (fun w => w &&& mask == w)

theorem dagStateOKSpec {mask : Nat} {ws : List Nat} (ok : dagStateOK mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, Masked mask w := by
  simp only [dagStateOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1, ok.2⟩

def dagCheckNode (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (inlineDepth count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Option (Nat → Option Nat))
    (sample : (Nat × Nat)) (tags : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, history) => dagForceWords ws (fun forced =>
      dagStateOK mask forced &&
        match links (i + 1) with
        | none =>
          dagCheckChildren mask goal chart cut
            (fun _ _ => false)
            (dagClose mask goal chart cut sample inlineDepth) (fuel, forced, history) sample (tags i)
        | some lookup =>
          dagCheckChildren mask goal chart cut
            (dagRefP count states lookup)
            (dagClose mask goal chart cut sample inlineDepth) (fuel, forced, history) sample (tags i))

def dagCheckRoots (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (sample : (Nat × Nat)) (rootTags : List (Nat × (Nat × Nat)))
    (inlineDepth : Nat)
    (reference : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool)
    (stock : List Nat) (fuel : Nat) : Bool :=
  treeBlock 0 (2^stock.length) fun token =>
    let state := rootState stock fuel token
    dagLocal mask goal chart cut state || reference token state ||
      dagClose mask goal chart cut sample inlineDepth state (dagUnzipTags (dagTagRoot rootTags token))

theorem dagLocalOpen {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : Masked mask goal) (chartOK : ∀ c, chart = some c → ChartOK mask goal c)
    (allM : ∀ w ∈ state.2.1, Masked mask w)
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
    have noChart : chart.any (fun c => !dagRectOK1 (ws.map (chartWord c))) = false := by
      cases opt : chart with
      | none => rfl
      | some c =>
        have vt : WordViable mask goal (fuel,ws,[]) := viable
        have ok := tightChart (chartOK c opt) tight vt
        simp [dagRectOK1_eq, ok]
    simp [dagLocal, fit, hz, tight, dir, noCut, noChart]
  · have sep := dagPartitionLive (directed := false) masked live (by simp)
    by_cases near : ws.length = fuel
    · have noOneNot : chart.any (fun c => !dagOneNotOK mask c ws) = false := by
        cases opt : chart with
        | none => rfl
        | some c =>
          have vt : WordViable mask goal (fuel,ws,[]) := viable
          have ok := nearTightOneNot masked (chartOK c opt) allM near vt
          simp [ok]
      simp [dagLocal, fit, hz, tight, near, sep, noCut, noOneNot]
    · simp [dagLocal, fit, hz, tight, near, sep, noCut]

theorem dagLocalNoPartOpen {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (masked : Masked mask goal) (chartOK : ∀ c, chart = some c → ChartOK mask goal c)
    (allM : ∀ w ∈ state.2.1, Masked mask w)
    (viable : WordViable mask goal state) (noCut : cut state = false) :
    dagLocalNoPart mask goal chart cut state = false := by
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
    simp [dagLocalNoPart, dagForceWordEq, fit, hm]
  by_cases tight : ws.length = fuel + 1
  · have ht : t = 0 := by omega
    subst t
    have noChart : chart.any (fun c => !dagRectOK1 (ws.map (chartWord c))) = false := by
      cases opt : chart with
      | none => rfl
      | some c =>
        have vt : WordViable mask goal (fuel,ws,[]) := viable
        have ok := tightChart (chartOK c opt) tight vt
        simp [dagRectOK1_eq, ok]
    simp [dagLocalNoPart, dagForceWordEq, fit, hz, tight, noCut, noChart]
  · by_cases near : ws.length = fuel
    · have noOneNot : chart.any (fun c => !dagOneNotOK mask c ws) = false := by
        cases opt : chart with
        | none => rfl
        | some c =>
          have vt : WordViable mask goal (fuel,ws,[]) := viable
          have ok := nearTightOneNot masked (chartOK c opt) allM near vt
          simp [ok]
      simp [dagLocalNoPart, dagForceWordEq, fit, hz, tight, near, noCut, noOneNot]
    · simp [dagLocalNoPart, dagForceWordEq, fit, hz, tight, near, noCut]

theorem dagInsertLength (w : Nat) (ws : List Nat) :
    (insertWord w ws).length = ws.length + 1 := by
  induction ws with
  | nil => rfl
  | cons a ws ih =>
    change (if w ≤ a then w :: a :: ws else a :: insertWord w ws).length = _
    split <;> simp [ih]

theorem dagKeepLength (keep : Bool) (w : Nat) (ws : List Nat) :
    ws.length - (if keep then 0 else 1) ≤ (keepWord keep w ws).length := by
  cases keep
  · exact List.le_length_erase
  · simp [keepWord]

theorem dagWideChild {mask token : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : childState mask token state = some child)
    (wide : dagTooWide state.2.1.length state.1 token = true) :
    child.2.1.length > child.1 + 1 := by
  obtain ⟨fuel,ws,history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let i := token / (4 * 3 * 16)
  let j := token / (4 * 3) % 16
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

theorem dagKeepMem {ws : List Nat} {x w : Nat} {keep : Bool}
    (nd : ws.Nodup) (h : w ∈ keepWord keep x ws) : w ∈ ws ∧ (keep = true ∨ w ≠ x) := by
  cases keep
  · simpa [keepWord, nd.mem_erase_iff, and_comm] using h
  · simpa [keepWord] using h

theorem dagKeepNodup {ws : List Nat} (nd : ws.Nodup) (keep : Bool) (x : Nat) :
    (keepWord keep x ws).Nodup := by
  cases keep
  · exact nd.erase x
  · exact nd

theorem dagPackedPairSound {mask goal out : Nat} {ws : List Nat} {directed : Bool}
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
  have omitted : (dagOmitted a b left right).testBit (32*i) = false := by
    have cleared (j : Nat) (keep : Bool) (h : keep = true ∨ w ≠ ws.getD j 0) :
        (if keep then 0 else 1 <<< (32*j)).testBit (32*i) = false := by
      rcases h with yes | diff
      · simp [yes]
      · have ne : i ≠ j := fun same => diff (same ▸ atIndex).symm
        cases keep <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, show 32*j ≠ 32*i by omega]
    simp [dagOmitted, Nat.testBit_or, cleared a left leftMem.2, cleared b right rightMem.2]
  let p := code &&& 31
  let n := code >>> 5
  let marks := dagLaneMarks ws.length
  let signal := dagPackWords ws
  have mark : marks.testBit (32*i) = true := dagMarkBits inside
  have test {j : Nat} (within : j < 32) :
      ((signal >>> j) &&& marks).testBit (32*i) = w.testBit j := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mark, Bool.and_true,
      Nat.add_comm j, dagPackBits inside within, atIndex]
  have h := congrArg (fun word => Nat.testBit word (32*i)) (Nat.beq_eq.mp closure)
  simp only [Nat.zero_testBit] at h
  change (((if directed then (signal >>> p &&& marks) &&& ((signal >>> n &&& marks) ^^^ marks)
      else (signal >>> p &&& marks) ^^^ (signal >>> n &&& marks)) &&&
    (marks ^^^ dagOmitted a b left right)).testBit (32*i)) = false at h
  have pt := test (j := p) wp
  have nt := test (j := n) wn
  cases directed <;> cases px : w.testBit p <;> cases nx : w.testBit n <;>
    simp [px,nx,pt,nt,Nat.testBit_and,Nat.testBit_xor,mark,omitted,p,n] at h ⊢

theorem dagEarlyOpen {mask goal a b op keep out : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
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
  change (insertWord out bank : List Nat).toFinset.card + t ≤ k+1 at size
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


theorem dagChildAt {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)}
    {refFast : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool}
    {refSlow : (Nat × List Nat × List (Nat × Nat × Nat)) → List (Nat × Nat) → Bool}
    {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    {sample : (Nat × Nat)} {tags : List (Nat × Nat)} {a b op keep : Nat}
    (checked : dagCheckChildren mask goal chart cut refFast refSlow state sample tags = true)
    (ha : a < state.2.1.length)
    (legal : (a = b ∧ op = 2 ∧ keep < 2) ∨ (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4))
    (eval : childState mask (gateToken a b op keep) state = some child)
    (masked : Masked mask goal) (viable : WordViable mask goal child) (nd : state.2.1.Nodup)
    (openChild : dagLocalNoPart mask goal chart cut child = false)
    (slowOpen : ∀ t, refSlow child t = false) :
    refFast (gateToken a b op keep) child = true := by
  have narrow : dagTooWide state.2.1.length state.1 (gateToken a b op keep) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    have tooMany := dagWideChild eval h
    obtain ⟨f,w,path⟩ := child
    simp [dagLocalNoPart, dagForceWordEq, tooMany] at openChild
  have hfuelPos : state.1 > 0 := by
    obtain ⟨f, ws, hist⟩ := state
    by_contra h0
    have hf0 : f = 0 := by omega
    simp [childState, hf0] at eval
  simp only [dagCheckChildren, dagForceCacheEq, dagForceWordEq, dagOptCountSignsEq,
    Bool.and_eq_true, decide_eq_true_eq] at checked
  have width := checked.1.1
  have hb16 : b < 16 := by rcases legal with ⟨rfl, _, _⟩ | ⟨_, hb, _, _⟩ <;> omega
  have hop3 : op < 3 := by rcases legal with ⟨_, rfl, _⟩ | ⟨_, _, hop, _⟩ <;> omega
  have hk4 : keep < 4 := by rcases legal with ⟨_, _, hk⟩ | ⟨_, _, _, hk⟩ <;> omega
  have narrowLt : ¬ dagSizeFloor state.2.1.length op keep > (state.1 - 1) + 1 := by
    have gf := gateTokenFields (a := a) hb16 hop3 hk4
    simpa [dagTooWide, gf.1, gf.2.1] using narrow
  have hfresh : (Nat.beq (dagGateWord mask op (state.2.1.getD a 0) (state.2.1.getD b 0)) 0 ||
      Nat.beq (dagGateWord mask op (state.2.1.getD a 0) (state.2.1.getD b 0)) mask ||
      state.2.1.contains (dagGateWord mask op (state.2.1.getD a 0) (state.2.1.getD b 0))) = false := by
    have direct := (dagDirectChildEq (mask := mask) (state := state) hb16 hop3 hk4).trans eval
    rcases state with ⟨f, ws, hist⟩
    change (if (f == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b)) then none
      else if (dagGateWord mask op (ws.getD a 0) (ws.getD b 0) == 0 ||
               dagGateWord mask op (ws.getD a 0) (ws.getD b 0) == mask ||
               ws.contains (dagGateWord mask op (ws.getD a 0) (ws.getD b 0))) then none
      else some _) = some child at direct
    cases hbad : (f == 0 || b ≥ ws.length || (if op == 2 then a != b || keep ≥ 2 else a ≥ b))
    · simp only [hbad, Bool.false_eq_true, ↓reduceIte] at direct
      cases hst : (dagGateWord mask op (ws.getD a 0) (ws.getD b 0) == 0 ||
          dagGateWord mask op (ws.getD a 0) (ws.getD b 0) == mask ||
          ws.contains (dagGateWord mask op (ws.getD a 0) (ws.getD b 0)))
      · rfl
      · simp only [hst, ↓reduceIte] at direct; cases direct
    · simp only [hbad, ↓reduceIte] at direct; cases direct
  have atA := treeBlock_at checked.2 (i := a) (Nat.zero_le _) (by simpa using ha)
  rcases Bool.and_eq_true_iff.mp atA with ⟨unary,binary⟩
  rcases legal with ⟨rfl,rfl,hk⟩ | ⟨ab,hb,hop,hk⟩
  · have huKeep : keep < (if Nat.blt state.2.1.length state.1 then 2 else if Nat.beq state.2.1.length state.1 then 1 else 0) := by
      have hkb : keep = 0 ∨ keep = 1 := by omega
      rcases hkb with rfl | rfl
      · have tb0 : (0 : Nat).testBit 0 = false := rfl
        simp only [dagSizeFloor, tb0, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true, Bool.true_or] at narrowLt
        by_cases h1 : state.2.1.length < state.1
        · simp [Nat.blt_eq, h1]
        · have h2 : state.2.1.length = state.1 := by omega
          simp [Nat.blt_eq, h2]
      · have tb0 : (1 : Nat).testBit 0 = true := rfl
        simp only [dagSizeFloor, tb0, ↓reduceIte, beq_self_eq_true, Bool.true_or] at narrowLt
        have h1 : state.2.1.length < state.1 := by omega
        simp [Nat.blt_eq, h1]
    have huNz : Nat.beq (if Nat.blt state.2.1.length state.1 then 2 else if Nat.beq state.2.1.length state.1 then 1 else 0) 0 = false :=
      Bool.eq_false_iff.mpr (fun h => by have := Nat.beq_eq.mp h; omega)
    simp only [huNz, Bool.false_eq_true, ↓reduceIte, hfresh] at unary
    have atKeep := treeBlock_at unary (i := keep) (Nat.zero_le _) (by simpa using huKeep)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := a) (op := 2)
      (keep := keep) (by omega) (by decide) (by omega)
    have direct := fields.trans eval
    have early := dagEarlyOpen masked viable nd direct
    have narrowBlt : Nat.blt ((state.1 - 1) + 1) (dagSizeFloor state.2.1.length 2 keep) = false := by
      apply Bool.eq_false_iff.mpr; intro h; exact narrowLt (Nat.blt_eq.mp h)
    rcases child with ⟨fuel,ws,history⟩
    simp only [narrowBlt,Bool.false_eq_true,ite_false,fields,eval,dagForceListEq,openChild,slowOpen,Bool.or_false] at atKeep
    split at atKeep
    · simpa using atKeep
    · have hfalse : ∀ ps, dagPackedPair mask goal (dagPackWords state.2.1) (dagLaneMarks state.2.1.length)
          (dagOmitted a a (keep.testBit 0) (Nat.beq 2 2 || keep.testBit 1))
          (dagGateWord mask 2 (state.2.1.getD a 0) (state.2.1.getD a 0))
          ((dagSizeFloor state.2.1.length 2 keep).beq (state.1 - 1 + 1)) ps = false := early
      simpa only [hfalse, Bool.false_eq_true, ite_false] using atKeep
  · have hbKeep : keep < (if Nat.blt state.2.1.length state.1 then 4 else if Nat.beq state.2.1.length state.1 then 3 else if Nat.beq state.2.1.length (state.1 + 1) then 1 else 0) := by
      have hkb : keep = 0 ∨ keep = 1 ∨ keep = 2 ∨ keep = 3 := by omega
      have hop2 : (op == 2) = false := by
        cases op with
        | zero => rfl
        | succ m => cases m with | zero => rfl | succ _ => omega
      rcases hkb with rfl | rfl | rfl | rfl
      · have tb0 : (0 : Nat).testBit 0 = false := rfl
        have tb1 : (0 : Nat).testBit 1 = false := rfl
        simp only [dagSizeFloor, tb0, tb1, hop2, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at narrowLt
        by_cases h1 : state.2.1.length < state.1
        · simp [Nat.blt_eq, h1]
        · by_cases h2 : state.2.1.length = state.1
          · simp [Nat.blt_eq, h2]
          · have h3 : state.2.1.length = state.1 + 1 := by omega
            simp [Nat.blt_eq, h3]
      · have tb0 : (1 : Nat).testBit 0 = true := rfl
        have tb1 : (1 : Nat).testBit 1 = false := rfl
        simp only [dagSizeFloor, tb0, tb1, hop2, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at narrowLt
        by_cases h1 : state.2.1.length < state.1
        · simp [Nat.blt_eq, h1]
        · have h2 : state.2.1.length = state.1 := by omega
          simp [Nat.blt_eq, h2]
      · have tb0 : (2 : Nat).testBit 0 = false := rfl
        have tb1 : (2 : Nat).testBit 1 = true := rfl
        simp only [dagSizeFloor, tb0, tb1, hop2, Bool.or_true, Bool.false_eq_true, ↓reduceIte] at narrowLt
        by_cases h1 : state.2.1.length < state.1
        · simp [Nat.blt_eq, h1]
        · have h2 : state.2.1.length = state.1 := by omega
          simp [Nat.blt_eq, h2]
      · have tb0 : (3 : Nat).testBit 0 = true := rfl
        have tb1 : (3 : Nat).testBit 1 = true := rfl
        simp only [dagSizeFloor, tb0, tb1, hop2, Bool.or_true, ↓reduceIte] at narrowLt
        have h1 : state.2.1.length < state.1 := by omega
        simp [Nat.blt_eq, h1]
    have hbNz : Nat.beq (if Nat.blt state.2.1.length state.1 then 4 else if Nat.beq state.2.1.length state.1 then 3 else if Nat.beq state.2.1.length (state.1 + 1) then 1 else 0) 0 = false :=
      Bool.eq_false_iff.mpr (fun h => by have := Nat.beq_eq.mp h; omega)
    simp only [hbNz, Bool.false_eq_true, ↓reduceIte] at binary
    have atB := treeBlock_at binary (i := b) (by omega) (by omega)
    rcases Bool.and_eq_true_iff.mp atB with ⟨atOp0, atOp1⟩
    have atOp : (if Nat.beq (dagGateWord mask op (state.2.1.getD a 0) (state.2.1.getD b 0)) 0 ||
        Nat.beq (dagGateWord mask op (state.2.1.getD a 0) (state.2.1.getD b 0)) mask ||
        state.2.1.contains (dagGateWord mask op (state.2.1.getD a 0) (state.2.1.getD b 0)) then true else
      treeBlock 0 (if Nat.blt state.2.1.length state.1 then 4 else if Nat.beq state.2.1.length state.1 then 3 else if Nat.beq state.2.1.length (state.1 + 1) then 1 else 0) (fun keep =>
        if Nat.blt ((state.1 - 1) + 1) (dagSizeFloor state.2.1.length op keep) then true else
          let directed := Nat.beq (dagSizeFloor state.2.1.length op keep) ((state.1 - 1) + 1)
          let out := dagGateWord mask op (state.2.1.getD a 0) (state.2.1.getD b 0)
          let up := dagGateWord (fullMask sample.2) op (tags.getD a (0,0)).1 (tags.getD b (0,0)).1
          let down := dagGateWord (fullMask sample.2) op (tags.getD a (0,0)).2 (tags.getD b (0,0)).2
          let hitPair := match dagSampleMiss sample (fullMask sample.2)
              (if Nat.ble state.2.1.length state.1 then tags.foldr (fun tag acc => dagCountStep acc (dagSignalContrast false (fullMask sample.2) tag)) (0, 0, 0) else (0, 0, 0))
              (if Nat.ble state.1 (state.2.1.length + 1) then tags.foldr (fun tag acc => dagCountStep acc (dagSignalContrast true (fullMask sample.2) tag)) (0, 0, 0) else (0, 0, 0))
              (tags.getD a (0,0)) (tags.getD b (0,0)) (up, down) directed op keep with
            | [] => false
            | pairs => dagPackedPair mask goal (dagPackWords state.2.1) (dagLaneMarks state.2.1.length) (dagOmitted a b (keep.testBit 0) (Nat.beq op 2 || keep.testBit 1)) out directed pairs
          if hitPair then true else
            match dagDirectChild mask state a b op keep (state.2.1.getD a 0) (state.2.1.getD b 0) out with
            | none => true
            | some (fuel', ws, history) => dagForceList ws (fun forced =>
              let child := (fuel', forced, history)
              refFast (gateToken a b op keep) child || dagLocalNoPart mask goal chart cut child ||
                refSlow child (dagNextTags state.2.1 tags op keep (state.2.1.getD a 0) (state.2.1.getD b 0) out (up, down))))) = true := by
      have hop01 : op = 0 ∨ op = 1 := by omega
      rcases hop01 with rfl | rfl
      · exact atOp0
      · exact atOp1
    simp only [hfresh, Bool.false_eq_true, ↓reduceIte] at atOp
    have atKeep := treeBlock_at atOp (i := keep) (Nat.zero_le _) (by simpa using hbKeep)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := b) (op := op)
      (keep := keep) (by omega) (by omega) hk
    have direct := fields.trans eval
    have early := dagEarlyOpen masked viable nd direct
    have narrowBlt : Nat.blt ((state.1 - 1) + 1) (dagSizeFloor state.2.1.length op keep) = false := by
      apply Bool.eq_false_iff.mpr; intro h; exact narrowLt (Nat.blt_eq.mp h)
    rcases child with ⟨fuel,ws,history⟩
    simp only [narrowBlt,Bool.false_eq_true,ite_false,fields,eval,dagForceListEq,openChild,slowOpen,Bool.or_false] at atKeep
    split at atKeep
    · simpa using atKeep
    · have hfalse : ∀ ps, dagPackedPair mask goal (dagPackWords state.2.1) (dagLaneMarks state.2.1.length)
          (dagOmitted a b (keep.testBit 0) (op.beq 2 || keep.testBit 1))
          (dagGateWord mask op (state.2.1.getD a 0) (state.2.1.getD b 0))
          ((dagSizeFloor state.2.1.length op keep).beq (state.1 - 1 + 1)) ps = false := early
      simpa only [hfalse, Bool.false_eq_true, ite_false] using atKeep

theorem readWordMasked {mask : Nat} {ws : List Nat}
    (all : ∀ w ∈ ws, Masked mask w) (i : Nat) : Masked mask (ws.getD i 0) := by
  simp only [List.getD_eq_getElem?_getD]
  cases h : ws[i]? with
  | none => simp [Masked]
  | some w => exact all w (List.mem_of_getElem? h)

theorem childStateData {mask token : Nat} {state child : (Nat × List Nat × List (Nat × Nat × Nat))}
    (eval : childState mask token state = some child)
    (masked : ∀ w ∈ state.2.1, Masked mask w) :
    child.1 < state.1 ∧ ∀ w ∈ child.2.1, Masked mask w := by
  obtain ⟨fuel,ws,history⟩ := state
  let keep := token % 4
  let op := token / 4 % 3
  let a := token / (4 * 3 * 16)
  let b := token / (4 * 3) % 16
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


theorem dagCloseOpen {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)}
    {sample : (Nat × Nat)}
    (goalMask : Masked mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK mask goal c)
    (cutSound : ∀ s, WordViable mask goal s → cut s = false) :
    ∀ d state tags,
      (∀ w ∈ state.2.1, Masked mask w) →
      WordViable mask goal state →
      dagClose mask goal chart cut sample d state tags = false
  | 0, _, _, _, _ => rfl
  | d + 1, state, tags, masked, viable => by
    apply Bool.eq_false_iff.mpr
    intro checked
    change dagCheckChildren mask goal chart cut (fun _ _ => false)
      (dagClose mask goal chart cut sample d) state sample tags = true at checked
    have scanned := checked
    simp only [dagCheckChildren, Bool.and_eq_true, decide_eq_true_eq] at scanned
    have wide := scanned.1.1
    have absent := scanned.1.2
    rcases wordProgress wide viable with hit | ⟨child, possible, cv⟩
    · simp [hit] at absent
    obtain ⟨a, b, op, keep, ha, legal, eval⟩ := possible
    have ⟨_, cm⟩ := childStateData eval masked
    have slowOpen : ∀ t, dagClose mask goal chart cut sample d child t = false :=
      fun t => dagCloseOpen goalMask chartOK cutSound d child t cm cv
    have r := dagChildAt checked ha legal eval goalMask cv viable.1
      (dagLocalNoPartOpen goalMask chartOK cm cv (cutSound _ cv)) slowOpen
    exact Bool.noConfusion r

theorem dagLinkedP {mask goal : Nat} {count : Nat}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {lookup : Nat → Option Nat} {token : Nat}
    {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (linked : dagRefP count states lookup token state = true)
    {k t : Nat} (live : LiveWord mask goal k t state.2.1.toFinset) :
    ∃ j saved, j < count ∧ states j = some saved ∧ saved.1 = state.1 ∧
      LiveWord mask goal k t saved.2.1.toFinset := by
  unfold dagRefP at linked
  cases hl : lookup token with
  | none => simp [hl] at linked
  | some destination =>
    rw [hl] at linked
    simp only [dagForceWordEq, Bool.and_eq_true, Nat.blt_eq] at linked
    rcases linked with ⟨bound, rest⟩
    cases hs : states destination with
    | none => simp [hs] at rest
    | some saved =>
      rw [hs] at rest
      simp only [Bool.and_eq_true, beq_iff_eq] at rest
      refine ⟨destination, saved, bound, hs, rest.1, ?_⟩
      rwa [rest.2]

theorem dagLinked {mask goal : Nat} {count : Nat}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {links : Nat → Option (Nat → Option Nat)} {parent token : Nat}
    {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (linked : dagRef count states links parent token state = true)
    {k t : Nat} (live : LiveWord mask goal k t state.2.1.toFinset) :
    ∃ j saved, j < count ∧ states j = some saved ∧ saved.1 = state.1 ∧
      LiveWord mask goal k t saved.2.1.toFinset := by
  unfold dagRef at linked
  cases hl : links parent with
  | none => simp [hl] at linked
  | some lookup =>
    rw [hl] at linked
    exact dagLinkedP linked live

theorem dagAllNodes {mask goal : Nat} {fuel inlineDepth count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)}
    {forest : (Nat → Nat × Nat)} {links : Nat → Option (Nat → Option Nat)}
    {sample : (Nat × Nat)} {tags : Nat → List (Nat × Nat)}
    (goalMask : Masked mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK mask goal c)
    (cutSound : ∀ s, WordViable mask goal s → cut s = false)
    (verified : treeBlock 0 count (dagCheckNode mask goal chart cut inlineDepth count
      (dagTrace mask stock fuel forest) links sample tags) = true) :
    ∀ cap i saved, i < count → dagTrace mask stock fuel forest i = some saved →
      saved.1 = cap → ∀ k t, k ≤ cap → ¬LiveWord mask goal k t saved.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k t kBound live
    rcases s with ⟨remaining, words, history⟩
    let s : (Nat × List Nat × List (Nat × Nat × Nat)) := (remaining, words, history)
    let states := dagTrace mask stock fuel forest
    change states i = some s at stateEq
    have checked := treeBlock_at verified (Nat.zero_le i) (by simpa using iBound)
    change dagCheckNode mask goal chart cut inlineDepth count states links sample tags i = true at checked
    simp only [dagCheckNode, stateEq, dagForceWordsEq, Bool.and_eq_true] at checked
    obtain ⟨nd, masked⟩ := dagStateOKSpec checked.1
    have ok := checked.2
    have viable : WordViable mask goal s := ⟨nd, k, t, sFuel ▸ kBound, live⟩
    cases hl : links (i + 1) with
    | none =>
      rw [hl] at ok
      have scanned := ok
      simp only [dagCheckChildren, Bool.and_eq_true, decide_eq_true_eq] at scanned
      have wide := scanned.1.1
      have absent := scanned.1.2
      rcases wordProgress wide viable with hit | ⟨child, possible, cv⟩
      · simp [hit] at absent
      obtain ⟨a, b, op, keep, ha, legal, eval⟩ := possible
      have ⟨_, cm⟩ := childStateData eval masked
      have slowOpen : ∀ tt, dagClose mask goal chart cut sample inlineDepth child tt = false :=
        fun tt => dagCloseOpen goalMask chartOK cutSound inlineDepth child tt cm cv
      have r := dagChildAt ok ha legal eval goalMask cv nd
        (dagLocalNoPartOpen goalMask chartOK cm cv (cutSound _ cv)) slowOpen
      exact Bool.noConfusion r
    | some lookup =>
      rw [hl] at ok
      have scanned := ok
      simp only [dagCheckChildren, Bool.and_eq_true, decide_eq_true_eq] at scanned
      have wide := scanned.1.1
      have absent := scanned.1.2
      rcases wordProgress wide viable with hit | ⟨child, possible, cv⟩
      · simp [hit] at absent
      obtain ⟨a, b, op, keep, ha, legal, eval⟩ := possible
      have ⟨less, cm⟩ := childStateData eval masked
      have slowOpen : ∀ tt, dagClose mask goal chart cut sample inlineDepth child tt = false :=
        fun tt => dagCloseOpen goalMask chartOK cutSound inlineDepth child tt cm cv
      have r := dagChildAt ok ha legal eval goalMask cv nd
        (dagLocalNoPartOpen goalMask chartOK cm cv (cutSound _ cv)) slowOpen
      have below : child.1 < cap := sFuel ▸ less
      obtain ⟨_, k', t', fits, clive⟩ := cv
      obtain ⟨j, dest, bound, restore, fuelEq, tail⟩ := dagLinkedP r clive
      exact ih child.1 below j dest bound restore fuelEq k' t' fits tail

theorem lowerDag {mask goal : Nat} {fuel inlineDepth count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {links : Nat → Option (Nat → Option Nat)}
    {sample : (Nat × Nat)} {rootTags : List (Nat × (Nat × Nat))} {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × List Nat × Nat × Nat)}
    (goalMask : Masked mask goal) (proper : properWord mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK mask goal c)
    (stockMasked : ∀ w ∈ stock, Masked mask w) (stockNd : stock.Nodup)
    (known : Known bounds) (submasks : ∀ b ∈ bounds, mask &&& b.1 = b.1)
    (rootCheck : dagCheckRoots mask goal chart (dagKnownCloses goal bounds) sample rootTags inlineDepth
      (dagRef count (dagTrace mask stock fuel forest) links 0)
      stock fuel = true)
    (nodeCheck : treeBlock 0 count (dagCheckNode mask goal chart (dagKnownCloses goal bounds)
      inlineDepth count (dagTrace mask stock fuel forest) links sample tags) = true) :
    Lower mask stock goal (fuel + 1) := by
  intro values build hit
  by_contra! small
  obtain ⟨k, t, S, hk, live, sub⟩ := extractWordLive stockMasked build hit proper
  have included : S ⊆ stock.toFinset := fun w hw => List.mem_toFinset.mpr (sub w hw)
  obtain ⟨token, tokenBound, eq⟩ := rootToken stock S
  rw [Finset.inter_eq_right.mpr included] at eq
  let state := rootState stock fuel token
  have eq' : state.2.1.toFinset = S := eq
  have v : WordViable mask goal state := by
    refine ⟨(rootWordSublist stock token).nodup stockNd, k, t, ?_, ?_⟩
    · change k ≤ fuel
      omega
    · rwa [eq']
  have cutOpen (s : (Nat × List Nat × List (Nat × Nat × Nat))) (h : WordViable mask goal s) :
      dagKnownCloses goal bounds s = false := by
    rw [dagKnownClosesEq]
    exact knownClosesSound known submasks h
  have stateMask : ∀ w ∈ state.2.1, Masked mask w :=
    fun w hw => stockMasked w ((rootWordSublist stock token).mem hw)
  have openRoot := dagLocalOpen goalMask chartOK stateMask v (cutOpen _ v)
  have closeOpen := dagCloseOpen (sample := sample) goalMask chartOK cutOpen inlineDepth state
    (dagUnzipTags (dagTagRoot rootTags token)) stateMask v
  have checked := treeBlock_at rootCheck (Nat.zero_le token) (by simpa using tokenBound)
  change (dagLocal mask goal chart (dagKnownCloses goal bounds) state ||
    dagRef count (dagTrace mask stock fuel forest) links 0 token state ||
    dagClose mask goal chart (dagKnownCloses goal bounds) sample inlineDepth state
      (dagUnzipTags (dagTagRoot rootTags token))) = true at checked
  simp only [openRoot, closeOpen, Bool.false_or, Bool.or_false] at checked
  have finish := dagAllNodes goalMask chartOK cutOpen nodeCheck
  have fits : k ≤ fuel := by omega
  have still : LiveWord mask goal k t state.2.1.toFinset := by rwa [eq']
  obtain ⟨i, s, hi, restore, cap, plan⟩ := dagLinked checked still
  exact finish fuel i s hi restore cap k t fits plan

def dagLookupLinksChunk (indexTree : ChunkTree) (indexDepth indexChunkBits indexWidth sizeBits : Nat)
    (dataTree : ChunkTree) (dataDepth dataChunkBits tokenBits destinationBits trials : Nat) :
    Nat → Option (Nat → Option Nat) := fun parent =>
  dagForceWord (chunkUnpack indexTree indexDepth indexChunkBits indexWidth parent) (fun entry =>
    dagForceWord (entry &&& ((1 <<< sizeBits) - 1)) (fun size =>
      if Nat.beq size 0 then none
      else
        dagForceWord (entry >>> sizeBits) (fun offset =>
          dagForceWord (offset + size) (fun hi0 =>
            let width := tokenBits + destinationBits
            let tmask := (1 <<< tokenBits) - 1
            some (fun token =>
              dagForceWord token (fun token =>
                (Nat.rec (motive := fun _ => Nat → Nat → Option Nat) (fun _ _ => none)
                  (fun _ next lo hi =>
                    if Nat.blt lo hi then
                      dagForceWord ((lo + hi) >>> 1) (fun mid =>
                        dagForceWord (chunkUnpack dataTree dataDepth dataChunkBits width mid) (fun code =>
                          dagForceWord (code &&& tmask) (fun key =>
                            if Nat.beq token key then some (code >>> tokenBits)
                            else if Nat.blt token key then next lo mid
                            else dagForceWord (mid + 1) (fun mid1 => next mid1 hi))))
                    else none) trials) offset hi0))))))

def dagLookupLinks (index data indexWidth sizeBits tokenBits destinationBits trials : Nat) :
    Nat → Option (Nat → Option Nat) := fun parent =>
  dagForceWord (unpack index indexWidth parent) (fun entry =>
    dagForceWord (entry &&& ((1 <<< sizeBits) - 1)) (fun size =>
      if Nat.beq size 0 then none
      else
        dagForceWord (entry >>> sizeBits) (fun offset =>
          dagForceWord (offset + size) (fun hi0 =>
            let width := tokenBits + destinationBits
            let tmask := (1 <<< tokenBits) - 1
            some (fun token =>
              dagForceWord token (fun token =>
                (Nat.rec (motive := fun _ => Nat → Nat → Option Nat) (fun _ _ => none)
                  (fun _ next lo hi =>
                    if Nat.blt lo hi then
                      dagForceWord ((lo + hi) >>> 1) (fun mid =>
                        dagForceWord (unpack data width mid) (fun code =>
                          dagForceWord (code &&& tmask) (fun key =>
                            if Nat.beq token key then some (code >>> tokenBits)
                            else if Nat.blt token key then next lo mid
                            else dagForceWord (mid + 1) (fun mid1 => next mid1 hi))))
                    else none) trials) offset hi0))))))

theorem stockMaskedOfCheck {mask : Nat} {stock : List Nat}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, Masked mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)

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


theorem promiseLowerStock {mask goal min : Nat} {raw stock : List Nat}
    (sub : raw.all (fun w => w == 0 || w == mask || stock.contains w) = true)
    (bound : Lower mask stock goal min) : Lower mask raw goal min := by
  have hs : ∀ w ∈ raw, AvailableWord mask stock w := by
    intro w hw
    have h := List.all_eq_true.mp sub w hw
    simp only [Bool.or_eq_true, beq_iff_eq, List.contains_iff_mem] at h
    rcases h with (rfl | rfl) | h
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr h)
  intro values built available
  exact bound values (buildsWeaken hs built) (availableWeaken (by
    intro w hw
    rcases List.mem_append.mp hw with h | h
    · exact Or.inr (Or.inr (List.mem_append_left _ h))
    · exact availableWeaken (fun x hx => Or.inr (Or.inr (List.mem_append_right _ hx))) (hs w h)
  ) available)

def twoLitPairs : List (Fin 6 × Fin 6) :=
  [(0,0),(0,1),(0,2),(0,3),(0,4),(0,5),
   (1,1),(1,2),(1,3),(1,4),(1,5),
   (2,2),(2,3),(2,4),(2,5),
   (3,3),(3,4),(3,5),
   (4,4),(4,5),
   (5,5)]

theorem twoLitLower (raw : List (BitVec 21)) (goal : BitVec 21) (M : ℕ)
    (hRaw : ∀ r : Fin 21,
      raw.map (fun w => w.getLsbD r.val) =
        List.ofFn (fun k : Fin 6 =>
          let p := twoLitPairs.getD r.val (0, 0)
          decide (k = p.1 ∨ k = p.2)))
    (hGoal : ∀ r : Fin 21,
      goal.getLsbD r.val =
        let p := twoLitPairs.getD r.val (0, 0)
        M.testBit (6 * min p.1.val p.2.val + max p.1.val p.2.val))
    {lb budget : Nat}
    (claim : Lower (fullMask 21) (raw.map BitVec.toNat) goal.toNat lb)
    (hbudget : budget < lb) :
    ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ budget ∧
      ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
        M.testBit (6 * min i.val j.val + max i.val j.val)) := by
  rintro ⟨C, hfan, hsize, hev⟩
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates hfan
  let eb := C.gates.foldl hcsStep raw
  have same : eb.getD C.output 0 = goal := by
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    let r : Fin 21 := ⟨j, hj⟩
    let p := twoLitPairs.getD j (0, 0)
    have hbank := hRaw r
    have hfg := hGoal r
    have hbits := hcsFoldBits raw r C.gates hfan
    have hevj := hev p.1 p.2
    change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
      (List.ofFn fun k : Fin 6 => decide (k = p.1 ∨ k = p.2))).getD C.output false =
      M.testBit (6 * min p.1.val p.2.val + max p.1.val p.2.val) at hevj
    rw [← hbank, ← hbits] at hevj
    rw [hfg, ← hevj, ← hcsGetDBit]
  have av : AvailableWord (fullMask 21) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length ≤ budget := hsize
  omega


def s0Mask : Nat := 0x814b
def s0Goal : Nat := 0x101
def s0Stock : List Nat := [0xb, 0x142, 0x8108]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0Stock, 4, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8, 1, 3, 6, 15, 15, 15, 15, 15, 15, 15, 15, 15], rfl⟩
def s0Sample : (Nat × Nat) := (0x7a0c81a028780c018020, 8)
def s0RootTags := dagTagBases s0Stock 0xf0f00f 0xaa5533 8
def s0Data : Nat → Nat × Nat := fun i => decodeNode 1 4 0xc i
def s0Links : Nat → Option (Nat → Option Nat) := dagLookupLinks 0x9 0x6 2 1 3 1 2
def s0Tags := dagTraceTags s0Mask 8 s0RootTags 3 s0Data
def s0States := dagTrace s0Mask s0Stock 3 s0Data
def s0Check := dagCheckNode s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) 0 1 s0States s0Links s0Sample s0Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Sample s0RootTags 0 (dagRef 1 s0States s0Links 0) s0Stock 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block0 : treeBlock 0 1 s0Check = true := by decide +kernel
theorem s0Blocks : treeBlock 0 1 s0Check = true := s0Block0
theorem s0Known : Known s0Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Lower : Lower s0Mask s0Stock s0Goal 4 := by
  apply lowerDag (bounds := s0Cuts) _ _ _ _ _ s0Known _ s0Roots s0Blocks
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s0Stock; decide +kernel
  · intro b h; cases h

def s1Mask : Nat := 0x99cf
def s1Goal : Nat := 0x1985
def s1Stock : List Nat := [0xf, 0x1c2, 0x1884, 0x9108]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1Stock, 5, s1Goal)
def s1Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact]
def s1Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 7, 8, 11, 12, 12, 12, 12, 12, 12, 12, 1, 3, 6, 15, 15, 15, 15, 15, 15, 15, 15, 15], rfl⟩
def s1Sample : (Nat × Nat) := (0x7b0cc1b02c7accb1ac2b7a0c81a02879cc719c27788c218822780c018020, 24)
def s1RootTags := dagTagBases s1Stock 0xf0f000ff0ff000ff000000ff 0xaaaaaa000000555555333333 24
def s1Data : Nat → Nat × Nat := fun _ => (0, 0)
def s1Links : Nat → Option (Nat → Option Nat) := fun _ => none
def s1Tags := dagTraceTags s1Mask 24 s1RootTags 4 s1Data
def s1States := dagTrace s1Mask s1Stock 4 s1Data
def s1Check := dagCheckNode s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) 0 0 s1States s1Links s1Sample s1Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Roots : dagCheckRoots s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) s1Sample s1RootTags 0 (dagRef 0 s1States s1Links 0) s1Stock 4 = true := by decide +kernel
theorem s1Blocks : treeBlock 0 0 s1Check = true := rfl
theorem s1Known : Known s1Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s0Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Lower : Lower s1Mask s1Stock s1Goal 5 := by
  apply lowerDag (bounds := s1Cuts) _ _ _ _ _ s1Known _ s1Roots s1Blocks
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s1Stock; decide +kernel
  · simp only [s1Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl; decide +kernel

def s2Mask : Nat := 0x12d82d
def s2Goal : Nat := 0x1825
def s2Stock : List Nat := [0x2d, 0x5804, 0x29008, 0x124020]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2Stock, 5, s2Goal)
def s2Cuts : List (Nat × List Nat × Nat × Nat) := []
def s2Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 5, 11, 12, 12, 12, 12, 12, 12, 12, 12, 3, 14, 15, 17, 20, 20, 20, 20, 20, 20, 20, 20], rfl⟩
def s2Sample : (Nat × Nat) := (0x28c8b1ec7306ca2e2b7adcb1ae85895e571465a0a22789c218a80881e070060, 25)
def s2RootTags := dagTagBases s2Stock 0x3e007c00003ff07c0007fff 0xd6b5ad35ad6b4421084108421 25
def s2Data : Nat → Nat × Nat := fun i => decodeNode 1 5 0x1e i
def s2Links : Nat → Option (Nat → Option Nat) := dagLookupLinks 0x9 0xf 2 1 4 1 2
def s2Tags := dagTraceTags s2Mask 25 s2RootTags 4 s2Data
def s2States := dagTrace s2Mask s2Stock 4 s2Data
def s2Check := dagCheckNode s2Mask s2Goal s2Chart (dagKnownCloses s2Goal s2Cuts) 0 1 s2States s2Links s2Sample s2Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Roots : dagCheckRoots s2Mask s2Goal s2Chart (dagKnownCloses s2Goal s2Cuts) s2Sample s2RootTags 0 (dagRef 1 s2States s2Links 0) s2Stock 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block0 : treeBlock 0 1 s2Check = true := by decide +kernel
theorem s2Blocks : treeBlock 0 1 s2Check = true := s2Block0
theorem s2Known : Known s2Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Lower : Lower s2Mask s2Stock s2Goal 5 := by
  apply lowerDag (bounds := s2Cuts) _ _ _ _ _ s2Known _ s2Roots s2Blocks
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s2Stock; decide +kernel
  · intro b h; cases h

def s3Mask : Nat := 0x5835b
def s3Goal : Nat := 0x10111
def s3Stock : List Nat := [0x1b, 0x342, 0x18108, 0x50210]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3Stock, 6, s3Goal)
def s3Cuts : List (Nat × List Nat × Nat × Nat) := []
def s3Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 4, 8, 16, 16, 16, 16, 16, 16, 16, 16, 16, 1, 3, 6, 9, 15, 18, 18, 18, 18, 18, 18, 18], rfl⟩
def s3Sample : (Nat × Nat) := (0x941f04c0d01c030921e84a0c81a028911e4490c419024901e0480c018020, 24)
def s3RootTags := dagTagBases s3Stock 0xfc0fc0fff00003f000000fff 0xa28a2849249234d34d0c30c3 24
def s3Data : Nat → Nat × Nat := fun i => decodeNode 1 5 0x1e i
def s3Links : Nat → Option (Nat → Option Nat) := dagLookupLinks 0x9 0xf 2 1 4 1 2
def s3Tags := dagTraceTags s3Mask 24 s3RootTags 5 s3Data
def s3States := dagTrace s3Mask s3Stock 5 s3Data
def s3Check := dagCheckNode s3Mask s3Goal s3Chart (dagKnownCloses s3Goal s3Cuts) 0 1 s3States s3Links s3Sample s3Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Roots : dagCheckRoots s3Mask s3Goal s3Chart (dagKnownCloses s3Goal s3Cuts) s3Sample s3RootTags 0 (dagRef 1 s3States s3Links 0) s3Stock 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block0 : treeBlock 0 1 s3Check = true := by decide +kernel
theorem s3Blocks : treeBlock 0 1 s3Check = true := s3Block0
theorem s3Known : Known s3Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Lower : Lower s3Mask s3Stock s3Goal 6 := by
  apply lowerDag (bounds := s3Cuts) _ _ _ _ _ s3Known _ s3Roots s3Blocks
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s3Stock; decide +kernel
  · intro b h; cases h

def s4Mask : Nat := 0x104ce7
def s4Goal : Nat := 0xca5
def s4Stock : List Nat := [0x27, 0x4c2, 0x4884, 0x104420]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4Stock, 6, s4Goal)
def s4Cuts : List (Nat × List Nat × Nat × Nat) := []
def s4Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 5, 7, 10, 11, 11, 11, 11, 11, 11, 11, 1, 6, 14, 20, 20, 20, 20, 20, 20, 20, 20, 20], rfl⟩
def s4Sample : (Nat × Nat) := (0xa2dcb32c2ba29ca3282aa1dc731c27a15c531425a09c230822a01c030020, 24)
def s4RootTags := dagTagBases s4Stock 0xf0f00f0f0f00ff000000fff 0xcccccc444444333333111111 24
def s4Data : Nat → Nat × Nat := fun i => decodeNode 1 5 0x1e i
def s4Links : Nat → Option (Nat → Option Nat) := dagLookupLinks 0x9 0xf 2 1 4 1 2
def s4Tags := dagTraceTags s4Mask 24 s4RootTags 5 s4Data
def s4States := dagTrace s4Mask s4Stock 5 s4Data
def s4Check := dagCheckNode s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) 0 1 s4States s4Links s4Sample s4Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Roots : dagCheckRoots s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) s4Sample s4RootTags 0 (dagRef 1 s4States s4Links 0) s4Stock 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block0 : treeBlock 0 1 s4Check = true := by decide +kernel
theorem s4Blocks : treeBlock 0 1 s4Check = true := s4Block0
theorem s4Known : Known s4Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Lower : Lower s4Mask s4Stock s4Goal 6 := by
  apply lowerDag (bounds := s4Cuts) _ _ _ _ _ s4Known _ s4Roots s4Blocks
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s4Stock; decide +kernel
  · intro b h; cases h

def s5Mask : Nat := 0x12856b
def s5Goal : Nat := 0x521
def s5Stock : List Nat := [0x2b, 0x542, 0x28108, 0x120420]
def s5Fact : (Nat × List Nat × Nat × Nat) := (s5Mask, s5Stock, 6, s5Goal)
def s5Cuts : List (Nat × List Nat × Nat × Nat) := []
def s5Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 8, 10, 10, 10, 10, 10, 10, 10, 10, 10, 1, 3, 6, 15, 17, 20, 20, 20, 20, 20, 20, 20], rfl⟩
def s5Sample : (Nat × Nat) := (0xa2a2a7a8ca1a82aa22287a0c81a028a1625794c519425a0220780c018020, 24)
def s5RootTags := dagTagBases s5Stock 0xfc0fc003f000fff000000fff 0xc30c3069a69a1451450c30c3 24
def s5Data : Nat → Nat × Nat := fun i => decodeNode 1 5 0x1e i
def s5Links : Nat → Option (Nat → Option Nat) := dagLookupLinks 0x9 0xf 2 1 4 1 2
def s5Tags := dagTraceTags s5Mask 24 s5RootTags 5 s5Data
def s5States := dagTrace s5Mask s5Stock 5 s5Data
def s5Check := dagCheckNode s5Mask s5Goal s5Chart (dagKnownCloses s5Goal s5Cuts) 0 1 s5States s5Links s5Sample s5Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Roots : dagCheckRoots s5Mask s5Goal s5Chart (dagKnownCloses s5Goal s5Cuts) s5Sample s5RootTags 0 (dagRef 1 s5States s5Links 0) s5Stock 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Block0 : treeBlock 0 1 s5Check = true := by decide +kernel
theorem s5Blocks : treeBlock 0 1 s5Check = true := s5Block0
theorem s5Known : Known s5Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Lower : Lower s5Mask s5Stock s5Goal 6 := by
  apply lowerDag (bounds := s5Cuts) _ _ _ _ _ s5Known _ s5Roots s5Blocks
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s5Stock; decide +kernel
  · intro b h; cases h

def s6Mask : Nat := 0x5bbdf
def s6Goal : Nat := 0x13995
def s6Stock : List Nat := [0x1f, 0x3c2, 0x3884, 0x19108, 0x52210]
def s6Fact : (Nat × List Nat × Nat × Nat) := (s6Mask, s6Stock, 7, s6Goal)
def s6Cuts : List (Nat × List Nat × Nat × Nat) := [s3Fact]
def s6Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 4, 7, 8, 11, 12, 13, 16, 16, 16, 16, 1, 3, 6, 9, 15, 18, 18, 18, 18, 18, 18, 18], rfl⟩
def s6Sample : (Nat × Nat) := (0x941f04c0d01c030935ed4b4cd1b42d931ec4b0cc1b02c92deb4accb1ac2b921e84a0c81a02891de749cc719c27911e4490c419024909e2488c218822901e0480c018020, 54)
def s6RootTags := dagTagBases s6Stock 0x3ffc000003f000fc0fc0fc0000000ffffc0fc0fc0000000fff00000000000003ffff 0x28a28a28a28a2849249249249248000000000000034d34d34d34d3430c30c30c30c3 54
def s6Data : Nat → Nat × Nat := fun _ => (0, 0)
def s6Links : Nat → Option (Nat → Option Nat) := fun _ => none
def s6Tags := dagTraceTags s6Mask 54 s6RootTags 6 s6Data
def s6States := dagTrace s6Mask s6Stock 6 s6Data
def s6Check := dagCheckNode s6Mask s6Goal s6Chart (dagKnownCloses s6Goal s6Cuts) 0 0 s6States s6Links s6Sample s6Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Roots : dagCheckRoots s6Mask s6Goal s6Chart (dagKnownCloses s6Goal s6Cuts) s6Sample s6RootTags 0 (dagRef 0 s6States s6Links 0) s6Stock 6 = true := by decide +kernel
theorem s6Blocks : treeBlock 0 0 s6Check = true := rfl
theorem s6Known : Known s6Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s3Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Lower : Lower s6Mask s6Stock s6Goal 7 := by
  apply lowerDag (bounds := s6Cuts) _ _ _ _ _ s6Known _ s6Roots s6Blocks
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s6Stock; decide +kernel
  · simp only [s6Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl; decide +kernel

def s7Mask : Nat := 0x1c6ef7
def s7Goal : Nat := 0x2cb5
def s7Stock : List Nat := [0x37, 0x6c2, 0x6884, 0xc2210, 0x184420]
def s7Fact : (Nat × List Nat × Nat × Nat) := (s7Mask, s7Stock, 7, s7Goal)
def s7Cuts : List (Nat × List Nat × Nat × Nat) := [s4Fact]
def s7Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 4, 5, 7, 10, 11, 13, 13, 13, 13, 13, 1, 6, 9, 14, 18, 19, 20, 20, 20, 20, 20, 20], rfl⟩
def s7Sample : (Nat × Nat) := (0xa366d935cd4b4cd0b68b9ae4b72d2b32c2ba2a6a929ca4a8ca0aa8799e4771d2731c27a1665915c5494c509684992447112431024a0a62909c2488c208a80982407012030020, 56)
def s7RootTags := dagTagBases s7Stock 0x3f80fe00000fe0000001fc000fffc07f0003f800003fff00000000000000fffffff 0xd1a3468d1a346868d1a3468d1a34102040810204080e1c3870e1c38702040810204081 56
def s7Data : Nat → Nat × Nat := fun i => decodeNode 4 14 0x6a84e71378429107841d104866c16804d410204170 i
def s7Links : Nat → Option (Nat → Option Nat) := dagLookupLinks 0xc0c0c0c0c0c0c0c0c0c0c01b01 0x49b2daa36828e793788d480a5c1e60754121020017 8 4 10 4 5
def s7Tags := dagTraceTags s7Mask 56 s7RootTags 6 s7Data
def s7States := dagTrace s7Mask s7Stock 6 s7Data
def s7Check := dagCheckNode s7Mask s7Goal s7Chart (dagKnownCloses s7Goal s7Cuts) 0 12 s7States s7Links s7Sample s7Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Roots : dagCheckRoots s7Mask s7Goal s7Chart (dagKnownCloses s7Goal s7Cuts) s7Sample s7RootTags 0 (dagRef 12 s7States s7Links 0) s7Stock 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Block0 : treeBlock 0 12 s7Check = true := by decide +kernel
theorem s7Blocks : treeBlock 0 12 s7Check = true := s7Block0
theorem s7Known : Known s7Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s4Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Lower : Lower s7Mask s7Stock s7Goal 7 := by
  apply lowerDag (bounds := s7Cuts) _ _ _ _ _ s7Known _ s7Roots s7Blocks
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s7Stock; decide +kernel
  · simp only [s7Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl; decide +kernel

def s8Mask : Nat := 0x1ff83d
def s8Goal : Nat := 0x13835
def s8Stock : List Nat := [0x3d, 0x7804, 0x39008, 0xd2010, 0x1a4020]
def s8Fact : (Nat × List Nat × Nat × Nat) := (s8Mask, s8Stock, 7, s8Goal)
def s8Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact]
def s8Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 4, 5, 11, 12, 13, 16, 16, 16, 16, 16, 3, 14, 15, 17, 18, 19, 20, 20, 20, 20, 20, 20], rfl⟩
def s8Sample : (Nat × Nat) := (0xa4270942307c1d01c28d9b64d8b5ed7346da326c9322c7b1cc1b28b9ae4b8adeb72c6ba166591625795c51968499244891e471064a0a6290a22789c218a8098240881e070060, 56)
def s8RootTags := dagTagBases s8Stock 0xfe00000fffc00001fc000fe03f80000000001fffff0003f800000000fffffff 0xd5ab56ad5ab56a60c183060c18301a3468d1a3468d0408102040810202040810204081 56
def s8Data : Nat → Nat × Nat := fun i => decodeNode 1 6 0x3e i
def s8Links : Nat → Option (Nat → Option Nat) := dagLookupLinks 0x9 0x1f 2 1 5 1 2
def s8Tags := dagTraceTags s8Mask 56 s8RootTags 6 s8Data
def s8States := dagTrace s8Mask s8Stock 6 s8Data
def s8Check := dagCheckNode s8Mask s8Goal s8Chart (dagKnownCloses s8Goal s8Cuts) 0 1 s8States s8Links s8Sample s8Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Roots : dagCheckRoots s8Mask s8Goal s8Chart (dagKnownCloses s8Goal s8Cuts) s8Sample s8RootTags 0 (dagRef 1 s8States s8Links 0) s8Stock 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Block0 : treeBlock 0 1 s8Check = true := by decide +kernel
theorem s8Blocks : treeBlock 0 1 s8Check = true := s8Block0
theorem s8Known : Known s8Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s2Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Lower : Lower s8Mask s8Stock s8Goal 7 := by
  apply lowerDag (bounds := s8Cuts) _ _ _ _ _ s8Known _ s8Roots s8Blocks
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s8Stock; decide +kernel
  · simp only [s8Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl; decide +kernel

def s9Mask : Nat := 0x1fffc0
def s9Goal : Nat := 0x13d80
def s9Stock : List Nat := [0x7c0, 0x7880, 0x39100, 0xd2200, 0x1a4400]
def s9Fact : (Nat × List Nat × Nat × Nat) := (s9Mask, s9Stock, 7, s9Goal)
def s9Cuts : List (Nat × List Nat × Nat × Nat) := []
def s9Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[7, 8, 10, 11, 12, 13, 16, 16, 16, 16, 16, 16, 6, 9, 14, 15, 17, 18, 19, 20, 20, 20, 20, 20], rfl⟩
def s9Sample : (Nat × Nat) := (0xa4270942307c1d04c0d0a366d9362d7b5cd4b4cda326c9322c7b1cc4b0cca2e6b92e2b7adcb4accba2a6a92a2a7a9ca4a8caa2268922287a1c84a0c8a1e6791e2779dc749cc7, 56)
def s9RootTags := dagTagBases s9Stock 0xff0000ffff0000000000ff00ff0000ff0000ffffff0000ff00000000ffffff 0xd4d4d4d4d4d4d462626262626262181818181818180404040404040403030303030303 56
def s9Data : Nat → Nat × Nat := fun i => decodeNode 3 13 0x70136c73920f8 i
def s9Links : Nat → Option (Nat → Option Nat) := dagLookupLinks 0x148b4c1 0xe6c6e01ce536c01f 5 2 10 3 3
def s9Tags := dagTraceTags s9Mask 56 s9RootTags 6 s9Data
def s9States := dagTrace s9Mask s9Stock 6 s9Data
def s9Check := dagCheckNode s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) 0 4 s9States s9Links s9Sample s9Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Roots : dagCheckRoots s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) s9Sample s9RootTags 0 (dagRef 4 s9States s9Links 0) s9Stock 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block0 : treeBlock 0 4 s9Check = true := by decide +kernel
theorem s9Blocks : treeBlock 0 4 s9Check = true := s9Block0
theorem s9Known : Known s9Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Lower : Lower s9Mask s9Stock s9Goal 7 := by
  apply lowerDag (bounds := s9Cuts) _ _ _ _ _ s9Known _ s9Roots s9Blocks
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s9Stock; decide +kernel
  · intro b h; cases h

def s10Mask : Nat := 0x1f877b
def s10Goal : Nat := 0x10531
def s10Stock : List Nat := [0x3b, 0x742, 0x38108, 0xd0210, 0x1a0420]
def s10Fact : (Nat × List Nat × Nat × Nat) := (s10Mask, s10Stock, 8, s10Goal)
def s10Cuts : List (Nat × List Nat × Nat × Nat) := [s3Fact, s5Fact]
def s10Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 4, 5, 8, 10, 16, 16, 16, 16, 16, 16, 16, 1, 3, 6, 9, 15, 17, 18, 19, 20, 20, 20, 20], rfl⟩
def s10Sample : (Nat × Nat) := (0xa4270942307c130340700c28a9aa4a8a9ea4a8ca1a82aa2268922287a128320680a28599645895e5494c519425a12649122479124310640928098240881e0480c018020, 54)
def s10RootTags := dagTagBases s10Stock 0x1ff007fc0000ff8000000ff803fe00ff8000000007fffe00000000000007ffffff 0x341a0d068341a06432190c8643206432190c86432068341a0d0683406030180c0603 54
def s10Data : Nat → Nat × Nat := fun i => decodeNode 4 13 0x36a2e911a88a443c2121d00b5041021f0 i
def s10Links : Nat → Option (Nat → Option Nat) := dagLookupLinks 0xa0a0a0a0a0a0a0a0a01901 0x276a7a08749351c6ac2950f204841001f 8 4 9 4 5
def s10Tags := dagTraceTags s10Mask 54 s10RootTags 7 s10Data
def s10States := dagTrace s10Mask s10Stock 7 s10Data
def s10Check := dagCheckNode s10Mask s10Goal s10Chart (dagKnownCloses s10Goal s10Cuts) 0 10 s10States s10Links s10Sample s10Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Roots : dagCheckRoots s10Mask s10Goal s10Chart (dagKnownCloses s10Goal s10Cuts) s10Sample s10RootTags 0 (dagRef 10 s10States s10Links 0) s10Stock 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block0 : treeBlock 0 10 s10Check = true := by decide +kernel
theorem s10Blocks : treeBlock 0 10 s10Check = true := s10Block0
theorem s10Known : Known s10Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s5Lower) s3Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Lower : Lower s10Mask s10Stock s10Goal 8 := by
  apply lowerDag (bounds := s10Cuts) _ _ _ _ _ s10Known _ s10Roots s10Blocks
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s10Stock; decide +kernel
  · simp only [s10Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def s11Mask : Nat := 0x12ddef
def s11Goal : Nat := 0x1da5
def s11Stock : List Nat := [0x2f, 0x5c2, 0x5884, 0x29108, 0x124420]
def s11Fact : (Nat × List Nat × Nat × Nat) := (s11Mask, s11Stock, 9, s11Goal)
def s11Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s5Fact, s4Fact, s2Fact]
def s11Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 5, 7, 8, 10, 11, 12, 12, 12, 12, 12, 1, 3, 6, 14, 15, 17, 20, 20, 20, 20, 20, 20], rfl⟩
def s11Sample : (Nat × Nat) := (0xa322c7b1cc3306c0b28b8adeb72ccb1ac2ba2a2a7a9ca3286a0aa888a1e8720c81a028a1e2779dc731c6709e85895e5714c519425a0a22789c23086208a80881e0700c018020, 56)
def s11RootTags := dagTagBases s11Stock 0x3f8001fc000fe0007f0000000fffc000fe03f800003ffffe00000000000001fffff 0xd1a3468d1a346864c993264c9932102040810204080a142850a14285060c183060c183 56
def s11Data : Nat → Nat × Nat := fun i => decodeNode 8 18 0x1ca0396281e8a68228288937220e8846a5f0087c071d9a8653a194e8643d164104f39130284b070d9a92f9c0b01c269c091b0220f0843220ce080321fce07db61d6a877381d9d86db61b0a86e6c1b9d069b41a0f068f4193a0641019a086280189f05db4179d85a75166c458ea163a0581e1668059b4156d851a9143785338140d04c28130704e75120a84812120404b40111004675103d840dd10048426c109d83a750e6a839a00e9d836750d6d834350d68036760b9d42db60b6a42ce50b3782c360b0782cd40b10028340a0a02b40097002676089c421b50869820de080d82029080a0201e080742012086d81cde070d41c32070781c1d070481f38076a819a9060a4181e060481a6c06680183c0504015aa046a410f5043a810dd040c8102904098101e040481011049b011a004350133c030d00c1c039c80a70026d409aa026a408f5023c808ea023740835020480a6c0268008d4020200a77019d80675016dc05b6016ac05a9013dc04f3013ac04df013780437010d40433010c8042b010a8041f01078041d0104c04120103c073901ce0066c0168004d501350040901020041f00 i
def s11Links : Nat → Option (Nat → Option Nat) := dagLookupLinks 0x95812b025604ac095812b025604ac095812b025604ac095812b025604ac095812b025604ac095812b025604ac095812b025604a8195012a025404a8095012906500c9c1930326024c04980930126024c04980928325024a0490191831b22340c6418c811902300c5c18b8117022e045c08b0316022c044c38981130226044c0890311062204440888111022204440888111022204440880310021e0c38187010e0218142c185810b0216042c085810b0216042c085030a02120c2408481070a0e041c0838107020e041c0830306020c041418203040208041008201040208041008201040208041008201040208041008201040208041008201030606040c08181030206040c0800700020003fc17f80ff01fe03f817f00fd05fa03f017e00fb05f01bacd7016de09a4633c36216c0117a1aec25b88ab31521278b4d869519261228945008220f249e40361a690cce1160f269644248410ccf1806213c0300001 0x2e81cb8042dcdcb0042bc10ae042e5b4b1072b66cb7682e4e5b5352d029b807ad812a6022d828b5372d0dcb43a2cc10b36a6b1a0b2022c410b1072c028af0a2b81cb06a2bce8ae3a2b4dcad3d2aa6ca9022b010ab392a828a9072a1a9a56829008a79c29810a60729670a46c244e9a30f1f830a1ce17a6c9b6d675aa496825ce98d37900d4a20c9cc1e6f075a8122c0227f384868240e98c378fcd47a0d6803272079b81d69048ac089ba0269a89cce1766c9e6da75aa5168258e93d351b435860a5dc1e68048a0088a371c434760a16b389b9da626c9a6da38dd89370f0d4840d6642a670489c08979d259b4950f19010943d24ce892042468290a023e7c8e6d194286304163388d9da3275509b22db18768228ea893a20c35750aa201e25021b5c0866d20b387a9d53e6c856da11a9476820cde3a351e42a6c074c408810d200287f071fa754e9b0e4d47d0a9f0127b041eb40791015f38789d5d26c773d9c4e97637518d475048e00854ce1ce76729d5366c716a9c1a065074dc0853ce1be766e9d5326c6d6d9ada036351b035300214b386a9d9a6754b9b1a1b6676a515a06639594de6235190366307904086110180345f0a17b405d7012b385c9d96e715a6d565a64468160de353515c36560a55428540794c1d5204890084ace145b64368140de343513c354e0c9341e4c0752c1223021126c496a921a943680ccd4470a5181e450488808420f10410359b101aa3f6a4d1a03e3d4f4ea3c374ccd43b0c8e82939098e01e37048d81121020cb3c310d0c01c2f9c8ba70249b0b5b52c6a8ada923680a8f5293c8a0ea2737488d4260d4941221020233907ce082771f9d87a75069b075b71c6d86dab1a6a415a0193dc60f3173ac58df1537810d5033505037130d44833110c8402b0f0a8381f0d078301d0b04c28120903c080901020001f 15 6 10 8 7
def s11Tags := dagTraceTags s11Mask 56 s11RootTags 8 s11Data
def s11States := dagTrace s11Mask s11Stock 8 s11Data
def s11Check := dagCheckNode s11Mask s11Goal s11Chart (dagKnownCloses s11Goal s11Cuts) 0 187 s11States s11Links s11Sample s11Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Roots : dagCheckRoots s11Mask s11Goal s11Chart (dagKnownCloses s11Goal s11Cuts) s11Sample s11RootTags 0 (dagRef 187 s11States s11Links 0) s11Stock 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block0 : treeBlock 0 32 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block32 : treeBlock 32 32 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block64 : treeBlock 64 32 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block96 : treeBlock 96 32 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block128 : treeBlock 128 32 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block160 : treeBlock 160 27 s11Check = true := by decide +kernel
theorem s11Blocks : treeBlock 0 187 s11Check = true := (@treeBlock_merge 0 96 91 s11Check (@treeBlock_merge 0 32 64 s11Check s11Block0 (@treeBlock_merge 32 32 32 s11Check s11Block32 s11Block64)) (@treeBlock_merge 96 32 59 s11Check s11Block96 (@treeBlock_merge 128 32 27 s11Check s11Block128 s11Block160)))
theorem s11Known : Known s11Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s2Lower) s4Lower) s5Lower) s0Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Lower : Lower s11Mask s11Stock s11Goal 9 := by
  apply lowerDag (bounds := s11Cuts) _ _ _ _ _ s11Known _ s11Roots s11Blocks
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s11Stock; decide +kernel
  · simp only [s11Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel


def sFullMask : Nat := 0x1fffff
def sFullGoal : Nat := 0x13db5
def sFullStock : List Nat := [0x3f, 0x7c2, 0x7884, 0x39108, 0xd2210, 0x1a4420]
def sFullFact : (Nat × List Nat × Nat × Nat) := (sFullMask, sFullStock, 11, sFullGoal)
def sFullCuts : List (Nat × List Nat × Nat × Nat) := [s11Fact, s3Fact, s4Fact, s10Fact, s9Fact, s7Fact, s0Fact, s8Fact, s5Fact, s2Fact]
def sFullChart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 4, 5, 7, 8, 10, 11, 12, 13, 16, 16, 1, 3, 6, 9, 14, 15, 17, 18, 19, 20, 20, 20], rfl⟩
def sFullSample : (Nat × Nat) := (0xa4270942307c1d04c0d01c030a366d9362d7b5cd4b4cd1b42da326c9322c7b1cc4b0cc1b02ca2e6b92e2b7adcb4accb1ac2ba2a6a92a2a7a9ca4a8ca1a82aa2268922287a1c84a0c81a028a1e6791e2779dc749cc719c27a166591625795c5494c519425a126491224791c4490c419024a0a6290a22789c2488c218822a026090220781c0480c018020, 110)
def sFullRootTags := dagTagBases sFullStock 0xffc00003ff00000003ffffc000000000000003ff00000ffc00ffc00003ff000000000000000fffffffc00003ff00000ffc000000000000fffffffc000000000000000000000000000ffffffffff 0xd4350d4350d4350d4350d4350d4188621886218862188621886218818862188621886218862188621881004010040100401004010040100340d0340d0340d0340d0340d0340300c0300c0300c0300c0300c03 110
def sFullDataTree : ChunkTree := (.node (.node (.node (.node (.leaf 0x9c01613002c2000583600b0680160a802c14005c0c00a51a014a30029380051cc00a21a0144040287580504d00a0820140a80280e80501200a4ea0129cc025390049c10093640126ac024d48049010091e60123ac024738048df0091bc0121040241a8048330090560120a80241380481f00903c0120740240980481200901e013020021a1004282008500010708020da8041a90081ea0103a40206f0040480080820100d40201480402800803c0100740200900440400868200ecfc01d9f003a7600738200e6dc01cdb0039a90071fe00e3dc01c798038e90071be00e37801c1f80383e00706e00e0d401c1980382900703e00e07801c0e80381300702400e03c01d9c803b380074ec00c6dc018db0031b50061ee00c3a40186f8030db00606e00c0d40181480301f00603c00c06c0180980301200601e00cce0018d08031a000668400aa0c01541002a8100538400a6d4014d48029020051e800a3a80146f00284800508200a0d40141500281e00503a00a04401408002c040054d800a6800159f80227600437e0086dc010db0021b50043660084040107b8020f60041d200837c0106e80203f00407c0080dc0101a80203300405200807c0100f00201b00402600804801008802339004670008684010d00020d4004810006d0800d41001a810033840066d400cd48018f50031bc00610800c2000183400305400607800c0e0018120038080069b000cd00018d400367e004cf80093b0011c100237e0046dc008db0011b50023660044040087f0010f70021ec0043a40086f8010dd0020820040fc0081b80103300205200407c0080d801013002024004ce40099c0011a100234000435000804801008002684002a0c00541000a810014fe00270c004e10009b50013560026a4004818008ff0011ea0023ac004738008df0011bc00210c0042080083f00106a0020ac0041500082700103e0020780040e80081300102400203c00602800c040014da0029b0004d00008d50011a80020240040400083f000) (.leaf 0x36a0306ac060d380c0ea0181d003007c0600f00c01b018342030680061a700bb4201768002ea0805d4080ba7d01739c02e70805ce080b9c001736a02e6a405c8080b8fd0171ea02e37805e6800bb4201650602c9fc058e180b1c201636a02c6ac058d480b1030161fe02c3d40587580b0e70161be02c37805a0280b40401669a02a7040542000a83601506802a0a00540f00a81c015686028d08051a080a33f014506028a080514080a27f0144ee0289cc050e180a1c201436e0286ac050d480a1030141fe0283dc0507980a0eb0141ce02837c0506f00a043014082028ce40519c00a40e01369c026d3404da6009a8e01351a02673804ce08099a90132020263a404c6f00984e01309a02613004c25009841013670026d08049418092810124fe02470c048e08091030122040243d4048758090df0121ba02410c0481f80903501205602409c0480f8090130120240249b40493600940e01169c022a3804540808a750113820226a80442700884c0110800220a80441400881e011038023038041a700834d01051c020a040414000827601039c020700040db0081010101ba020138040268080410100800200d80401900826c01068401ea0c03d41007a8100f38601e6d403cd58079aa00f34e01e3d003c2180783500f05601e09c03c0f80781b00f34201e68003da100728300e50401ca040393f8071c300e38401c6fc038da8071ab00e34e01c40c0387f8070f500e1d601c39c0386f8070db00e08601c1040381a80703400e05601c684038d000740e00d69c01ad3403547006a8100d4ea01a738034e08069c000d36c01a6a80348700690100d1ec01a3a80342700684d00d09401a1040342000683600d06401a0a8034148069a000d684018a0c0314100628100c4fe01870c030e10061b500c3560186a4030818060ff00c1ea0183ac030750060e700c1be0183780302180604200c06a0180ac0300f80601e00c1aa01835003207005b4f00b69c016d3402d47005a8100b4ea0166a802c7b0058ea00b)) (.node (.leaf 0x36c0686d40d08081a0fe0341ec0683740d02081a26c0343800660d00cc200190340320380646f00c4da0188e80310980620d00c59f0182760303820606d80c0da8181010301e20603a40c00f01801c0301a8060d000bce00179a402f20005e9f80b8e08171a902e34c05c4040b87f0170f502e1cc05c3740b82081703502e02405d0200b59e0169cc02d36805acf40b13f01627502c4e40586a80b0808160fe02c1ea0583a80b06e81604102c03a0580480b13601633e02b4fc0566a80ac808158ea02b1d20561040ac0e815a6c02b1a80570200a82601502802a67a0529f80a4d50149010291d40523a40a42081483e02906a0520a80a40e8148110294d80523500a404014a830284fe05070c0a0818140ff0280860500fc0a01f014405028808050d0809c85813cd00274ec04c70c098818130ff02608604c0fc09a0281340402638604a40c0947f81284302507e04b01409602012a800243500483a409074012029024050048a0408d41011276022386044708088db8111b602220604410c08a02011343021684042a0c08541010a810214ee0427080847b8108f602106e042ce00860701034e02051c040a34080e70101c002006c040ce0081a100fa8301f50403e70807cda00f8eb01f1ce03e0ac07c1500f82701f4da03e9b007da700f34201e50403ca040794000f1c201e38203c700078da80f1a901e9a003cd340748000e8f601d1e803a3a00740880e81001d686038d080719f80e28301c504038a040713f80e27701c4e603870c070e100e1b701c3560386a40708180e03701c066038ce40719c00e40e01b69c036d2c06d4780da8e01b51a036a3006ce780d9ce01b3820366a406c8700d90101b2000360d806d9c00dc0e01a69c034a380694080d27501a21c0344300688000d0ea01a1d00340440680800d40e01969c032d340654700ca89019510032a040654000ca7601939c0326d8064da00c90e0192020324000647b00c8f20190540329b0065a100c283018504030a04060e180c1bd018) (.leaf 0x4fc0e26d81c4d50388f60711d40e2ce01c54083827e0704ec0e06d81c0da8380f60704d80e03d01bd3b0371b606e1ec0dc3a01b80f0371a006e0800da0d01b40e036a7606c36e0d86d81b0da8360f606c1d20d83741b01a83602906c03c0d80481b00883627406b1e80d69d81a8808350f606a1d20d43741a99c0350340690500d20701a53f0342760684ea0d06d81a0da8341010681ec0d03741a01f0340350684d80d0a0019c20033a7606637c0cc6d41987a83304106606c0cc0a4198088331a00660800ca0d01940e0329b40642180c83d01901a03227606336c0c66d418c7f0318e90631bc0c60a018c6a031a7606236c0c46d41887b0310e906206a0c40a4188140310d40626800c2700184d20309000613520c0698180808300f50601cc0c03741801f0300350600520c0078180090300110606780be6d017c1e02f81c05f4ea0bc9c8178d502f10105e1ea0bc3a81786e82f03e05e0640bc0a41780e82f01205e0220bc9b0178d502e8ea05d1d20ba0f81741482e81d05d0240ba9b01746a02ea8105c8100b7020164da02b4080556900aa3a01513a0298f40534ec0a43d8148748290dd0520520a40481493b028a7505136c0a26d41447b0288dd0510240a3020141400281b404f1e809e9d8138db0271b504e1ec09c3a41381482740804d1e809ad201302002601c04c6900960d012c1402581c04b8100940d0128140253480490680920a012408024a740483680903d01213b0239b604736a08e3d811d9c023b3e04667808c9f81199c02327604538008873010cd502133804267c0827041059c0209b40401b80800701013b01f9b603f36a07e9d80f8db01f1b503e1ec07c4300f59f01e27e03c36c0786a80f08081e0f603c1d4078ce00f19f01da7e03b4ec0767040ecdb01d9b503b1ec0760a80ed3601d9cc03a1e8074cf80e53b01c9c103936c0723d80e47401c9a00394ec0706d80e0da81c0f60381d20703740e01a01b9b40361e806c0d00d41401a81c03567c0689f80d13b01a1c1034))) (.node (.node (.leaf 0x67c1729d82e4db05c8ea0b94d81723d02e00805c1b40b71e816c3a02d80805b3410b567c16a9d82d4e085a9b60b51fc16a9b02d53e05a2740b41e8168d042cd9f059a760b33621666a42cc0f0599a00b30801640d02c8140592760b136c1626a42c4748588de0b106a1620a42c40f05881d0b1024162d302c13a0581b40b067c15e9d82bce08579b60af35215e3a42bc6f05783e0af67015e0d02b81405701c0ae68215acf82b53b056a750ad38215a6d82b46f0568350ad4d815a9d02b0e60561b40ac068158d042ad9f055a760ab37c1566a42ac740558290ab340156d042a99f0552760aa36c1546a42a8748550350aa0521540a02a8d00551b40a9068152d042a19f0542760a83821506d82a0d48540fe0a81d21503782a01b0540290a803c1503502a0200538340a705014f030299a00532880a638014c9f82953e8529c10a536a14a6982947a8528de0a507c14a0d42941485281e0a503a14a0482959c0523380a26701426d02813b04f9b609f36a13e9b027ce004f0f409e20013a3d02740804ea7409c4ec1363a426d9c04da7609a4ea1346d8268da84d03509a4d8134a002642004ca7609836a1303d42601484c1a009808012e0d025c0e04b9b409606812c9d8254db04a9b50951d212a0d82541484a8d40950801280d02501404a0f509306a12607824c090499b40920781240702493a848a720913541223742441904882909103a12204824536048c080903681146d02247a044a7608836c1106d42207b0440dd08838410e70021cde0431b40861d010cd0821541842a8208550210a708214da8429a90851bc10a0a82140f0428f4084690106a202081a0411c80811e81020d02047a0400340801e80fe0d01fd3b03f1b607e36a0fc3d81f87483f0dd07e0520fc0781f80903f10007d0900fa0401f47403e04807c0200f83a01ec2403d81007b4e80f46d01e87a03d33e0790640f2ce01e4e003c01c0784fc0ec6a81d99c03b1be0756700ea6d01d06e03a01c0744ec0e66d81ccda83990c072) (.leaf 0x670220a3843d4608784010f51021ca00438da08704010e68421aa08435408869c210d37a21a6d4434810868ea10d1d021a0d4434d00868f410c4ec21670442cdb0859b510b2022163d842c748858dd10b0842160d842c1488581210b5002086d040ce00808dc101680200a00400e00803420ff5041fe7083fcda87f9a90ff1bc1fe0a83fc0f07fc040ff6841fcd043f94107f2810fe3841fc6a43f86f07f02a0fe03c1fcce03f9a607ea8e0fd5181fad083f14107e2810fc3841f86d43f06f07e01e0fc4d81f8a003ed3a07d9c00fb3681f6d083e94107d2810fa3841f46d43e8d487d02a0fa3401f50303cd9e079a8c0f34e01e67303cd4c0793380f24e01e30303c19e07828c0f04e01e07303c20607790c0ef8181dca303b9380771cc0ee3601dc1003ba06076a8c0ed4e01da7303b4260768280eb0541d44083a60207481d0e83981ce7003981507326c0e667a1ca9d4395390729b20e53521cb0103953e07210c0e40201c843038c860710e80e20201c4a303853e0709b40e12181c2704380d88700ea0e01d01c0078380d00703420df67a1be9d437d3906f9b20df3521be37837e0206f9010de0821bc1303741406e8400dc4ea1b66d436c8086d8f20db1ba1b610436c0906da6c0db0981b40a03680e06d28c0d93981b2130364e086c1aa0d82001b0104360d006c2750d74e41ae70435cd906b9010d70821ae10035c1a86b9a00d73981ac1303582006b2750d54e41aa704354d906a9a90d52021aa3783542086a8320d503c1aa3503542606a0340d40501a810434d400671b40cd810198a003307a065a800ca1d0194d08325410649c20c936a1926a43247a8648de0c903c192048326040644080c750018ea00318200632760c536a18a3d8314748628290c502418aa00310e40621a80c41e818902030d400618340c3810184a00308840610e80c269018212030414060a740bf36817e9d82f8db05f0350be67017c9d42f41f05ec040bd4ec1787302eda085d2810ba36c1746a82e99c05d3410b9)) (.node (.leaf 0x1be2be37857c6d8af82b15f0542be9b057d400af0f415e6842baa08575408ae9aa15d6702baa30570800ae04015c3802b613056c200ad82815b0382b6a00568e00ad10015a3802b2130564200ac8341593682b03d05613b0ab9c115736c2ae6d455c810ab8e81570822ae0a455e020ab2761548082a901054d400a91a81521d02a40a0549410a827615036c2a1010540e00a79b414f1b829ed08539410a728114e38429cce0538e00a69cc14c380298370531400a59c014b2002943d0528740a501014a684292a08525408a49c2149670292a30520800a410c14720028e3a051c080a3a8814650028c430514800a28f4145680288730511a10a19c214336a2863d450e020a1b42142682284a08509408a11c21420842841005099c0a12771414ea2829cc504db8a09b614136a2826cc504d58a09a71411ee2823cc5046f8a08db14106e2820cc504158a082714103e28206c504098a080f1414da2829b0505a60a004c1400802806d04fc1a09fb4113e4ec27c6d84f8da89f0e913e06a27c0a44f81409f28013838026ecf04d9a109aa8213550226a9c84d4e109a9a913567026aa004cd400991c01325182604004c0da09790012f68025c7004b8e009684012c0682580a04b026095b4212a682254a084a9408951c212a3522543784a82109503212a0542540784a99c09504c1280802500a04a1400939c012720024e7004982609304012606824b0104913b091404122808242a00480d40900e8120050240a084793b08f1c211e36c23c10847a0208f34211d50423aa04474e108eb3811d380238d0846d4108d9c211b3682369b046ce008d0401190682320a0465a108c2821185022309c84613808c1c2118352230ce0460e088b04c11508022a0a04554408a280114200228d0844d41089a8111337a2266d444cd0089a80112380224a084453b0889b611136a2226d04447b0888f51111e82223a44446e88883d1110622220a444409088c04111684220a08441408881c21103522203a84406f088042110) (.leaf 0x1d0386a087053b0e09c21c136c3830107059e0dfb421be68237ca086f9388df1c21be4d837ca006f4e00de9001bc1e83783a06f0080de27c1bb2183743d06e8740dd33c1b95183724306e0800dc0e81b8020370a206dcda0dbb421b668236ca086d9408db1bd1b636a36c3a86d8740db01e1b634036c7006d4e10da1a91b41bc3690106d2040d9b4c1b3684364cf46c9410d92811b23843646d46c8d48d90f51b21bc3641046c9a40d88fe1ae80835cd306a8e00d4b4c1a8678350a3069c800d3b4c1a61d034cd00694800d2b4c1a46843469f868cdf0d19021a31ea34637468c1a8d181d1a302434701068d460d10401a2038344040689a60d084c1a16983401006813e8cfc0419f09033c0f8676020ce9c019c1b8338070671408cd40419a5043309d8662020cc34219750232e9c465ce08cb9b619720432e0d865d9c0cb90019639832a400655a10ca1c11942043283d0651360ca1001930803240d0648140c901c192684322a04645388c89c11912043223746459c0c884c18f08031e07063ce60c704018e39031a700634740c684018d684318a04630e08c60fd18c1ea3180786300e0c60d418c810316d3062d400c5b3e18a5043149d8628e10c51b518a2023143d8628748c50dd18a0823140a4628090c5280185368306d00608e00c13421813843026d4604d48c08f51811bc303010605a10c02821803843006a46006f0c028017f3802fe3705fda10bf28217e3842fc6d45f87a8bf0de17e3402fcd385f4e00be90017d6842f8a085f0e10be1b517c3522f83d45f06f0be0d417c6842eca085d9408bb3381763682e8d085cd410b9a811733842e66a85cc7b0b9b381733802e4a205c1400b81001706802de3d05bd400b71c016e0982dad085b1a08b628216c5022d84085b0750b601116c6702d84005ace00b51b416a0982d41005a8080b51b41690682d30105a2020b34041656842c6a0858d408b1b381636842c2704585360b090c1602002c00405813b8af9b715f36c2be6d457cd58af8f715f)))) (.node (.node (.node (.leaf 0x69844ca08899401130f4226500442d00880e011034221f50443e70887cda90f9a921f80843ed088794110f1c221e35243ca00874e010eb4221c504438708870da90e01e21c340438d088694110d1c221a36a4346a48682090d03521a03a4340208694410b9b621403a428a2084da110933d212504424a048499c1091b421038041ed08839411071c220e37a41c6d4838da1071a620e1cc41c0a88393610728020d1d041aa20830da10634220b504416a0482cde9059aa20b2044163a882c74105b3820b518414700828741051b4209218412400824081049c82083804103d08202010440c20735040e3d081e0210340420437a40701080c7b100811201684400cf48014110028120037a400ce0800e00ff90c1fe2003fc0407f9a10fe9c21fd3823fa3f47f47a8fe8e51fd1b23fa0a87f5360fea761fc36e3f83dc7f0788fe0e91fc1be3f836c7f00f8fe01e1fc0363f86847f0d00fe0f41fb6843f4a087e9408fd1bd1fa36a3f44087e87e8fd0f51fa0543f40a07e8d00fd1b41f90983f21007e41a0fcc0c1f83783f06d07e0740fc0481f80383f0d087dd3b0fb9b61f736a3ee4087dc6f0fb8dc1f707c3ee0f87d2020fa2741f35003e26a07c4740f8a801f04e83e09d07bcda0f7a821ed4ec3da7087b6020f6b401ec3803d8d007ace00f59b41eb2003d23d07a4740f4b401e83803d0d0079c740f3c0c1e63983cd010794840f22801e33503c63a078d410f0a761e18083c2d08780e10f00f61e06703c070077da10ef1b41de4d83bc700774800ee0f41dc1d03b8d0876ce10ed9a91db1fc3b6ce076c800ed10c1d92003b23a0764080eca881d85003b06d0760800ec3421d737a3ae6d475c750eb8e81d73403af030758e60eb2751d53823aa6c8754d48ea9011d51bc3aa0d8755408e90f61d26703a43d4741360e82811cf1ea39e700738800e72811cd1ea39a350736020e5c041ca4e83926d07247a0e4b481c84fc38e9d871e020e3b3e1c680838ca00714d40e28e81c505038b030711460e19a81c3) (.leaf 0x6a6809d0cd8741928dc3242006309c8c48d51890f53121d4624078c48d01890dc3111d0616cf0c0d9e1810f42f71d05e2070bc00e1779002e64e45ca6a8b947a9728352e504a5ca074b946a1728102e41e85ae070b519e165a7c2b2038552120a94d41520e82a4050548120a887a1508e82a10205420d0a7c1414f81c29f20253c0a8a780914f1a929c1d25380a4a701414e3402998085303d0a547414a8102952105280d0a4c1414981c2934e8524d08a4540948a75291352522400a387414701028e21051a100a301414601c28c680516d04a29a014527628a06a5146d4a180f1431a028636a508378a10d0142404282808502a00a00da13fc0427f4e84fc6a09f60213e9c027c5004f70109e13f13b1c22768084eccf89d4e113ac0427536a4e6cf49c4e11389c12713524e24089c59c138a8226f5024de7089bda41373422695044d27089a4e09348f62696704d24009a1a61339b42674fa4cc70899a021334042644ee4c49d8988db9311b62621d64c43a89881593126c2623804c2a00980861301002600204c070097da112f10225e1e84bc9b09794012e84c25d0804ba070975a612e1b425c0904b80a0971a092da8225b4ec4b670896cdb12d9a825b07c4b69d09613b12b0fe2568084ac9d0954da12aa822534ec4a670894e02129a802523804a4a00944e01289b42515184a07309414092733824e0544989b093140925a8124906a4920749240412484824807c48f01091d3a1231b424606848cd209153f122276244808488cf890e02121a802423504843a09081412128c2403504800a09014111f27623e38447c6d88fa0211f40823d678478d088ed4111da7123b3844766d88ec7511d82a23b4d8476a008e8e011d27c2390984700d08e01411c34223650446ca048d8e111b1b523635246c0d48d9a411acd02342144633408c53f1178fe22f80845ea388b1461161ce22c69c4567008ac8011528e229518452d088a13f9141c22283824507008a0d91141022281ba450ce08a0e6113840227)) (.node (.leaf 0x1d2dba079b74d036eb406d7350da0701ad99c34f84069e670d386a1a6c1434db38699670d306d1a5c6e34b81c697680d2c701a540e34a8e8693020d26401a44083489b4690068d1e0a1a3c0e3479b068e080d1a0a1a34e034604068b068d16071a2cde345040689050d12cf1a214034427168736cd0e6d5a1d4034203467b352cf43a99e874b3d1a067a4f8cea9c19c4e03358e8669368cb43d19681432c9c06581d0cae3d1939a03241b4641350c803d18fd3b31a1b66344d8c686a18cd3e316a7662a352c546918a5383140346274e0c409c186cd430a9aa613670c266a1848743091b6610354c203d98419c3081b460f1e8c1e6d18387a3070e860e050c18071830da3059a460b1e8c166d1828e0304900609368c023d1804e02fe9b45fa1d0bf29d97c0db2f80f65f01e2be03a57c0d02f82705ef1d0bded017b86e2f71a45ed1d0bca3a178c142f18405e1038bc26d1754742ea0f45d2020ba43a17287a2de9a85b9368b706d16c9462d49c059b348b363d963d9c2c790058e368b1acf1624d82c29b0584678afe7015f80e2bf1c057d360afa3a15f19e2bd90057a020af43d55e072abc01e578340af03c15dc142bb8dc576038ae23a15bc802b201c5621bcab00d95619c2ac0f45564eca9e6a553cd32a7b3854f080a9c0d1534e02a2a7c544360a826c1500742a01b452f1d0a5a3d14b07429633c524368a383f14706e28e33c519368a32d01450142848e84da0509b24012f13aa5b2724b61e496c0792d8d025b0dc4b40689589d52ad392559a94ab3409560712a87424f2744931e89120d12213a2420f447d3488c03a117c7421e1b44351d08683d10c8082190e84214f88406910800e207a744081d07fa370ff0da9f79b23ef3547de3a8fbcd01f78283ee1b87da3a0f8c141ef8283de1d07ae040f28141df0403b636a75e3a8ebc749d78123af34075e070eb81a1d39a93a61d474c3a4e98d01d301c3a51e87360d0e581a1ca81c385038708cf0dc0741b681c36b6786d2070d90e01b1b3c34e) (.leaf 0x4e32fe3da5fd364bf9b697d3692f46d25e13b4ba02a9744d92e83a25ccda4b89b496f3692d8a025ac744b5a809664eb2ca6aa5946f4b29a09653512c8072590084b09b495b3692aa0d252c144a39b49433512846d24fcda49a1a89336812323d24546e48ab4091450521e9f242539483b3890738120c372418e04819009013691fa6d23d47a4749b48e30691c0cf235da046b1bc8cf4ed19c9c6338db46726c8ce36919a3d2330084660f48cb3511949da2f8db45f1a58be1e317c07a2f8d045f0e88bd3811763d22e87445b8e88b61e91660a22c9a04580dc8af681156cf2295a04518f48a31e9130042260d8c4ab388950231249da24538c489a58911e31229b22447a4480f488f02111e9da23418c4682988d34111a1022301a44628088b07911607222cdb4451aa88a1cb114376228194452708844ed0fe3c61fc74c3f83687f0630fe0a61fcd043f81c87e1d10f83a21eda043b0f08761d10ec3a21d5a043a01c8744e90de9da1b4d543681286d1a90da3721b00843601086b3690be9d21653a42902884f1d50829b2104d44200e88381b90706d20bcde4170e882e3790569da0a478c148e98293410523720a00e4119c08221d10400a2044da4069a880c369012d02020d43fe0e87fa1d0fec071fa80e3f18107dd4ecfb49d5f68d2bed0f17da1d2fb4681f68143ec8dc7d81d0fa8101f481a3e7b3c7cd1d0f906a1f19a03e21a87c0380f7c6f1ef40e3db0f47b3068f62071ec0e03d69c07ac380f56371e99a03d11b47a2680f3a3a1e4c803c7a7678b1eaf16395e2c153c5a6c78b500f143a1e286e3c11007791d0ef03d1dd80e3ba8fc773050ee2401dbd3b3b70f576e062edc0a5db8d03b701076d368ed2401d84743b081c75e368eac3a1d50743a71b473c378e3a3d1c607438c0f4716680e223d1c359c3823387031eadfe3a9bfcd037f9006fe020dfc9c5bf07b37e0f56fc1badf8049bf13637e1b66fb36adf6379becda37c9c06f2380de23d1bbc7a3769b46ec1e8dce3d1b947ab6e8ea6dd))) (.node (.node (.leaf 0x3a2f6c745ed274bc94e1778372eb93a5d39a4b924e970a3c2db4085ac830b2d03961e6a2aec745578e8aa936154c6a2a946c5520e8a953495289d2a493853a9b4a744e14de3d29b808537024a6a1c94aca027047a4d7b389aa501352ce269d3a4d30f49961d13243a26219c4c1b38981) (.leaf 0x0)) (.node (.leaf 0x0) (.leaf 0x0)))))
def sFullData : Nat → Nat × Nat := fun i => chunkDecodeNode sFullDataTree 4 8 12 23 i
def sFullIdxTree : ChunkTree := (.node (.node (.node (.node (.leaf 0x52598a3d394741a8bcb51588a21294324286015088ea0a1d4044280024fd8a9f9093ec1a7c064f7049e8193c62a76c84ed029d22138a6a6f094dc089ae293369a65c44cb029930d31a3260ca4b826968212cc1259414ac989560d2a61a52c849f9893c0d25c724ac34920e922092420a454c4898490e15214224145481848ff111e6623c03476868eb091be6236c446c068d4111a022308e460048b23914092258a449868843d0e8821c434370686b0d0b09a14c5423988431106a720c054111c81f0d0189a02043fe967f034fdc11f7903ed867d710f8e81ef893df007b71cf5a51ea833ce9a79b08f3019e5823c69278130efe11ddc83ba0677208ed051d9433af0e75b0cea059d3043a50474610e8421cf8439c8a73414e6219c88f38f8671a14e1a69c301384087050ce0221bfc237e846f034dda19ba83373866e214da091b343366026be38d6269ab833519669e14d20719f9233d866702ccd821971032c0864b34c90198d533198462634c461987c430a9460930c0a217d8f2f9085e240bb05174862e7085cc08b902171432e0885bd10b70296d432d8885a62cb326965c22ca8458b28b121161442c08857e0caf4215d452b49855748a966152812a48253b38a5c694ac32919051b20a2c29420e27c204f50c9d069370c26d824d80c9aa193093260044bd0c970292acd253884983c92821211023c964760c8ce790f6a20e423fe787c0f0f4cd1df2a39f7c6f918d81c1a2b63267c63268bb6c165c42b75052d089edb12dc023d7846260816c0f43a1ca7836e98675a0c2b01648428cf049a008928102401c5003316055c2093600f8b817200242802880003380001) (.leaf 0x84e8509816106ac1b178348705b3a0ae2414468219d0410a07c1c0b90815090290604a2408c280f8901c0e01a7c01c68010b00009ffa1bfe447fb06ff409fce6bf9817f08afdf09fa85bf14f7e106fb829f6c13ec847d0a2f9e0df3423e5847c518f8809ef473dd847b908f6a21ed403d9847b00cf5d0deae33d5817a39ef3a35e6c23cd0279124f1145e182bc28278308f0115de47bbc8077708edf3ddb42bb54576984ece15d922bb10575e8eeae3dd561ba70f74c86e8749d0a13a14074280e7931cf00b9d8273a82e7015cda1b9a4473306e630dcc213978372720e4a11c8e1b914271c1ae3705c5a538a8371500e1e31c361b8489700a2e0005bfa1b7c8b6f804dec11bb68b76c06ec06dd609ba42371cb6e206db441b60236b046d408da219b383366046c98ad8f11b085b5e0c6ba08d6a29ace1b570b6ac08d550daa41b54026a800d4335a840b4f84695a6d280da482347c568e06d190da300b428e68482d0415a04133e8867c82cf1219ce53394266d94cda059a443338465b30cb21194c6328c364f0ac9b0d92e23254264516c7e318fa0b1c4c63316c61158bc1b148c62708c413587e130ec461b88c321584873084360e0ac190d82a23040560218bf53d7acfaf4c35e884bc5317841aefc35de06bb71576622ebc45d684bac0573492e6805cc04b950d72a02e4835c786b8c0d7121ae1445c184b71496e202db835b586b680d6ce0ad60f5ab04b464167462cd845978eb1f4162272c3c25811ab00095f62aba9157500ae6115c61ab80356a96ad11157aa2ab5055506aa61153072a5c1543a0a83115040a9f8453d08a76114e0329a865328aa620d4ba2a95c6)) (.node (.leaf 0xa810350202a04054080a800550002a00053fc1a7f034fe029fc053f80a7f014fd069f41d3e41a7c034f7069ec0d3d41a7a814f5029e80d3cc1a79034f1069d04d39c1a73814e7029ce0539c0a73814e7029ce0539c0a73814e7029cc0d3980a72054e4029c80538c1a71814e3029c60538c0a71814e3029c60538c0a71034e2029c4053880a71014e2029c4053880a71014e2029c4053880a71014e2029c4053880a71014e2029c4053880a71014e2029c4053880a71014e1069c2053840a70814e1029c2053840a70814e0069be0d37c0a6f814df029bc0d36c3a6d034d80a9aa1d3540a68894cc16998052ed1a5d034b90696e152b0ba55834ab0294c2d2941a51074a1069208d23c1a478148a169120d2183a4283474468da3d1987a310945b1e8ac2d13c7a2703441368686d0cc1a14954280683c5506c3a0c854102681c15008c9fe8b3ef3a7bc8cf6c39e5a13c90a7747cee419d59d3a61674814e8829cf0939c0a708c4e0829bf093703a6dc14d9499ad1733f6e6781ccd8699a0532a2a64a2cc8059882130d0e6141cc184982832f34a5de24bac496d232d41a59a3cb283963092be225761cad079568f2a91254634a881947a728c0e5121c9e1193325262124c404978492c8b2484648c148fc7916a522a0e4520c8983913012144a424148441908032100240c5480c38f8a51ef0a3da1479c68f1891e10a3ba2471978e2051bf16376246dc48d9891ad1a34e3468858ca9b18836304345d4d8b78d162362ba2c55c68a88d14e0e2922c4fca89d891294a2500c490488f0d10566202243f44875a50e80e1c62c37c486d890d02e19e0c324685f170bb0e1605c27d1) (.leaf 0xacc0359706b2c0d6541aca815930ab240d6441ac78558e06b1a0d62c2ac48558806b0e0d6181abd9757a06af20d5e40abc8157806af0055e00abc0157802af0055d82aba8357502ae80d5d00ab98357206ae4055c80ab90157202ae4055c41ab80357002ae0055c00ab80157002ae0055bc1ab70356d06ad80d5b00ab60156b06ad40d5a41ab48156902ad2055a40ab48156902ad2055a40ab38556606acc055980ab30156602acc055941ab28156406ac80558c1ab10356202ac4055841aac9155806ab00555c1aab0355602aac055541aaa0354d1ea980d5300aa60154c02a98055300aa60154c02a94155280aa48354902a900d5200aa40154706a8c0d5180aa30154602a8c055180aa30154602a8c055180aa30154506a8a055140aa28154406a860d5081aa10154202a84055080aa10154202a84055080aa10154202a820d5001aa00153f06a7e054fc0a9e8553c06a78054ec1a9d8153a06a70154e00a9b8353702a6c0d4d80a9b0153602a6a0d4d01a998353302a66054cc0a998153302a66054cc0a998153302a66054cc0a998153302a66054cc0a998153302a66054c81a990153106a62054c40a988153102a62054c40a988153102a62054c40a988153102a62054b83a970152e02a5c054b80a970152d06a5a054b40a968152c06a58054b00a960152c02a58054b00a960152c02a58054b00a960152c02a58054ac1a950352a02a520d4a01a940152706a4e054981a928352406a480548c1a910352106a3e154781a8e0551a0aa301545c1a8b0350b2ea12154240a848150902a12054201a830550602a0c054180a830150602a0c054141a820350306a060540c0))) (.node (.node (.leaf 0xaf3815e702bcc0d7941af2815e502bc80d7900af2015e402bc8057900af2015e402bc8057900af2015e402bc8057900af2015e402bc8057900af2015e402bc8057900af2015e402bc8057900af1835e302bc60578c0af1035e106bc00d7800af0015e002bc0057800af0015e002bc0057800af0015e002bc0057800af0015e002bc00577c1aef035de02bba0d7701aee015dc02bb60d7681aed015d906bb2057601aeb835d606bac057541aea815cd22b9a057301ae5835ca06b94057280ae5015ca02b920d7201ae08f5c006b80057000ae0015c002b80057000adf835bf02b7e056fc0adf815be06b7c056f80adf015be02b7c056f80adf015be02b7c056f80ade835bd02b7a056f01ade015bc02b78056f00add835bb02b740d6e41adc815b902b72056e01adb835b702b6e056d81adb015b506b680d6d00ada015b402b68056d00ada015b402b68056d00ada015b402b68056d00ada015b402b68056d00ada015b402b68056d00ada015b402b68056d00ada015b306b66056c81ad8835b102b62056c40ad8815b102b62056c40ad8815b102b62056c40ad8815b102b62056c40ad8815b102b62056c40ad8815b102b62056b83ad7015ae02b5c056b80ad7015ae02b5a0d6b40ad6815ad02b580d6a82ad5015aa02b54056a80ad5015a80ab4c156902ad2015a20ab44056841ad0815a102b42056840ad0815a102b42056840ad0035a002b40056800ad00159f06b3c0d6702ace0159c02b38056700ace0159c02b38056700ace0159c02b38056700ace0159c02b38056700acd8359b02b360566c0acd0359a02b34056641acc8159902b32056640acc8159902b32056640) (.leaf 0xb59016b106d600dac00b57836ad0ad580daac1b55036aa02d520daa01b53836a606d4c05a70ab4d056980ad2e0da5c0b4b8169606d2c05a541b4a0369306d2215a440b478568f02d1a15a283b44056860ad0a0da140b428168502d0a05a140b42816830ad02159fc2b3f8167d0acfa059f40b3e8167d02cfa059f40b3d8567a06cf4059e80b3d0167a02cf4059e80b3d0167a02cf4059e80b3c0567802cee0d9dc0b3b0367506ce80d9cc1b398167302ce6059cc0b390367106ce2059c40b388167102ce2059c40b388167006cde0d9bc0b378166f02cdc0d9b41b368166d02cda059b40b360366b06cd6059ac0b348566902cd2059a40b348166902cd2059a40b33856650acc80d9882b2d116580acac159541b2a8165502ca80d9482b290164f0ec9c0d9341b268164d02c9a059340b258564712c86259081b200563c12c760d8cc8b188563006c5e0d8bc0b170362d06c580d8ac1b150362906c52058a01b140162802c50058a00b14016260ac4c058902b120162306c460588c0b118162302c460588c0b118162302c440d8706b0e0161b06c340d8641b0c8161902c32058601b088f61006c1e0d83c0b078160f02c1e0583c0b070360d06c16158281b050160a02c120d81c2b038160702c0e0581c0b038160606c08158100b020160402c080580c1b018160302c06058042aff075fe02bfa0d7ec2afd815fa06bf20d7e01afc015f706bee057d81afb015f506bea057d40afa035f306be40d7bc3af7035ed06bd6157ac0af5815eb02bd6057a81af5015ea02bd4057a80af5015ea02bd4057a80af5015ea02bd20d7a40af4815e902bd2057a40af4815e902bd00d79c1)) (.node (.leaf 0xbec917d70afae05f389be38f7c50af880df100be2017c306f8605f0c0be0857c006f7e0def03bdd837ba06f720dee01bdc017b802f7005ed82bda837b502f680ded00bda017b402f660dec81bd8837b102f5245ea40bd4817a902f500de9c1bd2857a406f460de881bd0837a102f400de7c1bcf8179f02f3c0de741bce8179d02f3a05e740bce8179d02f380de700bcd8379a06f3405e641bcc0379706f2c0de580bcb0179506f2a05e540bc98579206f220de401bc78378e06f1a0de340bc60378c02f160de2c0bc58178b02f1605e2c0bc50378906f1205e240bc48178806f1005e200bc08f78006f0005de86bbc0577802ee435dac7bb40776706eca15d940bb18576302ec215d801bae8775c06eb415d641bab0775506ea615d442ba50f74906e9205d201ba40174802e9005d200ba38374606e8c05d141ba20373d1ee7a05cf40b9e8173d02e780dcec1b9d8173b02e7215ce40b9c8173806e6e0dcd42b9a037320ae620dcc40b988173006e6005cc00b980173002e6005cc00b978372e06e5a0dcb01b960172a0ae520dca01b938372606e4c05c980b930172602e4c05c980b928372406e4805c900b92017220ae420dc801b900172002e4005c800b8f0571c0ae321dc5c2b8b0371506e280dc482b89017100ae1e0dc3c0b868570a0ee0e1dbf89b7e056fc02df805bec1b7d036fa02df015be00b7c016ee2add815ba82b74836e902dd205ba40b74816e902dd205ba01b74016e706dce05b9c0b73036e602dca0db901b71056e00adbc15b780b6a936d30ada01db208b62876c112d8205afc2b5e076bb06d7215ae40b5c036b706d6c0dad02b5a016b402d6415ac80) (.leaf 0xc5a818b407168062cc1c59818b2071620e2c01c58018ae0b15c062b41c55858aa071520e2a01c53838a60714a0e2901c51058a107142062783c4e8389c071360e2681c4c058960b12a0e2501c4a0189403124162441c4881885331080e20c1c4181883031040e2041c400387e0b0fa0e1f40c3d8587a070f0161e00c3b83876070ea0e1d01c3983872070e4061c41c3881870070de0e1b81c368386b0b0d40e1a41c3481869030d2061a40c3481868070d00619c1c3285864070c60e1881c308385e0f0ba0e1701c2d8385a070b4061680c2d01859070b2061640c2c818570b0ae0615c0c2b81857030ac0e1580c2b01856030aa0e1501c29838510b09e1613c0c260784a0b094061202c23838450b086161081c1c158350f06a060d40c1a818350306a060d40c1a81834070660e0cc0c188583103062060c40c18818300705e0e0b81c168382b0b0540e0a41c1385826070481608c1c110381a230320e0601c0c018180302e0e05c0c0b818170302e060581c0b01815070241e0480c09018110701e160342c068180d0301a060340c05858080f0100601c1c03818070300e0601c0c03038050700a060140c02818050300a060140c02818050300a060140c02818050300a060140c028180503006160081c010180203004060080c010180203004060080c010180203004060080c010180203004060080c008380103002060040c008180103002060040c008180103002060040c0081801030000dffc1bff817fd0aff80dfe82bfd017f906ff205fe40bfc817f806fec15fd80bfb017f602fea0dfd40bfa037f306fe40dfc80bf8837f102fe205fac6bf1917e10afc205f840)))) (.node (.node (.node (.leaf 0xd0083a00073fe0e7f03cfe019fc033f8067f00cfe019fa0b3f20e7e40cfc819f9033f2067dc2cfa859f4073e8067d00cfa019f20b3e20e7c40cf8819f1033e2067bc2cf6859ed033d80e7ac1cf5819eb033d40e7a41cf4039e7073cc0e7941cf1859e10b3c00e7782ced879d80f3ac1674c3ce8079c4333860e7042cdf859bc0f3760e6e81cdd019b9073700e6dc1cdb819b60736c066d41cda039a73734a166901cd1059a10733e1667c0ccf0399d0733a066701ccd059990732e166503cc98399207324066480cc8839900731c166341cc60398c033160e6281cc3879860730c066141cc20398307306066081cc08397f0b2fe065f42cbe8197c072e4565c80cb805968232b4765641cab85957032a03e5382ca5879402f27c164f41c9e8193d032780e4e82c9c839380726e0e4dc0c969592b0b252164a01c93839270324a164901c918391e17238164682c8c059170722e0645c0c8b03915072184e4282c84839080720e0e41c0c83819070320e0641c0c83819060720a0e4140c8203904032060e40c0c8085900071fe0e3fc0c7f818ff031fe063fc0c7f038fc0b1f8063f00c7d838fb031f6063ec0c7d038fa031f4063e80c7d018fa031f20e3e01c7b838f6071de3e3b42c76818ed031d80e3ac1c75818eb031d21639c2c73818e50b1ca063940c72818e5031c80e38c1c70858df0b1bc0e3702c6d058d9071a2463401c68018d00319e0e3381c66838cb0b196063281c65018c907192063240c64818c9031900e3200c64018c80318e0e31c0c63818c70318a163101c62018c3071840e3041c60038bf0717c0e2f02c5d838ba071720e2e01c5b838b60716c062d41) (.leaf 0xd8501b0a0361406c280d8501b0a0361406c280d8501b0a0361406c280d8501b0a0361406c280d8501b0a0361406c280d8501b0a0361406c280d8501b0a0361406c280d8501b0a0361406c280d8501b0a0361406c280d8501b0a0361406c280d8501b0a036120ec240d8481b090361206c240d8403b060b60c06c141d8281b05036080ec100d8201b040360806c100d8183b02076020ec040d8003aff075fe06bfc0d7f81aff035fe06bfc0d7f81af42f5e806bcc1d7981af3035e606bc81d7883af1035e00ebbc1d7781ae7235ca16b940d6e91adc075b416b680d6c83ad9035b206b601d6c01ad8035ae0eb5c0d6a85ad30b5a40eb402d6783acc0f59416b241d6403ac70758c0eb141d6281ac30b58216afc2d5f81abe0757a0eaec2d5d81aba075720eae40d5891ab10355246aa40d5091aa10353246a601d4a87a940752416a402d4801a8e0b51a0ea148d4107a800b4fc169f41d3e03a7a0b4f0169d43d3907a700b4de0e9b42d3681a6b0b4c05e9743d2e03a5b074b40e9641d2c03a560b4a81694c1d2885a500749a1e92c2d2485a480748a1e9101d2183a43034860690c0d2181a4303486069081d2083a4103482069040d2003a4003480069000d1f05a3d074780e8f00d1d05a3907472068e40d1c81a39034700e8dc1d1b81a360746a0e8d01d1983a3303466068cc0d1885a2f0b45c0e8b41d1681a2c07454168a02d1383a260744c068980d1301a260344c068980d1283a25034480e88c1d1181a23034440e8880d1101a2203440168782d0e83a1b0b4340e8641d0b85a170342e068581d0b01a160342a0e8501d0419a060b40c068141d0203a03074040e8080)) (.node (.leaf 0xd9881b310366206cc40d9881b310366206cc40d9881b310366206cc40d9881b310366206cc40d9881b310366206cc40d9881b310366206cc40d9881b310366206cc40d9881b310366206cc40d9881b310366206cc40d9881b310366206cc40d9881b310366206cc40d9881b310366206cc40d9881b310366206cc40d9881b310366206cc40d9881b31036600ecc00d9801b300365e0ecbc0d9781b2e0765816cac1d9485b280765006ca00d9401b280365006ca00d9401b280364e0ec9c0d9303b260364a0ec901d9183b23036440ec880d9101b210763e16c781d8f01b1e0363c06c780d8f01b1e0363c06c780d8f01b1e0363c06c780d8f01b1e0363a0ec701d8d83b1a0763406c680d8d01b1a0363406c680d8d01b1a0363406c680d8d01b1a0363406c680d8d01b1a0363406c680d8d01b1a0363406c680d8d01b1a0363406c641d8c03b180362e0ec542d8a81b14076260ec481d8883b0e0f61c06c380d8683b0c0761806c300d8601b0c0361806c300d8601b0c0361806c300d8601b0c0361806c300d8601b0c0361806c300d8583b0a0761406c280d8501b0a0361406c280d8501b0a0361406c280d8501b0a0361406c280d8501b0a0361406c280d8501b0a0361406c280d8501b0a0361406c280d8501b0a0361406c280d8501b0a0361406c280d8501b0a0361406c280d8501b0a0361406c280d8501b0a0361406c280d8501b0a0361406c280d8501b0a0361406c280d8501b0a0361406c280d8501b0a0361406c280d8501b0a0361406c280d8501b0a0361406c280d8501b0a0361406c280d8501b0a0361406c280d8501b0a0361406c280d8501b0a0361406c280) (.leaf 0xda801b50036a006d400da801b50036a006d400da801b50036a006d400da801b50036a006d400da801b50036a006d400da801b500369e0ed381da701b4e0369a0ed340da603b4c0369806d300da601b4c0369806d300da583b4a0769406d280da501b4a0369406d280da501b4a0369406d280da483b480769006d200da401b480368e0ed1c0da381b470368e06d1c0da381b470368e06d1c0da381b470368e06d181da301b460368c06d180da301b450768a06d140da281b440768806d100da201b430768606d081da101b420368406d080da083b410368206d040da081b410368206d040da081b410368206d040da081b410368206d040da081b41036800ed000da001b3f0767e06cfc0d9f81b3f0367e06cfc0d9f81b3e0767c06cf80d9f01b3d076780ecf00d9e01b3c0367806cf00d9e01b3c0367806cf00d9e01b3c0367806cf00d9e01b3c0367806cf00d9e01b3c0367806cec1d9d81b3a076720ece40d9c81b390367206ce40d9c81b390367206ce40d9c81b390367206ce40d9c81b39036700ece00d9c01b380366e0ecdc0d9b81b370366e06cdc0d9b81b370366e06cdc0d9b81b370366e06cdc0d9b81b370366e06cdc0d9b81b370366e06cdc0d9b81b370366e06cdc0d9b03b360366c06cd80d9b01b360366c06cd80d9b01b360366c06cd80d9b01b360366a0ecd40d9a81b35036680ecd00d9a01b340366806cd00d9a01b340366806cd00d9a01b340366806cd00d9a01b340366806cd00d9a01b340366806cd00d9983b330366606ccc0d9981b330366606cc81d9883b310366206cc40d9881b310366206cc40d9881b310366206cc40d9881b310366206cc40))) (.node (.node (.leaf 0xda881b51036a206d440da881b51036a206d440da881b51036a206d440da881b51036a206d440da881b51036a206d440da881b51036a206d440da881b51036a206d440da881b51036a206d440da881b51036a206d440da803b50036a006d400) (.leaf 0x0)) (.node (.leaf 0x0) (.leaf 0x0)))))
def sFullLinkTree : ChunkTree := (.node (.node (.node (.node (.node (.leaf 0xe94e41809b4291360741c10e73641cc6ac394d48491a00e42021c63cc388758708e70e01be1be3781f06a82f8d40de0821ba0d43701986d82b0da0541b209c3600f86b81e0d603a1aa04c3500906980f04b01205a02034a040604040d16841a0a0833d400671c20cd36a1986a4244d00658f50ca1d21923781786a0640480c708218c0d4314148620280c303c184074304090160080bf68217ccfc2f59f052b390a46701789d82ece085d1b70b936c1706a4240d005b8ff0b61ee16a3cc2d0748598df0b21bc0f63541746a05883f0b007c15e0dc2b81a8568330ac05215607c2a80f05481d0a802614e0482980782500902b010124ce028d3b0511b70a136c1406d4244d08481a009f1ee13c3a42746f84e0db07a1aa0b835026c1b84d03509905213007c25c0f04b01b09502612804824c0782480902a0100f901023da104728308d504118a041ed360459c208a36a1126a41e8d00441020871e810c3a82146f0420480830821040d42041504001e07f03a0fc0441f40801480807967e0c0ce417d9c03c27607737e0ec6dc1d4db03a1b50733660bc684174d00391010711ee0e03d81bc748370df06d1ba0b83501b01f83583e06a06e0d20d41a01983382906603e0ca0781900d8318130620240c20441200481400805b810097010169a102ca820585020949b015ce102b1b50553520926801507a8298de0481a80a41081442002803404f05409c0781340e02601204767e08ccf80b99c816b380454ec08870410cdf8211b704136c0806d40fcd98161a102b34007c4040f47f01e0f703b1ec0743a40e46f81c0dd02a1a806e1040d81f81a8370340660660a40c80f81881b03002605e0480a40481400800980a01101009da1013283025504048a0408d3f803a6d0064d804470c084e10101b501f35603c6a4014d000e90301c1fe0363d40687580c8e70181be02e3780106a8018d401608602a1040501f8098350120560220a80401380781f00e03c01a0740300980581200a01e0040240040400003f) (.leaf 0x19f670358a386ad46862a6c1aa39c3527045d0da8d41a909834034e4044cc7a8d30e91a51bc0cc350690270d184d1a2098342128680208b501e13f03a250048404070278080ee80a1b5010679a10cea8319c5023369fc629368c4a6c19a386332704310d00cc10319720432c3d4654758b00e91941be32637425c6a0c904319107e3200d463c1588a82918e04e31a07c630098c58120810120ca020366680c440e18769c30ca38615408c22750964d8306704608d50321a01691d424e378604270c004c17f0802fc0a85f4140be01e17b0381b13405ea070bcb4e17869a156ce05dd470bb2811755002e89d85a1360b99ce1723802e26d85c0808990e916f1ba0c63505b8270b684d16c0822d61005a81b0b48321260242000381380406bc041676842cca0c595410b22810c34da1549b058ce18b11b51613562c06a857cd38ab9a11563402bc3d0574218ae03515b0562b409c5640f88901d15803610002418804076c050d68082aad08551418a9a821525022a29fc30936854a6c15038629e708538df8a69b514c35629669c4f8d089e9a014a2062923fc5207a8a38eb1461ce28a37c5106d83f8d50611a828610c508208a083514006827e0ac494098268080d59a02790384eda709d34d0a8670272a384e14089ba750954d826c7384d4e089a1c013336c2646a8490d009890e13020225e3d84b87503f0d412d09c2581344ac250950411290802500d849c1909302a1250520980203b20286a404123684244a0c4854109028111f4fe1829b429d3608f1c311d3842386d446cd588d1a909434023240c4607f88b8f51161d622a3a8450738898df1121bc2163544286a08884311008421e0d44381588681f10c03c0fa02034e68084c0e10869e20ed38419a685333810551c208a0440d3a849a6c1023542023d84007507f84e0fe0981fa1003f01b07d8340fa0541f20a03e20607ba8d0f65181ea9c02953607a1cc0f321a1e44043c4758300d40f009a1de1043b81507681d0ec02405c0203ad3a875273)) (.node (.leaf 0x20b1be41437821c6a0f38431da0823a40fc8e01b89a03523706634e0ac640150c182717003e2b80785200e89801310f0240a80240cc04078cd10e29a04690388cda711934b225670462a3c8c147117a8d22e5181949b08b4e79161ce22b3824206d48a8d484e9a022921c45040489c801048de0861a83b21346e02091303613306a22a0d0634150d302915b03c28e074438090978110320101c334089207111b4e22251c442a048813a84e26c20835443e4388788610e90021c1d44363a0760268db84115a05428c0a48680890c8100310101c13408620710bb4e21669a166ce08554710a289213510424a04845401082762064d841e738838db1069b420c21c416404828801048f62081e410a35075c268db04118c06c40e0a84c81488902816f03a21a0484b80888601010201a06002037e02102b42204506406a0880940864a6d0b24d840270c800de8ff9b51fe3563fa69c7dcd08fb1a01fc1d43f63a0798218eb0411b506a34a0ac62c150c10271fa03e3f20787e00d82980902f0103cb3403c2020fab4e1ca6983e8d087cda00d7a8d1f25043e2a047c13e857a6c1ef39c2ee73453ce60f71c21ed3823d87007acda8f51a909b34026c4347a4808f40fd1e71ea3cc3781a86a0da0351a40542dc07850c0e8968120520103ab014752020f23421e350635aa047893f863a6d0ae4d83c270c780e10ef9b51de3563ba6a4268d00ee1031db1fe3b43d4764758ec0e71d71be3ac37820c6a8348d41b306a3460ac688150b681f14203a25804c144040e9b4d0ad6703a47041a0d00d08f612b1bc3a21007401b0e78341ce05039a0787300e077c050de808396d0c729a10e4b411c867e364ce46c59c0e3a831c650438aa047113f8e1a771c24e618c9b42b1360e09c31c038437e6dc5d4da8df1ab1bd3521326806f0818dd8ff1ba1ee2683d46e4798dc0eb1b71ce36c37c6d46f0410d50671a836810c6cc208d002b16c03e2d60785040e8a001c12a0262520481400406dcd01b081c35ed386b9a68d6b4c) (.leaf 0x59012082020a2a02944c040cf4d851e70c9d0da9351ab0a034051c40ca347f9210f522f1d645c3a48586f9010de08c1aa0e8350a30218d684128b07e38a0d46ac158cc82a17803e2c80785480e89d01312002420c03c1600482000828850050e6a0904809430e92851d00e63507c0268e20412840525060a05440e88f81203f0104eed309b146931a8c2825021749b09c8da1349aa26235042a43494c8091f0f522d1d641e3741c46a0bb84d1ed0823820d4660150b981d11e0240780209e60207a3382815045009d89fce193f1c227d36e4f86d8338d085c9a027b2064a83dc9487a91e8e922c1be44436c22c6a8380d427a08629e1047b81b8f60351c005235407c65c0f0c301b13902623a0484140782b80903b0101d10109e1a193bb4226e6704eca0c9d54113a2812734ee19a9b42e1361391c22683544c26a0944819388f72701ec4223d48ac759108e708a1aa0de3507ac218ef84126f06e2ea0d46a4158cb02a18504e2e40745780e09c01311c02420803c1580481d0080e69a04db0389b1a713333826b51c4d4a34331361349ce2683804764048407a9150e92201ca41c3747f06e0370d41de09a37c10499c1b0ba0351600683280a86a0148c982818404a2e207446c0901c8080e58084cad0899141931a8225b4da4b49b0988e11309b42502064743d49807592f8e720d1ba3f63702246a8368d41ea0863ba1046f41a92f02b25d0544b809c4dc0988d01210301e0aa0240e004127cd00f38084b2d38919a612c34223351a4aea089594092aa800b64d842a734950e11299c12523804a26d4940d484f9a02391ea4523a88306f0440d413609a3d21046f01a8c902a15d03c2940744440909881111002006a020939a685ab3824d2004983d892c7a1250e81e809a3761046441b0a48292490224900400d0040794050e480848ed0c919a1122b3f23667246ace091141921a822425024829fc9013b91fa730cb4da1689b08f8e191e9c223c36e4226d48ecd591d1a909e34047240c8a0759138ea))) (.node (.node (.leaf 0x2c53406363d8c5c6f1888dc30b0826340a8bc41495480831839862e3d0b940818b33e2d667062a9d8c50e09899b63103406243d8c44741850412fa0525e0044b90081540082d567061e9d8c38db1869b52c43406183d8c2c749850dd2ba1a85f20a4bbc0915a808309068602a00c20da1838f430606860a0a0c100e181b3e2d46706049f8c053b17c26c3003825fe6d8bf8da9619a02fd2025f83f8bec7b1788e92fa1ba572350be42097b01e2ee024568020bdce017b0342f50805e80d0bcc0e1791bc2f13685e03a0bbc261770342ed67c5a6ce0bb13b1759c12ea36c5d26d4b08d01741012e71e25cc3a4b8c6a17281e2e40385c4d00b84e01701a42df2005bc9f8b74e096e1a92db34c582680b688096c8fe2d81ea5ae398b586e95c0d42d50825a80d4b4c091538082d28105a2cf0b40e61679b42ce67a59a9f8b313a965a722c14d85946a8b24809640fe2c71ea58c3a8b146e95b8d42c4082586074b08091530082c067c57e9f8ae13615f1aa2bd2025783a8aec7495b8d42ba082572074a940415b4082b50985680a0acd9e95927e2a74d85626a8ac0809578ea2ae1d254c350ab42095603e2ab06a5540a8aa40e9540112a5010539014a6e0207c3382a45065469fca693b94ba760d14da1789b0a88e193b9c128036c4da6ac994d48519a02a120648c404a807f92c0f72341d644839c8606f9028de08f1aa0f0350a7c218e504129e07e53a0f87d01b8f98351b005633c0a8620138bd01f16703c2aa0744f00989181210901e0b40241140414c4d00f7808534d08341361361cd27d3845047049d8da9359a90a2340466434a648592b10124e1fa4883d48c4759180e92231ca4083782386a83b0d41af09a3e210474c1e8e383519a0543580a461c128b301e15403a2440484200782100829180a5210103d99c14ba762963864c67049f0db13a9a90a134052a40ca507f92b8f72551ea4863a485c6f9018de08d1aa0ea350a4c2194903f1f206e38c0a45e40f8b281e15303a27604c4840908380f) (.leaf 0x39b1cc734374de86a1cc83e39806a72e0a4e580f1ca81239402254e020e4d9e1c91b4391078720070e3d3a9c72723824d871a6a8e30809c58f538a1d4712374de46a1c403e38706470c0a4e140e9c201238302254c020de9361c09aa3801d46fe3a4de46a1bf03e37d0526f8074dec091528083785026a69b0dd07a9a60d43620546b0048dde041b48403710686bc070d9c141ae81c3768106c2100d981a1ae01c35b0806e00d0d94141ba9a836d0806c00d0d7c0e1ba9b43721b86d8100d901a1ba4083736906d6100d5c1a1ac81c3721d06d4100d8c1a1b4a803714e86b6400dc07a16f33836f4ec6c26d4d48d01b70f636d1d26d8374d386a1b582936a024696020d559c1b4a763684ea6ce6d8d98da9a89a03651ec6c03a4d906e9a68d43570526c6048d28041b14083615006c06d0d7c7a1aa33835e4ec6ba6d8d70da9a81a035b1ec6b43a4b006a1ac8293490106b1020d5c7a1ab3483550806820d0d500e1a9b483520686a20a0d400e1a7c0834e06869a0a0d31a41a583434a050692040cf9401a4274347368650400d187a1a0b383454ec6886d8d0cda9669a03421ec6423a4c586e95f8d43030525da048ac8041a033e33f67867ace0cf93f17126c33c3826726a8b28d019890132e1fc63e3d4c987518a8dd2be1a861e104c041a9760122b10105bace0cf13b19d1b633636a5a0680c947b18f0e93181ba57a350c00149758122b0010676700ce8e619c3382e14d86726a8cc0809968fe3131ea6463a8c746e95e0d430e0826100a4bfc0e9750122af01066ecf8cd59c19b1c12cf34065e404cb07f18e0e92bb1a861a104bf81497b81d2e902455c020cd0da1998dc3320385b4ce0cc53b1981b632f36a592680ca87b17e8292ad0105b2ce0cb93b1969b632c36a590680cac7b17e0292ac01063ea00c4ce019510c31b1d0624370ca59f1913383284fc5be9b0c9cdb1931aa3252026483d8c8c751630d430c08260e0a4bec0e95500832167c5b0ce0c813f18fa763194d863c704c74db18e1b5)) (.node (.leaf 0x42806884e3d10981a20d3384254ec8486d908cdaa0b9a04221ec8423a50806ea0a0d441f05283c0790740915980841c2008361210680820c8e841809082e0410587420a8484140208269d102ce02091b43ff2008223d10419f2073383a34d88146a8e34d02019013f71ea7fa3a8fc46e9c08d43e807c7a00d503c191ee0293c403c768048eb00895880840850081a7010300e1f384a4096708169f8e89362051aa4022027e03d4fec751fb0dd3801a87cc0f8f380e9d98123ab02255e02101d9c2041be392340802404fd4749bf8d43e507c78c0d4f34149e081e3b2024754044ab8042031b44051b8808070e759c201a7640236c8026d4e30d02000f63d906a7980a4f000f1db8112ab0107eea00fc0e020010c3f41d07de370fe99c1ffa7e3a04d87fc6d8ff4d51fe0f63fb1d4714350f901f1d48353db052796074efc0915500839c6707f2a04fe13f1fba763f34d87ec6d8fd4da9c49a03f41ec7e4378fb86e1f183e3d706a7700a4ef80f1db0113ae020552020fc87a1d78283bd038734ce0fc53b1f81b63ec3407de3d8fb8741f103e3d606a7940a4fb40f1540083c91e87d6100fa81a1f481c3996707d09d8f9cdb9f31b63e536a710680f907b1f18e93e21ba6fc350f841a9f00293df03c7bc048f740895a8083d05007b89d0ea4801ed8f43d56707b49d8f18da9c31a03d92027b03d8f5c749eb0dd37d1a87900a4f140f1d381134b0107a80d0f4c141e901c3986707a29f8f413b1e7a753c74d879c6d8f34da9c29a03cc2027963d8ee0749e50dd37c1a87920f8f201a9da8123a602274a040d28041e32803c508072cce0f113b1e19be3c236a778680f047a9c80d43c008277e0d8ef8149d781d3bd0226f6020eec201dd0343b90387706d0edc861db0f43b506872ace0ed13b1d99b63b236a708680ec47f1d80e93af1bc75a350eb8141ca3383ac4ec7566d8ea8da9c19a03a91ec7503a4e906a1d38353a605274a0a0d24041d1b403a2380742690e80801cf9a939e34c704680e74809ce0f5) (.leaf 0x4b405293c074e10042593414b167c90ece12c13b2579b64ae3529526812b4749c18d44ac06a9560a52a8141a80084a836894e0d1299a0a52b3e4866709489d928ce0a511b64a13528946812807f24f8e949e1bc9343512741b24e02949b03c82e0212642024c03449705092d031255a024a2884933809249f92453ea481c148f36a91c699124d02468f548c1bc70435122c1f24503548905291007921c0ea430122c101090ace113cd02408f53811a88e80d51e014a3601e46202457c0212119c2410e94801ba7003511c80ea308122bc010906ce1150d023f8e947d1ba6fe3511b81aa3882946a03c8c0048aec04240a804823688bc0411619c240a7647e4d89006d91fcdaa271a047c1bc82c3511d81aa3202946903c8ba048ae40423e9c047c1e88f64011e87a23c8104745008f09d11d59c23ba7646e36a8986811d8749be8d44700528da078d380422bb384744ec8e69d51bd362391b647136a896681190749be0d447006a8c6048d340423728046d0808acce11b13b2359b54683408d43d51486a23482937b0108ce1011981a23281c4643688c60d11559c23127646136c8c06d5128d022f8e945c1a88bc0d917414a0a00845b0808b40d1164142249a04581ea6f435115c1aa2b01e455024570021150da22983c4520388a29d514139224a6c44f35489c374de46a22683244c0528960751280915b8084488108884010e82421281043f1d08721511187a2218e84380908480411087a21f0e84370908460411147a2208e843609084404111cd421e0f4435090856071084082239b44401e88763710d02421001044450088c6d11147a20e3384444ec8866d9108daa0c9a04411ec8783a51006ea0b0d443006a84e0a50b40f2150124290225680210fce121f1c041e05087a6f10f0da21d8e843309083a07106e0221d342439506870a090dd40a0c26c43638486a6d50d0d4a0a9a04331bc8640a90c40f2180f442f69084e3d10a00e21301042e51085a0d1078142161c842b1e88540d10740e2148f4)))) (.node (.node (.node (.leaf 0x51f050a250114c9a1298a82530384a5e6d54b8d4a299a052d1eaa58378e446a29581e52a024a5302149940292828528810a4ea014600e293280525080a22ce14913b2919b52ce340a443d948474a8e0dd4521a8a400a54500ea8f812390010a3ca01474e428e1a851b1e8a350214654028c034517810a2ca014548428a0e8513690a169d144824288828496670a149d9410db2801a94513409e83a53a86f1c78d44d606a98e0a52e80f25901d4a60245980214413a2879b450b670a1c9d9434db27f9a94503409e63a53a46f1c70d450c06a98c0a52e40f25881d4a5024596021422022852754954d89fc70541cdaa811aa44f3409e44053a06f1c68d44c5082a120f93801926a8294b803c96007529009165008490670a0e9d9418db2788e938b1a89a20d530c14a5e81d4a302458e0213f9402831cc4fd350a0ad054059c2822814934d8a066d9408d527c0e94f01ba71435137c1f2578354d4052984075288091630085006829fecf923d9c27f2764fb4d89fa6d93f0752760e93891a89bc0f933c1aa5f0294bc03a96a071284091628084ef3689f43d13e4082792804f836893a0413dc7a27b0e84f50209e8d053cd9f246b384f24ec9dc9b13c4e0a781b64ec35289c6813bc7f2758de4191a89ba0f93381aa540294b403c95a075270091618084ed4f89d89d13ac7a24f02849b0209d4d053a59f2463384e84ec9ce6c5398d4a721a04dc07c99a0d530414a7281e2c201099840138c202710344e1050916ce13813b26f9b64de35289a68137474a6e0de3871a89b60d536814a6c81e4d803a9ae048b400426b34c4c55009aa9d12bce026a1b44d367c996ce13493b2689c14d036c99e6a5130d02670e94cd1bc70c3513301f2600294ac03a6a40213281a2648284c803898ed053199f2453384c54ec9889d52fd362619c14c236c97c6a512cd02540e94c11bc70a3513001aa5d81e4ab03a95407129c091a88084be4e897a7312f0da25d8344ba682972cf92219c25c2764b737c96c6a52ccd025a8e8) (.leaf 0x5ae818b5acf16b1462d5a705aa398b50ce16a54c2d340c5a74e0b3873169a062d2b3c5a4518b469c1688e62cd01c5a1818b4043167e062cf28c59d4e0b3873166cd82cd040599818b30a3165d382cb1cc595098a169b1628809cf8d4572082acc0a95500eaa40122dc010b280a1259362c490139e1a8ae210564c152a981d5470245b602164602247a6c58f354b1c6a1648812bf10139c1a8ab8105594152ad81d557038a8c048b600424726c588202b0a3c4e6c6a2b8041564054b200755140916b80858f398af03715601a2b182858c4d8b1c70161c80abe0dd5771b87343515bc20ac682a5440245ac02161a022c5b3d58a4eab129c9235362bf1c1588364b0e6a5160d02c10ea57b1bc83835152c20ab6035562054aac0795400eaa08122d4010b0a9f1610862a001c583020b04431604862c00e857f020afca315f53e2be1b457b218a840a14fc0824626c57a382af26c55d4d02bc0ea5771d0adc105584152bb01e2d3010adb0115d1a12b9b3d5724eaae29c9229362ae1c1570364ade6a515cd02a590156e1bc7303515ac1aaad01e54f03aa9c071528091aa8084894d8ad8404e5c6a2b5841568054a9a075524091a080856a098ad20a15a0202b3a755604d8acc6d5444d02b29015641e4ab03a558c6ea2b0d4562082ac2048e58042af84c55e050aba071571462ad9cc55a0989109b1564e0aac1aa555340aae40155820aa101d395010aa89d554d39243a6c552382aa26c9530d02a81013941a8a9e105538202a6835354010a96731528262a48405484eaa8e9c9219362a31c1545364a886a5154d02a19015421bca7c35150420aa003253f03c8340214f42629e03453b050a6e3d4e4c6a29d04152806aa3407545c09168808532078a480a14c4242493385393528a86814d874a9a0de3921a8a4c0d549c14a8f01e51903aa2c048b3c04298048522038a72a014e0d4297848521050a360714e0da2998dc52e090a380a14de0429b2805351d0a5a1214801429a8f4514050a68a014cc74296048)) (.node (.leaf 0x60b218c601018bc1a31702860c020a870118b5a131333862c504c56a058a939314a7049f4d8c50709880dab139a945f340c3e3797b06a3050425ee03c83e021894e0a8a1a060206a83c02189026311840622050c42a218814030f900542808c3cd098754130e28149e4d8c366f5868dab0c9a0609084c020d507404303b4c618500c2e7018001a304404595670c2ca098553b30a1b661336ac246d1274d02fa1016111ecc203d583c7a3070e960d1ba8bc3518301eb0583160a052c12049788042a0c04607684bfece181941302a8149c4d8c087097e8dab019a945d340c043a98046f2f08d4600084bf80a97e00f2ff28e5fd518bf81017ed442fd2805f9368bf01014fe022fbb425f6504beaa0526d362fa1c25f337abe46d57b4d02f89025f01d4bde3a17b81aaf00085ec1e8a7cce17ad3b2f51c15e936cbd06d5268d02f39015e61ecbca3a57906ea2e0d45e3084bc40d978414af00122b3010b9e13176c202e10345b6050b880d1704262ed0405cd068b6a0a1714262e60405c3068b680a16cc262ec8405cb068b7e0a177d3a2ee8e85d5098b741016f81a2dc0285df500bbc6a1750262e50405b9068b6e0a1778da2ee0dc5d3098b921016f41a2e904c5c8080b60071774e02ee0dc5d1098b8e1016f01a2e7b4c5db680b82a31769402d99cc5d9380ba1011761a12eba825c55029329b1758e12ea9b55d43528b668174c6f2e902a5d103ca7b01173da12e73415c6670b9aa0973140a4c26c5cb384b746d5728d4a2d1a05c91bcb900a971c0f2e2b4c5c451cb86a314f2022e13425c1504b80a056ed362df9c25be36ab726a5164d02de8de5bc03cb74a016e53a2dc1c05b7368a770116d9a12daa825b450292e9b16cce12d91b55b1352b5e6816c01524aa6c5ae20274635169820ad082a59f03ab32048b88042d48e9491808b583d4e886a2d203559e03ab30048b84042d58f53a11a8b4e10568c1aace81d5970245c002124cd02d50f53a01a8b381056881aad001e5960245be0216ba062ca810) (.leaf 0x6a2504d42a052ad363501c267a340c9c3d4e986a34f84269e080d060a9930092cd33954e670d389dda6d3ab4d2736874dad0c9b1a64dbb4c1b669736ad2c6cda54d5b4a1a7518342954681a4c7bb490f36911bed2036da046ab3c8d468f06ed1c0cda3415b4602768b03ed1406da2409b4400f42801274a021a15a634204c683080d046d1a041a34034154c670cfe9d99f8db33e9b54a9340cf83a4e906a33d83567a052cf20a0b000433a9cc660098cce1019d0da33690065e068ce67019ac7a32e840677380ce26d19b08033304065c068cf09d19b8e0328840650050cf0a019c0e03348e865b080cead319dce033b33c54b808cead099bd9c33a282673502ce49c92a1363389c266e36ace06a5190d03350ea6681bc84e35199420b2781e64e03a6ae0219b94032d04066d500cd87019641a335a8c66a200cae1019a4da334100656080cc0d3199da03331c0665380cc210193414332040663068cc40a18300833084c64c050a95011981a132fb41655670cbca0997540a53a6c65c384ca26d596cd4a319a065a1bcc963519642132c032657054cac0790980432a04c653080ca40a1945403281c064f200c9c7019342632604064b068c950116659c324a764a44d8c78705904db31b1a9462340c5a4058786f2f58d4607082c2a0d97dc0f212808613080bfc0a5922022cc3386494ecc6a7058fcdb31d9a9461340c583a58746f2f48d461406cc300d58481a3030295f603c84802191e0228b26c63a36a8c06818ac7ab128ea61c1bcbd03518141aafe8295f503c846021919403229a86441d0c860a18f1a631aa8c639368c686a17d0263080405f1038c7b0116599c3212826414ecc807098fcdb2511a06311eac503a57986a31f04261106cc2e0d583c1a302029422010a8d0118f1a131c33863b504c74a052853631c9c2637354c666a18807aaf28d460e084bf40d50840431b9c05f0038a890118d9a131aa826324d8c687098ccda3138f55e41a8c1a10980c1aafc81d5ef0388400218b5a63189c0))) (.node (.node (.leaf 0x70f382e166a9b84d037b84161e03a768021c107a388c0470e352dbe681c0c7437c8356f6052c3a074ecc0438840451e4d8e1a6d5c28d536f1a07021e8dea0d5bc814b0e01d3b2010e1ed31c007a2acc0470f684e18ce1c3941386a814b64d8dc6681ba81ab7481d3b0010dfe40156202385b427094d8e14705470d037f0f46f406a75e021bf4e038410c707200e0c04155d9c382a776fa4d8e086ddc0cdb3811b5701356a366852d4d03800f76ff1bedfc379bf46db710d56dc1a8df00ddbf015b7d82a6f103edde06dba009b7380f42b01275c021bdda637ca806f81e8c1207155a0237bb426f3670deca09bd540a5a26c6ea36ade86a9b68d037802a60103a854021bc9463789006f0080dde701bb8263768406ec050dd6071ba9403749c06e8200dce701b98263728406e4068dc66d1b887a2aab386e14ecdc0705b7cdb36f1b54b3340dba409b707436d8416da05275a021b66022cfb386d84ec9609b1b28e0b681b667f340d76404eb06a3520416ab06a6bc021a641a36bc0459e670db09d9b3cdb3649a967e340d823d5ae8749d58d46a2052d300a0d740436b4045194d8d906d59f4d035c8f56b61d2754351a1420b508356970686b8021b554036a1a86d31d0d2c101b481436534c6c7368d260d1b3a022ce3386d1504da09d9b3cdb2579a06c01ead703a4ea46a3540356a00526b6021b34e03661b46cb1b8d2410154a023653426c6670d92a09b2140a5726c6c7384d8a6a9a08d03578f53a81a8d4e104d68043629c0691080d88731b0ce03610dc690080d76d31b05403601c068f068d7e401af87a35e8e868e080d780415420235db426b7670d74a09ae540a56a6c6b8384d5e6d59f0d035a8ea4291a8d4c1059381a9ac8086b6518d6a401a2c2035a10c6b3200d643a1a28203588106b0510d5ea01a242035710c6ad200d583d1a202035234c6ab680d54731aa0e034f8346a5808d52d09a1540a5626c6a8384d4e6d59ecd03530f53a71a8d3c0d1a101532681254f808d48d09a8da0b4eb38) (.leaf 0x78f398f1c401db8082b1c0478d684f129b1e30e0bb01a078b204f143d1df81abba81176d02077a021e0da63c4100787080f0c0d1e14143c201c562808f06d09df59c3c12817814e2ebc9b1e00e0a901a077f204eec3d5bd074bbf0dd4691a8c040a5de00f3ba01242d010ef8131dec203bd01c779398ef0101ddce43bb1c07751d0ee8101586023b9b42772502eba9b1dc4e0a8f9a07701faede3d5db06a3b701e76d038ed7021da9a63b4a8076867cac0ce1d9d413b3276765384ec86d4b38d03b19017621ecec23a5d806ea340d475f082ebc0a5d74091de008751098eb4101d241439f81c750068e900a1d080f39f01c747098eb2101d3c1a39e81c75c4e8e323a1d58263a604074b050e78071d71403ad9a87181d0eaa131d382039d81c754098e82101d14143a001c75b368ea6131d342039c82874a038ea2d31d69a03a39cc759380ea5011d61a13ab9c275636aeaa6a519cd03aa0f57531bc776351c5c0f32a01255f808ea2d09d41413a79c274c36ae9c6a5198d03a08f574d1bc774351c580f32981274c500e96701ce4743a50dc55e808e92d09d21413a39c274636ae86681d147aba20de3b91a8ca4049d09a73a09c0740200abb011cfda139f28273d384e786d5cecd4a329a073a1eae72379ce06a38a81e737518e64731c88263938407364e8e626d1c801a39aa80730380e3e101cdda63979b455c808e6ed09cd19c39b28273550297c9b1ccce13959aa66e1ea770351c9420b28812360010e5c701cc9a63551cc733368e3c0d156e0239934272c670e62a09cc140a5e26c72f384e5c6a9c50d03968f67291ea76c351c982139204171a054e32099940092ee80e35f010e56701c742038c02466e500e52701ca06e32784072a510e52a01ca08038e0405dc018e44d31c9da03930f4725500e48701c8c2039184c55a808e44d09c85a0b8db38720504e3ea052ed363899a071e204e3a3a993c1ab2d01d71c02276a021c688038c9c0718368e2e131c582038a810714368e260d1c4a0225c26c)) (.node (.leaf 0x5a2670ffca09ff53b3e5a6c7fc384ff66d9308d03f88f56711d2796351a8020beb03565c0246ca021fe59e3959c07da1b8e3a0715be023fc3427f7682f92ce1fd9413faa717f34d8fe87099c07abf08dd7d91b8794351f5020b2d812364010cead31fc9403f89c068f038cb2041fc0803f78f47ee1d0d1c0a1fb4083f627c68d038fd6431fa87a3f48e868c050cb0071fa19e3f3a8c66a200d1607195c083f310c7e5200fc83a1a28143f18107e2510cdca01f84da33410065a050e38071958082b74047e0684fbed05f1d9c3ef2827dd5029829b1f70debed9b57d7340fb43a9f64743e98417d803c6c6021a80e63eb1c069f038fa5011f199c3d4a814c04d8faa709c94dabea1a9470340cca3d5f4c6f1e40d47a8054e46079a780e3308127d1810fa0d31a1c0e2b6c047cf684f9ccf5f35413e62814bf4d8f96709f28dabe49a946f340f903d5f1c6f1e38d47c6082e36079a740eb4301c655024f8ad21ee8203e1c045264d8f846d51b8d03e20fe7c01eaf7c3a5ef06f1e30d47a906ad0a074d84043d683c7b8698f3a131ee4203e134c72e368f826a1ecc2638d01c7c1380f76371ec8263e034c7bf678f7a3a1ec4263df28c7bd200f60131ef1a63dd8e87af098f74d01ee4803dc34c7a8080d08071eba023dbb4279d502f6c9f9e99363ce9c17b537ca4a681ed0813d98f57b21ba8da351ec41abd801d7af02478a021eb5463d60407ab038f54041ea5a63d404c683038f4ed31e98203d24045a1670f4a9f5d99362921a0798202f343d9c2c74bc68dd46c1a8f06105dcc091e20087a3090f43011da5362919a07971eaf183751ac6a3d103e78206aee4048f08043d01c079f1b8f3c071e72023cea817644d8f2a3d5c2874bc78dd46a1a8f000d589414bbc81d771024782021e61a63c98f478b1b8f330116819c3cda8279a4ecec46814886a3c403577f05277e021596023cc342791670f2ea05e5938bb0a6c795382f286d9484d03c99027901d4dfc3a1e386f3c50dc79206ceec0d4ef8043c8100) (.leaf 0x8572010ac3d21547433ab4c854680d7073214ce03f034c8526810a23a2142064279cc84e80904cce1349364231c184836d0826a51dcd041d10182c1bc7b4351edc1535481d36f01109a422131404259a884a1d0f6a0d1ed81442334c84536908f0120959c424a828484ec9a06820f87ac1c8e93d81a8faa0a5ed00f1b700882380908cd0a10d9c3e12814cf4d908a70a108d54201a88441ed05e3d4f5c6a3928357b3054e48074db4044211c08291b8f640a208602420b4283f4d90806d20e07ac170dd8281b87ac351f501a9b600883a69907c7020dce041e90083c1e90763a20820241d342836670f80a053393641c9c282f36b0706a51d8d041b8fe8351d505a3790c06a3328357b1054d4c074dac043df28c835200f600a20d0864199008321d10620420c144417a8082e36905a40207e024163427bc50299a9b20acdec151b58273410523aa0a0743e98357af0546d402209a064129cc8244ea9969b208ce0c111b28213528ea68208080c0f8de3d51a8fa41060781b3d702a6a503a5bc021eb47a40e8408180510280720582040d03481705102a07206d9c40ea814ca4d90383da0587a9ea0d47ac054cc804a0653640d0f53d31a8cc604a06140a64a6c8171ea7a4351eac1533101281638102a4018300840a2814c84d90263d60486a3d502a60c024d38072046022d333880a4ec98a9b1cdce0bfe9b67f83528e86819d480bf00de3d01a8e44079a900eb30012369011021011f419c4012814c44d8fee6a51ccd03ef8de3cf1a8e42079a8c0eb4d81c65f0246d002203d3a4071b480d1e8d34072031a434c81c809808b48ce202d3f4052767cd4d8fec705fecdb39b1a9472340fe43d59d074bef0de3ce1a8e40079a880eb4c01c65e0246ce02201e0240134180867cf98ce149d3639a9b5471340ce63d5f9c74bee8de3cd1a8f52105c7c0f35081d697038cba048d98044032808053510083a200c1434b01c802818d2a072005464001a87ff1d0d28071cdda63fb28c733368fe86a1c780e3fd404))))) (.node (.node (.node (.node (.leaf 0x8c5368c020a17e0082bdc048c4685178ce230d414612814eb4d91826f6300d54571a08bf20517c3aa2f47441684166806aee80aa2c40f3940112ee011176a322e8e045c8e88b836916e4322d88044c0dc8b50211687222cce04590f48b10811610322bcd44570f45ed02115b0113a1364539c187134113a3aa250743f004185206aee60aa21c0f17600889c1d1159012294d4c381a07de05310c078ba8044554045344d91566f6290dac379a089b1d4f78105f741abb882a88503c5d202229da64490e88820389cece228d40c3ba6c89a36d1226d22a47b3ee04177006d1020aa2a00897380857a80914ed0a2999ec513388a5505148a05399364519bd8a13550ec682264754480e882a082fb60d5dbc1544001e2e601114270223c7444b9b48a021913e4022606e44f01057880913ad0a2553644e1c289b382a666822687ec4c8f58981cb11e37625c6cc368d4829082fb40d6258153b701e7bb03aeda071d6c0cc3f8122e5010aeece22513b4499b788a3431126822487bc488f18901d311e37e2386dc3a8d586c1a90a20de0a01abec82988d03f11807a22c0dc4401387e0250f803cdc8049720087db5011103d1f60202bb40488768510ca0a21540a72a6c88437b1066d61f4d04411028811fb1003d61cc6a43f82a87e0510f86d21ec2643d0408790690f10321dcde43b1b48751d10e81221cc0e4393425756710e29da1c0db4379b54e43410dc40a1b46f4360dc86b07d04e0d5f5c14bb601e2e30110c870217cda4342746d03810c46d21a6024283384d54d90b870618cdb42d1a94783410a84061486f1ee0d486a07cf740a9c9c0f35581d6670246e2022029404342746cf3810c26d1ee206433a808663510ca3a1ed8144322808634e8d55031ff5404312748613690b8d3216cda42c9a885d808d50d0613d9c43028285f4ed0bc709350d033b8f58531d27b6351aa020beb0297b903cccc048dc00439bb4c85c680e5e73216ce042c1a8726038ff0d32169a042c9c08583690a2372151a63601c0) (.leaf 0x91136a8fa6824507f4858f59061e91763790f86a3df0417e706b2020a9bc80f35b01d5fd024cd6044bdc04487a9891038121a4024107a48928e91151922073a438d445d1006f103921ed3a438e04819008b91b9214d324348048628e90b518c040d17f0082c140490a685204ce24253fc7e26c90838520e706418e04829b253534120840a2e87ac600e99031ba8f83520d420b35035900054ef0079ef40eb780126b50225ec022404e64800405a880b1fed323f94147ea808fc1e91e44323e8804760e88e60211ee4023c47a4758e88e50211d44323e4804780f48e40211f69d23d4864771008ed1d0dde0a238c0847da808b83511e84323bc804660e88e20211e4d323e9a047ba808ea3991f27023ce0247c3428f75051ec70a3d4dac7a1a947b34116e37a0d020bf30356ee03cd68074bd4042c0c048f26851e2a0a3c0e14771b58ef3528f46822d86f4198417e506adda079acc0e97a0088ee5011da702330da44c0dc6ec050dd6071602024763428eb5051d470a3a4dac661a98e734113037a0c820bf20358e803cd64074bcc0441a10c7e5200d643a20c4263f18406b1050aff012399a1472a828e43851c66d6388d4a3c9a08b51bd1c21063801ab7601e8df03b1bc022365464691b48c4218c3c0a17dc0846ba748d139919040230c7a30e8285f60211baa22359404611008bb1e8c380a17d40846cb4c8d0350be8042369a6467a808c12191680d17cc08276b388dc36d18c4050f46a3f104177706ce540a636c0eafd8122f20111b4a22338da4598285f2020afd012365a146c33d8d56711aea0a35940a7626c8d43851a66aa334d445d0ea43c1a905e1059b81abbb02a72903abf4048bc4044601008d15191a86d22fc7a2f88108d338117c4022e47445c0e4775050be00415f2024693428d15051929b2340e14679bd8ce36b19a6d2330d34579a08c720518a3d62f47a4478ea8cb1cc8763520b820bf08358ca0551640797e4093348115ef020bbc034bc00446234c8c850118e3a18240e463288)) (.node (.leaf 0x9583529046825807f4930e98c81bc88c351fc814b7c81e6c103ac300499b408b09010308011268a025793a4ae9b46110212aca3255cda4aa9a86100212b30125499c4ae28295b4ed2b47093e0d04928e990d1bc88a351b0020b3b8357f1052f1007985c0933601160f02060e022365a64ac2809573812a86a1be00e30701092e6992aca02340e64aa9c095436918e371834084a9a8c952398c100425448048a8f494d1d12980425419c4a8a814f74d90ae105fc01abc382a6bf03a60c022455463c303478505122aa065393642b0417ef06b29e0a9af80e98280894d5029ec9b215420bf7035784054d7a074c10043f81006bd1d0fda101af0144a62814f54d92960d5e18154a501d94901129012251a022d73389404ec9e49b2364e0c9a1b692e352902682428754620de4441a8cea10651c1f42a035783054dee079aec0eb0381230101128a9d2510da4a18349426912183a64207449fc045ac6712829fa5013b48fa6c92d3832646da35cd4a401a09261eb18637910c6a33a0296f603cd740758180917f80893d80927ccfa4799c29b26c8d636a8fe68241c754858e99061d11843791086a3e004167306af000a9bd40f35c81d6050245fc0224f14049d9a893a1d12720a24e14649b9a89051e926c0a2365a6496a8c8d43692566a22fc6e498c045aa67126aa0a4d13b48ea6c9333852646d93c0d04928f59041bc882351ae020c29835671052efe0798100917d8089308112546a24bd9e4699c08c01e92063a22f86e37a03477e050b0f0124b9a148db3892d5052589c649d364959c292a36d19a6d24a4754628dd8bd1b88803520e020b38035928054c06048be804493280925380c000424913e49184c9220692420a161a0249034291f50523ca053b93648e9c291c36b2366a51f8d04810ea8bc1bd06c1064681abbe82a6f303cd6e0757fc0917c0089196912144324626848490c9169a0b530123f9364879cd91236b22e42a4307ac840f443f1a8bfc04a41c803128347790512270124553f47ea6c) (.leaf 0x98e3512243a5c100e4cfc049a14fd3289b2680e14c01c09581eb3323aa35c749fb0d4736052e62075c0c0e31d81231d0113390126799f4c9b385394d933a70a634d54cc0f68d61eb2223a4fd46a3e104173506af2a0a9cc00eb8101c63a02463802265c7a3ca0287010393249b263ce0cc01c099b36a9fa68255c7accb0ea8d41d322037cfd06a39784185b06ae660a5e4c0f31c81231b0112fe6a1bf00e2c940499a67b32ace2664e14cc1c19973529f8682658814c60de97e1b9088105e480f3968116fb0206340225f4d42c8c04994505326a053ed364c91c298b3552f86a0fcc6a421841791054e58075be80e31c012319011322d22640e644e8dc70b068f1a0a263cda4878e998e369138372634e044d8dc70a068f1e0a2641a63c581c58f809320d0a62d9c4c7a829884d931c70a634e0a9c1a098c1ed1a63d64386ec7d8d93f21a9084105cac1acc502a72e052dfc0a1e380f3e081d78a038eb80658dc0918b80898a20112c042625a64c41b48951b8f120a2616024c3a7d9674d930c70a608e04971018d21bb128370fc46a3fc04185a06b2ea0a98d80918a808981369126372612024c01a89561eb25a3a63446e9f80d47f6052c6a048c4c044c12809653411a04065547ac958e93ef1a90b20d5fd014cba01e6340246240216399c4c1a779824ed2f89b2604dbcc01b696c3432c86825507bcbf8eb97e1d519a3a65ec6fcbd0db4471aa7dc3521601bc2003597d0572ec07e5cc0f4b881b678026c6604977c079ba8093110112f67024a4804478dc97a5011966a25e4864bc1008cc1d12ee0425d8e04468dc58d8092ead0a5c9364b51a09742052e63d24a01ac6501188c0207da0225c5404459a89700992de1025b80e4b6b4c96c3691143725ac244b5028969682b18ce25a1414b3a769663852ca6da590d44938e98c91bb112370fb06a4b183e83f06afe60a58c8091880089614e92b66d1858084b127495e368c2a042501404b127495d368c2804184c084afc048f767d2a6ce25853b4ab1c1))) (.node (.node (.leaf 0x9f00513e03d27bc6e4f78e89ee0813da0a27b80e4f681c9eb0393d40727b00e4f401c9e71d13cc0727b0804f5a729e24d93d46aa7a47acf28d49e806b3ce0967980ecf20089e40213c637278c7a4f10109e20393c2cf27813e4ef8109df0393bc122774d44ee0e89db05130c6a2768244e983c9d91e93b03a275c084351009d60693aa0a27500e284a6c9d320281e352748154e88129cb684a10ce26ace14c29b59d035290a68273c74c568de40e1a90d2105e901b4e70299cd050e24079b640eb2501233d01134e6d245cda4e63409161d33970127099c4d31a89402032c43a50286a405041868052db00759240919c8089a03512c07023dc804e50f49c91d139004271c844e30349c505138807270d3a248c049c2685382a067013acd29c299f36b37e6a5210d04af90193f1eb1583790246a40483571103cdae0759200919c00899d3692286d26f88048a8f49bd1d13780426ec844dd0409b90513700726dda04db3419b56813689d9249364ce1c148334127a40644c74c550de4071a900e1066cc1abce02a71003cdac07591c0919a80893c1ea80c35219c20c030356d503ac8c048cd00449d8f54051a90cc1060141ab6a01d6450246660224f14049d100644050c860426c8dacd81a08650830080d66c40f36981133201100ca01b50d43db04c803080da4071ed8e0cd79b59ad34135c37a4e41ab2201d4040113366d26b2024d51b59a9368a066824d480cae0e93fe1a8ffc10668c1ac3002979b03cc84048c9c044d5c049a735334c6a1408d049a10195e1d27fa351ff420b68035862052f34079904091930089aa5013510126a4da4d20f595a1d3266374ff06a42f0297fc03ac80048c90044d3a749a580934c6a257474c990dd3fb1a8d9e0d618414bfd81d63f0246460224d5464d21c063e020ffca3268d402809a09592032623d4fe86a42e8417fa06af320798f409191008983350e0a07268a0227f26c9903553046a2364809fb8d47370830b80d5e601539901d63c02463e02263ce64cd9c0) (.leaf 0xa531b94a207294c745290f4a511d14a00a29300e52581ca506794a0cf29346e5278e8a4e36949a3a293cda5270fca4d1b94980d292c1452633ca4b369494d029241452281ca440394840429040e51c810a4803948e07292074523828a3e03947a0728f00e52301ca3f03947607291814523100a451d14883a290cd4522a75a444e546e9b2904d05218f2a401a948407a820045200dca3e05147a0a28fc1451f834a3e4eb47a9ca8d93651e1a9a3b34147435281c0451d01ca390514723a28e13a51b81ca3603946e3d28d81a51aa74a320214683728d07451a0f4a320514666928c8745188e8a300794580428c4745188dca311d145e0f28c0d451701ca3036945e3728bc74516810a2e1e945a0428ac08515a7ca2c1b94583a28ad3e5151a4a2903944c3728a13a5138e8a261b944e3a28986e5128dca1702144837288c6e5110f4a1602142a0428887a5108dca13021428072864085118f4a221b94466d282d365129b5a243654466aa884d05110eaa1f1a943c0ca86c14d100129df0114400a287c6e50d028a1e1b943a0428787450e010a1d0514380a286c6e50d8e8a1002141e0428380850c010a1a0214220428340850a01ca190214320a28601450c040a1603942a0a28501450526ca1736b4266828587550a8e9a081a942804a8480450901ca0f03941c0a284414508834a094d94206a6834d05078eaa0e1d340e3528300450601ca0b1b941404282c7a504810a0a0694120d282008503810a0803940e07280414503034a050694080d28081450333ca0667940a37281474502010a04039406cf28080850101ca013814000a28019e4f09a09ff06b3c00227f06e4ff2749fd1d13f83727f4744fe0dc9fa1b93f23727ec6e4fb8f49f71e93ec0427d46e4fd8e89ec0213f64027e8744f58109f91e93d40427e0744f48109f71b93f26d27e9394f1a6c9f93553ea6827e07acfb8ea9f41a93e60d67d80f4f781d9df0113e8372794084f98dc9f31d13dc0427c93e4f933c9f16793e00727bc744f6810)) (.node (.leaf 0xa9c053458022af8d454a81caa708154c102af53e552834a586715789daae8db55d9a9a3334156e37aa406a552036a9403d454022ae8d2551834ab94e1526072ae01a55ba70aa206956c9c2a7c1454f028ab435155e3a2ad4d45590e8ab53515623a2acd9c550a6cab43555543d6ab06ed190d4aa503b54404aa38045591a8ab11d1554702aac745548dcaad6715409b2ac0db5579aaaae1ed472352a8c0ed46808aac3695563d2aa06e5551b4a982015523d2aa074553828aa603954a6d2a90d25518f4aa2369542702a808054f834a9d05153c0d2a70da54d81ca9f36953c3d2a741a54e9c0a9c3515386d2a6c1a54d8e8a9a1d1532402a606e54b9b4a961d15327029559c54d276a9936d52a682a607b54b8f1a961d3522352a4c14d45808a944e15263a2a49a05488dca9034951c0a2a3008546828a8f1b951e3a2a2c085470e8a8d051518102a2c0e545040a830695080a2a2420543034a8808150a0a2a1c205451a8a880395146d2a246e5448e8a870215103d2a1c085419b4a861b950c3a2a10d454281ca851e95066a2a10da5421a8a833695046a2a08da540a6ca815195000729fc0e540034a7f0695007029fcd253f0dca620214fa6a29840e533840a630514ca0729f59c53d9a0a7e1ed4e83d682c6a53e01ea590253c60229f080536010a7b3694d63729e8de53d33ca743814e43729e48052b81ca780214f26c29e0d853bb3ca743514e69d29d8e053a81ca560214e87029ccd8539100a550214e43a29c59e5370e8a6d3694e04029a814537810a640394d66829b87ad368e5a681a94cc0d69b00f5348129e20114d43c29a4145340dca5f0394bc0729740e53381ca661b94cc3a29700e52d81ca631d14ca37299480532010a640394c64029859c51b9a0a631bd4c03529881b505008a601e94bc1029742052d834a5c6714be9da978d4d2e9a6a363414b43528240452d840a5a0694b26a295c1852c9c0a550394b09f295cd852b1b0a551d149e0729501e52681ca530794a86a29480e52a1b4) (.leaf 0xb1a1e963c102c700858e840b1e1e963a3a2c707a58c8f4b1b681630402c687a58b8f4b151d16283d2c4c7a58cb38b0c341600352c2414d8881ea16011630ce2c2d365279a0b171bd5fe352c401558401da1501162c372c3c14531b38b0a4d962a682c5c7ad8b0eaa4d1a961c0aa8500458a100b130214c4ce2c4938d86a6cb111ed6203d6c3c6ed210d4b0e0255fc0229859c5861b6b0b36b482682c286f57e8d4a130116123a2a880e5849b4b070516103d2c1c1a5841c0b0738160c102c101a58281cb061e96083d2c147a5821b4b030816040a2c0c7a5810f4b011d1600372bfc7453026cafd3416023d6c007557f8e9a401a95fc07a8480457d9a8af40695f8d02bcc20579034af10695e00d2bc8da57d9a8afb3515d80d2bac1a575034ae90695d00a2b9c1a573034ae50695ce0d2be87457d0f4ae10695f4702b801a56f834ade0695be0d2b742056e034adb06958c0d2be42056a840af96715f09b2b54dad1f9a0ad41a958c0a68440457c040af76715b29b2bbcdad1e1a0ad31a9420022bd8d457a828af46715009b2b5cd05690d4ae805341e022bcd9c577a75ad64d9496682b446a57081da0e0115e46d2bc46e57801caef6815dc702bb40e5760e8aeb0215d4402ba4085741b4ae70695cc0a2b940e5721b0ae30815c40a2b84e0570040adf0695bc072b74de56e040adb0515b4cf2b654052e338ad84e35ae6dab58dad1d9a0ad01a941a022b541a56aa80ad20395a20a2b501456a034a5a4d95a66a6b40d05690eaad11d347435283004567a7cacd1d159c9c2b306e565828aca05159a3d2b201a5669c0acc1e958e0d2b307456301cacb0695900a2b281a56381cacb3695943d2b24145641c0ac71d15700d2b18205630f4ac335156a0a2acc20562b40ac43695600a2b0cd4559028ac43695840d2ab8145619a8ab10515843d2ab4205609a8ac03815580d2b00e0555834abf351582702a680e5601a8aaa069532072b054054c040aa90694b2ce2b053b55fa6cac036d57c682a3c6a554036)))) (.node (.node (.node (.leaf 0xb7a4e96f23a2d6d405bca74b780516920a2ddc6e5bb1a8b480396dc372da19c5bb26cb753416ee3aadc874d0d8d4a050116ea6a2dac6e5ba0f4b731e96e46d2dc06e5ba0e8b731b9696702d1c0e5b8900b723516e46d2dc07a5b89bcb701d16dc3a2dbd405b69b4b6f3796d83a2d180e5b3b38b6e4ed6d6682db478db60e9b6a1a96a60a6810045b50dcb400516d06a2da40e5b41c0b671b96ce3a2d14145a2028b430516cc0a2bdc0e57b01caf50216ca6d2d90d45b09a8af40396c66d2d89a057981caf20395e2072bc0085788dcaef0395dc072bb4085b09a8b613516c03a2d6c6e5ad0dcb5f1d16b2372d586e57401cacb021594042b9c0e57301cae50395ca072b900e57181cae2039592042d780e5668f4ae1039590042b800e56f81cade0395bc072c7c145ae81cacc1e958e042d6c745ad0e8b583696b8042d5c74533338b5b4ed6b49d6d3d365ac9a5b563416b03c6d5c74daa0d4b5306b6aa04a808045aa828b541b96a6372d4c7457c81cb520815b4072b640e5a8834ad80395ae072d419e56b01cb1a03969e372ae0085a78e8af803969c6a2d35a05a4040b4b1d16986a2d2c7a5a59c0b470816946f2d18205a481cb481b96903d2d18085a381cb4706968c072d00da5a2834b44039686042d14e05a21c0b433815aa072d086e5a0b40b4036967ed02cf06e59d8dcb3a1d162e3a2cf46e58b0dcb3e05167c3a2c380e59c810b0a1d1670372cf47a597010b3d201678402cb40859d8f4b2c021678a029959c59e276b384d966c682cec7ad9d0e5b251a96720aacc814d0c808b3750166c3a2ca40859a8dcb340396643d2cc40859a034b342016663a2cc86e5990f4b31069662072cb40e5980fcb2c03965c072cac74597828b2a03965c4029919c596a76b293416583d6c906a595831b2a053650022ca0085009c0b2736964c372c946e593100b251d1648042c900e591840b20039644102c841a5919a8b1e0396466d2c886e58e81cb221d1642372c84745901a8b1c0396406d2c7c2058f9bc) (.leaf 0xbd33697a4402f1c7a5e8010bd235160c072f48da5e39b4bb91b978e6a2c100e58281cbc73517a2072f447a5e81a8b050397a06d2ee06e5e781cbcf0696660a2d74205e6274bcb3517946a2f24e05e733cbbb1d179ad02f20d45e49c0bba1b9664072f2ce05e1100a9a0217926a2f047454c810bcb501530042f31405df900a970217986f2edc0e54b010a746717969daf2938de426cbc936d786682e946f5188d4b7206b78807aa70094f7808bc736978c3d2f14085e20f4bbe0697866a2ef47454a810aa2039784a02a6c085e10e8bc120177e6d2f04e059881ca726717849daef1365e09b6bc034b77a682efc78dda0d4b7006b5980a6ef80f5db0129ed0117603d2ef0745dd9b4bbb381774372ee87a5dc8f4bb80217723a2ee0745db8e8bb71e976c0d2ed8145da9a8a9202176ad02ed074548810bb41b97583d2ecda0597828bab3696b8102ea8745d48e8bb267974e6d2ec5a05d80f4ba61d174a372ebc745d70e8b2d03965c072cac145d28dcb2a03975e3d2eb80859481cbac67175a6c6e60d05d50f5b811a96b60d6de414dd101eb930253d4022ea9405c8010b974d974e6d6e20d05ac035ba105571e07aeac08cf3808a6e6717549daea538dd326cba834b72c682e9c78dd28deb871a96d80d6d5c14dd001eb8e0253cc022e947a5d20f4ba30214d8ce2e893b5cf9a0b9a1a97420c6e8014dc0008b9e08173a0d2e71405cd83cb9a0394d69b2e64db5cc1aab971cb72c376dfc6a5ca832b6b0536ac076e34094f2808b573696aa0d2e4c145c90f4b944e17220a2e400e5c78f4b8e0514d2ce2e4d3b5c69a0b921e37223a6e306a5c8036b8f06371c0a6e1004546040b8c039716102e281a5c58e8b8a1d17123a2e140e5c41a8b871b9712d02e20785c38e8b86079708042e1874516810b85681708072e0c7a5c10dcb811b97069d2ca0085c1276a684d97026aadfc6a5bf032b6a0536a8076e00094f2008b7e1b96fa042df0085bc028afb3516c26a2decda5bd9b4b7a3516f4702de46e5bd280)) (.node (.leaf 0xbdd1d14709b28d4d05ee0e9bb31bd450352d881ad9f82ab1b03d5f8076b14094ff008b626818123730247a604280c064e9810ce301d365f08f5be81bb44e352dec0ed620129fd01180ea02fc0da603338c054d97c03d68986a5b0835afb03b58604a7f004602a74be1369584043004da58c81cb180397fe372c48085ff100b11021620042cf80e587810bfe2018083d2ff46e586810bfc381618072c2c0e5fe1c0c031d1678072f6c6ed8b828b3d03961c072ce408585028b3803966e0a2cd80e6010e8bad1b9758373000da600b38bee3417963d688c6a5bd029bf903d58204a7e404600338bfc3417ce3a6ff86f5e48dda221a958004a7dc0453f338bff4e37fa9b2ff87b5f68d4b7706b7f004a7d80453eb38bfc36d7d86828846a5bb035bf703d57e04a7d4045d28f4bfb20178e3d2fe8085fd9b4bc736978c372fe8da5e28dcbf9201744042fe54053e338bf94ed7ee9b2fd8d05f88d4bf80557880a688004593100bf61d173e042fd4205fa01cbf536973c372e746e5fa1b4b9c1b97e40a2fcc1e5f881cbf33697363729440e5f9280bf11d1734042fc0da5f79a8b991b97dc702e606e5f8280bee3697de9d69ed365f71aabec3417da37af0c6ed0f8d4beb0656ea0a6af8094fa008beb35172a372fa80e55a810ab40217d2042acc08559010be0351562042fa0da558010aaf0217d06d2ab808556810be7381612072ab0085f39c0aab0217ce6a2aa808554810bcb5017ce6d2aa008550810aa00217cc072f981a5f2828be43697b43a2f8cd45f01a8be23697b23a2f60745eb8e8bd61d17c26d2f80d45f09b4be0351796702f086e5e49a8bc11b9780372f2d405d28f4bc41e977c042f0cd45de8dca9f02153c042f54745d80dcbbc1b97bed02f787a5ee8dcbdc6817b0402f6ce65dd8f4b080397b6732f6cda5eda82bba1e953a042f693e59a01cbd86717b29caf55365e99a0bbb1d3468352d2c1ad66829bd403d60e04abe808cf8008bd73817ac372ee87a5ea9c0bd40697a8402a059c5e98e8) (.leaf 0x6110dcc190218300430986e6128dcc261d184a3a308c746121a8c244e98469c3048086108e8c221b983a0d30853a610028c2034983e04307c0e60fa74c1e35183c6d30787860e8e8c1d0218360430706e60e030c1b03983604306c0e60c81cc1805182e0d3068d460b028c140398346a30541460981cc191d18323a30607a60c0f4c181b98303a305cd860b1a8c151d182a363050746099a4c121b98249d3044d46081a8c114e18206d302c086078e8c0e1d181a3a303d386070f4c0c03981a04303074606024c0b351816392df01a5bc040a494d9452023018da5f48f4c053698149d3029405ef0e8))) (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf 0x0) (.leaf 0x0))))))
def sFullLinks : Nat → Option (Nat → Option Nat) := dagLookupLinksChunk sFullIdxTree 4 8 19 6 sFullLinkTree 5 8 11 12 7
def sFullTags := dagTraceTags sFullMask 110 sFullRootTags 10 sFullData
def sFullStates := dagTrace sFullMask sFullStock 10 sFullData
def sFullCheck := dagCheckNode sFullMask sFullGoal sFullChart (dagKnownCloses sFullGoal sFullCuts) 0 3111 sFullStates sFullLinks sFullSample sFullTags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullRoots : dagCheckRoots sFullMask sFullGoal sFullChart (dagKnownCloses sFullGoal sFullCuts) sFullSample sFullRootTags 0 (dagRef 3111 sFullStates sFullLinks 0) sFullStock 10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock0 : treeBlock 0 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock64 : treeBlock 64 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock128 : treeBlock 128 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock192 : treeBlock 192 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock256 : treeBlock 256 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock320 : treeBlock 320 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock384 : treeBlock 384 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock448 : treeBlock 448 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock512 : treeBlock 512 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock576 : treeBlock 576 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock640 : treeBlock 640 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock704 : treeBlock 704 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock768 : treeBlock 768 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock832 : treeBlock 832 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock896 : treeBlock 896 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock960 : treeBlock 960 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock1024 : treeBlock 1024 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock1088 : treeBlock 1088 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock1152 : treeBlock 1152 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock1216 : treeBlock 1216 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock1280 : treeBlock 1280 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock1344 : treeBlock 1344 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock1408 : treeBlock 1408 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock1472 : treeBlock 1472 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock1536 : treeBlock 1536 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock1600 : treeBlock 1600 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock1664 : treeBlock 1664 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock1728 : treeBlock 1728 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock1792 : treeBlock 1792 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock1856 : treeBlock 1856 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock1920 : treeBlock 1920 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock1984 : treeBlock 1984 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock2048 : treeBlock 2048 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock2112 : treeBlock 2112 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock2176 : treeBlock 2176 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock2240 : treeBlock 2240 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock2304 : treeBlock 2304 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock2368 : treeBlock 2368 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock2432 : treeBlock 2432 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock2496 : treeBlock 2496 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock2560 : treeBlock 2560 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock2624 : treeBlock 2624 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock2688 : treeBlock 2688 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock2752 : treeBlock 2752 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock2816 : treeBlock 2816 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock2880 : treeBlock 2880 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock2944 : treeBlock 2944 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock3008 : treeBlock 3008 64 sFullCheck = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullBlock3072 : treeBlock 3072 39 sFullCheck = true := by decide +kernel
theorem sFullBlocks : treeBlock 0 3111 sFullCheck = true := (@treeBlock_merge 0 1536 1575 sFullCheck (@treeBlock_merge 0 768 768 sFullCheck (@treeBlock_merge 0 384 384 sFullCheck (@treeBlock_merge 0 192 192 sFullCheck (@treeBlock_merge 0 64 128 sFullCheck sFullBlock0 (@treeBlock_merge 64 64 64 sFullCheck sFullBlock64 sFullBlock128)) (@treeBlock_merge 192 64 128 sFullCheck sFullBlock192 (@treeBlock_merge 256 64 64 sFullCheck sFullBlock256 sFullBlock320))) (@treeBlock_merge 384 192 192 sFullCheck (@treeBlock_merge 384 64 128 sFullCheck sFullBlock384 (@treeBlock_merge 448 64 64 sFullCheck sFullBlock448 sFullBlock512)) (@treeBlock_merge 576 64 128 sFullCheck sFullBlock576 (@treeBlock_merge 640 64 64 sFullCheck sFullBlock640 sFullBlock704)))) (@treeBlock_merge 768 384 384 sFullCheck (@treeBlock_merge 768 192 192 sFullCheck (@treeBlock_merge 768 64 128 sFullCheck sFullBlock768 (@treeBlock_merge 832 64 64 sFullCheck sFullBlock832 sFullBlock896)) (@treeBlock_merge 960 64 128 sFullCheck sFullBlock960 (@treeBlock_merge 1024 64 64 sFullCheck sFullBlock1024 sFullBlock1088))) (@treeBlock_merge 1152 192 192 sFullCheck (@treeBlock_merge 1152 64 128 sFullCheck sFullBlock1152 (@treeBlock_merge 1216 64 64 sFullCheck sFullBlock1216 sFullBlock1280)) (@treeBlock_merge 1344 64 128 sFullCheck sFullBlock1344 (@treeBlock_merge 1408 64 64 sFullCheck sFullBlock1408 sFullBlock1472))))) (@treeBlock_merge 1536 768 807 sFullCheck (@treeBlock_merge 1536 384 384 sFullCheck (@treeBlock_merge 1536 192 192 sFullCheck (@treeBlock_merge 1536 64 128 sFullCheck sFullBlock1536 (@treeBlock_merge 1600 64 64 sFullCheck sFullBlock1600 sFullBlock1664)) (@treeBlock_merge 1728 64 128 sFullCheck sFullBlock1728 (@treeBlock_merge 1792 64 64 sFullCheck sFullBlock1792 sFullBlock1856))) (@treeBlock_merge 1920 192 192 sFullCheck (@treeBlock_merge 1920 64 128 sFullCheck sFullBlock1920 (@treeBlock_merge 1984 64 64 sFullCheck sFullBlock1984 sFullBlock2048)) (@treeBlock_merge 2112 64 128 sFullCheck sFullBlock2112 (@treeBlock_merge 2176 64 64 sFullCheck sFullBlock2176 sFullBlock2240)))) (@treeBlock_merge 2304 384 423 sFullCheck (@treeBlock_merge 2304 192 192 sFullCheck (@treeBlock_merge 2304 64 128 sFullCheck sFullBlock2304 (@treeBlock_merge 2368 64 64 sFullCheck sFullBlock2368 sFullBlock2432)) (@treeBlock_merge 2496 64 128 sFullCheck sFullBlock2496 (@treeBlock_merge 2560 64 64 sFullCheck sFullBlock2560 sFullBlock2624))) (@treeBlock_merge 2688 192 231 sFullCheck (@treeBlock_merge 2688 64 128 sFullCheck sFullBlock2688 (@treeBlock_merge 2752 64 64 sFullCheck sFullBlock2752 sFullBlock2816)) (@treeBlock_merge 2880 128 103 sFullCheck (@treeBlock_merge 2880 64 64 sFullCheck sFullBlock2880 sFullBlock2944) (@treeBlock_merge 3008 64 39 sFullCheck sFullBlock3008 sFullBlock3072))))))
theorem sFullKnown : Known sFullCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s2Lower) s5Lower) s8Lower) s0Lower) s7Lower) s9Lower) s10Lower) s4Lower) s3Lower) s11Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullLower : Lower sFullMask sFullStock sFullGoal 11 := by
  apply lowerDag (bounds := sFullCuts) _ _ _ _ _ sFullKnown _ sFullRoots sFullBlocks
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold sFullStock; decide +kernel
  · simp only [sFullCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end PEqualNP.Outside.L_meta_60697

open PEqualNP.Outside.L_meta_60697 in
theorem PEqualNP.Outside.L_meta_60697 :
    ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧
      ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
        (4311861 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  let raw : List (BitVec 21) := [0x3f, 0x7c2, 0x7884, 0x39108, 0xd2210, 0x1a4420]
  let goal : BitVec 21 := 0x13db5
  have root : Lower (fullMask 21) (raw.map BitVec.toNat) goal.toNat 11 :=
    promiseLowerStock (by decide +kernel) sFullLower
  exact twoLitLower raw goal 4311861 (by decide +kernel) (by decide +kernel) root (by decide)
