import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60664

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
    if (i >>> d) &&& 1 == 0 then chunkGet l d i else chunkGet r d i

def chunkUnpack (t : ChunkTree) (depth chunkBits width index : Nat) : Nat :=
  let chunk := chunkGet t depth (index >>> chunkBits)
  unpack chunk width (index &&& ((1 <<< chunkBits) - 1))

def chunkDecodeNode (t : ChunkTree) (depth chunkBits parentWidth width index : Nat) : Nat × Nat :=
  let entry := chunkUnpack t depth chunkBits width index
  (entry &&& ((1 <<< parentWidth) - 1), entry >>> parentWidth)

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

def dagBoundCloses (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) : Bool :=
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

theorem dagBoundClosesEq (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (bound : (Nat × List Nat × Nat × Nat)) :
    dagBoundCloses target state bound = boundCloses target state bound := by
  obtain ⟨fuel, ws, history⟩ := state
  obtain ⟨mask, stock, lower, goal⟩ := bound
  simp [dagBoundCloses, boundCloses, dagForceWordsEq, dagForceWordEq, Nat.blt_eq]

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


def dagTrace (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ previous j =>
      let (parent, token) := forest j
      if parent == 0 then
        if token < 2 ^ stock.length then some (rootState stock fuel token) else none
      else (previous (parent - 1)).bind (childState mask token)) (fuel + 1)) i

def dagRef (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (links : Nat → Nat → Option Nat) (parent token : Nat)
    (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
  match links parent token with
  | none => false
  | some destination =>
    Nat.blt destination count &&
      match states destination with
      | none => false
      | some saved =>
        saved.1 == state.1 && saved.2.1 == state.2.1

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
  let dx := if keep.testBit 0 then 0 else dagSignalContrast directed full x
  let dy := if op == 2 || keep.testBit 1 then 0 else dagSignalContrast directed full y
  let rest := counts.2.2 ||| (counts.2.1 ^^^ (counts.2.1 &&& dx &&& dy)) |||
    (counts.1 ^^^ (counts.1 &&& (dx ||| dy)))
  dagForceWord ((rest ||| dagSignalContrast directed full out) ^^^ full) (fun missing =>
    if Nat.beq missing 0 then [] else [unpack sample.1 10 (dagHighest missing)])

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

def dagOneNotPrepCPS (mask : Nat) (c : { rows : List Nat // rows.length = 24 }) :
    List Nat → Nat → (List (Nat × Nat × Nat × Nat) → Nat → Nat → Nat → Bool) → Bool
  | [], covP, k => k [] 0 0 covP
  | w :: ws, covP, k =>
    dagForceWord (dagRectW (chartWord c w)) (fun pk =>
      dagForceWord (Nat.lor covP pk) (fun cp' =>
        dagOneNotPrepCPS mask c ws cp' (fun rest rAll rNeg covPOut =>
          if Nat.beq (Nat.land covPOut PackedRect.full) PackedRect.full then true
          else
            dagForceWord (dagRectW (chartWord c (mask ^^^ w))) (fun nk =>
              dagForceWord (Nat.lor rAll (Nat.lor pk nk)) (fun a' =>
                dagForceWord (Nat.lor rNeg nk) (fun n' =>
                  k ((pk, nk, a', n') :: rest) a' n' covPOut))))))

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

def dagOneNotOK (mask : Nat) (c : { rows : List Nat // rows.length = 24 }) (ws : List Nat) : Bool :=
  dagOneNotPrepCPS mask c ws 0 (fun prep _ _ covP =>
    if Nat.beq (Nat.land covP PackedRect.full) PackedRect.full then true
    else dagForceWord (Nat.xor (Nat.land covP PackedRect.full) PackedRect.full) (fun u =>
      dagForceWord (dagHull u) (fun H => dagOneNotBnb H prep 0 0 [])))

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

theorem dagOneNotPrepCPS_eq (mask : Nat) (c : { rows : List Nat // rows.length = 24 })
    (ws : List Nat) (covP : Nat)
    (k : List (Nat × Nat × Nat × Nat) → Nat → Nat → Nat → Bool)
    (hkFull : ∀ r a n cp, Nat.beq (Nat.land cp PackedRect.full) PackedRect.full = true → k r a n cp = true) :
    dagOneNotPrepCPS mask c ws covP k =
      let p := dagOneNotPrep mask c ws
      k p (match p with | [] => 0 | (_, _, a, _) :: _ => a)
          (match p with | [] => 0 | (_, _, _, n) :: _ => n)
          (ws.foldl (fun a w => Nat.lor a (PackedRect.rectW (chartWord c w))) covP) := by
  induction ws generalizing covP k with
  | nil => rfl
  | cons w ws ih =>
    simp only [dagOneNotPrepCPS, dagForceWordEq, dagRectW_eq]
    rw [ih _ _ (fun r a n cp h => by simp only [h, ↓reduceIte])]
    simp only [dagOneNotPrep, dagForceWordEq, dagRectW_eq, List.foldl_cons]
    by_cases hfull : Nat.beq (Nat.land (ws.foldl (fun a w => Nat.lor a (PackedRect.rectW (chartWord c w)))
        (Nat.lor covP (PackedRect.rectW (chartWord c w)))) PackedRect.full) PackedRect.full = true
    · simp only [hfull, ↓reduceIte, hkFull _ _ _ _ hfull]
    · simp only [hfull, Bool.false_eq_true, ↓reduceIte]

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
  rw [dagOneNotPrepCPS_eq _ _ _ _ _ (fun _ _ _ _ h => by simp only [h, ↓reduceIte])]
  dsimp only
  set covP := ws.foldl (fun a w => Nat.lor a (PackedRect.rectW (chartWord c w))) 0
  set u := Nat.xor (Nat.land covP PackedRect.full) PackedRect.full
  by_cases hfull : Nat.beq (Nat.land covP PackedRect.full) PackedRect.full = true
  · simp only [hfull, ↓reduceIte]
  · simp only [hfull, Bool.false_eq_true, ↓reduceIte, dagForceWordEq, dagHull_eq]
    have huNe : u ≠ 0 := by
      intro h
      apply hfull
      have heq : Nat.land covP PackedRect.full = PackedRect.full := by
        apply Nat.eq_of_testBit_eq; intro q
        have hq : u.testBit q = false := by rw [h]; simp
        simp only [u, PackedRect.tb_xor] at hq
        cases ha : (Nat.land covP PackedRect.full).testBit q <;> cases hb : PackedRect.full.testBit q <;> simp_all
      rw [heq]; exact Nat.beq_refl _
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
  ws.length > fuel + 1 ||
    (!ws.contains goal &&
      (fuel == 0 ||
        (if ws.length == fuel + 1 then
           chart.any (fun c => !dagRectOK1 (ws.map (chartWord c)))
         else if ws.length == fuel then
           chart.any (fun c => !dagOneNotOK mask c ws)
         else false) ||
        cut state))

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
  let keep := token % 4
  let op := token / 4 % 3
  let x := bank.getD (token / (4*3*16)) (0,0,0)
  let y := bank.getD (token / (4*3) % 16) (0,0,0)
  let tag := (dagGateWord mask op x.1 y.1, dagGateWord full op x.2.1 y.2.1, dagGateWord full op x.2.2 y.2.2)
  dagTagInsert tag (dagTagKeep (op == 2 || keep.testBit 1) y.1 (dagTagKeep (keep.testBit 0) x.1 bank))

def dagTraceTags (mask width : Nat) (root : List (Nat × (Nat × Nat))) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : List (Nat × Nat) :=
  let tags := (Nat.rec (motive := fun _ => Nat → List (Nat × (Nat × Nat))) (fun _ => [])
    (fun _ previous j =>
      let (parent, token) := forest j
      if Nat.beq parent 0 then dagTagRoot root token
      else dagTagStep mask (fullMask width) token (previous (parent-1))) (fuel+1)) i
  List.rec [] (fun tag _ rest => tag.2 :: rest) tags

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
  let n := state.2.1.length
  let fuel := state.1
  (n ≤ 16) && !state.2.1.contains goal &&
  dagForceWord (dagPackWords state.2.1) (fun packed =>
    dagForceWord (dagLaneMarks n) (fun marks =>
      dagForceCache tags (fun tags =>
    dagForceWord (fullMask sample.2) (fun full =>
      dagOptCountSigns (Nat.ble n fuel) false full tags (fun normal =>
        dagOptCountSigns (Nat.ble fuel (n + 1)) true full tags (fun tight =>
          let visit := fun a b op retains =>
            dagForceWord (state.2.1.getD a 0) (fun x =>
              dagForceWord (state.2.1.getD b 0) (fun y =>
                dagForceWord (dagGateWord mask op x y) (fun out =>
                  if Nat.beq out 0 || Nat.beq out mask || state.2.1.contains out then true
                  else
                    let xs := tags.getD a (0,0)
                    let ys := tags.getD b (0,0)
                    dagForceWord (dagGateWord full op xs.1 ys.1) (fun up =>
                      dagForceWord (dagGateWord full op xs.2 ys.2) (fun down =>
                        treeBlock 0 retains (fun keep =>
                          let token := gateToken a b op keep
                          if dagTooWide n fuel token then true else
                            let directed := dagSizeFloor n op keep == (fuel-1)+1
                            let pairs := dagSampleMiss sample full normal tight xs ys (up,down) directed op keep
                            let erased := dagOmitted a b (keep.testBit 0) (op == 2 || keep.testBit 1)
                            if dagPackedPair mask goal packed marks erased out directed pairs then true
                            else match dagDirectChild mask state a b op keep x y out with
                            | none => true
                            | some (fuel', ws, history) => dagForceWords ws (fun forced =>
                              let child := (fuel', forced, history)
                              refFast token child || dagLocalNoPart mask goal chart cut child ||
                                refSlow child (dagNextTags state.2.1 tags op keep x y out (up, down)))))))))
          let uRetains := if Nat.blt n fuel then 2 else if Nat.beq n fuel then 1 else 0
          let bRetains := if Nat.blt n fuel then 4 else if Nat.beq n fuel then 3 else if Nat.beq n (fuel + 1) then 1 else 0
          treeBlock 0 n (fun a =>
            (if Nat.beq uRetains 0 then true else visit a a 2 uRetains) &&
            treeBlock (a+1) (n-(a+1)) (fun b =>
              treeBlock 0 2 (fun op => if Nat.beq bRetains 0 then true else visit a b op bRetains)))))))))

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
    (links : Nat → Nat → Option Nat)
    (sample : (Nat × Nat)) (tags : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, history) => dagForceWords ws (fun forced =>
      dagStateOK mask forced && dagCheckChildren mask goal chart cut
        (dagRef count states links (i+1))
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
    simp [dagLocalNoPart, fit, hm]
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
    simp [dagLocalNoPart, fit, hz, tight, noCut, noChart]
  · by_cases near : ws.length = fuel
    · have noOneNot : chart.any (fun c => !dagOneNotOK mask c ws) = false := by
        cases opt : chart with
        | none => rfl
        | some c =>
          have vt : WordViable mask goal (fuel,ws,[]) := viable
          have ok := nearTightOneNot masked (chartOK c opt) allM near vt
          simp [ok]
      simp [dagLocalNoPart, fit, hz, tight, near, noCut, noOneNot]
    · simp [dagLocalNoPart, fit, hz, tight, near, noCut]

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
    simp [dagLocalNoPart, tooMany] at openChild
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
          simp [Nat.blt_eq, h1, h2]
      · have tb0 : (1 : Nat).testBit 0 = true := rfl
        simp only [dagSizeFloor, tb0, ↓reduceIte, beq_self_eq_true, Bool.true_or] at narrowLt
        have h1 : state.2.1.length < state.1 := by omega
        simp [Nat.blt_eq, h1]
    have huNz : Nat.beq (if Nat.blt state.2.1.length state.1 then 2 else if Nat.beq state.2.1.length state.1 then 1 else 0) 0 = false :=
      Bool.eq_false_iff.mpr (fun h => by have := Nat.beq_eq.mp h; omega)
    simp only [huNz, Bool.false_eq_true, ↓reduceIte, dagForceWordEq, hfresh] at unary
    have atKeep := treeBlock_at unary (i := keep) (Nat.zero_le _) (by simpa using huKeep)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := a) (op := 2)
      (keep := keep) (by omega) (by decide) (by omega)
    have direct := fields.trans eval
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,slowOpen,Bool.or_false] using atKeep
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
          · simp [Nat.blt_eq, h1, h2]
          · have h3 : state.2.1.length = state.1 + 1 := by omega
            simp [Nat.blt_eq, h1, h2, h3]
      · have tb0 : (1 : Nat).testBit 0 = true := rfl
        have tb1 : (1 : Nat).testBit 1 = false := rfl
        simp only [dagSizeFloor, tb0, tb1, hop2, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at narrowLt
        by_cases h1 : state.2.1.length < state.1
        · simp [Nat.blt_eq, h1]
        · have h2 : state.2.1.length = state.1 := by omega
          simp [Nat.blt_eq, h1, h2]
      · have tb0 : (2 : Nat).testBit 0 = false := rfl
        have tb1 : (2 : Nat).testBit 1 = true := rfl
        simp only [dagSizeFloor, tb0, tb1, hop2, Bool.or_true, Bool.false_eq_true, ↓reduceIte] at narrowLt
        by_cases h1 : state.2.1.length < state.1
        · simp [Nat.blt_eq, h1]
        · have h2 : state.2.1.length = state.1 := by omega
          simp [Nat.blt_eq, h1, h2]
      · have tb0 : (3 : Nat).testBit 0 = true := rfl
        have tb1 : (3 : Nat).testBit 1 = true := rfl
        simp only [dagSizeFloor, tb0, tb1, hop2, Bool.or_true, ↓reduceIte] at narrowLt
        have h1 : state.2.1.length < state.1 := by omega
        simp [Nat.blt_eq, h1]
    have hbNz : Nat.beq (if Nat.blt state.2.1.length state.1 then 4 else if Nat.beq state.2.1.length state.1 then 3 else if Nat.beq state.2.1.length (state.1 + 1) then 1 else 0) 0 = false :=
      Bool.eq_false_iff.mpr (fun h => by have := Nat.beq_eq.mp h; omega)
    have atB := treeBlock_at binary (i := b) (by omega) (by omega)
    have atOp := treeBlock_at atB (i := op) (Nat.zero_le _) (by simpa using hop)
    simp only [hbNz, Bool.false_eq_true, ↓reduceIte, dagForceWordEq, hfresh] at atOp
    have atKeep := treeBlock_at atOp (i := keep) (Nat.zero_le _) (by simpa using hbKeep)
    have fields := dagDirectChildEq (mask := mask) (state := state) (a := a) (b := b) (op := op)
      (keep := keep) (by omega) (by omega) hk
    have direct := fields.trans eval
    have early := dagEarlyOpen masked viable nd direct
    rcases child with ⟨fuel,ws,history⟩
    simpa only [narrow,Bool.false_eq_true,ite_false,fields,eval,dagForceWordsEq,early,openChild,slowOpen,Bool.or_false] using atKeep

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

theorem dagLinked {mask goal : Nat} {count : Nat}
    {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {links : Nat → Nat → Option Nat} {parent token : Nat}
    {state : (Nat × List Nat × List (Nat × Nat × Nat))}
    (linked : dagRef count states links parent token state = true)
    {k t : Nat} (live : LiveWord mask goal k t state.2.1.toFinset) :
    ∃ j saved, j < count ∧ states j = some saved ∧ saved.1 = state.1 ∧
      LiveWord mask goal k t saved.2.1.toFinset := by
  unfold dagRef at linked
  cases hl : links parent token with
  | none => simp [hl] at linked
  | some destination =>
    rw [hl] at linked
    simp only [Bool.and_eq_true, Nat.blt_eq] at linked
    rcases linked with ⟨bound, rest⟩
    cases hs : states destination with
    | none => simp [hs] at rest
    | some saved =>
      rw [hs] at rest
      simp only [Bool.and_eq_true, beq_iff_eq] at rest
      refine ⟨destination, saved, bound, hs, rest.1, ?_⟩
      rwa [rest.2]

theorem dagAllNodes {mask goal : Nat} {fuel inlineDepth count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)}
    {forest : (Nat → Nat × Nat)} {links : Nat → Nat → Option Nat}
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
    obtain ⟨j, dest, bound, restore, fuelEq, tail⟩ := dagLinked r clive
    exact ih child.1 below j dest bound restore fuelEq k' t' fits tail

theorem lowerDag {mask goal : Nat} {fuel inlineDepth count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {links : Nat → Nat → Option Nat}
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
    Nat → Nat → Option Nat := fun parent token =>
  dagForceWord (chunkUnpack indexTree indexDepth indexChunkBits indexWidth parent) (fun entry =>
    dagForceWord (entry &&& ((1 <<< sizeBits) - 1)) (fun size =>
      if Nat.beq size 0 then none
      else
        dagForceWord (entry >>> sizeBits) (fun offset =>
          dagForceWord (offset + size) (fun hi0 =>
            let width := tokenBits + destinationBits
            let tmask := (1 <<< tokenBits) - 1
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
                  else none) trials) offset hi0)))))

def dagLookupLinks (index data indexWidth sizeBits tokenBits destinationBits trials : Nat) :
    Nat → Nat → Option Nat := fun parent token =>
  dagForceWord (unpack index indexWidth parent) (fun entry =>
    dagForceWord (entry &&& ((1 <<< sizeBits) - 1)) (fun size =>
      if Nat.beq size 0 then none
      else
        dagForceWord (entry >>> sizeBits) (fun offset =>
          dagForceWord (offset + size) (fun hi0 =>
            let width := tokenBits + destinationBits
            let tmask := (1 <<< tokenBits) - 1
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
                  else none) trials) offset hi0)))))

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


def s0Mask : Nat := 0x40253
def s0Goal : Nat := 0x241
def s0Stock : List Nat := [0x13, 0x242, 0x40210]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0Stock, 5, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 9, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1, 4, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], rfl⟩
def s0Sample : (Nat × Nat) := (0x249224299188609a4020020, 9)
def s0RootTags := dagTagBases s0Stock 0x703f007 0x6d892db 9
def s0Data : Nat → Nat × Nat := fun i => decodeNode 2 10 0x3750e41c i
def s0Links : Nat → Nat → Option Nat := dagLookupLinks 0xcc61 0x2dd43807 4 2 8 2 3
def s0Tags := dagTraceTags s0Mask 9 s0RootTags 4 s0Data
def s0States := dagTrace s0Mask s0Stock 4 s0Data
def s0Check := dagCheckNode s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) 0 3 s0States s0Links s0Sample s0Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Sample s0RootTags 0 (dagRef 3 s0States s0Links 0) s0Stock 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block0 : treeBlock 0 3 s0Check = true := by decide +kernel
theorem s0Blocks : treeBlock 0 3 s0Check = true := s0Block0
theorem s0Known : Known s0Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Lower : Lower s0Mask s0Stock s0Goal 5 := by
  apply lowerDag (bounds := s0Cuts) _ _ _ _ _ s0Known _ s0Roots s0Blocks
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s0Stock; decide +kernel
  · intro b h; cases h

def s1Mask : Nat := 0x58340
def s1Goal : Nat := 0x8240
def s1Stock : List Nat := [0x340, 0x18100, 0x50200]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1Stock, 5, s1Goal)
def s1Cuts : List (Nat × List Nat × Nat × Nat) := []
def s1Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 9, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 8, 16, 18, 18, 18, 18, 18, 18, 18, 18, 18, 18], rfl⟩
def s1Sample : (Nat × Nat) := (0x24f83d0f926094264681906, 9)
def s1RootTags := dagTagBases s1Stock 0xe3803f 0x6d9b649 9
def s1Data : Nat → Nat × Nat := fun i => decodeNode 2 7 0x1d5a9c i
def s1Links : Nat → Nat → Option Nat := dagLookupLinks 0xcc61 0x175687 4 2 5 2 3
def s1Tags := dagTraceTags s1Mask 9 s1RootTags 4 s1Data
def s1States := dagTrace s1Mask s1Stock 4 s1Data
def s1Check := dagCheckNode s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) 0 3 s1States s1Links s1Sample s1Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Roots : dagCheckRoots s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) s1Sample s1RootTags 0 (dagRef 3 s1States s1Links 0) s1Stock 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block0 : treeBlock 0 3 s1Check = true := by decide +kernel
theorem s1Blocks : treeBlock 0 3 s1Check = true := s1Block0
theorem s1Known : Known s1Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Lower : Lower s1Mask s1Stock s1Goal 5 := by
  apply lowerDag (bounds := s1Cuts) _ _ _ _ _ s1Known _ s1Roots s1Blocks
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s1Stock; decide +kernel
  · intro b h; cases h

def s2Mask : Nat := 0x100463
def s2Goal : Nat := 0x61
def s2Stock : List Nat := [0x23, 0x442, 0x100420]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2Stock, 5, s2Goal)
def s2Cuts : List (Nat × List Nat × Nat × Nat) := []
def s2Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 1, 10, 20, 20, 20, 20, 20, 20, 20, 20, 20, 20], rfl⟩
def s2Sample : (Nat × Nat) := (0x28651826a15450968050020, 9)
def s2RootTags := dagTagBases s2Stock 0xe3803f 0x6d9b649 9
def s2Data : Nat → Nat × Nat := fun i => decodeNode 2 7 0x1d5a9c i
def s2Links : Nat → Nat → Option Nat := dagLookupLinks 0xcc61 0x175687 4 2 5 2 3
def s2Tags := dagTraceTags s2Mask 9 s2RootTags 4 s2Data
def s2States := dagTrace s2Mask s2Stock 4 s2Data
def s2Check := dagCheckNode s2Mask s2Goal s2Chart (dagKnownCloses s2Goal s2Cuts) 0 3 s2States s2Links s2Sample s2Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Roots : dagCheckRoots s2Mask s2Goal s2Chart (dagKnownCloses s2Goal s2Cuts) s2Sample s2RootTags 0 (dagRef 3 s2States s2Links 0) s2Stock 4 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block0 : treeBlock 0 3 s2Check = true := by decide +kernel
theorem s2Blocks : treeBlock 0 3 s2Check = true := s2Block0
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

def s3Mask : Nat := 0x1c6835
def s3Goal : Nat := 0x825
def s3Stock : List Nat := [0x35, 0x6804, 0xc2010, 0x184020]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3Stock, 4, s3Goal)
def s3Cuts : List (Nat × List Nat × Nat × Nat) := []
def s3Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 5, 11, 11, 11, 11, 11, 11, 11, 11, 11, 4, 13, 14, 18, 19, 20, 20, 20, 20, 20, 20, 20], rfl⟩
def s3Sample : (Nat × Nat) := (0xa2e6b92dcb6ac8ba1665915c569485a0a62909c268882a0260901c068080, 24)
def s3RootTags := dagTagBases s3Stock 0x3f000000000fc0fc003ffff 0xd34d346db6db186186041041 24
def s3Data : Nat → Nat × Nat := fun i => decodeNode 1 5 0x1a i
def s3Links : Nat → Nat → Option Nat := dagLookupLinks 0x9 0xd 2 1 4 1 2
def s3Tags := dagTraceTags s3Mask 24 s3RootTags 3 s3Data
def s3States := dagTrace s3Mask s3Stock 3 s3Data
def s3Check := dagCheckNode s3Mask s3Goal s3Chart (dagKnownCloses s3Goal s3Cuts) 0 1 s3States s3Links s3Sample s3Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Roots : dagCheckRoots s3Mask s3Goal s3Chart (dagKnownCloses s3Goal s3Cuts) s3Sample s3RootTags 0 (dagRef 1 s3States s3Links 0) s3Stock 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block0 : treeBlock 0 1 s3Check = true := by decide +kernel
theorem s3Blocks : treeBlock 0 1 s3Check = true := s3Block0
theorem s3Known : Known s3Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Lower : Lower s3Mask s3Stock s3Goal 4 := by
  apply lowerDag (bounds := s3Cuts) _ _ _ _ _ s3Known _ s3Roots s3Blocks
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s3Stock; decide +kernel
  · intro b h; cases h

def s4Mask : Nat := 0x1c6ec0
def s4Goal : Nat := 0xac0
def s4Stock : List Nat := [0x6c0, 0x6880, 0xc2200, 0x184400]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4Stock, 4, s4Goal)
def s4Cuts : List (Nat × List Nat × Nat × Nat) := []
def s4Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 7, 9, 11, 11, 11, 11, 11, 11, 11, 11, 11, 10, 13, 14, 18, 19, 20, 20, 20, 20, 20, 20, 20], rfl⟩
def s4Sample : (Nat × Nat) := (0xa2e6b92dcb6ad4ba2669925c96a549a1e6791dc769d47a1a66919c669946, 24)
def s4RootTags := dagTagBases s4Stock 0x3f000fc0fc003ffff 0xd75d7569a69a186186041041 24
def s4Data : Nat → Nat × Nat := fun i => decodeNode 1 5 0x1a i
def s4Links : Nat → Nat → Option Nat := dagLookupLinks 0x9 0xd 2 1 4 1 2
def s4Tags := dagTraceTags s4Mask 24 s4RootTags 3 s4Data
def s4States := dagTrace s4Mask s4Stock 3 s4Data
def s4Check := dagCheckNode s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) 0 1 s4States s4Links s4Sample s4Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Roots : dagCheckRoots s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) s4Sample s4RootTags 0 (dagRef 1 s4States s4Links 0) s4Stock 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block0 : treeBlock 0 1 s4Check = true := by decide +kernel
theorem s4Blocks : treeBlock 0 1 s4Check = true := s4Block0
theorem s4Known : Known s4Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Lower : Lower s4Mask s4Stock s4Goal 4 := by
  apply lowerDag (bounds := s4Cuts) _ _ _ _ _ s4Known _ s4Roots s4Blocks
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s4Stock; decide +kernel
  · intro b h; cases h

def s5Mask : Nat := 0x1f8039
def s5Goal : Nat := 0x8029
def s5Stock : List Nat := [0x39, 0x38008, 0xd0010, 0x1a0020]
def s5Fact : (Nat × List Nat × Nat × Nat) := (s5Mask, s5Stock, 4, s5Goal)
def s5Cuts : List (Nat × List Nat × Nat × Nat) := []
def s5Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 3, 5, 15, 15, 15, 15, 15, 15, 15, 15, 15, 4, 16, 17, 18, 19, 20, 20, 20, 20, 20, 20, 20], rfl⟩
def s5Sample : (Nat × Nat) := (0xa3e6f93e2f83c8fa16659162581485a0e6390e2380c83a02609022080080, 24)
def s5RootTags := dagTagBases s5Stock 0x3f000000000fc0fc003ffff 0xd34d346db6db186186041041 24
def s5Data : Nat → Nat × Nat := fun i => decodeNode 1 5 0x1a i
def s5Links : Nat → Nat → Option Nat := dagLookupLinks 0x9 0xd 2 1 4 1 2
def s5Tags := dagTraceTags s5Mask 24 s5RootTags 3 s5Data
def s5States := dagTrace s5Mask s5Stock 3 s5Data
def s5Check := dagCheckNode s5Mask s5Goal s5Chart (dagKnownCloses s5Goal s5Cuts) 0 1 s5States s5Links s5Sample s5Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Roots : dagCheckRoots s5Mask s5Goal s5Chart (dagKnownCloses s5Goal s5Cuts) s5Sample s5RootTags 0 (dagRef 1 s5States s5Links 0) s5Stock 3 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Block0 : treeBlock 0 1 s5Check = true := by decide +kernel
theorem s5Blocks : treeBlock 0 1 s5Check = true := s5Block0
theorem s5Known : Known s5Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Lower : Lower s5Mask s5Stock s5Goal 4 := by
  apply lowerDag (bounds := s5Cuts) _ _ _ _ _ s5Known _ s5Roots s5Blocks
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s5Stock; decide +kernel
  · intro b h; cases h

def s6Mask : Nat := 0x5835b
def s6Goal : Nat := 0x8249
def s6Stock : List Nat := [0x1b, 0x342, 0x18108, 0x50210]
def s6Fact : (Nat × List Nat × Nat × Nat) := (s6Mask, s6Stock, 6, s6Goal)
def s6Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact]
def s6Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 3, 6, 9, 15, 15, 15, 15, 15, 15, 15, 15, 1, 4, 8, 16, 18, 18, 18, 18, 18, 18, 18, 18], rfl⟩
def s6Sample : (Nat × Nat) := (0x24f83d0f23c2f92609424890a646819062182690e0340c8308e408010020020, 25)
def s6RootTags := dagTagBases s6Stock 0x7c0007c00f801ff8000003ff 0xd6b5ad318c630a5294a318c63 25
def s6Data : Nat → Nat × Nat := fun _ => (0, 0)
def s6Links : Nat → Nat → Option Nat := fun _ _ => none
def s6Tags := dagTraceTags s6Mask 25 s6RootTags 5 s6Data
def s6States := dagTrace s6Mask s6Stock 5 s6Data
def s6Check := dagCheckNode s6Mask s6Goal s6Chart (dagKnownCloses s6Goal s6Cuts) 0 0 s6States s6Links s6Sample s6Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Roots : dagCheckRoots s6Mask s6Goal s6Chart (dagKnownCloses s6Goal s6Cuts) s6Sample s6RootTags 0 (dagRef 0 s6States s6Links 0) s6Stock 5 = true := by decide +kernel
theorem s6Blocks : treeBlock 0 0 s6Check = true := rfl
theorem s6Known : Known s6Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s0Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Lower : Lower s6Mask s6Stock s6Goal 6 := by
  apply lowerDag (bounds := s6Cuts) _ _ _ _ _ s6Known _ s6Roots s6Blocks
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s6Stock; decide +kernel
  · simp only [s6Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl; decide +kernel

def s7Mask : Nat := 0x5bbc0
def s7Goal : Nat := 0x8ac0
def s7Stock : List Nat := [0x3c0, 0x3880, 0x19100, 0x52200]
def s7Fact : (Nat × List Nat × Nat × Nat) := (s7Mask, s7Stock, 6, s7Goal)
def s7Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact]
def s7Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 7, 9, 11, 15, 15, 15, 15, 15, 15, 15, 15, 8, 12, 13, 16, 18, 18, 18, 18, 18, 18, 18, 18], rfl⟩
def s7Sample : (Nat × Nat) := (0x24f83daf63d0f92e0b6ad8b42e49825a96250991e0769d8741e46819a661906, 25)
def s7RootTags := dagTagBases s7Stock 0x3e007c000001f07c0007fff 0xe739ce2d6b5acc6318c108421 25
def s7Data : Nat → Nat × Nat := fun _ => (0, 0)
def s7Links : Nat → Nat → Option Nat := fun _ _ => none
def s7Tags := dagTraceTags s7Mask 25 s7RootTags 5 s7Data
def s7States := dagTrace s7Mask s7Stock 5 s7Data
def s7Check := dagCheckNode s7Mask s7Goal s7Chart (dagKnownCloses s7Goal s7Cuts) 0 0 s7States s7Links s7Sample s7Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Roots : dagCheckRoots s7Mask s7Goal s7Chart (dagKnownCloses s7Goal s7Cuts) s7Sample s7RootTags 0 (dagRef 0 s7States s7Links 0) s7Stock 5 = true := by decide +kernel
theorem s7Blocks : treeBlock 0 0 s7Check = true := rfl
theorem s7Known : Known s7Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s1Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Lower : Lower s7Mask s7Stock s7Goal 6 := by
  apply lowerDag (bounds := s7Cuts) _ _ _ _ _ s7Known _ s7Roots s7Blocks
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s7Stock; decide +kernel
  · simp only [s7Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl; decide +kernel

def s8Mask : Nat := 0x12856b
def s8Goal : Nat := 0x8069
def s8Stock : List Nat := [0x2b, 0x542, 0x28108, 0x120420]
def s8Fact : (Nat × List Nat × Nat × Nat) := (s8Mask, s8Stock, 6, s8Goal)
def s8Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact]
def s8Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 3, 5, 6, 15, 15, 15, 15, 15, 15, 15, 15, 1, 8, 10, 17, 20, 20, 20, 20, 20, 20, 20, 20], rfl⟩
def s8Sample : (Nat × Nat) := (0x28f8bd4f43c2fa1a265190609a858954541425a0e2350d0308e808814040020, 25)
def s8RootTags := dagTagBases s8Stock 0x3e007c00f801f0000007fff 0xe739ce294a528e739ce108421 25
def s8Data : Nat → Nat × Nat := fun _ => (0, 0)
def s8Links : Nat → Nat → Option Nat := fun _ _ => none
def s8Tags := dagTraceTags s8Mask 25 s8RootTags 5 s8Data
def s8States := dagTrace s8Mask s8Stock 5 s8Data
def s8Check := dagCheckNode s8Mask s8Goal s8Chart (dagKnownCloses s8Goal s8Cuts) 0 0 s8States s8Links s8Sample s8Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Roots : dagCheckRoots s8Mask s8Goal s8Chart (dagKnownCloses s8Goal s8Cuts) s8Sample s8RootTags 0 (dagRef 0 s8States s8Links 0) s8Stock 5 = true := by decide +kernel
theorem s8Blocks : treeBlock 0 0 s8Check = true := rfl
theorem s8Known : Known s8Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s2Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Lower : Lower s8Mask s8Stock s8Goal 6 := by
  apply lowerDag (bounds := s8Cuts) _ _ _ _ _ s8Known _ s8Roots s8Blocks
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s8Stock; decide +kernel
  · simp only [s8Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl; decide +kernel

def s9Mask : Nat := 0x1c0673
def s9Goal : Nat := 0x261
def s9Stock : List Nat := [0x33, 0x642, 0xc0210, 0x180420]
def s9Fact : (Nat × List Nat × Nat × Nat) := (s9Mask, s9Stock, 6, s9Goal)
def s9Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact]
def s9Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 6, 9, 9, 9, 9, 9, 9, 9, 9, 9, 1, 4, 10, 18, 19, 20, 20, 20, 20, 20, 20, 20], rfl⟩
def s9Sample : (Nat × Nat) := (0xa26699254922429a1a669194621826a16659154521425a02609014020020, 24)
def s9RootTags := dagTagBases s9Stock 0xfc0fc0000fff000000fff 0xd34d3469a69a1451450c30c3 24
def s9Data : Nat → Nat × Nat := fun _ => (0, 0)
def s9Links : Nat → Nat → Option Nat := fun _ _ => none
def s9Tags := dagTraceTags s9Mask 24 s9RootTags 5 s9Data
def s9States := dagTrace s9Mask s9Stock 5 s9Data
def s9Check := dagCheckNode s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) 0 0 s9States s9Links s9Sample s9Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Roots : dagCheckRoots s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) s9Sample s9RootTags 0 (dagRef 0 s9States s9Links 0) s9Stock 5 = true := by decide +kernel
theorem s9Blocks : treeBlock 0 0 s9Check = true := rfl
theorem s9Known : Known s9Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s0Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Lower : Lower s9Mask s9Stock s9Goal 6 := by
  apply lowerDag (bounds := s9Cuts) _ _ _ _ _ s9Known _ s9Roots s9Blocks
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s9Stock; decide +kernel
  · simp only [s9Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl; decide +kernel

def s10Mask : Nat := 0x1f8740
def s10Goal : Nat := 0x8240
def s10Stock : List Nat := [0x740, 0x38100, 0xd0200, 0x1a0400]
def s10Fact : (Nat × List Nat × Nat × Nat) := (s10Mask, s10Stock, 6, s10Goal)
def s10Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact]
def s10Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 9, 15, 15, 15, 15, 15, 15, 15, 15, 15, 15, 8, 10, 16, 17, 18, 19, 20, 20, 20, 20, 20, 20], rfl⟩
def s10Sample : (Nat × Nat) := (0x28f9be4f8be0f53d0fa266992629825494268699a4689a0651906, 21)
def s10RootTags := dagTagBases s10Stock 0xfe03f800003fff 0xd5ab53468d068d1a0c183 21
def s10Data : Nat → Nat × Nat := fun _ => (0, 0)
def s10Links : Nat → Nat → Option Nat := fun _ _ => none
def s10Tags := dagTraceTags s10Mask 21 s10RootTags 5 s10Data
def s10States := dagTrace s10Mask s10Stock 5 s10Data
def s10Check := dagCheckNode s10Mask s10Goal s10Chart (dagKnownCloses s10Goal s10Cuts) 0 0 s10States s10Links s10Sample s10Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Roots : dagCheckRoots s10Mask s10Goal s10Chart (dagKnownCloses s10Goal s10Cuts) s10Sample s10RootTags 0 (dagRef 0 s10States s10Links 0) s10Stock 5 = true := by decide +kernel
theorem s10Blocks : treeBlock 0 0 s10Check = true := rfl
theorem s10Known : Known s10Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s1Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Lower : Lower s10Mask s10Stock s10Goal 6 := by
  apply lowerDag (bounds := s10Cuts) _ _ _ _ _ s10Known _ s10Roots s10Blocks
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s10Stock; decide +kernel
  · simp only [s10Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl; decide +kernel

def s11Mask : Nat := 0x1ff83d
def s11Goal : Nat := 0x882d
def s11Stock : List Nat := [0x3d, 0x7804, 0x39008, 0xd2010, 0x1a4020]
def s11Fact : (Nat × List Nat × Nat × Nat) := (s11Mask, s11Stock, 6, s11Goal)
def s11Cuts : List (Nat × List Nat × Nat × Nat) := [s3Fact]
def s11Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 3, 5, 11, 15, 15, 15, 15, 15, 15, 15, 4, 12, 13, 14, 16, 17, 18, 19, 20, 20, 20, 20], rfl⟩
def s11Sample : (Nat × Nat) := (0xa3e6f93e2f83dcf6bd8f23e8b9ae4b8ae0b72dab62c8ba166591625815c5695852168398e4388e0370da360c83a0a6290a22809c26898220a809824088200701a060080, 54)
def s11RootTags := dagTagBases s11Stock 0xff800000000000000000003fe00007fc0000007fc0000ff8000000fffffffff 0x351a8d46a351a86ab55aad56ab546432190c86432070381c0e070380201008040201 54
def s11Data : Nat → Nat × Nat := fun i => decodeNode 1 6 0x3e i
def s11Links : Nat → Nat → Option Nat := dagLookupLinks 0x9 0x1f 2 1 5 1 2
def s11Tags := dagTraceTags s11Mask 54 s11RootTags 5 s11Data
def s11States := dagTrace s11Mask s11Stock 5 s11Data
def s11Check := dagCheckNode s11Mask s11Goal s11Chart (dagKnownCloses s11Goal s11Cuts) 0 1 s11States s11Links s11Sample s11Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Roots : dagCheckRoots s11Mask s11Goal s11Chart (dagKnownCloses s11Goal s11Cuts) s11Sample s11RootTags 0 (dagRef 1 s11States s11Links 0) s11Stock 5 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block0 : treeBlock 0 1 s11Check = true := by decide +kernel
theorem s11Blocks : treeBlock 0 1 s11Check = true := s11Block0
theorem s11Known : Known s11Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s3Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Lower : Lower s11Mask s11Stock s11Goal 6 := by
  apply lowerDag (bounds := s11Cuts) _ _ _ _ _ s11Known _ s11Roots s11Blocks
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s11Stock; decide +kernel
  · simp only [s11Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl; decide +kernel

def s12Mask : Nat := 0x1fffc0
def s12Goal : Nat := 0x8ac0
def s12Stock : List Nat := [0x7c0, 0x7880, 0x39100, 0xd2200, 0x1a4400]
def s12Fact : (Nat × List Nat × Nat × Nat) := (s12Mask, s12Stock, 7, s12Goal)
def s12Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact]
def s12Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 7, 9, 11, 15, 15, 15, 15, 15, 15, 15, 15, 8, 10, 12, 13, 14, 16, 17, 18, 19, 20, 20, 20], rfl⟩
def s12Sample : (Nat × Nat) := (0xa3e6f93e2f83dcf6bd8f53d0fa2e6b92e2b82dcb6ad8b52d0ba266992629825c96a58952509a1e6791e2781dc769d8751d07a1a6691a26819c66998651906, 50)
def s12RootTags := dagTagBases s12Stock 0xffc00003ff0000000000003ff003ff00000003fffffff 0x352d4b52d4b526a1a86a1a86a06519465194650701c0701c0700300c0300c03 50
def s12Data : Nat → Nat × Nat := fun _ => (0, 0)
def s12Links : Nat → Nat → Option Nat := fun _ _ => none
def s12Tags := dagTraceTags s12Mask 50 s12RootTags 6 s12Data
def s12States := dagTrace s12Mask s12Stock 6 s12Data
def s12Check := dagCheckNode s12Mask s12Goal s12Chart (dagKnownCloses s12Goal s12Cuts) 0 0 s12States s12Links s12Sample s12Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Roots : dagCheckRoots s12Mask s12Goal s12Chart (dagKnownCloses s12Goal s12Cuts) s12Sample s12RootTags 0 (dagRef 0 s12States s12Links 0) s12Stock 6 = true := by decide +kernel
theorem s12Blocks : treeBlock 0 0 s12Check = true := rfl
theorem s12Known : Known s12Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s1Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Lower : Lower s12Mask s12Stock s12Goal 7 := by
  apply lowerDag (bounds := s12Cuts) _ _ _ _ _ s12Known _ s12Roots s12Blocks
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s12Stock; decide +kernel
  · simp only [s12Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl; decide +kernel

def s13Mask : Nat := 0x5bbdf
def s13Goal : Nat := 0x8acd
def s13Stock : List Nat := [0x1f, 0x3c2, 0x3884, 0x19108, 0x52210]
def s13Fact : (Nat × List Nat × Nat × Nat) := (s13Mask, s13Stock, 8, s13Goal)
def s13Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s1Fact]
def s13Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 3, 6, 7, 9, 11, 15, 15, 15, 15, 15, 1, 4, 8, 12, 13, 16, 18, 18, 18, 18, 18, 18], rfl⟩
def s13Sample : (Nat × Nat) := (0x93e0f6bd8f43c8f0be4b82dab62d0b22c2b926096a589424890a64781da761d0721c2791a06699864188609a4380da360d0320c2390a02689824088208a40801a06010020020, 56)
def s13RootTags := dagTagBases s13Stock 0x3f800000000fe0000001fc00001fc07f0003f800003ffffe00000000000001fffff 0xe5cb972e5cb97258b162c58b162c3060c183060c180a142850a14285060c183060c183 56
def s13Data : Nat → Nat × Nat := fun i => decodeNode 4 14 0x1a879d85b613d44dd10d8738135041f0 i
def s13Links : Nat → Nat → Option Nat := dagLookupLinks 0x284983020408100781 0x86a21a82ce1e7666d94f543744d430d801f 7 3 10 4 4
def s13Tags := dagTraceTags s13Mask 56 s13RootTags 7 s13Data
def s13States := dagTrace s13Mask s13Stock 7 s13Data
def s13Check := dagCheckNode s13Mask s13Goal s13Chart (dagKnownCloses s13Goal s13Cuts) 0 9 s13States s13Links s13Sample s13Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Roots : dagCheckRoots s13Mask s13Goal s13Chart (dagKnownCloses s13Goal s13Cuts) s13Sample s13RootTags 0 (dagRef 9 s13States s13Links 0) s13Stock 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block0 : treeBlock 0 9 s13Check = true := by decide +kernel
theorem s13Blocks : treeBlock 0 9 s13Check = true := s13Block0
theorem s13Known : Known s13Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s1Lower) s0Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Lower : Lower s13Mask s13Stock s13Goal 8 := by
  apply lowerDag (bounds := s13Cuts) _ _ _ _ _ s13Known _ s13Roots s13Blocks
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s13Stock; decide +kernel
  · simp only [s13Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def s14Mask : Nat := 0x12ddef
def s14Goal : Nat := 0x88ed
def s14Stock : List Nat := [0x2f, 0x5c2, 0x5884, 0x29108, 0x124420]
def s14Fact : (Nat × List Nat × Nat × Nat) := (s14Mask, s14Stock, 8, s14Goal)
def s14Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact]
def s14Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 3, 5, 6, 7, 11, 15, 15, 15, 15, 15, 1, 8, 10, 12, 14, 17, 20, 20, 20, 20, 20, 20], rfl⟩
def s14Sample : (Nat × Nat) := (0xa3e2f73d8f53d0f0be8b8adcb62d4b42c2ba1e2771d8751d0709e86899c66194641826a162571585515050968388dc360d4340c23a0a22709825090208a80881c06014040020, 56)
def s14RootTags := dagTagBases s14Stock 0xfe00000fe0000001fc00001fff800003f800003fff00000000000000fffffff 0xe9d3a74e9d3a7454a952a54a952a3060c183060c180e1c3870e1c38702040810204081 56
def s14Data : Nat → Nat × Nat := fun i => decodeNode 5 15 0x1a8a1b916a1ad431b454ec86d907321a8306860d4a140e760b6c13d826e8437086a10a420e840f0e7013502048408083e0 i
def s14Links : Nat → Nat → Option Nat := dagLookupLinks 0x2709c26198251906318c22184610841e36cda1645725c125481023c4f0384e007401 0x190a72d465a8cb5180a306e5da8b1d140d6ed45429983b66a2206d280ab68fce293b4db691cce0222d44034786ae0a099c3676636cb3d946e8cd4486e80d4e14981d281e2024204001f 10 4 10 5 5
def s14Tags := dagTraceTags s14Mask 56 s14RootTags 7 s14Data
def s14States := dagTrace s14Mask s14Stock 7 s14Data
def s14Check := dagCheckNode s14Mask s14Goal s14Chart (dagKnownCloses s14Goal s14Cuts) 0 26 s14States s14Links s14Sample s14Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Roots : dagCheckRoots s14Mask s14Goal s14Chart (dagKnownCloses s14Goal s14Cuts) s14Sample s14RootTags 0 (dagRef 26 s14States s14Links 0) s14Stock 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block0 : treeBlock 0 26 s14Check = true := by decide +kernel
theorem s14Blocks : treeBlock 0 26 s14Check = true := s14Block0
theorem s14Known : Known s14Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s2Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Lower : Lower s14Mask s14Stock s14Goal 8 := by
  apply lowerDag (bounds := s14Cuts) _ _ _ _ _ s14Known _ s14Roots s14Blocks
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s14Stock; decide +kernel
  · simp only [s14Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl; decide +kernel

def s15Mask : Nat := 0x1c6ef7
def s15Goal : Nat := 0xae5
def s15Stock : List Nat := [0x37, 0x6c2, 0x6884, 0xc2210, 0x184420]
def s15Fact : (Nat × List Nat × Nat × Nat) := (s15Mask, s15Stock, 8, s15Goal)
def s15Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s2Fact, s3Fact, s4Fact]
def s15Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 5, 6, 7, 9, 11, 11, 11, 11, 11, 11, 1, 4, 10, 13, 14, 18, 19, 20, 20, 20, 20, 20], rfl⟩
def s15Sample : (Nat × Nat) := (0xa2e6b92dcb6ad4b22c2ba2669925c96a54922429a1e6791dc769d4721c27a1a66919c66994621826a1665915c56954521425a0a62909c26894220822a0260901c06814020020, 56)
def s15RootTags := dagTagBases s15Stock 0xff000000ff0000000000ff00ff0000ff0000ffffff00000000000000ffffff 0xd4d4d4d4d4d4d46a6a6a6a6a6a6a181818181818180505050505050503030303030303 56
def s15Data : Nat → Nat × Nat := fun i => decodeNode 7 17 0xe47e0e3b3d0b9e85a6c2936130c091d444262336116a879d43da01e6e8d9b06ce830e4181a0c6a458542c1a16d00b3a050682836121a090a8485024e910150803c41d41c290e07879b039b819a90a730537829ba141d0a090568029a8142808d3033a419bc0cdd060f030441b400cd40604033a411ba0835040e8203c11a8080804d5816a80b5204eb02750137c09ba042b02148107c083c04130207819b00b4004d5026a010240810041f000d80 i
def s15Links : Nat → Nat → Option Nat := dagLookupLinks 0xe80e80e80e80e80e80e80e80e80e80e80e80e80e61e60e60e60e60e60e41e40e40e21e01e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00e00de1dc1dc0d44cc4c63ba6ba0aa8aa09a89438868427866c66065e14c94a13892a7053002 0xa008513928051401c9e7a4e3d26cd91ce9566a2202264d8a8d48414a10223b6918dc9618489b251d4c8d492133e0490010d66c8ed54568231d4b8d48814bb044f8110e6c84d4b168221baa4d4800f3a04928110a748272400d1a4d8fda978d03e0a9e834a00876743a0d19e70c26c721b380d1b854d8285f36353a539a8d02a66079e0217cd8c8ea4c6a310a5801e74085c6e2d6a53b40b0e6566f2a37531a8a41d50091c021285091a63cd0233a511bc84dd3a6a20078f822700836749a374b1a86435300e9703ca8101e6c28d5936a8935219a02275903a879be38dd0a6a8435068563029160f8a0784826200f060482020083e001b 12 5 10 7 6
def s15Tags := dagTraceTags s15Mask 56 s15RootTags 7 s15Data
def s15States := dagTrace s15Mask s15Stock 7 s15Data
def s15Check := dagCheckNode s15Mask s15Goal s15Chart (dagKnownCloses s15Goal s15Cuts) 0 82 s15States s15Links s15Sample s15Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Roots : dagCheckRoots s15Mask s15Goal s15Chart (dagKnownCloses s15Goal s15Cuts) s15Sample s15RootTags 0 (dagRef 82 s15States s15Links 0) s15Stock 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block0 : treeBlock 0 32 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block32 : treeBlock 32 32 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block64 : treeBlock 64 18 s15Check = true := by decide +kernel
theorem s15Blocks : treeBlock 0 82 s15Check = true := (@treeBlock_merge 0 32 50 s15Check s15Block0 (@treeBlock_merge 32 32 18 s15Check s15Block32 s15Block64))
theorem s15Known : Known s15Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s4Lower) s3Lower) s2Lower) s0Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Lower : Lower s15Mask s15Stock s15Goal 8 := by
  apply lowerDag (bounds := s15Cuts) _ _ _ _ _ s15Known _ s15Roots s15Blocks
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s15Stock; decide +kernel
  · simp only [s15Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

def s16Mask : Nat := 0x1f877b
def s16Goal : Nat := 0x8269
def s16Stock : List Nat := [0x3b, 0x742, 0x38108, 0xd0210, 0x1a0420]
def s16Fact : (Nat × List Nat × Nat × Nat) := (s16Mask, s16Stock, 9, s16Goal)
def s16Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s1Fact, s2Fact, s5Fact]
def s16Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 3, 5, 6, 9, 15, 15, 15, 15, 15, 15, 15, 1, 4, 8, 10, 16, 17, 18, 19, 20, 20, 20, 20], rfl⟩
def s16Sample : (Nat × Nat) := (0xa3e6f93e2f83d4f43c8f0be899a6498a6095250922429a1a6691a26819464188609a8599645896055150521425a0e6390e2380d4340c8308e8098240882005010020020, 54)
def s16RootTags := dagTagBases s16Stock 0x7fc0000007fc000000003fe0000003fe00007fffe00000000000007ffffff 0x351a8d46a351a869349a4d26934868341a0d06834068341a0d0683406030180c0603 54
def s16Data : Nat → Nat × Nat := fun i => decodeNode 8 18 0x39244e48a9b1be6c6c379a4f4676a195b46407190e8633757cdd5d0a574085d3d168105a0915028539c144f44f0a135b44c39128dc496c121a5473d118f4453d110ea440750db4420a100283f3a0e9a438364e0e8363c0d4f4323a0c410313a0c0e82f370a4e8283a07c281d6d86338186d85f38176a459a8169d855b6156d055b4146d84ce8133784f38139d845b61169844f6119b044f4106a43cf40f0443c100f6a838e90e3643b400d3a434400d9d430f60c3a830360c9b030f50b3942cdd0b0a428110a6802a75096a825a5093ac24e90937c24db09364242a0968024f4081002028086d81cf5070d81db6063d81835060741b38063c414dd050a415c0043a010d804104101d049d40db2036a80da9033d80cea033780c29030780c12030440e6c036800cd4036a408de02074080d0268008d4020200a77019d80675016d805aa013dc04f6013ac04e90137c04d9010d4042b010a8041f01078041d0104c0738019b005a00135404d401020041f00 i
def s16Links : Nat → Nat → Option Nat := dagLookupLinks 0x22c08b022c08b022c08b022c08b022c08b022c08b022c08b022c08b022c08b022a18a062808a022808a0228089862418902240890224089022408902240890224089022408902240890224089022408902240890224088862208806200868e1a08682143840a0e1819206081060217f89fa27e05f807d09f027a11e427711dc07685d627581d417501d407485d017385ce07289ca07205c617105c217081c016f85ba26c91b016b85a836985a4168099e167059c067019c066859816601942650190263858e0630586360898015f857e05f817c15e857a05e057615d817605d817605d817605d817415c857205c057005c017005a8d605549d4094ba528347191823e40f23391cd293214ba72d0cac424388a320147271a145e5103c32700e0001 0xa33a28ce4a23a288e4a19d28274a19b274e977352826c76351d4089d6a268dc9f37279a09f37a04d49204a78f49d6a275a89a3a271b49b07268e8900463c10993d2601099375ecd4950a5d008953d2503498375e8d4970a658088304254f494042141c920a24c24920a246709037240f48f0423c288e6d234e48c3722db0850a229a589379e0d48204224f4883d1fe6c873d218ea8507611b4830d2081c830a20828813a204e880691fcd97d6a1f8e87d3c1f0dc7c3d1e43578045ece87a041e4e8783a1dcdc76371dcdc763a1d4dc753a1d0286d701bdb46c6a1cb38736d9b9a8653d4acd470ce1c5b66b6a0a8d4580d5281d1f021b5b56f6a5b9a83a681a8e9683a190dd28351501e3dce1b6766c6d9adb4673d89cd45b0d524291e02196806a6d188e866ce1a5b639681a0e867379481e570a51c1d3cce19676619b191b663698d1a0623d980de5f364c4d45a0d5401f4d079181d400447408603d1381d4c0717da93068178f4590d574115c0407008589d4e26c5b6a8cda05a3a564d926351582a3f0496340496d15ce956101081c3bce15675519b150f6533a948362502140f54f39538dd4b68134294c04490084a9d4de6c496a921a5416811ceb463a514df4436d0cd92e3548cd4420a8f812403d0fc403e0a0db383d6d8f0f522350ec3636ce0e9b6393d884d4380d4dc1d1b020d4f13437480d4330a4680832700c4e830360bc412e074b675229b0b1b22b6a8a9a921680a4f6283a89cde2035098292507890122304464081f6a46da01e37868d41d074700d190201b38189dc5e76169d4166c156d851aa046804cf7123d844eb103a43cdf0e3640cd50235034350c0ac2c2a0a07c241e080741c1301020001f 14 5 10 8 6
def s16Tags := dagTraceTags s16Mask 54 s16RootTags 8 s16Data
def s16States := dagTrace s16Mask s16Stock 8 s16Data
def s16Check := dagCheckNode s16Mask s16Goal s16Chart (dagKnownCloses s16Goal s16Cuts) 0 164 s16States s16Links s16Sample s16Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Roots : dagCheckRoots s16Mask s16Goal s16Chart (dagKnownCloses s16Goal s16Cuts) s16Sample s16RootTags 0 (dagRef 164 s16States s16Links 0) s16Stock 8 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block0 : treeBlock 0 32 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block32 : treeBlock 32 32 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block64 : treeBlock 64 32 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block96 : treeBlock 96 32 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block128 : treeBlock 128 32 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block160 : treeBlock 160 4 s16Check = true := by decide +kernel
theorem s16Blocks : treeBlock 0 164 s16Check = true := (@treeBlock_merge 0 96 68 s16Check (@treeBlock_merge 0 32 64 s16Check s16Block0 (@treeBlock_merge 32 32 32 s16Check s16Block32 s16Block64)) (@treeBlock_merge 96 32 36 s16Check s16Block96 (@treeBlock_merge 128 32 4 s16Check s16Block128 s16Block160)))
theorem s16Known : Known s16Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s5Lower) s2Lower) s1Lower) s0Lower)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Lower : Lower s16Mask s16Stock s16Goal 9 := by
  apply lowerDag (bounds := s16Cuts) _ _ _ _ _ s16Known _ s16Roots s16Blocks
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s16Stock; decide +kernel
  · simp only [s16Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel

def sFullMask : Nat := 0x1fffff
def sFullGoal : Nat := 0x8aed
def sFullStock : List Nat := [0x3f, 0x7c2, 0x7884, 0x39108, 0xd2210, 0x1a4420]
def sFullFact : (Nat × List Nat × Nat × Nat) := (sFullMask, sFullStock, 11, sFullGoal)
def sFullCuts : List (Nat × List Nat × Nat × Nat) := [s1Fact, s0Fact, s2Fact, s16Fact, s14Fact, s15Fact, s13Fact, s11Fact, s5Fact, s3Fact, s4Fact]
def sFullChart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 3, 5, 6, 7, 9, 11, 15, 15, 15, 15, 1, 4, 8, 10, 12, 13, 14, 16, 17, 18, 19, 20], rfl⟩
def sFullSample : (Nat × Nat) := (0xa3e6f93e2f83dcf6bd8f53d0f23c2fa2e6b92e2b82dcb6ad8b52d0b22c2ba266992629825c96a5895250922429a1e6791e2781dc769d8751d0721c27a1a6691a26819c6699865190621826a166591625815c5695855150521425a0e6390e2380dc368d8350d0320c23a0a6290a22809c2689825090220822a026090220801c0681805010020020, 108)
def sFullRootTags := dagTagBases sFullStock 0xfff000000000000000fff000000000000000000fff000000000000000fff000000000fff000fff000000000fff000000000fffffffff000000000000000000000000000ffffffffffff 0xd48d48d48d48d48d48d48d48d486a26a26a26a26a26a26a26a26a219419419419419419419419419407007007007007007007007007000d00d00d00d00d00d00d00d00d003003003003003003003003003 108
def sFullDataTree : ChunkTree := (.node (.node (.node (.node (.leaf 0x1d601839c0306e80604100c06e0180d80313680626c00c686016d0802da0805a8300b5040169dc02d3b0059c200b36e0166d802cd580590300b2040163dc02c7a8058eb00b1be01610402c1b80583600b0560160a402cd0005c0f00a81c015034029a700534200a51c014a08028db0051a900a3500144380288100510100a2000143d80287480504e00a09a0141300282180504200a06e0140d80281a80503400a05201468002a06804b4200950401270c024e08049a90092040123d80246f00484c0090840121000241b004834009050012a0c021410041c2008206010404020758040dd0080860101080201580402a0080520100740200980428300750400e70801c818039020071d600e37401c2180384100705600e0a801c1480381d00702600e03c01e02003a770064ec00c9d4018db0031aa0061ee00c3d8018758030e90061ba00c0dc0181a80302b00605400c0740180980300f00667000c9b001a06802b4d00569400ad08015a0802a8d00550400a9d8014e10029b600520400a3d80147a8028f40051d400a3740146e00284d00509600a10c0142080283700506c00a0ac0141500282900503a00a04401406802c0400567000a9b0015a18023410045060089f80113b8022760044ea00870c010db8021b60043560086a80107b0020ea0040860080fc0101b8020350040560080a80100f80201e00403a0080440119c00226c004340008d0400d3b0019b60032120063dc00c7a8018dd0030800060d800c1500182800303800604800d9c001a6c0031aa00635000d9f0012810024ee0049d80093a8011c100237c0046dc008db0011ab0023540043d80087500103f00206e0040d80081580102900203e0040440099c00126c00234000402400804001343001684002d0400541800a820014ee0029d8004e10009b60012060024080047b8008f50011d60023740042180084100106e0020d80041580082a0010520020740040980080f001808002ce0005360008d50011a80020240040400083f000) (.leaf 0x340044350089470109ce0212120433400854181028202038404040c0807f81004302080a0410100814180fa8201f38403e40c07c7f80f84301f07e03f01407e0200fb4101e68003ca0c0753a80ea7401d20603a10c0760200ec0e01c69c038d300714700e34301b684036a0806d4000d8f701b06e0360d806d9c00da8301a4ea0349d0068da80d1b401a3560346a80688180d10201a808034d0c065a100ca8201950003270c064e100c9a90193500323dc0641b80c836019670032d38061a080c2810185000309d8060e700c1b60180940301200626800c28301750402e70c05cda80b9b401735602e6a805c8100b8ea01708602e0f805e0280bc0401781c02cd380594700b27501639c02c708058da00b10e01607e02d010059a180ab4201550602aa080553b80a9c201536c02a40c0548100a83701506602ace40559c00ac0e01481a028d380514700a28201439c0287080508700a1020142020284000519c00a343013684026d0404d41809a820134ee0269d804ce18099c201336e0266d804cd58099a501320602640804c7b8098f50131d60263a804c0f80981b01334202668004da08092810125000249d8048e00091b60122020243dc0487a8090dd012686022a0c04541008a770114ec022708044db0089030111ee0223d4044758088dd0118080230380420680840c01069c020a380414100827501039c020708040870080ff0101fa0203d40406e80804e01009a0201300420200834300f68201e70c03ce10079b700f36c01e40803c7b00784300f08401e0dc03c1980781f00f02201ece403d9c007c0e00e81a01cd38039a100728e00e50401c738038e100710f00e21c01c40c038808070f700e1e601c3c4038748070dd00e09c01c1340382100733800e68601ad08035a0806a8300d4ee01a9d8034db00690200d1ec01a10c0342100683700d06a01a0ac0341380681d00d02201a9b403536006b4300c684018d040314180628200c4ee0189d8030e10061b600c2060184080307b8060f500c)) (.node (.leaf 0x1bc0b4ce0169a082ca7e0594ec0b26d8164da02c8f60591ba0b23701641502ca6c0592180ae10015c1402b81c0576980ac6d01587a02b27e05536c0aa6a81547b02a8ea05507c0aace0155a002a0400546820a69d414c7b0298ea05306c0a60a814d36029b410514fc0a29d81453a8289aa0511d40a20d8144150289a00516820a09f81413b02827505036c0a06a81407b0280ea05007c0a00d4140150281a005068209e9f813d3b027a7504f36c09e6a813c7f0278f604f1d409e0d413c1502781d04f1a809ecf8138db0270f604e06c09c0781380e82701104e68209a9f8134db0268f604d06a09a0781340e82681104d67009aa04130df0261aa04c3520983a81306f02602904c03c098044131360261a004c810096a00129400249a80492000903a0120840231c80453540883a8110148220110446800860d4108128212750413540823a8104158208290410360820441053a8201aa0401d40800a41006e01f83403f08007c0a00f80e01f40803d06807a0700f41401e03403b0380760400ed3a81d1b60371ec06ece00dd9f01b1b60361ec06cce00d93a81aa750343540689d00ccd48191a8032670064a000c4e6018b3e0305020609f80c13b0181b60303680609b00c0d48179a802f1d205e3a00bc6f017b3e02e50205c9f80b93b0171b602e36805c4040b87f0170f602e1ba05c3700b93601740802d06805a0700b6040161b402c67a0566d80ac748158e802b1bc0560d80ac0f015b3802b5180543a00a99f014a760293820526f80a4db0148f60291d40520f80a41b014a6c029068050cf809d40813a760274ea04e70409cdf0139b602735404e3f809c7b0138ea0271b204e0d809c1481381e0271a804e6d80987b01303502602204ccf8094e08129be02536c04a3d80941b01281102567004acf80913f0121c10243540486a4090750120de0240540480740900881226c0243400480a008c08011a7e0224ea044704088d90111aa0223520444040887f0110ea0221bc0440a80880f01126c022) (.leaf 0x2215f0102bc868570f10ae50415a7082b4810568410ad03a15a0442b536056a820ac38415840c2b0808560e70ac1ba1581082b1360562820ab3841564042ac210559a80aa2181540d02aa020541b50a736814e40829e02053a800a609014c6d4294da0529020a507c14b010295410519c20a334a14640828c750519a00a3500144700289410509c20a11ba1430102847885010209f08413e07427c0884fa6c09f50413c7082788184f10209e1ce13c3742782084f26c09e50413a7082748104e84109d05213a680274d404e04c09c0681386a426c2604d83409b0501363742681504d02909a03a1347082620204c1c209780812e6a4258d404b27609536c12a6d02541e04a1b60931ec12637824c19049b380933501249d8244db0489aa0911ec1229b02453b04827509037a1206d8240d50480f60901d2120680240da0479b608e35411c3a42386e84733808e68011a1002353a8460f608c1d41180d82300884626c08c4ec1169d422cdb0459aa08b1ec1163a422c1a84582a08b3401166a02287a04504008a0801120d0224140449b60881ea1103742201b04401d08836c10e3d821c6e84383508703a10ece021c7a0424080834e8100a001fd3a03f1b407e5000fa6a01f5a603e1b407c0780f83a01eda083ca760793820f26d81e47b03c8ea0791e80eed041d93f03b2760764ea0ec7041d8db03b1aa0761ec0ec3a81d86c83b0f40758280e86a01d0e0039c0d0726940e43d41c87a0390dd0721b80e41341c8250390100705300de4001bc1a03701c06e0200dd0341b5a5036a8d06d5040da7081b47b0368f506d1e80da3981b46e8368dc06d09a0da1281b41b0368f406c1b80d61001ac1403584006a0680d40a01a80e0351000691b80d20a41a5a40340dc0680520d03a019c6e033b410634ec0c6d301899f0309b60611ec0c2ce0184db0300f60606700c09d0178df02e9a905d3500bace01754002e34105b4ec0b66d816cda02d82a05b4d80b6d041699f02d1be05a3520b46a01687482d0e805a))) (.node (.node (.leaf 0x241fe3503fda107f3410fe5041fc9d83f8e107f1b60fe34c1fc6943f8d207f1020fe1ea1fc6803f93b07e9b60fd1ea1fa3743f60607e0fd0fc1ea1f81303f1a087da820fb3841f64083ec7b07d8420fb0661f60a43ec0d87d8110fb6701f67303e88687d1090fa1ea1f4d043e54087ca760f94ea1f27083e4db07c9aa0f91ec1f23a43e46e87c8350f90541f2a083dce107bc040f75041ec7083da0207b3400f54ea1e89d03d20207a34c0f36841e4a083c9400793380f24ea1e26d43c4da0789aa0f16841dea083bce10779a90ef6701dea003b5410761b50ec3681d86a83b0810760ea0ec8081d86d03ada10752820ea3841d46d83a8810753380ea2001d29d839cdb0738f50e78181cc130399a0872a820e53841ca6d8394d48729020e50841ca0a43959c0728f10e40981c8d0438d3b0719b60e31ea1c610038c1b071a6c0e34ea1c46a83887487102a0e26821bcd00379a606eb400dc5001b8d3836da606da8e0db4e81b6d08361a086c2820d84ec1b0694360d006c2800d71b81aed383594706b1ce0d63681ac6a0355a186a3420d45041a8708350db06a0ea0d41ba1a80c83519c06a0dc0d32001a4d04345400689c00d136c1a20d83441a0689a80d02001a0d0c33d41067a760cf38419e6d833c6e8678360cf06a19e0d033c1506781d0cf80819f0303346e06690c0cc0801966a0328810651000ca098194d08325a0864a820c94ec192708324db0648dd0c90841920d83241a8648340c904c192074325360649000c80981900d03207a0638400c705018ed30315a60622740c45041823743007405f2760bd36c17a3d42f46e85e8360bd05417a0482f60605e34c0bc4e81786d02f06e85e3410bb4ec1766d82ec6e85d82a0bb6701763742e9a085ca760b936c1723dc2e47a85c8dd0b906c1720a82e40905ca6c0b96821709d82e0db05c0f50b806c1700a82e02105b4040b636a16a6d02d42105ac040b53801687082ce0205990c0b25041627082c4d28589010b11d41626802c4e10579020af) (.leaf 0x1e82983a0532060a50fc14a380292400524e10a39b614735228e40851c7b0a382914702228f01051c260a31c21442042890105113a8a1404142078282d08501408a00321406702809d44fc7a89f8f413f1d427e1084fe0209fb4213e50227c4084f87509f33813e69027a7004f53f09e0f513c1e82783a84f02109e02a13c808278d304ecda09d84c13a0502740704e9a089c1c213836c2704084e07b09c0d91380842700c84e00f09c0d413869826e6d04dc7a09bb3d1364ec26c7084d8da89b1b213620426c1084d80889b0fc132680262d304c1a0097a8012f38025ed304b8da0971c012c690256a004ace0095b4e12a67c254a384a88709510c129218250d3849da1093a8e12750424e43849c8609390212720024e3a049c8109310112620024c6c0494748928e812520024840448c1a8911cc12120423f01047c8108f40411e0782380c846d9c08da8211a5002349d44653a08c9b51193542323a8465a108c2821185002303a04614408ba8211637c22c6a84587508b04211605422d0104593a88a9b41151e822ad084514188a1b61142042283d84502108a3381140802261304482008901c112684222d04444db0889021111ec2221084441b08883511106822206844536088b421106822209d8440db0881021101ec2203984402108803511003a2200704406a08810c10f06a21ea044393b08727510e38421c6a84388108710010e1ec21c3a84381b08702910e03a21c04443884886a8210c384219010431410859c210b8082164244293a8848ff1098082123f44207e08434210750420e3c841d9c083a751064e820c6d4418da0831aa10668420aa08415400829c210536220ace0415a70822801049a0208a0840cd50819021031d420701040da708128e1024fa2049d4408e70811b410221c204d0c405a1080a831015042029cc404e10809b61012062024084041b880836101672202ce040481080101100200200d383fda107fa8e0ff39c1fe7043fcda87f90c0ff2041fe4043fc8007f8e80ff)) (.node (.leaf 0x1ea35a3d06b46e8d68dc1ad05435a9b06b5400d61b41ac5043566d46acda0d59aa1ab2043563a86ac150d581e1ab6983547006a8860d50481aa050354a046a5388d49c11a93803526d86a47b0d482a1a968034ca00699400d21c01a4684344a08688e10d10361a2670344700684740d0a8c1a00683406d067c240cf1c219d07c33b010675a00ce27519b4e833640866c218cdc0419b36a3326d0666020ccb42198504330708660d90cc1a9198670330a0065c240cb9b519636832c408658750cb03e19680832c1306501b0ca0341940503286d064da10c9282192384324408649a00c734c18d680318700631a60c59b418b3803143d0625a10c3a8218738430e40861c7b0c3b3818739830c3d0619410c21c2184808308a0860ce10c1c041836803049d46053a0c09bd181378302408606020c0b4c1806842fea085fd400bf9b117f3602fe0d85fd9c0bfa8017e0902fc9d45f4df0be9b517d3682fa6a85f41f0bec0417d6842f6a085ece10bd9b217b3522f6ce05eda10bcb411795042f29d85e4e10bc9c017936c2f20745e5400bc0481785042ee9d45dcda8bb9b41773542ee3a85dc6c8bb83e1778082eed085d5410ba9c217534a2ea4085d59c0ba9001746842e6d045cd410b99c217336c2e64085cc7b0b9a6c1733602e49c05c4260b88401710682e2a305c0d20b834116f5022de9d85bd3a8b79c216f36c2de6a85bc7b0b78e916f1bc2de1045be020b634016b5002d66a85a9a00b4a801693802d26a05a5a60b39cc1676822cca00598e00b31011662002cca00594e00b29011652002ca42458d3a8b14041626842c0ce05813a8af9b515f3682be6a857da10af1c215e3522bc6a05799c0af28015d69c2b86d0571a18ada8315b5042b670856cdb0ad90315b2042b60dc56c1b0adb3915b6702b6400569410aca761593842b26d8564d28ac8f51591d42b2680565410ac1c21582022b0374561410aa9c21558082aad0054d400a9b4c1526982a2d00541400a81c015069829e6d053ce00a710c14c) (.leaf 0x4d84be6a09787412f1b425d36a4b03a89613612c1b42573684ac370958d412a8e82552004a89c894cda9299aa2531ea4a63a894cd01299b42521b84a4cf09419e127a8024e20049c9f0934da12603424c4f84966c49246f124a6c24967848e07091c141230102461e848a6a08f87411eb3c23b6784743a08e8d41188f02313684603908c19e117b3c22e1d045c3d08b0741158e82261d043e3a08786e10b0e82151b840a3a08106e10181c2031d0404040808e00fe8f41fc1d03f80407f2020fc9b61f836a3f06d07e2020fc1c01f71e83ec3a07d8080fb34c1f43983e89c47cc748f9c041f136c3e06d47c0da0f84041f05003de1207bc7a0f70e81ee0203dca007b4e00f68341ec0503d80707b1a60f59cc1eb4e23d40a47a8e10f44041e83843cd0107993b8f29b61e51ee3ca3cc7941b8f2b391e56703ca9d07913a0f19091e36823c4d00788e10efc041df5003bd010770e10edc041db4ee3b46d87687b8ed0f31da06e3b40cc7699c8ed3381da5183b2a307607e0ec1c21d73803ae0c875c148ebb381d75043aca00758e10ea4041d436e3a66d874c7b8e98f31d306e3a6ce474d9c0e99b71d13563a23dc7441b8e8b381d16803a0a00740e00e82751cf4e839e70873cda0e782a1cf4d839e9d0738da0e71a91cd35039a3a07346f0e6c041cd682398d00730e00e61b61cc808394708726020e49b71c836c3903dc720798e40371c8066390ce47219c0e43401c750038e9d47193a0e31c21c636838d010719a10e2a821c538438a9dc7113b0e21b71c436c3883ac710158e202a1c44d8388a3070cd40e1a8c1c2350384708704e00e09021c11b8382ce0705410e02801c03843806a07013b0de4041bc680376a006ed400dd1b41ba5003727006e4d40dcb4c1b85003707306e1a08dba761b736c36e0d86dc150dba8c1b62043680f86d2020da2801b34ec3649dc6c4db8d89ab1b13543620dc6c59c0d89c01b005435e9b06bcdb0d70fe1ae1ea35c3a46b8740d70de1ae07c35d0106b9410d69c21ad)))) (.node (.node (.node (.leaf 0x380a3c6d1458d828a9b4513500a126f13f0d827d9bc4fa3689f46c13e4e027c1c04f74ec9ec9d53d8db27b1b54f63689ec6a93d8d4a7b1a04f63689ea3613d4d227a1a44ef3689ce3d139d402730d84e12109b86a1358da26a9c04d03689966d931d9c263b404c636c984ce130940260b384be4e897a6d12f53a25d1b44ba354968ce12d0742590f44b13809609d12b4da2561b44aa368940a0127c7a24e8f449c3549263a924c14a49b404920689226d123d3a240a804803808fe6d11f14023d2754744e88e86d11cc2023782846f5008d0a0119d3aa331b44661e88cc6d1180d422fa8245d1d08ba9dd16cdb22d8f645b1d48b604516d3622d8344590808b03711401a22827444b368896a0112874223a7644536c88a3d9114752228114454d888a0d1110d22218344430508840d11001a21f82843d0508786a10d00e217a8042c500856a010a1402139a8427500842a01080d42101b641d34883a0450700e20d28041750082c6a10581b207b3840f1d081c6d1034de2040f43fa0807f0070fdc801fb1a43f00807cece0f90741f19c03e26707bc3a0f74da1ee1c03db3787b46d0f64e01ec1b43d73687a2070f28801e49b43c73487866d0efcda1df0403bc1ba76ace0ea99c1d38283796786d06a0d6c741ad1a83521e06a46d0d44721a88e83501e869c9f4d34751a6b4834b4fc688d20d086e1a11b43373826689f8cc46c198b4832f1b865e3a0c607418a9a83124e46203a8c413618827430f5006163a8c29361850f43093686106a0c14da9818ea3034d86066d4c04d91808f23014d86026a0c00741802742ff1e85fea00bec7517d26c2fa3505f23a0be53a97b9aa2f71d45ee078bdcd017b8f42f60205ec6d0bd46e17a8e82ea1b85d20a0b80da16c1a82d73685ac070b581a16a9a82ce1d059c6d0b34d41621b42c31d05820d0af47415c8e82b11b854e3a0a986e14b9b428f1b05166d0a247413c0e82743684e03a89b536136a7426c3684d46d09a4da9320ea2644d84c86d098c75130a6c261) (.leaf 0x500e386a1c70d438d8e871b1ece200c9c419c38827670e4f8e189c5c186f383338706378e0a3f1c10743820f4703038e066a9bfc7b37f8ea6ff670dfe3d1bf80f37e9a06fd068df8041bf07a37d8dc6fb350df26a9bd99c37b0e86f41e8de6371bcc7a3790dc6f2038de49d1bbc7a3771c06ed500dd83d1bb1403751a56e8670dd0401b98743731c06e5200dca9d1b78da36f0f46da380db06d9b40193683386d0350d9ed01b347b365b386cb380d949f1b1d3a3639b46c7380d8cce1b007435f8f46be368d7a701af0da35a2746b3368d669d1aa07a3539bc6a2378d3e6d1a78db34d33869a4ead306a9a600eb4c1a8697680d2c6f1a50db349338692380d229d9a40db3481b469003ad20701a3d403470f6688670d109d1a1cda3439bc686368d0c701a153a3411b4682380d020f19f13a33d27667936ccf26a99e47b33cb38679680cf0a019e0de33b1aa6711e2ce2ce19c53a3381b46701c8ce03d19bc7a3371b466d380cd89d19a8de3351b4669380cd06d199d3a330a806601e8cbe7019714032d9a465a348cb06d1958d43281b464f500c9c3a19393a3219b4643378c76ce18c13a317a7462d4d8c566a18a8da3119b4620378c346c1864da30c1c0616038c2c6d1844da3069005fd1d0bfa3d17dc742fb0f45f0670bca9d1790142f19005e24e8bbe701778d32ec3385d8360bac0a17581a2ea9005d41f8b9a3c17307a2e59005c91d0b929f17207a2e40405c7038b8e9d1704d42de8f45bc1e8b76a016953a2d21c059b348b343d16387b2c633858c670b146d161d9c2c21b65834f8afe3f15f40e2be0e85734e8ad2a015a0142b327656406cac80a9591362b2040563068ac604158c142b128055e378aba3a1570802ad8345584ecaae9d555c752ab836557054aae03955cd02ab810556380a9e6d153cd52a69a954d1bca9a6a1531402a59b454b1b8a96101528802a4900548050a9007151cda2a09b6534670a683cd4c99c299274531368a626d94b99c29727452d368a5a7014b1402958fc525)) (.node (.leaf 0x7453a0dca6c1e94849c27c8144f81b09ea0513b86c26f5364d28309943513106d259c0e4b38d89601b12a63725407a4a780c94806923e3a24607a48a0349103691fc6d23e93847c1b48f73511e46aa3c01347826c8f04e91de6d23bcda4771b48ea3691d23d2394744568e889f1c913c6d2268da4441aa8883690d06921907442d1a88573790ac9f21493e4280e884e4f90983a2040d43f38e87e71b8fc6071f8cd83ef9b07d71d0fa66c1f419c3dda807ba500f66ce1eb9403d6a807a0670f326d1e60743cb810797380f2a3a5e50db3c7b3878f670f0e0f1e18743c2810785368f080a1e0c0e3c19c0782500efc3d9df19c3be1c077b380ef4701de47a3bc9b6777670eeece1dcc743b8810771500ede695db87ebb5338764350ec6ce1d887a3b09b47601eceb8ce1d70d43ad0e875a4e8eb26d1d647a3ac9b6757670eaed01d55403aab38750368e9e0f1d3c743a701074e368e9a0a1d300e3a628074b34ae94ce1d18d43a2b38744680e86a01d0cda3a033873e4e8e7a6a5cf19c39e0f073a1ece72099ce40eb9ca6c73936ce703d9cc99c3990f47314ece60701cbc6e3979b672d670e5a6d1cb0db3959a87254e8e449d1c80da38fa8071d) (.leaf 0x0))) (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf 0x0) (.leaf 0x0)))))
def sFullData : Nat → Nat × Nat := fun i => chunkDecodeNode sFullDataTree 4 8 12 23 i
def sFullIdxTree : ChunkTree := (.node (.node (.node (.node (.leaf 0x4bb26960592aa5a53c64a01e93c112549248c748d1290e312161a3f8d47d868ee351c852390046b9a8d7011a622324a463848b74116a122d40454988a51112e722542445168831d0fe221e8543a8a86b290cc2a180642c10857050a81a10d141f888372106622079540e04818110223a03443fe227fc00ff219fe013fb827f214fc091f7433ed067d418f9c31f1c73e2847c20cf7249ed443d8887ae0cf4659e7073ca1079208f0c61df493bd0677220ecc61d8c33ab987540ce8c71d08439d8e73908e6049c90c38e107190ce2e11c34a380986fc14de451bc023709e6dd10da651b4813658e6bd38d6459abc3355886a41cd4219a648348906862ccf6599d853369266b08cbe61940f3270464230c7c218d883141c6250cc441986883091060e10c1c0182453020a6010cbfc197e062fa865ef18bd62179852f1865e00cba08173c12e6065b850b6a196c442d7845a624b4a0969012d10459f0cb1a9162c22c40658410b02195f832be0457b04ade615bc02b21655d1caa261514c2a28054308a6c694c842929a51348a0489404127d8c4f6149d071388626c144d80099a592f50256224a22892e5922cc2428c480148f6291e0323b82471188da21194823106460088aa591348225844480c88a1911012208643824868210b862121441830822390287203863fb307f018facd1f0163ce4879420f1061dd143b70c75078e9821c92838b1c70250dd0d1b9043633c690d8cc5718bb4303505d6c0b5d415fb02a370508f8995f127ac2346c42af87f190ea501bf5434ad060e20b72a14f7c270b846dd07e3e0db84192902d93050aa08a5c0d11012dd01d2202164003000001) (.leaf 0x8c3011830e3001c5f048bc091750e2d654570f8ac091531629e2452c489f9913c0e26064484f88e0b11716222344305884090fc321f21c3bca875890db421948c31458600b0b23a160142b048509709d121341c240a8411d06e520d61c1a0382e970522e0a0140f92815a701e36010b400867f99eff109fd43bf8887f004fd239f7e9bea177d18af9149f086bdb577b584f6909ec04bd54b7a80af4a19e8a2bcb977940cf2411e3843c5c578694f0911e0c1bbdcf77a06ee831dae8bb4c476512eb849d527ba98374d96e9519d0e73a10373e8ee7521ce41b9ac773502e5849ca823948272882e4a1dc78738d4771222e2209c267b80526fd8cdec3dbce2b78856ef86dd03db962b71c46e284dc015b78236dc56d90adae11b542369c36cc9cd9511b1c3b5fcf6b81ed6b15aacab54456a0a0d3e0da58934ac168da0d1b01a109b40c567826cf0019be8b3703665a2cca0598c233102658a6ca9219500b274b64b8cc883d9023b1ec663b88c6e258d22b18c663006c54318a21b118b61d18c2c398502308c5605b0c080d7ea9afb095f408be4117b25af4c65e512bc61178422ee885db08bb1157600aeac55d28cb9e1d73422e5845c596b880d70822de8a5bc04b6e296da0ad84c5aa98b4a2d68c22cf0a59c86b351166612c90f59086b162d62812c48258804b0f056142ac1845808aafd115f80abec157b0aae8395ce0ab98156c9aad4155a21ab40156704acd055980ab20456010ab82156c12ad0255610aa22952c62a2cb5428ca7c254ee2a9a0f53382a62154a092901051f04a2e4144a4a870950896a0d113fc7a7e844f69a9dd4139a82704c4dc909a94131ae26244)) (.node (.leaf 0x9470528c0a51804a2829438727f224f81c9ec19389526f0a4da149b409368126d024da049b409360326b064d6049a8193483268064ce0c99c093381267024ce0499c093381266064cc04994193281265024ca049940932032620a4c404980292f8325d0a4b80c970092e0125b064b40c964192c812570a4ac0c958092a83255024aa04954092a81254064a60c9442928032500249e0c93c09270324e0249a0c93409268124c064960c92c09258124b024960492c09258124a064920c9240924812490249204924092481249024900c91c1923032450648a049140922812450248a04914092203243064840c908092101242024840490419200324002480049000920012400247e0c8fc091f0323e0247c048f8091e8323c064760c8ec091d8123b02476048ec091d8123b02476048ec091d8123b02476048ec091d812390a46e148d429198523302462148bc29168522b0a4521489c2913812250a43e34870390d832190a42e14854290a812130a4221482c6904852070a4062480c08fe0f1f90e3ee147d428fa811f30a3e2147a488f3851e50a3c22478018eb151d40a3a21c74018e7831cb1238c2c70848e0051c0023723c6e018db051b40a3660c6cc08d9811b2063620c6c408d8811ae0e35a0c6b408d6031aa0a354046a808d4831a9023500c69c18d3811a7023462468428d00319e0a33c0467418ce0319c023380467008cd8319a063340466808cd0119a023340466028cb831960632c0465808cb011960232c0465418ca03193063240c64808c901192023240464808c901192023240464808c901192023201463828c70118e023181462828c4051860a30c046180) (.leaf 0x9ac81359026b204d6409ac03357066ac0cd5029a983352066a404d4809a901351066a204d4019a801350026a004d4009a801350026a004d3c19a70334c0a69804d1089a1833420668014d0009a00133a1a6720cce0199b833340e6660ccc81998833300666004cbc19970332d066580ccb009960132c0265804cb009958332a066520cca01993833270264e04c9c0993033250664a04c8c299103321066400cc7c198f8131f0263e04c7c098f0331e0263a0cc74098e8131d0263a04c74098e8131c0663804c6c198d813180e63004c60098a873150262a04c54098a813150262a04c54098a813150262a04c54098a813150262a04c54098a813150262a04c54098a813150262a04c54098a033140262804c50098a013140262804c50098a013140262804c50098a013140262804c50098a013140262804c50098a01313066240cc480989013120262404c480989013120262404c480989013120262404c48098901312026220cc3839868330d026141cc2809850130a0261014c200984013080260e0cc1c098285304066060cc0c0981813000e5fe0cbf8197f012fb0e5f214be0197c012f7065ea14bc83977872ee065dc04bb02976012ec025d804ba82975012e80a5d004ba00974012e8025d004ba00974012e60a5ca0cb901971832e3025c604b881971012e2025be1cb7c096e852dd025ba04b74096e812dd025ba04b74096e812dd025ba04b74096e812dd025ba04b74096e812dd025ba04b6c296c852d8065ac14b502969052d00a59c14b302966012ca0a59014b086960052bf0657a14aec295c072b21a56014ab82956052ab0655214a9c294f9129f0252664a403))) (.node (.node (.leaf 0xa58014af0695c0d2ac3a55034a80a94e0d2981a528349446924152402a480148f0691c0d2302a450548906912052240a44034870690c0d2141a418548206904052080a4101482029020d2040a4081481029000d1fc1a3f8147e068fa0d1f01a3e0147b068f40d1e80a3c83479028f00d1dc1a3b81476068ea0d1d01a3905471068e2051b83a340d4650e8ca051901a318345c1e8b60d1642a2c814521e8a01513c1a270344b0e8960512c0a24074470688e051007a200143f0687c0d0f41a1e8143c068721d0e01a1c014370686e050dc0a1b0343506866150c81a18834300685e0d0b03a158342b028540d0a41a148142902852050a40a14034270684c0d0902a0e1141b068340d0641a0c03418028300505c1a0a85414068260d0442a080340f0681e050381a068340c06814150241a04034080280c150141a018540206804050002a00013fe0a7f814fdc59fa073f20a7e404fc029f7053ec0a7d804fa829f4053e7067ca14f9019f1833df127bc0cf7029ed833d90a7b00cf5829ea053d3067a214f4019e3933c70278c0cf1419e2813c50278a04f1409e2033c40278414f0029df053bd0677614eec09dc073b60a76a0ced019d9833b2067524cea019d3053a50674614e8819d08339f0a73c0ce7419cd073970e7281ce4c19c9033900a71c14e3029c60138b0671604e2c09c5033880a70c14e1029c1053820270014df829be0537c026f804df009be0137a0a6f014dd439ba03374026de2cdb819b70136d066da04dac29b4853670a6ce04d9c09b381366066ca0cd9019af0d35d066b80cd7009ae0135c026b60cd6819ad0135a026b404d6419ac81359026b204d640) (.leaf 0xae2815c502b86157081ae0835c006b7e0d6fc0adf035bd06b7a056f40ade815bd02b780d6ec1add815ba06b70156e00adb835b606b6c056d41ada035b402b58456ac1ad5035a906b500d69c1ad2855a406b480568c1ad08559f0ab3e056646acc815970ab2c0d6541aca8159502b280d64c1ac98159302b201d63c1ac70358e02b18156282ac40558706b0e0561c0ac38158702b0c0d6180ac20558402b060d6081ac08358102b02056040ac08158102b02056001ac00157f06afe055fc0abf8157f02afe055fc0abf8157f02afe055fc0abf0357d06af80d5ec1abd8157b02af6055ec0abd8157b02af6055ec0abc8557806af0055e00abc0157802af0055e00abb8357606ae8155d00aba0157306ae2155b05ab58356712ace0559c0ab28556406ac8055804aad0d55a02ab4055680aac8355806aae0d5581aab0155602aaa0d5501aa98355302aa40d5441aa78554f02a9c0d5380aa68354c06a960d5203aa30554506a841d4fc3a9e8553b0aa740d4cc7a980752e0aa5a0d4ac2a95035280aa4c154902a910552202a420d4801a8a9751406a28054500a89055100aa1a1d4340a8489509029fe553f81a7d874fa069f0153d43a7a034f4029e60d3cc0a79034f00a9de0d3b81a77014ec0a9d60d3a81a75014ea029d20d3a01a74014e8029ca1d3805a6f834d3329a2153401a67834c81e98c153141a62034c4029821d3040a60814c1029800d3000a60014c00297e0d2fc0a5f814be0697a0d2f40a5e814bc06978052e43a5c814b70a96a152d40a5a034b402968052d00a59834b302966052cc0a59034b2029620d2c40a58814b102962052c40a58814b006960052c00)) (.node (.leaf 0xbc09577f0aef03ddd82bba0577306ee215dc01bb8017691eece15d981bb1877600eec005d782bad0975906eb00dd582baa837530aea605d2c8ba5037480ae8c15d102ba08774102e7c1dcf41b9e037390ee7205ce40b9b8573606e6a0dcd01b9a0173402e660dcc81b988373006e5a1dc8cab908572102e3c1dc741b891771106e200dc3c1b858970a06e120dc240b838570702e0e05bf89b7e836fc06df60dbe81b7c836f902df00dbe00b7c016f706dea15bd01b79056f00adde0dbb81b76056eb06dd605ba42b74036e60adcc05b902b71056e106dc00db800b6f836de06dba0db701b6d056d80adae0db581b69876ca26d920dafcab5e856ba0ed7015ad43b59076aa22d520da809b4f8369e06d3c05a741b4d856990ad300da2cdb44856870ad0c0da141b42036810ed000d9fc1b3f8167e06cf8159e82b3c836760ecce7d9903b308765e0ecbc059741b2d8565b02c9c6d92c3b250364906c900d91c1b230364212c820d9001b1f8363f02c7c0d8f02b1d0563a02c70158d82b1a0563306c640d8c41b170762d06c5a058b01b160162b06c540d8a80b148362806c50058982b12836230ac46058881b110162106c3e158742b0d856190ac2c1d8502b090561106c200d83c1b068560b0ac16058281b048360806c100581c1b038160606c0a0d8101b018360206c04057e49afc035f706bec0d7d80af80d5ef06bda157b01af5835ea06bd40579c3af2855e406bc80578c1af1815e302bc6057881af1015e00abbe0d7781aef015dc0abb60d76c0aed815da06bb20d7601aec015d706bac0d7580aea835d30aba40d7480ae8835cf0ab96257281ae4835c70ab8c0d7141) (.leaf 0xcb58196b032d6065ac0cb58196b032d6065ac0cb58196b032d6065ac0cb58196b032d6065ac0cb58196b032d6065ac0cb58196b032d40e5a41cb307965072c80e5900cb105962032c4065841cb003960032c0065800cb001960032c00657c1caf0395e032bc065780cae8395d032b80e56c1cad8195b032b60656c0cad8195b032b60656c0cad8195b032b60656c0cad8195b032b60656c0cad819590b2b2065601caa099520b2a20e5401ca78394d0b2980e52c1ca4859480728c165180ca28393e1f278164e82c9c059370726c0e4d02c99059300b25e0e4b81c960592b072540e4a02c94019270724e0649c0c9303925072384e4682c8c059170722c0e4406c870590e0321a0e42c2c820f9020b2020e4001c7f058fe031fa0e3f01c79158f00b1dc163b02c75058e9071c6363881c70838df0b1ba163587c6a058d20b19c263302c630d8c60318a0e3140c5f0f8be03178162ec1c5d038b2231620e2c01c57058ad0714a462940c52038a3071440e2649c4c0388e2b118162282c450188a03110162143c408987f0b0f81e1e82c3b87872170e0161b82c370186d070da061909c31058600b0bc161702c2d83853230a40e1480c28838482708c160f0ac1c878390306e160d42c1a0382c230560e0907c1183822070363e0546c0a818150302a060540c098580f130181e01c5c02858030affc2dfec3bfa8d7f20efdc25fac3bf4077e706fc81df882bee8b7db0afb40df584bea837d30afa01df343be5857cb02f9215f201be3837c50af880df0c1be0857c006f7c15eccbbd9817aa26f520de9c2bd3037a506f4615e881bd08379436f260de442bc70778d06f180de2c1)))) (.node (.node (.node (.leaf 0xcd3039a40b348066900cd1839a2073420e6801ccf8399f0333e066781cce0599b073340e63cbcc68598c07318066300cc60198b073140e6280cc50198a033120e6240cc48198903312066240cc48198903312066240cc48198903312066240cc48198903312066240cc48198903312066240cc48198903312066240cc48198903312066240cc48198903312066240cc48198903312066240cc48198903312066240cc40398803310066200cc401988033100661c1cc3039860330c066180cc301985073080e6100cc20198403308066100cc201984033080660c1cc18198303306066081cc08398007300066000cc00197f072fe065fc0cbf8197f032fe065fc0cbf8197f032fe065fc0cbf8197f032fe065fc0cbf8197f032fe065f03cbe0197c032f8065f00cbe0197c032f8065f00cbe0197c032f8065f00cbe0197c032f8065f00cbe0197c032f8065f00cbe0197c032f8065f00cbe0197c032f8065f00cbe0197c032f8065ec1cbd8197b032f6065e81cbd0197a032f4065e80cbd0197a032f4065e80cbd01979072f2065e40cbb85976072e8165cc1cb903971072e2065c01cb78396e072da0e5b01cb60196c032d8065b00cb60196c032d8065b00cb60196c032d8065b00cb60196c032d8065b00cb60196c032d8065b00cb60196c032d8065b00cb60196c032d8065b00cb60196c032d8065b00cb60196c032d8065b00cb60196c032d8065b00cb60196c032d8065b00cb60196c032d8065b00cb60196c032d8065b00cb60196c032d8065b00cb60196c032d8065ac1cb58196b032d6065ac0cb58196b032d6065ac0cb58196b032d6065ac0cb58196b032d6065ac0) (.leaf 0xcef019de033bc067780cef019de033bc067741cee039dc033b8067700ced839da073b20e7601cec019d8033b0067600cec019d7073ae0675c0ceb819d7033ae0675c0ceb819d7033ae067581ceb019d5073aa067501cea019d4033a8067500cea019d4033a8067500cea019d4033a8067500cea019d4033a8067500cea019d4033a8067500cea019d4033a8067500ce9839d3033a60674c0ce9819d3033a40e7480ce9019d2033a4067480ce9019d2033a4067480ce9019d2033a4067480ce8839d0073a0067400ce8019d0033a0067400ce7839cf03396267242ce4819c903392067240ce4819c9033900e71c1ce3819c70338e0671c0ce3039c60338c067141ce2819c50338a067140ce2819c50338a067140ce2819c5033880e70c1ce1819c3033860670c0ce1819c3033860670c0ce1819c3033860670c0ce1819c2073820e7001ce0019c003380067000ce0019c003380066fc1cdf819bf0337e066fc0cdf819be0737c066f41cdd859ba07374066e80cdd019ba03374066e41cdc819b903372066e40cdc819b903372066e40cdc819b807370066dc1cdb039b60336c066d41cda039b403368066d00cda019b403368066cc1cd9819b303366066cc0cd9819b303366066cc0cd9819b303366066cc0cd9819b303366066cc0cd9819b303366066cc0cd9819b303366066cc0cd9819b303366066cc0cd9819b303366066cc0cd9819b207364066c80cd9019b203364066c80cd8839b103362066c01cd7839af0335c0e6b02cd6019ab07356066a81cd5019a9073500e69c1cd3819a70334e0669c0cd3819a70334e0669c0cd3819a70334e0669c0cd3819a70334e0669c0)) (.node (.leaf 0x19e6033cc067980cf3019e6033cc067980cf3019e6033cc067980cf3019e6033cc067980cf3019e6033cc067980cf3019e6033cc067941cf2819e5033ca067940cf2819e5033ca067940cf2819e5033ca067940cf2819e5033ca067901cf2019e4033c8067900cf2019e4033c60e7881cf1019e2033c4067880cf1019e2033c4067880cf1019e2033c4067880cf1019e2033c4067880cf1019e2033c4067880cf1019e2033c4067880cf1019e2033c4067880cf1019e2033c4067880cf1019e2033c4067880cf1019e2033c4067880cf0839df0b3be0677c0cef819df033be0677c0cef819df033be0677c0cef819df033be0677c0cef819df033be0677c0cef819df033be0677c0cef819df033be0677c0cef819df033be0677c0cef819df033be0677c0cef819df033be0677c0cef819df033be0677c0cef819df033be0677c0cef819df033bc0e7780cef019de033bc067780cef019de033bc067780cef019de033bc067780cef019de033bc067780) (.leaf 0x0))) (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf 0x0) (.leaf 0x0)))))
def sFullLinkTree : ChunkTree := (.node (.node (.node (.node (.node (.leaf 0xe30561c40a431c0981f8080a99a01c103c37e0706f40d09b8081bad38371a1044b380db51c1b4a08364db06c1a90d735018c6803588706a9020d42021a64003487b0688e906a1a81a013833c2686704c0cd08619810832c1b8650360c906a1900d031c1485e80e03e01018b03426a02062342088670186a08308e18609c10c03520d26802fc8105f0f60bd1bc1781302ec2105d0400b906c1700d02dc1404cc040b650616aa0821d3605a1c20b32061644042c4758580dd0681aa09a3502bc218570420ad0561580a82ac1485501d0a902604a020266020542830a750410c9b0298e10529030a42041463ac2886e8338d504c1a814210c2802084f82b09e05413a0a42700e84d81309a01e07a02409004043b380984ee12e9d82593a84326c09536c1286a824c7b8490f60911d61203a423c6e8330d504b1a811c0dc2341a84602b08b0541140742240984400f03c0120460202160683440408469a106d28209a1040b41067670100a341fd4103f2760664d80fa7081f0db03d90207a1ec0f23d41e07a03b8ea0761ba0ea3701d02683984b0720860e21041c01b83783606e0560da0a81b01483581d06a0220d20340ec048110080656860c8d041359c031a830624fc0c29dc1813b02fa7504c4d80bc70c174db82e1b605b3560b46a812cd002c8f60581d40ae10c1581f82a83705406a0a60ac1481502881f05003c09e0741380881d009021010094d040f59c024a7603c4d80906d811c848230f70451ea0883740ec6a81d0d40430800840d81041502002803f03807c0480e59f012b3803850206e9dc0d93b01aa750244d80687040ccdf0191b703136c0606ac0bcd50119a002e1ec05a3a80b01f81583702a06c0520ac0a01481381f02602204402408404003c0402068603ed08079a080333801d506038a0806d3b80d2760054d8032708060db00b90301620402a3dc0507a8098eb0121ba00835400c6a00884301008201e0dc0381b00682b00c0540160a40280e80481300801e0040240040400003f) (.leaf 0x1100501d0074348088138080b0808308d0c60da10c13410a2670302a0c601410bfa7717e4ec11e9b05f4e18be1c217b36e2f46d85e4d58bc1a516f3422dc6805dc818bb1021751ee2e83d45cc758b90ea0761aa0ea350590218ac04114906e26e0d84901588782a0fd0522e207c35c0e8b801b0d102618003c1100481300815669a2dad042859c09928d1085182d8a045ad400b527608e4d81e07305a4e00b41b61672022cc3dc5947a8b20dd0721aa0aa3505201b09182a0d00242af01058da18aa3410a06702c4a0c585410b027715f4ec11a9b0578e10ae9b615c2062b63dc5687a8ac8eb1581ba0e23541506a0a383714606c2440ac3f01487301d0cf02619c04810c04057cd015681c2ab034552060a2c0415369c2a4a3854541098a811065002a09d4231360a79ce14e3841dc700534870a60ff14b1fa2943d45246e8380d50531a829013851c268a304c1210541f60a43e81407281d0e403819a04c3300905f80e04201015d010511a18a1b4113667226ace0508e18a09c214036e27e6d8468da8459a013e20427a3d84f02189d84213a06e2720cc4e00f89b81106f0120a40202b66809a40e13381a13f0104c9a7098b42120670260a384bd410971ce12d38425843c4ac870951031292022503dc3647a8938f31261e224a3a44906e8370d50511a8246138488268908420e303a19604c3280905f00e04101015901047da188f34211d68213cce04714188da7711a4ec21c9b44353608c9b611820422e3d84582188a84211406e2260d44481588882711003a21e0441b4048280080ab808218d0c42da108534109d670212a0c42141083a771064ec1f29b43e1360829c210436c20640c408810808f71001ea1fe3ac3f87387e8dd06c1aa09e3503f02087d8370fa06c1c4074324098640120400101550103dda187b3420f5682138ce03d141879a820f24ee1e29d8229360781c20ef36e1dc6d83b4d58709a00ec2061d64083a87b8748f50e81d61ce37c35c6e8358d504e1a81cc1043941b872036)) (.node (.leaf 0x1e54ea3c89d029d360e81b41c53543c640c6ec7a8d80f41a51d63343a46006e83f8d505c1a83c410c420208b58351520562820a83cc0e86e81303101016d340782070efb4e1de6983baa3873ce70e21b41af21c3483d4630748bf8dd05b1a82c01344c42088d04015006a25e0a44641407901d03001016b010771a18edb421d56703b4a08765400e71c21c335037440c6b8810ec0f717e1ba0fc3541686a0b504315f0823ae0dc7581b0830350f103a1b804c3100782480902f010397010751418e4a811d34ea3a49d0299360e89b51d036839e6ac738d504a9a01cd2063984085f0808d18eb1981d231637c1f46a82c8d40f00822d20d453c1589f02a12e03e2300784140e86d81302e010169010729a18e4b421bf670390a0871d400e31c31c53843886a470cd404a1a01b82063584087087b8bd0f51a11d231437c1f06a82c0d41680862ba1047041b8e00360ee06a25a07c45c0f08201d0da02618603c120048168081b59a037cd3869da68ce34c1bd68214ace0639468de2811bb5003749d824d360dc9ce17c3983706d86807b0cb0f51951e83123a85dc6e8bb0dc07b1a836e1286d8240b384113c06c2580ac458150818290ec03a1ac0440ac040d4c051a8808368a0c6cd4105226c1b23863626d46c0da0d79ab1ae3541246806b4810d60ea1ab0863540f85341589d82a12b03e22a0784080e87581102a01016734069e070cf4041a669c34aa386913a848a6c1a339c3447085e8e00d09b41a021c3103a85d46e83d0d416609e2b613467c1f8a503512a0562280a84041487501d0d502218403c118048148080b280833ad0c671a10c9339191670336a0c669410cca770904d833070865cdb0cb10319520430e3ac618750ba0dd0791aa0f0350594218ad04119406e3260cc4a41588982a1000521d2074350098698110c101e08a0240a004058cd019081c31f03428e020c734e18567031aa38631410c59ce18a384312438620810c39011862002e63745c86e03b8d415909a2701083641a892829) (.leaf 0x24c0524900a08f40e9180112040104d4a009a4e61298e826867c44cce099d4093327e2654ec4c49b0990db1319b425d1ec4a437091c1b1178112030104b26d4984d49301a821e3404be3a49787412e8de2151a845a0d48f00e90100825c67c44ace096d4092d27e2594ec4a29b0960db12b9b42562024aa3f89507b1298dd2521b84283509141b11602924203a4020209420411d0f424f06849c0709360412028024c36845a4008e41411501024b67a488ce0928db10e9a02491d24903a091c6f1098d424606c48a07890d461160f42421d0482cf88919c1202762384d847e7048f8df11e9b62123404783d88ec7511d03e23906c46e0788a4089070082370684500408d99f111b382355024689d88cd3a90e26c2323824626f88c0db1179aa21134045c3f88b47b1160ea22b1b244e3508a81b11482922803c41a02086d9c1131b621034044a3d88901a911811200010444cf886d9c1109c122037c43e6d883cd010f0f621d06c4380447fc0410d33e2194fc4209b0860e090b9aa21635241e6808547510a0de213054424074844088ff00820e05041a0408313f105a752004d8414704824d91041aa2073523fe680818809028fe2041d44063787f86a10102a20103c3f53407f5470f028d1db5183d0a04795400efa751da4e81309b07f0e70e49cc1d33803906d069c868fd9091bd20234c3d46106e8308d415609a2da10454c1a88f82a10c0521ee0743800981b8081f380a3e50107e5418fc2821e74ea3c89d025d360fb9c21d23683ec40c670808fa8ff1901d63063742086a8300d41f40862680ac478150858290f603a1be04c0d8040f54051e98083e2a0c7c1410ef2751d94e812c9b07bce10e39b41ee2063da3fc63c758c10dd0811aa0be3507b0218aa0411eb07e2660ac474150850290f503a1bc04c314078250090350103c0d347a1a08f3b400a86703ba9d8744e00e31b618e21a3784046c4800cd8f518d1d23023741746a09904d16c0822840d84c01487a01d0320103c3010799418eda81))) (.node (.node (.leaf 0x2e72005963a0bc8201788282f00385ded30b3ce01771b42c02005da3d0b999c17627e2e54ea55e9b0bacdb1751aa2a43405d23d8ba07517383e2e4054594074af80893e0082e568059c6d0afc7a1720402c903857a040b8da095bb382e24ea5ba9b0b847b1700ea2d81d2546350b7c1b16f02a2dc68256cce0b6d3f16d2762d94ea55c9b0b60d516a1a02d71d45ac0d8b5415169b412b56705a49f8b453b1682752ad4d859e6d8b38d51641a02cd1ec5983a8b2c1f1650352c90545780449ec04163b412b467058c9f8b153b1622752ac4d85866d8b08d51511a02c11fc5803d8afc7515d8d42be06a57a0a8af00e93d0082ba67c556ce0ae4db1509a02b81ec56e0d8ad80f15a81d2b4022400020acda0955b382b24fc5626d8a80d01580f62af06a55c078ab40e9560111ff010554a04a85361549be2a835454e6a4a80d01530ea2a51bc5480a4a8c0f1510111fe01053f020a793a14e9b42930805200a0a240e14f28029c35052e100a3c1a14401c29d5005386a0a582014383428e038532700a6c8014d0e828d050532420a542014902a28c05050c070a100814c1c82940805140a0a140e149a752834d852e6a89fcd014b0ea2950525280449f004149b4028f36850e3d0a481a9488252904ea5049b0a3cd510d1a028e1d451a0aca301494581b28a0224fa0249ec04144a752814d85106a89f8d01438ea28605250a0449e8041428dc284068506100a081414081c2808104fe0d09f80e13e82827c0684f60709e80813ca752224d84d06a8864d012e0ea25007a4820a48d8089060082183404860a48d4089050082653804da6d0990d412c9002611e84b03a09d99c13c1b626e3524d86a085cd013b8f62601d04800d48d00890400827567c4e4ce09c4e09381be27436c4d46a498cd410b1a02731ec4ae3a08cc089038082714ea4429b09a4d512b0ea23f052464044818041382752204d84de6a89547511f02923102240a0209b93a12f8f42490684d6ce0994da9369a926c35043e6809787412a0de) (.leaf 0x3521b867e0a4d9d3a1b21b43601e86b43a0d446e19b8413665006c46a0d406e1b2a7436436869e400d64741a483533603a6c6a00d88d41a70f435e1d06c2d30d71401b01b434f2006be0f0d387a1af0e833503a6ae370d182099a02935d682648ce0d713b15926c35b3826b46d8c78d01ac8f63581d4698104d141a99f01f33d03c666074cb00890700833c0386ae3d0d1020998829356682646ce0d553f1aa2763534ea6409b0d48e09a89b635035463a680d3c7b1a70ea34d1b26940fcd0c1a9a002a33b03c660074cac0890680834c1e8684104cbc149a5c1434a350682430cb87a19ba8c349380691034d1da51a30f53451e8688374d0c6e1a104d341094654040cb4141a001033f53067c400cf41a19e01c33b020675034c8a0219cb4a31f670670a34cdd4119b1c23351ec6683d4ccc7a1990e63311ba660370cbc2699704a32d06c6520409f4041960f432b1b8656370ca82019482832808064e0d0c981419281c324200646370c8814990b483201b863e0a4c787418e8dc31c4f86389f8c693a959a6c30c354554680bf4751778352e30545b8078b4c0e96381120b010638d04ae99c18da7631136c552680c107b1760352db03c5a4074b180890480831a698616700c40da1851a82fb2006063d0be87418cb3e3166706306d8c48d49879a82a834062e3d8c087416d01e2d103a58a04482004189b3831536c61a6a4c24d41539a03141ec5f23a0b941a96c81e2d003a58804481c041892743011e861cce0c44df1859b531035261e6a0ac4d01800e82f81bc59e0d4bb81497081e2c3022408020c354017b8e82d80685ae070c31a095cb3830b4ec60e9b0c28db1849b42ff1ec5ec370ba81a98402a2ce05258404480c0418334130567c5fcce0c10df17d9b53033526046a0ac0d01808e93001d05fe378a986a1600352ed0525be078b58091668112020105fad04ae19c17e27e2fb4ec5e89b0be8db17c9b42f81ec5ee374bd86e1528d42e806a5ea0a8afc1496a8122cc022402020bcc1e17990c)) (.node (.leaf 0x3d83987ac370f7c241e28293da8087bc6d4f74da1b71a03dc2047b60f8f2c0f1e201d3bd02243a020f546e1e50283b28087b2a08db5361ec1c23d734a7a8680f58811ea8ea3201a879e104f24151e10293b903a76c03c870041e3a8c3d350077c730f48e01e74043d15046d89b0f40e11e78dd2af1a87820a4ef00e9dc01228301079a3c4ec6021e426c3cc204796108f280e9e48112ae010761010f1d411e026c3c638478a40cf10811e18e73c21ba63e354ab46a1e08413bb03a76e048a08041d7c043bf5046d69b0ef8e11dd1a03bd204772374ab06a1de0413bb052502020ee4d41dc04c3b706876c6a4ed4261da0343b30506d49b0ec86e9558d43b10547600a4ebc0e90d8083a83987546d0e9cd41d6c043ae3847526a0e78809cc8dd2a81a870607485c041d5c043ac38474c6a0e606e9538d438b082704074858041d41b53aa3527526a0dbcd01cb0f539d1ba54c350e041a9c882938803c42a020dd19c1d42763a736c74c6d0e887b1ca8e939f1ba54a350e3c1a9c002921401073ca00e58e01cd8e83941b874a0f0e819c1d21b636e3407463d8e886f1d083238603c6fe04484c041ca9b439f3506e6ce0e793b1cd26c39d36c7386a8e6c7b1c98dd31e1a871c0d4df80e9bc8112120106e4ce0e653b1cc27536d4d872e6f4e58db1ca9aa3923407283d8e4c7498e8d438d06a70a0a8de80e9088083813807226d0e319c1c5a7536c4d87206d8e3cd51c70e938d1ba548350e28151be81d3780244fe020e2da01c01b438a0806f8070dc59c1c4a753844d87103d8e1c751c3036385022546020dc19c1c1a763824ea6d69b0e04db1c01aa37b3406fe3d8df8749bd0dd2a21a86fa0d4df01513f00837a3506f23d0de0201bb8403760686ea0a0da99c1ba1b63731ea6e4374a846a1b883637003a420020da99c1b79b636e1ec6da374a806a1b603536b03a41e020d84801ae8f43561b86740a4da47a1aa8dc34b09268e104ce4149b44083674e86ca6d0d70801aa0dc3664e86c66d0d4c6e1ad8f4) (.leaf 0x45a0688b20a91600e995008456818896a011546e22a10c4530808a46a11448122810044f09887c0a0f9a0222734244d68276ece113141225a764414d8894709124db2240dd43b1a888e1091181b2228354440688860991080e99480844020087e1310f81a21e8f443c0808760a10e9a021ca8042d0988581010841a20b82843a6988709d10d02621004042b06882c0a10e5a621c2744373828661310542021503441f05086ea310781a21904c41d0688280a0eda0221ba8243620486a3710c4262148424250808440d90701a21b0dd4300988360a104c0e21784c4240808340a10480e21a8e842e0988320d10b5a09dab384344ec6ee9b10ccdb2190f54311ba6503510c01b21782a42e02485b0310b1a621028042b4e882a7010a8da2148dd428682846ce109d3b1bb26c42636c84a374c9c6a21202a4221ba8340a1085a09da3384204ec8309b107cdb20f0f741d1ea838374c986a20d83641a05483204905da09d9b384164ec6ea9b1054db20a0f53251a88260d9048152079c03fb0987f40a1042022071b44071ba572351044211fa0413ec03a44c021032022079b540e3686e868101880a058f52b81a881a108fac209fc81e3f303a44a021018e62059c03f2052813010dcd362051c24081d4808374c906a1fe82b3f80547e20a4fa80e9f381122401081043100c6e1fb8283b280880ea08dc9362031c240534a80468101080a018ea3231a87fe108fd8151f78293e803a446020fd1461f59cc3ee0507d2070ffa022009c23fb3826e2681000811ff8112b70107fa434ff0789d8c043fb5047ea9b0fe8e11fc9023f80827ee074fd80895b0083b08087e8a08fb5361f99c23f22067e2404fc0739f78dd3221aa56a350fb8211f30123af8087d8a08dc1361f59c23ea2027d0374ad06a1f48423e83507ce430f981a1f21c03de2007cb010f8cda1f00f53dd1e87b2374ac46a1e38413d306a77e07487c041f0c043e436a7c66d0dbcd01f11023d8202560350ef8209e90353cc03c78c074878041f0280)))) (.node (.node (.node (.leaf 0x2c31a893e0a9311a625c1b449d0687d901130da12603384c2504982a012f0e12471a04b22048fe374b086a25304149506a5100212ed40a5fa753be4d897c6d52f4da25e1aa3813409563a4b006a24e02a3eb808976d092dd9c25d2824b93849706a4e00d02581024ae1d257e35129420a4a01d28701095ad312d9402548f447b1b895f0112d5411dea6c4b436a9666d12c8d51bf9a04b12049603a926c152571b449a0687d50112b5a12543384ac5046fc9b12ace12551b648d34095240929c7523b0dd32c1a894810524c14a2001128601094e4011b06e251b413bc67094c9d8df5362529b64a41ea8c8374af86a2510364970549240a10fc09251c0c495500944131244141f4c044a1682932ce12814124f9c249e36c93a6a4df0d024e10248c1a893610926814a2a8112bd0109303c525c2624b3413bb67092a9d92413624a1b64931ea8a4374af06a24904049106c87c04923d3a9dd26c48e3546f66812347495d8d448c054916d312194023d10046a098914d01221402411a847421889c0d1225a0242a804813508ac1311341a245b4148a68090ea012113b2401a847c2008f23d91cc7a22604c469080912d3120d3a23f9a8460098896101221a0243a804781ec8e43d11a02022502848669c90ad3121147241a744771e88ce139178262248284702008de401174262240343e8808904d09205a09dcb384805048fe9d8de93623f1a547d3408f64091d87aa360ea32b1a88c81051541b2290292850108e8d311f14023d8dc4470508f4d391e54723c1ce4773688cc139170262288294460508ec6a11ac7422d84c4450687cf0111d5a1a3a34246d6708e6a08de5362391c247136c8e03a91bc6ea1e8d44650848c6105168202370324540568a60a914014a2202844003a5080211b06e22c84c46b2008b01311081a21a80c46a682898a311a5402341c046736c8cc0d91941a2321a846320089e0d10fc1422bc044626868acd04ee19c230a824604ec6f09b117ce122f1b645d1ba8783511701b22d835) (.leaf 0x4e70548980494e87ea9c8fc51e1eaa12394fd20229c342535670a6ea094c0e12929025361e49f4374b386a27884149503a896048a3c04297a815344eaa669d0f19362991b5531368a606a9354d027c90151d1d6a2a3a54206d99b0d52cd1a89cc0a9128091f9c0452f684a54ce14b941296a8052c384a566c5350d02919024f81eaa383a4b306a27804149406a892048a3804293cd052969ca32d30f159c2942804f9398a363d944c7aa890f45071cc9e837111c082914045265047889b1494d52699a0524204a463a9390151f94d052169ca40a3947d3ea8f27551d39c9f0701470da28d90e50d1d466a3513ac1aa7103445102288c040a34041f8c0451a686a32d0943d9ca87338518506a2ea0945939a6da6d4d24d8a2a709450db289903512204a183ad42c752830e74f31ba668354ccc6a27784151106ea200d924c0ea22812450022888040a300428690250c202a16401414729f84d03c3808a14d39425a128428e50739ca0c705414da9991a0504218a0640940880a809005001d09fc3513842122181c4ff024516020fbe0227eb424fc682784ce13ed4127d2764d14d89f27093e0db27b9a64f634a9ea6913c8d027a1024f31ea662354cc06a2770414e006c8a4075108091450084ed682782ce13c53b26826c4f036c9de3d53b86e9650d44ea06c92407113c09276c0c4943809d83f53ac7aa7504c4910387dd0113a5a0a6fb384e85049ce70933cd02731024e51ec9c810938c19a710294e10369c0044cb4049648084de3989ba43537084a6d8f54da6827dace136540a6c2764d74ea7809b1358e126a9b64d43549a63d934874a688dd2c81a89a00d533c1524801d44102443402130d46263a804c24e89767312fce025d1b44a0068999011339412642754c64e87069b1334e12569014821ba58a35132602265a824c44ea9829d0e09362651c248f340902374b106a251841496052512021321a025f1c04b420098b01130d40a63a754c64e877e9b12f4da25c9aa4b61ea9663d12b074a400dd)) (.node (.leaf 0x5b1368b5a3d568c72ad49005b0380b5ed216b9402d69c059d1d0b2a100ff6682d634e5ab67cb54a396a4872d40f64701e8b383a566c7419f0d459609a8a804514c081490085a8218b4e430ff2681e6c045a669cb4ad09691472d1a825a221cb42431680812cf90059e1d09300a4a44042ce90259c202b364016646eacc0dc59a360b323a5660742cb90059620292e0716541aaca1cc58c368b0a431628802c20f4592808aa29b164c812c48f4576082ad60755800896d008590808aa09b162cda2c89025831e8ad407557c0896c808588200aea0d563c1e2bc8353fb808b1ace161c812bf04258e064ad20755780896c0083fa808b18a0962d402a71a0586204b043a15f4212bc02955d0225ae02161540ac52755894e87989b1620daac39aa54b340b0c3a957020ab98295680225ac020fe6022c2b42584504b06a01528d02c10e857b084ab60d55dc14ab38112d5010aecd31605442ae10c571068acc071564082bd4045805047969b15fcdf2bf1aa549340afa3a95f0212bd82a5794eaaf06d156c802bb8f45650387f10115d9a12b8338575506aa69b5521362ba1b6573204ae43d95c4212b782a56403aac60715600899e80856f080ac43a15b8262b684041a050ad8070fde022b5b4256a682794ce1585362b49b641a34aa8e6815a0812b38f6566084aca0d95901aab1834562034aae0455580819e0083f6808ac0d0957da09e4b3855e4eca8c9b1574db2ae10255b1ecab43995546a2ac84255806aaae0755580e19d808554218aa60d4fd59c2a92815514ecaa09d4f21362a79c254e354a9a409530802a58f654a1d4a920d952014aa381d5460225a80214e14629ea805374e8a5e7314d0e02971b4545212a423d53a01a2a14045445049b09b150ce12999b45192029fa374b446a22701253f808a82a0935d362a01c252d3689f8374b406a27684149603a89a048a40042991c053e212a303d542872a9dc04538502a7a9d4f1d362989b452c354a783fd4a07aa900eb5171d29f6374cdc6a9678d4) (.leaf 0x61534ac246818507ab098ea3441aa6863517cc1b27702946403a8b0048a50041e74046115047189b1840e130790160e1ba5cc3517c82122b812538518c14a012ece63031c0608500c067013a41425081c60b808c1aa0981d3a9c5a6c60c384bfa374b946a2768294a303a8ac048a4c04304a805374e8c0a7012e8da2740284a0038a70d31829a0304a806043809726d18048027384c5fb08093e071821a63011b45f809893c07181da625c1b45f709893a0712eda6303340605500c087014c0da24e04c5fa0809cc07180da63011b45f50989ca071804e02929b44b01e89c807126c082718345fc350c004317fc7a2ff0e84ec06a95c6d17d0262ca82a4eb0529c40a12680e2fec0c4fa500bf83f17cc2627002845503886c03939ce62fd9c049c218bf44013c5402529c04ea0509440717ca022f8b385f9384bf06d97dcd49c51a05f6204bea3d97d014af98112e4010be213137c1424c81c5ea398bda701780862f31005ee808b86ce17c0e12f49b6389340bde40977c7b2e90355cd0225c4021794802ec0405ec808bd4a057b53aadf26c5e41e8bbc3a97681aaeb8345cc0225c20217ac1e200c045ea684bcece17a540ae126c5e3204bba3a9758212f40325d1052b96044b80042f0c045e0502bcc9d56ed362f28f55e41e8bc63a961c749c40d45e2084b94104b7c042004045e0684bb8ce177d40ae0a6c5de204bba3a8e1c6a2ea0425c906a5bc02176da42ed1c05ca218b8e04174e022eca7e5ba4d8bb03d575c7a2eb0ea57e1d270c351754212ea02a5d2698ba26d1724802e30dc5d0098b9e0a17380e2b49c05c50207ff011735a0adcb385cc384b966d9578da9c29a05ca204b923d97206cae20d45c7084b8c0c97140f1a00085c3698b846d17047a1ff4045c067ab7e9d96f8e12de9b55bc3647086816ec812dd0425b90225ba0216dd402da9c05b6500b647016d0e02d60f55b81f8b6ed016cce02d81005aa1eab4c3956d9a62d89b45ae1eab4a3956d5a02da2805b3380b4839565c202d934c))) (.node (.node (.leaf 0x3d64d8cc27059c4dab381b466f3547286819b8753368d964d1a8cd80f98dc1aae382a55903c9e80751ec08915008404808cd4d099959c334a823934d8cd070999cd2b261a0666204cc83a8d5c6a30a0415580549e60a51d80ea35811229010cc840166414aab828403808cc6d09989a09eab38661504cb89b1980e132f9b665e204cba3d992c6a3098415c506cb300755580e236011228010cb66c19693832c84c658080cae0d19594632a9a4654682804ce194d40b292766514ea7a89b1940e13279b664e3547246819347b3260e964b1bcc941058481aae202a55503c9e407489c0432428c53d500c8e9d1914e625f9c0644368c823d51a80925f1c0649808c90a058293a9e9a6c4bd368c866a98f874b1d0dd2ee1a8bf60a91a40929c34c648680c8ea012f0e63231c0642350c8aa058193a9e926c5b436aa626d1918d51c89a0639202c803ad8f4749a48d52ed1a8bf40a965c0f2340124bb698c8ad01911402961cc643380c846a119c09294280639398c783d58ec7a31c0dd6371b8c82d314814c3201cc466020c7ed056b146a8ba8c63e5009567318f4e031e10163b2008ca0413ed4631d280639380c704058dc80319a8c635500c5a7318c4e03138f5462024c607018d884b120f5634808c66a058d53a9e8a6c62f368c586a98a07ab118e96191ba5d63517e415230812607698c566d17dc1a308c04633684c64ce18b8e13151a86181ba5d43513c41aa5301d46002452e0218b540b18a753d04d8c606d58bcda3171aa390340c2e405888749748d45f60548be04984202316b42629670c587098acd4b151a838f340c2c3d5898749740d44a506a9e00751780914b008628500c2e7318807ab0f8f462769cc2c701898da2fa03445c020c1f011895a1b0e33961b670c48a0d88d411c726c622384c426d988081b0f90261a1d4c28374d186a9a28d461e06ec3a0d965815a778294a403a8b604918c08a2d010295010c3440184c6e22c81060e808bfad04f3d9c30ca826184ec71a9b185ce130b1b6) (.leaf 0x668398ccc371b042431e041513052d77011ac9363541c16c036ad7e6d0e6cd035f1026bd1d4d780f98ec1aad481f57103ca240752a40891c8084aa380c3c135874262888295100508dc371ae82635c8366b8068d6e0a1ad8da30e04d50f052813011ad5a135a28239a4d8d66709ac8813520ea6651ba56435186c20ab802a50e0529500751b40891c0086b1500d5e701aa4863318dc56b050d60a01ab4e03310dc56a050d503d19846e358b406ae380d56401a9c7a3300dc6b0698d586d197c6e2b48406af680d5c701978863530f4568038d5ad31ab0da32e9006aa1e8ace071aa5a63559c065e218acc071974803550f459d03aaca0719906e2ce029564050811011aa5a13523386a8504d449b1a9ce13531026a51ecc341051c014acd81d56303894e0448dc043519cc6a21e8cb837158414349a8c69a500d249d1a0ce63451c0682368ce4401a7e02350a8269b4ead329d0e65363501c267d34aca46819a880b318ea3541a8ac00a93f414a4101d234010d39011a794134a2756914e87309b1a74e133e1a5651340cc43a8d4c6a2fe84155f0549f80a52040e91980869b680d10701984863389006601d0d2b011a4d40b4d2756994e87b29b1a60deb4b9bc68c36ad0e6d1a04d53279a0696204cea3d59c07a3348e93511a89f61058e81aae602a48003a460021a51a633f9b465f1d0abc10157414203c04693684d1ace1a4941348a80686384d206c5a3cd83271a066f2046a035186020b470364fa06a8fe0748bc0434628067b348d16121a1202341a8168a4ea7b09b1a24df3441b5687368d0c6a8e58d03340e965e1bc69e351a141f31c8355ca054ab80793e40e91680867a34880d011a0da133f338682504d02709a00d933f9a9395340cdc4099746f1a70d4616082ab60793e00ea1b80f22c01080b0119f5a133e3413d7670cf6a099e93b32aa6c679384cf07019dcdb3369026671ea69a35185420ae403665b052cb40959d80e91580866a698ceaa019987a33a048638082cd70119cd41339275)) (.node (.leaf 0x717204e123d9c581f37c8356f7064b000794980ea5a81124a010e28a01c48da3839006e8670e269d8f79363891b670c354e0c3d9bfc7537b0325d8054b600752d00892480870d670e249ddbb936b73a6c71136ee206adc3cd51ee9a07051d4dfc379c381bb7c02b6f504cc0207d75c0f259811248010e18701bf4742bf03457d038dcd011c29363821026fc1b8de80f9c2c152928294b202248e021c0a02376b38701382e126d8f70d03840fe7071eae0c3a5c14743820de3a31a8962105c0c1f3798325d503caf8049490089230086e5808e02a09be9363801c26ff1eadfc3d1bf46eb7e0dc3a21a8de40f9bec1525802957b024a460449140437ca806f8368962431bb20237ba823db4d8dec6d5bd4da37a1aa3a1340de6409bc87537882a6f003cdded30d85403771c06ed218dd8121bac141ed3386ea502dd29c5ba0e0b739c06e636c740681b947b2e98366e4054af40794880ea57811244010dc6a01a0ce636f1b46e2500dbe731b84e03411b4641082a420a51e808b71b406e2500dc0701a04da36e9a86da200a401351e408b3f9b45ae052af00a1a0da636fa8c6e1500dc070190020a8e81d478022db00c502e0236fb426db670dbca09b593636e9c239f340db2409aa86f1af0d4626082db80d92b81aad681f57703ca380751dc089210086da380cdc3d1b647428d81d6d8518dae0d1b58da3682806c8398d8e6d1b542431f84151a0528ea045b4a02368a756cf4e873c9b1b50e13548ea66a1ba6b8351b4c1f2bb02a51905295a0751d0089200086d1680d96701aa0863601006a71d0b581356a814b664046d04ead9e9d1ad1363651b46c6354d9c409b087ab5f8f46691ba6b4351b3421a8b84163e06a9580751cc0891e8086c4368ae80a1b26023642816b34d8d966d5b28da1ce9a0668202d4c378d646a25584163d06aae60794540ea3901123c010815011b21a1361b386c7504d6c9b1b18e13629b26c4352738681af4813528de3581a8c421052a81aab901e51403a8e20448ec04361280) (.leaf 0x7634e8ebe9b1d88e139d9c0761368eb2409a188097f8d44bc082c8c0d5d801529802925d010ebc9d1d74da3ac40475c352eb66a0f88d03ad0e87591bcbc4079d5da0bab3403e1670eaa701d50db3648f52fe1a8bc20d9d18e039e1a8753808e906d5d14da3a01a973b350750681a0c80b6f8e92fb1a89761059141aac281e52f03a4b2021d4602396a6c752384e82705cf4e03a39b574336874e681b7880b918f56821d25f43519101ab9902a4ba052b080794b80ea43013258010e94ce5d259c39626c75036ee9e6d8e98d03a70f774d1e6e6c3adab46f9b18d52f91a8e980ddd2c19b9a02b731054b6407d60c0f29681d48502687203ca740492b808748680e82a31d1d4039f9a86ff200e85011d193aba2a7472b4d8e88709cf4e03a19b47221eadfc3d1a0474b6e8dd2f81a8a5810590c1ab9802a4b905290804c95004207c04741684e80a09cfce137e90267f1d2d58374bdc6a3158414b8052b620756080e12980840e670e7c9ddcf53b39ba6c73c36ee766d9ca8d03908f76fc1ece743adcd46f9b10d52f61a8c840dd8a81ab9c82b738054e6607dcbc0f24181343801e5380249480439b28c735350e68a31cccd4206c0472e670e64709cc4e039810272f1b8df6109b700e97a80840c808e5aa09cb1403959c272a350df4409b6c7497a0d4629082a5407494404394a74725380ce6371c801e294829727518e4c9d1a28e03919b46721b8e3a0f1b45a03441c06c01e8d563a19c46e394404718670e4ea05ca53b371a756cf4e87c09b1c90db3439b4722354e24409b68753610e96bf1d0cea3759c06e1b00d4528082e3e0c97681525b01d47c022498021c9da0393280686398e426a19bc6e38e048725500e486d1af87438f03c683698dbca31c8d403911c0721350cdc3d1b647438d848720698e3ea01c78e635e0f466c1b8e3ad04f7d9c38e2763a54d8e366d9b047ab3a0dd35f1a8e340d9c641538c28c6bb200cd637149c14b881b4701218e003a1c5602377b3871436ae266a5c3cd41d21a0))))) (.node (.node (.node (.node (.leaf 0x53f06af3c0a53240e93900878b4e8e90731d1cda3ce404799504f3a709b4480b588e969b1ba6243516dc14a6401d26e010f329d1db0da3a21a87111e8f35011e3d9c3cca7679b384e8a701d0cd43719016e21d2d34374c406a30504153d06ac120a531c0ea4581326d010f28ce5e4d9c3cca7778e4d8f306d9e5c7bb678f57961e6f243ada646e9b38d530f1a8f2a0dde4415a6301d48a0264d8021e493a3b51b47121e8d9c3a1a586e3c8a74769368f20425c387a3668e978f682f1cd00f959c3b41c074236ce50405c34803660f56951ba61c35192420af60364c503a4d6021d9ce03a09b478b500e80731d98e02c602878c808f0ea09e34e13580e96941ba61a35181c20adb02958b0509880749a8043c5a80765380e7e6a1c30803c3a80764380e7c6a1e2a023b19b473d350e4e3d5a4c6e9858d4538082c900d530c0e932808788808f0e9d5ddd363c49c273b380ec26d1c987ab490dd30a1a8c8e0d5df01529b8294c203a4c8021e059cbc03387874eeeec9b1e18db3c28f77841e6efe3ada446e9b30d53091a8f060dde0819bbf02b77b05498207522409a1d00f29e0124c6021dfd4639d1a8779068efca31ce4d43be8fc411808ef0ce1df0e13bd9c0760204e70371c2c213bd032779052d1c044c2004208404777504eeca01d7ce139b9a870a204d1a374c1c6a3190414c003a4c4021dacda3b11a8774808eaece1dd4e13b39c1763380ecc6a5d84d41d51a075c1ecd143d5b84749818d460608297e0d581414ac501e53403a4c2021db99cbb6b387564d8ee66dddc8db1d49a07711eeee03cdd7875bad8ea6af1be6ca354c086a3b78375b503eb120794cc0ea44013260010ecea05d213a9f226c765354d103d5b2c74b570dd3011a8b681052f81aaf282a5b303a4be021da19c3aaa6c76c36eec66d5dacd5ba29a93e3340ed43ddd7475bad0ea6871d2dc037db286e9b20d53001a8ed20dd4c41aa5e82960403ebc807921c0992f008767680e80a31d99403b29c0587068b0c071d52023b2275) (.leaf 0x7cb1a8f9e075f6408be20087fe350fdc3d1ff4743fe1b47f21b8ff66d1fbc6e3fa8e87ee1b8fe03d1fd0743fca6c7fb36afd8681fe07abfb8f27fa1d4f90351f0c043fc1b47f31b8fee6d1fd86e3fa9a87f01e8fe83a1f74143f99007f24e4f989b1fc4dabf81aa7ed340fde3d5fb8753f58d47dc054f84021fb0da3f58dc7d81e8fd40d1fa40e3f533c7e9678fd0a01f98da3f39007d7050fcc9f1f68d43e78e87d6038f9a041f8ce03f29b47e21d0fc80d1f8d3e3f08dc7e04d8fc46c5f6cd03f08de7ca1a8fbc079f74093ee0107df678fbc071f74143ee0107db1e8fb00f1f68d43ed1a87d91d0fac0a1f64743ec33c7d7678fac3a1f447e3ea9a87d3350faa6a1f50783e78e87cd050fa66d1f48723e8b3c7d0678f9e3a1f387a3e68e87cc1d0f983a1f2c743e50287cb1d0f943a1f246e3e40dc7c91b8f903a1f1c6e3e281c7c61b8f86071f1c6e3e201c7c61d0f84041f146e3e201c7c31d0f84041f04e03ba9b4752350f82701e6cda3c49a87c01e8f7e3a15141abdf01079a698f10d01dd0e63a89c07994e8f76701dccda3dec047b4670f786d9ee8da3b91a86a11ba63035151020a6701d278010f73011ecd9c3de1b67bb36af746d1e74d4bcc1a83ae340d40405ee07a98b8d44cd082b2607950c0e93b8087974e8d40731ee0e03b89b4796680ee0a01edc7a3db0e87b5020a88a31e553a2669cc76f368f68d31e51a03d99cc76e380f38d05e4da01d6b387b24e2eda701ec474b4f8dd3161a8b240d95081aa6601d276010f0e9d1eb8e03a81b47b0808f42ce1ebcdb3d69b474f350f563d5a786e98a8d4541082f4c0d532c0e93a0087ac808f40ce1ebcdb3d71b57ad368f1a6a5e18d41d61a069d20262835132820bd283559103ca800749cc043d5a807854e8d3a731d38da3d5048784680e9aa01ea47a3d40e87a7020a82a31e99403c1a744ca398f4a701d30da3c134074b500f480d1e8c143d101c7a1698f02d01e80e63a51c078c682f00d00ead9c3cfa71749380d38374c4c6a2c8036)) (.node (.leaf 0x85c3510b46a2170d442d8f08581d10b46d21647242c0e88571e90ac9f61547542a1a88522190983d2151a442890084b1d10a06d214c6e4290488534fd0a20fa149a44288dc84e1b909812213c7a4281b485036909e7061393f4268d884b07d098d2212c6e4241a883e1d10866a20c8744239a884a1d1078372128744230dc8454e90763d2124744188dc8491d10843721053a4180f48483510703a20bc7a4170dc8474e508a9b2110d04230ea819022f8e0221113a41b8f48210390866d20b46e41b0e882c1b9086a020ac7a41a8e88414d907e6821087542001e818022f8c0221007a41501083f3690523720f4d441d0e88391d107c6a20e07441b0f48351b90769b20f4dac1a1a083c1d50263520800940e0117c501106e9b20e8dac1c9b28333410703ca0d874c178dd8141a90360a605c0ec110127c401106c6a20ac7a41a8e88344e90663d20c8da4168dc82f1d10563720c9404160f482e1d10609b2098d04188ea8121a905007a07c0940d0117c301105e6a20b07a4170e881e02105a9d6055364161aa8293410563aa0946a41182982a03d04e049f08044140f482702104c6d20946e40b8e881b1d10483a208c6e4120e88231b90440a2088144100288211d103e0a2084da40f01c82035103e6d20780e40e83481c1d10343a206c7440e1a881b1d10346d20580840c9a88183510326a205c7440c1b48171d102c0720581a40a8e88151d10283a2050744098dc8121b90263720487440701c8100390220d20446e4088dc8101d10206d203c6c4071a880e36900c6a1ff0744068e88011b901a3a20286e404a748001e90183a1fe86e4060e88041b90069d1fe47a4039a87f81d10166a1fdc744059b47f61b8fea3d1fd06e404a6c8083410143a9f6814bea8117c70110109d1ffc7a3f003480738100e6d1fcc6e4031b47f21b900a6d1fc46e3ff0e87f01b8fdc3d1ff474401a6c80536b004682010753e98117c60110046d1fb46e3ff0f47fd1b90009b2004753e48d47c5010ffe9b1ff874bfa8dd) (.leaf 0x8bc50116a1022ed3a4500288bc4eb1769d22e8da44f8408b40691746d22cc1a44f01c8ab08113a0722a82044e0288b90811700a22a42044d8288a80811300a22dcda45b0348b40511466d22cc1445ba808b650116a9d627ce045a1b48b31e914c0a22941444b01c8b00691646d22b4144589a88b23691580a22c4d44578288aa069160a0a2bc7445401c8a767115c9de2a5364569b68603411583da2ac754550118940111500d229c204530408a508112a0722986e4528348a4369140102288da4519b489f0511489d228cda44f0288a25011420a22701a4502808a11d11300721dd9c45027689b4d913e6da25cd044f0f689d1d513804624c0444d0348993491300d225c1444b04089505112c0d22541a44a0348930391280a224c1444804088b0691080a223c2044183488a0511241022241a44102888805110c0a2244204428288905011246a223d404491a88910211220722413a4479b488b4e91066d2241404411a888f5011126a22393a4469b488e5011186a2235404461a888b4e91146d222d404449a888a5011126a22207ac441c08636711106da21cd244303688502110c0462140e442274883369108a02208d4441a808823511023a2200da43e01c8806710fc9b20546a44083687f054f980221fc7443f1b487b0390fa6f21e80e43e0f487c1e90f60721ec2043d01087a0390f24021dc0843c1a48770510ee1021d8e04399008766710e89b21d4754370e98141a90d00d619814be58088751d10e87021b8da4360dc8736710e09b21c875438826865022f940221c8744389b48703810de6f21b8da4360f486e3690da7021b0da43501c8663690d06d21acda4359b486a0210d40721a4804341b48683690ce6921900e4331b48651e90cc6d2194da4320288640810c60d218c6ec311b48613690c4ce204c6a3e4808861671024351f20044300108600690c00a217d3a42fb3c85e1e90b83721686e42c0e885d1b90a00d6178d442c0e885e3510bc6a21747442e8e88550830a80f614c1ac2701d))) (.node (.node (.leaf 0x81d01122c6a24554048a1b49131b92241024448048781c91020121e0a24380848701c90c351216702434da4831a890d36920a702410e04819a890a501212702420da4839b490838120e6a239c14485b3890c36d1c46820706a4520128fb1b3212ce2420dac821a98683412143ce3dc74c7f8df8fe1bb0a035606c6a47301e8a30252109d241cda4821b490336920ace2405364831b68e1341034352288094080089044e92066d2408e0480a808f73691f83a23ac6e4800fc8ff3811fe702284084500108fe3691f83d227c0847f1b489e0211fa6c22740847e1b489b0211f6a023ed4044d0108f33491e46923e8de47b9b48eb1e91f26c23e0de47b9b48f63611ea7023d0e043c3388f34ed1e49d619d364789b68f036b1de6d23b8d54769a98ec3411d43da3a474c268d48e806b1c80aa264094078088eb3691d43623a4d244c0108c703918c0d23140e4528108e834914c0723100e4630f48e51e91ce3d23987a4739b48e61e91caa023906c4719c08e32111c00a2388d44709a88e23511c26d225c0846181c8e03811bc6a2375a046f9b48df3691b66a2369a046a9c08d43511960a23759c46e26c8de36d19c3d63046ec0c8d48dc6811b07023488046b9b48d63691b4ce23653646d9b68c23411803760606a4070088d95011ae702358d446c3388d736b1aa6a6198d04668dd8171a919207a35d3a46b1b48d53691a86d23553a46a1b48d01e919c9d23307445f0dc8d33511a4ce233d364699aa8653411a23aa3406f46401e8d11d11a03d233ce04672748ce4e919a6d23307a4669b48cc36918e0d23180e4628288960211880a231cda4651b48cb3691966d23247a4640348ca5011923d23207a4620408c708118c1023142044a8108c44eb0c89b231cd54619a08c61d518a0a629808c0b0088c46811860d2308d44611b48bd1e91826a22ec804601a88a40511743a228c2045b8408a20511621023053a4602748c14e917c3d23014045f9c08bb4e917c3722f8da45ea808b608117aa022bc2045081c) (.leaf 0x96c3530d668259474cb48dd8241a92bc07a2c8094b6a7496c3692d89d25899c4b5a6c96a3410463522c40940880896a3512ca6d25a0744580108af02115c0425a4da4b40f48ad0212d26d22b00845581096836915204259cde4b29b49663612ca6d2590e04b181c8a80212c46d2588da4538109613692c26d2354e046a1a88cb039194072420e04839a88e7039210a023553a4730408c90691ca072574204680e88c80212c037257c6e4b010095f1d11923d23987a4af0f495d1d12bc3d2574744ae0f495c1e92ae40256c804aa04095a1e92ac3a2380da4ad10095b6712b09b2568dacab9a99443412b20aa53414c1100895a4e92b20a2560804ab8f49561d12ae9d25441a4ab1c094a02129a3d2524084aa8f49530812a8ce2541364aa9a69433412a40aa5440f4a99b09520512a20d2540804a401094702129e3f25347a4a483494e1e129a3d2530804a58e894a4f92923d2520204a381c9211e928c9d25107a4a18349453512883d250c7a4a10d99411b3284a025053a4a12809414e92807024fc74c9f9a493b20127a3a24f14049c90093e1e92704024e87a49e33891a34127a3da4a008c1080893a1d1276ce2458d04998118200112707024e8da49c0e89396712286824c808c0f80887c6712706da44c6a49a83692603b03c0224dd3e49a81c9361f926a072498744988109300392683a24bc0849a0e892e02125a0724b00e49581c92a0392663d24c0204918109321e924404248408499a7492008125e0a24c94048f834931051260a024802048f8349310512480421ed9c49827692d4d925268243c6a49783692e0552581024ac1a49501092905123a04248c0e4941b49220392420724a1404930e89273792400424987448f81092520123c0724900e49203487a6712469da4893ac3526c91d3412423aa4386a49003691f05523c03a4700448e01091b35122a4024647a48b0e891a3512303d24507448d9c091a36922e40244c6e43ca6c91536b2326aa460d4c349a09171bd2240aa4440ec88011)) (.node (.leaf 0x8cc022fac0226f4744de0f49bb3693747022e40845c0109b81e93726d26dc7a4dc9b49b84e936e6d26d8804be8dc97c1b92660725ec7a4da8e893203936c9d25ec7a4988109b63692600726d93a4da8f49b51e925e0424b80849681c9290393686f26c4d44d83409b33793646d26c8da4d49a89a86812fa3a2664e04d79b0998351360ce26ad364d89b69753413043d66b07542e0d48c103afaa02262c804d7a7586f4d935c6aa6347acc08e985b1a92de0d653c154d681d7d40113586a2680744d5b4099f3813144025f0744940289aa37933c6d26247a4ce9b49a63493103d26a19c4d0a6c9a936d2e86821686a4d102a8c003afa602269ce043eb389a64ed34a6da690da4c38f68591a92cc0d668c0ebe90089a2381342a02658d24cf1c099d3513266d26701e4bd8dc99f6713269c6669364cf1b59993530dc6826807b4c00dd8581a91ee0d666c134a681e7cf01133c9d2674da4ce1bc99b369334702664da4cc1b49994e93306d26187a4cb9c092603932a6d263ce04c71b499336932c0f2648e04caa7499336930a3d26419c4ca27698f4eb0da9b264cdb4c91aa9763413223da5fc74c2b8d496406b2980aa5e80ecbc8197ce01131ed02639404a58289643812ee69258c204c127498d3792fc3a2630d44c49c0988351314ce260d364c49b598c3550d868262c78cc30de9721a91d60d6610134a481e8be022f9a0226253a4c41b49871c930c3d26147a4c21b49833813049d26093a4c09bc9803692fc3d2600da4bf9c097e3692480725f4da49181c97c3692440725f53a4bd8f497c5012420d25ec7a49001091f02123a0725e8e04bca809780812ee0a25e0d24bb9a49763692e63d25d4d44ba1a89753512e43a25d0da4b9a809721d1238042360e046b9b49713512e0702358da4842749703812086d25c0d44b89c090336916e04a3553a4b89c09714e92e06d22d80847f9c08b502119a6d22d00847f1b48b30211f86d25bcde47b9b48eb3692d87025b8e04b69b496b3512da7025b99c4b69b5) (.leaf 0x90103afd8022814e05031b49e51e90fcce2814db4f20f68251a92d40d5fac045021a898c1b9404092719a04cf9c09be1e9314372678da5019a89891b933a6d26206e500030a043514086a26f46e500824a033813fe0c26653a5019c09cd36930c3a27306e501a749fe0794049d28093a5009b49bb1d1308372804da5002749ff369400a027f8d44fe8289ff5013fc6a27f0144fe9a89fc1d13743d260c6e4fd8dc9fa3513f29d26e0da4e39a89c735138e6a2680744f68dc9ee2013d83727e59c4fc26c9c73553b46827ec7b4fa8de9fa0653c60767880d4698117e10113a6ce27e13b439a6c9f41ed3d63aa784194aa02a8d2022fc00227a86e4fba7c9e90213d03727d46e4fb0e89f20793403a2680744fa3389f64e33e09b2680db4ec9a09ee1d33ea37a1c86a4688299f104d3c006a548093ef0089f33793e43f27c4744b99b49f01e93de0727b8744f60e89ea1b93d6ce2749364f71aa9e53413da3da7b0754ef8269e703d1a0075f74044f50f49350213a2ce27a0d04f20d49de0653d207a798093ee0089e70693cc0427947a4f20dc9e33513c66a23447a4f11a89e16713b09b2788d54389a09e01d53be37a7740f4ef0dc9dc0393c03a277c7a4ef0dc9db0393ba3d27706e4ed81c9da3693ae0a27693a4ec8f49d80613ac0727647a4ec1c09d75013ac3d2740144eaa809d43813a6ce21c1364ea1a59d21d52a00aa73c0f4678117db0113a23a2748804e88e89d038139e402664e04e69a89ce3813306a22f408ccca749ce3691fe106738da4e69b49ce4e939a6d27307a4c30e89cc1b93983d272c144e59c09ca3513929d2721a04db0e89c13813806a22f008ce43389c64d93946da71c754c10dd85e1a93920ca3380ec5d8117da01138e6a2714744e33409c438137c4026d46e4e23389c34d93826a66e4d04e28f69801d30ba3523f81ac668298ba022fb202270ce04e09b49c03693849f27053a4e01b49bc1e937e7024d00e4c01b497e1b937cce26e9364db9a09bd1d537837a3f01acdd826)))) (.node (.node (.node (.leaf 0xa385014309d28d8e050b1b4a4f6714909b2858d4d201a09a91eb08435236c1ad25829a4603d0080226a4e052703ca4d1d149804236ce05259b4a4a051492072920e051fb389a81bb0823529141b46d01d8030114860a291c78523a80a143514264028d47a522b38a424d948c3da9101352181d9a2023080022910e05090dca43381422372908e048d9b4a411e942037283ce051a1b4a3f6714806da6846ec1f8d48d903b0040228d93a51f338a3b4d94586828cc6f41e0d490c06b0020228f47451e01090c381476a028ad9c43126ca3a34b4643da0ec6a49d82a90b053000022874d451b9b49a01d138a3728e47ed0da758764d933e3d671074c1b8d48d806b2b60a9ffc0449d01ca1936942c6d28e19c51526ca373554623aa67874c1b0d490806b1ae0a5ff80451b9a8a366714529b28d0d05180ea99d1d306a35235814d1a81e90703affa02284c8051a8f4a0f3814686d28c4805180dca3267145e9b28cc7b516a6ca311eb0ea352564095189a8a301d145e9d28b8da5168f4a2a3814526d28ad9c5161b68341a94549d61d1364e18e98331a92b00aa8a9a0514a80a1e50142a9d287140514338a204d941068289c74c188d490606b4460a68380f3fd008a2736944c0f2894745120109063814466d28881451081ca2050140ece21853650f9a58301a941a0da4e4154828297f90114326a285cda50f338a1b4d943a6aa6647ace70dd82f1a91aa0d641014bfa808a1d3513da3a28719c50d26ca0634139a3d66606ec170d490305341807a3500ebfa008a1b681434a027ac8050c9b49380394326d27a87a50b1b4a1867142e6a6814d05018e982c1a92e20a682c0f3f8008a174e942ace2858d4d079a082b1a92e00a684c0f3f7008a110514283c22059c50826ca131ed3d20da8481350881d82a011100ce283cdb4f40f68291a92d60d5fb404505900a0c1e941ace2829365070f68280114164028307a4f383487f6714169da824d04f30368270114147028246e5029c0a0636940ece2820db4130d4) (.leaf 0x2a640854c8e8a981b9530372a5c7454b8f4a851d150a3a2a500e54b030a961d152c9c2a540854a828a94361526042a4c08549828a921e95246c2a280e53b9b4a8f1d15229b29b46a547029a5f01151c6d2a341a5481b4a904e15206d2a40185478d8a8f3515020d2a04da5409b4a773694ea0429dcda5471b4a8d0394ee9c2a306c545828a8b051516362a286e5448f4a8801950e042a1c1a5428f4a861d150c372a147a5430e8a851b950a3d2a100854201ca840694e8042a0cda539810a813695046d2a04da540a70a803694fe6a29ecda53d1a8a7f3514f26a29f13653f1aaa7b3534de6829e06ed340d4a770534fa09a9d80f539012a660114f69d29e8da53c9b4a783694ee6d29d87a53a034a741d14ea0729d47453a8e8a740394e83a29d0745398e4a723694dc9b29c4da5381aaa6f3694dc6929b4745361a8a6b1e94d66f29a8805338e8a6a0794d43729a93e534a7ca670794d03a299c6e533a7ca661d14ca6a2990745329a8a641d14c007298c6e53101ca631b94c40729840e5309b0a601d14c06c297c7452f0e8a5e3614baa028f93a50e9a8a5d6714b89b21286a406808a5c5014ae9d2958d451e9b4a554e94a89d28f0da51d9b4a534e94b6a028e8e0529340a5a5014509d2858d452d338a594d93643a61246a4868358df05301802296540527a749b236944e6a29393a5131b4a2536949a9d29313a5121b48df3694466a2434da5259a8a223694949d29253a5109b4a203694909d29614050f9c0a1d3694386d2874da52bb38a534d943a6a6944d04d88f5a561d308c3523781ac050089b13814ac6d29547452a0108de3814a67029419c5290e99b01bb08a3523740ec048089c72013583728e54050d9c0a1a3694a0ce2944db4e30f59ab1bb0883523700ec04008a1636927a0724f01a50c9c0)) (.node (.leaf 0x0) (.leaf 0x0))) (.node (.node (.leaf 0x0) (.leaf 0x0)) (.node (.leaf 0x0) (.leaf 0x0))))))
def sFullLinks : Nat → Nat → Option Nat := dagLookupLinksChunk sFullIdxTree 4 8 19 6 sFullLinkTree 5 8 11 12 7
def sFullTags := dagTraceTags sFullMask 108 sFullRootTags 10 sFullData
def sFullStates := dagTrace sFullMask sFullStock 10 sFullData
def sFullCheck := dagCheckNode sFullMask sFullGoal sFullChart (dagKnownCloses sFullGoal sFullCuts) 0 2714 sFullStates sFullLinks sFullSample sFullTags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem sFullRoots : dagCheckRoots sFullMask sFullGoal sFullChart (dagKnownCloses sFullGoal sFullCuts) sFullSample sFullRootTags 0 (dagRef 2714 sFullStates sFullLinks 0) sFullStock 10 = true := by decide +kernel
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
theorem sFullBlock2688 : treeBlock 2688 26 sFullCheck = true := by decide +kernel
theorem sFullBlocks : treeBlock 0 2714 sFullCheck = true := (@treeBlock_merge 0 1344 1370 sFullCheck (@treeBlock_merge 0 640 704 sFullCheck (@treeBlock_merge 0 320 320 sFullCheck (@treeBlock_merge 0 128 192 sFullCheck (@treeBlock_merge 0 64 64 sFullCheck sFullBlock0 sFullBlock64) (@treeBlock_merge 128 64 128 sFullCheck sFullBlock128 (@treeBlock_merge 192 64 64 sFullCheck sFullBlock192 sFullBlock256))) (@treeBlock_merge 320 128 192 sFullCheck (@treeBlock_merge 320 64 64 sFullCheck sFullBlock320 sFullBlock384) (@treeBlock_merge 448 64 128 sFullCheck sFullBlock448 (@treeBlock_merge 512 64 64 sFullCheck sFullBlock512 sFullBlock576)))) (@treeBlock_merge 640 320 384 sFullCheck (@treeBlock_merge 640 128 192 sFullCheck (@treeBlock_merge 640 64 64 sFullCheck sFullBlock640 sFullBlock704) (@treeBlock_merge 768 64 128 sFullCheck sFullBlock768 (@treeBlock_merge 832 64 64 sFullCheck sFullBlock832 sFullBlock896))) (@treeBlock_merge 960 192 192 sFullCheck (@treeBlock_merge 960 64 128 sFullCheck sFullBlock960 (@treeBlock_merge 1024 64 64 sFullCheck sFullBlock1024 sFullBlock1088)) (@treeBlock_merge 1152 64 128 sFullCheck sFullBlock1152 (@treeBlock_merge 1216 64 64 sFullCheck sFullBlock1216 sFullBlock1280))))) (@treeBlock_merge 1344 704 666 sFullCheck (@treeBlock_merge 1344 320 384 sFullCheck (@treeBlock_merge 1344 128 192 sFullCheck (@treeBlock_merge 1344 64 64 sFullCheck sFullBlock1344 sFullBlock1408) (@treeBlock_merge 1472 64 128 sFullCheck sFullBlock1472 (@treeBlock_merge 1536 64 64 sFullCheck sFullBlock1536 sFullBlock1600))) (@treeBlock_merge 1664 192 192 sFullCheck (@treeBlock_merge 1664 64 128 sFullCheck sFullBlock1664 (@treeBlock_merge 1728 64 64 sFullCheck sFullBlock1728 sFullBlock1792)) (@treeBlock_merge 1856 64 128 sFullCheck sFullBlock1856 (@treeBlock_merge 1920 64 64 sFullCheck sFullBlock1920 sFullBlock1984)))) (@treeBlock_merge 2048 320 346 sFullCheck (@treeBlock_merge 2048 128 192 sFullCheck (@treeBlock_merge 2048 64 64 sFullCheck sFullBlock2048 sFullBlock2112) (@treeBlock_merge 2176 64 128 sFullCheck sFullBlock2176 (@treeBlock_merge 2240 64 64 sFullCheck sFullBlock2240 sFullBlock2304))) (@treeBlock_merge 2368 192 154 sFullCheck (@treeBlock_merge 2368 64 128 sFullCheck sFullBlock2368 (@treeBlock_merge 2432 64 64 sFullCheck sFullBlock2432 sFullBlock2496)) (@treeBlock_merge 2560 64 90 sFullCheck sFullBlock2560 (@treeBlock_merge 2624 64 26 sFullCheck sFullBlock2624 sFullBlock2688))))))
theorem sFullKnown : Known sFullCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s4Lower) s3Lower) s5Lower) s11Lower) s13Lower) s15Lower) s14Lower) s16Lower) s2Lower) s0Lower) s1Lower)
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end PEqualNP.Outside.L_meta_60664

open PEqualNP.Outside.L_meta_60664 in
theorem PEqualNP.Outside.L_meta_60664 :
    ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧
      ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) =
        (2114989 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  let raw : List (BitVec 21) := [0x3f, 0x7c2, 0x7884, 0x39108, 0xd2210, 0x1a4420]
  let goal : BitVec 21 := 0x8aed
  have root : Lower (fullMask 21) (raw.map BitVec.toNat) goal.toNat 11 :=
    promiseLowerStock (by decide +kernel) sFullLower
  exact twoLitLower raw goal 2114989 (by decide +kernel) (by decide +kernel) root (by decide)
