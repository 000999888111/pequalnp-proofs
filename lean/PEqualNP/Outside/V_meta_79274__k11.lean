import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_79274__k11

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

def childState (mask token : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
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

theorem gateTokenFields {a b op keep : Nat} (hb : b < 64) (ho : op < 3) (hk : keep < 4) :
    gateToken a b op keep % 4 = keep ∧
    gateToken a b op keep / 4 % 3 = op ∧
    gateToken a b op keep / (4 * 3 * 64) = a ∧
    gateToken a b op keep / (4 * 3) % 64 = b := by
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
    (ha : a < ws.length) (ha64 : a < 64) (hf : fuel ≠ 0) (hk : keep < 2)
    (hx : ws.getD a 0 = x) (p : properWord mask (mask ^^^ x)) (fresh : mask ^^^ x ∉ ws) :
    childState mask (gateToken a a 2 keep) (fuel, ws, history) =
      some (fuel - 1, insertWord (mask ^^^ x) (keepWord (keep.testBit 0) x ws),
        (mask ^^^ x, x, x) :: history) := by
  obtain ⟨ke, op, aa, bb⟩ := gateTokenFields (a := a) ha64 (by decide : 2 < 3) (by omega : keep < 4)
  simp only [childState, ke, op, aa, bb, hx]
  simp [hf, Nat.not_le_of_lt ha, Nat.not_le_of_lt hk, p.1, p.2, fresh, keepWord]

theorem binaryChild {mask fuel a b : Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)} {x y : Nat} {keep : Nat}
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

def WordViable (mask : Nat) (target : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  state.2.1.Nodup ∧ ∃ k t, k ≤ state.1 ∧ LiveWord mask target k t state.2.1.toFinset

def HasChild (mask : Nat) (state child : (Nat × List Nat × List (Nat × Nat × Nat))) : Prop :=
  ∃ a b op keep, a < state.2.1.length ∧
    ((a = b ∧ op = 2 ∧ keep < 2) ∨
      (a < b ∧ b < state.2.1.length ∧ op < 2 ∧ keep < 4)) ∧
    childState mask (gateToken a b op keep) state = some child

theorem unaryProgress {mask fuel k t : Nat} {x target : Nat} {U : Finset Nat} {ws : List Nat}
    {history : List (Nat × Nat × Nat)}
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

def encodePoint (f : (Fin rows → Bool)) : BitVec rows :=
  (BitVec.ofBoolListLE (List.ofFn f)).cast List.length_ofFn

theorem encodeBit (f : (Fin rows → Bool)) (i : Fin rows) :
    (encodePoint f).getLsbD i.val = f i := by
  simp only [encodePoint, BitVec.getLsbD_cast, BitVec.getLsbD_ofBoolListLE,
    List.getD_eq_getElem?_getD, List.getElem?_ofFn]
  simp [i.isLt]

theorem encodeNot (f : (Fin rows → Bool)) : encodePoint (fun j => !f j) = ~~~encodePoint f := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_not, encodeBit f ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]
  simp [hi]

theorem encodeAnd (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i && b i) = encodePoint a &&& encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_and, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

theorem encodeOr (a b : (Fin rows → Bool)) :
    encodePoint (fun i => a i || b i) = encodePoint a ||| encodePoint b := by
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [BitVec.getLsbD_or, encodeBit a ⟨i, hi⟩, encodeBit b ⟨i, hi⟩, encodeBit _ ⟨i, hi⟩]

def pointWord (f : (Fin rows → Bool)) : Nat := (encodePoint f).toNat

def relabel (sourceIndex : Fin rows → Fin rows) (word : Nat) : Nat :=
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

theorem relabelNot (sourceIndex : Fin rows → Fin rows) (a : Nat) :
    relabel sourceIndex (fullMask rows ^^^ a) = fullMask rows ^^^ relabel sourceIndex a := by
  have eq : (fun i => (fullMask rows ^^^ a).testBit (sourceIndex i).val) =
      fun i => !a.testBit (sourceIndex i).val := by
    funext i
    simp [Nat.testBit_xor, maskBit (sourceIndex i).isLt]
  simp only [relabel, eq, pointWord, encodeNot, notNat]

theorem relabelAnd (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a &&& b) = relabel sourceIndex a &&& relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_and, pointWord, encodeAnd, BitVec.toNat_and]

theorem relabelOr (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
    relabel sourceIndex (a ||| b) = relabel sourceIndex a ||| relabel sourceIndex b := by
  simp only [relabel, Nat.testBit_or, pointWord, encodeOr, BitVec.toNat_or]

theorem lowerRelabel (sourceIndex : Fin rows → Fin rows) {bank roots : List Nat}
    {src dst : Nat} {minimum : Nat}
    (old : Lower (fullMask rows) bank src minimum)
    (goal : relabel sourceIndex dst = src)
    (supply : ∀ w ∈ roots, AvailableWord (fullMask rows) bank (relabel sourceIndex w)) :
    Lower (fullMask rows) roots dst minimum := by
  apply lowerMap (relabel sourceIndex) (relabelZero sourceIndex) (relabelMask sourceIndex)
    (relabelNot sourceIndex) (relabelAnd sourceIndex) (relabelOr sourceIndex) supply
  rw [goal]
  exact old

theorem relabelXor (sourceIndex : Fin rows → Fin rows) (a b : Nat) :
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
    {oldMask newMask : Nat} {bank roots : List Nat} {src dst : Nat} {minimum : Nat}
    (old : Lower oldMask bank src minimum)
    (masks : relabel sourceIndex newMask = oldMask)
    (goal : relabel sourceIndex dst = src)
    (supply : ∀ w ∈ roots, AvailableWord oldMask bank (relabel sourceIndex w)) :
    Lower newMask roots dst minimum := by
  apply lowerMap (relabel sourceIndex) (relabelZero sourceIndex) masks
    (fun w => by rw [relabelXor, masks]) (relabelAnd sourceIndex) (relabelOr sourceIndex) supply
  rwa [goal]

theorem extendKnownRelabel (sourceIndex : Fin rows → Fin rows) {bounds : List (Nat × List Nat × Nat × Nat)}
    {source destination : (Nat × List Nat × Nat × Nat)} (old : Known bounds) (mem : source ∈ bounds)
    (budget : destination.2.2.1 = source.2.2.1)
    (masks : relabel sourceIndex destination.1 = source.1)
    (goal : relabel sourceIndex destination.2.2.2 = source.2.2.2)
    (supply : ∀ w ∈ destination.2.1,
      AvailableWord source.1 source.2.1 (relabel sourceIndex w)) :
    Known (destination :: bounds) := by
  apply extendKnown old
  rw [budget]
  exact lowerRelabelMasked sourceIndex (old _ mem) masks goal supply

theorem relabelToNatBound (sourceIndex : Fin rows → Fin rows) (word : Nat) :
    Masked (fullMask rows) (relabel sourceIndex word) := toNatMasked _

theorem relabelBit (sourceIndex : Fin rows → Fin rows) (word : Nat) (i : Fin rows) :
    (relabel sourceIndex word).testBit i.val = word.testBit (sourceIndex i).val :=
  encodeBit _ i

theorem relabelOutside (sourceIndex : Fin rows → Fin rows) (word i : Nat) (h : rows ≤ i) :
    (relabel sourceIndex word).testBit i = false := by
  apply Nat.testBit_lt_two_pow
  exact Nat.lt_of_lt_of_le (show (encodePoint _).toNat < 2 ^ rows from BitVec.isLt _)
    (Nat.pow_le_pow_right (by decide) h)

theorem relabelInj (sourceIndex : Fin rows → Fin rows) (onto : Function.Surjective sourceIndex)
    {a b : Nat} (ba : Masked (fullMask rows) a) (bb : Masked (fullMask rows) b)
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

def full : ℕ := ([0xffffffffffffffff, 0xffffffffffffffff, 0xffff].foldr (fun a b : Nat => a + 2^64 * b) 0)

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

def rowM : ℕ := ([0x1001001001001001, 0x100100100100100, 0x10].foldr (fun a b : Nat => a + 2^64 * b) 0)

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

def witnessWord (w : (Nat × Nat × Nat)) : Nat := w.1

def essentialB (mask target : Nat) (stock : List Nat) (entry : (Nat × Nat × Nat)) : Bool :=
  let (w,p,n) := entry
  mask.testBit p && mask.testBit n && target.testBit p && !target.testBit n &&
    (w.testBit p != w.testBit n) &&
    stock.all (fun x => x == w || x.testBit p == x.testBit n)

theorem essentialRequired {stock : List Nat} {entry : (Nat × Nat × Nat)} {S : Finset Nat} {k t : Nat}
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

theorem essentialWordsIn {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {S : Finset Nat} {k t : Nat}
    (ok : witnesses.all (essentialB mask target stock) = true)
    (sub : ∀ w ∈ S, w ∈ stock) (live : LiveWord mask target k t S) :
    (witnesses.map witnessWord).toFinset ⊆ S := by
  intro w hw
  obtain ⟨entry, mem, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hw)
  exact essentialRequired (List.all_eq_true.mp ok entry mem) sub live

theorem essentialLower {stock : List Nat} {witnesses : List (Nat × Nat × Nat)} {minimum : Nat}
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

theorem essentialLift {stock cutStock : List Nat} {witnesses : List (Nat × Nat × Nat)} {minimum cut prior : Nat}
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

def unpackWitnesses (stock : List Nat) (codes : List Nat) : List (Nat × Nat × Nat) :=
  List.rec [] (fun code _ rest =>
    (stock.getD (code >>> 18) 0, (code >>> 9) &&& 511, code &&& 511) :: rest) codes

def DagAuto (mask goal : Nat) (select : Fin rows → Fin rows) : Prop :=
  Function.Surjective select ∧ relabel select mask = mask ∧ relabel select goal = goal

def mixStep (m : (List (Nat × Nat) × List (Nat × Nat))) (w : Nat) : Nat :=
  let left := List.rec 0 (fun (part,n) _ acc => ((w &&& part) <<< n) ||| acc) m.1
  let right := List.rec 0 (fun (part,n) _ acc => ((w &&& part) >>> n) ||| acc) m.2
  left ||| right

def BitLinear (f : Nat → Nat) : Prop :=
  ∀ w i, (f w).testBit i = true ↔ ∃ j, w.testBit j = true ∧ (f (2 ^ j)).testBit i = true

theorem bitLinearZero : BitLinear (fun _ => 0) := by
  simp [BitLinear]

theorem bitLinearOr {f g : Nat → Nat} (hf : BitLinear f) (hg : BitLinear g) :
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

theorem mixStepLinear (move : (List (Nat × Nat) × List (Nat × Nat))) : BitLinear (mixStep move) := by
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

def mixMove (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (w : Nat) : Nat :=
  (List.rec (motive := fun _ => Nat → Nat) id
    (fun step _ next w => next (mixStep step w)) move) w

theorem bitLinearId : BitLinear id := by
  intro w i
  change w.testBit i = true ↔ ∃ j, w.testBit j = true ∧ (2 ^ j).testBit i = true
  simp [Nat.testBit_two_pow]

theorem bitLinearComp {f g : Nat → Nat} (hf : BitLinear f) (hg : BitLinear g) :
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

theorem mixMoveLinear (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : BitLinear (mixMove move) := by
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

theorem wordMoveAgreement {select : Fin rows → Fin rows} {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (bounded : Masked (fullMask rows) mask)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = relabel select (2 ^ i.val))
    {w : Nat} (masked : Masked mask w) : mixMove move w = relabel select w := by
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

theorem dagAutoFromMove {select inverse : Fin rows → Fin rows} {mask goal : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))}
    (left : ∀ i, inverse (select i) = i)
    (right : ∀ i, select (inverse i) = i)
    (bm : Masked (fullMask rows) mask)
    (gm : Masked mask goal)
    (basis : ∀ i : Fin rows, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val)
    (sameMask : mixMove move mask = mask) (sameGoal : mixMove move goal = goal) :
    DagAuto mask goal select ∧ ∀ w, Masked mask w → mixMove move w = relabel select w := by
  have agree {w : Nat} (hw : Masked mask w) : mixMove move w = relabel select w :=
    wordMoveAgreement bm (fun i h => (basis i h).trans (relabelBasis left i (right i)).symm) hw
  exact ⟨⟨fun i => ⟨inverse i,right i⟩,(agree (by simp [Masked])).symm.trans sameMask,
    (agree gm).symm.trans sameGoal⟩,fun _ h => agree h⟩

theorem maskedBelow {mask w : Nat} (bm : Masked (fullMask rows) mask)
    (bw : Masked mask w) : Masked (fullMask rows) w := by
  unfold Masked at *
  rw [← bw, Nat.land_assoc, bm, bw]

theorem maskedTransfer {mask w : Nat} {select : Fin rows → Fin rows}
    (same : relabel select mask = mask) (hw : Masked mask w) :
    Masked mask (relabel select w) := by
  unfold Masked at *
  rw [← same, ← relabelAnd, hw]

theorem liveMaskedImage {mask goal : Nat} {select : Fin rows → Fin rows}
    (auto : DagAuto mask goal select) (maskBounds : Masked (fullMask rows) mask)
    {k t : Nat} {S : Finset Nat} (live : LiveWord mask goal k t S)
    (masked : ∀ w ∈ S, Masked mask w) :
    LiveWord mask goal k t (S.image (relabel select)) := by
  let f := relabel select
  have hmask : f mask = mask := auto.2.1
  have inj {a b : Nat} (ma : Masked mask a) (mb : Masked mask b) :
      f a = f b → a = b :=
    relabelInj select auto.1 (maskedBelow maskBounds ma) (maskedBelow maskBounds mb)
  have proper {a : Nat} (ma : Masked mask a) (ha : properWord mask a) :
      properWord mask (f a) := by
    exact ⟨fun eq => ha.1 (inj ma (by simp [Masked]) (eq.trans (relabelZero select).symm)),
      fun eq => ha.2 (inj ma (by simp [Masked]) (eq.trans hmask.symm))⟩
  have freshImage {S : Finset Nat} {v : Nat} (hv : v ∉ S) (mv : Masked mask v)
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

def dagMoveWords (m : (List (List (Nat × Nat) × List (Nat × Nat)))) (ws : List Nat) : List Nat :=
  List.rec [] (fun w _ next => insertWord (mixMove m w) next) ws

theorem dagMoveSet {m : (List (List (Nat × Nat) × List (Nat × Nat)))} {ws : List Nat} {select : Fin rows → Fin rows}
    (agree : ∀ w ∈ ws, mixMove m w = relabel select w) :
    (dagMoveWords m ws).toFinset = ws.toFinset.image (relabel select) := by
  induction ws with
  | nil => simp [dagMoveWords]
  | cons w ws ih =>
    change (insertWord (mixMove m w) (dagMoveWords m ws)).toFinset = _
    rw [insertWordSet, ih (fun w hw => agree _ (List.mem_cons_of_mem _ hw)),
      agree _ List.mem_cons_self, List.toFinset_cons, Finset.image_insert]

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

def ChartOK (goal : Nat) (chart : ({ rows : List Nat // rows.length = 24 })) : Prop :=
  (∀ i : Fin 12, goal.testBit (chartRow chart i.val) = true) ∧
  (∀ i : Fin 12, goal.testBit (chartRow chart (12+i.val)) = false)

def chartCheck (goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) : Bool :=
  chart.all fun c => @decide (ChartOK goal c) (by unfold ChartOK; infer_instance)

theorem chartOfCheck {goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    (ok : chartCheck goal chart = true) (c : ({ rows : List Nat // rows.length = 24 })) (eq : chart = some c) :
    ChartOK goal c := by
  subst chart
  unfold ChartOK
  exact of_decide_eq_true ok

theorem chartWordBit (chart : ({ rows : List Nat // rows.length = 24 })) (w : Nat) {i : Nat} (hi : i < 24) :
    (chartWord chart w).testBit i = w.testBit (chartRow chart i) := by
  exact chartBitsBit w chart.val i (by rw [chart.property]; exact hi)

theorem chartPos {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart i) = true := ok.1 ⟨i,hi⟩

theorem chartNeg {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} (ok : ChartOK goal chart) {i : Nat} (hi : i < 12) :
    goal.testBit (chartRow chart (12+i)) = false := ok.2 ⟨i,hi⟩

theorem chartRectangles {goal : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat}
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

theorem tightChart {goal mask : Nat} {chart : ({ rows : List Nat // rows.length = 24 })} {ws : List Nat} {fuel : Nat}
    (ok : ChartOK goal chart) (tight : ws.length = fuel + 1)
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

def dagAllowedRoot (witnesses : List (Nat × Nat × Nat)) (ws : List Nat) : Bool :=
  witnesses.all (fun entry => ws.contains (witnessWord entry))

def dagTrace (mask : Nat) (stock : List Nat) (fuel : Nat) (forest : (Nat → Nat × Nat))
    (i : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  (Nat.rec (motive := fun _ => Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (fun _ => none)
    (fun _ previous j =>
      let (parent, token) := forest j
      if parent == 0 then
        if token < 2 ^ stock.length then some (rootState stock fuel token) else none
      else (previous (parent - 1)).bind (childState mask token)) (fuel + 1)) i

def dagRef (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))
    (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) (links : (Nat → Nat → Option (Nat × Nat))) (parent token : Nat) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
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
    if Nat.beq missing 0 then [] else [unpack sample.1 18 (dagHighest missing)])

def dagPairReject (mask goal : Nat) (directed : Bool) (ws : List Nat) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    let p := code &&& 511
    let n := code >>> 9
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

def dagLocal (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 }))
    (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)) (state : (Nat × List Nat × List (Nat × Nat × Nat))) : Bool :=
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
    (hb : b < 64) (hop : op < 3) (hk : keep < 4) :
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
  let x := bank.getD (token / (4*3*64)) (0,0,0)
  let y := bank.getD (token / (4*3) % 64) (0,0,0)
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
  List.rec 0 (fun w _ tail => (w &&& fullMask 512) ||| (tail <<< 512)) ws

def dagLaneMarks (n : Nat) : Nat :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 512)) n

def dagOmitted (a b : Nat) (left right : Bool) : Nat :=
  (if left then 0 else 1 <<< (512*a)) ||| (if right then 0 else 1 <<< (512*b))

def dagPackedPair (mask goal packed marks erased out : Nat) (directed : Bool) (pairs : List Nat) : Bool :=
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

theorem dagPackBits {ws : List Nat} {i row : Nat} (inside : i < ws.length) (width : row < 512) :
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

def dagCheckChildren (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (reference : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool) (state : (Nat × List Nat × List (Nat × Nat × Nat))) (sample : (Nat × Nat)) (tags : List (Nat × Nat)) : Bool :=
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

def dagStateOK (mask : Nat) (ws : List Nat) : Bool :=
  (ws.dedup.length == ws.length) && ws.all (fun w => w &&& mask == w)

theorem dagStateOKSpec {mask : Nat} {ws : List Nat} (ok : dagStateOK mask ws = true) :
    ws.Nodup ∧ ∀ w ∈ ws, Masked mask w := by
  simp only [dagStateOK, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at ok
  exact ⟨List.nodup_iff_length_dedup_eq.mpr ok.1, ok.2⟩

def dagCheckNode (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (count : Nat) (states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))) (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) (links : (Nat → Nat → Option (Nat × Nat)))
    (sample : (Nat × Nat)) (tags : Nat → List (Nat × Nat)) (i : Nat) : Bool :=
  match states i with
  | none => false
  | some (fuel, ws, history) => dagForceWords ws (fun forced =>
      dagStateOK mask forced && dagCheckChildren mask goal chart cut
        (dagRef count states moves links (i+1)) (fuel, forced, history) sample (tags i))

def dagCheckRoots (mask goal : Nat) (chart : Option ({ rows : List Nat // rows.length = 24 })) (cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool))
    (witnesses : List (Nat × Nat × Nat)) (reference : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool) (stock : List Nat)
    (fuel : Nat) : Bool :=
  treeBlock 0 (2^stock.length) fun token =>
    let state := rootState stock fuel token
    !dagAllowedRoot witnesses state.2.1 || dagLocal mask goal chart cut state || reference token state

theorem dagLocalOpen {mask goal : Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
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
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {ref : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool} {state child : (Nat × List Nat × List (Nat × Nat × Nat))} {sample : (Nat × Nat)} {tags : List (Nat × Nat)} {a b op keep : Nat}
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

def DagMovesOK (mask goal : Nat) (width : Nat) (moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))) : Prop :=
  ∀ (i : Nat) (m : (List (List (Nat × Nat) × List (Nat × Nat)))), moves[i]? = some m →
    ∃ select : Fin width → Fin width, DagAuto mask goal select ∧
      ∀ w, Masked mask w → mixMove m w = relabel select w

def dagMoves (cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))) : Array (List (List (Nat × Nat) × List (Nat × Nat))) := (cert.map Prod.fst).toArray

def dagMoveRecordProps {width : Nat} (mask goal : Nat) (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Prop :=
  let (move, select, inverse) := entry
  (∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal

def dagMoveRecordOK {width : Nat} (mask goal : Nat) (entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))) : Bool :=
  let (move, select, inverse) := entry
  decide ((∀ i, inverse (select i) = i) ∧ (∀ i, select (inverse i) = i) ∧
    (mask &&& fullMask width = mask) ∧ (goal &&& mask = goal) ∧
    (∀ i : Fin width, mask.testBit i.val = true →
      mixMove move (2 ^ i.val) = 2 ^ (inverse i).val) ∧
    mixMove move mask = mask ∧ mixMove move goal = goal)

theorem dagMoveRecordSpec {width : Nat} {mask goal : Nat} {entry : ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width))}
    (ok : dagMoveRecordOK mask goal entry = true) : dagMoveRecordProps mask goal entry := by
  rcases entry with ⟨move,select,inverse⟩
  unfold dagMoveRecordProps
  exact of_decide_eq_true ok

theorem dagMovesOfCheck {width : Nat} {mask goal : Nat} {cert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin width → Fin width) × (Fin width → Fin width)))}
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

theorem dagLinked {mask goal : Nat} {width count : Nat} {states : Nat → Option (Nat × List Nat × List (Nat × Nat × Nat))}
    {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {parent token : Nat} {state : (Nat × List Nat × List (Nat × Nat × Nat))}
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

theorem dagAllNodes {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : ((Nat × List Nat × List (Nat × Nat × Nat)) → Bool)} {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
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
    let s : (Nat × List Nat × List (Nat × Nat × Nat)) := (remaining, words, history)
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

theorem lowerDag {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {forest : (Nat → Nat × Nat)} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    {bounds : List (Nat × List Nat × Nat × Nat)} {witnesses : List (Nat × Nat × Nat)}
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
  have cutOpen (s : (Nat × List Nat × List (Nat × Nat × Nat))) (h : WordViable mask goal s) : dagKnownCloses goal bounds s = false := by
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
    (Nat → Nat → Option (Nat × Nat)) := fun parent token =>
  let entry := unpack index indexWidth parent
  let size := entry &&& ((1 <<< sizeBits) - 1)
  let offset := entry >>> sizeBits
  let width := tokenBits + destinationBits + autoBits
  (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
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

def projectDAGStock (mask : Nat) (source : List Nat) (indices : List Nat) : List Nat :=
  List.rec [] (fun i _ rest => (mask &&& source.getD i 0) :: rest) indices

theorem stockMaskedOfCheck {mask : Nat} {stock : List Nat}
    (h : stock.all (fun w => w &&& mask == w) = true) :
    ∀ w ∈ stock, Masked mask w := by
  intro w hw
  exact beq_iff_eq.mp (List.all_eq_true.mp h w hw)

theorem suppliesOfCheck {oldMask : Nat} {old new : List Nat} {rename : Nat → Nat}
    (h : new.all (fun w => availableB oldMask old (rename w)) = true) :
    ∀ w ∈ new, AvailableWord oldMask old (rename w) := by
  intro w hw
  exact availableB_spec.mp (List.all_eq_true.mp h w hw)

def dagShift (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (word : Nat) : Nat :=
  mixMove move (word &&& mask)

def dagShiftUnique (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : Nat → Nat → Bool :=
  Nat.rec (fun _ => true) (fun i next occupied =>
    if mask.testBit i then
      dagForceWord (mixMove move (2^i)) (fun col =>
        Nat.beq (col &&& occupied) 0 && dagForceWord (occupied ||| col) next)
    else next occupied)

theorem dagShiftLinear (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : BitLinear (dagShift mask move) := by
  apply bitLinearComp (mixMoveLinear move)
  simpa using bitLinearRight mask 0

theorem dagShiftBasis (mask : Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (i : Nat) :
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

theorem dagShiftUniqueSpec {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))} {n : Nat} {occupied : Nat}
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

theorem dagShiftGates {mask : Nat} {move : (List (List (Nat × Nat) × List (Nat × Nat)))} {width : Nat}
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

def dagShiftCheck (width mask goal oldMask oldGoal : Nat) (stock old : List Nat) (move : (List (List (Nat × Nat) × List (Nat × Nat)))) : Bool :=
  Nat.beq (mask &&& fullMask width) mask && dagShiftUnique mask move width 0 &&
    Nat.beq (dagShift mask move mask) oldMask && Nat.beq (dagShift mask move goal) oldGoal &&
    stock.all (fun w => availableB oldMask old (dagShift mask move w))

theorem dagShiftLower {width mask goal oldMask oldGoal : Nat} {stock old : List Nat} {min : Nat}
    (move : (List (List (Nat × Nat) × List (Nat × Nat)))) (origin : Lower oldMask old oldGoal min)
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

def moveSchedule (stages : Array (List (Nat × Nat) × List (Nat × Nat))) (indices : List Nat) : (List (List (Nat × Nat) × List (Nat × Nat))) :=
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

theorem hcsLowerEq {m1 m2 g1 g2 min : Nat} {b1 b2 : List Nat}
    (hm : m1 = m2) (hb : b1 = b2) (hg : g1 = g2)
    (h : Lower m1 b1 g1 min) : Lower m2 b2 g2 min := by
  subst hm; subst hb; subst hg; exact h

theorem hcsEvalWord {n : Nat} (raw : List (BitVec (2 ^ n))) (goal : BitVec (2 ^ n))
    (f : (Fin n → Bool) → Bool)
    (hRaw : hcsCheckPow (fun r => (raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin n => r.testBit j.val) n 0 = true)
    (hGoal : hcsCheckPow (fun r => goal.getLsbD r == f (fun j : Fin n => r.testBit j.val)) n 0 = true)
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hev : ∀ x, C.eval (List.ofFn x) = f x) :
    (C.gates.foldl hcsStep raw).getD C.output 0 = goal := by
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

theorem hcsLower {n : Nat} (raw : List (BitVec (2 ^ n))) (goal : BitVec (2 ^ n)) (min : Nat)
    (f : (Fin n → Bool) → Bool)
    (hRaw : hcsCheckPow (fun r => (raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin n => r.testBit j.val) n 0 = true)
    (hGoal : hcsCheckPow (fun r => goal.getLsbD r == f (fun j : Fin n => r.testBit j.val)) n 0 = true)
    (claim : Lower (fullMask (2 ^ n)) (raw.map BitVec.toNat) goal.toNat min)
    (t : Nat) (h : PEqualNP.MetaComplexity.HasCircuitSize n f t) : min ≤ t := by
  obtain ⟨C, hfan, hsz, hev⟩ := h
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates hfan
  let eb := C.gates.foldl hcsStep raw
  have same : eb.getD C.output 0 = goal := hcsEvalWord raw goal f hRaw hGoal C hfan hev
  have av : AvailableWord (fullMask (2 ^ n)) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length ≤ t := hsz
  omega


theorem treeBlock_of_each {start count : Nat} {check : Nat → Bool}
    (h : ∀ i, start ≤ i → i < start + count → check i = true) :
    treeBlock start count check = true := by
  induction count generalizing start with
  | zero => rfl
  | succ count ih =>
    change (check start && treeBlock (start + 1) count check) = true
    rw [h start (Nat.le_refl _) (by omega)]
    simp only [Bool.true_and]
    apply ih
    intro i lo hi
    exact h i (by omega) (by omega)

def noMoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := []
def noMoves := dagMoves noMoveCert
def triangleRows : Nat := ([0x5444443333222110, 0x7777666666655555, 0x9998888888887777, 0xaaaaaaaaa9999999, 0xccbbbbbbbbbbbbaa, 0xdddddccccccccccc, 0xeeeeeeeddddddddd, 0xffffffffeeeeeeee, 0xffffffff].foldr (fun a b : Nat => a + 2^64 * b) 0)
inductive Packed where
  | leaf : Nat → Packed
  | branch : Packed → Packed → Packed

def packedWord : Packed → Nat → Nat
  | .leaf value, _ => value
  | .branch left right, index =>
    if index % 2 == 0 then packedWord left (index / 2) else packedWord right (index / 2)

def packedAt (data : Packed) (width index : Nat) : Nat :=
  unpack (packedWord data (index / 16)) width (index % 16)

def expandToken (token : Nat) : Nat :=
  let pair := token / 12
  let b := unpack triangleRows 4 pair
  let a := pair - b * (b+1) / 2
  ((a*64+b)*3 + token / 4 % 3)*4 + token % 4

def extraDelta (data : Nat → Nat) (keyWidth count steps key : Nat) : Nat :=
  (Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun _ _ => 0)
    (fun _ next lo hi =>
      if lo < hi then
        let mid := (lo+hi)/2
        let entry := data mid
        let found := entry &&& ((1 <<< keyWidth)-1)
        if key == found then entry >>> keyWidth
        else if key < found then next lo mid else next (mid+1) hi
      else 0) steps) 0 count

def compactNode (data extra : Nat → Nat) (keyWidth extraCount steps index : Nat) : Nat × Nat :=
  let entry := data index
  let delta := entry &&& 255
  let delta := if delta == 255 then extraDelta extra keyWidth extraCount steps index else delta
  (index+1-delta, expandToken (entry >>> 8))


def directLinks (offsets entries : Nat → Nat) (width parent token : Nat) : Option (Nat × Nat) :=
  let a := token / 768
  let b := token / 12 % 64
  let key := if parent == 0 then token else ((b * (b + 1) / 2 + a) * 3 + token / 4 % 3) * 4 + token % 4
  let first := offsets parent
  let count := offsets (parent+1) - first
  (Nat.rec (motive := fun _ => Nat → Nat → Option (Nat × Nat)) (fun _ _ => none)
    (fun _ next lo hi =>
      if lo < hi then
        let mid := (lo+hi)/2
        let entry := entries mid
        let k := entry &&& ((1 <<< width)-1)
        if k == key then some (entry >>> width, 0)
        else if key < k then next lo mid else next (mid+1) hi
      else none) (count.log2+1)) first (first+count)

def d71777214277877760Mask : Nat := 0xff00ff00000000
def d71777214277877760Goal : Nat := 0xe8008000000000
def d71777214277877760Stock : List Nat := [0xaa00aa00000000, 0xcc00cc00000000, 0xf000f000000000, 0xff000000000000]
def d71777214277877760Witnesses : List (Nat × Nat × Nat) := [(0xaa00aa00000000, 39, 38), (0xcc00cc00000000, 39, 37), (0xf000f000000000, 39, 35), (0xff000000000000, 51, 35)]
def d71777214277877760Fact : (Nat × List Nat × Nat × Nat) := (d71777214277877760Mask, d71777214277877760Stock, 7, d71777214277877760Goal)
def d71777214277877760Cuts : List (Nat × List Nat × Nat × Nat) := []
def d71777214277877760Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[39, 51, 53, 54, 55, 39, 39, 39, 39, 39, 39, 39, 35, 37, 38, 49, 32, 33, 34, 36, 48, 50, 52, 35], rfl⟩
def d71777214277877760Data : Nat → Nat × Nat := compactNode (packedAt (.branch (.branch (.branch (.leaf ([0x2002080108010f01, 0xf07090674044403, 0x5604540230013401, 0x6208900186066001].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x4801a00163414540, 0x8402780167455402, 0x75497448].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x9104600254018801, 0x900284014f259d05, 0x212b740244012028, 0x600224016401332c].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x9002600113119209, 0x6002300158012714, 0x9e0761069c018604, 0x4b1f9c0254012b1c].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x37339e069c019204, 0x940157369c024801, 0x5b3b9d0460024801, 0x7401443e90027801].foldr (fun a b : Nat => a + 2^64 * b) 0)))) 16) (packedAt (.leaf 0x0) 1) 7 0 1
def d71777214277877760States := dagTrace d71777214277877760Mask d71777214277877760Stock 6 d71777214277877760Data
def d71777214277877760Offsets : Nat → Nat := (packedAt (.branch (.branch (.branch (.leaf ([0x193264c993254080, 0x44850a04080f].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xf4e7c3870dda74e9, 0xf3e7a].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x45890603f7efdeb8, 0xa33e54a952a3].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x3060b94a84e911a2, 0x6ed99b262c58].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xddb15eb53a54a8d1, 0xcb931e0bf7ef].foldr (fun a b : Nat => a + 2^64 * b) 0)))) 7)
def d71777214277877760Edges : Nat → Nat := (packedAt (.branch (.branch (.branch (.leaf ([0x30e1e1824084000f, 0x2b284eac85410111, 0x457c88ccdd6199c, 0x6cae953cfa5c].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x84f209a110241984, 0x4406400821124214, 0xd6434923c9553a29, 0x5c48ca798492].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0xc1d0831507480c60, 0xc12184e40930080, 0x88634c255605990a, 0x2ec058c0dcf1].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x470a8f641e3c3754, 0x7452881080104395, 0xa8548f2c954da4bf, 0x88a90d221503].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0x590e9159e0b1bb5b, 0x7408880c80104497, 0xd861ec42d5841a05, 0x14a824c08490].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x85a60c6418ce2f60, 0x255e60b8c1ace344, 0xa9d6f288de583110, 0x6320e581c243].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x42a48661062a199c, 0x322e485890f4e1d5, 0x49d47228220c2b0d, 0x1ca889810aa2].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x86c11e1233c4260, 0x7454881480104446, 0x3f].foldr (fun a b : Nat => a + 2^64 * b) 0))))) 15)
def d71777214277877760Links := directLinks d71777214277877760Offsets d71777214277877760Edges 8
def d71777214277877760Sample : Nat × Nat := (([0x8cc4c271289c4627, 0x44a35190cc623311, 0x436130d86835188d, 0x71109c42271a0d86, 0x80cc4433108cc482, 0xd86035120d442351, 0x4637180d84836110, 0x37188dc4c37128dc, 0x1889c40271a0dc64, 0x8cc40331a09c6427, 0x440351a0cc4c3312, 0x36190d44c35118d, 0x7188d84a36118d84, 0x80dc4837110dc423, 0xd84435120cc60271, 0x4037108].foldr (fun a b : Nat => a + 2^64 * b) 0), 55)
def d71777214277877760Tags := dagTraceTags d71777214277877760Mask 55 (dagTagBases d71777214277877760Stock ([0x1fdfc3ffff1ff1ff, 0x1ff1f7fe1ffff1ff, 0xfff1ff1dfff0ffff, 0xf7fff87].foldr (fun a b : Nat => a + 2^64 * b) 0) ([0x16a078888b0490db, 0x12d18845c88a9093, 0x1241b602444e8992, 0xc44477].foldr (fun a b : Nat => a + 2^64 * b) 0) 55) 6 d71777214277877760Data
def d71777214277877760Check := dagCheckNode d71777214277877760Mask d71777214277877760Goal d71777214277877760Chart (dagKnownCloses d71777214277877760Goal d71777214277877760Cuts) 74 d71777214277877760States noMoves d71777214277877760Links d71777214277877760Sample d71777214277877760Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Autos : DagMovesOK d71777214277877760Mask d71777214277877760Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Roots : dagCheckRoots d71777214277877760Mask d71777214277877760Goal d71777214277877760Chart (dagKnownCloses d71777214277877760Goal d71777214277877760Cuts) d71777214277877760Witnesses (dagRef 74 d71777214277877760States noMoves d71777214277877760Links 0) d71777214277877760Stock 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block0 : treeBlock 0 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block1 : treeBlock 1 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block2 : treeBlock 2 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block3 : treeBlock 3 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block4 : treeBlock 4 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block5 : treeBlock 5 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block6 : treeBlock 6 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block7 : treeBlock 7 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block8 : treeBlock 8 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block9 : treeBlock 9 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block10 : treeBlock 10 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block11 : treeBlock 11 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block12 : treeBlock 12 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block13 : treeBlock 13 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block14 : treeBlock 14 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block15 : treeBlock 15 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block16 : treeBlock 16 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block17 : treeBlock 17 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block18 : treeBlock 18 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block19 : treeBlock 19 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block20 : treeBlock 20 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block21 : treeBlock 21 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block22 : treeBlock 22 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block23 : treeBlock 23 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block24 : treeBlock 24 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block25 : treeBlock 25 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block26 : treeBlock 26 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block27 : treeBlock 27 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block28 : treeBlock 28 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block29 : treeBlock 29 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block30 : treeBlock 30 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block31 : treeBlock 31 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block32 : treeBlock 32 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block33 : treeBlock 33 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block34 : treeBlock 34 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block35 : treeBlock 35 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block36 : treeBlock 36 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block37 : treeBlock 37 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block38 : treeBlock 38 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block39 : treeBlock 39 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block40 : treeBlock 40 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block41 : treeBlock 41 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block42 : treeBlock 42 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block43 : treeBlock 43 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block44 : treeBlock 44 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block45 : treeBlock 45 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block46 : treeBlock 46 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block47 : treeBlock 47 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block48 : treeBlock 48 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block49 : treeBlock 49 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block50 : treeBlock 50 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block51 : treeBlock 51 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block52 : treeBlock 52 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block53 : treeBlock 53 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block54 : treeBlock 54 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block55 : treeBlock 55 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block56 : treeBlock 56 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block57 : treeBlock 57 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block58 : treeBlock 58 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block59 : treeBlock 59 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block60 : treeBlock 60 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block61 : treeBlock 61 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block62 : treeBlock 62 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block63 : treeBlock 63 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block64 : treeBlock 64 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block65 : treeBlock 65 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block66 : treeBlock 66 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block67 : treeBlock 67 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block68 : treeBlock 68 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block69 : treeBlock 69 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block70 : treeBlock 70 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block71 : treeBlock 71 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block72 : treeBlock 72 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Block73 : treeBlock 73 1 d71777214277877760Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def d71777214277877760Blocks : treeBlock 0 74 d71777214277877760Check = true := (@treeBlock_merge 0 37 37 d71777214277877760Check (@treeBlock_merge 0 18 19 d71777214277877760Check (@treeBlock_merge 0 9 9 d71777214277877760Check (@treeBlock_merge 0 4 5 d71777214277877760Check (@treeBlock_merge 0 2 2 d71777214277877760Check (@treeBlock_merge 0 1 1 d71777214277877760Check d71777214277877760Block0 d71777214277877760Block1) (@treeBlock_merge 2 1 1 d71777214277877760Check d71777214277877760Block2 d71777214277877760Block3)) (@treeBlock_merge 4 2 3 d71777214277877760Check (@treeBlock_merge 4 1 1 d71777214277877760Check d71777214277877760Block4 d71777214277877760Block5) (@treeBlock_merge 6 1 2 d71777214277877760Check d71777214277877760Block6 (@treeBlock_merge 7 1 1 d71777214277877760Check d71777214277877760Block7 d71777214277877760Block8)))) (@treeBlock_merge 9 4 5 d71777214277877760Check (@treeBlock_merge 9 2 2 d71777214277877760Check (@treeBlock_merge 9 1 1 d71777214277877760Check d71777214277877760Block9 d71777214277877760Block10) (@treeBlock_merge 11 1 1 d71777214277877760Check d71777214277877760Block11 d71777214277877760Block12)) (@treeBlock_merge 13 2 3 d71777214277877760Check (@treeBlock_merge 13 1 1 d71777214277877760Check d71777214277877760Block13 d71777214277877760Block14) (@treeBlock_merge 15 1 2 d71777214277877760Check d71777214277877760Block15 (@treeBlock_merge 16 1 1 d71777214277877760Check d71777214277877760Block16 d71777214277877760Block17))))) (@treeBlock_merge 18 9 10 d71777214277877760Check (@treeBlock_merge 18 4 5 d71777214277877760Check (@treeBlock_merge 18 2 2 d71777214277877760Check (@treeBlock_merge 18 1 1 d71777214277877760Check d71777214277877760Block18 d71777214277877760Block19) (@treeBlock_merge 20 1 1 d71777214277877760Check d71777214277877760Block20 d71777214277877760Block21)) (@treeBlock_merge 22 2 3 d71777214277877760Check (@treeBlock_merge 22 1 1 d71777214277877760Check d71777214277877760Block22 d71777214277877760Block23) (@treeBlock_merge 24 1 2 d71777214277877760Check d71777214277877760Block24 (@treeBlock_merge 25 1 1 d71777214277877760Check d71777214277877760Block25 d71777214277877760Block26)))) (@treeBlock_merge 27 5 5 d71777214277877760Check (@treeBlock_merge 27 2 3 d71777214277877760Check (@treeBlock_merge 27 1 1 d71777214277877760Check d71777214277877760Block27 d71777214277877760Block28) (@treeBlock_merge 29 1 2 d71777214277877760Check d71777214277877760Block29 (@treeBlock_merge 30 1 1 d71777214277877760Check d71777214277877760Block30 d71777214277877760Block31))) (@treeBlock_merge 32 2 3 d71777214277877760Check (@treeBlock_merge 32 1 1 d71777214277877760Check d71777214277877760Block32 d71777214277877760Block33) (@treeBlock_merge 34 1 2 d71777214277877760Check d71777214277877760Block34 (@treeBlock_merge 35 1 1 d71777214277877760Check d71777214277877760Block35 d71777214277877760Block36)))))) (@treeBlock_merge 37 18 19 d71777214277877760Check (@treeBlock_merge 37 9 9 d71777214277877760Check (@treeBlock_merge 37 4 5 d71777214277877760Check (@treeBlock_merge 37 2 2 d71777214277877760Check (@treeBlock_merge 37 1 1 d71777214277877760Check d71777214277877760Block37 d71777214277877760Block38) (@treeBlock_merge 39 1 1 d71777214277877760Check d71777214277877760Block39 d71777214277877760Block40)) (@treeBlock_merge 41 2 3 d71777214277877760Check (@treeBlock_merge 41 1 1 d71777214277877760Check d71777214277877760Block41 d71777214277877760Block42) (@treeBlock_merge 43 1 2 d71777214277877760Check d71777214277877760Block43 (@treeBlock_merge 44 1 1 d71777214277877760Check d71777214277877760Block44 d71777214277877760Block45)))) (@treeBlock_merge 46 4 5 d71777214277877760Check (@treeBlock_merge 46 2 2 d71777214277877760Check (@treeBlock_merge 46 1 1 d71777214277877760Check d71777214277877760Block46 d71777214277877760Block47) (@treeBlock_merge 48 1 1 d71777214277877760Check d71777214277877760Block48 d71777214277877760Block49)) (@treeBlock_merge 50 2 3 d71777214277877760Check (@treeBlock_merge 50 1 1 d71777214277877760Check d71777214277877760Block50 d71777214277877760Block51) (@treeBlock_merge 52 1 2 d71777214277877760Check d71777214277877760Block52 (@treeBlock_merge 53 1 1 d71777214277877760Check d71777214277877760Block53 d71777214277877760Block54))))) (@treeBlock_merge 55 9 10 d71777214277877760Check (@treeBlock_merge 55 4 5 d71777214277877760Check (@treeBlock_merge 55 2 2 d71777214277877760Check (@treeBlock_merge 55 1 1 d71777214277877760Check d71777214277877760Block55 d71777214277877760Block56) (@treeBlock_merge 57 1 1 d71777214277877760Check d71777214277877760Block57 d71777214277877760Block58)) (@treeBlock_merge 59 2 3 d71777214277877760Check (@treeBlock_merge 59 1 1 d71777214277877760Check d71777214277877760Block59 d71777214277877760Block60) (@treeBlock_merge 61 1 2 d71777214277877760Check d71777214277877760Block61 (@treeBlock_merge 62 1 1 d71777214277877760Check d71777214277877760Block62 d71777214277877760Block63)))) (@treeBlock_merge 64 5 5 d71777214277877760Check (@treeBlock_merge 64 2 3 d71777214277877760Check (@treeBlock_merge 64 1 1 d71777214277877760Check d71777214277877760Block64 d71777214277877760Block65) (@treeBlock_merge 66 1 2 d71777214277877760Check d71777214277877760Block66 (@treeBlock_merge 67 1 1 d71777214277877760Check d71777214277877760Block67 d71777214277877760Block68))) (@treeBlock_merge 69 2 3 d71777214277877760Check (@treeBlock_merge 69 1 1 d71777214277877760Check d71777214277877760Block69 d71777214277877760Block70) (@treeBlock_merge 71 1 2 d71777214277877760Check d71777214277877760Block71 (@treeBlock_merge 72 1 1 d71777214277877760Check d71777214277877760Block72 d71777214277877760Block73)))))))
def d71777214277877760Known : Known d71777214277877760Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d71777214277877760Bound : Lower d71777214277877760Mask d71777214277877760Stock d71777214277877760Goal 7 := by
  apply lowerDag _ _ _ _ d71777214277877760Autos _ _ _ d71777214277877760Known _ d71777214277877760Roots d71777214277877760Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold d71777214277877760Stock; decide +kernel
  · decide +kernel
  · simp only [d71777214277877760Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def d17361641481138401520Mask : Nat := 0xf0f0f0f0f0f0f0f0
def d17361641481138401520Goal : Nat := 0xe0e0e080e000c000
def d17361641481138401520Stock : List Nat := [0xa0a0a0a0a0a0a0a0, 0xc0c0c0c0c0c0c0c0, 0xf000f000f000f000, 0xf0f00000f0f00000, 0xf0f0f0f000000000]
def d17361641481138401520Witnesses : List (Nat × Nat × Nat) := [(0xa0a0a0a0a0a0a0a0, 39, 38), (0xc0c0c0c0c0c0c0c0, 14, 12), (0xf000f000f000f000, 14, 6), (0xf0f00000f0f00000, 53, 37), (0xf0f0f0f000000000, 39, 7)]
def d17361641481138401520Fact : (Nat × List Nat × Nat × Nat) := (d17361641481138401520Mask, d17361641481138401520Stock, 8, d17361641481138401520Goal)
def d17361641481138401520Cuts : List (Nat × List Nat × Nat × Nat) := []
def d17361641481138401520Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[14, 39, 45, 53, 54, 15, 29, 30, 31, 46, 47, 55, 13, 23, 37, 38, 60, 4, 5, 6, 7, 12, 20, 21], rfl⟩
def d17361641481138401520Data : Nat → Nat × Nat := compactNode (packedAt (.branch (.branch (.leaf ([0x2002080108012b01, 0x907b00574044403, 0x6001130a7c010f08, 0x2b0f270ecc039002].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x5b23100157213720, 0x44278b2687256501, 0x632b452ab0027401, 0x9401932e672dd001].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0xe4014f1228014b10, 0x2017d8017f157b14, 0x211bb00374024401, 0xc40388021001331c].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xd803c002b4019730, 0x9f377536b0017434, 0xb03bb401a3396401, 0xb13c].foldr (fun a b : Nat => a + 2^64 * b) 0)))) 16) (packedAt (.leaf 0x0) 1) 6 0 1
def d17361641481138401520States := dagTrace d17361641481138401520Mask d17361641481138401520Stock 7 d17361641481138401520Data
def d17361641481138401520Offsets : Nat → Nat := (packedAt (.branch (.branch (.leaf ([0x244891224487c080, 0x50a14284a952].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x356ad5ab468cd9b3, 0x78eddba74e9d].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x2b56a952a52a5428, 0x66cd83060c18].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x458b160408101ebd, 0x1326478f1a3].foldr (fun a b : Nat => a + 2^64 * b) 0)))) 7)
def d17361641481138401520Edges : Nat → Nat := (packedAt (.branch (.branch (.branch (.leaf ([0x13203c709042001f, 0xcf2b389db215c80a, 0x12ea459d1203770c, 0x855d24f4].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xb0a1d19441480208, 0x6200823ab4e1935, 0xd6c2974691].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x7c1ac05741110320, 0x11283730c902d809, 0x11032008216d84f9, 0x6ac19746].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x75d1d2d67ad8e35b, 0xe68b961d57f51ef6, 0xec39a3de7f097ba4, 0x823cb1e].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x658841fc47a21d10, 0x2874611042008224, 0x6d2f949166cd0a6c, 0xcf632c0c].foldr (fun a b : Nat => a + 2^64 * b) 0)))) 14)
def d17361641481138401520Links := directLinks d17361641481138401520Offsets d17361641481138401520Edges 8
def d17361641481138401520Sample : Nat × Nat := (([0x83c0e0f060380c0e, 0x8381d0a8741a1d06, 0xe270b87c381e0b07, 0xd068b44c271289c0, 0x60b84c2e160b44a2, 0xd86835128d42a351, 0x2e371a0d84c360b0, 0xe02038783e1e0f4, 0xe0382c0e068380e, 0x3c0a0f160384c0e, 0x40a1d0b83c180f03, 0x81d0b874281d0607, 0xe0a078181e030787, 0x687c0e1f1e0782e1, 0x9c381f0b07c2a1f0, 0x48270b89c0c27028, 0x2d120b4182d028b4, 0x120b8182e030b878, 0x8bc1a2f038bc782e, 0x40a35160bc4c2f12, 0x835120d42e350a0d, 0x60b8d82836030d87, 0xa8dc0e371e0d8483, 0xdc4c37128dc2c370, 0x383d0a8f41a3d1a0, 0x3e1a0f4583d128f4, 0x160f84c3e0e0f82c].foldr (fun a b : Nat => a + 2^64 * b) 0), 96)
def d17361641481138401520Tags := dagTraceTags d17361641481138401520Mask 96 (dagTagBases d17361641481138401520Stock ([0x1fff07fc031cfe7c, 0xfde31f8f0fff07fe, 0xf03ff83fe1fff83f, 0xfe1ffffffe03e3ff, 0x7fc03f0ffc0003f, 0xffffffc0001fffc0, 0xffe0000007fffc00, 0xffffffff].foldr (fun a b : Nat => a + 2^64 * b) 0) ([0x2a74264310c6e3c, 0x5161168502cb214e, 0x5015291220c94a29, 0x54129492a602a15a, 0xc7b403e0a5408425, 0x39a6b581109ce720, 0x9900840306dbd800, 0xce38c639].foldr (fun a b : Nat => a + 2^64 * b) 0) 96) 7 d17361641481138401520Data
def d17361641481138401520Check := dagCheckNode d17361641481138401520Mask d17361641481138401520Goal d17361641481138401520Chart (dagKnownCloses d17361641481138401520Goal d17361641481138401520Cuts) 61 d17361641481138401520States noMoves d17361641481138401520Links d17361641481138401520Sample d17361641481138401520Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Autos : DagMovesOK d17361641481138401520Mask d17361641481138401520Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Roots : dagCheckRoots d17361641481138401520Mask d17361641481138401520Goal d17361641481138401520Chart (dagKnownCloses d17361641481138401520Goal d17361641481138401520Cuts) d17361641481138401520Witnesses (dagRef 61 d17361641481138401520States noMoves d17361641481138401520Links 0) d17361641481138401520Stock 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block0 : treeBlock 0 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block1 : treeBlock 1 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block2 : treeBlock 2 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block3 : treeBlock 3 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block4 : treeBlock 4 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block5 : treeBlock 5 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block6 : treeBlock 6 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block7 : treeBlock 7 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block8 : treeBlock 8 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block9 : treeBlock 9 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block10 : treeBlock 10 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block11 : treeBlock 11 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block12 : treeBlock 12 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block13 : treeBlock 13 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block14 : treeBlock 14 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block15 : treeBlock 15 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block16 : treeBlock 16 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block17 : treeBlock 17 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block18 : treeBlock 18 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block19 : treeBlock 19 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block20 : treeBlock 20 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block21 : treeBlock 21 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block22 : treeBlock 22 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block23 : treeBlock 23 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block24 : treeBlock 24 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block25 : treeBlock 25 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block26 : treeBlock 26 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block27 : treeBlock 27 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block28 : treeBlock 28 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block29 : treeBlock 29 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block30 : treeBlock 30 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block31 : treeBlock 31 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block32 : treeBlock 32 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block33 : treeBlock 33 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block34 : treeBlock 34 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block35 : treeBlock 35 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block36 : treeBlock 36 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block37 : treeBlock 37 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block38 : treeBlock 38 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block39 : treeBlock 39 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block40 : treeBlock 40 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block41 : treeBlock 41 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block42 : treeBlock 42 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block43 : treeBlock 43 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block44 : treeBlock 44 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block45 : treeBlock 45 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block46 : treeBlock 46 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block47 : treeBlock 47 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block48 : treeBlock 48 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block49 : treeBlock 49 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block50 : treeBlock 50 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block51 : treeBlock 51 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block52 : treeBlock 52 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block53 : treeBlock 53 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block54 : treeBlock 54 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block55 : treeBlock 55 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block56 : treeBlock 56 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block57 : treeBlock 57 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block58 : treeBlock 58 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block59 : treeBlock 59 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Block60 : treeBlock 60 1 d17361641481138401520Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def d17361641481138401520Blocks : treeBlock 0 61 d17361641481138401520Check = true := (@treeBlock_merge 0 30 31 d17361641481138401520Check (@treeBlock_merge 0 15 15 d17361641481138401520Check (@treeBlock_merge 0 7 8 d17361641481138401520Check (@treeBlock_merge 0 3 4 d17361641481138401520Check (@treeBlock_merge 0 1 2 d17361641481138401520Check d17361641481138401520Block0 (@treeBlock_merge 1 1 1 d17361641481138401520Check d17361641481138401520Block1 d17361641481138401520Block2)) (@treeBlock_merge 3 2 2 d17361641481138401520Check (@treeBlock_merge 3 1 1 d17361641481138401520Check d17361641481138401520Block3 d17361641481138401520Block4) (@treeBlock_merge 5 1 1 d17361641481138401520Check d17361641481138401520Block5 d17361641481138401520Block6))) (@treeBlock_merge 7 4 4 d17361641481138401520Check (@treeBlock_merge 7 2 2 d17361641481138401520Check (@treeBlock_merge 7 1 1 d17361641481138401520Check d17361641481138401520Block7 d17361641481138401520Block8) (@treeBlock_merge 9 1 1 d17361641481138401520Check d17361641481138401520Block9 d17361641481138401520Block10)) (@treeBlock_merge 11 2 2 d17361641481138401520Check (@treeBlock_merge 11 1 1 d17361641481138401520Check d17361641481138401520Block11 d17361641481138401520Block12) (@treeBlock_merge 13 1 1 d17361641481138401520Check d17361641481138401520Block13 d17361641481138401520Block14)))) (@treeBlock_merge 15 7 8 d17361641481138401520Check (@treeBlock_merge 15 3 4 d17361641481138401520Check (@treeBlock_merge 15 1 2 d17361641481138401520Check d17361641481138401520Block15 (@treeBlock_merge 16 1 1 d17361641481138401520Check d17361641481138401520Block16 d17361641481138401520Block17)) (@treeBlock_merge 18 2 2 d17361641481138401520Check (@treeBlock_merge 18 1 1 d17361641481138401520Check d17361641481138401520Block18 d17361641481138401520Block19) (@treeBlock_merge 20 1 1 d17361641481138401520Check d17361641481138401520Block20 d17361641481138401520Block21))) (@treeBlock_merge 22 4 4 d17361641481138401520Check (@treeBlock_merge 22 2 2 d17361641481138401520Check (@treeBlock_merge 22 1 1 d17361641481138401520Check d17361641481138401520Block22 d17361641481138401520Block23) (@treeBlock_merge 24 1 1 d17361641481138401520Check d17361641481138401520Block24 d17361641481138401520Block25)) (@treeBlock_merge 26 2 2 d17361641481138401520Check (@treeBlock_merge 26 1 1 d17361641481138401520Check d17361641481138401520Block26 d17361641481138401520Block27) (@treeBlock_merge 28 1 1 d17361641481138401520Check d17361641481138401520Block28 d17361641481138401520Block29))))) (@treeBlock_merge 30 15 16 d17361641481138401520Check (@treeBlock_merge 30 7 8 d17361641481138401520Check (@treeBlock_merge 30 3 4 d17361641481138401520Check (@treeBlock_merge 30 1 2 d17361641481138401520Check d17361641481138401520Block30 (@treeBlock_merge 31 1 1 d17361641481138401520Check d17361641481138401520Block31 d17361641481138401520Block32)) (@treeBlock_merge 33 2 2 d17361641481138401520Check (@treeBlock_merge 33 1 1 d17361641481138401520Check d17361641481138401520Block33 d17361641481138401520Block34) (@treeBlock_merge 35 1 1 d17361641481138401520Check d17361641481138401520Block35 d17361641481138401520Block36))) (@treeBlock_merge 37 4 4 d17361641481138401520Check (@treeBlock_merge 37 2 2 d17361641481138401520Check (@treeBlock_merge 37 1 1 d17361641481138401520Check d17361641481138401520Block37 d17361641481138401520Block38) (@treeBlock_merge 39 1 1 d17361641481138401520Check d17361641481138401520Block39 d17361641481138401520Block40)) (@treeBlock_merge 41 2 2 d17361641481138401520Check (@treeBlock_merge 41 1 1 d17361641481138401520Check d17361641481138401520Block41 d17361641481138401520Block42) (@treeBlock_merge 43 1 1 d17361641481138401520Check d17361641481138401520Block43 d17361641481138401520Block44)))) (@treeBlock_merge 45 8 8 d17361641481138401520Check (@treeBlock_merge 45 4 4 d17361641481138401520Check (@treeBlock_merge 45 2 2 d17361641481138401520Check (@treeBlock_merge 45 1 1 d17361641481138401520Check d17361641481138401520Block45 d17361641481138401520Block46) (@treeBlock_merge 47 1 1 d17361641481138401520Check d17361641481138401520Block47 d17361641481138401520Block48)) (@treeBlock_merge 49 2 2 d17361641481138401520Check (@treeBlock_merge 49 1 1 d17361641481138401520Check d17361641481138401520Block49 d17361641481138401520Block50) (@treeBlock_merge 51 1 1 d17361641481138401520Check d17361641481138401520Block51 d17361641481138401520Block52))) (@treeBlock_merge 53 4 4 d17361641481138401520Check (@treeBlock_merge 53 2 2 d17361641481138401520Check (@treeBlock_merge 53 1 1 d17361641481138401520Check d17361641481138401520Block53 d17361641481138401520Block54) (@treeBlock_merge 55 1 1 d17361641481138401520Check d17361641481138401520Block55 d17361641481138401520Block56)) (@treeBlock_merge 57 2 2 d17361641481138401520Check (@treeBlock_merge 57 1 1 d17361641481138401520Check d17361641481138401520Block57 d17361641481138401520Block58) (@treeBlock_merge 59 1 1 d17361641481138401520Check d17361641481138401520Block59 d17361641481138401520Block60))))))
def d17361641481138401520Known : Known d17361641481138401520Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d17361641481138401520Bound : Lower d17361641481138401520Mask d17361641481138401520Stock d17361641481138401520Goal 8 := by
  apply lowerDag _ _ _ _ d17361641481138401520Autos _ _ _ d17361641481138401520Known _ d17361641481138401520Roots d17361641481138401520Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold d17361641481138401520Stock; decide +kernel
  · decide +kernel
  · simp only [d17361641481138401520Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def d187647121205930Mask : Nat := 0xaaaa0000aaaa
def d187647121205930Goal : Nat := 0xa88000008000
def d187647121205930Stock : List Nat := [0x888800008888, 0xa0a00000a0a0, 0xaa000000aa00, 0xaaaa00000000]
def d187647121205930Witnesses : List (Nat × Nat × Nat) := [(0x888800008888, 39, 37), (0xa0a00000a0a0, 39, 35), (0xaa000000aa00, 43, 35), (0xaaaa00000000, 39, 7)]
def d187647121205930Fact : (Nat × List Nat × Nat × Nat) := (d187647121205930Mask, d187647121205930Stock, 7, d187647121205930Goal)
def d187647121205930Cuts : List (Nat × List Nat × Nat × Nat) := []
def d187647121205930Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[39, 43, 45, 15, 47, 39, 39, 39, 39, 39, 39, 39, 11, 13, 35, 37, 41, 1, 3, 5, 7, 9, 33, 11], rfl⟩
def d187647121205930Data : Nat → Nat × Nat := compactNode (packedAt (.branch (.branch (.branch (.leaf ([0x2002080108010f01, 0xf07090674044403, 0x5604540230013401, 0x6208900186066001].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x4801a00163414540, 0x8402780167455402, 0x75497448].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x9104600254018801, 0x900284014f259d05, 0x212b740244012028, 0x600224016401332c].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x9002600113119209, 0x6002300158012714, 0x9e0761069c018604, 0x4b1f9c0254012b1c].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x37339e069c019204, 0x940157369c024801, 0x5b3b9d0460024801, 0x7401443e90027801].foldr (fun a b : Nat => a + 2^64 * b) 0)))) 16) (packedAt (.leaf 0x0) 1) 7 0 1
def d187647121205930States := dagTrace d187647121205930Mask d187647121205930Stock 6 d187647121205930Data
def d187647121205930Offsets : Nat → Nat := (packedAt (.branch (.branch (.branch (.leaf ([0x193264c993254080, 0x44850a04080f].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xf4e7c3870dda74e9, 0xf3e7a].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x45890603f7efdeb8, 0xa33e54a952a3].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x3060b94a84e911a2, 0x6ed99b262c58].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xddb15eb53a54a8d1, 0xcb931e0bf7ef].foldr (fun a b : Nat => a + 2^64 * b) 0)))) 7)
def d187647121205930Edges : Nat → Nat := (packedAt (.branch (.branch (.branch (.leaf ([0x30e1e1824084000f, 0x2b284eac85410111, 0x457c88ccdd6199c, 0x6cae953cfa5c].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x84f209a110241984, 0x4406400821124214, 0xd6434923c9553a29, 0x5c48ca798492].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0xc1d0831507480c60, 0xc12184e40930080, 0x88634c255605990a, 0x2ec058c0dcf1].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x470a8f641e3c3754, 0x7452881080104395, 0xa8548f2c954da4bf, 0x88a90d221503].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0x590e9159e0b1bb5b, 0x7408880c80104497, 0xd861ec42d5841a05, 0x14a824c08490].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x85a60c6418ce2f60, 0x255e60b8c1ace344, 0xa9d6f288de583110, 0x6320e581c243].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x42a48661062a199c, 0x322e485890f4e1d5, 0x49d47228220c2b0d, 0x1ca889810aa2].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x86c11e1233c4260, 0x7454881480104446, 0x3f].foldr (fun a b : Nat => a + 2^64 * b) 0))))) 15)
def d187647121205930Links := directLinks d187647121205930Offsets d187647121205930Edges 8
def d187647121205930Sample : Nat × Nat := (([0x89c1a0f0583c0e0f, 0xc162b1289c462703, 0xa2d068b4522b118a, 0xf0283c060f148b44, 0x89c0a270189c120, 0xb4422b048ac062b1, 0xe2f108b4122d028, 0x2f118bc1a2f058bc, 0x1183c020f148bc4a, 0x89c02271483c4a0f, 0xc022b1489c1a2705, 0x22d128ac1a2b038a, 0xf118b4162d038b40, 0x8bc122f028bc062, 0xb40a2b0489c420f1, 0x22f018].foldr (fun a b : Nat => a + 2^64 * b) 0), 55)
def d187647121205930Tags := dagTraceTags d187647121205930Mask 55 (dagTagBases d187647121205930Stock ([0x1fdfc3ffff1ff1ff, 0x1ff1f7fe1ffff1ff, 0xfff1ff1dfff0ffff, 0xf7fff87].foldr (fun a b : Nat => a + 2^64 * b) 0) ([0x16a078888b0490db, 0x12d18845c88a9093, 0x1241b602444e8992, 0xc44477].foldr (fun a b : Nat => a + 2^64 * b) 0) 55) 6 d187647121205930Data
def d187647121205930Check := dagCheckNode d187647121205930Mask d187647121205930Goal d187647121205930Chart (dagKnownCloses d187647121205930Goal d187647121205930Cuts) 74 d187647121205930States noMoves d187647121205930Links d187647121205930Sample d187647121205930Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Autos : DagMovesOK d187647121205930Mask d187647121205930Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Roots : dagCheckRoots d187647121205930Mask d187647121205930Goal d187647121205930Chart (dagKnownCloses d187647121205930Goal d187647121205930Cuts) d187647121205930Witnesses (dagRef 74 d187647121205930States noMoves d187647121205930Links 0) d187647121205930Stock 6 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block0 : treeBlock 0 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block1 : treeBlock 1 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block2 : treeBlock 2 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block3 : treeBlock 3 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block4 : treeBlock 4 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block5 : treeBlock 5 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block6 : treeBlock 6 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block7 : treeBlock 7 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block8 : treeBlock 8 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block9 : treeBlock 9 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block10 : treeBlock 10 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block11 : treeBlock 11 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block12 : treeBlock 12 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block13 : treeBlock 13 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block14 : treeBlock 14 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block15 : treeBlock 15 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block16 : treeBlock 16 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block17 : treeBlock 17 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block18 : treeBlock 18 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block19 : treeBlock 19 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block20 : treeBlock 20 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block21 : treeBlock 21 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block22 : treeBlock 22 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block23 : treeBlock 23 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block24 : treeBlock 24 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block25 : treeBlock 25 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block26 : treeBlock 26 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block27 : treeBlock 27 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block28 : treeBlock 28 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block29 : treeBlock 29 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block30 : treeBlock 30 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block31 : treeBlock 31 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block32 : treeBlock 32 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block33 : treeBlock 33 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block34 : treeBlock 34 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block35 : treeBlock 35 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block36 : treeBlock 36 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block37 : treeBlock 37 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block38 : treeBlock 38 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block39 : treeBlock 39 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block40 : treeBlock 40 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block41 : treeBlock 41 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block42 : treeBlock 42 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block43 : treeBlock 43 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block44 : treeBlock 44 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block45 : treeBlock 45 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block46 : treeBlock 46 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block47 : treeBlock 47 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block48 : treeBlock 48 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block49 : treeBlock 49 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block50 : treeBlock 50 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block51 : treeBlock 51 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block52 : treeBlock 52 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block53 : treeBlock 53 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block54 : treeBlock 54 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block55 : treeBlock 55 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block56 : treeBlock 56 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block57 : treeBlock 57 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block58 : treeBlock 58 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block59 : treeBlock 59 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block60 : treeBlock 60 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block61 : treeBlock 61 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block62 : treeBlock 62 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block63 : treeBlock 63 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block64 : treeBlock 64 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block65 : treeBlock 65 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block66 : treeBlock 66 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block67 : treeBlock 67 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block68 : treeBlock 68 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block69 : treeBlock 69 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block70 : treeBlock 70 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block71 : treeBlock 71 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block72 : treeBlock 72 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Block73 : treeBlock 73 1 d187647121205930Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def d187647121205930Blocks : treeBlock 0 74 d187647121205930Check = true := (@treeBlock_merge 0 37 37 d187647121205930Check (@treeBlock_merge 0 18 19 d187647121205930Check (@treeBlock_merge 0 9 9 d187647121205930Check (@treeBlock_merge 0 4 5 d187647121205930Check (@treeBlock_merge 0 2 2 d187647121205930Check (@treeBlock_merge 0 1 1 d187647121205930Check d187647121205930Block0 d187647121205930Block1) (@treeBlock_merge 2 1 1 d187647121205930Check d187647121205930Block2 d187647121205930Block3)) (@treeBlock_merge 4 2 3 d187647121205930Check (@treeBlock_merge 4 1 1 d187647121205930Check d187647121205930Block4 d187647121205930Block5) (@treeBlock_merge 6 1 2 d187647121205930Check d187647121205930Block6 (@treeBlock_merge 7 1 1 d187647121205930Check d187647121205930Block7 d187647121205930Block8)))) (@treeBlock_merge 9 4 5 d187647121205930Check (@treeBlock_merge 9 2 2 d187647121205930Check (@treeBlock_merge 9 1 1 d187647121205930Check d187647121205930Block9 d187647121205930Block10) (@treeBlock_merge 11 1 1 d187647121205930Check d187647121205930Block11 d187647121205930Block12)) (@treeBlock_merge 13 2 3 d187647121205930Check (@treeBlock_merge 13 1 1 d187647121205930Check d187647121205930Block13 d187647121205930Block14) (@treeBlock_merge 15 1 2 d187647121205930Check d187647121205930Block15 (@treeBlock_merge 16 1 1 d187647121205930Check d187647121205930Block16 d187647121205930Block17))))) (@treeBlock_merge 18 9 10 d187647121205930Check (@treeBlock_merge 18 4 5 d187647121205930Check (@treeBlock_merge 18 2 2 d187647121205930Check (@treeBlock_merge 18 1 1 d187647121205930Check d187647121205930Block18 d187647121205930Block19) (@treeBlock_merge 20 1 1 d187647121205930Check d187647121205930Block20 d187647121205930Block21)) (@treeBlock_merge 22 2 3 d187647121205930Check (@treeBlock_merge 22 1 1 d187647121205930Check d187647121205930Block22 d187647121205930Block23) (@treeBlock_merge 24 1 2 d187647121205930Check d187647121205930Block24 (@treeBlock_merge 25 1 1 d187647121205930Check d187647121205930Block25 d187647121205930Block26)))) (@treeBlock_merge 27 5 5 d187647121205930Check (@treeBlock_merge 27 2 3 d187647121205930Check (@treeBlock_merge 27 1 1 d187647121205930Check d187647121205930Block27 d187647121205930Block28) (@treeBlock_merge 29 1 2 d187647121205930Check d187647121205930Block29 (@treeBlock_merge 30 1 1 d187647121205930Check d187647121205930Block30 d187647121205930Block31))) (@treeBlock_merge 32 2 3 d187647121205930Check (@treeBlock_merge 32 1 1 d187647121205930Check d187647121205930Block32 d187647121205930Block33) (@treeBlock_merge 34 1 2 d187647121205930Check d187647121205930Block34 (@treeBlock_merge 35 1 1 d187647121205930Check d187647121205930Block35 d187647121205930Block36)))))) (@treeBlock_merge 37 18 19 d187647121205930Check (@treeBlock_merge 37 9 9 d187647121205930Check (@treeBlock_merge 37 4 5 d187647121205930Check (@treeBlock_merge 37 2 2 d187647121205930Check (@treeBlock_merge 37 1 1 d187647121205930Check d187647121205930Block37 d187647121205930Block38) (@treeBlock_merge 39 1 1 d187647121205930Check d187647121205930Block39 d187647121205930Block40)) (@treeBlock_merge 41 2 3 d187647121205930Check (@treeBlock_merge 41 1 1 d187647121205930Check d187647121205930Block41 d187647121205930Block42) (@treeBlock_merge 43 1 2 d187647121205930Check d187647121205930Block43 (@treeBlock_merge 44 1 1 d187647121205930Check d187647121205930Block44 d187647121205930Block45)))) (@treeBlock_merge 46 4 5 d187647121205930Check (@treeBlock_merge 46 2 2 d187647121205930Check (@treeBlock_merge 46 1 1 d187647121205930Check d187647121205930Block46 d187647121205930Block47) (@treeBlock_merge 48 1 1 d187647121205930Check d187647121205930Block48 d187647121205930Block49)) (@treeBlock_merge 50 2 3 d187647121205930Check (@treeBlock_merge 50 1 1 d187647121205930Check d187647121205930Block50 d187647121205930Block51) (@treeBlock_merge 52 1 2 d187647121205930Check d187647121205930Block52 (@treeBlock_merge 53 1 1 d187647121205930Check d187647121205930Block53 d187647121205930Block54))))) (@treeBlock_merge 55 9 10 d187647121205930Check (@treeBlock_merge 55 4 5 d187647121205930Check (@treeBlock_merge 55 2 2 d187647121205930Check (@treeBlock_merge 55 1 1 d187647121205930Check d187647121205930Block55 d187647121205930Block56) (@treeBlock_merge 57 1 1 d187647121205930Check d187647121205930Block57 d187647121205930Block58)) (@treeBlock_merge 59 2 3 d187647121205930Check (@treeBlock_merge 59 1 1 d187647121205930Check d187647121205930Block59 d187647121205930Block60) (@treeBlock_merge 61 1 2 d187647121205930Check d187647121205930Block61 (@treeBlock_merge 62 1 1 d187647121205930Check d187647121205930Block62 d187647121205930Block63)))) (@treeBlock_merge 64 5 5 d187647121205930Check (@treeBlock_merge 64 2 3 d187647121205930Check (@treeBlock_merge 64 1 1 d187647121205930Check d187647121205930Block64 d187647121205930Block65) (@treeBlock_merge 66 1 2 d187647121205930Check d187647121205930Block66 (@treeBlock_merge 67 1 1 d187647121205930Check d187647121205930Block67 d187647121205930Block68))) (@treeBlock_merge 69 2 3 d187647121205930Check (@treeBlock_merge 69 1 1 d187647121205930Check d187647121205930Block69 d187647121205930Block70) (@treeBlock_merge 71 1 2 d187647121205930Check d187647121205930Block71 (@treeBlock_merge 72 1 1 d187647121205930Check d187647121205930Block72 d187647121205930Block73)))))))
def d187647121205930Known : Known d187647121205930Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d187647121205930Bound : Lower d187647121205930Mask d187647121205930Stock d187647121205930Goal 7 := by
  apply lowerDag _ _ _ _ d187647121205930Autos _ _ _ d187647121205930Known _ d187647121205930Roots d187647121205930Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold d187647121205930Stock; decide +kernel
  · decide +kernel
  · simp only [d187647121205930Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def d14757395258967641292Mask : Nat := 0xcccccccccccccccc
def d14757395258967641292Goal : Nat := 0xc8c8c880c800c000
def d14757395258967641292Stock : List Nat := [0x8888888888888888, 0xc0c0c0c0c0c0c0c0, 0xcc00cc00cc00cc00, 0xcccc0000cccc0000, 0xcccccccc00000000]
def d14757395258967641292Witnesses : List (Nat × Nat × Nat) := [(0x8888888888888888, 39, 38), (0xc0c0c0c0c0c0c0c0, 14, 10), (0xcc00cc00cc00cc00, 14, 6), (0xcccc0000cccc0000, 51, 35), (0xcccccccc00000000, 39, 7)]
def d14757395258967641292Fact : (Nat × List Nat × Nat × Nat) := (d14757395258967641292Mask, d14757395258967641292Stock, 8, d14757395258967641292Goal)
def d14757395258967641292Cuts : List (Nat × List Nat × Nat × Nat) := []
def d14757395258967641292Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[14, 39, 43, 51, 54, 15, 27, 30, 31, 46, 47, 55, 11, 23, 35, 38, 58, 2, 3, 6, 7, 10, 18, 19], rfl⟩
def d14757395258967641292Data : Nat → Nat × Nat := compactNode (packedAt (.branch (.branch (.leaf ([0x2002080108012b01, 0x907b00574044403, 0x6001130a7c010f08, 0x2b0f270ecc039002].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x5b23100157213720, 0x44278b2687256501, 0x632b452ab0027401, 0x9401932e672dd001].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0xe4014f1228014b10, 0x2017d8017f157b14, 0x211bb00374024401, 0xc40388021001331c].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xd803c002b4019730, 0x9f377536b0017434, 0xb03bb401a3396401, 0xb13c].foldr (fun a b : Nat => a + 2^64 * b) 0)))) 16) (packedAt (.leaf 0x0) 1) 6 0 1
def d14757395258967641292States := dagTrace d14757395258967641292Mask d14757395258967641292Stock 7 d14757395258967641292Data
def d14757395258967641292Offsets : Nat → Nat := (packedAt (.branch (.branch (.leaf ([0x244891224487c080, 0x50a14284a952].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x356ad5ab468cd9b3, 0x78eddba74e9d].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x2b56a952a52a5428, 0x66cd83060c18].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x458b160408101ebd, 0x1326478f1a3].foldr (fun a b : Nat => a + 2^64 * b) 0)))) 7)
def d14757395258967641292Edges : Nat → Nat := (packedAt (.branch (.branch (.branch (.leaf ([0x13203c709042001f, 0xcf2b389db215c80a, 0x12ea459d1203770c, 0x855d24f4].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xb0a1d19441480208, 0x6200823ab4e1935, 0xd6c2974691].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x7c1ac05741110320, 0x11283730c902d809, 0x11032008216d84f9, 0x6ac19746].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x75d1d2d67ad8e35b, 0xe68b961d57f51ef6, 0xec39a3de7f097ba4, 0x823cb1e].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x658841fc47a21d10, 0x2874611042008224, 0x6d2f949166cd0a6c, 0xcf632c0c].foldr (fun a b : Nat => a + 2^64 * b) 0)))) 14)
def d14757395258967641292Links := directLinks d14757395258967641292Offsets d14757395258967641292Edges 8
def d14757395258967641292Sample : Nat × Nat := (([0x83c0e0f050380c0e, 0x8341b0986c161b05, 0xe270b87c341e0b07, 0xb058ac4c271189c0, 0x50b84c2e150ac462, 0xd86433118cc26331, 0x2e37190d84c360b0, 0xe01038743e1d0ec, 0xd0382c0e058380e, 0x3c060f150384c0e, 0xc061b0b83c140f03, 0x41b0b86c241b0506, 0xe09078141e030787, 0x587c0e1f1d0782e1, 0x9c341f0b07c261f0, 0x44270b89c0c27018, 0x2b110ac142b018ac, 0x110b8142e030b874, 0x8bc162f038bc742e, 0xc0633150bc4c2f11, 0x433110cc2e33090c, 0x60b8d82436030d87, 0x98dc0e371d0d8443, 0xdc4c37118dc2c370, 0x343b098ec163b190, 0x3e190ec543b118ec, 0x150f84c3e0d0f82c].foldr (fun a b : Nat => a + 2^64 * b) 0), 96)
def d14757395258967641292Tags := dagTraceTags d14757395258967641292Mask 96 (dagTagBases d14757395258967641292Stock ([0x1fff07fc031cfe7c, 0xfde31f8f0fff07fe, 0xf03ff83fe1fff83f, 0xfe1ffffffe03e3ff, 0x7fc03f0ffc0003f, 0xffffffc0001fffc0, 0xffe0000007fffc00, 0xffffffff].foldr (fun a b : Nat => a + 2^64 * b) 0) ([0x2a74264310c6e3c, 0x5161168502cb214e, 0x5015291220c94a29, 0x54129492a602a15a, 0xc7b403e0a5408425, 0x39a6b581109ce720, 0x9900840306dbd800, 0xce38c639].foldr (fun a b : Nat => a + 2^64 * b) 0) 96) 7 d14757395258967641292Data
def d14757395258967641292Check := dagCheckNode d14757395258967641292Mask d14757395258967641292Goal d14757395258967641292Chart (dagKnownCloses d14757395258967641292Goal d14757395258967641292Cuts) 61 d14757395258967641292States noMoves d14757395258967641292Links d14757395258967641292Sample d14757395258967641292Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Autos : DagMovesOK d14757395258967641292Mask d14757395258967641292Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Roots : dagCheckRoots d14757395258967641292Mask d14757395258967641292Goal d14757395258967641292Chart (dagKnownCloses d14757395258967641292Goal d14757395258967641292Cuts) d14757395258967641292Witnesses (dagRef 61 d14757395258967641292States noMoves d14757395258967641292Links 0) d14757395258967641292Stock 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block0 : treeBlock 0 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block1 : treeBlock 1 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block2 : treeBlock 2 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block3 : treeBlock 3 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block4 : treeBlock 4 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block5 : treeBlock 5 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block6 : treeBlock 6 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block7 : treeBlock 7 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block8 : treeBlock 8 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block9 : treeBlock 9 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block10 : treeBlock 10 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block11 : treeBlock 11 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block12 : treeBlock 12 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block13 : treeBlock 13 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block14 : treeBlock 14 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block15 : treeBlock 15 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block16 : treeBlock 16 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block17 : treeBlock 17 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block18 : treeBlock 18 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block19 : treeBlock 19 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block20 : treeBlock 20 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block21 : treeBlock 21 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block22 : treeBlock 22 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block23 : treeBlock 23 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block24 : treeBlock 24 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block25 : treeBlock 25 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block26 : treeBlock 26 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block27 : treeBlock 27 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block28 : treeBlock 28 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block29 : treeBlock 29 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block30 : treeBlock 30 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block31 : treeBlock 31 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block32 : treeBlock 32 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block33 : treeBlock 33 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block34 : treeBlock 34 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block35 : treeBlock 35 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block36 : treeBlock 36 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block37 : treeBlock 37 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block38 : treeBlock 38 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block39 : treeBlock 39 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block40 : treeBlock 40 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block41 : treeBlock 41 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block42 : treeBlock 42 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block43 : treeBlock 43 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block44 : treeBlock 44 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block45 : treeBlock 45 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block46 : treeBlock 46 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block47 : treeBlock 47 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block48 : treeBlock 48 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block49 : treeBlock 49 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block50 : treeBlock 50 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block51 : treeBlock 51 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block52 : treeBlock 52 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block53 : treeBlock 53 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block54 : treeBlock 54 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block55 : treeBlock 55 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block56 : treeBlock 56 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block57 : treeBlock 57 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block58 : treeBlock 58 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block59 : treeBlock 59 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Block60 : treeBlock 60 1 d14757395258967641292Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def d14757395258967641292Blocks : treeBlock 0 61 d14757395258967641292Check = true := (@treeBlock_merge 0 30 31 d14757395258967641292Check (@treeBlock_merge 0 15 15 d14757395258967641292Check (@treeBlock_merge 0 7 8 d14757395258967641292Check (@treeBlock_merge 0 3 4 d14757395258967641292Check (@treeBlock_merge 0 1 2 d14757395258967641292Check d14757395258967641292Block0 (@treeBlock_merge 1 1 1 d14757395258967641292Check d14757395258967641292Block1 d14757395258967641292Block2)) (@treeBlock_merge 3 2 2 d14757395258967641292Check (@treeBlock_merge 3 1 1 d14757395258967641292Check d14757395258967641292Block3 d14757395258967641292Block4) (@treeBlock_merge 5 1 1 d14757395258967641292Check d14757395258967641292Block5 d14757395258967641292Block6))) (@treeBlock_merge 7 4 4 d14757395258967641292Check (@treeBlock_merge 7 2 2 d14757395258967641292Check (@treeBlock_merge 7 1 1 d14757395258967641292Check d14757395258967641292Block7 d14757395258967641292Block8) (@treeBlock_merge 9 1 1 d14757395258967641292Check d14757395258967641292Block9 d14757395258967641292Block10)) (@treeBlock_merge 11 2 2 d14757395258967641292Check (@treeBlock_merge 11 1 1 d14757395258967641292Check d14757395258967641292Block11 d14757395258967641292Block12) (@treeBlock_merge 13 1 1 d14757395258967641292Check d14757395258967641292Block13 d14757395258967641292Block14)))) (@treeBlock_merge 15 7 8 d14757395258967641292Check (@treeBlock_merge 15 3 4 d14757395258967641292Check (@treeBlock_merge 15 1 2 d14757395258967641292Check d14757395258967641292Block15 (@treeBlock_merge 16 1 1 d14757395258967641292Check d14757395258967641292Block16 d14757395258967641292Block17)) (@treeBlock_merge 18 2 2 d14757395258967641292Check (@treeBlock_merge 18 1 1 d14757395258967641292Check d14757395258967641292Block18 d14757395258967641292Block19) (@treeBlock_merge 20 1 1 d14757395258967641292Check d14757395258967641292Block20 d14757395258967641292Block21))) (@treeBlock_merge 22 4 4 d14757395258967641292Check (@treeBlock_merge 22 2 2 d14757395258967641292Check (@treeBlock_merge 22 1 1 d14757395258967641292Check d14757395258967641292Block22 d14757395258967641292Block23) (@treeBlock_merge 24 1 1 d14757395258967641292Check d14757395258967641292Block24 d14757395258967641292Block25)) (@treeBlock_merge 26 2 2 d14757395258967641292Check (@treeBlock_merge 26 1 1 d14757395258967641292Check d14757395258967641292Block26 d14757395258967641292Block27) (@treeBlock_merge 28 1 1 d14757395258967641292Check d14757395258967641292Block28 d14757395258967641292Block29))))) (@treeBlock_merge 30 15 16 d14757395258967641292Check (@treeBlock_merge 30 7 8 d14757395258967641292Check (@treeBlock_merge 30 3 4 d14757395258967641292Check (@treeBlock_merge 30 1 2 d14757395258967641292Check d14757395258967641292Block30 (@treeBlock_merge 31 1 1 d14757395258967641292Check d14757395258967641292Block31 d14757395258967641292Block32)) (@treeBlock_merge 33 2 2 d14757395258967641292Check (@treeBlock_merge 33 1 1 d14757395258967641292Check d14757395258967641292Block33 d14757395258967641292Block34) (@treeBlock_merge 35 1 1 d14757395258967641292Check d14757395258967641292Block35 d14757395258967641292Block36))) (@treeBlock_merge 37 4 4 d14757395258967641292Check (@treeBlock_merge 37 2 2 d14757395258967641292Check (@treeBlock_merge 37 1 1 d14757395258967641292Check d14757395258967641292Block37 d14757395258967641292Block38) (@treeBlock_merge 39 1 1 d14757395258967641292Check d14757395258967641292Block39 d14757395258967641292Block40)) (@treeBlock_merge 41 2 2 d14757395258967641292Check (@treeBlock_merge 41 1 1 d14757395258967641292Check d14757395258967641292Block41 d14757395258967641292Block42) (@treeBlock_merge 43 1 1 d14757395258967641292Check d14757395258967641292Block43 d14757395258967641292Block44)))) (@treeBlock_merge 45 8 8 d14757395258967641292Check (@treeBlock_merge 45 4 4 d14757395258967641292Check (@treeBlock_merge 45 2 2 d14757395258967641292Check (@treeBlock_merge 45 1 1 d14757395258967641292Check d14757395258967641292Block45 d14757395258967641292Block46) (@treeBlock_merge 47 1 1 d14757395258967641292Check d14757395258967641292Block47 d14757395258967641292Block48)) (@treeBlock_merge 49 2 2 d14757395258967641292Check (@treeBlock_merge 49 1 1 d14757395258967641292Check d14757395258967641292Block49 d14757395258967641292Block50) (@treeBlock_merge 51 1 1 d14757395258967641292Check d14757395258967641292Block51 d14757395258967641292Block52))) (@treeBlock_merge 53 4 4 d14757395258967641292Check (@treeBlock_merge 53 2 2 d14757395258967641292Check (@treeBlock_merge 53 1 1 d14757395258967641292Check d14757395258967641292Block53 d14757395258967641292Block54) (@treeBlock_merge 55 1 1 d14757395258967641292Check d14757395258967641292Block55 d14757395258967641292Block56)) (@treeBlock_merge 57 2 2 d14757395258967641292Check (@treeBlock_merge 57 1 1 d14757395258967641292Check d14757395258967641292Block57 d14757395258967641292Block58) (@treeBlock_merge 59 1 1 d14757395258967641292Check d14757395258967641292Block59 d14757395258967641292Block60))))))
def d14757395258967641292Known : Known d14757395258967641292Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d14757395258967641292Bound : Lower d14757395258967641292Mask d14757395258967641292Stock d14757395258967641292Goal 8 := by
  apply lowerDag _ _ _ _ d14757395258967641292Autos _ _ _ d14757395258967641292Known _ d14757395258967641292Roots d14757395258967641292Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold d14757395258967641292Stock; decide +kernel
  · decide +kernel
  · simp only [d14757395258967641292Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def d6872316419617283935Mask : Nat := 0x5f5f5f5f5f5f5f5f
def d6872316419617283935Goal : Nat := 0x4a4848004a004000
def d6872316419617283935Stock : List Nat := [0xa0a0a0a0a0a0a0a, 0x4c4c4c4c4c4c4c4c, 0x5050505050505050, 0x5f005f005f005f00, 0x5f5f00005f5f0000, 0x5f5f5f5f00000000]
def d6872316419617283935Witnesses : List (Nat × Nat × Nat) := [(0xa0a0a0a0a0a0a0a, 25, 24), (0x4c4c4c4c4c4c4c4c, 14, 12), (0x5050505050505050, 14, 10), (0x5f005f005f005f00, 14, 6), (0x5f5f00005f5f0000, 25, 9), (0x5f5f5f5f00000000, 43, 11)]
def d6872316419617283935Fact : (Nat × List Nat × Nat × Nat) := (d6872316419617283935Mask, d6872316419617283935Stock, 8, d6872316419617283935Goal)
def d6872316419617283935Cuts : List (Nat × List Nat × Nat × Nat) := []
def d6872316419617283935Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[14, 25, 43, 51, 54, 27, 30, 46, 57, 59, 62, 14, 11, 35, 38, 41, 49, 58, 60, 0, 1, 2, 3, 4], rfl⟩
def d6872316419617283935Data : Nat → Nat × Nat := compactNode (packedAt (.leaf ([0x300129020801b701, 0xcc01310620052a04, 0xb00b740a4409c108, 0xf80c].foldr (fun a b : Nat => a + 2^64 * b) 0)) 16) (packedAt (.leaf 0x0) 1) 4 0 1
def d6872316419617283935States := dagTrace d6872316419617283935Mask d6872316419617283935Stock 7 d6872316419617283935Data
def d6872316419617283935Offsets : Nat → Nat := (packedAt (.leaf 0xeeeeeddccccbb10) 4)
def d6872316419617283935Edges : Nat → Nat := (packedAt (.leaf ([0x142a22952010803f, 0xf88c1bb0a7494463, 0x7607cc330c].foldr (fun a b : Nat => a + 2^64 * b) 0)) 12)
def d6872316419617283935Links := directLinks d6872316419617283935Offsets d6872316419617283935Edges 8
def d6872316419617283935Sample : Nat × Nat := (([0x864180e050380c0e, 0xc161b0c064221904, 0x41e0b078341b0986, 0xb118ac162b0e0783, 0x50b84c2e150ac522, 0xcc4633098cc582e1, 0x4c360b0d86433188, 0x39148e46836190d8, 0x1d0f8743b1c0e462, 0x38080e01038783e, 0x8340e0b038160e04, 0x80e150384c0e0e03, 0x9058641019008645, 0xe064341909864201, 0x6c70191886452190, 0x221b0506c121b018, 0x1e1d06c301b0906c, 0x9078181e050780c, 0x78741e0c078281e, 0xc142b048ac062b1e, 0x42b140ac442b108a, 0xe060b8142e030b87, 0xd0b8502e120b8442, 0xcc2233018cc782e1, 0x6033110cc4233090, 0x36090d80c361d0cc, 0x180d84836110d828].foldr (fun a b : Nat => a + 2^64 * b) 0), 96)
def d6872316419617283935Tags := dagTraceTags d6872316419617283935Mask 96 (dagTagBases d6872316419617283935Stock ([0xffff8007878f1f8, 0xc7ffffc703f807f0, 0xffffffffffe007ff, 0xf00007ff87870e07, 0xf807fffffc07f80f, 0x7ffffffffffff, 0xfffff801fff80ff8, 0xfffff000fff8000f, 0xfffffff000000001].foldr (fun a b : Nat => a + 2^64 * b) 0) ([0x16ca810183870d8, 0xc3dbb7c3005800b0, 0x2eaa5d54baa1a372, 0x500205a505850a05, 0xe806dd6e5404a809, 0x207366e6cd736d9, 0x8f1bc0e1f6e80fb0, 0xff77e0009b36040f, 0xe3c7c78c081c0701].foldr (fun a b : Nat => a + 2^64 * b) 0) 96) 7 d6872316419617283935Data
def d6872316419617283935Check := dagCheckNode d6872316419617283935Mask d6872316419617283935Goal d6872316419617283935Chart (dagKnownCloses d6872316419617283935Goal d6872316419617283935Cuts) 13 d6872316419617283935States noMoves d6872316419617283935Links d6872316419617283935Sample d6872316419617283935Tags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d6872316419617283935Autos : DagMovesOK d6872316419617283935Mask d6872316419617283935Goal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d6872316419617283935Roots : dagCheckRoots d6872316419617283935Mask d6872316419617283935Goal d6872316419617283935Chart (dagKnownCloses d6872316419617283935Goal d6872316419617283935Cuts) d6872316419617283935Witnesses (dagRef 13 d6872316419617283935States noMoves d6872316419617283935Links 0) d6872316419617283935Stock 7 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d6872316419617283935Block0 : treeBlock 0 1 d6872316419617283935Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d6872316419617283935Block1 : treeBlock 1 1 d6872316419617283935Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d6872316419617283935Block2 : treeBlock 2 1 d6872316419617283935Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d6872316419617283935Block3 : treeBlock 3 1 d6872316419617283935Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d6872316419617283935Block4 : treeBlock 4 1 d6872316419617283935Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d6872316419617283935Block5 : treeBlock 5 1 d6872316419617283935Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d6872316419617283935Block6 : treeBlock 6 1 d6872316419617283935Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d6872316419617283935Block7 : treeBlock 7 1 d6872316419617283935Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d6872316419617283935Block8 : treeBlock 8 1 d6872316419617283935Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d6872316419617283935Block9 : treeBlock 9 1 d6872316419617283935Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d6872316419617283935Block10 : treeBlock 10 1 d6872316419617283935Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d6872316419617283935Block11 : treeBlock 11 1 d6872316419617283935Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d6872316419617283935Block12 : treeBlock 12 1 d6872316419617283935Check = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def d6872316419617283935Blocks : treeBlock 0 13 d6872316419617283935Check = true := (@treeBlock_merge 0 6 7 d6872316419617283935Check (@treeBlock_merge 0 3 3 d6872316419617283935Check (@treeBlock_merge 0 1 2 d6872316419617283935Check d6872316419617283935Block0 (@treeBlock_merge 1 1 1 d6872316419617283935Check d6872316419617283935Block1 d6872316419617283935Block2)) (@treeBlock_merge 3 1 2 d6872316419617283935Check d6872316419617283935Block3 (@treeBlock_merge 4 1 1 d6872316419617283935Check d6872316419617283935Block4 d6872316419617283935Block5))) (@treeBlock_merge 6 3 4 d6872316419617283935Check (@treeBlock_merge 6 1 2 d6872316419617283935Check d6872316419617283935Block6 (@treeBlock_merge 7 1 1 d6872316419617283935Check d6872316419617283935Block7 d6872316419617283935Block8)) (@treeBlock_merge 9 2 2 d6872316419617283935Check (@treeBlock_merge 9 1 1 d6872316419617283935Check d6872316419617283935Block9 d6872316419617283935Block10) (@treeBlock_merge 11 1 1 d6872316419617283935Check d6872316419617283935Block11 d6872316419617283935Block12))))
def d6872316419617283935Known : Known d6872316419617283935Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def d6872316419617283935Bound : Lower d6872316419617283935Mask d6872316419617283935Stock d6872316419617283935Goal 8 := by
  apply lowerDag _ _ _ _ d6872316419617283935Autos _ _ _ d6872316419617283935Known _ d6872316419617283935Roots d6872316419617283935Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold d6872316419617283935Stock; decide +kernel
  · decide +kernel
  · simp only [d6872316419617283935Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    exact False.elim member

def rootMask : Nat := 0xffffffffffffffff
def rootGoal : Nat := 0xeae8e880ea00c000
def rootStock : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def rootWitnesses : List (Nat × Nat × Nat) := [(0xaaaaaaaaaaaaaaaa, 25, 24), (0xcccccccccccccccc, 14, 12), (0xf0f0f0f0f0f0f0f0, 14, 10), (0xff00ff00ff00ff00, 14, 6), (0xffff0000ffff0000, 25, 9), (0xffffffff00000000, 39, 7)]
def rootFact : (Nat × List Nat × Nat × Nat) := (rootMask, rootStock, 11, rootGoal)
def rootCuts : List (Nat × List Nat × Nat × Nat) := [d71777214277877760Fact, d17361641481138401520Fact, d187647121205930Fact, d14757395258967641292Fact, d6872316419617283935Fact]
def rootChart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[14, 25, 39, 43, 45, 51, 53, 54, 15, 27, 29, 30, 11, 13, 23, 35, 37, 38, 41, 49, 58, 60, 0, 1], rfl⟩
def rootData : Nat → Nat × Nat := compactNode (packedAt (.branch (.branch (.branch (.branch (.leaf ([0x200880041002b701, 0x2b3c11f00474012, 0x1080046610f8063a, 0x480062c090a03450, 0x9103].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xf008800e00020f01, 0xc5811fc06ba023, 0x4be021600f220690, 0x1e405141c210da60, 0x5801].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x9f8044e834c23, 0x91015600685021, 0x111004c2114c0258, 0x5301560084c01910, 0x8b87].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x84be01a420a7404, 0x81110058c16570a1, 0x9d0418e1ef80366, 0xd3008e80321127c0, 0x7c0a].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0x8029d010c406fe02, 0x92c2412114c065, 0x1a440888027e0b80, 0x2005fc207f0f580, 0x3101].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x5923e00d8c042001, 0x1c8004880316258, 0x63e019f004740190, 0xac0bdf0047401911, 0x7c00].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0xa01da0085002630d, 0x1110062a258004b, 0x59d006422c741558, 0xac004e8024401103, 0x5181].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xc0130405a4104507, 0x9d399f018d30b7, 0x1880058202a3e858, 0x910059a0b2101618, 0x6783].foldr (fun a b : Nat => a + 2^64 * b) 0))))) (.branch (.branch (.branch (.leaf ([0xb0c469810b007, 0x91056420674021, 0xd110059e30f8023a, 0x820041e3af81b3a0, 0x3f00].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xc034e0096802ea03, 0x811d0058c2c8b157, 0x33e0159804c00150, 0x3a4058e3d4c079d0, 0x8510].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0xba9d304560202801, 0x81910084c0208015, 0x40241e420a74048a, 0x1d00488144b09138, 0x9081].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x181ac004e80244d0, 0xac019f004cd015, 0x109c059fb2f8087c, 0xae8084c024403198, 0x7c01].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0xf8b48414e8092001, 0xc8808880262177, 0x9d076980ab00426, 0x1300646414c02580, 0x5811].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xb01c500a1002eb31, 0x1c4881a400b20018, 0xb0eea98754c017c, 0x928081c022002078, 0x5d01].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x7843e019f002b004, 0x63e00da40444016, 0x133405461cb0013a, 0xbe04df002b0117c0, 0x19bf].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xc85928084c02f808, 0x3e3d9f002b0f47].foldr (fun a b : Nat => a + 2^64 * b) 0)))))) 17) (packedAt (.leaf 0x0) 1) 8 0 1
def rootStates := dagTrace rootMask rootStock 10 rootData
def rootOffsets : Nat → Nat := (packedAt (.branch (.branch (.branch (.branch (.leaf ([0x86c36190a8380200, 0x482412074381b0d, 0x1289].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xbe5f2f9773b9dada, 0xdf6fb7dbedf4fa7c, 0x803e].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x9e4f2793b1c0da6a, 0x50280401f0f87c3c, 0x40a0].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x586c361b0d82c160, 0x2d56ab2592c964b2, 0xb8dc].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0x93c9e4f2793c9e4f, 0xca6532994ca05027, 0x2b94].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xc62211088442210b, 0x24f208fc7e3f198c, 0x94ca].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0xa813e9f4fa7d349a, 0x970af57aa54aa552, 0x602f].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xeab55aad569f4fa7, 0x791c6e370b73b6d7, 0xe6f2].foldr (fun a b : Nat => a + 2^64 * b) 0))))) (.branch (.branch (.branch (.leaf ([0xac562b130984c25, 0x474371b8c8623016, 0x248f].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x40a05028140a0100, 0xa150a8542a150884, 0x85c2].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0xa5d2488432110681, 0xd2e974ba5d2e974b, 0x4d25].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x6231185c2602ef72, 0xf3f9fcfe471b8cc4, 0xd3e9].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0x97cb2592c160b057, 0x8cc6630984c2612f, 0x3499].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x4e673389bcde5f2f, 0x2af57a450a853b9d, 0xb058].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0xb2592c46130980c0, 0x5a2d168b399ac964, 0x6b35].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xf6ba7d3e9f4f9fcd, 0x1e4ee].foldr (fun a b : Nat => a + 2^64 * b) 0)))))) 9)
def rootEdges : Nat → Nat := (packedAt (.branch (.branch (.branch (.branch (.branch (.leaf ([0xb100e83c0410003f, 0x3a68111fc6682276, 0x1a9adfd161d0a3e6, 0x81083d9f1b2cfba6, 0x919].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x750cb1d24a7122b4, 0xa64dcea69f120dd9, 0x44f3a6659930c09c, 0xd13e2858d40200c0, 0x627e].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0xc2a25a714050984c, 0x4ea41d1353a8e744, 0x3968996812a8084e, 0x3018d7096ba445b1, 0x683a].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x258369d0ecc62e44, 0x7c6a335bc88dcb0d, 0xc65b6f4960e074d5, 0x1e18c6088e2b0d77, 0x723a].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0xc3f941f8e8e86862, 0x9199bfcb5fc7eb02, 0xf111d084c4814c3d, 0x1253081fc46b01f3, 0x2780].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xb2208882e2995b2e, 0xa64e469390a72558, 0x5d83cb41a2408b8, 0xcf9593c978621bc1, 0xc42b].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x17c029d1c5f0dcb0, 0x7c3ab49d0880c207, 0xa2398c1c88bf0976, 0xb7911b960f0b06d3, 0x7a66].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x12b75083cdf3e0f8, 0x90d998b50e96462b, 0x2588c5e8416890ec, 0x76426d8ab6a55ee2, 0xf113].foldr (fun a b : Nat => a + 2^64 * b) 0))))) (.branch (.branch (.branch (.leaf ([0x1a607c88362c190a, 0x2b098803a281d201, 0x80ac8450e81a620c, 0xa33c5ce806440e4, 0x187c].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xc3a1b09620401e08, 0x9053c5191fb5af8a, 0xac491040415320a8, 0x57be259a49a85382, 0x9762].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x34f312499888ae08, 0x3a189596040ceb06, 0x2190996410cf215e, 0x32245a8e8c4615f2, 0x210].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xe5d56185d089ba26, 0x1066c55aa13bef8d, 0xbb1138df1c4c175, 0x67456b523be74a23, 0x1b10].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0xb5814a28884060fc, 0x481f130f298630a3, 0xf11880dc60655036, 0x1ca78904076b0384, 0x3c58].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x87c63b3718894c90, 0x6960110c4622820c, 0x68a8219e1396f8c6, 0x53a4334e98220320, 0xcea6].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x563572c251171a8a, 0x7fdbbe2c1d73ac79, 0x15245a8e173f0a60, 0x850820601734cab9, 0x3518].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x57c6c1d2e4c6a457, 0xf].foldr (fun a b : Nat => a + 2^64 * b) 0)))))) (.branch (.branch (.branch (.branch (.leaf ([0x9678930c6ce82c44, 0x67839d00c8838f81, 0xa02be010e810f806, 0x5a2828400a74043, 0x1058].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x5221789618401a08, 0x9031bf6a9f09649a, 0x2c388038114d20a7, 0x54be2a0e94c44301, 0xa996].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x6222a899a642cb15, 0x102cc855e2ab0745, 0x4308a17e42bc7456, 0x326018ee8c5682f2, 0x3024].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x3101e83c6411aef8, 0x226d8ce7c63b4277, 0x9f0b4aacabc045dc, 0x66425a5fbcaf8e46, 0x1a10].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0xe0415ac0a9225244, 0x9019484c4e85e622, 0x81a9108410609030, 0x1cd30da445efe385, 0x3726].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x963e2b1b28e94862, 0x76648595fb9ef8c, 0xa5298af8942620bd, 0xb342709f17ebac03, 0xc190].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x66dbc2c1c0e8f6f8, 0x3184111c560faf87, 0x784821f5f0e47448, 0x9a09630430420800, 0x4924].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xc226a9d3c894f644, 0x67f3ac358e96e637, 0xfbe9d3d5f1cadbcf, 0x200cc7041aeb0b84, 0x7e22].foldr (fun a b : Nat => a + 2^64 * b) 0))))) (.branch (.branch (.branch (.leaf ([0xc188308014e80874, 0x220ac243caa34440, 0x1841105ce8206307, 0x9282478103074113, 0x2625].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x28a48432c6113cc5, 0x625b48ad6416716b, 0x25a4526589692098, 0x5145abdf126d28a2, 0xaa91].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.branch (.leaf ([0x951bb9d1b0888c33, 0x7c39b3d7586f8b07, 0x837a8db4e806447e, 0x21d1c9f0bccf705, 0x6e58].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0xe31a895ddc887e33, 0x4fbc1d39d61a274a, 0x2580cde441a4b0af, 0xf6b37ad87d2c1d32, 0xef67].foldr (fun a b : Nat => a + 2^64 * b) 0)))) (.branch (.branch (.leaf ([0x158211f924c28c44, 0x42a18814a989f175, 0x623ac10d148ab044, 0x25c893560944448a, 0x4ea6].foldr (fun a b : Nat => a + 2^64 * b) 0)) (.leaf ([0x24961112a5b1509c, 0x10674b72d61549ea, 0x1e89d1b088743316, 0x6533da187acb0d35, 0xd87c].foldr (fun a b : Nat => a + 2^64 * b) 0))) (.leaf ([0x45d44ac20cfc9455, 0x914345a15fd14f88, 0x443c521e41174c88, 0x483aa3d611c790b0, 0x937c].foldr (fun a b : Nat => a + 2^64 * b) 0)))))) 17)
def rootLinks := directLinks rootOffsets rootEdges 9
def rootSample : Nat × Nat := (([0x83c180e050380c0e, 0x412190683c160f03, 0x61b0586c30190886, 0xd0a8741a1d0d06c2, 0xe078341e0b078381, 0x9c46270389c2e1f0, 0x462b058ac4c27128, 0x2d068b4542b148ac, 0x130b8582d148b44a, 0x8cc2633160b8542e, 0x42a35190cc623311, 0xc361a0d46235128d, 0x71a0d86436130d82, 0xc0e46239148e42e3, 0xf8743e1e0f4743b1, 0xe0e02038040e1e0, 0xe06838160e04038, 0x13038380e0d0382c, 0x83c060f16038540e, 0xc140f0483c0c0f02, 0x19008642e0f0603, 0x9080641a19058641, 0xe06434190a864261, 0x6c70191886452190, 0x221b0506c121b018, 0x1b0c06c2e1b0906c, 0x6074121d0287474].foldr (fun a b : Nat => a + 2^64 * b) 0), 96)
def rootTags := dagTraceTags rootMask 96 (dagTagBases rootStock ([0xfc3fc7ffc7ff8, 0x87ff8e3ffffffffc, 0x1fe001fffff47c3f, 0xfff87fc3f87ff03f, 0xff87ffffe00001ff, 0xffffffffffff8003, 0x3ffffc0007ffc0, 0xfff80000fffffe00, 0x3fffff].foldr (fun a b : Nat => a + 2^64 * b) 0) ([0xd01c1dc3bbc36f8, 0x85dd8e1b656cdb2c, 0x16a14955b5545c2d, 0xd9a86ec2d86ef02d, 0x6e835b76a402919a, 0xd8d71ce36e3e8003, 0x703f77740007ed80, 0xf77000001f1be100, 0x101c0003803fbbbb].foldr (fun a b : Nat => a + 2^64 * b) 0) 96) 10 rootData
def rootCheck := dagCheckNode rootMask rootGoal rootChart (dagKnownCloses rootGoal rootCuts) 247 rootStates noMoves rootLinks rootSample rootTags
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootAutos : DagMovesOK rootMask rootGoal 64 noMoves := dagMovesOfCheck (by decide +kernel)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootRoots : dagCheckRoots rootMask rootGoal rootChart (dagKnownCloses rootGoal rootCuts) rootWitnesses (dagRef 247 rootStates noMoves rootLinks 0) rootStock 10 = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock0 : treeBlock 0 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock1 : treeBlock 1 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock2 : treeBlock 2 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock3 : treeBlock 3 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock4 : treeBlock 4 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock5 : treeBlock 5 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock6 : treeBlock 6 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock7 : treeBlock 7 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock8 : treeBlock 8 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock9 : treeBlock 9 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock10 : treeBlock 10 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock11 : treeBlock 11 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock12 : treeBlock 12 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock13 : treeBlock 13 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock14 : treeBlock 14 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock15 : treeBlock 15 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock16 : treeBlock 16 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock17 : treeBlock 17 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock18 : treeBlock 18 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock19 : treeBlock 19 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock20 : treeBlock 20 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock21 : treeBlock 21 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock22 : treeBlock 22 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock23 : treeBlock 23 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock24 : treeBlock 24 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock25 : treeBlock 25 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock26 : treeBlock 26 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock27 : treeBlock 27 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock28 : treeBlock 28 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock29 : treeBlock 29 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock30 : treeBlock 30 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock31 : treeBlock 31 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock32 : treeBlock 32 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock33 : treeBlock 33 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock34 : treeBlock 34 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock35 : treeBlock 35 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock36 : treeBlock 36 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock37 : treeBlock 37 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock38 : treeBlock 38 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock39 : treeBlock 39 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock40 : treeBlock 40 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock41 : treeBlock 41 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock42 : treeBlock 42 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock43 : treeBlock 43 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock44 : treeBlock 44 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock45 : treeBlock 45 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock46 : treeBlock 46 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock47 : treeBlock 47 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock48 : treeBlock 48 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock49 : treeBlock 49 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock50 : treeBlock 50 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock51 : treeBlock 51 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock52 : treeBlock 52 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock53 : treeBlock 53 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock54 : treeBlock 54 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock55 : treeBlock 55 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock56 : treeBlock 56 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock57 : treeBlock 57 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock58 : treeBlock 58 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock59 : treeBlock 59 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock60 : treeBlock 60 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock61 : treeBlock 61 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock62 : treeBlock 62 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock63 : treeBlock 63 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock64 : treeBlock 64 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock65 : treeBlock 65 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock66 : treeBlock 66 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock67 : treeBlock 67 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock68 : treeBlock 68 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock69 : treeBlock 69 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock70 : treeBlock 70 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock71 : treeBlock 71 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock72 : treeBlock 72 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock73 : treeBlock 73 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock74 : treeBlock 74 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock75 : treeBlock 75 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock76 : treeBlock 76 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock77 : treeBlock 77 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock78 : treeBlock 78 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock79 : treeBlock 79 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock80 : treeBlock 80 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock81 : treeBlock 81 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock82 : treeBlock 82 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock83 : treeBlock 83 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock84 : treeBlock 84 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock85 : treeBlock 85 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock86 : treeBlock 86 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock87 : treeBlock 87 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock88 : treeBlock 88 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock89 : treeBlock 89 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock90 : treeBlock 90 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock91 : treeBlock 91 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock92 : treeBlock 92 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock93 : treeBlock 93 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock94 : treeBlock 94 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock95 : treeBlock 95 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock96 : treeBlock 96 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock97 : treeBlock 97 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock98 : treeBlock 98 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock99 : treeBlock 99 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock100 : treeBlock 100 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock101 : treeBlock 101 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock102 : treeBlock 102 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock103 : treeBlock 103 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock104 : treeBlock 104 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock105 : treeBlock 105 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock106 : treeBlock 106 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock107 : treeBlock 107 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock108 : treeBlock 108 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock109 : treeBlock 109 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock110 : treeBlock 110 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock111 : treeBlock 111 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock112 : treeBlock 112 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock113 : treeBlock 113 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock114 : treeBlock 114 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock115 : treeBlock 115 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock116 : treeBlock 116 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock117 : treeBlock 117 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock118 : treeBlock 118 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock119 : treeBlock 119 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock120 : treeBlock 120 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock121 : treeBlock 121 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock122 : treeBlock 122 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock123 : treeBlock 123 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock124 : treeBlock 124 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock125 : treeBlock 125 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock126 : treeBlock 126 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock127 : treeBlock 127 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock128 : treeBlock 128 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock129 : treeBlock 129 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock130 : treeBlock 130 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock131 : treeBlock 131 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock132 : treeBlock 132 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock133 : treeBlock 133 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock134 : treeBlock 134 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock135 : treeBlock 135 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock136 : treeBlock 136 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock137 : treeBlock 137 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock138 : treeBlock 138 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock139 : treeBlock 139 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock140 : treeBlock 140 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock141 : treeBlock 141 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock142 : treeBlock 142 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock143 : treeBlock 143 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock144 : treeBlock 144 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock145 : treeBlock 145 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock146 : treeBlock 146 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock147 : treeBlock 147 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock148 : treeBlock 148 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock149 : treeBlock 149 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock150 : treeBlock 150 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock151 : treeBlock 151 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock152 : treeBlock 152 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock153 : treeBlock 153 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock154 : treeBlock 154 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock155 : treeBlock 155 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock156 : treeBlock 156 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock157 : treeBlock 157 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock158 : treeBlock 158 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock159 : treeBlock 159 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock160 : treeBlock 160 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock161 : treeBlock 161 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock162 : treeBlock 162 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock163 : treeBlock 163 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock164 : treeBlock 164 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock165 : treeBlock 165 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock166 : treeBlock 166 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock167 : treeBlock 167 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock168 : treeBlock 168 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock169 : treeBlock 169 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock170 : treeBlock 170 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock171 : treeBlock 171 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock172 : treeBlock 172 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock173 : treeBlock 173 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock174 : treeBlock 174 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock175 : treeBlock 175 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock176 : treeBlock 176 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock177 : treeBlock 177 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock178 : treeBlock 178 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock179 : treeBlock 179 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock180 : treeBlock 180 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock181 : treeBlock 181 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock182 : treeBlock 182 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock183 : treeBlock 183 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock184 : treeBlock 184 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock185 : treeBlock 185 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock186 : treeBlock 186 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock187 : treeBlock 187 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock188 : treeBlock 188 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock189 : treeBlock 189 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock190 : treeBlock 190 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock191 : treeBlock 191 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock192 : treeBlock 192 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock193 : treeBlock 193 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock194 : treeBlock 194 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock195 : treeBlock 195 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock196 : treeBlock 196 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock197 : treeBlock 197 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock198 : treeBlock 198 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock199 : treeBlock 199 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock200 : treeBlock 200 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock201 : treeBlock 201 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock202 : treeBlock 202 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock203 : treeBlock 203 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock204 : treeBlock 204 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock205 : treeBlock 205 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock206 : treeBlock 206 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock207 : treeBlock 207 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock208 : treeBlock 208 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock209 : treeBlock 209 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock210 : treeBlock 210 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock211 : treeBlock 211 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock212 : treeBlock 212 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock213 : treeBlock 213 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock214 : treeBlock 214 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock215 : treeBlock 215 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock216 : treeBlock 216 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock217 : treeBlock 217 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock218 : treeBlock 218 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock219 : treeBlock 219 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock220 : treeBlock 220 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock221 : treeBlock 221 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock222 : treeBlock 222 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock223 : treeBlock 223 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock224 : treeBlock 224 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock225 : treeBlock 225 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock226 : treeBlock 226 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock227 : treeBlock 227 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock228 : treeBlock 228 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock229 : treeBlock 229 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock230 : treeBlock 230 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock231 : treeBlock 231 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock232 : treeBlock 232 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock233 : treeBlock 233 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock234 : treeBlock 234 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock235 : treeBlock 235 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock236 : treeBlock 236 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock237 : treeBlock 237 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock238 : treeBlock 238 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock239 : treeBlock 239 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock240 : treeBlock 240 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock241 : treeBlock 241 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock242 : treeBlock 242 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock243 : treeBlock 243 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock244 : treeBlock 244 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock245 : treeBlock 245 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBlock246 : treeBlock 246 1 rootCheck = true := by
  apply treeBlock_of_each
  intro i lo hi
  interval_cases i <;> decide +kernel
def rootBlocks : treeBlock 0 247 rootCheck = true := (@treeBlock_merge 0 123 124 rootCheck (@treeBlock_merge 0 61 62 rootCheck (@treeBlock_merge 0 30 31 rootCheck (@treeBlock_merge 0 15 15 rootCheck (@treeBlock_merge 0 7 8 rootCheck (@treeBlock_merge 0 3 4 rootCheck (@treeBlock_merge 0 1 2 rootCheck rootBlock0 (@treeBlock_merge 1 1 1 rootCheck rootBlock1 rootBlock2)) (@treeBlock_merge 3 2 2 rootCheck (@treeBlock_merge 3 1 1 rootCheck rootBlock3 rootBlock4) (@treeBlock_merge 5 1 1 rootCheck rootBlock5 rootBlock6))) (@treeBlock_merge 7 4 4 rootCheck (@treeBlock_merge 7 2 2 rootCheck (@treeBlock_merge 7 1 1 rootCheck rootBlock7 rootBlock8) (@treeBlock_merge 9 1 1 rootCheck rootBlock9 rootBlock10)) (@treeBlock_merge 11 2 2 rootCheck (@treeBlock_merge 11 1 1 rootCheck rootBlock11 rootBlock12) (@treeBlock_merge 13 1 1 rootCheck rootBlock13 rootBlock14)))) (@treeBlock_merge 15 7 8 rootCheck (@treeBlock_merge 15 3 4 rootCheck (@treeBlock_merge 15 1 2 rootCheck rootBlock15 (@treeBlock_merge 16 1 1 rootCheck rootBlock16 rootBlock17)) (@treeBlock_merge 18 2 2 rootCheck (@treeBlock_merge 18 1 1 rootCheck rootBlock18 rootBlock19) (@treeBlock_merge 20 1 1 rootCheck rootBlock20 rootBlock21))) (@treeBlock_merge 22 4 4 rootCheck (@treeBlock_merge 22 2 2 rootCheck (@treeBlock_merge 22 1 1 rootCheck rootBlock22 rootBlock23) (@treeBlock_merge 24 1 1 rootCheck rootBlock24 rootBlock25)) (@treeBlock_merge 26 2 2 rootCheck (@treeBlock_merge 26 1 1 rootCheck rootBlock26 rootBlock27) (@treeBlock_merge 28 1 1 rootCheck rootBlock28 rootBlock29))))) (@treeBlock_merge 30 15 16 rootCheck (@treeBlock_merge 30 7 8 rootCheck (@treeBlock_merge 30 3 4 rootCheck (@treeBlock_merge 30 1 2 rootCheck rootBlock30 (@treeBlock_merge 31 1 1 rootCheck rootBlock31 rootBlock32)) (@treeBlock_merge 33 2 2 rootCheck (@treeBlock_merge 33 1 1 rootCheck rootBlock33 rootBlock34) (@treeBlock_merge 35 1 1 rootCheck rootBlock35 rootBlock36))) (@treeBlock_merge 37 4 4 rootCheck (@treeBlock_merge 37 2 2 rootCheck (@treeBlock_merge 37 1 1 rootCheck rootBlock37 rootBlock38) (@treeBlock_merge 39 1 1 rootCheck rootBlock39 rootBlock40)) (@treeBlock_merge 41 2 2 rootCheck (@treeBlock_merge 41 1 1 rootCheck rootBlock41 rootBlock42) (@treeBlock_merge 43 1 1 rootCheck rootBlock43 rootBlock44)))) (@treeBlock_merge 45 8 8 rootCheck (@treeBlock_merge 45 4 4 rootCheck (@treeBlock_merge 45 2 2 rootCheck (@treeBlock_merge 45 1 1 rootCheck rootBlock45 rootBlock46) (@treeBlock_merge 47 1 1 rootCheck rootBlock47 rootBlock48)) (@treeBlock_merge 49 2 2 rootCheck (@treeBlock_merge 49 1 1 rootCheck rootBlock49 rootBlock50) (@treeBlock_merge 51 1 1 rootCheck rootBlock51 rootBlock52))) (@treeBlock_merge 53 4 4 rootCheck (@treeBlock_merge 53 2 2 rootCheck (@treeBlock_merge 53 1 1 rootCheck rootBlock53 rootBlock54) (@treeBlock_merge 55 1 1 rootCheck rootBlock55 rootBlock56)) (@treeBlock_merge 57 2 2 rootCheck (@treeBlock_merge 57 1 1 rootCheck rootBlock57 rootBlock58) (@treeBlock_merge 59 1 1 rootCheck rootBlock59 rootBlock60)))))) (@treeBlock_merge 61 31 31 rootCheck (@treeBlock_merge 61 15 16 rootCheck (@treeBlock_merge 61 7 8 rootCheck (@treeBlock_merge 61 3 4 rootCheck (@treeBlock_merge 61 1 2 rootCheck rootBlock61 (@treeBlock_merge 62 1 1 rootCheck rootBlock62 rootBlock63)) (@treeBlock_merge 64 2 2 rootCheck (@treeBlock_merge 64 1 1 rootCheck rootBlock64 rootBlock65) (@treeBlock_merge 66 1 1 rootCheck rootBlock66 rootBlock67))) (@treeBlock_merge 68 4 4 rootCheck (@treeBlock_merge 68 2 2 rootCheck (@treeBlock_merge 68 1 1 rootCheck rootBlock68 rootBlock69) (@treeBlock_merge 70 1 1 rootCheck rootBlock70 rootBlock71)) (@treeBlock_merge 72 2 2 rootCheck (@treeBlock_merge 72 1 1 rootCheck rootBlock72 rootBlock73) (@treeBlock_merge 74 1 1 rootCheck rootBlock74 rootBlock75)))) (@treeBlock_merge 76 8 8 rootCheck (@treeBlock_merge 76 4 4 rootCheck (@treeBlock_merge 76 2 2 rootCheck (@treeBlock_merge 76 1 1 rootCheck rootBlock76 rootBlock77) (@treeBlock_merge 78 1 1 rootCheck rootBlock78 rootBlock79)) (@treeBlock_merge 80 2 2 rootCheck (@treeBlock_merge 80 1 1 rootCheck rootBlock80 rootBlock81) (@treeBlock_merge 82 1 1 rootCheck rootBlock82 rootBlock83))) (@treeBlock_merge 84 4 4 rootCheck (@treeBlock_merge 84 2 2 rootCheck (@treeBlock_merge 84 1 1 rootCheck rootBlock84 rootBlock85) (@treeBlock_merge 86 1 1 rootCheck rootBlock86 rootBlock87)) (@treeBlock_merge 88 2 2 rootCheck (@treeBlock_merge 88 1 1 rootCheck rootBlock88 rootBlock89) (@treeBlock_merge 90 1 1 rootCheck rootBlock90 rootBlock91))))) (@treeBlock_merge 92 15 16 rootCheck (@treeBlock_merge 92 7 8 rootCheck (@treeBlock_merge 92 3 4 rootCheck (@treeBlock_merge 92 1 2 rootCheck rootBlock92 (@treeBlock_merge 93 1 1 rootCheck rootBlock93 rootBlock94)) (@treeBlock_merge 95 2 2 rootCheck (@treeBlock_merge 95 1 1 rootCheck rootBlock95 rootBlock96) (@treeBlock_merge 97 1 1 rootCheck rootBlock97 rootBlock98))) (@treeBlock_merge 99 4 4 rootCheck (@treeBlock_merge 99 2 2 rootCheck (@treeBlock_merge 99 1 1 rootCheck rootBlock99 rootBlock100) (@treeBlock_merge 101 1 1 rootCheck rootBlock101 rootBlock102)) (@treeBlock_merge 103 2 2 rootCheck (@treeBlock_merge 103 1 1 rootCheck rootBlock103 rootBlock104) (@treeBlock_merge 105 1 1 rootCheck rootBlock105 rootBlock106)))) (@treeBlock_merge 107 8 8 rootCheck (@treeBlock_merge 107 4 4 rootCheck (@treeBlock_merge 107 2 2 rootCheck (@treeBlock_merge 107 1 1 rootCheck rootBlock107 rootBlock108) (@treeBlock_merge 109 1 1 rootCheck rootBlock109 rootBlock110)) (@treeBlock_merge 111 2 2 rootCheck (@treeBlock_merge 111 1 1 rootCheck rootBlock111 rootBlock112) (@treeBlock_merge 113 1 1 rootCheck rootBlock113 rootBlock114))) (@treeBlock_merge 115 4 4 rootCheck (@treeBlock_merge 115 2 2 rootCheck (@treeBlock_merge 115 1 1 rootCheck rootBlock115 rootBlock116) (@treeBlock_merge 117 1 1 rootCheck rootBlock117 rootBlock118)) (@treeBlock_merge 119 2 2 rootCheck (@treeBlock_merge 119 1 1 rootCheck rootBlock119 rootBlock120) (@treeBlock_merge 121 1 1 rootCheck rootBlock121 rootBlock122))))))) (@treeBlock_merge 123 62 62 rootCheck (@treeBlock_merge 123 31 31 rootCheck (@treeBlock_merge 123 15 16 rootCheck (@treeBlock_merge 123 7 8 rootCheck (@treeBlock_merge 123 3 4 rootCheck (@treeBlock_merge 123 1 2 rootCheck rootBlock123 (@treeBlock_merge 124 1 1 rootCheck rootBlock124 rootBlock125)) (@treeBlock_merge 126 2 2 rootCheck (@treeBlock_merge 126 1 1 rootCheck rootBlock126 rootBlock127) (@treeBlock_merge 128 1 1 rootCheck rootBlock128 rootBlock129))) (@treeBlock_merge 130 4 4 rootCheck (@treeBlock_merge 130 2 2 rootCheck (@treeBlock_merge 130 1 1 rootCheck rootBlock130 rootBlock131) (@treeBlock_merge 132 1 1 rootCheck rootBlock132 rootBlock133)) (@treeBlock_merge 134 2 2 rootCheck (@treeBlock_merge 134 1 1 rootCheck rootBlock134 rootBlock135) (@treeBlock_merge 136 1 1 rootCheck rootBlock136 rootBlock137)))) (@treeBlock_merge 138 8 8 rootCheck (@treeBlock_merge 138 4 4 rootCheck (@treeBlock_merge 138 2 2 rootCheck (@treeBlock_merge 138 1 1 rootCheck rootBlock138 rootBlock139) (@treeBlock_merge 140 1 1 rootCheck rootBlock140 rootBlock141)) (@treeBlock_merge 142 2 2 rootCheck (@treeBlock_merge 142 1 1 rootCheck rootBlock142 rootBlock143) (@treeBlock_merge 144 1 1 rootCheck rootBlock144 rootBlock145))) (@treeBlock_merge 146 4 4 rootCheck (@treeBlock_merge 146 2 2 rootCheck (@treeBlock_merge 146 1 1 rootCheck rootBlock146 rootBlock147) (@treeBlock_merge 148 1 1 rootCheck rootBlock148 rootBlock149)) (@treeBlock_merge 150 2 2 rootCheck (@treeBlock_merge 150 1 1 rootCheck rootBlock150 rootBlock151) (@treeBlock_merge 152 1 1 rootCheck rootBlock152 rootBlock153))))) (@treeBlock_merge 154 15 16 rootCheck (@treeBlock_merge 154 7 8 rootCheck (@treeBlock_merge 154 3 4 rootCheck (@treeBlock_merge 154 1 2 rootCheck rootBlock154 (@treeBlock_merge 155 1 1 rootCheck rootBlock155 rootBlock156)) (@treeBlock_merge 157 2 2 rootCheck (@treeBlock_merge 157 1 1 rootCheck rootBlock157 rootBlock158) (@treeBlock_merge 159 1 1 rootCheck rootBlock159 rootBlock160))) (@treeBlock_merge 161 4 4 rootCheck (@treeBlock_merge 161 2 2 rootCheck (@treeBlock_merge 161 1 1 rootCheck rootBlock161 rootBlock162) (@treeBlock_merge 163 1 1 rootCheck rootBlock163 rootBlock164)) (@treeBlock_merge 165 2 2 rootCheck (@treeBlock_merge 165 1 1 rootCheck rootBlock165 rootBlock166) (@treeBlock_merge 167 1 1 rootCheck rootBlock167 rootBlock168)))) (@treeBlock_merge 169 8 8 rootCheck (@treeBlock_merge 169 4 4 rootCheck (@treeBlock_merge 169 2 2 rootCheck (@treeBlock_merge 169 1 1 rootCheck rootBlock169 rootBlock170) (@treeBlock_merge 171 1 1 rootCheck rootBlock171 rootBlock172)) (@treeBlock_merge 173 2 2 rootCheck (@treeBlock_merge 173 1 1 rootCheck rootBlock173 rootBlock174) (@treeBlock_merge 175 1 1 rootCheck rootBlock175 rootBlock176))) (@treeBlock_merge 177 4 4 rootCheck (@treeBlock_merge 177 2 2 rootCheck (@treeBlock_merge 177 1 1 rootCheck rootBlock177 rootBlock178) (@treeBlock_merge 179 1 1 rootCheck rootBlock179 rootBlock180)) (@treeBlock_merge 181 2 2 rootCheck (@treeBlock_merge 181 1 1 rootCheck rootBlock181 rootBlock182) (@treeBlock_merge 183 1 1 rootCheck rootBlock183 rootBlock184)))))) (@treeBlock_merge 185 31 31 rootCheck (@treeBlock_merge 185 15 16 rootCheck (@treeBlock_merge 185 7 8 rootCheck (@treeBlock_merge 185 3 4 rootCheck (@treeBlock_merge 185 1 2 rootCheck rootBlock185 (@treeBlock_merge 186 1 1 rootCheck rootBlock186 rootBlock187)) (@treeBlock_merge 188 2 2 rootCheck (@treeBlock_merge 188 1 1 rootCheck rootBlock188 rootBlock189) (@treeBlock_merge 190 1 1 rootCheck rootBlock190 rootBlock191))) (@treeBlock_merge 192 4 4 rootCheck (@treeBlock_merge 192 2 2 rootCheck (@treeBlock_merge 192 1 1 rootCheck rootBlock192 rootBlock193) (@treeBlock_merge 194 1 1 rootCheck rootBlock194 rootBlock195)) (@treeBlock_merge 196 2 2 rootCheck (@treeBlock_merge 196 1 1 rootCheck rootBlock196 rootBlock197) (@treeBlock_merge 198 1 1 rootCheck rootBlock198 rootBlock199)))) (@treeBlock_merge 200 8 8 rootCheck (@treeBlock_merge 200 4 4 rootCheck (@treeBlock_merge 200 2 2 rootCheck (@treeBlock_merge 200 1 1 rootCheck rootBlock200 rootBlock201) (@treeBlock_merge 202 1 1 rootCheck rootBlock202 rootBlock203)) (@treeBlock_merge 204 2 2 rootCheck (@treeBlock_merge 204 1 1 rootCheck rootBlock204 rootBlock205) (@treeBlock_merge 206 1 1 rootCheck rootBlock206 rootBlock207))) (@treeBlock_merge 208 4 4 rootCheck (@treeBlock_merge 208 2 2 rootCheck (@treeBlock_merge 208 1 1 rootCheck rootBlock208 rootBlock209) (@treeBlock_merge 210 1 1 rootCheck rootBlock210 rootBlock211)) (@treeBlock_merge 212 2 2 rootCheck (@treeBlock_merge 212 1 1 rootCheck rootBlock212 rootBlock213) (@treeBlock_merge 214 1 1 rootCheck rootBlock214 rootBlock215))))) (@treeBlock_merge 216 15 16 rootCheck (@treeBlock_merge 216 7 8 rootCheck (@treeBlock_merge 216 3 4 rootCheck (@treeBlock_merge 216 1 2 rootCheck rootBlock216 (@treeBlock_merge 217 1 1 rootCheck rootBlock217 rootBlock218)) (@treeBlock_merge 219 2 2 rootCheck (@treeBlock_merge 219 1 1 rootCheck rootBlock219 rootBlock220) (@treeBlock_merge 221 1 1 rootCheck rootBlock221 rootBlock222))) (@treeBlock_merge 223 4 4 rootCheck (@treeBlock_merge 223 2 2 rootCheck (@treeBlock_merge 223 1 1 rootCheck rootBlock223 rootBlock224) (@treeBlock_merge 225 1 1 rootCheck rootBlock225 rootBlock226)) (@treeBlock_merge 227 2 2 rootCheck (@treeBlock_merge 227 1 1 rootCheck rootBlock227 rootBlock228) (@treeBlock_merge 229 1 1 rootCheck rootBlock229 rootBlock230)))) (@treeBlock_merge 231 8 8 rootCheck (@treeBlock_merge 231 4 4 rootCheck (@treeBlock_merge 231 2 2 rootCheck (@treeBlock_merge 231 1 1 rootCheck rootBlock231 rootBlock232) (@treeBlock_merge 233 1 1 rootCheck rootBlock233 rootBlock234)) (@treeBlock_merge 235 2 2 rootCheck (@treeBlock_merge 235 1 1 rootCheck rootBlock235 rootBlock236) (@treeBlock_merge 237 1 1 rootCheck rootBlock237 rootBlock238))) (@treeBlock_merge 239 4 4 rootCheck (@treeBlock_merge 239 2 2 rootCheck (@treeBlock_merge 239 1 1 rootCheck rootBlock239 rootBlock240) (@treeBlock_merge 241 1 1 rootCheck rootBlock241 rootBlock242)) (@treeBlock_merge 243 2 2 rootCheck (@treeBlock_merge 243 1 1 rootCheck rootBlock243 rootBlock244) (@treeBlock_merge 245 1 1 rootCheck rootBlock245 rootBlock246))))))))
def rootKnown : Known rootCuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) d6872316419617283935Bound) d14757395258967641292Bound) d187647121205930Bound) d17361641481138401520Bound) d71777214277877760Bound)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
def rootBound : Lower rootMask rootStock rootGoal 11 := by
  apply lowerDag _ _ _ _ rootAutos _ _ _ rootKnown _ rootRoots rootBlocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold rootStock; decide +kernel
  · decide +kernel
  · simp only [rootCuts, List.mem_cons, List.not_mem_nil, or_false]
    intro bound member
    rcases member with rfl | rfl | rfl | rfl | rfl <;> decide +kernel


open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity

def valueFunction (x : Fin 6 → Bool) := (16927034839851384832 : Nat).testBit (tableIndex x)
def valueCircuit : Circuit := ⟨[⟨.or,[1,2]⟩,⟨.and,[5,6]⟩,⟨.or,[0,4]⟩,⟨.and,[7,8]⟩,⟨.or,[3,9]⟩,⟨.and,[3,7]⟩,⟨.or,[4,11]⟩,⟨.and,[0,12]⟩,⟨.and,[1,2]⟩,⟨.or,[13,14]⟩,⟨.and,[10,15]⟩],16⟩
def valueRow (bit0 bit1 bit2 bit3 bit4 bit5 : Bool) : Fin 6 → Bool := ![bit0,bit1,bit2,bit3,bit4,bit5]

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
theorem valueTable : ∀ bit0 bit1 bit2 bit3 bit4 bit5, valueCircuit.eval (List.ofFn (valueRow bit0 bit1 bit2 bit3 bit4 bit5)) = valueFunction (valueRow bit0 bit1 bit2 bit3 bit4 bit5) := by
  decide +kernel

theorem valueUpper : HasCircuitSize 6 valueFunction 11 := by
  refine ⟨valueCircuit,?_,by decide,?_⟩
  · simp [FanInTwo,valueCircuit]
  · intro x
    have hx : x = valueRow (x 0) (x 1) (x 2) (x 3) (x 4) (x 5) := by
      funext i
      fin_cases i <;> rfl
    exact hx ▸ valueTable (x 0) (x 1) (x 2) (x 3) (x 4) (x 5)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 3000000 in
theorem valueLower (t : Nat) (h : HasCircuitSize 6 valueFunction t) : 11 ≤ t := by
  let raw : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa,0xcccccccccccccccc,0xf0f0f0f0f0f0f0f0,0xff00ff00ff00ff00,0xffff0000ffff0000,0xffffffff00000000]
  let goal : BitVec 64 := 16927034839851384832
  have hb : Lower (fullMask 64) (raw.map BitVec.toNat) goal.toNat 11 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) rootBound
  exact hcsLower (n:=6) raw goal 11 valueFunction (by decide +kernel) (by decide +kernel) hb t h

end PEqualNP.Outside.V_meta_79274__k11

theorem PEqualNP.Outside.V_meta_79274__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927034839851384832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (16927034839851384832 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) := by
  exact ⟨PEqualNP.Outside.V_meta_79274__k11.valueUpper,PEqualNP.Outside.V_meta_79274__k11.valueLower⟩
