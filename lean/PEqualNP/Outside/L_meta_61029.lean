import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61029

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

theorem promiseWord {n m : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hrep : PEqualNP.Represents.Represents A C) :
    (C.gates.foldl hcsStep raw).getD C.output 0 = goal := by
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  have hm : 0 < m := by
    rcases Nat.eq_zero_or_pos m with rfl | hp
    · simp at hj
    · exact hp
  let u : Fin n := ⟨j / m, Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])⟩
  let v : Fin m := ⟨j % m, Nat.mod_lt j hm⟩
  have hjEq : m * u.val + v.val = j := Nat.div_add_mod j m
  have hbank := hRaw u v
  have hfg := hGoal u v
  have hbits := hcsFoldBits raw ⟨j, hj⟩ C.gates hfan
  have hevj := hrep u v
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (PEqualNP.Represents.oneEach u v)).getD C.output false = A u v at hevj
  rw [hjEq] at hbank hfg
  rw [← hbank, ← hbits] at hevj
  rw [hfg, ← hevj, ← hcsGetDBit]

theorem promiseLower {n m : Nat} (raw : List (BitVec (n * m))) (goal : BitVec (n * m))
    (A : Fin n → Fin m → Bool)
    (hRaw : ∀ (u : Fin n) (v : Fin m),
      raw.map (fun w => w.getLsbD (m * u.val + v.val)) = PEqualNP.Represents.oneEach u v)
    (hGoal : ∀ (u : Fin n) (v : Fin m), goal.getLsbD (m * u.val + v.val) = A u v)
    {min budget : Nat}
    (claim : Lower (fullMask (n * m)) (raw.map BitVec.toNat) goal.toNat min)
    (hbudget : budget < min) :
    ¬ ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧
      C.size ≤ budget ∧ PEqualNP.Represents.Represents A C := by
  rintro ⟨C, hfan, hsize, hrep⟩
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates hfan
  let eb := C.gates.foldl hcsStep raw
  have same : eb.getD C.output 0 = goal := promiseWord raw goal A hRaw hGoal C hfan hrep
  have av : AvailableWord (fullMask (n * m)) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : eb[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have lb := claim vs built av
  have hs : C.gates.length ≤ budget := hsize
  omega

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


def s0Mask : Nat := 28115776
def s0Goal : Nat := 2360064
def s0Words : List Nat := [832, 851968, 2162752, 8651008, 17302016, 27262976]
def s0Fact : Nat × List Nat × Nat × Nat := (s0Mask, s0Words, 6, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Links := dagLookupLinks 0x868616285061408486120840610084020c2801a0008001fc27e85fa07d0df217c81f017c01f007b85e647981e417885e017801da37681c4b7085c016f85be06f05ba16e81a4b6901a406901a0267859836509940648592064818e263818e0628988162018806201842610184060098005ba56a259894cd53014a152053c64f013c04e853a04e053614d813414c093004b852c14b012a149890ae4205080418506041050403f10fa13e04f423c84f203c80f013b84ea23a80e813a00e803984e603980e413900e213598bae2e04b802e00b612d04b212c80b202c80b202c80a852a00a6129808cd23008a122808a022808432100840210084020846cb1a846a01a806811984660180c60017845e017805c116845a0168044b11004401100421100440010003e10f043c00e843a00e043800d84360082c010 0x152038ab31c5400e2b4cd15a660ab63454c9a2a18d161880af9405731e2b0cd154638a701c52814290040de630a30245100e284041360209e01c4db1427e4d13a0489c01c4d008260ca046050760103c98e2540a1280202592c27310200c789863a81314450150880a52c03a9301a49009238020ce6384001047992234040640382492c483148e9880cc63c3831d3418a2380a84c0528c01a458092280210e6508631c3780c2224d10a648840283781216c070f20187f0283f0081f00a0f60387601c0718a1d80202c628400080ab101e4c50f003c7701d3a80e1d0048e602272010388041700708a0206f3182200e0524b104c544d6204098f13cc75006285a02a090149f4068f40327001837009194020c60300e0103531019cc503203a6301a2f80916c020ce6501962831008188c70c6c50610102fb14170c70b86305d3242d98e04e4b0d8c546b62934b140e5880d063c3b31d3318a1940a8300526401d3000d178048b40105531c2b8081558a0b1268563242a18e14c0a08c020450102800c110040860384301c21008104c7094050410182280610807080020056202318f110c50860244100d1f8040124b0a2c544f6202718f134c74986282e02a0081492c0789203248012238088f80406e010340281800e0c804068650036201a18f0ccc5060022320081818e00a4b078c543b6201d18f0e4c74706283702a038148d80786a03a3101c178090b802058668286200f18a08c020460380f92c0fb1502d8a440c402a32a1499489cca04c62825012120088880203c6381e31c0b008070ca02a0381b0100cb140580702a0480c92c103150418a43ec401d32a0d192860c502e05214012098088480201c0200d32405008014040060200501c018140424b01ec540c62905b10024c941063a073140301481004804022010085301fa800f93207a9703b4881d2240e50606e6d0362c81a9480bc7a05c2d02d1580f88406c2202e0000f 14 5 12 8 1 5
def s0Data := fun i => decodeNode 8 20 0xc40a7940a763ca7330ad334a7634ab31ca7934a8634a801ca703f00028a4010a4024a101ca1010a103e009349a01c9e0249a01c9a6289b0109a03d003289803b0001d92028940109401a920129203a006298a3248f02a8a0108d01a8a0128a0088a03900934843288631c8632484028840370062a6e31e6e3146e0287e0107e01a6e0287b01c7b0196e3147101e7101d710087601c71012710117101071008710186e3186f0126e0360062a5a6295a6206a6285a31e5a328673145a02a5a01d5a6286131c620106101a5a6285f0125a3245b3185c31c5b0085a035009345301057324536285531c530285302f0062a3e018506203e31e3e31d3e3143e01e3e0284a0193e0123e0113e31e3f00c453143f0123f01c4200d3f010400083f0103e02e0062a2e6202e31e2e31d2e3142e02a2e01e2e01d2e31e32314320083201c2e31c300122e0082e02d003342c01f0032a2232922620283282231422012220112201c230082201b0062a126201231c1e32a123281b0101b3251262819314120291201c16024150121201112008120170092c0162a010100e3240d62901620010100a3250131d01314010290101c050120102803011010080100f00 i
def s0States := dagTrace s0Mask s0Words 5 s0Data
def s0Moves := @dagMoves 25 []
theorem s0Autos : DagMovesOK s0Mask s0Goal 25 s0Moves :=
  @dagMovesOfCheck 25 s0Mask s0Goal [] rfl
def s0Cut := dagKnownCloses s0Goal s0Cuts
def s0Tags := dagTraceTags s0Mask 20 (dagTagBases s0Words 0xf8000003e007c1ff800007c00003ff 0xc6318a52944210818c63318c608421 20) 5 s0Data
def s0Check := dagCheckNode s0Mask s0Goal none s0Cut 177 s0States s0Moves s0Links (0xc0542e150985420150305430120b8482612080480c120c0242e090982420090302430080b8202608080200c08,20) s0Tags
def s0Root (token : Nat) : Bool :=
  let state := rootState s0Words 5 token
  !dagAllowedRoot [] state.2.1 || dagLocal s0Mask s0Goal none s0Cut state ||
    dagRef 177 s0States s0Moves s0Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RootsCheckBlock0 : treeBlock 0 32 s0Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RootsCheckBlock32 : treeBlock 32 32 s0Root = true := by decide +kernel
theorem s0RootsCheck : treeBlock 0 64 s0Root = true := (@treeBlock_merge 0 32 32 s0Root s0RootsCheckBlock0 s0RootsCheckBlock32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock0 : treeBlock 0 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock8 : treeBlock 8 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock16 : treeBlock 16 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock24 : treeBlock 24 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock32 : treeBlock 32 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock40 : treeBlock 40 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock48 : treeBlock 48 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock56 : treeBlock 56 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock64 : treeBlock 64 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock72 : treeBlock 72 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock80 : treeBlock 80 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock88 : treeBlock 88 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock96 : treeBlock 96 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock104 : treeBlock 104 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock112 : treeBlock 112 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock120 : treeBlock 120 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock128 : treeBlock 128 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock136 : treeBlock 136 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock144 : treeBlock 144 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock152 : treeBlock 152 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock160 : treeBlock 160 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock168 : treeBlock 168 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock176 : treeBlock 176 1 s0Check = true := by decide +kernel
theorem s0Nodes : treeBlock 0 177 s0Check = true := (@treeBlock_merge 0 88 89 s0Check (@treeBlock_merge 0 40 48 s0Check (@treeBlock_merge 0 16 24 s0Check (@treeBlock_merge 0 8 8 s0Check s0NodesBlock0 s0NodesBlock8) (@treeBlock_merge 16 8 16 s0Check s0NodesBlock16 (@treeBlock_merge 24 8 8 s0Check s0NodesBlock24 s0NodesBlock32))) (@treeBlock_merge 40 24 24 s0Check (@treeBlock_merge 40 8 16 s0Check s0NodesBlock40 (@treeBlock_merge 48 8 8 s0Check s0NodesBlock48 s0NodesBlock56)) (@treeBlock_merge 64 8 16 s0Check s0NodesBlock64 (@treeBlock_merge 72 8 8 s0Check s0NodesBlock72 s0NodesBlock80)))) (@treeBlock_merge 88 48 41 s0Check (@treeBlock_merge 88 24 24 s0Check (@treeBlock_merge 88 8 16 s0Check s0NodesBlock88 (@treeBlock_merge 96 8 8 s0Check s0NodesBlock96 s0NodesBlock104)) (@treeBlock_merge 112 8 16 s0Check s0NodesBlock112 (@treeBlock_merge 120 8 8 s0Check s0NodesBlock120 s0NodesBlock128))) (@treeBlock_merge 136 24 17 s0Check (@treeBlock_merge 136 8 16 s0Check s0NodesBlock136 (@treeBlock_merge 144 8 8 s0Check s0NodesBlock144 s0NodesBlock152)) (@treeBlock_merge 160 8 9 s0Check s0NodesBlock160 (@treeBlock_merge 168 8 1 s0Check s0NodesBlock168 s0NodesBlock176)))))

theorem s0Roots : dagCheckRoots s0Mask s0Goal none s0Cut []
    (dagRef 177 s0States s0Moves s0Links 0) s0Words 5 = true := s0RootsCheck
theorem s0Known : Known s0Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Stock : Lower s0Mask s0Words s0Goal 6 := by
  apply lowerDag _ _ _ _ s0Autos _ _ _ s0Known _ s0Roots s0Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s0Words; decide +kernel
  · decide +kernel
  · simp only [s0Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    exact False.elim h


def s1Mask : Nat := 28114970
def s1Goal : Nat := 2359314
def s1Words : List Nat := [26, 851968, 2162690, 8650760, 17301520, 27262976]
def s1Fact : Nat × List Nat × Nat × Nat := (s1Mask, s1Words, 6, s1Goal)
def s1Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x1385a54c56377b9ac5a88148d0731440 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1Words s1Goal 6 := by
  apply lowerRelabelMasked s1Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s2Mask : Nat := 23789590
def s2Goal : Nat := 2228242
def s2Words : List Nat := [22, 720896, 2162690, 4325380, 17301520, 23068672]
def s2Fact : Nat × List Nat × Nat × Nat := (s2Mask, s2Words, 6, s2Goal)
def s2Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x1385e34c56567b9ac5a8814890731460 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2Words s2Goal 6 := by
  apply lowerRelabelMasked s2Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s3Mask : Nat := 32440350
def s3Goal : Nat := 2490386
def s3Words : List Nat := [30, 983040, 2162690, 4325380, 8650760, 17301520, 31457280]
def s3Fact : Nat × List Nat × Nat × Nat := (s3Mask, s3Words, 7, s3Goal)
def s3Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact, s2Fact]
def s3Links := dagLookupLinks 0x186870926120c2417e36fc05f61be077c02f70dea2bd417a06f11de20bc03768eec0dd80bac37392e705cc1b9817302e415c80b8c37182e01dc00b8016f0ade05bc0b7056d86d915b01b6016b86d515a81b4c36982d20d9e3b3c16782cd1565bac815886ae1d5a1aac55506a14d420a8034e8e9b15322a6414c82961d2a1a4c549068c34fed9fc13f827c1cf809e473c827904ec39b5336826b14d419a8134865f54be097832d8e5a0cb4096432b8a541ca6194c129065204a219403280250049e1928b250240548009001200240047e18d551a0634046808cc3180e30045e18bc117062d0c58189111202230c46088070f861d1432485c50b82160c2c08543090e1204240838906860d041a08303048e080bdf97b82f58de81bce179c0f381de4bbc07552ea81d21ba217402e231c4038617082de95bd037436dc6db05b6036a16b8ed701aa235026984d285a40b4616806cd959b033416680cd0198132e16582c7218d0b1816300c58589130286040c0817f12fe05fc0bf817c1af805d10ba01730ae605cc0b8897102e015c00b8016f0ade05bc0b3a16702ce058c8b0895f12be05782ae855c0ab23550aa985520a9c45304a585481a8e15144a205440286150449e913d027624ec09d813b027224e409c8139027204e02982117ca2c1450487950f021e041d08305022204040428004f559e813a947500ea01ce339c07380df41be037446e04da11b2136026b84d701ae035826b00d129a2031586204c3098032fc25d90ba097402e425c80b6196a12d025a00b4016612cc055a0aa0954029885284a5014812900508ca1013e227444e049b0936026c04c889711264248248088f091c1238046848d011a0230246008b090a6214042048211040204240807468e801cc239807208e211c4038047000e001c0036106c00d801b0036006b08c0b180030005e10bc017422e045c00b8016c22c885808b0015c22b805608ac015802b005600a82150027184d089a0130225084a0092112021fa43f007c10f421e803d007a00f021e003b086870d00198432085c40b8017002d085620ac015802a085400a42148028084a309400ea004c8004 0x2c0ca18a32861cc90480305ec0919f92c6418a58c620678ca98732660cc798031a354c517b0265dc079690124240452500864cc71926346718a19b3286664d1909345d80718f62863a4d1966346540719331c6498c18931c5f40717501c63c071909346398c18231c5d00718c6346298d18931c30d8a187934618cd18531c60e4d1823286024d17f328484c91229305f4c717a01c5e98a17b9345e4071753285d58a1756285de4d1763345d0ca1720345c40a035c386864d9a09356764d19a9316624b1976356518c59162a6358a58b6202bccd811335620ca984326604c797e31a350c51100361dc0d57c02a5e00997301e5c00696c012430045240085b8071699345b4c90120342b40a0ac3280980a0243245aa4b1696204dcca55131d4acc50ae01e494074ab01c34c02142010504ca16731c598070246244f8ca12162857c04161620568c50d20080140713d01c57c0413c31c23588159314500049470114ec0412a0085624b1646204fcca9463294e8ca16331e588c756031c4a4c515e01e5740755c01c34402026628568ca1590285624c1576344e4ca0246204a0c50d00080d24b15562a5518a553628534ca5273142a80a80e02933c021376345458a0240240998a14f92c5398a9226255358814531e4d4c75303140340a5180113380213401c4cd8a14b3285280412332851c07123624484c91489305198c145334484c61420105000402331821c0213e3144f40493c0114ec040cd0080ce4b143625504c993f3254e8c91393142a40a80b029480044cc0084d00403192c4dd8a9366254d4ca5333264b8c50a802a0280a51701132c0212f31c4bd891319304c0cd12e31c29c0712a0100a0c61283280c24b12c6254acca92932549cc50a602a0240a4ca0084958a12132848cc700801c014041213240100a122930480c70030344780611d02846c0411d01c46c0711e3284700d11a01c0358d11833445cca11500c44c07113010454c71140344480a0020285b24b41d92c5ad8ad6862a59589d5b62555988552620540cad4c329524c9d4431f4e0c793231d4b4c55263144900aca502a0040a51f01f46406d1601344403d100093240202001c30cca10e31c07c0a109934434c901e0344018910a92c425880e43293d4c74f331936cc50d301e354074ae00841e4b0fc6203a8c78ec31d368c5076029320074c50192b4020d962030cc50ac00838cc605e0184158850462040cc7cf331b378c54d831440807cc501b2f404cba00f2c0024ab0083480a0e901c4024d0e83283fcc70d10343f8070c362839cca08d01c3f24d0fb630398ca0d001c3e00701b92c3e58a8f762535cc50cf02a1d40a4aa0083918d0f56283c8c90ce02838d8a0f001038d8a0ef01030d8a0e231c388c70f06283bcca0e131c3ce4d0f26343818a0f13283b8040ec6343340a0e901021c040e732406a4b0ea3293a0c98e63143300a87402931c044a900838cc60e2010388c70e36283840401992c3918a8e0326374c50cb02a1cc0a4bc0112a0020de634374c70d962030cc50a70080624b0db32a368ca4d832835cc50ca02a1c80a4a60083558a0cd01c348040d031c3340601e62034cc78d131933cc50ce01d330048cb011328020769343218d0c731c3100605e3283040705e628300040c36281540705531c3058a054028300070c5934174cd0c43283080d0bf01c2e40303d0282f64d0bc3280f00d0b800c2e4c70b50282d0070b96282dc0a0b301c2d0c70b56282dc040b40102d0c70b56282cc040ba9342e0c70b60342c80a0b06280080a0ac31429c020a701c049880ae31e2b4c74ab31c2a8c50a90122a0044a60084324b41392c42d8ad0862a4198a5016283f589cfa6213d9880f432b3b4c9ceb31f394c78df31d370c54d63143500acc902a1c40a4c601f2f806cbb0132c403caf0092940206702426cca08b0282698d08a33428cc90660302880a092620280c987531427c0a84901e0d00481b0110380204601c220ca09d0301900904501c26c0708531c2698808931e23cc748431c1d0c50990261c00746501a0cc0481a01102c0204301c2558807e31d1ccc50970261100784b01d104070310120640440a0082558a0940301000709262020cc78723142440986301a0c0048180110240208f6281200c08701c218ca08d01c1a0c608b01c18803087010218c508501a05c0446200e0100208c92c2298808931e220c748431c20cc50160291840986f01d1840683f01200c020600240900908132817c0c0800100880707e6341f0c60210280f80707b3281ecc707c6281e8cd0790100780405e0180f4040766291d58807431e1ccc74723141740683c0120080201731c1c18a0163341bcca06d0241b00706c0281b4cd06b0281a80705a01c1a0040673241640706231c10c0706231c15c0402301c148040603281580a05101c090040550101798a05401010cca04f0101680602301c154c705962010cc745831415c078560191500205201c090c905102413c0706692c1958a86462918d8806132a17cc945d3141700785b01d14c070500121380444d00812d8d04601c108c704632410cc68423140880443d0080f40704992c12189847620114ca844329104ca0403140fc0a82101d0f80443c0080e80d03901c0dcca03663008c07032324088c702b3180bc0702d0280a0c50200080ad8801f3140a80782901d09c0702600808c07023318091890223280800401f0180d24b03362a0c58a4306200b8c982c325094c902131e0780201c32405cc701731c054ca01b92c0698a8196290618801632a050c941200804804007010030ca01031c0180a00801c0140400c3240100400501001c04005018021890063240100400f6250398800d32902cc780a31d024c500301e008020a192d27a4b09c62b2618a89662924d88490620238cac8232a1fcc9c7d31f1e0c6c773151c4c506e02b1a409c4c02612807c3b01e0e006c3501307404813011044024010085bc19d0f06629019400027 15 5 12 9 1 5
def s3Data := fun i => decodeNode 9 21 0x24dae126b7092ccf19567a4d2e0c519b328cdc98dc24d33325970635b831a6540732ac637031cc9b186498aae12698e01cc7b186398a6e0c698c620b831a624c731265570934c299a614c730a64d70934c1194608c7ae12697f328bf98d5c0c72fa05570934bcb145e8072f204d70934ba19a5d18a2ea6517401eb801a5c40a2e2035700670000e5b8c92db25b1062b884965a5882d2c551031cb300e59989e20c415c31eae18ed71882c26395c010af80f570076b80395c625881945640a2b326157634abb10c418aaa6c5353628a9b104418a2a26571092ca6b155358829a65310328a5008528c9e212614501ca3b18514cd28a63f106259c808508c9a72021403259c98a4ec04a760233b0109d9924e4c527263d1062a99b12cccca666021343269998ec424c25c6692e6249798e4b8c5620c4b2732a938084a8c964e651283149398a4418a24a0571031c91c98480c92426392001f881944680723a0691a01c8d80e46806e20669173288b809c40c7224069120108981444803e20013100660018e438c921b25aa562b52c9642588212c54a592c83b14a9588604c410231f8100fc098a14b268fe31c7f00e3f989d4b268fb6307db10a958a9ee038f86257bb102958a1ea656a59347731a3b8ca1dcc50ef328778083b8c9d4ac68ec31f52994b98041d264ce63247398a398c794ac54e06287098e388041c264ce031d52b1a374c71ba62aa532a6b994b5d881b2650d73146b98a2958a1aa056a531e65008348c6594638d03146500eb280619a024ca011650043280a94ac68c731c6380fa964d17e650bf6286181a2fd8a180038c001c5f80da964d178650bc01352c9a2c98a172638b20105b81a2c98a166638b4010598142c803d4ac50b00095298f298c754c628ac31c5318a2980494c022a601c538042980214a0ca003245101428a4b40264c9f02a4fc960040c13ac560101c4db1026409932c54010264bb148058a1280609462100b1024409922c4001628479958040711b2588301c45b1020cc790663a830104398a2140690a6388331441995004ca1000208032700b1a1f8c7c02c507931c3d99a1e4040f26360131500b149c9880e463c7231d3918a1c8c5002c506f32837815804cd0d40506c0283500e1a809c020206832433c961358a89ac524d6202698e188ca89a6506032526b14178c509a03c4d01d2680c169880a86285401e2a00c950c70aa0105401c2680e148090a20244d01c278089340209a04c016342580f8064b078c4c3c6201e192118ca8786523c31a2118a108ca0786283c02a1e0088f00707a0103c01e0081a0e407072036013281bb180d804c032581e62a0f1920c98a43cc401e01c179930780a05a64a1e6201300f0980744c6282801c13004098c903cc482231811994088c783c020200180f804078048026481c92c0a3150518a428c401431c0b995050ca02a64a1401100808048024026381062501310008ca4046480c31e0118e808c5004c4804010039920100600a0200401e010040080200204e00 i
def s3States := dagTrace s3Mask s3Words 6 s3Data
def s3Moves := @dagMoves 25 []
theorem s3Autos : DagMovesOK s3Mask s3Goal 25 s3Moves :=
  @dagMovesOfCheck 25 s3Mask s3Goal [] rfl
def s3Cut := dagKnownCloses s3Goal s3Cuts
def s3Tags := dagTraceTags s3Mask 35 (dagTagBases s3Words 0x1fc000000000001fc000fe000000003f8001fc00001fc07ffe000000003fff 0x1c3870e1c24489122422448912222448912210204081060c1830603060c183 35) 6 s3Data
def s3Check := dagCheckNode s3Mask s3Goal none s3Cut 418 s3States s3Moves s3Links (0x30150b8542c150985420150185404150c0482e120b04826120804806120104830110b8442c110984420110184404110c0102e040b01026040801006040101030010b8042c01098042001018040401,35) s3Tags
def s3Root (token : Nat) : Bool :=
  let state := rootState s3Words 6 token
  !dagAllowedRoot [] state.2.1 || dagLocal s3Mask s3Goal none s3Cut state ||
    dagRef 418 s3States s3Moves s3Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3RootsCheckBlock0 : treeBlock 0 32 s3Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3RootsCheckBlock32 : treeBlock 32 32 s3Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3RootsCheckBlock64 : treeBlock 64 32 s3Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3RootsCheckBlock96 : treeBlock 96 32 s3Root = true := by decide +kernel
theorem s3RootsCheck : treeBlock 0 128 s3Root = true := (@treeBlock_merge 0 64 64 s3Root (@treeBlock_merge 0 32 32 s3Root s3RootsCheckBlock0 s3RootsCheckBlock32) (@treeBlock_merge 64 32 32 s3Root s3RootsCheckBlock64 s3RootsCheckBlock96))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock0 : treeBlock 0 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock8 : treeBlock 8 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock16 : treeBlock 16 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock24 : treeBlock 24 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock32 : treeBlock 32 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock40 : treeBlock 40 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock48 : treeBlock 48 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock56 : treeBlock 56 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock64 : treeBlock 64 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock72 : treeBlock 72 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock80 : treeBlock 80 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock88 : treeBlock 88 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock96 : treeBlock 96 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock104 : treeBlock 104 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock112 : treeBlock 112 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock120 : treeBlock 120 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock128 : treeBlock 128 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock136 : treeBlock 136 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock144 : treeBlock 144 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock152 : treeBlock 152 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock160 : treeBlock 160 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock168 : treeBlock 168 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock176 : treeBlock 176 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock184 : treeBlock 184 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock192 : treeBlock 192 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock200 : treeBlock 200 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock208 : treeBlock 208 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock216 : treeBlock 216 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock224 : treeBlock 224 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock232 : treeBlock 232 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock240 : treeBlock 240 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock248 : treeBlock 248 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock256 : treeBlock 256 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock264 : treeBlock 264 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock272 : treeBlock 272 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock280 : treeBlock 280 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock288 : treeBlock 288 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock296 : treeBlock 296 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock304 : treeBlock 304 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock312 : treeBlock 312 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock320 : treeBlock 320 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock328 : treeBlock 328 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock336 : treeBlock 336 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock344 : treeBlock 344 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock352 : treeBlock 352 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock360 : treeBlock 360 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock368 : treeBlock 368 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock376 : treeBlock 376 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock384 : treeBlock 384 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock392 : treeBlock 392 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock400 : treeBlock 400 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock408 : treeBlock 408 8 s3Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3NodesBlock416 : treeBlock 416 2 s3Check = true := by decide +kernel
theorem s3Nodes : treeBlock 0 418 s3Check = true := (@treeBlock_merge 0 208 210 s3Check (@treeBlock_merge 0 104 104 s3Check (@treeBlock_merge 0 48 56 s3Check (@treeBlock_merge 0 24 24 s3Check (@treeBlock_merge 0 8 16 s3Check s3NodesBlock0 (@treeBlock_merge 8 8 8 s3Check s3NodesBlock8 s3NodesBlock16)) (@treeBlock_merge 24 8 16 s3Check s3NodesBlock24 (@treeBlock_merge 32 8 8 s3Check s3NodesBlock32 s3NodesBlock40))) (@treeBlock_merge 48 24 32 s3Check (@treeBlock_merge 48 8 16 s3Check s3NodesBlock48 (@treeBlock_merge 56 8 8 s3Check s3NodesBlock56 s3NodesBlock64)) (@treeBlock_merge 72 16 16 s3Check (@treeBlock_merge 72 8 8 s3Check s3NodesBlock72 s3NodesBlock80) (@treeBlock_merge 88 8 8 s3Check s3NodesBlock88 s3NodesBlock96)))) (@treeBlock_merge 104 48 56 s3Check (@treeBlock_merge 104 24 24 s3Check (@treeBlock_merge 104 8 16 s3Check s3NodesBlock104 (@treeBlock_merge 112 8 8 s3Check s3NodesBlock112 s3NodesBlock120)) (@treeBlock_merge 128 8 16 s3Check s3NodesBlock128 (@treeBlock_merge 136 8 8 s3Check s3NodesBlock136 s3NodesBlock144))) (@treeBlock_merge 152 24 32 s3Check (@treeBlock_merge 152 8 16 s3Check s3NodesBlock152 (@treeBlock_merge 160 8 8 s3Check s3NodesBlock160 s3NodesBlock168)) (@treeBlock_merge 176 16 16 s3Check (@treeBlock_merge 176 8 8 s3Check s3NodesBlock176 s3NodesBlock184) (@treeBlock_merge 192 8 8 s3Check s3NodesBlock192 s3NodesBlock200))))) (@treeBlock_merge 208 104 106 s3Check (@treeBlock_merge 208 48 56 s3Check (@treeBlock_merge 208 24 24 s3Check (@treeBlock_merge 208 8 16 s3Check s3NodesBlock208 (@treeBlock_merge 216 8 8 s3Check s3NodesBlock216 s3NodesBlock224)) (@treeBlock_merge 232 8 16 s3Check s3NodesBlock232 (@treeBlock_merge 240 8 8 s3Check s3NodesBlock240 s3NodesBlock248))) (@treeBlock_merge 256 24 32 s3Check (@treeBlock_merge 256 8 16 s3Check s3NodesBlock256 (@treeBlock_merge 264 8 8 s3Check s3NodesBlock264 s3NodesBlock272)) (@treeBlock_merge 280 16 16 s3Check (@treeBlock_merge 280 8 8 s3Check s3NodesBlock280 s3NodesBlock288) (@treeBlock_merge 296 8 8 s3Check s3NodesBlock296 s3NodesBlock304)))) (@treeBlock_merge 312 56 50 s3Check (@treeBlock_merge 312 24 32 s3Check (@treeBlock_merge 312 8 16 s3Check s3NodesBlock312 (@treeBlock_merge 320 8 8 s3Check s3NodesBlock320 s3NodesBlock328)) (@treeBlock_merge 336 16 16 s3Check (@treeBlock_merge 336 8 8 s3Check s3NodesBlock336 s3NodesBlock344) (@treeBlock_merge 352 8 8 s3Check s3NodesBlock352 s3NodesBlock360))) (@treeBlock_merge 368 24 26 s3Check (@treeBlock_merge 368 8 16 s3Check s3NodesBlock368 (@treeBlock_merge 376 8 8 s3Check s3NodesBlock376 s3NodesBlock384)) (@treeBlock_merge 392 16 10 s3Check (@treeBlock_merge 392 8 8 s3Check s3NodesBlock392 s3NodesBlock400) (@treeBlock_merge 408 8 2 s3Check s3NodesBlock408 s3NodesBlock416))))))

theorem s3Roots : dagCheckRoots s3Mask s3Goal none s3Cut []
    (dagRef 418 s3States s3Moves s3Links 0) s3Words 6 = true := s3RootsCheck
theorem s3Known : Known s3Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s2Stock) s1Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3Words s3Goal 7 := by
  apply lowerDag _ _ _ _ s3Autos _ _ _ s3Known _ s3Roots s3Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s3Words; decide +kernel
  · decide +kernel
  · simp only [s3Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s4Mask : Nat := 27033625
def s4Goal : Nat := 1343504
def s4Words : List Nat := [25, 819200, 1081345, 8650760, 17301520, 26214400]
def s4Fact : Nat × List Nat × Nat × Nat := (s4Mask, s4Words, 6, s4Goal)
def s4Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x305895bd238839ac5aa4f4cd0731441 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4Words s4Goal 6 := by
  apply lowerRelabelMasked s4Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s5Mask : Nat := 29196315
def s5Goal : Nat := 3440658
def s5Words : List Nat := [27, 884736, 1081345, 2162690, 8650760, 17301520, 28311552]
def s5Fact : Nat × List Nat × Nat × Nat := (s5Mask, s5Words, 7, s5Goal)
def s5Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact, s4Fact]
def s5Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s5Data := fun i => decodeNode 1 2 0x0 i
def s5States := dagTrace s5Mask s5Words 6 s5Data
def s5Moves := @dagMoves 25 []
theorem s5Autos : DagMovesOK s5Mask s5Goal 25 s5Moves :=
  @dagMovesOfCheck 25 s5Mask s5Goal [] rfl
def s5Cut := dagKnownCloses s5Goal s5Cuts
def s5Tags := dagTraceTags s5Mask 36 (dagTagBases s5Words 0xfff000000000000fc0000fc0000fc000003f03f03f000000fff000000000fff 0xc30c30c30a28a28a2849249249210410410404104104130c30c30c0c30c30c3 36) 6 s5Data
def s5Check := dagCheckNode s5Mask s5Goal none s5Cut 0 s5States s5Moves s5Links (0xc0542e150985420150185400150c0502e140985020140185000140c0482e120984820120184800120c03c2e0f0983c200f0183c000f0c0102e040981020040181000040c0042e01098042001018040001,36) s5Tags
def s5Root (token : Nat) : Bool :=
  let state := rootState s5Words 6 token
  !dagAllowedRoot [] state.2.1 || dagLocal s5Mask s5Goal none s5Cut state ||
    dagRef 0 s5States s5Moves s5Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5RootsCheckBlock0 : treeBlock 0 32 s5Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5RootsCheckBlock32 : treeBlock 32 32 s5Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5RootsCheckBlock64 : treeBlock 64 32 s5Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5RootsCheckBlock96 : treeBlock 96 32 s5Root = true := by decide +kernel
theorem s5RootsCheck : treeBlock 0 128 s5Root = true := (@treeBlock_merge 0 64 64 s5Root (@treeBlock_merge 0 32 32 s5Root s5RootsCheckBlock0 s5RootsCheckBlock32) (@treeBlock_merge 64 32 32 s5Root s5RootsCheckBlock64 s5RootsCheckBlock96))

theorem s5Nodes : treeBlock 0 0 s5Check = true := rfl

theorem s5Roots : dagCheckRoots s5Mask s5Goal none s5Cut []
    (dagRef 0 s5States s5Moves s5Links 0) s5Words 6 = true := s5RootsCheck
theorem s5Known : Known s5Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s4Stock) s1Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5Words s5Goal 7 := by
  apply lowerDag _ _ _ _ s5Autos _ _ _ s5Known _ s5Roots s5Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s5Words; decide +kernel
  · decide +kernel
  · simp only [s5Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s6Mask : Nat := 33521695
def s6Goal : Nat := 3571730
def s6Words : List Nat := [31, 1015808, 1081345, 2162690, 4325380, 8650760, 17301520, 32505856]
def s6Fact : Nat × List Nat × Nat × Nat := (s6Mask, s6Words, 8, s6Goal)
def s6Cuts : List (Nat × List Nat × Nat × Nat) := [s3Fact, s5Fact]
def s6Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s6Data := fun i => decodeNode 1 2 0x0 i
def s6States := dagTrace s6Mask s6Words 7 s6Data
def s6Moves := @dagMoves 25 []
theorem s6Autos : DagMovesOK s6Mask s6Goal 25 s6Moves :=
  @dagMovesOfCheck 25 s6Mask s6Goal [] rfl
def s6Cut := dagKnownCloses s6Goal s6Cuts
def s6Tags := dagTraceTags s6Mask 56 (dagTagBases s6Words 0xffff00000000000000000000ff000000ff00000000000000ff000000ff0000000000ff00ff0000ff00000000ffffff00000000000000ffff 0xe0e0e0e0e0e0e090909090909090444444444444442222222222222208080808080808010101010101011818181818181807070707070707 56) 7 s6Data
def s6Check := dagCheckNode s6Mask s6Goal none s6Cut 0 s6States s6Moves s6Links (0xc0542e150b05426150805406150105400150c0502e140b05026140805006140105000140c0482e120b04826120804806120104800120c0442e110b04426110804406110104400110c03c2e0f0b03c260f0803c060f0103c000f0c0102e040b01026040801006040101000040c0042e010b0042601080040601010040001,56) s6Tags
def s6Root (token : Nat) : Bool :=
  let state := rootState s6Words 7 token
  !dagAllowedRoot [] state.2.1 || dagLocal s6Mask s6Goal none s6Cut state ||
    dagRef 0 s6States s6Moves s6Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6RootsCheckBlock0 : treeBlock 0 32 s6Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6RootsCheckBlock32 : treeBlock 32 32 s6Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6RootsCheckBlock64 : treeBlock 64 32 s6Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6RootsCheckBlock96 : treeBlock 96 32 s6Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6RootsCheckBlock128 : treeBlock 128 32 s6Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6RootsCheckBlock160 : treeBlock 160 32 s6Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6RootsCheckBlock192 : treeBlock 192 32 s6Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6RootsCheckBlock224 : treeBlock 224 32 s6Root = true := by decide +kernel
theorem s6RootsCheck : treeBlock 0 256 s6Root = true := (@treeBlock_merge 0 128 128 s6Root (@treeBlock_merge 0 64 64 s6Root (@treeBlock_merge 0 32 32 s6Root s6RootsCheckBlock0 s6RootsCheckBlock32) (@treeBlock_merge 64 32 32 s6Root s6RootsCheckBlock64 s6RootsCheckBlock96)) (@treeBlock_merge 128 64 64 s6Root (@treeBlock_merge 128 32 32 s6Root s6RootsCheckBlock128 s6RootsCheckBlock160) (@treeBlock_merge 192 32 32 s6Root s6RootsCheckBlock192 s6RootsCheckBlock224)))

theorem s6Nodes : treeBlock 0 0 s6Check = true := rfl

theorem s6Roots : dagCheckRoots s6Mask s6Goal none s6Cut []
    (dagRef 0 s6States s6Moves s6Links 0) s6Words 7 = true := s6RootsCheck
theorem s6Known : Known s6Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s5Stock) s3Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6Words s6Goal 8 := by
  apply lowerDag _ _ _ _ s6Autos _ _ _ s6Known _ s6Roots s6Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s6Words; decide +kernel
  · decide +kernel
  · simp only [s6Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s7Mask : Nat := 32537631
def s7Goal : Nat := 3159058
def s7Words : List Nat := [31, 31744, 1049601, 2099202, 4198404, 8396808, 16793616, 32505856]
def s7Fact : Nat × List Nat × Nat × Nat := (s7Mask, s7Words, 8, s7Goal)
def s7Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab47358b54e5183d28398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7Words s7Goal 8 := by
  apply lowerRelabelMasked s7Rows s6Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s8Mask : Nat := 31488030
def s8Goal : Nat := 2109458
def s8Words : List Nat := [30, 30720, 2099202, 4198404, 8396808, 16793616, 31457280]
def s8Fact : Nat × List Nat × Nat × Nat := (s8Mask, s8Words, 7, s8Goal)
def s8Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab47358b9ca307a928398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8Words s8Goal 7 := by
  apply lowerRelabelMasked s8Rows s3Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s9Mask : Nat := 27289626
def s9Goal : Nat := 2105362
def s9Words : List Nat := [26, 26624, 2099202, 8396808, 16793616, 27262976]
def s9Fact : Nat × List Nat × Nat × Nat := (s9Mask, s9Words, 6, s9Goal)
def s9Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xe5d9b4c56779460f6288148d0731440 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9Words s9Goal 6 := by
  apply lowerRelabelMasked s9Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s10Mask : Nat := 28141594
def s10Goal : Nat := 2367506
def s10Words : List Nat := [26, 26624, 851968, 2164738, 8658952, 17317904, 27262976]
def s10Fact : Nat × List Nat × Nat × Nat := (s10Mask, s10Words, 7, s10Goal)
def s10Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact, s9Fact]
def s10Links := dagLookupLinks 0x187030d0e124c20384030805f6dbe837d02f71dee0bd457a82f40de80bc47778aee0ddc0bb43758aeb05d41ba817486e61dc44b8436f8ade0dbc0b7816e86da1db40b6816c0ad805b00b5856a86d40da80b4c3680ed005a00b3856702cd0d65bac81578eaf055e0ab0751a6a20d402a5d34b069605263a407470a8c15161a2c1429a840d042a08141028204fe39c9b38867104e019b4734926714ce099833302650cc4398813086600cbe197c12f065b1cb6096832d02590cb2096032b865704ae0958328964f148aa91411daa3b047608e451c0638046a38d031a02330c6228c4113aa260c4c089811286221c44088810f121d0c3a087030e02191c30186010b86170428384c309061204221844108060843df97b06f48de80bd0079c2f01ddf0bbe077c0eb25d6039a97340e50dc90b9016f18de01bb0b7416d4ada81b40b6236b86d701aa235026984d285a40b4616806cd959b033416680cc85990332065c4c7a18f031a26340c6818d031a06286c12182030216002bf857f02fe05f44be817d02f815f00ba217402e805b10b5856b02d6059c8b2896312c415804b0015f0abc15742ae815c0ab23550aa985520a9c45304a585481a8e15144a205440286150449e913d027a04ec49d813b027604ec09c8939027204e02982117ca2c1450487950f021e041d08289040a04240428004f461e613c82778cee09dc03b4272a0e501c2438027000e001be137066e00da11b0235846a08d0219e133446680cc0994232426480c90190131c26380c6098c031426280c4098802f8c58b4b1016012bc25780af015c12b805684ad015a02b405680ab114a629405204a30934926804c84980930025c2481c90011e123c047048a211212240440485190a021403ea07d00f811ec23b907700ec11d423a807500e811bca37806f00dc11b4236806c08d801b0035846a08d401a4233885c58b6116822c845710ae015c026a84c0890411c2238046088c010c6218042088401080208440087e10f441e043c007610ec01d803b007600e821d0036206c00ad615802b005220a40148029004c30980130026004c00980130025084a009400ea004c8004 0x684cd19762865589020330640c90e46286764b19c62a655898ec620640c995531e3e4c754a3146180a57f01d5f0065790115c40218c0286698a18b0346640a1976286280a0c56286564d19462864c0712f6306240a18f01063d8a1909346380418c31c4b0c918b624628ca18902861a4d1840245f8071780105dc041869345d8041820106080a18433460c0d18101c5fe4d17e0345f24d17b0345dc0a1776285dd8a1799345e00d1760285d00d1730285c58a1a0c3867e4d99e93566e4d1989321ba4b1966366498c8e362a15d8a4eb620644cd98d332520ca894329548c78f631d524c518803661c0d5850296000957d01d5e8065750115c80357000858a4c16e32850c0d01f6203a8c51160081b64b0e262a1598a4e96205b0ca96b3295a8ca131029454020e131c37d8a06832859e4b155620380c794a31d378c70e83144d00a53301d44c0213f028594c713e0345900715e6281a0ca15902807d8913d0284f00a15c0104ec0a15e620270c514101e5180753a01c4480203701c4b18a15c0105658815831439c0216292c5858816031e57cc755d31c398c514002a5140a53902856c0795a01d55c0711100807d8915401c5564d153630160ca12f630540c905031c4e00a14f31c5340414f328534ca150634538ca14c0105298d04f31c4b40714631c51d8c1456244ac0712c3185040413f01005cc60440084f4c513c0124ec0453a0103500212c3240d804143620508c994031a4f8c65393180ecc513801d3480483501134c021346294d98983062033cc782e31d340c512a01d4a006923012464021349344cd8d06832814cc712c0284b40701f6240dc0412d3244b0c613192c4c18a52f6264b98804e31d32cc512b02a4a80a522012460021260104980a12833449c0d12501c1398a1230344880a12000c47c0a11f010480c711e0344740a11a028468c911b6304640a11801c194c611601c29c041120104558811432644cc751131a010c50a6012008044a80085b64b56992c5a18ad6662958d89d566265498845f620544cad4b327524c7cdd31e134c7548315394c514402b4dc0a9350294c807d2901d49006d2101347003d17009440020c5328270c70da02841a4d10e3243640d0ea31c42cca05d92c3a58a8936293898810c32a428c94ad0083f58910792c419880923293d4c74f3319384c50d801e370074ac0084124b0f96203a0c78ec31d380c50cd029330074c90192ac020df620314c50aa00820cc60c701840988501620400c7cf331b390c54de3143fc07cc901b2f404cba00f2c0024a900835c0a0e701c3f64d0e63283f0c70d60343ec0706201c3158a0613283e0070f99343dd8c0603282498d0f56283c8c90d502820d8a0f001020d8a0ef0103158a07531c1d4c70f06283bcca07431c3ce4d0f26342098a0f13283b8040ec6343a8c70d402839c040e992c3a0ca4e6326180c50d302a3400a4cb0112a0020e463413cc70df620314c50a700838a4b0e132a380ca4de328160c50d202a33c0a4a60083718a044010368060d401c35c040d4018365880d831e358c6439314354074d3012104044d20083358a42f620340c783331d33cc50c801a2f0048af00831c060cd9343318d0cb31c318060c732830c070c7628308040c101031d8a0c00103158a0c101c304c70c131c30d8a0c2028300070c9934320cd0c63283100d0bf01c2e40301901c2f64d0213282f00d0b800c2e4c70b50282d0070b96282dc0a0b301c2d0c70b56282dc040b40102d0c70b56282cc040ba9342e0c70b60342c80a0b06282bc0a0aa31429c020a701c2b5880ac31e2acc74a931c00cc50a8012020044a60084364b50992c4218ad0562a40d8a4fe6283e989cf6621165880f432b3b4c9ceb31f394c789131d38cc54dd31436c0acd102a3380a4ca01f2f806cbb0132c403cae009294020886242698a0480282664d08763028cc90a231c11c0d09392c1b58a85d629159880a032527cc742301d028020203301140a04401c270c7043028224c609a31c26e4b099620170ca486326240c748631a140c504601e1300744201c0880440900807d89085024210cc09731c2580706031c20cc609392c2498a88232613cc504102a0cc0a4210110200205c6342418a08e3240f80a08c010230ca08e634234ca08b010224c707901c220c907801c0f40707701020407017010200ca01f31c214070760101d4040836281d00408101007d890803241f00407c01c0600a07901805c0407531c1e18807731e1d8c64743140600747300821e4b08662a211894826201fcc787e31d1f4c503c02a1280a47b0121e804472010018020700281be4c06c01c1a80706531418802068620184c506701e1980746401c01402062010184c906d92c1ad8986962518d890603140ec0a83002907807404008178c903a01c16c0705d92c1718a85a625160c503902a0bc0a403008160c705201c144ca05331c0e00a05501c0dc0705201014cc90513180d80705692c1518985032a13cc503502a0b80a44e01d0080201c0100600404c62812ccc04a32406c040480100f40304401010d8803a01d0f40684000e0d80204031c0e8ca03d31c0e8c70370100dc060383180d807047620118c784531d108c70413140fc0983e01d0f00683b0120e4044350080640401801005c07031624058070336200c8c983031e0bcc742e3140b007825012068044140100340201601c078ca02c0340a8060130100a40a02901c0a8ca02803409c070250340640a01c01005c0701f6240580a01502807009017318064c501801a0580481500808e4b02262a08588020326078c781d31406c0a81a0290500a01301e030020110340400a00e3300340a00c010014c600a620024c780831401c0980601a01004803011008020a192d27a4b09d62b2618a8956272518849162023ccac8a3271c4c986e31f17cc785931d15cc544d3141240ac3402a0b40a42b01f09806c240130480440f00f02c024010085bc1e50f0712901a400059 15 5 12 9 1 5
def s10Data := fun i => decodeNode 9 21 0xcd34387170936b849adc24b338c559c934b83146640a33326570628cbb1b5c24d326c519301cc9b195c0cdae12698e628c7808638ccae06398c624c49946240a31206d70035b849a6180a6e066981034c08146080730204b70934bf01a5f8076e12697b034bd80cdc24d2ec06976628bb8145d8046e006973028b9806dc18a2e201170079001945ba4b6206556a329b51945aa4b220c571092cb3b14c40c72c8039646278849655d882ae63d5731dabb10578c72ae0215c01eab80ed5d882b06295801cabb134424d2a603954630a9b10c40cae20c694c328a7994530ca29a0214c3278831a528c7e2062b10630a298e5198928a057106209c1934e004282635380109f98cce0c52740253a0119d0084e8c627003b3802a883134d80a621269336349980fc424b254c532a626953104a8c92586312c02a95014ca80762066925034928144980724a037100349101448804e206391d0108f81a4740a23a01f106308c1924680a230039180098800e4598822264d1131d88808448c6a22011100710019243a4b54a6550a32885992c2a4b14ac56a592c833104198a94b2590462952b10bfd881fe63eff01f7fb142964d1f6638fb01c7db13a964d1ee038f86307bb10a958a1ea656a59347731a3b8ca1dcc50ef328778083b8c9d4ac68ec31f5298e3aa4b1cc652e601073993398c794ac68e431552c96378ca9bc652de6206f994378c514ac50dc02b5280c369881a463cd20106b98cb48075a4030d4012690043480a94a63ccf31467814a964d196c68cb31c6580fa964d17e668bf628639942fd8a18a068bf62860014300c7182038c001c5f80da964d178068bc01352c9a2c98a172638b20105b81a2c98a166638b4010598142c803d4ac50af02857804a958814c63ca631d5318a2a8c714c024a601c538042980214a0d2003245118e28a4b40264a9f31d4fc960058ac026389c92c4c98e26988132c540131c4b00e25989c02c420192c4931524988002c509032b00b1a22cca1166508c01045993804c71126488892c393151c80710ac4a7262841b101c8041026488031e3918e9c8c50e40387c012390089c8060f2c407331e3998c9ccc70ea62873008398081c8c9802050709303798f8064b0c00386c6263000e1a9894c0c406401e3200e990c50ca0386462430008188c90c26286031e0099217a4b0b4c545a01c2db12968c74026385831500c96138070aac4c4e32428808148c60a26544e3142700e938c5002c504a330251921280ac02020486201a98f0d4c746a020446202198e0d4c506a638400261a80e8d4c707a034350121a98e0e80446a630360181b80e0d80206a05401620171930b98906263c2e31d1718a0b80a4020682c01f0099409c070520682701c1380d8040d04a0260192c09b1504d8802664c136240f98f04cc50260481c02a0981484cc502a034153180b8090540202a0501301e098088040d0200501000f009980300a0180200c00900b10008c7804628020260100d008c600a0240201101004008020020b200 i
def s10States := dagTrace s10Mask s10Words 6 s10Data
def s10Moves := @dagMoves 25 []
theorem s10Autos : DagMovesOK s10Mask s10Goal 25 s10Moves :=
  @dagMovesOfCheck 25 s10Mask s10Goal [] rfl
def s10Cut := dagKnownCloses s10Goal s10Cuts
def s10Tags := dagTraceTags s10Mask 35 (dagTagBases s10Words 0x1fc000000000001fc000fffc000fe00000fe03f800000000fe000000003fff 0x183060c182a54a952a2142850a1142850a1460c1830603060c183010204081 35) 6 s10Data
def s10Check := dagCheckNode s10Mask s10Goal none s10Cut 418 s10States s10Moves s10Links (0x30150b8542615080541c150585406150c0482e1209848201207048161201848300d0b834260d080341c0d05834060d0c0102e040981020040701016040181030010b8042601080041c01058040601,35) s10Tags
def s10Root (token : Nat) : Bool :=
  let state := rootState s10Words 6 token
  !dagAllowedRoot [] state.2.1 || dagLocal s10Mask s10Goal none s10Cut state ||
    dagRef 418 s10States s10Moves s10Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10RootsCheckBlock0 : treeBlock 0 32 s10Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10RootsCheckBlock32 : treeBlock 32 32 s10Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10RootsCheckBlock64 : treeBlock 64 32 s10Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10RootsCheckBlock96 : treeBlock 96 32 s10Root = true := by decide +kernel
theorem s10RootsCheck : treeBlock 0 128 s10Root = true := (@treeBlock_merge 0 64 64 s10Root (@treeBlock_merge 0 32 32 s10Root s10RootsCheckBlock0 s10RootsCheckBlock32) (@treeBlock_merge 64 32 32 s10Root s10RootsCheckBlock64 s10RootsCheckBlock96))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock0 : treeBlock 0 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock8 : treeBlock 8 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock16 : treeBlock 16 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock24 : treeBlock 24 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock32 : treeBlock 32 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock40 : treeBlock 40 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock48 : treeBlock 48 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock56 : treeBlock 56 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock64 : treeBlock 64 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock72 : treeBlock 72 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock80 : treeBlock 80 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock88 : treeBlock 88 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock96 : treeBlock 96 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock104 : treeBlock 104 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock112 : treeBlock 112 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock120 : treeBlock 120 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock128 : treeBlock 128 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock136 : treeBlock 136 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock144 : treeBlock 144 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock152 : treeBlock 152 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock160 : treeBlock 160 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock168 : treeBlock 168 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock176 : treeBlock 176 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock184 : treeBlock 184 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock192 : treeBlock 192 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock200 : treeBlock 200 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock208 : treeBlock 208 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock216 : treeBlock 216 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock224 : treeBlock 224 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock232 : treeBlock 232 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock240 : treeBlock 240 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock248 : treeBlock 248 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock256 : treeBlock 256 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock264 : treeBlock 264 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock272 : treeBlock 272 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock280 : treeBlock 280 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock288 : treeBlock 288 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock296 : treeBlock 296 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock304 : treeBlock 304 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock312 : treeBlock 312 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock320 : treeBlock 320 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock328 : treeBlock 328 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock336 : treeBlock 336 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock344 : treeBlock 344 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock352 : treeBlock 352 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock360 : treeBlock 360 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock368 : treeBlock 368 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock376 : treeBlock 376 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock384 : treeBlock 384 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock392 : treeBlock 392 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock400 : treeBlock 400 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock408 : treeBlock 408 8 s10Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10NodesBlock416 : treeBlock 416 2 s10Check = true := by decide +kernel
theorem s10Nodes : treeBlock 0 418 s10Check = true := (@treeBlock_merge 0 208 210 s10Check (@treeBlock_merge 0 104 104 s10Check (@treeBlock_merge 0 48 56 s10Check (@treeBlock_merge 0 24 24 s10Check (@treeBlock_merge 0 8 16 s10Check s10NodesBlock0 (@treeBlock_merge 8 8 8 s10Check s10NodesBlock8 s10NodesBlock16)) (@treeBlock_merge 24 8 16 s10Check s10NodesBlock24 (@treeBlock_merge 32 8 8 s10Check s10NodesBlock32 s10NodesBlock40))) (@treeBlock_merge 48 24 32 s10Check (@treeBlock_merge 48 8 16 s10Check s10NodesBlock48 (@treeBlock_merge 56 8 8 s10Check s10NodesBlock56 s10NodesBlock64)) (@treeBlock_merge 72 16 16 s10Check (@treeBlock_merge 72 8 8 s10Check s10NodesBlock72 s10NodesBlock80) (@treeBlock_merge 88 8 8 s10Check s10NodesBlock88 s10NodesBlock96)))) (@treeBlock_merge 104 48 56 s10Check (@treeBlock_merge 104 24 24 s10Check (@treeBlock_merge 104 8 16 s10Check s10NodesBlock104 (@treeBlock_merge 112 8 8 s10Check s10NodesBlock112 s10NodesBlock120)) (@treeBlock_merge 128 8 16 s10Check s10NodesBlock128 (@treeBlock_merge 136 8 8 s10Check s10NodesBlock136 s10NodesBlock144))) (@treeBlock_merge 152 24 32 s10Check (@treeBlock_merge 152 8 16 s10Check s10NodesBlock152 (@treeBlock_merge 160 8 8 s10Check s10NodesBlock160 s10NodesBlock168)) (@treeBlock_merge 176 16 16 s10Check (@treeBlock_merge 176 8 8 s10Check s10NodesBlock176 s10NodesBlock184) (@treeBlock_merge 192 8 8 s10Check s10NodesBlock192 s10NodesBlock200))))) (@treeBlock_merge 208 104 106 s10Check (@treeBlock_merge 208 48 56 s10Check (@treeBlock_merge 208 24 24 s10Check (@treeBlock_merge 208 8 16 s10Check s10NodesBlock208 (@treeBlock_merge 216 8 8 s10Check s10NodesBlock216 s10NodesBlock224)) (@treeBlock_merge 232 8 16 s10Check s10NodesBlock232 (@treeBlock_merge 240 8 8 s10Check s10NodesBlock240 s10NodesBlock248))) (@treeBlock_merge 256 24 32 s10Check (@treeBlock_merge 256 8 16 s10Check s10NodesBlock256 (@treeBlock_merge 264 8 8 s10Check s10NodesBlock264 s10NodesBlock272)) (@treeBlock_merge 280 16 16 s10Check (@treeBlock_merge 280 8 8 s10Check s10NodesBlock280 s10NodesBlock288) (@treeBlock_merge 296 8 8 s10Check s10NodesBlock296 s10NodesBlock304)))) (@treeBlock_merge 312 56 50 s10Check (@treeBlock_merge 312 24 32 s10Check (@treeBlock_merge 312 8 16 s10Check s10NodesBlock312 (@treeBlock_merge 320 8 8 s10Check s10NodesBlock320 s10NodesBlock328)) (@treeBlock_merge 336 16 16 s10Check (@treeBlock_merge 336 8 8 s10Check s10NodesBlock336 s10NodesBlock344) (@treeBlock_merge 352 8 8 s10Check s10NodesBlock352 s10NodesBlock360))) (@treeBlock_merge 368 24 26 s10Check (@treeBlock_merge 368 8 16 s10Check s10NodesBlock368 (@treeBlock_merge 376 8 8 s10Check s10NodesBlock376 s10NodesBlock384)) (@treeBlock_merge 392 16 10 s10Check (@treeBlock_merge 392 8 8 s10Check s10NodesBlock392 s10NodesBlock400) (@treeBlock_merge 408 8 2 s10Check s10NodesBlock408 s10NodesBlock416))))))

theorem s10Roots : dagCheckRoots s10Mask s10Goal none s10Cut []
    (dagRef 418 s10States s10Moves s10Links 0) s10Words 6 = true := s10RootsCheck
theorem s10Known : Known s10Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s9Stock) s1Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10Words s10Goal 7 := by
  apply lowerDag _ _ _ _ s10Autos _ _ _ s10Known _ s10Roots s10Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s10Words; decide +kernel
  · decide +kernel
  · simp only [s10Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s11Mask : Nat := 23812118
def s11Goal : Nat := 2232338
def s11Words : List Nat := [22, 22528, 720896, 2164738, 4329476, 17317904, 23068672]
def s11Fact : Nat × List Nat × Nat × Nat := (s11Mask, s11Words, 7, s11Goal)
def s11Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b5eb49c6507b98d5a928398a410c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11Words s11Goal 7 := by
  apply lowerRelabelMasked s11Rows s10Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s12Mask : Nat := 32471070
def s12Goal : Nat := 2502674
def s12Words : List Nat := [30, 30720, 983040, 2164738, 4329476, 8658952, 17317904, 31457280]
def s12Fact : Nat × List Nat × Nat × Nat := (s12Mask, s12Words, 8, s12Goal)
def s12Cuts : List (Nat × List Nat × Nat × Nat) := [s3Fact, s8Fact, s10Fact, s11Fact]
def s12Links := dagLookupLinks 0x9bd14de066e0937009b70cda0e6cc336419ac34cfb666c9336099914c2d261032fa797d04be065f012f8097c04bc8e5c8f2de396e0cb7025b432d629589cab86554528349400ca002500126ab9331499824c8326409294c938a4983221691004878643c121e09045c818640451d768eb0475823ac11c2a8e00c700237c31bc18de046e8634971a218d104632e314318a08c1245b2e2a9914c48a50c52062901138889c044b962583124489204478e23c111c188e0442a6210310808811c3e921f410f438790c3c821e030de985ba42d8216070ac28541425a6128309408462423021105086183f241f820f83076383b041d060e4306668266c13020889044082204100a032901808091c0482024100c38012c0005ffc2ff077f803fb85fd82fec07f603fb01fcc6fd877eb0bf40df9c2fce07e60bf209f466f9c37ca23e485f1c4f8837c11be081f040f6ea7b60bd98de72ef3237961bc911e442f20178653c209e084efe377b23bd81de44ef017770bb5b1dac0ece476513b091d840ec2076103ab2dd542ea8175213a78dd382e98274b0ba40dd108e8617420b9e95cf02e742738139c01ce00e6467310b9805cb84e58272c039601cb00e4c67250b9205c846e24f6fcb37e01bec2df226f80b7919bc80dd866ec037601bac2dd606e1537081b7c4dbe06de0b6e85b740db816d8236b85b544daa06d40b6909b3c6d9646c913611daba8d5c06ab1b5581aac0d5226a23b5085a840d42069d234e81a702d2e5697034a89a4c4d20368f0b4781a3c0d1e068d134225a084d0406810b3f899fc0cfe067e0b3f019f42cfa067d033e059dcacea266b5335059a80cd406652b28d193c4c9c164c1323959144c8a06450321898f4cc76263a0b1d018c14c5e162f0315918a82c4e36260b12098900c461621130f0d8742c38161b0b0d818644c2666130309058442c2206100b08018384c1c060e0307018380c18260c030585814cbf4b5f90afc817e02be655dfa2ef057742bb815d72aeb057580ba065cf0ae78173c0b9e05cf02e2a97140b8a05c21ae0857002b8005bf0ade0d6f00b7615bb02dd816ec0b7225b902d8256c00b6005ae12d7016b80b5635989acb0964c6b26059302c7916344b18158c02c3956182b0c058602c2096100af6957b02ba1d5d00ae235700ab8015bc2adc15635ab18158c0ac0356002b0015784ab8255c02ad855682ab0255802ab85544caa0154e12a6855340a98154c02a4114d28a6805330a99054c42a56652b029581494ca4a051b528d814644a3205180a8a114484a1675091282914140a0435010a80813f869f824fb0a7c893e029e844f402798537e89be04de0a6e0937009b614db026d0536809b404d90a6a153484990a4c70a638131c098644c3026105300497654bb025c892d8696a14b5025a812cc495494aa0254092a0094a34a50252812940946249c3a4d8526c093604962a4b01250492614920a490124809221491024425220090c24850a428120c49003480023f851f828fc047e023e091ec28f604743a39851cc08e414701238011c008e004700238011a4e8d0146802340119c28c8346402318518c08c6046302318118828c2145b3223d1114488814440220110f8487824372a1a890d4086a04331216990b02858042b0a131509048404420020f850782838241c020a9d0502826140c3a06010300812340902048100cc7df43ee09f58cfa447ce23e609ee28f6c27ac53d509e90cf38879c03cb19e40cf20078e13c701dea8ef4077813ba11dc08ed0876803b401d908ec0475c23ad09d588e9c874e03a609d300e90474803a309d104e880732939809cc00e546728139401c908e480722139101c880e3c4716438a09c500e1c66e1736e11b510d9c66cc136509ada8d6066ac235319a904d388698234919a30cd142688134401a184d08266eb336099a08cc46660132e119510ca426501327099380c94463e631f018e88c7406381310618800c400618430a118310c18060c0306018300c0c66060303018180c0c06041302017bacbd825e822f4017984bb8a5da12ec097600ba845d212e6197110b8425be22dd116e80b7405ae62d6096a84b4865a212cf116688b34059a02cc096318b18058a12c3116180b08258022c0016000b00058002be115f00af8057a12b731543ca9c254c12a5095280a902544229f1944d8a1c4502627b313d049e804f21275213a049c084de126c19341097564b6225b012d0496044ae1252292900944249e224f012704924a490124421218490444785239191c048d46468123309180c8aca454122a01140889c244a222409118488c04441218510c008584426321209078c838241a120a190484818640a120501020480843fa51fd00fe047f003f611f910fc047e003ee11f608fa087d003e801f400fa007c463e201e750f28879023c611e110f00477c23b831db08ed0476803b211d618e8946eae37021b518d90c6c4236011a650d208688434211a008ce8c66c4334119908cb0c6542324319108c788634431a018d00c3986182308218400c1845fc82e4d17010b8005bc22da216828b30858c62c4116108b00458002c0015f08af8057c02bc115d08ae8057402ba015c08ab18521c28e114510a28051402881142109e944f02278013a109c844e40270113610998c4c8226211300897844a4c25011280094004a0024e112700938049c024c1126009284494024a012500928048c42460123009104470c21ce10d088604430021611091083883caa1e400f10878043aca1d410ea007500390c1c800e400720039001b4a0d9086c8035c41ae00d7006a0c34c21a030d000668c334019620cb006504328019400c8106400320019000c708638031c018070c0006000300017a30bc085d842ec017410b7185b802dc016a20b40859842cc016410af184e4c27001342098104b84254412a00940847182304116108b004314214210a0085003f981f440fa007d003aa01d020e800730839801c440e0106650330019800c6306300308817860bc005d082e8017400b24058082b0815420aa0054082a0014080a0004d18260412c2096004a082310118008a104500220410c2086004300218010c0084103d281e800f02078003c001d840d8a06c0036001a080d000680034001a000cc2066002e280d5000720001 0x3fe63433731c26402840593418633442931c26303426202842733442632826103426002825f02830762029431426701e28701d25e01c05000840492c2b562018d32a40532918432842431e42331d42231c38e31426602a28602925d02804f00840393439762430a32825c0343f593441f32840693640c9354029343e39313ae92c39563538b63133662a3096292b462042a32a42832642532542132442031e41e31a26503628503525b03404e0083346281e192c3a462033531e35531d33331c2b331404c00841a32841662030b31404b0082b292c39762041832a4173294153283a831404a00840493030563441231841132841131c4126284103343c892d3aa92c35462b33262a3046292d96212b162041c32b41b32a41932741432541331f40f31b1e902b1b202714801f0eb01b0870090490083e09303fe32840532440dc3840c92c3e26263e16253df6243c762035333513633139232938932532d31e34f31d2ac3141e803513003125602a2800291de01d1b10190440083c13283ac92c3916293886252ab62038e32a40932940831e18d31425502a27f0290430083973302540283073283ac92c3016292aa62040532640432540331e3f531a18d3140420082f332438731819702440a92d40792c40662140262040132b30032938a32739331f38f31d38a31b3863192d33152a731440002b1b102728201f25301e27e01d1470130ea00f0830090410083fe3283ad92c32c62a34d6292a66201ea32a3fc3291863141dc0291af0253fb01103f00834132419e0241ae0183fd92d3fa92c3c66213c56203f932b38932734e31f32b31e34a31d2d23152a53143f802b1e50291b00271dd01f1d901d1b001b1ad0191460130e900f08000903d0083ea6293886252a46203f631e3f531a3e70291af0253f40113b300d0390083f13183f16283ee00c3ee31c2d16212a36203f231f3f031b18431414501f0e801b3ef0133ed00f07d0090380082f06243eb92c3ea62038731a2fa3192ef3182ce31414302933b0253e601d1400110370081940240ad62426e3181ce02413e0103e892c3e76201433292793253e631d29f3141ae01a19b01919301813d01207c0083f36213ec6203e931f38631b2cd31529e3143e501f1ad01b13c0130e600f07b0090360083286343d86281ea3283ce0283cd01c3d631c3e092c3de6203dc31e3da31d29d3143d401e3d001d0350083de9341e16303976243273282500343d30103dc6341c862824f0343d20103da6340a162824e03424d0283d892c3d76203d63290b531d3c431425202a27d02924c0280340083d30103d33281ba31c1be0283d49341bd6343260283d20103d09340c063432532832432832301c3ce92c3cd62a3c36200cd32a3cc31432a01e34901d32201c29c0083e3c383e29363e19353df9343c292c3dd62032932a3483293213283db31e3d931d3d531c29b31425103627c03524b0343d101e3cf01d3cb01c03300831c6343a43343c93243c16283ba6241e16303203283ad92c3ba62639e62518662029a3141d80293b501d3b301903200824a02838e6283c43282490343c30283c162824802831b01c3ba93418d62831a3283bf01c3190283bd6343183343bc01c31702831632820462004d31431f01e34701d31501c29900839e92c18662a3ba6291846281ea62031e32a3463293143282983143b901e3b801d3b701c0310083b59341e16303133282070343b39343b20343c8c383c79363c69353c59343c29323c06363be6323bb6313b663031d32a3453293123282973142470362060351d70291ac0253b401d3b10190300083a89343af32424603429662013231402f0082956203ad3263ac3253ab32402e00824402818532439792c3a862029331424501e27b01d24301c02d0083a601c1856241e26203a13142920081e192c3a46202913143a301e3a201d3a001c02c00820401c39e93020203439c01839b02839b01c39c32839a0343ae92d3aa92c3a962b3a762a3a562739f62538d32b3853272cc31529031427a02b24202a20102939d01f39901b13b0130e500f07a00902b00813232830b31c23b02839093438063039732423a03430193437f31823901c2fc93438431823d01c34c6281df62412c33039192c34c62a18d6263906203843262cb31413a01d1d601912d01102300823801c38e63437e324237028396c3839592c3946363536353006341e363139362a39262938f62838d62038332638232537d32434231e2fb31d2ca3141390351d403123c02a27502923502812b0110220082f493437863436801c2f363438462836701034163434062834b32836601036501c36401038892c38762a2fa6292ef6282c962037431437001236b01136301002100837e6343620101206283610102f36343846283600102fa9342f962837632835f01038131c35e01c35d01035c01038092c37f62a3416292ef62837e62037c31e37a31d37231436f01236a01135b01002000818693434b63437c3340b532812062836e01013893437a63411f62836d01037892c18d62a34b6291846283776203763290a131d2c831423402a27402901e0082ed3282ee31c3736242ed3283746343723342ec31c2eb6282eb62836e01c10e31c11662836e32810d31c37093436f6342ea62836d0282e96282e962836b93436a6342e86280c03341070342e76282e632836131c33f32833e31c36562036431e2f831d2e331c2c731435a00835c32810e31c2e632836131c2f86282f731c35e62035d31e33f31d2e331c35c3143590082e201c2e201c35a3283590282e101036892c36762a36662936362836262036032a35f32935b32833d31e2f631d2e031c2c63140cd02a10702935800838bc3838a93638993538693438592c38363638263537d63433c62a2f56292df6282c562037b32a37932937532837131423303627303536c01236901135701001d00835532834c6283413243440283506341376283433341e43282320343520282fc63413763034c62835062411f33034032412031834d92c34c62a34b6263403262c43141d002913501d33b01912a01101c00823103434901c34701c34663034401c1e46303436241c833023002833f01012062833e01010e31c33f62833e32834193434063433d0101ce32812731c0ad02812901c0ad62812601033b9341fc3341cd32812531c33a0341cf02812801c354c3835393635193234f63634e63534a63434863234562034233633c3322c331422f0361fb0351340293390251cc01d1aa0191240110e400d01b00832863033731c22e0341c631401900831c62033531e33431d33331c0b53141ca01d0180083306243309341c831822d03432f01c1cb31c32c92c3203141d30291d201101600822a03432a0101cb31c32401c1c632430b3182290281b932832462032300832892c32731422b02a2710292280283260123250113220100150081c632413231831f01032063431e33031b01031901001a0081cb3143170123160113150100140081c63241f802831c92c31a3263183253143240a131a0b531422702a1f70293130110130083100181f63343103281c431c30f0340a201c33692d33292c33162b32e62732d32b32b32932932732132631d31531231427002b22602a1f502931101f30e01b1d10131c30111ab00f07300901200830b31c22502822401c30b3182230283019342f463030c32430a31c2220343066283073283076243063242c162030832530531d0a131412201d0110082ff6242f23242f062430292c3016202f331a2fa3192ef3182be31422101e26f01d1210110100081203182ff93411f3182200342fe01c1203182fc6342f932421e0282f80101206282f701010e31c2f86282f73282fa9342f96342f60102e701c2e60102e50102f131c2e401c2f06202ed3142eb0122e90112e301000e0082ee3182ed3282eb6282e96280ff0282e43142e20082e201c2e76202e631e2e531d2e331c0ff01d2e10082f492c2f362a2f26292ef6282ec31421d02a26c0292ea0122e80112e001000d0082dd01811c0101f33342dd32811b31c2dc03411e01c30992d30492c30362b30062a2fd6272fb32b2f53272df3262c23152bd31426b02b21c02a1f20292de01f2db01b12301311a0110e300f07100900c0082c16282d06282c00102d46342d56282bf31c21b0342d70281326282d56302d06282d46242be3342cb3282c93242c431c2d192c2d062a2cf6262ce32a2c93262bc01d2b90191190110e200d00b0082be3342cb32821a0282c70101803282c73282c96342c831c2c60102c43342190282c001c2c192c2bf6260a16202be32a0b531921802a1f10292bb01d00a0082bc6342bb31c2b99341f03342b80342d9c382d89362d69322d36362d26352cd6342cc6202ca3362c53322c331e2c231d2bd31c2170361ef0352ba0292b70251180110e100d0090081803282160282aa6342b53182150342956202b331e2b23190080082af6242a23282a131c2af9342a83342a931c2140342ae01c29d3242a16281803282ab92c2aa6202a93252a231d2a831918d31421301e26a01d0070082a692c18662029a3141c20291c10111a900d0060081856201803140050082a13182a16281900182a46212a36202a231f2a031b18431429f01f1a901b28f01328d00f07000900400829d63421203429c01018031c29901029a63429833029631821101c29432421001c29201029592c29332a29132520f02a1ee02900300828c00c28f33428b01828c31c28c32828d6341ed33428b32828a0342b492d2b192c2b062b2ad6272ac32b2a732a2a532929e32829b32729731529031426902b20e02a1ec02928e01f28901b1c00131a800f06f00900200828731c2863241bc01028193413163427232828431c1bb0281bf01c1b69341319301db6282816241060301a701827f92c1db62a18762626f32913a31d27931926a3141a702611701206e00827132827d31c27b62826e6280ad32811401c1160100ad62811301027993427663426d6281d533427832811201c11501026e6281110101d593026f63427632411001026c6282743281070101ba0102723302713241b801026e31810f01010e01026e62810d0100ff01026f62826d33026c32410c01026a32828592c1e863528363128262a28062927e62827c62527a62013933527733127532927332527031e26b31d2693141b701e1a601a10b0120e000e06d00826701025462826601826401026201c21100821631426001225f01125e01023800823b31822301c24662022e31e22231d2153140c002626301a26101925d01825c0120cd0082593242596341bd32422c01c25801023801c23b02413201825592c25431422102923d01121300822b01c2520101e232423b31822901c1b931c24d31424a00824962025031422a01e23101d22801c24f01224e01124c01021200823831c24a01c24962424832822701c23b62021000824662024531e24431d24331c0cd31423701d20f00824002424033423632821f31c0c102823f01c22133423d31c22401023b01823832823a92c0c162523932a1bd32523731423601a23001221e01121a00821d31c23401c1be01c1be3241b90242326242313242300281b900c1b90181c701822400c22900822e62022d31922c02622b01a22a01922801822700822401022400c22501822301022262022131e22031921f02621e01d21d01a21800821901021931821b62421a02821801021600c21101821001c2156202143190cd31421301e21201920f00826562125b62025a32b25732725631f25331e25131b24b31924731524231424102b23e02723c01f23501d23301b22f01322601221c01121700920e00820b6241a40180f701820b9341fa32820a31c1060181f93281e201c1e23241f801c1d89342086301f73281a302420701c20302820401c2046242033242056250c06201ee31420201e1080120690081ff3241040101ff6341f46281fe32810301c1070101ce6281020101d06341fc0241a10181010101c70101c70181f93241f80101d33291fa3261f73141f601a1b50111a200e0660080ff0100fe0101f43261f13141f301a10001210a0110fc0100650081f131c1f00240fb0100c06201c23291ee3141ed01a1a000e06400820c62b1e562920962720662120162020032b1fd3271fb31f1f531e1f231d1ef3151ec3141b401f1a501b19f01a1090130fa0120df00f06c0090630081cb31c1ca6281ea3341980241db6281970181c931c1960181940241e692c1d86201d331e1d031d1c231419e01a19b0191930180f90120620081be0281df9341c83281e431c1bd0341bf01c1c701c1326281c63281e201c1da9341e16301c53281910241db6281df6240f60301b69341d231c19d0180f70181dc92c1db62a1866261da62013531d1d63191c131419d0260f80120610081d89340f531c0ad0280ad6280f40101d69340f331c1d50341cf0281d36341d23341ce0180f20100ad6280f10100f00101ce6280ef0101d06341cf6241cd0240ee0101cb31c1b90281ba0101c70101c63241ca92c1c93291c83260a231a1c53141b802a1b50291c401a06000819000c1c26341c133418f00c1ba01c1b901c1be0101bc0101ba0241b90181bf6301bd6241bb3301b80100f70181b69341b531c19a0181e9c381e89361e79351e59341e39321e092c1de6361dd6351d96341d76201343291d43251d131e1cc31d1c331c1c03141b70361b403519c01a19901918e0180ed01205f0081983341700281973341a732818702816f01c19e33419d32816e01c16d02816c0101af92c1a96201ae32a19b32919332805e31417c01e17701d16b01c1500081a333418303416a01c1a23341820341a133418103411e01c1903281a96341a033418f31c17f0340f76281670101976341a762816601019b93419a32816501c1640101630100fe0101903281a462a19e6291936281a36201a231e1a131d1a031417b01217601116101014f0081600100f762815f01019e93419d63415e01015d01c0f762815c01019b93419a33417e03415b01c15a01c15901015801015701c19501019462019031417a01217501115601014c00819201c15501019032819892c19762a19662919362819162018f31418c02a18a02917901217401115201014b00818d6341876280cd03418c01c0f762817301013393410633418a32817201c18562018031401f00818032818892c18762a18662918462818362018231e18131d17f3140c002917e01d05d00817a02817a6280fe01c17a62817c9340a162811e32817b0341790281753281756281756281730280f031c12962810202817301c17793417633417432817203415a02815902816701c16002815f01c16d62016931416c01e15d01d15601c05c00816302815401c1693281620281530100f031c15932816731c15d62815c01c15401c16431e16031d15631c1633140fe0111620080f031c16062815f3280f031c15d62815c02815731415400815401c15a62015931e15831d15631c15531415300817092c16f62a16e62916b62816a6200b531e11e31d16831416602a16502916102815e01e15b01d15201c05b00814c01c14c31c14d31c14d31814e32414c31c15062814f02814b01c1b2c381b19361b09351ad9341ac92c1ab62a1aa6291a86201a63361a533519f33419c32a19932918e32805a31418b03618903517d03417801e17101d15101c14a0081226340da01813a62813862412133412d3281170280d900c13562813362412a3280f90340f80280d800c0d701814492c14162812931c13f02811601010e01012932414131812702413e01c0f00100ac3180f001810e00c11632413f31811402413e01c14592c14362a14262612f62014032a11931413d02a0de00e0dc00d0d500c0590081080340d400c13a62812062811601013262813893412c63411f6281373281150101356340f732812901c1326281339341063340f632813103412801c0d300c12f63411d31c1050340d000c0f501812062811101012163412d62812c3240f30301100281293180f20281270180f001c1296281020280ef01c0ac01c0ac31c1276281260280f101c12a6341283241010341250240ee01c10003412031810f01c10e01012062810d0100fe0280fd02811c02812292c12162a11f32611e31a11d31410c02a10a0290fc02811b01a0580081196340fb03411631810f02811401810e31c11662811132810d31c0ac01c0ac31c1146280f402811301c10e31c0f462410f32811101810e00c10e31c10f31c10d02411762811533011203011002810c01c10a3280ff31c0f76281020100fd01010401c0f031c0f23281020180ff01a0fe00e0fd0080f962910862010732610631a10531410302610101e10001d0fc01c0fb0080f73180f201c0f50180f00100f76280ef0100ac01c0ac31c0f56280f40280f101c0f000c0ac31c0f031c0f23280f13180ef0180f99340f86340f63180f30240ee01c148c3814793614693513c93413b92c13963613663213462a13062612e62012b33612432a12332911a32811831410b0361090350fa0340ed02a0dd00e0db00d0cf00c0570080da3280a80340d931c0a70340ce0280d831c0b70340b60280d73280d60100e892c0e26200de31e0dc31d0d531c0563140e702a0b00290a402808e0080d431c0c50340c40340a201c0c30340a00280e26340c203409f01c0c102809e01c09d02809c0280de9340bf03409b02809a0280dc9340be0340990280980280970280cc01c0b40280b301c0d76200d33140d601e0af01d09401c08d0080bb02809201c0d20100d201c0d33280ba0280d101c0910100da92c0d962a0d86290d56280d46200d03140cb02a0c90290b90280b201e0ae01d09001c08a0080ad6280cc0100ac31c0973280cc31c0a76340ce6280cd0340c10280cb0100af6280ab01c0b09340c931c0aa0280bd01c0bc0100bb0100a032809c62809a62809201c0bd6200bc31e0b431d09431c0bb3140ba0080c792c0c662a0b76290a46280c56200c431e0c331d0c23140c102a0c00290bf0120be0110b90100550080b40100ad6280b30100ac31c0b46280b33280b79340b66340b53280a231c0b20100af31c0af6280ab0280ac0100ac31c0ad6280ab0100b09340ae31c0aa03409801c09701009601009501c0a56200a031409c01209a0110940100540080930100a032809c62809a62809531409200809201c09862009731e09631d09431c0933140910080a892c0a762a0a66290a46280a36200a231e0a131d09f31409e02a09d02909b01209901109001005300808d01008c01808c31c08d31c08b02408e62808a0100ebc380ea9360e99350e69340e592c0e462a0e36290e16200e03360df3350dd31e0db31d0cf31c0523140ca0360c80350b80340b102a0a902908f02808900807f62806b02808193408263407432808531c06a03406e01c08293007f63408163006202806101c05e01807f62907e62507d62007932907732507031407c01e05e01a05901205600e06902807962806802807793407262807632806702807433006602806001007233006502805801007032806402806e31c06701c06b01006702406a32506231d06931406802906601206501106400806262806132806001005c01001f31c05c31c05e62805d02805b01005962805801c05401c05431c05431c05662805502805301c08792c08663508463108362a08062907b62807a62007833507533107331e07131d06f31406d02a06c02906302805f01e05a01a05701205200e01f01c05001004262804f01801a01004d62401901004b01c02e62001831e01131d00831404c01e04a01904732403c31c03b31c04763403e62804032801701c04601003531804362004231401001d02301102100d00700803b32801f31c04062603f62003c32a03e32603231401601201c01100600803b31803b62800531401f00800e00c03c31f03a31b03931503831402a01f02801b03701302100f00b00900400803562801501c03401001f31c01401c03262803132401301c02f01802e62002d31e02c31900300802701802a31c02602402732802731c02862802633400f31c02501c01032802331c02001800e31c00e31c01f31c02162802032800d31c01e01c01c32801a01801901001401801862001702601601d01501a01300800e00c00e31c01162001031e00f02600d01a00a00800b32800a01000531400862000701e00601d00401c00300804e62104962004832b04532704431f04131e03d31d03631c03331b03031502b31402902b02402702201f01d01b01b01301201200c01100900900200841d92d40e92c40b62b3ff62a3f76293e46283ca6273b062139862038c32b35632733831f30d31e2da31d2b631528831426802b20d02a1eb0291b301f14901b0ec01308800f0510090010080000c9 17 5 12 11 1 5
def s12Data := fun i => decodeNode 11 23 0x655078c721499341e33484c651098c960f18f42231d844639088c920f18f41e32883e63507a4b400995c0f32a81e651068c9e0799541532982ac41058ca20a992c0f31f81ec51040c720899a41031b81f2580070e20649640c62b00325b000ca60418f40892c800c43000c9a01992c0331e806c41000cae00015c0062a002650ffa4b5fc194bfb0117f7258fe0cadfc015bf862900263cfd0c69fa008bf46217ca63efb58a1f898dbed0137da638fb803df6b103e592c7d4c40fa8c7df2c963e66207cc63af9807df2b14001c3879726cf2e4d5e5c963e0934797268f79881e5b1a3dc31e796c68f68c75e5c963d66207ac652f58c71e5c9a3d23287a6020f48079e5c9a3d001d797258f318a9e618a3cc01c796c4e004c91e4e1c3b193676326aec64d1d89943c3028787264ec58a1e0b1b3b101c77ec64ec58d1de00e3bc631762c52edc079db80ebb701c76ec60ec64d1da80ebb1934764068ec8065d8b1080132475f25ae64c99d5992bab324757258e658adccb103a862a732038e9989dccb103a001e74003ae80c51d080e3a0625733260e7807dcc99439a01c736068e6806dccb1000132472f870e364b1c6b1b38d62a71ac52e364b1c831039062871ac68e39881c6995801c386af26cd5e4d5abc9638762a70f268d5e4b1abb143846366aec6ad5cc71c0c9637e62a6fcc40df98d1ab99a37c32a6aec68de8ca5abc963766206ec652dd8ca1abb1a3726246e6668dc8c51abc9a36d6346da650db80a1b68093579346d4c68da8045abc9635862a6b0c52d61881b218f3646286b0c40d60c71b09953583296b0c40d70c79ae18a35c3286b0650d640a1ac8043580106ae64e004ca1aae1c339936672050d4a4c99cb12350636672c6ace64b1a5b1534b626696c68ce4071a4b1933901c68ec60d198819c80e34462468666cce64d19eb1a33d62867c650cf80419e999339934674068ce80959c98f80131c66f25ac38c799998eb3331c667258c398ad8749a32f01c65ec4ec38cad8749632c32961c020ca8c9d87496322314644024c8804591310323008646020c88c998731a31e01063e660c78c558749631301063664cc4c0418c992b1301262a022c540418a992313011626628c3807d8719430f03461e036c38c780099230a318616638c2a4b56d992b0562460c648c18c7582c962db62b5b7258c0588180b152db9345fc038bf989d6db1a2fc32b5b7268bd98d17b3142f73285ee020bd8c9d6dc962e062a5c0c52b80c7178b102f06285c0630bb8ca17698a2e06285d6024b818a174808ae06205c263cb84c757098a2e431c5c2038b88021708082e03265b603eb6cca16e01a2dc01b5b663a0070e15bc9b2b70285af264add8c16a3122d463656ec6aade4b1673152ce62659c654b398d15bb102b732859666cadd8d16318e2c632858e020b18cc95b99a2c431e56e63aade4b15f00e2c062657c654af8c715bb1a2bb31c576052ade4d15c01a2b802556e62a004c615ac96a8931e564632aca4b144b15a8993455c038ab989d44995a8992c550c40aa0c955418caa832a513258a98ca544b10a9f62053e63ea7d8a15098da9f01f53e650a258d14e00829c327512c68a600414c998298315512630a5a4b14899229432a522020a48c954898a28933451e03ea258d14519428c328514068a2806d4498a00131c50e648a1a4b13498e2846314d2c549a589140b14a6992c4fec509a4c713eb12a696284f6c409a64d13c1942783314d26489d8ca5349942743254d26609c4c913898f2696284d8c509b8cc13619226c31d4d26509a8c51348158010104ce0309998850700826401a4b80389880652e00925e0114bc0209780612e00925c62041c6568398d12c00825832741c63e83a4b12a18a25431e41c020948c6d0718a24c012498022930c512680824c31941c0389298912419424831541cc4090cc792198ea4331c4866288380ad0719a23f01c47e04e838c711e80fa0e0184772588d8ca91b19423831446c0348d80750700e23401b41cc488c0c911801423001341cc4089cc651381322701a44e03289c0211480c22700844e02483806111806224010446c40874c790e98ca1d02643a03a8740690e808a0e624430050860c610c80821800941c0188598810798ca0f01e41e03283c0610880e21000841e0108380a800b159ec93441463882989cf631820701c40ec427b18950131220332440603c809880f61959ec6343fc6507f8c9cf60121fc31f3d864c7d8c90fc0081f83143ec0347d8c78f61931f301a3e663a7b0c70f80121f03153d86287b4068f698a1ec0290026687ab0e0da49b1b493536925879a4d0da18e1e49323680387898c0f0c961b46243bec6c6d18d4da4961da62a3b4c407698d0da49a1d86203692687540d0ea9929b46343a4668748c78da31a1cd62439ac50738090e698e9b431c397258710ca4e21931c401038e648718c50e200d1c431c368c68704cd0e098a1b46303700206f9890dc0081bc3303700486e4060dc8081b80363692686d4c70da81a9b401f00387052a4d8a549a94a92c35c6546ba4d0a549614a62a294c525298d0d4b1014a62834e66c528cd4a53151a062034063c680c74d018a1a03342952686758d0ce99514a934334668668ca4a549618f62a31ec5263c040cab1019462831e038649880c799419031431e6505298d0c600e18c0362946506280d4a549617e62a2fcc525f9880c2b1417e6202fc63c5f8c74bf1941803142fc03a5f80d0a549a1790342f2c505e80a0bc80f14a9342e46685c98a0ba99417201c2e60685c8074a549615262a2a4c52549880b600f16c6282a4c40548ca0b498a15231c2ce0545480a4a918f1623142c40105880a0a931415f3282be03c5498a0ae01415c01d2a4c4054cc78a998e9533142ae63854cc50a980e1540082a6038548070a531414b028296648530c60a698e14c01c29601052806c00e1c0ed9361db26a3b64b09ec9614462a27ac4c4f4c60a099513d31827c0384f80a89ec9a0ed92c1dac504e98d876c9a13732826ec643b58d09ab150ed934262c504c80d098b130ed63425ec403b58a09619212c3361dac684958a09499212562824c050498090929950ed3291db25846d8a88db1412032623663446cc508d81411c01a2366503b58d08c98a0ed628218c50458cc08631411301c2260604300608881410c31c21a6384380908680e10c0361da6504280d476b100fb3261f66343ecc507d80e1040261f60304080787d80e8fb01a1fa01c3f40207e80e0fb0081f60683b64d07731a0ee6281ee6303b98a07a0140f40241dc6503bcc607798e0f00181de0383b80a876809801c3811326c2264d444c960e702a1cf2682264b044b15089629112c683898804499b089335113268378c7844c9a0dc31d1132583418a8683148d06201ac03c3598a0683100d03281a20383480706898a0d031c112c5032c0d06598e0cc01019606c224c706481a88992c172c542e58805c98f0b931d1726282e40a85c8148b90121720222e58805d18f0ba3141740102e80405c81a089934164c682c8ca0593140b33281660202c80a844c9a0aa62815e6382a98a05598e0ac0101560682a80a444c9609062a120c5224188052b1409062012063c240c74481940a03141200542400a44831409c012120c502680444831009131e12263a244c504a98e09131412203824802048808090028112c50228c704598e08c0241160202280204480780192c0a4c6a148c7042b1885262a0a52602058c040b148526290f8c4a1f18803e00f07c6280a4c401498a03c99a8529340ec6501d8cc42919807431e0a46601c8c74291940703140a46381b80a8290148520100d664a190c50320148640240ce024190044320040640280a4c50180ca03000806001e0a4c5016c0a02d98e05c0100b60341498a02c00e0580120a4c5014c0a02998e05401c0a601c1480240080805001809ec420098902680f04a01c0960321298800119580263408c020118c9c0118f802620084628108c780131303e62007c64c0f8c740118f8376280766360dcc541b98a03701306e6380098a01a00803431b004c500c4c901898a80201805ec400b0c781618c82c3140046380a80ac0131402531c04e6680940701281380231c04603e0098a00f19401e31c03e03807806c0119401c0130040300680400cb1001302602603a04c0680980c0140080260240098800698f00d02601a638038068068088023280140200280240131000301e00603a00cc500280e00300800601000802000864800 i
def s12States := dagTrace s12Mask s12Words 7 s12Data
def s12Moves := @dagMoves 25 []
theorem s12Autos : DagMovesOK s12Mask s12Goal 25 s12Moves :=
  @dagMovesOfCheck 25 s12Mask s12Goal [] rfl
def s12Cut := dagKnownCloses s12Goal s12Cuts
def s12Tags := dagTraceTags s12Mask 63 (dagTagBases s12Words 0xff8000000000000000000000000ff80001ff007fc00000000001ff007fc0000ff800000000003fe00ffffc0000000000000007fffe0000000000000003ffff 0xe070381c0e07038128944a25128944a104824120904824110482412090482410a05028140a0502830180c06030180c0180c06030180c0600c06030180c0603 63) 7 s12Data
def s12Check := dagCheckNode s12Mask s12Goal none s12Cut 1067 s12States s12Moves s12Links (0x30150b8542c150985420150705416150185404150c0482e120b0482612080481c120584806120104830110b8442c110984420110704416110184404110c0342e0d0b034260d080341c0d05834060d01034300c0b8302c0c09830200c07030160c01830040c0c0102e040b0102604080101c040581006040101030010b8042c01098042001070041601018040401,63) s12Tags
def s12Root (token : Nat) : Bool :=
  let state := rootState s12Words 7 token
  !dagAllowedRoot [] state.2.1 || dagLocal s12Mask s12Goal none s12Cut state ||
    dagRef 1067 s12States s12Moves s12Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12RootsCheckBlock0 : treeBlock 0 32 s12Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12RootsCheckBlock32 : treeBlock 32 32 s12Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12RootsCheckBlock64 : treeBlock 64 32 s12Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12RootsCheckBlock96 : treeBlock 96 32 s12Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12RootsCheckBlock128 : treeBlock 128 32 s12Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12RootsCheckBlock160 : treeBlock 160 32 s12Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12RootsCheckBlock192 : treeBlock 192 32 s12Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12RootsCheckBlock224 : treeBlock 224 32 s12Root = true := by decide +kernel
theorem s12RootsCheck : treeBlock 0 256 s12Root = true := (@treeBlock_merge 0 128 128 s12Root (@treeBlock_merge 0 64 64 s12Root (@treeBlock_merge 0 32 32 s12Root s12RootsCheckBlock0 s12RootsCheckBlock32) (@treeBlock_merge 64 32 32 s12Root s12RootsCheckBlock64 s12RootsCheckBlock96)) (@treeBlock_merge 128 64 64 s12Root (@treeBlock_merge 128 32 32 s12Root s12RootsCheckBlock128 s12RootsCheckBlock160) (@treeBlock_merge 192 32 32 s12Root s12RootsCheckBlock192 s12RootsCheckBlock224)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock0 : treeBlock 0 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock8 : treeBlock 8 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock16 : treeBlock 16 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock24 : treeBlock 24 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock32 : treeBlock 32 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock40 : treeBlock 40 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock48 : treeBlock 48 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock56 : treeBlock 56 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock64 : treeBlock 64 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock72 : treeBlock 72 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock80 : treeBlock 80 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock88 : treeBlock 88 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock96 : treeBlock 96 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock104 : treeBlock 104 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock112 : treeBlock 112 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock120 : treeBlock 120 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock128 : treeBlock 128 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock136 : treeBlock 136 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock144 : treeBlock 144 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock152 : treeBlock 152 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock160 : treeBlock 160 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock168 : treeBlock 168 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock176 : treeBlock 176 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock184 : treeBlock 184 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock192 : treeBlock 192 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock200 : treeBlock 200 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock208 : treeBlock 208 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock216 : treeBlock 216 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock224 : treeBlock 224 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock232 : treeBlock 232 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock240 : treeBlock 240 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock248 : treeBlock 248 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock256 : treeBlock 256 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock264 : treeBlock 264 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock272 : treeBlock 272 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock280 : treeBlock 280 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock288 : treeBlock 288 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock296 : treeBlock 296 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock304 : treeBlock 304 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock312 : treeBlock 312 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock320 : treeBlock 320 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock328 : treeBlock 328 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock336 : treeBlock 336 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock344 : treeBlock 344 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock352 : treeBlock 352 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock360 : treeBlock 360 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock368 : treeBlock 368 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock376 : treeBlock 376 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock384 : treeBlock 384 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock392 : treeBlock 392 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock400 : treeBlock 400 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock408 : treeBlock 408 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock416 : treeBlock 416 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock424 : treeBlock 424 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock432 : treeBlock 432 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock440 : treeBlock 440 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock448 : treeBlock 448 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock456 : treeBlock 456 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock464 : treeBlock 464 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock472 : treeBlock 472 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock480 : treeBlock 480 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock488 : treeBlock 488 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock496 : treeBlock 496 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock504 : treeBlock 504 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock512 : treeBlock 512 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock520 : treeBlock 520 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock528 : treeBlock 528 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock536 : treeBlock 536 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock544 : treeBlock 544 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock552 : treeBlock 552 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock560 : treeBlock 560 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock568 : treeBlock 568 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock576 : treeBlock 576 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock584 : treeBlock 584 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock592 : treeBlock 592 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock600 : treeBlock 600 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock608 : treeBlock 608 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock616 : treeBlock 616 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock624 : treeBlock 624 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock632 : treeBlock 632 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock640 : treeBlock 640 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock648 : treeBlock 648 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock656 : treeBlock 656 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock664 : treeBlock 664 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock672 : treeBlock 672 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock680 : treeBlock 680 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock688 : treeBlock 688 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock696 : treeBlock 696 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock704 : treeBlock 704 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock712 : treeBlock 712 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock720 : treeBlock 720 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock728 : treeBlock 728 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock736 : treeBlock 736 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock744 : treeBlock 744 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock752 : treeBlock 752 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock760 : treeBlock 760 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock768 : treeBlock 768 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock776 : treeBlock 776 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock784 : treeBlock 784 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock792 : treeBlock 792 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock800 : treeBlock 800 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock808 : treeBlock 808 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock816 : treeBlock 816 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock824 : treeBlock 824 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock832 : treeBlock 832 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock840 : treeBlock 840 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock848 : treeBlock 848 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock856 : treeBlock 856 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock864 : treeBlock 864 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock872 : treeBlock 872 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock880 : treeBlock 880 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock888 : treeBlock 888 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock896 : treeBlock 896 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock904 : treeBlock 904 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock912 : treeBlock 912 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock920 : treeBlock 920 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock928 : treeBlock 928 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock936 : treeBlock 936 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock944 : treeBlock 944 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock952 : treeBlock 952 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock960 : treeBlock 960 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock968 : treeBlock 968 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock976 : treeBlock 976 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock984 : treeBlock 984 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock992 : treeBlock 992 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock1000 : treeBlock 1000 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock1008 : treeBlock 1008 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock1016 : treeBlock 1016 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock1024 : treeBlock 1024 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock1032 : treeBlock 1032 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock1040 : treeBlock 1040 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock1048 : treeBlock 1048 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock1056 : treeBlock 1056 8 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12NodesBlock1064 : treeBlock 1064 3 s12Check = true := by decide +kernel
theorem s12Nodes : treeBlock 0 1067 s12Check = true := (@treeBlock_merge 0 536 531 s12Check (@treeBlock_merge 0 264 272 s12Check (@treeBlock_merge 0 128 136 s12Check (@treeBlock_merge 0 64 64 s12Check (@treeBlock_merge 0 32 32 s12Check (@treeBlock_merge 0 16 16 s12Check (@treeBlock_merge 0 8 8 s12Check s12NodesBlock0 s12NodesBlock8) (@treeBlock_merge 16 8 8 s12Check s12NodesBlock16 s12NodesBlock24)) (@treeBlock_merge 32 16 16 s12Check (@treeBlock_merge 32 8 8 s12Check s12NodesBlock32 s12NodesBlock40) (@treeBlock_merge 48 8 8 s12Check s12NodesBlock48 s12NodesBlock56))) (@treeBlock_merge 64 32 32 s12Check (@treeBlock_merge 64 16 16 s12Check (@treeBlock_merge 64 8 8 s12Check s12NodesBlock64 s12NodesBlock72) (@treeBlock_merge 80 8 8 s12Check s12NodesBlock80 s12NodesBlock88)) (@treeBlock_merge 96 16 16 s12Check (@treeBlock_merge 96 8 8 s12Check s12NodesBlock96 s12NodesBlock104) (@treeBlock_merge 112 8 8 s12Check s12NodesBlock112 s12NodesBlock120)))) (@treeBlock_merge 128 64 72 s12Check (@treeBlock_merge 128 32 32 s12Check (@treeBlock_merge 128 16 16 s12Check (@treeBlock_merge 128 8 8 s12Check s12NodesBlock128 s12NodesBlock136) (@treeBlock_merge 144 8 8 s12Check s12NodesBlock144 s12NodesBlock152)) (@treeBlock_merge 160 16 16 s12Check (@treeBlock_merge 160 8 8 s12Check s12NodesBlock160 s12NodesBlock168) (@treeBlock_merge 176 8 8 s12Check s12NodesBlock176 s12NodesBlock184))) (@treeBlock_merge 192 32 40 s12Check (@treeBlock_merge 192 16 16 s12Check (@treeBlock_merge 192 8 8 s12Check s12NodesBlock192 s12NodesBlock200) (@treeBlock_merge 208 8 8 s12Check s12NodesBlock208 s12NodesBlock216)) (@treeBlock_merge 224 16 24 s12Check (@treeBlock_merge 224 8 8 s12Check s12NodesBlock224 s12NodesBlock232) (@treeBlock_merge 240 8 16 s12Check s12NodesBlock240 (@treeBlock_merge 248 8 8 s12Check s12NodesBlock248 s12NodesBlock256)))))) (@treeBlock_merge 264 136 136 s12Check (@treeBlock_merge 264 64 72 s12Check (@treeBlock_merge 264 32 32 s12Check (@treeBlock_merge 264 16 16 s12Check (@treeBlock_merge 264 8 8 s12Check s12NodesBlock264 s12NodesBlock272) (@treeBlock_merge 280 8 8 s12Check s12NodesBlock280 s12NodesBlock288)) (@treeBlock_merge 296 16 16 s12Check (@treeBlock_merge 296 8 8 s12Check s12NodesBlock296 s12NodesBlock304) (@treeBlock_merge 312 8 8 s12Check s12NodesBlock312 s12NodesBlock320))) (@treeBlock_merge 328 32 40 s12Check (@treeBlock_merge 328 16 16 s12Check (@treeBlock_merge 328 8 8 s12Check s12NodesBlock328 s12NodesBlock336) (@treeBlock_merge 344 8 8 s12Check s12NodesBlock344 s12NodesBlock352)) (@treeBlock_merge 360 16 24 s12Check (@treeBlock_merge 360 8 8 s12Check s12NodesBlock360 s12NodesBlock368) (@treeBlock_merge 376 8 16 s12Check s12NodesBlock376 (@treeBlock_merge 384 8 8 s12Check s12NodesBlock384 s12NodesBlock392))))) (@treeBlock_merge 400 64 72 s12Check (@treeBlock_merge 400 32 32 s12Check (@treeBlock_merge 400 16 16 s12Check (@treeBlock_merge 400 8 8 s12Check s12NodesBlock400 s12NodesBlock408) (@treeBlock_merge 416 8 8 s12Check s12NodesBlock416 s12NodesBlock424)) (@treeBlock_merge 432 16 16 s12Check (@treeBlock_merge 432 8 8 s12Check s12NodesBlock432 s12NodesBlock440) (@treeBlock_merge 448 8 8 s12Check s12NodesBlock448 s12NodesBlock456))) (@treeBlock_merge 464 32 40 s12Check (@treeBlock_merge 464 16 16 s12Check (@treeBlock_merge 464 8 8 s12Check s12NodesBlock464 s12NodesBlock472) (@treeBlock_merge 480 8 8 s12Check s12NodesBlock480 s12NodesBlock488)) (@treeBlock_merge 496 16 24 s12Check (@treeBlock_merge 496 8 8 s12Check s12NodesBlock496 s12NodesBlock504) (@treeBlock_merge 512 8 16 s12Check s12NodesBlock512 (@treeBlock_merge 520 8 8 s12Check s12NodesBlock520 s12NodesBlock528))))))) (@treeBlock_merge 536 264 267 s12Check (@treeBlock_merge 536 128 136 s12Check (@treeBlock_merge 536 64 64 s12Check (@treeBlock_merge 536 32 32 s12Check (@treeBlock_merge 536 16 16 s12Check (@treeBlock_merge 536 8 8 s12Check s12NodesBlock536 s12NodesBlock544) (@treeBlock_merge 552 8 8 s12Check s12NodesBlock552 s12NodesBlock560)) (@treeBlock_merge 568 16 16 s12Check (@treeBlock_merge 568 8 8 s12Check s12NodesBlock568 s12NodesBlock576) (@treeBlock_merge 584 8 8 s12Check s12NodesBlock584 s12NodesBlock592))) (@treeBlock_merge 600 32 32 s12Check (@treeBlock_merge 600 16 16 s12Check (@treeBlock_merge 600 8 8 s12Check s12NodesBlock600 s12NodesBlock608) (@treeBlock_merge 616 8 8 s12Check s12NodesBlock616 s12NodesBlock624)) (@treeBlock_merge 632 16 16 s12Check (@treeBlock_merge 632 8 8 s12Check s12NodesBlock632 s12NodesBlock640) (@treeBlock_merge 648 8 8 s12Check s12NodesBlock648 s12NodesBlock656)))) (@treeBlock_merge 664 64 72 s12Check (@treeBlock_merge 664 32 32 s12Check (@treeBlock_merge 664 16 16 s12Check (@treeBlock_merge 664 8 8 s12Check s12NodesBlock664 s12NodesBlock672) (@treeBlock_merge 680 8 8 s12Check s12NodesBlock680 s12NodesBlock688)) (@treeBlock_merge 696 16 16 s12Check (@treeBlock_merge 696 8 8 s12Check s12NodesBlock696 s12NodesBlock704) (@treeBlock_merge 712 8 8 s12Check s12NodesBlock712 s12NodesBlock720))) (@treeBlock_merge 728 32 40 s12Check (@treeBlock_merge 728 16 16 s12Check (@treeBlock_merge 728 8 8 s12Check s12NodesBlock728 s12NodesBlock736) (@treeBlock_merge 744 8 8 s12Check s12NodesBlock744 s12NodesBlock752)) (@treeBlock_merge 760 16 24 s12Check (@treeBlock_merge 760 8 8 s12Check s12NodesBlock760 s12NodesBlock768) (@treeBlock_merge 776 8 16 s12Check s12NodesBlock776 (@treeBlock_merge 784 8 8 s12Check s12NodesBlock784 s12NodesBlock792)))))) (@treeBlock_merge 800 136 131 s12Check (@treeBlock_merge 800 64 72 s12Check (@treeBlock_merge 800 32 32 s12Check (@treeBlock_merge 800 16 16 s12Check (@treeBlock_merge 800 8 8 s12Check s12NodesBlock800 s12NodesBlock808) (@treeBlock_merge 816 8 8 s12Check s12NodesBlock816 s12NodesBlock824)) (@treeBlock_merge 832 16 16 s12Check (@treeBlock_merge 832 8 8 s12Check s12NodesBlock832 s12NodesBlock840) (@treeBlock_merge 848 8 8 s12Check s12NodesBlock848 s12NodesBlock856))) (@treeBlock_merge 864 32 40 s12Check (@treeBlock_merge 864 16 16 s12Check (@treeBlock_merge 864 8 8 s12Check s12NodesBlock864 s12NodesBlock872) (@treeBlock_merge 880 8 8 s12Check s12NodesBlock880 s12NodesBlock888)) (@treeBlock_merge 896 16 24 s12Check (@treeBlock_merge 896 8 8 s12Check s12NodesBlock896 s12NodesBlock904) (@treeBlock_merge 912 8 16 s12Check s12NodesBlock912 (@treeBlock_merge 920 8 8 s12Check s12NodesBlock920 s12NodesBlock928))))) (@treeBlock_merge 936 64 67 s12Check (@treeBlock_merge 936 32 32 s12Check (@treeBlock_merge 936 16 16 s12Check (@treeBlock_merge 936 8 8 s12Check s12NodesBlock936 s12NodesBlock944) (@treeBlock_merge 952 8 8 s12Check s12NodesBlock952 s12NodesBlock960)) (@treeBlock_merge 968 16 16 s12Check (@treeBlock_merge 968 8 8 s12Check s12NodesBlock968 s12NodesBlock976) (@treeBlock_merge 984 8 8 s12Check s12NodesBlock984 s12NodesBlock992))) (@treeBlock_merge 1000 32 35 s12Check (@treeBlock_merge 1000 16 16 s12Check (@treeBlock_merge 1000 8 8 s12Check s12NodesBlock1000 s12NodesBlock1008) (@treeBlock_merge 1016 8 8 s12Check s12NodesBlock1016 s12NodesBlock1024)) (@treeBlock_merge 1032 16 19 s12Check (@treeBlock_merge 1032 8 8 s12Check s12NodesBlock1032 s12NodesBlock1040) (@treeBlock_merge 1048 8 11 s12Check s12NodesBlock1048 (@treeBlock_merge 1056 8 3 s12Check s12NodesBlock1056 s12NodesBlock1064))))))))

theorem s12Roots : dagCheckRoots s12Mask s12Goal none s12Cut []
    (dagRef 1067 s12States s12Moves s12Links 0) s12Words 7 = true := s12RootsCheck
theorem s12Known : Known s12Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s11Stock) s10Stock) s8Stock) s3Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12Words s12Goal 8 := by
  apply lowerDag _ _ _ _ s12Autos _ _ _ s12Known _ s12Roots s12Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s12Words; decide +kernel
  · decide +kernel
  · simp only [s12Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel


def s13Mask : Nat := 28339227
def s13Goal : Nat := 3154962
def s13Words : List Nat := [27, 27648, 1049601, 2099202, 8396808, 16793616, 28311552]
def s13Fact : Nat × List Nat × Nat × Nat := (s13Mask, s13Words, 7, s13Goal)
def s13Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab47366b54a307b128398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13Words s13Goal 7 := by
  apply lowerRelabelMasked s13Rows s5Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s14Mask : Nat := 20545555
def s14Goal : Nat := 3178514
def s14Words : List Nat := [19, 622592, 1081345, 2162690, 17301520, 19922944]
def s14Fact : Nat × List Nat × Nat × Nat := (s14Mask, s14Words, 6, s14Goal)
def s14Cuts : List (Nat × List Nat × Nat × Nat) := []
def s14Links := dagLookupLinks 0x212184060e183820e0838208380120007f85fc17f01fc07e09f807c8df207c05f007c01f007a8dd4b7501d217481d01728dca07205c806cadb206c05ae16b81ae06b05a446901a216805a0068019e1622d86161058025f857e05f057c05e856e65b816c15b016c05b016a15a8168153394c053014825185460500d3e14f053c04d8d3414c853204c053004c0130046ad1a0468116245811604489120448112043890e043810a23e24f803d08f403c84f013b08ec03a84e813a00e803908e023800de13704c2d3080c203004be12f80bc12d10b212c80b012c00ae12b80ae02b04aa12a8094b2500921248092024809202214861218084121008402084820200466d19806411900640188460117845a216045611488501140050013844e013804c113004c012843e60f803c10f003c00838010 0x154038a9010540082aa4d152050a801c56e202b0cd156650a701c52b1a10989144638a101c51c9a2818c13e6689d6344cb10184c51220103092c3031026cca934652983284118f178c75066288f02a16014a40021220384731c23314250ca1260209101c16c962598a496c409532a491929d0c788a63a75314480150c80a51e0108d3284480e224ca1192608b634451942200a10c0387001c0e8140824b10ac4c5f6204219520cc78c463a82314378150700a50203a730083b1941e4070f06507e01c3c18c0bcc70f20207a6203b18e9e0c689262872011380041d98a0e46507001c0f4961fd8a4fac4c486203e1951ecca4ee6507531e2698e9d0c50e6054220293880e9bc020dac506c028213121ae4c0d4650690283098e100070cc6383f0283280e034070c6c486132801c9619d8a4c8c4c626203018f17cc74bc6283e02a00814974074880105b31c2d00e160c70ae0382f31420004034c508e010556202a18f14cc74a4638463142880f1400749e0383f00821312124c70866384331825312124ca08e020463242198e01c07084c4806028200080fcc6005258596262b3129398909ac404c3292598f120c748a6284402a080149040747c0103b3281c00e0e0040786683a3241c98e0dc0a04a63834328059940bcc705c6301892c14b150598a454c403532a1998d0c8c506203c30012168088b00204a638266200d18e894c503e03a1d0080d31407cca03e6501d01c0bc960a98a832c52296201419509cca4486502331e1118a0840a4400241e0110e004068ca016038040280500e050c7012050080280380e0458900c038090180680e0280400e6300c6200598a010074120340801203004010ca0332581862a0bb148598802a652133260918f040c501e0540e0290281400c04804022010085301fa900f93c07a9c03b4b81d2380e50e06e800363701a9a00bcb805c3d02d1b00f8ac06c3602e0000f 14 5 12 8 1 5
def s14Data := fun i => decodeNode 8 20 0xc40a7334a7328a7934a8028a801ca801ca703f00634a503e009349f31ca101ca16309f3349f03d006349d03b0032a9832998620993289803a006298f32a8f32893010933258f01c9102a8f0088f039003288d93088634883288832889028880370001c866268132a8131e813148101d81036006296f01c7e6266f32a6f3296f620780107931a783286f6287631e6f3146f02a6f3287201d6f01c700086f035006286c0286c93069328690286902f006295d31c6501c656265d624636205d3286131e5d31d5d3145d01d5d02e0031c5a01c5a6263e31c5701c576253e6204f31e4f31d4f31c4f01e4f01d4f01c4f6243e6203e3293e31e3e624493284931d3e01047324463143e02a3e31c436244201d3e010403183f0083e02d00334373283b3243731c37010380283701f0032a2c3283431a2c3142c01e2c0122c31c2f3182e0112c0082c01b0062a1c6201c32a1c3291c62025314253281c31e1c3141c0291c0121c3281f0111c01c1d0081c017003281a92c0162a0162901620013290131c143260131e01624113140102a010290101c0d62006314060100a01a06012063180700806028013280401201011010080100f00 i
def s14States := dagTrace s14Mask s14Words 5 s14Data
def s14Moves := @dagMoves 25 []
theorem s14Autos : DagMovesOK s14Mask s14Goal 25 s14Moves :=
  @dagMovesOfCheck 25 s14Mask s14Goal [] rfl
def s14Cut := dagKnownCloses s14Goal s14Cuts
def s14Tags := dagTraceTags s14Mask 20 (dagTagBases s14Words 0xff000000f0f000f0ff0000f00000ff 0x88888ccccc22222111116666611111 20) 5 s14Data
def s14Check := dagCheckNode s14Mask s14Goal none s14Cut 174 s14States s14Moves s14Links (0xc05426150805400150c05026140805000140c03c260f0803c000f0c01026040801000040c0042601080040001,20) s14Tags
def s14Root (token : Nat) : Bool :=
  let state := rootState s14Words 5 token
  !dagAllowedRoot [] state.2.1 || dagLocal s14Mask s14Goal none s14Cut state ||
    dagRef 174 s14States s14Moves s14Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14RootsCheckBlock0 : treeBlock 0 32 s14Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14RootsCheckBlock32 : treeBlock 32 32 s14Root = true := by decide +kernel
theorem s14RootsCheck : treeBlock 0 64 s14Root = true := (@treeBlock_merge 0 32 32 s14Root s14RootsCheckBlock0 s14RootsCheckBlock32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14NodesBlock0 : treeBlock 0 8 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14NodesBlock8 : treeBlock 8 8 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14NodesBlock16 : treeBlock 16 8 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14NodesBlock24 : treeBlock 24 8 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14NodesBlock32 : treeBlock 32 8 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14NodesBlock40 : treeBlock 40 8 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14NodesBlock48 : treeBlock 48 8 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14NodesBlock56 : treeBlock 56 8 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14NodesBlock64 : treeBlock 64 8 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14NodesBlock72 : treeBlock 72 8 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14NodesBlock80 : treeBlock 80 8 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14NodesBlock88 : treeBlock 88 8 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14NodesBlock96 : treeBlock 96 8 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14NodesBlock104 : treeBlock 104 8 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14NodesBlock112 : treeBlock 112 8 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14NodesBlock120 : treeBlock 120 8 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14NodesBlock128 : treeBlock 128 8 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14NodesBlock136 : treeBlock 136 8 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14NodesBlock144 : treeBlock 144 8 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14NodesBlock152 : treeBlock 152 8 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14NodesBlock160 : treeBlock 160 8 s14Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14NodesBlock168 : treeBlock 168 6 s14Check = true := by decide +kernel
theorem s14Nodes : treeBlock 0 174 s14Check = true := (@treeBlock_merge 0 88 86 s14Check (@treeBlock_merge 0 40 48 s14Check (@treeBlock_merge 0 16 24 s14Check (@treeBlock_merge 0 8 8 s14Check s14NodesBlock0 s14NodesBlock8) (@treeBlock_merge 16 8 16 s14Check s14NodesBlock16 (@treeBlock_merge 24 8 8 s14Check s14NodesBlock24 s14NodesBlock32))) (@treeBlock_merge 40 24 24 s14Check (@treeBlock_merge 40 8 16 s14Check s14NodesBlock40 (@treeBlock_merge 48 8 8 s14Check s14NodesBlock48 s14NodesBlock56)) (@treeBlock_merge 64 8 16 s14Check s14NodesBlock64 (@treeBlock_merge 72 8 8 s14Check s14NodesBlock72 s14NodesBlock80)))) (@treeBlock_merge 88 40 46 s14Check (@treeBlock_merge 88 16 24 s14Check (@treeBlock_merge 88 8 8 s14Check s14NodesBlock88 s14NodesBlock96) (@treeBlock_merge 104 8 16 s14Check s14NodesBlock104 (@treeBlock_merge 112 8 8 s14Check s14NodesBlock112 s14NodesBlock120))) (@treeBlock_merge 128 24 22 s14Check (@treeBlock_merge 128 8 16 s14Check s14NodesBlock128 (@treeBlock_merge 136 8 8 s14Check s14NodesBlock136 s14NodesBlock144)) (@treeBlock_merge 152 8 14 s14Check s14NodesBlock152 (@treeBlock_merge 160 8 6 s14Check s14NodesBlock160 s14NodesBlock168)))))

theorem s14Roots : dagCheckRoots s14Mask s14Goal none s14Cut []
    (dagRef 174 s14States s14Moves s14Links 0) s14Words 5 = true := s14RootsCheck
theorem s14Known : Known s14Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14Words s14Goal 6 := by
  apply lowerDag _ _ _ _ s14Autos _ _ _ s14Known _ s14Roots s14Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s14Words; decide +kernel
  · decide +kernel
  · simp only [s14Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    exact False.elim h


def s15Mask : Nat := 11894795
def s15Goal : Nat := 3440642
def s15Words : List Nat := [11, 360448, 1081345, 2162690, 8650760, 11534336]
def s15Fact : Nat × List Nat × Nat × Nat := (s15Mask, s15Words, 6, s15Goal)
def s15Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17c5a951ce200b9ac5a928398b2209f0 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : Lower s15Mask s15Words s15Goal 6 := by
  apply lowerRelabelMasked s15Rows s14Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s16Mask : Nat := 11545611
def s16Goal : Nat := 3154946
def s16Words : List Nat := [11, 11264, 1049601, 2099202, 8396808, 11534336]
def s16Fact : Nat × List Nat × Nat × Nat := (s16Mask, s16Words, 6, s16Goal)
def s16Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17c5a951ce400c60f73128398ad2094b 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Stock : Lower s16Mask s16Words s16Goal 6 := by
  apply lowerRelabelMasked s16Rows s14Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s17Mask : Nat := 11906059
def s17Goal : Nat := 3449858
def s17Words : List Nat := [11, 11264, 360448, 1082369, 2164738, 8658952, 11534336]
def s17Fact : Nat × List Nat × Nat × Nat := (s17Mask, s17Words, 7, s17Goal)
def s17Cuts : List (Nat × List Nat × Nat × Nat) := [s15Fact, s16Fact]
def s17Links := dagLookupLinks 0x186830c0e142c243838b0516081c101808f0105fa4bf037e02fc05f61bec17d82ee6dda1bb41750ee90dd20ba417406e51dc24b8036f86dc1db80b7016d0ada05b40b6056c02d805ac2b5436a82d40da42b4436882d105a01b3476682cc0d63babc55706a92d520aa4150a29d25381a7014e029b0d303a5854a0a9405261a4454882900d1e1a3c147068e051069edb3d067814ec29d813a86740ce809d01390a6664ca1990330125f0cbe097452e06591cb2096032b86560caa195032a025024a0093c327064d0c98192c325824a0c940928122963a5c7218bd517822e0c5c08b4316062c045808ac315822b0456089c90e2e1c0438086850c8619042a485030a02130c260840708021004200834706820d041a0834102a1eccbd237986f285e503c81774eec91d713ac17542e90dcd2b9627282e501ca039407052e081b84b7006d46da05b30b6226c40d805a46348068c2d1059d2b3a06702ce019b0b3416680cc8597131e86382c58d8b031036200c385860b0c06142bf1d7e02fa15f02bd857b02f605ec0bc897902f205e02b8216f0ade059d0b305650aca05902b0115e12ba15686ac855712ac15580aa8553129e45382a7014a229025184a28543128605082a085400a8004fc29e0d372a6e04dc09a8935026a04d409a8133126604cc095a112ca24043c687810f0218340d27f90fd11fa03f027e00fb09f033dc27b80f609dc83b427588eb01c4938427080de19b6336446c04d611ac035426798cd1198132846500ca019403280638cba697402e425c80b8096842d005984b0196002a105400a8015002a0053089e413c027424e049c0132326404c80980930025c24b8097012a223cc47808e091a122c44124810902020023e8c7d00f621e823c847900f011e003b847700ee01dc03b807608ea11c0a37846e08d821b0036006250c40188031006200c2118022f085450a80140827844f009c11380258c4b00960124424804808900120023844418880110021844208840108020843f107e00fc01aa834086800d00198430185e10bc017042e005630ac0150429085200a40140428004e109c0138026084c009420ea004c8004 0x1a131c090cc18c0286500a1933346780a19832862c0a0b3328644cd19b31c6680712a63064d89198328644c90f231c6500719592c64d89877620648ca991326380c786531d3acc517a029618075800115f4035710086280a18f31c6240d18e0100740918a0106318a18b3286240917a3346140a17f01c5d8031790285e40a1863346140d17801060c0d18201c600cd17f0345f58d17c0345e4071790285e8cd1780285d0071740285d8cd1750345cc0a1710286830e19f9366764c87692c6718d99963237d8a8636293a988197336658cd590334634cc94032a248ca55531e3fcc75413146200d9870356100a5810255f80757b0195dc0457200d5c0021513284ec0a1626245864c1506345b8ca16d3184e80d07592c3758a8626293a58816b3295a8c652b02944402167624370cd14f3284e00a16501c5958a167934598c716401c548c715a01c588c61590285740402162452cc915d0104900a15a00c5658812431d560c514e01e528064e50085864b160620534ca94932557cc795e31d390c513702a4f80a55c01e56c0755701c43c020643284a98c135028208c7134028548c615131c4cc0714e01054e4b150620370ca54d32653cc754d31a1c0c513601e4f40753101c4a00450e00851c0402201c52d8a0213285280a1460100858914731c088071466245264c1483285140414302850a4c05731c49c0712401c4fd8c13e6244f4ca12601c4ec0713201c33c0a13301c4cc030450104d1880cf01d4cc0693200e1000213a6204e4c993831d4dcc683f3144d80793501d4c4070ce0120f4044d00084900712f6260e5880cb31e0d4c74cc3144b40792501d4880711d0124500212d03449c0712302849cc912431a48cc503601131c0212b92c4a9899296204a0ca85631d320c512602a4940a522028470049130084800d11f01c0d8c70566284740d11c028468031190284640411a31c4600d1170284558c11402844c07111620440c990f31a018c510e01e2880480201128c0216c92d5a64b16862b58d89d566265558846e620550cad4c32a510c9d4131f364c785531d500c54e33144f00ad3002a4b80a52c01f4840751e01b46c04d1600f4480250d0082ccca08231c3580a0fc63442cc60d5034244ca1083281b64b0e962a2418a4dd620424c79073192a0021046243a0cd0fb3283500a0e7328408070b3628398071026283d00a0e501c4124d0f3334390ca10331c404070f23341bcca0ef3243f64b0fc6203a0ca4fb31d3ccc646c31434c078d801d29c020f992c1ad880eb31e230c74e03142e80a4b90112dc034a60081a9880b3314294020e7318398c70e76283d0040b50183dd884f66203d4c7cf331b3c8c54693143c407cb701b32404cc400f2ac024a40083480a07b31c3bd8d0866283b8ca0d10343b4040eb33439cc60e6010398c70e7628394040e992c3a18a8e43261bcc50d002a3300a4c801128c020590102ccca05831c3880a0e1930380cd05731c378c90cf01c36c070dd92c3718a8da625190c50ce02a32c0a4a2008360ca0450103580304831c348070cf31c355880d431d0f8c50d301e344064d0012138044ce00831c040386202e8ca4cc31e0ecc74cb314318078b600e2a8020c300c31c0a0c7010324cd0c831c3180d0c201830cc70bf0282f8070c33283040a0bd0102f8070bf328304070be0102f8070bf3282f4070c4634308ca0c00342f0070b500c2e98d0b933409cca0b400c2d4ca0b101c2d4ca0b001c2bc040b53282b8070b33282bc070af01c2bc070b13282c00a0ae0102dd8d0b63342d0c70b20342b40a0ab3282a80a0a5314014020a8620010c50a701e298074a401c28c0480b0112880210a92d41a4b10562b40189cff6211a1880fe32b3e8ca8f83293c0ca0ec3273a8c7ce331e23cc74df315364c50d702b3340a8ca02931407cbb01b2e004cac00f2a4024a100821d8c09f31c1400d091620084c500d0082424b07562a1b58a462620274c789c31d26cc702801d03002098624090cc07031c13c0a09731c254070973282558a098934258c709401c1bcc709131c2424b08c329218c98573141380a83b02909c0440b0081b0c706a6280a4c708d92c2318807731e1acc746931c194c502c0290ac044090081280a08a3281240d08901020d8a02931c1f0070480281ec040470281180a07f01011407083620208c504c01e14c0744401c0200202162410c0a01e01c074ca07f01c1f18807b3141e80208792c2198808531e210c748131c200c504b02a1480a4420281f80487d0111e4040070081dccd07201c1c4ca02531c1040a07401c1c8040253241c4c604001c1d64b0736261c0ca86f3140fc0a83902908c074060081a9880050081b64b06c32a1acca469328190c503e02a0e00a40400819c0a02162419a4c065334190c706101c17c0700e31416402029620160c505d01e1700745b01c00c0205901c161890216240d80a06292c1818985e625169890573140f40a8350291580740200807c0405331c150cc0523240700401d024100040480180740604c01012807045008088c604831411c04846011110040430080780401e018104c604001c1418804f31d138c504d02612c068490191080603f0120f80443d008088070223180dd8903601c0ed8802c3290e8c983931e0e0c74353140cc0781b0110600381100808cca0330340c40601a0100c00a03001c0c4ca02f0340b80702c6340accd02931c0780702531c0740a01f010088070216240780401f0240740602892c09d88026329090c982331e080c501c02a06c0a41a01e0400201601c0580a01833405c0d0150280480a01202404ccc0110280400400e018034040050100200400501c00cc600c62002cc500a0260240740701a018048040110080209e92d26a4b09962b24d89c9262123d8808e32b22cca4883271e0c987631f1b8c786831d18cc54553141440ac3c02a0d00a43201f0b406c2a0130640441400f03c024010085bc1e50c0712801a400059 15 5 12 9 1 5
def s17Data := fun i => decodeNode 9 21 0xc734387170936b801467a4cae0c6d7031ccd00e6698cae065198336b819adc24b32203994626c8995644c9b226697031cc7008638ccae0c5189328c48086280931206d70035b819a6140d30a05370034c100e608096e06697f034bf80edc18d2f80697c019b819a5e00a2f205178011b819a5cc0d2e605174028b9806dc00a2e201170079001945b4c62db25b0d329b518cdaa4b21ac570d934b218e5918a2ca039646278698c58a4b2aec415731eab98ed5c042ba03d5701dab806569882b06295801cabb134358861a6570d92ca698c548c72a2c414d31da6808538c6a9a6550d628a501452a4c28a6514531ca3b125180428a64f0d028a1c98508c7e1a62b0d6309eb124f4ca27a0570d01c9db104c4c9a6263b3131a9880f4c407662c413201a990074c8072620550d62697814c340d25a03f0d92c913134898824465522324938154880a64463523314918144880761a0691f01c8f80dc340d2380511c0138698e45c04232069170288b807c358c2260511301c89804c358821c64d0e31a8700f4380221a0e20031885c96a84c7a0e6510831983c962858ad432690131c80b1440807202c4ea162150995a864b1f6c40fb31d7d9952864b1f2652a162178b103c4c7de2020f431b7898abc407de2650a1634769943b4041da64ea13347598fa864b1c8c54e46287298e398041ca64ce431e5081438a4c1c0668e03155099237a4b1b4c54da01c6db12b68c5142650d802b508063598819c63ace01e6700e3480659c024ce31c678043380a94263ccb31465814a84cd18c638c60106381a31807d42c68bc328619942f007182068bc3285e80e2f80717a038bc01b50b1a2e4cd172026a16345699a2b4ca16a638ad3285981a2b4ca15c050ae01c578082b80a15a01ea1328550142a802542c40a201e5100ea88c514a038a201251004288021420d20031c4fc96804c793663a9b31c4dc960058ac03268943284b98e2518a12a0389462700b10804c712325890620009958064b118c408c329009942240411264e0192c3cb101e4c78f263a796204118a208c70f26287901c3f8091e4044f2c407a3143d0041e8040f264c013343b98f8064b0de03874626378081c8c60e26546f3143798f0064b0d26546932934b101a8ca0d263a0102833c98190cd0c86386431500c96158070c2c4c5601c2fb12958078b603a5b01c2db12158070b2c48583142b00e958c50026605231c299921480ac02c403d31d1e98a0f40987a0204c01a1e80e1280647a628430122180890c0208a020430082180c0f4c6080038400121e8088f40207a054016201a9930d4c786a63a356241b00e0d8c506a052010341980f804ca05c038300341700e0b806c02c682b33415809804c70532581a6200d194868c704a64c1a31e0d00e089890426281a0240e8080780603a0541a0290d00f06804402668150340a8140580a02a01e01330080120480a020020100090080c0380401ac400231401013008074040200801a010090080700a0220231801804008020020b200 i
def s17States := dagTrace s17Mask s17Words 6 s17Data
def s17Moves := @dagMoves 25 []
theorem s17Autos : DagMovesOK s17Mask s17Goal 25 s17Moves :=
  @dagMovesOfCheck 25 s17Mask s17Goal [] rfl
def s17Cut := dagKnownCloses s17Goal s17Cuts
def s17Tags := dagTraceTags s17Mask 35 (dagTagBases s17Words 0x1ff800000000f83e007c000001f07c1f07c0007fe000000003ff000000001f 0x10842108425294a529318c6318c084210842842108420842108420c6318c63 35) 6 s17Data
def s17Check := dagCheckNode s17Mask s17Goal none s17Cut 418 s17States s17Moves s17Links (0x2e150805416150185400150b8502014058500614000502e120804816120184800120b83c200f0583c060f0003c2e0d08034160d01834000d0b828200a05828060a000282e01080041601018040001,35) s17Tags
def s17Root (token : Nat) : Bool :=
  let state := rootState s17Words 6 token
  !dagAllowedRoot [] state.2.1 || dagLocal s17Mask s17Goal none s17Cut state ||
    dagRef 418 s17States s17Moves s17Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17RootsCheckBlock0 : treeBlock 0 32 s17Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17RootsCheckBlock32 : treeBlock 32 32 s17Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17RootsCheckBlock64 : treeBlock 64 32 s17Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17RootsCheckBlock96 : treeBlock 96 32 s17Root = true := by decide +kernel
theorem s17RootsCheck : treeBlock 0 128 s17Root = true := (@treeBlock_merge 0 64 64 s17Root (@treeBlock_merge 0 32 32 s17Root s17RootsCheckBlock0 s17RootsCheckBlock32) (@treeBlock_merge 64 32 32 s17Root s17RootsCheckBlock64 s17RootsCheckBlock96))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock0 : treeBlock 0 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock8 : treeBlock 8 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock16 : treeBlock 16 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock24 : treeBlock 24 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock32 : treeBlock 32 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock40 : treeBlock 40 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock48 : treeBlock 48 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock56 : treeBlock 56 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock64 : treeBlock 64 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock72 : treeBlock 72 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock80 : treeBlock 80 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock88 : treeBlock 88 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock96 : treeBlock 96 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock104 : treeBlock 104 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock112 : treeBlock 112 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock120 : treeBlock 120 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock128 : treeBlock 128 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock136 : treeBlock 136 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock144 : treeBlock 144 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock152 : treeBlock 152 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock160 : treeBlock 160 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock168 : treeBlock 168 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock176 : treeBlock 176 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock184 : treeBlock 184 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock192 : treeBlock 192 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock200 : treeBlock 200 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock208 : treeBlock 208 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock216 : treeBlock 216 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock224 : treeBlock 224 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock232 : treeBlock 232 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock240 : treeBlock 240 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock248 : treeBlock 248 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock256 : treeBlock 256 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock264 : treeBlock 264 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock272 : treeBlock 272 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock280 : treeBlock 280 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock288 : treeBlock 288 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock296 : treeBlock 296 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock304 : treeBlock 304 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock312 : treeBlock 312 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock320 : treeBlock 320 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock328 : treeBlock 328 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock336 : treeBlock 336 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock344 : treeBlock 344 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock352 : treeBlock 352 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock360 : treeBlock 360 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock368 : treeBlock 368 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock376 : treeBlock 376 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock384 : treeBlock 384 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock392 : treeBlock 392 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock400 : treeBlock 400 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock408 : treeBlock 408 8 s17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17NodesBlock416 : treeBlock 416 2 s17Check = true := by decide +kernel
theorem s17Nodes : treeBlock 0 418 s17Check = true := (@treeBlock_merge 0 208 210 s17Check (@treeBlock_merge 0 104 104 s17Check (@treeBlock_merge 0 48 56 s17Check (@treeBlock_merge 0 24 24 s17Check (@treeBlock_merge 0 8 16 s17Check s17NodesBlock0 (@treeBlock_merge 8 8 8 s17Check s17NodesBlock8 s17NodesBlock16)) (@treeBlock_merge 24 8 16 s17Check s17NodesBlock24 (@treeBlock_merge 32 8 8 s17Check s17NodesBlock32 s17NodesBlock40))) (@treeBlock_merge 48 24 32 s17Check (@treeBlock_merge 48 8 16 s17Check s17NodesBlock48 (@treeBlock_merge 56 8 8 s17Check s17NodesBlock56 s17NodesBlock64)) (@treeBlock_merge 72 16 16 s17Check (@treeBlock_merge 72 8 8 s17Check s17NodesBlock72 s17NodesBlock80) (@treeBlock_merge 88 8 8 s17Check s17NodesBlock88 s17NodesBlock96)))) (@treeBlock_merge 104 48 56 s17Check (@treeBlock_merge 104 24 24 s17Check (@treeBlock_merge 104 8 16 s17Check s17NodesBlock104 (@treeBlock_merge 112 8 8 s17Check s17NodesBlock112 s17NodesBlock120)) (@treeBlock_merge 128 8 16 s17Check s17NodesBlock128 (@treeBlock_merge 136 8 8 s17Check s17NodesBlock136 s17NodesBlock144))) (@treeBlock_merge 152 24 32 s17Check (@treeBlock_merge 152 8 16 s17Check s17NodesBlock152 (@treeBlock_merge 160 8 8 s17Check s17NodesBlock160 s17NodesBlock168)) (@treeBlock_merge 176 16 16 s17Check (@treeBlock_merge 176 8 8 s17Check s17NodesBlock176 s17NodesBlock184) (@treeBlock_merge 192 8 8 s17Check s17NodesBlock192 s17NodesBlock200))))) (@treeBlock_merge 208 104 106 s17Check (@treeBlock_merge 208 48 56 s17Check (@treeBlock_merge 208 24 24 s17Check (@treeBlock_merge 208 8 16 s17Check s17NodesBlock208 (@treeBlock_merge 216 8 8 s17Check s17NodesBlock216 s17NodesBlock224)) (@treeBlock_merge 232 8 16 s17Check s17NodesBlock232 (@treeBlock_merge 240 8 8 s17Check s17NodesBlock240 s17NodesBlock248))) (@treeBlock_merge 256 24 32 s17Check (@treeBlock_merge 256 8 16 s17Check s17NodesBlock256 (@treeBlock_merge 264 8 8 s17Check s17NodesBlock264 s17NodesBlock272)) (@treeBlock_merge 280 16 16 s17Check (@treeBlock_merge 280 8 8 s17Check s17NodesBlock280 s17NodesBlock288) (@treeBlock_merge 296 8 8 s17Check s17NodesBlock296 s17NodesBlock304)))) (@treeBlock_merge 312 56 50 s17Check (@treeBlock_merge 312 24 32 s17Check (@treeBlock_merge 312 8 16 s17Check s17NodesBlock312 (@treeBlock_merge 320 8 8 s17Check s17NodesBlock320 s17NodesBlock328)) (@treeBlock_merge 336 16 16 s17Check (@treeBlock_merge 336 8 8 s17Check s17NodesBlock336 s17NodesBlock344) (@treeBlock_merge 352 8 8 s17Check s17NodesBlock352 s17NodesBlock360))) (@treeBlock_merge 368 24 26 s17Check (@treeBlock_merge 368 8 16 s17Check s17NodesBlock368 (@treeBlock_merge 376 8 8 s17Check s17NodesBlock376 s17NodesBlock384)) (@treeBlock_merge 392 16 10 s17Check (@treeBlock_merge 392 8 8 s17Check s17NodesBlock392 s17NodesBlock400) (@treeBlock_merge 408 8 2 s17Check s17NodesBlock408 s17NodesBlock416))))))

theorem s17Roots : dagCheckRoots s17Mask s17Goal none s17Cut []
    (dagRef 418 s17States s17Moves s17Links 0) s17Words 6 = true := s17RootsCheck
theorem s17Known : Known s17Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s16Stock) s15Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Stock : Lower s17Mask s17Words s17Goal 7 := by
  apply lowerDag _ _ _ _ s17Autos _ _ _ s17Known _ s17Roots s17Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s17Words; decide +kernel
  · decide +kernel
  · simp only [s17Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s18Mask : Nat := 29223963
def s18Goal : Nat := 3449874
def s18Words : List Nat := [27, 27648, 884736, 1082369, 2164738, 8658952, 17317904, 28311552]
def s18Fact : Nat × List Nat × Nat × Nat := (s18Mask, s18Words, 8, s18Goal)
def s18Cuts : List (Nat × List Nat × Nat × Nat) := [s5Fact, s13Fact, s10Fact, s17Fact]
def s18Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s18Data := fun i => decodeNode 1 2 0x0 i
def s18States := dagTrace s18Mask s18Words 7 s18Data
def s18Moves := @dagMoves 25 []
theorem s18Autos : DagMovesOK s18Mask s18Goal 25 s18Moves :=
  @dagMovesOfCheck 25 s18Mask s18Goal [] rfl
def s18Cut := dagKnownCloses s18Goal s18Cuts
def s18Tags := dagTraceTags s18Mask 64 (dagTagBases s18Words 0xffff000000000000000000000000ff000000ff00ff000000ff000000000000ff00ff00ff00ff00000000ffff0000000000000000ffff0000000000000000ffff 0xc0c0c0c0c0c0c0c0a8a8a8a8a8a8a8a842424242424242421414141414141414010101010101010130303030303030300c0c0c0c0c0c0c0c0303030303030303 64) 7 s18Data
def s18Check := dagCheckNode s18Mask s18Goal none s18Cut 0 s18States s18Moves s18Links (0xc0542e150985420150705416150185400150c0502e140985020140705016140185000140c0482e120984820120704816120184800120c03c2e0f0983c200f0703c160f0183c000f0c0342e0d09834200d07034160d01834000d0c0282e0a09828200a07028160a01828000a0c0102e040981020040701016040181000040c0042e01098042001070041601018040001,64) s18Tags
def s18Root (token : Nat) : Bool :=
  let state := rootState s18Words 7 token
  !dagAllowedRoot [] state.2.1 || dagLocal s18Mask s18Goal none s18Cut state ||
    dagRef 0 s18States s18Moves s18Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18RootsCheckBlock0 : treeBlock 0 32 s18Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18RootsCheckBlock32 : treeBlock 32 32 s18Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18RootsCheckBlock64 : treeBlock 64 32 s18Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18RootsCheckBlock96 : treeBlock 96 32 s18Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18RootsCheckBlock128 : treeBlock 128 32 s18Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18RootsCheckBlock160 : treeBlock 160 32 s18Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18RootsCheckBlock192 : treeBlock 192 32 s18Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18RootsCheckBlock224 : treeBlock 224 32 s18Root = true := by decide +kernel
theorem s18RootsCheck : treeBlock 0 256 s18Root = true := (@treeBlock_merge 0 128 128 s18Root (@treeBlock_merge 0 64 64 s18Root (@treeBlock_merge 0 32 32 s18Root s18RootsCheckBlock0 s18RootsCheckBlock32) (@treeBlock_merge 64 32 32 s18Root s18RootsCheckBlock64 s18RootsCheckBlock96)) (@treeBlock_merge 128 64 64 s18Root (@treeBlock_merge 128 32 32 s18Root s18RootsCheckBlock128 s18RootsCheckBlock160) (@treeBlock_merge 192 32 32 s18Root s18RootsCheckBlock192 s18RootsCheckBlock224)))

theorem s18Nodes : treeBlock 0 0 s18Check = true := rfl

theorem s18Roots : dagCheckRoots s18Mask s18Goal none s18Cut []
    (dagRef 0 s18States s18Moves s18Links 0) s18Words 7 = true := s18RootsCheck
theorem s18Known : Known s18Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s17Stock) s10Stock) s13Stock) s5Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Stock : Lower s18Mask s18Words s18Goal 8 := by
  apply lowerDag _ _ _ _ s18Autos _ _ _ s18Known _ s18Roots s18Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s18Words; decide +kernel
  · decide +kernel
  · simp only [s18Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel


def s19Mask : Nat := 33553439
def s19Goal : Nat := 3585042
def s19Words : List Nat := [31, 31744, 1015808, 1082369, 2164738, 4329476, 8658952, 17317904, 32505856]
def s19Fact : Nat × List Nat × Nat × Nat := (s19Mask, s19Words, 9, s19Goal)
def s19Cuts : List (Nat × List Nat × Nat × Nat) := [s6Fact, s7Fact, s12Fact, s18Fact]
def s19Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s19Data := fun i => decodeNode 1 2 0x0 i
def s19States := dagTrace s19Mask s19Words 8 s19Data
def s19Moves := @dagMoves 25 []
theorem s19Autos : DagMovesOK s19Mask s19Goal 25 s19Moves :=
  @dagMovesOfCheck 25 s19Mask s19Goal [] rfl
def s19Cut := dagKnownCloses s19Goal s19Cuts
def s19Tags := dagTraceTags s19Mask 100 (dagTagBases s19Words 0xfffff0000000000000000000000000000000000000000ffc0000000ffc00003ff000000000000000003ff00000ffc0000000ffc00000000000000000003ff003ff00000ffc00003ff0000000000fffffffc0000000000000000000000003fffffff0000000000000000000000000fffff 0xe0380e0380e0380e0380e03809425094250942509425094250411044110441104411044110420882208822088220882208820a0280a0280a0280a0280a02800401004010040100401004011806018060180601806018060060180601806018060180601801c0701c0701c0701c0701c07 100) 8 s19Data
def s19Check := dagCheckNode s19Mask s19Goal none s19Cut 0 s19States s19Moves s19Links (0xc0542e150b0542615080541c150585406150105400150c0502e140b0502614080501c140585006140105000140c0482e120b0482612080481c120584806120104800120c0442e110b0442611080441c110584406110104400110c03c2e0f0b03c260f0803c1c0f0583c060f0103c000f0c0342e0d0b034260d080341c0d05834060d01034000d0c0302e0c0b030260c080301c0c05830060c01030000c0c0282e0a0b028260a080281c0a05828060a01028000a0c0102e040b0102604080101c040581006040101000040c0042e010b0042601080041c01058040601010040001,100) s19Tags
def s19Root (token : Nat) : Bool :=
  let state := rootState s19Words 8 token
  !dagAllowedRoot [] state.2.1 || dagLocal s19Mask s19Goal none s19Cut state ||
    dagRef 0 s19States s19Moves s19Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19RootsCheckBlock0 : treeBlock 0 32 s19Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19RootsCheckBlock32 : treeBlock 32 32 s19Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19RootsCheckBlock64 : treeBlock 64 32 s19Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19RootsCheckBlock96 : treeBlock 96 32 s19Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19RootsCheckBlock128 : treeBlock 128 32 s19Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19RootsCheckBlock160 : treeBlock 160 32 s19Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19RootsCheckBlock192 : treeBlock 192 32 s19Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19RootsCheckBlock224 : treeBlock 224 32 s19Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19RootsCheckBlock256 : treeBlock 256 32 s19Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19RootsCheckBlock288 : treeBlock 288 32 s19Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19RootsCheckBlock320 : treeBlock 320 32 s19Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19RootsCheckBlock352 : treeBlock 352 32 s19Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19RootsCheckBlock384 : treeBlock 384 32 s19Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19RootsCheckBlock416 : treeBlock 416 32 s19Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19RootsCheckBlock448 : treeBlock 448 32 s19Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19RootsCheckBlock480 : treeBlock 480 32 s19Root = true := by decide +kernel
theorem s19RootsCheck : treeBlock 0 512 s19Root = true := (@treeBlock_merge 0 256 256 s19Root (@treeBlock_merge 0 128 128 s19Root (@treeBlock_merge 0 64 64 s19Root (@treeBlock_merge 0 32 32 s19Root s19RootsCheckBlock0 s19RootsCheckBlock32) (@treeBlock_merge 64 32 32 s19Root s19RootsCheckBlock64 s19RootsCheckBlock96)) (@treeBlock_merge 128 64 64 s19Root (@treeBlock_merge 128 32 32 s19Root s19RootsCheckBlock128 s19RootsCheckBlock160) (@treeBlock_merge 192 32 32 s19Root s19RootsCheckBlock192 s19RootsCheckBlock224))) (@treeBlock_merge 256 128 128 s19Root (@treeBlock_merge 256 64 64 s19Root (@treeBlock_merge 256 32 32 s19Root s19RootsCheckBlock256 s19RootsCheckBlock288) (@treeBlock_merge 320 32 32 s19Root s19RootsCheckBlock320 s19RootsCheckBlock352)) (@treeBlock_merge 384 64 64 s19Root (@treeBlock_merge 384 32 32 s19Root s19RootsCheckBlock384 s19RootsCheckBlock416) (@treeBlock_merge 448 32 32 s19Root s19RootsCheckBlock448 s19RootsCheckBlock480))))

theorem s19Nodes : treeBlock 0 0 s19Check = true := rfl

theorem s19Roots : dagCheckRoots s19Mask s19Goal none s19Cut []
    (dagRef 0 s19States s19Moves s19Links 0) s19Words 8 = true := s19RootsCheck
theorem s19Known : Known s19Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s18Stock) s12Stock) s7Stock) s6Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Stock : Lower s19Mask s19Words s19Goal 9 := by
  apply lowerDag _ _ _ _ s19Autos _ _ _ s19Known _ s19Roots s19Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s19Words; decide +kernel
  · decide +kernel
  · simp only [s19Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel


def s20Mask : Nat := 27263834
def s20Goal : Nat := 2097938
def s20Words : List Nat := [26, 832, 2097218, 8388872, 16777744, 27262976]
def s20Fact : Nat × List Nat × Nat × Nat := (s20Mask, s20Words, 6, s20Goal)
def s20Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x3b5081bce58ac60f7358b51ca810126 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Stock : Lower s20Mask s20Words s20Goal 6 := by
  apply lowerRelabelMasked s20Rows s14Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s21Mask : Nat := 19923571
def s21Goal : Nat := 3146290
def s21Words : List Nat := [19, 608, 1048609, 2097218, 16777744, 19922944]
def s21Fact : Nat × List Nat × Nat × Nat := (s21Mask, s21Words, 6, s21Goal)
def s21Cuts : List (Nat × List Nat × Nat × Nat) := []
def s21Links := dagLookupLinks 0x760bac3d22e80f4039c3ca2e21f087841c01de16e87741b81da16c87641b01d616a87503a61cd36683303980cb0e507281940ca06503205846b475986cc1641b10d8829d54c1a6052868c5441a10d0828414019654a865032618d346823031808c045862c1141890c482241120890438a1c10268104005c9ce217103805b84da16d03681b02d806c03585854c20600b001800be15f02f81782bc054529854c0a4150127853c09c14e026853409a043521810c08414202085040820400a000d946a13501a80d026613209900c425662a09500a4252028093849c04e027013809c04a22500f987c03e01f00f0441c010 0x1206508e01c468082424d1180208d01c46b1423a4d11803891c404799422c071100388832844b1a21c0a108038840284299a20c0a1006388032840b1a1fcca0e80207301c3918e1ed88082628790123b8089c0040d8010790283b9941c4070e462871008153101d4c50e803c7301d3800e18002053258406203e9951f0ca4f46506131e1f18e988c50d2054270293c00f1d8074de0386b0083600e1b0070980202892c1cb101b4ca8b063c3631d2c98a1ac0a8580526a01e34804198070cc6506763432814128070c002060010104960fd880c66546231e2118e984c50920541d0292f80f15c020a20205001c2780e16d88070628560122a008934040940104c0102b014150ca09c0384f3142700407d880a46285101e2800e934070980104a01c0f4960dd880ba6545c3292d194164c787663a583142b8150880a4aa03c5301d2580e1240208c038460102398e1140a08263841328010140124b086c52426202018f0fcc747c6283302a008148f40446a0103831c1c1940180a0072583b6201d1948e4c786e63a363141a8150480a46803a330081800e0c0040626382f02815008030ca0540501a92c123150618a44ac402d3291618a0ac078520242801113804054ca03e0201f0280cc960958a836c52246201198f088c5042052200120f0088740202a6380c01c058140280a010020156200a18a0440781e03a0701c01004018070220200f31c04808024c50100100d6200618a02c048140220701003004008040372581a62a0cb148618802e63c1631d0998e048c50200540e0290281401004806022010084501fa180f90407a7e03b3701d1a00e4c806e5e0362401a9100bc7805c3202d1700f89806c3802e0000f 13 5 12 8 1 5
def s21Data := fun i => decodeNode 8 20 0xc408b934903288b9348c6288d01c8c01c8b03f0063487328880288703e0033483028840288303d006347f328803287f03b0032a6f3296f6207b3286f0287901e6f3287701d6f3147001e7001d70314710087101c7001c6f03a0032a6901c6c02a6901e6900869039006346532866028650370032a5f31e5f3145f0106001e5f0360032a49329496205b3284931e493144902a490285601e493285401d493144c01e4c01d4c3144e0084e01c4c0084c01c4901c4a008490350031c45010460284502f006293d6203d3284131e3d31d3d3143d0113d02e00620333293331e333283831d333143302a3301d330083302d0031c2f010300282f01f00329273142701e270282a01227011270082701b0062a1d6201d31e1d3141d0291d0121d0281f0111d0081d0170092c0162a01629016200131e0131d01620143141431c01314010101102a0131c0f029016200631406012060110631408008080100600806028010120101101010020080100f00 i
def s21States := dagTrace s21Mask s21Words 5 s21Data
def s21Moves := @dagMoves 25 []
theorem s21Autos : DagMovesOK s21Mask s21Goal 25 s21Moves :=
  @dagMovesOfCheck 25 s21Mask s21Goal [] rfl
def s21Cut := dagKnownCloses s21Goal s21Cuts
def s21Tags := dagTraceTags s21Mask 18 (dagTagBases s21Words 0xfc0000e38e001c71c003f00003f 0x924924924492489249492489249 18) 5 s21Data
def s21Check := dagCheckNode s21Mask s21Goal none s21Cut 146 s21States s21Moves s21Links (0xc0540c150005430140305000140c0240c090002430050301400050c0100c04000103001030040001,18) s21Tags
def s21Root (token : Nat) : Bool :=
  let state := rootState s21Words 5 token
  !dagAllowedRoot [] state.2.1 || dagLocal s21Mask s21Goal none s21Cut state ||
    dagRef 146 s21States s21Moves s21Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21RootsCheckBlock0 : treeBlock 0 32 s21Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21RootsCheckBlock32 : treeBlock 32 32 s21Root = true := by decide +kernel
theorem s21RootsCheck : treeBlock 0 64 s21Root = true := (@treeBlock_merge 0 32 32 s21Root s21RootsCheckBlock0 s21RootsCheckBlock32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21NodesBlock0 : treeBlock 0 8 s21Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21NodesBlock8 : treeBlock 8 8 s21Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21NodesBlock16 : treeBlock 16 8 s21Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21NodesBlock24 : treeBlock 24 8 s21Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21NodesBlock32 : treeBlock 32 8 s21Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21NodesBlock40 : treeBlock 40 8 s21Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21NodesBlock48 : treeBlock 48 8 s21Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21NodesBlock56 : treeBlock 56 8 s21Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21NodesBlock64 : treeBlock 64 8 s21Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21NodesBlock72 : treeBlock 72 8 s21Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21NodesBlock80 : treeBlock 80 8 s21Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21NodesBlock88 : treeBlock 88 8 s21Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21NodesBlock96 : treeBlock 96 8 s21Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21NodesBlock104 : treeBlock 104 8 s21Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21NodesBlock112 : treeBlock 112 8 s21Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21NodesBlock120 : treeBlock 120 8 s21Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21NodesBlock128 : treeBlock 128 8 s21Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21NodesBlock136 : treeBlock 136 8 s21Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21NodesBlock144 : treeBlock 144 2 s21Check = true := by decide +kernel
theorem s21Nodes : treeBlock 0 146 s21Check = true := (@treeBlock_merge 0 72 74 s21Check (@treeBlock_merge 0 32 40 s21Check (@treeBlock_merge 0 16 16 s21Check (@treeBlock_merge 0 8 8 s21Check s21NodesBlock0 s21NodesBlock8) (@treeBlock_merge 16 8 8 s21Check s21NodesBlock16 s21NodesBlock24)) (@treeBlock_merge 32 16 24 s21Check (@treeBlock_merge 32 8 8 s21Check s21NodesBlock32 s21NodesBlock40) (@treeBlock_merge 48 8 16 s21Check s21NodesBlock48 (@treeBlock_merge 56 8 8 s21Check s21NodesBlock56 s21NodesBlock64)))) (@treeBlock_merge 72 40 34 s21Check (@treeBlock_merge 72 16 24 s21Check (@treeBlock_merge 72 8 8 s21Check s21NodesBlock72 s21NodesBlock80) (@treeBlock_merge 88 8 16 s21Check s21NodesBlock88 (@treeBlock_merge 96 8 8 s21Check s21NodesBlock96 s21NodesBlock104))) (@treeBlock_merge 112 16 18 s21Check (@treeBlock_merge 112 8 8 s21Check s21NodesBlock112 s21NodesBlock120) (@treeBlock_merge 128 8 10 s21Check s21NodesBlock128 (@treeBlock_merge 136 8 2 s21Check s21NodesBlock136 s21NodesBlock144)))))

theorem s21Roots : dagCheckRoots s21Mask s21Goal none s21Cut []
    (dagRef 146 s21States s21Moves s21Links 0) s21Words 5 = true := s21RootsCheck
theorem s21Known : Known s21Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Stock : Lower s21Mask s21Words s21Goal 6 := by
  apply lowerDag _ _ _ _ s21Autos _ _ _ s21Known _ s21Roots s21Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s21Words; decide +kernel
  · decide +kernel
  · simp only [s21Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    exact False.elim h


def s22Mask : Nat := 28312443
def s22Goal : Nat := 3146546
def s22Words : List Nat := [27, 864, 1048609, 2097218, 8388872, 16777744, 28311552]
def s22Fact : Nat × List Nat × Nat × Nat := (s22Mask, s22Words, 7, s22Goal)
def s22Cuts : List (Nat × List Nat × Nat × Nat) := [s20Fact, s21Fact]
def s22Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s22Data := fun i => decodeNode 1 2 0x0 i
def s22States := dagTrace s22Mask s22Words 6 s22Data
def s22Moves := @dagMoves 25 []
theorem s22Autos : DagMovesOK s22Mask s22Goal 25 s22Moves :=
  @dagMovesOfCheck 25 s22Mask s22Goal [] rfl
def s22Cut := dagKnownCloses s22Goal s22Cuts
def s22Tags := dagTraceTags s22Mask 35 (dagTagBases s22Words 0x1ff800000000f801f00000f8000f8000003e0f801f00000fffe000000003ff 0x18c6318c6210842108294a5294a210842108108421084842108420c6318c63 35) 6 s22Data
def s22Check := dagCheckNode s22Mask s22Goal none s22Cut 0 s22States s22Moves s22Links (0x30150b8540c150185400150c0502e140305006140005030090b8240c090182400090c0202e080302006080002030050b8140c050181400050c0102e040301006040001030010b8040c01018040001,35) s22Tags
def s22Root (token : Nat) : Bool :=
  let state := rootState s22Words 6 token
  !dagAllowedRoot [] state.2.1 || dagLocal s22Mask s22Goal none s22Cut state ||
    dagRef 0 s22States s22Moves s22Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22RootsCheckBlock0 : treeBlock 0 32 s22Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22RootsCheckBlock32 : treeBlock 32 32 s22Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22RootsCheckBlock64 : treeBlock 64 32 s22Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22RootsCheckBlock96 : treeBlock 96 32 s22Root = true := by decide +kernel
theorem s22RootsCheck : treeBlock 0 128 s22Root = true := (@treeBlock_merge 0 64 64 s22Root (@treeBlock_merge 0 32 32 s22Root s22RootsCheckBlock0 s22RootsCheckBlock32) (@treeBlock_merge 64 32 32 s22Root s22RootsCheckBlock64 s22RootsCheckBlock96))

theorem s22Nodes : treeBlock 0 0 s22Check = true := rfl

theorem s22Roots : dagCheckRoots s22Mask s22Goal none s22Cut []
    (dagRef 0 s22States s22Moves s22Links 0) s22Words 6 = true := s22RootsCheck
theorem s22Known : Known s22Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s21Stock) s20Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Stock : Lower s22Mask s22Words s22Goal 7 := by
  apply lowerDag _ _ _ _ s22Autos _ _ _ s22Known _ s22Roots s22Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s22Words; decide +kernel
  · decide +kernel
  · simp only [s22Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s23Mask : Nat := 24118007
def s23Goal : Nat := 3146418
def s23Words : List Nat := [23, 736, 1048609, 2097218, 4194436, 16777744, 24117248]
def s23Fact : Nat × List Nat × Nat × Nat := (s23Mask, s23Words, 7, s23Goal)
def s23Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b5eb49ca307b9ac5a927418a410c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Stock : Lower s23Mask s23Words s23Goal 7 := by
  apply lowerRelabelMasked s23Rows s22Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s24Mask : Nat := 32506879
def s24Goal : Nat := 3146674
def s24Words : List Nat := [31, 992, 1048609, 2097218, 4194436, 8388872, 16777744, 32505856]
def s24Fact : Nat × List Nat × Nat × Nat := (s24Mask, s24Words, 8, s24Goal)
def s24Cuts : List (Nat × List Nat × Nat × Nat) := [s22Fact, s23Fact]
def s24Links := dagLookupLinks 0x8598b0ae1615a0c2a448483308e0a11c042284844830880610c14200683c11077060ee041d818390906d160d22419c282f9105c0e0b60c164282a890530a09a34124482289044060821c100181f0503d06076140d46819850310a05c1c0a06813050230e03e2406c480c850190202e1404c48090300f0e01c0c02c38058100b020140c0202803830060600813fdcd7fb02ff505fe41bfbc37f780fef01fdc0bfb027f582fe909fd00bf9827ec9afd805fae0bf5817e908fd009f70c3edc17da84fb405f5e2beb037d582fa909f482be8437cf84f9a15f320be5c27c790f8e05f1813e3007c582f8615f0813e1007c182f8205f020bdec67bc84f7319ee213dc017b608f6619ecc03d9417b106f5f0debc0bd7417ae80f5d01eb613d6c07ad02f5809eae0bd5427aa80f5405ea803d5007a904f5105e6ed3cd0379a00f3305e6603cc8179900f3105e5a23ca8379482f2805e4c13c84579080f2101e3e13c78178f00f1d05e380bc68278a0cf1209e2013c28678500f0a01e120bc24078480f0709df85bbf0077d82efb01df603be4277b84ef701dee03bd4277a02ef305de213bc4077802eef05dde03bb8177700eed05dda03bb0177504eea01dd20bba0177286ecb69d940bb24176402ec411d8413b04176080ec005d7823ae0475b04eb409d5e2bab8175682ead01d5613aa4275402ea801d4c13a94175280ea309d401ba68674c04e9609d222ba3c274780e8d09d1a03a2c274580e880dd1003a18274204e7e19cf4239e0273b04e7409cde2b9b4273584e6615cc61b980372e86e5c05cb80394c972884e4e0dc961b928172500e4125c800b8fc171d88e3711c489b880470f04e1a11c2e1b854270888e0f09c1623828170482e0901c0c1b814170106e0201c040380416ff06dfd05bf41b7e026fb82df701bea137d406f984df205be4037c806f900df201be4037c806f804de725bcc0b79416f184de301bc213750d6ea00dd401ba41374416e802dcc11b980372c16e406dc705b881b71006e200dc305b801b6fc16df02dbb0db72136e016dc00db609b6c036d026d982db301b66036cc06d884db101b62036c406d412da705b4c0b69026d200da401b441368416cf84d9235b240364806c804d8f05aeec35d036b808d6e09ad22b59c26b302d6505ac61357c46af02d5c09ab60b56816ad00d5905aac1b53886a604d4c01a960b52c06a580d4a05a8c2351806a300d4409a860b508169f86d3f01a742b4e8069d00d3809a6c134d4169906d3201a5a2b4b4069680d2b09a52134a4069480d2709a4c0b498069300d2601a4813490069200d2209a4403488069100d2009a4003480069000d1e09a2a4b420d68400d0705a081b40c168102d00099fa1b3ec267d80cfa059ee1b3dc067b02cf5059e6133c8167882cf0059d8233b0067486ce7099c42b380266f82cdd099b80b36c166b88cd6059a813348266900cd1059a00b330466600ccb0598e23318166282cc3099840b304166080cc00598003300065f04cbe0197a0b2f0165896cb005960032c0065782cac0d958032b0065600ca90d920cb23c164702c8e0191c03238064604c88118af8b154262906c4c198921b124062402c46098881310c161826c2e09858130ac16130ac250584223080161000c20018247304416058cc09098100b01c15f9a8bf2057e20afc015f608be90d7c82af8c15f180be3017c40af4cf5e902bd1057a00af4005e782bbe4577a0aef015de00bb71576c0aed415da80ba63d74812e7865ce04b9b0573602e6425cc80b97097242ae4415c688b891170c1ae0845be0cb7a096ee1add035b886b6f096da12db015b504b6a016c832d8435b080b5e0d6ba0ad6835ac82b57096ac0ad5025aa00b53056a602d4c05a902b44396860ad0c05a102b3f0d67a12cf0159d82b3b016740ace0259c00b370566e02cdc059b80b370166e02cacc58a2eb130562212c4405860ab0b0561602c20358382b040d6060ac08158082b00055f432be8057d00aec395d412ba8057482ae8055c822b8c157180ae1095c202b84056f84adf015be02b7c056c0ead7055aa12b05456002ac00157c12af4155d84aba0557402ae80554a2aa90154e12a9c055380aa6055422aa78354e82a9d015341aa60254a86a94055221aa44054688a8b095140aa28054500a890550e12a1c054302a7a314f20a9e4053c02a78014f0029e005388ea70054b6aa960352c00a58014b002958252a82a51114a00a940052800a50014a00293c152780a472146c8a8d8051a82a320d45a2a8b0151582a280d4500289c151380a270144c0a894150b1ea15054261284c050884a0b1941212814450202a0209404027fc34ff029fd053f41a7e414fc029f7053ec0a7c844f8829f1013e00a7c004f7049ec093d8027ac14f5809ea053d0127a004f3829dc2d3b41276414ec029d8013aa1a75404ea029d4013849270414e0029bd0d3780a6f004de009ba09374026e414dc029b70536a126d404da029b20933aaa67014cd829971132e0265814ca82994053221a63c24c780985293041a60414c002976292ec025d804ba04972092de1a5bc04b78096c0d2d8025b004b210962092c40258804b00495e092b81256824ab08954092a60a54c04a980952052a01253c14a70294e0129a0a53404a60294b052940a52804a20c94401270624e0049b829360526c024d4149a8093405268024d0049a0093401264124b064960092c012560a4a81494049250d24a02490149182923012440a460a48c009170522c0a454148a02912092220a440148800910012200244004878290f012142a42804801490001200023fc147c8c8f9011f00a3d8247b008f6011ec023d80477108d5651a80a350046a008d4011a60a33c4467028cb0d1940a32024608e8bf0917e022fc045f028bd0517a022f0145b8a8b70116c0a2d80459088b00915e0a2ac4455028a80914c122941451068a10513e12274244e0289b051321225c244b80897011281a24c1449028920112402244144880891011200a24004478288e0511c02234144680883291060220c04400686c510d4121a8043482868050d00219c143188863010c40a184143080860050c00216c541952832010620a0b05414868290104e1209c0413028260102892050040a00814010221a04404068880c05018020243404028080101001ff4b3f71e7ed04fce31f9423f2807e500fc809f9003f1827df10fb621f6423ec807d804f8c91f1413e2027c400f8609f0033d7247ae00f5811eb003d6007ab04f3a71e7013cc8679708f2c09e5413c9847900cf1e09e3c03bf2277e00efc01df803bd867780ceec11dd413b90676f0ced621da423b40276704ec621d8423b08076004ec001d7823af0075e00ebc01d7413ae0275b04eb601d6c03a81674f04e9e01d3c03a68474c04e9801d3003a60074b04e9409d2803a50074a00e9209d0093962872b04e5601ca033918a72204e4401c7c338f0271e00e3c01c74138e8071d00e3a01c58738b007073ce0c09c1413828070500e0809c100381827000cde279bc40378026f000dde09bbc0375886e908dd201ba01373826e40cdc801b900371826e300dc601b88136e8a6dc04db801b70036e006dc00da841b500361246c008d7e09af4235d846ba04d7011ae0035b046b504d6a01ad4035a806b404d6609acc0359806aa24d5209aa40354026a800d5001aa003508e68f48d1e01a3813470068e00d1421a2803438668700d0e01a1c033e1667c00cf8019e8233c8267900cf0099dc133a8467404ce4119c803388267100ce0099bc13301e65f04cba11970132d8265908ca63194c03298065300ca40994413280264f04c9e0193c03278064e04c9c0193413268064b08c940992803250064808c900191c13238063740c6a118c833190063008c60018bc13170262d04c5a018b403168062424c480188c13100661e08c3c01874130e0261c00c360985c430b8061604c2c01854130a026110cc220184013078260f00c1c0983803058660a04c14018241303845f644bec017d802fb005f30cbe4097b842f5865e908bc63178422ef845db10bb01975432ea025d10cb9e1173812e6045cc00b980173002e5045ca00b920972402e4025bf24b7e016f812df005bc08b78016ec12dd805b80cb70016dc12db025b504b68096a4b2d4025a704b4e0169812d3005a504b422168402d08059f08b3c0962942c50058904b08295f862be0457c00af6095ec02bd0257a00aec215d802bb0057408ae8015c432b80256e08ad8115b002b60056a08ad01159822b30056600acc0159022b20056304ac60158812b10056008ac00157c12af0255e00ab81157002ad8255b00ab60156422ac8055804a8c9151802a30054600a861950812a10054200a84014fc329f8053e04a72294e0129c0053800a5e494bc02970252e00a5a094b012960052b04a56014a812948252708a4c0949802928252308a460148812908252100a420147c228f0251e00a3a09474028d0651904a3201460128b04505449bb41368326c824d8049a629310f25f8a4bd08978092f00255a24a80c94e0929c02520648f5491c0923412440a4870490c091dcf23b02475048e6111b852368246b088d6011ac02358046a048d4011a8023482461208c20118402308045f0889c8913022258244908890091143222024440088219100121f8243e0487a090dc621b804370086c090a0e20a284120881e1903812070040c0880e2901c0203804070080c09014120280404048080101001fe8e3fd007d888fb001f6003ec007d608fa811f5003ea007d010fa001f4003e8007c238f48f1e9003d1047a008f4001e7823cb1079600f2c01e5023ca0079400f2801e4823bb3877408ed841da043b20876208ebc21d7023ad04732a0e6011cb823960472420e4021c6863861c70c00e1411c202383046fc28df021bd04379046ea20dd401ba023710c6e008dbc11b70236e006d810db001b582369086d200da401b402367046ce00d9811ad96359086b200d5831ab00355046aa00d0d21a1023420068010cfc119f8033f0067c08cf4119e0233b0467600ce8119d0033a0067208ce4019c8032f2865c08cb0218baa3160462c00c5021861030b0461600c2c01828c3040460608be4a17c802f9005ec18bd8017b002ee205dc00bb41176022ec005d608bac0175022ea005d208ba40174802e9005d200b9c2173802e1185ae50b5c016b802d5085a808b482168822ce0c59c00b380166042cc0059608b281164042c80059000b200163822c70058c08af0a15d822a26454208a840150022a00054000a70414d8229a0453400a68014c822941452800a500149822910852200a440148802910052008a4001478228d0851a00a3011460028b0451600a28113d20276104ea089cc21368c26b084d2109a4013480267084cc08998013300264084be28974212d842580c4ac1094c31278824d0849a0093011250424808478608ec111d8023a0446e188d811198623204464008c801188223004460008c001180022f04452308a4010d9c21b0043600868110a0c213044201884001070420d0441a008301106002090c41200824010480209004100881c110380207003f6607ec00fd021e35c3be2077810ed861d5183a80875000e8861cf0839a1072c20e5021c9043900872000de181bb04376006e810db081b60036a086d400da021b208364006bc30d7801ae04354206a410d4801a60c34a0868c20d1021a10433c1867410ce0219c003360866030cc001970432c0865800cb001960032c0065800c88a1910031e1063030c58218b003140862020c400187042fa505f400be02168502cc1059800b282164042c80058c10af8815e042b61856c00ad02158082aa1855400aa02153042a01853430a506149042920052010a4001470428e0051810a204143042860050810a00413f0427e004f0309e0013b04250984943090881200423c10470208d82119082263044810888210f0821a1043010850410a00212084201084001070420620404208080100041f6283e4207c020f8001f0003d4307a800f3081e6003c42078800f0041d4303a80074820e8041ce0839c0072840e4041c4103880070040e0001be08374206e020db041b408364106c800d8041ae0835c006b800d7001ae0035c006b800d7001ae0035c0067120ce0019a08334005e220bb04172102d8305a040b304166002c81058820b100160082c00057820af0015c082b80056820ad00158082ac1055800ab00156002ac0051120a10414200280104f0409d0413a00270104d0409a00132082211042860830810408204103e88079100ee101d4203a02074000e6081c420380206f040d6201a8103404066080ca08194003202063040c21016c602d02059040b008158202a04053040a4081441028800500409c1013020260004b040960012810250004904092001201024000470408e0011c0023800470008e0011c0023800470008e000f8901f0002d44009480004 0x78a63027f34070a31c63203c62401c62a63c72333070931c6df03062001c0bb31c7086287a432825131c61f0287a3c3879493579192d78d92c75363578a63274f62a74962974262003a33572333271b32a71331e70d31d70431c32c3146df0320c003164f02a63401e62c01d60f01c5c00123f60114ed00873832870331c7a19347a063473734070231c70131c27502470031c60e01c79ec4077e63c79d3346ff31c79c03060d01c794c4062a63c74d6287353346fe31c6c003064e02860c01c6fd31c6fc0107999407986286fb31c79702877d63c7556286fa31c6e402860b01c74c6286f931c64d02860901c77c630633028794c4077b63c74b62871a3346f831c79303064c02860801c79033071932860701c60601c790c4060501c791c4c78f33c71832860401c6f731c60101c78d94077a63c7343286f631c6bf02460001c753c4074862873333471131c78962878731c5f803078501c5f90247899347323286be0240340247879346bd0245f732478593473102878ac4078862873033478631c6bc03078401c6f431c5ff01c6bb0305fe01c08e31c6ba0305fd0107826407816346f332878031c6b903c5fc02877262876631c77163477962876531c77062876431c5f502860a01c77662876331c77c03064b02876231c6b802477163477962877462876931c5f803075d01c7700247766346b703064a01c5f90247746346b603075c01c5ee01c77002476d01c6b50185ee3185f962476d32877292c77162a76f62976e62073c32932a3146de0266ce0256b302476c01e5750123ae0114eb0086b20240340247693346b103075b01073b3346b003056601003101c76402464901c6af01803402476001002701856732476002876692c76562a7636297626207613291703146dd0266cd0256ad02464801e75f01203d0110060085f73245f93240340245f863075d33475c32875b01003d31c3a001077ec3877d93677b93577a92c77863677763577562a77362976b62876a62073a33576831e76731d75e31c3293146dc0326cc0316a803064702a75a01e75901d5890123bd0114ea00872f31c75763472e3285fb01c756c3c7556286f233473e3285fa03474762871031c0990306f00106ef31c752028753c4074662871233470f31c75103074c6346ed3285f002862b6286a703074c93462b63072c3286a60245ef01c5ed01c74c9345ec01c74fc4074e93c74d64074b63472b3346ec3286a50305eb02874763474793472a328747934749c407486407466347293346a403074393472832874393004793072701c744c3c7429407413347263287400346a302472e9305e702873793c6f233473e3286e30286db0245e60105f902448601003402473c62873b31c5f803049401003ac4073a63c70c31c6320305e501c4b101073862810d9342750245e401072c31c64601c5e30105e201072a31c73231c73101072f32872e9305e10285dd01072c3345dc01c72a3347289307270285e1028087c3827f93673793173692c73563571a62973462073333573033272d32a71232972b31e72931d72631440103616403572502a6db0262a502564501e63e01a6310126290115da0105cf00e4b500872232872031c71e01072293472093471e934723c4072132871f31c71d0107196206ed3285d90105d80105d70107199405d601071bc4071a9347186206ec3285d501071633471531c71033471093409a0247109346ef024713c407126347113406f333c70f3345ce00c0383345c101c0389344b201070dc4062a63c03634070c3346a20305c601c0bb31c70731c70601070892c6f96296f76206f13297053266ed31e6eb3140be02564401e3f70114220087036287019347000246f993464301c6fd6346fc01c6e201c64201c6f993464101c6f76346f19346f433409a0246f001c6f19346ef0246ed9342cf6240479306eb634343028085c3870a9367099357049347029316ff92c6fe6356fb6316fa62a6f86296f66206f53352973326f33316f232a6ee3296ec31e6ea3144000361620356e102a6cb02564001e3fc0115ce00e4200085d40105d30105d20106e83406e73346e63285d101c5fb31c6e20105e701c6e231c6e46285fa3346e30286e10105f86306da0286d601c6d301062301c6d20106d901c6220106de6286dd31c6d802862101c6d10106d50105f532462331c6d90106da9346d83305f73246d69346d50284953246d231c6220106d39346d13304050286dfc406dc63c6db3346d70286d401c6d001062f0286c401c6c802862e01c6ce9346cd6286c703462d0286c301c6ca0346c60286ca31c5f601c62f6286c831c6c76306c631c5f401c6c462862e31c6c36305f301c6cc93c6cb6285f23286c90406c50346c201c5f86306a662869f02866c0106b863066b01062701c66a01069101c6260106be6286bd31c69002862501c66901063702866801068f02863601c6bb6346ba31c68e03463501c6670106af31c60201c66601061802869e01c66501068b0286ac01c6640106630106b56202da3146b401e69901d61501c67801267301166201065400868a01c66101068902866001c6ab01068802861201c6770106030106af62013731469d01e69801d68601c6ae0126720116110106530085ee31c02701068b6286ac32866001c6ab01069962867231c6970286710106b892c6b762a6b66296b36286b26206b131e6b031d6ad31c2d931469c02a6960296850286aa01e6a901d61001c67601267001165e0106520085f96285f102868401c65d0105f962465c0106a79306a663469b01c65b01067e02867d01c65a01068101c6590105f863003333468002867501027303427d0285f863069502867b01c66f0105f53245ee31c61832869e31c69d01068462469f63469c33069b31c5ee31c69962869831c69701c5f532469663069503467a01c5f532468331c68d32462731c69101063732868f01068701068731412600868d62068c31e68b31d61531c68a3146890126880116860102c10085ee31c5ee3186846246833285f532403002808492c69362969262069032668e32568532468231e67e31d68131427c02a02f0296800112c000867e62867d3285f73245f53245f863067b03467a02866e01002701067862861231c67701c49532467663002d03467501c02701067362867231c67101c49532449532467063066f03466e01c49532465c31c66632466a31c6260106683286360106030106633143ac00866662066531e66431d66231c66131466001265f0116110103bb00848731c48731865d62465c32802e32465701002701849532465702806592c66c62966b62066932666732565e32465b31e65a31d65931427302a6580296560113ea00865431c653010652324083c386c09356bf92c6bc6326b96316a86306a562a6a46296a362027b33602c3356a231d2d83146a10366a003569a02a69402967f02867c01e67901d67401266d01165501065100864d6345f032864401064d9345ef31c6460286430105ed31c64201064d93463362464b3305ec31c6410105f56246490105f93240313180346246493285f893064b63464a31c6480105dd0106463345dc01c64232864262864262864493464333464132864fc4063293064e64064c63464733c5eb32864503464001063d03463a01063d02863a02863e33463c04063b03463901c6373286360106356305f53245f86306330284b3010634c406326305fc33c6310345d100c62f62862e31c62d6303f731c5f902462b62803731c5f803062cc4062a63c6293343fc31c5f203062731c62601062533027a03462331c62201062133061e31c61d01061b32861a01061631429000860331433900860262061831e61731d61531c61431461301261201161101028f00861f92c60962960762160162061c3266193256103245f031e5ea31402a0295d901e5c101128e00860e3246099345ef31c5e30285fb31c5ee31c60a3245ed31c6099345ec31c5d80286060245d701c6069346079406050305d601c6030106023246016345e201c5f73245f93240340245f86305ff3345fe3285fd0104289305fb31c5e701c5ee01c4870105f962803431c5f50285f701c4950105ee31c0270105f73245ee31c0310105f53244953245f86305f60345f40285f30105ee31c5f16245ed3285ed6285dd01c5ee3185ed6285f09345ef3345ec3285dc02839901c5ea6345e96283980285db01c4166245e701c02a9344b201039e0185dd0104166245e00285df01c5dd02839931c08292c27a62a5e46205e33295d831d5e23144180265e101e5de0195dc0125db0085d73145d76345d99345d86285d63145d40345d30285d201c081c3862493662093560f93460d92c60c63560b62a60862960462160062042a3325fc3315fa32a5f23255eb31e5e83142790360290355e602a5e50295da0285d501e5c60115d100e28c0085cc01c5cb01c5cc0285cb0105cf3345ce31c5cd0345ca028080f447a6c427a5c417a2c4079fc3d79bc3879a94179693d79593679293578e92d78c92c78b64178363e77f63d75863c75463675063574a62a74562973f62027834202334173d33673933572433471c33271732a71432670e31e70b31d6e931c6e531a3283143ff0421610416e00366cf0326c103165003063f02a63802663001e62801d5d001c5c901a5c50123fb0114e900858a6304b30105c19340250344b20285c0c4058963c5c73305c631c0240404b103442a33c2760404e50285c301c58b3240260285c131c0280342680245c2c385c092c5a26355b362959762053633558833259432958832652731e50b31d4f53145bf0364c303527403427202a4ed0294310113260085873304ae01c4289304ad01c4056285bd62858633c5bc3284ac0345bb0284050285a66345453344e40345b902458532407fc385b79365af63559662058433252631e50a31d4f43142710360210355b60295b502643001132400851f31c5a29405b393442a33c58333051e31c4a802851c6284a733451b31c51a31c5b1c385b09365af92c5a962a5a062959b62058333254432a53132951d31e52c31d51531c4f33140200354e302a4c10294a502844101d42f0113230084a40284a30284a46285ad6345ac31c4a20345ab01c51832853f31c4e101c5a964052233453e32851431c4e002853d3285a593007ec385a792c5a66205823325a432a50932954131e55731d53a31c4f231427003601f0354e201e42e01132200851131c51031c51331c59f93007dc385a29365a192c5a063559a62058133259e32a52d32951231e52b31d50e31c4f131426f03601e03544202942d01132100849f02849e01c59cc3c59b64059a62850d31c49d02849c01c26e03407cc3859893159763659662058033253831e52f31d4f031426d03601d0354df01e4c001d49a01c42c01132000850631c26a03453694059493459233050531c26903449902859031c58e01049802859033449702849832858e03459264059133458f32849603458d01002701057662856731c58b01c49501057562858a33049403456601c57431c26803456501042932857f31c49301c56401058762857e33442832857331c49203456301057231c56201058593457131c56101051931c49002856001057032857d31c55f01057a31c55e01048f01c55d01048e01057f31c48d02842893057e63057032857d31c4de0284dd01c57831c48b02856b01051933457a32848a02848901c57832848802856a01048701057632448602826702842931c48502857262848301057592c57462a57362557162051932957031e56f31d56e31426602a4eb0294dc01e4bf01d48201c31e00848101c48901c48b32856b02856a01c0060344be02802701056702448e01056431c48d02856262856692c56562a56362556162056032955f31e55e31d55d3140060294de01e55c01d343008589c3858893658693158492c58363558262a58162958062057c32a57b32957931e57731d56d31c56c3142650364ea0354db02a4bd02948002856901256801155b01031d00847f01c55963447e028558c3c50963455762850431c4d502847c01055532855402847b01c4d401055232853c31c4d301c47802847701047601c47501c54d6205473144d90124bc01147401031c00855092c54662054f32a54e32954c32854231e54031d53931454b02a54a0294d801e4bb01d47301c31b00853b3284d202854732854693042893051832853f31c4d001c4cf0105426304d701054063053f33407b92c53d62053c32553b31426402a01902931a0084690105396304ce01007ac3855393255193154993054892c54562054433554332a52232954131e53e31d53a31c5383142630360180354270294d601e4e801d4cd01c31900850231c53562850131c50031c5339344ff31c52a31c078c3853693653493153292c53163553062a52d62952f62052931e50331d4fd31c4fb31426203601703543502943401131800852a32846602852a33452d93452c64052b63452933446503451133451f32826103451a33442b31c46302852501c42932846201c5239305183344cc01c51733451633450f31c46001c51163451f62842b33045f01c51332845e02845d32845b01c4296244cb01045901051c92c51b62a51a62051932651831e51731d5163144ca01e4b901d45801c4250113170084c901c51333407792c51162a51062050f31426002a01602931600845701c076c3852793652692c52463252262a52162952062051e33651d33551533451432a51232950e32850d31425f0360150354c802a4b802945602842401d31500850233450632825e0344fe31c45401c25d02850263450662825c02845301c4c701c50062807492c50262a5016254ff6204fe31425b02a014029314008073c3850b93650a92c50962a50862950762050533650432a5033294fd3284fa31425a0360130354c602a4b702945202831300845101c4fb3284fa31c4500284f66344f762825903439802844f01c39901c2580284f76304f662425703444c01c44b01044e01c072c384f89324f56364f46204f33354f231e4f131d4f03142560360120354ef0294c501e4b601d44a01c3120084220104b00284210104eb31c0060104c39404ed9344ec33c4ea3304b50284200104bb9304150284273344e832844802441f0104d10282736344180304e131c4d001c4ca0104d70104cb01c4e13344cc0284c90104ce01048d3244166244853244926304de0284dd01c4dc0104d89304d90284d89304d701047e9304c70104d401c4706244166244cb01c46932406e92c47b6264d36254736244d262041531d4d13144d00294cf01e4cc01d4ce0084626244cb0284173184cb0104cc31c4ca0344c901c4c701c06dc382769364e692c4e56364ac6324e46204e33354e231e4e031d4df3144db0324da02a4d601e4d501d4cd01c4c80124c60114c500841d01041c0104b931c44001c41b01041a0104bf31c4be0104bc3284bb9304140104b933441301c44e0282736344b003006cc384c39364c292c4c16354426294c06204bd3324ba32a4353294b831e4b731d4b63144b503601103543f01e43d01a43301241e01141101040c00e4010084953240266280289344943304b30244b20104b00304930244166244ae31c4920304ad01c46f02840201806b92c3ea62a4056204a632949b3144910264aa01a46401245501144d00841803049002445f01045d31c45c0104a792c4a66204a131e49e31449002646d01e45e01246601145801044c0084a43284a301045a01c46b0104a133446102846a01c49f93049e33445701006a92c49c62540562026e32a49b31448f02646801244b00826a62845301049802849701c48731c02701048631c49502441701c48e01049331c48d02841601c4850103bb62848401045b01048e01041662448d32448901045b02848901c4870184170103ac31c48662026731e48531948431445b01d48300849492c26862a49262549162049032948f31448c01e48b01d48a01248801148201048100847f32847e93047c01c47a01c47531447100847862047031447701e47601d47401c46900847101c47062441701c46c01046e62445a01c46b01046c01846b02846932406992c47b62647962547362447262046f31446d02946101d46a01146800846633445c02841901041701c46262445a02845902841902441731845d62045c31445b01a45a01245900806892c26162a46462046332646131e46031445f02a45e02945802845700825d31c06792c25e62a45562045431445302a45100845101025832839931c06692c44f62640562025732a44e31d44d31444c02944b0084b192d06292c4af62b27462a4ac6274ab6214a96204a832b4a53294a23274a031f43d31b49d31549a31449902b49602748002647d01f46701e40c01b46501345601245201145000944a00844501044502844833444704044602844401c41001042531c44002840f01041401044033441301c02094044293444164042432843f03443c01840e01043b03443801043b02840502843802843d33443c32843a04043903443701c01003443563443433400f04043303441d03442202800b03442531c00a03441b02840f01c00903400803441002800703441a01c41901c42b31c41802842101041701042932841601c42893041501c00503441401c42533441302800403441201c41d63442262842103041501c00e03441401041901041701c41662441402806192c41d62a41c62041b32941031d41a31441802641501e41301241200800a63441062840f334060c3843193643092c42f63542e62a42d62942c62042a33242732a42632942431e42331442003600d03500303441f02a41e02941102840e01e40000840b03440801c40b02840502840802840c33440a04040903440702840502840202840203040493c40333c0020344010284000105c5c3905ec385c49375be9365ba9335b892d5b492c5b26375ae6355aa6335a862b5a362a59d62959962159562059333758c33355a33255632b53732a52e32952831f50c31e4fc31d4f93154ee3144e90372550360010354e702b4c402a4b402944902844302743e01f43601b43201340d01140600f3ff0093110083f79343f6c403bd63c3fd3303fc31c05f04029733c30e04030c0283f931c27500c3f731c3f8c383f692c3d76353e56293cf6203843353bc3323cb3293bc32637531e36131d33b3143f50362a503132602a32c0292a00112720083f36283f23283f10283da63438d33430b0343ef02427503029e31c10d03429f01c3bb01805d92c3ce6203c73293ba32637431e36031d3373143ea02a3e90293e801127300805cc383ed9363cd6203c63353b933237331e35f31d33631432403615f0353ec0263eb0253e702429d01127100836d31c3d79403e59343e363029733c36a31c3230343e131c3df01c3e13343df6343e39403e26343e031c3de01c37033438a32836931c30902838932830802830601005bc383db92c3da6203c53353b83323d932a35e32938b31e39531d38731c33431432203615e03530a01e31001d30501c29c01127000836731c36631c2b201c2b13283d40342a602805ac383d79363d692c3d16203c43353b73323d532a37b32936831e37a31d36431c33231432103615d0353d30252b001d29b01126f0083d162836331c3ce018059c383cf6363cd6203c33353b633238631e38131d33031432003615c03530401e2e401929a01126d00835b31c3849403cb93435a31c35862803d31c35731c35631c35531c3c702435432839431c30301c37931c3c9c383c89363c692c3c562a3c46293c362039332a38032937831e35931d35131c34731415b03530202a2e30252a40112690083c13343c03283bf0103ae62803d31c3a001c3ad31c39f0103ac0103ab31c3bb02839e0103aa31c3ba02439d0103a93283b531c30101c39c0103b231c39b01039a0103000103a93283b531c2ff0282fe01c3b031c3a40103b23283b03283a30103ac01c3ab0182fd0103ae92c3ad62a3aa6203a931e3a831d3a731431e02a32a0292fc01e2e20192660080479303a40283a301c2e102439e01830001039931c3a092c39f62a39d62039c31e39b31d39a3142ff01e2e10193980083bdc383bc9363b992c3b862a3b76293b66203b432a3b33293b131e3af31d3a631c3a531431d0363290352fb02a2e00253a20123a101139701026500839433435432839431c2f601c35e63439562839334035031c2f502831c02839132831b0343900283883282f801005892c38962038831431a02a159029296011264008057c3838f93238e92c38d62038c32a37032938b31e38a31d38731c3863143190361580352950292f701e26300834d31c34c31c34f31c15702815633437f03437e028056c3838493638392c38262a37b62938162038033537731e34e31d34a31c34631431803615503537d02526200837933437932837b93437a63437834037733436733436d32837402436c02836b33429831c37201c36531c36c01036763436d62829833036b3243170282f401c05592c36762a36662036531431602a154029294011260008054c3837593637392c37163237062a36f62936e62036a33636932a3683293643283633143150361530352f302a2df02529301d25f00834d33435b3283563283553343600243543342f201c35333435233434b31c34d63435b62834f3283560182f101035892c35762a35562035431e35331d3523142f001e2de01925c0082ef01c34f33405392c34d62a34c62034b31431402a15202925b008052c3836193635f92c35e62a35d62935c62035a33635933535133435032a34e32934a3283453143130361510352ee02a2dd02525a008047930348c3c34734034632834531c33c63433d62834302803d92c34062a33a62033531e33331d33131433f02a1700292ed01e2dc01925900833d63033c62433801833901c33862433a9303370182ec0103359302eb010333930331930047930051c3834293234193133e93033b63633662033431e33231d33031431203614f03532f0292ea01e2db0192560082a79342a793028e01028d0102da01832a31c2d902432d93c32c93432b33c3293302d802428c01032563031701031a01031601031e01031c01c31b62431a01031401031702831601c31401c05f92c30e63532763232662a32462032332932231e32131d32031431f03231d02631901e31801d31501231301131200829631c28b01031062829533428a0102736283073282756242f80102f401004592c30862030731430302930102630601e2f201d2fa0122eb0082f101c30331c2f601c2f00102fd01c3000103000102fd01c2fd01030131c2ff0282fe01c2fc0102fa0102f80102f101c2f23282f60342ef0102f401c2f10282f10102f231c2f00342ef01c2ec0102ec6242ed9302eb010042c3830e93630d92c30c63630b62030a31e30931d30531c3043143020352fb0322f902a2f701e2f501d2f30122ee0112ea0082e80402e70282e601c2d50342de6282be0342c70282bb01c2da3282d40282a201c2d30282c601c2e26282d93342e131c2d20342c50282a101c2d10342cc01c2ba0282bc01c2de6342d00342bd0282b901c1373282cf0282c301c2dc9302ce0342c201c2900102da31c2c101c28f0102d93242c001c2d23242ca0282b701c2d431c2d30102ba3282cf62425192c2d56202be3292d23262d131e2d031d2ce31428901127d0082cc31c2ca0342b601c2bc31c2a231c2c10282c601012601c2c36242900102c101803f92c2c86202c73292c53262c431e2bd31d2c23142c002a12302928801127c0082ba31c2bc3282bc31c2ba3282be6342bd6282bb3342b93282b70342b602827503003ec382e492c2e36352e06322df62a2dd6292db6202d833613333528731d27b3142d70362d60352cd0342cb02a2c90292bf0282b801e2b501d2b40082b20282a662429431c0cb0342b10242860102a59302b06342933280ca0402ae0182850102ad0342ab0282ad01c2ab01c2ae3282ac0402aa0342a901c2a70342a602815b6402a56302a434029001c2a231c28f0282a133028e02829f32429e02429631c28b01c29431c28601c29831c28d01029631c29432804793029262829001028f02428e62828d03028b31c28903428802828632803cc382a093629d92c29c62a29b62929a62029933529733229532a28732529331e29131428c0360ac03528a02a28702528501e27900828304028203428102827a01027303427d02827c01c27a63427f94027e33c00203427b02427901026c02427592c02862026e31426c02626a01d26801a26101225e01125700827393426401026001026e33426c63425d01026a63425c01026701026732826863426601026401025b01026163426001c25d01c25d32825e63425c02825b01c25832825831825962425733402492c27763627663527463427262a27162027031e26f31d26d31426b03226902926502626301e26201d25f01225a0112560083fbc3903bc383fa9373f49363f09333ee92d3e692c3e46373dd6333dc62b3d862a3d26293d06213cc6203ca3373c23353be33339633239232b38532a37c32937631f36231e34931d34431532e31432803731103614e03530f02b2e902a2e50272b30252af01f2a801b2a301328401128000f27800925500824c9402386401a531c1a431c0bb31c1a36280b932805d31c0ba02825101c24192c21362a2076291f46202523351d331e1ba31d1a231c15f31425003110402a0b801d07f01205c01102100821264023563420e6281a131c1000282346341a031c19f31c24dc3824c92c24b63620663523662a23e6292316281f36201d231e1b931d19e31c15e31414d0290b701d07e01205b01101f00820c62819d31c0fe0280fb01c19c6280c103424701c249c3824492c24863621863520d62a21762920a6281f26201df3351d131e1b831d19b31c15d3142460310ff02a1080290fa0280b601d07d01205a01101e00819a31c19931c24493420962819831c24303c0f902819731c19631c24192c23062a2296291f16201e93291d031e1b731d19531c15c31424003213f0250b501d07c01205901101d0081cd31c19401019331c23d02820694023e9342026281cc31c23c03c23332823263423a0280f801c23301c23492c2326201593140b401d22f01a07b01205801101900822f62822e01c239c3823892c23763621263523662a2356292316282306201b63351ec3291583140b303522d0320f701e07a0120570110180081ff6281c831c1c731c1c631c2230241c40101fd6281c331c22802818d31c18c62822603422501c18b31c18a01018931c1880102206201fa3141cb0121b501118701015700818601022392c21662a2016291f96201ca31e1b431d18531c15631422202a22102921f02821e01221d01121c00822bc3822a93621893522992c21562a2006291fc6281f86201d73351c931e1d631d1c231c15531422703222403121b0300f602a07801205601101700818031c0940281c131c2190300f10281c031c2160300f001c218c402179402156401bf31c0ef02821103020b6280f301c20c92c20b6201543140b201d077012055011016008213c3821293621093520f92c20e63620d63520a6342096201e73351b232915331413e0310b10290f201e0760120540110150082050301fe6281be31c2010301ff92c1fe6201523141fd026074012053011014008207c3820693620493520392c2026362006351fc6341f76201e63351bd31e15131413d0310730120520110130081fa01c1f902408e31c1f86341f76281f633c1bc31c0ee01c13c0241f492c1f362a1f26291f16201f03351ef3321e532914f3141ee03513b0250ed01e07201205101101200806e0101b66401ec6341b031c06d0101ae31c06b0101ad31c06a0100690101ab3280680100670100660101eac381df9351e992c1e86361d76351e762a1e66291e56201de32a1d531e1af31d1a931c1643140c00310ec02a0ae01d06c01208701106201001100818331c08e31c18231c1816281e33341e23281e10101a831c0eb0281ab3280640280ea01c1dfc401b26341de3401dc3241a731c0700340e902817c31c08e31c17b31c1dc63417a6281db3401da3281d90101ac31c0990301ac3341b40301ac3341d79401d66401d534016c3181cd3281c13341c03280e80281c63281ca0301c53281cd6281930301cb0281be3281ca03018b0181780181c401c1c892c1c762a1c16291c66201ac3291c53141c302618c0251850240e701e0100081800240e601c1c19341c06340e501c1be3341d3c381d29361d19351d092c1cf6351ce6201cc3361c93351c23341bf32a1bd3291bc31413a0310e402a04f01d0bd0110a300d00f0081a43341a83340e30281ad3281b50281b40301ab3341aa32806101009a0241ae92c1a86291ad6201ac3291ab31e1aa3140be0250e201e08801100e0080e101c1a89340e001c1bac381b99361b89351b792c1b66361b36351b262a1b16201b03361af3351a93341813321a732a17a3261623141390310df02a08a01d06001208501100d00819f63404d31c0bb01c08e92c1976201a43291743141a30250de01e04c01100b0080db01c1a092c19f62017331414c01d04b0110090080d901c0bf02819d92c19a62017f32917231419c0250da01e10701d0d601c04a01100800819a6281990300d501c08e92c19762019031d17131419602613801904901100700819401c19303018b01818f01c18d02818831417900818b62017831418a01e18901d18701c18600819192c17f62919062017e31e17731418e02618c0251850240d301e00500818332818201009501c1800240d201c0d001017f93417e3340cf01c17c33417b0101790101780181639301773280ce01013701808e92c17562617462017331e17231d1713141700291360190cd0120040080866301a592d1a292c1a162b19e62a19b62919862119562019232b18432918132717d31f17a31b17631516f31414b02b14902713402510601f0cc01e0c801b16e0130460110a300f03600900300816b33416b31c16c62816a34016933416801016331c08e31c163930166c3c16563c16433416231c05f01015931c15431c0cb01c15931c15701c15231c15602415432815232815093016093215f92c15e62a15d62915c62015b33515a33215832a15532915331e15131d14f3141330250ca01e0ac0110020080b462814c31c0ab01c04501004401014c62804301014d9340b364014b31c1480300aa01c04201014702814301c14602814201014731c14603414331c14331c14203414962814834014503414402814101c13862811401c13202811301c12103412002811201c12b01c11101013c33412a02811001c0a231812903410f02811f01c12803411b01c12601013732812501c09a01809e00c13892c1366200dd32a04131d0a231a03331413102a12f02912402813501e11901d10b0081230280d801c13262813131c0fd02811801c12f62811d02811701c12731c12b0280a100c12601c1276201253140d801e0400110a100e03000812d92c12c62a12162912a62012931e12831d12431c1233140fd02a0a901d0a001a08401203f01102f00809a00c12193412063410f32811f31c09902409f01811831c11962811d03411601c11b32806501011802811831c11962811703411602811102809e00c11492c11362a11262911062010f31e10e31d10d31410302a0a801d09d01a06501202d00810b31c13fc3813e93613d93513b92c13a62a1396291346281336201023360a732909c32608331e03e31d02c31413003612e03512203411e02a11c02911a01e11501d10c01c10a0080c19300b262810731c0a601c0bf6240be9301076340dd0300c0c3c1089400b163410631c10203c0a501c0de0100dd31c0fd0281030100fc6280dc0100f83280db0100f331c0da0100d90100d80100d70100fe92c0fd6250fc6200fb32a0f13290f531e0ee3140eb0290e80120e30110d60100cb0080d50100f83280999300f16340f031c0e70100f53340f33340946240e60100f19340f03340e50100ee3280eb6340640280ea01c0e20100e10100eb9340ea0340e00100e602809a6240e63280953180e66280e86340e70340e501c0e10280e13280e16280e36340e20340e001c0d801c0d731c0d96200d83190d73140d201d0ce0080d131c09501c0d46240d23280d00100953180d10180d26280d00280ce01c0de92c0dd6250dc6200db32a0da3290d63280d53140d30290cf0110cd0080cb328104c3810293110192c1006360ff6350fa6340f96200f73360f63350f432a0f231e0ef31d0ed3140ec0350700290e901d0e40120df0110cc0100ca0080c70340c401c0c731c0c431c0c431c0c86280c60400c50280c301c0bf31c0be6280c103408901c0bf0280be33003d31c0c093c04f3280bd31c0bb31c04d31c0ba63004c31c0b90300b462804b31c0ab0280b262804a31c0a602804931c0b46280b26340b093408831c0820100413300440100ab62804301004031c0416280a90340a801c0a66340b8c380b79360b69350b592c0b36360a76310b162a0af6200ae3350ad31e08a31d04631c0ac3140aa0360a70310a502a08101203c0110290080a233009b0340970280a132809e31c09602809a01009501c0a131c09402809e31c09302809201c09e31c0910280a26280a033409f32809d31c09003409901009a02409501c09a31c09402809b31c09903009602409501c09201009501009201009201009631c09402809301c09101009731c09003008e31c0a362809c33c09804008f03408d01c08662808931c08833408933008831c08201c08633003d31c08403406501008203408b63c08a62808734008532808303c08102807b62807762806a02807b62806e02807562807462807933007763406803407532407463406703406602806501006403406303406e32806101c06b92c06a62006932a06831e06731d06631406502506401e06301106103407fc3807e93607d93507c92c07a63607863507662a07362907262007133107032a06f31d06d03606c03506203406001d05f00804d31c04c31c05d03005862804b31c04502805562804a31c04931c05862805362805563405363404862804833004d02404401c04c92c04b62a04a62904962004832504731404302a04102502500804401004431c04562804301004002804031c04162803f03403d31c05cc3805b93605a93505992c05763605663505462a05262905162005033104f31e04e31d04631c04203603e03103c01d02400803831c02a01c02801003731c03503002601003402403893403733003302402501003431c03202802b01c02e01003101c02701003432403001c03101003101803232403001002701002e32403563003331c02f02802d01002701002b32402601002a93402501002601002701802662802893402501003ac4003963c03631c02c03002901c02401000c01000b01000a01001931c00901001631c00801000701000601001a31c01a32401b93001931c01431c01001001632801432800e01001002800e02800c62a00b62000a32900931e00831d00731400602600501d00400802293602192c02063501f62a01e62901d62001c33201832a01732901531e01331d01231401102900f01200d011003010002008253c3924fc3824e93724a93624593524292d23f92c23b63722c63621a63521462b20862a1fb6291f56211ed6201eb3371e43351e03331dd32b1d83271d431f1bb31e1a631d16d31c16731b16131514e31414a03714003310903110502b0c902a0c20270bc01f0a401d08c01b08001305e01203b0110230090010085c80cf3fe0ce2540cd00004f 19 6 12 11 1 6
def s24Data := fun i => decodeNode 11 23 0x1885727106e49947a4c38f478817264d3d031a7a0c3db93881e70cd3ce01879cc38b93283726503cbb14797028f2f27b7264dae4e20793030f2726b727133c7e2079033cf1f25b726503c6c965c9641b93881e124d3c4b14784934f0e639e124d3c280e78463eb92c81e018d3c018e78063db93871d664dbac81877c935eb3259d658a3bcb1b759635eb2c69dd98abacb1a774629eb3259db18abb6012770629ed8c41db0ca3b680f76c628eb2c41d64cd3b498f75931deb3259d7d8abaf812764629ebec41d7cca7af814760012ebe639d64cd3ad99475b010eb603dd64077acb1e5c9634eaf879d558a3aab1b5c9c40ea2051d480c3a8b1adc9c40e97279d2d903a5c9a74c634e96c55727103a3320746934e8ec69d198a6e4e1e740930e87281d00cd3a001a740620b92651cf8cdae4b1473b31ce76c79ce8cd6e4b14738931e4b259c958d792b10725335e4a639cc404398999725328e5f261cb8cab9299a72c31ee4a669ca8c7792c98727028e4e629c940ab9299a5c9c40e3b269c88ca38ec9a72031ce3b269c780438e9995c9c40e31269c625038cb1071832ab92669c54c738a9935c9c40e1ec69c3cd0387c9a710334e1e63d7271038619a70c31db9326dbaa4d77549670531ce0c021c18c9b82c9a6ea628e07263baa4d38001270092cdd4c6bba98d37e00e6fc631dd4c55baa4d37cb14eea634deec41ba8cd77519a6f4331dd4655baa4d37780e6f0024dde653baa4d37698f6ea634dd6629ba8c72e49a06e6334dcc651b98c6ae4b146e1028dc2639b880437081b5c9c40da0c51b74c736eb1e6d0334da1269b600436c9986d8028da1269b540a36a80e6d0934da2639b48cc3688086d0032b93269b358a366c9e6c2628d84639b281036118e6c8630d8c639b180d3613146c4630d86039b080c6e4c9ae5192cca2c51af4c735eb19651634d74639ae98c728c966a962ad52c53aa58835a00f6b4628d52c41aa4c7b5498eea9620d5c025ab8c73549946ab010d5603daa407754b18651930d4cc69a998ab28b14e51620ca263b9440db2881ae51634d36639a740434e99869b31cd360559458a34b98e69701cd2ec61a540d34a814e51629d00c41a0004348993680010d1e64ba018834318f68631dd0c629a1804b43008e86314d0e021a18c9340312683328d0663da00c5340008e80028ca2c519f4ca33e80f651034cf40519e807728b1467701cceec619d40733a809651628ce26399c407338b1866e034cdc0399b804728b14e56620cac6399a8c9b2b194668325cacc4197cc7b2f98ee5f314cc663997cc532f80965f011cbe6499598932e19465c31ecac63b958c532b014e56028cae0239580432898e653010ca6649948023288185c9c40c80c819024d326b1a640634c90639920ca32480864833cc806699180d32049a641334c82c51908ca32080864002ab926698e40a31e820639034c720518e80731c8135c9328c6c0218d98c31ae20631028c66c618c40d31880f5c9628c5c6398b98c316e20629628c56c798a4cd31480edc931cc4c021898cc312c9b5d131cc44021888cc310c9add192cc206398740430e993610328c34021868c970818f61131dc22629858c730898a611012c2202384404308992610934ba264983a4b2e8b1add162aba264982a4d304b14dd1940c0b2698180c302b10dd1010c066498098d300b105d1334bfa6517f4042fe998dd131cbf66557458a2fcb185f3324bee0697ccc92fa8145f3010be664b745892f8c9a5ec334bd86317b98a2f69945ec31eba2c697a58a2f498a5d101cbce0557440a6e8b105db329bb662976c07aed8145df01cbbe03376c0a2ee8095db008bb60517464d2eb3145d6634bae62975807ae881a5d2028ba403974803ae880e5c9334b946397280d2e50145cb010b9605172806ae4867800330b8c63971b0e5ffc9bbff01cb878716fcc72e0c965bf036b7f26cffd8a2dd9945bb028b77266ffc092dcc96bff936b6a0536d409adac963ff934b66c6efff0e2d7c9b5af92cb5ec6affd8d2d598e5ab01cb56c66ffd902d4b15bff92cb48c416924c2d29955a462a7ff26d67a4b2cf31ad9e930b3e6556798a5ffe1e59a640b34c51669885ffc98d96636b2cc41659881ffc9a5943377fec81634cd2c699a590328b1a069638042c6999bff01cb1666162b0e2adc9b55b628b0f26356e4d2c2c9655b635ab6c5556d8a6adb1055b31cafec615f4c72be99555b329ab66515e8c7aad99457831dab66495da4b2b731556e625adcc515c9882b718f56e31dadc6295b8c72ad98a55b028ad40395a804aad808d5b024acf2595718aaae18e564625ab8c51589882ae194d5c31eab863b570c52ae00ed5c010ab6664ffd8d2ace1e557628aae656ffcca2aa014554932a7065154a4c69c49654a32aa94653529882a699454a02aa9405352a4c29c496538328a8f2615198829c19ad3832aa70c61508c7a9c31853f334a7e63b4e18829d992d3b314a766394e18c29c98a53832a7ff26d4bd8a29ac98d2f934a672594bd8d697b1552f620a5e652ffe4d294b20529634a526694a8cd29498fbff936a1b25943407292b1950d930a46c554358a686b1050d628a3e66d434cd686c9651662aa2cc41458c9a8b18f51631da2c629458cd28699550d334a266534358aa87b1050f314a1e651434c528698f3ff9369fb2593f58aa7eb14cfd6209fac51418cda7e9954fd3299fac553f98967f3145006209fc6293f8ca27e98ebff3289f46393e8c55ffc994ef6309ecc493d98da77b104ef3359de63d3bcc767798a4ef0299de628ffe4d27519e4ea31c9d66613a80ddff9944e802b7ff2593158da62b104c533598a63d314cd27098ecc531498a0513700726e0084dc03298a0553140a26cc984d70109ae03d3140766280e4d462599cc41338c5267014cce01e99c0113380726298e4c9010996069324072648094c501c98e023314022628153ff93696b2592d58d65ab104b531c97c0212f8cca5a9944bc9309766552d4cd25c98f4b531d96a6292d40da5a814bff0249640212ca4b6250184b062b8946392b407256b13c4a6218940352a988225195c4a92c94cc41298ca6251944a301094664f128cd25098fc4a93093c669278c5625312c9b3149366291280ae2501449701c92e04f1280924ac9648131c926c4b20588240994c81314902021238c924680f48101d90202520407244808c8101890ec4120cc664198a4830089060212040224081344a3288ff2611f807e2500e47c6268d00391e98963431047401e8e803b1d0c523a80e4746248d0c411a007238b124703148d0c491b80a63400c46c0288d60231a0c923480446801e89466919804e253104573268aec49188c7a2b98a45702a8ae05315d8822c98a45901a8b20251640222c8144570088ae0251298822998a45302a8a602312804228804c4a62689663b12cc5225814c4b0088960111280a1ff99a4440408880511100a22280e4440277ff2690fd9021f99a44003487e03effccd21b9944370288760810dc0d21b81443801c86e036ffd8d21999a433034866026ffe4da0749640e63581cc550398a60731040e31c856665038ca214c9842832a81c653038cd21298f40e31481cc510840c21081b40e02a81c0530398aa093104123298246290480420c81341201c82ec4905807a090144140128240110480a20731440f33481e03d038045ff99a40702881608101c0d20381440802880e01effc0a202c9e40033c8000610080a2000084000097fe19c000cc1fe18e3fcc394ab26e954c71fce1c3f531c7ef258fd40d9fac9b2556287e2650fc40a1f8c99a550247df25a9564d9f38133e70257ce054fa00a5f4008be80247cf2589564d1f2b1ba559407bcc68f78cd1f098e3de6347be038f798cd2ab15a5592c7b2c40f64ca9ecb152559367a7258f4cca9e981a3d40257a6c529558a1e8b10a5563679a030f39881e6b1025593479666e9570e1e1c9b3c302478f258f0d8a9e1b14bc362078666a954cd1df9943bf01077e6669570e1cbc9b397028776048eea4b1cbb1539762972ec40e5cc71da99539732972e650ec8c79cb9943b031d72f258e9d8a9d380e3ac018756c40e9cc79d398eba731474e638e5cc51cb8143a301c746024e5c045cbc9639862a730030e79881cc18f39831d730628e60c71cc80439801072e6649558a1c998e394340726656954ca1c801439093270d258e19881c319538631e70c63ae19881c418a38831c70c628e18ca92ac9b37d92c6fac54df5881be99ab7d0346fc050df8095be994a559346eec68ddcca1bc9a03773346ee63e9564d9b181237492c6c6038dc98c9b1b153636296c6c40d8d8a1b580836c3246d666cd8cca9b1994b6362a6cac40d94c51b29943633146c663c9564d9a501236092c694c54d298a5a531034a6286b666cd28cd5a549635262a6a4030d59881a918f35231d6a4628d48cd1a519534a33469e652d298a9a5b1034b314696650d28c752ae1e34534068a650d14c71a298aa55028687264cbe4c597b1533f02a67f260cbd8c19e31233c63665f260cdc0719cb1233801866ec40cbe4c19a98f32f93066663acbe4c19898a32f02965e6289564f194c9a32933c652638ca8cc19481ba55632624c54c498c192b1031232962463cc48c758918a312032624020c780998900e31c624634020c680798900eb1202862c038c580498900e314011624010c480d92ab1431002b4ab26cbaa4b17531b2ea6205d463cba8c757531030631460c03cc18c717518a2ea31c60606aba8c717e0083000285f8038bf00417e8082fc0325d4020be80a9750082f801e5d4068bd80757500e2f40125d4638bbc0417881a2ef01c5de022baa4c175b122ec0105d6010ba80a92a8202e60285cc038b9809d2ac962b4635568c50b84c7170b192b462a568c68b798a55a4982dc620568638b68c916c99b2b403656806aad18816718e2d30105a664cb38c796718eace62459e628b380d15a18e2cc02a568068b280a55a3102c0329580020b18c996018f2c0624586628b00061608152c0028568c68ae58a15c98e2bc334572650ae8ca15c80f2b403456c050ad80755a0042b40254aa050ac809158b1a2b001f4aa650aa4071568202a901c556068aa40715480da5503454c050a998c1521a02a40134aa638a88cc150c9b28532453c048a7a4b142b1528562950ac40a14cd54298e29833250a638a58ca94299429431e50ac50a48c514280829002451ec50a340c14681b28531c516054a140d14401428802550a650a1807942808a55040502068a040a140807a559404f26789e40a13e00e27c0244f2c689e80413c804a556364acc6a95a4b13ab1a2569344e6c549598812b18f25631d4ac6689b8c512b31a26c0324acc689a80a52b31a2663284ce0209980992b00826401e4ac03a9598d13000e2600124acc6896cca12e81425b01c4b60229598912b98c2583344ae0109580212a866800c3900266a94007128818a50c3800326e0070e125c9624b63649726c0070e12331b24601c48e06291a4d400c9a24303c48725a0064b12001924092c0032688f00a11e81e23c6370020508eb0e116c9622d63645ac548b58a516c9623201c466c408c98a116b1022d62845c0388b80c916b1b001c3843726c86e4b10d81422803243606889407112818a1b92c4380548700a50e3102200284380248700450e00421c030436c6a0040c10ce2021594042a0608599010ab15801c3841326c8240c108c9aa0992c412c6c8258d504c9620b620416c6882588104b15001c383f926c7f00c102c9a9fc92c3f8c6c7f00c100b1a9fc92c3fac407f4098feb1a1fc6290020387e8090fcb1a1f66283ec6787d988400c961ee62a3dcc527b9880f719a9ee3323dc06a7b988000b1a1ec3370038707964b0f2b1b1e562a3cac52795880f299a8013343c2650784040f0999801c403bc680778cac00b1a1d93403b2650764040ec9938019403aac80754d00ea98f801c3837926c6f24d4de4961bc635378c406f18a0e699b1bc028396060728cd4de4961c362a386c4070cc50e180e1c40263866686f24d0e031a1c032a3786686f8ca4de18a1bc31e00387069e4d8d3c9a9a792c34ec6c69c0a0da8181b463534ec5469d880d399b1a733534f2586a9880d51949aa31e3546286a8cd0d3c9a1a832a34e63a0064b4b71949a30253472585b98acb749619f62033ec545ba4b0ce01299c6292dcc506640c0ccb1096e62032c04c659880b700e1940303266565ba4b0c2b1018501c31e04c6140a0c681298562030c03c618074c318a18801c30c010618090c299496e328304020608c9cb70121809342fc6685f8c7cb719a17b0102f66365b8040bc80c1783282ee62a5b9898b831017031e2e063a5c0c50b80149703142dc0265b8c7000b1416831c2d66805a0cd0b400816831b0038785898f0b119a1629302c6638588c5400c9914f92c29ec5453d8a4a7b1014f33529e66453cc70ac99514f01c2ae048558ca4a799415431e29e650548c74a7c9815031429e6280064d0a5b1414c31c29606e0058a0a09a014131c28c0685180d0a081414131c284068508070a0819801c3821526c42a4d48519a13c92c214c544298a48549613532826ec404d40789ab1410a620214c504c4c709881b10a62825e06a42a4b091b15123028256c4048cc789198e92362024a038498c509298e12331424606842a4d08fb1a11f31c23e0544280d08e81490a32823603c4298a08b18e11803422c0504580748549610d62a21ac524340a088b1010d31e21a63a434c508680e10a31c2160104280c400ca010663420e6384180ac00e1c0ca01020726232a4b06531b0ca6351952583ed8947db100fb32a1f6c68329880651940f833619466a328cd07a9950ca3341e663c32a4d07819a0f031d1946503b8c506501a8ca9341d40683a80746531a0e50341cac50398070728090ca6341c00683818a07080e0e001119525833589466b100cd32a19a6523358806b98c8d73141ae650334c5066b120d402919ac50340060688140d001119a038338020668080ca3281960103280a800b140c331c18e08030c0a06198e0c401c18604e0040d060c9e0bd02817e6602f8c705e80f80131c176c602e40c05ce1c0a593614b26a2964b052b140b463614ac682c98a852c9a0b062014a66a294c785298a0a562815606c2940d05400e0a803114ac682980a85280e80162811ac50274c705099a09d32813a638278c704e99e08d31c1326382680c04c82008d31c1206382440404a81409101c1220202480404881809003411a6382380704680d80163c102c50204cc04418e088340102660218ca04081a08403c1020682080a040809801c380bf26c17e4d42fc9605f6280f6c6c17ccc03cb1a85f6340eec5417cc903ab1a0746290bec4017ccc42f99505f31d0be6501b80d82f81a85f92c0c6c4018cca83198f06331d0c662818c0943180f0630110c606817c0d03080e85f0080be0240040c02ee1c03c93607926a0f24b01e314058636078c6a0f18d02ab1503c6340a6c520f18801e19883c31e07863a0f009026c9604762a08ec5211d8802399284731408e6380f18a02198e04401008606c0f18a01f98e04003407e0620f0c701e80e83c0110038800918f01249a03733006e6380918c01699203431c05a6480c00601880803002805a6480b8040168180243240572680a80701249a02501804ec500980401280802400900326c00a4b00131a80262a004c5200988001199002930032648068c700c995002329004650058c780119401431d0046280080a40101401001200405003804401315004620008652010c780218e80431400804c0100740200400401000401000802000827800 i
def s24States := dagTrace s24Mask s24Words 7 s24Data
def s24Moves := @dagMoves 25 []
theorem s24Autos : DagMovesOK s24Mask s24Goal 25 s24Moves :=
  @dagMovesOfCheck 25 s24Mask s24Goal [] rfl
def s24Cut := dagKnownCloses s24Goal s24Cuts
def s24Tags := dagTraceTags s24Mask 56 (dagTagBases s24Words 0xfffc00000000000003f800003f80000007f00000000000000fe00000fe00000000007f01fc00001fc0000003ffffffc00000000000003fff 0xe1c3870e1c38708102040810204048912244891224244891224489121020408102040802040810204081102040810204080e1c3870e1c387 56) 7 s24Data
def s24Check := dagCheckNode s24Mask s24Goal none s24Cut 1959 s24States s24Moves s24Links (0xc0542e150b0540c150185404150005430140b8502c140305006140105000140c0242e090b0240c090182404090002430080b8202c080302006080102000080c01c2e070b01c0c070181c04070001c30050b8142c050301406050101400050c0102e040b0100c040181004040001030010b8042c01030040601010040001,56) s24Tags
def s24Root (token : Nat) : Bool :=
  let state := rootState s24Words 7 token
  !dagAllowedRoot [] state.2.1 || dagLocal s24Mask s24Goal none s24Cut state ||
    dagRef 1959 s24States s24Moves s24Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24RootsCheckBlock0 : treeBlock 0 32 s24Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24RootsCheckBlock32 : treeBlock 32 32 s24Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24RootsCheckBlock64 : treeBlock 64 32 s24Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24RootsCheckBlock96 : treeBlock 96 32 s24Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24RootsCheckBlock128 : treeBlock 128 32 s24Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24RootsCheckBlock160 : treeBlock 160 32 s24Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24RootsCheckBlock192 : treeBlock 192 32 s24Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24RootsCheckBlock224 : treeBlock 224 32 s24Root = true := by decide +kernel
theorem s24RootsCheck : treeBlock 0 256 s24Root = true := (@treeBlock_merge 0 128 128 s24Root (@treeBlock_merge 0 64 64 s24Root (@treeBlock_merge 0 32 32 s24Root s24RootsCheckBlock0 s24RootsCheckBlock32) (@treeBlock_merge 64 32 32 s24Root s24RootsCheckBlock64 s24RootsCheckBlock96)) (@treeBlock_merge 128 64 64 s24Root (@treeBlock_merge 128 32 32 s24Root s24RootsCheckBlock128 s24RootsCheckBlock160) (@treeBlock_merge 192 32 32 s24Root s24RootsCheckBlock192 s24RootsCheckBlock224)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock0 : treeBlock 0 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock8 : treeBlock 8 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock16 : treeBlock 16 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock24 : treeBlock 24 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock32 : treeBlock 32 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock40 : treeBlock 40 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock48 : treeBlock 48 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock56 : treeBlock 56 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock64 : treeBlock 64 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock72 : treeBlock 72 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock80 : treeBlock 80 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock88 : treeBlock 88 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock96 : treeBlock 96 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock104 : treeBlock 104 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock112 : treeBlock 112 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock120 : treeBlock 120 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock128 : treeBlock 128 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock136 : treeBlock 136 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock144 : treeBlock 144 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock152 : treeBlock 152 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock160 : treeBlock 160 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock168 : treeBlock 168 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock176 : treeBlock 176 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock184 : treeBlock 184 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock192 : treeBlock 192 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock200 : treeBlock 200 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock208 : treeBlock 208 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock216 : treeBlock 216 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock224 : treeBlock 224 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock232 : treeBlock 232 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock240 : treeBlock 240 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock248 : treeBlock 248 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock256 : treeBlock 256 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock264 : treeBlock 264 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock272 : treeBlock 272 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock280 : treeBlock 280 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock288 : treeBlock 288 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock296 : treeBlock 296 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock304 : treeBlock 304 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock312 : treeBlock 312 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock320 : treeBlock 320 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock328 : treeBlock 328 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock336 : treeBlock 336 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock344 : treeBlock 344 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock352 : treeBlock 352 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock360 : treeBlock 360 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock368 : treeBlock 368 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock376 : treeBlock 376 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock384 : treeBlock 384 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock392 : treeBlock 392 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock400 : treeBlock 400 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock408 : treeBlock 408 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock416 : treeBlock 416 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock424 : treeBlock 424 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock432 : treeBlock 432 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock440 : treeBlock 440 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock448 : treeBlock 448 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock456 : treeBlock 456 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock464 : treeBlock 464 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock472 : treeBlock 472 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock480 : treeBlock 480 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock488 : treeBlock 488 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock496 : treeBlock 496 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock504 : treeBlock 504 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock512 : treeBlock 512 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock520 : treeBlock 520 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock528 : treeBlock 528 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock536 : treeBlock 536 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock544 : treeBlock 544 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock552 : treeBlock 552 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock560 : treeBlock 560 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock568 : treeBlock 568 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock576 : treeBlock 576 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock584 : treeBlock 584 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock592 : treeBlock 592 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock600 : treeBlock 600 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock608 : treeBlock 608 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock616 : treeBlock 616 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock624 : treeBlock 624 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock632 : treeBlock 632 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock640 : treeBlock 640 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock648 : treeBlock 648 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock656 : treeBlock 656 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock664 : treeBlock 664 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock672 : treeBlock 672 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock680 : treeBlock 680 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock688 : treeBlock 688 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock696 : treeBlock 696 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock704 : treeBlock 704 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock712 : treeBlock 712 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock720 : treeBlock 720 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock728 : treeBlock 728 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock736 : treeBlock 736 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock744 : treeBlock 744 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock752 : treeBlock 752 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock760 : treeBlock 760 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock768 : treeBlock 768 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock776 : treeBlock 776 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock784 : treeBlock 784 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock792 : treeBlock 792 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock800 : treeBlock 800 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock808 : treeBlock 808 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock816 : treeBlock 816 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock824 : treeBlock 824 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock832 : treeBlock 832 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock840 : treeBlock 840 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock848 : treeBlock 848 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock856 : treeBlock 856 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock864 : treeBlock 864 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock872 : treeBlock 872 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock880 : treeBlock 880 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock888 : treeBlock 888 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock896 : treeBlock 896 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock904 : treeBlock 904 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock912 : treeBlock 912 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock920 : treeBlock 920 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock928 : treeBlock 928 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock936 : treeBlock 936 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock944 : treeBlock 944 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock952 : treeBlock 952 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock960 : treeBlock 960 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock968 : treeBlock 968 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock976 : treeBlock 976 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock984 : treeBlock 984 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock992 : treeBlock 992 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1000 : treeBlock 1000 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1008 : treeBlock 1008 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1016 : treeBlock 1016 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1024 : treeBlock 1024 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1032 : treeBlock 1032 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1040 : treeBlock 1040 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1048 : treeBlock 1048 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1056 : treeBlock 1056 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1064 : treeBlock 1064 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1072 : treeBlock 1072 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1080 : treeBlock 1080 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1088 : treeBlock 1088 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1096 : treeBlock 1096 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1104 : treeBlock 1104 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1112 : treeBlock 1112 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1120 : treeBlock 1120 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1128 : treeBlock 1128 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1136 : treeBlock 1136 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1144 : treeBlock 1144 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1152 : treeBlock 1152 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1160 : treeBlock 1160 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1168 : treeBlock 1168 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1176 : treeBlock 1176 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1184 : treeBlock 1184 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1192 : treeBlock 1192 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1200 : treeBlock 1200 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1208 : treeBlock 1208 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1216 : treeBlock 1216 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1224 : treeBlock 1224 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1232 : treeBlock 1232 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1240 : treeBlock 1240 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1248 : treeBlock 1248 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1256 : treeBlock 1256 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1264 : treeBlock 1264 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1272 : treeBlock 1272 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1280 : treeBlock 1280 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1288 : treeBlock 1288 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1296 : treeBlock 1296 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1304 : treeBlock 1304 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1312 : treeBlock 1312 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1320 : treeBlock 1320 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1328 : treeBlock 1328 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1336 : treeBlock 1336 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1344 : treeBlock 1344 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1352 : treeBlock 1352 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1360 : treeBlock 1360 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1368 : treeBlock 1368 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1376 : treeBlock 1376 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1384 : treeBlock 1384 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1392 : treeBlock 1392 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1400 : treeBlock 1400 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1408 : treeBlock 1408 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1416 : treeBlock 1416 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1424 : treeBlock 1424 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1432 : treeBlock 1432 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1440 : treeBlock 1440 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1448 : treeBlock 1448 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1456 : treeBlock 1456 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1464 : treeBlock 1464 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1472 : treeBlock 1472 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1480 : treeBlock 1480 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1488 : treeBlock 1488 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1496 : treeBlock 1496 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1504 : treeBlock 1504 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1512 : treeBlock 1512 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1520 : treeBlock 1520 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1528 : treeBlock 1528 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1536 : treeBlock 1536 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1544 : treeBlock 1544 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1552 : treeBlock 1552 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1560 : treeBlock 1560 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1568 : treeBlock 1568 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1576 : treeBlock 1576 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1584 : treeBlock 1584 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1592 : treeBlock 1592 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1600 : treeBlock 1600 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1608 : treeBlock 1608 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1616 : treeBlock 1616 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1624 : treeBlock 1624 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1632 : treeBlock 1632 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1640 : treeBlock 1640 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1648 : treeBlock 1648 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1656 : treeBlock 1656 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1664 : treeBlock 1664 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1672 : treeBlock 1672 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1680 : treeBlock 1680 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1688 : treeBlock 1688 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1696 : treeBlock 1696 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1704 : treeBlock 1704 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1712 : treeBlock 1712 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1720 : treeBlock 1720 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1728 : treeBlock 1728 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1736 : treeBlock 1736 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1744 : treeBlock 1744 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1752 : treeBlock 1752 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1760 : treeBlock 1760 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1768 : treeBlock 1768 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1776 : treeBlock 1776 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1784 : treeBlock 1784 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1792 : treeBlock 1792 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1800 : treeBlock 1800 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1808 : treeBlock 1808 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1816 : treeBlock 1816 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1824 : treeBlock 1824 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1832 : treeBlock 1832 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1840 : treeBlock 1840 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1848 : treeBlock 1848 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1856 : treeBlock 1856 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1864 : treeBlock 1864 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1872 : treeBlock 1872 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1880 : treeBlock 1880 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1888 : treeBlock 1888 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1896 : treeBlock 1896 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1904 : treeBlock 1904 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1912 : treeBlock 1912 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1920 : treeBlock 1920 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1928 : treeBlock 1928 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1936 : treeBlock 1936 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1944 : treeBlock 1944 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock1952 : treeBlock 1952 7 s24Check = true := by decide +kernel
theorem s24Nodes : treeBlock 0 1959 s24Check = true := (@treeBlock_merge 0 976 983 s24Check (@treeBlock_merge 0 488 488 s24Check (@treeBlock_merge 0 240 248 s24Check (@treeBlock_merge 0 120 120 s24Check (@treeBlock_merge 0 56 64 s24Check (@treeBlock_merge 0 24 32 s24Check (@treeBlock_merge 0 8 16 s24Check s24NodesBlock0 (@treeBlock_merge 8 8 8 s24Check s24NodesBlock8 s24NodesBlock16)) (@treeBlock_merge 24 16 16 s24Check (@treeBlock_merge 24 8 8 s24Check s24NodesBlock24 s24NodesBlock32) (@treeBlock_merge 40 8 8 s24Check s24NodesBlock40 s24NodesBlock48))) (@treeBlock_merge 56 32 32 s24Check (@treeBlock_merge 56 16 16 s24Check (@treeBlock_merge 56 8 8 s24Check s24NodesBlock56 s24NodesBlock64) (@treeBlock_merge 72 8 8 s24Check s24NodesBlock72 s24NodesBlock80)) (@treeBlock_merge 88 16 16 s24Check (@treeBlock_merge 88 8 8 s24Check s24NodesBlock88 s24NodesBlock96) (@treeBlock_merge 104 8 8 s24Check s24NodesBlock104 s24NodesBlock112)))) (@treeBlock_merge 120 56 64 s24Check (@treeBlock_merge 120 24 32 s24Check (@treeBlock_merge 120 8 16 s24Check s24NodesBlock120 (@treeBlock_merge 128 8 8 s24Check s24NodesBlock128 s24NodesBlock136)) (@treeBlock_merge 144 16 16 s24Check (@treeBlock_merge 144 8 8 s24Check s24NodesBlock144 s24NodesBlock152) (@treeBlock_merge 160 8 8 s24Check s24NodesBlock160 s24NodesBlock168))) (@treeBlock_merge 176 32 32 s24Check (@treeBlock_merge 176 16 16 s24Check (@treeBlock_merge 176 8 8 s24Check s24NodesBlock176 s24NodesBlock184) (@treeBlock_merge 192 8 8 s24Check s24NodesBlock192 s24NodesBlock200)) (@treeBlock_merge 208 16 16 s24Check (@treeBlock_merge 208 8 8 s24Check s24NodesBlock208 s24NodesBlock216) (@treeBlock_merge 224 8 8 s24Check s24NodesBlock224 s24NodesBlock232))))) (@treeBlock_merge 240 120 128 s24Check (@treeBlock_merge 240 56 64 s24Check (@treeBlock_merge 240 24 32 s24Check (@treeBlock_merge 240 8 16 s24Check s24NodesBlock240 (@treeBlock_merge 248 8 8 s24Check s24NodesBlock248 s24NodesBlock256)) (@treeBlock_merge 264 16 16 s24Check (@treeBlock_merge 264 8 8 s24Check s24NodesBlock264 s24NodesBlock272) (@treeBlock_merge 280 8 8 s24Check s24NodesBlock280 s24NodesBlock288))) (@treeBlock_merge 296 32 32 s24Check (@treeBlock_merge 296 16 16 s24Check (@treeBlock_merge 296 8 8 s24Check s24NodesBlock296 s24NodesBlock304) (@treeBlock_merge 312 8 8 s24Check s24NodesBlock312 s24NodesBlock320)) (@treeBlock_merge 328 16 16 s24Check (@treeBlock_merge 328 8 8 s24Check s24NodesBlock328 s24NodesBlock336) (@treeBlock_merge 344 8 8 s24Check s24NodesBlock344 s24NodesBlock352)))) (@treeBlock_merge 360 64 64 s24Check (@treeBlock_merge 360 32 32 s24Check (@treeBlock_merge 360 16 16 s24Check (@treeBlock_merge 360 8 8 s24Check s24NodesBlock360 s24NodesBlock368) (@treeBlock_merge 376 8 8 s24Check s24NodesBlock376 s24NodesBlock384)) (@treeBlock_merge 392 16 16 s24Check (@treeBlock_merge 392 8 8 s24Check s24NodesBlock392 s24NodesBlock400) (@treeBlock_merge 408 8 8 s24Check s24NodesBlock408 s24NodesBlock416))) (@treeBlock_merge 424 32 32 s24Check (@treeBlock_merge 424 16 16 s24Check (@treeBlock_merge 424 8 8 s24Check s24NodesBlock424 s24NodesBlock432) (@treeBlock_merge 440 8 8 s24Check s24NodesBlock440 s24NodesBlock448)) (@treeBlock_merge 456 16 16 s24Check (@treeBlock_merge 456 8 8 s24Check s24NodesBlock456 s24NodesBlock464) (@treeBlock_merge 472 8 8 s24Check s24NodesBlock472 s24NodesBlock480)))))) (@treeBlock_merge 488 240 248 s24Check (@treeBlock_merge 488 120 120 s24Check (@treeBlock_merge 488 56 64 s24Check (@treeBlock_merge 488 24 32 s24Check (@treeBlock_merge 488 8 16 s24Check s24NodesBlock488 (@treeBlock_merge 496 8 8 s24Check s24NodesBlock496 s24NodesBlock504)) (@treeBlock_merge 512 16 16 s24Check (@treeBlock_merge 512 8 8 s24Check s24NodesBlock512 s24NodesBlock520) (@treeBlock_merge 528 8 8 s24Check s24NodesBlock528 s24NodesBlock536))) (@treeBlock_merge 544 32 32 s24Check (@treeBlock_merge 544 16 16 s24Check (@treeBlock_merge 544 8 8 s24Check s24NodesBlock544 s24NodesBlock552) (@treeBlock_merge 560 8 8 s24Check s24NodesBlock560 s24NodesBlock568)) (@treeBlock_merge 576 16 16 s24Check (@treeBlock_merge 576 8 8 s24Check s24NodesBlock576 s24NodesBlock584) (@treeBlock_merge 592 8 8 s24Check s24NodesBlock592 s24NodesBlock600)))) (@treeBlock_merge 608 56 64 s24Check (@treeBlock_merge 608 24 32 s24Check (@treeBlock_merge 608 8 16 s24Check s24NodesBlock608 (@treeBlock_merge 616 8 8 s24Check s24NodesBlock616 s24NodesBlock624)) (@treeBlock_merge 632 16 16 s24Check (@treeBlock_merge 632 8 8 s24Check s24NodesBlock632 s24NodesBlock640) (@treeBlock_merge 648 8 8 s24Check s24NodesBlock648 s24NodesBlock656))) (@treeBlock_merge 664 32 32 s24Check (@treeBlock_merge 664 16 16 s24Check (@treeBlock_merge 664 8 8 s24Check s24NodesBlock664 s24NodesBlock672) (@treeBlock_merge 680 8 8 s24Check s24NodesBlock680 s24NodesBlock688)) (@treeBlock_merge 696 16 16 s24Check (@treeBlock_merge 696 8 8 s24Check s24NodesBlock696 s24NodesBlock704) (@treeBlock_merge 712 8 8 s24Check s24NodesBlock712 s24NodesBlock720))))) (@treeBlock_merge 728 120 128 s24Check (@treeBlock_merge 728 56 64 s24Check (@treeBlock_merge 728 24 32 s24Check (@treeBlock_merge 728 8 16 s24Check s24NodesBlock728 (@treeBlock_merge 736 8 8 s24Check s24NodesBlock736 s24NodesBlock744)) (@treeBlock_merge 752 16 16 s24Check (@treeBlock_merge 752 8 8 s24Check s24NodesBlock752 s24NodesBlock760) (@treeBlock_merge 768 8 8 s24Check s24NodesBlock768 s24NodesBlock776))) (@treeBlock_merge 784 32 32 s24Check (@treeBlock_merge 784 16 16 s24Check (@treeBlock_merge 784 8 8 s24Check s24NodesBlock784 s24NodesBlock792) (@treeBlock_merge 800 8 8 s24Check s24NodesBlock800 s24NodesBlock808)) (@treeBlock_merge 816 16 16 s24Check (@treeBlock_merge 816 8 8 s24Check s24NodesBlock816 s24NodesBlock824) (@treeBlock_merge 832 8 8 s24Check s24NodesBlock832 s24NodesBlock840)))) (@treeBlock_merge 848 64 64 s24Check (@treeBlock_merge 848 32 32 s24Check (@treeBlock_merge 848 16 16 s24Check (@treeBlock_merge 848 8 8 s24Check s24NodesBlock848 s24NodesBlock856) (@treeBlock_merge 864 8 8 s24Check s24NodesBlock864 s24NodesBlock872)) (@treeBlock_merge 880 16 16 s24Check (@treeBlock_merge 880 8 8 s24Check s24NodesBlock880 s24NodesBlock888) (@treeBlock_merge 896 8 8 s24Check s24NodesBlock896 s24NodesBlock904))) (@treeBlock_merge 912 32 32 s24Check (@treeBlock_merge 912 16 16 s24Check (@treeBlock_merge 912 8 8 s24Check s24NodesBlock912 s24NodesBlock920) (@treeBlock_merge 928 8 8 s24Check s24NodesBlock928 s24NodesBlock936)) (@treeBlock_merge 944 16 16 s24Check (@treeBlock_merge 944 8 8 s24Check s24NodesBlock944 s24NodesBlock952) (@treeBlock_merge 960 8 8 s24Check s24NodesBlock960 s24NodesBlock968))))))) (@treeBlock_merge 976 488 495 s24Check (@treeBlock_merge 976 240 248 s24Check (@treeBlock_merge 976 120 120 s24Check (@treeBlock_merge 976 56 64 s24Check (@treeBlock_merge 976 24 32 s24Check (@treeBlock_merge 976 8 16 s24Check s24NodesBlock976 (@treeBlock_merge 984 8 8 s24Check s24NodesBlock984 s24NodesBlock992)) (@treeBlock_merge 1000 16 16 s24Check (@treeBlock_merge 1000 8 8 s24Check s24NodesBlock1000 s24NodesBlock1008) (@treeBlock_merge 1016 8 8 s24Check s24NodesBlock1016 s24NodesBlock1024))) (@treeBlock_merge 1032 32 32 s24Check (@treeBlock_merge 1032 16 16 s24Check (@treeBlock_merge 1032 8 8 s24Check s24NodesBlock1032 s24NodesBlock1040) (@treeBlock_merge 1048 8 8 s24Check s24NodesBlock1048 s24NodesBlock1056)) (@treeBlock_merge 1064 16 16 s24Check (@treeBlock_merge 1064 8 8 s24Check s24NodesBlock1064 s24NodesBlock1072) (@treeBlock_merge 1080 8 8 s24Check s24NodesBlock1080 s24NodesBlock1088)))) (@treeBlock_merge 1096 56 64 s24Check (@treeBlock_merge 1096 24 32 s24Check (@treeBlock_merge 1096 8 16 s24Check s24NodesBlock1096 (@treeBlock_merge 1104 8 8 s24Check s24NodesBlock1104 s24NodesBlock1112)) (@treeBlock_merge 1120 16 16 s24Check (@treeBlock_merge 1120 8 8 s24Check s24NodesBlock1120 s24NodesBlock1128) (@treeBlock_merge 1136 8 8 s24Check s24NodesBlock1136 s24NodesBlock1144))) (@treeBlock_merge 1152 32 32 s24Check (@treeBlock_merge 1152 16 16 s24Check (@treeBlock_merge 1152 8 8 s24Check s24NodesBlock1152 s24NodesBlock1160) (@treeBlock_merge 1168 8 8 s24Check s24NodesBlock1168 s24NodesBlock1176)) (@treeBlock_merge 1184 16 16 s24Check (@treeBlock_merge 1184 8 8 s24Check s24NodesBlock1184 s24NodesBlock1192) (@treeBlock_merge 1200 8 8 s24Check s24NodesBlock1200 s24NodesBlock1208))))) (@treeBlock_merge 1216 120 128 s24Check (@treeBlock_merge 1216 56 64 s24Check (@treeBlock_merge 1216 24 32 s24Check (@treeBlock_merge 1216 8 16 s24Check s24NodesBlock1216 (@treeBlock_merge 1224 8 8 s24Check s24NodesBlock1224 s24NodesBlock1232)) (@treeBlock_merge 1240 16 16 s24Check (@treeBlock_merge 1240 8 8 s24Check s24NodesBlock1240 s24NodesBlock1248) (@treeBlock_merge 1256 8 8 s24Check s24NodesBlock1256 s24NodesBlock1264))) (@treeBlock_merge 1272 32 32 s24Check (@treeBlock_merge 1272 16 16 s24Check (@treeBlock_merge 1272 8 8 s24Check s24NodesBlock1272 s24NodesBlock1280) (@treeBlock_merge 1288 8 8 s24Check s24NodesBlock1288 s24NodesBlock1296)) (@treeBlock_merge 1304 16 16 s24Check (@treeBlock_merge 1304 8 8 s24Check s24NodesBlock1304 s24NodesBlock1312) (@treeBlock_merge 1320 8 8 s24Check s24NodesBlock1320 s24NodesBlock1328)))) (@treeBlock_merge 1336 64 64 s24Check (@treeBlock_merge 1336 32 32 s24Check (@treeBlock_merge 1336 16 16 s24Check (@treeBlock_merge 1336 8 8 s24Check s24NodesBlock1336 s24NodesBlock1344) (@treeBlock_merge 1352 8 8 s24Check s24NodesBlock1352 s24NodesBlock1360)) (@treeBlock_merge 1368 16 16 s24Check (@treeBlock_merge 1368 8 8 s24Check s24NodesBlock1368 s24NodesBlock1376) (@treeBlock_merge 1384 8 8 s24Check s24NodesBlock1384 s24NodesBlock1392))) (@treeBlock_merge 1400 32 32 s24Check (@treeBlock_merge 1400 16 16 s24Check (@treeBlock_merge 1400 8 8 s24Check s24NodesBlock1400 s24NodesBlock1408) (@treeBlock_merge 1416 8 8 s24Check s24NodesBlock1416 s24NodesBlock1424)) (@treeBlock_merge 1432 16 16 s24Check (@treeBlock_merge 1432 8 8 s24Check s24NodesBlock1432 s24NodesBlock1440) (@treeBlock_merge 1448 8 8 s24Check s24NodesBlock1448 s24NodesBlock1456)))))) (@treeBlock_merge 1464 248 247 s24Check (@treeBlock_merge 1464 120 128 s24Check (@treeBlock_merge 1464 56 64 s24Check (@treeBlock_merge 1464 24 32 s24Check (@treeBlock_merge 1464 8 16 s24Check s24NodesBlock1464 (@treeBlock_merge 1472 8 8 s24Check s24NodesBlock1472 s24NodesBlock1480)) (@treeBlock_merge 1488 16 16 s24Check (@treeBlock_merge 1488 8 8 s24Check s24NodesBlock1488 s24NodesBlock1496) (@treeBlock_merge 1504 8 8 s24Check s24NodesBlock1504 s24NodesBlock1512))) (@treeBlock_merge 1520 32 32 s24Check (@treeBlock_merge 1520 16 16 s24Check (@treeBlock_merge 1520 8 8 s24Check s24NodesBlock1520 s24NodesBlock1528) (@treeBlock_merge 1536 8 8 s24Check s24NodesBlock1536 s24NodesBlock1544)) (@treeBlock_merge 1552 16 16 s24Check (@treeBlock_merge 1552 8 8 s24Check s24NodesBlock1552 s24NodesBlock1560) (@treeBlock_merge 1568 8 8 s24Check s24NodesBlock1568 s24NodesBlock1576)))) (@treeBlock_merge 1584 64 64 s24Check (@treeBlock_merge 1584 32 32 s24Check (@treeBlock_merge 1584 16 16 s24Check (@treeBlock_merge 1584 8 8 s24Check s24NodesBlock1584 s24NodesBlock1592) (@treeBlock_merge 1600 8 8 s24Check s24NodesBlock1600 s24NodesBlock1608)) (@treeBlock_merge 1616 16 16 s24Check (@treeBlock_merge 1616 8 8 s24Check s24NodesBlock1616 s24NodesBlock1624) (@treeBlock_merge 1632 8 8 s24Check s24NodesBlock1632 s24NodesBlock1640))) (@treeBlock_merge 1648 32 32 s24Check (@treeBlock_merge 1648 16 16 s24Check (@treeBlock_merge 1648 8 8 s24Check s24NodesBlock1648 s24NodesBlock1656) (@treeBlock_merge 1664 8 8 s24Check s24NodesBlock1664 s24NodesBlock1672)) (@treeBlock_merge 1680 16 16 s24Check (@treeBlock_merge 1680 8 8 s24Check s24NodesBlock1680 s24NodesBlock1688) (@treeBlock_merge 1696 8 8 s24Check s24NodesBlock1696 s24NodesBlock1704))))) (@treeBlock_merge 1712 120 127 s24Check (@treeBlock_merge 1712 56 64 s24Check (@treeBlock_merge 1712 24 32 s24Check (@treeBlock_merge 1712 8 16 s24Check s24NodesBlock1712 (@treeBlock_merge 1720 8 8 s24Check s24NodesBlock1720 s24NodesBlock1728)) (@treeBlock_merge 1736 16 16 s24Check (@treeBlock_merge 1736 8 8 s24Check s24NodesBlock1736 s24NodesBlock1744) (@treeBlock_merge 1752 8 8 s24Check s24NodesBlock1752 s24NodesBlock1760))) (@treeBlock_merge 1768 32 32 s24Check (@treeBlock_merge 1768 16 16 s24Check (@treeBlock_merge 1768 8 8 s24Check s24NodesBlock1768 s24NodesBlock1776) (@treeBlock_merge 1784 8 8 s24Check s24NodesBlock1784 s24NodesBlock1792)) (@treeBlock_merge 1800 16 16 s24Check (@treeBlock_merge 1800 8 8 s24Check s24NodesBlock1800 s24NodesBlock1808) (@treeBlock_merge 1816 8 8 s24Check s24NodesBlock1816 s24NodesBlock1824)))) (@treeBlock_merge 1832 64 63 s24Check (@treeBlock_merge 1832 32 32 s24Check (@treeBlock_merge 1832 16 16 s24Check (@treeBlock_merge 1832 8 8 s24Check s24NodesBlock1832 s24NodesBlock1840) (@treeBlock_merge 1848 8 8 s24Check s24NodesBlock1848 s24NodesBlock1856)) (@treeBlock_merge 1864 16 16 s24Check (@treeBlock_merge 1864 8 8 s24Check s24NodesBlock1864 s24NodesBlock1872) (@treeBlock_merge 1880 8 8 s24Check s24NodesBlock1880 s24NodesBlock1888))) (@treeBlock_merge 1896 32 31 s24Check (@treeBlock_merge 1896 16 16 s24Check (@treeBlock_merge 1896 8 8 s24Check s24NodesBlock1896 s24NodesBlock1904) (@treeBlock_merge 1912 8 8 s24Check s24NodesBlock1912 s24NodesBlock1920)) (@treeBlock_merge 1928 16 15 s24Check (@treeBlock_merge 1928 8 8 s24Check s24NodesBlock1928 s24NodesBlock1936) (@treeBlock_merge 1944 8 7 s24Check s24NodesBlock1944 s24NodesBlock1952))))))))

theorem s24Roots : dagCheckRoots s24Mask s24Goal none s24Cut []
    (dagRef 1959 s24States s24Moves s24Links 0) s24Words 7 = true := s24RootsCheck
theorem s24Known : Known s24Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s23Stock) s22Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Stock : Lower s24Mask s24Words s24Goal 8 := by
  apply lowerDag _ _ _ _ s24Autos _ _ _ s24Known _ s24Roots s24Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s24Words; decide +kernel
  · decide +kernel
  · simp only [s24Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s25Mask : Nat := 33522687
def s25Goal : Nat := 3572658
def s25Words : List Nat := [31, 992, 1015808, 1081377, 2162754, 4325508, 8651016, 17302032, 32505856]
def s25Fact : Nat × List Nat × Nat × Nat := (s25Mask, s25Words, 9, s25Goal)
def s25Cuts : List (Nat × List Nat × Nat × Nat) := [s6Fact, s24Fact]
def s25Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s25Data := fun i => decodeNode 1 2 0x0 i
def s25States := dagTrace s25Mask s25Words 8 s25Data
def s25Moves := @dagMoves 25 []
theorem s25Autos : DagMovesOK s25Mask s25Goal 25 s25Moves :=
  @dagMovesOfCheck 25 s25Mask s25Goal [] rfl
def s25Cut := dagKnownCloses s25Goal s25Cuts
def s25Tags := dagTraceTags s25Mask 99 (dagTagBases s25Words 0x7fffe00000000000000000000000000000007fc0000007fc0000007fc0000007fc0000000000000007fc0000007fc0000007fc00000000000000000001ff007fc0000ff8000000ff8000000007ffffff0000000000000000000000001ffffffffe0000000000000000000000003ffff 0x70381c0e070381c0e070381c09048241209048241209048240844221108844221108844221084422110884422110884422106030180c06030180c0603018008040201008040201008040230180c06030180c06030180c010080402010080402010080401c0e070381c0e070381c0e07 99) 8 s25Data
def s25Check := dagCheckNode s25Mask s25Goal none s25Cut 0 s25States s25Moves s25Links (0x30150b8542c150985420150305406150105400150c0502e140b0502614080500c140185004140005030120b8482c120984820120304806120104800120c0442e110b0442611080440c1101844041100044300f0b83c2c0f0983c200f0303c060f0103c000f0c0242e090b0242609080240c090182404090002430080b8202c080982020080302006080102000080c01c2e070b01c26070801c0c070181c04070001c30050b8142c050981420050301406050101400050c0102e040b0102604080100c040181004040001030010b8042c01098042001030040601010040001,99) s25Tags
def s25Root (token : Nat) : Bool :=
  let state := rootState s25Words 8 token
  !dagAllowedRoot [] state.2.1 || dagLocal s25Mask s25Goal none s25Cut state ||
    dagRef 0 s25States s25Moves s25Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25RootsCheckBlock0 : treeBlock 0 32 s25Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25RootsCheckBlock32 : treeBlock 32 32 s25Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25RootsCheckBlock64 : treeBlock 64 32 s25Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25RootsCheckBlock96 : treeBlock 96 32 s25Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25RootsCheckBlock128 : treeBlock 128 32 s25Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25RootsCheckBlock160 : treeBlock 160 32 s25Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25RootsCheckBlock192 : treeBlock 192 32 s25Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25RootsCheckBlock224 : treeBlock 224 32 s25Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25RootsCheckBlock256 : treeBlock 256 32 s25Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25RootsCheckBlock288 : treeBlock 288 32 s25Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25RootsCheckBlock320 : treeBlock 320 32 s25Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25RootsCheckBlock352 : treeBlock 352 32 s25Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25RootsCheckBlock384 : treeBlock 384 32 s25Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25RootsCheckBlock416 : treeBlock 416 32 s25Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25RootsCheckBlock448 : treeBlock 448 32 s25Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25RootsCheckBlock480 : treeBlock 480 32 s25Root = true := by decide +kernel
theorem s25RootsCheck : treeBlock 0 512 s25Root = true := (@treeBlock_merge 0 256 256 s25Root (@treeBlock_merge 0 128 128 s25Root (@treeBlock_merge 0 64 64 s25Root (@treeBlock_merge 0 32 32 s25Root s25RootsCheckBlock0 s25RootsCheckBlock32) (@treeBlock_merge 64 32 32 s25Root s25RootsCheckBlock64 s25RootsCheckBlock96)) (@treeBlock_merge 128 64 64 s25Root (@treeBlock_merge 128 32 32 s25Root s25RootsCheckBlock128 s25RootsCheckBlock160) (@treeBlock_merge 192 32 32 s25Root s25RootsCheckBlock192 s25RootsCheckBlock224))) (@treeBlock_merge 256 128 128 s25Root (@treeBlock_merge 256 64 64 s25Root (@treeBlock_merge 256 32 32 s25Root s25RootsCheckBlock256 s25RootsCheckBlock288) (@treeBlock_merge 320 32 32 s25Root s25RootsCheckBlock320 s25RootsCheckBlock352)) (@treeBlock_merge 384 64 64 s25Root (@treeBlock_merge 384 32 32 s25Root s25RootsCheckBlock384 s25RootsCheckBlock416) (@treeBlock_merge 448 32 32 s25Root s25RootsCheckBlock448 s25RootsCheckBlock480))))

theorem s25Nodes : treeBlock 0 0 s25Check = true := rfl

theorem s25Roots : dagCheckRoots s25Mask s25Goal none s25Cut []
    (dagRef 0 s25States s25Moves s25Links 0) s25Words 8 = true := s25RootsCheck
theorem s25Known : Known s25Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s24Stock) s6Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Stock : Lower s25Mask s25Words s25Goal 9 := by
  apply lowerDag _ _ _ _ s25Autos _ _ _ s25Known _ s25Roots s25Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s25Words; decide +kernel
  · decide +kernel
  · simp only [s25Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s26Mask : Nat := 33554431
def s26Goal : Nat := 3585970
def s26Words : List Nat := [31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 8659208, 17318416, 32505856]
def s26Fact : Nat × List Nat × Nat × Nat := (s26Mask, s26Words, 10, s26Goal)
def s26Cuts : List (Nat × List Nat × Nat × Nat) := [s19Fact, s25Fact]
def s26Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s26Data := fun i => decodeNode 1 2 0x0 i
def s26States := dagTrace s26Mask s26Words 9 s26Data
def s26Moves := @dagMoves 25 []
theorem s26Autos : DagMovesOK s26Mask s26Goal 25 s26Moves :=
  @dagMovesOfCheck 25 s26Mask s26Goal [] rfl
def s26Cut := dagKnownCloses s26Goal s26Cuts
def s26Tags := dagTraceTags s26Mask 154 (dagTagBases s26Words 0xfffffc0000000000000000000000000000000000000000000000000000003ff800000003ff800000003ff800001ffc00000001ffc0000000000000000001ffc00000ffe00000000ffe00000000ffe000000000000000000000000000000001ffc007ff000003ff800001ffc00000001ffc00000000003fffffffe000000000000000000000000000000000000007fffffffc00000000000000000000000000000000000000fffffffffff000000000000000000000000000000000000003fffff 0xe01c0380700e01c0380700e01c0380700e01c02504a0941282504a0941282504a0941282504a0408811022044088110220440881102204408810811022044088110220440881102204408811020b01602c0580b01602c0580b01602c0580b016000801002004008010020040080100200400801180300600c0180300600c0180300600c0180300180300600c0180300600c0180300600c0180300100200400801002004008010020040080100200380700e01c0380700e01c0380700e01c03807 154) 9 s26Data
def s26Check := dagCheckNode s26Mask s26Goal none s26Cut 0 s26States s26Moves s26Links (0xc0542e150b0542615080541c15058540c150185404150005430140b8502c140985020140705016140305006140105000140c0482e120b0482612080481c12058480c120184804120004830110b8442c110984420110704416110304406110104400110c03c2e0f0b03c260f0803c1c0f0583c0c0f0183c040f0003c300d0b8342c0d09834200d07034160d03034060d01034000d0c0302e0c0b030260c080301c0c058300c0c01830040c00030300a0b8282c0a09828200a07028160a03028060a01028000a0c0242e090b0242609080241c09058240c090182404090002430080b8202c080982020080702016080302006080102000080c01c2e070b01c26070801c1c070581c0c070181c04070001c30050b8142c050981420050701416050301406050101400050c0102e040b0102604080101c04058100c040181004040001030010b8042c01098042001070041601030040601010040001,154) s26Tags
def s26Root (token : Nat) : Bool :=
  let state := rootState s26Words 9 token
  !dagAllowedRoot [] state.2.1 || dagLocal s26Mask s26Goal none s26Cut state ||
    dagRef 0 s26States s26Moves s26Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock0 : treeBlock 0 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock32 : treeBlock 32 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock64 : treeBlock 64 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock96 : treeBlock 96 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock128 : treeBlock 128 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock160 : treeBlock 160 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock192 : treeBlock 192 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock224 : treeBlock 224 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock256 : treeBlock 256 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock288 : treeBlock 288 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock320 : treeBlock 320 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock352 : treeBlock 352 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock384 : treeBlock 384 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock416 : treeBlock 416 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock448 : treeBlock 448 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock480 : treeBlock 480 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock512 : treeBlock 512 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock544 : treeBlock 544 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock576 : treeBlock 576 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock608 : treeBlock 608 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock640 : treeBlock 640 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock672 : treeBlock 672 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock704 : treeBlock 704 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock736 : treeBlock 736 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock768 : treeBlock 768 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock800 : treeBlock 800 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock832 : treeBlock 832 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock864 : treeBlock 864 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock896 : treeBlock 896 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock928 : treeBlock 928 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock960 : treeBlock 960 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock992 : treeBlock 992 32 s26Root = true := by decide +kernel
theorem s26RootsCheck : treeBlock 0 1024 s26Root = true := (@treeBlock_merge 0 512 512 s26Root (@treeBlock_merge 0 256 256 s26Root (@treeBlock_merge 0 128 128 s26Root (@treeBlock_merge 0 64 64 s26Root (@treeBlock_merge 0 32 32 s26Root s26RootsCheckBlock0 s26RootsCheckBlock32) (@treeBlock_merge 64 32 32 s26Root s26RootsCheckBlock64 s26RootsCheckBlock96)) (@treeBlock_merge 128 64 64 s26Root (@treeBlock_merge 128 32 32 s26Root s26RootsCheckBlock128 s26RootsCheckBlock160) (@treeBlock_merge 192 32 32 s26Root s26RootsCheckBlock192 s26RootsCheckBlock224))) (@treeBlock_merge 256 128 128 s26Root (@treeBlock_merge 256 64 64 s26Root (@treeBlock_merge 256 32 32 s26Root s26RootsCheckBlock256 s26RootsCheckBlock288) (@treeBlock_merge 320 32 32 s26Root s26RootsCheckBlock320 s26RootsCheckBlock352)) (@treeBlock_merge 384 64 64 s26Root (@treeBlock_merge 384 32 32 s26Root s26RootsCheckBlock384 s26RootsCheckBlock416) (@treeBlock_merge 448 32 32 s26Root s26RootsCheckBlock448 s26RootsCheckBlock480)))) (@treeBlock_merge 512 256 256 s26Root (@treeBlock_merge 512 128 128 s26Root (@treeBlock_merge 512 64 64 s26Root (@treeBlock_merge 512 32 32 s26Root s26RootsCheckBlock512 s26RootsCheckBlock544) (@treeBlock_merge 576 32 32 s26Root s26RootsCheckBlock576 s26RootsCheckBlock608)) (@treeBlock_merge 640 64 64 s26Root (@treeBlock_merge 640 32 32 s26Root s26RootsCheckBlock640 s26RootsCheckBlock672) (@treeBlock_merge 704 32 32 s26Root s26RootsCheckBlock704 s26RootsCheckBlock736))) (@treeBlock_merge 768 128 128 s26Root (@treeBlock_merge 768 64 64 s26Root (@treeBlock_merge 768 32 32 s26Root s26RootsCheckBlock768 s26RootsCheckBlock800) (@treeBlock_merge 832 32 32 s26Root s26RootsCheckBlock832 s26RootsCheckBlock864)) (@treeBlock_merge 896 64 64 s26Root (@treeBlock_merge 896 32 32 s26Root s26RootsCheckBlock896 s26RootsCheckBlock928) (@treeBlock_merge 960 32 32 s26Root s26RootsCheckBlock960 s26RootsCheckBlock992)))))

theorem s26Nodes : treeBlock 0 0 s26Check = true := rfl

theorem s26Roots : dagCheckRoots s26Mask s26Goal none s26Cut []
    (dagRef 0 s26States s26Moves s26Links 0) s26Words 9 = true := s26RootsCheck
theorem s26Known : Known s26Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s25Stock) s19Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Stock : Lower s26Mask s26Words s26Goal 10 := by
  apply lowerDag _ _ _ _ s26Autos _ _ _ s26Known _ s26Roots s26Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s26Words; decide +kernel
  · decide +kernel
  · simp only [s26Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


end PEqualNP.Outside.L_meta_61029

open PEqualNP.Outside.L_meta_61029 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_61029 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 9 ∧ PEqualNP.Represents.Represents (fun u v : Fin 5 => (3585970 : ℕ).testBit (5 * u.val + v.val)) C) := by
  let raw : List (BitVec (5 * 5)) := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]
  let target : BitVec (5 * 5) := 3585970
  have root := promiseLowerStock (raw := raw.map BitVec.toNat) (by decide +kernel) s26Stock
  refine promiseLower raw target _ ?_ ?_ root (by decide +kernel)
  · decide +kernel
  · decide +kernel
