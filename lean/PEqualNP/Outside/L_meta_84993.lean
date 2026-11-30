import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_84993_aux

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


def hcsBitsNat : {k : Nat} → (Fin k → Bool) → Nat
  | 0, _ => 0
  | k + 1, x => (if x 0 then 1 else 0) + 2 * hcsBitsNat (fun i : Fin k => x i.succ)

theorem hcsBitsNat_lt : ∀ {k : Nat} (x : Fin k → Bool), hcsBitsNat x < 2 ^ k
  | 0, _ => by simp [hcsBitsNat]
  | k + 1, x => by
    have ih := hcsBitsNat_lt (fun i : Fin k => x i.succ)
    simp only [hcsBitsNat, Nat.pow_succ]
    cases x 0
    · simp; omega
    · simp; omega

theorem hcsBitsNat_testBit : ∀ {k : Nat} (x : Fin k → Bool) (i : Fin k),
    (hcsBitsNat x).testBit i.val = x i
  | 0, _, i => Fin.elim0 i
  | k + 1, x, i => by
    refine Fin.cases ?_ ?_ i
    · simp only [hcsBitsNat, Fin.val_zero]
      cases x 0
      · simp [Nat.testBit_zero]
      · have hmod : (1 + 2 * hcsBitsNat (fun m : Fin k => x m.succ)) % 2 = 1 := by omega
        simp [Nat.testBit_zero, hmod]
    · intro j
      have ih := hcsBitsNat_testBit (fun m : Fin k => x m.succ) j
      have hdiv : ((if x 0 then 1 else 0) + 2 * hcsBitsNat (fun m : Fin k => x m.succ)) / 2 =
          hcsBitsNat (fun m : Fin k => x m.succ) := by
        cases x 0
        · simp
        · simp; omega
      simpa only [hcsBitsNat, Fin.val_succ, Nat.testBit_succ, hdiv] using ih

theorem hcsWitnessEval {n : Nat} (raw : List (BitVec (2 ^ n))) (goal : BitVec (2 ^ n))
    (C : PEqualNP.CircuitLowerBounds.Circuit) (f : (Fin n → Bool) → Bool)
    (hfan : PEqualNP.MetaComplexity.FanInTwo C)
    (hRaw : hcsCheckPow (fun r => (raw.map fun v => v.getLsbD r) == List.ofFn fun j : Fin n => r.testBit j.val) n 0 = true)
    (hGoal : hcsCheckPow (fun r => goal.getLsbD r == f (fun j : Fin n => r.testBit j.val)) n 0 = true)
    (hEval : (C.gates.foldl hcsStep raw).getD C.output 0 = goal) :
    ∀ x : Fin n → Bool, C.eval (List.ofFn x) = f x := by
  intro x
  let r := hcsBitsNat x
  have hr : r < 2 ^ n := hcsBitsNat_lt x
  have hx : x = fun j : Fin n => r.testBit j.val := by
    funext j
    exact (hcsBitsNat_testBit x j).symm
  rw [hx]
  have hbank : raw.map (fun v => v.getLsbD r) = List.ofFn fun j : Fin n => r.testBit j.val :=
    beq_iff_eq.mp (hcsCheckPow_spec hRaw (Nat.zero_le r) (Nat.zero_add _ ▸ hr))
  have hfg : goal.getLsbD r = f (fun j : Fin n => r.testBit j.val) :=
    beq_iff_eq.mp (hcsCheckPow_spec hGoal (Nat.zero_le r) (Nat.zero_add _ ▸ hr))
  have hbits := hcsFoldBits raw ⟨r, hr⟩ C.gates hfan
  change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
    (List.ofFn fun j : Fin n => r.testBit j.val)).getD C.output false =
      f (fun j : Fin n => r.testBit j.val)
  rw [← hbank, ← hbits, ← hcsGetDBit, hEval, hfg]

def sBase : List Nat := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
def sGoal : Nat := 0xeae8e8c8eac0c000
def emptyMoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := []
def emptyMoves := dagMoves emptyMoveCert
theorem emptyAutos (m g : Nat) : DagMovesOK m g 64 emptyMoves := dagMovesOfCheck rfl
def gMove0 : List (List (Nat × Nat) × List (Nat × Nat)) := [([(0xff0000ffff0000ff, 0), (0xff000000ff00, 8)], [(0xff000000ff0000, 8)])]
def gSel0 (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 2, 4, 3, 5] 0 i.val)
def gInv0 (i : Fin 64) : Fin 64 := Fin.ofNat 64 (permuteAxes [0, 1, 2, 4, 3, 5] 0 i.val)
def s0Mask : Nat := 0x2020202020202020
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [3, 4, 5]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0StockWords, 4, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Witnesses := unpackWitnesses s0StockWords [14869, 277005, 547341]
def s0Sample : (Nat × Nat) := (0x28f41a350a8b44a1d128f42a3d068f40a35028b40a1d128d42a35128b41a2d0a8741a1d, 16)
def s0Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x9 0x7 2 1 3 1 1 3
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 1 4 0xe i
def s0Tags := dagTraceTags s0Mask 16 (dagTagBases s0StockWords 0xefbcdf73becf 0x182824124205 16) 3 s0Data
def s0States := dagTrace s0Mask s0StockWords 3 s0Data
def s0Check := dagCheckNode s0Mask s0Goal none (dagKnownCloses s0Goal s0Cuts) 1 s0States emptyMoves s0Links s0Sample s0Tags
def s0RootAt (token : Nat) : Bool := let s := rootState s0StockWords 3 token; !dagAllowedRoot s0Witnesses s.2.1 || dagLocal s0Mask s0Goal none (dagKnownCloses s0Goal s0Cuts) s || dagRef 1 s0States emptyMoves s0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RootBlock0 : treeBlock 0 8 s0RootAt = true := by decide +kernel
theorem s0Roots : dagCheckRoots s0Mask s0Goal none (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 1 s0States emptyMoves s0Links 0) s0StockWords 3 = true := s0RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0B0 : treeBlock 0 1 s0Check = true := by decide +kernel
theorem s0Blocks : treeBlock 0 1 s0Check = true := s0B0
theorem s0Known : Known s0Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Stock : Lower s0Mask s0StockWords s0Goal 4 := by
  apply lowerDag _ _ _ _ (emptyAutos s0Mask s0Goal) _ _ _ s0Known _ s0Roots s0Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s0StockWords; decide +kernel
  · decide +kernel
  · simp only [s0Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s1Mask : Nat := 0x2222222200000000
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [2, 3, 4]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 4, s1Goal)
def s1Cuts : List (Nat × List Nat × Nat × Nat) := []
def s1Witnesses := unpackWitnesses s1StockWords [23081, 285221, 551461]
def s1Sample : (Nat × Nat) := (0x108f44a39148d4622d188f4523d128f44239108d4422d188e45239188d44a35148b44a2d, 16)
def s1Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x9 0x7 2 1 3 1 1 3
def s1Data : (Nat → Nat × Nat) := fun i => decodeNode 1 4 0xe i
def s1Tags := dagTraceTags s1Mask 16 (dagTagBases s1StockWords 0xefbcdf73becf 0x182824124205 16) 3 s1Data
def s1States := dagTrace s1Mask s1StockWords 3 s1Data
def s1Check := dagCheckNode s1Mask s1Goal none (dagKnownCloses s1Goal s1Cuts) 1 s1States emptyMoves s1Links s1Sample s1Tags
def s1RootAt (token : Nat) : Bool := let s := rootState s1StockWords 3 token; !dagAllowedRoot s1Witnesses s.2.1 || dagLocal s1Mask s1Goal none (dagKnownCloses s1Goal s1Cuts) s || dagRef 1 s1States emptyMoves s1Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1RootBlock0 : treeBlock 0 8 s1RootAt = true := by decide +kernel
theorem s1Roots : dagCheckRoots s1Mask s1Goal none (dagKnownCloses s1Goal s1Cuts) s1Witnesses (dagRef 1 s1States emptyMoves s1Links 0) s1StockWords 3 = true := s1RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1B0 : treeBlock 0 1 s1Check = true := by decide +kernel
theorem s1Blocks : treeBlock 0 1 s1Check = true := s1B0
theorem s1Known : Known s1Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 4 := by
  apply lowerDag _ _ _ _ (emptyAutos s1Mask s1Goal) _ _ _ s1Known _ s1Roots s1Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s1StockWords; decide +kernel
  · decide +kernel
  · simp only [s1Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s2Mask : Nat := 0x88888888
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [2, 3, 4]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 4, s2Goal)
def s2Cuts : List (Nat × List Nat × Nat × Nat) := []
def s2Witnesses := unpackWitnesses s2StockWords [7691, 269831, 536071]
def s2Sample : (Nat × Nat) := (0x187c0e1b0585c260f0987c161f0387c061b0185c060f0986c161b0985c0e170583c0e0f, 16)
def s2Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x9 0x7 2 1 3 1 1 3
def s2Data : (Nat → Nat × Nat) := fun i => decodeNode 1 4 0xe i
def s2Tags := dagTraceTags s2Mask 16 (dagTagBases s2StockWords 0xefbcdf73becf 0x182824124205 16) 3 s2Data
def s2States := dagTrace s2Mask s2StockWords 3 s2Data
def s2Check := dagCheckNode s2Mask s2Goal none (dagKnownCloses s2Goal s2Cuts) 1 s2States emptyMoves s2Links s2Sample s2Tags
def s2RootAt (token : Nat) : Bool := let s := rootState s2StockWords 3 token; !dagAllowedRoot s2Witnesses s.2.1 || dagLocal s2Mask s2Goal none (dagKnownCloses s2Goal s2Cuts) s || dagRef 1 s2States emptyMoves s2Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2RootBlock0 : treeBlock 0 8 s2RootAt = true := by decide +kernel
theorem s2Roots : dagCheckRoots s2Mask s2Goal none (dagKnownCloses s2Goal s2Cuts) s2Witnesses (dagRef 1 s2States emptyMoves s2Links 0) s2StockWords 3 = true := s2RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2B0 : treeBlock 0 1 s2Check = true := by decide +kernel
theorem s2Blocks : treeBlock 0 1 s2Check = true := s2B0
theorem s2Known : Known s2Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 4 := by
  apply lowerDag _ _ _ _ (emptyAutos s2Mask s2Goal) _ _ _ s2Known _ s2Roots s2Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s2StockWords; decide +kernel
  · decide +kernel
  · simp only [s2Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s3Mask : Nat := 0xa000a000a000a0
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [1, 4, 5]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 4, s3Goal)
def s3Cuts : List (Nat × List Nat × Nat × Nat) := []
def s3Witnesses := unpackWitnesses s3StockWords [11797, 273927, 544263]
def s3Sample : (Nat × Nat) := (0x28dc0e350a89c4a17128dc2a37038dc0a350289c0a17128d42a351289c0e270a85c0e17, 16)
def s3Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x9 0x7 2 1 3 1 1 3
def s3Data : (Nat → Nat × Nat) := fun i => decodeNode 1 4 0xe i
def s3Tags := dagTraceTags s3Mask 16 (dagTagBases s3StockWords 0xefbcdf73becf 0x182824124205 16) 3 s3Data
def s3States := dagTrace s3Mask s3StockWords 3 s3Data
def s3Check := dagCheckNode s3Mask s3Goal none (dagKnownCloses s3Goal s3Cuts) 1 s3States emptyMoves s3Links s3Sample s3Tags
def s3RootAt (token : Nat) : Bool := let s := rootState s3StockWords 3 token; !dagAllowedRoot s3Witnesses s.2.1 || dagLocal s3Mask s3Goal none (dagKnownCloses s3Goal s3Cuts) s || dagRef 1 s3States emptyMoves s3Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3RootBlock0 : treeBlock 0 8 s3RootAt = true := by decide +kernel
theorem s3Roots : dagCheckRoots s3Mask s3Goal none (dagKnownCloses s3Goal s3Cuts) s3Witnesses (dagRef 1 s3States emptyMoves s3Links 0) s3StockWords 3 = true := s3RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3B0 : treeBlock 0 1 s3Check = true := by decide +kernel
theorem s3Blocks : treeBlock 0 1 s3Check = true := s3B0
theorem s3Known : Known s3Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 4 := by
  apply lowerDag _ _ _ _ (emptyAutos s3Mask s3Goal) _ _ _ s3Known _ s3Roots s3Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s3StockWords; decide +kernel
  · decide +kernel
  · simp only [s3Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s4Mask : Nat := 0xa0a00000a0a0
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [1, 3, 5]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4StockWords, 4, s4Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4StockWords s4Goal 4 := dagShiftLower (width := 64) gMove0 s3Stock (by decide +kernel)
def s5Mask : Nat := 0xa0a0a0a0
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [1, 3, 4]
def s5Fact : (Nat × List Nat × Nat × Nat) := (s5Mask, s5StockWords, 4, s5Goal)
def s5Cuts : List (Nat × List Nat × Nat × Nat) := []
def s5Witnesses := unpackWitnesses s5StockWords [7693, 269831, 536071]
def s5Sample : (Nat × Nat) := (0x287c0e1d0685c2a0f0a87c1a1f0387c0a1d0285c0a0f0a8741a1d0a85c0e170683c0e0f, 16)
def s5Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x9 0x7 2 1 3 1 1 3
def s5Data : (Nat → Nat × Nat) := fun i => decodeNode 1 4 0xe i
def s5Tags := dagTraceTags s5Mask 16 (dagTagBases s5StockWords 0xefbcdf73becf 0x182824124205 16) 3 s5Data
def s5States := dagTrace s5Mask s5StockWords 3 s5Data
def s5Check := dagCheckNode s5Mask s5Goal none (dagKnownCloses s5Goal s5Cuts) 1 s5States emptyMoves s5Links s5Sample s5Tags
def s5RootAt (token : Nat) : Bool := let s := rootState s5StockWords 3 token; !dagAllowedRoot s5Witnesses s.2.1 || dagLocal s5Mask s5Goal none (dagKnownCloses s5Goal s5Cuts) s || dagRef 1 s5States emptyMoves s5Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5RootBlock0 : treeBlock 0 8 s5RootAt = true := by decide +kernel
theorem s5Roots : dagCheckRoots s5Mask s5Goal none (dagKnownCloses s5Goal s5Cuts) s5Witnesses (dagRef 1 s5States emptyMoves s5Links 0) s5StockWords 3 = true := s5RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5B0 : treeBlock 0 1 s5Check = true := by decide +kernel
theorem s5Blocks : treeBlock 0 1 s5Check = true := s5B0
theorem s5Known : Known s5Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5StockWords s5Goal 4 := by
  apply lowerDag _ _ _ _ (emptyAutos s5Mask s5Goal) _ _ _ s5Known _ s5Roots s5Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s5StockWords; decide +kernel
  · decide +kernel
  · simp only [s5Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s6Mask : Nat := 0xaa000000aa0000
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [1, 2, 5]
def s6Fact : (Nat × List Nat × Nat × Nat) := (s6Mask, s6StockWords, 4, s6Goal)
def s6Cuts : List (Nat × List Nat × Nat × Nat) := []
def s6Witnesses := unpackWitnesses s6StockWords [11797, 273939, 550419]
def s6Sample : (Nat × Nat) := (0x88dc26350a8cc6217188dc2a37098dc2235088cc2217188d42a35188cc26330a85c2617, 16)
def s6Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x9 0x7 2 1 3 1 1 3
def s6Data : (Nat → Nat × Nat) := fun i => decodeNode 1 4 0xe i
def s6Tags := dagTraceTags s6Mask 16 (dagTagBases s6StockWords 0xefbcdf73becf 0x182824124205 16) 3 s6Data
def s6States := dagTrace s6Mask s6StockWords 3 s6Data
def s6Check := dagCheckNode s6Mask s6Goal none (dagKnownCloses s6Goal s6Cuts) 1 s6States emptyMoves s6Links s6Sample s6Tags
def s6RootAt (token : Nat) : Bool := let s := rootState s6StockWords 3 token; !dagAllowedRoot s6Witnesses s.2.1 || dagLocal s6Mask s6Goal none (dagKnownCloses s6Goal s6Cuts) s || dagRef 1 s6States emptyMoves s6Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6RootBlock0 : treeBlock 0 8 s6RootAt = true := by decide +kernel
theorem s6Roots : dagCheckRoots s6Mask s6Goal none (dagKnownCloses s6Goal s6Cuts) s6Witnesses (dagRef 1 s6States emptyMoves s6Links 0) s6StockWords 3 = true := s6RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6B0 : treeBlock 0 1 s6Check = true := by decide +kernel
theorem s6Blocks : treeBlock 0 1 s6Check = true := s6B0
theorem s6Known : Known s6Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6StockWords s6Goal 4 := by
  apply lowerDag _ _ _ _ (emptyAutos s6Mask s6Goal) _ _ _ s6Known _ s6Roots s6Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s6StockWords; decide +kernel
  · decide +kernel
  · simp only [s6Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s7Mask : Nat := 0xaa000000aa00
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [1, 2, 5]
def s7Fact : (Nat × List Nat × Nat × Nat) := (s7Mask, s7StockWords, 4, s7Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7StockWords s7Goal 4 := dagShiftLower (width := 64) gMove0 s6Stock (by decide +kernel)
def s8Mask : Nat := 0xff000000000000
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [0, 1, 2]
def s8Fact : (Nat × List Nat × Nat × Nat) := (s8Mask, s8StockWords, 4, s8Goal)
def s8Cuts : List (Nat × List Nat × Nat × Nat) := []
def s8Witnesses := unpackWitnesses s8StockWords [26162, 288305, 551473]
def s8Sample : (Nat × Nat) := (0x180dc6236190d468331a0dc6437188dc6036180d460331a0d864361a0d46235190cc6233, 16)
def s8Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x9 0x7 2 1 3 1 1 3
def s8Data : (Nat → Nat × Nat) := fun i => decodeNode 1 4 0xe i
def s8Tags := dagTraceTags s8Mask 16 (dagTagBases s8StockWords 0xefbcdf73becf 0x182824124205 16) 3 s8Data
def s8States := dagTrace s8Mask s8StockWords 3 s8Data
def s8Check := dagCheckNode s8Mask s8Goal none (dagKnownCloses s8Goal s8Cuts) 1 s8States emptyMoves s8Links s8Sample s8Tags
def s8RootAt (token : Nat) : Bool := let s := rootState s8StockWords 3 token; !dagAllowedRoot s8Witnesses s.2.1 || dagLocal s8Mask s8Goal none (dagKnownCloses s8Goal s8Cuts) s || dagRef 1 s8States emptyMoves s8Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8RootBlock0 : treeBlock 0 8 s8RootAt = true := by decide +kernel
theorem s8Roots : dagCheckRoots s8Mask s8Goal none (dagKnownCloses s8Goal s8Cuts) s8Witnesses (dagRef 1 s8States emptyMoves s8Links 0) s8StockWords 3 = true := s8RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8B0 : treeBlock 0 1 s8Check = true := by decide +kernel
theorem s8Blocks : treeBlock 0 1 s8Check = true := s8B0
theorem s8Known : Known s8Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8StockWords s8Goal 4 := by
  apply lowerDag _ _ _ _ (emptyAutos s8Mask s8Goal) _ _ _ s8Known _ s8Roots s8Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s8StockWords; decide +kernel
  · decide +kernel
  · simp only [s8Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s9Mask : Nat := 0xff0000000000
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [0, 1, 2]
def s9Fact : (Nat × List Nat × Nat × Nat) := (s9Mask, s9StockWords, 4, s9Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 4 := dagShiftLower (width := 64) gMove0 s8Stock (by decide +kernel)
def s10Mask : Nat := 0x2222222222222222
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [2, 3, 4, 5]
def s10Fact : (Nat × List Nat × Nat × Nat) := (s10Mask, s10StockWords, 5, s10Goal)
def s10Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact]
def s10Witnesses := unpackWitnesses s10StockWords [23081, 274961, 537097, 809485]
def s10Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s10Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s10States := dagTrace s10Mask s10StockWords 4 s10Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Roots : dagCheckRoots s10Mask s10Goal none (dagKnownCloses s10Goal s10Cuts) s10Witnesses (dagRef 0 s10States emptyMoves s10Links 0) s10StockWords 4 = true := by decide +kernel
theorem s10Blocks : treeBlock 0 0 (dagCheckNode s10Mask s10Goal none (dagKnownCloses s10Goal s10Cuts) 0 s10States emptyMoves s10Links (0, 0) (fun _ => [])) = true := rfl
theorem s10Known : Known s10Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s0Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s10Mask s10Goal) _ _ _ s10Known _ s10Roots s10Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s10StockWords; decide +kernel
  · decide +kernel
  · simp only [s10Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s11Mask : Nat := 0x8888888888888888
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [2, 3, 4, 5]
def s11Fact : (Nat × List Nat × Nat × Nat) := (s11Mask, s11StockWords, 5, s11Goal)
def s11Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact]
def s11Witnesses := unpackWitnesses s11StockWords [7691, 269831, 536071, 804355]
def s11Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s11Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s11States := dagTrace s11Mask s11StockWords 4 s11Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Roots : dagCheckRoots s11Mask s11Goal none (dagKnownCloses s11Goal s11Cuts) s11Witnesses (dagRef 0 s11States emptyMoves s11Links 0) s11StockWords 4 = true := by decide +kernel
theorem s11Blocks : treeBlock 0 0 (dagCheckNode s11Mask s11Goal none (dagKnownCloses s11Goal s11Cuts) 0 s11States emptyMoves s11Links (0, 0) (fun _ => [])) = true := rfl
theorem s11Known : Known s11Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s2Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s11Mask s11Goal) _ _ _ s11Known _ s11Roots s11Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s11StockWords; decide +kernel
  · decide +kernel
  · simp only [s11Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s12Mask : Nat := 0xa0a0a0a0a0a0a0a0
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [1, 3, 4, 5]
def s12Fact : (Nat × List Nat × Nat × Nat) := (s12Mask, s12StockWords, 7, s12Goal)
def s12Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s3Fact, s4Fact, s5Fact]
def s12Witnesses := unpackWitnesses s12StockWords [7693, 269831, 536071, 806407]
def s12Sample : (Nat × Nat) := (0x128fc2a3f068fc0e3f028f40a37068d40e35028bc2a2d038b42a270689c0a1f128740e1d1285c1a171283c2a0f128f42a3d068f44a370a8dc0e37028d44a2f068bc0e2f028b40a270a87c1a1f0387c0a1d0285c0a0f128d42a35128b41a2d1289c0e270a8741a1d0a85c0e170683c0e0f, 50)
def s12Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x9a1342684d09a1342684c198130258ca194128250491903202404718c3146284508a110618c21823042084107c6ddda1ad74ce8cce39571ce2cc0d001 0x2a31c54650a8ca1480e28010520509c0414994280284e038a00a1380e2592c3cc4034c51361c223354665280c74c81a9b0292e03a964b0eb100c31449870898d51b149f31e2806a680a48808a293643258818d8f99b130292c03a40044f4961d62016628730e0cb1a9b6292866a68ca4a80f0f0123326c624b0bb1b133292c63a540d870091463626c5449880899b1032a1e06c380a86c960c620166282a4b04b15886200e65618c7c298a0402b0603e0804c08040000f 11 4 12 6 1 5
def s12Data : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0xca20328580a1001c3f0e0a92c270e08629224d8792c1d8d873361e4b066201b0e0562914ca45936124b0463610c744036118d8362a0d88033360cca830360c0a8392c0988023140a4b0162b05880132b04c7c1314040ac101f0404c10080403c0 i
def s12Tags := dagTraceTags s12Mask 50 (dagTagBases s12StockWords 0xfff80fff03f03fc1f3f83ec3cf8e73e1ef4ccfd273c777b0cf 0x8002a91002a010140520204282208420840448448401108045 50) 6 s12Data
def s12States := dagTrace s12Mask s12StockWords 6 s12Data
def s12Check := dagCheckNode s12Mask s12Goal none (dagKnownCloses s12Goal s12Cuts) 43 s12States emptyMoves s12Links s12Sample s12Tags
def s12RootAt (token : Nat) : Bool := let s := rootState s12StockWords 6 token; !dagAllowedRoot s12Witnesses s.2.1 || dagLocal s12Mask s12Goal none (dagKnownCloses s12Goal s12Cuts) s || dagRef 43 s12States emptyMoves s12Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12RootBlock0 : treeBlock 0 16 s12RootAt = true := by decide +kernel
theorem s12Roots : dagCheckRoots s12Mask s12Goal none (dagKnownCloses s12Goal s12Cuts) s12Witnesses (dagRef 43 s12States emptyMoves s12Links 0) s12StockWords 6 = true := s12RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12B0 : treeBlock 0 32 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12B32 : treeBlock 32 11 s12Check = true := by decide +kernel
theorem s12Blocks : treeBlock 0 43 s12Check = true := (@treeBlock_merge 0 32 11 s12Check s12B0 s12B32)
theorem s12Known : Known s12Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s5Stock) s4Stock) s3Stock) s0Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12StockWords s12Goal 7 := by
  apply lowerDag _ _ _ _ (emptyAutos s12Mask s12Goal) _ _ _ s12Known _ s12Roots s12Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s12StockWords; decide +kernel
  · decide +kernel
  · simp only [s12Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s13Mask : Nat := 0xaa00aa00aa00aa
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [1, 2, 4, 5]
def s13Fact : (Nat × List Nat × Nat × Nat) := (s13Mask, s13StockWords, 5, s13Goal)
def s13Cuts : List (Nat × List Nat × Nat × Nat) := [s3Fact]
def s13Witnesses := unpackWitnesses s13StockWords [11797, 273939, 536071, 804355]
def s13Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s13Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s13States := dagTrace s13Mask s13StockWords 4 s13Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Roots : dagCheckRoots s13Mask s13Goal none (dagKnownCloses s13Goal s13Cuts) s13Witnesses (dagRef 0 s13States emptyMoves s13Links 0) s13StockWords 4 = true := by decide +kernel
theorem s13Blocks : treeBlock 0 0 (dagCheckNode s13Mask s13Goal none (dagKnownCloses s13Goal s13Cuts) 0 s13States emptyMoves s13Links (0, 0) (fun _ => [])) = true := rfl
theorem s13Known : Known s13Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s3Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13StockWords s13Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s13Mask s13Goal) _ _ _ s13Known _ s13Roots s13Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s13StockWords; decide +kernel
  · decide +kernel
  · simp only [s13Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s14Mask : Nat := 0xaa00aa00aa00aa00
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14StockWords : List Nat := projectDAGStock s14Mask sBase [1, 2, 4, 5]
def s14Fact : (Nat × List Nat × Nat × Nat) := (s14Mask, s14StockWords, 5, s14Goal)
def s14Cuts : List (Nat × List Nat × Nat × Nat) := [s7Fact]
def s14Witnesses := unpackWitnesses s14StockWords [7693, 269835, 537097, 808459]
def s14Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s14Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s14States := dagTrace s14Mask s14StockWords 4 s14Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Roots : dagCheckRoots s14Mask s14Goal none (dagKnownCloses s14Goal s14Cuts) s14Witnesses (dagRef 0 s14States emptyMoves s14Links 0) s14StockWords 4 = true := by decide +kernel
theorem s14Blocks : treeBlock 0 0 (dagCheckNode s14Mask s14Goal none (dagKnownCloses s14Goal s14Cuts) 0 s14States emptyMoves s14Links (0, 0) (fun _ => [])) = true := rfl
theorem s14Known : Known s14Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s7Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14StockWords s14Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s14Mask s14Goal) _ _ _ s14Known _ s14Roots s14Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s14StockWords; decide +kernel
  · decide +kernel
  · simp only [s14Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s15Mask : Nat := 0xaaaa0000aaaa0000
abbrev s15Goal : Nat := sGoal &&& s15Mask
abbrev s15StockWords : List Nat := projectDAGStock s15Mask sBase [1, 2, 3, 5]
def s15Fact : (Nat × List Nat × Nat × Nat) := (s15Mask, s15StockWords, 5, s15Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : Lower s15Mask s15StockWords s15Goal 5 := dagShiftLower (width := 64) gMove0 s14Stock (by decide +kernel)
def s16Mask : Nat := 0xaaaaaaaa
abbrev s16Goal : Nat := sGoal &&& s16Mask
abbrev s16StockWords : List Nat := projectDAGStock s16Mask sBase [1, 2, 3, 4]
def s16Fact : (Nat × List Nat × Nat × Nat) := (s16Mask, s16StockWords, 5, s16Goal)
def s16Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact]
def s16Witnesses := unpackWitnesses s16StockWords [7693, 269835, 531975, 798215]
def s16Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s16Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s16States := dagTrace s16Mask s16StockWords 4 s16Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Roots : dagCheckRoots s16Mask s16Goal none (dagKnownCloses s16Goal s16Cuts) s16Witnesses (dagRef 0 s16States emptyMoves s16Links 0) s16StockWords 4 = true := by decide +kernel
theorem s16Blocks : treeBlock 0 0 (dagCheckNode s16Mask s16Goal none (dagKnownCloses s16Goal s16Cuts) 0 s16States emptyMoves s16Links (0, 0) (fun _ => [])) = true := rfl
theorem s16Known : Known s16Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s2Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Stock : Lower s16Mask s16StockWords s16Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s16Mask s16Goal) _ _ _ s16Known _ s16Roots s16Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s16StockWords; decide +kernel
  · decide +kernel
  · simp only [s16Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s17Mask : Nat := 0xaaaaaaaa00000000
abbrev s17Goal : Nat := sGoal &&& s17Mask
abbrev s17StockWords : List Nat := projectDAGStock s17Mask sBase [1, 2, 3, 4]
def s17Fact : (Nat × List Nat × Nat × Nat) := (s17Mask, s17StockWords, 5, s17Goal)
def s17Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact]
def s17Witnesses := unpackWitnesses s17StockWords [17953, 285225, 547365, 813605]
def s17Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s17Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s17States := dagTrace s17Mask s17StockWords 4 s17Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Roots : dagCheckRoots s17Mask s17Goal none (dagKnownCloses s17Goal s17Cuts) s17Witnesses (dagRef 0 s17States emptyMoves s17Links 0) s17StockWords 4 = true := by decide +kernel
theorem s17Blocks : treeBlock 0 0 (dagCheckNode s17Mask s17Goal none (dagKnownCloses s17Goal s17Cuts) 0 s17States emptyMoves s17Links (0, 0) (fun _ => [])) = true := rfl
theorem s17Known : Known s17Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s1Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Stock : Lower s17Mask s17StockWords s17Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s17Mask s17Goal) _ _ _ s17Known _ s17Roots s17Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s17StockWords; decide +kernel
  · decide +kernel
  · simp only [s17Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s18Mask : Nat := 0x3030303030303030
abbrev s18Goal : Nat := sGoal &&& s18Mask
abbrev s18StockWords : List Nat := projectDAGStock s18Mask sBase [0, 3, 4, 5]
def s18Fact : (Nat × List Nat × Nat × Nat) := (s18Mask, s18StockWords, 5, s18Goal)
def s18Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact]
def s18Witnesses := unpackWitnesses s18StockWords [14876, 277013, 539149, 809485]
def s18Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s18Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s18States := dagTrace s18Mask s18StockWords 4 s18Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Roots : dagCheckRoots s18Mask s18Goal none (dagKnownCloses s18Goal s18Cuts) s18Witnesses (dagRef 0 s18States emptyMoves s18Links 0) s18StockWords 4 = true := by decide +kernel
theorem s18Blocks : treeBlock 0 0 (dagCheckNode s18Mask s18Goal none (dagKnownCloses s18Goal s18Cuts) 0 s18States emptyMoves s18Links (0, 0) (fun _ => [])) = true := rfl
theorem s18Known : Known s18Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s0Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Stock : Lower s18Mask s18StockWords s18Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s18Mask s18Goal) _ _ _ s18Known _ s18Roots s18Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s18StockWords; decide +kernel
  · decide +kernel
  · simp only [s18Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s19Mask : Nat := 0xcc00cc00cc00cc
abbrev s19Goal : Nat := sGoal &&& s19Mask
abbrev s19StockWords : List Nat := projectDAGStock s19Mask sBase [0, 2, 4, 5]
def s19Fact : (Nat × List Nat × Nat × Nat) := (s19Mask, s19StockWords, 4, s19Goal)
def s19Cuts : List (Nat × List Nat × Nat × Nat) := []
def s19Witnesses := unpackWitnesses s19StockWords [17954, 273426, 535558, 804355]
def s19Sample : (Nat × Nat) := (0x110dc2437030dc0637098d80e36010d80e33010cc64270989c04270909806260908c0c231905c0417110580616190dc2637038dc4436090d80c36110cc2433018cc44270309c0627190980e260109864230988c0e230108c24170305c0617190582616038580416190d86433098cc0e27110980c261108c06230985c0e17090580c16, 58)
def s19Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x9 0xf 2 1 4 1 1 3
def s19Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x1e i
def s19Tags := dagTraceTags s19Mask 58 (dagTagBases s19StockWords 0xffff0ffffe03fc3fe03ffe007fe0ffe7cffc7e1fe73fc7cf38fc7f073c 0x8040a924902328121aa324264ce0a2501024244885147490582531631c 58) 3 s19Data
def s19States := dagTrace s19Mask s19StockWords 3 s19Data
def s19Check := dagCheckNode s19Mask s19Goal none (dagKnownCloses s19Goal s19Cuts) 1 s19States emptyMoves s19Links s19Sample s19Tags
def s19RootAt (token : Nat) : Bool := let s := rootState s19StockWords 3 token; !dagAllowedRoot s19Witnesses s.2.1 || dagLocal s19Mask s19Goal none (dagKnownCloses s19Goal s19Cuts) s || dagRef 1 s19States emptyMoves s19Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19RootBlock0 : treeBlock 0 16 s19RootAt = true := by decide +kernel
theorem s19Roots : dagCheckRoots s19Mask s19Goal none (dagKnownCloses s19Goal s19Cuts) s19Witnesses (dagRef 1 s19States emptyMoves s19Links 0) s19StockWords 3 = true := s19RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19B0 : treeBlock 0 1 s19Check = true := by decide +kernel
theorem s19Blocks : treeBlock 0 1 s19Check = true := s19B0
theorem s19Known : Known s19Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Stock : Lower s19Mask s19StockWords s19Goal 4 := by
  apply lowerDag _ _ _ _ (emptyAutos s19Mask s19Goal) _ _ _ s19Known _ s19Roots s19Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s19StockWords; decide +kernel
  · decide +kernel
  · simp only [s19Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s20Mask : Nat := 0xcccc0000cccc
abbrev s20Goal : Nat := sGoal &&& s20Mask
abbrev s20StockWords : List Nat := projectDAGStock s20Mask sBase [0, 2, 3, 5]
def s20Fact : (Nat × List Nat × Nat × Nat) := (s20Mask, s20StockWords, 4, s20Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Stock : Lower s20Mask s20StockWords s20Goal 4 := dagShiftLower (width := 64) gMove0 s19Stock (by decide +kernel)
def s21Mask : Nat := 0x3333333300000000
abbrev s21Goal : Nat := sGoal &&& s21Mask
abbrev s21StockWords : List Nat := projectDAGStock s21Mask sBase [0, 2, 3, 4]
def s21Fact : (Nat × List Nat × Nat × Nat) := (s21Mask, s21StockWords, 5, s21Goal)
def s21Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact]
def s21Witnesses := unpackWitnesses s21StockWords [23084, 285225, 547365, 813605]
def s21Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s21Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s21States := dagTrace s21Mask s21StockWords 4 s21Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Roots : dagCheckRoots s21Mask s21Goal none (dagKnownCloses s21Goal s21Cuts) s21Witnesses (dagRef 0 s21States emptyMoves s21Links 0) s21StockWords 4 = true := by decide +kernel
theorem s21Blocks : treeBlock 0 0 (dagCheckNode s21Mask s21Goal none (dagKnownCloses s21Goal s21Cuts) 0 s21States emptyMoves s21Links (0, 0) (fun _ => [])) = true := rfl
theorem s21Known : Known s21Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s1Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Stock : Lower s21Mask s21StockWords s21Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s21Mask s21Goal) _ _ _ s21Known _ s21Roots s21Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s21StockWords; decide +kernel
  · decide +kernel
  · simp only [s21Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s22Mask : Nat := 0xcccccccc
abbrev s22Goal : Nat := sGoal &&& s22Mask
abbrev s22StockWords : List Nat := projectDAGStock s22Mask sBase [0, 2, 3, 4]
def s22Fact : (Nat × List Nat × Nat × Nat) := (s22Mask, s22StockWords, 5, s22Goal)
def s22Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact]
def s22Witnesses := unpackWitnesses s22StockWords [13850, 269322, 531462, 797702]
def s22Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s22Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s22States := dagTrace s22Mask s22StockWords 4 s22Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Roots : dagCheckRoots s22Mask s22Goal none (dagKnownCloses s22Goal s22Cuts) s22Witnesses (dagRef 0 s22States emptyMoves s22Links 0) s22StockWords 4 = true := by decide +kernel
theorem s22Blocks : treeBlock 0 0 (dagCheckNode s22Mask s22Goal none (dagKnownCloses s22Goal s22Cuts) 0 s22States emptyMoves s22Links (0, 0) (fun _ => [])) = true := rfl
theorem s22Known : Known s22Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s2Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Stock : Lower s22Mask s22StockWords s22Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s22Mask s22Goal) _ _ _ s22Known _ s22Roots s22Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s22StockWords; decide +kernel
  · decide +kernel
  · simp only [s22Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s23Mask : Nat := 0xf000f000f000f0
abbrev s23Goal : Nat := sGoal &&& s23Mask
abbrev s23StockWords : List Nat := projectDAGStock s23Mask sBase [0, 1, 4, 5]
def s23Fact : (Nat × List Nat × Nat × Nat) := (s23Mask, s23StockWords, 5, s23Goal)
def s23Cuts : List (Nat × List Nat × Nat × Nat) := [s3Fact]
def s23Witnesses := unpackWitnesses s23StockWords [27188, 273428, 535558, 805894]
def s23Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s23Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s23States := dagTrace s23Mask s23StockWords 4 s23Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Roots : dagCheckRoots s23Mask s23Goal none (dagKnownCloses s23Goal s23Cuts) s23Witnesses (dagRef 0 s23States emptyMoves s23Links 0) s23StockWords 4 = true := by decide +kernel
theorem s23Blocks : treeBlock 0 0 (dagCheckNode s23Mask s23Goal none (dagKnownCloses s23Goal s23Cuts) 0 s23States emptyMoves s23Links (0, 0) (fun _ => [])) = true := rfl
theorem s23Known : Known s23Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s3Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Stock : Lower s23Mask s23StockWords s23Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s23Mask s23Goal) _ _ _ s23Known _ s23Roots s23Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s23StockWords; decide +kernel
  · decide +kernel
  · simp only [s23Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s24Mask : Nat := 0xf0f0f0f0
abbrev s24Goal : Nat := sGoal &&& s24Mask
abbrev s24StockWords : List Nat := projectDAGStock s24Mask sBase [0, 1, 3, 4]
def s24Fact : (Nat × List Nat × Nat × Nat) := (s24Mask, s24StockWords, 5, s24Goal)
def s24Cuts : List (Nat × List Nat × Nat × Nat) := [s5Fact]
def s24Witnesses := unpackWitnesses s24StockWords [14876, 269324, 531462, 797702]
def s24Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s24Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s24States := dagTrace s24Mask s24StockWords 4 s24Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Roots : dagCheckRoots s24Mask s24Goal none (dagKnownCloses s24Goal s24Cuts) s24Witnesses (dagRef 0 s24States emptyMoves s24Links 0) s24StockWords 4 = true := by decide +kernel
theorem s24Blocks : treeBlock 0 0 (dagCheckNode s24Mask s24Goal none (dagKnownCloses s24Goal s24Cuts) 0 s24States emptyMoves s24Links (0, 0) (fun _ => [])) = true := rfl
theorem s24Known : Known s24Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s5Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Stock : Lower s24Mask s24StockWords s24Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s24Mask s24Goal) _ _ _ s24Known _ s24Roots s24Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s24StockWords; decide +kernel
  · decide +kernel
  · simp only [s24Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s25Mask : Nat := 0xff000000ff0000
abbrev s25Goal : Nat := sGoal &&& s25Mask
abbrev s25StockWords : List Nat := projectDAGStock s25Mask sBase [0, 1, 2, 5]
def s25Fact : (Nat × List Nat × Nat × Nat) := (s25Mask, s25StockWords, 5, s25Goal)
def s25Cuts : List (Nat × List Nat × Nat × Nat) := [s6Fact]
def s25Witnesses := unpackWitnesses s25StockWords [26162, 273428, 535570, 812563]
def s25Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s25Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s25States := dagTrace s25Mask s25StockWords 4 s25Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Roots : dagCheckRoots s25Mask s25Goal none (dagKnownCloses s25Goal s25Cuts) s25Witnesses (dagRef 0 s25States emptyMoves s25Links 0) s25StockWords 4 = true := by decide +kernel
theorem s25Blocks : treeBlock 0 0 (dagCheckNode s25Mask s25Goal none (dagKnownCloses s25Goal s25Cuts) 0 s25States emptyMoves s25Links (0, 0) (fun _ => [])) = true := rfl
theorem s25Known : Known s25Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s6Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Stock : Lower s25Mask s25StockWords s25Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s25Mask s25Goal) _ _ _ s25Known _ s25Roots s25Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s25StockWords; decide +kernel
  · decide +kernel
  · simp only [s25Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s26Mask : Nat := 0xff000000ff00
abbrev s26Goal : Nat := sGoal &&& s26Mask
abbrev s26StockWords : List Nat := projectDAGStock s26Mask sBase [0, 1, 2, 5]
def s26Fact : (Nat × List Nat × Nat × Nat) := (s26Mask, s26StockWords, 5, s26Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Stock : Lower s26Mask s26StockWords s26Goal 5 := dagShiftLower (width := 64) gMove0 s25Stock (by decide +kernel)
def s27Mask : Nat := 0xff00ff00000000
abbrev s27Goal : Nat := sGoal &&& s27Mask
abbrev s27StockWords : List Nat := projectDAGStock s27Mask sBase [0, 1, 2, 4]
def s27Fact : (Nat × List Nat × Nat × Nat) := (s27Mask, s27StockWords, 5, s27Goal)
def s27Cuts : List (Nat × List Nat × Nat × Nat) := [s8Fact]
def s27Witnesses := unpackWitnesses s27StockWords [17954, 280097, 543778, 813605]
def s27Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s27Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s27States := dagTrace s27Mask s27StockWords 4 s27Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Roots : dagCheckRoots s27Mask s27Goal none (dagKnownCloses s27Goal s27Cuts) s27Witnesses (dagRef 0 s27States emptyMoves s27Links 0) s27StockWords 4 = true := by decide +kernel
theorem s27Blocks : treeBlock 0 0 (dagCheckNode s27Mask s27Goal none (dagKnownCloses s27Goal s27Cuts) 0 s27States emptyMoves s27Links (0, 0) (fun _ => [])) = true := rfl
theorem s27Known : Known s27Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s8Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Stock : Lower s27Mask s27StockWords s27Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s27Mask s27Goal) _ _ _ s27Known _ s27Roots s27Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s27StockWords; decide +kernel
  · decide +kernel
  · simp only [s27Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s28Mask : Nat := 0xff00ff0000000000
abbrev s28Goal : Nat := sGoal &&& s28Mask
abbrev s28StockWords : List Nat := projectDAGStock s28Mask sBase [0, 1, 2, 4]
def s28Fact : (Nat × List Nat × Nat × Nat) := (s28Mask, s28StockWords, 5, s28Goal)
def s28Cuts : List (Nat × List Nat × Nat × Nat) := [s9Fact]
def s28Witnesses := unpackWitnesses s28StockWords [22058, 284201, 547369, 815657]
def s28Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s28Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s28States := dagTrace s28Mask s28StockWords 4 s28Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Roots : dagCheckRoots s28Mask s28Goal none (dagKnownCloses s28Goal s28Cuts) s28Witnesses (dagRef 0 s28States emptyMoves s28Links 0) s28StockWords 4 = true := by decide +kernel
theorem s28Blocks : treeBlock 0 0 (dagCheckNode s28Mask s28Goal none (dagKnownCloses s28Goal s28Cuts) 0 s28States emptyMoves s28Links (0, 0) (fun _ => [])) = true := rfl
theorem s28Known : Known s28Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s9Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Stock : Lower s28Mask s28StockWords s28Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s28Mask s28Goal) _ _ _ s28Known _ s28Roots s28Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s28StockWords; decide +kernel
  · decide +kernel
  · simp only [s28Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s29Mask : Nat := 0xffff00000000
abbrev s29Goal : Nat := sGoal &&& s29Mask
abbrev s29StockWords : List Nat := projectDAGStock s29Mask sBase [0, 1, 2, 3]
def s29Fact : (Nat × List Nat × Nat × Nat) := (s29Mask, s29StockWords, 5, s29Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Stock : Lower s29Mask s29StockWords s29Goal 5 := dagShiftLower (width := 64) gMove0 s27Stock (by decide +kernel)
def s30Mask : Nat := 0xffff000000000000
abbrev s30Goal : Nat := sGoal &&& s30Mask
abbrev s30StockWords : List Nat := projectDAGStock s30Mask sBase [0, 1, 2, 3]
def s30Fact : (Nat × List Nat × Nat × Nat) := (s30Mask, s30StockWords, 5, s30Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Stock : Lower s30Mask s30StockWords s30Goal 5 := dagShiftLower (width := 64) gMove0 s28Stock (by decide +kernel)
def s31Mask : Nat := 0x6060606060606060
abbrev s31Goal : Nat := sGoal &&& s31Mask
abbrev s31StockWords : List Nat := projectDAGStock s31Mask sBase [0, 1, 3, 4, 5]
def s31Fact : (Nat × List Nat × Nat × Nat) := (s31Mask, s31StockWords, 6, s31Goal)
def s31Cuts : List (Nat × List Nat × Nat × Nat) := []
def s31Witnesses := unpackWitnesses s31StockWords [531462, 797702, 1068038]
def s31Sample : (Nat × Nat) := (0xc3e028f44a360a8d81a35128b81a2e0a8b40a260a8781a1e128740a16028384a3d0a8f41a3d030d80a35030b80a2d128980c1e028742a16068384a350a8d44a2d068b40c260a8741a1d030580c0e, 35)
def s31Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xac0ac0ac0ac0ac0ac0ac0ac0ac0ac0ac0ac0a82a61a41a029e19c19829619419028e18c18828618418027e17c17c07c07c07c07c07c07c07c07a17817237207016e16836616036005e15c15635414e34c1463441440440440440440386114065003 0x1f98e3e01c7e650f8ca1e98e3c0107a650f00a1d9943a01076638e8071c80e3801072050e00a1b814360106e038d8071a8143401c6a020d004108043362467268c8c71880e2100860648c18d179942e0105a630b58a1619a2b01042010a8091519a29028500389c0613994260344a03890031218e230344405084021001b1f0323c05474098e00f1b01a3525a664b0c315976272cc4255880a195933272463e44c6c818a8f3141c0563409c600f8b01b140262403c2004880080f25819880298a04009060100807c080f0001d 12 5 12 6 1 6
def s31Data : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0x328ccca32328c00a2f31cb4072c028a80a2901c9c072601090042393460c71801c618d1432850041462848cd1201048cd0e02838070e328300d0c01c30c70a034280a0a008240d830320c0a830260c078301a0e4b4292c098ac262709884262008cac232708c7c231b08c542314080ac20270807c201b0804c200f08020292c0588013140402410080407c001e000740 i
def s31Tags := dagTraceTags s31Mask 35 (dagTagBases s31StockWords 0x7fc1fe1f0f87be3b1d8eef369b6dbb15b09a489d49ec 0x12090214011410091014410089200014809bfffd6fec 35) 5 s31Data
def s31States := dagTrace s31Mask s31StockWords 5 s31Data
def s31Check := dagCheckNode s31Mask s31Goal none (dagKnownCloses s31Goal s31Cuts) 64 s31States emptyMoves s31Links s31Sample s31Tags
def s31RootAt (token : Nat) : Bool := let s := rootState s31StockWords 5 token; !dagAllowedRoot s31Witnesses s.2.1 || dagLocal s31Mask s31Goal none (dagKnownCloses s31Goal s31Cuts) s || dagRef 64 s31States emptyMoves s31Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31RootBlock0 : treeBlock 0 32 s31RootAt = true := by decide +kernel
theorem s31Roots : dagCheckRoots s31Mask s31Goal none (dagKnownCloses s31Goal s31Cuts) s31Witnesses (dagRef 64 s31States emptyMoves s31Links 0) s31StockWords 5 = true := s31RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31B0 : treeBlock 0 32 s31Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31B32 : treeBlock 32 32 s31Check = true := by decide +kernel
theorem s31Blocks : treeBlock 0 64 s31Check = true := (@treeBlock_merge 0 32 32 s31Check s31B0 s31B32)
theorem s31Known : Known s31Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Stock : Lower s31Mask s31StockWords s31Goal 6 := by
  apply lowerDag _ _ _ _ (emptyAutos s31Mask s31Goal) _ _ _ s31Known _ s31Roots s31Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s31StockWords; decide +kernel
  · decide +kernel
  · simp only [s31Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s32Mask : Nat := 0x66006600660066
abbrev s32Goal : Nat := sGoal &&& s32Mask
abbrev s32StockWords : List Nat := projectDAGStock s32Mask sBase [0, 1, 2, 4, 5]
def s32Fact : (Nat × List Nat × Nat × Nat) := (s32Mask, s32StockWords, 5, s32Goal)
def s32Cuts : List (Nat × List Nat × Nat × Nat) := []
def s32Witnesses := unpackWitnesses s32StockWords [535570, 797702, 1068038]
def s32Sample : (Nat × Nat) := (0x188d84a360a8d80436190d40235108982426028984416088580a16110d82436030d84235088d40a35190984a260109864160a8580416190d86235128d42a35110980c26090580c16, 32)
def s32Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x34d34ba679c713343 0x4e2440184e24381843243b1833252b19200e1808101f081e001d 6 2 11 4 1 4
def s32Data : (Nat → Nat × Nat) := fun i => decodeNode 3 14 0xc499925631592a632807201040f803c00e8 i
def s32Tags := dagTraceTags s32Mask 32 (dagTagBases s32StockWords 0xff8ff8fcfc7fc7f3fffffffff3fe3f8f0c01c070 0xca4934e8a924a6d260925235194e2d8fe6b1d270 32) 4 s32Data
def s32States := dagTrace s32Mask s32StockWords 4 s32Data
def s32Check := dagCheckNode s32Mask s32Goal none (dagKnownCloses s32Goal s32Cuts) 10 s32States emptyMoves s32Links s32Sample s32Tags
def s32RootAt (token : Nat) : Bool := let s := rootState s32StockWords 4 token; !dagAllowedRoot s32Witnesses s.2.1 || dagLocal s32Mask s32Goal none (dagKnownCloses s32Goal s32Cuts) s || dagRef 10 s32States emptyMoves s32Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32RootBlock0 : treeBlock 0 32 s32RootAt = true := by decide +kernel
theorem s32Roots : dagCheckRoots s32Mask s32Goal none (dagKnownCloses s32Goal s32Cuts) s32Witnesses (dagRef 10 s32States emptyMoves s32Links 0) s32StockWords 4 = true := s32RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32B0 : treeBlock 0 10 s32Check = true := by decide +kernel
theorem s32Blocks : treeBlock 0 10 s32Check = true := s32B0
theorem s32Known : Known s32Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32Stock : Lower s32Mask s32StockWords s32Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s32Mask s32Goal) _ _ _ s32Known _ s32Roots s32Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s32StockWords; decide +kernel
  · decide +kernel
  · simp only [s32Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s33Mask : Nat := 0x666600006666
abbrev s33Goal : Nat := sGoal &&& s33Mask
abbrev s33StockWords : List Nat := projectDAGStock s33Mask sBase [0, 1, 2, 3, 5]
def s33Fact : (Nat × List Nat × Nat × Nat) := (s33Mask, s33StockWords, 5, s33Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33Stock : Lower s33Mask s33StockWords s33Goal 5 := dagShiftLower (width := 64) gMove0 s32Stock (by decide +kernel)
def s34Mask : Nat := 0x66666666
abbrev s34Goal : Nat := sGoal &&& s34Mask
abbrev s34StockWords : List Nat := projectDAGStock s34Mask sBase [0, 1, 2, 3, 4]
def s34Fact : (Nat × List Nat × Nat × Nat) := (s34Mask, s34StockWords, 6, s34Goal)
def s34Cuts : List (Nat × List Nat × Nat × Nat) := []
def s34Witnesses := unpackWitnesses s34StockWords [531466, 793606, 1059846]
def s34Sample : (Nat × Nat) := (0x2a1e06878041e0d074021d090641419028642216050580a1609038120e02838241e050780c1e08874121d0287434190a8641a190086434160a85804160d0381a0e01038341e0a8741a1d088641219090580c16050380c0e, 39)
def s34Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x330cc330cc330cc330c8711bcad2acab0ac2a1a466390a227cde16cdb06c1b0685a0681a0681915c9703e0960d803 0x88031080623624440308d891080c223244263060070b008200263c03460049018c1f01c3c63074070e3181b624300185cc60d192993193001c5cc50b004173182c03854c68a18c933182406444098800f0f01d1c038364b063100b3141401a1002448040892c0ec4018c50280884009060100807c080f0001d 10 4 12 6 1 5
def s34Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x624d19264c632631301c998c480724c6116248992bcc65e01cf318280e14c686632331818190c098603c301d180e0e4b04c40231410068802052581620098a0404420121008080f80078003a0 i
def s34Tags := dagTraceTags s34Mask 39 (dagTagBases s34StockWords 0x7ff1fff1fcff1fff1fe7f1ffe1ff3f83fe03f878f803f80f0 0x4a492669a852492a9aa582492c9314d94e22d87e4d63ba4f0 39) 5 s34Data
def s34States := dagTrace s34Mask s34StockWords 5 s34Data
def s34Check := dagCheckNode s34Mask s34Goal none (dagKnownCloses s34Goal s34Cuts) 36 s34States emptyMoves s34Links s34Sample s34Tags
def s34RootAt (token : Nat) : Bool := let s := rootState s34StockWords 5 token; !dagAllowedRoot s34Witnesses s.2.1 || dagLocal s34Mask s34Goal none (dagKnownCloses s34Goal s34Cuts) s || dagRef 36 s34States emptyMoves s34Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34RootBlock0 : treeBlock 0 32 s34RootAt = true := by decide +kernel
theorem s34Roots : dagCheckRoots s34Mask s34Goal none (dagKnownCloses s34Goal s34Cuts) s34Witnesses (dagRef 36 s34States emptyMoves s34Links 0) s34StockWords 5 = true := s34RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34B0 : treeBlock 0 32 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34B32 : treeBlock 32 4 s34Check = true := by decide +kernel
theorem s34Blocks : treeBlock 0 36 s34Check = true := (@treeBlock_merge 0 32 4 s34Check s34B0 s34B32)
theorem s34Known : Known s34Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Stock : Lower s34Mask s34StockWords s34Goal 6 := by
  apply lowerDag _ _ _ _ (emptyAutos s34Mask s34Goal) _ _ _ s34Known _ s34Roots s34Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s34StockWords; decide +kernel
  · decide +kernel
  · simp only [s34Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s35Mask : Nat := 0x6666666600000000
abbrev s35Goal : Nat := sGoal &&& s35Mask
abbrev s35StockWords : List Nat := projectDAGStock s35Mask sBase [0, 1, 2, 3, 4]
def s35Fact : (Nat × List Nat × Nat × Nat) := (s35Mask, s35StockWords, 6, s35Goal)
def s35Cuts : List (Nat × List Nat × Nat × Nat) := []
def s35Witnesses := unpackWitnesses s35StockWords [543778, 809509, 1075749]
def s35Sample : (Nat × Nat) := (0x110f8743d108f46439150e44a39188d85436128d86435148d4642e148b84a2e188b4542d1d0984226190f8543e188f4523d128f47439108e47436110d842351d0b8442e108b46426150984a261d0f86239148e46436188d44a35150b8522d128b44426, 44)
def s35Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x6b0d61ac3586b0d61ac358692d039c738670ce19c338652ca194328632c618c318612c21806f8dd2b65686c8d81ae354a91cd596520e1abf47a4e8daab32606ad53a2704e09c130a514a0941282504828c4fa1f023c29c1b803 0xe4091c00c3e0187e048fcca1e8083831c72038f8ca1d0083b02878050f4c91e18c3b32474630e0061c8123932870650b8091500c373283e060a409170132d01a58032a00611809320304c030dccd188181e0246804ccc09580122601a44024d8cd1a9942f0304e048b8cd1a19433634566608407191953132960650bcc697008ad3344c650b18d159982001c54654a4ca541942731a4c022958c1231223034440508402100041f3143c62884cd101941f0303c04874cd8e19a9b3343465464ca4c1941731a2c064540c4a018130262404a44090800f0f92c1cc4034c5060148b01d08012280204c96086200e62818094280c84009060100807c080f0001d 11 4 12 6 1 5
def s35Data : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0x328c0ca2832490c6243248cc62332880ca1f33468cd1832860ca1763458ca9532954ca1531a540455334518d133304cca9232948ca1231a480452630458911034440a1133414ca050301409053360ccd433340cca833290cca0331a0c0c830310c0c030260c09430240c078392c098802314080a4201d08020292c0588013140409410190402410080407c001e000740 i
def s35Tags := dagTraceTags s35Mask 44 (dagTagBases s35StockWords 0xffe03ff03f0fc1f3f8e38ee3fffe7fe7f839cf06de497c630f921b6 0x5252a94936049299548a8c04840200412d951b16da4926ae4e925b6 44) 5 s35Data
def s35States := dagTrace s35Mask s35StockWords 5 s35Data
def s35Check := dagCheckNode s35Mask s35Goal none (dagKnownCloses s35Goal s35Cuts) 64 s35States emptyMoves s35Links s35Sample s35Tags
def s35RootAt (token : Nat) : Bool := let s := rootState s35StockWords 5 token; !dagAllowedRoot s35Witnesses s.2.1 || dagLocal s35Mask s35Goal none (dagKnownCloses s35Goal s35Cuts) s || dagRef 64 s35States emptyMoves s35Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35RootBlock0 : treeBlock 0 32 s35RootAt = true := by decide +kernel
theorem s35Roots : dagCheckRoots s35Mask s35Goal none (dagKnownCloses s35Goal s35Cuts) s35Witnesses (dagRef 64 s35States emptyMoves s35Links 0) s35StockWords 5 = true := s35RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35B0 : treeBlock 0 32 s35Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35B32 : treeBlock 32 32 s35Check = true := by decide +kernel
theorem s35Blocks : treeBlock 0 64 s35Check = true := (@treeBlock_merge 0 32 32 s35Check s35B0 s35B32)
theorem s35Known : Known s35Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35Stock : Lower s35Mask s35StockWords s35Goal 6 := by
  apply lowerDag _ _ _ _ (emptyAutos s35Mask s35Goal) _ _ _ s35Known _ s35Roots s35Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s35StockWords; decide +kernel
  · decide +kernel
  · simp only [s35Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s36Mask : Nat := 0x5a5a5a5a
abbrev s36Goal : Nat := sGoal &&& s36Mask
abbrev s36StockWords : List Nat := projectDAGStock s36Mask sBase [0, 1, 2, 3, 4]
def s36Fact : (Nat × List Nat × Nat × Nat) := (s36Mask, s36StockWords, 6, s36Goal)
def s36Cuts : List (Nat × List Nat × Nat × Nat) := []
def s36Witnesses := unpackWitnesses s36StockWords [269324, 793606, 1059846]
def s36Sample : (Nat × Nat) := (0x261e05878081e0e06c021b0a06418190186422160605806160a038120e01838281e060780c1e0886c121b0186c38190986416190086438160985808160e038160e02038381e0986c161b0886412190a0580c16060380c0e, 39)
def s36Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x330cc330cc330cc330c8711bcad2acab0ac2a1a466390a227cde16cdb06c1b0685a0681a0681915c9703e0960d803 0x88061080c23324446308cc91098c223244263058040c00e200263c03460049018c1f0103c63074040e1981b324300305cc60d012990193001a5cc50b004173182c02054c68a18c93318240644409880090f0111c020364b0631004315166282803848040892c0ec4018c50280884009060100807c080f0001b 10 4 12 6 1 5
def s36Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x324d19264c6326313010998c48042466113248812bc065e01af318280814c686632331818190c0986024301118080e4b04c40231410070802052581620098a0404420121008080f8007800360 i
def s36Tags := dagTraceTags s36Mask 39 (dagTagBases s36StockWords 0x7ff1fff1fcff1fff1fe7c1ff01fc3fe3ffc3fe78f803f80f0 0x4a492669a852492a9aa46ca7116c3f049259262e4d63ba4f0 39) 5 s36Data
def s36States := dagTrace s36Mask s36StockWords 5 s36Data
def s36Check := dagCheckNode s36Mask s36Goal none (dagKnownCloses s36Goal s36Cuts) 36 s36States emptyMoves s36Links s36Sample s36Tags
def s36RootAt (token : Nat) : Bool := let s := rootState s36StockWords 5 token; !dagAllowedRoot s36Witnesses s.2.1 || dagLocal s36Mask s36Goal none (dagKnownCloses s36Goal s36Cuts) s || dagRef 36 s36States emptyMoves s36Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36RootBlock0 : treeBlock 0 32 s36RootAt = true := by decide +kernel
theorem s36Roots : dagCheckRoots s36Mask s36Goal none (dagKnownCloses s36Goal s36Cuts) s36Witnesses (dagRef 36 s36States emptyMoves s36Links 0) s36StockWords 5 = true := s36RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36B0 : treeBlock 0 32 s36Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36B32 : treeBlock 32 4 s36Check = true := by decide +kernel
theorem s36Blocks : treeBlock 0 36 s36Check = true := (@treeBlock_merge 0 32 4 s36Check s36B0 s36B32)
theorem s36Known : Known s36Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Stock : Lower s36Mask s36StockWords s36Goal 6 := by
  apply lowerDag _ _ _ _ (emptyAutos s36Mask s36Goal) _ _ _ s36Known _ s36Roots s36Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s36StockWords; decide +kernel
  · decide +kernel
  · simp only [s36Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s37Mask : Nat := 0x8844884488448844
abbrev s37Goal : Nat := sGoal &&& s37Mask
abbrev s37StockWords : List Nat := projectDAGStock s37Mask sBase [2, 0, 4, 5]
def s37Fact : (Nat × List Nat × Nat × Nat) := (s37Mask, s37StockWords, 5, s37Goal)
def s37Cuts : List (Nat × List Nat × Nat × Nat) := []
def s37Witnesses := unpackWitnesses s37StockWords [7691, 269830, 535558, 805894]
def s37Sample : (Nat × Nat) := (0x190fc163f110ec243b010d8442f030bc642b010ac24260907c0c1f1906c041b11058040f190ec163b110d82436030d8162f110ac642601098161f0906c6416010580c0f190d8162b110980c260586c241603058160f, 38)
def s37Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x10840e1 0x78a962938a000f 5 2 11 2 1 4
def s37Data : (Nat → Nat × Nat) := fun i => decodeNode 1 12 0xc55c53c5101e i
def s37Tags := dagTraceTags s37Mask 38 (dagTagBases s37StockWords 0xffc0ff83c3e0fbe1e8ef7bdc6652739ccf77b7 0xa50aa3128245a244c844000444124084020112 38) 4 s37Data
def s37States := dagTrace s37Mask s37StockWords 4 s37Data
def s37Check := dagCheckNode s37Mask s37Goal none (dagKnownCloses s37Goal s37Cuts) 4 s37States emptyMoves s37Links s37Sample s37Tags
def s37RootAt (token : Nat) : Bool := let s := rootState s37StockWords 4 token; !dagAllowedRoot s37Witnesses s.2.1 || dagLocal s37Mask s37Goal none (dagKnownCloses s37Goal s37Cuts) s || dagRef 4 s37States emptyMoves s37Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37RootBlock0 : treeBlock 0 16 s37RootAt = true := by decide +kernel
theorem s37Roots : dagCheckRoots s37Mask s37Goal none (dagKnownCloses s37Goal s37Cuts) s37Witnesses (dagRef 4 s37States emptyMoves s37Links 0) s37StockWords 4 = true := s37RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37B0 : treeBlock 0 4 s37Check = true := by decide +kernel
theorem s37Blocks : treeBlock 0 4 s37Check = true := s37B0
theorem s37Known : Known s37Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37Stock : Lower s37Mask s37StockWords s37Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s37Mask s37Goal) _ _ _ s37Known _ s37Roots s37Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s37StockWords; decide +kernel
  · decide +kernel
  · simp only [s37Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s38Mask : Nat := 0xa050a050a050a050
abbrev s38Goal : Nat := sGoal &&& s38Mask
abbrev s38StockWords : List Nat := projectDAGStock s38Mask sBase [1, 0, 4, 5]
def s38Fact : (Nat × List Nat × Nat × Nat) := (s38Mask, s38StockWords, 5, s38Goal)
def s38Cuts : List (Nat × List Nat × Nat × Nat) := []
def s38Witnesses := unpackWitnesses s38StockWords [7693, 269830, 535558, 805894]
def s38Sample : (Nat × Nat) := (0x1a0fc1a3f120f4283d020d8482f030bc682d020b428260a07c0c1f1a074081d12058080f1a0f41a3d120d82836030d81a2f120b46826020981a1f0a0746816020580c0f1a0d81a2d120980c26068742816030581a0f, 38)
def s38Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x10840e1 0x78a962938a000f 5 2 11 2 1 4
def s38Data : (Nat → Nat × Nat) := fun i => decodeNode 1 12 0xc55c53c5101e i
def s38Tags := dagTraceTags s38Mask 38 (dagTagBases s38StockWords 0xffc0ff83c3e0fbe1e8ef7bdc6652739ccf77b7 0xa50aa3128245a244c844000444124084020112 38) 4 s38Data
def s38States := dagTrace s38Mask s38StockWords 4 s38Data
def s38Check := dagCheckNode s38Mask s38Goal none (dagKnownCloses s38Goal s38Cuts) 4 s38States emptyMoves s38Links s38Sample s38Tags
def s38RootAt (token : Nat) : Bool := let s := rootState s38StockWords 4 token; !dagAllowedRoot s38Witnesses s.2.1 || dagLocal s38Mask s38Goal none (dagKnownCloses s38Goal s38Cuts) s || dagRef 4 s38States emptyMoves s38Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38RootBlock0 : treeBlock 0 16 s38RootAt = true := by decide +kernel
theorem s38Roots : dagCheckRoots s38Mask s38Goal none (dagKnownCloses s38Goal s38Cuts) s38Witnesses (dagRef 4 s38States emptyMoves s38Links 0) s38StockWords 4 = true := s38RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38B0 : treeBlock 0 4 s38Check = true := by decide +kernel
theorem s38Blocks : treeBlock 0 4 s38Check = true := s38B0
theorem s38Known : Known s38Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Stock : Lower s38Mask s38StockWords s38Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s38Mask s38Goal) _ _ _ s38Known _ s38Roots s38Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s38StockWords; decide +kernel
  · decide +kernel
  · simp only [s38Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s39Mask : Nat := 0xaa550000aa55
abbrev s39Goal : Nat := sGoal &&& s39Mask
abbrev s39StockWords : List Nat := projectDAGStock s39Mask sBase [1, 2, 0, 5]
def s39Fact : (Nat × List Nat × Nat × Nat) := (s39Mask, s39StockWords, 6, s39Goal)
def s39Cuts : List (Nat × List Nat × Nat × Nat) := []
def s39Witnesses := unpackWitnesses s39StockWords [7693, 269835, 531974, 805894]
def s39Sample : (Nat × Nat) := (0x482f110bc122f030bc402d058b4082d100ac1a2b010ac00261483c080f0103c522f068bc162f120b4122d110ac122b10098082601098120f0303c522d068b4522b058ac4826110980c260683c160f, 35)
def s39Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x9209209209209209209209209209209209209018e18a28818618228017e17a27817617227016e16a26816616226206206015a35815805615034e14834614604413e33c13633412e32c12c02a1034001 0x3362464c48ccc9190123132460648c589180122f3185c630bd891700c2d02458048b589161922b01854030ad891518c2900c50018a4c91418c150084ac489ccc13018259342a010918c111922303044c68864c0f98c200243ec5054020f3181d3303804870cd0dc981a3243203064ca0c318176242c01858c70a8041492d27258498ac8b13906211ec4038cac69938c31f1663628c54498a0802b0e04e1807c280d840130601e0802408040000f 12 5 12 6 1 6
def s39Data : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0x3249809266248c092362480062062474c91d62468c61a3245cc6173304c0c13934498c0f0303d8d0e93034090d628318c0933024cd089301cc907328198c0562414c7040080a4b4192c058ac162705884162004cac132704c7c131b04c541314040ac10270407c101b0404c100f0402410080403c0 i
def s39Tags := dagTraceTags s39Mask 35 (dagTagBases s39StockWords 0xffe3ff3f9ffbff1f8ff8ff9fcff8ffcfe7f 0xc912542b049275178e4a25094b2a2248a2d 35) 5 s39Data
def s39States := dagTrace s39Mask s39StockWords 5 s39Data
def s39Check := dagCheckNode s39Mask s39Goal none (dagKnownCloses s39Goal s39Cuts) 52 s39States emptyMoves s39Links s39Sample s39Tags
def s39RootAt (token : Nat) : Bool := let s := rootState s39StockWords 5 token; !dagAllowedRoot s39Witnesses s.2.1 || dagLocal s39Mask s39Goal none (dagKnownCloses s39Goal s39Cuts) s || dagRef 52 s39States emptyMoves s39Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39RootBlock0 : treeBlock 0 16 s39RootAt = true := by decide +kernel
theorem s39Roots : dagCheckRoots s39Mask s39Goal none (dagKnownCloses s39Goal s39Cuts) s39Witnesses (dagRef 52 s39States emptyMoves s39Links 0) s39StockWords 5 = true := s39RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39B0 : treeBlock 0 32 s39Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39B32 : treeBlock 32 20 s39Check = true := by decide +kernel
theorem s39Blocks : treeBlock 0 52 s39Check = true := (@treeBlock_merge 0 32 20 s39Check s39B0 s39B32)
theorem s39Known : Known s39Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39Stock : Lower s39Mask s39StockWords s39Goal 6 := by
  apply lowerDag _ _ _ _ (emptyAutos s39Mask s39Goal) _ _ _ s39Known _ s39Roots s39Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s39StockWords; decide +kernel
  · decide +kernel
  · simp only [s39Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s40Mask : Nat := 0xaa55aa55
abbrev s40Goal : Nat := sGoal &&& s40Mask
abbrev s40StockWords : List Nat := projectDAGStock s40Mask sBase [1, 2, 0, 4]
def s40Fact : (Nat × List Nat × Nat × Nat) := (s40Mask, s40StockWords, 5, s40Goal)
def s40Cuts : List (Nat × List Nat × Nat × Nat) := []
def s40Witnesses := unpackWitnesses s40StockWords [7693, 269835, 531974, 797702]
def s40Sample : (Nat × Nat) := (0xa07c241f0487c0c1f08074161d02074201b0686c041b0a06424190006400160203c040f0687c161f0a074121d0906c121b080641a190586420160205804160483c0c0f06874161b048642816090580c160683c160f, 38)
def s40Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x10840e1 0x7cb4e0f 5 2 4 2 1 4
def s40Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0xeef3e i
def s40Tags := dagTraceTags s40Mask 38 (dagTagBases s40StockWords 0xfffcfff3f3ffeffe3e3fe07f07e7fc71f31f5f 0xc9302a40609203562e392a2a1265951452254d 38) 4 s40Data
def s40States := dagTrace s40Mask s40StockWords 4 s40Data
def s40Check := dagCheckNode s40Mask s40Goal none (dagKnownCloses s40Goal s40Cuts) 4 s40States emptyMoves s40Links s40Sample s40Tags
def s40RootAt (token : Nat) : Bool := let s := rootState s40StockWords 4 token; !dagAllowedRoot s40Witnesses s.2.1 || dagLocal s40Mask s40Goal none (dagKnownCloses s40Goal s40Cuts) s || dagRef 4 s40States emptyMoves s40Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40RootBlock0 : treeBlock 0 16 s40RootAt = true := by decide +kernel
theorem s40Roots : dagCheckRoots s40Mask s40Goal none (dagKnownCloses s40Goal s40Cuts) s40Witnesses (dagRef 4 s40States emptyMoves s40Links 0) s40StockWords 4 = true := s40RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40B0 : treeBlock 0 4 s40Check = true := by decide +kernel
theorem s40Blocks : treeBlock 0 4 s40Check = true := s40B0
theorem s40Known : Known s40Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40Stock : Lower s40Mask s40StockWords s40Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s40Mask s40Goal) _ _ _ s40Known _ s40Roots s40Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s40StockWords; decide +kernel
  · decide +kernel
  · simp only [s40Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s41Mask : Nat := 0xaa55aa5500000000
abbrev s41Goal : Nat := sGoal &&& s41Mask
abbrev s41StockWords : List Nat := projectDAGStock s41Mask sBase [1, 2, 0, 4]
def s41Fact : (Nat × List Nat × Nat × Nat) := (s41Mask, s41StockWords, 5, s41Goal)
def s41Cuts : List (Nat × List Nat × Nat × Nat) := []
def s41Witnesses := unpackWitnesses s41StockWords [19492, 281634, 546338, 815657]
def s41Sample : (Nat × Nat) := (0x683f190fc523f180f4483d180ec443b1a0e46439100e44036120bc442f1a0b4402d190ac402b18098683d148f4643b148ec6039180d84836110d8522f120b4442b1a09864261009852391a0d86436148b4522b120984426, 39)
def s41Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x6312840e1 0x158e201c3c4a4ca4414800f 5 2 11 3 1 4
def s41Data : (Nat → Nat × Nat) := fun i => decodeNode 3 14 0x63900e4c4a59490524078 i
def s41Tags := dagTraceTags s41Mask 39 (dagTagBases s41StockWords 0xffe03fc0e1ffbf7c7133e0f9c7dddf31ce6f7b7 0xd5856b066040002841322450825112144842511 39) 4 s41Data
def s41States := dagTrace s41Mask s41StockWords 4 s41Data
def s41Check := dagCheckNode s41Mask s41Goal none (dagKnownCloses s41Goal s41Cuts) 6 s41States emptyMoves s41Links s41Sample s41Tags
def s41RootAt (token : Nat) : Bool := let s := rootState s41StockWords 4 token; !dagAllowedRoot s41Witnesses s.2.1 || dagLocal s41Mask s41Goal none (dagKnownCloses s41Goal s41Cuts) s || dagRef 6 s41States emptyMoves s41Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41RootBlock0 : treeBlock 0 16 s41RootAt = true := by decide +kernel
theorem s41Roots : dagCheckRoots s41Mask s41Goal none (dagKnownCloses s41Goal s41Cuts) s41Witnesses (dagRef 6 s41States emptyMoves s41Links 0) s41StockWords 4 = true := s41RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41B0 : treeBlock 0 6 s41Check = true := by decide +kernel
theorem s41Blocks : treeBlock 0 6 s41Check = true := s41B0
theorem s41Known : Known s41Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Stock : Lower s41Mask s41StockWords s41Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s41Mask s41Goal) _ _ _ s41Known _ s41Roots s41Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s41StockWords; decide +kernel
  · decide +kernel
  · simp only [s41Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s42Mask : Nat := 0xaa005500aa0055
abbrev s42Goal : Nat := sGoal &&& s42Mask
abbrev s42StockWords : List Nat := projectDAGStock s42Mask sBase [1, 2, 0, 5]
def s42Fact : (Nat × List Nat × Nat × Nat) := (s42Mask, s42StockWords, 6, s42Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Stock : Lower s42Mask s42StockWords s42Goal 6 := dagShiftLower (width := 64) gMove0 s39Stock (by decide +kernel)
def s43Mask : Nat := 0x4444444488888888
abbrev s43Goal : Nat := sGoal &&& s43Mask
abbrev s43StockWords : List Nat := projectDAGStock s43Mask sBase [0, 2, 3, 4, 5]
def s43Fact : (Nat × List Nat × Nat × Nat) := (s43Mask, s43StockWords, 6, s43Goal)
def s43Cuts : List (Nat × List Nat × Nat × Nat) := []
def s43Witnesses := unpackWitnesses s43StockWords [269835, 531975, 798215]
def s43Sample : (Nat × Nat) := (0x110f85436098d80e36190b8162e038b8742601898741f0187c641b1506c0e1b1905c16171503c260f190f8543e1d0d844361d0b8442e19098542603898261f0587c0e1f1d06c061b0185c060f1d0f86436150b844260986c161b0985c0e170583c0e0f, 44)
def s43Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x6b0d61ac3586b0d61ac358692d039c738670ce19c338652ca194328632c618c318612c217cae95c1b63686c8d81ae350e914d594720a1abf47a4e8daab32606ad53a2704c298128a504a0941282504828c4fa1f023c29c1b803 0xe4091c00c3e0187e048fcca1e8083832872050f8ca1e0083d32474630f0c91d98c3b62874c50e0061c80c3962870c50dd8a0f8182a0185c048a406170132d01a58032a00612809376283c060c80618812260184c04cd0069980cb001848024d8cd1a9942f0304e048ba4d1a31a3393456648840d193153162960c50bcc957014ad9344cc68b24d159922003454c54a58a54314273254c052964d1231a23324446308588103101f3143c628864d1031a1f0243c030764d8e49a9b93434c6c658d4c31a173312c04c54094a0121301a240324406080090492d1f258398a86b100c32a16628280204c96086200e62818094280c84009060100807c080f0000f 11 4 12 6 1 5
def s43Data : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0x328c0ca2832498c925628918a23628818a1f6286ccd18328618d17934598a95629558a15325540a55934524d133244d8a92629498a12325480a52934458d1132444c611934158d050241406059360e4d439340d8d836350d8d033310c09830250c090301a0c06430180c048392c098a8262008ca8231408020292c0588013140409410190402410080407c001e0003c0 i
def s43Tags := dagTraceTags s43Mask 44 (dagTagBases s43StockWords 0xff803fe03c0f07f3c1fb3c8e7cf31f6b3ffe3fffcfcf007fc01fc3f 0xc95abfc23c029526a9232845499a4a2921204002400536a5403dc3f 44) 5 s43Data
def s43States := dagTrace s43Mask s43StockWords 5 s43Data
def s43Check := dagCheckNode s43Mask s43Goal none (dagKnownCloses s43Goal s43Cuts) 64 s43States emptyMoves s43Links s43Sample s43Tags
def s43RootAt (token : Nat) : Bool := let s := rootState s43StockWords 5 token; !dagAllowedRoot s43Witnesses s.2.1 || dagLocal s43Mask s43Goal none (dagKnownCloses s43Goal s43Cuts) s || dagRef 64 s43States emptyMoves s43Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43RootBlock0 : treeBlock 0 32 s43RootAt = true := by decide +kernel
theorem s43Roots : dagCheckRoots s43Mask s43Goal none (dagKnownCloses s43Goal s43Cuts) s43Witnesses (dagRef 64 s43States emptyMoves s43Links 0) s43StockWords 5 = true := s43RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43B0 : treeBlock 0 32 s43Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43B32 : treeBlock 32 32 s43Check = true := by decide +kernel
theorem s43Blocks : treeBlock 0 64 s43Check = true := (@treeBlock_merge 0 32 32 s43Check s43B0 s43B32)
theorem s43Known : Known s43Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Stock : Lower s43Mask s43StockWords s43Goal 6 := by
  apply lowerDag _ _ _ _ (emptyAutos s43Mask s43Goal) _ _ _ s43Known _ s43Roots s43Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s43StockWords; decide +kernel
  · decide +kernel
  · simp only [s43Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s44Mask : Nat := 0x8822882288228822
abbrev s44Goal : Nat := sGoal &&& s44Mask
abbrev s44StockWords : List Nat := projectDAGStock s44Mask sBase [2, 1, 4, 5]
def s44Fact : (Nat × List Nat × Nat × Nat) := (s44Mask, s44StockWords, 6, s44Goal)
def s44Cuts : List (Nat × List Nat × Nat × Nat) := []
def s44Witnesses := unpackWitnesses s44StockWords [7691, 269829, 538123, 808459]
def s44Sample : (Nat × Nat) := (0x188fc4a3f0a8fc163f108ec223b008d4422f028bc622b128ac022b0887c0a1f1886c2a1b0086c4a0f0a83c020f188ec163b108d42235028d44a2f058bc422b0a87c161f0886c0a0f188d44a350a8d4162b0586c160f, 38)
def s44Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x2b0560ac1582b0560ac1582b0560ac1582b0560ac1582b0541a43406804e194518a113e27c0f05d0b816c2d05812c2580a841a001 0x540212312249342a0108d8c1101821328400207e4c0f0121d3343802054020d8121b3343403068ca0cb18186242e068580a0a8041492d27258498ac8b13906211ec4038cac69938c31f1663628c54498a0802b0e04e1807c280d840130601e0802408040000f 11 5 12 6 1 6
def s44Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x1269263078183cca1c020e930681234cd18020c3344194198c0ac485034201410020525a192c0b158589c2c421620099584c9c263e131b098a84c5020561027080f8406c2026100f080484020201e0 i
def s44Tags := dagTraceTags s44Mask 38 (dagTagBases s44StockWords 0xfff00ff0f3f83e3e3bafdfffc7f1fce31cfb79 0xc9624a50c2912ca42a8100004241d829583258 38) 5 s44Data
def s44States := dagTrace s44Mask s44StockWords 5 s44Data
def s44Check := dagCheckNode s44Mask s44Goal none (dagKnownCloses s44Goal s44Cuts) 37 s44States emptyMoves s44Links s44Sample s44Tags
def s44RootAt (token : Nat) : Bool := let s := rootState s44StockWords 5 token; !dagAllowedRoot s44Witnesses s.2.1 || dagLocal s44Mask s44Goal none (dagKnownCloses s44Goal s44Cuts) s || dagRef 37 s44States emptyMoves s44Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44RootBlock0 : treeBlock 0 16 s44RootAt = true := by decide +kernel
theorem s44Roots : dagCheckRoots s44Mask s44Goal none (dagKnownCloses s44Goal s44Cuts) s44Witnesses (dagRef 37 s44States emptyMoves s44Links 0) s44StockWords 5 = true := s44RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44B0 : treeBlock 0 32 s44Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44B32 : treeBlock 32 5 s44Check = true := by decide +kernel
theorem s44Blocks : treeBlock 0 37 s44Check = true := (@treeBlock_merge 0 32 5 s44Check s44B0 s44B32)
theorem s44Known : Known s44Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Stock : Lower s44Mask s44StockWords s44Goal 6 := by
  apply lowerDag _ _ _ _ (emptyAutos s44Mask s44Goal) _ _ _ s44Known _ s44Roots s44Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s44StockWords; decide +kernel
  · decide +kernel
  · simp only [s44Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s45Mask : Nat := 0xcc330000cc330000
abbrev s45Goal : Nat := sGoal &&& s45Mask
abbrev s45StockWords : List Nat := projectDAGStock s45Mask sBase [0, 2, 1, 5]
def s45Fact : (Nat × List Nat × Nat × Nat) := (s45Mask, s45StockWords, 5, s45Goal)
def s45Cuts : List (Nat × List Nat × Nat × Nat) := []
def s45Witnesses := unpackWitnesses s45StockWords [13850, 277530, 538129, 813589]
def s45Sample : (Nat × Nat) := (0x683f188fc343f0a8fc603e0a0f8603b088ec20351d07c281f0887c681e0a878201e1886c2a1b0806c743f1a0f8343e188ec343b180d42835088d4341f0a87c741e0a078741b0886c743e1d0ec6835188d42a350d078341b, 39)
def s45Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x6312840e1 0x159220243c524c94412800f 5 2 11 3 1 4
def s45Data : (Nat → Nat × Nat) := fun i => decodeNode 3 14 0x6490124c52592904a4078 i
def s45Tags := dagTraceTags s45Mask 39 (dagTagBases s45StockWords 0xff803fc0f9fefffc7f8ff3f8e7f2f79f8f3f9bd 0xca49350af0408054558e50b24250a288ac2288c 39) 4 s45Data
def s45States := dagTrace s45Mask s45StockWords 4 s45Data
def s45Check := dagCheckNode s45Mask s45Goal none (dagKnownCloses s45Goal s45Cuts) 6 s45States emptyMoves s45Links s45Sample s45Tags
def s45RootAt (token : Nat) : Bool := let s := rootState s45StockWords 4 token; !dagAllowedRoot s45Witnesses s.2.1 || dagLocal s45Mask s45Goal none (dagKnownCloses s45Goal s45Cuts) s || dagRef 6 s45States emptyMoves s45Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45RootBlock0 : treeBlock 0 16 s45RootAt = true := by decide +kernel
theorem s45Roots : dagCheckRoots s45Mask s45Goal none (dagKnownCloses s45Goal s45Cuts) s45Witnesses (dagRef 6 s45States emptyMoves s45Links 0) s45StockWords 4 = true := s45RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45B0 : treeBlock 0 6 s45Check = true := by decide +kernel
theorem s45Blocks : treeBlock 0 6 s45Check = true := s45B0
theorem s45Known : Known s45Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Stock : Lower s45Mask s45StockWords s45Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s45Mask s45Goal) _ _ _ s45Known _ s45Roots s45Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s45StockWords; decide +kernel
  · decide +kernel
  · simp only [s45Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s46Mask : Nat := 0xcc33cc3300000000
abbrev s46Goal : Nat := sGoal &&& s46Mask
abbrev s46StockWords : List Nat := projectDAGStock s46Mask sBase [0, 2, 1, 4]
def s46Fact : (Nat × List Nat × Nat × Nat) := (s46Mask, s46StockWords, 5, s46Goal)
def s46Cuts : List (Nat × List Nat × Nat × Nat) := []
def s46Witnesses := unpackWitnesses s46StockWords [22058, 285738, 546337, 813605]
def s46Sample : (Nat × Nat) := (0x683f188fc543f128fc603e120f8603b108ec40351d0bc482f108bc682e128b8402e188ac4a2b100ac743f1a0f8543e188ec543b180d44835108d4542f128bc742e120b8742b108ac743e1d0ec6835188d44a35150b8542b, 39)
def s46Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x6312840e1 0x159220243c524c94412800f 5 2 11 3 1 4
def s46Data : (Nat → Nat × Nat) := fun i => decodeNode 3 14 0x6490124c52592904a4078 i
def s46Tags := dagTraceTags s46Mask 39 (dagTagBases s46StockWords 0xff803fc0f9fefffc7f8ff3f8e7f2f79f8f3f9bd 0xca49350af0408054558e50b24250a288ac2288c 39) 4 s46Data
def s46States := dagTrace s46Mask s46StockWords 4 s46Data
def s46Check := dagCheckNode s46Mask s46Goal none (dagKnownCloses s46Goal s46Cuts) 6 s46States emptyMoves s46Links s46Sample s46Tags
def s46RootAt (token : Nat) : Bool := let s := rootState s46StockWords 4 token; !dagAllowedRoot s46Witnesses s.2.1 || dagLocal s46Mask s46Goal none (dagKnownCloses s46Goal s46Cuts) s || dagRef 6 s46States emptyMoves s46Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46RootBlock0 : treeBlock 0 16 s46RootAt = true := by decide +kernel
theorem s46Roots : dagCheckRoots s46Mask s46Goal none (dagKnownCloses s46Goal s46Cuts) s46Witnesses (dagRef 6 s46States emptyMoves s46Links 0) s46StockWords 4 = true := s46RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46B0 : treeBlock 0 6 s46Check = true := by decide +kernel
theorem s46Blocks : treeBlock 0 6 s46Check = true := s46B0
theorem s46Known : Known s46Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Stock : Lower s46Mask s46StockWords s46Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s46Mask s46Goal) _ _ _ s46Known _ s46Roots s46Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s46StockWords; decide +kernel
  · decide +kernel
  · simp only [s46Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s47Mask : Nat := 0x2288228822882288
abbrev s47Goal : Nat := sGoal &&& s47Mask
abbrev s47StockWords : List Nat := projectDAGStock s47Mask sBase [1, 2, 3, 4, 5]
def s47Fact : (Nat × List Nat × Nat × Nat) := (s47Mask, s47StockWords, 5, s47Goal)
def s47Cuts : List (Nat × List Nat × Nat × Nat) := []
def s47Witnesses := unpackWitnesses s47StockWords [273939, 798215, 1066499]
def s47Sample : (Nat × Nat) := (0x48f42639068e40637148cc0e33038b452270989c1a270488c521d098740e1d018641a17148f41a3d048e42637038dc0633048b406271488c26230388c121d148642619068640617148e42633148b41a2d0389c06230687412190985c0e17, 42)
def s47Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xccc3 0x5f3e1b 4 2 5 2 1 4
def s47Data : (Nat → Nat × Nat) := fun i => decodeNode 1 6 0x3ef36 i
def s47Tags := dagTraceTags s47Mask 42 (dagTagBases s47StockWords 0x3ff83ff83f0fc1ffc1fc3f887b887acc93dddb113ac7784778533 0x24420222804088104440aa5c78a6acc264548221a55a38759533 42) 4 s47Data
def s47States := dagTrace s47Mask s47StockWords 4 s47Data
def s47Check := dagCheckNode s47Mask s47Goal none (dagKnownCloses s47Goal s47Cuts) 3 s47States emptyMoves s47Links s47Sample s47Tags
def s47RootAt (token : Nat) : Bool := let s := rootState s47StockWords 4 token; !dagAllowedRoot s47Witnesses s.2.1 || dagLocal s47Mask s47Goal none (dagKnownCloses s47Goal s47Cuts) s || dagRef 3 s47States emptyMoves s47Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47RootBlock0 : treeBlock 0 32 s47RootAt = true := by decide +kernel
theorem s47Roots : dagCheckRoots s47Mask s47Goal none (dagKnownCloses s47Goal s47Cuts) s47Witnesses (dagRef 3 s47States emptyMoves s47Links 0) s47StockWords 4 = true := s47RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47B0 : treeBlock 0 3 s47Check = true := by decide +kernel
theorem s47Blocks : treeBlock 0 3 s47Check = true := s47B0
theorem s47Known : Known s47Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Stock : Lower s47Mask s47StockWords s47Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s47Mask s47Goal) _ _ _ s47Known _ s47Roots s47Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s47StockWords; decide +kernel
  · decide +kernel
  · simp only [s47Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s48Mask : Nat := 0x33cc000033cc
abbrev s48Goal : Nat := sGoal &&& s48Mask
abbrev s48StockWords : List Nat := projectDAGStock s48Mask sBase [1, 0, 2, 3, 5]
def s48Fact : (Nat × List Nat × Nat × Nat) := (s48Mask, s48StockWords, 5, s48Goal)
def s48Cuts : List (Nat × List Nat × Nat × Nat) := []
def s48Witnesses := unpackWitnesses s48StockWords [280098, 543778, 1066499]
def s48Sample : (Nat × Nat) := (0x40b40e2d1609c52270689c04271409818260189850230488c0c23140b4182d048b444270309c0627160980e260109852230388c0423160b4522d068b40e27110980c261108c0623, 32)
def s48Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x34d34d2e99e7193c3 0x4b2440244e24382446243b2436202e2623261826101f081e0017 6 2 11 4 1 4
def s48Data : (Nat → Nat × Nat) := fun i => decodeNode 3 14 0xc4971246493102c4c593104c40f803c00b8 i
def s48Tags := dagTraceTags s48Mask 32 (dagTagBases s48StockWords 0xffffffffc00e00e0ff8ff8fcfc7fc7f33ff1ff1f 0x324924cabb6e24e06914b2b458a256714491db1f 32) 4 s48Data
def s48States := dagTrace s48Mask s48StockWords 4 s48Data
def s48Check := dagCheckNode s48Mask s48Goal none (dagKnownCloses s48Goal s48Cuts) 10 s48States emptyMoves s48Links s48Sample s48Tags
def s48RootAt (token : Nat) : Bool := let s := rootState s48StockWords 4 token; !dagAllowedRoot s48Witnesses s.2.1 || dagLocal s48Mask s48Goal none (dagKnownCloses s48Goal s48Cuts) s || dagRef 10 s48States emptyMoves s48Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48RootBlock0 : treeBlock 0 32 s48RootAt = true := by decide +kernel
theorem s48Roots : dagCheckRoots s48Mask s48Goal none (dagKnownCloses s48Goal s48Cuts) s48Witnesses (dagRef 10 s48States emptyMoves s48Links 0) s48StockWords 4 = true := s48RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48B0 : treeBlock 0 10 s48Check = true := by decide +kernel
theorem s48Blocks : treeBlock 0 10 s48Check = true := s48B0
theorem s48Known : Known s48Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Stock : Lower s48Mask s48StockWords s48Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s48Mask s48Goal) _ _ _ s48Known _ s48Roots s48Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s48StockWords; decide +kernel
  · decide +kernel
  · simp only [s48Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s49Mask : Nat := 0x33cc33cc00000000
abbrev s49Goal : Nat := sGoal &&& s49Mask
abbrev s49StockWords : List Nat := projectDAGStock s49Mask sBase [1, 0, 2, 3, 4]
def s49Fact : (Nat × List Nat × Nat × Nat) := (s49Mask, s49StockWords, 5, s49Goal)
def s49Cuts : List (Nat × List Nat × Nat × Nat) := []
def s49Witnesses := unpackWitnesses s49StockWords [280098, 543778, 1077801]
def s49Sample : (Nat × Nat) := (0x503d190e458391e0dc44371c0d858361c0cc52331c0b464271609c52271e09850261408c703d160f4523d1e0e45039190dc7836110d844331e0b4502d1109c64261609864231488c783d1c0e45239190d86433160b4522d110984423, 41)
def s49Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xb2cb29a288a07593c3 0x298a1265080103c9819880ac52432518148807c203c0017 6 2 12 4 1 4
def s49Data : (Nat → Nat × Nat) := fun i => decodeNode 4 16 0x6288328501059303620262913251029101f001e00170 i
def s49Tags := dagTraceTags s49Mask 41 (dagTagBases s49StockWords 0x1ff01ff01f0e040f860e64f3f73be4bbe7e7f3cfba3f7e0f3e33 0xaac92c95b0b7dffa65e6190a2922420022080048890400b3433 41) 4 s49Data
def s49States := dagTrace s49Mask s49StockWords 4 s49Data
def s49Check := dagCheckNode s49Mask s49Goal none (dagKnownCloses s49Goal s49Cuts) 11 s49States emptyMoves s49Links s49Sample s49Tags
def s49RootAt (token : Nat) : Bool := let s := rootState s49StockWords 4 token; !dagAllowedRoot s49Witnesses s.2.1 || dagLocal s49Mask s49Goal none (dagKnownCloses s49Goal s49Cuts) s || dagRef 11 s49States emptyMoves s49Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49RootBlock0 : treeBlock 0 32 s49RootAt = true := by decide +kernel
theorem s49Roots : dagCheckRoots s49Mask s49Goal none (dagKnownCloses s49Goal s49Cuts) s49Witnesses (dagRef 11 s49States emptyMoves s49Links 0) s49StockWords 4 = true := s49RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49B0 : treeBlock 0 11 s49Check = true := by decide +kernel
theorem s49Blocks : treeBlock 0 11 s49Check = true := s49B0
theorem s49Known : Known s49Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Stock : Lower s49Mask s49StockWords s49Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s49Mask s49Goal) _ _ _ s49Known _ s49Roots s49Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s49StockWords; decide +kernel
  · decide +kernel
  · simp only [s49Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s50Mask : Nat := 0xa00aa00aa00aa00a
abbrev s50Goal : Nat := sGoal &&& s50Mask
abbrev s50StockWords : List Nat := projectDAGStock s50Mask sBase [1, 2, 4, 5]
def s50Fact : (Nat × List Nat × Nat × Nat) := (s50Mask, s50StockWords, 5, s50Goal)
def s50Cuts : List (Nat × List Nat × Nat × Nat) := []
def s50Witnesses := unpackWitnesses s50StockWords [7693, 269827, 539149, 804355]
def s50Sample : (Nat × Nat) := (0x623f098fc1a3f108f4223d008cc422f018bc622d008b422230887c061f18874261d00874260f0083c623d068f44233088cc0633068bc422d1888c26230088c261f0687c221d0183c6233098cc1a2d1088c0623068741a0f, 39)
def s50Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x6318940e1 0x159420103c544c6440e800f 5 2 11 3 1 4
def s50Data : (Nat → Nat × Nat) := fun i => decodeNode 2 13 0x1946043c54b1940ea03c i
def s50Tags := dagTraceTags s50Mask 39 (dagTagBases s50StockWords 0xffe03ff0f9f83e7c1d8bef7fc63c9f39c67beed 0x928428c091916d48d580800044109a0854114a4 39) 4 s50Data
def s50States := dagTrace s50Mask s50StockWords 4 s50Data
def s50Check := dagCheckNode s50Mask s50Goal none (dagKnownCloses s50Goal s50Cuts) 6 s50States emptyMoves s50Links s50Sample s50Tags
def s50RootAt (token : Nat) : Bool := let s := rootState s50StockWords 4 token; !dagAllowedRoot s50Witnesses s.2.1 || dagLocal s50Mask s50Goal none (dagKnownCloses s50Goal s50Cuts) s || dagRef 6 s50States emptyMoves s50Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50RootBlock0 : treeBlock 0 16 s50RootAt = true := by decide +kernel
theorem s50Roots : dagCheckRoots s50Mask s50Goal none (dagKnownCloses s50Goal s50Cuts) s50Witnesses (dagRef 6 s50States emptyMoves s50Links 0) s50StockWords 4 = true := s50RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50B0 : treeBlock 0 6 s50Check = true := by decide +kernel
theorem s50Blocks : treeBlock 0 6 s50Check = true := s50B0
theorem s50Known : Known s50Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50Stock : Lower s50Mask s50StockWords s50Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s50Mask s50Goal) _ _ _ s50Known _ s50Roots s50Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s50StockWords; decide +kernel
  · decide +kernel
  · simp only [s50Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s51Mask : Nat := 0xf00f0000f00f
abbrev s51Goal : Nat := sGoal &&& s51Mask
abbrev s51StockWords : List Nat := projectDAGStock s51Mask sBase [0, 1, 2, 5]
def s51Fact : (Nat × List Nat × Nat × Nat) := (s51Mask, s51StockWords, 5, s51Goal)
def s51Cuts : List (Nat × List Nat × Nat × Nat) := []
def s51Witnesses := unpackWitnesses s51StockWords [17954, 269324, 531458, 804355]
def s51Sample : (Nat × Nat) := (0x110bc422f060bc062f100b81a2e010b8402d008b400231603c040f0083c440e01838000e160bc1a2f110b8182e108b4182d1008c04230088c180f0183c580e06838040e160b8582d068b444231088c06230683c180e, 38)
def s51Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x10840e1 0x73294c80f 5 2 6 2 1 4
def s51Data : (Nat → Nat × Nat) := fun i => decodeNode 1 7 0x9b2e49e i
def s51Tags := dagTraceTags s51Mask 38 (dagTagBases s51StockWords 0xffc0ff83f3fefff1fe3fe7ff3fe7fc7e33f87e 0xc924aa13609083516e39216212451522922a2e 38) 4 s51Data
def s51States := dagTrace s51Mask s51StockWords 4 s51Data
def s51Check := dagCheckNode s51Mask s51Goal none (dagKnownCloses s51Goal s51Cuts) 4 s51States emptyMoves s51Links s51Sample s51Tags
def s51RootAt (token : Nat) : Bool := let s := rootState s51StockWords 4 token; !dagAllowedRoot s51Witnesses s.2.1 || dagLocal s51Mask s51Goal none (dagKnownCloses s51Goal s51Cuts) s || dagRef 4 s51States emptyMoves s51Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51RootBlock0 : treeBlock 0 16 s51RootAt = true := by decide +kernel
theorem s51Roots : dagCheckRoots s51Mask s51Goal none (dagKnownCloses s51Goal s51Cuts) s51Witnesses (dagRef 4 s51States emptyMoves s51Links 0) s51StockWords 4 = true := s51RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51B0 : treeBlock 0 4 s51Check = true := by decide +kernel
theorem s51Blocks : treeBlock 0 4 s51Check = true := s51B0
theorem s51Known : Known s51Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Stock : Lower s51Mask s51StockWords s51Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s51Mask s51Goal) _ _ _ s51Known _ s51Roots s51Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s51StockWords; decide +kernel
  · decide +kernel
  · simp only [s51Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s52Mask : Nat := 0xf00f0000f00f0000
abbrev s52Goal : Nat := sGoal &&& s52Mask
abbrev s52StockWords : List Nat := projectDAGStock s52Mask sBase [0, 1, 2, 5]
def s52Fact : (Nat × List Nat × Nat × Nat) := (s52Mask, s52StockWords, 5, s52Goal)
def s52Cuts : List (Nat × List Nat × Nat × Nat) := []
def s52Witnesses := unpackWitnesses s52StockWords [14876, 277532, 539153, 812563]
def s52Sample : (Nat × Nat) := (0x643f188fc383f098fc603e090f8603d088f420331e07c241f0887c641e09878201e18874261d08074783f190f8383e188f4383d180cc2433088cc381f0987c781e09078781d08874783e1e0f46433188cc26330e078381d, 39)
def s52Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x6312840e1 0x159220243c524c94412800f 5 2 11 3 1 4
def s52Data : (Nat → Nat × Nat) := fun i => decodeNode 3 14 0x6490124c52592904a4078 i
def s52Tags := dagTraceTags s52Mask 39 (dagTagBases s52StockWords 0xff803fc0f9fefffc7f8ff3f8e7f2f79f8f3f9bd 0xca49350af0408054558e50b24250a288ac2288c 39) 4 s52Data
def s52States := dagTrace s52Mask s52StockWords 4 s52Data
def s52Check := dagCheckNode s52Mask s52Goal none (dagKnownCloses s52Goal s52Cuts) 6 s52States emptyMoves s52Links s52Sample s52Tags
def s52RootAt (token : Nat) : Bool := let s := rootState s52StockWords 4 token; !dagAllowedRoot s52Witnesses s.2.1 || dagLocal s52Mask s52Goal none (dagKnownCloses s52Goal s52Cuts) s || dagRef 6 s52States emptyMoves s52Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s52RootBlock0 : treeBlock 0 16 s52RootAt = true := by decide +kernel
theorem s52Roots : dagCheckRoots s52Mask s52Goal none (dagKnownCloses s52Goal s52Cuts) s52Witnesses (dagRef 6 s52States emptyMoves s52Links 0) s52StockWords 4 = true := s52RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s52B0 : treeBlock 0 6 s52Check = true := by decide +kernel
theorem s52Blocks : treeBlock 0 6 s52Check = true := s52B0
theorem s52Known : Known s52Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s52Stock : Lower s52Mask s52StockWords s52Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s52Mask s52Goal) _ _ _ s52Known _ s52Roots s52Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s52StockWords; decide +kernel
  · decide +kernel
  · simp only [s52Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s53Mask : Nat := 0xa0a0a0aa0a0a0a0
abbrev s53Goal : Nat := sGoal &&& s53Mask
abbrev s53StockWords : List Nat := projectDAGStock s53Mask sBase [2, 1, 3, 4, 5]
def s53Fact : (Nat × List Nat × Nat × Nat) := (s53Mask, s53StockWords, 5, s53Goal)
def s53Cuts : List (Nat × List Nat × Nat × Nat) := []
def s53Witnesses := unpackWitnesses s53StockWords [269837, 531975, 798215]
def s53Sample : (Nat × Nat) := (0x423b0a8e41a39148cc2a33038cc622b068ac0e2b0288c0a1f18874521d0387462170685c520f0a83c623b148ec4239108cc422b1888c52230388c2a1f0687c0e1f028740a170283c6239148e46233148ac42230a8741a1d0a85c0e170683c0e0f, 43)
def s53Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x92492479c713343 0x4028381c36292b2920251808101f081e000f 6 2 11 4 1 4
def s53Data : (Nat → Nat × Nat) := fun i => decodeNode 3 14 0x145039714a652812a01040f803c0078 i
def s53Tags := dagTraceTags s53Mask 43 (dagTagBases s53StockWords 0x7fe01fe07c0fc3f3c3ee79c779f47bace7f8fdfece7801fe01f83f 0x490d5fc07c04a126120a5062132120a481210012002b6f2a03f83f 43) 4 s53Data
def s53States := dagTrace s53Mask s53StockWords 4 s53Data
def s53Check := dagCheckNode s53Mask s53Goal none (dagKnownCloses s53Goal s53Cuts) 9 s53States emptyMoves s53Links s53Sample s53Tags
def s53RootAt (token : Nat) : Bool := let s := rootState s53StockWords 4 token; !dagAllowedRoot s53Witnesses s.2.1 || dagLocal s53Mask s53Goal none (dagKnownCloses s53Goal s53Cuts) s || dagRef 9 s53States emptyMoves s53Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53RootBlock0 : treeBlock 0 32 s53RootAt = true := by decide +kernel
theorem s53Roots : dagCheckRoots s53Mask s53Goal none (dagKnownCloses s53Goal s53Cuts) s53Witnesses (dagRef 9 s53States emptyMoves s53Links 0) s53StockWords 4 = true := s53RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53B0 : treeBlock 0 9 s53Check = true := by decide +kernel
theorem s53Blocks : treeBlock 0 9 s53Check = true := s53B0
theorem s53Known : Known s53Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Stock : Lower s53Mask s53StockWords s53Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s53Mask s53Goal) _ _ _ s53Known _ s53Roots s53Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s53StockWords; decide +kernel
  · decide +kernel
  · simp only [s53Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s54Mask : Nat := 0xaa00aa0000aa00aa
abbrev s54Goal : Nat := sGoal &&& s54Mask
abbrev s54StockWords : List Nat := projectDAGStock s54Mask sBase [1, 2, 4, 3]
def s54Fact : (Nat × List Nat × Nat × Nat) := (s54Mask, s54StockWords, 6, s54Goal)
def s54Cuts : List (Nat × List Nat × Nat × Nat) := []
def s54Witnesses := unpackWitnesses s54StockWords [11797, 273939, 536071, 808451]
def s54Sample : (Nat × Nat) := (0x148fc2a3f098fc0e3f088f40a3d088ec063b0a8e42639008e40a2f018bc2a2d038b4022d098ac0e2b008ac0217148f42a3d148ec263b088e4522f038bc0a2d018ac22170285c0617148e4522d148ac2a170985c0e17, 38)
def s54Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x2b0560ac1582b0560ac1582b0560ac1582b0560ac1582b0541a0530a604a18c508a00be17c0f05c1342642c0570ac1580a841a001 0x540212198230304463884070a804206303e06078ca0e8081c31838c5054020db181a3303205060070b80c173282c01858c70a8041492d27258498ac8b13906211ec4038cac69938c31f1663628c54498a0802b0e04e1807c280d840130601e0802408040000f 11 5 12 6 1 6
def s54Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x6613030998e480724c60f030799438041cc50c6304998240a100388328318e10020525a192c0b158589c2c421620099584c9c263e131b098a84c5020561027080f8406c2026100f080484020201e0 i
def s54Tags := dagTraceTags s54Mask 38 (dagTagBases s54StockWords 0xffffeff8e3ff807e1e7fc1f1c775fcc63cdbcf 0x80000a40e1ab12161065496443214c52b04a43 38) 5 s54Data
def s54States := dagTrace s54Mask s54StockWords 5 s54Data
def s54Check := dagCheckNode s54Mask s54Goal none (dagKnownCloses s54Goal s54Cuts) 37 s54States emptyMoves s54Links s54Sample s54Tags
def s54RootAt (token : Nat) : Bool := let s := rootState s54StockWords 5 token; !dagAllowedRoot s54Witnesses s.2.1 || dagLocal s54Mask s54Goal none (dagKnownCloses s54Goal s54Cuts) s || dagRef 37 s54States emptyMoves s54Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s54RootBlock0 : treeBlock 0 16 s54RootAt = true := by decide +kernel
theorem s54Roots : dagCheckRoots s54Mask s54Goal none (dagKnownCloses s54Goal s54Cuts) s54Witnesses (dagRef 37 s54States emptyMoves s54Links 0) s54StockWords 5 = true := s54RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s54B0 : treeBlock 0 32 s54Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s54B32 : treeBlock 32 5 s54Check = true := by decide +kernel
theorem s54Blocks : treeBlock 0 37 s54Check = true := (@treeBlock_merge 0 32 5 s54Check s54B0 s54B32)
theorem s54Known : Known s54Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s54Stock : Lower s54Mask s54StockWords s54Goal 6 := by
  apply lowerDag _ _ _ _ (emptyAutos s54Mask s54Goal) _ _ _ s54Known _ s54Roots s54Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s54StockWords; decide +kernel
  · decide +kernel
  · simp only [s54Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s55Mask : Nat := 0xaaaaaaaaaaaaaaaa
abbrev s55Goal : Nat := sGoal &&& s55Mask
abbrev s55StockWords : List Nat := projectDAGStock s55Mask sBase [1, 2, 3, 4, 5]
def s55Fact : (Nat × List Nat × Nat × Nat) := (s55Mask, s55StockWords, 8, s55Goal)
def s55Cuts : List (Nat × List Nat × Nat × Nat) := [s12Fact]
def s55Witnesses := unpackWitnesses s55StockWords [7693, 269835, 531975, 798215, 1066499]
def s55Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s55Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s55States := dagTrace s55Mask s55StockWords 7 s55Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Roots : dagCheckRoots s55Mask s55Goal none (dagKnownCloses s55Goal s55Cuts) s55Witnesses (dagRef 0 s55States emptyMoves s55Links 0) s55StockWords 7 = true := by decide +kernel
theorem s55Blocks : treeBlock 0 0 (dagCheckNode s55Mask s55Goal none (dagKnownCloses s55Goal s55Cuts) 0 s55States emptyMoves s55Links (0, 0) (fun _ => [])) = true := rfl
theorem s55Known : Known s55Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s12Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Stock : Lower s55Mask s55StockWords s55Goal 8 := by
  apply lowerDag _ _ _ _ (emptyAutos s55Mask s55Goal) _ _ _ s55Known _ s55Roots s55Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s55StockWords; decide +kernel
  · decide +kernel
  · simp only [s55Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s56Mask : Nat := 0x3333333333333333
abbrev s56Goal : Nat := sGoal &&& s56Mask
abbrev s56StockWords : List Nat := projectDAGStock s56Mask sBase [0, 2, 3, 4, 5]
def s56Fact : (Nat × List Nat × Nat × Nat) := (s56Mask, s56StockWords, 6, s56Goal)
def s56Cuts : List (Nat × List Nat × Nat × Nat) := [s10Fact]
def s56Witnesses := unpackWitnesses s56StockWords [12824, 285225, 537105, 799241, 1071629]
def s56Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s56Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s56States := dagTrace s56Mask s56StockWords 5 s56Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Roots : dagCheckRoots s56Mask s56Goal none (dagKnownCloses s56Goal s56Cuts) s56Witnesses (dagRef 0 s56States emptyMoves s56Links 0) s56StockWords 5 = true := by decide +kernel
theorem s56Blocks : treeBlock 0 0 (dagCheckNode s56Mask s56Goal none (dagKnownCloses s56Goal s56Cuts) 0 s56States emptyMoves s56Links (0, 0) (fun _ => [])) = true := rfl
theorem s56Known : Known s56Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s10Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Stock : Lower s56Mask s56StockWords s56Goal 6 := by
  apply lowerDag _ _ _ _ (emptyAutos s56Mask s56Goal) _ _ _ s56Known _ s56Roots s56Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s56StockWords; decide +kernel
  · decide +kernel
  · simp only [s56Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s57Mask : Nat := 0xcccccccccccccccc
abbrev s57Goal : Nat := sGoal &&& s57Mask
abbrev s57StockWords : List Nat := projectDAGStock s57Mask sBase [0, 2, 3, 4, 5]
def s57Fact : (Nat × List Nat × Nat × Nat) := (s57Mask, s57StockWords, 7, s57Goal)
def s57Cuts : List (Nat × List Nat × Nat × Nat) := [s11Fact, s22Fact, s19Fact, s20Fact]
def s57Witnesses := unpackWitnesses s57StockWords [13850, 269322, 531462, 797702, 1066499]
def s57Sample : (Nat × Nat) := (0x50b80c2e1d0ac442b050ac062b1109c0c270189c6426150980e260109864231508c26230588c0e230108c341f0987c161f0387c741e09078141e03078741b0906c141b0186c24170305c0617190583416098580e1601058140f0303c060f15038340e058380e0e01038743e1d0ec6436190cc2633150b8542b058ac0e27110980c261108c06230d078341b0986c161b0985c0e17090580c160583c0e0f050380c0e, 72)
def s57Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x244891224488300781 0x800c3c96198acac40432b198f88c542628001f 7 3 12 4 1 5
def s57Data : (Nat → Nat × Nat) := fun i => decodeNode 2 14 0x3392c58ad6204cad31f4c55314407c i
def s57Tags := dagTraceTags s57Mask 72 (dagTagBases s57StockWords 0xffffe0000001fff00000001ffffe01f00ff0fc001ffe01ff8e0f0fc3f81fe1ffff49c8ff3f87fe1fc1c0b737cc 0x326601102021eca000204519993811f00ea0a822955411398e0d0a4110422084840140550491ce024c4c1313cc 72) 6 s57Data
def s57States := dagTrace s57Mask s57StockWords 6 s57Data
def s57Check := dagCheckNode s57Mask s57Goal none (dagKnownCloses s57Goal s57Cuts) 9 s57States emptyMoves s57Links s57Sample s57Tags
def s57RootAt (token : Nat) : Bool := let s := rootState s57StockWords 6 token; !dagAllowedRoot s57Witnesses s.2.1 || dagLocal s57Mask s57Goal none (dagKnownCloses s57Goal s57Cuts) s || dagRef 9 s57States emptyMoves s57Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57RootBlock0 : treeBlock 0 32 s57RootAt = true := by decide +kernel
theorem s57Roots : dagCheckRoots s57Mask s57Goal none (dagKnownCloses s57Goal s57Cuts) s57Witnesses (dagRef 9 s57States emptyMoves s57Links 0) s57StockWords 6 = true := s57RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57B0 : treeBlock 0 9 s57Check = true := by decide +kernel
theorem s57Blocks : treeBlock 0 9 s57Check = true := s57B0
theorem s57Known : Known s57Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s20Stock) s19Stock) s22Stock) s11Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57Stock : Lower s57Mask s57StockWords s57Goal 7 := by
  apply lowerDag _ _ _ _ (emptyAutos s57Mask s57Goal) _ _ _ s57Known _ s57Roots s57Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s57StockWords; decide +kernel
  · decide +kernel
  · simp only [s57Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s58Mask : Nat := 0xf0f0f0f0f0f0f0f0
abbrev s58Goal : Nat := sGoal &&& s58Mask
abbrev s58StockWords : List Nat := projectDAGStock s58Mask sBase [0, 1, 3, 4, 5]
def s58Fact : (Nat × List Nat × Nat × Nat) := (s58Mask, s58StockWords, 8, s58Goal)
def s58Cuts : List (Nat × List Nat × Nat × Nat) := [s12Fact]
def s58Witnesses := unpackWitnesses s58StockWords [14876, 269324, 531462, 797702, 1068038]
def s58Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s58Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s58States := dagTrace s58Mask s58StockWords 7 s58Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s58Roots : dagCheckRoots s58Mask s58Goal none (dagKnownCloses s58Goal s58Cuts) s58Witnesses (dagRef 0 s58States emptyMoves s58Links 0) s58StockWords 7 = true := by decide +kernel
theorem s58Blocks : treeBlock 0 0 (dagCheckNode s58Mask s58Goal none (dagKnownCloses s58Goal s58Cuts) 0 s58States emptyMoves s58Links (0, 0) (fun _ => [])) = true := rfl
theorem s58Known : Known s58Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s12Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s58Stock : Lower s58Mask s58StockWords s58Goal 8 := by
  apply lowerDag _ _ _ _ (emptyAutos s58Mask s58Goal) _ _ _ s58Known _ s58Roots s58Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s58StockWords; decide +kernel
  · decide +kernel
  · simp only [s58Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s59Mask : Nat := 0xff00ff00ff00ff
abbrev s59Goal : Nat := sGoal &&& s59Mask
abbrev s59StockWords : List Nat := projectDAGStock s59Mask sBase [0, 1, 2, 4, 5]
def s59Fact : (Nat × List Nat × Nat × Nat) := (s59Mask, s59StockWords, 7, s59Goal)
def s59Cuts : List (Nat × List Nat × Nat × Nat) := [s13Fact, s23Fact, s25Fact, s27Fact, s19Fact]
def s59Witnesses := unpackWitnesses s59StockWords [17954, 273428, 535570, 797702, 1066499]
def s59Sample : (Nat × Nat) := (0x90d80c36180d44835108d42835088d40a35180cc4433108cc2433088cc06331209c44271089c0c270289c06271a09864261289840260389808260109864231888c4a231008c26230388c04230088c28170905c22170305c0a170185c6816190582a16098582016038580816010586836190d86835188d44a350a8d46433188cc26331289c0e271209844260309844231088c06230a85c26170385c2816090580c16, 72)
def s59Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x119 0x71401f 3 1 10 1 1 3
def s59Data : (Nat → Nat × Nat) := fun i => decodeNode 1 11 0x31483e i
def s59Tags := dagTraceTags s59Mask 72 (dagTagBases s59StockWords 0xffffffffe0007fffc0fffc00001fffffc03fff03ffe01ffffe3e3fc0ffffffffffe1ffff3ffff01fff801ff1f8 0x38e38f1e00607dad80a6980c191c7c7bc03655026ac49353563a2dc05554b1caaaa1575b0b2cb28da59a0ef0f8 72) 6 s59Data
def s59States := dagTrace s59Mask s59StockWords 6 s59Data
def s59Check := dagCheckNode s59Mask s59Goal none (dagKnownCloses s59Goal s59Cuts) 2 s59States emptyMoves s59Links s59Sample s59Tags
def s59RootAt (token : Nat) : Bool := let s := rootState s59StockWords 6 token; !dagAllowedRoot s59Witnesses s.2.1 || dagLocal s59Mask s59Goal none (dagKnownCloses s59Goal s59Cuts) s || dagRef 2 s59States emptyMoves s59Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s59RootBlock0 : treeBlock 0 32 s59RootAt = true := by decide +kernel
theorem s59Roots : dagCheckRoots s59Mask s59Goal none (dagKnownCloses s59Goal s59Cuts) s59Witnesses (dagRef 2 s59States emptyMoves s59Links 0) s59StockWords 6 = true := s59RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s59B0 : treeBlock 0 2 s59Check = true := by decide +kernel
theorem s59Blocks : treeBlock 0 2 s59Check = true := s59B0
theorem s59Known : Known s59Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s19Stock) s27Stock) s25Stock) s23Stock) s13Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s59Stock : Lower s59Mask s59StockWords s59Goal 7 := by
  apply lowerDag _ _ _ _ (emptyAutos s59Mask s59Goal) _ _ _ s59Known _ s59Roots s59Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s59StockWords; decide +kernel
  · decide +kernel
  · simp only [s59Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s60Mask : Nat := 0xff00ff00ff00ff00
abbrev s60Goal : Nat := sGoal &&& s60Mask
abbrev s60StockWords : List Nat := projectDAGStock s60Mask sBase [0, 1, 2, 4, 5]
def s60Fact : (Nat × List Nat × Nat × Nat) := (s60Mask, s60StockWords, 6, s60Goal)
def s60Cuts : List (Nat × List Nat × Nat × Nat) := [s14Fact]
def s60Witnesses := unpackWitnesses s60StockWords [12824, 269324, 531466, 799241, 1070603]
def s60Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s60Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s60States := dagTrace s60Mask s60StockWords 5 s60Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60Roots : dagCheckRoots s60Mask s60Goal none (dagKnownCloses s60Goal s60Cuts) s60Witnesses (dagRef 0 s60States emptyMoves s60Links 0) s60StockWords 5 = true := by decide +kernel
theorem s60Blocks : treeBlock 0 0 (dagCheckNode s60Mask s60Goal none (dagKnownCloses s60Goal s60Cuts) 0 s60States emptyMoves s60Links (0, 0) (fun _ => [])) = true := rfl
theorem s60Known : Known s60Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s14Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60Stock : Lower s60Mask s60StockWords s60Goal 6 := by
  apply lowerDag _ _ _ _ (emptyAutos s60Mask s60Goal) _ _ _ s60Known _ s60Roots s60Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s60StockWords; decide +kernel
  · decide +kernel
  · simp only [s60Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s61Mask : Nat := 0xffff0000ffff
abbrev s61Goal : Nat := sGoal &&& s61Mask
abbrev s61StockWords : List Nat := projectDAGStock s61Mask sBase [0, 1, 2, 3, 5]
def s61Fact : (Nat × List Nat × Nat × Nat) := (s61Mask, s61StockWords, 7, s61Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s61Stock : Lower s61Mask s61StockWords s61Goal 7 := dagShiftLower (width := 64) gMove0 s59Stock (by decide +kernel)
def s62Mask : Nat := 0xffff0000ffff0000
abbrev s62Goal : Nat := sGoal &&& s62Mask
abbrev s62StockWords : List Nat := projectDAGStock s62Mask sBase [0, 1, 2, 3, 5]
def s62Fact : (Nat × List Nat × Nat × Nat) := (s62Mask, s62StockWords, 6, s62Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s62Stock : Lower s62Mask s62StockWords s62Goal 6 := dagShiftLower (width := 64) gMove0 s60Stock (by decide +kernel)
def s63Mask : Nat := 0xffffffff00000000
abbrev s63Goal : Nat := sGoal &&& s63Mask
abbrev s63StockWords : List Nat := projectDAGStock s63Mask sBase [0, 1, 2, 3, 4]
def s63Fact : (Nat × List Nat × Nat × Nat) := (s63Mask, s63StockWords, 8, s63Goal)
def s63Cuts : List (Nat × List Nat × Nat × Nat) := [s17Fact, s21Fact, s27Fact, s28Fact, s29Fact, s30Fact]
def s63Witnesses := unpackWitnesses s63StockWords [17954, 280097, 543778, 809509, 1075749]
def s63Sample : (Nat × Nat) := (0x128dc78361d0d86036120d844361e0d46035120d442351d0cc6033110cc4233160bc542f148bc4a2f1e0b8742e140b8482e110b8782d140b4482d108b4742b140ac442b108ac48271109c42271a09864261609854261289840261908c62231508c52231288c40231e0f8743e1e0f4743b1c0e46239148e46836190d86835188d44a35190cc6233160b8542e160b4522d128b4542b148ac4a271209844261108c4223, 72)
def s63Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x1d03a0731e61c8790711e21c0780700e01c0380700e01c0380700e01c0380700dc5b83706e0d85b03516a0d41a83506a0d41a0b31660c8590320640c4580b005e2b8568ac1580b01602c0580b01602934c68ccf65b3af7568958f39772683580e001 0x4531c450244401c440243f3303b326433303a3264233c3e330433304101c423304001c413344032a3f3303d01c3e3303c01c3d3343c32a3b33c3901c3a3303801c393403833437c383492c2d635276201d3311231437c383392c31635266202433111314306412c6352333d1c3313601e3500e34c383392c2f6352b62925620223311b32510314320093192c306212f6202e0311a0251601b0f0082dc382c6212b620210312a0251501b0e0082992c2003d190312802527c382692c256201f331183250d31424c382392d2292c216352062b1f6201e01e1dc381c92d1b92c1a6351962b186201701e16641156351401e1300812c381192c106200f3350e3290d3140cc380b92c0a6210962008335073290631f0531404031030250201b010080001f 11 4 12 7 1 5
def s63Data : (Nat → Nat × Nat) := fun i => decodeNode 7 19 0x9210123e3304466084cd0f9951f3303666068cd0c1951833c2e66058d00a99a15c381803c2c0385e1c0a92c140122a4b04b108962012062270e04310886201004a224b0381287c380d25819880361c0592d0b258158d42b15856200a03c170e024968492c08c6a118ac23100401e08c820d8d4180f03008078700a4b01310023350465208c50161c0192c02c4205880099a813290263e04c500818810250203604020080f80 i
def s63Tags := dagTraceTags s63Mask 72 (dagTagBases s63StockWords 0xfffc00000003fff0000003fffe0003f80fe0ffc3ffe1ff0387cf9cfc3ffe1fffff463c7f83ffc1ffc0fcf9f3f3 0x7330311030c3f7b0006223b9980c33e80f60ca8265412a0a854a982429121494a14224468044c022425818d1b1 72) 7 s63Data
def s63States := dagTrace s63Mask s63StockWords 7 s63Data
def s63Check := dagCheckNode s63Mask s63Goal none (dagKnownCloses s63Goal s63Cuts) 70 s63States emptyMoves s63Links s63Sample s63Tags
def s63RootAt (token : Nat) : Bool := let s := rootState s63StockWords 7 token; !dagAllowedRoot s63Witnesses s.2.1 || dagLocal s63Mask s63Goal none (dagKnownCloses s63Goal s63Cuts) s || dagRef 70 s63States emptyMoves s63Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s63RootBlock0 : treeBlock 0 32 s63RootAt = true := by decide +kernel
theorem s63Roots : dagCheckRoots s63Mask s63Goal none (dagKnownCloses s63Goal s63Cuts) s63Witnesses (dagRef 70 s63States emptyMoves s63Links 0) s63StockWords 7 = true := s63RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s63B0 : treeBlock 0 32 s63Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s63B32 : treeBlock 32 32 s63Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s63B64 : treeBlock 64 6 s63Check = true := by decide +kernel
theorem s63Blocks : treeBlock 0 70 s63Check = true := (@treeBlock_merge 0 32 38 s63Check s63B0 (@treeBlock_merge 32 32 6 s63Check s63B32 s63B64))
theorem s63Known : Known s63Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s30Stock) s29Stock) s28Stock) s27Stock) s21Stock) s17Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s63Stock : Lower s63Mask s63StockWords s63Goal 8 := by
  apply lowerDag _ _ _ _ (emptyAutos s63Mask s63Goal) _ _ _ s63Known _ s63Roots s63Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s63StockWords; decide +kernel
  · decide +kernel
  · simp only [s63Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s64Mask : Nat := 0xaa55aa55aa55aa55
abbrev s64Goal : Nat := sGoal &&& s64Mask
abbrev s64StockWords : List Nat := projectDAGStock s64Mask sBase [1, 2, 0, 4, 5]
def s64Fact : (Nat × List Nat × Nat × Nat) := (s64Mask, s64StockWords, 8, s64Goal)
def s64Cuts : List (Nat × List Nat × Nat × Nat) := [s39Fact, s14Fact, s37Fact, s38Fact, s40Fact, s41Fact]
def s64Witnesses := unpackWitnesses s64StockWords [7693, 269835, 531974, 797702, 1068038]
def s64Sample : (Nat × Nat) := (0x1806428190906400191805848161105800161483c080f0103c683d148f41a3d190ec523b058ec6039048e46036120d844360a0d82436030d8522f068bc162f120b4122d110ac122b1a0986426100980826010981a1f0587c281d04874241b0486c5219080641a190586468161905820160205804160483c0c0f148e46836190d8522d068b4522b058ac4826110980c2606874161b048642816090580c160683c160f, 72)
def s64Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xf8f8f8f8f8f8f8f8f1f0f0f0f0dbc3ab937b5c430f01 0x140344e4b1162028c513c3841880931448c50e019300351c3841880831434c68c01a3c020e62634c98c0262c020ac382588083141f0e0662014c6c43140c06c200f04020001f 8 3 12 5 1 5
def s64Data : (Nat → Nat × Nat) := fun i => decodeNode 4 16 0x34dc3873146c385620500846263326302630083c38262023142c381620131b1314101b100f1008101f0 i
def s64Tags := dagTraceTags s64Mask 72 (dagTagBases s64StockWords 0x1ffffff80003ff00ff1fff8007fff380fcf0ffe07f07fe0e78e30ffc1ffcff81fde79f0fe39ff3fe61fd9f5f 0x8e9b5c4ae01183d600e8125300c149c18018008da07506b60a78e344540aa89505252596222285924a42948b4d 72) 7 s64Data
def s64States := dagTrace s64Mask s64StockWords 7 s64Data
def s64Check := dagCheckNode s64Mask s64Goal none (dagKnownCloses s64Goal s64Cuts) 21 s64States emptyMoves s64Links s64Sample s64Tags
def s64RootAt (token : Nat) : Bool := let s := rootState s64StockWords 7 token; !dagAllowedRoot s64Witnesses s.2.1 || dagLocal s64Mask s64Goal none (dagKnownCloses s64Goal s64Cuts) s || dagRef 21 s64States emptyMoves s64Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64RootBlock0 : treeBlock 0 32 s64RootAt = true := by decide +kernel
theorem s64Roots : dagCheckRoots s64Mask s64Goal none (dagKnownCloses s64Goal s64Cuts) s64Witnesses (dagRef 21 s64States emptyMoves s64Links 0) s64StockWords 7 = true := s64RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64B0 : treeBlock 0 21 s64Check = true := by decide +kernel
theorem s64Blocks : treeBlock 0 21 s64Check = true := s64B0
theorem s64Known : Known s64Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s41Stock) s40Stock) s38Stock) s37Stock) s14Stock) s39Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Stock : Lower s64Mask s64StockWords s64Goal 8 := by
  apply lowerDag _ _ _ _ (emptyAutos s64Mask s64Goal) _ _ _ s64Known _ s64Roots s64Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s64StockWords; decide +kernel
  · decide +kernel
  · simp only [s64Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s65Mask : Nat := 0xaaaa5555aaaa5555
abbrev s65Goal : Nat := sGoal &&& s65Mask
abbrev s65StockWords : List Nat := projectDAGStock s65Mask sBase [1, 2, 3, 0, 5]
def s65Fact : (Nat × List Nat × Nat × Nat) := (s65Mask, s65StockWords, 8, s65Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Stock : Lower s65Mask s65StockWords s65Goal 8 := dagShiftLower (width := 64) gMove0 s64Stock (by decide +kernel)
def s66Mask : Nat := 0xcc33cc33cc33cc33
abbrev s66Goal : Nat := sGoal &&& s66Mask
abbrev s66StockWords : List Nat := projectDAGStock s66Mask sBase [0, 2, 1, 4, 5]
def s66Fact : (Nat × List Nat × Nat × Nat) := (s66Mask, s66StockWords, 8, s66Goal)
def s66Cuts : List (Nat × List Nat × Nat × Nat) := [s44Fact, s45Fact, s46Fact]
def s66Witnesses := unpackWitnesses s66StockWords [13850, 269322, 531460, 800267, 1070603]
def s66Sample : (Nat × Nat) := (0xa878201e05878081e1886c541b0a86c201b0086c540f1283c340f0a83c080f0083c740e12038280e02838000e1d0fc683e150f8343e188ec543b0d0ec163b180d44835108d42835088d40a35150bc4a2f058bc742e120b8142e1d0ac422b050ac341f0a87c161f1d078281e05078741b0886c141b0503c0a0f15038340e05838080e1d0f8743b1a0d46235128d42a35150b8542b058ac341e0d06c161b0583c140e, 72)
def s66Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x3d07a0f41e83d07a0f41e83d07a0f41e83d07a0f41e83c8f81f01e03c0780f01e03c0780ec5d83b0760ea3d0798f30e43c8388f01e01c0380700e01c0378ec3d81ac758683d01a0331651ca18cb10e20c0574ee85d0b47646c8581b0154ea8550aa1542a8550aa148e5bc8382ee9db23335ac9d8ed15822838c0e801 0x5833058330573305603055030540305193c5303c5203c4d930513285193c509304f0244d3284e93c4d9304c0244bc3c4a0304631a4bc3c490304531a4a93c499304431a48031470254693c459304402443334433404203c410304000c3cc382e92c106203f92c3b63d376313e629356253d329283253cc382d92c0f6203bc3d3a63535632396202c33d3831d1831937c3e366413563e34620293313331d163193203e310323001e2f01a2ec382d92c0e6202c93d1c626283322b32a183262a314299311b6262833e2732a16326263142593e2493d2393c2293221931209301f92c1a31a1e0261d0241c63e1b6321a62a193411833e1733516332153141403e130321202a1102610c380f92c0e6200dc380c9330b92c0a63309627086210762006333053270431f0331b02315013140001f 11 4 12 7 1 5
def s66Data : (Nat → Nat × Nat) := fun i => decodeNode 7 19 0x198483307e060fc0c1d8183a03c6e078d64f164982c02459278a24c1401228c3c452787e4c0f8189e0253d2786e4c0d8121b34030078580c0b0061692c1ac5234ca46e1c0cc3d16c6a2d880598e8bc3e14c82298f853100a31d1407c240c8480f0901a13870224b0449e8732a0e6281e4c4319f0632a0c6281a4f82c9e8593c0b264164c42c980592c0a04c140902b1f0463208c5410d04219f043350866410c50201f03032060540c0981e1c0292c04c400b0e00c998192c02c660589c0b10816200266604c9c098f8131b0262a04c50080f80 i
def s66Tags := dagTraceTags s66Mask 72 (dagTagBases s66StockWords 0xfffffe0003fe0ff800fffc01ff03f1cfffffff03ffffff0fff07fff0fff1f8fef930ffe08fff8fc7c1f6e 0xc618ece36c2423ec0cb194da9849b613d1824510b702db6dbb0ff922ce4055209044b00aaaa2092d84c248726 72) 7 s66Data
def s66States := dagTrace s66Mask s66StockWords 7 s66Data
def s66Check := dagCheckNode s66Mask s66Goal none (dagKnownCloses s66Goal s66Cuts) 89 s66States emptyMoves s66Links s66Sample s66Tags
def s66RootAt (token : Nat) : Bool := let s := rootState s66StockWords 7 token; !dagAllowedRoot s66Witnesses s.2.1 || dagLocal s66Mask s66Goal none (dagKnownCloses s66Goal s66Cuts) s || dagRef 89 s66States emptyMoves s66Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66RootBlock0 : treeBlock 0 32 s66RootAt = true := by decide +kernel
theorem s66Roots : dagCheckRoots s66Mask s66Goal none (dagKnownCloses s66Goal s66Cuts) s66Witnesses (dagRef 89 s66States emptyMoves s66Links 0) s66StockWords 7 = true := s66RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66B0 : treeBlock 0 32 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66B32 : treeBlock 32 32 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66B64 : treeBlock 64 25 s66Check = true := by decide +kernel
theorem s66Blocks : treeBlock 0 89 s66Check = true := (@treeBlock_merge 0 32 57 s66Check s66B0 (@treeBlock_merge 32 32 25 s66Check s66B32 s66B64))
theorem s66Known : Known s66Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s46Stock) s45Stock) s44Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Stock : Lower s66Mask s66StockWords s66Goal 8 := by
  apply lowerDag _ _ _ _ (emptyAutos s66Mask s66Goal) _ _ _ s66Known _ s66Roots s66Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s66StockWords; decide +kernel
  · decide +kernel
  · simp only [s66Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl | rfl | rfl <;> decide +kernel
def s67Mask : Nat := 0xcccc3333cccc3333
abbrev s67Goal : Nat := sGoal &&& s67Mask
abbrev s67StockWords : List Nat := projectDAGStock s67Mask sBase [0, 2, 3, 1, 5]
def s67Fact : (Nat × List Nat × Nat × Nat) := (s67Mask, s67StockWords, 8, s67Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s67Stock : Lower s67Mask s67StockWords s67Goal 8 := dagShiftLower (width := 64) gMove0 s66Stock (by decide +kernel)
def s68Mask : Nat := 0xf00ff00ff00ff00f
abbrev s68Goal : Nat := sGoal &&& s68Mask
abbrev s68StockWords : List Nat := projectDAGStock s68Mask sBase [0, 1, 2, 4, 5]
def s68Fact : (Nat × List Nat × Nat × Nat) := (s68Mask, s68StockWords, 7, s68Goal)
def s68Cuts : List (Nat × List Nat × Nat × Nat) := [s50Fact, s51Fact, s52Fact]
def s68Witnesses := unpackWitnesses s68StockWords [14876, 269324, 531458, 801293, 1066499]
def s68Sample : (Nat × Nat) := (0x9874201d00874580f0e03c260f0103c020f1e038440e09038060e00038783f190f8583e0e0f8623d160f4383d068f46033110cc4233090cc2233018cc582f068bc782e110b8182e1e0b4422d060b464231888c40230988c04230088c381f0987c1a1f1e078241e06078781d08874181d0603c060f16038380e06838040e1e0f8783d190cc6233098cc582e160b41a2d1108c42230188c381e0e0741a1d0683c180e, 72)
def s68Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x482412090482412081402010080401c4d1683403801 0x44cf1003c3e4f0e02434d00cc392f0e0a637258cc86211d880633714ccc431f0cc6c231504c50001f 9 4 12 5 1 5
def s68Data : (Nat → Nat × Nat) := fun i => decodeNode 4 16 0x33cb03cb93c502453404c391c38163716331621162013371333131f131b13151314101f0 i
def s68Tags := dagTraceTags s68Mask 72 (dagTagBases s68StockWords 0x7ffffff8000ffe0e007ffe0007fc0f81cfffff81fe07fffc71f1fff87ff1ffe3fbcf3ff047ff8fff1f07bee 0x10c76716dc0908f6c0cca6d4c49a6d84f8181885b81da05b6ec71f867202a213241128a0a51049684ab0921966 72) 6 s68Data
def s68States := dagTrace s68Mask s68StockWords 6 s68Data
def s68Check := dagCheckNode s68Mask s68Goal none (dagKnownCloses s68Goal s68Cuts) 18 s68States emptyMoves s68Links s68Sample s68Tags
def s68RootAt (token : Nat) : Bool := let s := rootState s68StockWords 6 token; !dagAllowedRoot s68Witnesses s.2.1 || dagLocal s68Mask s68Goal none (dagKnownCloses s68Goal s68Cuts) s || dagRef 18 s68States emptyMoves s68Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s68RootBlock0 : treeBlock 0 32 s68RootAt = true := by decide +kernel
theorem s68Roots : dagCheckRoots s68Mask s68Goal none (dagKnownCloses s68Goal s68Cuts) s68Witnesses (dagRef 18 s68States emptyMoves s68Links 0) s68StockWords 6 = true := s68RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s68B0 : treeBlock 0 18 s68Check = true := by decide +kernel
theorem s68Blocks : treeBlock 0 18 s68Check = true := s68B0
theorem s68Known : Known s68Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s52Stock) s51Stock) s50Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s68Stock : Lower s68Mask s68StockWords s68Goal 7 := by
  apply lowerDag _ _ _ _ (emptyAutos s68Mask s68Goal) _ _ _ s68Known _ s68Roots s68Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s68StockWords; decide +kernel
  · decide +kernel
  · simp only [s68Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl | rfl | rfl <;> decide +kernel
def s69Mask : Nat := 0xf0f00f0ff0f00f0f
abbrev s69Goal : Nat := sGoal &&& s69Mask
abbrev s69StockWords : List Nat := projectDAGStock s69Mask sBase [0, 1, 3, 2, 5]
def s69Fact : (Nat × List Nat × Nat × Nat) := (s69Mask, s69StockWords, 7, s69Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Stock : Lower s69Mask s69StockWords s69Goal 7 := dagShiftLower (width := 64) gMove0 s68Stock (by decide +kernel)
def s70Mask : Nat := 0xff00ff0000ff00ff
abbrev s70Goal : Nat := sGoal &&& s70Mask
abbrev s70StockWords : List Nat := projectDAGStock s70Mask sBase [0, 1, 2, 4, 3]
def s70Fact : (Nat × List Nat × Nat × Nat) := (s70Mask, s70StockWords, 7, s70Goal)
def s70Cuts : List (Nat × List Nat × Nat × Nat) := [s54Fact]
def s70Witnesses := unpackWitnesses s70StockWords [22058, 273428, 535570, 797702, 1070595]
def s70Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s70Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s70States := dagTrace s70Mask s70StockWords 6 s70Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s70Roots : dagCheckRoots s70Mask s70Goal none (dagKnownCloses s70Goal s70Cuts) s70Witnesses (dagRef 0 s70States emptyMoves s70Links 0) s70StockWords 6 = true := by decide +kernel
theorem s70Blocks : treeBlock 0 0 (dagCheckNode s70Mask s70Goal none (dagKnownCloses s70Goal s70Cuts) 0 s70States emptyMoves s70Links (0, 0) (fun _ => [])) = true := rfl
theorem s70Known : Known s70Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s54Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s70Stock : Lower s70Mask s70StockWords s70Goal 7 := by
  apply lowerDag _ _ _ _ (emptyAutos s70Mask s70Goal) _ _ _ s70Known _ s70Roots s70Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s70StockWords; decide +kernel
  · decide +kernel
  · simp only [s70Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s71Mask : Nat := 0x6666666666666666
abbrev s71Goal : Nat := sGoal &&& s71Mask
abbrev s71StockWords : List Nat := projectDAGStock s71Mask sBase [0, 1, 2, 3, 4, 5]
def s71Fact : (Nat × List Nat × Nat × Nat) := (s71Mask, s71StockWords, 9, s71Goal)
def s71Cuts : List (Nat × List Nat × Nat × Nat) := [s31Fact, s34Fact, s35Fact, s10Fact, s32Fact, s33Fact]
def s71Witnesses := unpackWitnesses s71StockWords [531466, 793606, 1059846, 1330182]
def s71MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := [(gMove0, gSel0, gInv0)]
def s71Moves := dagMoves s71MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s71Autos : DagMovesOK s71Mask s71Goal 64 s71Moves := dagMovesOfCheck (by decide +kernel)
def s71Sample : (Nat × Nat) := (0x150f8343e188f4523d128f42a3d068f47439108e42239048e47436110d82436030d84235088d40a351d0b8442e050b80c2e108b4122d028b46426150984a2601098741e09078141e03078221d048740a1d1886452190d0642a190686402191905834160a858041615038340e06838040e1d0f86239148e46436188d44a350a8d4542e148b44a2d068b4442603098341e0a8741a1d088641219090580c16050380c0e, 72)
def s71Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xa5c14b82960d2c0a5434a06930d260a4c149829305241a44348829105220a44148829105220a38746868d05143a243430e850d0249fc53e8a7d04fa09f413e827d04fa09f413e827d04fa09f413d0e790cec39d4338926f14de09bc137826f04da29ac535826b04d609a4534066804d009a0133866704ce09983320a630cc6098c131826304c6098c131826304c6098c131826304c6098c13182620cc4098432f8a5e0cbc097812f025e04bc097812f02592cb0196012b0a50349e1930726024c04980930126024634844904320063e147c08f811f023e047828f011d0a390c7018e011b8637046e08d831b0236046a18d031a0234046618cc1188a300c6008b091602263446388831086194432086410c82190432086410c82180c3008509090a1204240848107120c141428281048607140e08183028605040a081410282040c06180450005fa33f217e40fc81f903ee27dc0f991f303e607cc0f889ef13de07b44f681ed03da07b40f589ea0bd217a40f389e703ce07982f301e603cc07942f205e403c8078c2f181e113c017800ee11dc03b617644ec81d903b0175c2eb05d413a617482e695cd039a07340e681cb1396071c8e381c7038e07144e189c3038417080e101c2038026fc2df05be037826f00de01bc037806f00de01bc037806f00de01bc037806f00de01bc037806ec2dd81bb037606e82dd01ad6b372658ac7218262df35a4caf2d564296b510e9c31323258648568e91163a10e3eda7b14ef39c2e35966894c65976b2d4c5798ac193ce245a46908540eee1b54350c5f58b26148e259c462882509f40ac80390003 0x13a6304e8cd1393184e98c1396284e58d13693c4e0cd1323244dcca1343314e0c95370264cd8f136c3ccb40f12d0304c0c913693c4d58d1343344bcc91359404b8c61349404cd8c132930cb00c12c0244c18f12f63c4c98c1313284c58d12f9304c00f32b0304ac0912fc404b98a12d93c4b0c912d93c4acc912b63c4b18c12b9364a98c12a9304a98c1293284a58d1286304a24c12863049cca12763449b0f121948444c930703c41c0c1259304818f51031a47d8f526631490ca52332843cc692503249250123634474cf52232547f0f121948434c9120048c180f10603047fd311e634474cd10c32442d8c10a6304700f30503046d8f0df03c464cd30303046a4f11a9484658d11833045d8c11763c45590113340458c71126344570e11492c44ccc51231443e4c10d6484458f11003cc080c10202443f1010c648438ca10b94842a4f30bc39c2b0e10d9374324cd0b92d42a4b3010324040990933042710308334420100df01037c0f1080304198f50763140cca50231a41b109013244158d10401c40e4d1029364058f100034400090ff9303fa4c0fd9303e98f0ffc403ff0e0fe92c3e4cc4fd3253d8c50fc01d3f18d0fbc383d64b0fbc383de4c4f492c3ad880f99303e98f0f9c403e0ca0f7c383b0c96f5c383d64b0f66243da4d0f5c383d24b0f33303c98c0f263c3c0d00ee0403c4070ed3343c30e0ef92c3b8cc4ed3143b24f2ecc383b24b0eb92c3aa4c0e99303a24c0e663c37cc50eac403ab0e0e992c394cc4e8325388c50e7c383864b0e7c3838e4c4e092c379880e59303998f0e5c40390ca0e3c38b870e0e192c389890e29343870e0e092c37c0f0de92cb53d10d4c383264b2c0642add8f8c06362dd8c8b1626aa8d0aa033e2a8cd8a0332250c98ddf443624c0d06493718f4c73412f8d02c5335af4cd0c53292f4ca0b031a36c0f8da03d3640f2a4031a740c0a4025274090d8c4033d924d7329358ca0af31a33a524bc6342b989a9f33e2a0cd0d50263180387100c353d10d3c383364f4c892cafd8dab66322b589aa9336a78cc893326348064d100db3bd16cdf4434310ccfc3f33b0e4cdc38b10d0ebb342ad4cf8c43372eccd8b53322b0c92a7042a8c0fe9c03e29c0d8a30332700c8cc642308cd4b933432cc74ca31ca6c0f8c9f44b230e0c892cae18dab46322e18a8b4626a94cda9a332294ca89a32631f108c6c38316508c464930d8c4c2625304d0a9903e303d10bfc382fa4d85592c2f58d8bc6202eccf4ba3252e4c64b83140b4020b7f442db0e0b563d2d1880b33362c8cd09201a2c7d12aec39ab70e0b09372be4ccae92d2b64b0ac63caaccd8ab32aa600c8980262abd10a9c382a1880a733d298c94a5314293108a3949288cf8963262841083001c283d109fc3927b0e09d9362718f49b63326988099337260c68970360b404a9633e258cca950422540d894f44a4f0e09392ca48cc892326a440d89102aa2b0e687c382424dc8d93322a4b48792c9f58cc7d6271e5882743379a8ccc7432b1a8c9c6431b243d108fc38a264b08c6242258808133d238cc4783141c80d6700291c0074320091800208df442324d08033d1dcc508b01d22bd1286c382264d87f63d1d98806f32922006887c3821a4b48592c1f98c67c6271d58827332b9a4c9c6331b0c4c545f31421009c8301b20803e7fc399fb0e0819372024cc7f92d1fa4b26e0379a00cc6e02b1a009c620191f7d107cc381eccd86c0291e804479c389da4b67592c1e18ac776271d9884756209accae673271acc7c6731b1d3d1073c381ca4d87192c1c18d86f6201b8cf46d3251b0c646b3140c00206af441a70e06863d19d880660361940d064f4498f0e06392c1898f2610361840aa5f92c1818ac5f6209630e654c3817a4dc5a9331624b45492c9298cc4a62711d882423378f0ccc4232b0f0c9c3631b17bd105dc3895e4b05962415d8804e33d170cc44631416c0c63a0250e8064320090bc0205af441664d04d33d114c5058f4494f0e0579361318f444620100ca45601a15403854c3814e4b45292c12d8c64962710d8824132b8ecc9c3531b0c4c542e31414409c5001b13c03e4cc3992f0e04e9371364cc4c92d12e4b23f0378e40cc3f02b0e409c4af441270e04833611f0e24492d90e4b04662b11589c4462110d8823d32b8e0c9c3d31f0e0c6c42f441070e0406200fccf43e3250f4c503cf440ef0e03a9360e58f4386200d0c68370360dbd1235c380d64b2343320d0c9a330360cc0aa31c380ca4dc3192c8c0cd83032a8ba4b02f62b0b98822d02b0b407c2cf448a70e628c380ae4dc2a9330a64b42892c09d8f62663309989c25620890cde23336888cc82432b08cca822326084c6a2003687c0ce1e0320800a81f0270780981d01b0700681bc388624b61792c0698ac1962706188417620058cc615327054c6c1431484c0ae1202704c07c1201b04403c040090400200fc388324b60b92c0398ac0d6270318840b620028cc609327024c6c0831481c0ae0602701c07c0601b01403c0400900c0200203f0040f80003d 15 5 12 9 1 6
def s71Data : (Nat → Nat × Nat) := fun i => decodeNode 9 21 0x3184d58d25e64b240269249e4825023f2811e6308f3184418d21e0790ec4086b144364f20ec6103936813183e98d1f2c60e663472b18b640c9b3280d86346b992b5e521a2090d1f4c6831a340cd1a0078cd63c644a43118d184660bf63c5d98e2db0e167258b33315998a2cd8f162078b1c40581942c24dd5b266ad92d56c962b710146060a26314f6212758d1380389c9344d49b2658f13204896c3846c96234c951ac688cc384331e20b1010265081c383fc9a1e30e0ed2587633039b1e1b8070d38706692c33198998c50cd2586392c3061c16a4b0b464a5ac3829b1e13f1009c6504ec382649a11b0e0892584403c19c960bfd1058c7a2c03e1601e8b00f0598802b329159940ac09855e8829c381480c8a40345388628c3f1461c8a30e050c842731d1398e09fd104d25826c4212e1c0965084ac922563112b12894d084be8824c381249b0918d848c402433d12192890c644862824f4411e1c08d8f446c40233361199a08fd104526e229331149688a4b044c782232a117a20870e042c402133d10992884c5043884209491019f08010841e881fc390fe1c07e4d83ec7a1f6330fb1007ccdc3e6341f0360f9990780d83de881d92c0e9930740a83be881bc380d99886fd10352681a01d0d7a20664d83203419c380c4968624b03004e1801b0c0078624dc2f2661792d0bc9605fd102d870163360b00885b0e02ac56156270ab108558802be8814c380a49b0524b028c6c146200a19e850c9428632143140a7a204f0e026c7a136200981b04c0d027e881292c0931e0480a824c561162008fa203f0e01e6620f03107fa203a4d01de880d9360680d0340381b8700c92d0649603009c180360c00f0649b82e4cc1725a0b92c05fa202b0e01466c0ac3804b1582589c12c420962004fa20230e010c400833d04192820c5011e8807c3803c9b01d8f40ec400703603fa201a4b00c64c0602a0349b8164b00a6540562b0231001007c09e880393701c9980e4b4072580363d01b1380d880066560332a0199300cc6806054030270181300c06c0603403c380131580989c04c420262001198808c6c046280201f0100d80803c0401002c3800b1580589c02c420162000998804c6c026280101f0080d80403c02012010080081f8000f80007a00 i
def s71Tags := dagTraceTags s71Mask 72 (dagTagBases s71StockWords 0xfffffff800003ffe00ffffc007fffc3f81fcffe03f87ffc3f879f3fe1ffffff03fe7ffcfc01e3c7f803fe4470f3fe1c3807fc01bb8f0 0xb99932740c223f74006554a0464b393681a8d33029252693a869520e0244909188819ac5c11e3c6f823764470f3ee1c3907dc89bb8f0 72) 8 s71Data
def s71States := dagTrace s71Mask s71StockWords 8 s71Data
def s71Check := dagCheckNode s71Mask s71Goal none (dagKnownCloses s71Goal s71Cuts) 315 s71States s71Moves s71Links s71Sample s71Tags
def s71RootAt (token : Nat) : Bool := let s := rootState s71StockWords 8 token; !dagAllowedRoot s71Witnesses s.2.1 || dagLocal s71Mask s71Goal none (dagKnownCloses s71Goal s71Cuts) s || dagRef 315 s71States s71Moves s71Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s71RootBlock0 : treeBlock 0 64 s71RootAt = true := by decide +kernel
theorem s71Roots : dagCheckRoots s71Mask s71Goal none (dagKnownCloses s71Goal s71Cuts) s71Witnesses (dagRef 315 s71States s71Moves s71Links 0) s71StockWords 8 = true := s71RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s71B0 : treeBlock 0 64 s71Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s71B64 : treeBlock 64 64 s71Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s71B128 : treeBlock 128 64 s71Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s71B192 : treeBlock 192 64 s71Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s71B256 : treeBlock 256 59 s71Check = true := by decide +kernel
theorem s71Blocks : treeBlock 0 315 s71Check = true := (@treeBlock_merge 0 128 187 s71Check (@treeBlock_merge 0 64 64 s71Check s71B0 s71B64) (@treeBlock_merge 128 64 123 s71Check s71B128 (@treeBlock_merge 192 64 59 s71Check s71B192 s71B256)))
theorem s71Known : Known s71Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s33Stock) s32Stock) s10Stock) s35Stock) s34Stock) s31Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s71Stock : Lower s71Mask s71StockWords s71Goal 9 := by
  apply lowerDag _ _ _ _ s71Autos _ _ _ s71Known _ s71Roots s71Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s71StockWords; decide +kernel
  · decide +kernel
  · simp only [s71Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s72Mask : Nat := 0x55555555aaaaaaaa
abbrev s72Goal : Nat := sGoal &&& s72Mask
abbrev s72StockWords : List Nat := projectDAGStock s72Mask sBase [0, 1, 2, 3, 4, 5]
def s72Fact : (Nat × List Nat × Nat × Nat) := (s72Mask, s72StockWords, 7, s72Goal)
def s72Cuts : List (Nat × List Nat × Nat × Nat) := [s43Fact]
def s72Witnesses := unpackWitnesses s72StockWords [269837, 531979, 794119, 1060359]
def s72Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s72Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s72States := dagTrace s72Mask s72StockWords 6 s72Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s72Roots : dagCheckRoots s72Mask s72Goal none (dagKnownCloses s72Goal s72Cuts) s72Witnesses (dagRef 0 s72States emptyMoves s72Links 0) s72StockWords 6 = true := by decide +kernel
theorem s72Blocks : treeBlock 0 0 (dagCheckNode s72Mask s72Goal none (dagKnownCloses s72Goal s72Cuts) 0 s72States emptyMoves s72Links (0, 0) (fun _ => [])) = true := rfl
theorem s72Known : Known s72Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s43Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s72Stock : Lower s72Mask s72StockWords s72Goal 7 := by
  apply lowerDag _ _ _ _ (emptyAutos s72Mask s72Goal) _ _ _ s72Known _ s72Roots s72Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s72StockWords; decide +kernel
  · decide +kernel
  · simp only [s72Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s73Mask : Nat := 0x33cc33cc33cc33cc
abbrev s73Goal : Nat := sGoal &&& s73Mask
abbrev s73StockWords : List Nat := projectDAGStock s73Mask sBase [1, 0, 2, 3, 4, 5]
def s73Fact : (Nat × List Nat × Nat × Nat) := (s73Mask, s73StockWords, 8, s73Goal)
def s73Cuts : List (Nat × List Nat × Nat × Nat) := [s47Fact, s48Fact, s49Fact, s19Fact]
def s73Witnesses := unpackWitnesses s73StockWords [274968, 535570, 1059846, 1328643]
def s73Sample : (Nat × Nat) := (0xe0f41a3d1e0e450390c0e41239190dc2637038dc7836110d82436030d84433090cc06331e0b4502d060b4122d1109c0c270189c6426160980e260109864231488c26230388c04231e074301d06074121d1c06452190e06426190686410190905c0c170185c64160e05826160385804161e0f47039148e46436190cc2633160b4522d068b40e27110980c261108c06230e0741a1d0c06412190985c0e17090580c16, 72)
def s73Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xea0e81e61e60e60e41e40e40e40e40e40e40e40e40e40e40e40e40e40e40e40e40e40e40e40e40e40e40e40e40e40e40e40e40e40e40e40e40e40e40e40e40de3dc1dc0d25d20d20d20ce2ca2c62c60c41c21c20c01be1be0be0be0b83b23b20b20b01ae1ae0ac1ac0ac0a44a40a40a219c39639038e18e08e08648608417e37c17c07a17a07a0781761478270070003 0x5e6245d6285d634599345c6405b634586285a9315963e58636573255331955630563345563e5432a539345233451040500344f63c3b0344ec384c620483144ec384b620473144a6204d3343b6204cc384b92c4a620463144902848c384792c4631445c384392c4062045c384292c3f6204463443c384292c3e6203a0084101040c383f92c3e6203d0343c93c3b6293a31439f4438c383793e36937359363463f336373262b31629306252f6212e6202d33f2c3252b31b2a3142903f2803e270362601e2501b2401a2300f2200e21c382092c1f6331e62b046211d6201c3331b32b1a31f1931b1831517314160331501b1400f1300812c381192c106330f62b0e6210d6200c3330b31b0a314090330802b0701f0601b0500f04009030080203f0103e00037 12 5 12 7 1 6
def s73Data : (Nat → Nat × Nat) := fun i => decodeNode 7 19 0xc49798d2d320356346b262c98f9931b3232564668b98f969952d93458668b0101501a2963c4f87084cd0ee1c1892c30c40600a0ae1c1492c28628530e0931a11c381d25838040661c0b92c16c402c0d0549e086290a62813d101e1c0393e0726e0e4d81b1f8363706c560d8a41b128362106c400ccfc19928331b066280c0fc181f030360603c0c06c180d0300f0601c0f0e014960263304c560988011998232b0463e08c6c118a82314040660806c10078200805870064b00b198162b02c420588009998131b02628040cc08158101f020360403c0804810080207e000f8001b80 i
def s73Tags := dagTraceTags s73Mask 72 (dagTagBases s73StockWords 0xffffffff00003fff00ffff0000ffffff00fffc00f000ffc038e0f0c3f8ffe0f03fe4fccfff87fe1ffff83bf3fc03ff0fff003fc71f0f 0x3264c9988c043eca00ab528114cb273700aafc40f088fec238e0f0e0c8a4c2a292a0b4c54581124e158989715c03bf0f77013dc71f0f 72) 7 s73Data
def s73States := dagTrace s73Mask s73StockWords 7 s73Data
def s73Check := dagCheckNode s73Mask s73Goal none (dagKnownCloses s73Goal s73Cuts) 95 s73States emptyMoves s73Links s73Sample s73Tags
def s73RootAt (token : Nat) : Bool := let s := rootState s73StockWords 7 token; !dagAllowedRoot s73Witnesses s.2.1 || dagLocal s73Mask s73Goal none (dagKnownCloses s73Goal s73Cuts) s || dagRef 95 s73States emptyMoves s73Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s73RootBlock0 : treeBlock 0 64 s73RootAt = true := by decide +kernel
theorem s73Roots : dagCheckRoots s73Mask s73Goal none (dagKnownCloses s73Goal s73Cuts) s73Witnesses (dagRef 95 s73States emptyMoves s73Links 0) s73StockWords 7 = true := s73RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s73B0 : treeBlock 0 32 s73Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s73B32 : treeBlock 32 32 s73Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s73B64 : treeBlock 64 31 s73Check = true := by decide +kernel
theorem s73Blocks : treeBlock 0 95 s73Check = true := (@treeBlock_merge 0 32 63 s73Check s73B0 (@treeBlock_merge 32 32 31 s73Check s73B32 s73B64))
theorem s73Known : Known s73Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s19Stock) s49Stock) s48Stock) s47Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s73Stock : Lower s73Mask s73StockWords s73Goal 8 := by
  apply lowerDag _ _ _ _ (emptyAutos s73Mask s73Goal) _ _ _ s73Known _ s73Roots s73Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s73StockWords; decide +kernel
  · decide +kernel
  · simp only [s73Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s74Mask : Nat := 0x3333cccc3333cccc
abbrev s74Goal : Nat := sGoal &&& s74Mask
abbrev s74StockWords : List Nat := projectDAGStock s74Mask sBase [1, 0, 2, 3, 4, 5]
def s74Fact : (Nat × List Nat × Nat × Nat) := (s74Mask, s74StockWords, 8, s74Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s74Stock : Lower s74Mask s74StockWords s74Goal 8 := dagShiftLower (width := 64) gMove0 s73Stock (by decide +kernel)
def s75Mask : Nat := 0x33333333cccccccc
abbrev s75Goal : Nat := sGoal &&& s75Mask
abbrev s75StockWords : List Nat := projectDAGStock s75Mask sBase [1, 0, 2, 3, 4, 5]
def s75Fact : (Nat × List Nat × Nat × Nat) := (s75Mask, s75StockWords, 7, s75Goal)
def s75Cuts : List (Nat × List Nat × Nat × Nat) := [s21Fact, s22Fact]
def s75Witnesses := unpackWitnesses s75StockWords [275994, 531466, 793606, 1059846]
def s75MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := [(gMove0, gSel0, gInv0)]
def s75Moves := dagMoves s75MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s75Autos : DagMovesOK s75Mask s75Goal 64 s75Moves := dagMovesOfCheck (by decide +kernel)
def s75Sample : (Nat × Nat) := (0x1e038500e12038240e01838703d1a0f4623d160f4523d128f47839180e45039108e47835180d44835108d4782d140b4482d108b4341f0987c161f0387c781e09078141e03078241b0506c061b0905c0c170185c68160d05826160385804160503c0c0f0183c580e0d038160e03838040e1e0f47039188e452391a0d46235128d4582d148b44a2d0d078341b0986c161b0985c0e17090580c160583c0e0f050380c0e, 72)
def s75Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x941206404618c1182304608c1182304037c2f81f03a2702e01c0380700d09a0340680b102a002 0x1a930698c17930658f1833c5f1016c3c54cc14640ce4f13930ca4b1262044c510008b70e6cc383e4dce933364b4c92cad8dea6332d8aca6272588486209ccde63331ccac632714c7c431b0cc542314040f8001f 11 5 12 5 1 6
def s75Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x318618f206790c407e1e30cc18c80b930331008c50401029370c99864b43258162b0b13858842c40132b099384c7c26361315098a040f8003e0 i
def s75Tags := dagTraceTags s75Mask 72 (dagTagBases s75StockWords 0x7fffe0000003ff00007ffe1ffffc03f8ff0fffe1fffc03ffc7f0fffe1fffe3fffe3f8ff07ffffe1f8383ff7ccf80001ffffffc00fff 0xe7fffe1004043ff0009719919927023b0ea0c4d519548227346d0aa2b154321494a2d055096222e049898db3cc180001effbfbc00fff 72) 6 s75Data
def s75States := dagTrace s75Mask s75StockWords 6 s75Data
def s75Check := dagCheckNode s75Mask s75Goal none (dagKnownCloses s75Goal s75Cuts) 27 s75States s75Moves s75Links s75Sample s75Tags
def s75RootAt (token : Nat) : Bool := let s := rootState s75StockWords 6 token; !dagAllowedRoot s75Witnesses s.2.1 || dagLocal s75Mask s75Goal none (dagKnownCloses s75Goal s75Cuts) s || dagRef 27 s75States s75Moves s75Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s75RootBlock0 : treeBlock 0 64 s75RootAt = true := by decide +kernel
theorem s75Roots : dagCheckRoots s75Mask s75Goal none (dagKnownCloses s75Goal s75Cuts) s75Witnesses (dagRef 27 s75States s75Moves s75Links 0) s75StockWords 6 = true := s75RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s75B0 : treeBlock 0 27 s75Check = true := by decide +kernel
theorem s75Blocks : treeBlock 0 27 s75Check = true := s75B0
theorem s75Known : Known s75Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s22Stock) s21Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s75Stock : Lower s75Mask s75StockWords s75Goal 7 := by
  apply lowerDag _ _ _ _ s75Autos _ _ _ s75Known _ s75Roots s75Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s75StockWords; decide +kernel
  · decide +kernel
  · simp only [s75Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl | rfl <;> decide +kernel
def s76Mask : Nat := 0xf0f0f0ff0f0f0f0
abbrev s76Goal : Nat := sGoal &&& s76Mask
abbrev s76StockWords : List Nat := projectDAGStock s76Mask sBase [2, 0, 1, 3, 4, 5]
def s76Fact : (Nat × List Nat × Nat × Nat) := (s76Mask, s76StockWords, 8, s76Goal)
def s76Cuts : List (Nat × List Nat × Nat × Nat) := [s24Fact, s53Fact]
def s76Witnesses := unpackWitnesses s76StockWords [277020, 531468, 793606, 1059846]
def s76MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := [(gMove0, gSel0, gInv0)]
def s76Moves := dagMoves s76MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s76Autos : DagMovesOK s76Mask s76Goal 64 s76Moves := dagMovesOfCheck (by decide +kernel)
def s76Sample : (Nat × Nat) := (0x1c0ec643b188ec543b148ec7439180e45039108e47433180cc4433108cc742b140ac442b108ac64231888c54231488c40230388c381f0a87c1a1f0387c741e0a078181e03078281d060740a1d0a05c0c170285c64160e0582a160385808160603c0c0f0283c540e0e0381a0e03838080e1d0ec7039188e45239190cc6233150ac522b1108c42230e078381d0a8741a1d0a85c0e170a0580c160683c0e0f060380c0e, 72)
def s76Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x2f01780bb0dd82e83740ba05d02e81740ba05d02e81740b815c02e016e1b41d986c83602af0d706b05561ab05582ac1560ab0548aa41520a905482a41520a905482a41520a905482a41520a905482a41520a905482a41520a905482a41520a905482a41501a805402a01500a70d28a9414a0a504e266472a49504a825032048e146863411628a0c5022810c486041120430017f0bf81e8af407623a09cc2e226c2b585ac0ce4660b285940c055d1ae056c2ac55602a85448a20500a4212008a32eb8cd40ec003 0x7893078630776406f0246e01a749307663c7533c7393074c4074c40730307233c719407193070324709406f63c6e33c6d33c6b0086c33c6b01066c41649326a63d606296933e6833d6733c5b3255901a66f4c639306503ce4f4c64c4c63c406294c5603c61c3c6094c5f3305e0305d64c5c6403b34c5bc4c5a34c58024d9c41599415831957011d3c385392c4c6205601a5503c546245493453c385292c516314b62048314d1c385192c4d62047008509304f0244e3344d63c340404cc38cb92c4b620463144a03549040c892c4862047331463144593045c4044c383f92c3d6203a0263300843c3c42330410304064039024bfc383f92c3c6203e0123200838024bdc383d92c3c6203701a3b008bac383a92c396203831937314360113500934008b392c3362032314b1c41aec39adc3831941309372f9332e92d2d92c2c641ab637aa6332b62b2a6272962128620a7333273272631b25314a4032240262301a2200e21c38a09379d92d9c92c206371f62b1e6271d6211c6201b3371a3319932b983271931f1831b1731516314950271501b1400f1300890c398fc3812937119331092d0f92c8e6378d6330e62b0d6270c6210b6208a3330a3270931b0831487033070270601b0501a0400f030080203f0103e0001f 13 5 12 7 1 6
def s76Data : (Nat → Nat × Nat) := fun i => decodeNode 7 19 0x31875640d6c799ccf33e2064030c86798e4c30ca06063cb467968cf1e19e360106cc7ac8cf9919eb233c65e98c40f18e2630c4061298c30f164a62c33058060b19315b202bc4c50698a2505218ca401148034880f10c9a1fc383b258764b0dc981a02434668658f0c61c176202e06a5c100b310143312862853100961c10c3c1e6603c0c07b200e92c18024324b04b10090080f25819880318c863140c0221802430040662008628125041c9b839330725a0e4b01b208362b06c4e0d8841b1003327066360cc5018130301a0601c0f0e0131b8262b04c4e098841310023370466208c7c118d82315046280806c1007820080526e064cc0c968192c02c560589c0b10816200264e04c6c098a0102702036040680807810080207e000f8000f80 i
def s76Tags := dagTraceTags s76Mask 72 (dagTagBases s76StockWords 0xfffffe0000003ff000fff801ffffc03f0ff0ff8781ffc03ffccf0ff87ffffe3fffe3f8ffffffffe1f8383ff7cc000001ffffffc00fff 0xfffffc1004043ff000e664619927023b0ea09d461954822734cd0a545552321494a2a0552888aae049898d53cc000003effbfbc00fff 72) 7 s76Data
def s76States := dagTrace s76Mask s76StockWords 7 s76Data
def s76Check := dagCheckNode s76Mask s76Goal none (dagKnownCloses s76Goal s76Cuts) 121 s76States s76Moves s76Links s76Sample s76Tags
def s76RootAt (token : Nat) : Bool := let s := rootState s76StockWords 7 token; !dagAllowedRoot s76Witnesses s.2.1 || dagLocal s76Mask s76Goal none (dagKnownCloses s76Goal s76Cuts) s || dagRef 121 s76States s76Moves s76Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s76RootBlock0 : treeBlock 0 64 s76RootAt = true := by decide +kernel
theorem s76Roots : dagCheckRoots s76Mask s76Goal none (dagKnownCloses s76Goal s76Cuts) s76Witnesses (dagRef 121 s76States s76Moves s76Links 0) s76StockWords 7 = true := s76RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s76B0 : treeBlock 0 32 s76Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s76B32 : treeBlock 32 32 s76Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s76B64 : treeBlock 64 32 s76Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s76B96 : treeBlock 96 25 s76Check = true := by decide +kernel
theorem s76Blocks : treeBlock 0 121 s76Check = true := (@treeBlock_merge 0 64 57 s76Check (@treeBlock_merge 0 32 32 s76Check s76B0 s76B32) (@treeBlock_merge 64 32 25 s76Check s76B64 s76B96))
theorem s76Known : Known s76Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s53Stock) s24Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s76Stock : Lower s76Mask s76StockWords s76Goal 8 := by
  apply lowerDag _ _ _ _ s76Autos _ _ _ s76Known _ s76Roots s76Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s76StockWords; decide +kernel
  · decide +kernel
  · simp only [s76Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl | rfl <;> decide +kernel
def s77Mask : Nat := 0xffffffffffffffff
abbrev s77Goal : Nat := sGoal &&& s77Mask
abbrev s77StockWords : List Nat := projectDAGStock s77Mask sBase [0, 1, 2, 3, 4, 5]
def s77Fact : (Nat × List Nat × Nat × Nat) := (s77Mask, s77StockWords, 11, s77Goal)
def s77Cuts : List (Nat × List Nat × Nat × Nat) := [s71Fact, s55Fact, s58Fact, s63Fact, s64Fact, s65Fact, s66Fact, s67Fact, s73Fact, s74Fact, s76Fact, s12Fact, s57Fact, s59Fact, s61Fact, s68Fact, s69Fact, s70Fact, s72Fact, s75Fact, s34Fact, s35Fact, s36Fact, s39Fact, s42Fact, s43Fact, s54Fact, s56Fact, s60Fact, s62Fact, s10Fact, s11Fact, s13Fact, s14Fact, s15Fact, s16Fact, s17Fact, s18Fact, s21Fact, s22Fact, s23Fact, s24Fact, s25Fact, s26Fact, s28Fact, s30Fact, s32Fact, s40Fact, s45Fact, s48Fact, s1Fact, s2Fact, s6Fact, s7Fact, s8Fact, s9Fact]
def s77Witnesses := unpackWitnesses s77StockWords [12824, 269324, 531466, 793606, 1059846, 1328643]
def s77MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := [(gMove0, gSel0, gInv0)]
def s77Moves := dagMoves s77MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Autos : DagMovesOK s77Mask s77Goal 64 s77Moves := dagMovesOfCheck (by decide +kernel)
def s77Sample : (Nat × Nat) := (0x603c140f0483c0c0f0283c060f16038540e0e038340e06838160e040380e0e02038040e1e0f8743e1e0f4743b1c0e46239148e46836190d86835188d44a350a8d46433188cc2633160b8542e160b4522d128b41a2d150ac522b058ac4a270389c4826110980c261108c42230188c381e0d078381d0a8741a1d0d06c261b0586c30190886412190a85c26170385c2816090580c160683c160f0383c180e050380c0e, 72)
def s77Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x3d807ae1f5c1eb07d607ac0f581eb03d607a82f501e987d117a01f3c3e68bcc0f961f283e487c7178a2f0c5e107c10f820f041df8bbf077e0ef83df03be07782eec3dd83ba0f740ee05dc03b807700ed85d913b207640eb89d703ad0f524e9c5d28ba5074a0e941d283a5074a0e941d283a5074a0e941d283a317460e845d083a107420e7c5ce8b9b17303e585ca87921f240e481c9039207240e481c9039207240e481c9039207240e481c887900f200e401c8038e171a1e303c5878a0f121e187c287840f080e101c2038026fc2dec7b82f6f0ede0dbc1b60f6a16cc4d889b1036206c21d803af875c1eb80d701ad0b5a06b40d605ac035806b00d509aa034d3e981d18da3034606863cfc99f073d0e781cec39d073a06740ce819c8739066c3cd059987320e602cb8596872d065a0cb4196832d065a0cb4196832d06581cb0196032c06580cb0195872a0e521c90b92031d3e381c6858d031a06302c5478a07130e203c34786070b0e0a6c1418283040e080c08580870106020c04180070005fe1bfc17f82ff05fe0bfc17f82fe0dfc0bf437e82fd05fa0bf037d86fa0df40be437a92f505ea0bd41798af305e60bc457882f105e20bc417882f105e20bc417882ef15de0bb837686ed05d62bac17582e915d20ba03730ae605cc0b9817302e50dc81b9017202e405c80b9017202e405c80b9017202e405c61b8837086e105c01b7c36f82df05b64b54d6a82d02d965af5d5c92b715645ab4b50369d1d324a6414b8a91351e2a345422682150029fc33f067d0cf249d49398a6f24dc19b4336066a14bcc96c72a9a521c9c490991d9e343c60489570f1e1c142c6854308920d240c7800cff09fc13f807dcafa89f503e817cc2f905f10bdc37b04f509e90bbcb760cea8dcf33907704ede91bc0b6c66cc6d699ac0b561698ad285a21b3866608c6ad8a1b00a5f46bc156a72cc458c6ad25590aaa45486a8094c2284a4f889f0136426a14d029909310a5e24a8a938d25123e647c08e891b1234145c68991130226040267d18e5a9b6a339a5cd4ac694a725603e647538dc7176227b83d9060d0a100d3801c8001 0x670648ce24d19b620332324660630cd24f197192334340658c48cd24f195192332c3c665278cb18f19849832e634660c50ca98f19731832c934654c68cb2501954a0326f48630648ca190193624316324648680c78cf58e19eb14319645878c48c618f624310630640680c88ca18d31eb2063161c634c180f58f7a431ec48639280c318c18d1a031cc4c614c48c6b13184192316c3c631290c418f98b315314934618c90c5250185324310c3c624c50c325218849e30e63461d280c219218661e30cf4c615268c218d183320306c4c608c40af0c958061e2fef485f9e90bebd217c61e2f6f486058a8ae0c917a7a42f2f485fd27abaa4b14831027c3145d1258a39881803102f233d56c64abfbd117849f2fc63f5f4c42be18817119fab43255ec63ebd0c6d4a18aa8c3145e527ab9bd114561c27a92c5e1878b60d257849e2ec6345ac692ab0c957761c2ec9405a8692aa8c657561e2e8c3c5d5e98babd117461c2886205cde88a1b0e1737a2284c385c5e90b63151543182e43285ad292b8a4f5533132e03355b8668b00c5141024ae0c4c5bd870b7250169324ada631548634a001256b7a42d8c54544c60b5c9616a4a02a06305a4680a7a4f14e49e2d092cd8d280b39881653206cac38599266b2a4b163496292620589258b218816361c2c492c581878b08121607a62be92c579290ae80715b61e2b4c3c550c94ae18ab4d1a0a9a335559294ada4f95a49e2a664a56466aab8cd14b18a2b2c4c561870aba5015661e2a2654559e98aaa4d15032a29e954539290a9b0f1514aa2a894854de98a825515231a29ec54539891a7bd174e7a22a2c4354187ea7b0e54e61c29a94852d878a601214b7a6294f4852927ba4a5014961c290c3c51d878a330f1487a6290f4451d870a318c54431028af4450d870a2bd114261c686f4450d870a224c144620286f44509870a099253f004282f485064b0a019013f61e27ef4c4f98789f3d313e7a227af444f5e889e18f5243101da31b30c6289830f13a4a4a4692c308c40990d248f18a25ec3c48925876189cd23109826204b98789d9881341a49d63253a46329d49432b7a225ac3c4ad87094252939325a706214dcc408b0d2cea192a6c31f4d4636688c54c018a258c3c4d1292748c993318a654f444a9870994941153259a06212fcc40528d29307a624292c2f8c40470c513101a260f444bd8709398fd2e319a5a631480c408a0cfd2c1999d031b33c62a5e8c50a401f91a00847d8705e24b08c31025693d4792589518f4bb31019c6212e8c4094bd111d61c1ca93333525a5ca4b08b31023892c2e0c408db0e0b7496252f4449587e8d30e11149f9c893333125a5b24b0a331f9146204658705aa4b11861c16892c2cd2588bb0e0b249624ec3c4a1290878d54e3192a4ef4c498c68870d54e2192a1a655384c6292bd110c3249c06312c4c40580c50af31015c62032c62a568c531f7a2e3af4448d88690b0fd1f61ca3ac38bd528778a4fcf549b9e293332925a5624b31c7a22489422acc4091c941227a263cc384812608f24b0aa3102432504818805498811f928636f444798845424b11d7a2238c3f46d8728d30e10a49fde8937bc126664a4b4a749623203f4600668b809d1461e21e9554592926f9898fe18a1440554540928a3d310e4aa9bc62644c66a890cd0fd18a1420554358aa6ea4c8fc310140355445e888631250a61c1b8932321259831907023201f662027c692448c511000f61b251c324a087bd3d0e7a5a1af45431e886d98c1081a0216328c29e888530e3073215fe64041cc6c7f98d3041a6212631420c4a839880c718a20cf44415870820d09031a0204c3840525880189cff31018c31427807a440022fc7a2df6f443f98867eb0fcfc61c9f6c383e927a7aa4b0f949e9e892c3ea4a07cbd10f83219ee6213d8c407ac940f47a21e2c383c1870798ca0f21941e32503c1e88771908ef31e9dc620b964a072bd10ed6271d92503a187871a558eb4a51d494837ccac6d0d34e91a55b034136066a6b0c50e87a61c4956378cac738cd4e619a1aa3143858ac6ea558d43101cb250391e88703128dc4a518a92c34cc4170bd16e07a21c6c4338987e70b0e4e061c1b6648b75e8b6e3d10df6219bcc3f3758726e30e0db4a41b4f4e365e886c3138d71a7188314b51e8b69bd10d66219aac3f35187269b0e2cd92819af44329870694940cf61e1a29493406934c0cf49819899ef4c33806466c940cc7a2192c3832129462a4c8cb4a7195250b25e8864b0e2c87a2190c38b1cc85631900c731b18c634b15e8862b0e2c4321188636af1e8b5cbd10c262197cc3f2f18725cb0e2af49f95e9332b12594b98fc97319d70f4430d284559880c2928182f44aed8705ea4c0bb49618063d2a8c405f8cf69519892a3252fa4a05eb100a9310179250adde885db108a84961740262e5e885c30fcb761c96cc382c527f5724cca749613a63fa58c67530cdcb501f9680332cc04e59006eb17a2162c38ac0c845818d8af92815cf442b4c84563d12ab61fd50c39a9d87055a4fcaa49b9529332a125a53a4b0a67a2148c3c288caa528d209c004148f4c284caa4d8020a04aa93431428de884fa5249d496132314a824a34fc940a27a7942f4b281e8a4fbd129e32613c640a506944a0cfa9d7a213ac38a4cc7c4998ca9a7a2d32f442718864db0fc9a61c932c38a4867c490cc89749612c92c260c424a9880941aa130f4e24469c4bc940967a212ac4224cc94480d0894324926620248628488c549018a518f45a2de8847b10c8e61f918c3922d87047c9408d49811d2502358804649408b7a2114c38224c7f44bd108961c5103402206693e3d16787a210cc431f987e3e30e47861c4d493f1a926633a4b255321c9e63f154c6e2798cc4931387c6210d4c41118cfc231998363149dde8843a5086631009031b0d06280d00208692810af4a211e893db0e07d4980f692c1bcc964198fc8231e8ca620184696408cfc8019e88e31b0f462a198c502b0258fe03d884062108094190040fd2501f588037192c643100c034b1186361e0c543218a05404b0600103e4942767a20f6c421b529631a4b05f32588a6270ecc42189880291a582e3141e80943c8098787a20eec3f1d98723ab0e06c49fcd29331892582f18fe5431bc9c633110c4e1d18843031005033f8886660b0c507401f8e60331c804e38806c70007cdaf459b1e8837b10c6e61f8dac391b18713599086b31b0ba34993467e268ccc4319285e3141aa4a034bd10683210b834b93067e1c8c542e18a0cef4499987f31b0e66261c0cc93f19526e3224cc634968c492c16cc7f2898de4b3198a262b12cc4e1c18842d3104bef45979e8830b10c6061f8bec391798702ea5265c49f8b893316d258211898373104b43439646852c0d06571a00b433716466c2c0cd45719a0ac31409c0931000fc2001982a0081564a02a3d10536250a4631144c402800c41400409f250139e8826a52c4c49f89692c12868409802049928490f4b915e8b223d104862588ec4311987e22b0e44461c08694a108c941b1882411a1c8034210466e200cd83f18a07d2508ede8b1d3d103d621878c3f0ed8721d30e23949f8729330e12581b99283631343e33f07c6661abd123461fc62c398c18701a24fc3349b8649330c525a1824b02f31fc5c6330b8c4e1698802619fc3c33307864f1600dc2c015c52f458a1e8815b10c2a61f852c390a18701399242631043a33e0746651281082501b04800808e4a0113d102162104064b07cc420f18801d1a503804206de890d30fe1761cc2cc3806927e0ca4dc1849982e92d0592580a8cfe1419bc26333050656098c9c127a2422c3f83987306b0e01149f82093703d2660724b40d49601863f82cc6605989c0a31001233f82066f038ccc0819580e327018636028c540418a00603f80806601009c0100400003f 15 5 13 9 1 6
def s77Data : (Nat → Nat × Nat) := fun i => decodeNode 9 22 0x12699a6206512798e49e630c5189318621281864a0614c817f6245f06817b1945c8c636f6245b18996b6265a92915d31556d28156314555279544a054de995149a544c6951626504c413d62a4dcc412f7a24b8c7f2e310cb8c412e18fcb86372e49ecb52792861c49d281277a2485871217a246c6511749ec558991461c44d28113318c4d8a91092c43d2810f1a043d2590c31042926704496410c410161c401259000243fde98fe4963d1290ee00e3b4c54eb49f3a5278e96263a1870e74a039de98e349a38d290e07a637cc68df621b7187edc61cb71870dc4a4364090d77a635927ad061c31de88be61c2f8c62be7a22dd880aa7a22a1870a892c288c80a27a6271e888e7a222cc7a883102124a083325a0cc428331020c63e8318da0d2928218a20a4a08001a1fde887e61c1f8c667e3189f86667e49e9f0c7a7c7a21d9290707a61bcc686f7a21b528467928199e886692819588065928191884647a218d87e6361c98d8706301f98c0666301398d29262024989e986119a984668617a217c03c5f7a7979e965e7a2979e885e1941758705c318968c4a5a310169e885961c164684591a016587058496160c4e583101618865761f95d8725761c15e4a0537a214cc865331094cc4053928149e88521941386504d928131e884c31e92cc404b6271264a0484a5121290481a5121e984719a91c66847928115e884562191187e4461c9118704462190d87e4361c90d870434a410de9c427a210989c421a71098864061f9018724061c1024a03e4a48f86923e7a60f40643c9280ede883b4a70ea4a03961c0e58703831b0e0c683861c0dcc6c374a10d64a0347a20d0c7a3419e8d24a0336200ce4a0326210c804c327a20c587e3161c8c58703101f8c4066310138c40363161c0c0c6c309280bde882f3210bde882e49f8b926e2e4998b925a2e4960b9e882d1a40b1e982b7a20a5e9e287a58a1e8a287a20a0c802861c09d8862561f8958722561c095e9c2092807de881f62107cc921e3100786281e18a8746281d92806a4a0196200664a0187a205d8701761c058668164a104a4a0117a5045e881131f844c7a1119f84467a1101e8464a0106200424a00f62103c0940f01303de880e61f8398720e61c03807e0e01983804e0e00d83801e0e62183587e0d61c8358700d31b0364a00c7a2030c840c7a202d27e0b49b82d2660b49682d2580b62182987e0a61c8298700a4a48292660a49602866e0a19b02866a0a19a0286280a928025e8809625024c620931002406209928021e88084a582127e084960206840892801d8960762181d87e0761c81d870074a501cc940719b81c66c0718a01e4a00662181987e0661c8198700649981925806325018c4c067a201527e0549b815266054968152580531f814c4e053100140560562181187e0461c81187004324810c400401b0100100492800de880362100cc960331080cc40031a500c084037a200927e0249b809266024968092580219f80865602193809e880149f80526e0149980525a01496004c7e01313804c400119f804656011938046360118a8046280101f80404e0100400407e00 i
def s77Tags := dagTraceTags s77Mask 72 (dagTagBases s77StockWords 0xffffffff8000000000ffff00007fffc0fffffe00ff807ff03fffffe1f8fc7c7c0fffffffd187c3ffe38ffffc003e7f3fe39ffe38 0x300fff6fb5b00000000c0fdef00007b6d80e3f8fa00f78076d0369aa6a158ac745c0b6d5555508542aea386db2c34063b1de18dbe38 72) 10 s77Data
def s77States := dagTrace s77Mask s77StockWords 10 s77Data
def s77Check := dagCheckNode s77Mask s77Goal none (dagKnownCloses s77Goal s77Cuts) 413 s77States s77Moves s77Links s77Sample s77Tags
def s77RootAt (token : Nat) : Bool := let s := rootState s77StockWords 10 token; !dagAllowedRoot s77Witnesses s.2.1 || dagLocal s77Mask s77Goal none (dagKnownCloses s77Goal s77Cuts) s || dagRef 413 s77States s77Moves s77Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77RootBlock0 : treeBlock 0 64 s77RootAt = true := by decide +kernel
theorem s77Roots : dagCheckRoots s77Mask s77Goal none (dagKnownCloses s77Goal s77Cuts) s77Witnesses (dagRef 413 s77States s77Moves s77Links 0) s77StockWords 10 = true := s77RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77B0 : treeBlock 0 64 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77B64 : treeBlock 64 64 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77B128 : treeBlock 128 64 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77B192 : treeBlock 192 64 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77B256 : treeBlock 256 64 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77B320 : treeBlock 320 64 s77Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77B384 : treeBlock 384 29 s77Check = true := by decide +kernel
theorem s77Blocks : treeBlock 0 413 s77Check = true := (@treeBlock_merge 0 192 221 s77Check (@treeBlock_merge 0 64 128 s77Check s77B0 (@treeBlock_merge 64 64 64 s77Check s77B64 s77B128)) (@treeBlock_merge 192 128 93 s77Check (@treeBlock_merge 192 64 64 s77Check s77B192 s77B256) (@treeBlock_merge 320 64 29 s77Check s77B320 s77B384)))
theorem s77Known : Known s77Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s9Stock) s8Stock) s7Stock) s6Stock) s2Stock) s1Stock) s48Stock) s45Stock) s40Stock) s32Stock) s30Stock) s28Stock) s26Stock) s25Stock) s24Stock) s23Stock) s22Stock) s21Stock) s18Stock) s17Stock) s16Stock) s15Stock) s14Stock) s13Stock) s11Stock) s10Stock) s62Stock) s60Stock) s56Stock) s54Stock) s43Stock) s42Stock) s39Stock) s36Stock) s35Stock) s34Stock) s75Stock) s72Stock) s70Stock) s69Stock) s68Stock) s61Stock) s59Stock) s57Stock) s12Stock) s76Stock) s74Stock) s73Stock) s67Stock) s66Stock) s65Stock) s64Stock) s63Stock) s58Stock) s55Stock) s71Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Stock : Lower s77Mask s77StockWords s77Goal 11 := by
  apply lowerDag _ _ _ _ s77Autos _ _ _ s77Known _ s77Roots s77Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s77StockWords; decide +kernel
  · decide +kernel
  · simp only [s77Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132488 * 2 ^ 32 + 3938500608) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) t → 11 ≤ t := by
  intro t h
  let raw : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
  let goal : BitVec 64 := 0xeae8e8c8eac0c000
  have root : Lower (fullMask 64) (raw.map BitVec.toNat) goal.toNat 11 := hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s77Stock
  exact hcsLower (n := 6) raw goal 11 _ (by decide +kernel) (by decide +kernel) root t h
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.and, [3, 4]⟩, ⟨.or, [5, 6]⟩, ⟨.and, [0, 7]⟩, ⟨.and, [1, 2]⟩, ⟨.or, [9, 8]⟩, ⟨.or, [3, 4]⟩, ⟨.and, [2, 11]⟩, ⟨.or, [6, 12]⟩, ⟨.and, [1, 5]⟩, ⟨.or, [14, 13]⟩, ⟨.and, [10, 15]⟩], 16⟩
theorem witness_eval : ∀ x : Fin 6 → Bool, witness.eval (List.ofFn x) = Nat.testBit (3941132488 * 2 ^ 32 + 3938500608) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0) := by
  let raw : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
  let goal : BitVec 64 := 0xeae8e8c8eac0c000
  exact hcsWitnessEval (n := 6) raw goal witness (fun x : Fin 6 → Bool => Nat.testBit (3941132488 * 2 ^ 32 + 3938500608) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) (by simp [witness, PEqualNP.MetaComplexity.FanInTwo]) (by decide +kernel) (by decide +kernel) (by decide +kernel)
end PEqualNP.Outside.L_meta_84993_aux

open PEqualNP.Outside.L_meta_84993_aux in
theorem PEqualNP.Outside.L_meta_84993 : (∀ s : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => Nat.testBit (3941132488 * 2 ^ 32 + 3938500608) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) s → ∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.Monotone2 C ∧ C.size ≤ s ∧ ∀ x : Fin 6 → Bool, C.eval (List.ofFn x) = Nat.testBit (3941132488 * 2 ^ 32 + 3938500608) (∑ i : Fin 6, if x i then 2 ^ (i : ℕ) else 0)) := by
  intro s hs
  exact ⟨witness, by simp [witness, PEqualNP.MetaComplexity.Monotone2], by simpa [witness, PEqualNP.CircuitLowerBounds.Circuit.size] using lower s hs, witness_eval⟩
