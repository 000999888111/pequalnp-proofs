import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96227__k12_aux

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

def full : ℕ := ((65535 * 18446744073709551616 + 18446744073709551615) * 18446744073709551616 + 18446744073709551615)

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

def rowM : ℕ := ((16 * 18446744073709551616 + 72075190519988480) * 18446744073709551616 + 1153203048319815681)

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

def moveStage0 : (List (Nat × Nat) × List (Nat × Nat)) := ([((12273903644374837845 * 18446744073709551616 + 12273903644374837845), 0), ((47851476196393130 * 18446744073709551616 + 47851476196393130), 7)], [((6124988953138320640 * 18446744073709551616 + 6124988953138320640), 7)])
def moveStage1 : (List (Nat × Nat) × List (Nat × Nat)) := ([((18446744069414584320 * 18446744073709551616 + 4294967295), 0), (0xffffffff00000000, 32)], [((4294967295 * 18446744073709551616 + 0), 32)])
def moveStage2 : (List (Nat × Nat) × List (Nat × Nat)) := ([((12297829381041378645 * 18446744073709551616 + 12297829381041378645), 0), ((2863311530 * 18446744073709551616 + 2863311530), 31)], [((6148914689804861440 * 18446744073709551616 + 6148914689804861440), 31)])
def moveStage3 : (List (Nat × Nat) × List (Nat × Nat)) := ([((18374966859414961920 * 18446744073709551616 + 71777214294589695), 0), (0xff00ff00ff00ff00, 56)], [((71777214294589695 * 18446744073709551616 + 0), 56)])
def moveStage4 : (List (Nat × Nat) × List (Nat × Nat)) := ([((12297829382473034410 * 18446744073709551616 + 6148914691236517205), 0), (0xaaaaaaaaaaaaaaaa, 63)], [((6148914691236517205 * 18446744073709551616 + 0), 63)])
def moveStage5 : (List (Nat × Nat) × List (Nat × Nat)) := ([((18374966855153418495 * 18446744073709551616 + 18374966855153418495), 0), ((4278255360 * 18446744073709551616 + 4278255360), 24)], [((71777214277877760 * 18446744073709551616 + 71777214277877760), 24)])
def moveStage6 : (List (Nat × Nat) × List (Nat × Nat)) := ([((11936128518282651045 * 18446744073709551616 + 11936128518282651045), 0), ((723401728380766730 * 18446744073709551616 + 723401728380766730), 3)], [((5787213827046133840 * 18446744073709551616 + 5787213827046133840), 3)])
def moveStage7 : (List (Nat × Nat) × List (Nat × Nat)) := ([((12297735558912431445 * 18446744073709551616 + 12297735558912431445), 0), ((187647121205930 * 18446744073709551616 + 187647121205930), 15)], [((6148820867675914240 * 18446744073709551616 + 6148820867675914240), 15)])
def moveStage8 : (List (Nat × Nat) × List (Nat × Nat)) := ([((11068046444225730969 * 18446744073709551616 + 11068046444225730969), 0), ((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1)], [((4919131752989213764 * 18446744073709551616 + 4919131752989213764), 1)])
def moveStage9 : (List (Nat × Nat) × List (Nat × Nat)) := ([((17361641481138401520 * 18446744073709551616 + 1085102592571150095), 0), (0xf0f0f0f0f0f0f0f0, 60)], [((1085102592571150095 * 18446744073709551616 + 0), 60)])
def moveStage10 : (List (Nat × Nat) × List (Nat × Nat)) := ([((17298308644996116495 * 18446744073709551616 + 17298308644996116495), 0), ((67555025218437360 * 18446744073709551616 + 67555025218437360), 4)], [((1080880403494997760 * 18446744073709551616 + 1080880403494997760), 4)])
def moveStage11 : (List (Nat × Nat) × List (Nat × Nat)) := ([((14757395256390660915 * 18446744073709551616 + 14757395256390660915), 0), ((3435973836 * 18446744073709551616 + 3435973836), 30)], [((3689348813882916864 * 18446744073709551616 + 3689348813882916864), 30)])
def moveStage12 : (List (Nat × Nat) × List (Nat × Nat)) := ([((6148914691236517205 * 18446744073709551616 + 6148914691236517205), 1)], [((12297829382473034410 * 18446744073709551616 + 12297829382473034410), 1)])
def moveStage13 : (List (Nat × Nat) × List (Nat × Nat)) := ([((3689348814741910323 * 18446744073709551616 + 3689348814741910323), 2)], [((14757395258967641292 * 18446744073709551616 + 14757395258967641292), 2)])
def moveStage14 : (List (Nat × Nat) × List (Nat × Nat)) := ([((71777214294589695 * 18446744073709551616 + 71777214294589695), 8)], [((18374966859414961920 * 18446744073709551616 + 18374966859414961920), 8)])
def moveStage15 : (List (Nat × Nat) × List (Nat × Nat)) := ([((14757395258967641292 * 18446744073709551616 + 3689348814741910323), 0), (0xcccccccccccccccc, 62)], [((3689348814741910323 * 18446744073709551616 + 0), 62)])
def moveStage16 : (List (Nat × Nat) × List (Nat × Nat)) := ([((14106333703424951235 * 18446744073709551616 + 14106333703424951235), 0), ((868082074056920076 * 18446744073709551616 + 868082074056920076), 2)], [((3472328296227680304 * 18446744073709551616 + 3472328296227680304), 2)])
def moveStage17 : (List (Nat × Nat) × List (Nat × Nat)) := ([((1085102592571150095 * 18446744073709551616 + 1085102592571150095), 4)], [((17361641481138401520 * 18446744073709551616 + 17361641481138401520), 4)])
def moveStage18 : (List (Nat × Nat) × List (Nat × Nat)) := ([((14714328930390887475 * 18446744073709551616 + 14714328930390887475), 0), ((57421771435671756 * 18446744073709551616 + 57421771435671756), 6)], [((3674993371882992384 * 18446744073709551616 + 3674993371882992384), 6)])
def moveStages : Array (List (Nat × Nat) × List (Nat × Nat)) := #[moveStage0, moveStage1, moveStage2, moveStage3, moveStage4, moveStage5, moveStage6, moveStage7, moveStage8, moveStage9, moveStage10, moveStage11, moveStage12, moveStage13, moveStage14, moveStage15, moveStage16, moveStage17, moveStage18]
def sBase : List Nat := [(12297829382473034410 * 18446744073709551616 + 12297829382473034410), (14757395258967641292 * 18446744073709551616 + 14757395258967641292), (17361641481138401520 * 18446744073709551616 + 17361641481138401520), (18374966859414961920 * 18446744073709551616 + 18374966859414961920), (18446462603027742720 * 18446744073709551616 + 18446462603027742720), (18446744069414584320 * 18446744073709551616 + 18446744069414584320), (18446744073709551615 * 18446744073709551616 + 0)]
def sGoal : Nat := (384221413543073623 * 18446744073709551616 + 384221551823124343)
def s0Mask : Nat := (3472328296227680304 * 18446744073709551616 + 3472328296227680304)
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [0, 3, 4, 5, 6]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0StockWords, 8, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s0Sample : (Nat × Nat) := ((((((((37049425968 * 18446744073709551616 + 6351230534217257320) * 18446744073709551616 + 3798817168805175506) * 18446744073709551616 + 12129541957325360004) * 18446744073709551616 + 13970395198663824645) * 18446744073709551616 + 9390895624416466451) * 18446744073709551616 + 974116589198144542) * 18446744073709551616 + 506836117141641332), 27)
def s0Witnesses := unpackWitnesses s0StockWords [26677, 280620, 543285, 792620, 1051205]
def s0Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks ((((1753202712780 * 18446744073709551616 + 1838366287756105779) * 18446744073709551616 + 459591571939023963) * 18446744073709551616 + 4850634106958263302) * 18446744073709551616 + 5892987604386836481) (((((((((((((((447 * 18446744073709551616 + 1020005267495984738) * 18446744073709551616 + 9457595274239607619) * 18446744073709551616 + 22619183460770128) * 18446744073709551616 + 2047105405099744018) * 18446744073709551616 + 1297742821549296391) * 18446744073709551616 + 12754443820188375216) * 18446744073709551616 + 16649275953292800615) * 18446744073709551616 + 741792981755246538) * 18446744073709551616 + 14299378165692468322) * 18446744073709551616 + 1255449455521667482) * 18446744073709551616 + 11757581845549317417) * 18446744073709551616 + 10205773943062145037) * 18446744073709551616 + 14159766379675124961) * 18446744073709551616 + 9258318972481253472) * 18446744073709551616 + 2163982097004363807) 11 5 12 5 2 6
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 4 16 ((((((1674248842 * 18446744073709551616 + 129078022271034117) * 18446744073709551616 + 7081068758349025986) * 18446744073709551616 + 7062261325216506385) * 18446744073709551616 + 7061929474613379761) * 18446744073709551616 + 175923995071283505) * 18446744073709551616 + 67836092165980656) i
def s0Tags := dagTraceTags s0Mask 27 (dagTagBases s0StockWords (913512272631309454 * 18446744073709551616 + 14866846429974824224) ((65 * 18446744073709551616 + 8986220377159382174) * 18446744073709551616 + 5627783677010219524) 27) 7 s0Data
def s0States := dagTrace s0Mask s0StockWords 7 s0Data
def s0Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [3, 1, 2, 0, 4, 6, 5] 0 i.val)
def s0Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [3, 1, 2, 0, 4, 6, 5] 0 i.val)
def s0Move1Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [5, 1, 2, 6, 4, 0, 3] 0 i.val)
def s0Move1Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [5, 1, 2, 6, 4, 0, 3] 0 i.val)
def s0Move2Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [6, 1, 2, 5, 4, 3, 0] 0 i.val)
def s0Move2Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [6, 1, 2, 5, 4, 3, 0] 0 i.val)
def s0MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [0, 1]), s0Move0Map, s0Move0Inverse), ((moveSchedule moveStages [2, 3]), s0Move1Map, s0Move1Inverse), ((moveSchedule moveStages [4, 5]), s0Move2Map, s0Move2Inverse)]
def s0Moves := dagMoves s0MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Autos : DagMovesOK s0Mask s0Goal 128 s0Moves := dagMovesOfCheck (by decide +kernel)
def s0Check := dagCheckNode s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) 26 s0States s0Moves s0Links s0Sample s0Tags
def s0RootAt (token : Nat) : Bool :=
  let s := rootState s0StockWords 7 token
  !dagAllowedRoot s0Witnesses s.2.1 || dagLocal s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s ||
  dagRef 26 s0States s0Moves s0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RootBlock0 : treeBlock 0 32 s0RootAt = true := by decide +kernel
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 26 s0States s0Moves s0Links 0) s0StockWords 7 = true := s0RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block0 : treeBlock 0 16 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block16 : treeBlock 16 10 s0Check = true := by decide +kernel
theorem s0Blocks : treeBlock 0 26 s0Check = true := (@treeBlock_merge 0 16 10 s0Check s0Block0 s0Block16)
theorem s0Known : Known s0Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Stock : Lower s0Mask s0StockWords s0Goal 8 := by
  apply lowerDag _ _ _ _ s0Autos _ _ _ s0Known _ s0Roots s0Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s0StockWords; decide +kernel
  · decide +kernel
  · simp only [s0Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s1Mask : Nat := (855651072 * 18446744073709551616 + 0)
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [0, 2, 4]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 5, s1Goal)
def s1Cuts : List (Nat × List Nat × Nat × Nat) := []
def s1Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s1Sample : (Nat × Nat) := ((2650610485550 * 18446744073709551616 + 1371808718020196440), 6)
def s1Witnesses := unpackWitnesses s1StockWords [38989, 299597, 561753]
def s1Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x40e1 0xb881b142020007 5 2 11 1 2 3
def s1Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x22e i
def s1Tags := dagTraceTags s1Mask 6 (dagTagBases s1StockWords 0x3330 0x1bb76 6) 4 s1Data
def s1States := dagTrace s1Mask s1StockWords 4 s1Data
def s1Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [2, 1, 0, 3, 4, 5, 6] 0 i.val)
def s1Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [2, 1, 0, 3, 4, 5, 6] 0 i.val)
def s1Move1Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [4, 1, 0, 3, 2, 5, 6] 0 i.val)
def s1Move1Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [2, 1, 4, 3, 0, 5, 6] 0 i.val)
def s1MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [6]), s1Move0Map, s1Move0Inverse), ((moveSchedule moveStages [6, 7]), s1Move1Map, s1Move1Inverse)]
def s1Moves := dagMoves s1MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Autos : DagMovesOK s1Mask s1Goal 128 s1Moves := dagMovesOfCheck (by decide +kernel)
def s1Check := dagCheckNode s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) 2 s1States s1Moves s1Links s1Sample s1Tags
def s1RootAt (token : Nat) : Bool :=
  let s := rootState s1StockWords 4 token
  !dagAllowedRoot s1Witnesses s.2.1 || dagLocal s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) s ||
  dagRef 2 s1States s1Moves s1Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1RootBlock0 : treeBlock 0 8 s1RootAt = true := by decide +kernel
theorem s1Roots : dagCheckRoots s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) s1Witnesses (dagRef 2 s1States s1Moves s1Links 0) s1StockWords 4 = true := s1RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block0 : treeBlock 0 2 s1Check = true := by decide +kernel
theorem s1Blocks : treeBlock 0 2 s1Check = true := s1Block0
theorem s1Known : Known s1Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 5 := by
  apply lowerDag _ _ _ _ s1Autos _ _ _ s1Known _ s1Roots s1Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s1StockWords; decide +kernel
  · decide +kernel
  · simp only [s1Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s2Mask : Nat := (3674993371882992384 * 18446744073709551616 + 3674993371882992384)
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [0, 2, 4, 5, 6]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 7, s2Goal)
def s2Witnesses := unpackWitnesses s2StockWords [28729, 282668, 545337, 792620, 1055309]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 7 := by
  apply essentialLift (witnesses := s2Witnesses) (cut := s1Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s1StockWords) (by decide +kernel)
  · exact s1Stock
  · decide +kernel
def s3Mask : Nat := (858993459 * 18446744073709551616 + 858993459)
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [0, 2, 3, 4, 6]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 7, s3Goal)
def s3Witnesses := unpackWitnesses s3StockWords [34885, 295493, 567388, 819793, 1051205]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 7 := by
  apply essentialLift (witnesses := s3Witnesses) (cut := s1Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s1StockWords) (by decide +kernel)
  · exact s1Stock
  · decide +kernel
def s4Mask : Nat := (3689348814741910323 * 18446744073709551616 + 0)
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [0, 2, 3, 4, 5]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4StockWords, 7, s4Goal)
def s4Witnesses := unpackWitnesses s4StockWords [34885, 295493, 567388, 819793, 1087596]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4StockWords s4Goal 7 := by
  apply essentialLift (witnesses := s4Witnesses) (cut := s1Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s1StockWords) (by decide +kernel)
  · exact s1Stock
  · decide +kernel
def s5Mask : Nat := (9570295239278626 * 18446744073709551616 + 9570295239278626)
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [2, 4, 5, 6]
def s5Fact : (Nat × List Nat × Nat × Nat) := (s5Mask, s5StockWords, 5, s5Goal)
def s5Cuts : List (Nat × List Nat × Nat × Nat) := []
def s5Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s5Sample : (Nat × Nat) := (((8833 * 18446744073709551616 + 5053340633359062296) * 18446744073709551616 + 9819714515574760001), 8)
def s5Witnesses := unpackWitnesses s5StockWords [33349, 279089, 533041, 789061]
def s5Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x9 0xf 2 1 4 1 1 2
def s5Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x1e i
def s5Tags := dagTraceTags s5Mask 8 (dagTagBases s5StockWords 0x10e7096 0xa35e7d96 8) 4 s5Data
def s5States := dagTrace s5Mask s5StockWords 4 s5Data
def s5MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s5Moves := dagMoves s5MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Autos : DagMovesOK s5Mask s5Goal 128 s5Moves := dagMovesOfCheck (by decide +kernel)
def s5Check := dagCheckNode s5Mask s5Goal s5Chart (dagKnownCloses s5Goal s5Cuts) 1 s5States s5Moves s5Links s5Sample s5Tags
def s5RootAt (token : Nat) : Bool :=
  let s := rootState s5StockWords 4 token
  !dagAllowedRoot s5Witnesses s.2.1 || dagLocal s5Mask s5Goal s5Chart (dagKnownCloses s5Goal s5Cuts) s ||
  dagRef 1 s5States s5Moves s5Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5RootBlock0 : treeBlock 0 16 s5RootAt = true := by decide +kernel
theorem s5Roots : dagCheckRoots s5Mask s5Goal s5Chart (dagKnownCloses s5Goal s5Cuts) s5Witnesses (dagRef 1 s5States s5Moves s5Links 0) s5StockWords 4 = true := s5RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Block0 : treeBlock 0 1 s5Check = true := by decide +kernel
theorem s5Blocks : treeBlock 0 1 s5Check = true := s5Block0
theorem s5Known : Known s5Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5StockWords s5Goal 5 := by
  apply lowerDag _ _ _ _ s5Autos _ _ _ s5Known _ s5Roots s5Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s5StockWords; decide +kernel
  · decide +kernel
  · simp only [s5Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s6Mask : Nat := (2459565876494606882 * 18446744073709551616 + 2459565876494606882)
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [2, 3, 4, 5, 6]
def s6Fact : (Nat × List Nat × Nat × Nat) := (s6Mask, s6StockWords, 6, s6Goal)
def s6Witnesses := unpackWitnesses s6StockWords [21037, 281133, 541233, 793133, 1051205]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6StockWords s6Goal 6 := by
  apply essentialLift (witnesses := s6Witnesses) (cut := s5Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s5StockWords) (by decide +kernel)
  · exact s5Stock
  · decide +kernel
def s7Mask : Nat := (3674993371882992384 * 18446744073709551616 + 0)
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [0, 2, 4, 5]
def s7Fact : (Nat × List Nat × Nat × Nat) := (s7Mask, s7StockWords, 6, s7Goal)
def s7Witnesses := unpackWitnesses s7StockWords [38989, 299597, 561753, 825452]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7StockWords s7Goal 6 := by
  apply essentialLift (witnesses := s7Witnesses) (cut := s1Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s1StockWords) (by decide +kernel)
  · exact s1Stock
  · decide +kernel
def s8Mask : Nat := (858993459 * 18446744073709551616 + 0)
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [0, 2, 3, 4]
def s8Fact : (Nat × List Nat × Nat × Nat) := (s8Mask, s8StockWords, 6, s8Goal)
def s8Witnesses := unpackWitnesses s8StockWords [34885, 295493, 567388, 819793]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8StockWords s8Goal 6 := by
  apply essentialLift (witnesses := s8Witnesses) (cut := s1Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s1StockWords) (by decide +kernel)
  · exact s1Stock
  · decide +kernel
def s9Mask : Nat := (14355442858917939 * 18446744073709551616 + 14355442858917939)
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [0, 2, 4, 5, 6]
def s9Fact : (Nat × List Nat × Nat × Nat) := (s9Mask, s9StockWords, 6, s9Goal)
def s9Witnesses := unpackWitnesses s9StockWords [24625, 295493, 541233, 795185, 1051205]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 6 := by
  apply essentialLift (witnesses := s9Witnesses) (cut := s5Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s5StockWords) (by decide +kernel)
  · exact s5Stock
  · decide +kernel
def s10Mask : Nat := (855651072 * 18446744073709551616 + 855651072)
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [0, 2, 4, 6]
def s10Fact : (Nat × List Nat × Nat × Nat) := (s10Mask, s10StockWords, 6, s10Goal)
def s10Witnesses := unpackWitnesses s10StockWords [38989, 299597, 561753, 793165]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 6 := by
  apply essentialLift (witnesses := s10Witnesses) (cut := s1Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s1StockWords) (by decide +kernel)
  · exact s1Stock
  · decide +kernel
def s11Mask : Nat := (3689348813882916864 * 18446744073709551616 + 0)
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [0, 2, 3, 4]
def s11Fact : (Nat × List Nat × Nat × Nat) := (s11Mask, s11StockWords, 5, s11Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [7, 8, 9, 10, 11, 12, 13, 14]) s5Stock (by decide +kernel)
def s12Mask : Nat := (3689348813882916864 * 18446744073709551616 + 3689348813882916864)
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [0, 2, 3, 4, 6]
def s12Fact : (Nat × List Nat × Nat × Nat) := (s12Mask, s12StockWords, 6, s12Goal)
def s12Witnesses := unpackWitnesses s12StockWords [24625, 282668, 542764, 803377, 1067621]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12StockWords s12Goal 6 := by
  apply essentialLift (witnesses := s12Witnesses) (cut := s11Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s11StockWords) (by decide +kernel)
  · exact s11Stock
  · decide +kernel
def s13Mask : Nat := (3689348814741910323 * 18446744073709551616 + 3689348814741910323)
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [0, 2, 3, 4, 5, 6]
def s13Fact : (Nat × List Nat × Nat × Nat) := (s13Mask, s13StockWords, 10, s13Goal)
def s13Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s2Fact, s3Fact, s4Fact, s6Fact, s7Fact, s8Fact, s9Fact, s5Fact, s10Fact, s12Fact]
def s13Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s13Sample : (Nat × Nat) := ((((((((((((((((((2486344888587685986 * 18446744073709551616 + 1231884350049708452) * 18446744073709551616 + 13266503355458700073) * 18446744073709551616 + 9554964119863338818) * 18446744073709551616 + 16226568590203178887) * 18446744073709551616 + 4731260485551425861) * 18446744073709551616 + 11696800000126499998) * 18446744073709551616 + 1091721766409217326) * 18446744073709551616 + 1589074210130810956) * 18446744073709551616 + 2165677971592532056) * 18446744073709551616 + 5488922877926531536) * 18446744073709551616 + 15598272959408734921) * 18446744073709551616 + 6981257986576949649) * 18446744073709551616 + 16172534190490389281) * 18446744073709551616 + 10495732081327741198) * 18446744073709551616 + 11980183246373202066) * 18446744073709551616 + 5631472787420361768) * 18446744073709551616 + 10396316275961813601), 64)
def s13Witnesses := unpackWitnesses s13StockWords [24625, 282668, 542764, 803377, 1054764, 1313349]
def s13Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks ((((((((((((((((((2464 * 18446744073709551616 + 11099579336050645257) * 18446744073709551616 + 10419369729530098071) * 18446744073709551616 + 680209610532391280) * 18446744073709551616 + 10883353752407937561) * 18446744073709551616 + 2346948391291388304) * 18446744073709551616 + 648675683367520480) * 18446744073709551616 + 10234677053838364168) * 18446744073709551616 + 15099206849960379016) * 18446744073709551616 + 612639119419902065) * 18446744073709551616 + 9730068231318700295) * 18446744073709551616 + 17473693808725582205) * 18446744073709551616 + 1716008930292533184) * 18446744073709551616 + 8937323624477588231) * 18446744073709551616 + 12716502411386519672) * 18446744073709551616 + 527893224546895590) * 18446744073709551616 + 7522709415930840020) * 18446744073709551616 + 2395426102196753953) * 18446744073709551616 + 13975260498237714433) ((((((((((((((((((((((((((((((((((((((((((((((((((6382029795 * 18446744073709551616 + 4350303529857652480) * 18446744073709551616 + 8839442732985626276) * 18446744073709551616 + 12788402200560554033) * 18446744073709551616 + 178323277796653252) * 18446744073709551616 + 14218319417061764389) * 18446744073709551616 + 9961971560434815953) * 18446744073709551616 + 1610180562491110550) * 18446744073709551616 + 3026587576603167808) * 18446744073709551616 + 6132287145128564880) * 18446744073709551616 + 11961988464740151521) * 18446744073709551616 + 4433523530458495522) * 18446744073709551616 + 8867046235611894468) * 18446744073709551616 + 9663776131731449573) * 18446744073709551616 + 7148090124826363153) * 18446744073709551616 + 15596672235764554645) * 18446744073709551616 + 922239990692516934) * 18446744073709551616 + 7044309660384526486) * 18446744073709551616 + 10575437244594701452) * 18446744073709551616 + 334040464133546577) * 18446744073709551616 + 10309373391077003600) * 18446744073709551616 + 298444019336775884) * 18446744073709551616 + 5351791561016102546) * 18446744073709551616 + 6365894502474353164) * 18446744073709551616 + 5841178923153375866) * 18446744073709551616 + 2453069876707225139) * 18446744073709551616 + 17514951468809744482) * 18446744073709551616 + 11701218521982302221) * 18446744073709551616 + 14952037048783192071) * 18446744073709551616 + 11362829151819475244) * 18446744073709551616 + 2745287642291509394) * 18446744073709551616 + 7981366251602414672) * 18446744073709551616 + 15566734581719892401) * 18446744073709551616 + 1732914713167434707) * 18446744073709551616 + 1483399830163024005) * 18446744073709551616 + 14720628232040893193) * 18446744073709551616 + 21487914699956756) * 18446744073709551616 + 12765630750425626662) * 18446744073709551616 + 5287552322216815668) * 18446744073709551616 + 3549452392078550148) * 18446744073709551616 + 73196929122676980) * 18446744073709551616 + 10666598181611209137) * 18446744073709551616 + 11893176245766505231) * 18446744073709551616 + 4906497799296632146) * 18446744073709551616 + 7937755770468567320) * 18446744073709551616 + 9242519903006297978) * 18446744073709551616 + 2338228038967105683) * 18446744073709551616 + 8121281526646187204) * 18446744073709551616 + 16214682722863951885) * 18446744073709551616 + 13925224640230207501) * 18446744073709551616 + 9295469230507950143) 12 4 13 7 1 5
def s13Data : (Nat → Nat × Nat) := fun i => decodeNode 7 20 (((((((((((((((((((((((((((((7063163879421502566 * 18446744073709551616 + 2754313338403040866) * 18446744073709551616 + 785346170565350944) * 18446744073709551616 + 3054076503771119810) * 18446744073709551616 + 2422967703703101972) * 18446744073709551616 + 7043986703543568612) * 18446744073709551616 + 11533236376218504449) * 18446744073709551616 + 16778485920799180325) * 18446744073709551616 + 892294093614088304) * 18446744073709551616 + 14385072674247286667) * 18446744073709551616 + 124042587735627952) * 18446744073709551616 + 543635660051220809) * 18446744073709551616 + 6959790442321838112) * 18446744073709551616 + 9800396289320943680) * 18446744073709551616 + 9556224208547686406) * 18446744073709551616 + 8800145981088874596) * 18446744073709551616 + 10810489035473159522) * 18446744073709551616 + 5788850678029898902) * 18446744073709551616 + 367694631007486544) * 18446744073709551616 + 5770383258694327300) * 18446744073709551616 + 121677626144858166) * 18446744073709551616 + 2018485989723931393) * 18446744073709551616 + 12697795805508019359) * 18446744073709551616 + 9388237365513963872) * 18446744073709551616 + 2526521597362181506) * 18446744073709551616 + 8800057981418469396) * 18446744073709551616 + 11205318059245306161) * 18446744073709551616 + 4040590887195512859) * 18446744073709551616 + 9295807931939356888) * 18446744073709551616 + 1154189242588471168) i
def s13Tags := dagTraceTags s13Mask 64 (dagTagBases s13StockWords (((((175292860263829227 * 18446744073709551616 + 3039224920850664821) * 18446744073709551616 + 1516694414010773618) * 18446744073709551616 + 4889645639996003204) * 18446744073709551616 + 16273331962461699634) * 18446744073709551616 + 11435092823328518541) (((((9763465271350681323 * 18446744073709551616 + 8839852449374645589) * 18446744073709551616 + 2093718460008199420) * 18446744073709551616 + 7195582107730499861) * 18446744073709551616 + 16429130547152469811) * 18446744073709551616 + 11454251384497333999) 64) 9 s13Data
def s13States := dagTrace s13Mask s13StockWords 9 s13Data
def s13MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s13Moves := dagMoves s13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Autos : DagMovesOK s13Mask s13Goal 128 s13Moves := dagMovesOfCheck (by decide +kernel)
def s13Check := dagCheckNode s13Mask s13Goal s13Chart (dagKnownCloses s13Goal s13Cuts) 96 s13States s13Moves s13Links s13Sample s13Tags
def s13RootAt (token : Nat) : Bool :=
  let s := rootState s13StockWords 9 token
  !dagAllowedRoot s13Witnesses s.2.1 || dagLocal s13Mask s13Goal s13Chart (dagKnownCloses s13Goal s13Cuts) s ||
  dagRef 96 s13States s13Moves s13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13RootBlock0 : treeBlock 0 64 s13RootAt = true := by decide +kernel
theorem s13Roots : dagCheckRoots s13Mask s13Goal s13Chart (dagKnownCloses s13Goal s13Cuts) s13Witnesses (dagRef 96 s13States s13Moves s13Links 0) s13StockWords 9 = true := s13RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block0 : treeBlock 0 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block16 : treeBlock 16 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block32 : treeBlock 32 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block48 : treeBlock 48 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block64 : treeBlock 64 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block80 : treeBlock 80 16 s13Check = true := by decide +kernel
theorem s13Blocks : treeBlock 0 96 s13Check = true := (@treeBlock_merge 0 48 48 s13Check (@treeBlock_merge 0 16 32 s13Check s13Block0 (@treeBlock_merge 16 16 16 s13Check s13Block16 s13Block32)) (@treeBlock_merge 48 16 32 s13Check s13Block48 (@treeBlock_merge 64 16 16 s13Check s13Block64 s13Block80)))
theorem s13Known : Known s13Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s12Stock) s10Stock) s5Stock) s9Stock) s8Stock) s7Stock) s6Stock) s4Stock) s3Stock) s2Stock) s0Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13StockWords s13Goal 10 := by
  apply lowerDag _ _ _ _ s13Autos _ _ _ s13Known _ s13Roots s13Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s13StockWords; decide +kernel
  · decide +kernel
  · simp only [s13Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s14Mask : Nat := (17361641481138401520 * 18446744073709551616 + 17361641481138401520)
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14StockWords : List Nat := projectDAGStock s14Mask sBase [0, 1, 3, 4, 5, 6]
def s14Fact : (Nat × List Nat × Nat × Nat) := (s14Mask, s14StockWords, 9, s14Goal)
def s14Witnesses := unpackWitnesses s14StockWords [3079, 264711, 535582, 793630, 1054764, 1313349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14StockWords s14Goal 9 := by
  apply essentialLift (witnesses := s14Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s15Mask : Nat := 0xff00ff00ff00ff00
abbrev s15Goal : Nat := sGoal &&& s15Mask
abbrev s15StockWords : List Nat := projectDAGStock s15Mask sBase [0, 1, 2, 4, 5]
def s15Fact : (Nat × List Nat × Nat × Nat) := (s15Mask, s15StockWords, 8, s15Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : Lower s15Mask s15StockWords s15Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [15, 10, 16, 13, 17]) s0Stock (by decide +kernel)
def s16Mask : Nat := (18374966859414961920 * 18446744073709551616 + 18374966859414961920)
abbrev s16Goal : Nat := sGoal &&& s16Mask
abbrev s16StockWords : List Nat := projectDAGStock s16Mask sBase [0, 1, 2, 4, 5, 6]
def s16Fact : (Nat × List Nat × Nat × Nat) := (s16Mask, s16StockWords, 9, s16Goal)
def s16Witnesses := unpackWitnesses s16StockWords [5131, 266763, 537630, 793630, 1054764, 1317453]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Stock : Lower s16Mask s16StockWords s16Goal 9 := by
  apply essentialLift (witnesses := s16Witnesses) (cut := s15Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s15StockWords) (by decide +kernel)
  · exact s15Stock
  · decide +kernel
def s17Mask : Nat := 0xf0f0f0f0f0f0f0f0
abbrev s17Goal : Nat := sGoal &&& s17Mask
abbrev s17StockWords : List Nat := projectDAGStock s17Mask sBase [0, 1, 3, 4, 5]
def s17Fact : (Nat × List Nat × Nat × Nat) := (s17Mask, s17StockWords, 8, s17Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Stock : Lower s17Mask s17StockWords s17Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [15, 16, 13, 17]) s0Stock (by decide +kernel)
def s18Mask : Nat := 0xffffffffffffffff
abbrev s18Goal : Nat := sGoal &&& s18Mask
abbrev s18StockWords : List Nat := projectDAGStock s18Mask sBase [0, 1, 2, 3, 4, 5]
def s18Fact : (Nat × List Nat × Nat × Nat) := (s18Mask, s18StockWords, 9, s18Goal)
def s18Witnesses := unpackWitnesses s18StockWords [1027, 262659, 537630, 797726, 1055774, 1316908]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Stock : Lower s18Mask s18StockWords s18Goal 9 := by
  apply essentialLift (witnesses := s18Witnesses) (cut := s17Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s17StockWords) (by decide +kernel)
  · exact s17Stock
  · decide +kernel
def s19Mask : Nat := (4294967295 * 18446744073709551616 + 4294967295)
abbrev s19Goal : Nat := sGoal &&& s19Mask
abbrev s19StockWords : List Nat := projectDAGStock s19Mask sBase [0, 1, 2, 3, 4, 6]
def s19Fact : (Nat × List Nat × Nat × Nat) := (s19Mask, s19StockWords, 8, s19Goal)
def s19Witnesses := unpackWitnesses s19StockWords [1027, 262659, 537630, 797726, 1055774, 1313349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Stock : Lower s19Mask s19StockWords s19Goal 8 := by
  apply essentialLift (witnesses := s19Witnesses) (cut := s1Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s1StockWords) (by decide +kernel)
  · exact s1Stock
  · decide +kernel
def s20Mask : Nat := (47851476196393130 * 18446744073709551616 + 47851476196393130)
abbrev s20Goal : Nat := sGoal &&& s20Mask
abbrev s20StockWords : List Nat := projectDAGStock s20Mask sBase [1, 2, 4, 5, 6]
def s20Fact : (Nat × List Nat × Nat × Nat) := (s20Mask, s20StockWords, 6, s20Goal)
def s20Witnesses := unpackWitnesses s20StockWords [515, 295493, 541233, 795185, 1051205]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Stock : Lower s20Mask s20StockWords s20Goal 6 := by
  apply essentialLift (witnesses := s20Witnesses) (cut := s5Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s5StockWords) (by decide +kernel)
  · exact s5Stock
  · decide +kernel
def s21Mask : Nat := (18446744073709551615 * 18446744073709551616 + 0)
abbrev s21Goal : Nat := sGoal &&& s21Mask
abbrev s21StockWords : List Nat := projectDAGStock s21Mask sBase [0, 1, 2, 3, 4, 5]
def s21Fact : (Nat × List Nat × Nat × Nat) := (s21Mask, s21StockWords, 8, s21Goal)
def s21Witnesses := unpackWitnesses s21StockWords [33859, 295491, 557637, 829532, 1081937, 1349740]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Stock : Lower s21Mask s21StockWords s21Goal 8 := by
  apply essentialLift (witnesses := s21Witnesses) (cut := s1Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s1StockWords) (by decide +kernel)
  · exact s1Stock
  · decide +kernel
def s22Mask : Nat := (280375465148160 * 18446744073709551616 + 0)
abbrev s22Goal : Nat := sGoal &&& s22Mask
abbrev s22StockWords : List Nat := projectDAGStock s22Mask sBase [0, 1, 2, 5]
def s22Fact : (Nat × List Nat × Nat × Nat) := (s22Mask, s22StockWords, 5, s22Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Stock : Lower s22Mask s22StockWords s22Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [7, 11, 9, 0, 18, 10, 14]) s5Stock (by decide +kernel)
def s23Mask : Nat := (281470681808895 * 18446744073709551616 + 281470681808895)
abbrev s23Goal : Nat := sGoal &&& s23Mask
abbrev s23StockWords : List Nat := projectDAGStock s23Mask sBase [0, 1, 2, 3, 5, 6]
def s23Fact : (Nat × List Nat × Nat × Nat) := (s23Mask, s23StockWords, 7, s23Goal)
def s23Witnesses := unpackWitnesses s23StockWords [1027, 262659, 544812, 804908, 1054764, 1313349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Stock : Lower s23Mask s23StockWords s23Goal 7 := by
  apply essentialLift (witnesses := s23Witnesses) (cut := s22Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s22StockWords) (by decide +kernel)
  · exact s22Stock
  · decide +kernel
def s24Mask : Nat := (71777214294589695 * 18446744073709551616 + 71777214294589695)
abbrev s24Goal : Nat := sGoal &&& s24Mask
abbrev s24StockWords : List Nat := projectDAGStock s24Mask sBase [0, 1, 2, 4, 5, 6]
def s24Fact : (Nat × List Nat × Nat × Nat) := (s24Mask, s24StockWords, 7, s24Goal)
def s24Witnesses := unpackWitnesses s24StockWords [1027, 262659, 557637, 803377, 1057329, 1313349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Stock : Lower s24Mask s24StockWords s24Goal 7 := by
  apply essentialLift (witnesses := s24Witnesses) (cut := s5Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s5StockWords) (by decide +kernel)
  · exact s5Stock
  · decide +kernel
def s25Mask : Nat := (12297829382473034410 * 18446744073709551616 + 12297829382473034410)
abbrev s25Goal : Nat := sGoal &&& s25Mask
abbrev s25StockWords : List Nat := projectDAGStock s25Mask sBase [1, 2, 3, 4, 5, 6]
def s25Fact : (Nat × List Nat × Nat × Nat) := (s25Mask, s25StockWords, 7, s25Goal)
def s25Witnesses := unpackWitnesses s25StockWords [515, 283181, 543277, 803377, 1055277, 1313349]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Stock : Lower s25Mask s25StockWords s25Goal 7 := by
  apply essentialLift (witnesses := s25Witnesses) (cut := s5Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s5StockWords) (by decide +kernel)
  · exact s5Stock
  · decide +kernel
def s26Mask : Nat := (281470681743360 * 18446744073709551616 + 0)
abbrev s26Goal : Nat := sGoal &&& s26Mask
abbrev s26StockWords : List Nat := projectDAGStock s26Mask sBase [0, 1, 2, 3]
def s26Fact : (Nat × List Nat × Nat × Nat) := (s26Mask, s26StockWords, 5, s26Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Stock : Lower s26Mask s26StockWords s26Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [7, 11, 9, 10, 12, 13, 14]) s5Stock (by decide +kernel)
def s27Mask : Nat := (281470681743360 * 18446744073709551616 + 281470681743360)
abbrev s27Goal : Nat := sGoal &&& s27Mask
abbrev s27StockWords : List Nat := projectDAGStock s27Mask sBase [0, 1, 2, 3, 6]
def s27Fact : (Nat × List Nat × Nat × Nat) := (s27Mask, s27StockWords, 6, s27Goal)
def s27Witnesses := unpackWitnesses s27StockWords [17443, 279075, 544812, 804908, 1067621]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Stock : Lower s27Mask s27StockWords s27Goal 6 := by
  apply essentialLift (witnesses := s27Witnesses) (cut := s26Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s26StockWords) (by decide +kernel)
  · exact s26Stock
  · decide +kernel
def s28Mask : Nat := (18446744069414584320 * 18446744073709551616 + 18446744069414584320)
abbrev s28Goal : Nat := sGoal &&& s28Mask
abbrev s28StockWords : List Nat := projectDAGStock s28Mask sBase [0, 1, 2, 3, 4, 6]
def s28Fact : (Nat × List Nat × Nat × Nat) := (s28Mask, s28StockWords, 7, s28Goal)
def s28Witnesses := unpackWitnesses s28StockWords [17443, 279075, 544812, 804908, 1065521, 1329765]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Stock : Lower s28Mask s28StockWords s28Goal 7 := by
  apply essentialLift (witnesses := s28Witnesses) (cut := s11Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s11StockWords) (by decide +kernel)
  · exact s11Stock
  · decide +kernel
def s29Mask : Nat := (4278255360 * 18446744073709551616 + 4278255360)
abbrev s29Goal : Nat := sGoal &&& s29Mask
abbrev s29StockWords : List Nat := projectDAGStock s29Mask sBase [0, 1, 2, 4, 6]
def s29Fact : (Nat × List Nat × Nat × Nat) := (s29Mask, s29StockWords, 7, s29Goal)
def s29Witnesses := unpackWitnesses s29StockWords [5131, 266763, 537630, 793630, 1055309]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Stock : Lower s29Mask s29StockWords s29Goal 7 := by
  apply essentialLift (witnesses := s29Witnesses) (cut := s1Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s1StockWords) (by decide +kernel)
  · exact s1Stock
  · decide +kernel
def s30Mask : Nat := (4294967295 * 18446744073709551616 + 0)
abbrev s30Goal : Nat := sGoal &&& s30Mask
abbrev s30StockWords : List Nat := projectDAGStock s30Mask sBase [0, 1, 2, 3, 4]
def s30Fact : (Nat × List Nat × Nat × Nat) := (s30Mask, s30StockWords, 7, s30Goal)
def s30Witnesses := unpackWitnesses s30StockWords [33859, 295491, 557637, 829532, 1081937]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Stock : Lower s30Mask s30StockWords s30Goal 7 := by
  apply essentialLift (witnesses := s30Witnesses) (cut := s1Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s1StockWords) (by decide +kernel)
  · exact s1Stock
  · decide +kernel
def s31Mask : Nat := (280375465148160 * 18446744073709551616 + 280375465148160)
abbrev s31Goal : Nat := sGoal &&& s31Mask
abbrev s31StockWords : List Nat := projectDAGStock s31Mask sBase [0, 1, 2, 5, 6]
def s31Fact : (Nat × List Nat × Nat × Nat) := (s31Mask, s31StockWords, 6, s31Goal)
def s31Witnesses := unpackWitnesses s31StockWords [5131, 266763, 544812, 792620, 1055309]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Stock : Lower s31Mask s31StockWords s31Goal 6 := by
  apply essentialLift (witnesses := s31Witnesses) (cut := s22Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s22StockWords) (by decide +kernel)
  · exact s22Stock
  · decide +kernel
def s32Mask : Nat := (281470681808895 * 18446744073709551616 + 0)
abbrev s32Goal : Nat := sGoal &&& s32Mask
abbrev s32StockWords : List Nat := projectDAGStock s32Mask sBase [0, 1, 2, 3, 5]
def s32Fact : (Nat × List Nat × Nat × Nat) := (s32Mask, s32StockWords, 6, s32Goal)
def s32Witnesses := unpackWitnesses s32StockWords [33859, 295491, 557637, 837740, 1087596]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32Stock : Lower s32Mask s32StockWords s32Goal 6 := by
  apply essentialLift (witnesses := s32Witnesses) (cut := s22Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s22StockWords) (by decide +kernel)
  · exact s22Stock
  · decide +kernel
def s33Mask : Nat := (18446744069414584320 * 18446744073709551616 + 0)
abbrev s33Goal : Nat := sGoal &&& s33Mask
abbrev s33StockWords : List Nat := projectDAGStock s33Mask sBase [0, 1, 2, 3, 4]
def s33Fact : (Nat × List Nat × Nat × Nat) := (s33Mask, s33StockWords, 6, s33Goal)
def s33Witnesses := unpackWitnesses s33StockWords [50275, 311907, 574053, 837740, 1098353]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33Stock : Lower s33Mask s33StockWords s33Goal 6 := by
  apply essentialLift (witnesses := s33Witnesses) (cut := s11Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s11StockWords) (by decide +kernel)
  · exact s11Stock
  · decide +kernel
def s34Mask : Nat := (18446744073709551615 * 18446744073709551616 + 18446744073709551615)
abbrev s34Goal : Nat := sGoal &&& s34Mask
abbrev s34StockWords : List Nat := projectDAGStock s34Mask sBase [0, 1, 2, 3, 4, 5, 6]
def s34Cuts : List (Nat × List Nat × Nat × Nat) := [s13Fact, s14Fact, s16Fact, s18Fact, s19Fact, s20Fact, s17Fact, s21Fact, s23Fact, s24Fact, s25Fact, s27Fact, s15Fact, s28Fact, s29Fact, s30Fact, s31Fact, s32Fact, s3Fact, s26Fact, s33Fact, s6Fact]
def s34Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s34Sample : (Nat × Nat) := ((((((((((((((((((108166244432611416 * 18446744073709551616 + 868917127721085076) * 18446744073709551616 + 6488902674252059433) * 18446744073709551616 + 9541479607879845728) * 18446744073709551616 + 10971918820150707137) * 18446744073709551616 + 13938703228263439759) * 18446744073709551616 + 14385280495664039298) * 18446744073709551616 + 10215961555266706470) * 18446744073709551616 + 10539943285157562945) * 18446744073709551616 + 2488605784602612766) * 18446744073709551616 + 950002828914550948) * 18446744073709551616 + 16312327586852377561) * 18446744073709551616 + 16777713101969138881) * 18446744073709551616 + 1838836775826720707) * 18446744073709551616 + 11761670058281179721) * 18446744073709551616 + 16492728122959796361) * 18446744073709551616 + 5108034950559046963) * 18446744073709551616 + 11062462067350191182), 64)
def s34Witnesses := unpackWitnesses s34StockWords [1027, 262659, 537630, 797726, 1055774, 1316908, 1575493]
def s34Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((164241275441412105 * 18446744073709551616 + 2162369388620031096) * 18446744073709551616 + 656965101765648420) * 18446744073709551616 + 8649477554480124384) * 18446744073709551616 + 2627860407062593681) * 18446744073709551616 + 16151166144210945920) * 18446744073709551616 + 10502575064478058052) * 18446744073709551616 + 14164137918134292994) * 18446744073709551616 + 4936104758831745298) * 18446744073709551616 + 163396847290042377) * 18446744073709551616 + 1155810753012327480) * 18446744073709551616 + 652461484958343204) * 18446744073709551616 + 4037773943799582944) * 18446744073709551616 + 2609845939833372816) * 18446744073709551616 + 16151095775198331776) * 18446744073709551616 + 10439383759333491267) * 18446744073709551616 + 9264133562289425666) * 18446744073709551616 + 4828299430433130764) * 18446744073709551616 + 162974633214357513) * 18446744073709551616 + 865327748116128816) * 18446744073709551616 + 651898532857430052) * 18446744073709551616 + 3461310992464515264) * 18446744073709551616 + 2607594131429687952) * 18446744073709551616 + 10404476331013325312) * 18446744073709551616 + 10412362058489659970) * 18446744073709551616 + 40673289290975234) * 18446744073709551616 + 4755960086539536648) * 18446744073709551616 + 162693157163900937) * 18446744073709551616 + 577096272448594976) * 18446744073709551616 + 650772627598635044) * 18446744073709551616 + 2020152531786764352) * 18446744073709551616 + 7210272916242497680) * 18446744073709551616 + 4621836748496978176) * 18446744073709551616 + 10394347591260439105) * 18446744073709551616 + 40602920278361090) * 18446744073709551616 + 4683902217622653187) * 18446744073709551616 + 450502418751555593) * 18446744073709551616 + 144749058946262020) * 18446744073709551616 + 648802296302407716) * 18446744073709551616 + 7035801741397968) * 18446744073709551616 + 7202391586829681295) * 18446744073709551616 + 12692247698142281280) * 18446744073709551616 + 10340374541405454909) * 18446744073709551616 + 13875432276269528834) * 18446744073709551616 + 4449714143642781943) * 18446744073709551616 + 161496883949460488) * 18446744073709551616 + 17798856574571127772) * 18446744073709551616 + 645987535797841955) * 18446744073709551616 + 15287737242735447856) * 18446744073709551616 + 2579446526384062607) * 18446744073709551616 + 3468840476814228672) * 18446744073709551616 + 10317786105536250428) * 18446744073709551616 + 13875361907256914690) * 18446744073709551616 + 4377656274725898483) * 18446744073709551616 + 161215407899003912) * 18446744073709551616 + 17510625098903593932) * 18446744073709551616 + 644861631596015651) * 18446744073709551616 + 14702268174485720880) * 18446744073709551616 + 2579446526384062607) * 18446744073709551616 + 3468827488782793728) * 18446744073709551616 + 10304275255114334780) * 18446744073709551616 + 40216440332675090) * 18446744073709551616 + 4055366189436639456) * 18446744073709551616 + 159878396659335176) * 18446744073709551616 + 16141525589476615004) * 18446744073709551616 + 4094359420699201571) * 18446744073709551616 + 3749472099098791024) * 18446744073709551616 + 7141592747247420300) * 18446744073709551616 + 1162773235092303872) * 18446744073709551616 + 10083668400300556847) * 18446744073709551616 + 13874447110026870274) * 18446744073709551616 + 3405156519324424380) * 18446744073709551616 + 157345111940983816) * 18446744073709551616 + 13404452470548079336) * 18446744073709551616 + 628817495663022114) * 18446744073709551616 + 15580403031357819744) * 18446744073709551616 + 2510766370072658059) * 18446744073709551616 + 6927336708757663040) * 18446744073709551616 + 10038561863483327021) * 18446744073709551616 + 4650899150706619650) * 18446744073709551616 + 3260759306514204853) * 18446744073709551616 + 156852528588442632) * 18446744073709551616 + 12898921488223052492) * 18446744073709551616 + 626570086362845282) * 18446744073709551616 + 14125734854138039056) * 18446744073709551616 + 2505136849063526539) * 18446744073709551616 + 1162707195423501376) * 18446744073709551616 + 10020547396254106156) * 18446744073709551616 + 4650828781627944710) * 18446744073709551616 + 3152672503138879663) * 18446744073709551616 + 156430315041242120) * 18446744073709551616 + 12610690012555518652) * 18446744073709551616 + 625721260164968482) * 18446744073709551616 + 13549271902798842592) * 18446744073709551616 + 2501759132230172810) * 18446744073709551616 + 14997743329092184705) * 18446744073709551616 + 9989022027868471849) * 18446744073709551616 + 255000259213171222) * 18446744073709551616 + 2756635631426218133) * 18446744073709551616 + 442831095279533064) * 18446744073709551616 + 10233906238201078308) * 18446744073709551616 + 1767946668512649314) * 18446744073709551616 + 578854415419738096) * 18446744073709551616 + 2448841638972211335) * 18446744073709551616 + 17303371039363178112) * 18446744073709551616 + 9768415206877627933) * 18446744073709551616 + 9333534451223261210) * 18446744073709551616 + 2000028075444938860) * 18446744073709551616 + 439876697582575656) * 18446744073709551616 + 7494580507704828308) * 18446744073709551616 + 604892031374213153) * 18446744073709551616 + 10378652054435497440) * 18446744073709551616 + 11633950508239437957) * 18446744073709551616 + 10385679214627918977) * 18446744073709551616 + 9588270500762291730) * 18446744073709551616 + 9332743074709260546) * 18446744073709551616 + 1279730861253331015) * 18446744073709551616 + 149111937729370136) * 18446744073709551616 + 5044613776276562176) * 18446744073709551616 + 593646181381533920) * 18446744073709551616 + 15854982970113884992) * 18446744073709551616 + 11587770860690014339) * 18446744073709551616 + 4620921951299964032) * 18446744073709551616 + 9448588061726343692) * 18446744073709551616 + 9260263266463526406) * 18446744073709551616 + 828806230569388077) * 18446744073709551616 + 435443450052128776) * 18446744073709551616 + 3029245246423703712) * 18446744073709551616 + 2893565002567024672) * 18446744073709551616 + 11531509752764924512) * 18446744073709551616 + 2347527848765997442) * 18446744073709551616 + 3467921350240372608) * 18446744073709551616 + 9358515725580239367) * 18446744073709551616 + 9259928738907823618) * 18446744073709551616 + 540574754901854238) * 18446744073709551616 + 146226808212191240) * 18446744073709551616 + 2162299019607416952) * 18446744073709551616 + 584907232848760928) * 18446744073709551616 + 8360964602758005184) * 18446744073709551616 + 2336268810975609217) * 18446744073709551616 + 10403407807792678208) * 18446744073709551616 + 9313549926251364869) * 18446744073709551616 + 36380779521512450) * 18446744073709551616 + 360430082609645588) * 18446744073709551616 + 145453848320821256) * 18446744073709551616 + 1297604322019795004) * 18446744073709551616 + 1732775362686922848) * 18446744073709551616 + 2889070164706361504) * 18446744073709551616 + 2316002535342735744) * 18446744073709551616 + 9232414454959178176) * 18446744073709551616 + 9246066042885964289) * 18446744073709551616 + 4647785596710289674) * 18446744073709551616 + 18155205254449144) * 18446744073709551616 + 2737556901333029911) * 18446744073709551616 + 17654669926555738036) * 18446744073709551616 + 6335722429410623583) * 18446744073709551616 + 12400638492722364080) * 18446744073709551616 + 2282207817101918334) * 18446744073709551616 + 12691051424960871104) * 18446744073709551616 + 9128831268407608826) * 18446744073709551616 + 4719350607593858309) * 18446744073709551616 + 17942761136647051233) * 18446744073709551616 + 429956866091481095) * 18446744073709551616 + 15997339482636427128) * 18446744073709551616 + 566892765619544095) * 18446744073709551616 + 8649125709417053664) * 18446744073709551616 + 2267571062478176381) * 18446744073709551616 + 16149754434614851392) * 18446744073709551616 + 9065780633105400311) * 18446744073709551616 + 4647099223893334281) * 18446744073709551616 + 17726587529896400853) * 18446744073709551616 + 429320246443070471) * 18446744073709551616 + 15348818662384475988) * 18446744073709551616 + 564359474823622687) * 18446744073709551616 + 3190739905546714160) * 18446744073709551616 + 2232738384054158715) * 18446744073709551616 + 6926210804539321600) * 18446744073709551616 + 8881132344005886445) * 18446744073709551616 + 34691923152712197) * 18446744073709551616 + 16988557323452024750) * 18446744073709551616 + 137652783525301255) * 18446744073709551616 + 11745925216539270792) * 18446744073709551616 + 550004200478212126) * 18446744073709551616 + 8941789333363390944) * 18446744073709551616 + 2189971629254508665) * 18446744073709551616 + 9231921871887394304) * 18446744073709551616 + 8755031073401340390) * 18446744073709551616 + 34199340130473985) * 18446744073709551616 + 16573380152249812887) * 18446744073709551616 + 136726991509280791) * 18446744073709551616 + 10738240951610777172) * 18446744073709551616 + 546345013936214046) * 18446744073709551616 + 6054972059396634960) * 18446744073709551616 + 2185380055744856185) * 18446744073709551616 + 5773144163876988224) * 18446744073709551616 + 8741520222979424741) * 18446744073709551616 + 4645832581798401281) * 18446744073709551616 + 16519336818208147349) * 18446744073709551616 + 136586253219810327) * 18446744073709551616 + 10592999043285147204) * 18446744073709551616 + 545219109734387742) * 18446744073709551616 + 4902046156722370800) * 18446744073709551616 + 6790310636277661816) * 18446744073709551616 + 12708643609378153088) * 18446744073709551616 + 8691980438099067362) * 18446744073709551616 + 4717679068798486785) * 18446744073709551616 + 16303163211457496969) * 18446744073709551616 + 135741825332683783) * 18446744073709551616 + 9872420624701333028) * 18446744073709551616 + 542967301330735134) * 18446744073709551616 + 2596194351386228864) * 18446744073709551616 + 6782429319548486008) * 18446744073709551616 + 8078925600204644737) * 18446744073709551616 + 8673965953958282721) * 18446744073709551616 + 33743590815922957) * 18446744073709551616 + 15980028430654375795) * 18446744073709551616 + 134193707055171607) * 18446744073709551616 + 8073225701591899576) * 18446744073709551616 + 1688011874571309085) * 18446744073709551616 + 11837545602244179600) * 18446744073709551616 + 2135840266636591734) * 18446744073709551616 + 4656031621811132480) * 18446744073709551616 + 8507332148999553495) * 18446744073709551616 + 14012369825058741513) * 18446744073709551616 + 15510526653371778909) * 18446744073709551616 + 132645588777661447) * 18446744073709551616 + 6701874392358460788) * 18446744073709551616 + 530582355110645789) * 18446744073709551616 + 7793297743635707264) * 18446744073709551616 + 6725060981813477749) * 18446744073709551616 + 2350113776802059201) * 18446744073709551616 + 8417400550341675474) * 18446744073709551616 + 9328256775145080833) * 18446744073709551616 + 15132222773912143686) * 18446744073709551616 + 419257477375005703) * 18446744073709551616 + 4688757662313094404) * 18446744073709551616 + 522701024640880860) * 18446744073709551616 + 16732904555280364384) * 18446744073709551616 + 11299574569394569331) * 18446744073709551616 + 4619796047131168000) * 18446744073709551616 + 8304669392670818765) * 18446744073709551616 + 32440114815120385) * 18446744073709551616 + 14771933496973723444) * 18446744073709551616 + 129760459260481543) * 18446744073709551616 + 3747501766766238928) * 18446744073709551616 + 519041837041914076) * 18446744073709551616 + 12706670012849549904) * 18446744073709551616 + 15889903575447814769) * 18446744073709551616 + 9285384797890134852) * 18446744073709551616 + 8120161739590664639) * 18446744073709551616 + 14298876709364494089) * 18446744073709551616 + 13333872275731293906) * 18446744073709551616 + 2139922770964446262) * 18446744073709551616 + 13550677105496332964) * 18446744073709551616 + 10854547733124591770) * 18446744073709551616 + 7500343984951290112) * 18446744073709551616 + 6488797004378882663) * 18446744073709551616 + 11590498278370285895) * 18446744073709551616 + 7359120850988180883) * 18446744073709551616 + 5000125167009413653) * 18446744073709551616 + 10179651051945211428) * 18446744073709551616 + 1263195244402859110) * 18446744073709551616 + 1515888178798680068) * 18446744073709551616 + 8501139667316310167) * 18446744073709551616 + 12985538114855460384) * 18446744073709551616 + 15527344842957308765) * 18446744073709551616 + 8149074572214367426) * 18446744073709551616 + 6674993410212236654) * 18446744073709551616 + 14653447472685626369) * 18446744073709551616 + 7818912096445826473) * 18446744073709551616 + 390056535634898069) * 18446744073709551616 + 10034406505419249052) * 18446744073709551616 + 17677562377292497300) * 18446744073709551616 + 15912679925422051859) * 18446744073709551616 + 1470554011747993168) * 18446744073709551616 + 4815439563069143436) * 18446744073709551616 + 5585469902007379248) * 18446744073709551616 + 669893208734743813) * 18446744073709551616 + 3387071547789821107) * 18446744073709551616 + 948860163330316340) * 18446744073709551616 + 11961885551577076292) * 18446744073709551616 + 10705061962213535826) * 18446744073709551616 + 1469441288972748642) * 18446744073709551616 + 1279132717935198278) * 18446744073709551616 + 3661844605056390785) * 18446744073709551616 + 4985996369984554259) * 18446744073709551616 + 13998560180352335373) * 18446744073709551616 + 1046035300568269873) * 18446744073709551616 + 2381348958691692692) * 18446744073709551616 + 2594364215885123676) * 18446744073709551616 + 7211126138339393616) * 18446744073709551616 + 2910460093965353056) * 18446744073709551616 + 5758067542928802622) * 18446744073709551616 + 10380678685322442183) * 18446744073709551616 + 4404889030530375920) * 18446744073709551616 + 521291721226827804) * 18446744073709551616 + 17132039539379958699) * 18446744073709551616 + 354306877939424259) * 18446744073709551616 + 11466419193488936548) * 18446744073709551616 + 1409944318817894734) * 18446744073709551616 + 1455644684700497824) * 18446744073709551616 + 5607090869046269237) * 18446744073709551616 + 12685905828352415170) * 18446744073709551616 + 3850592336422767828) * 18446744073709551616 + 158998783405015816) * 18446744073709551616 + 15024347076499882812) * 18446744073709551616 + 346011030503863331) * 18446744073709551616 + 3100947752684637288) * 18446744073709551616 + 3681425259643290571) * 18446744073709551616 + 17614417107561492225) * 18446744073709551616 + 14668438262410299181) * 18446744073709551616 + 12685329888137491457) * 18446744073709551616 + 3171672047692218541) * 18446744073709551616 + 516576997447740952) * 18446744073709551616 + 12340190715240780444) * 18446744073709551616 + 1199720194680437810) * 18446744073709551616 + 9807887880724433316) * 18446744073709551616 + 16312632225745327496) * 18446744073709551616 + 16447767134282982033) * 18446744073709551616 + 614866822587796256) * 18446744073709551616 + 6019074241984756742) * 18446744073709551616 + 2180594858196538485) * 18446744073709551616 + 4908011304402401328) * 18446744073709551616 + 7607171382075560317) * 18446744073709551616 + 3195405179105375425) * 18446744073709551616 + 3473481528795857969) * 18446744073709551616 + 70448155254936579) * 18446744073709551616 + 5201871150510770614) * 18446744073709551616 + 13980757022280572163) * 18446744073709551616 + 4035345662670798849) (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((20124229248099 * 18446744073709551616 + 4941373902629147939) * 18446744073709551616 + 10106236580827566872) * 18446744073709551616 + 2635036868959480090) * 18446744073709551616 + 3550107542921677969) * 18446744073709551616 + 2619010936202348819) * 18446744073709551616 + 2172002547151930249) * 18446744073709551616 + 2216831557411423896) * 18446744073709551616 + 15070049824649133128) * 18446744073709551616 + 13950502790621179271) * 18446744073709551616 + 9878298081580130884) * 18446744073709551616 + 9268726893254860840) * 18446744073709551616 + 5215197111784116772) * 18446744073709551616 + 7136257713730296130) * 18446744073709551616 + 4913692320722358499) * 18446744073709551616 + 2902675599462699794) * 18446744073709551616 + 1181782630753141809) * 18446744073709551616 + 16303506606698549885) * 18446744073709551616 + 11531546174399930565) * 18446744073709551616 + 1298485332907426944) * 18446744073709551616 + 7044255047492915800) * 18446744073709551616 + 9026080378341303307) * 18446744073709551616 + 15245249786844857300) * 18446744073709551616 + 8746485403230478272) * 18446744073709551616 + 5516391932455429667) * 18446744073709551616 + 17459067900062631522) * 18446744073709551616 + 322879981669589279) * 18446744073709551616 + 2211423574269862304) * 18446744073709551616 + 2587967874350426334) * 18446744073709551616 + 7085360892014231585) * 18446744073709551616 + 2219281273090557665) * 18446744073709551616 + 10133671754000498952) * 18446744073709551616 + 17492970982557229092) * 18446744073709551616 + 12752371328632229446) * 18446744073709551616 + 15320721887455149349) * 18446744073709551616 + 9784687310341745183) * 18446744073709551616 + 1765684858774702384) * 18446744073709551616 + 5086285968106983305) * 18446744073709551616 + 2704641115468298818) * 18446744073709551616 + 3652684387884502729) * 18446744073709551616 + 3549914672526837008) * 18446744073709551616 + 17349000971535244361) * 18446744073709551616 + 7078445788977197198) * 18446744073709551616 + 14940770267685955596) * 18446744073709551616 + 1283531429577442418) * 18446744073709551616 + 90697224377097864) * 18446744073709551616 + 10235623427555468155) * 18446744073709551616 + 1590264113108104004) * 18446744073709551616 + 8025988713792214284) * 18446744073709551616 + 4648418662836864035) * 18446744073709551616 + 8237173522561541681) * 18446744073709551616 + 4905265286401237274) * 18446744073709551616 + 5077964338061821868) * 18446744073709551616 + 2547225469781608658) * 18446744073709551616 + 17601293615616304305) * 18446744073709551616 + 776416266777018640) * 18446744073709551616 + 513559942930990856) * 18446744073709551616 + 2333941957396673420) * 18446744073709551616 + 17661455897805669445) * 18446744073709551616 + 440260645776103526) * 18446744073709551616 + 14467868383623828019) * 18446744073709551616 + 67863285617951548) * 18446744073709551616 + 4679273148818264448) * 18446744073709551616 + 14197806949464211778) * 18446744073709551616 + 3544580401419815948) * 18446744073709551616 + 4054917640222675473) * 18446744073709551616 + 8180516818992256561) * 18446744073709551616 + 146086153173351034) * 18446744073709551616 + 13837386615391183826) * 18446744073709551616 + 1255385030008669273) * 18446744073709551616 + 1820065632164945552) * 18446744073709551616 + 10007029457239548611) * 18446744073709551616 + 1013692987658269828) * 18446744073709551616 + 5871042475959055692) * 18446744073709551616 + 4650705797473774626) * 18446744073709551616 + 11064518860555723508) * 18446744073709551616 + 4903348562707382548) * 18446744073709551616 + 27735796203172248) * 18446744073709551616 + 2483751761088153620) * 18446744073709551616 + 3676148965837290769) * 18446744073709551616 + 1318543730936136886) * 18446744073709551616 + 2026955791389026568) * 18446744073709551616 + 10562001094060417933) * 18446744073709551616 + 3535888797175596100) * 18446744073709551616 + 7357793459598595560) * 18446744073709551616 + 9837765752418058786) * 18446744073709551616 + 2643904379269833492) * 18446744073709551616 + 4910660968676200708) * 18446744073709551616 + 14305830194030535105) * 18446744073709551616 + 16792886241103349705) * 18446744073709551616 + 3187723396221964816) * 18446744073709551616 + 18296727242275044218) * 18446744073709551616 + 2443243140733776007) * 18446744073709551616 + 12409735781321663055) * 18446744073709551616 + 1220799341574521915) * 18446744073709551616 + 8800569291634040456) * 18446744073709551616 + 8766586818714804683) * 18446744073709551616 + 1085614644903449348) * 18446744073709551616 + 4206997692915715742) * 18446744073709551616 + 9837880531176692513) * 18446744073709551616 + 13423841635927088226) * 18446744073709551616 + 303202435014107404) * 18446744073709551616 + 14290069580616513442) * 18446744073709551616 + 2281933101108299876) * 18446744073709551616 + 17673305134183493873) * 18446744073709551616 + 851849408911262470) * 18446744073709551616 + 2171170225414833928) * 18446744073709551616 + 6814724889258366592) * 18446744073709551616 + 11603826086301678658) * 18446744073709551616 + 13947121808606006565) * 18446744073709551616 + 9823533055040635412) * 18446744073709551616 + 923531220359663428) * 18446744073709551616 + 4798058879752474781) * 18446744073709551616 + 2857618158148471138) * 18446744073709551616 + 1045073716166426240) * 18446744073709551616 + 595074995091345936) * 18446744073709551616 + 9539618244995064576) * 18446744073709551616 + 16288957800038434948) * 18446744073709551616 + 3186369323830671562) * 18446744073709551616 + 5749971959123346461) * 18446744073709551616 + 63628738990358608) * 18446744073709551616 + 9466623873464835984) * 18446744073709551616 + 148724366726804228) * 18446744073709551616 + 1874027463893386770) * 18446744073709551616 + 6952540863401562784) * 18446744073709551616 + 12682717453626124435) * 18446744073709551616 + 290202908762870017) * 18446744073709551616 + 9252788672200250520) * 18446744073709551616 + 2342947198356391968) * 18446744073709551616 + 17601207957188876504) * 18446744073709551616 + 18179976717026869153) * 18446744073709551616 + 9953134491646871176) * 18446744073709551616 + 433475939517726989) * 18446744073709551616 + 73253967950201920) * 18446744073709551616 + 14275320453497077956) * 18446744073709551616 + 572574271008696839) * 18446744073709551616 + 4404804411566596160) * 18446744073709551616 + 4611714744977526833) * 18446744073709551616 + 9730025016631236770) * 18446744073709551616 + 413505443633070374) * 18446744073709551616 + 3909089408681771536) * 18446744073709551616 + 2334702964717126985) * 18446744073709551616 + 9368090586262319232) * 18446744073709551616 + 7360078478972031564) * 18446744073709551616 + 1159088150077998083) * 18446744073709551616 + 5328322566232755306) * 18446744073709551616 + 9225106241352638440) * 18446744073709551616 + 671027564623298691) * 18446744073709551616 + 18251261893038636830) * 18446744073709551616 + 9835699100042272287) * 18446744073709551616 + 14631931211653051075) * 18446744073709551616 + 9509431298373757181) * 18446744073709551616 + 9253910723816280084) * 18446744073709551616 + 2272504784806709224) * 18446744073709551616 + 3640020108962237600) * 18446744073709551616 + 18196346235554381574) * 18446744073709551616 + 2170607275444635399) * 18446744073709551616 + 16011250979204888344) * 18446744073709551616 + 9294183405289944126) * 18446744073709551616 + 2965654865039043879) * 18446744073709551616 + 9787663961071714805) * 18446744073709551616 + 13634923430665858109) * 18446744073709551616 + 4496312195726446497) * 18446744073709551616 + 10018207431418911137) * 18446744073709551616 + 17595850688090372966) * 18446744073709551616 + 2683339505133047887) * 18446744073709551616 + 10458914917633478936) * 18446744073709551616 + 11669725077139533948) * 18446744073709551616 + 9673799708008454345) * 18446744073709551616 + 1119788854587753436) * 18446744073709551616 + 8800574841870882928) * 18446744073709551616 + 8857520804437303041) * 18446744073709551616 + 10092421676776817283) * 18446744073709551616 + 15952526061013627852) * 18446744073709551616 + 4646464963805060126) * 18446744073709551616 + 16415918839315280116) * 18446744073709551616 + 4887893655529021686) * 18446744073709551616 + 9685126376838760354) * 18446744073709551616 + 2207409296705464236) * 18446744073709551616 + 17619160887735234784) * 18446744073709551616 + 17590647251254394164) * 18446744073709551616 + 11826051394476230279) * 18446744073709551616 + 11597969489773324197) * 18446744073709551616 + 6986101755975841852) * 18446744073709551616 + 14279258945025419657) * 18446744073709551616 + 547509527931134437) * 18446744073709551616 + 3522081317916846408) * 18446744073709551616 + 4355451559908871968) * 18446744073709551616 + 146239674384652801) * 18446744073709551616 + 16216513318833125574) * 18446744073709551616 + 2322826186580920335) * 18446744073709551616 + 974756109510492441) * 18446744073709551616 + 11625199131588300915) * 18446744073709551616 + 1100053419220013253) * 18446744073709551616 + 1080873013718582085) * 18446744073709551616 + 5298901834086827560) * 18446744073709551616 + 3783890326643054506) * 18446744073709551616 + 5405819709879690498) * 18446744073709551616 + 12191940184711129292) * 18446744073709551616 + 4641078426047224845) * 18446744073709551616 + 1263276153855230562) * 18446744073709551616 + 269372590495167676) * 18446744073709551616 + 15596035904638719906) * 18446744073709551616 + 1513438757269964664) * 18446744073709551616 + 37078154733981012) * 18446744073709551616 + 7477708689243649028) * 18446744073709551616 + 10995417866177110663) * 18446744073709551616 + 8256155421958593585) * 18446744073709551616 + 2372643367456157999) * 18446744073709551616 + 1483405566386008162) * 18446744073709551616 + 9761150611645155743) * 18446744073709551616 + 1771247314270568521) * 18446744073709551616 + 1850983970587610044) * 18446744073709551616 + 14125387558107576945) * 18446744073709551616 + 15869859265985017068) * 18446744073709551616 + 4051098484348701452) * 18446744073709551616 + 17637404406645425409) * 18446744073709551616 + 9880335098073583734) * 18446744073709551616 + 14723450132236184724) * 18446744073709551616 + 1060009642319692664) * 18446744073709551616 + 7044151092100156512) * 18446744073709551616 + 8531541901346509272) * 18446744073709551616 + 669039644837544067) * 18446744073709551616 + 12854014239134772260) * 18446744073709551616 + 11562058850890030105) * 18446744073709551616 + 16306491592192376372) * 18446744073709551616 + 2449422327591508203) * 18446744073709551616 + 13839690900545660068) * 18446744073709551616 + 2119385958742009304) * 18446744073709551616 + 7062676767207325728) * 18446744073709551616 + 16940433435434431395) * 18446744073709551616 + 1339637854992074468) * 18446744073709551616 + 8215042895490108288) * 18446744073709551616 + 2371939611504618547) * 18446744073709551616 + 9335002500791170053) * 18446744073709551616 + 7237285640499382475) * 18446744073709551616 + 9262940674147901) * 18446744073709551616 + 3356043829191067216) * 18446744073709551616 + 14125318343094598177) * 18446744073709551616 + 11218735751891014502) * 18446744073709551616 + 5555527759636778894) * 18446744073709551616 + 8675700021672519962) * 18446744073709551616 + 12162265810355130996) * 18446744073709551616 + 17025919234252550738) * 18446744073709551616 + 5537499160650105765) * 18446744073709551616 + 1893984148287537180) * 18446744073709551616 + 8399028807555127090) * 18446744073709551616 + 5408414993261802513) * 18446744073709551616 + 10383226858197277644) * 18446744073709551616 + 8819884414500802589) * 18446744073709551616 + 5143773110026021) * 18446744073709551616 + 208372166305050855) * 18446744073709551616 + 11862602967011419289) * 18446744073709551616 + 1842618803589456668) * 18446744073709551616 + 3549458831852545200) * 18446744073709551616 + 16665091530088528314) * 18446744073709551616 + 12546136394309167559) * 18446744073709551616 + 199235301049217956) * 18446744073709551616 + 17639494054167784489) * 18446744073709551616 + 9340617397436571656) * 18446744073709551616 + 2624475302125912523) * 18446744073709551616 + 14501729941004060192) * 18446744073709551616 + 4103216439900849708) * 18446744073709551616 + 7099466057745785280) * 18446744073709551616 + 14202243149784444495) * 18446744073709551616 + 4915069999551549259) * 18446744073709551616 + 9333433856846607665) * 18446744073709551616 + 11023853682248401010) * 18446744073709551616 + 7151497549761507526) * 18446744073709551616 + 14868751418347570069) * 18446744073709551616 + 5353011001460216418) * 18446744073709551616 + 6622873351451085880) * 18446744073709551616 + 14199343857373070290) * 18446744073709551616 + 16024300893323191524) * 18446744073709551616 + 11559487062966410252) * 18446744073709551616 + 2992657553374491651) * 18446744073709551616 + 2472758571428298972) * 18446744073709551616 + 6811812549042026014) * 18446744073709551616 + 874129397142210228) * 18446744073709551616 + 280227035058143336) * 18446744073709551616 + 14562523928715606275) * 18446744073709551616 + 1805873928177451463) * 18446744073709551616 + 2257925805306918973) * 18446744073709551616 + 1209735994957117471) * 18446744073709551616 + 8291158150540570727) * 18446744073709551616 + 14345709890769056040) * 18446744073709551616 + 9293332863899836424) * 18446744073709551616 + 4068481216336498021) * 18446744073709551616 + 2856888081074821544) * 18446744073709551616 + 13874553485098248966) * 18446744073709551616 + 2678959050579248838) * 18446744073709551616 + 289244375648097) * 18446744073709551616 + 13962043921108465776) * 18446744073709551616 + 11978789352224768392) * 18446744073709551616 + 1013318321476669823) * 18446744073709551616 + 18508891262323810) * 18446744073709551616 + 6549958121750435506) * 18446744073709551616 + 5408243051153600835) * 18446744073709551616 + 6145699810762612422) * 18446744073709551616 + 7651513599161009948) * 18446744073709551616 + 165801202796658836) * 18446744073709551616 + 9475347432978551988) * 18446744073709551616 + 14717886453897478148) * 18446744073709551616 + 1626444938734782201) * 18446744073709551616 + 2667111168815732932) * 18446744073709551616 + 12991829869725038375) * 18446744073709551616 + 11680977405350086405) * 18446744073709551616 + 3054621973439649816) * 18446744073709551616 + 14735017402972905527) * 18446744073709551616 + 11036101308360548649) * 18446744073709551616 + 2710765393938106687) * 18446744073709551616 + 10143336191042179664) * 18446744073709551616 + 3987839709921282640) * 18446744073709551616 + 14421355459572400529) * 18446744073709551616 + 13366798990797461932) * 18446744073709551616 + 4047771937483099335) * 18446744073709551616 + 15043187071156187393) * 18446744073709551616 + 11076603751049631853) * 18446744073709551616 + 16165730792617261253) * 18446744073709551616 + 988550730450486124) * 18446744073709551616 + 7044111012338504312) * 18446744073709551616 + 7863352190593174448) * 18446744073709551616 + 147952382839026755) * 18446744073709551616 + 6924645865966589894) * 18446744073709551616 + 5921779498502588187) * 18446744073709551616 + 3570525018712884884) * 18446744073709551616 + 16245073888636379352) * 18446744073709551616 + 15156983569275359236) * 18446744073709551616 + 828878993276126913) * 18446744073709551616 + 2667080382489217344) * 18446744073709551616 + 15392903760616240292) * 18446744073709551616 + 10813838486943589926) * 18446744073709551616 + 10390527879546451724) * 18446744073709551616 + 5824223595037935668) * 18446744073709551616 + 16475885905078220362) * 18446744073709551616 + 482717092228456743) * 18446744073709551616 + 933524157187547945) * 18446744073709551616 + 2364832406802074992) * 18446744073709551616 + 551328128725287209) * 18446744073709551616 + 12447123456845179628) * 18446744073709551616 + 4770835001235984653) * 18446744073709551616 + 5875445555288822530) * 18446744073709551616 + 5239375357498663018) * 18446744073709551616 + 3407312899983178515) * 18446744073709551616 + 10176313295453233996) * 18446744073709551616 + 137559350545924152) * 18446744073709551616 + 7589216508885211716) * 18446744073709551616 + 10668215976837551043) * 18446744073709551616 + 4574084471981132114) * 18446744073709551616 + 11124217824278587025) * 18446744073709551616 + 6975026512399862275) * 18446744073709551616 + 16376214632970130635) * 18446744073709551616 + 11423489758575277215) * 18446744073709551616 + 10984925231455765788) * 18446744073709551616 + 3761202890779495620) * 18446744073709551616 + 13854856271337299729) * 18446744073709551616 + 9983153010161485798) * 18446744073709551616 + 9512292085977948233) * 18446744073709551616 + 4670196016038559027) * 18446744073709551616 + 7357783179615074505) * 18446744073709551616 + 5078482043989502339) * 18446744073709551616 + 10989010692145618993) * 18446744073709551616 + 2495014582846885101) * 18446744073709551616 + 16836261854303642305) * 18446744073709551616 + 11284002794123585283) * 18446744073709551616 + 3756723448499929612) * 18446744073709551616 + 16017622089731356026) * 18446744073709551616 + 5875690103754619488) * 18446744073709551616 + 12190163172192403663) * 18446744073709551616 + 5233295066645218100) * 18446744073709551616 + 176090638780760160) * 18446744073709551616 + 7358928189655554427) * 18446744073709551616 + 15081633660493272115) * 18446744073709551616 + 2398722633235742994) * 18446744073709551616 + 6365876844687892369) * 18446744073709551616 + 4092729725957829682) * 18446744073709551616 + 8210089233525526731) * 18446744073709551616 + 4649515266797121560) * 18446744073709551616 + 11047341759981217360) * 18446744073709551616 + 86455700843350336) * 18446744073709551616 + 14510185009497584198) * 18446744073709551616 + 2637168803950150662) * 18446744073709551616 + 4901202986411799040) * 18446744073709551616 + 2362241944442525745) * 18446744073709551616 + 17519311451230860387) * 18446744073709551616 + 9671482137270976909) * 18446744073709551616 + 4411493944494591816) * 18446744073709551616 + 3564495857054354517) * 18446744073709551616 + 9729501854165577985) * 18446744073709551616 + 9944216847560368000) * 18446744073709551616 + 2095915470738461708) * 18446744073709551616 + 5325654042437947442) * 18446744073709551616 + 8180648469948833889) * 18446744073709551616 + 12629272876228827728) * 18446744073709551616 + 10099330711681258248) * 18446744073709551616 + 8800459943305123966) * 18446744073709551616 + 6966005603132773816) * 18446744073709551616 + 14972740768497152593) * 18446744073709551616 + 7068577192744894592) * 18446744073709551616 + 7376951509617451543) * 18446744073709551616 + 18091535819453364931) * 18446744073709551616 + 14050159986378576062) * 18446744073709551616 + 16474272230972297255) * 18446744073709551616 + 1711386051278800354) * 18446744073709551616 + 17641410605025794356) * 18446744073709551616 + 6362531149264072528) * 18446744073709551616 + 943297213151438981) * 18446744073709551616 + 12449060771789358489) * 18446744073709551616 + 908826067595571998) * 18446744073709551616 + 17514651789537562631) * 18446744073709551616 + 16565930147414442360) * 18446744073709551616 + 13623594586602269752) * 18446744073709551616 + 3388014339944500153) * 18446744073709551616 + 2955943083604843113) * 18446744073709551616 + 8542524322879777763) * 18446744073709551616 + 1454319248002502923) * 18446744073709551616 + 12505095200080849177) * 18446744073709551616 + 12154947460156137564) * 18446744073709551616 + 17243771045934443279) * 18446744073709551616 + 5420512082336682609) * 18446744073709551616 + 3596316272473227420) * 18446744073709551616 + 6665382622464513808) * 18446744073709551616 + 471617820250141762) * 18446744073709551616 + 15736132792458718988) * 18446744073709551616 + 9680107239209376143) * 18446744073709551616 + 8180865073745870340) * 18446744073709551616 + 3665369317538581687) * 18446744073709551616 + 17551916887025570) * 18446744073709551616 + 1631164581410440624) * 18446744073709551616 + 10674330570414984272) * 18446744073709551616 + 13088762728393485638) * 18446744073709551616 + 2672493112500757892) * 18446744073709551616 + 16155488083822321804) * 18446744073709551616 + 10688878273478214700) * 18446744073709551616 + 17735622228466939271) * 18446744073709551616 + 393049235650623799) * 18446744073709551616 + 11010310756471875104) * 18446744073709551616 + 2215775480626612136) * 18446744073709551616 + 7099219556417929896) * 18446744073709551616 + 17618117691461228649) * 18446744073709551616 + 3543176865009157387) * 18446744073709551616 + 631811792787597056) * 18446744073709551616 + 4712367356282171480) * 18446744073709551616 + 16810015551108014667) * 18446744073709551616 + 779236688738206411) * 18446744073709551616 + 8800426356592528448) * 18446744073709551616 + 6425572531669079506) * 18446744073709551616 + 5407453478904591426) * 18446744073709551616 + 14294919310928294220) * 18446744073709551616 + 9536519683678676111) * 18446744073709551616 + 2882878865834083524) * 18446744073709551616 + 10574840883212263599) * 18446744073709551616 + 16474263984634635814) * 18446744073709551616 + 10802748244267304310) * 18446744073709551616 + 10705824088541695220) * 18446744073709551616 + 8720702078337166214) * 18446744073709551616 + 2203855669467072931) * 18446744073709551616 + 14294991160840641597) * 18446744073709551616 + 1201847952119902494) * 18446744073709551616 + 2416767721095747589) * 18446744073709551616 + 5002078903443024112) * 18446744073709551616 + 10988971410140335940) * 18446744073709551616 + 3113294204731329221) * 18446744073709551616 + 16754904381529207273) * 18446744073709551616 + 6275929544180386784) * 18446744073709551616 + 4406420497139499530) * 18446744073709551616 + 12009839371923659898) * 18446744073709551616 + 2392410808669055061) * 18446744073709551616 + 9244248153552933656) * 18446744073709551616 + 767489375593648802) * 18446744073709551616 + 10556804475956615314) * 18446744073709551616 + 5957198156732339314) * 18446744073709551616 + 5497255934324126673) * 18446744073709551616 + 15931661065405901092) * 18446744073709551616 + 12417352401641543957) * 18446744073709551616 + 4202433053616065124) * 18446744073709551616 + 9406384653461979304) * 18446744073709551616 + 16913361113098184610) * 18446744073709551616 + 1462063533887308722) * 18446744073709551616 + 297977550512062848) * 18446744073709551616 + 12087846477727279569) * 18446744073709551616 + 11100731044162349957) * 18446744073709551616 + 3973585108730444605) * 18446744073709551616 + 1199532526902458409) * 18446744073709551616 + 2638709615953060133) * 18446744073709551616 + 9491390376771187020) * 18446744073709551616 + 9292234450577584720) * 18446744073709551616 + 2983531485904505430) * 18446744073709551616 + 5333714153864514025) * 18446744073709551616 + 4838186118435328626) * 18446744073709551616 + 5776191574162214410) * 18446744073709551616 + 4695360058358402865) * 18446744073709551616 + 86273130326134865) * 18446744073709551616 + 15154657646160929359) * 18446744073709551616 + 694687136332710538) * 18446744073709551616 + 8822908723814078576) * 18446744073709551616 + 5830258436303360832) * 18446744073709551616 + 14738470023906734402) * 18446744073709551616 + 7436121297974763550) * 18446744073709551616 + 9822153137852914707) * 18446744073709551616 + 3572277393186163396) * 18446744073709551616 + 9403342029639197854) * 18446744073709551616 + 5936393335007437194) * 18446744073709551616 + 1423998716700197802) * 18446744073709551616 + 7062351208425533744) * 18446744073709551616 + 11547344128948578313) * 18446744073709551616 + 2887928672042190595) * 18446744073709551616 + 12133262970758184704) * 18446744073709551616 + 4656531353846687773) * 18446744073709551616 + 3569687473246825034) * 18446744073709551616 + 356616574036746555) * 18446744073709551616 + 11867154645778694961) * 18446744073709551616 + 2099110715675871704) * 18446744073709551616 + 379685565373874497) * 18446744073709551616 + 3170569995891527247) * 18446744073709551616 + 5631495843929591625) * 18446744073709551616 + 13656889688104002610) * 18446744073709551616 + 641930624974101579) * 18446744073709551616 + 9454502650735409349) * 18446744073709551616 + 700312236794643052) * 18446744073709551616 + 1900852200689090592) * 18446744073709551616 + 5579772087844868937) * 18446744073709551616 + 9892614820250736066) * 18446744073709551616 + 7391111992984246546) * 18446744073709551616 + 6362284679971738770) * 18446744073709551616 + 12682710002453234788) * 18446744073709551616 + 10547765855248744599) * 18446744073709551616 + 13876236690913034244) * 18446744073709551616 + 1362985715547604150) * 18446744073709551616 + 3752007669266546848) * 18446744073709551616 + 10846499937166042512) * 18446744073709551616 + 1878777627471062404) * 18446744073709551616 + 12408562171013835392) * 18446744073709551616 + 13876998154477380635) * 18446744073709551616 + 8072441286432996743) * 18446744073709551616 + 11861007530877583652) * 18446744073709551616 + 952655934420157204) * 18446744073709551616 + 2621559056838691129) * 18446744073709551616 + 9774105056764440833) * 18446744073709551616 + 471972580797467168) * 18446744073709551616 + 947163382840857609) * 18446744073709551616 + 4172730826030728194) * 18446744073709551616 + 1235896426943121465) * 18446744073709551616 + 5053078989901535440) * 18446744073709551616 + 9873130376697823810) * 18446744073709551616 + 171459600490597450) * 18446744073709551616 + 5270935720931103300) * 18446744073709551616 + 10667090076897166210) * 18446744073709551616 + 4986022595126399180) * 18446744073709551616 + 4632022796426282002) * 18446744073709551616 + 741696469068971764) * 18446744073709551616 + 4773333336531703947) * 18446744073709551616 + 1763236985778145186) * 18446744073709551616 + 1257365800667808654) * 18446744073709551616 + 7062234767026490616) * 18446744073709551616 + 9387234761062491060) * 18446744073709551616 + 12254666547572247172) * 18446744073709551616 + 8283881309688896537) * 18446744073709551616 + 37647932159180834) * 18446744073709551616 + 9664180202024523777) * 18446744073709551616 + 9541760926831223062) * 18446744073709551616 + 12752093907722487328) * 18446744073709551616 + 2364846171501168848) * 18446744073709551616 + 118332491918606753) * 18446744073709551616 + 1765640354257716719) * 18446744073709551616 + 4907889022395798408) * 18446744073709551616 + 6082186124510506642) * 18446744073709551616 + 9301829959028868160) * 18446744073709551616 + 13837348095917120465) * 18446744073709551616 + 624179987834204712) * 18446744073709551616 + 7046184742400135814) * 18446744073709551616 + 4947546285962301704) * 18446744073709551616 + 14972358138450555553) * 18446744073709551616 + 14130220918836594432) * 18446744073709551616 + 9098186277742713616) * 18446744073709551616 + 9803430975410279424) * 18446744073709551616 + 10521816383873937543) * 18446744073709551616 + 4661300433667563558) * 18446744073709551616 + 1223373847840490556) * 18446744073709551616 + 10575046769058611232) * 18446744073709551616 + 9734662825386189220) * 18446744073709551616 + 10957398695446202884) * 18446744073709551616 + 3527517076339100464) * 18446744073709551616 + 16178427775425062433) * 18446744073709551616 + 3680022056382433281) * 18446744073709551616 + 298015763621109984) * 18446744073709551616 + 10110726026658173520) * 18446744073709551616 + 2366538320421357612) * 18446744073709551616 + 577609483216851585) * 18446744073709551616 + 305418499599122633) * 18446744073709551616 + 3611979913233436808) * 18446744073709551616 + 865997362592610962) * 18446744073709551616 + 9292361342621883451) * 18446744073709551616 + 453205024891211992) * 18446744073709551616 + 550681069303988565) * 18446744073709551616 + 54325587220522144) * 18446744073709551616 + 4516903851581673339) * 18446744073709551616 + 1010905051288200353) * 18446744073709551616 + 14713806317907635718) * 18446744073709551616 + 11256082330811472144) * 18446744073709551616 + 1767999329795125) * 18446744073709551616 + 4744007711019040895) * 18446744073709551616 + 6829778680741343264) * 18446744073709551616 + 1072299845987402602) * 18446744073709551616 + 3801391031971042672) * 18446744073709551616 + 9107580537002008326) * 18446744073709551616 + 2202105246902963011) * 18446744073709551616 + 14728145047326352792) * 18446744073709551616 + 17902244355796844058) * 18446744073709551616 + 9338512619759721475) * 18446744073709551616 + 2588444787599376634) * 18446744073709551616 + 4400152455711196734) * 18446744073709551616 + 2041002603928848080) * 18446744073709551616 + 7512982767457730880) * 18446744073709551616 + 16829143049140975168) * 18446744073709551616 + 5485138141692859399) * 18446744073709551616 + 13972562722636812825) * 18446744073709551616 + 17357449934474878006) * 18446744073709551616 + 2324454413144388561) * 18446744073709551616 + 555498579366830561) * 18446744073709551616 + 3625658391805054076) * 18446744073709551616 + 4127041203057659264) * 18446744073709551616 + 15025899962566587169) * 18446744073709551616 + 17033362513856592554) * 18446744073709551616 + 13275819340663857679) * 18446744073709551616 + 4256543322539280996) * 18446744073709551616 + 10512581310315040888) * 18446744073709551616 + 10548059424786612641) * 18446744073709551616 + 1078616815802483643) * 18446744073709551616 + 2666654766786779380) * 18446744073709551616 + 8542273215900163466) * 18446744073709551616 + 12542169356237924803) * 18446744073709551616 + 12318543261194054052) * 18446744073709551616 + 17614864993133079581) * 18446744073709551616 + 119079827151468645) * 18446744073709551616 + 2558662932860281047) * 18446744073709551616 + 9297799903692038161) * 18446744073709551616 + 2074233145515902761) * 18446744073709551616 + 2703164957176371728) * 18446744073709551616 + 16413721173663692972) * 18446744073709551616 + 4043181985334088583) * 18446744073709551616 + 605808376376574026) * 18446744073709551616 + 4674636015926546999) * 18446744073709551616 + 11978761108519246216) * 18446744073709551616 + 497763222365258168) * 18446744073709551616 + 10556679131627362460) * 18446744073709551616 + 3939585463808298393) * 18446744073709551616 + 10324159949116170833) * 18446744073709551616 + 12695929750115871680) * 18446744073709551616 + 7220898768824641549) * 18446744073709551616 + 7192537420615865348) * 18446744073709551616 + 2425630956329963625) * 18446744073709551616 + 13872270417782765479) * 18446744073709551616 + 10134173685928985260) * 18446744073709551616 + 3814905238232272124) * 18446744073709551616 + 7609018709352454326) * 18446744073709551616 + 2021240829337266306) * 18446744073709551616 + 15317605867157760525) * 18446744073709551616 + 3776620664727807514) * 18446744073709551616 + 4118555722600818152) * 18446744073709551616 + 9438634360986255546) * 18446744073709551616 + 2665105763834079537) * 18446744073709551616 + 1586557938851431648) * 18446744073709551616 + 7485657900697655608) * 18446744073709551616 + 15060314678612603904) * 18446744073709551616 + 1087942686905554694) * 18446744073709551616 + 8811859172667792506) * 18446744073709551616 + 2363317730676338739) * 18446744073709551616 + 7586904717176590923) * 18446744073709551616 + 460714213260808543) * 18446744073709551616 + 3530999134403166314) * 18446744073709551616 + 3679244190482566331) * 18446744073709551616 + 1586846812075745793) * 18446744073709551616 + 10815852771712197930) * 18446744073709551616 + 13272796740159253772) * 18446744073709551616 + 10075544409002408643) * 18446744073709551616 + 15094203106485138521) * 18446744073709551616 + 10548041282844094880) * 18446744073709551616 + 9923909679472821020) * 18446744073709551616 + 171573294385219904) * 18446744073709551616 + 7124305595167217815) * 18446744073709551616 + 11676720096237160194) * 18446744073709551616 + 17191349654291788452) * 18446744073709551616 + 14147796924293664533) * 18446744073709551616 + 2423370154189834342) * 18446744073709551616 + 7087032426815453379) * 18446744073709551616 + 9298914535114055731) * 18446744073709551616 + 1747418147839067656) * 18446744073709551616 + 135955661845449408) * 18446744073709551616 + 13809453001288462290) * 18446744073709551616 + 5771318538482635653) * 18446744073709551616 + 7549162135062936162) * 18446744073709551616 + 1782494047409565742) * 18446744073709551616 + 5274583316497594576) * 18446744073709551616 + 14193207350515745142) * 18446744073709551616 + 3607566375383285818) * 18446744073709551616 + 3355832732992277395) * 18446744073709551616 + 1010430062251500033) * 18446744073709551616 + 4324028176456244132) * 18446744073709551616 + 11542074126994974475) * 18446744073709551616 + 6453805230820872948) * 18446744073709551616 + 4713124868276681817) * 18446744073709551616 + 10984891559297041185) * 18446744073709551616 + 10023198325232370328) * 18446744073709551616 + 302087528590130452) * 18446744073709551616 + 6349662246867768806) * 18446744073709551616 + 2272887408488974082) * 18446744073709551616 + 13156124306563443876) * 18446744073709551616 + 12705435778283683603) * 18446744073709551616 + 11645052653939246180) * 18446744073709551616 + 16334772801621835947) * 18446744073709551616 + 6156514581287702340) * 18446744073709551616 + 1451890306622571849) * 18446744073709551616 + 9728516904318945856) * 18446744073709551616 + 12079973973401676198) * 18446744073709551616 + 4401357220245768197) * 18446744073709551616 + 3019807116190894082) * 18446744073709551616 + 13881080349213098024) * 18446744073709551616 + 11537118656396401812) * 18446744073709551616 + 363078266610008384) * 18446744073709551616 + 7093344995134902872) * 18446744073709551616 + 2857038168699996633) * 18446744073709551616 + 9891286610164187937) * 18446744073709551616 + 4155380568051174878) * 18446744073709551616 + 9810750029413064969) * 18446744073709551616 + 11534709092165772532) * 18446744073709551616 + 4697616565540042827) * 18446744073709551616 + 13872254337424742306) * 18446744073709551616 + 675561404648407627) * 18446744073709551616 + 2666448164760337684) * 18446744073709551616 + 4692337494187772497) * 18446744073709551616 + 11638560170728514208) * 18446744073709551616 + 7219623327951261489) * 18446744073709551616 + 306482750832006411) * 18446744073709551616 + 6926682599612040193) * 18446744073709551616 + 2333428111476680833) * 18446744073709551616 + 4400074364378704172) * 18446744073709551616 + 815616098107965876) * 18446744073709551616 + 7268985932235151520) * 18446744073709551616 + 10664796913255851200) * 18446744073709551616 + 1013970894587679044) * 18446744073709551616 + 425733001506254433) * 18446744073709551616 + 13867468343286588954) * 18446744073709551616 + 662323971475443920) * 18446744073709551616 + 13995050057954701420) * 18446744073709551616 + 1817245933302957608) * 18446744073709551616 + 2630171529732917520) * 18446744073709551616 + 271405129570321744) * 18446744073709551616 + 11313526216576994176) * 18446744073709551616 + 1163078088951146504) * 18446744073709551616 + 17570376638179453123) * 18446744073709551616 + 15063803808270593094) * 18446744073709551616 + 15173791842183517348) * 18446744073709551616 + 534321987972588078) * 18446744073709551616 + 7246535003908577428) * 18446744073709551616 + 3480227066699125088) * 18446744073709551616 + 2704596372613498593) * 18446744073709551616 + 1874359986108773760) * 18446744073709551616 + 7787638626801682449) * 18446744073709551616 + 5162963985116712331) * 18446744073709551616 + 116075789366132873) * 18446744073709551616 + 923280531936911413) * 18446744073709551616 + 477396414108942512) * 18446744073709551616 + 72657196186309248) * 18446744073709551616 + 9745059807259009423) * 18446744073709551616 + 5336649171390369603) * 18446744073709551616 + 12792195279108498761) * 18446744073709551616 + 16748364523690418711) * 18446744073709551616 + 16801816136634388688) * 18446744073709551616 + 14007435232378343545) * 18446744073709551616 + 1844281825926759978) * 18446744073709551616 + 388176054791374928) * 18446744073709551616 + 901885428772110945) * 18446744073709551616 + 504562050584559936) * 18446744073709551616 + 2026780704883845000) * 18446744073709551616 + 1427997349019513027) * 18446744073709551616 + 17360076667848293430) * 18446744073709551616 + 15160833272613430422) * 18446744073709551616 + 416815799138279766) * 18446744073709551616 + 3742623341667945628) * 18446744073709551616 + 1334800541650522112) * 18446744073709551616 + 2848518040226105313) * 18446744073709551616 + 18015296793322487168) * 18446744073709551616 + 5493969462299149583) * 18446744073709551616 + 9773382469549284651) * 18446744073709551616 + 138648557529987181) * 18446744073709551616 + 1784603356884459583) * 18446744073709551616 + 1103404462519009444) * 18446744073709551616 + 72595414153656864) * 18446744073709551616 + 8732805391997214217) * 18446744073709551616 + 3174355045913299266) * 18446744073709551616 + 17348992850012991233) * 18446744073709551616 + 5203769268021245445) * 18446744073709551616 + 2268187832314640) * 18446744073709551616 + 14101200487680540899) * 18446744073709551616 + 5303091523140470406) * 18446744073709551616 + 1360992022338044712) * 18446744073709551616 + 14537941078143545664) * 18446744073709551616 + 16895861433887111692) * 18446744073709551616 + 9516880356725235591) * 18446744073709551616 + 4037267196674591744) * 18446744073709551616 + 9288272361876688953) * 18446744073709551616 + 1771634754539365159) * 18446744073709551616 + 477817531974025556) * 18446744073709551616 + 337931609259081972) * 18446744073709551616 + 2143825693075508720) * 18446744073709551616 + 1045600400505045280) * 18446744073709551616 + 5332403652235652797) * 18446744073709551616 + 4338970344509359117) * 18446744073709551616 + 11971982653642727625) * 18446744073709551616 + 16262046221310498922) * 18446744073709551616 + 11027122015354644000) * 18446744073709551616 + 603517000522416528) * 18446744073709551616 + 333728175099281608) * 18446744073709551616 + 1297072101979200015) * 18446744073709551616 + 4903564718149668803) * 18446744073709551616 + 3857088545864862514) * 18446744073709551616 + 1757838701012741657) * 18446744073709551616 + 446714476377813384) * 18446744073709551616 + 195915797871456402) * 18446744073709551616 + 123922110700109898) * 18446744073709551616 + 1774452390658671152) * 18446744073709551616 + 162283522533815376) * 18446744073709551616 + 14013548790176034840) * 18446744073709551616 + 9085990503000185861) * 18446744073709551616 + 16883927869022107282) * 18446744073709551616 + 13883781918044781604) * 18446744073709551616 + 5075011985776005523) * 18446744073709551616 + 9378963104955793780) * 18446744073709551616 + 14218067853095075872) * 18446744073709551616 + 3326673683460655975) * 18446744073709551616 + 12467560057623644577) * 18446744073709551616 + 7549317975493335333) * 18446744073709551616 + 2606548822620785418) * 18446744073709551616 + 17520275173058720964) * 18446744073709551616 + 94016835753662497) * 18446744073709551616 + 9232426646275190596) * 18446744073709551616 + 766913231385805473) * 18446744073709551616 + 2702527240143378968) * 18446744073709551616 + 4723427290393741379) * 18446744073709551616 + 1514354659193524354) * 18446744073709551616 + 10856913477871641490) * 18446744073709551616 + 9822712802175789588) * 18446744073709551616 + 1102829917990876113) * 18446744073709551616 + 177201010031521947) * 18446744073709551616 + 7086498886048962672) * 18446744073709551616 + 1371694672331015345) * 18446744073709551616 + 10575108092472091600) * 18446744073709551616 + 10606426037146625100) * 18446744073709551616 + 4616752890267048324) * 18446744073709551616 + 579981388638371841) * 18446744073709551616 + 12700151225267875875) * 18446744073709551616 + 11862500863120033698) * 18446744073709551616 + 313865224162091282) * 18446744073709551616 + 14087409487304697076) * 18446744073709551616 + 2419108171595450436) * 18446744073709551616 + 10809792299073562721) * 18446744073709551616 + 158787621429459468) * 18446744073709551616 + 14706441146643715331) * 18446744073709551616 + 16251806569333913606) * 18446744073709551616 + 11591705928969308203) * 18446744073709551616 + 9266190318444704336) * 18446744073709551616 + 551593663878218209) * 18446744073709551616 + 16753652932980132232) * 18446744073709551616 + 4225695989089831875) * 18446744073709551616 + 2811320983105311681) * 18446744073709551616 + 14414264159341408258) * 18446744073709551616 + 1168544431322713101) * 18446744073709551616 + 13837317384853218452) * 18446744073709551616 + 121009916863623273) * 18446744073709551616 + 8802342908563413142) * 18446744073709551616 + 922181320151139106) * 18446744073709551616 + 5512842613239330032) * 18446744073709551616 + 6997001934474057670) * 18446744073709551616 + 9082567697396501121) * 18446744073709551616 + 15619892480497989636) * 18446744073709551616 + 16166517865111948310) * 18446744073709551616 + 4648852811038421023) * 18446744073709551616 + 193668808454848680) * 18446744073709551616 + 40623657187890544) * 18446744073709551616 + 1469499532802852089) * 18446744073709551616 + 2882994077672270304) * 18446744073709551616 + 11021628026300933437) * 18446744073709551616 + 1158085292398824196) * 18446744073709551616 + 8403578582235944229) * 18446744073709551616 + 9261711596124270625) * 18446744073709551616 + 949151516785640258) * 18446744073709551616 + 284183631940780276) * 18446744073709551616 + 7368021148404750640) * 18446744073709551616 + 2090070510546061056) * 18446744073709551616 + 5621460049100542080) * 18446744073709551616 + 15278391813839270657) * 18446744073709551616 + 3465881927672569350) * 18446744073709551616 + 1100288946560135955) * 18446744073709551616 + 13886154973454266411) * 18446744073709551616 + 7045904916682527358) * 18446744073709551616 + 362877330618974513) * 18446744073709551616 + 10358442722691932784) * 18446744073709551616 + 2535852119076898880) * 18446744073709551616 + 11386226045694779264) * 18446744073709551616 + 17297693348355651586) * 18446744073709551616 + 8078051284554956806) * 18446744073709551616 + 6817890250002626466) * 18446744073709551616 + 50405737620856872) * 18446744073709551616 + 14118806142495305952) * 18446744073709551616 + 311449871451357428) * 18446744073709551616 + 10808763967908136544) * 18446744073709551616 + 1757089997999572248) * 18446744073709551616 + 9224006034174001920) * 18446744073709551616 + 8079317200403436550) * 18446744073709551616 + 6919783507564746753) * 18446744073709551616 + 10133374307926143) 18 6 13 11 1 7
def s34Data : (Nat → Nat × Nat) := fun i => decodeNode 11 24 (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((1231322673 * 18446744073709551616 + 323188130466882671) * 18446744073709551616 + 7053859990754505188) * 18446744073709551616 + 4756122441634555722) * 18446744073709551616 + 7206913083621630977) * 18446744073709551616 + 1820579055288601059) * 18446744073709551616 + 16803462271908168338) * 18446744073709551616 + 9491470852118160312) * 18446744073709551616 + 86615443194726883) * 18446744073709551616 + 12480015171519228953) * 18446744073709551616 + 16982055787878826906) * 18446744073709551616 + 7044592309770977667) * 18446744073709551616 + 5188502209366802945) * 18446744073709551616 + 4846288965813289788) * 18446744073709551616 + 7064805629662677571) * 18446744073709551616 + 3997722256779458122) * 18446744073709551616 + 4842911265911358254) * 18446744073709551616 + 8800926483429929443) * 18446744073709551616 + 2961647990932185697) * 18446744073709551616 + 14060627002300416798) * 18446744073709551616 + 7044506137690636899) * 18446744073709551616 + 1763795965862680186) * 18446744073709551616 + 4833059641139249936) * 18446744073709551616 + 1851841989076320835) * 18446744073709551616 + 604259735686022913) * 18446744073709551616 + 9441367959655254789) * 18446744073709551616 + 135954620877994531) * 18446744073709551616 + 34378423115906682) * 18446744073709551616 + 4827095614867145467) * 18446744073709551616 + 8800869720601950754) * 18446744073709551616 + 17242421428247260514) * 18446744073709551616 + 787085445642207976) * 18446744073709551616 + 8845886923171389890) * 18446744073709551616 + 15729458128894479994) * 18446744073709551616 + 2504390356889088705) * 18446744073709551616 + 5288001228333854978) * 18446744073709551616 + 12002799591241196154) * 18446744073709551616 + 11718219044260790925) * 18446744073709551616 + 5287944262569886018) * 18446744073709551616 + 9978325853280565626) * 18446744073709551616 + 2482998600982970997) * 18446744073709551616 + 5326198468035037538) * 18446744073709551616 + 8458396111858724986) * 18446744073709551616 + 2481027932429574766) * 18446744073709551616 + 1822389947691892962) * 18446744073709551616 + 7638248303991872001) * 18446744073709551616 + 16309585262248821333) * 18446744073709551616 + 83971903149310082) * 18446744073709551616 + 4783599240698014209) * 18446744073709551616 + 11685152604768838184) * 18446744073709551616 + 29880853092268578) * 18446744073709551616 + 2693647518362903649) * 18446744073709551616 + 13989360983699202593) * 18446744073709551616 + 7116276859571567138) * 18446744073709551616 + 1468668345895228489) * 18446744073709551616 + 7067328321804126740) * 18446744073709551616 + 3531407052105861506) * 18446744073709551616 + 1403471670454389882) * 18446744073709551616 + 2451754533106835974) * 18446744073709551616 + 1824527607132389697) * 18446744073709551616 + 17805334976294670873) * 18446744073709551616 + 11659672245749531077) * 18446744073709551616 + 3540325505787763105) * 18446744073709551616 + 12074856055707900794) * 18446744073709551616 + 2421610870248442264) * 18446744073709551616 + 5334961681859771073) * 18446744073709551616 + 10462426607038598802) * 18446744073709551616 + 9334328022334013828) * 18446744073709551616 + 198583899998347713) * 18446744073709551616 + 9329806383283005465) * 18446744073709551616 + 11630547692982772070) * 18446744073709551616 + 110732341116434977) * 18446744073709551616 + 7161217514687520866) * 18446744073709551616 + 13933910341268939101) * 18446744073709551616 + 5386688308927160769) * 18446744073709551616 + 6526420996954607969) * 18446744073709551616 + 13929996766742085963) * 18446744073709551616 + 7043991767007977921) * 18446744073709551616 + 5129882856646067761) * 18446744073709551616 + 91789022409658666) * 18446744073709551616 + 18342057020293361) * 18446744073709551616 + 2594145000881200274) * 18446744073709551616 + 9302882606481285402) * 18446744073709551616 + 5287536448421597825) * 18446744073709551616 + 1743325267763468386) * 18446744073709551616 + 11607934448293806358) * 18446744073709551616 + 18320381661491785) * 18446744073709551616 + 1540804005260235569) * 18446744073709551616 + 16794515273827895566) * 18446744073709551616 + 7079955801419160137) * 18446744073709551616 + 1043358526107356442) * 18446744073709551616 + 652232810354067724) * 18446744073709551616 + 10556731725391141169) * 18446744073709551616 + 577130387816384146) * 18446744073709551616 + 9297253106605271300) * 18446744073709551616 + 10556721315060992585) * 18446744073709551616 + 7398616201232018) * 18446744073709551616 + 9294586241002606844) * 18446744073709551616 + 12313117987878673008) * 18446744073709551616 + 18093757939194067736) * 18446744073709551616 + 17364580269687447799) * 18446744073709551616 + 7043901714154861032) * 18446744073709551616 + 17798763351948457521) * 18446744073709551616 + 9869076118563864818) * 18446744073709551616 + 3623411991847239984) * 18446744073709551616 + 17407117280069873713) * 18446744073709551616 + 9867547866020071662) * 18446744073709551616 + 1894025956304976496) * 18446744073709551616 + 17078090609560972666) * 18446744073709551616 + 2372272860023544044) * 18446744073709551616 + 198416779186960928) * 18446744073709551616 + 16816934591778580809) * 18446744073709551616 + 16206486833930576104) * 18446744073709551616 + 31778298218779264) * 18446744073709551616 + 16450031933856998146) * 18446744073709551616 + 5252042075281719520) * 18446744073709551616 + 8800279968943542912) * 18446744073709551616 + 15853208194937052161) * 18446744073709551616 + 2944362537931686107) * 18446744073709551616 + 7066389237617818144) * 18446744073709551616 + 15736264129629444242) * 18446744073709551616 + 9283742135125418198) * 18446744073709551616 + 7093405128443971984) * 18446744073709551616 + 15420862604928669074) * 18446744073709551616 + 9283179013341348051) * 18446744073709551616 + 8800265986139947504) * 18446744073709551616 + 15132218795243393281) * 18446744073709551616 + 4094054055168606416) * 18446744073709551616 + 8800262586404713024) * 18446744073709551616 + 14988622570086518626) * 18446744073709551616 + 13893377976560099535) * 18446744073709551616 + 10556664551830354512) * 18446744073709551616 + 14844551351857892865) * 18446744073709551616 + 9281357328622317774) * 18446744073709551616 + 8802511396115644952) * 18446744073709551616 + 14772361812129664257) * 18446744073709551616 + 6398771989032507597) * 18446744073709551616 + 34003026315082272) * 18446744073709551616 + 14727413774105496578) * 18446744073709551616 + 5245701947246428363) * 18446744073709551616 + 3607606717145880800) * 18446744073709551616 + 14627938754640267898) * 18446744073709551616 + 8127442930596724938) * 18446744073709551616 + 8800256196029866432) * 18446744073709551616 + 14556171427377105274) * 18446744073709551616 + 2362500915487994057) * 18446744073709551616 + 63272025846217248) * 18446744073709551616 + 14432471961400559617) * 18446744073709551616 + 17350251880008786119) * 18446744073709551616 + 7068618838757564872) * 18446744073709551616 + 14366976247252698881) * 18446744073709551616 + 11008928895913828550) * 18446744073709551616 + 7079876738180080096) * 18446744073709551616 + 14281495813392745850) * 18446744073709551616 + 2361296262990532805) * 18446744073709551616 + 144331800200872144) * 18446744073709551616 + 14123843422827103122) * 18446744073709551616 + 9278112463453835458) * 18446744073709551616 + 5352741781299665480) * 18446744073709551616 + 14013628370311495985) * 18446744073709551616 + 11583567929166430400) * 18446744073709551616 + 8822763301592105584) * 18446744073709551616 + 13835498684582772736) * 18446744073709551616 + 15042157070847189183) * 18446744073709551616 + 151080602706051480) * 18446744073709551616 + 13763273960480882554) * 18446744073709551616 + 2359405446475419838) * 18446744073709551616 + 1821915585705769504) * 18446744073709551616 + 13646558594813967689) * 18446744073709551616 + 6970755598446633148) * 18446744073709551616 + 7068606743323632064) * 18446744073709551616 + 13547576135065318218) * 18446744073709551616 + 1203413005695615152) * 18446744073709551616 + 8800227605773038096) * 18446744073709551616 + 12695929582497345378) * 18446744073709551616 + 5237512371857670319) * 18446744073709551616 + 10556629366113985096) * 18446744073709551616 + 12565536290143514185) * 18446744073709551616 + 6966507050855178410) * 18446744073709551616 + 5287412885158001184) * 18446744073709551616 + 12212109246741391433) * 18446744073709551616 + 6964951104394215591) * 18446744073709551616 + 3596308132032622848) * 18446744073709551616 + 12034269830245819747) * 18446744073709551616 + 46631252952539298) * 18446744073709551616 + 5350453594655109696) * 18446744073709551616 + 11642650151744479122) * 18446744073709551616 + 9268127522892218526) * 18446744073709551616 + 189324233423985056) * 18446744073709551616 + 11289082370445056634) * 18446744073709551616 + 12149025043313094810) * 18446744073709551616 + 10556606276368437888) * 18446744073709551616 + 10980269128031442298) * 18446744073709551616 + 2347890260509872277) * 18446744073709551616 + 3530986564313375168) * 18446744073709551616 + 10613260921297998458) * 18446744073709551616 + 8111680159161106578) * 18446744073709551616 + 5325667403216085568) * 18446744073709551616 + 10253087276411161954) * 18446744073709551616 + 6956937313445380234) * 18446744073709551616 + 8822703404779981408) * 18446744073709551616 + 9872242815348541330) * 18446744073709551616 + 9261224307445080198) * 18446744073709551616 + 5287373302737011016) * 18446744073709551616 + 9656070022786745722) * 18446744073709551616 + 8108020984245774469) * 18446744073709551616 + 7043776054678585472) * 18446744073709551616 + 9591084478548705914) * 18446744073709551616 + 2342488806238781570) * 18446744073709551616 + 12312983847452101096) * 18446744073709551616 + 9316083412590690354) * 18446744073709551616 + 5224229617768923264) * 18446744073709551616 + 164522132083067272) * 18446744073709551616 + 9171968215130603290) * 18446744073709551616 + 611928388194109565) * 18446744073709551616 + 5287363513297994112) * 18446744073709551616 + 9007534043165654418) * 18446744073709551616 + 9257430957743489144) * 18446744073709551616 + 10556568892970865280) * 18446744073709551616 + 8537171735656035121) * 18446744073709551616 + 2914727261847584881) * 18446744073709551616 + 8800158336536359400) * 18446744073709551616 + 8156344866763206913) * 18446744073709551616 + 9831720140080840815) * 18446744073709551616 + 8800156032823132464) * 18446744073709551616 + 8026153872896584706) * 18446744073709551616 + 11559749722720829547) * 18446744073709551616 + 144232837437624960) * 18446744073709551616 + 7566162175826356225) * 18446744073709551616 + 11558490232090427494) * 18446744073709551616 + 8800146451287341600) * 18446744073709551616 + 7312201357000205410) * 18446744073709551616 + 1757637474045249636) * 18446744073709551616 + 7043740086607038904) * 18446744073709551616 + 7226413060130366465) * 18446744073709551616 + 6369323389359874144) * 18446744073709551616 + 5296336831030034920) * 18446744073709551616 + 6728906004458658889) * 18446744073709551616 + 9249147339706867802) * 18446744073709551616 + 7084261589739260256) * 18446744073709551616 + 6499028901201730049) * 18446744073709551616 + 9825273153257627737) * 18446744073709551616 + 171233072570071584) * 18446744073709551616 + 6197533998802032225) * 18446744073709551616 + 16164987517387022420) * 18446744073709551616 + 7043722492138244480) * 18446744073709551616 + 6053418802122085403) * 18446744073709551616 + 23268828481898576) * 18446744073709551616 + 1945642014801296160) * 18446744073709551616 + 5562508820502039978) * 18446744073709551616 + 16162172767460976715) * 18446744073709551616 + 56377460463997568) * 18446744073709551616 + 5366637408186026241) * 18446744073709551616 + 4632113296403210311) * 18446744073709551616 + 10556515016897880512) * 18446744073709551616 + 5071801146318800298) * 18446744073709551616 + 16160176397832822852) * 18446744073709551616 + 7081985600668316232) * 18446744073709551616 + 4913708962544632393) * 18446744073709551616 + 9818490815395795010) * 18446744073709551616 + 38353898506916480) * 18446744073709551616 + 4711258071448961329) * 18446744073709551616 + 18296424326946879) * 18446744073709551616 + 10556507321658210848) * 18446744073709551616 + 4567142875185823561) * 18446744073709551616 + 9817646390415355967) * 18446744073709551616 + 1848797024854409352) * 18446744073709551616 + 4580864776814476873) * 18446744073709551616 + 6935009545577697342) * 18446744073709551616 + 10556504021780947392) * 18446744073709551616 + 4344144311205510170) * 18446744073709551616 + 1169838522803830841) * 18446744073709551616 + 5287288850655818216) * 18446744073709551616 + 4121119360121059610) * 18446744073709551616 + 4627636497104928823) * 18446744073709551616 + 8800094567810949568) * 18446744073709551616 + 3983821135562684209) * 18446744073709551616 + 9815367961671696439) * 18446744073709551616 + 112650778970591872) * 18446744073709551616 + 3853427844405277954) * 18446744073709551616 + 1168000757706399796) * 18446744073709551616 + 148676386036515312) * 18446744073709551616 + 3531156572304584705) * 18446744073709551616 + 17883795461123373104) * 18446744073709551616 + 12312892587981568720) * 18446744073709551616 + 3349024656090738250) * 18446744073709551616 + 4624689152954886189) * 18446744073709551616 + 7115736999330120104) * 18446744073709551616 + 3290688959788625018) * 18446744073709551616 + 15000499081065418796) * 18446744073709551616 + 175688769082228880) * 18446744073709551616 + 3211770408495229818) * 18446744073709551616 + 2894541464094799915) * 18446744073709551616 + 150917874975441304) * 18446744073709551616 + 3098819775952333568) * 18446744073709551616 + 8659148987116994602) * 18446744073709551616 + 5336812367137831456) * 18446744073709551616 + 2975313827276531810) * 18446744073709551616 + 1740748768277545000) * 18446744073709551616 + 8800076767854788840) * 18446744073709551616 + 2851482416824985185) * 18446744073709551616 + 13845809561655640102) * 18446744073709551616 + 65344605253892640) * 18446744073709551616 + 2680328033294886266) * 18446744073709551616 + 2892571139146651684) * 18446744073709551616 + 7059432418291507648) * 18446744073709551616 + 2608173677932979249) * 18446744073709551616 + 10267411974070307) * 18446744073709551616 + 7068438518839861704) * 18446744073709551616 + 2549530121865798473) * 18446744073709551616 + 10962686595209275426) * 18446744073709551616 + 7043667934507537024) * 18446744073709551616 + 2412275878165225825) * 18446744073709551616 + 13844428437529968673) * 18446744073709551616 + 5287262462375178728) * 18446744073709551616 + 2391737000131567994) * 18446744073709551616 + 2314930885671174176) * 18446744073709551616 + 148653980667347168) * 18446744073709551616 + 2353940181460983674) * 18446744073709551616 + 8079310534910046239) * 18446744073709551616 + 7043664217213186536) * 18446744073709551616 + 2247727356584664881) * 18446744073709551616 + 8913603840344094) * 18446744073709551616 + 8800066972375980560) * 18446744073709551616 + 2162414047700458874) * 18446744073709551616 + 2314086460690690077) * 18446744073709551616 + 148651302755007008) * 18446744073709551616 + 2018298848611408994) * 18446744073709551616 + 12112997068780466201) * 18446744073709551616 + 85595882591457920) * 18446744073709551616 + 1729936513870338048) * 18446744073709551616 + 8653669604967243798) * 18446744073709551616 + 10556462243289397792) * 18446744073709551616 + 1606193069870290506) * 18446744073709551616 + 5194420859329206294) * 18446744073709551616 + 3623170099543147080) * 18446744073709551616 + 1619721457053472025) * 18446744073709551616 + 11535127842009047060) * 18446744073709551616 + 10556460044266011248) * 18446744073709551616 + 1475579874787726337) * 18446744073709551616 + 10381924381361254420) * 18446744073709551616 + 40554388893466736) * 18446744073709551616 + 1482388048505738106) * 18446744073709551616 + 2887786064251090963) * 18446744073709551616 + 150891486694801816) * 18446744073709551616 + 1369437415962841856) * 18446744073709551616 + 8652393621636128786) * 18446744073709551616 + 5386325263641608520) * 18446744073709551616 + 1338272851834179938) * 18446744073709551616 + 5769474442825130001) * 18446744073709551616 + 92343008582722072) * 18446744073709551616 + 1180444550032789626) * 18446744073709551616 + 2886660164280258575) * 18446744073709551616 + 65319316484946464) * 18446744073709551616 + 1036487683041398322) * 18446744073709551616 + 8074445058226583566) * 18446744073709551616 + 65318216973253240) * 18446744073709551616 + 971132708000370018) * 18446744073709551616 + 5768374381372930061) * 18446744073709551616 + 3634419408091034128) * 18446744073709551616 + 950804935799213312) * 18446744073709551616 + 16721155303923130380) * 18446744073709551616 + 7068413230070915528) * 18446744073709551616 + 892205359808646193) * 18446744073709551616 + 17873715687674976268) * 18446744073709551616 + 3533087312265871608) * 18446744073709551616 + 864928676555787130) * 18446744073709551616 + 2309047089367218187) * 18446744073709551616 + 7045894131482839544) * 18446744073709551616 + 813348381960178530) * 18446744073709551616 + 12108598025579585545) * 18446744073709551616 + 10556447949637384736) * 18446744073709551616 + 676182099190876490) * 18446744073709551616 + 5190760722341189641) * 18446744073709551616 + 3623156006949302528) * 18446744073709551616 + 682902310373820489) * 18446744073709551616 + 17872615969823219720) * 18446744073709551616 + 1902779647515994848) * 18446744073709551616 + 545736031900010386) * 18446744073709551616 + 9225477223790309383) * 18446744073709551616 + 8815804491682505432) * 18446744073709551616 + 532119679093180257) * 18446744073709551616 + 14413596609806460935) * 18446744073709551616 + 5287233875339588088) * 18446744073709551616 + 518450549718779697) * 18446744073709551616 + 2884327962541447175) * 18446744073709551616 + 12312848607513836144) * 18446744073709551616 + 466720723178096225) * 18446744073709551616 + 16719158144026695686) * 18446744073709551616 + 5325513472518539656) * 18446744073709551616 + 452998816855492122) * 18446744073709551616 + 1731099762894702598) * 18446744073709551616 + 175646989651149128) * 18446744073709551616 + 432415961199412602) * 18446744073709551616 + 8648452971744075781) * 18446744073709551616 + 5330015972365781344) * 18446744073709551616 + 367597545007351042) * 18446744073709551616 + 8071860209317974021) * 18446744073709551616 + 139617087080731272) * 18446744073709551616 + 329466479474377850) * 18446744073709551616 + 6342328487536893956) * 18446744073709551616 + 7086418832486851008) * 18446744073709551616 + 308936397538984986) * 18446744073709551616 + 8648066149786458116) * 18446744073709551616 + 1871250153143534200) * 18446744073709551616 + 288916488626635778) * 18446744073709551616 + 1730510424627083268) * 18446744073709551616 + 139615993340363152) * 18446744073709551616 + 288309558172976298) * 18446744073709551616 + 16141906945896515587) * 18446744073709551616 + 10556441352701442680) * 18446744073709551616 + 250609501230072698) * 18446744073709551616 + 2306794911460644867) * 18446744073709551616 + 5330013773342394720) * 18446744073709551616 + 223719843255288602) * 18446744073709551616 + 6341941631219535875) * 18446744073709551616 + 1871249055108241808) * 18446744073709551616 + 223271242490184450) * 18446744073709551616 + 15565287451592388611) * 18446744073709551616 + 150873894910362096) * 18446744073709551616 + 216612599669719954) * 18446744073709551616 + 9224069642664421378) * 18446744073709551616 + 8800036293825421848) * 18446744073709551616 + 171690949930910305) * 18446744073709551616 + 13835702334774679554) * 18446744073709551616 + 5287228376170508696) * 18446744073709551616 + 157969044000473649) * 18446744073709551616 + 565664406444034) * 18446744073709551616 + 141865594667532696) * 18446744073709551616 + 144458244307813010) * 18446744073709551616 + 9223788167670933505) * 18446744073709551616 + 8800035194313728536) * 18446744073709551616 + 99633351598014817) * 18446744073709551616 + 13835420859781191681) * 18446744073709551616 + 5287227276658815384) * 18446744073709551616 + 85911445667578161) * 18446744073709551616 + 284189412956161) * 18446744073709551616 + 141864495155839384) * 18446744073709551616 + 72400645974917376) * 18446744073709551616 + 5188428520602466304) i
def s34Tags := dagTraceTags s34Mask 64 (dagTagBases s34StockWords ((((((46194113963338795 * 18446744073709551616 + 194795281994377934) * 18446744073709551616 + 290022786466870128) * 18446744073709551616 + 1840115981431463191) * 18446744073709551616 + 6583409926780336121) * 18446744073709551616 + 2883637195462272621) * 18446744073709551616 + 14410114936176515474) ((((((4660134331010595882 * 18446744073709551616 + 1708039939015568350) * 18446744073709551616 + 870988237930775523) * 18446744073709551616 + 1985374936478111509) * 18446744073709551616 + 6628450360996790141) * 18446744073709551616 + 12125938442487195245) * 18446744073709551616 + 16716108028738158074) 64) 11 s34Data
def s34States := dagTrace s34Mask s34StockWords 11 s34Data
def s34MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s34Moves := dagMoves s34MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Autos : DagMovesOK s34Mask s34Goal 128 s34Moves := dagMovesOfCheck (by decide +kernel)
def s34Check := dagCheckNode s34Mask s34Goal s34Chart (dagKnownCloses s34Goal s34Cuts) 1172 s34States s34Moves s34Links s34Sample s34Tags
def s34RootAt (token : Nat) : Bool :=
  let s := rootState s34StockWords 11 token
  !dagAllowedRoot s34Witnesses s.2.1 || dagLocal s34Mask s34Goal s34Chart (dagKnownCloses s34Goal s34Cuts) s ||
  dagRef 1172 s34States s34Moves s34Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34RootBlock0 : treeBlock 0 64 s34RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34RootBlock64 : treeBlock 64 64 s34RootAt = true := by decide +kernel
theorem s34Roots : dagCheckRoots s34Mask s34Goal s34Chart (dagKnownCloses s34Goal s34Cuts) s34Witnesses (dagRef 1172 s34States s34Moves s34Links 0) s34StockWords 11 = true := (@treeBlock_merge 0 64 64 s34RootAt s34RootBlock0 s34RootBlock64)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block0 : treeBlock 0 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block16 : treeBlock 16 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block32 : treeBlock 32 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block48 : treeBlock 48 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block64 : treeBlock 64 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block80 : treeBlock 80 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block96 : treeBlock 96 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block112 : treeBlock 112 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block128 : treeBlock 128 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block144 : treeBlock 144 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block160 : treeBlock 160 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block176 : treeBlock 176 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block192 : treeBlock 192 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block208 : treeBlock 208 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block224 : treeBlock 224 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block240 : treeBlock 240 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block256 : treeBlock 256 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block272 : treeBlock 272 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block288 : treeBlock 288 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block304 : treeBlock 304 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block320 : treeBlock 320 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block336 : treeBlock 336 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block352 : treeBlock 352 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block368 : treeBlock 368 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block384 : treeBlock 384 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block400 : treeBlock 400 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block416 : treeBlock 416 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block432 : treeBlock 432 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block448 : treeBlock 448 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block464 : treeBlock 464 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block480 : treeBlock 480 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block496 : treeBlock 496 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block512 : treeBlock 512 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block528 : treeBlock 528 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block544 : treeBlock 544 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block560 : treeBlock 560 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block576 : treeBlock 576 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block592 : treeBlock 592 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block608 : treeBlock 608 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block624 : treeBlock 624 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block640 : treeBlock 640 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block656 : treeBlock 656 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block672 : treeBlock 672 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block688 : treeBlock 688 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block704 : treeBlock 704 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block720 : treeBlock 720 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block736 : treeBlock 736 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block752 : treeBlock 752 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block768 : treeBlock 768 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block784 : treeBlock 784 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block800 : treeBlock 800 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block816 : treeBlock 816 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block832 : treeBlock 832 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block848 : treeBlock 848 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block864 : treeBlock 864 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block880 : treeBlock 880 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block896 : treeBlock 896 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block912 : treeBlock 912 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block928 : treeBlock 928 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block944 : treeBlock 944 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block960 : treeBlock 960 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block976 : treeBlock 976 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block992 : treeBlock 992 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block1008 : treeBlock 1008 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block1024 : treeBlock 1024 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block1040 : treeBlock 1040 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block1056 : treeBlock 1056 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block1072 : treeBlock 1072 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block1088 : treeBlock 1088 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block1104 : treeBlock 1104 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block1120 : treeBlock 1120 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block1136 : treeBlock 1136 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block1152 : treeBlock 1152 16 s34Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Block1168 : treeBlock 1168 4 s34Check = true := by decide +kernel
theorem s34Blocks : treeBlock 0 1172 s34Check = true := (@treeBlock_merge 0 592 580 s34Check (@treeBlock_merge 0 288 304 s34Check (@treeBlock_merge 0 144 144 s34Check (@treeBlock_merge 0 64 80 s34Check (@treeBlock_merge 0 32 32 s34Check (@treeBlock_merge 0 16 16 s34Check s34Block0 s34Block16) (@treeBlock_merge 32 16 16 s34Check s34Block32 s34Block48)) (@treeBlock_merge 64 32 48 s34Check (@treeBlock_merge 64 16 16 s34Check s34Block64 s34Block80) (@treeBlock_merge 96 16 32 s34Check s34Block96 (@treeBlock_merge 112 16 16 s34Check s34Block112 s34Block128)))) (@treeBlock_merge 144 64 80 s34Check (@treeBlock_merge 144 32 32 s34Check (@treeBlock_merge 144 16 16 s34Check s34Block144 s34Block160) (@treeBlock_merge 176 16 16 s34Check s34Block176 s34Block192)) (@treeBlock_merge 208 32 48 s34Check (@treeBlock_merge 208 16 16 s34Check s34Block208 s34Block224) (@treeBlock_merge 240 16 32 s34Check s34Block240 (@treeBlock_merge 256 16 16 s34Check s34Block256 s34Block272))))) (@treeBlock_merge 288 144 160 s34Check (@treeBlock_merge 288 64 80 s34Check (@treeBlock_merge 288 32 32 s34Check (@treeBlock_merge 288 16 16 s34Check s34Block288 s34Block304) (@treeBlock_merge 320 16 16 s34Check s34Block320 s34Block336)) (@treeBlock_merge 352 32 48 s34Check (@treeBlock_merge 352 16 16 s34Check s34Block352 s34Block368) (@treeBlock_merge 384 16 32 s34Check s34Block384 (@treeBlock_merge 400 16 16 s34Check s34Block400 s34Block416)))) (@treeBlock_merge 432 80 80 s34Check (@treeBlock_merge 432 32 48 s34Check (@treeBlock_merge 432 16 16 s34Check s34Block432 s34Block448) (@treeBlock_merge 464 16 32 s34Check s34Block464 (@treeBlock_merge 480 16 16 s34Check s34Block480 s34Block496))) (@treeBlock_merge 512 32 48 s34Check (@treeBlock_merge 512 16 16 s34Check s34Block512 s34Block528) (@treeBlock_merge 544 16 32 s34Check s34Block544 (@treeBlock_merge 560 16 16 s34Check s34Block560 s34Block576)))))) (@treeBlock_merge 592 288 292 s34Check (@treeBlock_merge 592 144 144 s34Check (@treeBlock_merge 592 64 80 s34Check (@treeBlock_merge 592 32 32 s34Check (@treeBlock_merge 592 16 16 s34Check s34Block592 s34Block608) (@treeBlock_merge 624 16 16 s34Check s34Block624 s34Block640)) (@treeBlock_merge 656 32 48 s34Check (@treeBlock_merge 656 16 16 s34Check s34Block656 s34Block672) (@treeBlock_merge 688 16 32 s34Check s34Block688 (@treeBlock_merge 704 16 16 s34Check s34Block704 s34Block720)))) (@treeBlock_merge 736 64 80 s34Check (@treeBlock_merge 736 32 32 s34Check (@treeBlock_merge 736 16 16 s34Check s34Block736 s34Block752) (@treeBlock_merge 768 16 16 s34Check s34Block768 s34Block784)) (@treeBlock_merge 800 32 48 s34Check (@treeBlock_merge 800 16 16 s34Check s34Block800 s34Block816) (@treeBlock_merge 832 16 32 s34Check s34Block832 (@treeBlock_merge 848 16 16 s34Check s34Block848 s34Block864))))) (@treeBlock_merge 880 144 148 s34Check (@treeBlock_merge 880 64 80 s34Check (@treeBlock_merge 880 32 32 s34Check (@treeBlock_merge 880 16 16 s34Check s34Block880 s34Block896) (@treeBlock_merge 912 16 16 s34Check s34Block912 s34Block928)) (@treeBlock_merge 944 32 48 s34Check (@treeBlock_merge 944 16 16 s34Check s34Block944 s34Block960) (@treeBlock_merge 976 16 32 s34Check s34Block976 (@treeBlock_merge 992 16 16 s34Check s34Block992 s34Block1008)))) (@treeBlock_merge 1024 80 68 s34Check (@treeBlock_merge 1024 32 48 s34Check (@treeBlock_merge 1024 16 16 s34Check s34Block1024 s34Block1040) (@treeBlock_merge 1056 16 32 s34Check s34Block1056 (@treeBlock_merge 1072 16 16 s34Check s34Block1072 s34Block1088))) (@treeBlock_merge 1104 32 36 s34Check (@treeBlock_merge 1104 16 16 s34Check s34Block1104 s34Block1120) (@treeBlock_merge 1136 16 20 s34Check s34Block1136 (@treeBlock_merge 1152 16 4 s34Check s34Block1152 s34Block1168)))))))
theorem s34Known : Known s34Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s6Stock) s33Stock) s26Stock) s3Stock) s32Stock) s31Stock) s30Stock) s29Stock) s28Stock) s15Stock) s27Stock) s25Stock) s24Stock) s23Stock) s21Stock) s17Stock) s20Stock) s19Stock) s18Stock) s16Stock) s14Stock) s13Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Stock : Lower s34Mask s34StockWords s34Goal 12 := by
  apply lowerDag _ _ _ _ s34Autos _ _ _ s34Known _ s34Roots s34Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s34StockWords; decide +kernel
  · decide +kernel
  · simp only [s34Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((384221413543073623 * 18446744073709551616 + 384221551823124343) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  intro t h
  let raw : List (BitVec 128) := [(12297829382473034410 * 18446744073709551616 + 12297829382473034410), (14757395258967641292 * 18446744073709551616 + 14757395258967641292), (17361641481138401520 * 18446744073709551616 + 17361641481138401520), (18374966859414961920 * 18446744073709551616 + 18374966859414961920), (18446462603027742720 * 18446744073709551616 + 18446462603027742720), (18446744069414584320 * 18446744073709551616 + 18446744069414584320), (18446744073709551615 * 18446744073709551616 + 0)]
  let goal : BitVec 128 := (384221413543073623 * 18446744073709551616 + 384221551823124343)
  have root : Lower (fullMask 128) (raw.map BitVec.toNat) goal.toNat 12 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s34Stock
  exact hcsLower (n := 7) raw goal 12 _ (by decide +kernel) (by decide +kernel) root t h

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.and, [0, 4]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [7, 3]⟩, ⟨.and, [8, 9]⟩, ⟨.and, [10, 4]⟩, ⟨.or, [0, 11]⟩, ⟨.and, [10, 5]⟩, ⟨.and, [8, 6]⟩, ⟨.or, [1, 14]⟩, ⟨.and, [12, 15]⟩, ⟨.or, [16, 13]⟩, ⟨.not, [17]⟩], 18⟩
end PEqualNP.Outside.V_meta_96227__k12_aux

open PEqualNP.Outside.V_meta_96227__k12_aux in
theorem PEqualNP.Outside.V_meta_96227__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((384221413543073623 * 18446744073709551616 + 384221551823124343) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((384221413543073623 * 18446744073709551616 + 384221551823124343) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  exact ⟨⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩, lower⟩
