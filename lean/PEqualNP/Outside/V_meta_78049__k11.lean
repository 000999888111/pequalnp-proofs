import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_78049__k11_aux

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
def sGoal : Nat := 0xeee8eac0eae8aa80
def emptyMoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 64 → Fin 64) × (Fin 64 → Fin 64))) := []
def emptyMoves := dagMoves emptyMoveCert
theorem emptyAutos (m g : Nat) : DagMovesOK m g 64 emptyMoves := dagMovesOfCheck rfl
def s0Mask : Nat := 0x4400440044004400
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [2, 4, 5]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0StockWords, 4, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Witnesses := unpackWitnesses s0StockWords [15386, 277518, 547854]
def s0Sample : (Nat × Nat) := (0x50f81c3a0d0b8541e150f8343e070f8143a050b8141e150e8343a150b81c2e0d0781c1e, 16)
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
def s1Mask : Nat := 0xaa00aa
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [1, 2, 4]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 4, s1Goal)
def s1Cuts : List (Nat × List Nat × Nat × Nat) := []
def s1Witnesses := unpackWitnesses s1StockWords [3589, 265731, 534019]
def s1Sample : (Nat × Nat) := (0x85c06150284c22070885c0a170185c02150084c0207088540a150884c06130281c0607, 16)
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
def s2Mask : Nat := 0xaa00aa00000000
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [1, 2, 4]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 4, s2Goal)
def s2Cuts : List (Nat × List Nat × Nat × Nat) := []
def s2Witnesses := unpackWitnesses s2StockWords [20005, 282147, 550435]
def s2Sample : (Nat × Nat) := (0x108dc4635128cc6227188dc4a37118dc4235108cc4227188d44a35188cc46331289c4627, 16)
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
def s3Mask : Nat := 0xc0c0c0c00000000
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [0, 3, 4]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 4, s3Goal)
def s3Cuts : List (Nat × List Nat × Nat × Nat) := []
def s3Witnesses := unpackWitnesses s3StockWords [22058, 284195, 550435]
def s3Sample : (Nat × Nat) := (0x110ec463a150cc642b190ec543b118ec443a110cc442b190e8543a190cc4633150ac462b, 16)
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
def s4Mask : Nat := 0xcc00cc
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [0, 2, 4]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4StockWords, 4, s4Goal)
def s4Cuts : List (Nat × List Nat × Nat × Nat) := []
def s4Witnesses := unpackWitnesses s4StockWords [3590, 265731, 534019]
def s4Sample : (Nat × Nat) := (0x105c06160304c24070905c0c170185c04160104c0407090580c160904c06130301c0607, 16)
def s4Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x9 0x7 2 1 3 1 1 3
def s4Data : (Nat → Nat × Nat) := fun i => decodeNode 1 4 0xe i
def s4Tags := dagTraceTags s4Mask 16 (dagTagBases s4StockWords 0xefbcdf73becf 0x182824124205 16) 3 s4Data
def s4States := dagTrace s4Mask s4StockWords 3 s4Data
def s4Check := dagCheckNode s4Mask s4Goal none (dagKnownCloses s4Goal s4Cuts) 1 s4States emptyMoves s4Links s4Sample s4Tags
def s4RootAt (token : Nat) : Bool := let s := rootState s4StockWords 3 token; !dagAllowedRoot s4Witnesses s.2.1 || dagLocal s4Mask s4Goal none (dagKnownCloses s4Goal s4Cuts) s || dagRef 1 s4States emptyMoves s4Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4RootBlock0 : treeBlock 0 8 s4RootAt = true := by decide +kernel
theorem s4Roots : dagCheckRoots s4Mask s4Goal none (dagKnownCloses s4Goal s4Cuts) s4Witnesses (dagRef 1 s4States emptyMoves s4Links 0) s4StockWords 3 = true := s4RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4B0 : treeBlock 0 1 s4Check = true := by decide +kernel
theorem s4Blocks : treeBlock 0 1 s4Check = true := s4B0
theorem s4Known : Known s4Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4StockWords s4Goal 4 := by
  apply lowerDag _ _ _ _ (emptyAutos s4Mask s4Goal) _ _ _ s4Known _ s4Roots s4Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s4StockWords; decide +kernel
  · decide +kernel
  · simp only [s4Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s5Mask : Nat := 0xf000f0
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [0, 1, 4]
def s5Fact : (Nat × List Nat × Nat × Nat) := (s5Mask, s5StockWords, 4, s5Goal)
def s5Cuts : List (Nat × List Nat × Nat × Nat) := []
def s5Witnesses := unpackWitnesses s5StockWords [3590, 265733, 535045]
def s5Sample : (Nat × Nat) := (0x205c0a160305428070a05c0c170285c08160205408070a0580c160a0540a150301c0a07, 16)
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
def s6Mask : Nat := 0xf0f000000000000
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [0, 1, 3]
def s6Fact : (Nat × List Nat × Nat × Nat) := (s6Mask, s6StockWords, 4, s6Goal)
def s6Cuts : List (Nat × List Nat × Nat × Nat) := []
def s6Witnesses := unpackWitnesses s6StockWords [26162, 288305, 553521]
def s6Sample : (Nat × Nat) := (0x180ec623a190e470331c0ec643b188ec603a180e460331c0e8643a1c0e46239190cc6233, 16)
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
def s7Mask : Nat := 0xff0000
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [0, 1, 2]
def s7Fact : (Nat × List Nat × Nat × Nat) := (s7Mask, s7StockWords, 4, s7Goal)
def s7Cuts : List (Nat × List Nat × Nat × Nat) := []
def s7Witnesses := unpackWitnesses s7StockWords [9746, 271889, 535057]
def s7Sample : (Nat × Nat) := (0x805c22160905428130a05c24170885c20160805420130a05824160a05422150904c2213, 16)
def s7Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x9 0x7 2 1 3 1 1 3
def s7Data : (Nat → Nat × Nat) := fun i => decodeNode 1 4 0xe i
def s7Tags := dagTraceTags s7Mask 16 (dagTagBases s7StockWords 0xefbcdf73becf 0x182824124205 16) 3 s7Data
def s7States := dagTrace s7Mask s7StockWords 3 s7Data
def s7Check := dagCheckNode s7Mask s7Goal none (dagKnownCloses s7Goal s7Cuts) 1 s7States emptyMoves s7Links s7Sample s7Tags
def s7RootAt (token : Nat) : Bool := let s := rootState s7StockWords 3 token; !dagAllowedRoot s7Witnesses s.2.1 || dagLocal s7Mask s7Goal none (dagKnownCloses s7Goal s7Cuts) s || dagRef 1 s7States emptyMoves s7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7RootBlock0 : treeBlock 0 8 s7RootAt = true := by decide +kernel
theorem s7Roots : dagCheckRoots s7Mask s7Goal none (dagKnownCloses s7Goal s7Cuts) s7Witnesses (dagRef 1 s7States emptyMoves s7Links 0) s7StockWords 3 = true := s7RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7B0 : treeBlock 0 1 s7Check = true := by decide +kernel
theorem s7Blocks : treeBlock 0 1 s7Check = true := s7B0
theorem s7Known : Known s7Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7StockWords s7Goal 4 := by
  apply lowerDag _ _ _ _ (emptyAutos s7Mask s7Goal) _ _ _ s7Known _ s7Roots s7Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s7StockWords; decide +kernel
  · decide +kernel
  · simp only [s7Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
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
def s9Mask : Nat := 0x4444444444444444
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [2, 3, 4, 5]
def s9Fact : (Nat × List Nat × Nat × Nat) := (s9Mask, s9StockWords, 5, s9Goal)
def s9Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact]
def s9Witnesses := unpackWitnesses s9StockWords [11282, 291890, 535558, 805894]
def s9Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s9Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s9States := dagTrace s9Mask s9StockWords 4 s9Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Roots : dagCheckRoots s9Mask s9Goal none (dagKnownCloses s9Goal s9Cuts) s9Witnesses (dagRef 0 s9States emptyMoves s9Links 0) s9StockWords 4 = true := by decide +kernel
theorem s9Blocks : treeBlock 0 0 (dagCheckNode s9Mask s9Goal none (dagKnownCloses s9Goal s9Cuts) 0 s9States emptyMoves s9Links (0, 0) (fun _ => [])) = true := rfl
theorem s9Known : Known s9Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s0Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s9Mask s9Goal) _ _ _ s9Known _ s9Roots s9Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s9StockWords; decide +kernel
  · decide +kernel
  · simp only [s9Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s10Mask : Nat := 0x5500550055005500
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [1, 2, 4, 5]
def s10Fact : (Nat × List Nat × Nat × Nat) := (s10Mask, s10StockWords, 5, s10Goal)
def s10Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact]
def s10Witnesses := unpackWitnesses s10StockWords [15388, 277530, 539662, 809998]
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
def s11Mask : Nat := 0xaa00aa00aa00aa
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [1, 2, 4, 5]
def s11Fact : (Nat × List Nat × Nat × Nat) := (s11Mask, s11StockWords, 4, s11Goal)
def s11Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact]
def s11Witnesses := unpackWitnesses s11StockWords [3589, 265731, 534019]
def s11Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s11Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s11States := dagTrace s11Mask s11StockWords 3 s11Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Roots : dagCheckRoots s11Mask s11Goal none (dagKnownCloses s11Goal s11Cuts) s11Witnesses (dagRef 0 s11States emptyMoves s11Links 0) s11StockWords 3 = true := by decide +kernel
theorem s11Blocks : treeBlock 0 0 (dagCheckNode s11Mask s11Goal none (dagKnownCloses s11Goal s11Cuts) 0 s11States emptyMoves s11Links (0, 0) (fun _ => [])) = true := rfl
theorem s11Known : Known s11Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s1Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 4 := by
  apply lowerDag _ _ _ _ (emptyAutos s11Mask s11Goal) _ _ _ s11Known _ s11Roots s11Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s11StockWords; decide +kernel
  · decide +kernel
  · simp only [s11Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s12Mask : Nat := 0xaaaaaaaa
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [1, 2, 3, 4]
def s12Fact : (Nat × List Nat × Nat × Nat) := (s12Mask, s12StockWords, 5, s12Goal)
def s12Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact]
def s12Witnesses := unpackWitnesses s12StockWords [3589, 265731, 528897, 796163]
def s12Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s12Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s12States := dagTrace s12Mask s12StockWords 4 s12Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Roots : dagCheckRoots s12Mask s12Goal none (dagKnownCloses s12Goal s12Cuts) s12Witnesses (dagRef 0 s12States emptyMoves s12Links 0) s12StockWords 4 = true := by decide +kernel
theorem s12Blocks : treeBlock 0 0 (dagCheckNode s12Mask s12Goal none (dagKnownCloses s12Goal s12Cuts) 0 s12States emptyMoves s12Links (0, 0) (fun _ => [])) = true := rfl
theorem s12Known : Known s12Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s1Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12StockWords s12Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s12Mask s12Goal) _ _ _ s12Known _ s12Roots s12Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s12StockWords; decide +kernel
  · decide +kernel
  · simp only [s12Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s13Mask : Nat := 0xaaaaaaaa00000000
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [1, 2, 3, 4]
def s13Fact : (Nat × List Nat × Nat × Nat) := (s13Mask, s13StockWords, 5, s13Goal)
def s13Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact]
def s13Witnesses := unpackWitnesses s13StockWords [20005, 282147, 545313, 812579]
def s13Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s13Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s13States := dagTrace s13Mask s13StockWords 4 s13Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Roots : dagCheckRoots s13Mask s13Goal none (dagKnownCloses s13Goal s13Cuts) s13Witnesses (dagRef 0 s13States emptyMoves s13Links 0) s13StockWords 4 = true := by decide +kernel
theorem s13Blocks : treeBlock 0 0 (dagCheckNode s13Mask s13Goal none (dagKnownCloses s13Goal s13Cuts) 0 s13States emptyMoves s13Links (0, 0) (fun _ => [])) = true := rfl
theorem s13Known : Known s13Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s2Stock)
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
def s14Mask : Nat := 0xc0c0c0c0c0c0c0c
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14StockWords : List Nat := projectDAGStock s14Mask sBase [0, 3, 4, 5]
def s14Fact : (Nat × List Nat × Nat × Nat) := (s14Mask, s14StockWords, 5, s14Goal)
def s14Cuts : List (Nat × List Nat × Nat × Nat) := [s3Fact]
def s14Witnesses := unpackWitnesses s14StockWords [5642, 267779, 534019, 816154]
def s14Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s14Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s14States := dagTrace s14Mask s14StockWords 4 s14Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Roots : dagCheckRoots s14Mask s14Goal none (dagKnownCloses s14Goal s14Cuts) s14Witnesses (dagRef 0 s14States emptyMoves s14Links 0) s14StockWords 4 = true := by decide +kernel
theorem s14Blocks : treeBlock 0 0 (dagCheckNode s14Mask s14Goal none (dagKnownCloses s14Goal s14Cuts) 0 s14States emptyMoves s14Links (0, 0) (fun _ => [])) = true := rfl
theorem s14Known : Known s14Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s3Stock)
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
def s15Mask : Nat := 0xcc00cc00cc00cc
abbrev s15Goal : Nat := sGoal &&& s15Mask
abbrev s15StockWords : List Nat := projectDAGStock s15Mask sBase [0, 2, 4, 5]
def s15Fact : (Nat × List Nat × Nat × Nat) := (s15Mask, s15StockWords, 5, s15Goal)
def s15Cuts : List (Nat × List Nat × Nat × Nat) := [s4Fact]
def s15Witnesses := unpackWitnesses s15StockWords [3590, 265731, 534019, 805894]
def s15Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s15Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s15States := dagTrace s15Mask s15StockWords 4 s15Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Roots : dagCheckRoots s15Mask s15Goal none (dagKnownCloses s15Goal s15Cuts) s15Witnesses (dagRef 0 s15States emptyMoves s15Links 0) s15StockWords 4 = true := by decide +kernel
theorem s15Blocks : treeBlock 0 0 (dagCheckNode s15Mask s15Goal none (dagKnownCloses s15Goal s15Cuts) 0 s15States emptyMoves s15Links (0, 0) (fun _ => [])) = true := rfl
theorem s15Known : Known s15Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s4Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : Lower s15Mask s15StockWords s15Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s15Mask s15Goal) _ _ _ s15Known _ s15Roots s15Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s15StockWords; decide +kernel
  · decide +kernel
  · simp only [s15Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s16Mask : Nat := 0xcc00cc00cc00cc00
abbrev s16Goal : Nat := sGoal &&& s16Mask
abbrev s16StockWords : List Nat := projectDAGStock s16Mask sBase [0, 2, 4, 5]
def s16Fact : (Nat × List Nat × Nat × Nat) := (s16Mask, s16StockWords, 5, s16Goal)
def s16Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact]
def s16Witnesses := unpackWitnesses s16StockWords [5642, 277530, 539662, 809998]
def s16Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s16Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s16States := dagTrace s16Mask s16StockWords 4 s16Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Roots : dagCheckRoots s16Mask s16Goal none (dagKnownCloses s16Goal s16Cuts) s16Witnesses (dagRef 0 s16States emptyMoves s16Links 0) s16StockWords 4 = true := by decide +kernel
theorem s16Blocks : treeBlock 0 0 (dagCheckNode s16Mask s16Goal none (dagKnownCloses s16Goal s16Cuts) 0 s16States emptyMoves s16Links (0, 0) (fun _ => [])) = true := rfl
theorem s16Known : Known s16Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s0Stock)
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
def s17Mask : Nat := 0xcccc0000cccc
abbrev s17Goal : Nat := sGoal &&& s17Mask
abbrev s17StockWords : List Nat := projectDAGStock s17Mask sBase [0, 2, 3, 5]
def s17Fact : (Nat × List Nat × Nat × Nat) := (s17Mask, s17StockWords, 4, s17Goal)
def s17Cuts : List (Nat × List Nat × Nat × Nat) := []
def s17Witnesses := unpackWitnesses s17StockWords [3590, 265731, 529923, 805894]
def s17Sample : (Nat × Nat) := (0x110bc142f030bc062f118b8042e070ac042b1509c1c270109c142601898540f1183c040f1102c0c0b1101c1407150bc462f070bc442e050b80c2e110ac142b018ac44270309c06271509846260709804260503c0c0f0183c540b1182c1c0b0102c46070701c0407150b81c2e150ac462b1189c4426030981c0f0502c060b0301c0607, 58)
def s17Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x9 0xf 2 1 4 1 1 3
def s17Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x1e i
def s17Tags := dagTraceTags s17Mask 58 (dagTagBases s17StockWords 0xfff80ffff003f83fc1f3fe03f8f1cfcff3fc7fe1f3cfcf9ff8fc3ff39f 0x8886ad24c192f010b506a42a52e182240424224490c8602810250a4185 58) 3 s17Data
def s17States := dagTrace s17Mask s17StockWords 3 s17Data
def s17Check := dagCheckNode s17Mask s17Goal none (dagKnownCloses s17Goal s17Cuts) 1 s17States emptyMoves s17Links s17Sample s17Tags
def s17RootAt (token : Nat) : Bool := let s := rootState s17StockWords 3 token; !dagAllowedRoot s17Witnesses s.2.1 || dagLocal s17Mask s17Goal none (dagKnownCloses s17Goal s17Cuts) s || dagRef 1 s17States emptyMoves s17Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17RootBlock0 : treeBlock 0 16 s17RootAt = true := by decide +kernel
theorem s17Roots : dagCheckRoots s17Mask s17Goal none (dagKnownCloses s17Goal s17Cuts) s17Witnesses (dagRef 1 s17States emptyMoves s17Links 0) s17StockWords 3 = true := s17RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17B0 : treeBlock 0 1 s17Check = true := by decide +kernel
theorem s17Blocks : treeBlock 0 1 s17Check = true := s17B0
theorem s17Known : Known s17Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Stock : Lower s17Mask s17StockWords s17Goal 4 := by
  apply lowerDag _ _ _ _ (emptyAutos s17Mask s17Goal) _ _ _ s17Known _ s17Roots s17Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s17StockWords; decide +kernel
  · decide +kernel
  · simp only [s17Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s18Mask : Nat := 0xcccccccc
abbrev s18Goal : Nat := sGoal &&& s18Mask
abbrev s18StockWords : List Nat := projectDAGStock s18Mask sBase [0, 2, 3, 4]
def s18Fact : (Nat × List Nat × Nat × Nat) := (s18Mask, s18StockWords, 5, s18Goal)
def s18Cuts : List (Nat × List Nat × Nat × Nat) := [s4Fact]
def s18Witnesses := unpackWitnesses s18StockWords [3590, 265731, 529923, 796163]
def s18Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s18Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s18States := dagTrace s18Mask s18StockWords 4 s18Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Roots : dagCheckRoots s18Mask s18Goal none (dagKnownCloses s18Goal s18Cuts) s18Witnesses (dagRef 0 s18States emptyMoves s18Links 0) s18StockWords 4 = true := by decide +kernel
theorem s18Blocks : treeBlock 0 0 (dagCheckNode s18Mask s18Goal none (dagKnownCloses s18Goal s18Cuts) 0 s18States emptyMoves s18Links (0, 0) (fun _ => [])) = true := rfl
theorem s18Known : Known s18Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s4Stock)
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
def s19Mask : Nat := 0xcccccccc00000000
abbrev s19Goal : Nat := sGoal &&& s19Mask
abbrev s19StockWords : List Nat := projectDAGStock s19Mask sBase [0, 2, 3, 4]
def s19Fact : (Nat × List Nat × Nat × Nat) := (s19Mask, s19StockWords, 5, s19Goal)
def s19Cuts : List (Nat × List Nat × Nat × Nat) := [s3Fact]
def s19Witnesses := unpackWitnesses s19StockWords [22058, 281634, 546339, 812579]
def s19Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s19Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s19States := dagTrace s19Mask s19StockWords 4 s19Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Roots : dagCheckRoots s19Mask s19Goal none (dagKnownCloses s19Goal s19Cuts) s19Witnesses (dagRef 0 s19States emptyMoves s19Links 0) s19StockWords 4 = true := by decide +kernel
theorem s19Blocks : treeBlock 0 0 (dagCheckNode s19Mask s19Goal none (dagKnownCloses s19Goal s19Cuts) 0 s19States emptyMoves s19Links (0, 0) (fun _ => [])) = true := rfl
theorem s19Known : Known s19Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s3Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Stock : Lower s19Mask s19StockWords s19Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s19Mask s19Goal) _ _ _ s19Known _ s19Roots s19Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s19StockWords; decide +kernel
  · decide +kernel
  · simp only [s19Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s20Mask : Nat := 0xf000f000f000f0
abbrev s20Goal : Nat := sGoal &&& s20Mask
abbrev s20StockWords : List Nat := projectDAGStock s20Mask sBase [0, 1, 4, 5]
def s20Fact : (Nat × List Nat × Nat × Nat) := (s20Mask, s20StockWords, 5, s20Goal)
def s20Cuts : List (Nat × List Nat × Nat × Nat) := [s5Fact]
def s20Witnesses := unpackWitnesses s20StockWords [3590, 265733, 535045, 805894]
def s20Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s20Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s20States := dagTrace s20Mask s20StockWords 4 s20Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Roots : dagCheckRoots s20Mask s20Goal none (dagKnownCloses s20Goal s20Cuts) s20Witnesses (dagRef 0 s20States emptyMoves s20Links 0) s20StockWords 4 = true := by decide +kernel
theorem s20Blocks : treeBlock 0 0 (dagCheckNode s20Mask s20Goal none (dagKnownCloses s20Goal s20Cuts) 0 s20States emptyMoves s20Links (0, 0) (fun _ => [])) = true := rfl
theorem s20Known : Known s20Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s5Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Stock : Lower s20Mask s20StockWords s20Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s20Mask s20Goal) _ _ _ s20Known _ s20Roots s20Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s20StockWords; decide +kernel
  · decide +kernel
  · simp only [s20Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s21Mask : Nat := 0xf0f00000f0f0000
abbrev s21Goal : Nat := sGoal &&& s21Mask
abbrev s21StockWords : List Nat := projectDAGStock s21Mask sBase [0, 1, 3, 5]
def s21Fact : (Nat × List Nat × Nat × Nat) := (s21Mask, s21StockWords, 5, s21Goal)
def s21Cuts : List (Nat × List Nat × Nat × Nat) := [s6Fact]
def s21Witnesses := unpackWitnesses s21StockWords [9746, 271889, 537105, 816154]
def s21Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s21Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s21States := dagTrace s21Mask s21StockWords 4 s21Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Roots : dagCheckRoots s21Mask s21Goal none (dagKnownCloses s21Goal s21Cuts) s21Witnesses (dagRef 0 s21States emptyMoves s21Links 0) s21StockWords 4 = true := by decide +kernel
theorem s21Blocks : treeBlock 0 0 (dagCheckNode s21Mask s21Goal none (dagKnownCloses s21Goal s21Cuts) 0 s21States emptyMoves s21Links (0, 0) (fun _ => [])) = true := rfl
theorem s21Known : Known s21Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s6Stock)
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
def s22Mask : Nat := 0xf0f00000f0f0
abbrev s22Goal : Nat := sGoal &&& s22Mask
abbrev s22StockWords : List Nat := projectDAGStock s22Mask sBase [0, 1, 3, 5]
def s22Fact : (Nat × List Nat × Nat × Nat) := (s22Mask, s22StockWords, 4, s22Goal)
def s22Cuts : List (Nat × List Nat × Nat × Nat) := []
def s22Witnesses := unpackWitnesses s22StockWords [3590, 265733, 530949, 805894]
def s22Sample : (Nat × Nat) := (0x120bc182f030bc0a2f128b8082e070b4082d1609c1c270209c182602898580f1283c080f120340c0d1201c1807160bc4a2f070bc482e060b80c2e120b4182d028b448270309c0a27160984a260709808260603c0c0f0283c580d128341c0d020344a070701c0807160b81c2e160b44a2d1289c4826030981c0f060340a0d0301c0a07, 58)
def s22Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x9 0xf 2 1 4 1 1 3
def s22Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x1e i
def s22Tags := dagTraceTags s22Mask 58 (dagTagBases s22StockWords 0xfff80ffff003f83fc1f3fe03f8f1cfcff3fc7fe1f3cfcf9ff8fc3ff39f 0x8886ad24c192f010b506a42a52e182240424224490c8602810250a4185 58) 3 s22Data
def s22States := dagTrace s22Mask s22StockWords 3 s22Data
def s22Check := dagCheckNode s22Mask s22Goal none (dagKnownCloses s22Goal s22Cuts) 1 s22States emptyMoves s22Links s22Sample s22Tags
def s22RootAt (token : Nat) : Bool := let s := rootState s22StockWords 3 token; !dagAllowedRoot s22Witnesses s.2.1 || dagLocal s22Mask s22Goal none (dagKnownCloses s22Goal s22Cuts) s || dagRef 1 s22States emptyMoves s22Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22RootBlock0 : treeBlock 0 16 s22RootAt = true := by decide +kernel
theorem s22Roots : dagCheckRoots s22Mask s22Goal none (dagKnownCloses s22Goal s22Cuts) s22Witnesses (dagRef 1 s22States emptyMoves s22Links 0) s22StockWords 3 = true := s22RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22B0 : treeBlock 0 1 s22Check = true := by decide +kernel
theorem s22Blocks : treeBlock 0 1 s22Check = true := s22B0
theorem s22Known : Known s22Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Stock : Lower s22Mask s22StockWords s22Goal 4 := by
  apply lowerDag _ _ _ _ (emptyAutos s22Mask s22Goal) _ _ _ s22Known _ s22Roots s22Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s22StockWords; decide +kernel
  · decide +kernel
  · simp only [s22Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s23Mask : Nat := 0xf0f0f0f00000000
abbrev s23Goal : Nat := sGoal &&& s23Mask
abbrev s23StockWords : List Nat := projectDAGStock s23Mask sBase [0, 1, 3, 4]
def s23Fact : (Nat × List Nat × Nat × Nat) := (s23Mask, s23StockWords, 5, s23Goal)
def s23Cuts : List (Nat × List Nat × Nat × Nat) := [s3Fact]
def s23Witnesses := unpackWitnesses s23StockWords [21032, 288305, 545313, 812579]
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
def s24Witnesses := unpackWitnesses s24StockWords [3590, 265733, 530949, 797189]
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
def s25Fact : (Nat × List Nat × Nat × Nat) := (s25Mask, s25StockWords, 4, s25Goal)
def s25Cuts : List (Nat × List Nat × Nat × Nat) := [s7Fact]
def s25Witnesses := unpackWitnesses s25StockWords [9746, 271889, 535057]
def s25Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s25Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s25States := dagTrace s25Mask s25StockWords 3 s25Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Roots : dagCheckRoots s25Mask s25Goal none (dagKnownCloses s25Goal s25Cuts) s25Witnesses (dagRef 0 s25States emptyMoves s25Links 0) s25StockWords 3 = true := by decide +kernel
theorem s25Blocks : treeBlock 0 0 (dagCheckNode s25Mask s25Goal none (dagKnownCloses s25Goal s25Cuts) 0 s25States emptyMoves s25Links (0, 0) (fun _ => [])) = true := rfl
theorem s25Known : Known s25Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s7Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Stock : Lower s25Mask s25StockWords s25Goal 4 := by
  apply lowerDag _ _ _ _ (emptyAutos s25Mask s25Goal) _ _ _ s25Known _ s25Roots s25Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s25StockWords; decide +kernel
  · decide +kernel
  · simp only [s25Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s26Mask : Nat := 0xff00ff
abbrev s26Goal : Nat := sGoal &&& s26Mask
abbrev s26StockWords : List Nat := projectDAGStock s26Mask sBase [0, 1, 2, 4]
def s26Fact : (Nat × List Nat × Nat × Nat) := (s26Mask, s26StockWords, 7, s26Goal)
def s26Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact, s4Fact, s5Fact, s7Fact]
def s26Witnesses := unpackWitnesses s26StockWords [3590, 265733, 527875, 796163]
def s26Sample : (Nat × Nat) := (0x805c08170105c0217088580a16018580016090540c150185400150a04c0c130284c00130a01c24070881c00070a05c24170885c0c170285c06170805808160105820150205402150804c04130084c08070101c02070a0582416030582815088540a150904c22130184c0c070281c0607, 50)
def s26Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x9a1342684d09a134260cc0963286504a094128248c819011c630c518a114220c3184304608410821042084107c6ddda1ad74ce8cce39571ce2cc0d001 0x2a63054c60aa4c1499828324526609cc914c98283304e648a18c13b122592c3cc4034c513310243314464a80c64e018990252c032964b0eb100c314492628589901932331436062500648006a293242c6480cc8f98a18025260323c034f4961d62016628724c4db18973262463458098800d1a0083326461894b9991131a2c0643c068a8041463226c4c48cc88993100321e04c380206c960c620166282a4b04b13886200e64e18c6c298a04027060360803c08040000f 11 4 12 6 1 5
def s26Data : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0x24c22930618c1362449880a92c264c48314224c876321ccc873141e4b066201a4c45631140205932118944332100c84008118c836260ccc833260c0c830260c020392c0988023140a4b0162705880132704c6c13140409c101b0403c10080403c0 i
def s26Tags := dagTraceTags s26Mask 50 (dagTagBases s26StockWords 0xffff0fffe3fe3ffc3fffc7fc7ff0ffff8ff8ffc3ffff1ff1ff 0x8888ee24836c1113a26484b4622e44548498b478888b0490db 50) 6 s26Data
def s26States := dagTrace s26Mask s26StockWords 6 s26Data
def s26Check := dagCheckNode s26Mask s26Goal none (dagKnownCloses s26Goal s26Cuts) 43 s26States emptyMoves s26Links s26Sample s26Tags
def s26RootAt (token : Nat) : Bool := let s := rootState s26StockWords 6 token; !dagAllowedRoot s26Witnesses s.2.1 || dagLocal s26Mask s26Goal none (dagKnownCloses s26Goal s26Cuts) s || dagRef 43 s26States emptyMoves s26Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootBlock0 : treeBlock 0 16 s26RootAt = true := by decide +kernel
theorem s26Roots : dagCheckRoots s26Mask s26Goal none (dagKnownCloses s26Goal s26Cuts) s26Witnesses (dagRef 43 s26States emptyMoves s26Links 0) s26StockWords 6 = true := s26RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26B0 : treeBlock 0 32 s26Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26B32 : treeBlock 32 11 s26Check = true := by decide +kernel
theorem s26Blocks : treeBlock 0 43 s26Check = true := (@treeBlock_merge 0 32 11 s26Check s26B0 s26B32)
theorem s26Known : Known s26Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s7Stock) s5Stock) s4Stock) s1Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Stock : Lower s26Mask s26StockWords s26Goal 7 := by
  apply lowerDag _ _ _ _ (emptyAutos s26Mask s26Goal) _ _ _ s26Known _ s26Roots s26Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s26StockWords; decide +kernel
  · decide +kernel
  · simp only [s26Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s27Mask : Nat := 0xff00ff00000000
abbrev s27Goal : Nat := sGoal &&& s27Mask
abbrev s27StockWords : List Nat := projectDAGStock s27Mask sBase [0, 1, 2, 4]
def s27Fact : (Nat × List Nat × Nat × Nat) := (s27Mask, s27StockWords, 5, s27Goal)
def s27Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact]
def s27Witnesses := unpackWitnesses s27StockWords [26162, 281636, 543778, 812579]
def s27Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s27Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s27States := dagTrace s27Mask s27StockWords 4 s27Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Roots : dagCheckRoots s27Mask s27Goal none (dagKnownCloses s27Goal s27Cuts) s27Witnesses (dagRef 0 s27States emptyMoves s27Links 0) s27StockWords 4 = true := by decide +kernel
theorem s27Blocks : treeBlock 0 0 (dagCheckNode s27Mask s27Goal none (dagKnownCloses s27Goal s27Cuts) 0 s27States emptyMoves s27Links (0, 0) (fun _ => [])) = true := rfl
theorem s27Known : Known s27Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s2Stock)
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
def s28Mask : Nat := 0xffff0000
abbrev s28Goal : Nat := sGoal &&& s28Mask
abbrev s28StockWords : List Nat := projectDAGStock s28Mask sBase [0, 1, 2, 3]
def s28Fact : (Nat × List Nat × Nat × Nat) := (s28Mask, s28StockWords, 5, s28Goal)
def s28Cuts : List (Nat × List Nat × Nat × Nat) := [s7Fact]
def s28Witnesses := unpackWitnesses s28StockWords [9746, 271889, 535057, 799249]
def s28Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s28Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s28States := dagTrace s28Mask s28StockWords 4 s28Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Roots : dagCheckRoots s28Mask s28Goal none (dagKnownCloses s28Goal s28Cuts) s28Witnesses (dagRef 0 s28States emptyMoves s28Links 0) s28StockWords 4 = true := by decide +kernel
theorem s28Blocks : treeBlock 0 0 (dagCheckNode s28Mask s28Goal none (dagKnownCloses s28Goal s28Cuts) 0 s28States emptyMoves s28Links (0, 0) (fun _ => [])) = true := rfl
theorem s28Known : Known s28Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s7Stock)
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
def s29Mask : Nat := 0xffff000000000000
abbrev s29Goal : Nat := sGoal &&& s29Mask
abbrev s29StockWords : List Nat := projectDAGStock s29Mask sBase [0, 1, 2, 3]
def s29Fact : (Nat × List Nat × Nat × Nat) := (s29Mask, s29StockWords, 5, s29Goal)
def s29Cuts : List (Nat × List Nat × Nat × Nat) := [s6Fact]
def s29Witnesses := unpackWitnesses s29StockWords [26162, 288305, 551473, 815665]
def s29Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s29Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s29States := dagTrace s29Mask s29StockWords 4 s29Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Roots : dagCheckRoots s29Mask s29Goal none (dagKnownCloses s29Goal s29Cuts) s29Witnesses (dagRef 0 s29States emptyMoves s29Links 0) s29StockWords 4 = true := by decide +kernel
theorem s29Blocks : treeBlock 0 0 (dagCheckNode s29Mask s29Goal none (dagKnownCloses s29Goal s29Cuts) 0 s29States emptyMoves s29Links (0, 0) (fun _ => [])) = true := rfl
theorem s29Known : Known s29Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s6Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Stock : Lower s29Mask s29StockWords s29Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s29Mask s29Goal) _ _ _ s29Known _ s29Roots s29Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s29StockWords; decide +kernel
  · decide +kernel
  · simp only [s29Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s30Mask : Nat := 0x6600660066006600
abbrev s30Goal : Nat := sGoal &&& s30Mask
abbrev s30StockWords : List Nat := projectDAGStock s30Mask sBase [0, 1, 2, 4, 5]
def s30Fact : (Nat × List Nat × Nat × Nat) := (s30Mask, s30StockWords, 5, s30Goal)
def s30Cuts : List (Nat × List Nat × Nat × Nat) := []
def s30Witnesses := unpackWitnesses s30StockWords [539674, 801806, 1072142]
def s30Sample : (Nat × Nat) := (0x50f81c3a150e434390d0b8542d070b4142915078341d0707414190503454090d0241c09150f8343e070f8143a050b85429050783419070341409150e8343a150b81c2e0d0781c1e, 32)
def s30Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x2040810204080e992a3e64783 0x6038b04181428105850a07139823243e306020a14901d1822207c20f001d 7 2 10 4 1 4
def s30Data : (Nat → Nat × Nat) := fun i => decodeNode 3 13 0x1450a20393307923c6181082920e904483e01e00e8 i
def s30Tags := dagTraceTags s30Mask 32 (dagTagBases s30StockWords 0xff00fc3cf0f0f3338ee8ea8fc880fa3f377f05c0 0x248484281842411242212085ffffffff00000000 32) 4 s30Data
def s30States := dagTrace s30Mask s30StockWords 4 s30Data
def s30Check := dagCheckNode s30Mask s30Goal none (dagKnownCloses s30Goal s30Cuts) 13 s30States emptyMoves s30Links s30Sample s30Tags
def s30RootAt (token : Nat) : Bool := let s := rootState s30StockWords 4 token; !dagAllowedRoot s30Witnesses s.2.1 || dagLocal s30Mask s30Goal none (dagKnownCloses s30Goal s30Cuts) s || dagRef 13 s30States emptyMoves s30Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30RootBlock0 : treeBlock 0 32 s30RootAt = true := by decide +kernel
theorem s30Roots : dagCheckRoots s30Mask s30Goal none (dagKnownCloses s30Goal s30Cuts) s30Witnesses (dagRef 13 s30States emptyMoves s30Links 0) s30StockWords 4 = true := s30RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30B0 : treeBlock 0 13 s30Check = true := by decide +kernel
theorem s30Blocks : treeBlock 0 13 s30Check = true := s30B0
theorem s30Known : Known s30Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Stock : Lower s30Mask s30StockWords s30Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s30Mask s30Goal) _ _ _ s30Known _ s30Roots s30Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s30StockWords; decide +kernel
  · decide +kernel
  · simp only [s30Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s31Mask : Nat := 0x6666666600000000
abbrev s31Goal : Nat := sGoal &&& s31Mask
abbrev s31StockWords : List Nat := projectDAGStock s31Mask sBase [0, 1, 2, 3, 4]
def s31Fact : (Nat × List Nat × Nat × Nat) := (s31Mask, s31StockWords, 5, s31Goal)
def s31Cuts : List (Nat × List Nat × Nat × Nat) := []
def s31Witnesses := unpackWitnesses s31StockWords [543778, 807457, 1075749]
def s31Sample : (Nat × Nat) := (0x110f8423d188e86439150e44a39188d85436128d86435190b84a2e188b4542d110a44226190f8543e188f44a3d110e84239110d84235110b8422d188a45429128a46426150984a26190e8543a188e46436188d44a35150b84a2d108a44426, 42)
def s31Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xccc3 0x5f3e1d 4 2 5 2 1 4
def s31Data : (Nat → Nat × Nat) := fun i => decodeNode 1 6 0x3ef3a i
def s31Tags := dagTraceTags s31Mask 42 (dagTagBases s31StockWords 0x3ff03fc03f0fc3efcf8e3b0ff7cf1c7da3b1ca87d257138d5e0b6 0xc9a28092e00904401242012404024149966ca96d259a64d5a4b6 42) 4 s31Data
def s31States := dagTrace s31Mask s31StockWords 4 s31Data
def s31Check := dagCheckNode s31Mask s31Goal none (dagKnownCloses s31Goal s31Cuts) 3 s31States emptyMoves s31Links s31Sample s31Tags
def s31RootAt (token : Nat) : Bool := let s := rootState s31StockWords 4 token; !dagAllowedRoot s31Witnesses s.2.1 || dagLocal s31Mask s31Goal none (dagKnownCloses s31Goal s31Cuts) s || dagRef 3 s31States emptyMoves s31Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31RootBlock0 : treeBlock 0 32 s31RootAt = true := by decide +kernel
theorem s31Roots : dagCheckRoots s31Mask s31Goal none (dagKnownCloses s31Goal s31Cuts) s31Witnesses (dagRef 3 s31States emptyMoves s31Links 0) s31StockWords 4 = true := s31RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31B0 : treeBlock 0 3 s31Check = true := by decide +kernel
theorem s31Blocks : treeBlock 0 3 s31Check = true := s31B0
theorem s31Known : Known s31Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Stock : Lower s31Mask s31StockWords s31Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s31Mask s31Goal) _ _ _ s31Known _ s31Roots s31Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s31StockWords; decide +kernel
  · decide +kernel
  · simp only [s31Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s32Mask : Nat := 0xa5a5a5a500000000
abbrev s32Goal : Nat := sGoal &&& s32Mask
abbrev s32StockWords : List Nat := projectDAGStock s32Mask sBase [1, 0, 3, 4]
def s32Fact : (Nat × List Nat × Nat × Nat) := (s32Mask, s32StockWords, 6, s32Goal)
def s32Cuts : List (Nat × List Nat × Nat × Nat) := []
def s32Witnesses := unpackWitnesses s32StockWords [20005, 282146, 547365, 813605]
def s32Sample : (Nat × Nat) := (0x1c0fc643f150fc4a3f180f4503d100e86037110dc7035190d44035140bc442f1c0b4542d100b464271509c40271c0f44a3d180e8503a110e86437128dc6035150bc4a2f140b444271c0e8643a150e84a35128b44a27, 38)
def s32Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x2b0560ac1582b0560ac1582b0560ac1582b0560ac1582b0541a43406804e194518a113e27c0f05d0b816c2d05812c2580a841a001 0x540212312249342a0108d8c1101821328400207e4c0f0121d3343802054020d8121b3343403068ca0cb18186242e068580a0a8041492d27258498ac8b13906211ec4038cac69938c31f1663628c54498a0802b0e04e1807c280d840130601e0802408040000f 11 5 12 6 1 6
def s32Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x1269263078183cca1c020e930681234cd18020c3344194198c0ac485034201410020525a192c0b158589c2c421620099584c9c263e131b098a84c5020561027080f8406c2026100f080484020201e0 i
def s32Tags := dagTraceTags s32Mask 38 (dagTagBases s32StockWords 0xfff00ff0f3f83e3e3bafdfffc7f1fce31cfb79 0xc9624a50c2912ca42a8100004241d829583258 38) 5 s32Data
def s32States := dagTrace s32Mask s32StockWords 5 s32Data
def s32Check := dagCheckNode s32Mask s32Goal none (dagKnownCloses s32Goal s32Cuts) 37 s32States emptyMoves s32Links s32Sample s32Tags
def s32RootAt (token : Nat) : Bool := let s := rootState s32StockWords 5 token; !dagAllowedRoot s32Witnesses s.2.1 || dagLocal s32Mask s32Goal none (dagKnownCloses s32Goal s32Cuts) s || dagRef 37 s32States emptyMoves s32Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32RootBlock0 : treeBlock 0 16 s32RootAt = true := by decide +kernel
theorem s32Roots : dagCheckRoots s32Mask s32Goal none (dagKnownCloses s32Goal s32Cuts) s32Witnesses (dagRef 37 s32States emptyMoves s32Links 0) s32StockWords 5 = true := s32RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32B0 : treeBlock 0 32 s32Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32B32 : treeBlock 32 5 s32Check = true := by decide +kernel
theorem s32Blocks : treeBlock 0 37 s32Check = true := (@treeBlock_merge 0 32 5 s32Check s32B0 s32B32)
theorem s32Known : Known s32Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32Stock : Lower s32Mask s32StockWords s32Goal 6 := by
  apply lowerDag _ _ _ _ (emptyAutos s32Mask s32Goal) _ _ _ s32Known _ s32Roots s32Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s32StockWords; decide +kernel
  · decide +kernel
  · simp only [s32Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s33Mask : Nat := 0x4488448844884488
abbrev s33Goal : Nat := sGoal &&& s33Mask
abbrev s33StockWords : List Nat := projectDAGStock s33Mask sBase [0, 2, 3, 4, 5]
def s33Fact : (Nat × List Nat × Nat × Nat) := (s33Mask, s33StockWords, 5, s33Goal)
def s33Cuts : List (Nat × List Nat × Nat × Nat) := []
def s33Witnesses := unpackWitnesses s33StockWords [265731, 796163, 1072142]
def s33Sample : (Nat × Nat) := (0x50f8463a070e80637150cc3433118b8342e1509c1c271507846170d05c1c170504c1407150f8343e070f8143a118dc0633050b806270507806171184c34131181c1c07150e8343a118cc542e070b846270d0781c1e0184c0607, 40)
def s33Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x2ca689649247993c3 0x481c4828463038343314282a20291828101f081e001b 6 2 11 4 1 4
def s33Data : (Nat → Nat × Nat) := fun i => decodeNode 3 14 0x51f183068d8a2054414905040f803c00d8 i
def s33Tags := dagTraceTags s33Mask 40 (dagTagBases s33StockWords 0xffc0ff03f0fc3efcf38ee320f2836c93fdebcc7d1cdf0d7c93 0x4ab0882ad00508401108adeff2976c204420042452100d6893 40) 4 s33Data
def s33States := dagTrace s33Mask s33StockWords 4 s33Data
def s33Check := dagCheckNode s33Mask s33Goal none (dagKnownCloses s33Goal s33Cuts) 10 s33States emptyMoves s33Links s33Sample s33Tags
def s33RootAt (token : Nat) : Bool := let s := rootState s33StockWords 4 token; !dagAllowedRoot s33Witnesses s.2.1 || dagLocal s33Mask s33Goal none (dagKnownCloses s33Goal s33Cuts) s || dagRef 10 s33States emptyMoves s33Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33RootBlock0 : treeBlock 0 32 s33RootAt = true := by decide +kernel
theorem s33Roots : dagCheckRoots s33Mask s33Goal none (dagKnownCloses s33Goal s33Cuts) s33Witnesses (dagRef 10 s33States emptyMoves s33Links 0) s33StockWords 4 = true := s33RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33B0 : treeBlock 0 10 s33Check = true := by decide +kernel
theorem s33Blocks : treeBlock 0 10 s33Check = true := s33B0
theorem s33Known : Known s33Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33Stock : Lower s33Mask s33StockWords s33Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s33Mask s33Goal) _ _ _ s33Known _ s33Roots s33Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s33StockWords; decide +kernel
  · decide +kernel
  · simp only [s33Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s34Mask : Nat := 0x50a050a050a050a0
abbrev s34Goal : Nat := sGoal &&& s34Mask
abbrev s34StockWords : List Nat := projectDAGStock s34Mask sBase [0, 1, 3, 4, 5]
def s34Fact : (Nat × List Nat × Nat × Nat) := (s34Mask, s34StockWords, 5, s34Goal)
def s34Cuts : List (Nat × List Nat × Nat × Nat) := []
def s34Witnesses := unpackWitnesses s34StockWords [265733, 797189, 1072142]
def s34Sample : (Nat × Nat) := (0x183e1e0dc0a37160d43835128b8382e1609c1c27160784a170e05c1c171e05418150601c583e0e0f81c3e128dc7835028d4782e060b80a271e078181e0285c4a150e0544a070701c783e128d4582e070b84a270e0781c1e028540a07, 41)
def s34Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xb2cb29a288a07593c3 0x56284b2840103e3033142e2923251829101f081e001b 6 2 11 4 1 4
def s34Data : (Nat → Nat × Nat) := fun i => decodeNode 4 15 0x18a219428105c606c50b148b251052207c00f001b0 i
def s34Tags := dagTraceTags s34Mask 41 (dagTagBases s34StockWords 0x1ff01ff01f0f87efc7cc7432071b05b39fe7cfcefaf37e393e93 0xaac93495d04a144a44846deff5b2db002208004484840293493 41) 4 s34Data
def s34States := dagTrace s34Mask s34StockWords 4 s34Data
def s34Check := dagCheckNode s34Mask s34Goal none (dagKnownCloses s34Goal s34Cuts) 11 s34States emptyMoves s34Links s34Sample s34Tags
def s34RootAt (token : Nat) : Bool := let s := rootState s34StockWords 4 token; !dagAllowedRoot s34Witnesses s.2.1 || dagLocal s34Mask s34Goal none (dagKnownCloses s34Goal s34Cuts) s || dagRef 11 s34States emptyMoves s34Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34RootBlock0 : treeBlock 0 32 s34RootAt = true := by decide +kernel
theorem s34Roots : dagCheckRoots s34Mask s34Goal none (dagKnownCloses s34Goal s34Cuts) s34Witnesses (dagRef 11 s34States emptyMoves s34Links 0) s34StockWords 4 = true := s34RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34B0 : treeBlock 0 11 s34Check = true := by decide +kernel
theorem s34Blocks : treeBlock 0 11 s34Check = true := s34B0
theorem s34Known : Known s34Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Stock : Lower s34Mask s34StockWords s34Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s34Mask s34Goal) _ _ _ s34Known _ s34Roots s34Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s34StockWords; decide +kernel
  · decide +kernel
  · simp only [s34Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s35Mask : Nat := 0x55aa000055aa0000
abbrev s35Goal : Nat := sGoal &&& s35Mask
abbrev s35StockWords : List Nat := projectDAGStock s35Mask sBase [0, 1, 2, 3, 5]
def s35Fact : (Nat × List Nat × Nat × Nat) := (s35Mask, s35StockWords, 5, s35Goal)
def s35Cuts : List (Nat × List Nat × Nat × Nat) := []
def s35Witnesses := unpackWitnesses s35StockWords [271889, 535057, 1078298]
def s35Sample : (Nat × Nat) := (0x303e188e8383a1e0dc22371c0d438351c0cc34331c07862170e05c34171e05430150c04c703e0e0f8343e1e0e8303a188dc7835088d422331e078301e0885c62150e05462130d04c783e1c0e8343a188d462330e078341e088542213, 41)
def s35Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xb2cb29a288a07593c3 0x298a1265080103c9819880ac52432518148807c203c0017 6 2 12 4 1 4
def s35Data : (Nat → Nat × Nat) := fun i => decodeNode 4 16 0x6288328501059303620262913251029101f001e00170 i
def s35Tags := dagTraceTags s35Mask 41 (dagTagBases s35StockWords 0x1ff01ff01f0e040f860e64f3f73be4bbe7e7f3cfba3f7e0f3e33 0xaac92c95b0b7dffa65e6190a2922420022080048890400b3433 41) 4 s35Data
def s35States := dagTrace s35Mask s35StockWords 4 s35Data
def s35Check := dagCheckNode s35Mask s35Goal none (dagKnownCloses s35Goal s35Cuts) 11 s35States emptyMoves s35Links s35Sample s35Tags
def s35RootAt (token : Nat) : Bool := let s := rootState s35StockWords 4 token; !dagAllowedRoot s35Witnesses s.2.1 || dagLocal s35Mask s35Goal none (dagKnownCloses s35Goal s35Cuts) s || dagRef 11 s35States emptyMoves s35Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35RootBlock0 : treeBlock 0 32 s35RootAt = true := by decide +kernel
theorem s35Roots : dagCheckRoots s35Mask s35Goal none (dagKnownCloses s35Goal s35Cuts) s35Witnesses (dagRef 11 s35States emptyMoves s35Links 0) s35StockWords 4 = true := s35RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35B0 : treeBlock 0 11 s35Check = true := by decide +kernel
theorem s35Blocks : treeBlock 0 11 s35Check = true := s35B0
theorem s35Known : Known s35Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35Stock : Lower s35Mask s35StockWords s35Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s35Mask s35Goal) _ _ _ s35Known _ s35Roots s35Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s35StockWords; decide +kernel
  · decide +kernel
  · simp only [s35Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s36Mask : Nat := 0x55aa55aa
abbrev s36Goal : Nat := sGoal &&& s36Mask
abbrev s36StockWords : List Nat := projectDAGStock s36Mask sBase [0, 1, 2, 3, 4]
def s36Fact : (Nat × List Nat × Nat × Nat) := (s36Mask, s36StockWords, 6, s36Goal)
def s36Cuts : List (Nat × List Nat × Nat × Nat) := []
def s36Witnesses := unpackWitnesses s36StockWords [265733, 527875, 1058307]
def s36Sample : (Nat × Nat) := (0x101e0e05c34170705c02170c05418150185430130504c0a130881c18070501c301e06078141e0885c0a170185c38150085434130084c1c070081c381e0d0781c1e088540a150884c06130281c0607, 35)
def s36Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xac0ac0ac0ac0ac0ac0ac0ac0ac0ac0ac0ac0aa1a81a42a21a019c29a19819429219018c28a18818428218017c27c07c07c07c07c07c07c07c07c07c07c07c07a17437217207016a36816236016005e15835615034e14834614604413862e5074003 0x1fb123e6247e648f8091e9923c3247ac48f0091d98c3a31876c48e8061c8123802472c48e0c91b80c360186ec48d8c61a806340186a648d0c6108043162466660c80c18c9a2131460c60b8c9178182e6345b260acc6160122b62842628a98c1499828024506689e4c13192250184a650918c11b122200c4463885881049b1f9323cc5275894e1949b3253525811884cb10183142e0105a4b4ac961462b26c4e498848b101032b1e64e38c7c698d8c31516628280ac48138801f0e0361804c280784009060100807c080f00017 12 5 12 6 1 6
def s36Data : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0x324c80932624bc092f624b0062c624a4c92962498c6263248cc623330540c15934518c11030458d109303c090f628398c0b3302ccd0a93024c909328218c076241cc706620124d839320d8a436250cca433250e4b0262008c5020080a4b4192c058ac162705884162004cac132704c7c131b04c541314040ac10270407c101b0404c100f0402410080407c001e0005c0 i
def s36Tags := dagTraceTags s36Mask 35 (dagTagBases s36StockWords 0x7ff1ff9fc800380381fe3ff9fcfe3ffcfe7bffe3fe3f 0x3249251a8f6cf8ab80a45251548c5124a6284983aa3f 35) 5 s36Data
def s36States := dagTrace s36Mask s36StockWords 5 s36Data
def s36Check := dagCheckNode s36Mask s36Goal none (dagKnownCloses s36Goal s36Cuts) 64 s36States emptyMoves s36Links s36Sample s36Tags
def s36RootAt (token : Nat) : Bool := let s := rootState s36StockWords 5 token; !dagAllowedRoot s36Witnesses s.2.1 || dagLocal s36Mask s36Goal none (dagKnownCloses s36Goal s36Cuts) s || dagRef 64 s36States emptyMoves s36Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36RootBlock0 : treeBlock 0 32 s36RootAt = true := by decide +kernel
theorem s36Roots : dagCheckRoots s36Mask s36Goal none (dagKnownCloses s36Goal s36Cuts) s36Witnesses (dagRef 64 s36States emptyMoves s36Links 0) s36StockWords 5 = true := s36RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36B0 : treeBlock 0 32 s36Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36B32 : treeBlock 32 32 s36Check = true := by decide +kernel
theorem s36Blocks : treeBlock 0 64 s36Check = true := (@treeBlock_merge 0 32 32 s36Check s36B0 s36B32)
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
def s37Mask : Nat := 0x55aa55aa00000000
abbrev s37Goal : Nat := sGoal &&& s37Mask
abbrev s37StockWords : List Nat := projectDAGStock s37Mask sBase [0, 1, 2, 3, 4]
def s37Fact : (Nat × List Nat × Nat × Nat) := (s37Mask, s37StockWords, 5, s37Goal)
def s37Cuts : List (Nat × List Nat × Nat × Nat) := []
def s37Witnesses := unpackWitnesses s37StockWords [282149, 544291, 1074723]
def s37Sample : (Nat × Nat) := (0x503e188e8583a118e87837108dc7035160d446351c0cc5433128cc702e128b8462e1889c58271509c703e160f8543e1e0e8503a188dc4a37118dc7835108d442331e0b8502e1089c783e1c0e8543a188d44a35188cc4633160b8542e1289c4627, 43)
def s37Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x92492491e7193c3 0x43243b1836202826201a1812101f081e0017 6 2 11 4 1 4
def s37Data : (Nat → Nat × Nat) := fun i => decodeNode 3 14 0x1924631310204c40d102440f803c00b8 i
def s37Tags := dagTraceTags s37Mask 43 (dagTagBases s37StockWords 0x7ff81ffc7f0f00e3e06e191f1ff3ef33ff1ffff3f9f87f8e0fc8f3 0x252492926a0ab68fe26e1852292949128428921008aaa4b80ec8f3 43) 4 s37Data
def s37States := dagTrace s37Mask s37StockWords 4 s37Data
def s37Check := dagCheckNode s37Mask s37Goal none (dagKnownCloses s37Goal s37Cuts) 9 s37States emptyMoves s37Links s37Sample s37Tags
def s37RootAt (token : Nat) : Bool := let s := rootState s37StockWords 4 token; !dagAllowedRoot s37Witnesses s.2.1 || dagLocal s37Mask s37Goal none (dagKnownCloses s37Goal s37Cuts) s || dagRef 9 s37States emptyMoves s37Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37RootBlock0 : treeBlock 0 32 s37RootAt = true := by decide +kernel
theorem s37Roots : dagCheckRoots s37Mask s37Goal none (dagKnownCloses s37Goal s37Cuts) s37Witnesses (dagRef 9 s37States emptyMoves s37Links 0) s37StockWords 4 = true := s37RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37B0 : treeBlock 0 9 s37Check = true := by decide +kernel
theorem s37Blocks : treeBlock 0 9 s37Check = true := s37B0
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
def s38Mask : Nat := 0xa0a0a0a050505050
abbrev s38Goal : Nat := sGoal &&& s38Mask
abbrev s38StockWords : List Nat := projectDAGStock s38Mask sBase [1, 3, 4, 0]
def s38Fact : (Nat × List Nat × Nat × Nat) := (s38Mask, s38StockWords, 5, s38Goal)
def s38Cuts : List (Nat × List Nat × Nat × Nat) := []
def s38Witnesses := unpackWitnesses s38StockWords [11284, 285221, 535558, 806406]
def s38Sample : (Nat × Nat) := (0x4a3f0e0fc1c3f0a0f4183d0a0dc0c370e0d40835060bc0c2f0e0b41c2d020b41c270209c081e060584a3d0e0f44a370a0d44a2f070bc182d0309c281e060780c1e0e0581c16020584a35128b44a270e0781c1e0a0580c16, 39)
def s38Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x6312840e1 0x5c710103c98b1e104400f 5 2 10 3 1 4
def s38Data : (Nat → Nat × Nat) := fun i => decodeNode 3 13 0x31c8084c98e3c4112078 i
def s38Tags := dagTraceTags s38Mask 39 (dagTagBases s38StockWords 0xffff3fc0e1ff01f87f3fe1f2cee167331e5bf9f 0x80002a00e0aa20284829a56946586111500a505 39) 4 s38Data
def s38States := dagTrace s38Mask s38StockWords 4 s38Data
def s38Check := dagCheckNode s38Mask s38Goal none (dagKnownCloses s38Goal s38Cuts) 6 s38States emptyMoves s38Links s38Sample s38Tags
def s38RootAt (token : Nat) : Bool := let s := rootState s38StockWords 4 token; !dagAllowedRoot s38Witnesses s.2.1 || dagLocal s38Mask s38Goal none (dagKnownCloses s38Goal s38Cuts) s || dagRef 6 s38States emptyMoves s38Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38RootBlock0 : treeBlock 0 16 s38RootAt = true := by decide +kernel
theorem s38Roots : dagCheckRoots s38Mask s38Goal none (dagKnownCloses s38Goal s38Cuts) s38Witnesses (dagRef 6 s38States emptyMoves s38Links 0) s38StockWords 4 = true := s38RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38B0 : treeBlock 0 6 s38Check = true := by decide +kernel
theorem s38Blocks : treeBlock 0 6 s38Check = true := s38B0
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
def s39Mask : Nat := 0x4444444488888888
abbrev s39Goal : Nat := sGoal &&& s39Mask
abbrev s39StockWords : List Nat := projectDAGStock s39Mask sBase [0, 2, 3, 4, 5]
def s39Fact : (Nat × List Nat × Nat × Nat) := (s39Mask, s39StockWords, 5, s39Goal)
def s39Cuts : List (Nat × List Nat × Nat × Nat) := []
def s39Witnesses := unpackWitnesses s39StockWords [265731, 529923, 796163]
def s39Sample : (Nat × Nat) := (0x110f85436190b806260187c641b1506c64171104c540f1102c4407190f8543e110e84436110b8642615098061b0185c64130183c540b190e8543a190d8542e1109806130182c0607, 32)
def s39Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x34d34d2e99e7193c3 0x931c400824ca0e0208028380e1a4b0a652431d18090807c203c000f 6 2 12 4 1 4
def s39Data : (Nat → Nat × Nat) := fun i => decodeNode 3 15 0xca2814401c92588ca498e9012203e00780078 i
def s39Tags := dagTraceTags s39Mask 32 (dagTagBases s39StockWords 0xf00fe0f8cf8f1ce4ae6e93d2f95dea390ff01f07 0xe7ffe5f8250844a0424421500000000018001a07 32) 4 s39Data
def s39States := dagTrace s39Mask s39StockWords 4 s39Data
def s39Check := dagCheckNode s39Mask s39Goal none (dagKnownCloses s39Goal s39Cuts) 10 s39States emptyMoves s39Links s39Sample s39Tags
def s39RootAt (token : Nat) : Bool := let s := rootState s39StockWords 4 token; !dagAllowedRoot s39Witnesses s.2.1 || dagLocal s39Mask s39Goal none (dagKnownCloses s39Goal s39Cuts) s || dagRef 10 s39States emptyMoves s39Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39RootBlock0 : treeBlock 0 32 s39RootAt = true := by decide +kernel
theorem s39Roots : dagCheckRoots s39Mask s39Goal none (dagKnownCloses s39Goal s39Cuts) s39Witnesses (dagRef 10 s39States emptyMoves s39Links 0) s39StockWords 4 = true := s39RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39B0 : treeBlock 0 10 s39Check = true := by decide +kernel
theorem s39Blocks : treeBlock 0 10 s39Check = true := s39B0
theorem s39Known : Known s39Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39Stock : Lower s39Mask s39StockWords s39Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s39Mask s39Goal) _ _ _ s39Known _ s39Roots s39Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s39StockWords; decide +kernel
  · decide +kernel
  · simp only [s39Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s40Mask : Nat := 0x50505050a0a0a0a
abbrev s40Goal : Nat := sGoal &&& s40Mask
abbrev s40StockWords : List Nat := projectDAGStock s40Mask sBase [0, 1, 3, 4, 5]
def s40Fact : (Nat × List Nat × Nat × Nat) := (s40Mask, s40StockWords, 5, s40Goal)
def s40Cuts : List (Nat × List Nat × Nat × Nat) := []
def s40Witnesses := unpackWitnesses s40StockWords [271889, 528897, 796163]
def s40Sample : (Nat × Nat) := (0x100e8701b1906c541b0086c60191406406191804c44131402c440b0882c7009150244009180e8503a110e8221b0186c70190086464130084c540b0082c50090882406091c0e8643a150e822190884c06130182c0209, 38)
def s40Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x2cb2996492485a3c3 0x24c912c4083243c9618060a64c432519920807c203c000f 6 2 12 4 1 4
def s40Data : (Nat → Nat × Nat) := fun i => decodeNode 3 15 0x1883992392c40308c989929324203e00780078 i
def s40Tags := dagTraceTags s40Mask 38 (dagTagBases s40StockWords 0x20003800e0ffc0ff83f3fcfff9ff3f8f8f9e3b9fffc7ff1f 0x3dbdf954e0648c950b614899114a0315229459824206ab1f 38) 4 s40Data
def s40States := dagTrace s40Mask s40StockWords 4 s40Data
def s40Check := dagCheckNode s40Mask s40Goal none (dagKnownCloses s40Goal s40Cuts) 10 s40States emptyMoves s40Links s40Sample s40Tags
def s40RootAt (token : Nat) : Bool := let s := rootState s40StockWords 4 token; !dagAllowedRoot s40Witnesses s.2.1 || dagLocal s40Mask s40Goal none (dagKnownCloses s40Goal s40Cuts) s || dagRef 10 s40States emptyMoves s40Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40RootBlock0 : treeBlock 0 32 s40RootAt = true := by decide +kernel
theorem s40Roots : dagCheckRoots s40Mask s40Goal none (dagKnownCloses s40Goal s40Cuts) s40Witnesses (dagRef 10 s40States emptyMoves s40Links 0) s40StockWords 4 = true := s40RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40B0 : treeBlock 0 10 s40Check = true := by decide +kernel
theorem s40Blocks : treeBlock 0 10 s40Check = true := s40B0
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
def s41Mask : Nat := 0x55005500aa00aa
abbrev s41Goal : Nat := sGoal &&& s41Mask
abbrev s41StockWords : List Nat := projectDAGStock s41Mask sBase [0, 1, 2, 4, 5]
def s41Fact : (Nat × List Nat × Nat × Nat) := (s41Mask, s41StockWords, 5, s41Goal)
def s41Cuts : List (Nat × List Nat × Nat × Nat) := []
def s41Witnesses := unpackWitnesses s41StockWords [265733, 527875, 796163]
def s41Sample : (Nat × Nat) := (0x100d860260289806261a05c64170085c60151205406151804c44130284c48071101c2207180d84836110d868261909840260885c0a170185c68150085464130084c02071a0d86436120984426088540a150884c06130281c0607, 40)
def s41Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x2ca689649247993c3 0x240912048893438121a4b0a04c402518120807c203c000f 6 2 12 4 1 4
def s41Data : (Nat → Nat × Nat) := fun i => decodeNode 3 15 0x93c9a3024725880988129024203e00780078 i
def s41Tags := dagTraceTags s41Mask 40 (dagTagBases s41StockWords 0xf000fc03c08ff8e3fb3cffc7ffe7f3fe3fff9fcf0fff03fc3f 0xcdb6fc53c04d219a5328288c5142921452289145324903ac3f 40) 4 s41Data
def s41States := dagTrace s41Mask s41StockWords 4 s41Data
def s41Check := dagCheckNode s41Mask s41Goal none (dagKnownCloses s41Goal s41Cuts) 10 s41States emptyMoves s41Links s41Sample s41Tags
def s41RootAt (token : Nat) : Bool := let s := rootState s41StockWords 4 token; !dagAllowedRoot s41Witnesses s.2.1 || dagLocal s41Mask s41Goal none (dagKnownCloses s41Goal s41Cuts) s || dagRef 10 s41States emptyMoves s41Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41RootBlock0 : treeBlock 0 32 s41RootAt = true := by decide +kernel
theorem s41Roots : dagCheckRoots s41Mask s41Goal none (dagKnownCloses s41Goal s41Cuts) s41Witnesses (dagRef 10 s41States emptyMoves s41Links 0) s41StockWords 4 = true := s41RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41B0 : treeBlock 0 10 s41Check = true := by decide +kernel
theorem s41Blocks : treeBlock 0 10 s41Check = true := s41B0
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
def s42Mask : Nat := 0x55550000aaaa0000
abbrev s42Goal : Nat := sGoal &&& s42Mask
abbrev s42StockWords : List Nat := projectDAGStock s42Mask sBase [0, 1, 2, 3, 5]
def s42Fact : (Nat × List Nat × Nat × Nat) := (s42Mask, s42StockWords, 5, s42Goal)
def s42Cuts : List (Nat × List Nat × Nat × Nat) := []
def s42Witnesses := unpackWitnesses s42StockWords [271889, 535057, 799249]
def s42Sample : (Nat × Nat) := (0x180f8683a1c0d8781f0887c701d1a074701b1906c78191806468171905c78151805460131c0f8683e190f8783a180e87836180d8781d08874221b1c06422171a05464131e0f8703a190e86836190d82219088542213, 38)
def s42Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x2cb2996492485a3c3 0x258a12c4086283c9618c70ac5446291b140807c203c000f 6 2 12 4 1 4
def s42Data : (Nat → Nat × Nat) := fun i => decodeNode 3 15 0x1883b14392c463898a8b149628203e00780078 i
def s42Tags := dagTraceTags s42Mask 38 (dagTagBases s42StockWords 0x38003f80f8dfe0f9e392f87b9e69af999fe57e47ffc07f07 0x3dffffcbf8354495230149515429000882004a0200003407 38) 4 s42Data
def s42States := dagTrace s42Mask s42StockWords 4 s42Data
def s42Check := dagCheckNode s42Mask s42Goal none (dagKnownCloses s42Goal s42Cuts) 10 s42States emptyMoves s42Links s42Sample s42Tags
def s42RootAt (token : Nat) : Bool := let s := rootState s42StockWords 4 token; !dagAllowedRoot s42Witnesses s.2.1 || dagLocal s42Mask s42Goal none (dagKnownCloses s42Goal s42Cuts) s || dagRef 10 s42States emptyMoves s42Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42RootBlock0 : treeBlock 0 32 s42RootAt = true := by decide +kernel
theorem s42Roots : dagCheckRoots s42Mask s42Goal none (dagKnownCloses s42Goal s42Cuts) s42Witnesses (dagRef 10 s42States emptyMoves s42Links 0) s42StockWords 4 = true := s42RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42B0 : treeBlock 0 10 s42Check = true := by decide +kernel
theorem s42Blocks : treeBlock 0 10 s42Check = true := s42B0
theorem s42Known : Known s42Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Stock : Lower s42Mask s42StockWords s42Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s42Mask s42Goal) _ _ _ s42Known _ s42Roots s42Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s42StockWords; decide +kernel
  · decide +kernel
  · simp only [s42Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s43Mask : Nat := 0x4411441144114411
abbrev s43Goal : Nat := sGoal &&& s43Mask
abbrev s43StockWords : List Nat := projectDAGStock s43Mask sBase [2, 1, 4, 5]
def s43Fact : (Nat × List Nat × Nat × Nat) := (s43Mask, s43StockWords, 5, s43Goal)
def s43Cuts : List (Nat × List Nat × Nat × Nat) := []
def s43Witnesses := unpackWitnesses s43StockWords [15386, 277524, 539662, 809998]
def s43Sample : (Nat × Nat) := (0x180f8483e0a0f8143e1a0e8403a080e81c3a1a0b8402e0d0b8082e1a078541e08078081e1a0f8543e0d0f81c3e180e8143a120b8142e0a078141e150e8343a150b81c2e0d0781c1e, 32)
def s43Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xa28a226921c1 0x1b1228186c4880615922318364a4c64407000f 6 2 11 3 1 4
def s43Data : (Nat → Nat × Nat) := fun i => decodeNode 2 13 0x624d924c6264ab19407203c i
def s43Tags := dagTraceTags s43Mask 32 (dagTagBases s43StockWords 0xfff0ff3cff0ffcf3fffffffff0fff3cf 0xccccca28aaaaa8921124757f69999285 32) 4 s43Data
def s43States := dagTrace s43Mask s43StockWords 4 s43Data
def s43Check := dagCheckNode s43Mask s43Goal none (dagKnownCloses s43Goal s43Cuts) 7 s43States emptyMoves s43Links s43Sample s43Tags
def s43RootAt (token : Nat) : Bool := let s := rootState s43StockWords 4 token; !dagAllowedRoot s43Witnesses s.2.1 || dagLocal s43Mask s43Goal none (dagKnownCloses s43Goal s43Cuts) s || dagRef 7 s43States emptyMoves s43Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43RootBlock0 : treeBlock 0 16 s43RootAt = true := by decide +kernel
theorem s43Roots : dagCheckRoots s43Mask s43Goal none (dagKnownCloses s43Goal s43Cuts) s43Witnesses (dagRef 7 s43States emptyMoves s43Links 0) s43StockWords 4 = true := s43RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43B0 : treeBlock 0 7 s43Check = true := by decide +kernel
theorem s43Blocks : treeBlock 0 7 s43Check = true := s43B0
theorem s43Known : Known s43Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Stock : Lower s43Mask s43StockWords s43Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s43Mask s43Goal) _ _ _ s43Known _ s43Roots s43Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s43StockWords; decide +kernel
  · decide +kernel
  · simp only [s43Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s44Mask : Nat := 0xc030c030c030c030
abbrev s44Goal : Nat := sGoal &&& s44Mask
abbrev s44StockWords : List Nat := projectDAGStock s44Mask sBase [0, 1, 4, 5]
def s44Fact : (Nat × List Nat × Nat × Nat) := (s44Mask, s44StockWords, 5, s44Goal)
def s44Cuts : List (Nat × List Nat × Nat × Nat) := []
def s44Witnesses := unpackWitnesses s44StockWords [7694, 269829, 535045, 809998]
def s44Sample : (Nat × Nat) := (0x683f128fc1c3f120f8283e020d4482f028bc682e128b8082e0a07c0a1f1a078081e120544a0f0203c683e070f848350a0d40a35128bc1c2f120b81c1f0a07868151285408150283c6835128d41c2e070782815028541c0f, 39)
def s44Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x6318940e1 0x159420103c524c94414800f 5 2 11 3 1 4
def s44Data : (Nat → Nat × Nat) := fun i => decodeNode 2 13 0x1946043c52b25414a03c i
def s44Tags := dagTraceTags s44Mask 39 (dagTagBases s44StockWords 0xffe03fc0e1f83e7c7dbbeffbc7c4cf38ce7d7e7 0xd2c5a94cc1112848311080004280ca0a44182a2 39) 4 s44Data
def s44States := dagTrace s44Mask s44StockWords 4 s44Data
def s44Check := dagCheckNode s44Mask s44Goal none (dagKnownCloses s44Goal s44Cuts) 6 s44States emptyMoves s44Links s44Sample s44Tags
def s44RootAt (token : Nat) : Bool := let s := rootState s44StockWords 4 token; !dagAllowedRoot s44Witnesses s.2.1 || dagLocal s44Mask s44Goal none (dagKnownCloses s44Goal s44Cuts) s || dagRef 6 s44States emptyMoves s44Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44RootBlock0 : treeBlock 0 16 s44RootAt = true := by decide +kernel
theorem s44Roots : dagCheckRoots s44Mask s44Goal none (dagKnownCloses s44Goal s44Cuts) s44Witnesses (dagRef 6 s44States emptyMoves s44Links 0) s44StockWords 4 = true := s44RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44B0 : treeBlock 0 6 s44Check = true := by decide +kernel
theorem s44Blocks : treeBlock 0 6 s44Check = true := s44B0
theorem s44Known : Known s44Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Stock : Lower s44Mask s44StockWords s44Goal 5 := by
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
def s45Witnesses := unpackWitnesses s45StockWords [10772, 272913, 538129, 816154]
def s45Sample : (Nat × Nat) := (0x683f188fc343f180f8283e180ec223b1a0e8623a080e820350a07c221f1a078201e1886c201b18054683e0d0f8623b0d0ec603a180d42835088d4341f0a078221b1a054621508054343a1a0d462350d078341b0a0542215, 39)
def s45Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x6312840e1 0x158e201c3c4a4ca4414800f 5 2 11 3 1 4
def s45Data : (Nat → Nat × Nat) := fun i => decodeNode 3 14 0x63900e4c4a59490524078 i
def s45Tags := dagTraceTags s45Mask 39 (dagTagBases s45StockWords 0xffe03fc0e1ffbf7c7133e0f9c7dddf31ce6f7b7 0xd5856b066040002841322450825112144842511 39) 4 s45Data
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
def s46Mask : Nat := 0xcc33cc33
abbrev s46Goal : Nat := sGoal &&& s46Mask
abbrev s46StockWords : List Nat := projectDAGStock s46Mask sBase [0, 2, 1, 4]
def s46Fact : (Nat × List Nat × Nat × Nat) := (s46Mask, s46StockWords, 5, s46Goal)
def s46Cuts : List (Nat × List Nat × Nat × Nat) := []
def s46Witnesses := unpackWitnesses s46StockWords [5642, 272913, 529921, 797189]
def s46Sample : (Nat × Nat) := (0xa07c221f0507c0a1f08078081e0806c1c1b0086c00150d03c080f0083c220b0282c000b0d07c1c1f0a078141e0886c141b08054081500854140f0283c340b0702c020b0d0781c1e0d06c2815088540a150703c140b, 38)
def s46Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x10840e1 0x7932c94e4800f 5 2 10 2 1 4
def s46Data : (Nat → Nat × Nat) := fun i => decodeNode 1 11 0xc9b92f2481e i
def s46Tags := dagTraceTags s46Mask 38 (dagTagBases s46StockWords 0xffc0ff83f3fefff1fe3fc78f3e37bcfff3ff3f 0xca24aa12e08483516e3951261295942382290c 38) 4 s46Data
def s46States := dagTrace s46Mask s46StockWords 4 s46Data
def s46Check := dagCheckNode s46Mask s46Goal none (dagKnownCloses s46Goal s46Cuts) 4 s46States emptyMoves s46Links s46Sample s46Tags
def s46RootAt (token : Nat) : Bool := let s := rootState s46StockWords 4 token; !dagAllowedRoot s46Witnesses s.2.1 || dagLocal s46Mask s46Goal none (dagKnownCloses s46Goal s46Cuts) s || dagRef 4 s46States emptyMoves s46Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46RootBlock0 : treeBlock 0 16 s46RootAt = true := by decide +kernel
theorem s46Roots : dagCheckRoots s46Mask s46Goal none (dagKnownCloses s46Goal s46Cuts) s46Witnesses (dagRef 4 s46States emptyMoves s46Links 0) s46StockWords 4 = true := s46RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46B0 : treeBlock 0 4 s46Check = true := by decide +kernel
theorem s46Blocks : treeBlock 0 4 s46Check = true := s46B0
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
def s47Mask : Nat := 0xcc33cc3300000000
abbrev s47Goal : Nat := sGoal &&& s47Mask
abbrev s47StockWords : List Nat := projectDAGStock s47Mask sBase [0, 2, 1, 4]
def s47Fact : (Nat × List Nat × Nat × Nat) := (s47Mask, s47StockWords, 6, s47Goal)
def s47Cuts : List (Nat × List Nat × Nat × Nat) := []
def s47Witnesses := unpackWitnesses s47StockWords [22058, 285738, 546337, 813605]
def s47Sample : (Nat × Nat) := (0x1a0fc623f150fc4a3f180f8483e180ec423b1a0e8623a100e84035120bc422f1a0b84a2e100b8622b128ac402b1a0f8543e188ec543b180e86035120d44235150bc4a2f120b8422b150e86835188d44a35150b8542b, 38)
def s47Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x2b0560ac1582b0560ac1582b0560ac1582b0560ac1582b0541a0530a604a1903186113e27c0f05d0b81684c0970ac1580a841a001 0x540212198230304463884070a8042032440c687e4c0f0121d3343802054020d8121b3343526064c90c01a1701c2c01858c70a8041492d27258498ac8b13906211ec4038cac69938c31f1663628c54498a0802b0e04e1807c280d840130601e0802408040000f 11 5 12 6 1 6
def s47Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x6613030998e480724c68e930681234cd18020c33444981cc90e068601c318e10020525a192c0b158589c2c421620099584c9c263e131b098a84c5020561027080f8406c2026100f080484020201e0 i
def s47Tags := dagTraceTags s47Mask 38 (dagTagBases s47StockWords 0xfff00ff0f3ffbffe3e3fc1f8c7e7bcc71cdf5d 0xcac24ac060800014223948b28265145158854c 38) 5 s47Data
def s47States := dagTrace s47Mask s47StockWords 5 s47Data
def s47Check := dagCheckNode s47Mask s47Goal none (dagKnownCloses s47Goal s47Cuts) 37 s47States emptyMoves s47Links s47Sample s47Tags
def s47RootAt (token : Nat) : Bool := let s := rootState s47StockWords 5 token; !dagAllowedRoot s47Witnesses s.2.1 || dagLocal s47Mask s47Goal none (dagKnownCloses s47Goal s47Cuts) s || dagRef 37 s47States emptyMoves s47Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47RootBlock0 : treeBlock 0 16 s47RootAt = true := by decide +kernel
theorem s47Roots : dagCheckRoots s47Mask s47Goal none (dagKnownCloses s47Goal s47Cuts) s47Witnesses (dagRef 37 s47States emptyMoves s47Links 0) s47StockWords 5 = true := s47RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47B0 : treeBlock 0 32 s47Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47B32 : treeBlock 32 5 s47Check = true := by decide +kernel
theorem s47Blocks : treeBlock 0 37 s47Check = true := (@treeBlock_merge 0 32 5 s47Check s47B0 s47B32)
theorem s47Known : Known s47Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Stock : Lower s47Mask s47StockWords s47Goal 6 := by
  apply lowerDag _ _ _ _ (emptyAutos s47Mask s47Goal) _ _ _ s47Known _ s47Roots s47Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s47StockWords; decide +kernel
  · decide +kernel
  · simp only [s47Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s48Mask : Nat := 0x2222222288888888
abbrev s48Goal : Nat := sGoal &&& s48Mask
abbrev s48StockWords : List Nat := projectDAGStock s48Mask sBase [1, 2, 3, 4, 5]
def s48Fact : (Nat × List Nat × Nat × Nat) := (s48Mask, s48StockWords, 5, s48Goal)
def s48Cuts : List (Nat × List Nat × Nat × Nat) := []
def s48Witnesses := unpackWitnesses s48StockWords [265731, 529923, 796163]
def s48Sample : (Nat × Nat) := (0x108f44a39188b406290187c621b1885c4a171084c4a0f1082c4207188f44a3d108e44235108b46229128a4061b0185c62130183c4a07188e46235128d44a2d108a406130182c0607, 32)
def s48Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x34d34d2e99e7193c3 0x931c400e24ca0e020832838081a4b0ac52431e180f0807c203c000f 6 2 12 4 1 4
def s48Data : (Nat → Nat × Nat) := fun i => decodeNode 3 15 0xca29944010925898a498f101e203e00780078 i
def s48Tags := dagTraceTags s48Mask 32 (dagTagBases s48StockWords 0xf00fe0f8cf8f1ce4fc6ef29aab5d8b710ff01f07 0xe7ffe5f8260844c0000000004144213018001a07 32) 4 s48Data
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
def s49Mask : Nat := 0x30303030c0c0c0c0
abbrev s49Goal : Nat := sGoal &&& s49Mask
abbrev s49StockWords : List Nat := projectDAGStock s49Mask sBase [1, 0, 3, 4, 5]
def s49Fact : (Nat × List Nat × Nat × Nat) := (s49Mask, s49StockWords, 5, s49Goal)
def s49Cuts : List (Nat × List Nat × Nat × Nat) := []
def s49Witnesses := unpackWitnesses s49StockWords [265734, 547365, 797702]
def s49Sample : (Nat × Nat) := (0x483d160d4682d070b4781f0307c681e1607868171285c1c171e05848161603c4a0f1201c683d160f44a3d1e0d448351e0b4482d0707c781e030780c171a0581c160303c4a070701c783d1a0d44a35160b44a2d070780c160703c0c07, 41)
def s49Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xb2cb29a288a07593c3 0x298a1265080103b181a4b0ac544319180e8807c203c000f 6 2 12 4 1 4
def s49Data : (Nat → Nat × Nat) := fun i => decodeNode 4 16 0x628832850105630392c262a1319101d101f001e000f0 i
def s49Tags := dagTraceTags s49Mask 41 (dagTagBases s49StockWords 0x1e001fc01f0cff8f9f8e65f8373e24ebf39ffc9fe61ffe03fe0f 0x1d7bffd25f02a909490c02c9a2ac4ca801088008a0284002da0f 41) 4 s49Data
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
def s50Mask : Nat := 0xc00cc00cc00cc00c
abbrev s50Goal : Nat := sGoal &&& s50Mask
abbrev s50StockWords : List Nat := projectDAGStock s50Mask sBase [0, 2, 4, 5]
def s50Fact : (Nat × List Nat × Nat × Nat) := (s50Mask, s50StockWords, 5, s50Goal)
def s50Cuts : List (Nat × List Nat × Nat × Nat) := []
def s50Witnesses := unpackWitnesses s50StockWords [7694, 269827, 534019, 809998]
def s50Sample : (Nat × Nat) := (0x643f118fc1c3f110f8243e010cc442f018bc642e118b8042e0907c061f19078041e1104c460f0103c643e070f84433090cc0633118bc1c2f110b81c1f0907864131184c04130183c6433118cc1c2e0707824130184c1c0f, 39)
def s50Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x6318940e1 0x159420103c524c94414800f 5 2 11 3 1 4
def s50Data : (Nat → Nat × Nat) := fun i => decodeNode 2 13 0x1946043c52b25414a03c i
def s50Tags := dagTraceTags s50Mask 39 (dagTagBases s50StockWords 0xffe03fc0e1f83e7c7dbbeffbc7c4cf38ce7d7e7 0xd2c5a94cc1112848311080004280ca0a44182a2 39) 4 s50Data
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
def s51Mask : Nat := 0xf00ff00f
abbrev s51Goal : Nat := sGoal &&& s51Mask
abbrev s51StockWords : List Nat := projectDAGStock s51Mask sBase [0, 1, 2, 4]
def s51Fact : (Nat × List Nat × Nat × Nat) := (s51Mask, s51StockWords, 5, s51Goal)
def s51Cuts : List (Nat × List Nat × Nat × Nat) := []
def s51Witnesses := unpackWitnesses s51StockWords [6668, 271889, 530945, 796163]
def s51Sample : (Nat × Nat) := (0x907c221f0607c061f08078041e080741c1d0087400130e03c040f0083c220d01834000d0e07c1c1f09078181e08874181d0804c04130084c180f0183c380d07034020d0e0781c1e0e07424130884c06130703c180d, 38)
def s51Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x10840e1 0x7932c94e4800f 5 2 10 2 1 4
def s51Data : (Nat → Nat × Nat) := fun i => decodeNode 1 11 0xc9b92f2481e i
def s51Tags := dagTraceTags s51Mask 38 (dagTagBases s51StockWords 0xffc0ff83f3fefff1fe3fc78f3e37bcfff3ff3f 0xca24aa12e08483516e3951261295942382290c 38) 4 s51Data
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
def s52Mask : Nat := 0xf00ff00f00000000
abbrev s52Goal : Nat := sGoal &&& s52Mask
abbrev s52StockWords : List Nat := projectDAGStock s52Mask sBase [0, 1, 2, 4]
def s52Fact : (Nat × List Nat × Nat × Nat) := (s52Mask, s52StockWords, 5, s52Goal)
def s52Cuts : List (Nat × List Nat × Nat × Nat) := []
def s52Witnesses := unpackWitnesses s52StockWords [23084, 285740, 547361, 812579]
def s52Sample : (Nat × Nat) := (0x643f188fc583f118fc603e110f8603d108f440331e0bc442f108bc642e118b8402e188b4462d100b4783f190f8583e188f4583d180cc4433108cc582f118bc782e110b8782d108b4783e1e0f46433188cc4633160b8582d, 39)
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
def s53Mask : Nat := 0x550055005500550
abbrev s53Goal : Nat := sGoal &&& s53Mask
abbrev s53StockWords : List Nat := projectDAGStock s53Mask sBase [2, 1, 3, 4, 5]
def s53Fact : (Nat × List Nat × Nat × Nat) := (s53Mask, s53StockWords, 5, s53Goal)
def s53Cuts : List (Nat × List Nat × Nat × Nat) := []
def s53Witnesses := unpackWitnesses s53StockWords [273428, 797702, 1068038]
def s53Sample : (Nat × Nat) := (0x1a0e8103a1c0d854360d0d808361409828260509848160c0581416140e8303a050e848360a0d80c361a09854260209868160d05808161c0e8543a0d0e86836120980c260a0580c16, 32)
def s53Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x34d34d2e99e7193c3 0x4e2440184e24381843243b1833142b252319180e101f081e001b 6 2 11 4 1 4
def s53Data : (Nat → Nat × Nat) := fun i => decodeNode 3 14 0xc49592463118a264a58c901c40f803c00d8 i
def s53Tags := dagTraceTags s53Mask 32 (dagTagBases s53StockWords 0xff8ff8fcfc7fc7f3c00e00e0ffffffff3ff1ff1f 0xb24934d8a924a6b27abe12e0189252658541ed1f 32) 4 s53Data
def s53States := dagTrace s53Mask s53StockWords 4 s53Data
def s53Check := dagCheckNode s53Mask s53Goal none (dagKnownCloses s53Goal s53Cuts) 10 s53States emptyMoves s53Links s53Sample s53Tags
def s53RootAt (token : Nat) : Bool := let s := rootState s53StockWords 4 token; !dagAllowedRoot s53Witnesses s.2.1 || dagLocal s53Mask s53Goal none (dagKnownCloses s53Goal s53Cuts) s || dagRef 10 s53States emptyMoves s53Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53RootBlock0 : treeBlock 0 32 s53RootAt = true := by decide +kernel
theorem s53Roots : dagCheckRoots s53Mask s53Goal none (dagKnownCloses s53Goal s53Cuts) s53Witnesses (dagRef 10 s53States emptyMoves s53Links 0) s53StockWords 4 = true := s53RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53B0 : treeBlock 0 10 s53Check = true := by decide +kernel
theorem s53Blocks : treeBlock 0 10 s53Check = true := s53B0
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
def s54Mask : Nat := 0xcc00cc00cc00cc0
abbrev s54Goal : Nat := sGoal &&& s54Mask
abbrev s54StockWords : List Nat := projectDAGStock s54Mask sBase [2, 0, 3, 4, 5]
def s54Fact : (Nat × List Nat × Nat × Nat) := (s54Mask, s54StockWords, 5, s54Goal)
def s54Cuts : List (Nat × List Nat × Nat × Nat) := []
def s54Witnesses := unpackWitnesses s54StockWords [265734, 797702, 1068038]
def s54Sample : (Nat × Nat) := (0x50ec0c37150d834360d0ac542705098541b0d05c14160302c1407150ec343b050e80c36050ac0c2715098141b0305c34161502c340b150e8343a150ac0c260d06c0c160502c0c07, 32)
def s54Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x34d34d2e99e7193c3 0x271c40209ca0e08202838386c50b94931d1824207c20f001b 6 2 10 4 1 4
def s54Data : (Nat → Nat × Nat) := fun i => decodeNode 3 13 0x328a144072628b2938e904883e01e00d8 i
def s54Tags := dagTraceTags s54Mask 32 (dagTagBases s54StockWords 0xfe0fe0f0f1cf1ccc892e93eacdbcdb2b76d16c15 0x250822a018840548bfdeb7ea0000000040214815 32) 4 s54Data
def s54States := dagTrace s54Mask s54StockWords 4 s54Data
def s54Check := dagCheckNode s54Mask s54Goal none (dagKnownCloses s54Goal s54Cuts) 10 s54States emptyMoves s54Links s54Sample s54Tags
def s54RootAt (token : Nat) : Bool := let s := rootState s54StockWords 4 token; !dagAllowedRoot s54Witnesses s.2.1 || dagLocal s54Mask s54Goal none (dagKnownCloses s54Goal s54Cuts) s || dagRef 10 s54States emptyMoves s54Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s54RootBlock0 : treeBlock 0 32 s54RootAt = true := by decide +kernel
theorem s54Roots : dagCheckRoots s54Mask s54Goal none (dagKnownCloses s54Goal s54Cuts) s54Witnesses (dagRef 10 s54States emptyMoves s54Links 0) s54StockWords 4 = true := s54RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s54B0 : treeBlock 0 10 s54Check = true := by decide +kernel
theorem s54Blocks : treeBlock 0 10 s54Check = true := s54B0
theorem s54Known : Known s54Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s54Stock : Lower s54Mask s54StockWords s54Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s54Mask s54Goal) _ _ _ s54Known _ s54Roots s54Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s54StockWords; decide +kernel
  · decide +kernel
  · simp only [s54Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s55Mask : Nat := 0xff00ff0
abbrev s55Goal : Nat := sGoal &&& s55Mask
abbrev s55StockWords : List Nat := projectDAGStock s55Mask sBase [2, 0, 1, 3, 4]
def s55Fact : (Nat × List Nat × Nat × Nat) := (s55Mask, s55StockWords, 6, s55Goal)
def s55Cuts : List (Nat × List Nat × Nat × Nat) := []
def s55Witnesses := unpackWitnesses s55StockWords [265734, 527877, 1059333]
def s55Sample : (Nat × Nat) := (0x406c2819050640a190d05c08170c058141602858301503054300b0302c0a0b0d02408090a01c14070c06c141b0d06410190a05c0c170285c34160205808150d02c100b0c02414090282408070d06c30190a0580c160a0540a150502c10090301c0a07, 44)
def s55Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x6b0d61ac3586b0d61ac358692d039c738670ce19c338652ca194328632c618c318612c217cae95c1b63686c8d81ae354a91cd594720a1abf47a4e8daab32606ad53a2704c298128a504a0941282504828c4fa1f023c29c1b803 0xe4091c00c3e0187e048fcca1e8083832872050f8ca1e0083d32474630ecc91e18c3b62874c50e0061c8123962870c50b8091500c376283e060a406170132d01a58032a006128093763464060780918818260186804ccc09580122601a48024d8cd1a9942f0304e048ba4d1a3143393456648840d193153162960c50bcc957014ad9344cc50b24d159982002854c54a58a54314273194c03a964d12314233304463085881018a1f3143c628864d103141f0303c030764d8e49a9b93434c54658a4c314173252c064540c4a0181301a240324406080090f92c1cc52118846b100c31e16628280204c96086200e62818094280c84009060100807c080f00017 11 4 12 6 1 5
def s55Data : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0x328c0ca2832498c625628918a23628818a1f6346ccd18328618a17934598a95629558a15325540a55934524d133304d8a92629498a12319480752934458a1133044c611934158a050301406059360e4d439340d8a836290d8a033250c0c830310c0c0301a0c06430180c048392c098a4262008c78231408020292c0588013140409410190402410080407c001e0005c0 i
def s55Tags := dagTraceTags s55Mask 44 (dagTagBases s55StockWords 0xffe03ff03f0f01f3c0fb0c8f9cf3ec6cbfc7fff9ff3f0fe0c3f04f3 0x4a52aa4a3a0ab527c4f30c292a594924a1084008081154ad83b0cf3 44) 5 s55Data
def s55States := dagTrace s55Mask s55StockWords 5 s55Data
def s55Check := dagCheckNode s55Mask s55Goal none (dagKnownCloses s55Goal s55Cuts) 64 s55States emptyMoves s55Links s55Sample s55Tags
def s55RootAt (token : Nat) : Bool := let s := rootState s55StockWords 5 token; !dagAllowedRoot s55Witnesses s.2.1 || dagLocal s55Mask s55Goal none (dagKnownCloses s55Goal s55Cuts) s || dagRef 64 s55States emptyMoves s55Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55RootBlock0 : treeBlock 0 32 s55RootAt = true := by decide +kernel
theorem s55Roots : dagCheckRoots s55Mask s55Goal none (dagKnownCloses s55Goal s55Cuts) s55Witnesses (dagRef 64 s55States emptyMoves s55Links 0) s55StockWords 5 = true := s55RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55B0 : treeBlock 0 32 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55B32 : treeBlock 32 32 s55Check = true := by decide +kernel
theorem s55Blocks : treeBlock 0 64 s55Check = true := (@treeBlock_merge 0 32 32 s55Check s55B0 s55B32)
theorem s55Known : Known s55Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Stock : Lower s55Mask s55StockWords s55Goal 6 := by
  apply lowerDag _ _ _ _ (emptyAutos s55Mask s55Goal) _ _ _ s55Known _ s55Roots s55Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s55StockWords; decide +kernel
  · decide +kernel
  · simp only [s55Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s56Mask : Nat := 0xff00ff000000000
abbrev s56Goal : Nat := sGoal &&& s56Mask
abbrev s56StockWords : List Nat := projectDAGStock s56Mask sBase [2, 0, 1, 3, 4]
def s56Fact : (Nat × List Nat × Nat × Nat) := (s56Mask, s56StockWords, 5, s56Goal)
def s56Cuts : List (Nat × List Nat × Nat × Nat) := []
def s56Witnesses := unpackWitnesses s56StockWords [283176, 543780, 1075749]
def s56Sample : (Nat × Nat) := (0x140ec683a1a0e45439128e448371c0d85436128d870351c0ac4a2b120a468271509c50261c0ec543b140e850391a0dc4a37120d84835140ac7029150a44a291209c6826150984a261c0e8543a1c0e468361a0d44a35150ac50291289c4826, 42)
def s56Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xccc3 0x5f3e17 4 2 5 2 1 4
def s56Data : (Nat → Nat × Nat) := fun i => decodeNode 1 6 0x3ef2e i
def s56Tags := dagTraceTags s56Mask 42 (dagTagBases s56StockWords 0x3ff03fc03f0f838f0f0e331edfba3f4bbc7eddf82f81f1c3c3c73 0x189922112e09363f0e2e30440900890808900411049b2703c7473 42) 4 s56Data
def s56States := dagTrace s56Mask s56StockWords 4 s56Data
def s56Check := dagCheckNode s56Mask s56Goal none (dagKnownCloses s56Goal s56Cuts) 3 s56States emptyMoves s56Links s56Sample s56Tags
def s56RootAt (token : Nat) : Bool := let s := rootState s56StockWords 4 token; !dagAllowedRoot s56Witnesses s.2.1 || dagLocal s56Mask s56Goal none (dagKnownCloses s56Goal s56Cuts) s || dagRef 3 s56States emptyMoves s56Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56RootBlock0 : treeBlock 0 32 s56RootAt = true := by decide +kernel
theorem s56Roots : dagCheckRoots s56Mask s56Goal none (dagKnownCloses s56Goal s56Cuts) s56Witnesses (dagRef 3 s56States emptyMoves s56Links 0) s56StockWords 4 = true := s56RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56B0 : treeBlock 0 3 s56Check = true := by decide +kernel
theorem s56Blocks : treeBlock 0 3 s56Check = true := s56B0
theorem s56Known : Known s56Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Stock : Lower s56Mask s56StockWords s56Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s56Mask s56Goal) _ _ _ s56Known _ s56Roots s56Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s56StockWords; decide +kernel
  · decide +kernel
  · simp only [s56Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s57Mask : Nat := 0xa0a0a0aa0a0a0a0
abbrev s57Goal : Nat := sGoal &&& s57Mask
abbrev s57StockWords : List Nat := projectDAGStock s57Mask sBase [2, 1, 3, 4, 5]
def s57Fact : (Nat × List Nat × Nat × Nat) := (s57Mask, s57StockWords, 5, s57Goal)
def s57Cuts : List (Nat × List Nat × Nat × Nat) := []
def s57Witnesses := unpackWitnesses s57StockWords [265733, 530949, 797189]
def s57Sample : (Nat × Nat) := (0x108ec4639188ac0a290287c621d1885c461710854460f108344207188ec463b108e44233108ac6229118a40a1d0285c62150283c4607188e46233118cc462b108a40a15028340a07, 32)
def s57Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x34d34d2e99e7193c3 0x931c400e24ca0e020832838081a4b0ac52431e180f0807c203c000f 6 2 12 4 1 4
def s57Data : (Nat → Nat × Nat) := fun i => decodeNode 3 15 0xca29944010925898a498f101e203e00780078 i
def s57Tags := dagTraceTags s57Mask 32 (dagTagBases s57StockWords 0xf00fe0f8cf8f1ce4fc6ef29aab5d8b710ff01f07 0xe7ffe5f8260844c0000000004144213018001a07 32) 4 s57Data
def s57States := dagTrace s57Mask s57StockWords 4 s57Data
def s57Check := dagCheckNode s57Mask s57Goal none (dagKnownCloses s57Goal s57Cuts) 10 s57States emptyMoves s57Links s57Sample s57Tags
def s57RootAt (token : Nat) : Bool := let s := rootState s57StockWords 4 token; !dagAllowedRoot s57Witnesses s.2.1 || dagLocal s57Mask s57Goal none (dagKnownCloses s57Goal s57Cuts) s || dagRef 10 s57States emptyMoves s57Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57RootBlock0 : treeBlock 0 32 s57RootAt = true := by decide +kernel
theorem s57Roots : dagCheckRoots s57Mask s57Goal none (dagKnownCloses s57Goal s57Cuts) s57Witnesses (dagRef 10 s57States emptyMoves s57Links 0) s57StockWords 4 = true := s57RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57B0 : treeBlock 0 10 s57Check = true := by decide +kernel
theorem s57Blocks : treeBlock 0 10 s57Check = true := s57B0
theorem s57Known : Known s57Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57Stock : Lower s57Mask s57StockWords s57Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s57Mask s57Goal) _ _ _ s57Known _ s57Roots s57Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s57StockWords; decide +kernel
  · decide +kernel
  · simp only [s57Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s58Mask : Nat := 0x5500005555000055
abbrev s58Goal : Nat := sGoal &&& s58Mask
abbrev s58StockWords : List Nat := projectDAGStock s58Mask sBase [1, 2, 3, 5]
def s58Fact : (Nat × List Nat × Nat × Nat) := (s58Mask, s58StockWords, 5, s58Goal)
def s58Cuts : List (Nat × List Nat × Nat × Nat) := []
def s58Witnesses := unpackWitnesses s58StockWords [15388, 277530, 539654, 805894]
def s58Sample : (Nat × Nat) := (0x120f8443e0c0f80c3e100e8383a010e8782600098701e02078041e1c0f8383e0d0f8783a110e8303a10098082601098781e0c0780c1e1e0f8703a0d0e84826110980c260e078341e, 32)
def s58Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xa28a226921c1 0x6c917186c913185c913183094819103400f 6 2 10 3 1 4
def s58Data : (Nat → Nat × Nat) := fun i => decodeNode 2 12 0xc93c92c6209506503503c i
def s58Tags := dagTraceTags s58Mask 32 (dagTagBases s58StockWords 0xff8ff8fcfe7fc7e3f1fe3f9fffffffff 0xc949a4d8254f46e3952515965212892d 32) 4 s58Data
def s58States := dagTrace s58Mask s58StockWords 4 s58Data
def s58Check := dagCheckNode s58Mask s58Goal none (dagKnownCloses s58Goal s58Cuts) 7 s58States emptyMoves s58Links s58Sample s58Tags
def s58RootAt (token : Nat) : Bool := let s := rootState s58StockWords 4 token; !dagAllowedRoot s58Witnesses s.2.1 || dagLocal s58Mask s58Goal none (dagKnownCloses s58Goal s58Cuts) s || dagRef 7 s58States emptyMoves s58Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s58RootBlock0 : treeBlock 0 16 s58RootAt = true := by decide +kernel
theorem s58Roots : dagCheckRoots s58Mask s58Goal none (dagKnownCloses s58Goal s58Cuts) s58Witnesses (dagRef 7 s58States emptyMoves s58Links 0) s58StockWords 4 = true := s58RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s58B0 : treeBlock 0 7 s58Check = true := by decide +kernel
theorem s58Blocks : treeBlock 0 7 s58Check = true := s58B0
theorem s58Known : Known s58Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s58Stock : Lower s58Mask s58StockWords s58Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s58Mask s58Goal) _ _ _ s58Known _ s58Roots s58Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s58StockWords; decide +kernel
  · decide +kernel
  · simp only [s58Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s59Mask : Nat := 0xcc0000cccc0000cc
abbrev s59Goal : Nat := sGoal &&& s59Mask
abbrev s59StockWords : List Nat := projectDAGStock s59Mask sBase [0, 2, 3, 5]
def s59Fact : (Nat × List Nat × Nat × Nat) := (s59Mask, s59StockWords, 5, s59Goal)
def s59Cuts : List (Nat × List Nat × Nat × Nat) := []
def s59Witnesses := unpackWitnesses s59StockWords [3590, 265731, 538115, 805894]
def s59Sample : (Nat × Nat) := (0x118fc343f110f80c3e110ec063b118e8043a0109c06260307c061f01078461b0106c44070d0f8463b0d0ec443a1109c0c270189c462601098341f03078061b1181c04070d0e84627110980c260d078341b0301c0607, 38)
def s59Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x10840e1 0x752a4d00f 5 2 6 2 1 4
def s59Data : (Nat → Nat × Nat) := fun i => decodeNode 1 7 0xab4e89e i
def s59Tags := dagTraceTags s59Mask 38 (dagTagBases s59StockWords 0xffc0ff83c3fcfbc1c8cf0f98fedef32ddb9747 0xaa0559098100028108c102004204a19510c641 38) 4 s59Data
def s59States := dagTrace s59Mask s59StockWords 4 s59Data
def s59Check := dagCheckNode s59Mask s59Goal none (dagKnownCloses s59Goal s59Cuts) 4 s59States emptyMoves s59Links s59Sample s59Tags
def s59RootAt (token : Nat) : Bool := let s := rootState s59StockWords 4 token; !dagAllowedRoot s59Witnesses s.2.1 || dagLocal s59Mask s59Goal none (dagKnownCloses s59Goal s59Cuts) s || dagRef 4 s59States emptyMoves s59Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s59RootBlock0 : treeBlock 0 16 s59RootAt = true := by decide +kernel
theorem s59Roots : dagCheckRoots s59Mask s59Goal none (dagKnownCloses s59Goal s59Cuts) s59Witnesses (dagRef 4 s59States emptyMoves s59Links 0) s59StockWords 4 = true := s59RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s59B0 : treeBlock 0 4 s59Check = true := by decide +kernel
theorem s59Blocks : treeBlock 0 4 s59Check = true := s59B0
theorem s59Known : Known s59Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s59Stock : Lower s59Mask s59StockWords s59Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s59Mask s59Goal) _ _ _ s59Known _ s59Roots s59Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s59StockWords; decide +kernel
  · decide +kernel
  · simp only [s59Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s60Mask : Nat := 0xf00000f0f00000f0
abbrev s60Goal : Nat := sGoal &&& s60Mask
abbrev s60StockWords : List Nat := projectDAGStock s60Mask sBase [0, 1, 3, 5]
def s60Fact : (Nat × List Nat × Nat × Nat) := (s60Mask, s60StockWords, 5, s60Goal)
def s60Cuts : List (Nat × List Nat × Nat × Nat) := []
def s60Witnesses := unpackWitnesses s60StockWords [3590, 265733, 539141, 805894]
def s60Sample : (Nat × Nat) := (0x4a3f0e0fc483e030f8483d028f408271e0980a261e07c0c1f0287c081e12874081d1201c783f0e0f84a3d0e0f448270309c0a271289808260e07c781e03078781d028744a070201c783e1e0f44a27120980c260e078381d0301c0a07, 41)
def s60Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x6318940e1 0x159420103c524c94414800f 5 2 11 3 1 4
def s60Data : (Nat → Nat × Nat) := fun i => decodeNode 2 13 0x1946043c52b25414a03c i
def s60Tags := dagTraceTags s60Mask 41 (dagTagBases s60StockWords 0xff80ff80f87e3f783e633cfe73fcef79cef7c9ec7 0xa945a92af020a0683463040801040250928460c41 41) 4 s60Data
def s60States := dagTrace s60Mask s60StockWords 4 s60Data
def s60Check := dagCheckNode s60Mask s60Goal none (dagKnownCloses s60Goal s60Cuts) 6 s60States emptyMoves s60Links s60Sample s60Tags
def s60RootAt (token : Nat) : Bool := let s := rootState s60StockWords 4 token; !dagAllowedRoot s60Witnesses s.2.1 || dagLocal s60Mask s60Goal none (dagKnownCloses s60Goal s60Cuts) s || dagRef 6 s60States emptyMoves s60Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60RootBlock0 : treeBlock 0 16 s60RootAt = true := by decide +kernel
theorem s60Roots : dagCheckRoots s60Mask s60Goal none (dagKnownCloses s60Goal s60Cuts) s60Witnesses (dagRef 6 s60States emptyMoves s60Links 0) s60StockWords 4 = true := s60RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60B0 : treeBlock 0 6 s60Check = true := by decide +kernel
theorem s60Blocks : treeBlock 0 6 s60Check = true := s60B0
theorem s60Known : Known s60Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60Stock : Lower s60Mask s60StockWords s60Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s60Mask s60Goal) _ _ _ s60Known _ s60Roots s60Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s60StockWords; decide +kernel
  · decide +kernel
  · simp only [s60Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s61Mask : Nat := 0xff0000ff
abbrev s61Goal : Nat := sGoal &&& s61Mask
abbrev s61StockWords : List Nat := projectDAGStock s61Mask sBase [0, 1, 2, 3]
def s61Fact : (Nat × List Nat × Nat × Nat) := (s61Mask, s61StockWords, 5, s61Goal)
def s61Cuts : List (Nat × List Nat × Nat × Nat) := []
def s61Witnesses := unpackWitnesses s61StockWords [3590, 265733, 527875, 799233]
def s61Sample : (Nat × Nat) := (0xc07c0c1f0287c061f02078041e0d074081d00874381b0106c021b0286406190006400070e07c341f0c0780c1e0c0740a1d0c06c061b0e06434190086408070101c02070e078341e0e074341b0c0640c070281c0607, 38)
def s61Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x10840e1 0x78d2c64e3000f 5 2 10 2 1 4
def s61Data : (Nat → Nat × Nat) := fun i => decodeNode 1 11 0xc6b8cf1881e i
def s61Tags := dagTraceTags s61Mask 38 (dagTagBases s61StockWords 0xfffeffe3e3fe07f07e7fc71f31f5fcfff3ff3f 0x8240eac3e1a522524a65624514954c27014903 38) 4 s61Data
def s61States := dagTrace s61Mask s61StockWords 4 s61Data
def s61Check := dagCheckNode s61Mask s61Goal none (dagKnownCloses s61Goal s61Cuts) 4 s61States emptyMoves s61Links s61Sample s61Tags
def s61RootAt (token : Nat) : Bool := let s := rootState s61StockWords 4 token; !dagAllowedRoot s61Witnesses s.2.1 || dagLocal s61Mask s61Goal none (dagKnownCloses s61Goal s61Cuts) s || dagRef 4 s61States emptyMoves s61Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s61RootBlock0 : treeBlock 0 16 s61RootAt = true := by decide +kernel
theorem s61Roots : dagCheckRoots s61Mask s61Goal none (dagKnownCloses s61Goal s61Cuts) s61Witnesses (dagRef 4 s61States emptyMoves s61Links 0) s61StockWords 4 = true := s61RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s61B0 : treeBlock 0 4 s61Check = true := by decide +kernel
theorem s61Blocks : treeBlock 0 4 s61Check = true := s61B0
theorem s61Known : Known s61Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s61Stock : Lower s61Mask s61StockWords s61Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s61Mask s61Goal) _ _ _ s61Known _ s61Roots s61Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s61StockWords; decide +kernel
  · decide +kernel
  · simp only [s61Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s62Mask : Nat := 0xff00000000ff
abbrev s62Goal : Nat := sGoal &&& s62Mask
abbrev s62StockWords : List Nat := projectDAGStock s62Mask sBase [0, 1, 2, 3]
def s62Fact : (Nat × List Nat × Nat × Nat) := (s62Mask, s62StockWords, 5, s62Goal)
def s62Cuts : List (Nat × List Nat × Nat × Nat) := []
def s62Witnesses := unpackWitnesses s62StockWords [3590, 265733, 527875, 807425]
def s62Sample : (Nat × Nat) := (0x140bc0c2f028bc062f020b8042e150b4082d008b4582b010ac022b028a40629000a40007160bc542f140b80c2e140b40a2d140ac062b160a45429008a408070101c0207160b8542e160b4542b140a40c070281c0607, 38)
def s62Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x10840e1 0x78d2c64e3000f 5 2 10 2 1 4
def s62Data : (Nat → Nat × Nat) := fun i => decodeNode 1 11 0xc6b8cf1881e i
def s62Tags := dagTraceTags s62Mask 38 (dagTagBases s62StockWords 0xfffeffe3e3fe07f07e7fc71f31f5fcfff3ff3f 0x8240eac3e1a522524a65624514954c27014903 38) 4 s62Data
def s62States := dagTrace s62Mask s62StockWords 4 s62Data
def s62Check := dagCheckNode s62Mask s62Goal none (dagKnownCloses s62Goal s62Cuts) 4 s62States emptyMoves s62Links s62Sample s62Tags
def s62RootAt (token : Nat) : Bool := let s := rootState s62StockWords 4 token; !dagAllowedRoot s62Witnesses s.2.1 || dagLocal s62Mask s62Goal none (dagKnownCloses s62Goal s62Cuts) s || dagRef 4 s62States emptyMoves s62Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s62RootBlock0 : treeBlock 0 16 s62RootAt = true := by decide +kernel
theorem s62Roots : dagCheckRoots s62Mask s62Goal none (dagKnownCloses s62Goal s62Cuts) s62Witnesses (dagRef 4 s62States emptyMoves s62Links 0) s62StockWords 4 = true := s62RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s62B0 : treeBlock 0 4 s62Check = true := by decide +kernel
theorem s62Blocks : treeBlock 0 4 s62Check = true := s62B0
theorem s62Known : Known s62Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s62Stock : Lower s62Mask s62StockWords s62Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s62Mask s62Goal) _ _ _ s62Known _ s62Roots s62Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s62StockWords; decide +kernel
  · decide +kernel
  · simp only [s62Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s63Mask : Nat := 0xaa00aaaa00aa00
abbrev s63Goal : Nat := sGoal &&& s63Mask
abbrev s63StockWords : List Nat := projectDAGStock s63Mask sBase [3, 1, 2, 4, 5]
def s63Fact : (Nat × List Nat × Nat × Nat) := (s63Mask, s63StockWords, 5, s63Goal)
def s63Cuts : List (Nat × List Nat × Nat × Nat) := []
def s63Witnesses := unpackWitnesses s63StockWords [282149, 544291, 812579]
def s63Sample : (Nat × Nat) := (0x108dc4635128cc6227188744a1d1886c461b108644a0f1183c420d1082c6209128244609188dc4a37118dc4235108cc4227188644a0d1182c4209188d44a35188cc46331289c4627, 32)
def s63Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x2040810204080e992a3e64783 0x600e2c0418050a0105814280713260863039981a4b0a052401d18088807c203c000f 7 2 12 4 1 4
def s63Data : (Nat → Nat × Nat) := fun i => decodeNode 3 15 0x145028803924c1b183330725880a480e9011203e00780078 i
def s63Tags := dagTraceTags s63Mask 32 (dagTagBases s63StockWords 0xf000fc3fef80fa3cdc70f533b368ec8f0fff03c0 0xffffffff1a048228244241124121208500000000 32) 4 s63Data
def s63States := dagTrace s63Mask s63StockWords 4 s63Data
def s63Check := dagCheckNode s63Mask s63Goal none (dagKnownCloses s63Goal s63Cuts) 13 s63States emptyMoves s63Links s63Sample s63Tags
def s63RootAt (token : Nat) : Bool := let s := rootState s63StockWords 4 token; !dagAllowedRoot s63Witnesses s.2.1 || dagLocal s63Mask s63Goal none (dagKnownCloses s63Goal s63Cuts) s || dagRef 13 s63States emptyMoves s63Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s63RootBlock0 : treeBlock 0 32 s63RootAt = true := by decide +kernel
theorem s63Roots : dagCheckRoots s63Mask s63Goal none (dagKnownCloses s63Goal s63Cuts) s63Witnesses (dagRef 13 s63States emptyMoves s63Links 0) s63StockWords 4 = true := s63RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s63B0 : treeBlock 0 13 s63Check = true := by decide +kernel
theorem s63Blocks : treeBlock 0 13 s63Check = true := s63B0
theorem s63Known : Known s63Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s63Stock : Lower s63Mask s63StockWords s63Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s63Mask s63Goal) _ _ _ s63Known _ s63Roots s63Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s63StockWords; decide +kernel
  · decide +kernel
  · simp only [s63Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s64Mask : Nat := 0xaaaaaaaa0000
abbrev s64Goal : Nat := sGoal &&& s64Mask
abbrev s64StockWords : List Nat := projectDAGStock s64Mask sBase [4, 1, 2, 3, 5]
def s64Fact : (Nat × List Nat × Nat × Nat) := (s64Mask, s64StockWords, 5, s64Goal)
def s64Cuts : List (Nat × List Nat × Nat × Nat) := []
def s64Witnesses := unpackWitnesses s64StockWords [271889, 535057, 799249]
def s64Sample : (Nat × Nat) := (0x108bc462d128ac22290887c4a1d1186c42191285c4617108544213128bc462f108b4422b128a446291089c221d0886c2217128544613128b4462b108a44a271189c2219088542213, 32)
def s64Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x34d34d2e99e7193c3 0x931c400e24c70e038831c380e1a4b0ac54432a18150807c203c000f 6 2 12 4 1 4
def s64Data : (Nat → Nat × Nat) := fun i => decodeNode 3 15 0xc7298e401c925898a8995102a203e00780078 i
def s64Tags := dagTraceTags s64Mask 32 (dagTagBases s64StockWords 0xf00fe0f8ff0fd8e4ccee369aaadd2d590ff01f07 0xe7ffe3f800000000248882904244414818001c07 32) 4 s64Data
def s64States := dagTrace s64Mask s64StockWords 4 s64Data
def s64Check := dagCheckNode s64Mask s64Goal none (dagKnownCloses s64Goal s64Cuts) 10 s64States emptyMoves s64Links s64Sample s64Tags
def s64RootAt (token : Nat) : Bool := let s := rootState s64StockWords 4 token; !dagAllowedRoot s64Witnesses s.2.1 || dagLocal s64Mask s64Goal none (dagKnownCloses s64Goal s64Cuts) s || dagRef 10 s64States emptyMoves s64Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64RootBlock0 : treeBlock 0 32 s64RootAt = true := by decide +kernel
theorem s64Roots : dagCheckRoots s64Mask s64Goal none (dagKnownCloses s64Goal s64Cuts) s64Witnesses (dagRef 10 s64States emptyMoves s64Links 0) s64StockWords 4 = true := s64RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64B0 : treeBlock 0 10 s64Check = true := by decide +kernel
theorem s64Blocks : treeBlock 0 10 s64Check = true := s64B0
theorem s64Known : Known s64Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Stock : Lower s64Mask s64StockWords s64Goal 5 := by
  apply lowerDag _ _ _ _ (emptyAutos s64Mask s64Goal) _ _ _ s64Known _ s64Roots s64Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s64StockWords; decide +kernel
  · decide +kernel
  · simp only [s64Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; exact False.elim h
def s65Mask : Nat := 0x5555555555555555
abbrev s65Goal : Nat := sGoal &&& s65Mask
abbrev s65StockWords : List Nat := projectDAGStock s65Mask sBase [1, 2, 3, 4, 5]
def s65Fact : (Nat × List Nat × Nat × Nat) := (s65Mask, s65StockWords, 6, s65Goal)
def s65Cuts : List (Nat × List Nat × Nat × Nat) := [s9Fact]
def s65Witnesses := unpackWitnesses s65StockWords [11284, 273426, 554034, 797702, 1068038]
def s65Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s65Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s65States := dagTrace s65Mask s65StockWords 5 s65Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Roots : dagCheckRoots s65Mask s65Goal none (dagKnownCloses s65Goal s65Cuts) s65Witnesses (dagRef 0 s65States emptyMoves s65Links 0) s65StockWords 5 = true := by decide +kernel
theorem s65Blocks : treeBlock 0 0 (dagCheckNode s65Mask s65Goal none (dagKnownCloses s65Goal s65Cuts) 0 s65States emptyMoves s65Links (0, 0) (fun _ => [])) = true := rfl
theorem s65Known : Known s65Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s9Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Stock : Lower s65Mask s65StockWords s65Goal 6 := by
  apply lowerDag _ _ _ _ (emptyAutos s65Mask s65Goal) _ _ _ s65Known _ s65Roots s65Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s65StockWords; decide +kernel
  · decide +kernel
  · simp only [s65Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s66Mask : Nat := 0xcccccccccccccccc
abbrev s66Goal : Nat := sGoal &&& s66Mask
abbrev s66StockWords : List Nat := projectDAGStock s66Mask sBase [0, 2, 3, 4, 5]
def s66Fact : (Nat × List Nat × Nat × Nat) := (s66Mask, s66StockWords, 8, s66Goal)
def s66Cuts : List (Nat × List Nat × Nat × Nat) := [s9Fact, s14Fact, s15Fact, s16Fact, s18Fact, s19Fact, s17Fact]
def s66Witnesses := unpackWitnesses s66StockWords [3590, 265731, 529923, 796163, 1068038]
def s66Sample : (Nat × Nat) := (0x150bc462f070bc442e050b80c2e110ac142b018ac44270309c0627190985426118981c2601098341f0707c241e050780c1e0906c141b0186c24170305c06171905834160705804161904c46130d04c04130503c0c0f0183c540b1182c340b0702c040b1181c1c070101c643a150e8343a190d86433118cc542e070b8542b118ac4627110980c260d0781c1e0d06c24160305824130184c1c0f0502c060b0301c0607, 72)
def s66Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x590b21606c0580ae35c2b8570ae15c2b8570ae15c2b8570ae15c2b8570ae154a99530a614c290d02a01402714c294520a4048090120240435824ed9b2b0652e914eb97622c3140d801 0x3301066648cb0f17808316305c020b404183182c0105e080b40a1701a2c02a5e054b807168142c01c57870aa4b13314a362020628958a501a0abc3853258918a513101f3351e628ab0e14c96216203c66a38c51461ea7c383a082580d4c014940114d870964b524961c0352e0564c044680423c384525885880d99a8c3144125a7e4b0f3101d32b3863a6cc5090091ac3832c6458cd4c1949731d22024598d8ab10143362665048100881b10c381f25839880698e8c314178702a4b44c96086200e65618c74298a04035060560804c08040001f 11 4 12 6 1 5
def s66Data : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0x324bf0f1e630758c1802a4c0713028480712c382b0e0992c270f48c38230e0792d1e4b07c381a4b066201a4b4592c15880532b14c745314170e0463210ca4431d118d836200ccd833280c10030360f0e0292c09880231d08c502c38064b4192c05880132b04c741314040d4102b0404c10080407c0 i
def s66Tags := dagTraceTags s66Mask 72 (dagTagBases s66StockWords 0xffff80000001fff00000007ffff001f80fe0ff807f800ff1c78e1cfc7ffc7f0e0e267d93e3f063f0fffe19c27f 0xd24e0008c189bde0000008524ca041700b40a90569062964c70e1824212422042402149240920090428808c025 72) 7 s66Data
def s66States := dagTrace s66Mask s66StockWords 7 s66Data
def s66Check := dagCheckNode s66Mask s66Goal none (dagKnownCloses s66Goal s66Cuts) 52 s66States emptyMoves s66Links s66Sample s66Tags
def s66RootAt (token : Nat) : Bool := let s := rootState s66StockWords 7 token; !dagAllowedRoot s66Witnesses s.2.1 || dagLocal s66Mask s66Goal none (dagKnownCloses s66Goal s66Cuts) s || dagRef 52 s66States emptyMoves s66Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66RootBlock0 : treeBlock 0 32 s66RootAt = true := by decide +kernel
theorem s66Roots : dagCheckRoots s66Mask s66Goal none (dagKnownCloses s66Goal s66Cuts) s66Witnesses (dagRef 52 s66States emptyMoves s66Links 0) s66StockWords 7 = true := s66RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66B0 : treeBlock 0 32 s66Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66B32 : treeBlock 32 20 s66Check = true := by decide +kernel
theorem s66Blocks : treeBlock 0 52 s66Check = true := (@treeBlock_merge 0 32 20 s66Check s66B0 s66B32)
theorem s66Known : Known s66Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s17Stock) s19Stock) s18Stock) s16Stock) s15Stock) s14Stock) s9Stock)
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
  · simp only [s66Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s67Mask : Nat := 0xf0f0f0f0f0f0f0f
abbrev s67Goal : Nat := sGoal &&& s67Mask
abbrev s67StockWords : List Nat := projectDAGStock s67Mask sBase [0, 1, 3, 4, 5]
def s67Fact : (Nat × List Nat × Nat × Nat) := (s67Mask, s67StockWords, 6, s67Goal)
def s67Cuts : List (Nat × List Nat × Nat × Nat) := [s14Fact]
def s67Witnesses := unpackWitnesses s67StockWords [4616, 271889, 528897, 796163, 1078298]
def s67Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s67Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s67States := dagTrace s67Mask s67StockWords 5 s67Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s67Roots : dagCheckRoots s67Mask s67Goal none (dagKnownCloses s67Goal s67Cuts) s67Witnesses (dagRef 0 s67States emptyMoves s67Links 0) s67StockWords 5 = true := by decide +kernel
theorem s67Blocks : treeBlock 0 0 (dagCheckNode s67Mask s67Goal none (dagKnownCloses s67Goal s67Cuts) 0 s67States emptyMoves s67Links (0, 0) (fun _ => [])) = true := rfl
theorem s67Known : Known s67Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s14Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s67Stock : Lower s67Mask s67StockWords s67Goal 6 := by
  apply lowerDag _ _ _ _ (emptyAutos s67Mask s67Goal) _ _ _ s67Known _ s67Roots s67Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s67StockWords; decide +kernel
  · decide +kernel
  · simp only [s67Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s68Mask : Nat := 0xf0f0f0f0f0f0f0f0
abbrev s68Goal : Nat := sGoal &&& s68Mask
abbrev s68StockWords : List Nat := projectDAGStock s68Mask sBase [0, 1, 3, 4, 5]
def s68Fact : (Nat × List Nat × Nat × Nat) := (s68Mask, s68StockWords, 6, s68Goal)
def s68Cuts : List (Nat × List Nat × Nat × Nat) := [s20Fact]
def s68Witnesses := unpackWitnesses s68StockWords [3590, 265733, 530949, 797189, 1068038]
def s68Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s68Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s68States := dagTrace s68Mask s68StockWords 5 s68Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s68Roots : dagCheckRoots s68Mask s68Goal none (dagKnownCloses s68Goal s68Cuts) s68Witnesses (dagRef 0 s68States emptyMoves s68Links 0) s68StockWords 5 = true := by decide +kernel
theorem s68Blocks : treeBlock 0 0 (dagCheckNode s68Mask s68Goal none (dagKnownCloses s68Goal s68Cuts) 0 s68States emptyMoves s68Links (0, 0) (fun _ => [])) = true := rfl
theorem s68Known : Known s68Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s20Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s68Stock : Lower s68Mask s68StockWords s68Goal 6 := by
  apply lowerDag _ _ _ _ (emptyAutos s68Mask s68Goal) _ _ _ s68Known _ s68Roots s68Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s68StockWords; decide +kernel
  · decide +kernel
  · simp only [s68Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s69Mask : Nat := 0xff00ff00ff00ff
abbrev s69Goal : Nat := sGoal &&& s69Mask
abbrev s69StockWords : List Nat := projectDAGStock s69Mask sBase [0, 1, 2, 4, 5]
def s69Fact : (Nat × List Nat × Nat × Nat) := (s69Mask, s69StockWords, 8, s69Goal)
def s69Cuts : List (Nat × List Nat × Nat × Nat) := [s26Fact]
def s69Witnesses := unpackWitnesses s69StockWords [3590, 265733, 527875, 796163, 1068038]
def s69Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s69Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s69States := dagTrace s69Mask s69StockWords 7 s69Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Roots : dagCheckRoots s69Mask s69Goal none (dagKnownCloses s69Goal s69Cuts) s69Witnesses (dagRef 0 s69States emptyMoves s69Links 0) s69StockWords 7 = true := by decide +kernel
theorem s69Blocks : treeBlock 0 0 (dagCheckNode s69Mask s69Goal none (dagKnownCloses s69Goal s69Cuts) 0 s69States emptyMoves s69Links (0, 0) (fun _ => [])) = true := rfl
theorem s69Known : Known s69Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s26Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Stock : Lower s69Mask s69StockWords s69Goal 8 := by
  apply lowerDag _ _ _ _ (emptyAutos s69Mask s69Goal) _ _ _ s69Known _ s69Roots s69Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s69StockWords; decide +kernel
  · decide +kernel
  · simp only [s69Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s70Mask : Nat := 0xff00ff00ff00ff00
abbrev s70Goal : Nat := sGoal &&& s70Mask
abbrev s70StockWords : List Nat := projectDAGStock s70Mask sBase [0, 1, 2, 4, 5]
def s70Fact : (Nat × List Nat × Nat × Nat) := (s70Mask, s70StockWords, 6, s70Goal)
def s70Cuts : List (Nat × List Nat × Nat × Nat) := [s10Fact]
def s70Witnesses := unpackWitnesses s70StockWords [4616, 277532, 539674, 801806, 1072142]
def s70Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s70Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s70States := dagTrace s70Mask s70StockWords 5 s70Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s70Roots : dagCheckRoots s70Mask s70Goal none (dagKnownCloses s70Goal s70Cuts) s70Witnesses (dagRef 0 s70States emptyMoves s70Links 0) s70StockWords 5 = true := by decide +kernel
theorem s70Blocks : treeBlock 0 0 (dagCheckNode s70Mask s70Goal none (dagKnownCloses s70Goal s70Cuts) 0 s70States emptyMoves s70Links (0, 0) (fun _ => [])) = true := rfl
theorem s70Known : Known s70Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s10Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s70Stock : Lower s70Mask s70StockWords s70Goal 6 := by
  apply lowerDag _ _ _ _ (emptyAutos s70Mask s70Goal) _ _ _ s70Known _ s70Roots s70Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s70StockWords; decide +kernel
  · decide +kernel
  · simp only [s70Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s71Mask : Nat := 0xffff0000ffff0000
abbrev s71Goal : Nat := sGoal &&& s71Mask
abbrev s71StockWords : List Nat := projectDAGStock s71Mask sBase [0, 1, 2, 3, 5]
def s71Fact : (Nat × List Nat × Nat × Nat) := (s71Mask, s71StockWords, 7, s71Goal)
def s71Cuts : List (Nat × List Nat × Nat × Nat) := [s21Fact, s28Fact, s29Fact, s25Fact]
def s71Witnesses := unpackWitnesses s71StockWords [9746, 271889, 535057, 799249, 1078298]
def s71Sample : (Nat × Nat) := (0x190dc62371e0d860360a0d824361e0d460350a0d42235180cc2433088cc381f0d07c781e0c078281e09078781d0c074281d08874301b0906c221b1c06462190e06434190806428170905c22171a05864160e05834160805868151885438150805464131884c34130804c783e1e0f4703a190e8343a1c0e462391a0d864361a0d46235190cc62330e078341e0e074341b0c06422190a05824160a05422150904c2213, 72)
def s71Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xc0c0c0c0c0c0c0c0a2a0a01901 0x581a280a13258832b398a98c50a05640131807880242010001f 8 4 12 4 1 5
def s71Data : (Nat → Nat × Nat) := fun i => decodeNode 3 15 0x34805124b09959315262840ac809900f2012402080f8 i
def s71Tags := dagTraceTags s71Mask 72 (dagTagBases s71StockWords 0xfff800000001fff0000007fffe0001fc0fc0ffc7fe01ffe183ce3cfc3fe1c1fe1f733d33c3fe1fffc1fe8cf3cf 0xf32110303199eff0002207992c0c45d80f802a8554092941828a28841220849414312512404802504088045045 72) 6 s71Data
def s71States := dagTrace s71Mask s71StockWords 6 s71Data
def s71Check := dagCheckNode s71Mask s71Goal none (dagKnownCloses s71Goal s71Cuts) 12 s71States emptyMoves s71Links s71Sample s71Tags
def s71RootAt (token : Nat) : Bool := let s := rootState s71StockWords 6 token; !dagAllowedRoot s71Witnesses s.2.1 || dagLocal s71Mask s71Goal none (dagKnownCloses s71Goal s71Cuts) s || dagRef 12 s71States emptyMoves s71Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s71RootBlock0 : treeBlock 0 32 s71RootAt = true := by decide +kernel
theorem s71Roots : dagCheckRoots s71Mask s71Goal none (dagKnownCloses s71Goal s71Cuts) s71Witnesses (dagRef 12 s71States emptyMoves s71Links 0) s71StockWords 6 = true := s71RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s71B0 : treeBlock 0 12 s71Check = true := by decide +kernel
theorem s71Blocks : treeBlock 0 12 s71Check = true := s71B0
theorem s71Known : Known s71Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s25Stock) s29Stock) s28Stock) s21Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s71Stock : Lower s71Mask s71StockWords s71Goal 7 := by
  apply lowerDag _ _ _ _ (emptyAutos s71Mask s71Goal) _ _ _ s71Known _ s71Roots s71Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s71StockWords; decide +kernel
  · decide +kernel
  · simp only [s71Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s72Mask : Nat := 0xffffffff
abbrev s72Goal : Nat := sGoal &&& s72Mask
abbrev s72StockWords : List Nat := projectDAGStock s72Mask sBase [0, 1, 2, 3, 4]
def s72Fact : (Nat × List Nat × Nat × Nat) := (s72Mask, s72StockWords, 8, s72Goal)
def s72Cuts : List (Nat × List Nat × Nat × Nat) := [s26Fact]
def s72Witnesses := unpackWitnesses s72StockWords [3590, 265733, 527875, 791041, 1058307]
def s72Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s72Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s72States := dagTrace s72Mask s72StockWords 7 s72Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s72Roots : dagCheckRoots s72Mask s72Goal none (dagKnownCloses s72Goal s72Cuts) s72Witnesses (dagRef 0 s72States emptyMoves s72Links 0) s72StockWords 7 = true := by decide +kernel
theorem s72Blocks : treeBlock 0 0 (dagCheckNode s72Mask s72Goal none (dagKnownCloses s72Goal s72Cuts) 0 s72States emptyMoves s72Links (0, 0) (fun _ => [])) = true := rfl
theorem s72Known : Known s72Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s26Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s72Stock : Lower s72Mask s72StockWords s72Goal 8 := by
  apply lowerDag _ _ _ _ (emptyAutos s72Mask s72Goal) _ _ _ s72Known _ s72Roots s72Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s72StockWords; decide +kernel
  · decide +kernel
  · simp only [s72Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s73Mask : Nat := 0xffffffff00000000
abbrev s73Goal : Nat := sGoal &&& s73Mask
abbrev s73StockWords : List Nat := projectDAGStock s73Mask sBase [0, 1, 2, 3, 4]
def s73Fact : (Nat × List Nat × Nat × Nat) := (s73Mask, s73StockWords, 8, s73Goal)
def s73Cuts : List (Nat × List Nat × Nat × Nat) := [s13Fact, s19Fact, s23Fact, s27Fact, s29Fact]
def s73Witnesses := unpackWitnesses s73StockWords [21032, 281636, 543778, 807457, 1074723]
def s73Sample : (Nat × Nat) := (0x128dc46371e0d86036120d844361e0d46035120d44235180cc4433108cc582f150bc4a2f118bc782e140b8482e110b8782d140b4482d108b4502b110ac422b1c0a46229160a45429128a44629100a448271109c42271a098642616098542612898462610098783e1e0f4703a190e8543a1c0e462391a0d864361a0d46235128d46433188cc4633160b8542e160b44a2d150ac462b140a442291289c4627120984426, 72)
def s73Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xc8320c8320c8320c8320c8320c8320c8320c8320c8320c8302c0300c0300c0300c02c4a1244811b55d125390a406401 0x1201a2302845870764b0c3100d31445870724b0bb100c3144387c830e0f9989e0313b870724b0b3100b3143666c68ca8c98a1503d2201a630e0bc961662014628558f4a01b1302a2203448020881f100361e054380206e1c0c92c16c4028c504e1c0892c0ec5619880299984314060660803c08040001f 10 4 12 6 1 5
def s73Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x692028961c270f9187083314018a30e0f2587336319518c50d870592c2b10158f4806c402a2004100f8606c302a18040f0e052582620118a0b0e03258162b0b1004ccc26281033080784020203e0 i
def s73Tags := dagTraceTags s73Mask 72 (dagTagBases s73StockWords 0xfff800000007fff0000007ffffe007f00ff0ffc7ff801ffe0f8f0ffc3ff8701ffdcc7ccfc3ff87fffc0233f3fc 0x3320440c0307bf60002206664b00c7600ea0aa85550292a60a8b0a441288214950c454c5c0498094c43011b15c 72) 7 s73Data
def s73States := dagTrace s73Mask s73StockWords 7 s73Data
def s73Check := dagCheckNode s73Mask s73Goal none (dagKnownCloses s73Goal s73Cuts) 37 s73States emptyMoves s73Links s73Sample s73Tags
def s73RootAt (token : Nat) : Bool := let s := rootState s73StockWords 7 token; !dagAllowedRoot s73Witnesses s.2.1 || dagLocal s73Mask s73Goal none (dagKnownCloses s73Goal s73Cuts) s || dagRef 37 s73States emptyMoves s73Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s73RootBlock0 : treeBlock 0 32 s73RootAt = true := by decide +kernel
theorem s73Roots : dagCheckRoots s73Mask s73Goal none (dagKnownCloses s73Goal s73Cuts) s73Witnesses (dagRef 37 s73States emptyMoves s73Links 0) s73StockWords 7 = true := s73RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s73B0 : treeBlock 0 32 s73Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s73B32 : treeBlock 32 5 s73Check = true := by decide +kernel
theorem s73Blocks : treeBlock 0 37 s73Check = true := (@treeBlock_merge 0 32 5 s73Check s73B0 s73B32)
theorem s73Known : Known s73Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s29Stock) s27Stock) s23Stock) s19Stock) s13Stock)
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
  · simp only [s73Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s74Mask : Nat := 0xa5a5a5a5a5a5a5a5
abbrev s74Goal : Nat := sGoal &&& s74Mask
abbrev s74StockWords : List Nat := projectDAGStock s74Mask sBase [1, 0, 3, 4, 5]
def s74Fact : (Nat × List Nat × Nat × Nat) := (s74Mask, s74StockWords, 7, s74Goal)
def s74Cuts : List (Nat × List Nat × Nat × Nat) := [s32Fact]
def s74Witnesses := unpackWitnesses s74StockWords [3589, 265730, 530949, 797189, 1078298]
def s74Links : (Nat → Nat → Option (Nat × Nat)) := fun _ _ => none
def s74Data : (Nat → Nat × Nat) := fun _ => (0, 0)
def s74States := dagTrace s74Mask s74StockWords 6 s74Data
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s74Roots : dagCheckRoots s74Mask s74Goal none (dagKnownCloses s74Goal s74Cuts) s74Witnesses (dagRef 0 s74States emptyMoves s74Links 0) s74StockWords 6 = true := by decide +kernel
theorem s74Blocks : treeBlock 0 0 (dagCheckNode s74Mask s74Goal none (dagKnownCloses s74Goal s74Cuts) 0 s74States emptyMoves s74Links (0, 0) (fun _ => [])) = true := rfl
theorem s74Known : Known s74Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s32Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s74Stock : Lower s74Mask s74StockWords s74Goal 7 := by
  apply lowerDag _ _ _ _ (emptyAutos s74Mask s74Goal) _ _ _ s74Known _ s74Roots s74Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s74StockWords; decide +kernel
  · decide +kernel
  · simp only [s74Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl <;> decide +kernel
def s75Mask : Nat := 0xcc33cc33cc33cc33
abbrev s75Goal : Nat := sGoal &&& s75Mask
abbrev s75StockWords : List Nat := projectDAGStock s75Mask sBase [0, 2, 1, 4, 5]
def s75Fact : (Nat × List Nat × Nat × Nat) := (s75Mask, s75StockWords, 8, s75Goal)
def s75Cuts : List (Nat × List Nat × Nat × Nat) := [s47Fact, s16Fact, s43Fact, s44Fact, s45Fact, s46Fact]
def s75Witnesses := unpackWitnesses s75StockWords [5642, 272913, 529921, 797189, 1072142]
def s75Sample : (Nat × Nat) := (0x806c1c1b0086c601512054421500054540f1283c340f0203c020f1082c220b0282c000b1a0f8543e0d0f81c3e188ec543b0d0ec603a050e86035120d442350a0d42235028d4542f128bc1c2f120b8142e108ac142b0d07c1c1f0a078141e0886c141b1a05462151285420150205402150503c0a0f1502c340b0702c020b150e8343a1a0d46235128d4542e070b8542b0d0781c1e0d06c2815088540a150703c140b, 72)
def s75Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xb42d0b42d0b42d0b42c1b02c0b02c0ac6b0ac2b0ac2b0ac2b0ac2b09d225791b3559143509406001 0x1e32874041c931624b0f62030c51cc385cccce3146c074b00869881633148c65901d624b0d62028c51793d5a4c5362648c99531450045363248cc9131440044f92c398c4d62024c50c92c2d8c4a62024c50892c1d8c466271588043270cc6c231404020001f 10 4 12 5 1 5
def s75Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x194600427870801d43101c074f258693d2c9894c50a0225632219910c508022492c1b188d88072582631131008c50525816310b1385880264e131b098a04020203e0 i
def s75Tags := dagTraceTags s75Mask 72 (dagTagBases s75StockWords 0xfffffc0000ff00fe00fffe03ffc0f8fce1ffff81fff03fc7e31ff0f07ff3cff03edeffff0e7fcf3fff393f 0x1d88cd71a80e08bd009044ab4c02ad0470b84140768157502ec7e348a2902ae18a922a56249e0816882651180c 72) 7 s75Data
def s75States := dagTrace s75Mask s75StockWords 7 s75Data
def s75Check := dagCheckNode s75Mask s75Goal none (dagKnownCloses s75Goal s75Cuts) 31 s75States emptyMoves s75Links s75Sample s75Tags
def s75RootAt (token : Nat) : Bool := let s := rootState s75StockWords 7 token; !dagAllowedRoot s75Witnesses s.2.1 || dagLocal s75Mask s75Goal none (dagKnownCloses s75Goal s75Cuts) s || dagRef 31 s75States emptyMoves s75Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s75RootBlock0 : treeBlock 0 32 s75RootAt = true := by decide +kernel
theorem s75Roots : dagCheckRoots s75Mask s75Goal none (dagKnownCloses s75Goal s75Cuts) s75Witnesses (dagRef 31 s75States emptyMoves s75Links 0) s75StockWords 7 = true := s75RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s75B0 : treeBlock 0 31 s75Check = true := by decide +kernel
theorem s75Blocks : treeBlock 0 31 s75Check = true := s75B0
theorem s75Known : Known s75Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s46Stock) s45Stock) s44Stock) s43Stock) s16Stock) s47Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s75Stock : Lower s75Mask s75StockWords s75Goal 8 := by
  apply lowerDag _ _ _ _ (emptyAutos s75Mask s75Goal) _ _ _ s75Known _ s75Roots s75Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s75StockWords; decide +kernel
  · decide +kernel
  · simp only [s75Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s76Mask : Nat := 0xf00ff00ff00ff00f
abbrev s76Goal : Nat := sGoal &&& s76Mask
abbrev s76StockWords : List Nat := projectDAGStock s76Mask sBase [0, 1, 2, 4, 5]
def s76Fact : (Nat × List Nat × Nat × Nat) := (s76Mask, s76StockWords, 7, s76Goal)
def s76Cuts : List (Nat × List Nat × Nat × Nat) := [s50Fact, s51Fact, s52Fact]
def s76Witnesses := unpackWitnesses s76StockWords [6668, 271889, 530945, 796163, 1072142]
def s76Sample : (Nat × Nat) := (0x1104c42130004c580f1183c380f0103c020f1e034420d08834060d00034783f190f8583e0e0f81c3e188f4583d0e0f46033110cc4233090cc2233018cc582f118bc1c2f1e0b8442e060b8782d108b4182d0e07c1c1f1e078241e06078781d08874181d1904c62131184c20130104c02130603c060f16034380d07034020d1e0f8783d190cc6233118cc582e070b8582d0e0781c1e0e07424130884c06130703c180d, 72)
def s76Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x482412090482412081402010080401c4d1683403801 0x44cc100303e4c0e324340d0c92d2e4b0a62b2589c86211d880602b1409c401f0c06c200904020001f 9 4 12 5 1 5
def s76Data : (Nat → Nat × Nat) := fun i => decodeNode 4 16 0x330b030b93053245034492d192c162b162716211620102b1027101f101b10091008101f0 i
def s76Tags := dagTraceTags s76Mask 72 (dagTagBases s76StockWords 0x7fffff00000ff00e007ffe00fffc0f8fc1ffff81ffff03fc7e3ff07c7ff8f8ff0bedefffc3ffc7c7fff793f 0xd8c7371b624e08fd0004a6acc24b6d04f0b81485d816ded02ec7e38a1242ad050a922a5649702168202651180c 72) 6 s76Data
def s76States := dagTrace s76Mask s76StockWords 6 s76Data
def s76Check := dagCheckNode s76Mask s76Goal none (dagKnownCloses s76Goal s76Cuts) 18 s76States emptyMoves s76Links s76Sample s76Tags
def s76RootAt (token : Nat) : Bool := let s := rootState s76StockWords 6 token; !dagAllowedRoot s76Witnesses s.2.1 || dagLocal s76Mask s76Goal none (dagKnownCloses s76Goal s76Cuts) s || dagRef 18 s76States emptyMoves s76Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s76RootBlock0 : treeBlock 0 32 s76RootAt = true := by decide +kernel
theorem s76Roots : dagCheckRoots s76Mask s76Goal none (dagKnownCloses s76Goal s76Cuts) s76Witnesses (dagRef 18 s76States emptyMoves s76Links 0) s76StockWords 6 = true := s76RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s76B0 : treeBlock 0 18 s76Check = true := by decide +kernel
theorem s76Blocks : treeBlock 0 18 s76Check = true := s76B0
theorem s76Known : Known s76Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s52Stock) s51Stock) s50Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s76Stock : Lower s76Mask s76StockWords s76Goal 7 := by
  apply lowerDag _ _ _ _ (emptyAutos s76Mask s76Goal) _ _ _ s76Known _ s76Roots s76Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s76StockWords; decide +kernel
  · decide +kernel
  · simp only [s76Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl | rfl | rfl <;> decide +kernel
def s77Mask : Nat := 0xff0000ffff0000ff
abbrev s77Goal : Nat := sGoal &&& s77Mask
abbrev s77StockWords : List Nat := projectDAGStock s77Mask sBase [0, 1, 2, 3, 5]
def s77Fact : (Nat × List Nat × Nat × Nat) := (s77Mask, s77StockWords, 7, s77Goal)
def s77Cuts : List (Nat × List Nat × Nat × Nat) := [s58Fact, s59Fact, s60Fact, s61Fact]
def s77Witnesses := unpackWitnesses s77StockWords [3590, 265733, 527875, 799233, 1068038]
def s77Sample : (Nat × Nat) := (0x108640a190186400191201c44071081c00071e0fc703e0e0f8343e1c0f44a3d0e0f4703b118ec343b1e0e8443a0c0e87839108e430391209c44271089c0c270289c062712898462610098082601098381f0d07c781e0c0780c1e1e074301d02874301b0186c70190e0643419008644a071181c08070101c02071e0f8783d1c0e8343a1c0e44a271189c4826110980c260e078341e0e074341b0c0640c070281c0607, 72)
def s77Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0xcc61 0xa4b4c96001f 4 2 12 2 1 3
def s77Data : (Nat → Nat × Nat) := fun i => decodeNode 1 13 0x496e4b203e i
def s77Tags := dagTraceTags s77Mask 72 (dagTagBases s77StockWords 0xffffffe00003ff00f0ffff001fff83e0f80ffe00ffffe07f1fe70ff1f8ffff187edfd7ff8fc7fc18fffd383f 0x8ecdb6e3848463be0000fb6d001ed703e0f848a6249a55a25315a62410d0552909284b55e204822f0028e41803 72) 6 s77Data
def s77States := dagTrace s77Mask s77StockWords 6 s77Data
def s77Check := dagCheckNode s77Mask s77Goal none (dagKnownCloses s77Goal s77Cuts) 3 s77States emptyMoves s77Links s77Sample s77Tags
def s77RootAt (token : Nat) : Bool := let s := rootState s77StockWords 6 token; !dagAllowedRoot s77Witnesses s.2.1 || dagLocal s77Mask s77Goal none (dagKnownCloses s77Goal s77Cuts) s || dagRef 3 s77States emptyMoves s77Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77RootBlock0 : treeBlock 0 32 s77RootAt = true := by decide +kernel
theorem s77Roots : dagCheckRoots s77Mask s77Goal none (dagKnownCloses s77Goal s77Cuts) s77Witnesses (dagRef 3 s77States emptyMoves s77Links 0) s77StockWords 6 = true := s77RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77B0 : treeBlock 0 3 s77Check = true := by decide +kernel
theorem s77Blocks : treeBlock 0 3 s77Check = true := s77B0
theorem s77Known : Known s77Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s61Stock) s60Stock) s59Stock) s58Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Stock : Lower s77Mask s77StockWords s77Goal 7 := by
  apply lowerDag _ _ _ _ (emptyAutos s77Mask s77Goal) _ _ _ s77Known _ s77Roots s77Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s77StockWords; decide +kernel
  · decide +kernel
  · simp only [s77Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s78Mask : Nat := 0x6666666666666666
abbrev s78Goal : Nat := sGoal &&& s78Mask
abbrev s78StockWords : List Nat := projectDAGStock s78Mask sBase [0, 1, 2, 3, 4, 5]
def s78Fact : (Nat × List Nat × Nat × Nat) := (s78Mask, s78StockWords, 7, s78Goal)
def s78Cuts : List (Nat × List Nat × Nat × Nat) := [s9Fact, s30Fact, s31Fact]
def s78Witnesses := unpackWitnesses s78StockWords [535057, 791041, 1059333, 1330182]
def s78Sample : (Nat × Nat) := (0x70f8623d128f4443a090e8143a108e42239110d82436030d84235088d40a35110b8142e030b8422d028b46229150a44a29008a46426150984a2607098042609078141e03078221d0287462190d0640219190583416070580416188544a15008544a0d07034020d108242209050240a09190e8543a0d0e86239190d86235128d4542e070b84a2d108a4442603098341e070782219090580c16088540a15028340209, 72)
def s78Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x6318c4942 0x592c4314392c2314103e003d 5 2 12 3 1 3
def s78Data : (Nat → Nat × Nat) := fun i => decodeNode 2 14 0x92c8c5292c4c5103e00f4 i
def s78Tags := dagTraceTags s78Mask 72 (dagTagBases s78StockWords 0xfffffff000003ffe00fffc000fffe03f81fcff03fe0ff01ffc79c3e0ffe1ff8ffc03f7be9ce381fe0f003a67b0631c7e01f0ffc5984f 0x72925dc048d237dc00494811096c812f0168840108a42608986180a024a462825840b2969ce389be2f08ba67b0631c7641d0f745984f 72) 6 s78Data
def s78States := dagTrace s78Mask s78StockWords 6 s78Data
def s78Check := dagCheckNode s78Mask s78Goal none (dagKnownCloses s78Goal s78Cuts) 6 s78States emptyMoves s78Links s78Sample s78Tags
def s78RootAt (token : Nat) : Bool := let s := rootState s78StockWords 6 token; !dagAllowedRoot s78Witnesses s.2.1 || dagLocal s78Mask s78Goal none (dagKnownCloses s78Goal s78Cuts) s || dagRef 6 s78States emptyMoves s78Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s78RootBlock0 : treeBlock 0 64 s78RootAt = true := by decide +kernel
theorem s78Roots : dagCheckRoots s78Mask s78Goal none (dagKnownCloses s78Goal s78Cuts) s78Witnesses (dagRef 6 s78States emptyMoves s78Links 0) s78StockWords 6 = true := s78RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s78B0 : treeBlock 0 6 s78Check = true := by decide +kernel
theorem s78Blocks : treeBlock 0 6 s78Check = true := s78B0
theorem s78Known : Known s78Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s31Stock) s30Stock) s9Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s78Stock : Lower s78Mask s78StockWords s78Goal 7 := by
  apply lowerDag _ _ _ _ (emptyAutos s78Mask s78Goal) _ _ _ s78Known _ s78Roots s78Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s78StockWords; decide +kernel
  · decide +kernel
  · simp only [s78Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl | rfl | rfl <;> decide +kernel
def s79Mask : Nat := 0x55aa55aa55aa55aa
abbrev s79Goal : Nat := sGoal &&& s79Mask
abbrev s79StockWords : List Nat := projectDAGStock s79Mask sBase [0, 1, 2, 3, 4, 5]
def s79Fact : (Nat × List Nat × Nat × Nat) := (s79Mask, s79StockWords, 8, s79Goal)
def s79Cuts : List (Nat × List Nat × Nat × Nat) := [s36Fact, s10Fact, s33Fact, s34Fact, s35Fact, s37Fact, s11Fact]
def s79Witnesses := unpackWitnesses s79StockWords [265733, 527875, 1058307, 1334286]
def s79Sample : (Nat × Nat) := (0x1081c22070601c14071c0f8583e150f8383e0d0f81c3e1e0e8503a0c0e8143a188dc4a37118dc7835108d42235028d44233088cc06331e0b8502e060b8142e1089c0a270189c781e0c078181e0507822170285c0617188544a150e05402151884c46130d04c02131281c46070701c02071e0f8703a150e8343a188d44a35188cc4633160b8542e070b84a271189c381e0d0781c1e088540a150884c06130281c0607, 72)
def s79Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x288510a2144288510a2144288510a2144288501a013c670ce09c1382704e09c1382614b194328248c9092124240c8090120238c34825042084107e4fc1f83f07a4e8da331358a9d5219d72742a41b803 0x3863070c60e24c1bb19366266ec78d98f1a9a03404064080d64b1a18a3303164010c5881818a3192c5e628c24b1798a2c92c4ac408ccd57320ad62056662a4c95398ca20415925891881081aab93150c4c9cc99518a1f04153264a18c93999263143c082964b123101d035472588989d0b10203313e64e78c6ce98a1cc3837264698cccb12986202e66658c94a98d94314260804a4b08b13903271e63638c5068138c01b1601e280204c96086270ec4018c9c298d843140606a080fc081f00037 11 4 12 6 1 5
def s79Data : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0x24c2963c818f1f92c50c51403150021492c3e4b0b3142d9049620264b089311cc507932198c8633218c50692c15880592c1189c462010cc4432710c6c4314130e039320d8cc36250d88033330cc94331b0cc5030400e4b0262708c9c231b08c5020270806c200f08020292c0589c162004c9c131b04c501035040fc003e000dc0 i
def s79Tags := dagTraceTags s79Mask 72 (dagTagBases s79StockWords 0xffffffe00003ffe000fffff01fffc3fc1fc0ffc00f1e0003c39c0ffc3f8ffffc3e33ff3ffff87fffc3ffcffcff003ff0e1fffc3c63f 0x8e33e4c903333bf60049aa528192a83681a83ffc40f1e088bc39c0256148a54982a12d5212c4811224198c5ac5c003bf0e1f7743c63f 72) 7 s79Data
def s79States := dagTrace s79Mask s79StockWords 7 s79Data
def s79Check := dagCheckNode s79Mask s79Goal none (dagKnownCloses s79Goal s79Cuts) 57 s79States emptyMoves s79Links s79Sample s79Tags
def s79RootAt (token : Nat) : Bool := let s := rootState s79StockWords 7 token; !dagAllowedRoot s79Witnesses s.2.1 || dagLocal s79Mask s79Goal none (dagKnownCloses s79Goal s79Cuts) s || dagRef 57 s79States emptyMoves s79Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s79RootBlock0 : treeBlock 0 64 s79RootAt = true := by decide +kernel
theorem s79Roots : dagCheckRoots s79Mask s79Goal none (dagKnownCloses s79Goal s79Cuts) s79Witnesses (dagRef 57 s79States emptyMoves s79Links 0) s79StockWords 7 = true := s79RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s79B0 : treeBlock 0 32 s79Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s79B32 : treeBlock 32 25 s79Check = true := by decide +kernel
theorem s79Blocks : treeBlock 0 57 s79Check = true := (@treeBlock_merge 0 32 25 s79Check s79B0 s79B32)
theorem s79Known : Known s79Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s11Stock) s37Stock) s35Stock) s34Stock) s33Stock) s10Stock) s36Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s79Stock : Lower s79Mask s79StockWords s79Goal 8 := by
  apply lowerDag _ _ _ _ (emptyAutos s79Mask s79Goal) _ _ _ s79Known _ s79Roots s79Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s79StockWords; decide +kernel
  · decide +kernel
  · simp only [s79Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s80Mask : Nat := 0x55555555aaaaaaaa
abbrev s80Goal : Nat := sGoal &&& s80Mask
abbrev s80StockWords : List Nat := projectDAGStock s80Mask sBase [0, 1, 2, 3, 4, 5]
def s80Fact : (Nat × List Nat × Nat × Nat) := (s80Mask, s80StockWords, 8, s80Goal)
def s80Cuts : List (Nat × List Nat × Nat × Nat) := [s12Fact, s39Fact, s40Fact, s41Fact, s42Fact]
def s80Witnesses := unpackWitnesses s80StockWords [265733, 527875, 791041, 1058307]
def s80Sample : (Nat × Nat) := (0x1502440091201c44070881c703e1a0f8643e160f8543e1e0e8603a140e8443a1e0d86036120d844361e0b8502e120b8442e1a098642616098542610098781d088740a1d0886c061b1c06402190885c0a170185c68150085464130084c0a0f0183c580d00834540b0082c5009088240a090182402071e0f8703a190e8543a1a0d86436160b8542e1209844260886422150285422130184c0a0d0182c02090281c0607, 72)
def s80Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x298530a614c298530a614c298530a614c298530a614c298530a614c298530a614c298530a614c298530a6144a88510a21352684a390520238c708e11c23844388104e084107c6f81d9b836a6c5171a954c6890f99f02b43241c803 0x400343f0283ec3d3a641396293d33d3cc3d3a9413b33d3ac4c3994c3834c3792c36620343143792c35620333143692c35620323143492c336203231431c382c92c2762031c382b92c2662030c3e2fc382e3312d0312cc382b92c256202a3362932a283142403d2100d27c382692c256202463d230362202a2101a2103e200361f02a1ec381d9411c92c1b6411a62b196201833317314160321500e14c381392c1263711620103370f31f0e3140d0270c0080bc380a92c0962b086200733306314050330400f030080203f0103e0001f 11 4 12 7 1 5
def s80Data : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0xd220288b0f5e33d7b0f5c33d73131b94c6cd31992c4a4b0f6203e4b0d62034c50dc382f0f8ac3828cc4a0312b0e0992c24cd8832a20c508c381e4b076201d8f46036180a8603e140d8502a170e039410e4b036410d8ac36200cccc33140c0c8300e0f0e0292c098dc262008cdc231f08c502027080202c38064b0162b05880133304c5010330403c1008040fc003e0007c0 i
def s80Tags := dagTraceTags s80Mask 72 (dagTagBases s80StockWords 0x7ffffe000000ffc0007ffc01fff800fc3e0c7fc3c1fc07fef321c3fc3fffc3e7818fd933fffffe339e61ffc6bf800001ffffff003ff 0xf7fffff085150ffc000f33231aa5008ec34084ea30d080150d300022a2aa94145048a8929144454109242354290800000f7aeaf003ff 72) 7 s80Data
def s80States := dagTrace s80Mask s80StockWords 7 s80Data
def s80Check := dagCheckNode s80Mask s80Goal none (dagKnownCloses s80Goal s80Cuts) 65 s80States emptyMoves s80Links s80Sample s80Tags
def s80RootAt (token : Nat) : Bool := let s := rootState s80StockWords 7 token; !dagAllowedRoot s80Witnesses s.2.1 || dagLocal s80Mask s80Goal none (dagKnownCloses s80Goal s80Cuts) s || dagRef 65 s80States emptyMoves s80Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s80RootBlock0 : treeBlock 0 64 s80RootAt = true := by decide +kernel
theorem s80Roots : dagCheckRoots s80Mask s80Goal none (dagKnownCloses s80Goal s80Cuts) s80Witnesses (dagRef 65 s80States emptyMoves s80Links 0) s80StockWords 7 = true := s80RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s80B0 : treeBlock 0 32 s80Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s80B32 : treeBlock 32 32 s80Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s80B64 : treeBlock 64 1 s80Check = true := by decide +kernel
theorem s80Blocks : treeBlock 0 65 s80Check = true := (@treeBlock_merge 0 32 33 s80Check s80B0 (@treeBlock_merge 32 32 1 s80Check s80B32 s80B64))
theorem s80Known : Known s80Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s42Stock) s41Stock) s40Stock) s39Stock) s12Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s80Stock : Lower s80Mask s80StockWords s80Goal 8 := by
  apply lowerDag _ _ _ _ (emptyAutos s80Mask s80Goal) _ _ _ s80Known _ s80Roots s80Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s80StockWords; decide +kernel
  · decide +kernel
  · simp only [s80Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s81Mask : Nat := 0xff00ff00ff00ff0
abbrev s81Goal : Nat := sGoal &&& s81Mask
abbrev s81StockWords : List Nat := projectDAGStock s81Mask sBase [2, 0, 1, 3, 4, 5]
def s81Fact : (Nat × List Nat × Nat × Nat) := (s81Mask, s81StockWords, 8, s81Goal)
def s81Cuts : List (Nat × List Nat × Nat × Nat) := [s55Fact, s20Fact, s53Fact, s54Fact, s56Fact]
def s81Witnesses := unpackWitnesses s81StockWords [265734, 527877, 1059333, 1330182]
def s81Sample : (Nat × Nat) := (0xd0ec503a0c0e8143a140e430391a0dc4a37120d82836030d848350a0d40a35140ac142b1c0a45429128a410291209c0c270289c6826150984a2602098301b0506c70190d06410190a05c0c170285c68160d05808161a0544a1502054540b0d02c100b140243009050240a091281c08071c0e8543a0d0e870391a0d86835128d4542b140a44a27120980c260d06c30190a0580c160a0540a150502c10090301c0a07, 72)
def s81Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x2704e09a330658cb09612865049190318a28c508a1142284508a1142284508a1142284508a1051f1be0766e85d03a0740d91b0333660cc181ad35a0b41592b0506a0129a23440809002002b63241c803 0x1c008383306e048d8091bb12379346cc78d4041a8203462564682c0ca5780d34c4066c68b8091949b3163d5a034c24d17c9b2e6325a682b00495b102a3354e628ae4b1419aa631455258a4cc5418a2792c4c628964b1231aa16204b258898d503102492c46c62898810c96206203f8727b0e0ec9b1c63336c4068d04c99b983292e628580c8a80d1492d27258498ac8993903141e06a380ac680f8c0081725a2a4b04b13886200e66a18cac298a0402706036080fc081f00037 11 4 12 6 1 5
def s81Data : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0xcc36934bd8f2e040b7101d634764d9b63d6e4d1a936598c9634158049692c464b1033140c51092c34c50d92c264b0863121880892c198806c390f0e039360d8cc36200cd0433370cca433140c0c8301a0e4b4292c098ac232708c502035080ac201f08020292d064b0162705880133504cac13140409c101b040fc003e000dc0 i
def s81Tags := dagTraceTags s81Mask 72 (dagTagBases s81StockWords 0xffffffe000003ffc00fffc001fff803f83f0fc03f01f007f3c630cf3e30ff8fc70fa5ecb8f1ffe1fe3ffc5f33f03fc0fe0ff80c39cf3 0x4b92e9c41348b7f800a64881169a242f03a0fc03d09f087e3c630c9021448a486218464a01042240210180901103fc2f60f781c39cf3 72) 7 s81Data
def s81States := dagTrace s81Mask s81StockWords 7 s81Data
def s81Check := dagCheckNode s81Mask s81Goal none (dagKnownCloses s81Goal s81Cuts) 57 s81States emptyMoves s81Links s81Sample s81Tags
def s81RootAt (token : Nat) : Bool := let s := rootState s81StockWords 7 token; !dagAllowedRoot s81Witnesses s.2.1 || dagLocal s81Mask s81Goal none (dagKnownCloses s81Goal s81Cuts) s || dagRef 57 s81States emptyMoves s81Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s81RootBlock0 : treeBlock 0 64 s81RootAt = true := by decide +kernel
theorem s81Roots : dagCheckRoots s81Mask s81Goal none (dagKnownCloses s81Goal s81Cuts) s81Witnesses (dagRef 57 s81States emptyMoves s81Links 0) s81StockWords 7 = true := s81RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s81B0 : treeBlock 0 32 s81Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s81B32 : treeBlock 32 25 s81Check = true := by decide +kernel
theorem s81Blocks : treeBlock 0 57 s81Check = true := (@treeBlock_merge 0 32 25 s81Check s81B0 s81B32)
theorem s81Known : Known s81Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s56Stock) s54Stock) s53Stock) s20Stock) s55Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s81Stock : Lower s81Mask s81StockWords s81Goal 8 := by
  apply lowerDag _ _ _ _ (emptyAutos s81Mask s81Goal) _ _ _ s81Known _ s81Roots s81Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s81StockWords; decide +kernel
  · decide +kernel
  · simp only [s81Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s82Mask : Nat := 0xffffffffffffffff
abbrev s82Goal : Nat := sGoal &&& s82Mask
abbrev s82StockWords : List Nat := projectDAGStock s82Mask sBase [0, 1, 2, 3, 4, 5]
def s82Fact : (Nat × List Nat × Nat × Nat) := (s82Mask, s82StockWords, 11, s82Goal)
def s82Cuts : List (Nat × List Nat × Nat × Nat) := [s66Fact, s69Fact, s72Fact, s73Fact, s75Fact, s79Fact, s80Fact, s81Fact, s26Fact, s71Fact, s74Fact, s76Fact, s77Fact, s78Fact, s32Fact, s47Fact, s65Fact, s67Fact, s68Fact, s70Fact, s9Fact, s10Fact, s12Fact, s13Fact, s14Fact, s15Fact, s16Fact, s19Fact, s20Fact, s21Fact, s23Fact, s24Fact, s29Fact, s34Fact, s35Fact, s38Fact, s44Fact, s45Fact, s46Fact, s48Fact, s49Fact, s54Fact, s56Fact, s57Fact, s62Fact, s63Fact, s64Fact, s0Fact, s1Fact, s2Fact, s3Fact, s6Fact, s7Fact, s8Fact, s17Fact, s22Fact]
def s82Witnesses := unpackWitnesses s82StockWords [3590, 265733, 527875, 791041, 1058307, 1330182]
def s82Sample : (Nat × Nat) := (0x82c5009108243009088241809050240a090182400091281c46070701c08070101c02071e0f8783d1c0e8643a150e8343a1c0e462391a0d864361a0d46235128d46433188cc4633160b8542e070b8582d128b4542b118ac5029108a44a271189c4826110980c260e078341e07078381d0d06c3019088642816090580c160a05422150285424130884c06130703c180d02834140b0182c1009008240c070281c0607, 72)
def s82Links : (Nat → Nat → Option (Nat × Nat)) := dagLookupLinks 0x8f9047c823e411f208f9047c823e031f008f70c7b823dc11ee08f7047b823dc11ee08f7047b823dc11ee08f5147a823d031e618f20c79023c811e408f20479023c811e408f204780a3b851d828ea1475023a811d408e814738639c11cc18e414720239011c808e404720238c31c608e304718238c11c608e304718238c11c608e304718238c11c608e304718238c11c418e204710238811c408e204710238811c218e104708238031c008e0046f8637c11be08df046f8237c11be08df046f8237c11be08df046f8237831bc08de046e8637031b808dc046e0237011b808dc046e0237011b808dc046e0237011b808dc046e0237011b808dc046e0237011b808dc046e0237011b428da046d0236811b408da046d0236811b408da046d0236811b408da046d0236811b408da046d0236811b408da046d0236811b408da046d0236811b218d9046c0635c31aa28d40c690a34431a208d00c6802340119e18cf04678233c119e08cf04678233c119e08cf04678233c119e08cf04678233c119e08cf04678233c119e08cf04678233c119e08cf04678233c119e08cf04678233c119e08cf04678233c119e08cf04678233c119e08cf04678233c119e08cf04678233c119e08cf04678233c119e08cf04678233c119e08cf04678233c119e08cf04678233c119e08cf04678233c119e08cc1c6602330119428c90c630e310518428bd2c5c922d0b15a78a44c4da626c11360895344a822503122388f144782238311a188734430620c7102287d243d0e1e810f218780c3a8e1d410e818740439861cc10e608730439821cc10e608730439821cc10e608711438821c410e2086f1437821bc10de086f0437821b450da086d0436821b410da086a1c35021a810d4086a0435021a810d408652c318a18830be385f042f8217450ba085c0c2d0a16430b20859042c8216410b20859042c0615850aa1855042a8215410aa0855042a8215030a80854042a0215010a80854042a0215010a808530c290614810a4085014280214010a00850042802138509c084e042686134109a084c0c26021301098084c0426021301096184b042506128109218480c240211c308e08460c1f220f43078183b0c1d060e050700838041c020e010700838041c020d8506638320c18860bc505c182e0417020b43058182c0416020b01058082c0416020a85054082a0415020a8104e3827041382098304c08250c1282094104a0825041282094104a082314118207c903e081c1c0e02070103808191c0b0e044b018580c04060202c301038070c038201070023801040005ff46ff057f613f98dfc82fde37ee0bf685fb02fc697e113f005f7c2fbc17dd0bee05f6c2fb417da03ed01f604fac27d50be989f4c0fa417d203e885f440fa207d00be709f342f9a07cd03e681f340f9a07cb13e505f280f9407ca03e501f280f9407c90be481f240f9017c803e401f200f9007c803e385f144f8a07c503e281f140f8a07c503e281f140f8a07c503e281f140f8a07c503e281f140f8817c403e201f100f8807c403e201f0c2f8227bf13df05ef42f7817bb0bdd81eec0f7607ba0bdc85ee40f7207b713db05ed80f6c07b603db01ed04f6617b20bd901ec42f6207b103d881ec02f5e17af03d781eb82f5c07ae03d701eb80f5c07ae03d701eb80f5c07ae03d701eb80f5a17ac0bd601eb00f5617ab03d581eac0f5417a90bd481ea40f4a47a313d00de784f3a179d03ce81e740f3a079d03ce81e740f3a079d03cd0de5c6f2647901bc801e400f1e178e0bc701e380f1a178d03c681e340f1a078d03c681e340f18178b0bc581e2c0f16078533c281e102f08078403c201e100f06178303c089e040f0207800bc001df84efc077e03be85df40ef8177c03be01df00ef4277a03bd01de80ef0277803bb85dd82eea177503b989dc82ee2177103b881dc40ede276f03b781dbc0ede076f03b781dbc0ede076f03b689d9ccecc176413b185d8c0ec4176203b101d880ec4076203b101d880ec4076203b085d802ec0076003b001d7c2ebe075f03af05d742eba075d03ae81d740eba075d03ae81d740eba075d03ae81d740eba075d03ae81d740eba075d03ae81d740eba075d03ae81d740eba075c0bad85d6c0eb6075a0bad01d680eb407590bac81d640eb2075903ac81d640eb207580bac01d600eb0075803ac01d584eac075603ab01d580eac075413a985d482ea2174a3ba485d202e9007470ba305d142e84374203a101d080e84074203a101d042e80174003a001cf84e7c07392b9c81cdc4e6e0737039b81cdc0e6e0737039b81cdc0e6c17350b9a05cd00e661733039981ccc0e641732039901cc80e6217300b9801cbc2e5c172d0b9681cb40e54372a039409ca00e484722139101c880e44071e238f01c704e36171a0b8d01c604e300718038b09c580e2c0716038b01c580e2c0716038b01c580e2c0716038b01c580e2c0716038b01c580e2c0716038b01c580e2c0712238885c348e1437033b7f91be8ade0a6ee137685bac4dca66d9636a15b408d82f6b3735889abc4d50769e534d8da54cd20568e1343219e5acea46721b359d9a06cc276565b2a859502ca0464d1b2605914ec7c76392b1a158c08c60062d1b16818b02c4a761d43083582cabfec5fc1afd097e42bee25f512f8917bc4bd075df4aed91758aba445cb3ae1a16f4cb6895b022d42168cab32a59522c9896216b06557f22bc1d5ccaada656922ae355494a9a554a1aa409508ca748534329a014c08a5655205a8d9546c0a3035142285a5418aa082500227ba53b929c0e4df0a6aa9340a99654c91261992d9a96254ab325505289093864991a4b0d254291a84825a3c291d088de546d12349119c48cc1460322f0915528a2444f12241d0f188742436221a0909da84644220a0e9506c482e44141a09850406818440b0a021d00467fe23fc19f9a4fbc87cc93e601f284f8487b663d341e698f28679023c421e08ced9676a13b121d804e89c740239f09cf04e64a728539021c708e01c6fe137839ba10dd006e6136d31b588da066cc236319b180d8826c4036201b100d8426c2036009ae8cd7406b0535041a328d10467c633a219b8ccb926525328099384c88a642131d218b1cc44a618530c018220bf8c5f062eb697488b88e5acc2cf3960b8ae8e56a52b0295518a988544429d294d0ca5885282290214518a2045100282313bac9b544b9125a1128a49212471023611143884ea41a620350fc2c7b563c891e118ee9076c43ae41d418e908738837d01ac90cd4864142ff117170aaf0519e261611ab086b43bfc1af80c590594c299812160836835e0166408b402eb80c58006e0001 0x8cc03446600822980611940188ca31c45c32423000391912908c49304644a4231a4f118d2788c29304624a4230a4c11806388bc04045f01a22f813117867a8b204145d01422e010116cc488b662045b49a22d00751686908b2034458496a2ba4b11586788ac64c45632422a9921150c608aa64845562422a0cc115067c8a864845318e1e180951400328a40114091a6a288135090ca884695445032a2278101120c407463144473101d10c5110003e87c01b44e0089d88024e8401089ac3844c0189ee00a50fc02286e93d4071a6a25813512802489200e4487a2223a4b10d8c6284c6204061a09d00c5111808286a93d445324a2218f510cc628846254413102200d250fc66c80a04d43449ea1f192501069a87a04d43c01b21d80d50e806887202943800421b8c550d862886a0134340079d70024e7c01086695843361c21900c4f6c05286495842b194218a5610c129886292d43049621780ad0b804e75a00939e00421799610b92b085032842a014216b0e0e74628858c3842231ea069880e7062885af4442c61c212a4b10a528085603c42a499214a4b10a006484e3144001a6a131880e6c62884a92c39a18a20630e0e65258816c383ff4a09cc24b107c03a8480134230079d58024e5c010844c4c42131a2113d11085e8875400939600420f18a4e54c4083cc3842032420f8d21079e8883293c41831220d8c5105cc4882c63041d00820e004107406c83802841b4a020a98c1050c7882632441a01420d004106527883063041731e20cb0f106587083093441631ba0a9880f5806e82801f3a90049ca002105d87882c94841300ea0aa4f105189082663441061c1c98c5104987a81ec3839218a2093d11045258820f4440f61c1c88c51038c8081c62040c61c1c824b102d8707d494138f496206a501035870818f4438e4962063d1102d8707d094138d496205b0e0f9d28271892c3ff61c1ff24f4fa92587f833d3e918a1e0003cff4c908143493fc1a42048c50efc03281033d40718aa030c5101402680800f4037a4201bd1100987e802c3840061c1ffb0e0fed27a7d092c3ff61c1fd24f4f9d2587ec9483fe7a21fdb0e0fe0c407fcf443fa61c1faa4f8fb12647ee6203fd3241fe0d20fede887f4c383f449f1fc8c50fe1e887eec383f331f1fb2520fd52907e89483f67a21fab0e0fd12587e66203f11959f78c54fb862879202b3ed0099f93150fc4ca87e09483ef4aa1f71920fb4ca87d89483ec61c1f5a4f0fa98707d092c3ea61c1f3a4b0fa5e907d0c383e74961f330e0f952907ca9483e54961f20cacf90ca87c46483e31a49f11920f846507c2f443df00e1f01880f7c6787bc3143d71989ec18f0f5c6787ba3313dc1949e98134f6cc687b66583da01e1eb18c0f640787b06483d71a41ea98c0f58c907aa63c3d64a41eaa4f8f500787a663d3d37a41e924b0f452787a093c3ca0269e8a550f412907a2f453d07a21e78d0cf3467e79c3413c70269e79950f38c7879833c3cd4aa1e61930f1809a7963493ca19e9e30c94f2d89479264a3c83181e53120f24ca878e6303c61981e41920f1cc7c78c33e3c51941e2bd10f10c4077c0583c11a69e19924efc69a77804d3b901b1dc00a4ecc01078492c3c10081e04950efcc9077c0103bd92a1de1920eec668776c383ba6241dc8d20edc0b076c04c3b83241dba4f8ed927876a04d3b40209daa4f8ed12787666483b20241d5a550e9004875c93d3b13249d40124e9406c76001e3af00d1d71920eb52807580283ad4ac1d61960ead2a87546343a949e1d4a520ea58907509543a701a1d30070e9469074864839961c1c824b0e6187071e92c3a33241d118f0e5cc90746f443a24961cf98c4e6cc4074233d3a018a1c580f4e7528073894039f19e1cf18d0e78c9873af4439c61c1cd1880e6cc787349343997a21c724b0e65e88730c3839549e9c6a4b0e24c7a730c3838c4961cab0e0e5cc9072c3283957a21ca18c0e4cc8072464039431e1c898d0e51278726f4439261c1c89880e41e8871c92c3907a21c7b0e0e3525871063d38f61c1c624b0e39e8871ac3838c4961c398f4e2587071092c38b3241c500a0e25e8870e92c3887a21c3a4b0ca52925ae92c2843248c31880d18c405ac3142040078e9002461401068a92c2d53101c30c68d118705a892c23e31b900989c744c4230862038518f9a1a4b0b4cc403063143830091c13d10ce0c925a462023d19a8c10c50e164a0702f4434261c19ba524b4525847a6363843130cc188074062870604235631a0c00020d0525868092c2bb1a61b7b0f4cfd87065093d2d049614198f45fcc406a0c3933e61c17c24ccb3d25857464123b31b90898cc7fcc4e39c62117e3101c100dce0403e7006493783241671880dc06922fa31437f31e9bb98f0b34c402f83143809281bfb0e0d3d25866c64837e1a49be8cdcdf062a6f63142b802692d80dc7f80326f40133790078e680245ec0106f0f443774961b718c4d38c406ec33d3751959ba0c54dcc62856e04125a0159b9004cdc401e39800917a0041b84940d352586c694017918a1b7bd10da52846c49403353249661880d706522f031436f7a21a630e0db529a6c092c32531e97b98c4bacc4a5966202b61a68bb8c50db86783960091760041b6b0e0dacc6c6cc63425801b8e500245d40106d8f4436b32c1b500f495c06a6bc01d3697a21a59880da18726cec383663261b280dcd900666ba01d1c90048ba0020d8de886c4c383584999b0a4b0d28c4066833d3271999920cc4bd86325943142b5020919807c5cc0106c0c3825619b8e40c545c86286bec3835e3211ae9900d71e884ca93e3493101930cfcd6c64a59231428201f1ad3d20d54c7a6a633d35431e97a9894b20c4056834d35219e9190ca45c46286b4f4435961c1ac24d8d5926864633d32119897a0c64b1c62856404d35701b8b80020d592786a203d3557a29aa3d10c88c7c64233e3537a29a93d10d4527e2de6203507a21992524b1925846263516e3101a40c98d1c6346a0f4434c61f179a4c4b1525856264d2103188b69880d3cc7a69c63c2c43101a68cf45b0628698c3834b49b1a524d0d246522d63142c33100fd8c6c71862a2d43143487a20e28c545a462868ef443447a219024fcb0925850263f1fa3138e218845a0c4067ec383314a498fa4f4b0525850063d1673101a300d8d1403c688f4433e61c19824f4b0125856064125531b8fc989c70cc422cc62033b19399c8c6cd0c06e68401f34131e98f18c4afcc4068033d16518a19fb0e4cf987063a9332be4961579904a48c6e4fe6331f83138e11884590c4067a33733a18f99ea4b0cf067a2c63142bd4960b11880584628676f4416031019d30e0704628672f442bc4961571934700c4024031515d18a19ab124cc58704fc34922f19b9978c746fc62a2b831433261c99830e08b866e41e33332e18e8df0c5456c62867003733700999b1920cb402237a00915a00419ac940cd12806663281bc0048ac8020cca4a04fa34b1bb18a8ac0c50cc5e8a660f442911a193e0cfccb063a37431515718a197bd14cb9e8865a94332c49619598fcca8c4045802a1b9004194c940c818706166202791a48f70c645586286532503287a218fb0e0c6cc846286362a61a697f8c747b46322aa31431e49618b8cacc3462a6143143287a2192b0f4c758705e49322eb3191849880a9469a2a83143274a018d0d08c4c66864c0292fe008992bd10c912805e263031c1a198b0cd4c206284a40433050098dc002454c010646f4832231e1781890c846786326422fd18e9904940c7de8863cc4131d61c18c18d8c1cc4054834d27819e97e0c747b06322a431431c4a49779898c5465462432630c18a18dbd10c68c7e63262131831018bbd34c592905dc6243151a11888c90a880b26040113147a218998f8a8409a36e0091510041891908c44c6862034030100e9878044c3802061af4d30c3211500d64c0063a61725030a620984b0e0c2127a60e92c2ed31314f8d349dc67a4a233720d1938db0c5454062860c00f30562498224f4c0d2585d863230219b1808cc8c0062853c05927602417d8030bfde885fc93f2fd49697e24b09e807c5f631c2fa02017c80d0b90c8029e3142f87a217ab108ba4c845c66402da18e8a70c50be1e885eec3e2f361c17924f8bacc7c5bc62029d1a68a68c50bdd8705ec9342f131e12400dc6d40122980082f57a217a30f8bc0c7c5ba3142f361c17398d8b7cc685b231d14b18a17930e0bc52785e09362ef31b97718a4bb4c404ea03d24701b976007c6d00122940082eb61c12280dcba8020366009149004174bd10ba187c5ce6202e6624972b0e0b6c0222900082e47a2171b0e0b8927a5c29332e049616f9880a6c08243801f14700416f30e0b7526c4883371b218a8a30c50b712585b63402da7a216ca4b0b60c7c53404c2d77a296a3d10b3928658492c28932193998fc86cc5636262114531016bc940b4187059893d2c149614c99349c8c7a2886202d601516a8078b51e8859ec382c849b96324b4b0125853064124331b90d18ac828c4e36062114331016980dcb480565a201f2bf31016830e4b3d87059a9372cb499962a4b4af925852e64128831b90c98ac508c4059d2502cd4961621880a5869a2823142cc7a2165b0e0b28c6859231d14018a1643d10b1d87c58cf442c561c1622508858c5227e6202c301f1613d10b05872580c382bf49b95f24b0a54c8250e63727131992098ac6bcc4227c6202bd01995e006cab4c9254c63d2993101380cf47dc636574c382b449b95824b0ab0c7a5306201f618d95d80f0ae987056c9332b1496957a4b0aacc7a54a63329d31394b9880ae5e905543492b819e95b8cf0a586283ea00f2b661c15a98d08fc06e568f442b362415930f8ac5870560c382af49615498f4a90c6652a62026f1998fa0c6cab801e55af452ac7a2155b0e0aa928655292c2a331f14e1898aa067e54e31428602190a00aca99e8854ac382a44961519920a8865654232a2a018a94f8c5084c05653c01329d61c14e1920a6c66853401029961c94c30e0a5d25852c6372953101481924a24c4052893d29249614798f4a20c40528c381ae004149b120a4925852264928e31e94398809b866235a3142914961469920a424a051ec3828e4961469920a3065651631528a18a14281346b001051325028849614398806ac62850c34928519e9424940a058704f29492734960d518807b864c4c0314284928141bd10a018704fc94927249613819346a4c404da34d26b1a11330cd87b464c39e3142837a213fb0e0a086504d404226401a13280a09f52aa4d23422819281403d109fd8704f894927849e938a4b09bcc9a4dc6411a83101360d349a066c3d832625f18a13f49409f58724f8c3827b00e13d0c709e64a04f0c3827549913b98809d863c4ea94827400e139c9409c9e884e292c2621951383d109bd2584c202a26e496136bd109b12584ce02a26b7a213518fc9a4c424d062026702c1333d1099527c4c863e2631929310c5098409a34e0082609280e7bd1097d2584bcf4825031e92aa4b093cc7a48662025e7a212eb0e0964c7a4a862025319e9250cc492463648431424002692e312096c6924b434824e19892cbd20960cb24ae6352563101290d2493467a49032524518c91f8164930c7a4aaf4425461f12598c4904c404a6f482524a4923989892867848a32625118a1283d1493de8849c94324d49f92624b492d25848c62624a19f124bd2892129448e64a24631e1228d28910628486f4424261f120988090187c47e63f23e92811d31288a0c62436620239624117995489cc6247d25023b7a211a30e08c928446292c22e32491318c4868c404123251a618a11e80d48f1290476f4423861f11298c4864c4045433123a92811cbd108e187046e94d23649b91aa4b08c0c4045a34922b19e90f8c9486062842a04d1f30078d280208d1e8842e6202333201193d108c5e8846093e22431290b188069062845f25122e928116b12888cc6045801022b62411118c087c66042605922a6251148c508a24a044ef452267a2112b0e089125844664822231f1108d0c88067e43e33e21e18a90e8c5084809a34600821c1a010dc940869e88432c3821849f10ba4b0858c4034431421549f10a0d2484c67e4243251a1310108bd1083d29241492c20931a8d0188081c684422f4421061c10830e067cc4040a33620f9281070070834c4041801e20b00e1053d10825e884100342077a210330f8814c404032501fa61c0cf18807b86943b43141f732c8f90d647b46903d43421d918a10200d880c0244040102019280ffbd107e58703ec64d19d3100f88d347a46843bc3361d818a10000447fde883f0c381fe3240fa8d647c00b23ce0361e10148eb80207980843fa0291fc0140eb00207946843aa3141fb0250fd49407e5e883f0c381f43268ce18807bc69a3d833e1e419b0ea0c507dde8a3ecf441f54a18fa24b07700543b602a1f36250f93d147c5e883e09431ef4960f000a877c0543dd2501ed7a20f624b07ac0503d4f451e97a20f430f879cc863cc63f1e53108f2188078d8943c4c381e14a70f0016077c09c3bcf441dd49f0ee013476c0863360081da9280ecbd14761e883ae9431d649f8eaa4b47512583a603e1d19280e230e06c525835464a1a13190cf18986fd2aa3526481981a40ca0d0863064c3a40361d19280e73d1070d87037c9491b04960d318d8680c6433a6261931a10c70cd862c64c3a001d1cf0088e73d1070987039693d1bd32a8e69924730c9033405519201b0c5006872d89a3949591c94a08e424b06f0caa3706491b53188d998946640aa3220421c70150c480686ed2aa34863419f3180c80d0862064c38c04a1c50130e2494070de88384c381ba4a48d7a4b06b4c8435063e19c3130cb8cf863c66c30e3261c100e8e0006448001237f2511be9280deb13c6f1896376c391ba61c0dc8c706e18923689321b731b0d998c86d8c4036ac4a1b44a50d999286c8c4032c04a1b19280d83d106bd2583566421a23150ca8cf86b8c7a35a6201ac19e8d58c506aa4a0352f441a84960d38ca8699e8834a93e1a43100d18c946886283432501a07a20cfa4b067a4a033af4419c4960cd8ca866989e332c4b1987a20cba4b0658c4e32a6201947a28c9bd10648c8632263f1903108c79880639e8831a93e18c7a28c5bd1062928631293f1884968c3a4b0619e8a308f4417d4a18bca4fc5bd25a2d092c15631f8a7989c514c4026834312b1958c349405fd8702f093d1674960ae1924554c7a28862013d1a48988cf4614054308f4417e61c0b8a4dc5b925a2cc92c15b31e8a7189c50cc4027833d12d19b8950cac49c64e24831b12218a8c180dc60805630201318031e8b298805fd8722fcc3817c49b8bba4cc5b525a2c892c1543198a6989c508c402fb25017c4960bb18c45b0c402b434917b19e8bd0cf05046282760491799280bc3d105dd8702ec94116b4960ba99345d0c6a2e66341723100ac8d2454c67a29832514918c8a00c504e80922420091717a20b830f85be4a02dcf4416d61c0b625085ad27c2b064914b31289f98804e46922503291261928900c545a807c2d201a1687a20b3b0e45998702ca9371644960ab98f4548c6627c62013819e8990cdc4c066625832b12318d88f8c5458c06e2c40331610158b0006c57c0262bc00f15d0048ae3d1456de882b494315949f8ac24b455d2582ad2501557a20aa30e054d27a2a492c14a3130a88ca852464c2a03141370248a7c940539e8829ac3814c49f0a5a4b0528c7c29233e14819a8a38cd051862826c0491457a20a230e450d87028492c14131b8a018cc4fcc4227c62013519e8978ccc49463627af4513c7a209da50c4e927e27292d13849609b98fc4d8c4e26a62013492809998f44c8c40262f4413049609798804b805425af4412c310095c9404a9e8825293e128310093bd1049925824a6201247a2091a4b0489e8824293f12049688fa4b0479e8a234f441114a188624fc3e525a1de92c0dc31f864989c2e4c4014434309919f83d0cac19c64e0ae31b04418a8168c5047a4a0226c3810b49e88024dc3b92581c66490db31e85c18802bc69a13033d08719b83c8cac15863608631502c18a08e80d847005423601211a7a208930e03fd26e1f092d0ed49607118f4320c4e16e6200ae1a08430cdc1e06560cc32705518d8210c540ac62823203711801588b804c458c7a1fa6290ec31008a8cf436866216c3140ad02688a00f41dc03e05400811361c88930e044126e2149330f7496875a4b0364c6618e6270b53100560d0428466e12e3330761958328c9c15063608231502918a088c9404412582126310f63100708d2443c67a21c33c0b418a055813443407a10802b05300782000240a001021925010b7a208530e04252821f89370f5496084193441cc6e20c63610531a88218d040cc401c03490d819f86b8cf431864a1823190b318a055013425807e106037072015881007c40403a0b401905200781f802409c010200f450ff7a207f30f83f52841f863f0d619f87d8cc43146361883190b218a054813427c0861f403107100e81300203e64a01f0f440f761c07b25083d527c1be6490d531f86198942c4c4015034d09519f8408cdc1c06520c832505118d81f0c540946281e803e0f301b07900683c40241e000e0ef7a207730e43b58701d89370eb49606f18f4350c661606200a71a084f0cdc25066610032b05018d81e8c540906281d40370e901987400ac39c0361cc0130e5007872002438de8a1c4f440e14a187024fc37d25a1bc92c09d02184980fc1bc0560c60270dd00881e002408c0101b92500db7a206d31043658701b093f0d749e86b24dc35525a1a892c0c23130698cdc34866c1a232b0d01950678c9c30464c19c3150cd18a052813424807e12203d07f01b83700ac18804e1980130cb008865003c12801a076009022004064c940321e8818ec380c649f062a4dc31126c18692c0c231f0608cf830066e17e3360be19a85e8cd02f062814804d09001f83e80dc1ac0560c20250bb00985d004411801a07400902100405cbd102e187216ec380b649b85aa4b02d0c6e1666330b231585898842c0c4014634109b19b8478ccc1f06560d431f06018d81c8c5408062815ec390ae61c056a4dc2b12581566370aa31985498ac2a0c4214e6200a619e8528ccc29063614631409a01b84700cc1ec0560d201f05f00d827803c28a4a014292c0a031e84f98ac278c4013a34909c19e84d8c5026809a11a03104e00781c00202664a0130f4409761c04b24fc25525a12892c09332484918fc244c7a12062708f3100470d342346820d032b03718a046013422c06c11402b08901502d00981280341100080877a28433d1021587c10864308331f84118c4204c4210062007f19f83f0cc41f46360f831407b02683d49401e5e8a0f0f4407762183b30e01d527e0e893e07349603918fc1c4c6c0e062006f1a48370cfc1b464e0d832506b18d8350c501a409a0d003f05e00d82e806817003209a00f036004033c940199e880cac380644960319924188c7e0c262506031002f8d341786560ba32a05c19481a8c5016c09a0b403e05901b02300681600100af2500567a282abd101518700a694305249f828a4b414125809e34d04e1a18268cac0d062809804d04b02182500f812406c09002b04701502300981140100892500437a28213d1010587008094303f49f81f24b40f525807864903b31f81d189c0e4c4007034203719f01b0ca80d464c06831a03302481900f80c406c06002a02f01301700680b5e88058c3902b61c01524dc0a525805063702731981318ac094c4204862002319e8110ccc08463604031401f01e80f00dc07406603802b01b00f80d006c06401e0300090177a200b30e405587002893701349600918dc044c6602062b00f310807188003467a01833300b18d8050c5002408201003700701980300ac01403e00801b003007801002400401000003f 17 5 13 11 1 6
def s82Data : (Nat → Nat × Nat) := fun i => decodeNode 11 24 0x845f18e4514a444549e4444a444349844318e43f02643c19ec3b01443502042449a4161a440601a405496bec4963ec3243cd6243ca3243c718e3c4008b7f026b7c32a37a02037a008b7761c376018b76026b750093750073757a2374496374020b74324b7331eb73318b73312b733103731a4b7319b373324b72026b7201b37201ab7201a372014b7200437218ab6f18a36f009b6f007b6f61c36c4ac36b496b6749636732c3664ac3657a236261c36201e35f49935e49635e01935e18a35c31034f49634b009b37007b377a23357a233432432e1a432e7a232d01b30f01430f4a03090082fa61c2f249a2f261e2f14a42f049e2ee6242ed31a2ed7a22e34962e27a22e161c2e13102dc61c2cb7a22c161c2bf1a4ab918a2b919eab818aab818a2b8009ab8007ab87a22b461fab461c2b461c2b361c2b07a22ac3242ab1a42ab7a22aa61c2aa18a2a97a22a861c2a87a22a461c2a44962a43102a462a2a332a2a34a42a24aa2a13242a032a29f61c29d49e29c61c2987a429761c29649629661c29449628e32a28d1a4a873242867a227c31027519e27518a264198a5b194a5b32c25801e25701e25232424f1a424f4a424849f24701e2457a424049623d7a2a247a222432a22231e2224aa22132622162521562421432a21432421331f21319f2137a220f31020c3249ff4961fd0081f892a1f63241f60081f392a1f13241f161c1ec6241e81a41e83241e249f1e149e1e049f1dd49e1dc3241d80241d83249cd00f1cd00d1cd3241cc4ac1ca32c1c84aa1be31a1bd6241b54aa19b01a19a00e1971a419332418b7a217b49617b19e97b18a17b19e1773261757a217461c17431e16d49a16c7a216761c16532415b19415a7a215849e14b7a214861c1483101487a214461c1437a213f61c13f49613f32413c01413b7a21397a213649613618d11c92811831311802111801b91300f91392811061c1101a491019b91018a91018a1100099100079107a210f49610f19e90f19590f18a90f18a10f00990f00790f92810e7a210b19e10a61c1097a210832c10801e9087a210761c90661c10632610601b9060199067a210561c10549610561c10461c1033211033201037a21021929027a20ff61c0ff49b0ff01b8ff49e0fe7a28fc7a20fc7a28fb7a20fb49f8fb7a20f831e8f731e0f719e8f761c0f649b0f649a0f61948f67a20f37a20f101b0ef00f0ef7a20ee01b8ee00f8ee31e8ed19e8ed61c8ec61c0ec4960eb19e8eb7a20e861c0e77a20e601b8e30098e33240e29280e14a00e11940e19280e07a28df7a20df7a28de7a20de4a18de4960de31f8de3100de9280dc7a20da4a00d90148d97a20d84a00d87a40d731e0d719e0d79280d57a20d56208d561c0d54a48d47a20d331f8d33108d33100d37a68d24a40d21a10d27a20d131f0d13210d031a0d01a00d00088d00080d07a68cf3210cf9280ce6208ce61c0ce49e8ce4960ce0078ce6248cd49e8cd4960cd19b0cd1990cd18a0cd7a20cc49f8cc4968cc4960cc18e0cb0200cb01a0cb7a20c861c0c749a0c77a20c561f0c561c0c461c0c349e0c349b0c331b8c33148c33100c300f8c361c0c20080c27a20c061f0c03100c06248bf61c0bf7a20be61c0be49e8be4998be4960be3100be61c0bd49b0bd4960bc1a00bc7a20bb4960bb31f0bb9280b90150b900f0b97a20b801b8b80158b800f8b861c8b661c0b69280b54960b57a20b461c0b431a0b418e8b47a20b361f0b37a20b261c0b24a10b201f0b27a20b161c8b161c0b149b8b14960b10198b100d8b101e0ae61c0ad7a40ac19e8ac19e0ac61c0ab31a0ab7a20aa6240aa61f0aa61c0a961c0a84960a80078a87a28a77a20a761c0a74a18a74960a719f8a718a0a77a20a661c0a64960a63240a61958a61950a618a8a618a0a60098a661c0a53240a519a0a50080a561c8a461c0a44960a431b8a43100a461c0a16240a049609f49609e92809d61c09d49609d32409d19589d18a89d18a09d92809c49609c31009c1a489b19e89b9280997a20981940979280957a209561c09592809461c89461c09400e09418e09392809261c09231009218f0924a409100e0919280907a20904960907a208f49608f49608e7a208d49608d7a208c31f88c31088c31008c02c08b7a208a49f08a31f08a19288a18a08a02688a9280894960897a208661c0866240851a48851a40857a408432c88431a8843100847a208161f0817a40804a488018a0807a287f7a207f4a187f49f87f49687f49607f19f07f7a507e4a507e32507e31e07e1a507e18a07e7a207d61f07d31007d61f07c31f87c92807901a8794a40787a20779280757a207561c0754a687549b8754960757a20743200737a20727a207149f07192887092807062507000807062406f62506e18a06e92806d7a286d7a206d61c06d49606d32406d31f06d1a186d19f86d19f06d18a86d18a06d1a006c92806b7a206b61c06b49f06b49606b31006b49f06a1a486a19f86a19286a7a206661c06592806400e06431006300f06300e0637a20617a205d01a05b7a205a61f05a31005a01b0570090570080579280560088567a20553240540148530140530250529280517a205161c0517a28507a20504a185049605062504e7a284d7a204d4a184d49604d92804b7a204b49604b01404b7a284a7a204a61f04a32184a31f84a31084a31004a62504961c0494a704902c0490270497a204849f0480268480218489280467a28467a20464a184649f84649684649604601f04601b04492804300e8430088437a20423248413240416268404ac8404a084049604001504002503f01303f92803e7a203e61c03e00e83e00c83e92883d92803d62783d62583d61c83d61c03d18e03d62483c31b03c31003c62503b4a503b32503b31003b92803a7a203a49603a31e83931003919e83918a0399280387a20384960381950387a203749f03731003719283718a0379280367a20364960369280357a20354960351950356278346258347a20334960333138333100337a28327a203232183231f8323108323100327a203149f0317a282f7a202f4a182f49f82f49682f49602f92802d01502d7a202c01b82c01582c00982c31e82b61c82a61c02a92802949602919e82919e0299280287a202861c0284a082832682831a82831a0283100287a202761f0279280267a202661c0264a102649f02601f02600d0267a202561c82561c02549b82549602501b82501982501582500d8250098250078250048257a28247a20244a182449f8244968244960249280237a202361c02349e82349602319502318a0239280227a202261c02249f02249602231f02219f02219a82219a02218a0227a202161c82161c02149602131b8213198213108213100217a28207a20204a182049f82049682049602031f82031382031002092801f31e81f31001f7a201e49601e31001e01501e7a201d31001d92801c7a201c49f01c31001c7a201b49601b31001b7a201a49601a7a201949f81949681949601992801701b0170150170090177a201601b81601581600981631e81519e81501e81561c81461c01492801349601319e81319e01301e8139280127a201261c0124a081232681231b81231b01231a81231a01231001200f81200e8127a28117a201161f0114a101131f8111988110188119280107a201061c0104a101049f01001f01001b01000d0100090100070107a200f61c80f61c00f49b80f49600f01b80f01980f01580f00d80f00980f00780f00480f7a280e7a200e4a180e49f80e49680e49600e00880e92800d7a200d62080d61c00d49f80d49e80d49b80d49680d49600d19b80d19b00d19580d19500d19380d18a80d18a00d00980d00880d00780d92800c7a200c61c00c49f00c49b80c49b00c49600c31f00c19f00c19b80c19b00c19a80c19a00c18a00c00980c00880c7a200b61c80b61c00b49b80b49600b31b80b31980b31580b31080b31000b61c80a61c00a49b80a49600a31b80a31980a31580a31080a31000a19e80a19980a18d80a18a00a92800949600931e8093158093100091a480919e80918a0090268099280087a200861c00849f80849680849600832480831f80831e8083138083100081a68081a080802680801b0080158080150080040087a28077a200761f00732180731f80731880731080731000719f80719880718d80718a0070268079280067a28067a200662180661c00649f80649f00649600631f80631b0063100061a480619f80619380619280618d80618a00602680601f8069280057a200561c00549600532480531f8053128053100051a680519580519500519480502680501f00501b0050040059280047a28047a200461c0044a180449f8044968044960041a68041a180419580402680402180401f00401b0040158040150040130040040049280037a28037a200361c0034a180349f80349680349600332480331f8033138033100031a100319f00319500319300318d00302480301f00301b00301500301300300d0037a200261c80261c00249b80249600231b80231980231580231080231000219e80219980218d80218a00201e80201b80201980201580200f80200d8020078020048027a200161c80161c00149b80149600131b80131980131580131080131000119e80119980118d80118a00102080101b80101980101580100f80100d80100780100480100400101f800 i
def s82Tags := dagTraceTags s82Mask 72 (dagTagBases s82StockWords 0xfffffffc0000000000ffff0003fffc00ffc0ff00ff83f803f8003fc0f8f87fc7e387803fbcc7e67fa71e67ffff433f1fe078ffff 0x6030fbffdff80000001800f7f600037ed8005608ee00f503f00350052cc0a8b856c5a386029a1c45662da31665a9b1011b0ae0086cab 72) 10 s82Data
def s82States := dagTrace s82Mask s82StockWords 10 s82Data
def s82Check := dagCheckNode s82Mask s82Goal none (dagKnownCloses s82Goal s82Cuts) 1127 s82States emptyMoves s82Links s82Sample s82Tags
def s82RootAt (token : Nat) : Bool := let s := rootState s82StockWords 10 token; !dagAllowedRoot s82Witnesses s.2.1 || dagLocal s82Mask s82Goal none (dagKnownCloses s82Goal s82Cuts) s || dagRef 1127 s82States emptyMoves s82Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82RootBlock0 : treeBlock 0 64 s82RootAt = true := by decide +kernel
theorem s82Roots : dagCheckRoots s82Mask s82Goal none (dagKnownCloses s82Goal s82Cuts) s82Witnesses (dagRef 1127 s82States emptyMoves s82Links 0) s82StockWords 10 = true := s82RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82B0 : treeBlock 0 64 s82Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82B64 : treeBlock 64 64 s82Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82B128 : treeBlock 128 64 s82Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82B192 : treeBlock 192 64 s82Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82B256 : treeBlock 256 64 s82Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82B320 : treeBlock 320 64 s82Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82B384 : treeBlock 384 64 s82Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82B448 : treeBlock 448 64 s82Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82B512 : treeBlock 512 64 s82Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82B576 : treeBlock 576 64 s82Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82B640 : treeBlock 640 64 s82Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82B704 : treeBlock 704 64 s82Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82B768 : treeBlock 768 64 s82Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82B832 : treeBlock 832 64 s82Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82B896 : treeBlock 896 64 s82Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82B960 : treeBlock 960 64 s82Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82B1024 : treeBlock 1024 64 s82Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82B1088 : treeBlock 1088 39 s82Check = true := by decide +kernel
theorem s82Blocks : treeBlock 0 1127 s82Check = true := (@treeBlock_merge 0 576 551 s82Check (@treeBlock_merge 0 256 320 s82Check (@treeBlock_merge 0 128 128 s82Check (@treeBlock_merge 0 64 64 s82Check s82B0 s82B64) (@treeBlock_merge 128 64 64 s82Check s82B128 s82B192)) (@treeBlock_merge 256 128 192 s82Check (@treeBlock_merge 256 64 64 s82Check s82B256 s82B320) (@treeBlock_merge 384 64 128 s82Check s82B384 (@treeBlock_merge 448 64 64 s82Check s82B448 s82B512)))) (@treeBlock_merge 576 256 295 s82Check (@treeBlock_merge 576 128 128 s82Check (@treeBlock_merge 576 64 64 s82Check s82B576 s82B640) (@treeBlock_merge 704 64 64 s82Check s82B704 s82B768)) (@treeBlock_merge 832 128 167 s82Check (@treeBlock_merge 832 64 64 s82Check s82B832 s82B896) (@treeBlock_merge 960 64 103 s82Check s82B960 (@treeBlock_merge 1024 64 39 s82Check s82B1024 s82B1088)))))
theorem s82Known : Known s82Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s22Stock) s17Stock) s8Stock) s7Stock) s6Stock) s3Stock) s2Stock) s1Stock) s0Stock) s64Stock) s63Stock) s62Stock) s57Stock) s56Stock) s54Stock) s49Stock) s48Stock) s46Stock) s45Stock) s44Stock) s38Stock) s35Stock) s34Stock) s29Stock) s24Stock) s23Stock) s21Stock) s20Stock) s19Stock) s16Stock) s15Stock) s14Stock) s13Stock) s12Stock) s10Stock) s9Stock) s70Stock) s68Stock) s67Stock) s65Stock) s47Stock) s32Stock) s78Stock) s77Stock) s76Stock) s74Stock) s71Stock) s26Stock) s81Stock) s80Stock) s79Stock) s75Stock) s73Stock) s72Stock) s69Stock) s66Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82Stock : Lower s82Mask s82StockWords s82Goal 11 := by
  apply lowerDag _ _ _ _ (emptyAutos s82Mask s82Goal) _ _ _ s82Known _ s82Roots s82Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s82StockWords; decide +kernel
  · decide +kernel
  · simp only [s82Cuts, List.mem_cons, List.not_mem_nil, or_false]; intro b h; rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215267689919457920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t := by
  intro t h
  let raw : List (BitVec 64) := [0xaaaaaaaaaaaaaaaa, 0xcccccccccccccccc, 0xf0f0f0f0f0f0f0f0, 0xff00ff00ff00ff00, 0xffff0000ffff0000, 0xffffffff00000000]
  let goal : BitVec 64 := 0xeee8eac0eae8aa80
  have root : Lower (fullMask 64) (raw.map BitVec.toNat) goal.toNat 11 := hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s82Stock
  exact hcsLower (n := 6) raw goal 11 _ (by decide +kernel) (by decide +kernel) root t h
open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.or, [2, 3]⟩, ⟨.and, [2, 4]⟩, ⟨.or, [5, 7]⟩, ⟨.and, [6, 8]⟩, ⟨.or, [0, 9]⟩, ⟨.or, [2, 4]⟩, ⟨.and, [1, 11]⟩, ⟨.or, [3, 7]⟩, ⟨.and, [0, 13]⟩, ⟨.or, [12, 14]⟩, ⟨.and, [10, 15]⟩], 16⟩
end PEqualNP.Outside.V_meta_78049__k11_aux

open PEqualNP.Outside.V_meta_78049__k11_aux in
theorem PEqualNP.Outside.V_meta_78049__k11 : (PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215267689919457920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 11 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 6 (fun x : Fin 6 → Bool => (17215267689919457920 : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 11 ≤ t) := by
  exact ⟨⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩, lower⟩
