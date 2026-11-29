import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60753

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

theorem twolitLower {n rows budget : Nat} (pair : Fin rows → Fin n × Fin n)
    (raw : List (BitVec rows)) (goal : BitVec rows) (mask : Nat)
    (hraw : ∀ r, raw.map (fun w => w.getLsbD r.val) =
      List.ofFn (fun k : Fin n => decide (k = (pair r).1 ∨ k = (pair r).2)))
    (hgoal : ∀ r, goal.getLsbD r.val =
      mask.testBit (n * min (pair r).1.val (pair r).2.val + max (pair r).1.val (pair r).2.val))
    (claim : Lower (fullMask rows) (raw.map BitVec.toNat) goal.toNat (budget + 1))
    (C : PEqualNP.CircuitLowerBounds.Circuit)
    (fan : PEqualNP.MetaComplexity.FanInTwo C) (size : C.size ≤ budget)
    (eval : ∀ i j : Fin n, C.eval (List.ofFn (fun k : Fin n => decide (k = i ∨ k = j))) =
      mask.testBit (n * min i.val j.val + max i.val j.val)) : False := by
  obtain ⟨vs, len, built, sub⟩ := hcsBuilds raw C.gates fan
  let bank := C.gates.foldl hcsStep raw
  have same : bank.getD C.output 0 = goal := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    let r : Fin rows := ⟨i, hi⟩
    have he := eval (pair r).1 (pair r).2
    change (C.gates.foldl (fun w g => w ++ [g.op.eval (g.inputs.map fun k => w.getD k false)])
      (List.ofFn (fun k : Fin n => decide (k = (pair r).1 ∨ k = (pair r).2)))).getD C.output false =
      _ at he
    rw [← hraw r, ← hcsFoldBits raw r C.gates fan] at he
    rw [hgoal r, ← he, ← hcsGetDBit]
  have hit : AvailableWord (fullMask rows) (vs ++ raw.map BitVec.toNat) goal.toNat := by
    rw [← same, List.getD_eq_getElem?_getD]
    cases h : bank[C.output]? with
    | none => exact Or.inl rfl
    | some v => exact Or.inr (Or.inr (sub v (List.mem_of_getElem? h)))
  have h := claim vs built hit
  have hs : C.gates.length ≤ budget := size
  omega

def moveStages : Array (List (Nat × Nat) × List (Nat × Nat)) := #[]
def sBase : List Nat := [0x3f, 0x7c2, 0x7884, 0x39108, 0xd2210, 0x1a4420]
def sGoal : Nat := 0x4cf7b
def s0Mask : Nat := 0x5b800
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [2, 3, 4]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0StockWords, 5, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 15, 18, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 13, 16, 12, 12, 12, 12, 12, 12, 12, 12, 12], rfl⟩
def s0Sample : (Nat × Nat) := (0x80481a120803c180f0682c180b, 6)
def s0Witnesses := unpackWitnesses s0StockWords [271376, 531984, 9229]
def s0Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xe1 0x78813142020007 5 2 11 2 1 2
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 3 14 0xc4058a10104038 i
def s0Tags := dagTraceTags s0Mask 6 (dagTagBases s0StockWords 0x30303 0x3ab57 6) 4 s0Data
def s0States := dagTrace s0Mask s0StockWords 4 s0Data
def s0MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s0Moves := dagMoves s0MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Autos : DagMovesOK s0Mask s0Goal 21 s0Moves := dagMovesOfCheck (by decide +kernel)
def s0Check := dagCheckNode s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) 4 s0States s0Moves s0Links s0Sample s0Tags
def s0RootAt (token : Nat) : Bool :=
  let s := rootState s0StockWords 4 token
  !dagAllowedRoot s0Witnesses s.2.1 || dagLocal s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s ||
  dagRef 4 s0States s0Moves s0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RootBlock0 : treeBlock 0 8 s0RootAt = true := by decide +kernel
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 4 s0States s0Moves s0Links 0) s0StockWords 4 = true := s0RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block0 : treeBlock 0 4 s0Check = true := by decide +kernel
theorem s0Blocks : treeBlock 0 4 s0Check = true := s0Block0
theorem s0Known : Known s0Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Stock : Lower s0Mask s0StockWords s0Goal 5 := by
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
def s1Mask : Nat := 0x104825
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [0, 2, 5]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 4, s1Goal)
def s1Cuts : List (Nat × List Nat × Nat × Nat) := []
def s1Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 20, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], rfl⟩
def s1Sample : (Nat × Nat) := (0x280e010382805010140400, 5)
def s1Witnesses := unpackWitnesses s1StockWords [269332, 5634]
def s1Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x142 0x58a102180e003 5 2 10 2 1 2
def s1Data : (Nat → Nat × Nat) := fun i => decodeNode 3 13 0x1c6284082018 i
def s1Tags := dagTraceTags s1Mask 5 (dagTagBases s1StockWords 0x7b07 0x516b 5) 3 s1Data
def s1States := dagTrace s1Mask s1StockWords 3 s1Data
def s1MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s1Moves := dagMoves s1MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Autos : DagMovesOK s1Mask s1Goal 21 s1Moves := dagMovesOfCheck (by decide +kernel)
def s1Check := dagCheckNode s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) 4 s1States s1Moves s1Links s1Sample s1Tags
def s1RootAt (token : Nat) : Bool :=
  let s := rootState s1StockWords 3 token
  !dagAllowedRoot s1Witnesses s.2.1 || dagLocal s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) s ||
  dagRef 4 s1States s1Moves s1Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1RootBlock0 : treeBlock 0 8 s1RootAt = true := by decide +kernel
theorem s1Roots : dagCheckRoots s1Mask s1Goal s1Chart (dagKnownCloses s1Goal s1Cuts) s1Witnesses (dagRef 4 s1States s1Moves s1Links 0) s1StockWords 3 = true := s1RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Block0 : treeBlock 0 4 s1Check = true := by decide +kernel
theorem s1Blocks : treeBlock 0 4 s1Check = true := s1Block0
theorem s1Known : Known s1Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 4 := by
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
def s2Mask : Nat := 0x104cc0
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [1, 2, 5]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 4, s2Goal)
def s2Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307b9ac5a50520d4209c06 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 4 := by
  apply lowerRelabelMasked s2Rows s1Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s3Mask : Nat := 0x12d800
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [2, 3, 5]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 5, s3Goal)
def s3Cuts : List (Nat × List Nat × Nat × Nat) := []
def s3Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 15, 11, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 17, 12, 12, 12, 12, 12, 12, 12, 12, 12, 12], rfl⟩
def s3Sample : (Nat × Nat) := (0xa03c220f0603c280e06038180b, 6)
def s3Witnesses := unpackWitnesses s3StockWords [267788, 7692, 531985]
def s3Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xb20288092020800000781 0x5b18481838102b1c5620431e33192314181d100d08080007 7 3 11 4 1 3
def s3Data : (Nat → Nat × Nat) := fun i => decodeNode 4 15 0x631788040c4b1e1020ec6458e2b14103a203440408070 i
def s3Tags := dagTraceTags s3Mask 6 (dagTagBases s3StockWords 0x6e07 0x346cb 6) 4 s3Data
def s3States := dagTrace s3Mask s3StockWords 4 s3Data
def s3MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s3Moves := dagMoves s3MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Autos : DagMovesOK s3Mask s3Goal 21 s3Moves := dagMovesOfCheck (by decide +kernel)
def s3Check := dagCheckNode s3Mask s3Goal s3Chart (dagKnownCloses s3Goal s3Cuts) 12 s3States s3Moves s3Links s3Sample s3Tags
def s3RootAt (token : Nat) : Bool :=
  let s := rootState s3StockWords 4 token
  !dagAllowedRoot s3Witnesses s.2.1 || dagLocal s3Mask s3Goal s3Chart (dagKnownCloses s3Goal s3Cuts) s ||
  dagRef 12 s3States s3Moves s3Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3RootBlock0 : treeBlock 0 8 s3RootAt = true := by decide +kernel
theorem s3Roots : dagCheckRoots s3Mask s3Goal s3Chart (dagKnownCloses s3Goal s3Cuts) s3Witnesses (dagRef 12 s3States s3Moves s3Links 0) s3StockWords 4 = true := s3RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block0 : treeBlock 0 12 s3Check = true := by decide +kernel
theorem s3Blocks : treeBlock 0 12 s3Check = true := s3Block0
theorem s3Known : Known s3Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 5 := by
  apply lowerDag _ _ _ _ s3Autos _ _ _ s3Known _ s3Roots s3Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s3StockWords; decide +kernel
  · decide +kernel
  · simp only [s3Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s4Mask : Nat := 0x1c6800
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [2, 4, 5]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4StockWords, 5, s4Goal)
def s4Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148c26f9398d5a928398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4StockWords s4Goal 5 := by
  apply lowerRelabelMasked s4Rows s3Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s5Mask : Nat := 0x5b81d
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [0, 2, 3, 4]
def s5Fact : (Nat × List Nat × Nat × Nat) := (s5Mask, s5StockWords, 6, s5Goal)
def s5Witnesses := unpackWitnesses s5StockWords [271373, 5634, 533520, 794128]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5StockWords s5Goal 6 := by
  apply essentialLift (witnesses := s5Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s6Mask : Nat := 0x5bbc0
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [1, 2, 3, 4]
def s6Fact : (Nat × List Nat × Nat × Nat) := (s6Mask, s6StockWords, 6, s6Goal)
def s6Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307b9ac5a8a41882941c06 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6StockWords s6Goal 6 := by
  apply lowerRelabelMasked s6Rows s5Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s7Mask : Nat := 0x104ce7
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [0, 1, 2, 5]
def s7Fact : (Nat × List Nat × Nat × Nat) := (s7Mask, s7StockWords, 5, s7Goal)
def s7Witnesses := unpackWitnesses s7StockWords [531476, 5634, 267783]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7StockWords s7Goal 5 := by
  apply essentialLift (witnesses := s7Witnesses) (cut := s2Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s2StockWords) (by decide +kernel)
  · exact s2Stock
  · decide +kernel
def s8Mask : Nat := 0x12d82d
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [0, 2, 3, 5]
def s8Fact : (Nat × List Nat × Nat × Nat) := (s8Mask, s8StockWords, 7, s8Goal)
def s8Cuts : List (Nat × List Nat × Nat × Nat) := [s3Fact, s1Fact]
def s8Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 11, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 12, 17, 2, 2, 2, 2, 2, 2, 2, 2, 2], rfl⟩
def s8Sample : (Nat × Nat) := (0x280f0883c180f0a038220e06038040e0602c040b0a01422050101404030a0000400, 15)
def s8Witnesses := unpackWitnesses s8StockWords [269836, 5634, 529932, 794129]
def s8Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xa220028080094c000000000012462a0000010c9fa000000000003e16ee00000352682cc581af15c2000000000000014aa450008c400221000844ea000000000000002ec000000002c2000001420003980e801 0x19c9a3901c5f258e1894f992b731d1c628240a990083492c66c40c4c94618a286285c650be4b13994ad31916628a0c615496296264ec4084c78f18c933140c03c94ca1200805028080208a4c1099a0301c380206c040e3101b31d2462868074c8041f92c3cc5245880e995180102863850ca09008169302ac684cca0898c0f6261cc4034ca8618f0b31404024100402b120402813258218943b10060290602208021d496b692c6ac56c18a963102b32b4c6528cc9d018f973192062a28c50080f0000f 11 4 12 6 1 4
def s8Data : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0x24b4101ce5897731dde4b0162b064b31620c40432325c58a8192cb4ca2e319b5880132b064b276269cc6286209cca41328900424327064c2133484c7c192c618a5832a61881931d640759008640418319064c1163444ca1432844041231844c5416262d880b32a2cc78b3142cc50192c098942620080a42624100a0401108020201e0403c0 i
def s8Tags := dagTraceTags s8Mask 15 (dagTagBases s8StockWords 0x1e71c0107e0003f 0xd864da409e6814d 15) 6 s8Data
def s8States := dagTrace s8Mask s8StockWords 6 s8Data
def s8MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s8Moves := dagMoves s8MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Autos : DagMovesOK s8Mask s8Goal 21 s8Moves := dagMovesOfCheck (by decide +kernel)
def s8Check := dagCheckNode s8Mask s8Goal s8Chart (dagKnownCloses s8Goal s8Cuts) 59 s8States s8Moves s8Links s8Sample s8Tags
def s8RootAt (token : Nat) : Bool :=
  let s := rootState s8StockWords 6 token
  !dagAllowedRoot s8Witnesses s.2.1 || dagLocal s8Mask s8Goal s8Chart (dagKnownCloses s8Goal s8Cuts) s ||
  dagRef 59 s8States s8Moves s8Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8RootBlock0 : treeBlock 0 16 s8RootAt = true := by decide +kernel
theorem s8Roots : dagCheckRoots s8Mask s8Goal s8Chart (dagKnownCloses s8Goal s8Cuts) s8Witnesses (dagRef 59 s8States s8Moves s8Links 0) s8StockWords 6 = true := s8RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Block0 : treeBlock 0 16 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Block16 : treeBlock 16 16 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Block32 : treeBlock 32 16 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Block48 : treeBlock 48 11 s8Check = true := by decide +kernel
theorem s8Verified : treeBlock 0 59 s8Check = true := (@treeBlock_merge 0 32 27 s8Check (@treeBlock_merge 0 16 16 s8Check s8Block0 s8Block16) (@treeBlock_merge 32 16 11 s8Check s8Block32 s8Block48))
theorem s8Blocks : treeBlock 0 59 s8Check = true := s8Verified
theorem s8Known : Known s8Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s1Stock) s3Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8StockWords s8Goal 7 := by
  apply lowerDag _ _ _ _ s8Autos _ _ _ s8Known _ s8Roots s8Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s8StockWords; decide +kernel
  · decide +kernel
  · simp only [s8Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s9Mask : Nat := 0x12ddc0
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [1, 2, 3, 5]
def s9Fact : (Nat × List Nat × Nat × Nat) := (s9Mask, s9StockWords, 7, s9Goal)
def s9Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307b9ac5a4a41894141c06 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 7 := by
  apply lowerRelabelMasked s9Rows s8Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s10Mask : Nat := 0x1c6835
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [0, 2, 4, 5]
def s10Fact : (Nat × List Nat × Nat × Nat) := (s10Mask, s10StockWords, 7, s10Goal)
def s10Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148c26f9398d5a928398a320820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 7 := by
  apply lowerRelabelMasked s10Rows s8Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s11Mask : Nat := 0x1c6ec0
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [1, 2, 4, 5]
def s11Fact : (Nat × List Nat × Nat × Nat) := (s11Mask, s11StockWords, 7, s11Goal)
def s11Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148c26f9398d5a0a41894149c06 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 7 := by
  apply lowerRelabelMasked s11Rows s8Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s12Mask : Nat := 0x1ff800
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [2, 3, 4, 5]
def s12Fact : (Nat × List Nat × Nat × Nat) := (s12Mask, s12StockWords, 8, s12Goal)
def s12Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s3Fact, s4Fact]
def s12Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[11, 15, 18, 11, 11, 11, 11, 11, 11, 11, 11, 11, 12, 13, 16, 17, 19, 12, 12, 12, 12, 12, 12, 12], rfl⟩
def s12Sample : (Nat × Nat) := (0xa0482612080481a120a03c220f0803c180f0a038260e088381a0e06038280b0682c180b, 16)
def s12Witnesses := unpackWitnesses s12StockWords [271376, 531984, 9229, 795667]
def s12Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x1467a28d10684538a9b8ccd26433020004b8a4952228ccc6062e20000004494001111879416a0830047f8bf480000007c28001ec40007a880000000007990001d340007390000000e526dd0001b420006c88001b020006b8b584000d510003505936c7200000018a4000611ae640000000000000000b180002b14000a8453128cc0000004fa252c000931490a4451e400000023491828a2448a1c8000000000000000000043080010a28053a600000007223889bc8dc26d10000000d826b134919c80000000000000cc20000000000ca260500017c4a780002908000a2250127893849a200026092c40000000000000000000232800000038e0000dc40003520000c8c0003111808b1000000014200000002711308000000000121000040800000000000000000e203f403c001 0xab92c441959ecc50c80564d0131800486402138c686201c309942d40716d8708633554194a68ca10263a7a3145a0189cc0a4c003a170084cb1429d8a530c50796200b00425cc712c638b003048b142b80716525ab192c57995a94c7520638783145681392c04c5c012150083b98a04c02157258a432b471951d8c50e40566b029248098b402424010a69344018e29e4b14cc409632a23008840020880204331c518142a70e10cc6aa862952b14291880fe63ca2031388149080441e010946284db14a498a11ec400e0084b98e258c713c0609c92c4db10258c78bc0220d00849b100300212e048936200580426588530c409631f4a98da50c55246289101b468078ac024140108f92c048042358a118038a092d4fc96274cad3463a9031c4718a22c09cba0262a009040042258c10e0608501c41c9a200ca1006507e0344461c21a4d9092628292c40b1b1fccd8d206a7d0252d80e9040440e01077620028041e64b008010776203380e80c020f6c407a31f3c18f1d8c50e003e6601d2c8098a40240401074c3839b149c9880e2652703142c00f100048500106c92c3418a1580a87c0241a0083649619cc507802425008298140e4040d52605201c1c0081a1880ce62850012118041ba4b4db2586b6203498f998c50ae03e4f01e1f8098dc0484e012220082a81a114030c40205e3283081817d8c0bc650540342901a0d8040a20505a6302801414d890a26485692c2ab10150068a4022500083261c18e4b0c0c6c5d3362e19316cc74b2628580362b81a93c0d06a0242100826318118ca07a0504a6241e01a0ec0d0740504500c2200e1198a086060380341b00e0f4c6072c483e92c1e3100ecc64746283801e1b00e1370e09726c4992c2431291d8808466c4132a2001b0fc0d46e0683502a100040780a062c60260281598e0940a0480502b31c1180e0698804c652253141201488c0206726a32932184960bd8d45cc542d6201619a8a8ca8526282802a138148880a04203c200120f014050c500c010136200d1930140201a0380c31c0b31004004414020040080a31304d8801203c030080818e02cc70186280b00807310034044140200900803193014c5008024030080ec968718ac36c4c196200c19585cc7c2a63c123140881583c07c1003c07013010042de4b166c56ac62a55310284cad146547c31f3a98a1bc0acca0524e01f1a00987c024020100000f 13 4 12 8 1 4
def s12Data : (Nat → Nat × Nat) := fun i => decodeNode 8 20 0x92c01c38b401cb5031b462b0192dad92cad030b032bad01cae027ad62a0192cab62001c38a2629a292ca6620a6628a2620a2028a3031a232b0192d8b92c8b0309e32b8b92c9b6209b31d8b62191620910249731f9131b9131591620933149101b9131c8b92c8f3148b6288c01c8c0278b32a0163089c387d030879367d01c859317d9348392c7d6367d328803367d0347e0257d31f016207631f7692c7931e76620773147631401c38706297062070329703147002b0192d6692c6692c6c620669306a31f6662067314673146602901c384f92c4f01062030616364f6305e3285e3364f3264f31d4f6305a3144f0364f0354f92c506205001a50624530115032451008500344f01f01c38356304c936356244a92c3562535620356284300c4501c44030433363532a35036350353592c383183d6203831938314386243901e380343501c3602a350130193520932206303192c206352062a20620203352031c2b32a203142002a2002920329233142302923008230282001e2001220009010281e92d0262b02626023261a6200232b0231f026201631e0262613620133140202b0231c1001f0262009011093140b0080b010090080901e020130232603314030120300803008020080100f00 i
def s12Tags := dagTraceTags s12Mask 16 (dagTagBases s12StockWords 0xf8f0000f0000ff 0xcce472522729111b 16) 7 s12Data
def s12States := dagTrace s12Mask s12StockWords 7 s12Data
def s12MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s12Moves := dagMoves s12MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Autos : DagMovesOK s12Mask s12Goal 21 s12Moves := dagMovesOfCheck (by decide +kernel)
def s12Check := dagCheckNode s12Mask s12Goal s12Chart (dagKnownCloses s12Goal s12Cuts) 184 s12States s12Moves s12Links s12Sample s12Tags
def s12RootAt (token : Nat) : Bool :=
  let s := rootState s12StockWords 7 token
  !dagAllowedRoot s12Witnesses s.2.1 || dagLocal s12Mask s12Goal s12Chart (dagKnownCloses s12Goal s12Cuts) s ||
  dagRef 184 s12States s12Moves s12Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12RootBlock0 : treeBlock 0 16 s12RootAt = true := by decide +kernel
theorem s12Roots : dagCheckRoots s12Mask s12Goal s12Chart (dagKnownCloses s12Goal s12Cuts) s12Witnesses (dagRef 184 s12States s12Moves s12Links 0) s12StockWords 7 = true := s12RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block0 : treeBlock 0 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block16 : treeBlock 16 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block32 : treeBlock 32 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block48 : treeBlock 48 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block64 : treeBlock 64 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block80 : treeBlock 80 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block96 : treeBlock 96 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block112 : treeBlock 112 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block128 : treeBlock 128 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block144 : treeBlock 144 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block160 : treeBlock 160 16 s12Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Block176 : treeBlock 176 8 s12Check = true := by decide +kernel
theorem s12Verified : treeBlock 0 184 s12Check = true := (@treeBlock_merge 0 96 88 s12Check (@treeBlock_merge 0 48 48 s12Check (@treeBlock_merge 0 16 32 s12Check s12Block0 (@treeBlock_merge 16 16 16 s12Check s12Block16 s12Block32)) (@treeBlock_merge 48 16 32 s12Check s12Block48 (@treeBlock_merge 64 16 16 s12Check s12Block64 s12Block80))) (@treeBlock_merge 96 48 40 s12Check (@treeBlock_merge 96 16 32 s12Check s12Block96 (@treeBlock_merge 112 16 16 s12Check s12Block112 s12Block128)) (@treeBlock_merge 144 16 24 s12Check s12Block144 (@treeBlock_merge 160 16 8 s12Check s12Block160 s12Block176))))
theorem s12Blocks : treeBlock 0 184 s12Check = true := s12Verified
theorem s12Known : Known s12Cuts := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s4Stock) s3Stock) s0Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12StockWords s12Goal 8 := by
  apply lowerDag _ _ _ _ s12Autos _ _ _ s12Known _ s12Roots s12Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s12StockWords; decide +kernel
  · decide +kernel
  · simp only [s12Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def s13Mask : Nat := 0x5bbdf
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [0, 1, 2, 3, 4]
def s13Fact : (Nat × List Nat × Nat × Nat) := (s13Mask, s13StockWords, 7, s13Goal)
def s13Witnesses := unpackWitnesses s13StockWords [533517, 5634, 267783, 795664, 1056272]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13StockWords s13Goal 7 := by
  apply essentialLift (witnesses := s13Witnesses) (cut := s6Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s6StockWords) (by decide +kernel)
  · exact s6Stock
  · decide +kernel
def s14Mask : Nat := 0x12ddef
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14StockWords : List Nat := projectDAGStock s14Mask sBase [0, 1, 2, 3, 5]
def s14Fact : (Nat × List Nat × Nat × Nat) := (s14Mask, s14StockWords, 8, s14Goal)
def s14Witnesses := unpackWitnesses s14StockWords [531980, 5634, 267783, 792076, 1056273]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14StockWords s14Goal 8 := by
  apply essentialLift (witnesses := s14Witnesses) (cut := s9Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s9StockWords) (by decide +kernel)
  · exact s9Stock
  · decide +kernel
def s15Mask : Nat := 0x1c6ef7
abbrev s15Goal : Nat := sGoal &&& s15Mask
abbrev s15StockWords : List Nat := projectDAGStock s15Mask sBase [0, 1, 2, 4, 5]
def s15Fact : (Nat × List Nat × Nat × Nat) := (s15Mask, s15StockWords, 8, s15Goal)
def s15Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148c26f9398d5a909398a320820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : Lower s15Mask s15StockWords s15Goal 8 := by
  apply lowerRelabelMasked s15Rows s14Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s16Mask : Nat := 0x1ff83d
abbrev s16Goal : Nat := sGoal &&& s16Mask
abbrev s16StockWords : List Nat := projectDAGStock s16Mask sBase [0, 2, 3, 4, 5]
def s16Fact : (Nat × List Nat × Nat × Nat) := (s16Mask, s16StockWords, 9, s16Goal)
def s16Witnesses := unpackWitnesses s16StockWords [271373, 5634, 533520, 794128, 1057811]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Stock : Lower s16Mask s16StockWords s16Goal 9 := by
  apply essentialLift (witnesses := s16Witnesses) (cut := s12Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s12StockWords) (by decide +kernel)
  · exact s12Stock
  · decide +kernel
def s17Mask : Nat := 0x1fffc0
abbrev s17Goal : Nat := sGoal &&& s17Mask
abbrev s17StockWords : List Nat := projectDAGStock s17Mask sBase [1, 2, 3, 4, 5]
def s17Fact : (Nat × List Nat × Nat × Nat) := (s17Mask, s17StockWords, 9, s17Goal)
def s17Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307b9ac594831054941c06 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Stock : Lower s17Mask s17StockWords s17Goal 9 := by
  apply lowerRelabelMasked s17Rows s16Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s18Mask : Nat := 0x1fffff
abbrev s18Goal : Nat := sGoal &&& s18Mask
abbrev s18StockWords : List Nat := projectDAGStock s18Mask sBase [0, 1, 2, 3, 4, 5]
def s18Cuts : List (Nat × List Nat × Nat × Nat) := [s16Fact, s17Fact, s12Fact, s14Fact, s15Fact, s8Fact, s9Fact, s10Fact, s11Fact, s13Fact, s5Fact, s6Fact, s0Fact, s3Fact, s4Fact, s7Fact, s1Fact, s2Fact]
def s18Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 11, 15, 18, 0, 0, 0, 0, 0, 0, 0, 2, 7, 12, 13, 16, 17, 19, 2, 2, 2, 2, 2], rfl⟩
def s18Sample : (Nat × Nat) := (0x28120984820120684804120a03c220f0803c180f0103c280e09838220e080381a0e060380e0e01038280b0802c1a0b0602c0e0b0102c280a09828220a080280e0a0a0242609080241a09060240e09088202008060200e080a0180e060a0142605088142005010142604080101a040880c20030600c0e010a0000400, 55)
def s18Witnesses := unpackWitnesses s18StockWords [533517, 5634, 267783, 795664, 1056272, 1319955]
def s18Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x1cb70f94e872552e4907c8a238fc671ec3e371bc5e438b8171643e2c03c560b8926f1009e1f83c3d0b876170d07e1887c2f0b85c0f0ac3e1407c20238382705c5e0989c1207822080000e0785c072380c0f014100001c01138000effc1dff0200000000000000dfe05bef377b89ef157de089bbf0b77c0eeec3dd61fba81374a1ee883dd083b9f0b73626e2d0dc503b7e336f816de82dbc83b770b6e42eda49db403b67076ca16d844dac91b58076ae0ed581daa83b511368676d081d9e8bb3c076721ece01d9b83b321766016cbc1d9703b291763a66c701d8d83b180f62436c441d8707b062360a0ec101d8183b02075f24ebe01d7b05af40b5e60ebc42d7413adb375b216b5c2d6b03ad5075a80eb386d6311ac11757a26ae05d5a09ab10f55c1eaa84d5387aa6075326ea601d4b05a930f51c2ea341d438da840f5060ea081d4083a80074fe0e9f4200001a7a0f4e0569bc1d3685a6b0b4d4080000d3483a65134c6169881d3005a5f074bc0e9741d2d85a5a074a4469441d2785a4e040000693410000000003496168f0fd13aba154b41e368381d0587a080f3f8667e43cfc039f7073ec0e7c45cf4919e8073ca1e7901cf1839e00f3b62e7681cec839d60f39a4e72c2ce5039c80b38e0e7181ce2839bd23362666b83cd48b9a60f3461e67c4ccf0399b0f3340e65c3ccb03995073261662c8cbf9997d0b2f80e5e82cbb87976072e618000000001972072d63e580bca52d9431f282164dcac990b9300b2562e4a81c8f9791e0723a0e46c2c8d039170f2203e43c1c86079090f20a264101c80878f9231f00e3d43c7a038f20b1e20e3b05c72118d63b1aa0e3444c67078cd04000063283c6482000031900e3008c552d8a9071386e26c1c4c85895131241e2402c478388b131140e21c3c4285884071060e1f07c3c87878070ec161c84c3397866070ca0e1901c3087860070a86614c1c2885849230900e11c1c2303845070880e0e4bc0fb581b130301e05c1000018140c0000601cdbfa277ee1afd61df889bef877dd0afb8080000000017db06fa44df051be00200002f7c15ee45bd1ad7a206f3e1de703bcb8b7940ef1e2de381bc5097870ef0c0de0c3bc1037800aef62ddb0fbb5837680eece0dd942000017630aeb44dd641bab0774c2ae7495cc88b97877252ae480dc8c1b8f8971e06e226dc305b84877060ee061dc003000016fd0edda85ba05b72876e20edc20db705b6d836da06dac25b502b69836d2040000000000000000002d9c25b0cbb5a9d6b20ed620dab05b501968d4ed1615a1c4b3f9167b12cf40d9e02b3a876720ecc67d9842b2d0f65126c9a259244b238563f22c76258e03b1a876320c000058b84b119762206c420d8783b081d60c12c102581c1b000f5f432be0257b43af40b5e412bb25d7583ae88b5ce0eb961d70c8ae0075bf06b76256d46ad4995a512b46156785acb8f5940eb20256304ac4095860aaec855d02ab9835710aae00d5b82ab68356c06ad60d5a81ab48356122ac00d5782aae8355b0aab2155601aab055530eaa40d5402aa78354e06a961d5281aa40554706a86254c52a968952c06a521d4983a92835220ea3a2d4701a8c875170aa26254091a7f094fb0e9f01d3d43a78894ed129d80d3a04a72874e20e9be1d3781a6d094cc3a9921d3201a62094c10e97c1d2e84a57194ab0e9501d2886a4e8b49b0a932152505a4419484129021d2001a3f054771e8e81d1c43a360b4690e8d00d1904a2f0d45b0e8b01d1543a2a0344a2a88e1d1181a21874420687e180000a1e854342684e6d0903a118341f128381d0643a089140d128141d01069fe8f3f71a7e234fb449f5073e9067d00cf943000013e30a7b254f38b9d9b73b00e7427ce8019cf0539d0672e34e5819c9873920671054ddd19b6953622e6c014d7c19ac0f357066a42800009a8053452e6880cd0c19a00733f0667a14cf01994a7324166460cc8429900331e0a61e7cc381986053090e6100cc1c1981892fb225f214bdc297a852f30a5e40cbc02977832ec0e5d60cba03973832e6065ca0cb68b96c832d70a5a81cb4c1969032d00a5962cae9195b872b50a5680cac82958832b00655824a88a950832a00653c14a74194c0b297065281ca482948832900651a1c9f8f93e8327a0e4f20c9e0193b05275064e6149c819378726e064ba8c970192d832580e4ae0c9503929832463648a0c90839208323e0e47a0c8ec291d032390646e148b899168322c064521c8a0191209223064440c86c7904a52080640e0c8181902831fe1e3f4247e418fa0b1f3063e40800008f8051e91e3d00c78478e99d1d00e3982472828e4831c51237e346f038dc871b60e364246bc38d6071a71634c0c68848cf8719e0633a0c66c28cc071893e2d10c59828aaa31540629a3c53018a5831451a26c7c4b888960512a0a2520c4a018928711e1e21e7c43818860510b062101c3ecd87d030f5161e80800008790400000000043bc38709d0e0061be0c36468659d0c71218c0c3141862030c3061801c2fc18589d0b00615c142b02855830a90a1500c2982852830a20e1267c24038470508b0e11214204883f8507a160f0141d8283a83074060e60c1bc48370306d060d80c19c583285064060c41418418300305f060bc0c1702828970414207c1c0ec381d030390606c1c0d4181a03033060640c0c020000102e0a04074078280e8301c060321c060180b830111a01e1403038058300a060120c008780082fff09ffc0bff417fe02ffa09fee1bfd817fa82ff20dfcc63f4d37e902fcd15f845bef847db8efb605f6423e98c7d282fa20df4013e7827ce04f9a09f2a2be3097c582f880df0e0be0467be0af7a09ef013dd827b88af6729eca13d8837b004f5e09eb033d38a7a682f4c05e8a3bd10100000f3f15e7c0bcf02000000000000000000000000f3b05e644bc90e79086f1e0de361bc60378a86f120de0873c08278004efb15df01bbd8277a82ef20ddcc63b8c376e8ceda0ddb013b54376984ed109d8e53ae8d75a8aeb015d5823a98675204ea305d440ba6c774c84e9805d2e08000074712e8c09d160ba2817448200001d004b9f8273e82e761dcd26b990572f0ce5b0dcae23948572708e4a11c88338dcd71a84e3111c600b8bc171702e232c00003884270e88e1c05c3410000070c04e1705c2c0b854170a02e1305c183b80c970102e0009bf0437d826fa82df309be2137a876f482de60dbca0800006f106de105bbe1375896ea04dd209b9c2373416e584dca05b90136f4b6dd84db909b6c1b6d026d496da709b4c0b69416d202da209b420b68016cf82d9e05b3a0b67016c896d9005b1e0b63816c682d8b09b044b60416c002d7d0daf61000006bc84d7121ae00b5bc16b588d6a05ad20b59836b282d6405ac21b58016af82d5e05ab03355c100000d560400003554100000d4f19a8a5351016a182d4205a820b4f0569d04d3905a6c1b4c8469786d2c0da560b4a036938200001a4c0800006900cd191da04bb3fc367e84cf9119ec1b3bc767606ce7159c623380366f04cd9159b00b34c566884cce0d99813328266482cc12197e132f4265d84cb909966332bc465702cac099560b2a0365382ca60594a0b28c265102ca10593e13278164e82c9c0592453201263e86c7b098f2131d4463984c71098d43b19c363284c63098b83b168262b86c55098a613144262688c4b0989213114462202c430400000000061f0ac31358600b0bc16150ac270d8481b074760e02c1b0582c2b050260886c100581c13034160602c090d8100b018260282c040580022fdc95fb02bf5057e80afbc55f702bed057d41af80a5ef82bd9197b00af58200000bcf1c00000000000000bcd0978e3000005e284bc30800002f0425dd0e0000177208000000000bb60d75e38000000000000000000000005d3900000000002e8c400000ba1097343ae602000000000000002e58200000000017261ae30700000b8b04000000000000000000000002e2425c10e0000000002e04100000b7f0800002df425be020000000002de8200000000000000000005bb080000000002dcc300000b67316cc08000000000b64080000000005b086b60040000000005ae86000016b808000000000000016b410000000000b580969e4ad10b59a20b330564c6ac5cf58a84b0f1960c4ac14157d94aee355da0abb0100000aeb055c05ab64700000ad8055ae0ab44656784ace0400002b30256504ac41958412b00255f040000000000000055c0c0000000002ad82000000000000000000055614a9d3d510aaa1825428200001506129d8d53a04a72094e010000053782a6c0d4bc70000052a14a53054a408000052882a4e0d48c40000000000a4505486128f07000000000000000000051c86a2c34000028a0400000a260800000000051108a210400000000050f06a132c00000000050902a0d140000282c25020e00000000000000000009fc20000027ec14fd02000013f20a7c484f2989e4053c608000000000000013bc2a75c74ea069d20939e1a73424e6029cb05392127201000009be28000026f414de029b90c000026d834da820000000000000000000000013680a6cc14d59000001354080000000009a80934e0800004d302000000000000004d2820000133e3000004cf02000000000267414c898980452e0825b040000096b052d40a58494b002000000000000004ae869561c00002550200000000012a412538400000000012981251084a182000012840800000000000001278324c8a4988292e0d25a0a4b0149504000012501000004930400000000024941000000000000002468b4881400000000000000000000000121e080000486849022d1de9a3a85474828e1211bc1a374146d06000011a2480000000008d0040000233c14648c0000118e12314246106000011820a2e87000008b808000022dc1000008b3111583a280c0000089e0913a08000044e020000112c3221510000087b28000021e8143c04876090ea08000043984000010e40a1c4100000000010d6321a8100000869050ce121789000000000000002174100000853280000214814260c0000000000000000000000010864a0b174150482904000020a0140f928113901c1a03414040a807040000000003fe1600000ff219fa11000007e704fca11f8833f0047dd0c00001f6833ec8200000fb00800003ea867c93000001f201000007c70400001f046000007bf08f6e41ea0f3d18a7a204f36380000000007990800001e3ca3c68478c04f1609e2813c48200000efc59dec33bd027790400001dd830000000000ee81000000000000000edc31d8cb3b10200000ebe19d5893a39e74604e8811cf8639e0400000e7609ce8139c8272d3000001ca443910e72008e3c10000038c8a71708e2c09c54138a0271304e164000000000070908dfa61bec237c8400000de631ba4a373846e604dc619b84236c906d804daa19b501369826ce14d9a080000365846c710d7a51aec235d026b70cd6429ac41357846ad08d5611aa8134e9a69c0400001a6c10000069a04000000000000000000000001a4c7000006920400001a4413480200000d1e09a3420000068c040000000003450400000d120800003438467740cea1000003398467108000019bc23360600000cd6099a4232d9c65908cb00995c132b0265408ca41000003280464f04c9c0993410000064b08c80598fc10000063d08c78098ec131c8463024c5e098b8131586629080000189c230f9061d08c3808000030d8261614c2a09850130886610040000183823050860904c100981c1000006001cbfe0800002ff0200000bfa0800002fb8c5ed28bd80800002f5045e904bd00978c52f0845e004bba1976442eb065d30cba21174010000000000b9e0800002e40e5c020b50c169822cd1800000b320800002ca0a00000b241000002c58e57d38aec395b882b68200000ace3000002b20600000aba3800000000055b080000156810000054a40a8c2000002a28200000a88094dcd0000053604a681000000000053208a56394a812948252804a4e0800002930200000a48100000291040000000000000028c1400000a2e0945810000000000a2a0944832819e50204a020800002800200000000013f8227b1000000000013d41000004f20c000013c022778200000000013b422701a000009bc100000000004dd04000013701000004da0800001330e0000000000996080000264840000097e50000025e840000097808000025d8200000000012e812598e00000000012c42000004af080000000002550a49b3c000000000000000000092c29250200000492080000000000000048e100000122842401447f048fa111f010000047a088ec211d4123a02473048e2111c012378246c0c000011a822348200000000011a012338245b3087af10f012171c00000854200000000004261083461054520a02413040000000002088440c148006000001ff82000007fc08fd0a000003f10c000000000000003f0047ce480000000003e3107b058f58200000000000000000001ea04000007906000001e3823c60400000f141000003c40400000f0821da9a3b30876408ec021d7823a91875008e9431d2023a304000000000000003a00c0000000000000039c107360800001cd0200000000000000000003990471e50e04e1c00237f040000000001bf02000000000000000000037d0400000dc8b1b8820000000000dbc200000000006d620da811b404000000000000001b18a000006c408000000000000006c208d7c200000000006ba10d4ca1a1a00000068018cd8a1998632e1400000cb02190180000063e080000000000000063a10c48b000003110400000c2c6183880000060c08000000000304085ee68000017b020000000000bc45173162e504000000000000000000000000b805000002df045ba10b40d000002cf0400000b381000002cd04594180000164820000000000b201162862b834000000000000002b21800000ac41000002b004000000000157042a71c000000000152840000000000a7c60000029d0800000a6c214b882874050c08000000000281140000000000000027d10000009e441369826c044d6089a8113482268044ce089981132042610c0000097c21281e24f044981892c10000024224482088ec611d022390446e108c071170422b0c4521089c2112842230843448864110c022170442038808e100041fd0c3f6107e420fb84000000000000000f90a00000000000000000001ed1400000000000000000000000079c60ee161da083ae1875810ea041d2083a20873c20e7021cd04000007301000001cb040000071460dc1a00000000006d82000001b5040000000000da02000003660800000d902000000000000000d3961a60434618000000000000003325000000cb060000032a08000000000000000000000000c70e184280000060c10bd9017a04000005e410ba0a000002e41000000b882000002e00859c90b302165042c41800000b082000002c008558a00000155040000055010a886000002a00800000a78214b102940800000a404146082881000000a1821382c00000000009b821360426a084d01095141290400000000000000128040000000000000000000000000000000000000024e08000008d98000000000000000000000000234080000088920000021e1000000848c000000000041050000000000200200000000000fe08000000000000000f818000000000000000f7040000000000790a000001e208000000000000000000000000760a0000000000000000000000001ce28370b000000000000000364306c02000001ae08354206a020d3040000034810000000000000000000000000cd14000003187057300ad04000002ac2055020a51414808284304f8409e040000026c3000000000012e20000004a060000012608000000000000000000000000460e000000000000000448608804000000000043820000010a1000000000000000108080000000000830400000000000000000000f4481a12033820000000000194200000000000c02817c100000000000b4281641000000000000000154400000000000a418000002882000000a008000002782000000000000000000004b10000000000000000000008e200e4e0142201648002a80001 0x265a1940cb402812f4020c603d108c061c113294d606d28440da4d86cf496113264d1d88c98cd099089a131b0de8620d96468532c8cd96590210cb203612f0020cc9bd359657a6317ef44264d29a4b2a5308f84a1917e92c2260c9ac0d190c9a0318903462b1d78c4235d98836581a14cb032a596008432c00a84bb0080eae6211ac0c4025d00418bd7a2133cc3c6064c863ab18846af3106cae342595c08425c80418bc7a211ea94322f1258c0b190c8163158ea86211b1cc41b2b0d0a6561952cac042195805425c00426551940caa02812dc020c5dc9408bb61c302a94e205526c3a9a4b199b32713366361d80c41b2a0d3a65419b2ca804e195006c25b00418ba7a2333ac3d23d12864cea4c88ba49630286432670c6a4cd18cc8143158ea46211ab8c41b298d0a6531952ca6042194c05425a80419537a60968010d948668b2900d04b300809640102658c98258804195e7a71320f4d6549e98c5cbd1099762111c69422214c9a4ca98c47e33148d46620d944684b2881084b000811e2f4d62dde8847125089883248fc26291a80c41b280d09650021095e01012b802047024d04ad00811be94012b0020cc849409907a211ba9345f78c6a3ef18a469f310095601065318804c699204aa0083296c4012a4020254004098c6200f9a628129c020ca53100883320094c0106525e984c6a5608824a60f98934262cc814c50c7098a00e094a0102614c994be0c7097c00e0948010d93c681b270cd164f0202c9c034128c02041718d297f18e12fe01c128802025080404a0008093e034260c0504c2bd118d66211308c381f28c523a4188298219b1304036127802024e804049c00812fe34020b466824d807097e008093401025e00204bb804097801a12ee02825f1e88cae31098b661c112c6421f24c523a3988164f19b12f633525e86524bc8c5364d01b12ec01212580204c4494195b7a7316af44225529c440a5347c849a8e8c92c261cc844c3190498132010586352600c41b260d0a97d18f52ea31c59300844be807897500e092a01026624a24ca49409937a21324c4f23b989a4c8b10d95a621131ec416521880c5a30e08dc49b131c64f2624c964ba192489432191006416044c6e3e398a47453108d38620d92c66cb2580d849400812a2940d928650b2500a0493008127cc401248020248804093d62012e064012400204b33d1096362692aec42254188249e31018b361c12e493624d0c9a496992497131492de6251a60c41b248cd964901b091e0102539899b240cd164801a091c01024e5e984b5989048d0081270c4025a8c80246004048b00812d4628122802049bbd3096b49a12d264c122402045f3d1095d62192aac42253588249b31018b261c12da937224cc86c0818dc96c31592d06271d08c4234b988364719b2c8e036122002024380409667a2917cf442589886c5830e0933321925863f603cc6e3a018846953106c8c336591806c2430040947620090a01025018802420040483008128c93412080204a2b10180531a52c231c2584038240804096492812c6f4425898704aca4d894449a12c0649600cc52349988048000808fe01011f802044818d047d008111e940a5706384ae007047c00812bd2502575e884aca50895b324911c6355f7cc52349188047b00808f401011e402023c004047700812acf442234c6a348988047600832aef456555e884acb10c95861f92aec392555870c99190d92b31f926463724acc6644598a473d3108d1e62011d402023a004094f7a23280c425f70c6a347188047300808e401025018804a8a4d047100808e001011bc0204a7bd1094e49aafba6351a34c40237004094b31e08da01011b0020235804094b4a62f9c934a5286384a5007046a00812a6f452549e884a830e494d61c12889362530c864a498fc92a319afb26291cecc42345988046900808d0010119c0214a30c7094600e08cc010251de88ca030e0940496128a63d1a1cc402328040464008325063c24a0c60231804193f7a2127ec38250d258c9398f492731892846291a18c40231004046100808c0010117c02022f004193b7a21280c4224fd87c49818d4926318927c62924f4c4a342988045d00808b80101a10c4022d804093831208b4010116402049c24d04580081276c3924e9870c9898dd929319927262b24dcc4e39c188468331008ae01064f1872c9b30e094449b928293324f125a49b24b192f31bb24863324bcc56492189c7373108d04620115802049831004550080fc49481150020229804045200808a201024c5e8849824b092331312426251cd8c4022800409347a21266c3824c926c497a4d092231f124063d1cd4c4022780409267a61238640a430638486007044e0081236640a42c638485807044d00811149342468c994850c7090a00e0898010247cc694848c7090900e0896010a420638484007044a008520e31c241c038224804092849a520c31c2418038224004290518e120a01c111c02022300409297a2124ec3e2499870491a4d892149a8e6892c2494c84489988291118f520831c244403c48200704450080888010248d268221804290318e120601c1108020490b10091731a520431c24080382208040440008123e940d914669b220ca164501a2c8802810fc0214880c7091000e087c01010f402021e004043b008087401010e402048c24f04380082bc663c10dc05048b007091c7a21236c38602927a48d24d8919496122e6411cccc4148a8ca8915015086c01010d4020489a4d0434008086601c243c020219004090f49a1222c402440668218807090e008120ac4010c00202178040889314085c01010b4020216004042b008120e62810a8020214804090861c120c932241525848198a4732310120031423f802421400404270081206934109802047e804090031411fc93423f40504863d1090b61c1214936242526a48224d18af49612046412220c6c3989881645195120232923fc629b2180a88fc009084401024b64a04963d1092b6211254c412491880c5730e09224a7124094d221d28439824b091e31b123a6352450c68489188364219b521a31ea3ec638b2100d890d00f11f601c10840204b73d149677a212cac38257d2864ad24dc95449b129093524d5268c56a4b092e32191f463f2218c6ec0118ac72f3108d02620d904654b2080a842000811e32586389eb0471256263a1a60c7404c107c02020f00a28f719a11ee034107402131c8d306390260838010239e4a047b31248d9324af8c64123d4c6a3e318a467f310519a34e98e069846681386380260836010a330680466010041a0080832010106002020b80417c53200f8a634a3c0638478007041600811e525023c5e88477992487f320af886351f10c5233d9880415008082801023b5870396188041300808240101044020475a4b48ea496082001023b0c6a47498d072b3108cf4620103c020207004040d00810ae94c2398c9820600408e792831c2c4e238529c42b19348e531eaf866351f0cc5233c988040b00811bec4c102802020480408de4a00810010101c020203004040500831bef44237d87046f24b08d83128cf0620a32c65446580a840400811c72502389e88470b0e08e04a111ba94021f8c8246b98c57c13148cee620a32866c46500d8403008519234c232409820100408db92a10aa658a320680464010040100851a431c234803820000428d118e11a201c0ffc02046c31028d018e11a001c0ff80201fe80418d662611ac94c0ff00201fd80408d47a20e546200fe80201fc80403f800811a29340fdc0204693d118d062111a09422150c82bdf98d47bf3148e526200fcc02046cc9418d77a711aec4e214d29abdf25047be49a8e5092c2354c9c46999328cf18e119e01c0fc80201f881308c702007dc0340fb405046300708cb32007d803423140501f581008c97a410a434c0fa80684630cd08c77a2318a642231468442881057bd00e8f7a01119d8010466c9408cc627319494e2328c9c4280d348c819aaf783291ef063a33a8c503e9020118803423e24a247a49408f37a791dcf4e23a1e904723d118dc62711b894e21f4c9e427993484332591b46432338c7abdd98d47bb3148e4e62119d0c414618d0a62b1a0118604218ac0801f400408b86209162c4062b1870336188364019b2c800360f9c02039199003e6008116ec4122c1880455b0e08c14a410f66412300c4a335988363f19b2c7e0360f94020c54bd106693106c7c34258f80841f2004066831007c601022a1870337988363d19b2c7a0360f880201f080408a761c117c93d22f5262c0098dc8bc31491766271c80c42333988363c19b2c780360f800201ef80403de008117093c0f740201ee00428b618e116c01c0f6c02045cc9408b761c116a64921e4c6abeb98a466431007b40100f64020454b0e066331007b001022a987033118803d70081152f4422c526033098803d600807aa010a2bc63845780703d40081166f4522c9e8845824b08ae31f90f462b1c78c4233018803d300807a401062b129045624c03d100807a001022a98781e780403ce008315293d22a526245418a465e310079a01022ad872453b0e087831b908c6352108c6638e188465d310079801022fd87245d30e08b449b915a936229925843b98dc84531a90826335ff4c5638d988465c3106c7632a58ec0541e580403ca0140e34c4ca29066845200d03c9008514233422840681e400403c7014114294c0f1806845000a089d014113a6401d75e88c49310889e4a0912464220fc67a35e8c5089c01507880281d724a0c48bd398847a6b0f8f441bd189c45131348914a7110894d21f125841f19257b93210f7262a1af0c41b150d0a89f19b513633498a8654b15010889f01b113603418a80541e180403c20080eb925061ede8844cb12887b4962f706422264c623dc18a87173106c5234298a4654b14810862901507820100f00020c4824d03bf008311ec40a25863844b00703be008311cc402254ca81de804088d62007780100eec038446310289219411240280ee80201dc804289018e112001c0ee002044799203b7008076c0100ed4020c46bd1088d61c111892c6228c7c44518c87153100768010a22463844480703b300807640102224c501d8804088a49a511031c22200381d800408939281122f44223926a445a4d187a496110e64a5ed8c5438a18836281952c5002a0ebc0201d700403ad0080758010a20c63844180703ab008075401022164a04423d1087f626b0f2c3821f926c4411928881324af6a6361c48c41b138cd962701b07520100ea0020bd798a03a700810fef4c61f989843f25317ae31a0f5c628989468031281003a6008074a0100e900201d180403a2008074201021f1e8843db0e087a49b10f293521e125841e98c57b33150e22620d898654b1300a83a00081147251226a4a044c3d11897627b128c436219884c40310587761c112e94f225128644325088804a090fa93721dd25841e18f57ba31baf5a6361ee8c563d698a87193108e20620d89066d3120ca962401b0c4802a0e7c0203d298a262319a0c460340e780214398ca0873014073a0100e700384398ca039b01a10e40286175882c2730e162349b10ba641188cc5242718817a419b0f4831e1c18629b1100d88700150734028988803cc2e3d3584d7a230eac42217129a43aa4d484d4962f4664221d0c6c3d198a87053106c42342a1c466d4378cd26211952c4204221c406c43780d062101507320101e88c513100d0286a19a0c4004021a80681cc004286819a10d00340e5c020c25bd1084b3106c3e342a1a465530f8c7961f02110d202a187c03c1cb00407a118e4c3c0340e540501ca00a086600e07260282198038c2530e361e49b2c3c636987865230f0c7484a18a2f400361e8002435b80218497a22c40c4261a928431018d486a31490926205e7c6844348ca88681948f3e31e1ad8629b0e810886701b0724034219405443200a261d00f10c2028218403a35a00208621958e1c3151acc62843000a83900143090f4461b588642d250c86d49b909092c5eb0c86bcf190886c31b90d66361eb0c563cf18a870d3108d64620d8706854318cda85f19a4c3832a587008443180d885f01a0c3802a0e3c0201c700a285d19a10ba0340e3402042e3d106fc31007180105e30c803c618a26191a60c3204c0e2c020bc58cd078b18e07140285e28c803c518a285919a10b20340e240201c4004085731e2f126341e24c501c3804285219a10a40340e180201c2804285418e10a801c0e100201c180a178700e0f0e0102148668bc30ca078618e0704040214406842d49408587a510acf442154c8442998f57a731aaf0a6341e9cc523c298a06fa31050a03429850680428010861402007020100e000394270ca084e01406fe0100df802042624f037d00806f80282128038423b0e179d31b109662a19a8c41b0d8cda8491952c3603621240541bd804037a008108ec381be0c401bc804084d61c9090c382119258bd518ad7993150e146211bdcc41b0d0ca961a01506f001021b9e8a42f3d1185b621b08ac38216d286427a4dc8454962f4c6375e10c6c3d318ac7843150e126211bd8c41b098cda6131952c26036184c0541bb804083a326307064020e0c693088d3282118e0c2204c20840381bb004282018e104001c0dd402042130e083d4a08de092c60ecc6cc1998d361219b503e31c584806c40f807037400806e60100dc8068420190283f1a0107e0400dc40201b8004083e928307af4420f5870bc1a50878349b0dea92c60dcc8441b98db6101a14c20336584008430800d836f0084c14334981465030500d060501406dc0109824680304810036d0084c0832818100501b600426031a00c060400dac0213010ca060201406d40100da406841b00a260100e1076f4420e988441cb0e08384a1106e64d1e00c52377188360f1a1506a33698186693000ca160f021106a036181806830000a0368008106092c1bb4c414158ca882b01506ce010d834680b068100366008505232820a40501b28040364008106092c1bb0c41b070ca960e01506c60100d880201b0804082e320505a31c20b40381b0004035f014104c01c20940381ae8070826496504a6202094628375802082b61c2c1a93620a9258414988059118e8dd4314d83006c41400a835c014104e01e2090038419b0e083249b906292d20bd258bc098dc78031590586271bccc42374988360b19b504632a582c06c41180a835b0080c1234097f80801ad0040359008104092c1ba0c40b050cab5ff01506b0010607d870410a4dc81f4962efe6371dfcc5637918846e73102c0c3361818655afe80da5fd01506ae0106105e88421b10c84161c107894d5df92863bf24dc6f14968dcc92c60d0c84c11190083431b1044634d7f06852fe0cda81e18e2bf804217f006c40f00703560080fc4c4c0d5402037299325f21940be40280d50020407c96081c61e0fc29581ee0cb040d98f25f11940be20280d4c02040c31225f01940be00280d480201a880408187a406a001097bc6502f780a034f0084bdc32817b80501a700408019281032f491fd589240bb0f87e961c0f8c94e1de4c9c40b190481531f0db8620d7ec69d2f68ca15fb0270bda0280d340212f600a034c00e0f84c401f152692f58cd28131940bd6034204c0501a5804081262a0f889581f792983e0a5007b53262eee64097a86502f500a034a0080fbac4c97a46682f480d03490081016c4897a06502f400a03480084bce0280d1c03840231307db620100a93497986694070ca05e601a101c0280d180203ed31325e519a0bca0340d140212f20cd05e401a0688010978c6682f180d03430084bc432817880501a100405e349a4bc20340d04050404007080b7a20fc0c42202926a404a4b07b73210db462097806694038ca85e001a100e02a0d0002019f804033e008100a948201127819e8040810928101ef44203589440631248066240fcec38200d29c3efa5087d94a00f6c6421b64c412ef8ca05df01406780101ffd8912ef0ca05de01406760101e70c992ee8cd05dd01a06740100ce40203ffbd107d86210f686421eacc823cd19006d8310067001020064a040030f47fe61e0fccc381f5d29c3d999387aa3268f3264c1b5cc412ee0ca05dc014066e0101fed8912ed8ca05db014066c01097686682ed00d03350080fe4c3c1f592992ec8ca05d901406680101fd18782c898a25d8014066601c1fedeb03f9bd207d562c0ff494c1e012683d919625d719a4ff2328175c0683fc80a03320084bac328175805019880407f792a0f3065897546502ea80a03300084ba8334175006819780407f13204ba60340cb80503ea31007f04a60fe493497486813fa0cd05d20200fe80340cb40212e88cd05d101a06580100cac0383e9a4d27f11940fe20280ca80203f931207f061e0fa494097406502e800a03290080feb2501fcde943f5bd107d16270fde94e1ec4c9c3d499347963260dac620973c6682e780d03280080f2a64097386502e700a03270080f286340c980203f631307933204b9a334173406819280407ed7ac0fd6c3c1b8d2b03c919325cc1940b980280c900212e58ca05cb01406460101e40c692e50ca05ca01406440101f412692e48ca05c901406420101e3cc812e40ca05c801406400101e38c6818f80407e97a20fd0c4e1f9d8843f330e07e54a70f9e9421f0126c3d819087a83208f1a6401de0c6dafd0cda5c71942bf4036171c05018f00407dc7a6063a0100c700203f124c031b00806340101f8129018c8040318008062e0100c5802018a80403140080fbaf441f718703eda4f87da49e8fa092c1f38c6436a188031300806240101f6126018880403100080fac9400c3c0203e9a50030e008061a0101f4d27818600407d46240fa49400c2c02018500407d049a06120100c2002018380407ce6200f9a6340c1802018280407cb49806080100c0c0203e519027c918e0f9201c0c080203f1c9407e17a20f88c4d1f7d8843ef31047d96200faec381e012923eaa4f47d14988f9e92c1f30c943e4192477731b0da6620d7e466cafc80d83010080eec64097186982e3013030000805fe0101f152903ba98d02fe0080f1264c1dd0c6817e80402fc0080f849481ebcc8017d80407883200ee662897106682e200d02fa00805f20109efc6383df80702f80080f0e0401dc80383c30d3077119405ee0401ef40683e349407c47a70f86f441f0589c3e024b07ae3270f4e64d1e14c983df18f477d31a8ee06341b48c413de0d0a5c21a00f78042170808017b00407833244b82328170405017a80425c018e0b8001c0bd00212df8c705bf00e05e601096f86502df00a02f20080f6e94896f46382de80702f10080f5e63496f06382de00702f000805de0101ed12612dd8c705bb00e05dc01096e86502dd00a02ed0084b7232816e405017600425b818e0b7001c0bac02017500407af4a04b6e33416dc06817480407b99280f70f441ed98843dab1047b361c0f6493d1ec52623d824b07ae31b6bf033696d8638afc00d85b600e05d001096d46502da80a02e700805cc0101ead8792da0ca05b401405ca01096cc6682d980d02e40084b6432816c8050171804077c31a4b6234016c408017100407ac9280f54f441ea587a3d430e07a74a10ef66421b84c41afb8d0a5b01942bee04216c005017080425af1940b5e0280b800202d78ca02df0144b5c0101e94c693d20cd25ad18e0f4803416b403816f00425ac19a4f4232816b00683d080a02dd0084b560280b700392d580a05ab00e0b583341e8465016d80d07a00144b540101e75e883cba4f47914960f186421e88c6dafb0d0a79f19b4b5231c57d80843cf80d85a900e05b40101e6d2792d40c705a800e05b2010969c6502d380a02d800805ae0101e6d87016b004079d7a20f389311e692603c7a4b25a618e0b4c01c0b540212d28c705a500e05a801096906502d200a02d30080f2ef441e4d8712d18ca05a301405a401096886382d100702d100805a00101e512812d08ca05a1014059e0101e558983c9a4c06e23264b4031c1680038167004259f18e0b3e01c0b340212cf0c7059e00e059801096746382ce80702cb00805940101e458703c8250878f4960f1c6421e20c55afa8caa59c18e2bea02a1670038164804259b1a00b360400b20020163807278b1940f160280b1802016280425971940b2e0280b1002016180d07870140f18f441e2987c3c4b0e07883104f0c33696546683c300d859501a05840101e8de8a3cf3d1079961c0f309371e592623c924b478d4960f0a636d7d066d2ca0c715f401b0b2801c0b040212c98ca059301405800100afc0203c130f25921940b240280af80212c88ca0591014057a01016446512c800a02bc0080f069581e04c983c018d258f19a4efe31c163c0683bf80702bb0080ef864c96386802c701002ba0084b1a334163406815c804077c31a6b183349630638ac600d058c00e05700101df52803bd996358b1a04b16328562c0802c580a02b70080eec640d6286812c50c7158a0200b1401c0ad80203b998a35891944b0e31c56240502c380702b50080eea94cd620650ac400a02b40084b0c340161808015980402b2008056201096106502c200a02b0008055e0341dc80503bb3d107756210ee8c385dcd2583b9988277119b4b043341dc406c2c100d02ae0080ef32505de1e88bbbb1387784960eee64e1dc0c69ac08cd258118e2b020341604038156804081a92890292502045e9e4013d387fd7a20ff8c4f1fe18963fb310c7ee61e8fd4c391f918703e3a5387bb4a10f7464f1eb4c9c3d319347843260efc64b1de8c863b799086e03108da2620d7cc6852c00ca15f30210b000280ab00203b5bd2071832005560101d81e88ba5b1357416212e4cc381d2d29a3a0a5087264960e346415b7cc6c36f98ab57f19b4afe32a55fc06c2bf80a82aa00805520101c20c6815400402a70080ed72585da98803b525007073260ed26400a98020152804076749a0e106340a9002015180406bf61c2ea09415c952583a819047253106afc32a95f863cabf00a857e00f05440101d51e88ba7b1357666212e48c381d3d29a3b325087244960e0e6421d94c823b219016de31b0dbc62ad5f466d2be8ca957d01b0afa02a0a840203aabd1172361c0e4692c5b94c6c37298ab57c19b4af832a55f006c2be00a82a00082e44c381cb926e39124b0762320adc86371b90c57abd8cda57b1952af603615ec05414f8040755624053c0100a740203b049617407a60ebec541d0129838b99306cf31805380100a6c050bac3d2075849e4eba3341d7406814d004029901a0eb60285c85e88390a4b16dd3210dba62ad5e86853ad0cda57a1952af40421d6806c2bd00a8298008052e0100a580203ac312075761e052a0100a500203aab12029300805240105d35e9ab903d1070d6250eb8c491d65890bab30f474d4a68eac9321c81258b6e190875431a8d8e6341d4cc6436e18ab5791a14af232a55e40842bc80a82910080e1ef541d3de9038199006d531405200100a3c0203a8190028e008051a0101d39890146004074b7a68e9ef4a1d35e88396b13573f6212e3ec381d2528438b190870b3208dfe6405b6cc6c37198a757819b2af00360a2c02014500406fe32005120105cf126838998d0288008050e0100a180203a418d274718e0e8e01c0a140203a5c96074a92a2e76c401d252b03a319207123200da66280a1002039d24d02830080e729340a0802039c31002810080e7c9340a0002013f804073c49a04fc01009f402039f253071531404f801009ec02039e25316d431404f401009e402013c00402770082e74c415ce587ab9c30e073a4a08e7293d1ce1258b9b18d97343190e6c62a1cd0c4c13b00402750080e6c62809d00213990c7073200e04e601009c8020138804073231404e00101cd126839998a273118e0e6201c09bc0203a23d347437a48e84f441d0589a3a030e073f4a68e7a9361ced26a39ba4d171e4960e6a6421cc0c7c38a18d96d93156aee32a55dc05413700425741a00ae804009b402037d990026c00804d60101cb0c68135004026900804d00101ca8c813948c7072900e04ce0101cba4a8396bd6072b7a40df464c1ca0c78b6918d06d23144ae634015cc080133004026500804c80101c94c6813180402620080e3a92c1c8cc6babb0ca957601504c20100980020390a52066f31404be0101be4c6812f004025d00804b80101c7589037c18d025b0080e4cc4d1c91894391312072061c0e3e94d1c7926c38e24b071131b0e146351bdcc6837818c96d73156aea32a55d405412d00402590080e34f581bd4c7812c004025700804ac0101c4cc6812a80402540080e2a628094c02012900406fe7a40e2664c094402012800406bc7a20e30c4e1c1d89438bb0e17164a6ae289365c4926ab88a4b07163268e286361c48c6a38898835721954ae431e55c80542b9007824f008049c01009340513870cd070e01a0498010092c0203863d206e231404940100924020387bd2870d7a22e16c4d5c29870385a53470a4962dc26361b84c55ab88cda5711952ae203615c405412400402470082e109341c20c68123004024500e4e0c3281c1805012200402430080e08c48090802012080402400080e0293408fc02038130f870061e8d52c381bed282b7ca4b06fd31b6ae032a55c005411f004023d00804780101bf9e9037e993023b00804740101bed8992b70cd056e01a047201008e002011b804066649f0cd492c1be4c8237c188356f18f2ade01e08d8020383b0fc6ad61f0e0ac391ac9870b81a50d6ff4a0adf89375bdd258381990c6ff3208df86371be8c5637b988356d1954ada31e55b40542b68078235008046801008cc02011900402310080dea94c1bd0cb0b7999006f331a4de431c1bc803811800416ed3144dd031c1ba0038117804022e0084ad632895a86382b580a056a00e045a01008b0020115804022a00e0dd60101bb5258376188356c1954dd431e55b0054375007822900804500105ba1258374188156b1950ad631ed5a40552b480782270082de0c381bc125837799396ee31b2dd26341bb8c5437498a356819b4ad032a9b9c638ab400d85680150dce01c08980212b30c7056600e044a0101b94c992b28ca056501404480101b88c8011180402220080dc464c95906382b200702210080dc92541b8d2b037099325631940ac602808800212b10c7056200e043e01095846382b0807021e0084ac031c158003810e80406dd6244abe31c157c03810e004255e18e0abc01c086c0212ae8ca055d01404340101b6927836a18d255c18e0ab801c086402010c00406d84984ab631c156c03810b804255a1940ab4028085802010a80402140080da8934084c0212ac8cd055901a04240101b7de9a36f3d286dc7a20db6c4d1b6588436bb0e06d64988daa64e1b4cc8436918db56719b4ab031c559c06c2ac00702110080edaf4f1db1e9a3b43d2c7637a50ec2f481d79e8a3a93d11751627ae98c4d5d15886b97b10971b61c0ea294f1d3129a3a2a50c72f4a10e4e9371c6d25838c990c7103210e126411bd8c8037898fc6e631f2dc06375b44c6c37018ac6d13156aae336955c654aab80d855701504200101ae0c8010780406cf9280d9ac3e1b3187835f30e16a54a6ad589415a5926cb39a4b06a53268d586411a58c6c33998835561954aac31e55580542ab007820e008041a01059c925833918835551954aaa31e55540542aa807820c0080416010082802036530e16a2314ace2620d55063caaa00782090080d9af4e1b31e98b50a5056cb49aad9293459c125835099046cb31a8d9263419c0c41aa98caa55318f2aa602a154c03c104004166f61c0d7e93e19bcc41aa90cda55218f2aa4036154803c10380416c449a040c0101b0d268102804020400804060105b0d25836198802020080d8ac381b10c5236118a166e3106aa231e554403c10080406c761c2d569435b1926eb60a4d966d4960d566431b18c6e36098d86803158cda620d5406552a80c795500150aa001e08000200ff80406bf4a403fc01007f403935e8ca06bd01403f80101af9e9cb5031056956202cd6c381af129435019046953200cd6620d53c66d2a78c7954f01b0a9e01e07ec0200fd00716b161e0d626309ae865035d00a01f900803f001007dc05035b80706b53100d6801e07d4038b54b10566a61c0d7092c1aa4c82335188354e19b4d6c32a9acc6512a70c7954e01b0d6c02a1acc0502a700781f400803e601007c8020b3430e06b149f0d60930d53466caa680d81f10082d50c43599d87035ca4fc6b249f2d5e9311aa0c8633f98dc6af3130cce620d53066d2a60c7954c01b0a9801e07c0020b3324b354b1952a9602a07bc0200f700401ed00803d801007ac02035525206a949e03d401007a4020352b1346ab6250d5ac481ab1882355b0f86a861c0cfc94d1a9d282b4a24d96654960d3a636d528654aa500a81e800803ce0101a78c980f3004168e62003ca010079002035124d01e300803c401019e0c500f080401e00080d3cc3c5a30c500ef80406a57a70d48f4a1a8de88350b1286a061c0cf69415a4926c34fa4d568b49a2cc892c1a74c9c33b98ab5491952a9202a077802034d30f068a31403ba0101a24c500ee004069a7a60d10628076c020342a4d01da0080cd2c381a4526c346a4d468349a2cc692cd520654aa400a81d90080d206280760020334b0e16614966a8e32a551c0540eb804068c31403ac0101a1cc500ea80401d400803a60100748020b48b0e06914960d2064207440200e800401cf008039c0101a39870346a4b068c3210d0e62a073402034498c01cc00803960101a252800e500401c90080390010071c0200e30040684496038a0105a2926eb4424cd685496ad0692c1a28c6e34418cc6873158d0c6271a14c4234198801c40080d36c431a6587e34c30e469761c0d2c9431a5525834a190c69331b8d2462b1a3cc5434598a46823142cc0620d51863caa300781c30084a8433415080680e100425411a00a8204007040200e000401bf0144cfa33419f40680df00401bd008037801006ec0200dd004067831a037201006e006833b00a06807a50cfef4419f989c33e312867b6210cf4c3c19e5870b3ba5086773214cea33694f866833a80d853e01a036e01019c92780db00401b5008036801019c989833898a01b3008036401006c4020337a4b066e3150cbe620d51463caa280781b00080cc493406bc020330a4d066c31e035c01006b40200d600401ab0080cbc92c19a8c7c33498c4668312ea8832a55100540d500401a90080ccc94806a00200d380401a6008034a0101988c480d2004066361c0cc2620068c0200d100401a10080cbe93e19792580d000406734a18ce093f19b527c335a4b46674960cca6431990c5633018a865d3106a8631e550c03c0cf80406ce6218d90c3f1b0187c35db0e46ae61c2d4c9435a7126eb40a4d965c4960d4c6431a70c6e34098d86743158cb8620d4f465529e8c7953d0150a7a01e06780200ce80705f23140af834c19686500ce00d051e0140ca0f4d1919e9831fbd1063a4a10c5234d19646622f88c7454f18a0a78042066c05028e80705f018e8a9a314066805028e007063d7a20c7294217bc63a2a90c5053b0210332028146c0380cc00705ee3140caa328065c06828d00a063c7a20caec3d18e12842fd8d0c65619a8ca833317b463a2bc8c5454c18a0a74042065805028c807019500e0ca4628065006828c00a01930140a2e01c064805028b0072516014032201c064805128b007064f19a0c9c328064006828a80a064d0080ca32501941e883260d246271a08bf233517a863a2a48c5018f0140a2801c063803832518a018d01a0a26028063005031f3d106483148bd232915206280c580d05120140c7cf4417a063a2a38c5018a0140a2201c061c0502880072510014030c01c061c051288007064519a0c88328061406828780a06430080c92f45191de8832330e064219f8c50337177c63a2bb8c5454618a030802814380380c180d050d0140c80c3c0608050286007018101a0a160280600050285007063e61e8c7a335177863a2a20c5017f0140a1201c18fde8a31e3d106261a18c34341184867e2ee0c7457518a8a8631405f8050284007016402002c404018d9e88ae30cd46391948b8c31d150462831901081610200c5e03418d9e8830b0d055c51948b8a31d150062831701006347a40c5a03418b98783193d1063161e8c60c3818bd28430a810462d014ab8601d170c02229f802063a7a28c70f4418dd88631ab0e06251a18c28341184467e3198cdd5c21948b8431d15cc62a29f0c5062c01b029a03417006380a080a050700e0b7e31c050005028300705bd18e027e02814140382de0c7013e0140a0801c16ec63809e80a050300e2b6e32816dc63809c80d062a9280c52f4418a1884313b10462661c0c4a936184067a2fc0cd85c118e8b6c31c15c862829c80d81360140a0401c16bc63809a80a01353140b5c010188d2682d68c7062201a026802814040382d60c7013301a0c3c02804c803828000405ab00802666341878c502d5004061b7a20c32942188126c2fb0d0861f19b0b6a31d16a46382a70c505380210c3a03604c405027f80705a818e026002813f803830dbd105b418e8b4c31c15bc62809780a04fd00e2b36334166c638094010159a0140b3401056646682cc8c706180142b303281660638acb00705960080c32f44185d87c30b30e15b1194ab2a32816c463a2ca8c7056e18a0c2a0360490068310bd1461c7a20c34c38185126c2fb8cdc5f419b0b6031d16506382b88c5456d18a0a6e036047c05027e007060a19a0c0a328047806827d80a05ff0080c12340580c6683018ca011d0200bfc010164cc503010ca011b01a09f40281825280b01a4d35360206a6a034046805027c807011901409f001c046006808c18d060e61c0c1a936164863a2b60c5060c01b022c02813dc03808a00a04f600e022603413d403830530e060949b0c1092c164463a2b58c5053601b0c0e02a044405027a00724f6014022001c043c03808700d010c00e0c0ac38181125830198d86021a08ad431414d406c30080aa4f4014021601c045005127b007011301a0bfec3817f926c2c80c7456918a6a6c036044405127a00706127a20c22c421840c9a2c798a45683100c1e342182c6803030cd06001940a68042042806827980a05fd0082b8c9401628639a99810010901409e401c57112682fa8d3058918e6a640340420050278807058818e020e02813c0038adb98a3531014020801c13bc020ad8a4d058c18e6a60034040c050277007159b31a6a5e034040803827680415973146a5c028040403827600405f67a20beac385654c51a9680a00fb00e09d601017ee4a02fd3d105f96272b8493417e069c2fb8d345f41a60b1631d16046382b38c5352701a01f402813a80382b30d000e900e0bd0f4c16fc6982f90cc00e800e01ce01c039803807280705de7a20be0c3d175127a2e5a4b05c63210b1434217bc66a2f70cc855f18a0a66042039003807180a05ec00e0bd694816f06802c40cd00e200e01c2028179127807000700df0140bce01c037805006e80a00dc01401b601c0370c502f230e05e33148bc462016f866c2ae8c500da0140bc201e17a5e882f430e05e649f0bca93d17812782e4a4b05bd19b0ab8314036403806c00705a71a001ae0281779e882eea4c45c84960b7634216d06822d30d0055b18a01ac01c176927806a80700d40140ba2930034c0382e9a4c006818e0bb4c4c17498782ec99005913140b7434c03480502ec00700d100e0bacf48169469806800700cf0140ba262803380682e980a00cd0140ba293c03300382ea3d105d261f0b9ac381740c842dc8d085b31a08b46340156862806580a05a219a019401c168466806480a05ce6260b9a930168068006400700c700e0b3c3280318038062807059d19a018801c172d8702e525085c949b0b9092c1710c542dc0cd85b219a8b38334161c65429900a80c300e0b0c33402e00802cc0d005851940b2e334161063805a00a05960200b0601c1719e882e2b0e05c43100b6e34216c46822ca8d0058e1948b0432815646282e180d80b101a0b2633c02a403805400400a7008014c01c16f8c7805280400a40080146010028803805080700a000801380281701e882dfb0e05bd49b0b7893516ed2582dd18c45b93128b7062016dc65429880a809a008013201c026003804b80a009600e0b1a32802500682dabd105b461c0b6693116c92582d898d858c19b0ac831414c006c049007009100e012201c16bc6502d700a0090008011e02816ac03804780a05ab00e0b50c381690c622cf988059b19b0b5832a14bc06c2d500a808e008011a01002300382d430e05a73128b3a620022c020045004008900e0b48c3816852580440070087008010c01c16892802d098900850080108010020c020041004059f4960b3c6361674c402cb8c7852e00f010201001dc0682cd007007300e0b36c3816652642cc24b059718a0b2c02a01c80502d6b0e45a961c0b4c92c1694c562d198945a03108b38620165465429680a806b00800d401c01a4038034007006800e0b2664c16486802c88ca00670140b20010163468003300d00650140b1a32814b0050032004058e31a0b1834c14ac068031807058619a0a540340188020ac20ca352901400c201001800202c20c7052900e00be010017406802d007058661c0b0a92c5610c402c20c5058301500b20281629e882c4b0e05884a10b0e620160865029400a00570080be2f4517b5e882f5310c5df6210bb8c38176d2862eba4fc5d549b8b9e931173125a2e3a4b05c231b0b8234316d86842d80d045941a00b1e33f162c66e2c08cd856318a8ab0314149c06c02b007056218e00aa02813a403802a00704e80080afc340158463802980a04e700e0acc31c0148050273007057661c0ae893615f06822b28c7452601b00a202813940382b00c7005001409c801c15e98902a90cd055f18e009e028138c0382b80d0055e18e009c02813880382ae0c7004d01409c201c013005027000705767a40ade340156c63802580a04df00e009203415d1e902b70d015591940ab231c012006802280704de0080ac831c011005026e807004300e09b8010010803826d80400400140a96c3e15398702b8250456f4960adc62a149405401f00704da008007a01c136402001e00704d800849b001c00ec02001e00724d80080ad833415ac6502b50c7003a01409ae01c15a4020aac98a3524014007201c135802001b80405661a0006c01c00d40202b2bd205641a0006801c00cc02001900400310080ac093c00c0020017804002e00e0aba63000b4020016004002b00e005402815898822b0b0f855f61c0abc941157126c2ada4b055a3128ab232a1490054014004057f7a68afaf4a15ede902bcbd105786268aeec4215d58702b9a4d85721a10ae234115b46802b40cf856719b0ac631d156063829180d802701409aa01c155587801300704d4008004a01c134c02001200704d20080aaaf4c155126801180704d1008004401c134002001080704cf0080aa4c38154526c2a2a4b05423150a4402a00800382670040547620003e01c133402000f00704cc008003a01c132c0202a230e054e49f0a9a9311504c6c29080d801c00e0994010004c038264804054b624003601c132002000d00704c70080032028131803800c00704c50080a90c38151d25800b80704c4008002c01c130c02000a80704c20080a8ac3e151187000a00704c1008001a02800300682a130f854161c0a8092c14fc05400480a05566218aa6c3f154187c2a7b0e454c61c0a94943152526e2a324d85434960a7c62a148005400180704c000802c86400588c800b0990353301a8a7602914cc022290802013931a6a6202814c4020094190352f01a0a5e01014e1e8809218d3530014ea5a02814c002229680405250040226634043866808ea5035360206a6a03414d805029a80700b81a00a5403402d065029700d052900e0138028025066829600a007701a00e601c14bd8702970c5007201400ca01c0198650296010005d01400b401014a9871a94a4b052918a00b201c14cde8829918800b119a0a6204214c0082296810052b0148a50028149001002498d004019400540281499e9002418d05250206a4802814900200068ca000c19a0a44c3e14858700048ca053c7a28a74f440534c6829c810c5370208a6803fd49c05229380445230048a40008139808028bb1045116200a18c38141808228f00944cd00409960081429870268002050961c0a3893113c806e28d80a451a01389c6009132801128b00a051600e0a30f44145d87028a80f450401a89e0029131c010285b0e04c60040a16c38131401128800a051000e0a26c391449870288a4b050f0198a0a02b1384012262002050d4980a169311428052261002050c61c8a12c38140c06e27e80d44fb01989be0091304010283bd1050661c0a0a936141126a281a4b04fa01889de02a137801027f30e04ed01b0a0002a133001027f30e04db0040a02c3913fd87027ea4b04ee01589d602a137401226d00224f601409ec01c13e125826c80204f649609ea620136001027db0e04fa1a089ae31413e406c27b80d24f401409e801c13b0080276b0e04ec49609e4f4413c587027825084ef02109dc04113ac08026b00204e801a09c092c139806a27224f04d001409b8034138187826d80d04c9499099892c1370c6a26d98804d901449b001c1360020274b1044e761f09cac3c138d87027125044e149b09be92c137806c26e80d44da01a09ae0321358054269a4c04d362009a4628134125826798a84c3310098a934130925826618c84cb312899293c131925826298804c3499098492c135126e268a4cc4ce499099a92d132925826418dc4c7315898862a1304c4028eb0e451961c0a28937143926c28424b050201b89f803513cc06627500ac4d500489800081961e8a329bd1064b6218c82c4218ed870315a4d86241a18c2634117f067e2f98cdc58018e8aae31514f462828f80d8002014097e01c06740389f330e03e649607846414d50c6c1aa18a820f31007843410a80680a5e8cd84bd1950466314467006c0ce00a94af620a90cc404f958702579904486320083e6370f94c401e08d0535319b89783250d4c63e14e0c541fb18a2336036066c03c14b0c541f218a27c6c3812e92609a90cdc29518a83e2314466806c9f130e041c31b87c46204d3c66e1a78c7c29318a840e314466406c0cc807819800e27c2f440f852589a7190834e315052462052dc68425b8ca829e18a232e042065c0549f030e14b9498883663712e4c4c1f0188134d19b897032912d864e1a68c7c29118a83e0314465806c0cb0079474620232a02812c8680a3fb1084ac620a8e6c404f7d870259a4d840a31b075c34112c464a18e8c741e518a232803610618829eeb0e040931b094833d0c6c63a0f10c5119301b080e6281018c68a563d104ac61c08086284c6065218c0c741e118a28da93412a4678a3624d04a849a060e31c51ad2681d60cd146a620095264c0eacc8018318a04a719a094c010128468024d004119201a23220280d8865024e00404a161c27fa93612812581820c7428718a093e02a12700681b080a049a61c28fa9364f712581df8cd830318e850c314464805424c80a449800e892e0081291e88a3e31093db61c077c6420ea8c8218118a42853100946336128866a24f0cd0360194893a314464006c24d80484960080968f4512c1e88257b0e04ae4a1882a94112b526ea3da4d84ab49aa8d29344f6925820198a84aa1a1894a33f125467a1de8cdc3a919aa69432b0c0463a1420c541de18a231e02a11c8c688c7007045f49a08bc9341244668243b0e04844a088f093611c526a22ea4d13d9496092662a11546822270cf449218e892031907686288c680a846f4a0231802811698802460c6045949a0916334122c63822c310048c31409143400f9187023f24dc47649b08dc935115d2689ec24b048e31587783374d246562468c7c48918d850231507646288c580a848761c87c8c38120d26e9eb24b045419b889a3334d2065613f8c541d718a231402a11a1268230a4d046731408cc9344cfc65024100404857a20908c38120d25823d18a8465314090233d4cf463a0ea8c503b9194077063411f402023fbd1047e61c08f463611f067a1db8ca531918e83a831411dd8701db0ca41d318a28f0c3951d987023d24dc47949988f092d11d9258a298cdd44c19988a632b113064e1da0c7427c18a83a231411c1870a30a4d931619483a0314118526823918a047061c08de6294c5c6520e78c5046c19808d86404c20c50235804047461c88e6c3811c525a23724b046531508da33711a86662258c9d31318e84f43150734628233804046861c28c292c1184c402330cc41c918a28923301124648a3030e046049608c862051206622240c9446318e83903145171870230a4d846049908a2329111c64a22f8c7445e18c838e314071862822c8c6045931408b892d116d258a290cad44a19388b431f116063613b8c541c518a28ba92d515d25823298ac46231388ba621115cc40a280cad44519388a031f111463613b0c541c418a08a29340c70c7822930e0451310088831a110863213a8c5045561c08a892c114cc5422818a0443199088233109d0628223b10043d19a086001010f066821780403b3314087634010b80202200ca042d008085801010ac02022498a042a0080852010112987022424c8447496088862a1108c52139988044619b086a31410cc0242140040444314084e010110926821c0ca04260080880634461c0508c300704320080872630437066021eb0e043c496268663110ecc5421d188043819a84e431410dc03c21a98a043349a086402810a52681d90c7042b18e085892c10a8c4c214988042718e84e2314109001021398a042418e0860c3810bd25821718a842d31488506284f54c402130cd43b119504e0314461c03c2128074423004089cf44113587022624d844b49a888a9344f512582219908441320876063609bcc4021f8ca843e194886c32810d06288c280a84310090844010123d87224430e0486496090063711ecc5623a98a846931488ac6284f4cc402278cdc421199875e32b4cf063e1370c541c318a230801e1061e98a04b13040932602c804010780500b1010040e7a2083a93d100067a9800cd441c194860031d07046281f8810816102007dc0344bfc66817f8ca04170080832f44106187020b0cf43a819aa5fc3290bf863a0de8c5041449604d63141048c422089880413194882032809a862a0de0c50388320081a3401039e88a042508408321070e341103066297e8ca42fd18e8376314101928020298d140661c080c92c1014c401ff8c641ba18a07da01e1029e88204b0e0408496080e6361010c681d38cd43fe192a5f631d06e46281f600a83eb0200804f480e186981f500d03f900807f00100ffd2681fb80413fd4a007fa6400fed8701348c503f831407f2c384fdd26c1fb98d838519aa5f23290be463a1340c503f601aa7ea0290fd403a1fa00204007a227fcc420ff92841c219052f831a85f0629099cc401fe0d083fa1a007e60100fb46681f5b0f038302007e2f440fc187a1f7b0e03ee4a127d86420fb06841c101043ea014a5ee01d0bdc0220dc002041f7a28836f44106988620ab10840f61e0816c38500d28420199083a61a187023410dd867e2008cdc3f2198a5ec3290bd863a1330c541b718a07d203605340681ef24d43d749a27a492c06bc6288c180a826219a07ba9350f592681e8a4b03e731e07483350f986320d70c51182015279ec3806b06288c080d81ab18a079c92c06c86288c000a83cd49607c86310f8cc4a99d8cac3e218e87c231b097c62a0d50c5117f01507bc6300f700201efbd103dd49607b633d0e886529888c741a718a079e92c06986281e824b01a518a079ec380f5cc480d20c503d500807b2c390f618701eb18803d4199874631f097462a0d18c513d231e07a46240f412609e798c43cf312879c31d06846281e8a4b43cd496074232b0de46521ba8c9c25b18a83403140f9525a1f024b03da31587a662a0f30c401d00cac37819486e83274cdc63e12d0c5419f18a22fc01e09652801e500a03c7014078e6400a6d8709dda4d83c531a87763360dc80620fe802029a7a22774c424eb58829d2b0e02334a107909410ee8c841d699043a531006e233d4bd066c17a0c781fc18a22820360f180541e200a014100f0534f444e918701e124f83a431025e63360f0864a1798c7825618a2280036050003c9dc98a13b849a077e0104edd2681df0d203b649a076a9340eec0381dc80403b819e276cc380ed92581da98813b3199076632609506281d900403b218e07666280ec40201de3d103ba61c076e6290ed0c509d198803b019f25e231e094c62889f80783ac008075cf440eb58701d425053a2496074e62a0eac67c1d50cf52f019504a231444f80549750c703a8620274e9400e9cc809748ca02e918e02720340e958701d224b03a331507446290e84c401b80c952ee18f04a031444f403c1e4bd143c37a20782c384f012869dea4dd3af49b27529354e812581e0190c3bd31b875e6360ea4c6a1d318ac3a031006de3314bd46569740ca82f518f85d031e096062a1278c51136015026c01e0b8063809a80a039c00e073801c4e3926a9c024b1135315071c33504d463a1c00c512df01505be01209140109c6b10537f61c273c9360e34c821cf18a437f31025bc3360e7465416f0c7824418a22680360e6c0541cd00a013400f05ba31c04cc0681ca80a039301426fac380df462889900d839400f02640120b700209be30e113349b272a63604cc6521ca8c7437c18a25b60360e5003c1c980742db00903ee0080e4403e12680241f500426f6c384e6126e1c598dc39831586f66204b9c66e96d0cd8397195872c32a0b9c63e16d0c7824c18a83e831444c406c1c900a8390014026201e0e380501c6b0e023b18a25903340b2063809401012c7014058e0104b186681630c7038a01407103304b146501628c70383014070a0100e0c05096180702c30080716f440e2587c1c3b0e038619b07083314b886529610ca02e218e858431c08e46281c100d812401a070001c0df8c601bd24b12d919506fa31e06b462889800a837c00f06f492c08dc6281bfa4b437b49606f26204b9463e96a8c7824918a846c31444bc03c1ccb0e438f61c27189374de12581c618dc38131586f06204b846569608ca82e118f858231e092062a11a8c5111f015023e01e0db46809b58cd036b194023a0400d680201ac804037549606e063508bcc409b70ca9367194223c02a0d600201b98cd037201a06e2f444dc18701b824b12c031b058062a08d0c409b50cd836a1952236036046c05408a00a011000e0226034043c03808700d010c00e06dcc380db526c1b624b036b31b06d43410af463a1168c5111a01b06d202a0444050085807036431004583140d7c03c88c00d035d00e06c862008ac62888c807836219a06c20100d7d25888c18a835e31006ba31401a0022115002036749606cc62b0d94c421b198812be195857a31f0d806361190c5422918a222c02a0d7003c08980d03593100450314445003c9ac24b035a31586b06204af065615e0c7c23118a844e3144444054088807937461c06ec9370dd12581b799052bb31b857662b08c0c42113188136819b26b63340da06541ad8ca110a01b021402a0d5c02018e25002251a001d201c0d21e981aaa4c031b32605e634c0d50660074007035149e01ce01c0d4587807300700e500e0676f440d4987a197a4f4350499064692c0c00c8415b0d0834f19a869c332087062888481080e400e05f89340bfcc5007180a034c00e06969480bf8c9818c19002fb31a05e03404ad066807100703174a001c20280d11278070007033e4a0062a9340cfcc5006f80a034700e0628940037805006e80a00dc01401b601c0370c501a230e031a49b06866290d08c401790cd821a18a01b40280d0403c19f98f033e3180692f440d218701a324f834549e868093c0c8525819e990831931b06266340bc466c10c8c500d900e067293c036003816c0d000d70140672c380c4926c1778cd82e619a85ac334086062819dbd1033a49886709300c8125818899082ee1a105ca3410b5468010b8c500d600e066a93c035403806a00a032c4980620640034c03819724c006818e066ac4c0cb5878187a530334320057a6280bb469806900a033300e01a201c0cc5e9016a0d300d000e019e0280cac66818724d032a3200658628033806819700a00cd014061a6280cac03819624f032a49806186340330038197bd1032d61f064ac380c2d28419499082ec1a105c83410b4868010b0c500cb01405a233403280381680ca03264a0059e3340324050193b130325498044664c0b3868006400700c700e0598328031803818518a00c500e059633403100381650ca032361c06449420c8526c19024b031f32106126360be8c541758cd82e319a85923340ad465488400a80c300e062cc400c70c4818d18f031761c062c92c0c54c6418a18c430a31006103260850628189189031031a061a6340c34c6018724f030c31a06146280c212681838ca030531206083340c0c02018ebd1031b61c05fc9410c6526c18c24d431349a062292c0af4c7a18798c430b31286126200c1867c1810cf42b41950426314441c0541598cd00b802005fe63c0ac86501628d002b119405f863c0ba86681620cd02b018e01680280be402016181002af00e0600f440bf988417eb0e02fb4a105f46200ba46841710d042c21a005f03310ae86521570ca021218a05ee03602c40681600cf00a900e0150010029c02005300702f231e014a0100ba865005200402ef3120146010028803805080700a000805d4634027005017a3d102f361c05e29360bc126a17724b02ed31885d86250bacc401748ca91040150134010026403817324c009800e012e028025803815c8ca009401a05cef440b9587017224c42e349605c46360ae066c1108c5110301b012401c024403804880702e019405be028024002004780a02dc00e011e0280b7003816cb0e02d3318859a6200b2066c16e8ca910201b05b602a023802016b98c008d008011801c0b5d25816cb0e02d831285ac6240b2cc40045804008a008011201c0b4d870167a4b008800e010e0100b40c6804300702d14a0059e6240888680042804008400801060100208020166a4b02cc31b05966200b2866c1620c7910100f010201001dc068163807007300e0590c380b19264162a4b02c418a058602a01c805016f30e42da61c05aa92c0b50c5616918942ce31085926200b0865487d80a806b00800d401c0afd260034807006800e00d001c0b00c9815f0d002bd19400ce0280af002015c8d0006601a00ca0280ae465083200a006400805746340ae069883180d006300e0566334418806803100402b018e20c201c017c020159190106000e00ba0340168038159b0e02b249b056292c4ac0c401580c502af01500b20280ad9e8895ab0e12b44a1056a6200ad06841570ca105701400ae0100d4de8a1a6bd1034a6218678c420cdd87019b250c33249f86609370ca126219224b431e49606026420bd8c6c17a8d0c2e81a105c23410b0468015d8cfc2b719b855a336088062a1088c510fa01b00ac01c0aa587812b8cd029e61c25149414a0126c932a4b028a32085006360994c4012c8cd521f195043e31e415405402a80782471940552f4c4aa126815418d02461a0054e3340a94c501238ca01ff496251e6354990c401478cd426418a20a801e0150024149b0e128e4a0a548936498d25814719042a431b04c6620091866c1518cd42a219a243c32a087863c82980a805300f0528c3849892581311881225195044a31e4148054029007926149604da62b0984c401500cd5224195844831f4144054028807829449e053cf4c49fd88014ea52027f32004ac340083c64894bb0f029731805360284981870130188121d19b043a31e414006c14c80a805000f052e93c0a5926014a24f128c620a4bec38093127c14d24f429849e252a9310a30c8214a989825f31024383360a4c6521038ca0292193043831e413c06c027807824e624051cc3c090866810a8c7028f19a051a93c0a2988214730f828c61c04d894149f926c92f24b028831b04aa336092866a11f0cd121b195044631d413805411e8cd127b31404a43280a1c650143004028a7a60512f4849e9268144193028519e04a2334084c63813c98a027831404ee93409f4c5013d98a027d32004a831c09ecc8090a0c7127949aa4f093149dd25813c98d427831884ee62049d46549398c9827518f04e631a09d4638138804027118e04e662809c863813800402836208504c3d0a05870140250427f49604fc64109f0c5413d18a427631424ba62009d066c1378cc8253195243231e413403c02480d023a19a04d632809a4668134004026d7a404d8c4c09a987811c8d002671982424328084863802400d026419404b86200988652826007826031e036431c08e065012e24f023719404ca941098d27c130a4f025f49604bc6410974c5412d9880250195049232908d86501178c9921718f209601e096589811a0cc025219404a831c08f58781290d001fc61c04ae942091927c12b24b1255320a4a662a4944c5292818802551a084a632a09446521280c5104500f008a0120934050125b0f022218e049cc3e0931870925250524949604946410924c409108ca822118f208802a011003c92398a0247194048a01c090d27812018a0241499047e93107ad25811d18d5238310047832a410c03c11eb0f023c1a0047494001000500d498c81ad310047033508dc628821004824649983de932091125a0fa24b124231ba47c63548ecc5691b188024219b847c33508ec65611c8c7c23618a207c01e00f802411a19002331a6246433408c8650118804122c18e045001000f003801d804022c310045631440f403c1150049228310045031440f003c01e004922f496045e62008b86849168ca9229194045a31e08a463881d00a803a00f044e01000dc0201128d0003600e0444334088868001a80402247a4044664c088468001a0070033008006401000c402010ea4f0030008005e01000b803810d18c0214194005a0100860c48016004002b00e042862800a805010fb10421e61f0438c38086d28210ca4d8217496042c62508546841098cd8212195207202a00a0020155b10c2aa620854cc3f0a8587c14fb0f029c61c8522c384a41286945a50528449ba4dc9364969258148190c28b320850863709b8c6c13318ac25a31004b0337093c66c1240cd423519a046033308986649100cad211195044031f084463c81380a802700f03f0334083de88106a4c820c49803fc92c479cc828f718d51d8315236c620079c6820f70cd41d8195036c314409803c01300491b5310036a314409403c012804820a49623c831d46d0628812004820d6210418c40478cc6a90598a52093142366620078c66a1058ca42091940366314408c03c01180491b249603fe63206c862881100a80220092408628080cc50901988020318a040a92c081063a1010c711b118a2042012081d2588f698dd206315a40262a46c0c400f68cdc206195840232a070863e0d80c5102000f004001207fcc780fe80701fe62123c4935475d2688d724b01fc31f03c4335075c6680d70c5101f015003e01247cd2600f98c901fa00e03ec31447ad26a8d6a4b01f831003d633506b462880f00a81f700f03ea01c00780248d5a4b01f331903e462440740548f524dd1aa49603f263307d0c648f898941ea19b838232b07c46340d50c5101c015003801246a4c4080980781ec31e03d6630079d2820f6a4f81ef49e03dc93507b52640f524b01c032083d26354758c548d418801df195203601e07806808e824d01e4314037431c07812608e70c701e762103ccc3e07958700f1a4f81e2496037a6354750c540f098a51cd314234e620077c6840dc8c7901a00f03b893007306380e58c701dc620039431c071cc500d624b01d3315039e6290714c508d3188101900f03a431c06b12588d2188101800f039c31c07246388e9a4b01d331003a433607412580e798801ce19b039231e072c6480e598d01c6310239862b4728c4e8e398851c5310039832b072864e0e48c7c1c818d838e31507146280eea4dc1db49983b492d07652580ec18dc1d731003ac33707546560ea0c7c1d118f039a31d07106388d18c51017009001a02800300680df80a01ba1940384c3e07058700e025081be49f037a93606f12600dda4b11b931b037233606e005400480a01b5318036a94006d06380d918801b118f034431440580240d298a01a4314035e3300684c400d68cc81ac1928356319405403c0d498f01a518c034c92c06906280d118c81a1310036c63706ccc660d818c81ae310835462006a066e0d38c7c1a318f0340314405002410724dc208499840093207ed25a0f824b11e831ba3bc62b470cc548cf98801e819b83bc32b070c6540db8c7c19f18a200601e000c0240748c70052020033a01c064d8820c5310018261c02f86410590c6c0a61880140020833802503a002200f802014b31001ce01100740100c030e016231b0294620039802201100200e518e033001c05fd8700cd24c417131b82c26360524c4008480dc199014832e02703e403e072004404f004803800806546380c900a019100e0328f44064d8700b7990417a31a82d26290520c400c800f413e01a820e029038802200d002018e18e0302c3805e526a0a3a4b018c18e81c201d00640100c0b0e014631001c001100600100c480f0187014030c01c06358720c5b0e018a496031063705ecc560bb98a4145310030a03304fc05607b807c0d9008809a009005c0100c1a4c01814988288620060005206c00440150040304c3905fd8700bb18dc143310027a03704bc06a08f00cc0f500f81ac011012c01200a002017862002f2c3805e125807880740c10088022008030002005f8c7017501a02faf4405f18700b7a50417b49b02f493505dd2680bb24b016831502e803d04ec06a07800740be008802000805c92780b800f00bd00802da02902f0022007802016b620017601003bc65005d0c7016702002e2f4405bd8840b730f416c61e02d4c3805a52840b4190812902082cc031041805207700740b9008801c00805558700b198c90b801482c401d02e0022006002016001e02bc01c42dc05005b804015761c02b862042d80520ad807815a00e816c011002c0100ac310015749e02aac38055126a09280d50b500e816a01100280100a930f0150012216601c02cc0200a80cd10b2194016431c053c0800b230e416161c02be93705752660aca4c415649682a692c04e406e09200d411d01982a202b053804e85880740b1008809000900240100a324d01444960296625052803a0580044007004028ec380518c400570044006004028892c04840520568044005004029892d05252580a418ac145315028662004dc05609000a411c013820a01f02a802202300240040040150010029c02005280400a40080146010027c03804f004109d014013a01004e927884e007009c0080270c3c026c0200a0bd1014061c027e93604f926a09ea4b013c31f027663504e4c5409b988011b018820802a03b403c054804409a008008a008024402009718f01353140120010023c02009830e012831b026662a0488c4008100d81320150132011023802000f002008d0080260c3804b4c64090988009800881160100108010040007007f00e020001c01ec02009730e012d496025832a03fc05404a807407a00e008200803f806803c804012a61e01fa02801e002083b80a007700820ec02801d802083a80a007500820e801c01d002009430e0127499024c931049525884a007507200e012801101c8020020002007100800e001001bc020091a4c4122496024262003f003c049804406c008007e00804d1872098b0e012f496025663204a4c5609218a8120310020602b03ec054076007c09200880d6010011001201f0020114014022001c044c06888700a010e00e022e02804340380350c7010c00e02266344438c5008ca4b0118315022e62001a402201e8020114496022662a0448c40034004403c004022092c043cc400870ca810d18a021803500ec01008f30e011d49b023892c046c6820338c7403a18a0234036045806808a80a8111014021601c42e0c6803100410b43140202040018402003000400fd02000bc01003f006802c004109c18e2128628019002083b8ca107318e020001c03f926008130e010149601fe33203f463a8390c700fc18a0212f440421870083a508106314a1626280414c40082010810302081f604003ac03c0318044057008007200803e127807898d00f649801e634003c526807780c00f97a201eec4203d587007a24c40f249601e064203b8c6c07681080ec02081d603600e001001b80d00e0620014e04003a404806c30e00e7498819e631031cc4005c0cd80b018a00c40360398052072809803000401c663c029006803000a00dd31801ba92c0308c5205798800dc18e81b6314029805401700200e161c01c092c037cc6406f18c40da318018a62003046520570c500a5015005a008023006806c30e00d7312818862002b462805180d809801a811603400b001006a18c00cd31201a894003392600698cd006818e0144040034587804501000cd18e019a630033d87006724c80c94960158620033066c05080d809701a811003400ac01004380a008601401949400324c4804280d008300e0104028031d25806318d80c5315018862002d063c0558c500a0015012c029020405002f80780c23180180028030526805f80f009e01a017a02802ec06805e30f00780200174030017805002e80a005c014016e01c01d006802d807007301400b401002cc06805c30e00b6498816a92c02d062804e00d809401a80e403402c804c033007405900e005400802bc66003780a006e01400da01c02c125805718a80ad310015831902ac62804d80a809301480d8028016003c014802006a018014c3300274c6005430e00a7496014a62a0290c5205198800a21928142319028062804f80c809e014813801e026c010032807009961c013092c025cc4a04b1880095199012832a024c62803200a803500401000300244038046a4b0089192810831401dc0540478078070004011a92c02306320410c5007f01300de0080225258043188007d19300dc314021cc680430c60084310010632a020862803e006807300900da00801f802004024b007f31000fa31901f062803d807807949800ee92c01d8c4c03a989407431000e600801c4c4a038188006f18a00dc00d01b401004824b408e4960116620022863e0440c6408518a810231401e804c03c007c07200f00d800801a868003480d006800e00ca03401940380330ca006402000ba028416803802d004005d49600b8625016cc4082d0c5005a00400c4c38018525803018d805f18a00bc01d016403802c00200e861c81c8c38038926e06ca4d80d649601aa6370348c6606818ac0cb3128190621030cc4005f0cdc0b9195816232a02a862805480dc09a01b012403501ac06803380cc06301580ae02a00d0012014002003300800a803400c802001b804004c496009262a011cc4002900d40360088062010014127801100a0030008008603400bc020016804004c61e008403400b0020024b0f004001a205401c00a8020023a4f003f014005201000d4020009a4c801e49600866350108c400208c9804018f007e31400f405001e007003b008205431c00dc06801b30f003501a006263000b8648019a4d4032499006092c00bcc6a01698a802c310005631900a803c014802005562080a6c3e0145878027b0e004e4a0809a936012d2580251904048315008c620011406c02200d403e01a007403200e405401c007803400880500100095260012b100024314004492c0084c5400b188000d18f0010314006126800aa4b001e319003a62500306540038c5001349e003292c0060c400088c7400618a002c93200552580028c5001349e0022628003d260006a4c800c49600166250028c4000418c8007310000c31e001462801324dc0234998040932007d25a00e24b001b31b803462b005cc5400a188001219b802032b003863e0048c7800418a0336c3906598700c7a4dc18449b02fc92c05ccc6e0b298ac14d315028462004d806e08f80d410a01981f402b03a803e02b0044027004800600812ed87225ab0e149449ba8409364f2d25824a18dc42031b07d062b0f2cc401cf8cdc37719a86ac3334ab06561560c7c21018a833c3144008054001007899f7a29332f4465cd886c7cb1098a561c12e694323e528446124dc8a549610ec6432110c8240e98fd76e31b8edc62b1b40c4232d98834be19b497c32a52f806c25f00a8001008000003f 19 6 13 12 2 6
def s18Data : (Nat → Nat × Nat) := fun i => decodeNode 12 25 0xc6d3426319a07a2800b0f267926533463599a31b4cd98ce669e880032519746214ca9932658c6332b2509747a24ba313e5d18872e8f44990620cba193e5d12b1314c4098c3204c50072628c972e92509753214ba99065d5e89304c389820144c180da608c812ea6209751a04bf00425f803d2eaf4497619acbb0ca65d86292ec0349770144bb804a5d80392ea6499744a1800a4da5bcc532de640970312cb7bd163e926f2d062b96849a4b498a25a8c992d26279687a247d3d165998711f52509607a24b030e25800392c26499604a1c7d494256de892b601c95c324cada4de3e98872aac3f95561ccaabd125598712aa9368fa7a2ca4bd125252692a2c399497a24a724d65398712926439494a64a50072528c7f2929358fa7a24a28072518c7b28a9379364964a118a650926726cc4293d61f49e98a64f4c4b27a92d93661cc9bb0e24dcc5726e934938313c9ba4b24d92691f4f4492f61c497a4da4bde8926092c93049a497990e3ea4a11f6f448fb62147db1063ede8924a93492861f492b0e2494c8524ac408fb49a491a53a3ed88124294d8fb4a048f98da3ecc6b1f6f4491561c48aa4da45525922a93c918320c8a807245805522a6348fb49a48998823ed88121c33490e49a487804243803d1f6f448fc61c47e24da3f126b1f8c38905314483a4ca41525920a9348fc49a48199063f06531f862890018a47e24d23f40511fa0128fc00e47d98fe3e92840032518c301a47bb1263d4c6b1eb2508c37a7c61c9423bde891de01c8f0324c77bd3a30d8711da6358e9496c7524b23a8c691d2f488c39284729932398c7b1caf448c392846ebd123758711ba9428dd61c46f24b23792811ba94e8c392a46d990e30e4a119ec408d8627467a532358c9d19ef448d4326467bd123412691a29428d000e46798f630e4a1188c4e8c4320465993a311e911923358c47a24628cd231868518a0348c4021461a4dc0052911806258c061cc5324f62ed2631766298bb313c5db0e229a4a116a93c8b861c45a80722d8c9316a9378a67a2c573d122b926116292c8ae00e45798fe2b926d14c9308ac61cc53b0f22a92631506298a861c453a4b22992580020348a4928c3bb13626d2991400288a001b44da506270c8113a02a89c01a44dc9421dcc63132f448774a7c3b8072258ca912a94387792844380a2249e8910e01c890324447a4d621d87111892c88c49a443a4d2220c5111201c888325443a50a1de4a1102f4488100e441992a204c931029418777a643f25321f926f0eef4487861c43c24da1e126b0f092c87849643b990c00526b0de63686f19443900a21c806d0de02a87001a437bd1611526f0be63785f31b42f98a61906550c832986401b43200721980550c802886401b42f8cae18003b0c202a86001a42fbd121140690baf4485c4a1c22c9421400690b2f4a85031e42bbd12140c850a001c85431ec280cd21440690a204285049bc2280a213987308c93c84c3154248072128055092c3884661c423a4b211925908a641001621c0f30e210987103c64083f02041fc9420f587107a94d81e7a241ab10a0d587106a942835326c1a80a20d806d06a63681e61c411a4de08d25b04692c83049641199020b403905a62782361c41224b2090c4104802a82400f41224b209462904a01c82401541198d207926f03e92c82049640f8072078c7e002c3c81b31e40dc945dbde9302af4881861f40a9906054c7d02b25076f014409b152049e9eedf2508037a240180a2039895006c498037a2403a4d601d25900e01c808015403b12200d29100893c8044a7401bd39dbe4a0ffcc3d7fe7a23ffb0f1ff9e88edec4f76f7ac3fca531fe4050ff2c4b76f92a3fbb10ddbe4a0fde0347f47a53f7b121fc0050fe2c3c7f04a73f7b0f5dbdeb0fd6c4c7ec61e3f5b0e5dbde88fcac4e7e56213f2b0e1f9529cfcac3876f9283e424c1f89e88f909487e06213e43105f21e88fb4c387da49f3ed24f5f69880f909307d861c3e42501f5927af90c487d249e3e9a501f49262f909347d04963e43101f34c68f9a64a7c84983e59901f24038f926497c84a73b7c941ef1290f8af4e7bc7a23de2521f0989cf7892c7bc00e3df98f5ef0068f7a0427bc4a13b7993ddbe4a0f5cf447ae4a43dbb109eb9882f5c9307b461c3d724f5eb9262f5c92c7ae4a03d798d9eb8c9cedf2507a761e3d5bd11e9d87af4ec387a74a13d39935dbcc68f480347a47a2bc298d9e7c650f400287a001b3cfbd11e15e88f3493179a61c3cda4c1e69870f0a9377857a23cba4c5e15898f269407944983c9a4b5e15870f1c94278e4963c71909e39258f0af447860143c5b0f9e19870f0c6207860143c380d9e18c6cf0a64c76f4ac3bfb0f1e08c98efe63477f00e3bf992ddbd280ef663477c32c3bd990ddbe4a0ee092c7703273b83d11dc5884ee2c387713103b880a1dc806cee26347703213b798ac005e9eda2f4d6d192c3b4a501da4c80ed2f4b6d149a3b3a509d90c82ec86407647a53689905d89e90da325875f62a3afbd15b44068ebac497530143ad80d9d69890ea6c4875761e3aba4c9d4d890eaa6357533193a9bd11b4529eda26407507a53a6b121d39e88e9a94d6d192c3a34951d192b0e8c63474700e3a39921d19286da2f4d7307a4b983d11cc189ae60c387304a6b982531cf926ce6094c73c49ab982505ce127ae7092c73849a39818a1cd8c84e6093473131439898a1cc8038e6263e7304a1368c951ca1eb0e5063472c7a43941901ca4038e5263c72849bb68b135c70c68e4ac4a71c31ab91b121c71290e42c3871c4a6b8e24d9c71890e3a92c71c496368bd61c68c86da2c4e71161c3889935c44c50e2a63671132638998d5c44c40e226426d17a538500d1c39e88e14f4870c4a6b8524b1c28c82da263470861fb7b80a1c19872deec48704321b7bb0f9c01268e02c3d700320b7bbd21bf4c98dfa6376f762637d98adbdcc82df06206f831037b9901b45298de46586f231a3790071bc8c7eda292c6e732737398a9b9d258dd46206ea0083758079ba8c50dce6206e800e37398f9b44c98dcb2546e14ac3709931b88c98dc262b6d17a6b693d29b49890dbaf446d2626b6924f1b69884da49306d861c36924c5b48c9cda49346d432136918d9b48c54da2621001928367b10d971e9cd92f4c6c931ab64b0e1b28c68d92c3f65c61c36098ddb05870d846296c231036198a1b08c6cd82c3e65c4a435fbd39af0050d7a94a6bc61cb2e00a1ae927ed5e92c6b300e35b80a9accc40d6801e6b4014359a4f9abd27cd609306b0313357b0e1971890d4ec416a761f353a521aa5278d52c386a74a0b53990d971e9cd3af4a69d7a234ea4d1a89894d3ac3869d49ab4eb0f1a78c9cd3a63765c621b413d31a6987ed04c3968261c341250da09258d0464368231bb4118ada09258d2064269031534130e1a31258d1864268c314b4118dda0d280d12633683315b41989da0cc42d0692c68431034198a1a08c6ccb8f4a6757a233ab1399d4068cfac4a67562133ab0f19d5870cea63467832133a80a19d806ccea62b65c4a1b2eb1319c4c50ce293f65d49633718a99b927ccba63c66c496b2e98f99a0c62cd062566849632ea521998c86cba62b65d61c3309891988c40cc262a65d49f32f24b1978c40cba62065c3100008ca1968662cb2f454bf61eb2a0cd5950650caa3336547a225f98a194a4a0c98f4464c19a3268ca1934020c9a34964c621a5f98a1929e8ac846296487a232130e1908668c863286430083218cfd90988497ec3c6407a2b1e30f58f466ac7af4463c61c25fbd158b0652c72f4462c621b163d118d9870c58f4863419bb163d118b587ac5ac3862d4a1316b0f18b8052c5a03662c49b25fc941895e88c4ac42625620b12b0e189526cc4a3434bf49a31100d1889e8ac2893661d19b30e98a187806cc3af446147a230db0e1851e88c2a02861861f30ab0e185406cc2a9366141a0a5fbd117f5884bfa64d5fd1a12feb0e183126cc1803660c1a02feb0e181d26cc0e92c6070153038cd17f5870c0292c60131b3008d05804054c023285fd61c2ff24d97f8020bfa33f4bf9282fa3d117d189cbe834e5f41a6afa3d117d5870bea34c5f419ba5f8cc17c9e8ab02c3d5ee19aaf70cc97b9e88b0201c5ec4a42f5b10d605e88bc0c385e000e2f3a4f978127abc0c385e1314af0988178403cbc293c5e06212c0bd11775262bbac385814a1ac0b131760c80bb001c5d849fac0bd2175926eb02f445d00142e9b0f9741278ba26425d0498ac0b131735260b9a92d58161c2e4250972126cb9092c5c84962c0bd1170d870b866205c301b2e198d9604686b02f445b761c2db98f16f926cb6e9355b74962db98c56dcc4ab6e6205b71952db8d09605e88b62c385b1498ad8a4b16c4c6cb623415811942d700a16b9872b2a32a5aa00e2d580a96a9870b2ac385a7312ad3a4b1654c56b2ac385a4312acaa501684c48b426215954962ce98d9674c40b3a62059561c2cb0071669264b2c92c59618a2cb00a9658654b2a3405813262c80d01640650b2001059019fac098d1630650b1a34c58c19bac0bd11609870b049425823102c130e160d258b063145830152c18ca160866cb0231d4bf7a6aac0d015f9e94ab034157c7a42ac31215e9e88ab0c4d5586212ac3d215d9870ab0f4857449b2ac0d09560682ab094156e4962b718a95b8680ab03345691942b48c715a4020ad233e55819b2ac0d01599e90ac834056418eaac310556587cab293c56061c2aca505564c60aba9365594962ac9895564654ab231c55818aa5fb10d4f9e98aa893455461fa9f30e154526caa2c3e53e61ca9f24f9535262a9ac3853e6242a5a50d4f926ea7cc385474962a3a4d94f987ca88c3854449629f30f94fd870a7e92c53f01529f98a94f862897ef45520014a9dbd11480086a40f44538020a9000a14d4038a6a03f5207a229418814a0084a5004152861c2970c514b8080a5004052c014a9430e14a4628a52028528008a903d21490080a48010524004a9030f9485870a4200852001b25f809547987298093151a014a8d009d469870980f4451561c28a807145807aa2a9374c061ca87b0e143d258a1e01c510019a87a4d9301260a1ac39509498a8500a5429870a1292c4c07a2281b0e140d26ca0693550349628180dd3018729fa02a50061c27eb0e13f92589fa0354c061c27a0d053d006c9e892c4f801a27a24b13d4c409ea01c4f4019a603d113ad8709d69424eb02127581053ad8709d892c4ec02027580ad3018829ac0344e861f26b00d53998789ac93c4e461c26b250535926c9acc3c4e049626b00d935806a9ac6354db31026d80d13580509b00104d801926b00a93580129809374c162026918a134926698292c4cf315267a4c930525a9826324cb312a65a4b13052789926374c1315a60a4b1314c4098a62a4c149926124b1308c409820084c000e25f80a800465497a3254bc61c80124c12e8c4c96c3294b619525b8c9d2d9870004f4549549b2588d012c864a962f4449561c24aa50d25526e92ac384ac49aa4a8d0d254c9894c9344a819a253004129867e92af4449619b24b0cd525987093e92c49f01524f8cd125862892c03449c00924b30e125c05292e01d49700424b804125867a92a6370023152480c7524066892231949061ca1098ad22463e91262848a18e2458d01228636912c3842161ca43a4b1085e88902c38481496240804120867a9026374217a223e30e11f00208fa33d47c315a10a4dd1d92668ec92d47661c23ba4b11d8c54842c3946a61c23518a11c925a8d4c3846f314a37a4b11a866e8d464046b0082358ccd1a8c52842c384660082338cc5198c568ae62046318ea31989d15d26c8bc93245e18ea2f0c65178c428ae92d45849622c0c7d160c508b231b45831022b98a10858708a092c45031522830e1144c408a262845019ba10bd1108987084493642249aa1130e1118c508929324464962230cd911926884462844432121124d1108c828446344401952110ca508987086e92c43731521b98810dcc6087233543700f21b8ca1088c5086a31442249a21900a10c8024844c3842349621198a908cc5284692c42918e21598990a4c408526284233142138cd508c03a84631c42400421180410886668426360027a29f480a107927a83832941c7a21f4b10cfa5e8882cc3841600820b8cf50598847d292c414194a081885044c4082232841061e1f4bd1103068081a33140c61c1f4bd1101187080892c40431b20224b1014c4080a6344043211f4bd2100866e7d2f443f349a1ffa508fccc807fa3423f361c1fd8d00fcd8707e86283f831b1fa00d4fd003a7e80083f40081f98cc4fa5e887d4c3d3ea61c1f52508fa86687da3423ea61e1f580a4fa806c7d262b00231e1f30c64f9925a7986313e13129f08c74f846367c292c3cc7a21ed98c0f792587b60103dc19e9ed98acf318727a8c383d43121eb9880f500207aa3333d43151e61890f4925a79a9303d03129e70c74f3925879a6203cc31000100a0f29e8a7409413c43201e380a8f10c6a78a0283c47a21d00c94f098707406433a00081df8d20ef8c6e740f443b000e1ddb0e0ec002077233c3b83149d824b0ed4c4076a6283b03141d88c70ec802076233e3b031b1d03d10ea98707540103ac19f1d50cf4ea8c6a740c403a73201d398ace8187074292c3a13151d098a4e84c407426203a019b80118a4e6865473401c39c0151cd00a0e698726f062b3901959c80ca8e4063a72601e39300e9c980a8e4003e72202839061c1bc00a0e3987071a6373787a21c100a0e2987c70433038861c1c10cd8e0802070a3313820141c180d8e08c566f001c3804969bc98c0df863c6f801e37c4961bca4b0de8c406f262037819a80124dcd5d2586ea92c35719a1b900d0dc9e886e092c3703209abb0e0da526c6d292c36931b1b48d04da40546d232a3574961ae18acd70c426b86203643101ae0cd0d840206c231b35c4961ae9880d746286ba01e35c1941ab98acd60c406b26203580081ab8ccc0092606a83303547a2956b0f4d398786a293234e19a9a70cc8d39e8855a01c34c4a41a5b10cab5e8867ac3833d00e1a3a4f8cf527a67ac383413149a09880d0403c68293c33d31e19f18c0cf8c8467ac422ad7a219c24c4ce187067293033861c156a50cab589866664033300e199a4fcab5e906629372ad7a219480a0cb987c65293c32a00e195a4c0ca8c846529312ad626192a500c9926064a92d2ad61c18fa508c7d26c63e92c31f32118fa4b0ab5e8860462431c61c18118f0c6926c60493530261c18a24b0c50c6462863131449a1811890c4925860463431031898124f0c30c6061a63430c31298118a0c28c406049343071941838cf8c08c4860a3343030081818cf4c08c8455af442f731e17fb108bdd8705ee63c2fc4a117b9880bdc0205f23312f701b17b98d8ab468655af442e961c17498f0bc926c5d29352e9312177a4b0ba4c625d26252e931017498d0ba86545d23422ad7a217124c0b998705c49312e249617118d8b8868255a3282df01416fb0e4b086545b601c2dc01516db0e0b098705ac6252d649616b9890b5925858462b2c261c1699894b0928059e6342d03121679884b092585946362ca3101650cd8b28c40584c382c300e163a4c8b0d2585863142c30151618ca8b0868055a64c2bc49815f8d00af06505780102bc19f95698d0ae065057234c2b819b956bd10ab8c4055c3422ae61c157a4d8abd25855e3142af0151578ca0ab866c55a31f002621908b104845e9854e6342a719a153b0fc844c5054a6362a219a9510cd0a8987c4223352a061e108bd30a7529053ac3921101414da4f4a4805453293c29249e14b24c0a58c4c52493c2941949490c98a4987042264321119a147b0f8a3127851ac3828c320908bd30a15e9050a64c2851941430040a1867850a637211620937b0f49bd8704de94126f49613799049bcc804fa62a26f32013d98a49bcc6a4ee63127731013b98a09bc6384ea33626f3141380c709c06384e201027019913798d8845e904cec4c267194135b0f099c6684d001026819813398ac8452824b632826449f12d8ca49892784b663c26049612d990496cc544b693c25c31012d98808458984b23372114a112824b09406824a031c2541951280d009486524a031425019b108b0f892405049ac3824961e1259904924c40492335211194123a4cc8d803848a92d23649e1218cdc8d926447e62824049891f8cd48d987847834023c19591b25008e863e46c33523718a11b8c508d86684226402311a61188ca08c40204623332113101138d0889c63c44e62022a18a11500488a863844e3142280081138cc884468044af482213261108d0088868044231f21162090930f884927843ac382124a090918c086926c424624218496109189484868442462821419b1090ca884863c4223150027a2107a4dc67d884412c40209194904a4b082865041293319f4961008cac80525840431d20218a1018c7080865440293219f31e0ffb1087f00383fa63e1fc4968cf80707e8c663e26201f500f0fa8c507d80383ea6321f13190f918907c86343e292c19f49e0f4a4d47a52643d263c1eb3180f5a4b07a4c6a3d233719f6210efb0f877d8703be6281e449f0efa4b077cc523be9301e01a10ef8cac67d26e388c401dc4998e224b47112583886371c43100e20cdc71065638831f1c43100e90cd874863c38892c1ce3100e70cd873863a38832b1c531a0e58c9c71463e38a31b1c518a8e2988071862838a31c1c41950cfb0f86e18703709421b80140dfa4f86e126c3709301b84960dc0ca06e866c37002a1b818f8cf98dc68128036831c1b43198d018806c463c3626321a01980d798846806643563251ab18c8d59880680c783523371a018f8d024b069063034a3141a418f0d018c8684c403423141a018a0cf8c5000803833a02519c61c801a4c465c05232e01c1980138cbb0e000c63832af4419061c0c800a064403832203d19049b8018c7063987230a31d18c61c0c2a4b06140783126371850140c3007061806630a9360034980c1b0e45fd26230002918061c0bfa4b000de882e8c3817449b0ba24d45d18702f092c17849a0ba24b05d00682ea03d17431b801a4f05c9e882cc03c1706210b330f45980522dac3c1666200b5b0e05992842cc6421660200b380c4598c56006c3914e3190b1007458987029c03c16049b8a7007057926629c62015a00f0ad007456926229cc4015749e0aba4b45398702a89351544960a730f054805629c33414f0200a7809c538c5400692d1433128a5007452925828662b14361c0a31880518c5428692c1443100a1988000de8826ec3813749b09ba4d44dd25826e63e13731a89ba4f04e8c5426ec3c13831009b80dc00cc5026ac3912031509900a84c9870240c3813049609030e04b125825832a12c31909030f04a8c56240c38125499092a4c449525824a62a120498890a4b0484c4024262012001a801b0e042d26c21692c10b1a088580d842d25822e62a11731008b80d042c05421692c112315089188044805021692c10c3100860ca843062821803510c00e08580cc00de881f6c380fb4a107d98a43ecc401f60420fb02087db0e03f12581f801c10019907e24c03f863a1f83140fc02007d80ac00de881d693c0f8621075a4c03d98701d69310eb1a0079a4b03ad2681e26420eb01807798d83ac0841d60410eb01b075807c00c0481d2c3905749887280a439404c1cac3805731e071a4dc15d8701b492c0da31906d18c43692581b631d0db18a06d98c036926c0aec380d731286ba4b015cc6e0ae9400d319a06998cc15d8781a262b05761c06624c8330c6019a3360cc31282ba500324c4819262105749606218d8310c541886200c431002b98c030926817e0280c001e05f8cdc15c05017ac3c0ba01a05d80c02e86560aec380b200e05ba4c42c92581643140b201a05980982c86540ae92c0ab19805798a82acc401563190ab18a0558c5015c06e0aec3809b49604d8cc0298c5413662909b31004d8c9426c63213631409b01904d80a426cc6013a01e09b00404d80d815d87012692c093312849988024c66412632a09318a04980d415c03812292d06c00f047a4b01b125811831908c3100360c7c1b125811231906c31a0430c6021862a0d86200821950410c502086280d892c07b31003d80401f86320f631407b00f03d80981b12600f201f06c49603998981ccc4a0e662007300403980781b0c4a0da62006d18a03680341b40100da00806c01a02b8d001a00680d001c06801982b8ca01900380ca04006401582bb0e01612580b063605818a02c00741612580b462505a31002d00201680380b000805801502b804400d88205003405461f01400d414987805093c05061c01425040a126c050c3c04c49601419040a187809262a02849e02398800a006c05003502831a81f98800fc64c07e31e03f18a01f80d00a005007601c03b00801d80c80a005405001e02801a01bb0f00d406806a01102849a814a4c80a4c6006292c02931a8148c900b8c5405262002918c81480780a4010052010028004801a4dc01188004862802449980224b0084c5404293200449680218c8074c4a03a92c00431b80218ac01125803062001831500224c805525802a62000449e0098cdc010c5002232b0044980078c7c01126401492c00a312805188002863c0086320053100028c7801462800a314004004001807800802000203f000 i
def s18Tags := dagTraceTags s18Mask 55 (dagTagBases s18StockWords 0xff03e001f007c000003f001c007c000001e0070007ffe00000000000003fffe00200000000003fff 0x318e0839845c91388b0c29c415d0238d14315c197031879e11cd0934000208208a00204202080000201 55) 10 s18Data
def s18States := dagTrace s18Mask s18StockWords 10 s18Data
def s18Move0Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be709398d5a909398a320820 5 i.val)
def s18Move0Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be709398d5a909398a320820 5 i.val)
def s18Move1Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307b9ac594831014941c26 5 i.val)
def s18Move1Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307b9ac594831014941c26 5 i.val)
def s18Move2Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be709398d594641014849c26 5 i.val)
def s18Move2Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be709398d594641014849c26 5 i.val)
def s18MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := [([([(0x114ce7, 0), (0x1108, 1), (0x20000, 2), (0x8000, 3)], [(0x2210, 1), (0x80000, 2), (0x40000, 3)])], s18Move0Map, s18Move0Inverse), ([([(0x1ff802, 0), (0x3c, 5), (0x1, 6)], [(0x780, 5), (0x40, 6)])], s18Move1Map, s18Move1Inverse), ([([(0x114802, 0), (0x1000, 1), (0x20000, 2), (0x8000, 3), (0x10, 4), (0x24, 5), (0x9, 6)], [(0x2000, 1), (0x80000, 2), (0x40000, 3), (0x100, 4), (0x480, 5), (0x240, 6)])], s18Move2Map, s18Move2Inverse)]
def s18Moves := dagMoves s18MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Autos : DagMovesOK s18Mask s18Goal 21 s18Moves := dagMovesOfCheck (by decide +kernel)
def s18Check := dagCheckNode s18Mask s18Goal s18Chart (dagKnownCloses s18Goal s18Cuts) 2466 s18States s18Moves s18Links s18Sample s18Tags
def s18RootAt (token : Nat) : Bool :=
  let s := rootState s18StockWords 10 token
  !dagAllowedRoot s18Witnesses s.2.1 || dagLocal s18Mask s18Goal s18Chart (dagKnownCloses s18Goal s18Cuts) s ||
  dagRef 2466 s18States s18Moves s18Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18RootBlock0 : treeBlock 0 64 s18RootAt = true := by decide +kernel
theorem s18Roots : dagCheckRoots s18Mask s18Goal s18Chart (dagKnownCloses s18Goal s18Cuts) s18Witnesses (dagRef 2466 s18States s18Moves s18Links 0) s18StockWords 10 = true := s18RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block0 : treeBlock 0 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block16 : treeBlock 16 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block32 : treeBlock 32 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block48 : treeBlock 48 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block64 : treeBlock 64 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block80 : treeBlock 80 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block96 : treeBlock 96 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block112 : treeBlock 112 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block128 : treeBlock 128 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block144 : treeBlock 144 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block160 : treeBlock 160 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block176 : treeBlock 176 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block192 : treeBlock 192 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block208 : treeBlock 208 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block224 : treeBlock 224 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block240 : treeBlock 240 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block256 : treeBlock 256 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block272 : treeBlock 272 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block288 : treeBlock 288 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block304 : treeBlock 304 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block320 : treeBlock 320 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block336 : treeBlock 336 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block352 : treeBlock 352 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block368 : treeBlock 368 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block384 : treeBlock 384 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block400 : treeBlock 400 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block416 : treeBlock 416 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block432 : treeBlock 432 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block448 : treeBlock 448 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block464 : treeBlock 464 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block480 : treeBlock 480 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block496 : treeBlock 496 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block512 : treeBlock 512 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block528 : treeBlock 528 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block544 : treeBlock 544 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block560 : treeBlock 560 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block576 : treeBlock 576 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block592 : treeBlock 592 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block608 : treeBlock 608 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block624 : treeBlock 624 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block640 : treeBlock 640 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block656 : treeBlock 656 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block672 : treeBlock 672 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block688 : treeBlock 688 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block704 : treeBlock 704 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block720 : treeBlock 720 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block736 : treeBlock 736 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block752 : treeBlock 752 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block768 : treeBlock 768 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block784 : treeBlock 784 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block800 : treeBlock 800 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block816 : treeBlock 816 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block832 : treeBlock 832 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block848 : treeBlock 848 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block864 : treeBlock 864 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block880 : treeBlock 880 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block896 : treeBlock 896 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block912 : treeBlock 912 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block928 : treeBlock 928 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block944 : treeBlock 944 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block960 : treeBlock 960 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block976 : treeBlock 976 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block992 : treeBlock 992 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1008 : treeBlock 1008 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1024 : treeBlock 1024 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1040 : treeBlock 1040 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1056 : treeBlock 1056 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1072 : treeBlock 1072 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1088 : treeBlock 1088 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1104 : treeBlock 1104 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1120 : treeBlock 1120 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1136 : treeBlock 1136 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1152 : treeBlock 1152 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1168 : treeBlock 1168 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1184 : treeBlock 1184 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1200 : treeBlock 1200 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1216 : treeBlock 1216 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1232 : treeBlock 1232 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1248 : treeBlock 1248 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1264 : treeBlock 1264 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1280 : treeBlock 1280 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1296 : treeBlock 1296 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1312 : treeBlock 1312 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1328 : treeBlock 1328 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1344 : treeBlock 1344 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1360 : treeBlock 1360 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1376 : treeBlock 1376 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1392 : treeBlock 1392 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1408 : treeBlock 1408 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1424 : treeBlock 1424 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1440 : treeBlock 1440 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1456 : treeBlock 1456 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1472 : treeBlock 1472 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1488 : treeBlock 1488 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1504 : treeBlock 1504 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1520 : treeBlock 1520 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1536 : treeBlock 1536 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1552 : treeBlock 1552 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1568 : treeBlock 1568 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1584 : treeBlock 1584 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1600 : treeBlock 1600 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1616 : treeBlock 1616 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1632 : treeBlock 1632 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1648 : treeBlock 1648 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1664 : treeBlock 1664 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1680 : treeBlock 1680 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1696 : treeBlock 1696 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1712 : treeBlock 1712 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1728 : treeBlock 1728 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1744 : treeBlock 1744 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1760 : treeBlock 1760 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1776 : treeBlock 1776 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1792 : treeBlock 1792 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1808 : treeBlock 1808 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1824 : treeBlock 1824 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1840 : treeBlock 1840 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1856 : treeBlock 1856 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1872 : treeBlock 1872 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1888 : treeBlock 1888 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1904 : treeBlock 1904 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1920 : treeBlock 1920 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1936 : treeBlock 1936 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1952 : treeBlock 1952 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1968 : treeBlock 1968 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1984 : treeBlock 1984 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2000 : treeBlock 2000 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2016 : treeBlock 2016 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2032 : treeBlock 2032 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2048 : treeBlock 2048 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2064 : treeBlock 2064 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2080 : treeBlock 2080 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2096 : treeBlock 2096 14 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2110 : treeBlock 2110 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2126 : treeBlock 2126 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2142 : treeBlock 2142 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2158 : treeBlock 2158 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2174 : treeBlock 2174 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2190 : treeBlock 2190 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2206 : treeBlock 2206 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2222 : treeBlock 2222 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2238 : treeBlock 2238 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2254 : treeBlock 2254 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2270 : treeBlock 2270 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2286 : treeBlock 2286 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2302 : treeBlock 2302 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2318 : treeBlock 2318 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2334 : treeBlock 2334 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2350 : treeBlock 2350 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2366 : treeBlock 2366 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2382 : treeBlock 2382 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2398 : treeBlock 2398 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2414 : treeBlock 2414 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2430 : treeBlock 2430 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2446 : treeBlock 2446 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2462 : treeBlock 2462 4 s18Check = true := by decide +kernel
theorem s18Verified : treeBlock 0 2466 s18Check = true := (@treeBlock_merge 0 1232 1234 s18Check (@treeBlock_merge 0 608 624 s18Check (@treeBlock_merge 0 304 304 s18Check (@treeBlock_merge 0 144 160 s18Check (@treeBlock_merge 0 64 80 s18Check (@treeBlock_merge 0 32 32 s18Check (@treeBlock_merge 0 16 16 s18Check s18Block0 s18Block16) (@treeBlock_merge 32 16 16 s18Check s18Block32 s18Block48)) (@treeBlock_merge 64 32 48 s18Check (@treeBlock_merge 64 16 16 s18Check s18Block64 s18Block80) (@treeBlock_merge 96 16 32 s18Check s18Block96 (@treeBlock_merge 112 16 16 s18Check s18Block112 s18Block128)))) (@treeBlock_merge 144 80 80 s18Check (@treeBlock_merge 144 32 48 s18Check (@treeBlock_merge 144 16 16 s18Check s18Block144 s18Block160) (@treeBlock_merge 176 16 32 s18Check s18Block176 (@treeBlock_merge 192 16 16 s18Check s18Block192 s18Block208))) (@treeBlock_merge 224 32 48 s18Check (@treeBlock_merge 224 16 16 s18Check s18Block224 s18Block240) (@treeBlock_merge 256 16 32 s18Check s18Block256 (@treeBlock_merge 272 16 16 s18Check s18Block272 s18Block288))))) (@treeBlock_merge 304 144 160 s18Check (@treeBlock_merge 304 64 80 s18Check (@treeBlock_merge 304 32 32 s18Check (@treeBlock_merge 304 16 16 s18Check s18Block304 s18Block320) (@treeBlock_merge 336 16 16 s18Check s18Block336 s18Block352)) (@treeBlock_merge 368 32 48 s18Check (@treeBlock_merge 368 16 16 s18Check s18Block368 s18Block384) (@treeBlock_merge 400 16 32 s18Check s18Block400 (@treeBlock_merge 416 16 16 s18Check s18Block416 s18Block432)))) (@treeBlock_merge 448 80 80 s18Check (@treeBlock_merge 448 32 48 s18Check (@treeBlock_merge 448 16 16 s18Check s18Block448 s18Block464) (@treeBlock_merge 480 16 32 s18Check s18Block480 (@treeBlock_merge 496 16 16 s18Check s18Block496 s18Block512))) (@treeBlock_merge 528 32 48 s18Check (@treeBlock_merge 528 16 16 s18Check s18Block528 s18Block544) (@treeBlock_merge 560 16 32 s18Check s18Block560 (@treeBlock_merge 576 16 16 s18Check s18Block576 s18Block592)))))) (@treeBlock_merge 608 304 320 s18Check (@treeBlock_merge 608 144 160 s18Check (@treeBlock_merge 608 64 80 s18Check (@treeBlock_merge 608 32 32 s18Check (@treeBlock_merge 608 16 16 s18Check s18Block608 s18Block624) (@treeBlock_merge 640 16 16 s18Check s18Block640 s18Block656)) (@treeBlock_merge 672 32 48 s18Check (@treeBlock_merge 672 16 16 s18Check s18Block672 s18Block688) (@treeBlock_merge 704 16 32 s18Check s18Block704 (@treeBlock_merge 720 16 16 s18Check s18Block720 s18Block736)))) (@treeBlock_merge 752 80 80 s18Check (@treeBlock_merge 752 32 48 s18Check (@treeBlock_merge 752 16 16 s18Check s18Block752 s18Block768) (@treeBlock_merge 784 16 32 s18Check s18Block784 (@treeBlock_merge 800 16 16 s18Check s18Block800 s18Block816))) (@treeBlock_merge 832 32 48 s18Check (@treeBlock_merge 832 16 16 s18Check s18Block832 s18Block848) (@treeBlock_merge 864 16 32 s18Check s18Block864 (@treeBlock_merge 880 16 16 s18Check s18Block880 s18Block896))))) (@treeBlock_merge 912 160 160 s18Check (@treeBlock_merge 912 80 80 s18Check (@treeBlock_merge 912 32 48 s18Check (@treeBlock_merge 912 16 16 s18Check s18Block912 s18Block928) (@treeBlock_merge 944 16 32 s18Check s18Block944 (@treeBlock_merge 960 16 16 s18Check s18Block960 s18Block976))) (@treeBlock_merge 992 32 48 s18Check (@treeBlock_merge 992 16 16 s18Check s18Block992 s18Block1008) (@treeBlock_merge 1024 16 32 s18Check s18Block1024 (@treeBlock_merge 1040 16 16 s18Check s18Block1040 s18Block1056)))) (@treeBlock_merge 1072 80 80 s18Check (@treeBlock_merge 1072 32 48 s18Check (@treeBlock_merge 1072 16 16 s18Check s18Block1072 s18Block1088) (@treeBlock_merge 1104 16 32 s18Check s18Block1104 (@treeBlock_merge 1120 16 16 s18Check s18Block1120 s18Block1136))) (@treeBlock_merge 1152 32 48 s18Check (@treeBlock_merge 1152 16 16 s18Check s18Block1152 s18Block1168) (@treeBlock_merge 1184 16 32 s18Check s18Block1184 (@treeBlock_merge 1200 16 16 s18Check s18Block1200 s18Block1216))))))) (@treeBlock_merge 1232 624 610 s18Check (@treeBlock_merge 1232 304 320 s18Check (@treeBlock_merge 1232 144 160 s18Check (@treeBlock_merge 1232 64 80 s18Check (@treeBlock_merge 1232 32 32 s18Check (@treeBlock_merge 1232 16 16 s18Check s18Block1232 s18Block1248) (@treeBlock_merge 1264 16 16 s18Check s18Block1264 s18Block1280)) (@treeBlock_merge 1296 32 48 s18Check (@treeBlock_merge 1296 16 16 s18Check s18Block1296 s18Block1312) (@treeBlock_merge 1328 16 32 s18Check s18Block1328 (@treeBlock_merge 1344 16 16 s18Check s18Block1344 s18Block1360)))) (@treeBlock_merge 1376 80 80 s18Check (@treeBlock_merge 1376 32 48 s18Check (@treeBlock_merge 1376 16 16 s18Check s18Block1376 s18Block1392) (@treeBlock_merge 1408 16 32 s18Check s18Block1408 (@treeBlock_merge 1424 16 16 s18Check s18Block1424 s18Block1440))) (@treeBlock_merge 1456 32 48 s18Check (@treeBlock_merge 1456 16 16 s18Check s18Block1456 s18Block1472) (@treeBlock_merge 1488 16 32 s18Check s18Block1488 (@treeBlock_merge 1504 16 16 s18Check s18Block1504 s18Block1520))))) (@treeBlock_merge 1536 160 160 s18Check (@treeBlock_merge 1536 80 80 s18Check (@treeBlock_merge 1536 32 48 s18Check (@treeBlock_merge 1536 16 16 s18Check s18Block1536 s18Block1552) (@treeBlock_merge 1568 16 32 s18Check s18Block1568 (@treeBlock_merge 1584 16 16 s18Check s18Block1584 s18Block1600))) (@treeBlock_merge 1616 32 48 s18Check (@treeBlock_merge 1616 16 16 s18Check s18Block1616 s18Block1632) (@treeBlock_merge 1648 16 32 s18Check s18Block1648 (@treeBlock_merge 1664 16 16 s18Check s18Block1664 s18Block1680)))) (@treeBlock_merge 1696 80 80 s18Check (@treeBlock_merge 1696 32 48 s18Check (@treeBlock_merge 1696 16 16 s18Check s18Block1696 s18Block1712) (@treeBlock_merge 1728 16 32 s18Check s18Block1728 (@treeBlock_merge 1744 16 16 s18Check s18Block1744 s18Block1760))) (@treeBlock_merge 1776 32 48 s18Check (@treeBlock_merge 1776 16 16 s18Check s18Block1776 s18Block1792) (@treeBlock_merge 1808 16 32 s18Check s18Block1808 (@treeBlock_merge 1824 16 16 s18Check s18Block1824 s18Block1840)))))) (@treeBlock_merge 1856 302 308 s18Check (@treeBlock_merge 1856 144 158 s18Check (@treeBlock_merge 1856 64 80 s18Check (@treeBlock_merge 1856 32 32 s18Check (@treeBlock_merge 1856 16 16 s18Check s18Block1856 s18Block1872) (@treeBlock_merge 1888 16 16 s18Check s18Block1888 s18Block1904)) (@treeBlock_merge 1920 32 48 s18Check (@treeBlock_merge 1920 16 16 s18Check s18Block1920 s18Block1936) (@treeBlock_merge 1952 16 32 s18Check s18Block1952 (@treeBlock_merge 1968 16 16 s18Check s18Block1968 s18Block1984)))) (@treeBlock_merge 2000 80 78 s18Check (@treeBlock_merge 2000 32 48 s18Check (@treeBlock_merge 2000 16 16 s18Check s18Block2000 s18Block2016) (@treeBlock_merge 2032 16 32 s18Check s18Block2032 (@treeBlock_merge 2048 16 16 s18Check s18Block2048 s18Block2064))) (@treeBlock_merge 2080 30 48 s18Check (@treeBlock_merge 2080 16 14 s18Check s18Block2080 s18Block2096) (@treeBlock_merge 2110 16 32 s18Check s18Block2110 (@treeBlock_merge 2126 16 16 s18Check s18Block2126 s18Block2142))))) (@treeBlock_merge 2158 160 148 s18Check (@treeBlock_merge 2158 80 80 s18Check (@treeBlock_merge 2158 32 48 s18Check (@treeBlock_merge 2158 16 16 s18Check s18Block2158 s18Block2174) (@treeBlock_merge 2190 16 32 s18Check s18Block2190 (@treeBlock_merge 2206 16 16 s18Check s18Block2206 s18Block2222))) (@treeBlock_merge 2238 32 48 s18Check (@treeBlock_merge 2238 16 16 s18Check s18Block2238 s18Block2254) (@treeBlock_merge 2270 16 32 s18Check s18Block2270 (@treeBlock_merge 2286 16 16 s18Check s18Block2286 s18Block2302)))) (@treeBlock_merge 2318 80 68 s18Check (@treeBlock_merge 2318 32 48 s18Check (@treeBlock_merge 2318 16 16 s18Check s18Block2318 s18Block2334) (@treeBlock_merge 2350 16 32 s18Check s18Block2350 (@treeBlock_merge 2366 16 16 s18Check s18Block2366 s18Block2382))) (@treeBlock_merge 2398 32 36 s18Check (@treeBlock_merge 2398 16 16 s18Check s18Block2398 s18Block2414) (@treeBlock_merge 2430 16 20 s18Check s18Block2430 (@treeBlock_merge 2446 16 4 s18Check s18Block2446 s18Block2462))))))))
theorem s18Blocks : treeBlock 0 2466 s18Check = true := s18Verified
theorem s18Known : Known s18Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s2Stock) s1Stock) s7Stock) s4Stock) s3Stock) s0Stock) s6Stock) s5Stock) s13Stock) s11Stock) s10Stock) s9Stock) s8Stock) s15Stock) s14Stock) s12Stock) s17Stock) s16Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Stock : Lower s18Mask s18StockWords s18Goal 11 := by
  apply lowerDag _ _ _ _ s18Autos _ _ _ s18Known _ s18Roots s18Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s18StockWords; decide +kernel
  · decide +kernel
  · simp only [s18Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end PEqualNP.Outside.L_meta_60753

open PEqualNP.Outside.L_meta_60753 in
theorem PEqualNP.Outside.L_meta_60753 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270683835 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  rintro ⟨C, fan, size, eval⟩
  let pair (r : Fin 21) : Fin 6 × Fin 6 := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 5)].getD r.val (0, 0)
  let raw : List (BitVec 21) := [0x3f, 0x7c2, 0x7884, 0x39108, 0xd2210, 0x1a4420]
  let goal : BitVec 21 := 0x4cf7b
  let stock : List Nat := [0x3f, 0x7c2, 0x7884, 0x39108, 0xd2210, 0x1a4420]
  have checked : Lower (fullMask 21) (stock) goal.toNat (10 + 1) :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s18Stock
  have root := promiseLowerStock (raw := raw.map BitVec.toNat) (by decide +kernel) checked
  refine twolitLower pair raw goal 270683835 ?_ ?_ root C fan size eval
  · decide +kernel
  · decide +kernel

