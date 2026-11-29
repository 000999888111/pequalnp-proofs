import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60743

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
def sGoal : Nat := 0x4bd73
def s0Mask : Nat := 0x104825
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [0, 2, 5]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0StockWords, 5, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 14, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2], rfl⟩
def s0Sample : (Nat × Nat) := (0xa02c1c0b0102c2805010140400, 6)
def s0Witnesses := unpackWitnesses s0StockWords [262146, 5634, 529934]
def s0Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xb20288092020800000781 0x5b18481838102b1c5620431e33192314181d100d08080007 7 3 11 4 1 3
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 4 15 0x631788040c4b1e1020ec6458e2b14103a203440408070 i
def s0Tags := dagTraceTags s0Mask 6 (dagTagBases s0StockWords 0x6e07 0x346cb 6) 4 s0Data
def s0States := dagTrace s0Mask s0StockWords 4 s0Data
def s0MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s0Moves := dagMoves s0MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Autos : DagMovesOK s0Mask s0Goal 21 s0Moves := dagMovesOfCheck (by decide +kernel)
def s0Check := dagCheckNode s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) 12 s0States s0Moves s0Links s0Sample s0Tags
def s0RootAt (token : Nat) : Bool :=
  let s := rootState s0StockWords 4 token
  !dagAllowedRoot s0Witnesses s.2.1 || dagLocal s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s ||
  dagRef 12 s0States s0Moves s0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RootBlock0 : treeBlock 0 8 s0RootAt = true := by decide +kernel
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 12 s0States s0Moves s0Links 0) s0StockWords 4 = true := s0RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block0 : treeBlock 0 12 s0Check = true := by decide +kernel
theorem s0Blocks : treeBlock 0 12 s0Check = true := s0Block0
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
def s1Mask : Nat := 0x104cc0
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [1, 2, 5]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 5, s1Goal)
def s1Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca307b9ac5a50520d4209c06 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 5 := by
  apply lowerRelabelMasked s1Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s2Mask : Nat := 0x128029
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [0, 3, 5]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 5, s2Goal)
def s2Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca0e6c58b7a928398a410c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 5 := by
  apply lowerRelabelMasked s2Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s3Mask : Nat := 0x1c0640
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [1, 4, 5]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 5, s3Goal)
def s3Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148c1ee6cd8b920e520d420a406 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 5 := by
  apply lowerRelabelMasked s3Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s4Mask : Nat := 0x99cf
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [0, 1, 2, 3]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4StockWords, 5, s4Goal)
def s4Cuts : List (Nat × List Nat × Nat × Nat) := []
def s4Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 11, 15, 0, 0, 0, 0, 0, 0, 0, 0, 2, 7, 3, 2, 2, 2, 2, 2, 2, 2, 2, 2], rfl⟩
def s4Sample : (Nat × Nat) := (0x60f03830040c0382c0e08018200400, 7)
def s4Witnesses := unpackWitnesses s4StockWords [527367, 786435, 7683, 267783]
def s4Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x1 0xf 2 1 4 1 1 1
def s4Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x1e i
def s4Tags := dagTraceTags s4Mask 7 (dagTagBases s4StockWords 0xece0301 0x84f5653 7) 4 s4Data
def s4States := dagTrace s4Mask s4StockWords 4 s4Data
def s4MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s4Moves := dagMoves s4MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Autos : DagMovesOK s4Mask s4Goal 21 s4Moves := dagMovesOfCheck (by decide +kernel)
def s4Check := dagCheckNode s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) 1 s4States s4Moves s4Links s4Sample s4Tags
def s4RootAt (token : Nat) : Bool :=
  let s := rootState s4StockWords 4 token
  !dagAllowedRoot s4Witnesses s.2.1 || dagLocal s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) s ||
  dagRef 1 s4States s4Moves s4Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4RootBlock0 : treeBlock 0 16 s4RootAt = true := by decide +kernel
theorem s4Roots : dagCheckRoots s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) s4Witnesses (dagRef 1 s4States s4Moves s4Links 0) s4StockWords 4 = true := s4RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block0 : treeBlock 0 1 s4Check = true := by decide +kernel
theorem s4Blocks : treeBlock 0 1 s4Check = true := s4Block0
theorem s4Known : Known s4Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4StockWords s4Goal 5 := by
  apply lowerDag _ _ _ _ s4Autos _ _ _ s4Known _ s4Roots s4Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s4StockWords; decide +kernel
  · decide +kernel
  · simp only [s4Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s5Mask : Nat := 0x42ad7
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [0, 1, 2, 4]
def s5Fact : (Nat × List Nat × Nat × Nat) := (s5Mask, s5StockWords, 5, s5Goal)
def s5Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149c60f9398d5a904100a349c26 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5StockWords s5Goal 5 := by
  apply lowerRelabelMasked s5Rows s4Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s6Mask : Nat := 0x5835b
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [0, 1, 3, 4]
def s6Fact : (Nat × List Nat × Nat × Nat) := (s6Mask, s6StockWords, 5, s6Goal)
def s6Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149c5cd331687a8e1180a24c092 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6StockWords s6Goal 5 := by
  apply lowerRelabelMasked s6Rows s4Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s7Mask : Nat := 0x5b81d
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [0, 2, 3, 4]
def s7Fact : (Nat × List Nat × Nat × Nat) := (s7Mask, s7StockWords, 5, s7Goal)
def s7Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149c5ca5a50c79ccd848a110c80 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7StockWords s7Goal 5 := by
  apply lowerRelabelMasked s7Rows s4Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s8Mask : Nat := 0x5bbc0
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [1, 2, 3, 4]
def s8Fact : (Nat × List Nat × Nat × Nat) := (s8Mask, s8StockWords, 5, s8Goal)
def s8Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149c5ca5948d90c4c83c203a506 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8StockWords s8Goal 5 := by
  apply lowerRelabelMasked s8Rows s4Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s9Mask : Nat := 0x104ce7
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [0, 1, 2, 5]
def s9Fact : (Nat × List Nat × Nat × Nat) := (s9Mask, s9StockWords, 6, s9Goal)
def s9Witnesses := unpackWitnesses s9StockWords [527367, 5634, 267783, 792078]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 6 := by
  apply essentialLift (witnesses := s9Witnesses) (cut := s1Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s1StockWords) (by decide +kernel)
  · exact s1Stock
  · decide +kernel
def s10Mask : Nat := 0x12856b
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [0, 1, 3, 5]
def s10Fact : (Nat × List Nat × Nat × Nat) := (s10Mask, s10StockWords, 6, s10Goal)
def s10Witnesses := unpackWitnesses s10StockWords [524291, 7683, 267284, 794129]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 6 := by
  apply essentialLift (witnesses := s10Witnesses) (cut := s2Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s2StockWords) (by decide +kernel)
  · exact s2Stock
  · decide +kernel
def s11Mask : Nat := 0x12d82d
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [0, 2, 3, 5]
def s11Fact : (Nat × List Nat × Nat × Nat) := (s11Mask, s11StockWords, 6, s11Goal)
def s11Witnesses := unpackWitnesses s11StockWords [262146, 524291, 7683, 794129]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 6 := by
  apply essentialLift (witnesses := s11Witnesses) (cut := s2Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s2StockWords) (by decide +kernel)
  · exact s2Stock
  · decide +kernel
def s12Mask : Nat := 0x1c0673
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [0, 1, 4, 5]
def s12Fact : (Nat × List Nat × Nat × Nat) := (s12Mask, s12StockWords, 6, s12Goal)
def s12Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148c26f939ac595043814348826 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12StockWords s12Goal 6 := by
  apply lowerRelabelMasked s12Rows s10Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s13Mask : Nat := 0x1c6ec0
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [1, 2, 4, 5]
def s13Fact : (Nat × List Nat × Nat × Nat) := (s13Mask, s13StockWords, 6, s13Goal)
def s13Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148c26f9398d5a0a41894149c06 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13StockWords s13Goal 6 := by
  apply lowerRelabelMasked s13Rows s11Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s14Mask : Nat := 0x1f8039
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14StockWords : List Nat := projectDAGStock s14Mask sBase [0, 3, 4, 5]
def s14Fact : (Nat × List Nat × Nat × Nat) := (s14Mask, s14StockWords, 6, s14Goal)
def s14Witnesses := unpackWitnesses s14StockWords [271376, 7683, 531984, 795667]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14StockWords s14Goal 6 := by
  apply essentialLift (witnesses := s14Witnesses) (cut := s2Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s2StockWords) (by decide +kernel)
  · exact s2Stock
  · decide +kernel
def s15Mask : Nat := 0x1f8740
abbrev s15Goal : Nat := sGoal &&& s15Mask
abbrev s15StockWords : List Nat := projectDAGStock s15Mask sBase [1, 3, 4, 5]
def s15Fact : (Nat × List Nat × Nat × Nat) := (s15Mask, s15StockWords, 6, s15Goal)
def s15Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be70939ac59ca41894848406 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : Lower s15Mask s15StockWords s15Goal 6 := by
  apply lowerRelabelMasked s15Rows s14Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s16Mask : Nat := 0x5bbdf
abbrev s16Goal : Nat := sGoal &&& s16Mask
abbrev s16StockWords : List Nat := projectDAGStock s16Mask sBase [0, 1, 2, 3, 4]
def s16Fact : (Nat × List Nat × Nat × Nat) := (s16Mask, s16StockWords, 8, s16Goal)
def s16Cuts : List (Nat × List Nat × Nat × Nat) := [s4Fact, s5Fact, s6Fact, s7Fact, s8Fact]
def s16Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 11, 15, 18, 0, 0, 0, 0, 0, 0, 0, 2, 7, 3, 9, 16, 2, 2, 2, 2, 2, 2, 2], rfl⟩
def s16Sample : (Nat × Nat) := (0x804812120803c060f08034040d080300e0c018300e0b0102c0e08018201206038181204038100404048040601018000400, 22)
def s16Witnesses := unpackWitnesses s16StockWords [527367, 795664, 1056272, 7683, 271369]
def s16Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xc860000062100180400000000002f0c8b00000000000000d281c801 0x2c9404431a020040206600901c0499418f0e1892580f6367731a8398a81ac52866200619502cc64146280801e1149609588046654243291318f018c740a6280401e0180e808020c38707293750c963c58de4ec6ce763548b15a9d8a90ec52816208919bb44cad8e655073292918f904c506206e670361381a8c80ac2403e110132380901c044020100001f 11 5 12 5 4 5
def s16Data : (Nat → Nat × Nat) := fun i => decodeNode 5 16 0x3e102616610c6c8c548c528654863286288650903c8022163a2628203c203a20102010103e0 i
def s16Tags := dagTraceTags s16Mask 22 (dagTagBases s16StockWords 0x3300703398003f800001e300007f 0x3a8148ba881815cb14157a052a17 22) 7 s16Data
def s16States := dagTrace s16Mask s16StockWords 7 s16Data
def s16Move0Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x1499a275b90c7a92d848a110c80 5 i.val)
def s16Move0Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x1499a275b90c7a92d848a110c80 5 i.val)
def s16Move1Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149be309398d5a864100a849c26 5 i.val)
def s16Move1Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149be309398d5a864100a849c26 5 i.val)
def s16Move2Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ae27339887a841180ad4c092 5 i.val)
def s16Move2Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x14982225b88d9286c83ca13a506 5 i.val)
def s16Move3Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca293388102a081bcad3898b 5 i.val)
def s16Move3Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ca293388102a081bcad3898b 5 i.val)
def s16Move4Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x1499a2993824028ed12ca880d8f 5 i.val)
def s16Move4Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149be230390132a044c8ac11dab 5 i.val)
def s16Move5Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ae22039a4928e1498ac1c10f 5 i.val)
def s16Move5Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ae22039a4928e1498ac1c10f 5 i.val)
def s16Move6Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149be230390132a044c8ac11dab 5 i.val)
def s16Move6Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x1499a2993824028ed12ca880d8f 5 i.val)
def s16Move7Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x14982225b88d9286c83ca13a506 5 i.val)
def s16Move7Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149ae27339887a841180ad4c092 5 i.val)
def s16Move8Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x14982237b8283284c3aca4825b2 5 i.val)
def s16Move8Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x14982237b8283284c3aca4825b2 5 i.val)
def s16MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := [([([(0x1a5621, 0), (0x4, 1), (0x2, 3), (0x800, 4), (0x100, 5), (0x80, 9), (0x40, 12)], [(0x8, 1), (0x10, 3), (0x8000, 4), (0x2000, 5), (0x10000, 9), (0x40000, 12)])], s16Move0Map, s16Move0Inverse), ([([(0x1b4c22, 0), (0x1000, 1), (0x8000, 3), (0x10, 4), (0x4, 5), (0x9, 6)], [(0x2000, 1), (0x40000, 3), (0x100, 4), (0x80, 5), (0x240, 6)])], s16Move1Map, s16Move1Inverse), ([([(0x1a4420, 0), (0x1000, 1), (0x108, 4), (0x1, 6), (0x806, 7), (0xc0, 9)], [(0x10, 3), (0x8000, 4), (0x200, 6), (0x2000, 9), (0x10000, 14), (0x40000, 18)])], s16Move2Map, s16Move2Inverse), ([([(0x1e4524, 0), (0x8, 4), (0x200, 7), (0x50, 9), (0x3, 11)], [(0x80, 4), (0x10000, 7), (0xa000, 9), (0x1800, 11)])], s16Move3Map, s16Move3Inverse), ([([(0x1a4420, 0), (0x80, 2), (0x4, 5), (0x200, 7), (0x10, 8), (0x1, 11), (0x42, 12)], [(0x8, 1), (0x40000, 3), (0x100, 4), (0x2800, 5), (0x1000, 11), (0x10000, 13), (0x8000, 15)])], s16Move4Map, s16Move4Inverse), ([([(0x1a6468, 0), (0x80, 2), (0x802, 7), (0x10, 8), (0x4, 14), (0x1, 15)], [(0x200, 2), (0x40100, 7), (0x1000, 8), (0x10000, 14), (0x8000, 15)])], s16Move5Map, s16Move5Inverse), ([([(0x1a4420, 0), (0x4, 1), (0x8000, 3), (0x10, 4), (0x140, 5), (0x2, 11), (0x8, 13), (0x1, 15)], [(0x200, 2), (0x80, 5), (0x10000, 7), (0x1000, 8), (0x800, 11), (0x42000, 12)])], s16Move6Map, s16Move6Inverse), ([([(0x1a4420, 0), (0x2, 3), (0x800, 4), (0x8, 6), (0x10, 9), (0x4, 14), (0x1, 18)], [(0x2000, 1), (0x1080, 4), (0x40, 6), (0x40300, 7), (0x18000, 9)])], s16Move7Map, s16Move7Inverse), ([([(0x1ac4b0, 0), (0x100, 4), (0x40, 5), (0x4, 7), (0x2, 12), (0x8, 13), (0x1, 18)], [(0x1000, 4), (0x800, 5), (0x200, 7), (0x2000, 12), (0x10000, 13), (0x40000, 18)])], s16Move8Map, s16Move8Inverse)]
def s16Moves := dagMoves s16MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Autos : DagMovesOK s16Mask s16Goal 21 s16Moves := dagMovesOfCheck (by decide +kernel)
def s16Check := dagCheckNode s16Mask s16Goal s16Chart (dagKnownCloses s16Goal s16Cuts) 19 s16States s16Moves s16Links s16Sample s16Tags
def s16RootAt (token : Nat) : Bool :=
  let s := rootState s16StockWords 7 token
  !dagAllowedRoot s16Witnesses s.2.1 || dagLocal s16Mask s16Goal s16Chart (dagKnownCloses s16Goal s16Cuts) s ||
  dagRef 19 s16States s16Moves s16Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16RootBlock0 : treeBlock 0 32 s16RootAt = true := by decide +kernel
theorem s16Roots : dagCheckRoots s16Mask s16Goal s16Chart (dagKnownCloses s16Goal s16Cuts) s16Witnesses (dagRef 19 s16States s16Moves s16Links 0) s16StockWords 7 = true := s16RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block0 : treeBlock 0 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block16 : treeBlock 16 3 s16Check = true := by decide +kernel
theorem s16Verified : treeBlock 0 19 s16Check = true := (@treeBlock_merge 0 16 3 s16Check s16Block0 s16Block16)
theorem s16Blocks : treeBlock 0 19 s16Check = true := s16Verified
theorem s16Known : Known s16Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s8Stock) s7Stock) s6Stock) s5Stock) s4Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Stock : Lower s16Mask s16StockWords s16Goal 8 := by
  apply lowerDag _ _ _ _ s16Autos _ _ _ s16Known _ s16Roots s16Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s16StockWords; decide +kernel
  · decide +kernel
  · simp only [s16Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s17Mask : Nat := 0x12ddef
abbrev s17Goal : Nat := sGoal &&& s17Mask
abbrev s17StockWords : List Nat := projectDAGStock s17Mask sBase [0, 1, 2, 3, 5]
def s17Fact : (Nat × List Nat × Nat × Nat) := (s17Mask, s17StockWords, 8, s17Goal)
def s17Cuts : List (Nat × List Nat × Nat × Nat) := [s9Fact, s10Fact, s11Fact, s1Fact, s4Fact]
def s17Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 11, 15, 0, 0, 0, 0, 0, 0, 0, 0, 2, 7, 3, 14, 17, 2, 2, 2, 2, 2, 2, 2], rfl⟩
def s17Sample : (Nat × Nat) := (0x883c060f088301c0c038301c0b0382c040b0a0280e0a038200608038182805018140405018000400, 18)
def s17Witnesses := unpackWitnesses s17StockWords [527367, 786435, 7683, 267783, 1056273]
def s17Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x6800121c1 0x6c3856363c3826367c3849361636001f 6 2 12 3 1 2
def s17Data : (Nat → Nat × Nat) := fun i => decodeNode 4 16 0xc381c38563659361c3826362636101f0 i
def s17Tags := dagTraceTags s17Mask 18 (dagTagBases s17StockWords 0x31cf8300fc0000f80001f 0x2d210e01287da50a681044f 18) 7 s17Data
def s17States := dagTrace s17Mask s17StockWords 7 s17Data
def s17MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s17Moves := dagMoves s17MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Autos : DagMovesOK s17Mask s17Goal 21 s17Moves := dagMovesOfCheck (by decide +kernel)
def s17Check := dagCheckNode s17Mask s17Goal s17Chart (dagKnownCloses s17Goal s17Cuts) 8 s17States s17Moves s17Links s17Sample s17Tags
def s17RootAt (token : Nat) : Bool :=
  let s := rootState s17StockWords 7 token
  !dagAllowedRoot s17Witnesses s.2.1 || dagLocal s17Mask s17Goal s17Chart (dagKnownCloses s17Goal s17Cuts) s ||
  dagRef 8 s17States s17Moves s17Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17RootBlock0 : treeBlock 0 32 s17RootAt = true := by decide +kernel
theorem s17Roots : dagCheckRoots s17Mask s17Goal s17Chart (dagKnownCloses s17Goal s17Cuts) s17Witnesses (dagRef 8 s17States s17Moves s17Links 0) s17StockWords 7 = true := s17RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Block0 : treeBlock 0 8 s17Check = true := by decide +kernel
theorem s17Blocks : treeBlock 0 8 s17Check = true := s17Block0
theorem s17Known : Known s17Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s4Stock) s1Stock) s11Stock) s10Stock) s9Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Stock : Lower s17Mask s17StockWords s17Goal 8 := by
  apply lowerDag _ _ _ _ s17Autos _ _ _ s17Known _ s17Roots s17Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s17StockWords; decide +kernel
  · decide +kernel
  · simp only [s17Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s18Mask : Nat := 0x1c6ef7
abbrev s18Goal : Nat := sGoal &&& s18Mask
abbrev s18StockWords : List Nat := projectDAGStock s18Mask sBase [0, 1, 2, 4, 5]
def s18Fact : (Nat × List Nat × Nat × Nat) := (s18Mask, s18StockWords, 8, s18Goal)
def s18Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148c26f9398d595041014349c26 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Stock : Lower s18Mask s18StockWords s18Goal 8 := by
  apply lowerRelabelMasked s18Rows s17Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s19Mask : Nat := 0x1f877b
abbrev s19Goal : Nat := sGoal &&& s19Mask
abbrev s19StockWords : List Nat := projectDAGStock s19Mask sBase [0, 1, 3, 4, 5]
def s19Fact : (Nat × List Nat × Nat × Nat) := (s19Mask, s19StockWords, 9, s19Goal)
def s19Cuts : List (Nat × List Nat × Nat × Nat) := [s10Fact, s12Fact, s14Fact, s15Fact, s2Fact, s3Fact, s6Fact]
def s19Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 15, 18, 0, 0, 0, 0, 0, 0, 0, 0, 3, 9, 16, 17, 19, 3, 3, 3, 3, 3, 3, 3], rfl⟩
def s19Sample : (Nat × Nat) := (0x984820120484806120883c200f0183c280a09828220a0482822080482006080481828050981422050181426040481028010480406010a0000600, 26)
def s19Witnesses := unpackWitnesses s19StockWords [533520, 7683, 794128, 271369, 1057811]
def s19Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x158c00000000aacd53169495261000149068475042a04340067274d0a99c200000004b6c000000025438000000129840000000930f1ebc00047628e82000000000000000000000047218d0a000000000008c8513ae10b8000834600020b100000001040c00040c27f52fe05fa1000000000001f33800000000001f2080007b4a0001ec0bc4a7804ef09dd0bb627682ec09d7080007582e79dce0b9a17286e485b88b6c20000da09b2100006a90d48400034e26982d2859e3b3a166c4cd058f580006382000000031a16302000000031420000c21983080005f4c00017c0af615e06000176100000000b8180002dc20000b6840000000000000000002d430000b2180002c610000b1055f18000000000015e0ab825608ab85560aaa1550200014e30000000000014b1a9415242000000000000000a215402266d0000980c00000004aca0000000000000009298000000048c400012208000000000011b3800000000000000000044d0000111100004402000000021e142c800010a0a1210000840400020e1000083040000000414280900001f283b1a0000ea100003a040000000000039c27288000000038c471040000000378869acd01800000006610000192331c40000c5117a800005b98b6080002d42000000000000000589000015282a020000a70800028c8510400013e300004e88000138100004c8c000130100004b0895080002502469c8c080000000458400000000000000087200000000430400010a1000042047958f0100003a8c00000000000000071200001bc400000000dc10000000000000000000358c6150a6e14440000000098512c225040000921108e000040107e10f82000000000000000000000000000e4a00002f500000b440000000056200000000000000009c8000000004c108c60ca801c0001 0x35ac41d4f10328c38569905536404a188319341bc0c7ab931d898c51190413c00d8b90359e00487801109802326c385824c15f31d894c50ef0369dc04b25c38adcc76243143ec0d889012c930e35e9314c98dd5e6264918835d329be8c7eee31ead8c76233143e80dcee0362d80d55d02922004e750121d404423008d3b1012c62856fd115ac384c6507519365664d74c934c8e4b12b62abe4d0716335bd8c762231438c0aa730125264d14203cc10cd14793449f0e1509365364d546934c8a4b315335558c76213143880a8a702955407a720121b00441a00849f0e32092cacccd6203145040c8e102a2980a6710121ac0441900852d8a350c385424b340332a90ca70f31d860c50a40355000990f01d9a80486a0110600214ec385364b14b62a4fc098f401d1a4044170084f40914892ccf8c9a1631451c07a6801219c04414008d264b74692c52d8ad4a62752588546620ce8c994431f848c534402b4e80688701399404865011048021446284e40c13d9344f00413e92c4f58813b32684cc51370124dd8a31302850b0e14192c5018a93f6294e98a31f6204e4cd71232987cc513801e4d804957c395530e15392c5498dd5162b53d8a94c6295158a31e62050ccdeb1335c5ccaf11329878c51350324380acf301f364078a201d21804e6f01218c044100084ce4f2cd31c3340d2cc31c3300d12ec40b2cc70cb0284b18d0c901c4cbd1131c424c30f52fc3c4b70e32b9424ad90ac831c3200a1219344824d12963c4764b1276314998952531d874c50c702a9b80492162448b0e12062047ccca113149900491d92c4a24b52492c48d8ad1e62a4718831032bbf8ca61c31431007a6d0124531004c0102cf1004b0101280410f6281240404801041007047010118041130104570e11492c448ccaa131d83cc508001211004043010108040a463443d8a0410101fc0411af444670e1189423e6504b194045e4d9169354464d11092c4398d885341434cd6a031d838c50f202a1f80483c01040b1003b0104280a03a010a7cc72610103ff0e109931420ca69e31d834c510702a1f4048390100e00410401c0dc040360100d404103c3840a4b101332a6cc760c3141f0048340100cc040ffc380c80403101042f0e506c384164dd009363fa4b0fd337208cd69a31d82cc507a0120a0040fb0283e18d0f46343d64f0f46343ebd10f9c423df0e0f69423cd908f2042384d00e7c38358cc8cd3293bcc68c731430c048d2324354090d43303b0c70eb01c3a4cd0d332439f0e0da336398ca8ca31d314c52c20123924f0c931c37a4c0de92c374c50dc01238b0e0e192c3818c8df63136d8c0da6203630f0d1028340cd0d231c354070d10103498c0d062435b0e0d493234e4b0cf336304040c00102fc042be0103370e0cc93132e4b0ca620324cd8bd01031e4b0c6631315880c10282f8040c192c301894bf620af8c50be00830f0e2c292c308c50bd01c3c30e4eec383b64dcea9333a24b4e592c38ccdcd933635ccacce326320c74c43142f0048b3c402ea4c0a66402af0e0b89312dcca49731d828c50b4c382ce4b0a462a2c8cca9531d820c50b06282bcca0ad6342af0e0aa93628d8d8a962a274cd68c31d81cc50a7c3829a4b0a56312918a8a3620254cd4a1329824c50956402858d09f0282718c09ec382764b09b636264ca89934024d8c09663023d8809292c23d8809392c2458a89062923988097c38a564da8c92c2558da946262518948d624231880b9c392db0e0b59372c64d8ae9332b24b4a892c2898d8a0337268cd49832b22cc7606314a24cd08903421e4d28033420f0e27b3341ec0d0809341fc0d2610281f70e07c9361ecc5031036223d1286c4221a50885642211904826402058827e3429e8d007e0421e810071c401ad9004b0401bb0e0779311d8ca4523141a58d07433c1200d06893411c0d0666281140a072c381c64b06a62a1958a070332144c504902a1100a06ec381918d85f335140c50430360c80d0679341080706892c19d8806632613cc506cc381ae4b06a62a1a58a4656281918804e3141040a8310341840a060c3817e4b05a32a158c5040034174cd05c3280fc1005a3400b81005803415f0f0563340b40d05402813cc703e01c0a80a04f31c14e4c85292c1458a850620138ca83d02a0a40a046934108c704792c119880450260f80204231c1000a03e31c1330e04b92c1298d84962a1218a44462810d8804132a0c40a43f0250f4020369340ce4b03a6250b00203792c0d9880350260ac0203392c0a8020300280b18802b31e0a8c503b92d0e64b03862b0d18a8326200c40ac2f0270b807c2d0090a402078c391d70e0739371be4d86d92c18d8d862337178cd45b333164cac55315134c503c0360a00d020934064cd01d92c0958942401d0280440500805cca01662804cc702192c0818801831e048c701f026024046030080764b01132a054c701462805988015325050c501301a0100201b93106a4b019620060c781731d048c70113140200a40f01d00c0200833403cca00d92c030ca80a92c0258a80832a01cc50040100158820331e00c0782692d08e4b02262b0798a81c620040ca80e02b02c0a40601100802161c395730e358937cd24db1b92c5618dd346364a98ad1b620c30cdefc335bc4c7ebb31ea28c76013144300dcfc0353c40acbb02a2280a47901389c048270110040200001f 15 5 12 9 1 5
def s19Data : (Nat → Nat × Nat) := fun i => decodeNode 9 21 0x30e4032615f31dafb135740a6bb87001f44ace1c5664d6b2c6e01c399a98ed5407aab8713592c9ab1bcd58ae6b2595062a9ae1c5364b29ac533562ba3313d198868d2594701ea3b105198a26ac51443379ae1c4da4b26cc55366299b4964ed882760213c3269db144d8cd66c03d366289b8094d80ca6ac6c0193c99fa24af10a5787b2bc3c95e204bb0e256c692c64295b158058f25325b1c63192b12c94c764b2591c62b8e61c47d89242c411f3328fb154724b23ac411c62000fa24370e21b2850d93686c9ac370e225259120108999944a4d21b2590d62887b1b434cd61a06e01c397e81442a4c60e6530702a83e1c3f64ddfa03904c3880c96404cca0326cfdc387fc963f4cddfa06a010287dfa23cb109e4c68f8c38794a13ca4f1e8c68f4642790213c80ac03872bc31a77e1c2f24dd78638eb01c75c99af0cd1d325abcc387319539a4b179278e43375e61c36a4b1b4c64da6316d496370c51b8024dc6306d310368cd979878d832b5e61c33c071ab264cf92c67b18340041a2c48d0336679932f30e193262c992c64b10324cd99263abc92c62b18b158818a628bcc385e98a2f64b17cc4abe6205f0042f80717a024bc02a00c982eb0e517262b73295be1c22e4dd17870b292c591992ca4d916c50af32857c99a2d8d15b25a8bc3854c9b2a58a9532588bc3851c9628d8c546c54a362051b1b22d8d14266e8b0284fe1c26e4b136c609c6364d99aa2cd01326568bc38463182598d918c4a8c92c474962498a91cc528e62047b1023989118c408c31d458148040d113e887a93443ca11e9908f4c827ac3841b201e9880f52687f0343f8211eb0e0f726c7b3143d8201e804c03872289313b1949db0e050678749371461c1c24b0e0664709361461c1ba4b0518706492c323151918a4c925866620331931998a0c8c40646361419b8a00a0c38705f92c2f99a8a0cd0b86505c333141a0168cac5006858c3c2b19a158c545005054932274961398a89cc404e31c27995138c50518703d92c1eb1b0f58a87ac523d92c22b101140988ac503d6201e98e108ca87a050400251e98e0f80207a06c2892d14b128ea4b052c562992c1ab100d40986ac542992c19b100a40ac52050300271480f8a402452c402a31e1518a0a8020520682801100c968098944803a2492c0131580a4b03ec401f0260fb1500a4b03ac400293108c960458802263c1131d08b1004cc94266281301a0998e044c5022654023280781580a4b0186540c0290149601d8a80e6540731403808809880060200401e018040080200203e00 i
def s19Tags := dagTraceTags s19Mask 26 (dagTagBases s19StockWords 0x78780f00018038700001fe0700007ff 0x2274752e4aa9a1795185202a0a0481085 26) 8 s19Data
def s19States := dagTrace s19Mask s19StockWords 8 s19Data
def s19Move0Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be70939ac594643814848826 5 i.val)
def s19Move0Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be70939ac594643814848826 5 i.val)
def s19MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := [([([(0x117886, 0), (0x20000, 2), (0x8000, 3), (0x10, 4), (0x20, 5), (0x9, 6)], [(0x80000, 2), (0x40000, 3), (0x100, 4), (0x400, 5), (0x240, 6)])], s19Move0Map, s19Move0Inverse)]
def s19Moves := dagMoves s19MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Autos : DagMovesOK s19Mask s19Goal 21 s19Moves := dagMovesOfCheck (by decide +kernel)
def s19Check := dagCheckNode s19Mask s19Goal s19Chart (dagKnownCloses s19Goal s19Cuts) 354 s19States s19Moves s19Links s19Sample s19Tags
def s19RootAt (token : Nat) : Bool :=
  let s := rootState s19StockWords 8 token
  !dagAllowedRoot s19Witnesses s.2.1 || dagLocal s19Mask s19Goal s19Chart (dagKnownCloses s19Goal s19Cuts) s ||
  dagRef 354 s19States s19Moves s19Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19RootBlock0 : treeBlock 0 32 s19RootAt = true := by decide +kernel
theorem s19Roots : dagCheckRoots s19Mask s19Goal s19Chart (dagKnownCloses s19Goal s19Cuts) s19Witnesses (dagRef 354 s19States s19Moves s19Links 0) s19StockWords 8 = true := s19RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Block0 : treeBlock 0 16 s19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Block16 : treeBlock 16 16 s19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Block32 : treeBlock 32 16 s19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Block48 : treeBlock 48 16 s19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Block64 : treeBlock 64 16 s19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Block80 : treeBlock 80 16 s19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Block96 : treeBlock 96 16 s19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Block112 : treeBlock 112 16 s19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Block128 : treeBlock 128 16 s19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Block144 : treeBlock 144 16 s19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Block160 : treeBlock 160 16 s19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Block176 : treeBlock 176 16 s19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Block192 : treeBlock 192 16 s19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Block208 : treeBlock 208 16 s19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Block224 : treeBlock 224 16 s19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Block240 : treeBlock 240 16 s19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Block256 : treeBlock 256 16 s19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Block272 : treeBlock 272 16 s19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Block288 : treeBlock 288 16 s19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Block304 : treeBlock 304 16 s19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Block320 : treeBlock 320 16 s19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Block336 : treeBlock 336 16 s19Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Block352 : treeBlock 352 2 s19Check = true := by decide +kernel
theorem s19Verified : treeBlock 0 354 s19Check = true := (@treeBlock_merge 0 176 178 s19Check (@treeBlock_merge 0 80 96 s19Check (@treeBlock_merge 0 32 48 s19Check (@treeBlock_merge 0 16 16 s19Check s19Block0 s19Block16) (@treeBlock_merge 32 16 32 s19Check s19Block32 (@treeBlock_merge 48 16 16 s19Check s19Block48 s19Block64))) (@treeBlock_merge 80 48 48 s19Check (@treeBlock_merge 80 16 32 s19Check s19Block80 (@treeBlock_merge 96 16 16 s19Check s19Block96 s19Block112)) (@treeBlock_merge 128 16 32 s19Check s19Block128 (@treeBlock_merge 144 16 16 s19Check s19Block144 s19Block160)))) (@treeBlock_merge 176 96 82 s19Check (@treeBlock_merge 176 48 48 s19Check (@treeBlock_merge 176 16 32 s19Check s19Block176 (@treeBlock_merge 192 16 16 s19Check s19Block192 s19Block208)) (@treeBlock_merge 224 16 32 s19Check s19Block224 (@treeBlock_merge 240 16 16 s19Check s19Block240 s19Block256))) (@treeBlock_merge 272 48 34 s19Check (@treeBlock_merge 272 16 32 s19Check s19Block272 (@treeBlock_merge 288 16 16 s19Check s19Block288 s19Block304)) (@treeBlock_merge 320 16 18 s19Check s19Block320 (@treeBlock_merge 336 16 2 s19Check s19Block336 s19Block352)))))
theorem s19Blocks : treeBlock 0 354 s19Check = true := s19Verified
theorem s19Known : Known s19Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s6Stock) s3Stock) s2Stock) s15Stock) s14Stock) s12Stock) s10Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Stock : Lower s19Mask s19StockWords s19Goal 9 := by
  apply lowerDag _ _ _ _ s19Autos _ _ _ s19Known _ s19Roots s19Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s19StockWords; decide +kernel
  · decide +kernel
  · simp only [s19Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s20Mask : Nat := 0x1ff83d
abbrev s20Goal : Nat := sGoal &&& s20Mask
abbrev s20StockWords : List Nat := projectDAGStock s20Mask sBase [0, 2, 3, 4, 5]
def s20Fact : (Nat × List Nat × Nat × Nat) := (s20Mask, s20StockWords, 8, s20Goal)
def s20Cuts : List (Nat × List Nat × Nat × Nat) := [s11Fact, s14Fact, s0Fact, s7Fact]
def s20Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 11, 15, 18, 0, 0, 0, 0, 0, 0, 0, 0, 2, 3, 16, 14, 17, 19, 2, 2, 2, 2, 2, 2], rfl⟩
def s20Sample : (Nat × Nat) := (0x984820120883c200f0183c280d09834200d07034040d0a030220c080301c0c0702c040b0a0142605018140405098100404018000400, 24)
def s20Witnesses := unpackWitnesses s20StockWords [262146, 533520, 7683, 1057811, 794128]
def s20Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x120a38c6180cfc400000000e95c8800702d898a80000000180ae250c0013100000089000000000844002010007c4f08002ee5840015100048c00000222000808000002980c801 0xc01a8700859268a8c71861c296285e66c5c0d4e8148600857268b24b15b102a32a5063c14021380c2731c50638980c16e1c296284a66c4c07420041201c22650800711e1c226364266c7c0c4800e820082f280764d0de1c1a9361e0522c020b1941463024020440c0c61c179362b2584d8d8819b0f03514010300a0601a0d34016068280a0298e0531c112641e4b033150432a0606c080a98e1c2e93648c6c78cd8e01b990351c0522402408040001f 11 4 12 6 1 4
def s20Data : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0xc38070e2f336be4d81c38964b2a620a8caaa62894c72631c9c0c26336958d81c387d8d9f3367c07200317ccd81934740dc1c386a4d9a035070e0f9363cca1692c3d8c146363c041203044cd8f0353c0a41340280d0c034280a0a009064c8292c098a8231c14ca82036080a820080407c0 i
def s20Tags := dagTraceTags s20Mask 24 (dagTagBases s20StockWords 0xf0c7c00c383c0007ff000000ff 0xa6b6c8d3084879182200c715084137 24) 7 s20Data
def s20States := dagTrace s20Mask s20StockWords 7 s20Data
def s20MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s20Moves := dagMoves s20MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Autos : DagMovesOK s20Mask s20Goal 21 s20Moves := dagMovesOfCheck (by decide +kernel)
def s20Check := dagCheckNode s20Mask s20Goal s20Chart (dagKnownCloses s20Goal s20Cuts) 50 s20States s20Moves s20Links s20Sample s20Tags
def s20RootAt (token : Nat) : Bool :=
  let s := rootState s20StockWords 7 token
  !dagAllowedRoot s20Witnesses s.2.1 || dagLocal s20Mask s20Goal s20Chart (dagKnownCloses s20Goal s20Cuts) s ||
  dagRef 50 s20States s20Moves s20Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20RootBlock0 : treeBlock 0 32 s20RootAt = true := by decide +kernel
theorem s20Roots : dagCheckRoots s20Mask s20Goal s20Chart (dagKnownCloses s20Goal s20Cuts) s20Witnesses (dagRef 50 s20States s20Moves s20Links 0) s20StockWords 7 = true := s20RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block0 : treeBlock 0 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block16 : treeBlock 16 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block32 : treeBlock 32 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block48 : treeBlock 48 2 s20Check = true := by decide +kernel
theorem s20Verified : treeBlock 0 50 s20Check = true := (@treeBlock_merge 0 32 18 s20Check (@treeBlock_merge 0 16 16 s20Check s20Block0 s20Block16) (@treeBlock_merge 32 16 2 s20Check s20Block32 s20Block48))
theorem s20Blocks : treeBlock 0 50 s20Check = true := s20Verified
theorem s20Known : Known s20Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s7Stock) s0Stock) s14Stock) s11Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Stock : Lower s20Mask s20StockWords s20Goal 8 := by
  apply lowerDag _ _ _ _ s20Autos _ _ _ s20Known _ s20Roots s20Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s20StockWords; decide +kernel
  · decide +kernel
  · simp only [s20Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s21Mask : Nat := 0x1fffc0
abbrev s21Goal : Nat := sGoal &&& s21Mask
abbrev s21StockWords : List Nat := projectDAGStock s21Mask sBase [1, 2, 3, 4, 5]
def s21Fact : (Nat × List Nat × Nat × Nat) := (s21Mask, s21StockWords, 8, s21Goal)
def s21Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be709398d594831054849c06 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Stock : Lower s21Mask s21StockWords s21Goal 8 := by
  apply lowerRelabelMasked s21Rows s20Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s22Mask : Nat := 0x1fffff
abbrev s22Goal : Nat := sGoal &&& s22Mask
abbrev s22StockWords : List Nat := projectDAGStock s22Mask sBase [0, 1, 2, 3, 4, 5]
def s22Cuts : List (Nat × List Nat × Nat × Nat) := [s19Fact, s16Fact, s17Fact, s18Fact, s20Fact, s21Fact, s9Fact, s10Fact, s11Fact, s12Fact, s13Fact, s14Fact, s15Fact, s0Fact, s1Fact, s2Fact, s3Fact, s4Fact, s5Fact, s6Fact, s7Fact, s8Fact]
def s22Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 11, 15, 18, 0, 0, 0, 0, 0, 0, 0, 2, 7, 3, 9, 16, 14, 17, 19, 2, 2, 2, 2], rfl⟩
def s22Sample : (Nat × Nat) := (0x261208048121201848280f0883c200f0183c280d09834200d07034120d03834040d08830200c070300e0c01830040c0702c0e0b0102c280a09828220a07028120a03828060a088202008048200e08018202806048180e06010182805098142205048140605010142804098102004048100604010102801098042201048040e01018042800018000400, 61)
def s22Witnesses := unpackWitnesses s22StockWords [527367, 795664, 7683, 1056272, 271369, 1319955]
def s22Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x2a072a79c29e03a768e9cc7a72840000a718a9c41a675299a1a650e9921a630e95b9a4f3e92c8a43be90c1a420a9061a3aba8d4ba338e8cc1a32868b6a0000000000000289ae000028962000028922a1bc8000000002858b0000284a7a12068369a0d06820aa07868164a00aa7e119f7867d839f5867d41000027d029ed3a79cc9e60a79619e50400009e48679019ddb677419d8a676010000000009d70800000000274e70000000009d01e71560000271210000271019c38670c19c28670810000000000000000009bf180000000026f829b92a6b399ac066ae19ab0400009aa840000000000000000026a810000000009a5a400009a506678e99d86674100000000099a94000099a0666610000000009988a65e29959262d59898c00000000262039868e61819839400009828a600597c225de9977040000975125d21974065c46000000000000025b48000025b219672c00009660a5771955c2546800002536800002524993f500000000000000000024dd0000024d82935840000000024d4192eb64a6a0000000000000248ec000000000000000000000000000000024807914de44e20000244c190f9c000090e88000000000000090e06424a0000000000000000009059c0000905063fad8fd8a3f228fc063ea38fa063e428f61a3a5a8e2b638628e10637298db8800008da8a36628d4aa35018d30a34a18d18a34418d00a32ab8c98a30708c1062fa5000000000000022e6a8b90400000000000008b3ac0000000022cc10000000008b18e2aae000022a81000000000000022a618a90400008a59c00008a50628e30000228c18a28628810000000008a18628220000227e200000000089f0627068982225848958625418931000008920a234a886b400008860621610000220a6882040000000021f88000021e88000000000000000000879861d49000021b50000021b02000021ae186b04000086a080000000021a238670e19a10000000000000219240000218280000218010000217e1855d000008550615020000214e10000000008530614a184f9a111783cbe0f0183b860ec18343a0cc28320a0c6182caa0ae2826aa0962820aa07e281f0607a181e04000081d8605ec80fc0000080e8a02c780a0a02428071201638048a00e280289ff2c7fb89fec17fa09fe617f905fd867f1a5fc227f005fbc27ee85fb817ed85fa6800001f8ec7e191f7e47de0df7427dc85f6287d805f5e17d60df5427d485f5017d021f28c0000000007c909f2217c805f1e17c689efcf7b2e5eaee7aa89ea057a49de76e79d05e721798a1e60179785e56479488000079405e44678ab5e16a78504000078409e0e100001e02677845dde177688000077589dd4177219db8876d09db0276b09da6376715d98276585d8e400001d8a276205d86175e99d6a875a05d6617561dd56175489d3ea74d91d32274a14000074811d1c274321d0a174205d06174089cfa4739a9ce4173885ce0100001cde173705cd8273509cbcc725cdc8c500001c80671f85c7c171b21c6a1000000000000000000716a0000071605c44a00001c42100000000070ca1c30170b85c283705a5c12270291c04370085bf6600001bf416f99dbccd6ee2800006eb95baa26e71db9826e585b8c56e285b8816df9400006dd14000000000000000001b66700001b52a00001b50100001b4a36d10db4210000000006cf89b36400001b3226cc04000000001b2e16c6a800006c491b10100001b0e100000000000001b08300001afa76be0400000000000006bd09aee36bb0400006b98c00006b905ac8e6b184000000001ac4100001ac020000000006af09ab256ab89aac16aa09aa616a889aa0100001a9e16a499a82869f89a78369d84000069c88000069b89a6c100001a6256951c000000001a52169291a48100001a44200001a42100000000068f88000000001a3a200001a3246891da22100001a1e268704000068685a1626840d9ef1676a99d81673180000672080000000019b69000000000000019b036663199426619d980365f8597c165c18000065b09958a65585954165310000000001942500000000000001938500001924a6480800006468d91810000190c6000000000640198f0863b840000000018e83637198d82000018d61000000000635058c0a00000000062f08000062d118b2100000000000000000062a158a61000000000000018a0300001896500001892261cc186e261a8986246180585a36160400000000185236129183a860e04000060d08000060c8582e260b0400000000000006089400000000000006070c00000000181825ff397fa1000017f815fa9c00005f9897e41000017e215f8040000000017de1000017d265f4040000000017ce15f20c00005f1857c415f0097aca0000000005ea857a430000000005e80800005e78400005e70400000000179a10000179435e19d78415e00977e10000177c15de8577815da9d76810000176420000000000000175e30000000005d68975055d28c00000000000005d10c00000000174210000173c35cd8c00000000000005cb9172c15ca8400000000000005c98972030000171845c1296e125b49d6ca45b2056c045af856a4d5a80800000000000005a49c00005a38967aa59d89674159c8565ea5960d65610000000005921d646158f9162aa5898961e4583256063580895fe257d14000057c855e47578855de2577055da1576055c885708d5be256e895b6256d055a485688400000000000005670d58e70000158a200001586255c2d56a35590d55865550955025509d54010000153c200000000054d8d52a6000015262000015241000015202543295063541054fc400000000053c180000000014e65539040000538080000537094d06000000000532114c61000000000531054be3000000000000000000000014b45528a5484f51bad45aa00001454351310000050f9d43c100001438250c8c000050c05418c0000141615002c00004ff853fc1000013fa1000000000000013ee64f3c13cc14f18c00004f08800004ee913a0d0000000004e78400000000139a24e12c00000000138214dab000000000000004da0535690000135414d48534e24cfa000004ce0c00004cd0933210000133010000132084c68c00004c60531044c38530c14c18c00004c0892fc34be852f434bb8d2e83000012e42000012e21000012de24b6892b91000012b614ad052ac44a05927c249e8527620000000000000127414992126214978800004968800004950c00000000124e349304000049209246100001242248f0c00000000000000000000000000123a148835201047f08000047a291e61000000000000011d49474851cc3472840000470911be246d911b41000011ac400000000046a840000000011a24000011a014670919a14660519424648400004640400000000000000000117e945f04000045e85162c450c000004500513e10000113a200001138100000000044d85134144b8c00000000112a20000000000000000004498912034432910a14418800004400d0fe1000000000000010ec9000010ea1000010e81439840000439050e02437850dc14358c0000000010d22434040000000010cc2000000000432090c0442aad073c4182505a34158905030000000004128d036a40c0d02274070d01824048d00e24028900624010500213ff88fee83f5b0fd413f408fc843eb38faa13e624f9233e404f8e100000f8a23dea000003dd88f74100000f6e33d6a8f5623d314f4823d184f44100000f4213cca0f3013ca8cf2810000000003c908f22100000f1c300000f1a13c60400000000000000000000003c48cf02800000f0013b9b400003b80cede13b704eda100000000000000ece60000000003b304ebc800000eba13ae04000000000eb613ac0ce96d3a504e9213a404e8c23a110e72939b0c000000000e6a100000000039a04000039984e54900000e52100000000000000e42800000e3a400000e38100000e36100000e28700000000038810000038784e18300000000000000e16100000000038488000000000e10137f28000037e84000037e04000037d08000037c84de66370c8dbc300000db8200000000000000000000000db4236a94000000000da4336520d90236308d7e735f04d7a135d88d74100000000000000d68635718d58200000d54200000d50200000d4e134fa0d22e34804d1c234608d12334214000000000d02333f88000000000000033f04cf4433a94cd6a33504cd2133404cce133304000033208000033108caeb00000cac132a84000032a04c9c6322a4000032204c84200000000032084c7e200000c7c100000000031e84000000000c6e600000c6c131a08c50c00000c4e131288c42430f88000000000c3a200000c38100000000000000c36100000c34130c08c1ab00000c1813048cc10130384c08300000c06100000000030088c00100000beca2fa84be812f984be412f808bd652f504bd212f404bc8400000bc422f084bbe22ef04bba12ed0cba480000000002e884000000000b9a42e2a0b8622e104b8212df0c00002de08b7232db0cb6632d80cb5e12d688b5432d38c000000000b4a200000b4812d108b40200000b3e12ce88b1b00000000002c588b1222c404b0842c184b0032bf84afa200000af812bd84af412bc84af0100000aee100000aec100000000000000ae0600000ade12b70400002b320aca12b188ac412b084abc32a4d4a8c300000000029f20a6e700000a6a22971ca56329390a4a229188a34900000a32100000a24728710000028684000028588a14128120a002000009fc227c949f0127b840000000000000279140000000009e212751c0000274840000274049c2727004000026f840000000009ba226e049b4226c849b01000009ae126b0498ef0000000000000000000000098c100000000026284976a00000974100000972100000970125b08000025a8495890000095610000095222540400000000094c224f20919224128000000000000023ca48f0123b84000023b0400002379c8dc1234940000231988c41000008c2123004000000000000000000000000000000022d188a0a00000000022708882d0000087c321e84878121c8c870121b8486c100000000021a8485c721684000000000000000000858121410846521104000021084000000000000020e14000020d8482872090882020000000000000081e12051400000000081020000000000000080841fe9c00001fe0400001fd847f221fc0400000000000000000000001fb847e45000007e211f61400001f58400001f4887ca41f2047c61000007c41000000000000007b670000000001ec8800001eb8800001eb040000000007a82000007a610000000001e88878ac1da44754a1d48473ea0000000001cd9000001cc8800001c91c71860000000000000071040000070e11bc3c00001bb8400001ba886de61b7046da11b6046d231b2146c611b10400000000000001af106ae7000006a830000000001a88c00000000069e21a32468821a18468410000067a500000000000000676219b9065e80000000000000000000000000000000064c90000064a10000064620000000000000000000000063a6000006381189a4000000000000018888000018690000000000618100000000018508000000000612118198604118084000000000000017e900000000005f8100000000017c8c000017c04000017b840000000005ea2178145d27174045ce1173045ca1171885c41000000000000000000000005b2900000000016b88000016b04000016a84000016a040000169840000000005a22161b8584100000576715c8800000000000000000056280000055e21568800001560400001541054c20000054a11510c00000000053e300000000000000000000000000014ba0000000000000014a0c000014984000000000524114710502d138c04bd312aa44a6212904492912388480711f0847a111e044761118a844ac11188438710d08432110c0442e1107a000001070440a91018840410fd9c3f220fc043ee1000003dc90f6843d430f48400000f4043ce1000003c830000000000000000000ef183a8a0000039e50e70439a10e60439610000000000000000000e29800000de2400000dd8435cd0d68400000000035430d21834420000000000d08400000000034010cba400000000000000000031e80000031640000031410000000000000000000000030860000000000c08c2e4f0b71000000000000000b49400000b30c2ca10b2042bc60ae842b810ad8400000000000000aa9829a80a12c28210a00427e109d90000000000270309b8400000000000000999025e40941c24e109288246200000244109084000000000000008d98000008d04232108a90000008a0420ed083040000082841fe6000001fa200000000007e04000000000000007b18000007a841e81079841e03000001de1073241c820708c000006e901b6206d041b2106b881a2606804000006708196306504192100000000006388188305e20000005d84000000000174100000000005a1816610000000000580c00000000000000568c00000000015810000015230521413e504d9000000000013030000012a304a0400000000012610000011a60000000000460411040000000000428c0000000000000000001081000000fa703e040f6103d04000003c080e65039040e21038040de1000000000000000d83033940b8b02c100aa302a040a610000009e40000009c10241800000000008a30000000000000007c70000007a100000000001e0407040172803b1000f00001 0x2feef44401250cfee92cbd51908f5462aaa20d0ed3a32bb3e0caac0c3298880c50d3a04333e0108c0c0412a200ac9ac0139fc00487f001108800210f8f4dc34bd32fecf443ff250af526423b218a2e5234db4d0ca621e3143898134cee0422fb8104a7c0299fb80487ba0110810022f5065843c9930ec66283fea502ec46403b098a30f925043e3d10ff8934c3c19390f0642baf98d0ebe628c323102ec09403fd98a30c493443d4942f5094d43ca5050f0935c30a4d2fea92c3fd18a90ea341b938cd6d3231d8870c510ee04a4398104e2003533b00a8be402929c00767ea0121eb00441f8008c2f24d30bac4043a9930e7a628c3024d30bec404399930e7662843f49410fac4f3ffb1350f6c41c2e3102fe8c383fca4d90ec64e3c39932f4e63639d18a10e834fb4d8d36e4c341b4c0ca621a314439013ce1e04133a80d8be203529b80a49aa0139f880487a401107d80210d8c4d43431050a6c40bf9b0e108e64cbd318d903e34db928d062183144080134ce80362f800d67e00121e880441f40084333106fe4c38bd198dadb234033980d8bde03526a00441f2008432b1050a0c40bf8b0e2f44636b920d06a863374378ca621631434b80dcce40362f700d49a60139f780487a001107c00210b6c4042a3102f3e64c42d18a10db2504363d110b2934435993af3664c422990903a341b908cd6a843298850c50d2c0299f7004879e01107b80210cef44c2a3109088642bac98d2bea341a9e0cd620031434a80d67b60121e700441ec00842a3101082640baf18d2eb4640bae18d10cef44431990aeb6634a9e8cd50cc3298808c50d280359ee004879a01107a80210c8f443b025050c692cc1b18a90c433e4300cd6be6329a9c8c761fa31442f00d4d2601d9eb804879601107a00210c0640b9e18a10bc640b9f18a10d2f4443430e50cac3842ca4d90c264242018daea262842f8d0d038337afa0cd6a7432987f0c510ba04334900a49a40139ec004879401107980210b6f44c2a30e10a892c42d1908ea6640c1b18d906c62a8780c5278e0121e380441e000842c18810303298778c530300359e3004878c011077802078a01042b98a102e335c2b0ca61dc314c0b81050ac0299e200487880110770020eac640c293d110a8c42c1f990906863440b0cd61e431440700d67920121e180441da008c1a99021d83149e1004878401107600210a4c39428b0e307c636c078cde1e2314c0d80dc9a20139e4004878201107580230a6c39c2830e10b293742aa4cd0a692d42824b306663641998ab01833740a0cae1ca314c0a00dd01802b268004e7680121da00441ca00841d98a1074934417012109c01c425007108663441c24d109433442124d506e934bf824b109863542598aae403358848c5101204133780a8bd4029424807a7da0121d880441c2008bcfa50508293541a24d2fde92cb8f8cd621031441680f8cdc02a2f480a67d80121d800441c000841e98a105803c41b18a2eac94042198a0eac9344223d11084c38420a4b107a6363a998d106c62aa9d8c761fe31441580c8d2201d9ec804875e01106f8022eacc4041cb0e106a92c3ae98c61d031441500c90100299df004875c01106f002105202441400c107601c41cb0e21d431440380a507001e9e0004875a01106e002106ac383ab24da1d2314413809a77e0121d600441b600841fb0e507cc3841ea4dcea693641e24cd07492d41ba4b106c63741a188301a3374190cad02631f8730c5302a03741800ad04c026405807d00c01d267804e76e0121d580441b400841918a106062841424d104e93441498a105263441530e105293641424b104e6208738c5104801241218a2e3a0284173d1105ac38416190505662941318a2fdc620b8e0ca620e3144128079046012426bd15090f44423b0e108c643bcd990508a63742018a5066628bf698810623434090cdee36329aa08c7e20c314417810d04403e40500dd00a035348007ccd601e2f380749980139f2004874e01106c0021032c4040b3101034934ba918a103062840dbd11034c3d40cb0e102e93e40b24b102a64240998a899601106b8021026628410494103ef4440f252903a94140e24d5028934bf5a4b1024642bcd18aaa8032a33500a8bcc02926500441ac0084073101010634407bd1101c92c406990901662a40318a1016628403a4d1010c38403a4b1012f4440318a1020f4440624d101464240299010e0f454373d110d494342e24d509e934bf524b1042642bcc98a9022343afd0d06e34335a9f8cae20a314402010cd1e02b33480a8bca029264804e7c00121cf80441aa0083bd9932cc632833181010032504001938ef064c3feb130e9864033100d0e92634bfebd10ffac38bfd9908ff66363a398a0ff66343308070ffd2503fe2500ff464e3a318d0cc00284014940ffef4ebfcb138ff294e3e11938ed8640b2f8ca0cbe0343f4b0e2f306368820c50cbc0362ed00d49900139ef804873c01106a0022ea06343fb4940fea64ebc59932e9e6283f79930d800348720c50e180353f900a67660121ce80441a60083f83d10fdec383f70cfa1b231438500767540121cd80441a40083f63120fe6f453f8bd10fda6428718c50fd60432eb8104e12029263804e7640121cd00441a20083f4b0e0f686363fbb0e0fe89373f524d8fd092c3d998daf2e62ab8b8cded923358818c50e1003735d80d4cba02a2eb00a498c0139ef00487320110680022fbcc4dbe9b132f80c383ef1934fa664c3e01882f6434db2e0c7abaa31d8678c50f6404d32e00d8baa0359cc00487300110678022f7cc38b470c7619c31432d80d8ba40359cb80487280110658020fc8c38bdea4b219a31432d00a8ba20299cb00487260110650022f78c383f19900fc431d8660c50cb20362e800d672a0121c90044192008bddb0e2fca936bf0a4c4f8a6373f298a4fc26263dd9882a6c337b468c7ecb031eae78c7619031434680dccb00362e780d4a6c01f261804e71e0121c780441900083efc940fbcf443e22536fa29423eea506f7492c3e198aad1831d8638c50fb804a32a80a8b9202929a007671a0121c3004417e0083e60120fb401c3eb0070fac3343dfbd10fa0942bdca4b0fb06353eb8c7618c3143d70104ca802a2e400a4faa01e9c6004870a01105e8020f7ef44bdc24b2b9a3418628c50f9603e32980a8b8e0299c5804870801105e0022fa0f443e830e2f9433eae30cd6f6032985d8c50b8c0413e500c8f600299c1804870601105d8020f98f443e5b0e0f94636bdb98821883143e48078f900123ecbd14fa8f443e9b0e0fa46433e898dcf9e636bdb1880f9c343ae60d06f62337a9a8c7e1863143e6810cf8e03e3d780dcf5a035345807cc9a01e2e200749840139c4804870201105c8022c8c31c32300d0c8a01c3e2c940f88c4e3bc3132f8694e3e1993ac8831c32200a0f709403e09920f7a6343daa4b0f7e63d3df18a8f786258610c50c8602a2de00a67100121c000441700083dcbd10f7092c3db8cfa1743149c100486fe01105b8020f6ac383e030e4f76c383dd18dcf6c636bc598d4f686208608c50c8401e2dd80749820139c380486fc01105b0020b9ac4c1b78040f606341b700406da0102e31900f606341b600406d60103d73d106d40103d93d10b9894c3d8a508f5e6423d699006ce0103f33d14fc0f44beda50ef8c942bc3a506f6692c3ed990cf8c6423c39904f8462b3d99882f58343a998caed1431fb208c7ab7431d85a8c50f5804334500acc8202a2dd00a4a6601f25e004e6cc0121b3004416a0083cc3d10f0a9433bda508ed692c39c8cae1683143200108b7204129900749760139b280486840110508022e98c403b12530ec06343d4c940f5094e3c22534ef094c3caa504f00935ba324d0ed492c3af9900f3ec4c3af2500ebac403d29900eb89403588100ed2c383ada500f486318550c50df804129880a4f4601d9aa00486820110500020eb06343aba4d2e96334bab24d2ea86283ce80f0eaa6283aa18a0f3a33c3d03d10f3ec383a998a0f3c33e8548c50f3803e37d00a4a6001d9a9004867e01104f8020ea46342978070f4cf453d13d10f429433cda508ed092c3a898d0e6e32b8518c50f340432db8104df203529700749740139a6004867c01104f0020ece92c3cc3d10f289433c5a508ecc92c3a79908f2d2503c23134f2ac413ca30e0efe936b830d04e683298598c50c7e0369b18048f140483c630e0f229363c818aa16431431f00d8b6c0353c780a8a5a01d9b1004867a01104e0020f18f443c53d121623143c48048f24f453c73d10f1a9433bc2504f1692c8580c50f1003e31e80a8b6a02929600749700139ae004867601104d8020f0cc483c13d30e9c6403c2c940f08f4e3c1bd24f02f443c03138efe94e3a69938eea92c3b93d10efa93e3be24f0eea3403bcbd10ee8f443baa500eecf4c3ba3122e969343a598d0edec383b93d10ee2c423b83104edcc40ba52508e946423bdbd10ef4c433bc3108eeec3d3b9b0e4edac38ba32508e8c6423b3b0e215e31431e00da6b60123a218d0e869343b4bd10e826288540c526a20123b3b0e0e806363b5b0e0ed49373b424d8ecc92c39f98dae0a337b5b0cd615c31431d80aa6b00123b0b104eb2c403a830e0e986363a29882e083418568c50dea04131d00d8b680359ab804867401104d0022e929343a498d0ec4f443b0b0e0ec06423a718a4e8e6283a21882eac9403ad30e0e8692c3ae989614c3143ae007669e01219c80441320083ad30e0eac6363a1188214e3142d900d66a001219c00441300083aa8cc0eaec38bab24b0eac620baa0cca12e3143aa00ca66c01219b004412e0083af30e4eb6c383aca4b0eb06373a998d8e8262039f0cace6431f8520c50ea40372d880d4e7802b25b804e69a01219a804412c0083a83d10e806203a72500e929403a5a4d0e90634ba4b0e0e9292c3a41880e98f443a524b0e8e6343a124d0e86c383a1188214a3149a70048e8ac383a218a4e826283a01882e043298560c50c7201e9ab0048e7c93439e24d0ec8f443b1a50cebe9353a8a4d0e9e92c3a698ace8c62a39f9880e7a343b808cd4e6231f8558c50e7604337900d4c7002a2d800a496c0139aa804866801104a8020e6694039c3120e6464039b3130e6693c3993100e7325039bbd38e6ac3839a2538e6264eb800d38f54f443d3b10cf32c423cbb0e0f269433c3a508efc9373b624d8eca92c39d190adfe343b5a8d04e6032b8510c50de20433540104c6e0362d780d4a5601d25a804e68601219980441280083943d34e44f4c38c3d10e2494d38724b0e0e64237f18a8dda34db1b0caab5c3298498c50d0004228d00a88f60121210040482010120004047e0103964940e5694a38b2504e22935386a4b0dfa62a3780d06dd8335b198caab543298480c50a3202a23d004847c010382190047a010381990047801011d0040e532503943d10e4e64e38098d2964341a950cd6b523298478c508f201211c0040e3e64c11b8040e46f4438630e0df8636b190cdab503358470c50a3003636c80a08f001211b0040d9a02811a8040e46f44385a4b0e3c64237d98aac6232aad38ca611a31428b80a88ee01211a0040df464c1198040464010118804046001038e8040e40f4438fb0e0e3c92c37d1904e1462038e0cfac5e31ead28c7611631428b00788ea0121138040e4af453923d10e44c38390a50ce2a937384a4b0e3664237c98a8dde337b438caec5c32aad20ca611431428a80a88e80121118040e32c3c1110040e31250a588d36dd6341acf8ca6112314239804844201037c18a044001037b98a043e01038b3130e2ac4037b18a043c0102fabd30dea62810e8040de862810e0040de662810d8040be693410d0040e272503893d10e22c422fa3100e2064e37918a2d1234d2590d06d103298490c508e401210b8040e16c4010b004042a01036000a042801010980404220103863d10e1692c385190a11831423880484200103873d10e1a9422eba500e129342588d04dd63358488c508e00121078040e06c4c107004041a010381250041801010580404140101048040e08f44381b0e0e0492ca580cd6b3c31d8428c508de0121040040e0f2503833104e0ac38380a50295e34db750d06a52329ace8c7610831438000d88dc0121028040df6f4c37a1930a2801c1020040df064037998d0a2601c1018040a24028358807040401028880704020100ff8040df8f4437db0e0df494237b98da10e31428800708da0120ff00403fa0100fe0040df094037ba4d03f60102d931003f40100fc80403f001037abd10de8c38379a4d8b629342580cd611031423600483ee01037f4940dfac4e2dbb130df2c4037b1938de46402578d34dd43418430c50a1e01c23580483ec0103783130ddec4023180408c40102308040a1c01c2300042ddb250376bd12dd8c42344b106dd6c38376253ad1294d375a4b2dd463637518aaa1a336b3f8ca8cfe03628680a88b80103974940e5ac4f3953138d36c4d2fd3130e4cc4138d3100e2ec3838a253ce1e94138424b0dfe63637898a8ddc34f2570d34dd2341a940cded0c32bb168caab383298418c50cfc03628500a88b60120e40040dc2f4d36bbd30d9cf443642534d8692c35d1908d6862a3530d36c5832aacd8ca610431428480a88b40120e38042b3401d8408022b323298400c50dcc03422c804838c010365bd10d8492c35c9908d6662ab428ca8a1002a9918040d94f44372b0f4d8292c35c1908d6462aa938d0cdc8335b420caec5632aacc0ca60fe31428380a88b00120e280403880100e18040dc5250370bd10d48341a930cd6b2a32983e0c508ae0120e1004038201036aa4f0da8c4836fa4d0dbc0280e00040db60280df8040db6634366b0e0d8092c3588caac4e02aaca00a60f60083663d10d8cc4135fb0e0db893535818dac4c336ac98cd60f431428300d8db402a36c80a08ac0120df0040d98f44369a4f8d7a92c35798aac4a32aac90ca60f231428280a88aa0120de804037801036a80a03760100dd0040da8f44369b0e0da432983c0c508a80120dc8040dbaf4536c3d10daec3836b250cda293e363a4dcd8a93535e24b0d5c62a3528cded0632bb118caab1a32983b0c50a0802a229804836c0100da8040d9ec3c0da0040d9a0280d9804263a01036630f4d96335ac38ca60ea31422900483640103673d14d94f443518d0e946341ac30ca60e8314228804836201035698a036001035618a035e01035598d035c0103633d10d546280d68040d90f44363b108d8ac4035498a035801035eb1003560109908040d8432983f0c508a00120d50040d800280d480403500100d38040d7ef4435f30f8d7a92c83b8c5089e0120d30040d86c39360b0e0d789363510cdc94633583e8c5089c0120d280403480109890040d6ef44a928cd4d72329ac28c760e031422680483460100d10040d6ef440d00040d74f4535c3d10d6cc383508d0e942341a920ca6b0831d8378c508980120ce0040d5ef4c3569930a0601c0cd8040a0401c98d0040d663358398c50a0201c2258048334010355a500a00028358807033201027f80703300103583d10d5ec3835618d8d546348390c509fc01c225004832e0100cb004032a0100ca0040d56c380c98040d5ac3835624d8d549340c90040d68f453593d10d5cc423549908d403432508d060e231427e80708920120c880403200100c7804031c0100c68040318010a918ca031601027e0070314010353c940d4cf44352b108d48c41351b0e0d4492c35098d8d4062aa910cdad0432a27d80a8312010373bd14dc6f44370310cda0c42364b0e0d8894335da4b0d6a63635418a8d3e3432500d06a42337b408caec4432aac18ca60dc31427b00a8860012089004293a34da900d06ae232982c8c5085e01234e4940d12341a8f0cd6ade32982b8c5085c01234ab130d2663434d4940d2494034c9938d10341a4c8cd6ada32982a8c5085a01234a3130d2af4434a30e0d2664234898daadc335a4d0ca60ac3142160048d2263434bc940d2c94e3492500d2064eab80d34d0e341a4e0cd6a3e32982c0c5085601234724d0d1b2503462538d1664ea4c0cd6a3a329ab60c760a83142148048846010ab725028d2334a860ca0844010344bd30d10c4cab82560d0e94ca340d02a163342140160cfe04c2108040604040a7d00d288c34ca7c8d00d0a034210004288a334a7c0ca083e0108b780d0d09250341a53a886340a7b8cd0d0404e20d80428be034340494085004d33f81048d4035a8e00a6ad601d8298020d3b25034dbd38d30c4e347a538d1464e3430d3cd0234da4b8d06a36335ab50ca60a431433f013883401233cbd10cd063e33198d4cbc6203200c78c420439770104c1e01eab480760a200833dc940c6a04130e80d6acc01d8268022aca01d8260020cf2f443381908cac34231a010cc50041ab1807609400833118d0c7431c3308c70cef25033018a0cec34e31e8d30c7031c3370d30c4e040338b0e0c6404197680d4ce601d8280020ce2f443360d0aac804131800d6096008337bd10cdcc3833698f8cd862031780a65d401d8278020ce8f453393d10ce092c3358d08cd4043ab38104c5c03530d80ae5d20298270020c94340333bd10ccc3423240cd0cd0f443329908c8e3423070070cc4f443308d08cc6f443301908c883423068070cbcc383210cd8ca634c32d0d00caec383260cc8c8c32932d8c74cb231a3218c525b8035306004aac40118248020caef443270d0aac20118230020c8a31c328a4f0ca2c38328004609000832a3d10ca6c3832918f8c9e63c32718825b401d8238020c9234032530e0c9292c3263d10c963423240cd0c160103233d10c8a3423050040c86c3832e3d14cb0f4432b24b0caa3433268d08c7a3413238c98c8831d3210c50c3202b96b80a4c12012ab0004608a00831e1880c7cf4431e30e0c7233631d3d10c723143203d10c7e64331e9908c7662031c0d08c6264c8f80100c30034ab21930c606408f780a23dc03431380723da0348f50070c64f44318b0e0c6092c3178d08c2e02a8f480a0c6d25031ab104c68c38319993aace64c3171900c2c0368f300d0c4a64c8b58100c52f4430a810a2d40408b280d0c52f44312190a2d203431380722d00343133d10c4ac3831224b0c2402a8b300a0c58f45315bd10c54c4331430e0c4664230880da2ae03430a010084c9403101900c3e3403098130c3004030e3120c2e04030d3120c3094030b8d0083c63430a00d0c2af44309b0e22ca9423090d08c4325030f3d10c3ac4e30d9938c3234e30b0138c2204c3070cd0c1cc3830500d8c16028305b0e0c18f443050070c1ef443068ca0c1204233e3d10cf4c4333c30e0cea6433349908cc863232f98a4cba6203208d08c6e31e316810cc4404130800de5ac035304007aabe01d8220020bf2f442f224f8bb492c2dc98a8b043432b88cacad232a2af0ca608631427a80a8bc6c3c302c940bc49302d68d04afc335aae8ca60783142feb120c069342fb3104bb2c38300a4d4b706362b40cdaab833581d8c509e803630000a8bfaf442fe0ca60743143013d14bfef442ff250cbf693e2fa24d4bae92c2db98a8ae032b2b38caaab432981b8c509e602aaa98ca60643142fcbd10bd69422e51908b583432cb0d06aa03298180c50beaf4c2da18a09e40282d998d0b646282fb3d10beac382f998d8b626282b70ca60723142f9a4d09e201c2fbc940be8c402f91938b6a64c2d818a0ade34d2d48d04ada3298210c509e00282f49930b283402f630e0b503412f78ca60823142f63d10bd0642aa90d04b4c3358188c50bd4f442f4b0e0bd06202d28ca60803142f83d14bdcf442f6a50cbd692c2f39908bcc3432ad0d04b483352be0cae07e3142ef0ca606c3142f1bd10bba32981a8c50b826402f0bd10bc06422df98d0b463412d10cd60683142ef3d10bbac422d1a508b7c6422d08d08b123402f23d10bc4c422efa508b7a6422d00d0cb103412ee0ca606631481f0c50bb2f442ec30fa0703142ed30e0bae9362dd98d8b3e3372c30cd607a3142e6b130b8e64c2ea2500ba26402e5b0e0ba69312e198c8ba46292e81898b786202b10c78a9e31d8178c509de01e2e6b0e0b8c6362e5bd10b8a642aa40c760543142770070b90f442e3b0e0b8c6362e2988205c3142e01900b82c382e024b20583142e1bd10b846422df98d0b7c31d8158c50b78c388168c50baaf452e7bd10b9c9432e62508b9492c2e4990cb886422da9904b7a6262dd9880af432b2b60c7cac031e2a38c76052314276807a0503142760070b6694027580a0b70f442d898d204831427500709d201c2db3d1204e3142740070b64c402d9b0e0b6492c8128c50b68f442d8a4d0b3c3358130c50b72f442dbb108b6a9422d81908b3a3432c20d060463142738070b4e94caa92530b4c9402d5a520b3c62827300a0b283282d43d10b4ec382d324b0b4a6422bc8ca8b4694c2d12500b423282cf19009ca01c2d74940b5ac412d630e0b5494e2b7a534ab494c2d4a504b489402d024c8b3e92c2ce98a8af03362b58ca89c802a2c92530b343282cbbd10b1893e2cca4c8b0e92c2c298a8aee34227180a8b2ef442c725089c40282ca0ca0b20c3c2c830e0b26f442c930e0b2293e2c7a4f0b1c92c2ba0ca8b143282c530e0b18f442c5a508b123282c3b0e09c201c2c2bd109c001c2cdbd14b30f442cb30e0b2a9432c6a508b109322c324b0b0862a2b98cd89be02a2bb0d00b029402c01900aea34c2beb120af23402bdb120af26402bb0cd0aeef442bab0e0ae86422c14940afef442bf3138af894e2bd1938af034e2b98d309bc0282b725009ba02826e00a0adcc4026d80709b401c2b8c940ae0f4e2b7b138ada94e2b61938ad634e26c80a0aca92c2b43d10ac892c2b2b0e0ac89362b08cd8ac4f442b09880ad2f442b3b108acc9432b1a4b0ac0342aa9bd10ab093c2a9a4b0ab8f442ada4faaa492c2a618d0aaec382ab18d8a946282ac30e0aaa9362a498d8aa6c382a924d8aa292c2a418d8a9c6302a598d0a9892c2a59880a9cc382a698d8a946282a7bd12a9092c2a49890a906202af3d12abac43aad310aaa0c382aea50cab49422aca4dcaa89302a824b0a8e6423033d10c08c432fd3108bf0c382f8a50cbca9422eda4c8bac92c2dd1908b5e62a2ce0d0cb063412b90cdcad432b2af8ca8a8c32980c8c509b002a29918a093a3351770cd0a403298368c509ea04c20c8048a7ac4c29898d05da34028c0130a6064c2981930a766341750ca0a2c0342978c70a872502a12538a749402a09938a5c62824e0cd45d233428f8ca60d43142a001389e604c28a810083001229e3d309e404029ebd10a78c3829d9908a7263624d0ca60d631420b8048a7293427880a0a7d25029d3100a7064e2961930a3c34d2950d049323298360c509e003420b00485b832827781005b432827700a0a6d25029ab138a6864e296193093032916b8ca0a3a31d8348c509da03420a804a0d031427601008280122890100a62f44298250a0cc31429781089d404028800d082601227480d0a5af448338c509d00282090048a64f442973108a589422948d0ca483418328c50a1e04227e81009ce03420880489cc034202804082004c28701009ca0342020040a3c9582952530a52628a350cd0a383282078160a1a04c272010080601029298a09c604c20100409c403420080409c20402000040a4af44291810881404027000d07fe0102918c70a4f2502932538a48628291013881204c26f81007f601026f01309ba04c28601009b803426d80d09b40342904940a3ef4e28f3138a3a64e28e0d38a1604e27b81309b204028bbd30a2831c0f800a0a2631c0f780a0a243280f700d0a2231c0f680a03d401c28c3d10a2ec3828b0d08a2031c23480a43d202828600760c8008288b100a24c38288a4b20c600828a3d10a269422752500a209342080104a1c0358310020a1c31c22f80a09bac4c2863100a3525028cb1389e6c4c28ab100a1e31c2078134a1a04123400a43cc02828580760c2008282bd30a0631c0b580a0a0431c98100a09f401c2808c70a1003522300a42d402827c80760c00082800ca02d203427f8c702d00282833d10a0ac3827f0c7088a0290b300a09f001d82f80209fec4028100a60bc00828030e09fe92c82e8020a06c39280b0e09fc93627e00dc81403582e00209f831c0b780a09f403427cbd109f0c42284bd14a0ef4428231089fa31c27d810c81204122180a42ae02827b80760b60082760c709bc01d81100209d632827a3d109d431c26e80760400082793d109e23422740d009b804127300d6042008277bd109dc3422740d009b601180f802203c008275b0e2038008274b0e203a00827630e09d493627418d89ca03727000d603600826e19309cc6402728c709b401c2708c709c2c38271bd109c46422700c709bcf4426eb1089b894226d8d089b404227abd109e6c4227819089da3422738c709c804326f81049b201d80d0020a8925029fbd38a6e94e2999938a566282940d3ca4234d24b8cd45ac33428d8ca60b431428501389ec04c26c01007f4012a644940990c38a5da538976936a4e993893a636247188283234ea178cd885e04e20c80da9a4f4c25c256096c9342591930932634a170d628f234ca168cd08e404c20b00d09a2f4ca3c0d309a8334a5ba4d2934634a0b8cd0858034a68bd109a2c38a67a50899e9362461880996336a65810899c63026724d28ec634267a4d099a648a3a8cd0996934269c9409a4c41268310298ec38266253a974936a4e18d89166202650d3a8e8340a0c0cd885603623880d0990f44263b10898294225899089586412519900914620a398d0a8a2340238010889c0402628d0098863025f98f297ec3825fa4b285462aa5f0cd897c32a21500d8987250a61313a970c4da60b0e098494e25c253498292c260192497a648a4c18d893062a23f988282a336a148ca885203620a80a882802825ba5008da04020980a097264820900a096ec4025819028de340236010097725025d3d38970c4e25b253895e64e255993494264c23e98828dc34ea260d308d604e224813082202825818a09606402080070967250a593106962c38259250496292ca5798d895e62aa078cda85032a21400d881e02a20700a095b250a563d10958c38a55a508956936a4f990893e63624a188281a342a138cd884e04220680d894e028a523d1094892ca51190895063625118aa818342a530cd894c03620600a8948c382058070944f442050070952f45252bd12946c38251a4b294263625098aa81233620480a893e658a240d6088e05824d25008d20402220100934c4024ec940938f4e24db0e093294e24c193a8d434e234013888604c24a9902884340221010092a64c24b256092864ca208d3088204c24019309103402439932922340248810091ec4824299308fc64ca130ca087a040242190091893424199328ce334241193287c33421e00d090ec3ca1d8cd0876034a440cd091003424324f0908628a330ca286e32821b00a0900c41243b0f890ac38a3f2506906936a4124b08fc64124198d8904620a328cda86a334a040caa84a31e23280d886a03421280a881001e2403d3086603423f2532868340219010080e01c2493d34920f4a2473d1291ac4da45b10a914c38246a53491694224524b091264e24099308fe642a3e98d88fa62aa320d0a862340a030cda84832a232010886204021200d880c02a23bbd308c604ca3100d08de634a0280d08ec33c23c3d108eec38238a4b08ea64223698a88d232a2338c5284402aa3081008d8628a1181308e293423080d08de940a300102808028236b1008d864023001028be040234b1008be0402330d008cc62822f00a08ce9342328d308ba03422f01028c6f44231b0e28c4936211a4d68c292c231190a84664123098828c032a2300c7a8be02a22f80788ba00823dc9408f4c4e21731348f2c4123a31008e6c3823925048e092c23718d88d662a2350cd88d032a2320c508b8040a0180da84202a22abd3031e04c2293d108b2c3d22824b089a64222598a888c32a2200c5280404299180d284002aa0080d08acf4422ab0e08a893e227a4b089462a2228ca887e3140c700da83e02a98e80d08a4f4421f0c5031a04299080a08a0c38227a4d88783140c600da80003498900a089af4421a0c503160429ff80a2634034225bd10894c422190c5031404298100d088cf44222b10888892c0b7810888464c21c8d0252802821c0d0086e3402198d0283c01c21b0d0255402821d24c887292c21c18a886e6202198cd486c3140a280aa7fc01ea0e804a7fa01c2199900880c3821fa4d887c92c21e990487862021d8d0886a34021a0ca886431e0a200da7f802aa0e00788b4f4522c3d108aec43229b1088a2c3822724b089863622498a88903372238cac88632a2208c548623140c4810a7f6036a0d80a88460402162500858940211010085434820f00d083a034213253084a34c20e0100846c40211190083c64020e8100840f4420f9908838008217c94085cf4e216b13885694e214993885034e2138d34848314210813883604c20a18a082e94020998a082ec40209193080a0402091930828f44209b1088249422080d0881c3412050d0080e31420201087fe0402080c7081c6282058c70816c382063d1081431c1ff00d07fa0342040d3080e31c1fe010080a6402020c7080031c20030e07fa0081ff01007fa0102013d108026421ff8c707f800820cc940830f4e20b253882a64e20898a081e34e2068d3481234c2030c5080604e1fd81309ad250a6abd3e992f4ea633d109aac4f264b13898cc3825e253a96a94225aa4d896864f257193895464d250193293c643a4b990893c63724b98d892662123e18828b634ea180d327f4342a0d0cd88b604e21801308340421fd00d87bef441cf24b06ca6421a118a861c34317e0cac5dc32a1680c545243141e731306ae64011e813079863411d80d07966341fb0d204740341fa0cd07e632811c81307ef2501e525007ea64e1ae19306aa6341f90d246623411850cd452031411c0100792c401f6193046e0401ee3104790c401ceb0e06826361768cd851e31411b010078e93419f99304660341e024d04640341dfa4d07d233c11880d077a62811780a077893411700d077693411680d045602811500a077231c11480707d2c381ed18a47706281ce18807d031e1f38c747cc31411400a07daf441f630e067e6411ec98a476e6281cd98807d633e1f50cf47ca33c1750c7851c31411380a044c0341db24d044a0341dab1007c63341f10ca04480401f83d147def441f7250c7b09351da24d073492c1f2190867c62a1f08cfc5f432b1748ca859c3151468c504460341450c507bef441d9250870e6421980d0c63e3411668c5451231411081083620401edbd3067462810e813067263419c18a066c6401ed0cf07b8f441edb0e078e9421ec99087ae63619a98a05ec3291408c507ae93410d00d04320401ea8d007a832810c01307bb2501ec31007ac64e19d99306686281e98d2465e34117a8ca44fc31410b8100786c401d8193079ac411e0b100766c381aa18d84fa3141e3a4d06a464c1a818d069e6341e60cf079cf441e6b0e078e9361e5990875e6361a698a061032913e0c5077e6401e130e075c63613d8c5066c6401e318a078a0281d618d0784c381df18d84f43141dd8cc07743301dda4b07746201dc8c50780c381dfa4b066c6351df188077a3321de0cc477033013c8c5076c3281e4b0e4790c381e3a4dc7889331e1a4b478292c1db98d875662a1da8ccc74c32b1d20c9c59631513c0c50766f441d519084ee3141d6a4d075893419b18d075cc3819b24d875a92c1d6188075232513b0c507529341d8bd10760c381a9190475e6291d598a07546201d40cf44ea3141d324d07443281d124d0748c401d18cd07423281e8bd147a0f441e7a50c7949351da24d076492c1d3990869862a1d28d0c74033f1838cac59431513a0c504e231410a00d042401c1ce0cf042201c1cebd107366421380c504200281cf30e07349361bf18d865c33718d8cd45923151378c5041e0360d280d0716c4c1c219306de04c1cb25007266401c88d00710c381cba4d872a9311ca18a47246261c0188072032516e0c784be3141c70d20718f441c5b0e07066361bf988071433e16d0c784bc3141b700d8710f441c119086f433d12e8c506d60401b680a070af441c230e07066361c118804b63141b600d86d40341c030e06fe6361bc8cc44b43141b481006fa3341be0ca06d004c1ba8ca06ea3341b900406e40281bd30e06f292c17998a85766201bc0cd86ee3351bb0ca86e83291b98c506e20121b68ca06da3281b5b0e04b20081b480706dec381b718d86d83361b50cd06d003112c0020730f451c7bd1071a9431c4a5086b89411c3a4b070c6431c099086766411bf18806f633f1b80cf460a32b1790c7c5ae31e15d0c544ae3141b381086b6f441a50cf44a83141b20d2041a0401af8c746bc3141b13d106c233e1b00cf46ba33c1290c5062e6401ad0d003420401adbd106ac9421a8990862c3411ac8cc44a231410601083400401a825004160401a718d04120341abbd106ac92c1a698d065a3351a48c944a031410400d069e94019b98a066c6281a98cf069c6341a830e069e92c19b18a869c6201a40c6449e3141aa3d106a49421a8a4b069a6341a38c9449c31418a8d3033e04c1a424d040e0341a424d068c3341a318d0694f441a4b10868e94218a19045706201a28d0840c0420ce81006caf441b1b10c6b8c421ac30e06aa9421a619086583431898d046963371a20cc456e3151268c5040a0420ce010049431419ca50040404019b98a040002819b18a068033c0ff80a0682f4419fa50866a6341248c503fc03419ebd1067833d1238c50670c400fd010066e33019cb0e067092c19b18d848c31419d3d1066a9341958cd448a3140fb80d0684f4419f310867694219a19086543431880d0456a3151220c503ec0420c8810032004c19698d031a04019598a0318034196a50031604019599003140401994940662c4119830e065e94119724b065863619518a86083361788ca85663140c4810065003419280a064a328190b0e063a62018d0cd862431e18100d85280081903d1063892c18c990864c63618898a86023421498c5064803619180d06420341903d1055c31418e80a0638c381568c5063402818b8cc0632f4418c30f862cc3818a8cd86283311510c50624034188bd10542314193bd14644f4418fb0e063c94318da4b062663618818a860633717f0cd85e032b1580c545403140bd01006003400bc810061a94018619005fe34c0bc01306109400fa8100612c48184250060cc4818100a0600334180bd105fec381874940616f44185313860e94e182993860834e1818d345fc34c14f0c503e804e0bb01303e604017db1205ec9400f901002e40340b880d05f2c4c17c19302e004017b31005e89481798d202de04017e49405f4f4e17bb0e05ea94e17919385e234e1780d345363140f881382d804c17224b03dc0400f601003d602817598f03d4028176bd105d893d17124b05d43420f480d02ca0400b100d02c2034173b13053a64c1730d302c00401700cd02bc0280f400a05be3340ae00a02b601c0ad00705c063416f8cd02b202817230e05c694217124d85c264216f0d085b03360f380d82b003416d98f05b8f4416d25085b263d16c18805dcf44174b1085d0943172a4b45ba92c16b8d083cc0420ab810057864c0f2810058e3401630d0058a64c16a0d005a6040168b12058664c15c993055e3400aa810059693416119303c8034160993055c3400a9810056c64c14e8ca02a4040160190059693415f993057c64c1568cd02a2034162b0f05563340a800d058e33416300d058893c16018a03c60281538cd029a03416018a054c3280a600a0578c41162b0f8586c3815ca504584936160a4b056c64115f98d857c62015a0cd85623351528cd053e32a14e0c783c40360a580d0578f4c15d8cf05463340a500d029203415cb13054434015c0cc02900400a380d056c94c1508d0028c0400a280a056834c0a200d0564c3c15899305463401538d0054c34015624f0554028154a4c855093113524b0546635153988054c31415224c0546940149b0e055e94115724b055a6201558d0854a3401510ca854231e0a080d053e34c0a0010027e03409f00d053a64c14e0d3027a04016abd345a4f4a1683d1059ec4d167310859ac381662534594942164a4b059064e15e993057464215b98d856a62a1598d085603411500d0053c33614d8ca83c204209e01004c034c1370d003be03414c24b052e62a146188050e3351398c504da03612b0078498012145a4b050c64113918804d834212a8ca849631e14b00d04d434014a00a0514c38149a4f850a64113898804d234212a0cd849431e1298d304d034009c00d04f86341290d004a03280ee80d04f69340ee00d04f231c0ed007051ec38142190450262913c18a04e06201338d0851c3361248c783b202814600d0516c3e14530e04ee6361330d084ba3360ec00d826203414330f049034c1328d0026003414380d05006280eb80a025a02814330f850ac3814224d84fe6361418d084b83360eb00d8258034140190048c31c14018a03aa028140a4d04fe64c1238d0048a31c0ea00d04f49341278c704f692c13d18804c833613c8ca84ec31e13b0c704fac3813e18a44f062813b98804c634213a8cd849c31e13980a03a601c13924f84e292c13818a84c434212d0ca83a402a09280a03a202813680a04d663c13518c02460281320c703a001c09080a02400281320c7023e01c13025044d893e13724d44d8932134a4b04a664113418d44ce62a13318804903411328cd44c632a1310c5039e02a08f00a04b202812c80a04c0c4212fb0e04bc63612918d44ba62012e0d044b63361238cd44b431412c00d84ac03408e00a02360341278ca039c0281278ca04aac3e12a30e04a694212924d84a292c12818d849c3360e680d823403412600d048c3280e600a022e02812318a0396028125b0f8494c38124a4d849064212398d848a3360e500d822803414cb10c52ac3e14930e052294314824dc51a936144a4b051064314119044fc63713a18d84de6201308d084ae3361268ca848831e0e480d822603411e3104468c4011130e043864110b188041c3361020c7831e0410f800783c00081203d1047e63e11018d443662910a988040631e0c700a43de01e0ef00204163341050cd047603c11ebd10478c3811d0d0841032811c80f43ea0290ee802046234011ab0e042892c1010ca83dc02a0ee002046ac3810998804603361008c783da01e0ed80203fe34011680c0458030116a4b04586201090c50456012115004445200811930e046292c11818803fe3351088c5045e03211700c44500300f500483b400811300a044a01c11bb0e446cc3811a24b046663710f98ac4206201138cd83fc31e11200cc3e401f0f480783c80090ec8020444f440c680d43b00080fe8c703f831c110250043e9340fd8c703f431c0fc8c703f031c10c80d043af4410e30e043693610d0d083ee31c10c00f43a8008109a4d042403010a30e04266201088cd83a600810b30e042a63610818a03180290e9002041494010498d0416c3810524b0412620103806439c008103a4d041cf44106a4d441892c10418d0316035103009439a008100b1003f23400fe8cd03f032810000c0404c38100a4b03fe6360fe0ca83980080fe98d03f86280fd30e03f292c0fc18a83960081023d104069420ff24d03f63420fb8cd03140350e500203ea9400f9a4f03e4c400b781003dac400f58cc03dcc380f6a4b03d86310f418803d40360f418a03e0f440f7a5083d29340b298d43ce6200f18d003c66280a280a03cac4c0f224d03c434c0a200d03b69340e880d039c01c0ee24b03b66200eb8cd43a63140e800d83b402a0e600483ae6280ea8ca03aa3400e580403a631c0e898d03a031c0e70ca03986280e580a03c0c380efa5083bc6360ee98a43b26280ec18803ac3410ea0ca43a43140e7810839a01e0e50048484f44120a50c47c94211c24d4446934110a4b043c64310b98d441e6201028ca83ec31e0c480d43e802b0f8807c3cc01e0f080243920080e1b10437ac400da30e03606410d598803483360cd8c7831e0410b5807827600809d0020364c380e324c43546200d18cd833431e0bd80dc2ea01f0b500782ac00909c8020388f440e1b0e02ee02909b802037693c0e098a0366c380d724d435292c0df98a433232a0b480a826c0080d9b0e03746320d3988033031e0b4007826a0080ddb0e037492c0dc00c42680080dc24f0380c390df30e037a92c0de18dc3726320d798ac35a6290d3188032e31e0db80cc31c02b0b9807c2cc01e0aa00242660080daa4c03669310990020368c390d930e031a0370c400cc2a6009098802032c31c0ca8c703283280d730e032631c0958020360c380d7a4d835a9340c90c702500080d3a4d024e0080d4b0e03509320d3988024c0080d5a4b435492c0d318a831802b0c3809c2a20090928020344c380cf00c423a0080d130e034202508d802033cc380a48c50348c390d1b0e034092c0c580dc30c0330cf80ac33a0250a400242340080cc310032c34008c80203286340ccb0e033092c0ca8ca832632808c002032892c08b002032c92c0ca98a832662808a8020336c390cd30e032e9360c90cd83140370c280cc28c00908a0020320f440c7b0e031c9360c6a4b03186200c58ca831431e0b780782880080c080a03000340bf007030692c0c118983026200c00c782dc01e0a180202fc31c0c430e030e92c0c318d830a62a0b68ca82843140c200d82fe0340be80a82f46340bc8cd02f6f440bc30e02ee9420a000202e893c0b925002e23400b700d02eaf440b9b1082e092c0b781082da03e09e80202d0c400af98802d2c380b424b02ce6310ae98802c83340b1250027e3400b081002b60280ad00a02b63280ad00a02be92c0af18d82ba62a0ae0cd82b20360b5b0e42d4c380b324d82ca6370b198cc2c06210ac188029e3400a50d0029c3400a68d0028e34009f80702983400a7a4b02946350a718a829a6200a38cd42983140a280a828201e09f00482949400a4809028e6400a281002860280a0810027e34009f01002acc380aaa5042a89360a9a4b02a46410a898802a03420a58d0029032a0a30c782880360a100c828002a09e807826a93409924b02746250978cd424e31409200d823a02a08c804823804009180d026c92c09a988025c33509a0c9825631d0930c5024403608c004826492c09080d822e04009000d025431c097a4b025c62a0948ca825a0360950cd022c0100950c702566280948d0022a010093988024c31e08f80d824862008e0cd42463290910c7824231408b80d424002908f802023a92c08e18d823662008b007022c31c08ca4b023062a08b8cd822a02a09da4b427292c09c18dc26e62b09998a82626200980cdc2583350940cac24a31408f00d823401e08a004838ec390e2b0e03849370db24d836292c0d618dc34a6200ce0ca832231e0c480dc2f80330bb00ac2d801f0ab807827800908980207f0f441f8b10c7c0c421ef30e07a49431cfa50873292c1b3190868663619998a86523431878d045fa3371778cac5ac32a14d0c544863140e4010822404008230e01a862005a0cd814231e03680dc0b201f028807808601d00c00201ec9400568cd01e8328087bd101e66340870d081603400558ca012403503600a408401d80b80201e49340840d00202935078a4d01a692c0500ca80a002a02080a602c00807818a013e34007518a01d26280738c70212c3808424b013e33507f8c741cc31c0690c5020e03202780480800118088020218c39085b0e021463707f18a41ca628068988020c33604f0c780b001f027007807e01d808002007c01d8078020208c3807198d818233604880dc0fa03501e807601a008080310013431c04c8ca013031c04b8cd0202c3808024b01e063607f8cd81fa32a04b0c700ac01d80a80201fa6280813d101fc93407e0d0813634004a8c700ae04104780d40aa01d00b80201da9340700d000f603407aa4d41d693407224b015432a04700d41f201d00b00201e06280548d0014e3280530ca01ecc3807aa4b01e062a07a0cd81be32a0520c70072029035807402a0080748cd01d892c06f0caa02800804b8cd01de31c06d8ca01d892c0740ca802800807524b01d262004b8ca41d0314073809a02400807924b41e292c07818ac1dc62707698841d66200730ca81b431e06b807c02600807230e01b233601c00d411802980700201ba31c06e18a01b662804b8ca01bc92c06e98c412e62a06e18801b631400900201c4c3d070b0e01c092c0548cd41be31d06d0c701b2314045807402200806b98a01f4c3907c30e01ee63707998a41ca62807198801b03360518c781ac03701b80d4114029035007c02000800780201a6c380690cd801c00806a24b01a262a05b0ca811202b03a00a401a008062a50017834006698d019433406124b019c62a066189419631d0648c68170314024804805e011006002018cc38062a4b017632a05b8c50188032023804805c0118058020184c3805d0cd805a0118050020180f4805f30f417ac3805e24b017632a05d0c5001600805c24b016e32a005002019ec3906430e018e63706198d8160635060988017e33705c8cd813633505b0c500d201f02a004c08a0120148044012008057b0e00d0029014004601000805930e0162032033807404e011803002015ec3805618d815033605398d014a328056b0e01586200520ca0110029013004600800805318d012e31c0528ca014e92c053188012e31e0528c5004a01d8028020154c3805498d81506200520ca004803504380a40cc0118038020168c38059a4dc16093605724b01566360518cd810c03703880d40ca01d0118046006008004002013263404b8c70140c3804f98d812c328003802013ac3d04e30e000c00804c24d013292c04c188012e32a0028020134c3804b18a010a0290020020142c3804f24d813663604a8cd810803703780d400600804699000726340440ca007064004618d010a31c03d807011cc38046a4b01186200458cd810e31e032007804a32803180401106340120d0010e334031007010a334049bd10124935048a4b012064202b990406e64004798d4114634044988010c32a0420c780c202a02980780f264004080700fcc3804018980ea6200398cd80e031e03000d80fcc3803b98d80f601c03d30e00f292c03c18c80ee6200390c780be01e03aa4b00bc02802e80400e6c380390cd80b801c03830e0104c3903fb0e00fa92c03e18dc0ec63603a18800e232a0378c780b602a0340cd004401c03598d00ce34001080700d66340330c7004004003200d00ce64000f804003c01000e804003803403180a00d0c38033a4d80cc33603100d80b803400d80400c601000e00d00c60280100d000c833403100700bc02802e80400bc92c02e80a80c0c3802f8cd80b801c036bd100d894203519080d23420328ca00c204202d810003401c02b18d00ac93402cbd100b0c4202ba5080aa64202a0d080a604202618800a0c38025988009e03602624b009662a02300a8090330024b0e008e6360230c500a2c3802724d809a637025188008a03601f30e006c631019188005033601100d80726340138d0004c32801080a0082c38018988008033601f30e00706360168cd806a6240128c70076c3801d18c807262901c188004831e010007805832801b30e006a93601a18d805633601924b006262a0150ca8058328017b0e005c63601398d405a6200158c6405431400f807803c02800e807004a3280128ca003801001430e004e93601318d804833600d807003c02800e80d003801000e8cd003c92c00e98a803802a01130e00426360100cd803e03600d8070086c3802124dc07e93601ea4b007863701b98d806662501818800523360118ca803402a807a4b001e31480400a801001280a98a000c0340020040028628802804202862000a0c5202401e009004802401000b24b002a31d0098c7201c31400880aa00e012007988001c31e005007801892c8058caa00c3298050c5001602a00300a4014008002807000a31c00424b000e62a0030ca800802a00c24b202e62b80818aa01a62000b8cac02032a0068c5001202a801807800601208830e021a937082a4d820692c07d98dc1aa636068188016a3360510ca812831e04180dc0dc03502d00ac0a401f022007803201d00100210fef44c38b10f006c42bf3b0e10e2943401a508ff09373f3a4b0f56642b9798d8e5e62ab740d0ed3c341a6b8cdecfa32bb038caaa8a3298008c50dd004334f0104cfa03730380d8a8a03526b80ac7f20138888048222011000802000003f 18 5 13 12 1 5
def s22Data : (Nat → Nat × Nat) := fun i => decodeNode 12 25 0x7a2000c9421c989f0e4f4487c620c3949421dd2830ee93587702543b993a1c8c990ea34f872326439813e1c9286002f45804194c37bd120124a10d6f4486b327435a50e011e890bac3985d7a24330ca61998710baf448624964310cfa188c850ba6408601a1c2e99021780870ba9358047a242d190a16926f0a062085831442b00a61592670a0c42854496c2830e61458710a292c85049a4020072139e8b0446358493154248cd212803d092f4482261c411190e088c6f044f44841314421b0e210525908262982261cc1a30e20d126f06893383400e41da4b60d187107001e83849641a18de0d187106a62083431441118a20c8687044628830021c113d1208d871046641823314c11b0e209d26d04e92c82731041398a208c03d04662882400941180fa088c850092508127a2409252a0492830249358127a240ab0f605587102a62881849f40aa4b2054c8502a934812314409990a048687008f448057a2406a4b2034c8501a934805314405990a015e8900cc3880749640398a2018c8100a0438044a1000c941fe64a100064e8007a73fcc941fe9870ffa9407fa31a3fd9939fe929cff293700161c3f44941fd4c9cfea9377e87a2bf580a5fc9e88fd6f447ee61c3f70cf9fb8c84fd6c487ec021bf5a4d9fa1870fd292c7e8496000bd15eb0c52fc2c387e43203f10c75f88c4cfc2f447ac9283ee3d11f71282fb804a7dc321bd60071f69e8af8e6357d518ebea8cd1f5803cfaaf447c761c3e3990df1cc6ef8ec387d031b3e38d0df1c086f8ef447c861c3e418d9f2003cf900127c801f3e39909eb24a0f86c4e7c33273e198adeb0c90f82c397b431ebde18a9ef0c68f7a6257bc61c3da18dded1e88f6e92c7b719f3db98d9ed1870f6a6207b43103d63d11eb5284f5a6347b03213d6bd11eb8c80f5a0437ac321000bd11cc24a0f5094e7a8621b983d15e68c80f4a6317a300ebd1bd11e69286f34f4479c61c3ce0cf9e70678f3a03e79c4a13cd010de69884e60f4479861c3984941e51882f28c387944a1b983d15e2126cf1e62a78f0153c7bd11e21286f10f4478c4963c43d11e24024f1203e7884a13983121e1a4a0efef4e77f7a4bbfbd31e09e88efec4e77f4a73bfa4ddcc127cef893c77c7a23b6b10ddb5e88ef2c4276d61ebb6bd31dd1280eeac4877461cbb6bd11db9884edcc4176e61c3b7b101db9870eda93673061c3b324ddd99e88ed293676661c3b3a4b1d99258e60f4473b4a1b9dbd11d81870ec064276049ab9db0e5d48c4aeb801d75c61c3a930e1d69258ea463775261c3aa1881d50660eaa03275431b3a900ddd49268e76f4475049639da501d38c56e76f4474749a3a5a4b1d1d258e9062074831a3a398a9ced870e8062974061c3a11881d08c50e8062074031039da4d1cf8686e7693473c021b9d9909cc24a0e62c487387a7398b131cd9870e6294e73149e399b101cc8c9ce6232b730315000c941ba589edd325072b4a5395b139ba64a0e4ef44727327393b105ba5e8ae36f4471b7a2391b0e1c6d286e36f4471c61c38e24b1c70020e3a33e71c32138db101ba5878e3325071861c374b131c55880e2a94f6e99283883d11c41884e2064e7104a0b74bd11c25284e12f4470a4963851909c29268e1292c6e99283803105c01870e00f4470261c38124b1c09280e0003670031b374c941bc989cde4f446fa61c37d2509be9880de49406f749a37b9939bc9e88de6c386f349b3799901bc8c54dd2c4c6ef6203778d3dba5e88dd494e6ea49637518a9ba8682dd20430017a2b4f80d1b9987adc83356e47a234fc941b85e88dc2c4369f49a36f00a1b79e8ada29356d931a36d80a9b64050db2f446d161c368a50db44050daaf446d261c3690ca5b4927cda2c4269f61e367bd15b28050d9ac3d6cb19ab65bd11b29870d3ef446c5621362bd11b19880d8a94369f61cb5e0ca5b09870d780286c07a235eb0f9af5258d7a9366bc49634fbd15ad8652d72f446b67a235bb0e1ad8c6cd3ef456a919ab59bd11aa4038d62f446af61c357b109aa5870d549366aa61c355a4d1aa8c84d5262a69f9283503d11a81884d40c416a061c35024b1a80c6cd4062a6a01a1b4f81040064a0cfd25069c7a733f4941a64c9cd32c4e67e9283482539a41e88d26c38693321349a501a40c68d2264e6904a733f24d1a3a4a0d1694e68b32734599399f9e98d0ec4c6874a63438d3d9f8068d0b2506824a73410139a0869acfd25067f020b3f81399f806e002f4460892833db10d821e88cf2c3860892833b0d399d8c86c10f4566a00eb39bd119a9e88ce292c66a7a233630e19b0c7ccd862066c1a1335010d9a8c84c10f446657a23330d09998c84cca6326087a23303d11984684cc2642660314b0430e1978c40c10f4564218eb2c8d01968634cb2f446427a232ba4b1908686c84f4464e61c32718f9939870ca001165031e3271881938684c84f446481a132430e1925258c923346481933213d11914684c8a31d64261c3218c51908684c10f44638321b1c3d118f8c84c70c3863c31031c3d118e4628c7234263818f30449418b9882c5cc3862e3273173d118bd870c5e92c62f1a131799018b8086c10f456237a2311b10d88de88c52c3862300e313bd11891870c4892c62432131181058224a0c2264061f1a030fbd1184589cc22c4861c327308b12186869cc229406171a030b8139845e88c2403461461c3090d09848098c220376087a2304b0e1838650c12f4460a61c3058071828084c1201e60801b000bd1151a4a0c0ac4354649a301bd157ed26ac0002a6007a22fda50d7ede88bf83295fc49f2fdb109519e88bf2c385469282f93d117d5870beac405f249a2f999397c9286a8cf455e6194af7bd11799286bccf445ec4962f33d117a1870bd06205e83212f30d0d799284a8cf445dc7a22f1b109771e88bc06425e04a12ee3d11775884bba3295dc4992a330e175de88bb0c3e5d849b2eba4b1519e8ab769405d4498ae818a5740c80ba26265d07a22dda50d6ed870b9a9425bb7a22e5a4b16ecc86b76f445c561c2e298d9714c40b8a6425bb7a22df19096f9870b8092c5c031a2df0c756f8c4cb76c385bc3102dd9909519e88b60f445b86212d83d116d9284b60f445b161c2d924b16c9268b626425b03152a34941675882b3ac3859d4a42d5a539675282b3af445a561c2d2a4b1694c84b4a94059d4a62d0a501684650b4293259d4962ce9901678c54b3a3435467a2ac20ca1669264b32f445847a22cbb0e1611286b083285947a22c730e163927cb1cc3859049e2c724b1639284b08f445894a12c4b0e1628650b1293258461c2c3a4b1611e88b0a62a5841a0aa349415cd280b006405807a22b9b1395cd890afa94e5736242bd99395ccc80af234e5737a22ba0cd15d9870ae86425741a62b98cdd51a4a0ad6f4e56b6272b5b1015b929cad664e56b1a72b58cad519e88ac0f445686212b0250d581870ac89365644962b03d11584c40ac23425601952a33d1151d286a8ef4455b49f2ada50951d26ea8ec3855561c2ab18d955926caaa93054761c2a8a4d9545258aa292c5477a22a430e1528c6ca9492c54b3102a598a1528c48a906205483212a38ca551806a0032504d89282a02539500c9ca8004e5407a726c49414e1e88a76c3853b32129db1014e1268a7264e5384a726c49414d189ca6864e53432726c3d114b1e88a5e94252f021297b1094b1e88a5a94252c31426c25314a4c50a5234f4d89282912539489e88a4a62852218e291813948869a9b125051c7a728e3139470c9ca3834e51c194a6c494142d89ca16f4451661c28b0d09459880a16f445104a128830e1445258a2293451018e2858c71438082a16c4050c00ea858139361e8a9ee0355087a227bbd11415870a0ac424f761ca7f00a54098709fcc384ff49627fa4d93f86389ee31c4fc021a7b80d13e9e889f0c424f800ea7b8131361e889b2f444f462126cbd113c46849e26424d97a22770d093b86849b2c384e861c275a4d93a18709d26364e818e26c99013946389ca0434d97a227019093818709c231c4e0020a6cbd113698849b49424da1a126d010936803a9b20404d8015800c940fe989e7f43344d492826531053298709a2c404ca49a266a4d1338c9099a94e4ca49a2658d3932989c7f4f444c7621263b0e0fe868098a6304c492825ea5392f525897a6494bd49625f0ca92f8c9097a94e3fa92825b3d392d8c90972c4e4b662025ba5392d926c7f464f3fa928257a5052bd25895e6404b03152579938fea4a0956c384ab49b2559934fe9e8a9426364a601425380d9299e88942c384a4496250bd11288c5494264c3fa32c24f98dcfea4a0930f4e49861c24c310126929c93064e49831b1fd2561250c9892a64c4943109fd3d351f4080922f4a47d624247bd111f529a8fa93448c4a123ea4b11f4c9c8fa03448861f24124f121987090462848431b2411881208c988faf4c48032123ea5311f8c548fa6203fa92822e31391718828b8f4447561c23a8cf11d8c848eac4045c61c22e25051712688e292c45c4a023798d91718808d864046c31522e0cd91718808d232a45c49a23298a11986988ca31445c61c22e9909174c408ba31e45d00f22e81011780108ba04045c0271fd3d150c587a8b2f44431621a18bd111518708a893e454621218bd11149870862c3844f49b227a4b10c5e8889a6364317a22253109128c54862337431195a18bd1111188488892c444195218993110862a862c3843249b21924b10c8c828646204321a121924c90d925886c62a43631021b0c510d868086432a4323202198c790c862886204c3fa92820dbd3906d89c83694042c4a720d8d210a8c9c83634e41b1a6a0da53109469884a31441b620211190108809c836f4441c32120e190107408083a00841c02620d8108fea4a07f6f4e3fb62020ba538fecc9c7f6f444126212092509048c507f631c4101a71fd98a103869a7f6f4440a61c2058c710286987f634c40718e2038c50fecc8080831c4040271fdbd10ff0c847f8c3840018e1fe0100ff40207fa0083fc0261fd80d8fe8026002f441129281f90d20fd8c9c7e43343f31941f98d24fc9886224f453e17a21f0a50cf85e887cac383e519f1f28cf4f958707cc31e3e618e9f30c50f986787ca6423e119a1f10ca0f8867e7c2c421127a21efb0e044a4a07a6f443d961c1ec8cf0f68c847b2c403d349a1eb9938f4c6807a83283d41a49e9a50c449e8a740f443a04a19d03d10f2d87079633c3cc3211e5a4d4e8187276ac383b549b9da98a0f1405078a9333b54969dab0e0f0925876ac383b84961dc1880ee06647703313b84961dc9880ee46287723303b831b1da8ca0ed866676a9343a07a21d9a4b0e81e88750c383a83149d430e0eb12587586203ac3141d41880ea126875233d3a83211d024d0e98686740c403a119a1d0a4d0e8865074233f3a04a108930e0e69e8873633c39c3211cda4d8e69258224f4536749b1c82500e592627206293903201c99898e406807223253907a21b38d20e392866cef4438a61c1c50cf8e292846cef443884961b3990cd9de88704c3838231b1c11880e08c846cec3837f31b1bf9880d9c6686f832837c19f9b3b0e0dc52586e233637119a9b88ca8dc46686ea32937118a1b880a0dc80246e233d36761c1b418d8da06506da33636861c1b58cd0da00386d20313680211b39908449e886883483646219a23d10d7467c6ba33d35d18e9af0c50d786786bac423447a21ac8d00d686626b2c383447a21ab24b0d59284688f4434d19e1a9a508d3525869ac3834e4961a71880d38c6869a64234419b9a23d10d1588468a9343484a11a298d0d1868468a33134431b0893d10cd1e8867e33c3404a119fb108cd1e8867833d33c4a119a3d10cd587066c92c33619819b98d8cd926866a6423343150894940ca9882654c3832a4a099524b0ca928065a63632a32019598a8ca86862240343287a298818d8c8c65064a03632301a191bd10c40068642f4432061c188250cc4005063ac3831c49618800a0c69e88628c3e31419818bb0e0c5066c62833131431b18800d0c49e8862262a3101a08894940bf928061864030c7a217f3138bf98906109403084a717f3120c18c9c5fc34e2fe1a697f00a0c09e885fe33430061c17f8d30bf866e2252502f062417dbd38bc18985f064c2f861c1783100bd929c5e09482f31a41799938bc069c5e034d2f01958893d10b5de885d493d2ea31e1758d08ba98845ae9432d76261730d30b9925a5aec382de4a116f24d8b78c845bc6342df19a16f8d08b792585aef442d831e16da508b60c7a5b06202d81a116b8ca8449e9a5363402d3020169bd28a6d8905a2f4429b62694db108a6d87053694d29b49a165a508a6d25853664e29b19a16300d0b1987c57c93c2c461c15f24d8af925857c6282c031b15f1880af8c98536f4c2bb19e15d9908a6d8985703302b831b14da530ad8c5453634c2b41a114db0f0ac8c9856234129b4a0950a4b0a84c4054293c2ac1a115080a0aa926454c9312a63101530c50a986805429302a44a01518ca8a8463c54234029b1a614f8cd8a6cc9853834c29c19514d8c5444988648892c29731514b80d0a5987c48802829449f149b0e091128648893724461c1470cd8a3926c48803428c61f14530e0a2925848864324401a143b0f8a0d8705069362831a114199049112684fe62828032613f98dc9118704ea62927549613c98809e46544f262827531013a8c709d866c4ea636244014139a4f89c12584e062a27031012224d49880504da93226231e13518c09a92584c4635262315131188098866a4c431c2641951310c50988684488c4225861c12c18d8960c404b034125819b12c0c509600504b203625819b12200d095987c49cc3824e4a112724d893925849c63624e1941278cd893865448803424c61f122b0e091526c48a64224531b12298a091866c48a31e24418a0893d10725286392f4423f31f11fa508725e88472c3823901e11d8d088e407a4729351c961c91230e089187046a92c22431b91230e08a125845062022801911400c48a125845262022900911480448a401045203022819b11200a089403844a03322449a0e4bd1088925839294021f49a10f990c725e88430c3821849b10c0d0886006843203d21831a8e4b0e0840c6c420c3821131010880c084866c4226282103100e4bd1081926a40c92c20661c104a4b0824c4041263420649a1038094818654392f441f74a10fbb0e07fd2583fe03020031b0ffa4d07dcc683f86281fc1a10fbb0e07e12583f062a1f819a0fb8c787252803ea02b1c949e0f9b1007c803e392f441e74a10f3b0e07a92583d46311ea1980f580d87a92683ce6281e83100f380787258983c49341e23140f18d30788012392c381ca4a10e518d8728c5239492c1da3100ed00a8768c503946201ca3140eb8d047286803aa3291ca18e0e98c50728c683a031c1d00210e50ca073803c3946281cb0140e5804872801039204211261c889a4c4719870226f441c361c0e1a4dc44cc50382c391b73148dfb0e06dd25836e6371b761c0dd24b06e8c6436e93c1b80198dba4d844d26036ac391b24988d9b0e06c9258226c381ad49b0d6b0e06b926835a6371134968d324b069987034e9321a73100d398a8698c40226c3919d61c0ceb0e068404a34292c19d0158ceb0e067804a33a32a11361c8c930e064987033092c19849b0c924b064cc5432692c1943140c98cd864863c226f4418a61c0c524d862925831462018a1950c50c7862806e226c3817d4960be98d85f4c542fa03617d4960c01898600c4030031e18001a0be8c705f80542fa0331137a20bb98d05e46682f2c381774a10bb80ac44de882da93c1746210b6a5005c46802e292c16d0210b680d05b807c2da01f11361c8ac30e05618702ce92c1673188b3a4d8560c6e2b03341643198ac25005840802c26211584960ac98d8564c542b23361591940ad00a056806c2b262015800f089b0e04f528227a93613d49609e99044f4c4027a34213d4960a618a8530c4029831414c1a009ea50052404829232a13d3200a38c784f408028a03613d0140a180c84f408028202a13d1a009f01004f803c27a00911349688a18944e925822863711431588a24b04d0c4026832613431508a24b04c8c4022833711449609698a84b406c25a3351143140948c704a868025232b1143100930c7849862822862011f19488f8c7847c62823e02911f00408f80d845125823663611b31008d807845125822a62a11519b08a8c7045805422a0121140040898100448022002c380027a20870d0843926e004c3910661c08318dc41987020e92c1070190838cd841926c004c381044960013d103f18701fe92c0ff19b07fa4d03f0c501fa3420fc31b80130e435803a1f2c380d631b86b30e03d12581e83360f431486b24b43992581cc62b0e618e077989c398c421cc92c0ec31007324b039cc401ce3140e70130738ca8398c501acc380e431006b30f43658701b292c0d918e86ca4b036cc621b66200db18a06d8c703646281b23360d631406b80dc358c6c00492c0d161c0690cd8348c541a262000261c85b18a8324c6819a6250c918e8648cd0328634192c380b631b85b30e03112581880320c431b05b30e0308c4016cf480c019b85b30f42e987017492c0ba19505d0c502e866c16c92c0b719505b8c502d866c004c380a349b851b0e02c40641629360a361c057a4b028d8701586200ac31b051b0e0290c6c1486200a4496052988029462814a3280a419b0518ca800987012ac3809f31b04fa4d825587a138c3809c31b04ab0e025925812e62009719504b98a025866c12a31e0027a204224d421125810864208431a84230e022d25811662008b19b04598d0210c4010863408719a0438ca821066810a31e08401b80130e41bc03810262608061c037b0e01f92580de63706f00e03db0e01dd2580ee63207731003b98d81bd2580ea62006f61c0390cd81c86540dec3807018f03780d4009e880b694205b31a035990816c6840b6c3806649b0330cd81986500b633406201403180701880840b6c3805c19b02e24b01740540ba01c05c02002d80ac009e880a6c420534a1029a4d0158c840a6342053021029807c00987008ac3804f01b027a4d8114c6e08a92c04b315025988011587008c33004831b0230c5011806c08a01e00261c00d24dc06987008033604049b00d30e00f925803463701a61c01c18c80e0c5207062003831b00d30e00d126c06863603431280d24b00c4c5406262001a61c01518d80a8c4005432802c18c8150c500a866c034c3802449b01218d809065004a33602419500d30e006cc6c03633601b01b00da4b0070c5403802a01c00e00d80a806803a00492c003195801a4b004463a02231401418e008804004805402232a0033100070c7803862800692c00a015005002002805400692c0043150020ca801063800a02a004009001802000801000203f000 i
def s22Tags := dagTraceTags s22Mask 61 (dagTagBases s22StockWords 0x3f803f0001e1fc00000007e000f01f801f000000007fff8000000000000003fffc003f00000000001fffff 0x2334513c4238c389c4d1009188a38a0572190239028a25000b378a1182084480308831984106022043204221860b 61) 10 s22Data
def s22States := dagTrace s22Mask s22StockWords 10 s22Data
def s22Move0Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be709398d594641014849c26 5 i.val)
def s22Move0Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be709398d594641014849c26 5 i.val)
def s22MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := [([([(0x114802, 0), (0x1000, 1), (0x20000, 2), (0x8000, 3), (0x10, 4), (0x24, 5), (0x9, 6)], [(0x2000, 1), (0x80000, 2), (0x40000, 3), (0x100, 4), (0x480, 5), (0x240, 6)])], s22Move0Map, s22Move0Inverse)]
def s22Moves := dagMoves s22MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Autos : DagMovesOK s22Mask s22Goal 21 s22Moves := dagMovesOfCheck (by decide +kernel)
def s22Check := dagCheckNode s22Mask s22Goal s22Chart (dagKnownCloses s22Goal s22Cuts) 2176 s22States s22Moves s22Links s22Sample s22Tags
def s22RootAt (token : Nat) : Bool :=
  let s := rootState s22StockWords 10 token
  !dagAllowedRoot s22Witnesses s.2.1 || dagLocal s22Mask s22Goal s22Chart (dagKnownCloses s22Goal s22Cuts) s ||
  dagRef 2176 s22States s22Moves s22Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22RootBlock0 : treeBlock 0 64 s22RootAt = true := by decide +kernel
theorem s22Roots : dagCheckRoots s22Mask s22Goal s22Chart (dagKnownCloses s22Goal s22Cuts) s22Witnesses (dagRef 2176 s22States s22Moves s22Links 0) s22StockWords 10 = true := s22RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block0 : treeBlock 0 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block16 : treeBlock 16 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block32 : treeBlock 32 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block48 : treeBlock 48 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block64 : treeBlock 64 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block80 : treeBlock 80 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block96 : treeBlock 96 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block112 : treeBlock 112 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block128 : treeBlock 128 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block144 : treeBlock 144 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block160 : treeBlock 160 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block176 : treeBlock 176 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block192 : treeBlock 192 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block208 : treeBlock 208 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block224 : treeBlock 224 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block240 : treeBlock 240 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block256 : treeBlock 256 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block272 : treeBlock 272 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block288 : treeBlock 288 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block304 : treeBlock 304 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block320 : treeBlock 320 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block336 : treeBlock 336 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block352 : treeBlock 352 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block368 : treeBlock 368 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block384 : treeBlock 384 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block400 : treeBlock 400 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block416 : treeBlock 416 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block432 : treeBlock 432 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block448 : treeBlock 448 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block464 : treeBlock 464 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block480 : treeBlock 480 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block496 : treeBlock 496 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block512 : treeBlock 512 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block528 : treeBlock 528 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block544 : treeBlock 544 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block560 : treeBlock 560 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block576 : treeBlock 576 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block592 : treeBlock 592 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block608 : treeBlock 608 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block624 : treeBlock 624 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block640 : treeBlock 640 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block656 : treeBlock 656 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block672 : treeBlock 672 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block688 : treeBlock 688 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block704 : treeBlock 704 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block720 : treeBlock 720 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block736 : treeBlock 736 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block752 : treeBlock 752 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block768 : treeBlock 768 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block784 : treeBlock 784 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block800 : treeBlock 800 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block816 : treeBlock 816 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block832 : treeBlock 832 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block848 : treeBlock 848 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block864 : treeBlock 864 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block880 : treeBlock 880 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block896 : treeBlock 896 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block912 : treeBlock 912 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block928 : treeBlock 928 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block944 : treeBlock 944 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block960 : treeBlock 960 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block976 : treeBlock 976 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block992 : treeBlock 992 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1008 : treeBlock 1008 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1024 : treeBlock 1024 3 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1027 : treeBlock 1027 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1043 : treeBlock 1043 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1059 : treeBlock 1059 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1075 : treeBlock 1075 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1091 : treeBlock 1091 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1107 : treeBlock 1107 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1123 : treeBlock 1123 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1139 : treeBlock 1139 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1155 : treeBlock 1155 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1171 : treeBlock 1171 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1187 : treeBlock 1187 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1203 : treeBlock 1203 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1219 : treeBlock 1219 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1235 : treeBlock 1235 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1251 : treeBlock 1251 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1267 : treeBlock 1267 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1283 : treeBlock 1283 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1299 : treeBlock 1299 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1315 : treeBlock 1315 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1331 : treeBlock 1331 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1347 : treeBlock 1347 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1363 : treeBlock 1363 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1379 : treeBlock 1379 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1395 : treeBlock 1395 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1411 : treeBlock 1411 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1427 : treeBlock 1427 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1443 : treeBlock 1443 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1459 : treeBlock 1459 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1475 : treeBlock 1475 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1491 : treeBlock 1491 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1507 : treeBlock 1507 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1523 : treeBlock 1523 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1539 : treeBlock 1539 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1555 : treeBlock 1555 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1571 : treeBlock 1571 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1587 : treeBlock 1587 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1603 : treeBlock 1603 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1619 : treeBlock 1619 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1635 : treeBlock 1635 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1651 : treeBlock 1651 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1667 : treeBlock 1667 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1683 : treeBlock 1683 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1699 : treeBlock 1699 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1715 : treeBlock 1715 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1731 : treeBlock 1731 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1747 : treeBlock 1747 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1763 : treeBlock 1763 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1779 : treeBlock 1779 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1795 : treeBlock 1795 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1811 : treeBlock 1811 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1827 : treeBlock 1827 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1843 : treeBlock 1843 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1859 : treeBlock 1859 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1875 : treeBlock 1875 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1891 : treeBlock 1891 1 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1892 : treeBlock 1892 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1908 : treeBlock 1908 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1924 : treeBlock 1924 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1940 : treeBlock 1940 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1956 : treeBlock 1956 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1972 : treeBlock 1972 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block1988 : treeBlock 1988 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block2004 : treeBlock 2004 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block2020 : treeBlock 2020 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block2036 : treeBlock 2036 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block2052 : treeBlock 2052 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block2068 : treeBlock 2068 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block2084 : treeBlock 2084 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block2100 : treeBlock 2100 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block2116 : treeBlock 2116 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block2132 : treeBlock 2132 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block2148 : treeBlock 2148 16 s22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Block2164 : treeBlock 2164 12 s22Check = true := by decide +kernel
theorem s22Verified : treeBlock 0 2176 s22Check = true := (@treeBlock_merge 0 1091 1085 s22Check (@treeBlock_merge 0 544 547 s22Check (@treeBlock_merge 0 272 272 s22Check (@treeBlock_merge 0 128 144 s22Check (@treeBlock_merge 0 64 64 s22Check (@treeBlock_merge 0 32 32 s22Check (@treeBlock_merge 0 16 16 s22Check s22Block0 s22Block16) (@treeBlock_merge 32 16 16 s22Check s22Block32 s22Block48)) (@treeBlock_merge 64 32 32 s22Check (@treeBlock_merge 64 16 16 s22Check s22Block64 s22Block80) (@treeBlock_merge 96 16 16 s22Check s22Block96 s22Block112))) (@treeBlock_merge 128 64 80 s22Check (@treeBlock_merge 128 32 32 s22Check (@treeBlock_merge 128 16 16 s22Check s22Block128 s22Block144) (@treeBlock_merge 160 16 16 s22Check s22Block160 s22Block176)) (@treeBlock_merge 192 32 48 s22Check (@treeBlock_merge 192 16 16 s22Check s22Block192 s22Block208) (@treeBlock_merge 224 16 32 s22Check s22Block224 (@treeBlock_merge 240 16 16 s22Check s22Block240 s22Block256))))) (@treeBlock_merge 272 128 144 s22Check (@treeBlock_merge 272 64 64 s22Check (@treeBlock_merge 272 32 32 s22Check (@treeBlock_merge 272 16 16 s22Check s22Block272 s22Block288) (@treeBlock_merge 304 16 16 s22Check s22Block304 s22Block320)) (@treeBlock_merge 336 32 32 s22Check (@treeBlock_merge 336 16 16 s22Check s22Block336 s22Block352) (@treeBlock_merge 368 16 16 s22Check s22Block368 s22Block384))) (@treeBlock_merge 400 64 80 s22Check (@treeBlock_merge 400 32 32 s22Check (@treeBlock_merge 400 16 16 s22Check s22Block400 s22Block416) (@treeBlock_merge 432 16 16 s22Check s22Block432 s22Block448)) (@treeBlock_merge 464 32 48 s22Check (@treeBlock_merge 464 16 16 s22Check s22Block464 s22Block480) (@treeBlock_merge 496 16 32 s22Check s22Block496 (@treeBlock_merge 512 16 16 s22Check s22Block512 s22Block528)))))) (@treeBlock_merge 544 272 275 s22Check (@treeBlock_merge 544 128 144 s22Check (@treeBlock_merge 544 64 64 s22Check (@treeBlock_merge 544 32 32 s22Check (@treeBlock_merge 544 16 16 s22Check s22Block544 s22Block560) (@treeBlock_merge 576 16 16 s22Check s22Block576 s22Block592)) (@treeBlock_merge 608 32 32 s22Check (@treeBlock_merge 608 16 16 s22Check s22Block608 s22Block624) (@treeBlock_merge 640 16 16 s22Check s22Block640 s22Block656))) (@treeBlock_merge 672 64 80 s22Check (@treeBlock_merge 672 32 32 s22Check (@treeBlock_merge 672 16 16 s22Check s22Block672 s22Block688) (@treeBlock_merge 704 16 16 s22Check s22Block704 s22Block720)) (@treeBlock_merge 736 32 48 s22Check (@treeBlock_merge 736 16 16 s22Check s22Block736 s22Block752) (@treeBlock_merge 768 16 32 s22Check s22Block768 (@treeBlock_merge 784 16 16 s22Check s22Block784 s22Block800))))) (@treeBlock_merge 816 144 131 s22Check (@treeBlock_merge 816 64 80 s22Check (@treeBlock_merge 816 32 32 s22Check (@treeBlock_merge 816 16 16 s22Check s22Block816 s22Block832) (@treeBlock_merge 848 16 16 s22Check s22Block848 s22Block864)) (@treeBlock_merge 880 32 48 s22Check (@treeBlock_merge 880 16 16 s22Check s22Block880 s22Block896) (@treeBlock_merge 912 16 32 s22Check s22Block912 (@treeBlock_merge 928 16 16 s22Check s22Block928 s22Block944)))) (@treeBlock_merge 960 64 67 s22Check (@treeBlock_merge 960 32 32 s22Check (@treeBlock_merge 960 16 16 s22Check s22Block960 s22Block976) (@treeBlock_merge 992 16 16 s22Check s22Block992 s22Block1008)) (@treeBlock_merge 1024 19 48 s22Check (@treeBlock_merge 1024 3 16 s22Check s22Block1024 s22Block1027) (@treeBlock_merge 1043 16 32 s22Check s22Block1043 (@treeBlock_merge 1059 16 16 s22Check s22Block1059 s22Block1075))))))) (@treeBlock_merge 1091 544 541 s22Check (@treeBlock_merge 1091 272 272 s22Check (@treeBlock_merge 1091 128 144 s22Check (@treeBlock_merge 1091 64 64 s22Check (@treeBlock_merge 1091 32 32 s22Check (@treeBlock_merge 1091 16 16 s22Check s22Block1091 s22Block1107) (@treeBlock_merge 1123 16 16 s22Check s22Block1123 s22Block1139)) (@treeBlock_merge 1155 32 32 s22Check (@treeBlock_merge 1155 16 16 s22Check s22Block1155 s22Block1171) (@treeBlock_merge 1187 16 16 s22Check s22Block1187 s22Block1203))) (@treeBlock_merge 1219 64 80 s22Check (@treeBlock_merge 1219 32 32 s22Check (@treeBlock_merge 1219 16 16 s22Check s22Block1219 s22Block1235) (@treeBlock_merge 1251 16 16 s22Check s22Block1251 s22Block1267)) (@treeBlock_merge 1283 32 48 s22Check (@treeBlock_merge 1283 16 16 s22Check s22Block1283 s22Block1299) (@treeBlock_merge 1315 16 32 s22Check s22Block1315 (@treeBlock_merge 1331 16 16 s22Check s22Block1331 s22Block1347))))) (@treeBlock_merge 1363 128 144 s22Check (@treeBlock_merge 1363 64 64 s22Check (@treeBlock_merge 1363 32 32 s22Check (@treeBlock_merge 1363 16 16 s22Check s22Block1363 s22Block1379) (@treeBlock_merge 1395 16 16 s22Check s22Block1395 s22Block1411)) (@treeBlock_merge 1427 32 32 s22Check (@treeBlock_merge 1427 16 16 s22Check s22Block1427 s22Block1443) (@treeBlock_merge 1459 16 16 s22Check s22Block1459 s22Block1475))) (@treeBlock_merge 1491 64 80 s22Check (@treeBlock_merge 1491 32 32 s22Check (@treeBlock_merge 1491 16 16 s22Check s22Block1491 s22Block1507) (@treeBlock_merge 1523 16 16 s22Check s22Block1523 s22Block1539)) (@treeBlock_merge 1555 32 48 s22Check (@treeBlock_merge 1555 16 16 s22Check s22Block1555 s22Block1571) (@treeBlock_merge 1587 16 32 s22Check s22Block1587 (@treeBlock_merge 1603 16 16 s22Check s22Block1603 s22Block1619)))))) (@treeBlock_merge 1635 257 284 s22Check (@treeBlock_merge 1635 128 129 s22Check (@treeBlock_merge 1635 64 64 s22Check (@treeBlock_merge 1635 32 32 s22Check (@treeBlock_merge 1635 16 16 s22Check s22Block1635 s22Block1651) (@treeBlock_merge 1667 16 16 s22Check s22Block1667 s22Block1683)) (@treeBlock_merge 1699 32 32 s22Check (@treeBlock_merge 1699 16 16 s22Check s22Block1699 s22Block1715) (@treeBlock_merge 1731 16 16 s22Check s22Block1731 s22Block1747))) (@treeBlock_merge 1763 64 65 s22Check (@treeBlock_merge 1763 32 32 s22Check (@treeBlock_merge 1763 16 16 s22Check s22Block1763 s22Block1779) (@treeBlock_merge 1795 16 16 s22Check s22Block1795 s22Block1811)) (@treeBlock_merge 1827 32 33 s22Check (@treeBlock_merge 1827 16 16 s22Check s22Block1827 s22Block1843) (@treeBlock_merge 1859 16 17 s22Check s22Block1859 (@treeBlock_merge 1875 16 1 s22Check s22Block1875 s22Block1891))))) (@treeBlock_merge 1892 144 140 s22Check (@treeBlock_merge 1892 64 80 s22Check (@treeBlock_merge 1892 32 32 s22Check (@treeBlock_merge 1892 16 16 s22Check s22Block1892 s22Block1908) (@treeBlock_merge 1924 16 16 s22Check s22Block1924 s22Block1940)) (@treeBlock_merge 1956 32 48 s22Check (@treeBlock_merge 1956 16 16 s22Check s22Block1956 s22Block1972) (@treeBlock_merge 1988 16 32 s22Check s22Block1988 (@treeBlock_merge 2004 16 16 s22Check s22Block2004 s22Block2020)))) (@treeBlock_merge 2036 64 76 s22Check (@treeBlock_merge 2036 32 32 s22Check (@treeBlock_merge 2036 16 16 s22Check s22Block2036 s22Block2052) (@treeBlock_merge 2068 16 16 s22Check s22Block2068 s22Block2084)) (@treeBlock_merge 2100 32 44 s22Check (@treeBlock_merge 2100 16 16 s22Check s22Block2100 s22Block2116) (@treeBlock_merge 2132 16 28 s22Check s22Block2132 (@treeBlock_merge 2148 16 12 s22Check s22Block2148 s22Block2164))))))))
theorem s22Blocks : treeBlock 0 2176 s22Check = true := s22Verified
theorem s22Known : Known s22Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s8Stock) s7Stock) s6Stock) s5Stock) s4Stock) s3Stock) s2Stock) s1Stock) s0Stock) s15Stock) s14Stock) s13Stock) s12Stock) s11Stock) s10Stock) s9Stock) s21Stock) s20Stock) s18Stock) s17Stock) s16Stock) s19Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Stock : Lower s22Mask s22StockWords s22Goal 11 := by
  apply lowerDag _ _ _ _ s22Autos _ _ _ s22Known _ s22Roots s22Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s22StockWords; decide +kernel
  · decide +kernel
  · simp only [s22Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end PEqualNP.Outside.L_meta_60743

open PEqualNP.Outside.L_meta_60743 in
theorem PEqualNP.Outside.L_meta_60743 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270650035 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  rintro ⟨C, fan, size, eval⟩
  let pair (r : Fin 21) : Fin 6 × Fin 6 := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 5)].getD r.val (0, 0)
  let raw : List (BitVec 21) := [0x3f, 0x7c2, 0x7884, 0x39108, 0xd2210, 0x1a4420]
  let goal : BitVec 21 := 0x4bd73
  let stock : List Nat := [0x3f, 0x7c2, 0x7884, 0x39108, 0xd2210, 0x1a4420]
  have checked : Lower (fullMask 21) (stock) goal.toNat (10 + 1) :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s22Stock
  have root := promiseLowerStock (raw := raw.map BitVec.toNat) (by decide +kernel) checked
  refine twolitLower pair raw goal 270650035 ?_ ?_ root C fan size eval
  · decide +kernel
  · decide +kernel

