import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60723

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
def sGoal : Nat := 0x49cfd
def s0Mask : Nat := 0x58340
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [1, 3, 4]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0StockWords, 5, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 15, 18, 6, 6, 6, 6, 6, 6, 6, 6, 6, 8, 9, 16, 8, 8, 8, 8, 8, 8, 8, 8, 8], rfl⟩
def s0Sample : (Nat × Nat) := (0x804812120803c100f048181006, 6)
def s0Witnesses := unpackWitnesses s0StockWords [271376, 531984, 9225]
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
def s1Mask : Nat := 0x100463
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [0, 1, 5]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 4, s1Goal)
def s1Cuts : List (Nat × List Nat × Nat × Nat) := []
def s1Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 20, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s1Sample : (Nat × Nat) := (0x280a008282805008140200, 5)
def s1Witnesses := unpackWitnesses s1StockWords [267284, 3073]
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
def s2Mask : Nat := 0x128540
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [1, 3, 5]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 5, s2Goal)
def s2Cuts : List (Nat × List Nat × Nat × Nat) := []
def s2Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 15, 6, 6, 6, 6, 6, 6, 6, 6, 6, 6, 8, 17, 8, 8, 8, 8, 8, 8, 8, 8, 8, 8], rfl⟩
def s2Sample : (Nat × Nat) := (0xa03c220f0403c280a040281006, 6)
def s2Witnesses := unpackWitnesses s2StockWords [265224, 7688, 531985]
def s2Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xb20288092020800000781 0x5b18481838102b1c5620431e33192314181d100d08080007 7 3 11 4 1 3
def s2Data : (Nat → Nat × Nat) := fun i => decodeNode 4 15 0x631788040c4b1e1020ec6458e2b14103a203440408070 i
def s2Tags := dagTraceTags s2Mask 6 (dagTagBases s2StockWords 0x6e07 0x346cb 6) 4 s2Data
def s2States := dagTrace s2Mask s2StockWords 4 s2Data
def s2MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s2Moves := dagMoves s2MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Autos : DagMovesOK s2Mask s2Goal 21 s2Moves := dagMovesOfCheck (by decide +kernel)
def s2Check := dagCheckNode s2Mask s2Goal s2Chart (dagKnownCloses s2Goal s2Cuts) 12 s2States s2Moves s2Links s2Sample s2Tags
def s2RootAt (token : Nat) : Bool :=
  let s := rootState s2StockWords 4 token
  !dagAllowedRoot s2Witnesses s.2.1 || dagLocal s2Mask s2Goal s2Chart (dagKnownCloses s2Goal s2Cuts) s ||
  dagRef 12 s2States s2Moves s2Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2RootBlock0 : treeBlock 0 8 s2RootAt = true := by decide +kernel
theorem s2Roots : dagCheckRoots s2Mask s2Goal s2Chart (dagKnownCloses s2Goal s2Cuts) s2Witnesses (dagRef 12 s2States s2Moves s2Links 0) s2StockWords 4 = true := s2RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block0 : treeBlock 0 12 s2Check = true := by decide +kernel
theorem s2Blocks : treeBlock 0 12 s2Check = true := s2Block0
theorem s2Known : Known s2Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 5 := by
  apply lowerDag _ _ _ _ s2Autos _ _ _ s2Known _ s2Roots s2Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s2StockWords; decide +kernel
  · decide +kernel
  · simp only [s2Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s3Mask : Nat := 0x1c0640
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [1, 4, 5]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 5, s3Goal)
def s3Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148c26f939ac5a909398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 5 := by
  apply lowerRelabelMasked s3Rows s2Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s4Mask : Nat := 0x42ad7
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [0, 1, 2, 4]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4StockWords, 5, s4Goal)
def s4Cuts : List (Nat × List Nat × Nat × Nat) := []
def s4Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 11, 18, 0, 0, 0, 0, 0, 0, 0, 0, 1, 9, 13, 1, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s4Sample : (Nat × Nat) := (0x1a120484812070081c1a02008080200, 7)
def s4Witnesses := unpackWitnesses s4StockWords [271369, 3073, 792077, 533517]
def s4Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x1 0xf 2 1 4 1 1 1
def s4Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x1e i
def s4Tags := dagTraceTags s4Mask 7 (dagTagBases s4StockWords 0xc078c07 0xe911d8b 7) 4 s4Data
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
def s5Mask : Nat := 0x5835b
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [0, 1, 3, 4]
def s5Fact : (Nat × List Nat × Nat × Nat) := (s5Mask, s5StockWords, 6, s5Goal)
def s5Witnesses := unpackWitnesses s5StockWords [271369, 3073, 533520, 794128]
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
def s6Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149be283394520e091482c381ab 5 i.val)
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
def s7Fact : (Nat × List Nat × Nat × Nat) := (s7Mask, s7StockWords, 6, s7Goal)
def s7Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact]
def s7Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 14, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s7Sample : (Nat × Nat) := (0xa02c1c0b0a0281c0a008280207008182805070140205008080200, 12)
def s7Witnesses := unpackWitnesses s7StockWords [267284, 3073, 792078]
def s7Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x3a10000000391c600000000b5000b040000284002710000094800002140020100000001f16d00068591000005c800001520000000141001040b802 0xb8ca151943292c62c54c0ca5798ead31458052ac07548042631d306289407428042302442c406cc51000d030083c02071890d98e1931a30628440441004163242463051880998d11314100103c07060060c31c1605025890400e043180c63414c501808820084ec4291881118f9f31d3a63668c54b98a1501f2003a3806c68098a00f0e0120402140078000b 10 4 12 6 1 4
def s7Data : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0x24b2962aa4ca6931da4ca2e314a40a6901da4ca2a008a403c062104c76501d9588010248cc7c16208006a031d04041e31b05891b31c6cc54131a60c51831404c91601f05881131a44c61231444074101c3c06c101304c70b0282c03c162420070800904c68231408c6040110802020080402c0 i
def s7Tags := dagTraceTags s7Mask 12 (dagTagBases s7StockWords 0x39cc423e001f 0xf185080e70e7 12) 5 s7Data
def s7States := dagTrace s7Mask s7StockWords 5 s7Data
def s7MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s7Moves := dagMoves s7MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Autos : DagMovesOK s7Mask s7Goal 21 s7Moves := dagMovesOfCheck (by decide +kernel)
def s7Check := dagCheckNode s7Mask s7Goal s7Chart (dagKnownCloses s7Goal s7Cuts) 51 s7States s7Moves s7Links s7Sample s7Tags
def s7RootAt (token : Nat) : Bool :=
  let s := rootState s7StockWords 5 token
  !dagAllowedRoot s7Witnesses s.2.1 || dagLocal s7Mask s7Goal s7Chart (dagKnownCloses s7Goal s7Cuts) s ||
  dagRef 51 s7States s7Moves s7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7RootBlock0 : treeBlock 0 16 s7RootAt = true := by decide +kernel
theorem s7Roots : dagCheckRoots s7Mask s7Goal s7Chart (dagKnownCloses s7Goal s7Cuts) s7Witnesses (dagRef 51 s7States s7Moves s7Links 0) s7StockWords 5 = true := s7RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Block0 : treeBlock 0 16 s7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Block16 : treeBlock 16 16 s7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Block32 : treeBlock 32 16 s7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Block48 : treeBlock 48 3 s7Check = true := by decide +kernel
theorem s7Verified : treeBlock 0 51 s7Check = true := (@treeBlock_merge 0 32 19 s7Check (@treeBlock_merge 0 16 16 s7Check s7Block0 s7Block16) (@treeBlock_merge 32 16 3 s7Check s7Block32 s7Block48))
theorem s7Blocks : treeBlock 0 51 s7Check = true := s7Verified
theorem s7Known : Known s7Cuts := extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s1Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7StockWords s7Goal 6 := by
  apply lowerDag _ _ _ _ s7Autos _ _ _ s7Known _ s7Roots s7Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s7StockWords; decide +kernel
  · decide +kernel
  · simp only [s7Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def s8Mask : Nat := 0x12856b
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [0, 1, 3, 5]
def s8Fact : (Nat × List Nat × Nat × Nat) := (s8Mask, s8StockWords, 7, s8Goal)
def s8Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact, s1Fact]
def s8Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 8, 17, 1, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s8Sample : (Nat × Nat) := (0x280f0883c100f0a028220a04028020a0401802060a01422050081402030a0000200, 15)
def s8Witnesses := unpackWitnesses s8StockWords [269832, 3073, 527368, 794129]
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
theorem s8Known : Known s8Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s1Stock) s2Stock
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
def s9Mask : Nat := 0x1c0673
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [0, 1, 4, 5]
def s9Fact : (Nat × List Nat × Nat × Nat) := (s9Mask, s9StockWords, 7, s9Goal)
def s9Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148c26f939ac5a909398a320820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 7 := by
  apply lowerRelabelMasked s9Rows s8Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s10Mask : Nat := 0x1c6ec0
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [1, 2, 4, 5]
def s10Fact : (Nat × List Nat × Nat × Nat) := (s10Mask, s10StockWords, 6, s10Goal)
def s10Witnesses := unpackWitnesses s10StockWords [529933, 9225, 795667, 271373]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 6 := by
  apply essentialLift (witnesses := s10Witnesses) (cut := s3Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s3StockWords) (by decide +kernel)
  · exact s3Stock
  · decide +kernel
def s11Mask : Nat := 0x1f8740
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [1, 3, 4, 5]
def s11Fact : (Nat × List Nat × Nat × Nat) := (s11Mask, s11StockWords, 8, s11Goal)
def s11Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s2Fact, s3Fact]
def s11Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 15, 18, 6, 6, 6, 6, 6, 6, 6, 6, 6, 8, 9, 16, 17, 19, 8, 8, 8, 8, 8, 8, 8], rfl⟩
def s11Sample : (Nat × Nat) := (0xa04826120804812120a03c220f0803c100f0a028260a08828120a040282806048181006, 16)
def s11Witnesses := unpackWitnesses s11StockWords [271376, 531984, 9225, 795667]
def s11Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x1467a28d10684538a9b8ccd26433020004b8a4952228ccc6062e20000004494001111879416a0830047f8bf480000007c28001ec40007a880000000007990001d340007390000000e526dd0001b420006c88001b020006b8b584000d510003505936c7200000018a4000611ae640000000000000000b180002b14000a8453128cc0000004fa252c000931490a4451e400000023491828a2448a1c8000000000000000000043080010a28053a600000007223889bc8dc26d10000000d826b134919c80000000000000cc20000000000ca260500017c4a780002908000a2250127893849a200026092c40000000000000000000232800000038e0000dc40003520000c8c0003111808b1000000014200000002711308000000000121000040800000000000000000e203f403c001 0xab92c441959ecc50c80564d0131800486402138c686201c309942d40716d8708633554194a68ca10263a7a3145a0189cc0a4c003a170084cb1429d8a530c50796200b00425cc712c638b003048b142b80716525ab192c57995a94c7520638783145681392c04c5c012150083b98a04c02157258a432b471951d8c50e40566b029248098b402424010a69344018e29e4b14cc409632a23008840020880204331c518142a70e10cc6aa862952b14291880fe63ca2031388149080441e010946284db14a498a11ec400e0084b98e258c713c0609c92c4db10258c78bc0220d00849b100300212e048936200580426588530c409631f4a98da50c55246289101b468078ac024140108f92c048042358a118038a092d4fc96274cad3463a9031c4718a22c09cba0262a009040042258c10e0608501c41c9a200ca1006507e0344461c21a4d9092628292c40b1b1fccd8d206a7d0252d80e9040440e01077620028041e64b008010776203380e80c020f6c407a31f3c18f1d8c50e003e6601d2c8098a40240401074c3839b149c9880e2652703142c00f100048500106c92c3418a1580a87c0241a0083649619cc507802425008298140e4040d52605201c1c0081a1880ce62850012118041ba4b4db2586b6203498f998c50ae03e4f01e1f8098dc0484e012220082a81a114030c40205e3283081817d8c0bc650540342901a0d8040a20505a6302801414d890a26485692c2ab10150068a4022500083261c18e4b0c0c6c5d3362e19316cc74b2628580362b81a93c0d06a0242100826318118ca07a0504a6241e01a0ec0d0740504500c2200e1198a086060380341b00e0f4c6072c483e92c1e3100ecc64746283801e1b00e1370e09726c4992c2431291d8808466c4132a2001b0fc0d46e0683502a100040780a062c60260281598e0940a0480502b31c1180e0698804c652253141201488c0206726a32932184960bd8d45cc542d6201619a8a8ca8526282802a138148880a04203c200120f014050c500c010136200d1930140201a0380c31c0b31004004414020040080a31304d8801203c030080818e02cc70186280b00807310034044140200900803193014c5008024030080ec968718ac36c4c196200c19585cc7c2a63c123140881583c07c1003c07013010042de4b166c56ac62a55310284cad146547c31f3a98a1bc0acca0524e01f1a00987c024020100000f 13 4 12 8 1 4
def s11Data : (Nat → Nat × Nat) := fun i => decodeNode 8 20 0x92c01c38b401cb5031b462b0192dad92cad030b032bad01cae027ad62a0192cab62001c38a2629a292ca6620a6628a2620a2028a3031a232b0192d8b92c8b0309e32b8b92c9b6209b31d8b62191620910249731f9131b9131591620933149101b9131c8b92c8f3148b6288c01c8c0278b32a0163089c387d030879367d01c859317d9348392c7d6367d328803367d0347e0257d31f016207631f7692c7931e76620773147631401c38706297062070329703147002b0192d6692c6692c6c620669306a31f6662067314673146602901c384f92c4f01062030616364f6305e3285e3364f3264f31d4f6305a3144f0364f0354f92c506205001a50624530115032451008500344f01f01c38356304c936356244a92c3562535620356284300c4501c44030433363532a35036350353592c383183d6203831938314386243901e380343501c3602a350130193520932206303192c206352062a20620203352031c2b32a203142002a2002920329233142302923008230282001e2001220009010281e92d0262b02626023261a6200232b0231f026201631e0262613620133140202b0231c1001f0262009011093140b0080b010090080901e020130232603314030120300803008020080100f00 i
def s11Tags := dagTraceTags s11Mask 16 (dagTagBases s11StockWords 0xf8f0000f0000ff 0xcce472522729111b 16) 7 s11Data
def s11States := dagTrace s11Mask s11StockWords 7 s11Data
def s11MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s11Moves := dagMoves s11MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Autos : DagMovesOK s11Mask s11Goal 21 s11Moves := dagMovesOfCheck (by decide +kernel)
def s11Check := dagCheckNode s11Mask s11Goal s11Chart (dagKnownCloses s11Goal s11Cuts) 184 s11States s11Moves s11Links s11Sample s11Tags
def s11RootAt (token : Nat) : Bool :=
  let s := rootState s11StockWords 7 token
  !dagAllowedRoot s11Witnesses s.2.1 || dagLocal s11Mask s11Goal s11Chart (dagKnownCloses s11Goal s11Cuts) s ||
  dagRef 184 s11States s11Moves s11Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11RootBlock0 : treeBlock 0 16 s11RootAt = true := by decide +kernel
theorem s11Roots : dagCheckRoots s11Mask s11Goal s11Chart (dagKnownCloses s11Goal s11Cuts) s11Witnesses (dagRef 184 s11States s11Moves s11Links 0) s11StockWords 7 = true := s11RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block0 : treeBlock 0 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block16 : treeBlock 16 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block32 : treeBlock 32 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block48 : treeBlock 48 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block64 : treeBlock 64 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block80 : treeBlock 80 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block96 : treeBlock 96 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block112 : treeBlock 112 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block128 : treeBlock 128 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block144 : treeBlock 144 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block160 : treeBlock 160 16 s11Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Block176 : treeBlock 176 8 s11Check = true := by decide +kernel
theorem s11Verified : treeBlock 0 184 s11Check = true := (@treeBlock_merge 0 96 88 s11Check (@treeBlock_merge 0 48 48 s11Check (@treeBlock_merge 0 16 32 s11Check s11Block0 (@treeBlock_merge 16 16 16 s11Check s11Block16 s11Block32)) (@treeBlock_merge 48 16 32 s11Check s11Block48 (@treeBlock_merge 64 16 16 s11Check s11Block64 s11Block80))) (@treeBlock_merge 96 48 40 s11Check (@treeBlock_merge 96 16 32 s11Check s11Block96 (@treeBlock_merge 112 16 16 s11Check s11Block112 s11Block128)) (@treeBlock_merge 144 16 24 s11Check s11Block144 (@treeBlock_merge 160 16 8 s11Check s11Block160 s11Block176))))
theorem s11Blocks : treeBlock 0 184 s11Check = true := s11Verified
theorem s11Known : Known s11Cuts := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s3Stock) s2Stock) s0Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 8 := by
  apply lowerDag _ _ _ _ s11Autos _ _ _ s11Known _ s11Roots s11Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s11StockWords; decide +kernel
  · decide +kernel
  · simp only [s11Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def s12Mask : Nat := 0x5bbdf
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [0, 1, 2, 3, 4]
def s12Fact : (Nat × List Nat × Nat × Nat) := (s12Mask, s12StockWords, 7, s12Goal)
def s12Witnesses := unpackWitnesses s12StockWords [271369, 3073, 795664, 1056272, 533517]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12StockWords s12Goal 7 := by
  apply essentialLift (witnesses := s12Witnesses) (cut := s6Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s6StockWords) (by decide +kernel)
  · exact s6Stock
  · decide +kernel
def s13Mask : Nat := 0x1c6ef7
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [0, 1, 2, 4, 5]
def s13Fact : (Nat × List Nat × Nat × Nat) := (s13Mask, s13StockWords, 9, s13Goal)
def s13Cuts : List (Nat × List Nat × Nat × Nat) := [s9Fact, s7Fact, s10Fact, s3Fact, s4Fact, s1Fact]
def s13Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 11, 18, 0, 0, 0, 0, 0, 0, 0, 0, 1, 9, 13, 14, 19, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s13Sample : (Nat × Nat) := (0xa04826120684812120a02c1c0b0682c280a098281c0a04828020a0701c1a070481c02070481802060a0142605070140205098101a04048100204070081a02008080200, 30)
def s13Witnesses := unpackWitnesses s13StockWords [271369, 3073, 792077, 1057811, 533517]
def s13Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xbcc2bb2d0000ba85b9a70000b981b904b72f0000b6e2000000000000b6a2b4ee0000b4a20000b462b32ab2660000b241b1e3b1c1b182af71af41af02000000000000ae27ac6eac41ac21abc3aa4ca9670000000000000000a84900000000a72900000000a68500000000a661a5c50000a5a10000a581a3af00000000a381a2880000a261a2410000a2210000a1e2a1640000a1419e1a9de19dc19d829d619d229d0100009ce19cc10000000000009ca19b2c000000009ae29874984197e30000000096aa000095c7000095a100009581956100000000954193cc000093a1000000000000938192a79091904290218fe2000000008ee800000000000000008daa8d2400000000000000008c478a8e8a42000089c489828961000088c588a18843880287e187c187a100008781868884710000840383e1000083c100000000822d000081c3000081a100000000000000000000000080c77f4c000000007e297e01000000007de100000000000000007dc17c2d7c0100007ba300007b81000000007b42000000007b027ae1798b00000000794200000000000000000000000077cc000000000000000000000000764c00007621000075e275c175827561754100007521750173ca000073a1703c000000006fe2000000006ee800006e836e426e0200006da36d8100006d046ce16ca26c810000000000006c6100006b2a0000000000006ac36aa1000000006a6200000000000000006a4100000000000068cc0000661665e1000065c1000065440000652100006501000063e963a200000000000062a8628162616241000061480000000060860000606100006041000000000000000000005fa500005e0d00005de15bb25b625b225ae25aa25a815a420000596759220000000058e2000058a25862000000000000572a5701000056a35662000000005622000056010000000055e155c15544552155015484521451c2000051a100005105000050c200005082000050614f8700004f044ee14ea200000000000000004e8100004e0400004d0800004ce14cc100004c634c41000000004c21000000004c01000000004be14bc100004ac84aa100004a814a42000000004a21000000004a01496547ec000047c10000478200004761474100000000000046c446a100000000464300004602000045e1000045a200000000458143ed43c100004325000042e20000000042a20000428142610000000041e440e8000000000000000000003fc900003fa13f243f013ee13ec13e823e613e223d280000000000003cc33ca100003c813c613be43bc13b823b613b0300003aa300003a623a4100000000000000003a2100003a01396500000000392237cb37a1378137613722370136c236a13681000036610000000000000000364100003621000035663449000000000000000033c400000000000033a1000033243130000030c300000000300600002fc22fa100002f812e88000000002e4200002e210000000000002d282d012cc20000000000000000000000002ca100002c0500002aab2a812a230000000000002a01294600000000000028e30000000000002883286100002841000000002821000028010000000000000000000027270000270126c2256b000000000000254124c40000000024a100000000248123e521d121820000000020e520c120a100001fe600001f451f21000000000000000000001ec300001dc800001da1000000001d050000000000001ca300001c62000000001c03000000001be1000000001bc11b25198d194218c418a11881180417c2000017a1176200000000174100000000000016481621160115c20000156300001541152114e2000014a200001481142300001401000013e10000000013a2138100001361000000001341132100001301000012e112a20000112c0f110ec2000000000e250e010de100000d2600000c850c61000000000000000000000c0300000ae900000aa200000a810a23000009e2000009450000000009210000000008e207e80000000007a200000781074200000000072100000000070100000000000006e1000005c90000000005a100000543000000000521000000000501046502cd00350001 0x41e680be4ca176e20ae3c405b7870b45901561a0af83254be63a770c50df82094b0361da06a27c0742100425e31d3b4628bd80a44f00e8410085b387096cc74f118a14a0361d606a274074200042f33285b1870968c74ec98a1640365af870bd64c53899baf43295e464e964c750598a9d83142c606e5240d87501aaf102913803a1d804c1f8042cb9405dec50bb0ca1758082eef445db870b3d8d964b1a2ea33d55466a9b8ca52b98e9d63142c20826f00d4af01489b01d07c010b224d1743142c7934328068b6b0e16749b2c69345ccc52958ca4ea98a1bb035134052b940741e8042dac384aa63a750c507301a89901d078010b058a16049a2e23285c2020afd8a15f3142df33c5cf872b930e171c962cc62a57ac50b80ccd55995a4d31d41262a74cc516f01b8e403537a0566e40a44c00e875013076010aee4d16e4982ba6405b5262b64ca52618e9d13145b005225c0741d0042dbc395af870ae58d95499ba95335506666928c750398a9d031437006e6380d44b00e874013072010b164d14a19a2c393431a0683680a166c9b2ca935585268af24b15299aad431d39c6286c80d49e0150d90295a603a0e00215d4962473353966282500d49d8150d802906e010b3b0e166c9624532954e63a728c506b01a89302936803a0d802165e1c2ca92c4886529b0c74e498a15c03512405256c0741a8042c492c3906282440a56380e8340081a6050b124b0e398a0d202958603a0cc021608082bf33059125ab1a4b162b10ac262058064eae0c7d5b18da0531538c628af80ac68014ab001f11e03a1cc04c190042bb624579870aea4b12199aaa332938a6282380d4d7814831008570c50acc0415ab142b3628544650ada4d150b1a2b4328564020ac18a16ae1cad2c385a3258b418dd67b15acc62a592c52af58a15cb102b733748066aac4ccd53195aa03294d663e810c54e218a2af03711a06a6cc0acd701495a01f26e03c33807439009830008548c8091d90122b1a2a7628488c6890d90151b1a29f03054ec50a50c71510082a5c38549258a8d8815099926a31e4066282300d54f01313501e19a03a1940441600429f64053cc68ab7d115661c2ab93655526aaa64b15432124064054cc6ca818d141198a6932a45063a808c514e81f1aa0352680543300a44580e864011056010a48cd148b2028903c536050a5b0e13399b29932a44e63a76cc509981b0cb03553005422807413004296c3851ec6c898c74ff98a28803211203a0900214a18e29201c51c060a398c149e1c29192c520c64a3d8813298f1fd31451a064a2c0a54381312e01e19003a08402145b1a26401c513870a224b143b1b26332a44663a7f0c514301529ac3952f870a564b14631b26832b4c4654888c750098a9fb31451406ea140c8ac81592d02a18e052220074310098200084fa6509dc0413d99412c034256050a024b11018e9fa31435206a9fc0a86301488701d03e0109f64b13e31027b3353f26286a00d4950150c50294f403c2180740f0040c633410c6503100d04281427792c43e63a7e0c50960152760294ea03a9d002141e1c28264143cc527dd8814099b27e3344f265069c1049481b0c30351080529e00453980801d00843663848c0d13831a2663404346384880a13631a21931c23e0509b64f13631a2183404d46684780708e8082183404d46684700710e98e11b0282340504640708a00826401c4cf87099a4b13299b2630322aa03a44c0704180881b0084e3e889bf0e1374a126b6424d26849a0d05311a021c31d42c6387d8c50be8208700352a805243c0a04100e86001103401095710123b202606244bac609764c12661c25e931474c629718991731021b3364b66527c4c508701b0be0354b40521b40740c80425863c488c68864ca12931825292c4a2c407bcc50d3014a5001e49e03a0600212b61c25592c4a8c6494d8c52731824562a458c407b8c505e01a9a50290d603a05c0212661c243636496c4a8ad8811319a9ed3142f206a1a80740b0042396244840609098c12461c24792c48cc649158a922314a4362043063c7b0c51208191a402921603c2e40740a0042376244712608fd8d11f00e23cc3c46cc688dd8a11bb182366242f00688eb0e11cc9b2389324632588d58d91299a9eb3142ee06a8540a51a00e8130084652808c589117c9aa2e92c45ac6c8b18a915b1022432942e63c8a80d4bb01490801e16003a04802113e1c22692c44ac4a8918810e9951f431444606441c0a85701486301d0be02204002110b1222033443e0204180710e9a010502820805040c070800080fd01043787086a4b10cb1b21833642e6285c80d4a880e8fc01c0c202203c0210ab1825fc394b387095e4dd26c9b24a92c492c6e9018d91eb19a3b62b466c4a8c188514b1022833744466a878ccd0e195a1632a3e662a7a8c50d001b9710352a00563ec0a856814a1401f0ce03a17804c070042113343e46388224b10799a9f531d41c06a3e80a85601488101d01a0108324f0f11941f131c4006687c0c7102b141ee31c4118787fccd0f698e1fe32840d8788158a0f619a2033283fd2607b0cd1019941f431c3fd26070e4c8edc962006353fec407f4ca8fe0130f901e15603a200044058041fa3283f26387e00407c00e1f5c3c3e86687bcc90f94991f192c3e0c6a7b98a8f6b101ec32a3d66325b80a47b80f0a901d0ba02202802109620a10c3e41b87882f0e1054a0a0993640f2588118d90119b2013353f66687dccc8fb1951f331d3d46387a4104b681a8f602a1500521fc0742e0088090083cd260734c70f36201e5628398668790ca0f018e1e031c3c52587858a8e93101df32a3bc0523d40785380e87e0110100107524d0e599a1d192c3b6c647698947a0150a60293b203a1f4044038041c393c3926507218a0eac961d462039463c718c705281499f01d0f8022018020e94991d192c38a6545a40a43d80880500838ec50734c70e43101c731414603a1e8044020041cf93239d2587318c8e5b101ca31e39263a718c70e298a07902933c03a3c40485100880300838727879e4dcf1c999dd9323b925a7624b0ebb1b9d662b3a6c54741880e21951c203733a0565980a4a780f8f001e14203a1e0044010041bac40362c8039b1004a3201b7634360c5024d8d0da314092634123268650070dde1c1ba92c36cc5423d8a0d298e99f3140b6024239900d7b1a1b763436cc503598d0da3140d293431a0386cb0e0d8c961b062a2b8c523418a0d7b101a433533c6285380782d0091a231c342c506b4cd0d61941a4640118c686a4cd0d41941a6630346630688ca05e4a01a5934348c68684cf03d18e0a331c14ac6867d8a03c99a19e328381e886ff0e0df4a11619411c92806f64d8de49a9b99343712586d590846b201b363635cc686accf4d519a9a733134063a674c50a681505901232588062d900cd01418fc383332625f0c74b598a19802a312c68658cf0c449a19401c30cc5064f0e0c949618a62a30ac50644cc8bd18e96a31431f8706118d8bc98e9693141a6c5061e4d0c680e0d301c31125861d880c319316831431987062e4b0c531518962930ac50611880c1194967314304c685d0c70b9b141803342fe6505c8c70bdb1817801c2ea6305d0ca0be61c17a9362f32585dd894bb3101733322e46545b8c50b798e16f9302e18785b8c70b418e16831c2d92645ae4b0b53151696202ce65466f0e4cbe1c19593732126c63a4b0c1b1b1813372fc6665f4cacb898e96d3152cc6285900a0ae31a16233c2c0c6856d8d0aec9e15c9342b6c685380d0aa9941583402ae650160070aa9a015131c2a6c685498c0a899414e3342c7e88587108afe1c15e9422b4c84564d043819a9563312a8652540c74a798a14d0420ae0244ecd00a0e1c12302929403a4380447a004139334290078518c70a280e14333427e6684fe4b0988149210111e60105070e09c19b14032a27c6504c00d49000e90d0111e40104f30e09dc9613a631272c524e18808581a93502923c0223c40208e80813693c2166804d4cd08e00e11a02823005045c0409899411601c22a0384bd8c08a008133c382652644c24b09719b11b01d22603841c0447c80412c0342560504a80709381211201c22203849ccd08819412604024a0384100408c81a10301022e050484ca08b01a10201023ec604000d08e81410003423a0504180408b80e1150242352584658808c1931163142280544480d088808123c382452584818808f19b11c03623606a44c0d08800d1050111f80203e00208201410201c2020384318c0800080ff0102146683f80707e80810601c20c0684040907f81410492c206c40408c50800150fe00e1fa01043b0e086c9610b33621264c420c508381a90501d1f80383dc0207d61e0f90341f00383dc0407980e0f59321e92583c98807881514bc3929387051e4dca249994292d27b2584dccd89a01b92d0352520664a00ac9201390f01d1f60223d8024780040e6c401dd2603619006f61c0ec9311d66522f8c745318a0560121aac683a4cf06a49a0d16281cf87039a4b06b3150d06281ca6642f0c745298a0550121c6c50388ca07031a0dec381bb26c33d8d86e3150ca33517663a290c502a0090d36281a52683680706980e0d492c1a4c40344c985198a0530121b38703624b06bb188d662a1aac523418a067b100b933519a652288c502900904d010172c803358d0260080c963019787032a4b06431b0ae31d15662812c0486319a0c5328188020304d006019404a01c16ac602f58c05d3180b863416b2582d18a859b148b262015e6522a8c502480904801015ec4811c0405f61c0bc9361772582e58d85bb130b6625162c482c18805719a8a931408c0242a8c605661e0ab3341526381140405198e0a331c14f26429a4b052b150a46201446543b70e47561c0e89371c926c3864cc6fc968db92c19cc6c330cdc6399a8c33331846562fcc9c5698e8a83151426281100484ce2009464012f87027a4c44e99486d31d0fa6282498d048c9a09ac3813325824d8a847b1406b31d0f862825f0e04731b0893350d463a1ecc504849a09192c120c401e8c504ae1c09492c126c542498a447b1408e6201186521e4c504631a08ac3811325820cca83198e88031410e668218ca0428080833400c26382070f04019a05d31c0f46381e8c703f49907d92c0f8c541ed8803c99509fc3913987026e4dc4c49b09692c11ac6c22ccdc4419a88433310465619cc743f98a8783140dac5015810039c9a06b6280aa08016c0d0353140530340e7268194cd02d01a0520280dec501440d02801406f64009e0681b18c036e1c06b9360d52581a5894343100633350c2654174c502701404d01c0cac681300a031b1405f328096068184c702381405f34008c068174c70228140536280ab28016e4d02d31a0580300a6c5014d8a02681405031c0a0668134ca02380e0480280906301258902381a056c380ab26c1524b02931b05133509e63a138c502601b04b03509404c11807422804076f440eb8841d30e0394a10716410e0c6c1b98a433b140666200c8684188d043019b05e3290b86281641082b81b0440340792680dccd01d49604162508003a06404403804035328068c500f64b01e31003631e06463805c0440300403a92c0626540900a40b008805008066c500d18801998a0040080712580dd8801b18f03531d0646380c4c500a01482c01d0060100bccd01699402d63005d878050cd0161940223340546500958801419501c01e02202203002012c98023930044c600a64c413c9802692c048c40084ca80d80f01001101601007c0a00f00e01c93003606803c0400c1920159300232600664b00bb1501662002865404cc640918a01002901e03c0280200631800d93001605002804002008004010010c4c01d8800318f00531400603c10a4b41fc9603e62b076c540e58801819502b02b04005207409c0d00f80e0110120120080217be1caf0c385d326eb764d96b4962ae63653866ea10cd539199a6132b42663a7a0c54e098a19c0372ca06a5300ac778150a00290ee03a10c04c0080400001f 16 5 12 10 1 5
def s13Data : (Nat → Nat × Nat) := fun i => decodeNode 10 22 0x328be4c96f8c390040a6f6931bc4ca6f1328bccc9ef1029bc70e001628bbfd12eac38ba8ca2eb010baccf6ea9370058a2e8c39b798a6e501db970e2de92cb78ca2e1010b84ccede33cb7c0dede9360064c2dcc39b5e4c6d8329b600a6d8c38b5e4b001c39abcc76d301db4f0e2af92cabd8deaf62babf0e2cd92cb358aaafc38b2a4b2ca629abe4b6be01db1e4b2be621afa4b2c301db0d882be010b04c9ebe330afc0aebe628abf0e2ba624aee4b2ba620abd8a2b8337abe4d2b2628ad4ca2b2628acc042b2333abd8a2b0037abd8d801f44a770e29d936a764d69d92ca7590a9d628a9d8da9dc38a864b2a1620a84042a2332a858d29d640a798d29e03ea74cdc01028a6f0e68532aa600aa98c38a170e29692ca14c7294c38a340729292ca358ca8d620a358c28e032a358da85634a2c0de85c38a1a4b286636a180aa86032a14cd401c389cd906733369ce4b27f02a9fccd27392c9e98827a3359e807a7a3289cc0467392c9d00a67401d9d0022740109ccccc01f449898d270c3898a50a6293c9b18d26c642988cd26a342988d0662c3898e4b26333698c0726403298cd026232b00589260c398524c65a93097589a5a3299680a65ac388518f2589378530e24e92c9398ca4e63193a4b24f62093c07a4f01d93d8c24e9368530e24b62592e4b2146378530e24192c9058ca4162a9058a6416209058c2420329058da146348f80723e6338530f23c62b8530e2349368d24ca346308d9892366368d007634625852502316248c5886149358aa4b22a6368a98aa2a6208a80d62a620850cde14c3888e4b22362588d8822303288ccd614624884cd21f01087ccce14340874cae14c3885e4b21763685ccda1731485ccaa1463085407e1431d007105e93348470f9e93358380d60ec3c7a64f20cc387a6505e99367a70f20892c7a70f2056288158d9e932880ccd9e93357a58d5fc6207f24c1fe32a7f0099fc3347a4ca1f831c7e0041f83327a4ca9e9c3c7d0cd1f431d7a64c9eb92c7ad8d5eb3247bd8a9eb6207acca9eb3197acc71e90417a4c540193770b101e4628790ca1e493370a4b1de62a778c71e032a7780a5de93270a4b5c2632765895d901d7664b1c26377098adc292c751881d462a70a4c9d192c745881c29327164b1c531c7358c9c5620714c79c531d715881c731471cc71c5314714ca9c293c70c0ddc2314007d119dc386765099d9366764d59dc386ea4b1ba9346764b19d6346d98a1b66426758a1b46366770e1af92c6bd8a9af6206bd8d19d3346b0ca1ac33d674cd59d3346a0ca1a83316758c1a69346858d1a131868cca1a233c684c759d628678ca19e3146740dc01c395980a19a9316600a998c38598cf19693759807194c386464b1913326464d966c3863e4b16601c6370e18492c6118a9846296124b186620618c9986628611881846365998d182337598cd17f3285fcccd6632b59b0e1726305ee4d97292c5c8071786255c9881723185d4ca1743325c8ca97231d59b0f16e9305bcc716e31559a4c96792c59d8a96762059cc716832a59cc51660350040a164f44534cf162c425358d160c385365094d93c56e4d15b63456d9094d341534d015732855ccc54d340554ca54d63454d8c151328544c754d314534cd14e0425340ac01c393c00754ac383c00f1489373c0c714501c5164ccf033450e4b4f0c384f8ca93e92c4fcca13e92c3c30e13892c4e18c5386294e1881383363c24f1353344d40dcf0c384ba4c92e3284c64b12e6304bccd92e0353c00d12a0284a80712a0333c00acf03344941012501c49409cf0c384424b1103284858811063047ccd9100284740d9100354424b114620450c991401c45cc51140244540a9140344400d1110104440691001d3c30e0fc92c3f18c10c3363f0cd10a3263f0c50fc0353f00d10601d3f24b0fd6203f4c50fd0244040a8fd0283fc038fd0083f4070fc0113c30f0f70343dc070f70103dc024f09323c64b0f101c3cd880f102a3c4020f002a0064c0eec392864c4eb3293af0e0a133c3a64dca1c383964b0e53323964d8a1628388ca0e29332858d0e092d2870e0dc9363718a8dc92c284070dac3833e4b0cf63133d8a8cf62933e4b0d101c34d880d13263458a0cf62033d8d8a1634334cdca1c383224b0c86303258d8c8335284cd0c4328310040c4333284caca1340300ca0c03272870e0ae6302f64d8ae92c2b98c0ba6362b98d0b86262b9894ae92c2c98a8b26292c9880b26242b9880ae6242bccd4ae31d2870f0a93342a4c60aa31c2a4c54a193228a4b0a262a289880a231c28cca8a23142840a401c391e24c49d3292770e0789371e30e09992c2664d878c3825e4b078c3823a4b08e62a2398a48e92c241880906282398808e6361e18d08c3371e30e08992c224cd478334214ca085010214ccc7834020ccac78c3c200cd0803151e24c87992c1e58a8796201e4c707a32a1e4c507801d007d1044c421130e0449341ce508446411118d8446401bd8a444c381a18c06c9361a24b0686251a18806862811188044634194d084462818cd044431c184cd84434017cca44431c174c50449341698d05a0421100c0580361130e0459361164b04562814d8d845335114cd05031d114c50453281340d8450351140984562411cc604803411c074450081140d0440130064b4026251000744092c0098ac0292c0f18803c62a00a4b03a62000a4b0316200c4c783131d0c5880333140ccc70313140c4ca8023340bf0f02c6300b4ca02c02b008ca02a931084ca8289300864b021930095880219300898c02232a0840a4020280780701e02700a4c01c03406c07c0292c03cc901862a03d8800f930054ca80f31903cc500f9300440a40f01e03c044029300298c00c0280280400a0090098980362000cc780331400c0400401e00c0200200800407c00 i
def s13Tags := dagTraceTags s13Mask 30 (dagTagBases s13StockWords 0x7c0f00f00003c0383c00e01ffc0000000fff 0x33720e8872a69390993024c1033c4cc0045113 30) 8 s13Data
def s13States := dagTrace s13Mask s13StockWords 8 s13Data
def s13MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s13Moves := dagMoves s13MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Autos : DagMovesOK s13Mask s13Goal 21 s13Moves := dagMovesOfCheck (by decide +kernel)
def s13Check := dagCheckNode s13Mask s13Goal s13Chart (dagKnownCloses s13Goal s13Cuts) 762 s13States s13Moves s13Links s13Sample s13Tags
def s13RootAt (token : Nat) : Bool :=
  let s := rootState s13StockWords 8 token
  !dagAllowedRoot s13Witnesses s.2.1 || dagLocal s13Mask s13Goal s13Chart (dagKnownCloses s13Goal s13Cuts) s ||
  dagRef 762 s13States s13Moves s13Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13RootBlock0 : treeBlock 0 32 s13RootAt = true := by decide +kernel
theorem s13Roots : dagCheckRoots s13Mask s13Goal s13Chart (dagKnownCloses s13Goal s13Cuts) s13Witnesses (dagRef 762 s13States s13Moves s13Links 0) s13StockWords 8 = true := s13RootBlock0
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
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block96 : treeBlock 96 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block112 : treeBlock 112 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block128 : treeBlock 128 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block144 : treeBlock 144 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block160 : treeBlock 160 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block176 : treeBlock 176 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block192 : treeBlock 192 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block208 : treeBlock 208 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block224 : treeBlock 224 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block240 : treeBlock 240 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block256 : treeBlock 256 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block272 : treeBlock 272 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block288 : treeBlock 288 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block304 : treeBlock 304 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block320 : treeBlock 320 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block336 : treeBlock 336 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block352 : treeBlock 352 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block368 : treeBlock 368 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block384 : treeBlock 384 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block400 : treeBlock 400 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block416 : treeBlock 416 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block432 : treeBlock 432 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block448 : treeBlock 448 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block464 : treeBlock 464 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block480 : treeBlock 480 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block496 : treeBlock 496 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block512 : treeBlock 512 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block528 : treeBlock 528 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block544 : treeBlock 544 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block560 : treeBlock 560 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block576 : treeBlock 576 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block592 : treeBlock 592 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block608 : treeBlock 608 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block624 : treeBlock 624 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block640 : treeBlock 640 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block656 : treeBlock 656 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block672 : treeBlock 672 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block688 : treeBlock 688 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block704 : treeBlock 704 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block720 : treeBlock 720 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block736 : treeBlock 736 16 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Block752 : treeBlock 752 10 s13Check = true := by decide +kernel
theorem s13Verified : treeBlock 0 762 s13Check = true := (@treeBlock_merge 0 384 378 s13Check (@treeBlock_merge 0 192 192 s13Check (@treeBlock_merge 0 96 96 s13Check (@treeBlock_merge 0 48 48 s13Check (@treeBlock_merge 0 16 32 s13Check s13Block0 (@treeBlock_merge 16 16 16 s13Check s13Block16 s13Block32)) (@treeBlock_merge 48 16 32 s13Check s13Block48 (@treeBlock_merge 64 16 16 s13Check s13Block64 s13Block80))) (@treeBlock_merge 96 48 48 s13Check (@treeBlock_merge 96 16 32 s13Check s13Block96 (@treeBlock_merge 112 16 16 s13Check s13Block112 s13Block128)) (@treeBlock_merge 144 16 32 s13Check s13Block144 (@treeBlock_merge 160 16 16 s13Check s13Block160 s13Block176)))) (@treeBlock_merge 192 96 96 s13Check (@treeBlock_merge 192 48 48 s13Check (@treeBlock_merge 192 16 32 s13Check s13Block192 (@treeBlock_merge 208 16 16 s13Check s13Block208 s13Block224)) (@treeBlock_merge 240 16 32 s13Check s13Block240 (@treeBlock_merge 256 16 16 s13Check s13Block256 s13Block272))) (@treeBlock_merge 288 48 48 s13Check (@treeBlock_merge 288 16 32 s13Check s13Block288 (@treeBlock_merge 304 16 16 s13Check s13Block304 s13Block320)) (@treeBlock_merge 336 16 32 s13Check s13Block336 (@treeBlock_merge 352 16 16 s13Check s13Block352 s13Block368))))) (@treeBlock_merge 384 192 186 s13Check (@treeBlock_merge 384 96 96 s13Check (@treeBlock_merge 384 48 48 s13Check (@treeBlock_merge 384 16 32 s13Check s13Block384 (@treeBlock_merge 400 16 16 s13Check s13Block400 s13Block416)) (@treeBlock_merge 432 16 32 s13Check s13Block432 (@treeBlock_merge 448 16 16 s13Check s13Block448 s13Block464))) (@treeBlock_merge 480 48 48 s13Check (@treeBlock_merge 480 16 32 s13Check s13Block480 (@treeBlock_merge 496 16 16 s13Check s13Block496 s13Block512)) (@treeBlock_merge 528 16 32 s13Check s13Block528 (@treeBlock_merge 544 16 16 s13Check s13Block544 s13Block560)))) (@treeBlock_merge 576 96 90 s13Check (@treeBlock_merge 576 48 48 s13Check (@treeBlock_merge 576 16 32 s13Check s13Block576 (@treeBlock_merge 592 16 16 s13Check s13Block592 s13Block608)) (@treeBlock_merge 624 16 32 s13Check s13Block624 (@treeBlock_merge 640 16 16 s13Check s13Block640 s13Block656))) (@treeBlock_merge 672 48 42 s13Check (@treeBlock_merge 672 16 32 s13Check s13Block672 (@treeBlock_merge 688 16 16 s13Check s13Block688 s13Block704)) (@treeBlock_merge 720 16 26 s13Check s13Block720 (@treeBlock_merge 736 16 10 s13Check s13Block736 s13Block752))))))
theorem s13Blocks : treeBlock 0 762 s13Check = true := s13Verified
theorem s13Known : Known s13Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s1Stock) s4Stock) s3Stock) s10Stock) s7Stock) s9Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13StockWords s13Goal 9 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s14Mask : Nat := 0x1f877b
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14StockWords : List Nat := projectDAGStock s14Mask sBase [0, 1, 3, 4, 5]
def s14Fact : (Nat × List Nat × Nat × Nat) := (s14Mask, s14StockWords, 9, s14Goal)
def s14Witnesses := unpackWitnesses s14StockWords [271369, 3073, 533520, 794128, 1057811]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14StockWords s14Goal 9 := by
  apply essentialLift (witnesses := s14Witnesses) (cut := s11Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s11StockWords) (by decide +kernel)
  · exact s11Stock
  · decide +kernel
def s15Mask : Nat := 0x1fffc0
abbrev s15Goal : Nat := sGoal &&& s15Mask
abbrev s15StockWords : List Nat := projectDAGStock s15Mask sBase [1, 2, 3, 4, 5]
def s15Fact : (Nat × List Nat × Nat × Nat) := (s15Mask, s15StockWords, 9, s15Goal)
def s15Witnesses := unpackWitnesses s15StockWords [533520, 794128, 9225, 1057811, 271373]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : Lower s15Mask s15StockWords s15Goal 9 := by
  apply essentialLift (witnesses := s15Witnesses) (cut := s11Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s11StockWords) (by decide +kernel)
  · exact s11Stock
  · decide +kernel
def s16Mask : Nat := 0x1fffff
abbrev s16Goal : Nat := sGoal &&& s16Mask
abbrev s16StockWords : List Nat := projectDAGStock s16Mask sBase [0, 1, 2, 3, 4, 5]
def s16Cuts : List (Nat × List Nat × Nat × Nat) := [s13Fact, s14Fact, s15Fact, s11Fact, s8Fact, s9Fact, s12Fact, s5Fact, s6Fact, s7Fact, s10Fact, s0Fact, s2Fact, s3Fact, s4Fact, s1Fact]
def s16Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 11, 15, 18, 0, 0, 0, 0, 0, 0, 0, 1, 8, 9, 13, 16, 14, 17, 19, 1, 1, 1, 1], rfl⟩
def s16Sample : (Nat × Nat) := (0xa0482612080481a1204848220f0803c100f08830200c070301a0c040301c0b0682c120b0a028260a088281c0a04828100a008281c070681c12070401c02070a01812060401802060a0142605088142005070141a05008142604080101a040481002040880c20030400c0203070081a02008080200, 52)
def s16Witnesses := unpackWitnesses s16StockWords [271369, 3073, 795664, 1056272, 1319955, 533517]
def s16Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x29381a4d8692a6a44b28faca3d0e8e86a39840000000028dc5a32a68b89a2d868b03a2b868a64000000000a288a88cba211287e3a1f068782a1d0a86e3a17a28583a148c00000000285010000284e1a0fa00000a0e0c0000a0d840000000028341a099c0000000000000a080c00000000281e10000281c100002806b9f9c27c709f1067b869ec8e7b019eb0a7a449e2b677e69df0677259db0c00009da0a76429d696742c0000274019cc9e73019ca8e72819c52a70a59c10e70029be126f239bc0400009bb866ec19ba0a6e61000026e419b80a6cab000026c439b08400009b0066be1000026ba29aaa26a629a9066a219a69269620000269229a38800009a28a686299b36649298bb662c19889400009878a61070000260a3981880000981065f869792a5e21978065d84971280000970865bc3968b659090000258c20000258a10000258819608e56ea0000256a295a040000959865603953a4000095288000094f1e53a194c1652e194b04000094a0a51e5941b0000094104000093e1a4f61000024ee493b04000093a840000938924cac000024c2493004000092f864aaa9289000009270c0000000024982920ae48010000247c291c18000091b84000091a0c00009198645680000245410000244679108a43e20000243c190e0a436100000000000000000090a9800000000242810000000000000000000000241888ffb63e6c8f9063de3000023d648f3923baa8ee063b618e8a800008e78a39070000238468e08400000000000000000000008e00637460000000000000000008da1800000000000008d69e35818d39400000000000000000234c18cf9c00000000000008cd9000000000000008cb1400008ca8400000000000008ca0632048bfc400000000000008bf062f258bc062ec28ba840000000022e818b88e2b768ac8800008ab8a2aa28aa062a618a61c00008a586282a89e9227438999e26038968e25628950625218938a24c188f9e23c10000223a18892e21e38851621210000220c3881122021000022001000021f4687c08000087b861ec1878180000000021d84000000000875840000875061c67871061c2186d1e1b2186c04000000000000086b8400008689800008642618c28618c00008610400008608618010000217e185e8a164b853321273845a210a68420400008410a0fc483b9e0ec100000000083a0a0da7836060d04833860cc18320a0c0482ba40000829920a22000020a010000209a38212c000000002082181d1e072100000000081b8a06070000205e18149800008140604468100a03c200002038280d84000000000000000000000080a1c00000000202610000000000000000000000201687ffb1fec97fa09fe617f80dfcca7f285fbc77ee84000000001fb817ed09fa860000000007e79400007e688000000000000000001f96200000000000001f9227deb000007dd0c00007dc85f6e200001f6c100001f6827d811f44e7cd9c00000000000007cb1400007c98c00007c80c00000000000007c709f0a900001f02400001f0017ba3000007b90800000000000000000000007b885eda400001eca87a9c9ea227a691e98100001e94200001e829798c0000079805e4ca79209e46179089e3a478d0c000078b8de2a27890de12900001e0e200000000078304000078285dfa877e05df61778a9ddc377685dd4300001dd2177389dcc177284000000001dc8176da5db2200001db01765b5d94100001d92176404000076384000000000000076305d74c75c85d6c300000000000000000075a85d62475804000000001d5e100001d526750a1d38500001d36174d04000000001d2e3747a1d1c174609d14200000000000001d0c400000000074284000074205d06100000000074105cf4873731cb5472b8dcaa200001ca62725a1c7ec71e0dc74271b8dc6c100000000071720000071511c3cc00001c3a170c15c2e170a88000070a04000070811c14600001c12170404000070385c00700001bfe16fe88000000001bf246f8a000000000000006f788000000001bdc16f58dbbcd6e9adb9a600001b9816e48db90100001b7e900001b7a26de0400006da2000006d90800006d78c00000000000006d60c00006d58400006d315b3c86cc95b2e200001b2646c905b2216c805b1e100001b0e86c305b0a100000000000000000000001afe66bc1dadca6b60800006b58400006b315ac066af09ab066a631a9616a505a8e369fa0000069e89a78169d09a64869711a5826948da50169211a44268ca5a2c368a09a1c66858da12268291a0626800c0000000019f46676380000674100000673099ca1000019c43670859ba466e059b6166b900000000019aa2663b998836610997e365e89978165c1196c265a0996616590596210000195e20000195c1652a5944300001942100001940164e1191af646059104643099044640858fe263d918f4163c840000000018f01000000000000018ee16381d8d84000018d61000018d41632940000630918c016274989a16241588c262209886162088000061e91874361c85870161b0986a161a05866161905862161789852660fa983a200001834360c8582476080981c26051181020000180c2601118021600057f845fd8400005fc897f015fb097e065f7857dc15f6857d435f4857ca45ef997ba25ed897b225ec057ac25ea0979a75dd4d77215d91d76215d1b974220000173855cb9400005c4b970c35c20970615c00d6fe15bf056f635bd056f02000000000000016e650000000005b9056d0a0000000005b3096ab15aa056a235a80569275a29168810000168615a00d67c259e85678100000000000000000059b1966a1000016662594a800005938964a20000164815908d6211587840000585900000000000000583155f2d000015ee257a0c0000579095d0a57118000057008000056e8d5b8156d840000569255a215680559e1563a0000056288000056014000055f08000000001572500000000055c04000000000000000001564600001562100001560154f4800000000153a154c1552e154a8952810000152610000000000000151e45449950e20000150c1000000000542855024540054fc253d8d4f4153b8d4ec15398c0000539040000538094dc2000014da1000014d815348d4c85525e4000052505492100000000000001490151e30000051d094721000014701516ac00005139800005130544a151205440400000000050e8c000000001432450c0542e1000000000000000000509900000505a13fae4fd8800004fc0c0000000013ee1000013e45000000000000013d67000013cc54edac0000000013b410000000004ec0800004e82139e10000139c14e68400000000139810000139610000000000000000004e39000004ddb137414d99c00000000000000000135e40000135640000000000000134a64d20400004d08d34014cf8533c10000133060000000004ca1132614c90532210000000004c80531e10000000000000000004c59000004c0a92e30000012e01000012de14b70400004b6840000000012d810000000004b5852bec000012bc10000000004ae092a880000000004a88c00000000000004a80400004a611280c49f08000049d10000049b8c00000000126c10000126a149798000000000000000001250700000000049195232a48c0522c248a0800004898522414880800000000121a34860521424848521014838520c1482852024480051fe147d911dec477051d25474051c84471851c22470051b6546d051ae346b04000046a8519c746684000046604000046585194100001190200000000046309178a45d09172145b8916a20000000000000000000000000000000115e6452a9148145185144145085140144d95134144c85130144a1000004490912214480400004478400004468910e643cb90cb44310d0b0a42b850a83429090a024270908c842111082141f0d07a141d0d0721000010685413b4000041099038540d85034140920000040808000040594000040488000040388000040304ff2d3fa1400003f90800003f808fc8c00000fc423ef1000000000000003ed8cfa493e808f9c23e58cf9223e404f8c23e284f8813e108f7a53d7b8000000000f5a200000f56200000f5033ce30f3423cc08f2e13cb04f28200000f2043c784f1830000000003c584f1413c48400000000000003c388ef6c3bd04ef213bc04000000000ee843b794edc13b608ed233b404eca300000ec8100000ec613b10400003b084ebe23ad14e9123a308e8a13a10c000039f8ce7c139e84000039d0c000039c08e6a300000e62400000e60139610000000000000039584000000000000000000e52239024e3c238e84000038e04e32338c04e2a300000e28137fd4000000000df4500000df2137b0cde6337904dde337688dd813748c000000000000037388000000000000000000dc0736938da2136804d9c200000d963365040000360a4d80100000000035e10d76135c88000035c04000000000d6e135914000035884d5c300000d56300000d54100000000035484000035404d4c200000d4a100000d3a8349a8d24100000d22134804000034784d1c13439cd08300000d04200000000034008000000000cfe100000cfc133c94000033b88000033a88cda833604cd2333388000033288cc0532f84cbc132e84cb6200000cb2200000000032b0c000032a08c98800000000032584000032390000032288c86232104000032008000031f84000000000000000000000031d14000000000000031b8cc6c100000c6633123cc46100000c44100000000030e94000030d88000030d04c26700000c1e400000c1c100000000030418000030308000000000c0252ff8800002ff04bf442fc84000000000bee22f898000000000bda42f60400002f584bd4100000bd2100000000000000bca40000000002f204bb4a0000000002ec8400002ec04bae100000bac10000000002ea84b98900000000000000b92300000b7302d06400002cf08b26b00000b2222c804b1e12c688000000000b1052c28caf6a2bc0caec22ba08ae232b80400000000000002b68c00002b604acc60000000002b284ac242aca000002ac04aae12aa88a9a800000a96200000000000000a9412a21800002a184a7a600000000000000000000000a7622992400002980800002968c000000000a56200000a5412938ca3aa28d0ca30228a8ca2812888ca20128518a102283849faa27e04000000000000027c10000000000000027a8c9e622780c0000000009dc22739c9c83271089c2126f889b8326d089a86269849a032678499c12668499812658400002631400000000000002611098210000098010000097e100000978325d08972100000970125b0896a1000009681255a400000000095412531094822518494412500893e10000000000000000000000093c10000000000000093a10000092e600000918b23e408f42000008ec4239100000236948d81000000000235848ce4000008cc12318c8c41230848c0122f84000022e0c8b6100000000022d040000000008b21229988a41000008a210000089e22270400002268488c70000088a100000000000000888121f1887a121e04000000000000000000000021c8c00002191c86210000000000000085e200000854520d4081cc0000081a12049080091fe1000001fd847f031f82000001f68c00001f6047d611f40c7b8c1ec8c7b011e9947a410000079e31e324774c1dc8476661d71475a11d58875410000000001d19c74411d08400000000073a41caa000000000000000000072810000000001c5a471220000071010000070e10000070641b9c06dc51b5106d211b4040000000006c270000000001aca00000000000000000006a470000000000000069671a504675019c0866c21998c66220000065e21970465251930c64a10000064431908463e218f0463a118e04000018d08632118824601017f085f4417c8400001791c5e21175985d22174045ca3172045c0416c205ae116b045a63169045a211669059811658459221602456ab1598855e41560c00000000055611539000000000054c100000542500000540114f8400000000053c114b9c000014b04524414428000000000000014308508200000000014108000014008000013f844fc113aa40000139884dc5136840000136044ca71310c4c2113004000012f084b0612b084aa1128904a011268c49811250847eb00000000011e88470511b0846630000046411159c440b10f8443c110e84438110d84000010c88000010c04418c1058441411040800001038440a2102044042100843fe20fe8800000f6c000000f4903d010f38400000f3043c820f1843c41000003be30ee8800000ee0400000ed8400000000000000000000000000000000ed043a670e3b038c10e28438810000038420000038210dca037010da8c00000d90c00000000036020000035e10000035c10d41800000000034a30d20400000d10834210000000000cf8833450000000000cc0832e10000000000000032a20000000000ca0431a70c31c30a10c20430610000030410be942d530b4842ca40b2042c610ae1c2b610ac882aa40aa0429880a58429410a484290109fa427c109e84278109d84274109c842701097a425c10000025a10949000000940424e10930424a10920423a708e04236108d04232108c0422080878400000870421440000021210000021010838420c100000000008284000000000000000000000000000000008014000007f081e6b000001e03000001d84000000000000001d42000001d21000000000072140000071841c0300000000006d940000000000000000000000000001a680000000000000000000000000000000000000661c00000000019420000000000000000000000018c405c3814b30520400000508c140104e10136104b90000004b0400000498c11c50460811230000010e204288000000000108100000106103f140000000000000000000f4400000000003c08000003a8c000000000000003a040000039840000000000da6036040000000000d610340c0000000000000000000000031940a510288400000000000000269000000000000000249008e20000008a20000008810210808210200400000000007a301c1400000000000000000006e100000062600000060100000000000000000000000000000000050800f28020e000bc0001 0x3dc03437e8d3110ec3823e9880dfa34131c0cd85823140f680d910cf4437e1934c6e6422d098a458062037e0d3480c34c47f8d091fc32947e8ca06943140f601091d4f4d45a3d3110af4443aa530f1264c37d8d34c6c34347e0cc4b4031d2010c5453e3140f58108b3e31d1fe0c5452c3144413d10c683432ce0c747f431515a0c503d40420f48101102f4447b1880c663421fc8c503d00424404940c6464e2cd98a47f062047c0d391ee32947a8ca08083140f381390fef4447d30f4c6234347c8cd51e83332cd0c747ee31514a8c503cc04242ca5010b0c4c3bb99311e462842bb1310d89423780d04c3a3351458c511dc34c4768ca10d6c4e42b3130f0664e3bb19311e062a47798a0dde34d30e0d051d83252cc8c745143144718d24c343412cc0c7450c3144292500ee86404740d210a29403b99900c283344282500c26334427a500ee46403768d0109cc4c3b8a5311d06583761930c246404738cd11cc32847280411c233446c8ca119e01032f8d011b632846900411bc01c46f0c711c2f4447024b0f0464246f98a8c223352c40c747da31446e80a8cbc34046d8cd11a201046b00711ac32846cbd110d294246c18a51ae6203758d047d831446a8078cba04046900d11a20284660071198028467bd110d09423c09908df23423080cd4b0e31d1f58c5119c03546680a519601d46500211c7250433b138f0094e37c1938dd464d3079904b0c6291f51880cb83414710cd51b833446d0ca51a83284698c511a001246480411e3251475c9411d4f44433250909a9403bf9908ee06404748d3d1c834b4640d24dee3433748d04c1c3352c28c747d23151418c51098c4045b30e10ca936425a4d11663412c20c744fe3144253100ede6402c218a0edc634424a4d0edc6344243100eda9404618d0118432845abd110c8c42423b100efc6423b6190118c62a46298a116434d4578d251883294608c94b0631d13f0c51108f44431b10908cc402c10ca517c31d13e8c5108ac404223d30ed664c2c118d117c62845e0c91086c403b519011763403b499011763284213100ed2640420bd30ed094c45e18d117434c45c8ca1106f444313109080c403be9908ece64045f98a8dec34345e8cad1703272c08c747cc31513e0c5116c62845abd15106f444588d0d15c33f2c00c747c831513d0c51068934419b100ec664045998a0c36c484593d11162c3842fa4d90629343be18d8ec26344568cf915833d2b68c747c63144183d30ec094c4550d0113c328449804115233444e8ca112401041724d0ebc634416b100eba9404528cd11220103ae250114032844b0040eb66403ac98a1148028453a4f114601c3ac18d11486303ab8cd114631c4553d11152c3842f24d915092c3bd98d8eac63445318a914a3412b60c747c431445100a9056c404500cd112a010415310113401c41418a104e93444d0ca113cf4444eb0e10ba93641324d113862944d98807c231444c807904a9343aa98d0ea863441224d1046c403a9a50112c03444a80a1044c403a919010409343a818d0e9e634447807103e93444780a103c6283a70ca1126f4444930e10b893640ea4d0ef46363a698d11223413798cd8ad631d1f00c51120029447007511a008457c94115cf4442db109038c403bca508e98940456993915864d3791908ad46291ef98811563354508cd113e32944c0ca112e31444a00491180104603d1516ef4445a30e10b493640da4d0ef06363a598d11603434458cfcde23372b48c747bc31513c8c51030c4040bb100e9264044498a8ad031d1378c507b434c4438ca1110c3c40b2530e9064c3738d3510c3312b30c744dc31444218a8aca31d1360c50ac631d1398c51102328441b0f51043354400cccac431d1eb8c544d6314442bd150fef4440aa508e8e6423730d0cd0e3413378cfcac231d1eb0c544d4314408990107c93441eb10102094c43e8d010f832843931350aac4141e3101034c384079930fac34d43d8c94abc31d1320c503ac03641bb10106cf4c43c8d310f0328435310d0c0c42429b10506ac4040cb0e0e486423728d0cc1a33743b8c9cab631d1ea0c544c63140ea80d90e2c4340b30e101a6423ea0d0cc183372ad0c747a43151308c503a803640525310e8628404190100e64040325310e032843780410e72504393d110e2c38405990900a64039198d90dc3493038ca4ab031d12f8c50e4464043618a0e426403710cd0dc26404348ca10d0010435c9410d4f444021908e406344338d24dc03353030ca4aac31d12f0c50e3e63443298a10c2f444019908e3c63443198a8dbe3352aa8c744ba31438e99010c2f4438e18d0dbc3352aa0c744b831438d98a0e3462838c98a0db832838c24d0db663442f0d010ba32842e00410c8f454313d110c0c3840018d8e2e62842f8d0d0b633f3e98cdcdb43292a90c7479e31512d0c510b262842a3d10ffe64242b98a8c0a3352a88c744b23143fe99010a8f443020cd4aa031d12c0c510a233c3000ca10a264c2ff98d10a032842780410b0f4542b3d110aac39429b0e0ff86364290d0d09c33f3e60cccbfc3292a70c7479a31512b0c5107692c41a0cd4a9a31d1290c50a9a6284248ca1074c383fd98d909862a42598a10663414180cf50943294240c94a9831d1288c51072c382a58ca508a31d1280c50a9663442298a108632442198d108432841fb0e5070c383fd18d908c62a3e90cdcf963334220cad0823272a50c747943151278c50fde6403f6a4d107c32841fbd10fd86343e88cd507a3252a40c7449231441d98a107262a2a38c7449031441b8ca1074c3941c30e10643374178ccd06c3272a28c747903151238c51068628419b0e106492c3f598a905c3324168cc4a7631d1e38c51054328411004105232841080410400103f498d0fd06284120041054c38414a4b0fd262a414188078c314413807904802841130e104292c3f318a904033529d0c7478a31440f807503c0084183d1105ec383f2a4d905c6424169904a726291e218810583364158ca504c3284128c5104601240e804108ec3942030e107892d41aa4b0fc862a4188cdd0383333e80cacf9432729c0c747863151230c50fc464c38b1908a6e31d1228c50fc263640c18a8a6c31d1220c5102e9303f01908a6a31d1218c51034f4540cbd1102cc383ef9908e2a6363e48cfcdb233729a0c747843151210c50fe69343f8a4d101cc38404a5050029363ff24d4fe09343f1a4b0f9033d4098c744803140e380a8fda9344088cd0ffa9353f624d0fc492c2988d0502031911e8c5038c02a4073d110109353f024b0a5e34111e0c5038a02a3fc98a100e0104053d11012c3840424b100c33d2fd8c74476314401bd11004c3e400b0e0a5c33536c0c744743143ffbd10ffcc383fea4b0ff26363e38c94bf231d11c8c50feec3c3f930e0fde92c2968cd4f8c32511c0c50f8a3243fbb0e0fdc92c3fb1880fd43313e20c94fea31d11b0c50fe4c383e18c94fe231d11a8c50fdec383f724c8a583293f68c644643143f38040fce9303f530f0fd23343f40ca0fcc0103fdb0e4ff4c383fca4dcff09333fa24c8fe692d3f824b0fd86203f58cdcfca3333ef0caca563293ee0c9cf9e31f3e10c6477a3151188c50fc26243f1bd10fc4c383f024b0f823311180c50f803183ef18a0f7e3303ed0040fb46283ee24d0fb63283ec8041028f454093d1101ec38406a4b101864340598dd00a63540218ad00062a3fe18a4fc86283ef9880fba3432950d04fb033f3e70cdcf7c33136b8cacbf031f1de0c5445e3140e00078fa2c402989930faa9482979930a5c64038a18a0a5a64029618d0fa4f443e8a4b0a566343e798a8f7a3252910c747763143e798a0facf443ea30e0fa69363e824d0a5464c3e71908e266363de0cf4a4231d1dd0c50f8e9403dd8cd0f5a3283d20040f8c9403d60ca0f460103e5bd10f849343de98d4a406291dc9880f563283d10040f8294c3d50ca0f420103e1b100f6c3343d00040f743283cf8040f3c0103ce8040f8a6283ce0040f360103e330e0f889323e1a4b0f8062a28f98a47706203cd0040f320103e018a0f90f443e3a4d4f849343e0a4b0f7e64228f190476e6203dc8ca8f663280df80a8f3001028fa4d0a3a6283cb8040f7ac4028f2530a386283d90cd0f2c0103dd18d0f746340df00a037801c3dda500f7264c0de80d03760283da1900f620283db30e0f6a6313da1880a343351db0c50f6001e28d1900a3231c3d88cc0f603403dba4b0f666403d90d04a3031d1da8c50f5e02a3d630e0f526201da0c50f4e01e3d498a0f4e9343d6a4d4f569343d524b0f506201d98c5037402a3d30078f3e6343cf18d0f46c383cd18a0f2e32928b8c747643143c98074f220083cc9900f369343ce8c70f3c92c3ce1898f3662028b0c747623143c80020f40c383cf98a4f346283cc9880a2a3351d80c5037c01e3ca8074f1e00828b18a0a2831c3cba4d0a2a6402898c70f2a6403c9a4d0f2031c3c80c70f226283c78cd0f489353d124d0f4292c3cc1900f2c3412890c7475e3140de80a8f280293c90074f1c0083e63104f94c403e4b0e0f7c94c3de1934a226291d71880f703363d70cd0f4a3280dc80d8f1a01043d3d150ecf4443ab0e10da94343324dd0b4936426a4d503693440aa4b0fae64238918d8f9a3433c60cfcdac3372fb8caca2031d1d68c5445c3140dc00a8eeac413b23100e94c3835d8d04bea3371d40c544503140db80d8e90c382800d04be83371d10c544403140db00d8e8694c3a09900d663343a02530d646403c38ca0f0c0103c44940e7e6403c28d24e1e3413588cd4bde32910f0c50e449403c10ca0f020103c1c940e406343c00d249fc3413640cd4bdc32910e8c50e3e93438f24d09fa3413638cd443831438d98a0e3462838c98a0d8a32838c24d0d886343bd8ca0ef40103bf3d14efaf4438b98a0ef83433bc8cfc9f63353618ca473e31510d0c50e7c94227d0d04bda33510c0c50bd633510a8c50bd03282f398d0ee63283b90040eeef453bb3d10eeac3839e18d8ee83433b88cfce1c33727c0cd4bcc3291ce0c544243143b70cd0eccc3839da4d8ec63413b00cf4ede31d3b68c6441c3143b50c60ed46283b48d00ecac3839d24d8e1a3373b58c7ced031b1cc8c5441a3141058c50eccc393b2b0e0ec43373af8ccc72e3151050c50bd893c3b1b0e0ec492c39a18a8ebc3323ae8cc472c3143ad8cd0ea40103ad0ca0ea20103ac0ca0ea00103aa0040eb6c383ad24b0e6662a3ac9880eb03351ca8c50eae01e3aa00a0ea4c383a8a4b0e6462a3a80cd4e1632a1ca0c50e9e01d3a70020ec0f443afb0e0e629363af1908eba64138518d87266203ae0ca4eac3283aa8c50ea60123a68040ed8c393b3b0e0ec892c39818a8ec23373a60ccce1232b1c90c544123143578d0440c3141020c50e9293027b0d044063143a53d10e90c383971908e2a6363840d0c9ea3413610cdcd5a3351c88c5440431439ba4d0e8494139ea4d4e6a934397a4b0d583351008c5035a02a39c98a0d5232835418d0e820103a1bd10e84c383a00cf4d4e3292f18c743fe31439f3d10e7ac3839c98d8bc231d0ff0c50e6cc380fe8c50e6cc380fe0c50e663343990040e76c3939d30e0e7293739c24cce6e92d39aa4b0e683373988ccce5a32b3958c9c71c3150fd0c50e5ef443530ca43f231439698a0e543403940040e5462839418a0d4a328395a4d0d486343948ca0e4e0103a33d14e8af443a2190ce7e63539e18a4e606283971880e583433930cfcd463292f00c7c71a3150fc0c5035201e390a4d4e3893438b24b09e83413608cd43ee3140d400a8e44f44390b0e09e43292ef8c743ec31438eb0e09e23290fa8c50e3ac382780ca43e831438d0cd0e3201038fb0e4e3cc3838e24b0e3633738c0ccce2832b2770c747183150f98c50e2cf442768cd4d7c3290f90c50e286283923d10e4664339018a4e2e62838a9880e263432760cd4d7a3292ef0c7c7163150f88c5034a01e3863100e229403858040e1af4438630e0e1433e1c50c50e21250387a504e1c935384a4d0e1092c2ee8ca87123140d200a8f14f443c4b0e0f089433bfa4dcef09363b824d4e969343a3a4b0e4a64238918d8e0e3432758d04d783373510cd4bb832b1c40c543e03140d180a8da834c35d0d0070ec4c3699960d7264c38280d0e040343812530d6e34c200bd10deac423802504dc86423650d08d6a34033680f4938011150802080125037a3d38ddcf4d3743d10694c4e381b134dc694e3649938d6864c3360d24bb234224d8c745403140d10108e0203637f80d0dfa3282004940dcef4437e3128da464e2801930bb034237e0cc493231d1c18c503420423689930d6064037118d0dc294037c8040dc094027f1930d9064037c0d50dbec4027e9930d8e64036ea500d8c64037a80d0db86283628ca0db693436218d0de601037b4940de8f4436d24d0da064227d9900d866343790d2893031d1c08c509f464c37818a0dda0103758ca0ddf2503773d10d9e64227c1900dd834a3750d2492c31d1bf8c50d5c64c27b1930dd1250373bd10db294236719389ea64c3611908d5a6403358cf492a31d1bf0c50dbcc4027a1930d826403600cd0dbac4035f9900dc802837100409e46343708d209e263427818d0db801036fbd10dbcc3836ea4b0db063636698a89dc62836d8cf892831d1be8c509da64035f18d0db0628372c940dc6f4437024d4db493436ca4b0dae64e36619089d864035e98d0ba632a2498c746f83140cd00a892294036a00a093494836698a0d9a62836ac940da6f4436930e0da294136824d8d9e93536724b0d986363350cc4ba432a1bd8c5032e02a3600cd0d8cc4035f9900d940283628040d8ef4436324b0d8833e1bd0c50d7c6343600070d82f4435fa4b0d7c6202e88c786f23140cb0078d92f4436424d4d8693436124b0d7a6342e80ca86f03140ca80a8d70f44357b0e0b9e3361bb8c5032803635d00a0d6c03435b30e0d563361110020d70f4435730e0d546422e70cd84423140c980d8d6e02a35a80a0d523343541900d660103539900d64348357bd10d5cc3835319086ea3143558070d520103540cf0d4a0103563d10d5492c35398d4d4c6203520cf8b9431e1ba0c5031e01e35dbd10d72c3935a30e0d6294335824dcd5a92c3519908bb632b2e48ca870c3151b98c5031c02a3824944dfd25037dbd10df4c4f37bb10cde2c42374b104dccc3836b2508d9664e2759930d786423511900cd233d2ed0cdcb903362478c7470a3151b90c5031a03633f1930b843340c60100cfa34c34f00a0cf834c34f00a0d20c41346b0e03189363400d08cf63402e080d891c0111b28020d1ef4d3463d10d40c4233f9938cf464c2e00d08d3e3362468c746c83140c58108d3a03634e00d0b7e3400c50130d2e0342460c70d2a0343453d1031204234b00a8b7c034344bd10314c4234ba508b7a04234b00a8d2a029245804453600834980ac9140111b800245320083443d10d34c432e38d0cb7834234c8cdcd303362448c746de31514c0c5031004234a00d8d2403434800d0d1ef4433c1908cec6402440c746b631433a0d00ce664c34680d0d16c3c3450cd890e31d1368c50d120363463d14d10f44339190890c31d1b60c546b231434300a0d0601c3418070ceec4133ab0e0b643363420ca86ac3140bf80d8d0402a34000a0b623280bf00d0ce892c0bf18a8b6002a1aa8020ce6c3833f24d8b5e33633e8ca86a83140be80d8cf802a33d80a0ceec381a78c50ce802833abd10ce6c381a70c50d0af45340bd10cfec3933d30e0cf294333c24dccec93533924b0b8832b2d68ca86d63151a68c502ec02a34dbd14d22f44347310cd0ec383389908b863372d60cd88fe31d1b50c546983140ba80d8cd664d23f18a468662032b0cd0c8432831e0040c8201c3370d00c803283368100c7e3283364940cd6f443352538b5664223d98a46966203330d08c7c3280b90108cd06400b680d02d4034333bd10ccc34d2d50cd48f431d1a08c50cca0420b701002d20343319900cb203433098d88f231d1a00c50cbe33432f0ca0cba01032d8cd0cb4c3832ca4b01a402923a804467e00833130e4cc0c382d50cdccb833323a0c7469231519f0c50cb003632a24b0ca462a2398c7467a31432600a8ca06280b30100ca892c2390c746783140b280a8c9201c32400702c80343230070ca4c38328a4b0ca06363278ca46763140b180d8c9c02a3228070c9231c3238c70c9292c32418802c832a3238c50c8c01d19d0020c98c380b324d8c9692c3250ca8c8a31c238004467200832b30e0caa937329a4b0c9a62a2d48cdc8de31d1a40c546703140b100d8c8802a31f8d0466e31432080d0c80f4431fb0e0b503361a38c502c003632130e0c7c3412d38cdc68c31519b0c502be0362370c7466a31431e30e0b4c3372360c7468a31519a0c502dc036337bd10cd264d2d2990c8d66291a218846666203320d08cae3403218cd0c7a3280af0108c7601030dbd3029e0281990d30c7031c0a700d0c34f5831cb120c189582fa1960bb035831b8cc08a631c0a681008d431c0a601002960343198c702940403134940c6ac4931a0cd4c643322348c748a231c1948c50292040317bd20be264c2280c7029003431698d028e04030cb13089e31c0a300d028a034316bd30c30c4c2eb8d3028803406924d089c010317c960c2ef582d53100c5c93431618d0bac3582268c7028604031580d0b7634c2260c702840282dd0d302820281983130c5294c3141930b723582258c70280034310993089431c09f8100b6e3402248c70c466342db0d3089031c09f00a0b6a34009e8070c466342da0d30278028310bd10c2c9423049908c406362ea8d08b8c3413134940c2ac4e312b108c1094e3122508be064e3111908c3e6402ea0d38b8a34d2d98d308d031d2238c70276034302b130bda64c30e98a088c31c30db0f088a31c2218c70c3293430c18d088431c30118d0c029402f49900c2c6342208c70bd033430018d0bfe9402f39900c283283098c70c223343080040c3925030d3d10b54c4930bb0f4c2ac383032508bfc9402f71908bcc6403090d28c1e3492320c7487631c1938c50c08c4c21d0c7026003421c8c7025e034301b13087031c09700d08c631d1930c50c04634300a500c1263421b8c7025a0282fd990086c31c2ef98d086a31c21a0c7086631c2190c70c046282188c70c0031c302bd10c08c38301a4c4c0292c2fc98d8bfe33e2310c7485e31c1928c50bf89402fd24d02520282fe18c0bf46302fea520bf66402fc98d025001c306c940c18f44305b124c14c4830430e0c0e94e3032508bfc9402fc1938bbc6422e98d088c231d2170c7064831409380a0bd8c402f5b130bec93c2e78d3024c0342158d3024a0342f93d30bd4c4c2e68d3024803409180d0be4c3c09100a0bd29402150d30b9834009080a0bc66402ef98d0bd89302f40c70bdaf442f5b0e0bd49312f4a4b0bc26362f38cf86463142f22500bc49342e58cd023c0282f218c0bc46302f2a520bc66402f098d0b9433408e8070bbe6342148d00ba233408e007023601c2fac940be8f442f9b124be2c412f830e0bde94e2f72508bcc9402f01938bbc6422ee8d388c034d2140d30ba03422ed8d04b923401910c5023402808c80a08c06582ed9930b5634822f0c702300342e70d3022e0342158d3022c03408a80a0bae32808a00d085434c2e60d00baa33408980a08523402e88cd021c01c08600702160102e88cd021401c08480a021002808380a020c01c0818070b9663c0810040b9ef442e730e0b9a93d2e624b0b943420808070bb32502ec3d10bacc3d2ea30e0ba66422e90d3885034c2e80d08b9234008000a08b831c07f8100b8c64022d8c701fc03407c80a0b8f2502e2bd10b8864e22e8c748b231c1970c501f00342d88d001ee03407b98a0b600402e124d0b5e34c07b00d0b8202807a8100b7c02807aa4d0b7c6342dc3d10b7e93507a00d0b7a02a07980701e401c197a500b766402dd0d001e202807800d0b6a32807780701dc0102da8ca01da01c2dc3d10b6e9362db18d8b5c3422da0cd81d802807000a01be02806f8c70b6262806f00a0b6001c06e8070b64f442d7b0e0b5c92c06a8070b80f452de3d10b72c392d9b0e0b5a34206a00a0b5031c06980d088831c06900d08b031c06880d01a00282d40d3019e03422b8c701a40342d599608ac6282d50d00b523342d38ca019c0402d30040c6d251318c940c60f4f3153d2cc4ef4530f3d10c1cc4e2fba538bb864e2ed0d3cb9034e2e18d34b5834c2d28d2c8aa31d20d0c7065a3151908c5019a034280a530acec38280990499462024d0d048a833617d0c5019803618e8d30b30f4d2c03d30accf442ad2530a1c64d2801930b466312d118c097662024c8d348a63422d08cc45f2314065810897262017b0c50ac8f4425e18808a434217a8c501940422b1bd109706202350d085fe3140648108ac4f442cfb0f49b66432cf18ccb3a632269188496e6202348d0c8a23422ce0cd4b3633318d0c545e83140640108aa2c4c27d193088c3402c9192088a3402200ca0a9e9402cb98a087e33421f0cd087a0342ca98d08783402ca0070b2062827318d0b1601c2c830e0b1e6202330ca45da3142c70078b163282c93d10aae94227298d4b226292c698a0b1862024b8d048ca3351760c50b1401e2c40cd0b0e0102ccc940b30f442ab2508a9c9402cb1928b266492c499209fc64228619049f064026c98d49686202c30d2492c3412320cd48763341758c50a9a9342a63100af66482c218a0a96c402b2bd10aaac422a531009fa6422c118a89646201750c50acaf442bd18f89606201748c50a889342a1a4d0a84c402bf18d0afa01c2a0b100af06342bb98a0ae401c2bc30e0aee92c2bb1880ade3351740c50aea01e29f98a0a7c9342b90ca0af6f442bd30e0aa693629ea4d0af26292ba18a0ae66202b70d045ce3142b88078a789342b798a0a769342b718f0a7493429cb100ad83342b58040b06f452c0bd10b00c382a924d8a709342bf990caf863f2b818f8a1a63727d98d89a06212579880ada3432b50cfc93033718c0c545cc31429b3100ad0c3c29aa5309ec64c2b398c0acac3d2b218c895a6202b18cd45c83142b33d14ac4f4429a2508a1664327a99089d463f267988495862024a8d0c90c34123f0cfc62c3151718c50a929342b018d0a90c402989930abe6242a33100aba6402aa3108aa0c412a2b100a6ec3827a1908ab862625518808743361710c5018403629ab0e0a5e64225418808723361708c501820362ac992086c3282ab99209e463421a8ca09e263427818d0aaaf442aa30e0aa663e29718d8a1462927718a094c62024a0ca45be31421a0cd08663342180ca0aa2f442a830e0a9e63e26b98a494a6202310ca485e32816e8c50a8263c2a698a0a8ec3829698d8a9662a25198805b831429618d0a926242a3b0e0a806322a3189894262016d8c50a8601c2a0b0e0a8092c29f9880a7833516d0c50a7c01e29e18c0a740102a630e4a94c382a424b4a8a92c2a218dca8463329e98c8a6662b29598a8a52627267188494062029d8cdca723332910caca4032718a8c545b231429b24c0a6ef4429ab0e09da63624f98805b03142941890a6693429398f0a5893429818f0a5ac382961880a3e31916b8c50a62c38297a4b0a5c62a29598a0a3c33116b0c50a509342928070a50934292a4d0a52c40293a530a4c6342920070a3a32429124d0a3833c28fa4d0a3a63428b8040a2c01028fa4d0a3432828a8040a2801028ea4d0a323282898040a3663028d1900a3234028b18a0a2832828b18a0a2862828ba4d0a2a6402898d00a40c4028f2530a3864c28c0cd0a240102af3d14ab6f442ad30e0ab09432ab24dcaa49362a724d4a7093429a24b0a646432951908a4663f28498dc9d863626b18ac99a62124f1880a423432888cfc9263372308cac85c32a18a0c545aa31405f00a8a0263028524d0a14934287c940a1cf44286b108a18c41285b0e0a1294227498f49aa636265988085a33616a0c5017a0362662500a0e02828200a0a0864025d3d109f8c4227cb1049eec382652508a0a94127999088583361148c5017803628180a8974f4427b30e0a0293e2158cd85a231405d80d89e4634278a4d09de63427ebd109f8c3827718a059e31427d3d109f2c381668c509eef4427b30e09da6361660c509e0934277a4d09e2c3827824b09de6201658c509e8f44279b0e09e462927718a09da6202148c7859431405b8078a0cf452813d10a00c3827fa50c9fc93727da4d89f093527aa4b09d86362300cac85032a1898c5459231405b00a89c463426f007084e33405a810016803427318a09cec3827298c89926201640c509c803627130e09c292c264188084c3361638c5016603627000a89bcc38263988016a33621280d858c0082753d109d294d26324b09d064227199009be6342490d348483421628c5016404226e80709ae94026c31209ae94026dc9409b4f4426cb1389ac94e26a993898a6202428d34588314266190084633426724d099c934266313099464c26498d099062826380709a6f4d2693d109a2c4d268310899ec38266a50899664226318f898a6362420d0484433605800d8982c3c25e30e096293625724b09526362488cd484232a05780a8982f4c26024d097e63425f0cd0978f4c2583100752948254190095ac3825d24f49729312100cd897032905700d883e32825abd2094a63420f0ca0948628251a4d094e628259b0f4964c38258a50496092c25318a8940628257310495ac3824f98d890233525118a094293425398a094e64020e8c70948931251a4b09446352509880956c4125530e095294125424b094c62a25298a494062824f988083831e0560078986c43261310497ac3f25db0e496ec3825b250c968937257a4d895892c24f18d89203372400cd48f833322f8cac83632a05580a893803424d18c092893424b9920928934248b13093725024cbd10930c4224b310492ac38249a50892463d24818808f633d22f0cd862431405500d891c0342418c505f0008243bd1090462022e0d0891833617b8c5015204224580d8914034243bd109026201878c5090602824130e090292c22d0ca814c02a246bd14912f44244310c90cc3824298dc90862124018808ba33722c8cd86223151870c5014a0362398cd08dc01023e8d308ec3342388ca08da0102220cd014804005180d08f062804380a08f2c3823b98c88ec6202220cd861a31423a80d88e6c3823924b08e262022c0cd861831405100d88e002a23730e08da62022b8cd861631405200d88fcf4423e24b08f664d22b190861462023d0d088e83402378cd0142042236004013c0342350cd013a04022d8d3013803423398908cc62823125008ca648231b1208c494004d00a013202822d0d0013002804b80a012c03404a80d012802804880708b8f4422db0e08b431404800a011e02804380a088833422c0ca011c03422b80408d32502343d108c8c4e230a5388c064e22f98808bc34e22e8d348b234c22b0d2860e31404680d0118028222b13087264c2158d308a832404580d01140342253d108a43262100c5011203404400a088694004300a010e628221313088893422798a010a03422700a010801c184250089864004180a01040340408070894f44220a50889293621b99088906362150d0810002821a250010e02822198a086263421818d088031c21f0ca087a0102233d1088ac3822224f4884931220a4b086a63621798d087e33e21e0cf483c314219a5000f202803c00a086494003b80a086263403b0070868c38219a4b0864625218988086033220e8c50874f4421cb0e087093d21ba4b086c64221a98d885e6342148cd883831403980700e402803880a00e002803780700d60102163d10856c3821524b085233603500700d203403400a00d20282138cd084c32803380d084a010211a5300cc02803280700c802820e8ca083a3280310040842c4121030e083e64220f18d883833603080708a6f45228bd108a0c43226b0fc896c39223b0e0876942217190885a3432140d0884833f2110c5483631403000a0b40f452cd3d10b0ac432b4b108ac2c382882508a1064327599089b863f26a18dc98862124e988091e34323f8d048d633f22a8cdc8343361830c5458631402f80d882cf481c20d0060a31c2023d107e0c4d1f2b1087bac381e9a50874e6421c38d046583361900c740bc0361820c7074c6341b48cd060631c1b40cd060431c1808d006ce3341808d0074a33420b496082ac4020a250074864c20999006cc34c2090d0060031c207a4d081a6341b48cd05fc31c17e8c7081e9341b40cd05f831c1698ca081a9341690d006ce33418f8c70546c381faa5047b892c2050cd80ba02a1fd3d107e8c4d20831087b6c3820725088186421b30d088163412048d0065633618f0c745f631c02e00d87f6f441ed30e080e6421990cd863a31d02d80d87b2c382030d0466233718e0c740b40361fdb12074664c20249607c8f4c201b1507a494c1d1193070634c1600cc05f231c1febd208020341ec3d1065434218d8c740b20421ff80d87faf4817b0c707f6c4817f8c707f231c1f93d347aef441b7b128800c491ff31207f8c3d1948d087f433515a0cd07f033218d0c745e831c02c01086e2f541fa3d206c43401940cd05e431c1fa8d005e231c1f9b1205e031c1f83d347e8f4a1f93d107dcc421e8a5087426421c10d086da3411af0d0066033518c8c745de31c1cf19006ba3401e724d073a6341c00cd05dc31c1f68ca07d831c1f580407e12581f7c9507dcc581e6a5007386401f50d206fe3401938cd05d631c1e624d07366341e5a4d07346341e531007326401750c707a09341d018d05d231c1e398a072c3281ca8ca078c6281e298a07283281e224d07266341f10ca07c231c1f000407d0f4d1f3bd247ccf441f2b1347c8c381e7a4d87869341cf98d87246341f18d087be33e1c08cd863031d1730c707b83401728c707b434118b8c747b0c481398cd05c831c1eebd347b6f4a1ecbd207aef441e125087226421bf0d086d83411ac8d0068633e18b0c745c631c1e4a4d07806401e431005c431c1e824d05c231c1e724d05c031c1e825307186281be8ca05be31c16f0c7079c94c1928ca05ba31c16e0c7077c62816d8c7078c31c1e28040798c411e5b0f4794c381e4a50479092c1de98a878e3361e20cc877632a1dc8c9862a31d16c8c705b031c1df98a077c6281dfa4f077c64016b8ca07703181e0bd20780c4c1de98a05ac3401db8cc05ae3281dd98a05ac3401dc18a076831c1d900407620101dc18a076c31c1d8004076c3341da18a076231c1d88c707646281d80cd07729341db990076a3281d98c7075e0101eabd347a8f441e9b1347a4c381e8a53479e9361e6a4d47869341e124b07786421c598d87743421d70cf86f83361920ca862831d16a8c700a402a1cc24d07206401ac0ca07566401808d006ae3341cbb1007529481bb8d007409341698ca074c9341690d0074a3341d1a5205a23401cea4d05a03401bb0cd074094c1c618a059e3341bd0ca059c3281cf3d2073a94c1668cd06463281c798a072a31c1ca0040736c411cd30f4732c381cc250472e92c1c718a872c3361c98cc871432a1660d006ea3341c798a071e6401c8313071c6281ba0ca059631c1c618a05943341bc8ca07146281d63d34754f4a1d43d1074ec4d1d23128744c381d0a53473e9361ce24d47249341c8a4b071a6421c598d87123421898d045923401bc0cd870c3351b98cd064432a02880a870ef58189993070c6401a58cf062431c1688d007009341680d006ec3341be98a059e3341bd0ca059c3281aebd2070094c1668cd05983401ba8cd059631c1be98a05943341bc8ca06f46281bc8ca06aec3e1bbb0e044292c1bb19046ea6201ba0cd80a001e1503d10708c4e1b33128706c381c125347029361bfa4d46fc92c1be18d86f63421648d006f03361b98cd009e02a1798c705f001017b8c706e00341b73d2065e3341880c7061e31c1b8bd286def441b6b1346d8c381b5990865c3361888c7461c31c02700d85a63281b4a4d06d06341690d006ce3341aa80d06a83401b280a06c6c481b018d06c2c3e1afb0f4520c381ae24d86a23361a80ca06baf481ae253069e3341ad30f84dac381a70cd86b03341aa80706a63341a930f06a06281a819006aec3e1ab30e05a493e1aa24b06a26411a798a469c62002480786ccc3f14a30f86c8c3914c30e06c49431af25046b69371aca4b069a33602400a868e31c1868c7061831c1a38d0061631c1a599306146281a50d606923401a40cd068c3281a2804067a32819b8c7066a01002380d008c0281a024b067e02a19d004067401019ea4b067862019d8c7808a02a19c807866e92c02200a866a92c02380a8686c381a10d3868233619f0cd067032819b0c7008603619a00400820281990d3061231c02000d065e3401840c7065e94c01f80a0663254198316065c34c1838c7007c03401e80a007802801d80d065494801d00d064a6341918cd064c93c19298d006e01c19198d006c01c1963d34656f4a194bd1065094e193a5086486421910d0806a02818f8d0062ec3818e8d0461233601a00d8636c4817f8cd06203401840cd062a93418bbd2061e34018aa4d05e6c3e17bb0e0620941187a4b006602a1868cd06183281858040064028184bd2061094c01880a0640f4d18f3d28638f4818d3d10632c4d18c310862cc3818a25086266421890d086223411870d0061433e1838cd806003618230f05a63281823d3060693418118d05a43401808cd05fa6281698ca05fa62817fb0e05e294117f24d85ca92c17e18d85a433601780a85d2c4017099005a234017d0c905f002817831045c8c3817ba4f85ec93117a8c9805c036179b1205e2c3c178b0f85e0c3817724d85c06361680cd85bc6281670ca05da31c17725305ba6341760cf059a33416e24d05b46281740c705d4c38174a4b05be62a16c98a05ce3321678ca85cac3e17230e05b06361660cd85b693416f18a059631c16f19005b892c16d98805b432616b8c785ae31c17130e05c292c17019045be62a16e98a45b262816c18805ac3361650ca805801e16998a059c6281658c7059c6401658c70452c3816924f85a292c168190459e62a16698a45986201650ca805601e1640cd058e328163004060ac4318030fc5f6c3e17cb0e45e8c38179250c5de941175a4dc5cc936171a4b05aa63616a0cdc5923361628ccc58832b01500a8830f4f20bbd34822f4b2043d2880af482013d147eef441fb313c7e2c4d1f4b10c7bcc421eb30e075a9421c4190870a3431b90d086d43411a60d0068833f1998cf865a3371908cd860c31d1618c7005203614e0d0058231c160494057cc3e15eb0f0544c38146a53452694113da4d84f092c13118d844e33601400a84ee92c01380a844c3341128cd0576c381120ca0572c3814498a44ec62015c0cd804c01e14418a44ea620012807857cf4e15ebd3050e94115e24d457493413a24b056e6341118d0056c33401200a84e6c38151a4f804603615798d055033415724d054e33415930e05586281530ca055a93415724b055a6201558c7855631c15830e055e62915618a04e46201550cd804401e153a4b055062915318a04e26200108078568c38149250c566937158a4d84e092c15498d854a33601000a854694811100d044234015080a0544f4e14331044f4c4013730e054094a130990044034000f80d852ec3c14f00a053462014831044dac3814e24b003c03614d80a853202814bb0f851ec43135b0e053a93f14c24f852c93100e80d852294814824f051ac4d1493128528c48149b104524c3e147b0e050893613018d843e336142a53043233412ca5004303401458c705126341440cd0428328142b0f04ae6281098ca051af4e1463d28514f44143b12850cc3814225384bc63612b18d043a3361090cd0502c3c12a98a042232812a18a0420328140bd304a66281078ca04a4628128a4d041c33413f8c704a093413630e04ba936127a4d04383361068cd04fa31e12d98a043632813630e0504c4314030fc4fcc3913e30e04f694313d24b04b462a12318a043432a1048ca04eec3c13bbd304ec6341028d004ea334139b0e04e46361388cd84889341020cd04de9301219900406340136a4f84d893113c310c4e8c3f13830f84dcc39135b0e04846361010cd84d0c3c12718a047c33412698a04ce3341260c704ce9401258c704d0f4c12518a04cc334124a4d047a34012e24d84b0935123a4d048a92c0fb8cd802602a12d98a048692c11e0cd802402a12b98a04763340fb0ca03ea3280fa0ca04bac3812e24b04b664211d0ca83e631c12cb0e04b092c12b990847232a12a24c04a8c401290c7049092c11c0ca84a031e12698c046631c1260c70498334126a50049631c1190ca049092c12aa4dc4a6933128a4b449e92c12718dc494633124988448e6201188c78488624122b0e048692c1180cd83e432a11fa50046e31c11a98a046831c11fa4c046631c11918a046833411a0c9047092c11b98c846c62611a98804663361190c50482c3e12030e047c94211ea4b047862011d8ca447431e11c8c7446231c1180c5001c012134b10c4cac3f13230e44c6c38131250c4c292c130190c4be63712f18ac4b462a12b18a448c628121188045e3360f88ca801a01e10618a040033411624b042e31d1040c5001801210b18a440e6201158cd001601e10aa4d441493410324b045263e00500a8436628112a4b044c62911218a040a620004807844401c101a4b044263e00400a84266280ff8cd03ec3280fa98a0438c3810d99083e631c10a190042e32810a24c0432c3e10c30e042c93e10aa4b04266420ff0ca8420930108310041692c0fe98a83f631c105a4b0422937107a4cc41c92d106a4b041863710518803f431e1040cd0408624103b0f840cc38102a4f840692c0fc8cd83e432a0fe18a03f631c0fea4b03f86200fd8cd8402c3810025083fe3290ff0c743f431c0fc8c5000a0120fa18a03ea92c0fa18803eec380fb0c743e631c0f90c50008012116b10c454c3e11430e044e943111a4f844092c10f990c43c63710e98ac43462a10918a441262810118803f03360f88ca800601e15fb10c56ac3f15230f853ec3914ab0e051c943141a4dc4f293613524b045c6360f80cd800402a0a780a029c33402d81303dc0340f680703c6f4d0ef3d103a864c0db0d3034204d0a680d43d8025065804403e0080eebd1029803506480440460080a580d02943400f481003d001c0ee3d102ba0430a480d43d40290f3809c19001102c002403a0080e8253036634c0f28c7027402809c80a02703340f100a03c201c0f249403c6f440e8990839c6400da0d083623400f0012433e0410ac80d426e02906280440340080e6193035e34c0ed8d003b43400ec8d0026c0350ee80a418801100c002039434009a00a43b401d00b00203b6c390ecb0e03923360ce00dc3020350ba00cc26401d02a002402a0080ef3d143b8f440e4190835c3420ec0cd03360430c001042e603f09880a418601102980240280080e30d3039ec410e6b0e035034209800a41840110098020398c380e28d0825e02906080440240080e20d003863400e9812034e3340e83d1039ec380e10cd82ae029096007418001100880203963340e50cd0396c380e524b0256011008002039af440e630e03823420d30cd8392328095007417e011007802038803c0e3bd1038cc380e2a4b03866350e118a43826200df80c4250011007002037c0280de007037c3400de0d0037e64c0de80d03760280dd00703acf450eabd103a8c380e9250c3a29370e724d439092c0e00d0834a3360dc80fc3340370ab00ac24e01d05f00440a40090068020364c410d830e032804109300a40140080d7b0e017604109280a40100080d60d0034e3340d9bd10364c380d58cd81720350aa80a424001d0038020360f440d7b0e03543420d30cd81700410c800d423e01d003002035af440d618d43566290d5188031e02908e804400a0080d43d1034e6290d3188016e0350cb00a4238011002002023601c0dbbd1036cc380daa50c3689370d8a4d435c92c0d48d0834a3360d2010c16c0410ca80dc31c0350aa00ac23401d02880240060080c98d3022e03405d8d3022c0340cc0d3032434008900d017234008880a03223400cf0cd022001c0ceb12017034c0c80d0033833408780a016e3400cb0cd021c01c08680a03329480cc24f021801c085804032c334085007021202808400a020a0280c8a4c020801c0810040328f440c9b0e03249320c824b031e3420a980a823201d08080700a00080d14940342f440d0312833ec410cdb0e03346420cb8d3816c34c0ca8d0831c3400b900f42a403608c00a4200028055004409e0080bf0d001ee0280c3bd203189400be8d301ec03407a80d030af440c525041fe03507a00d031202a054804403c008075810030ef440bc8d081fa03507480d0150011026802030434007400d01ce01c0bc0d0030833407300a01c80280c130e01f801d07100700980080c2bd10306c3e0bb8d0830233407d80a41c2028053804409600807000a01be01c0bdb0f02fc63406f00a01b802806d80d02f6c3807d00a41b202802500201b002806b80702f093006b00702fef440beb0e02f893e0bd24f02f29320bba4b01f201d06a80700920080c5bd14310f440c330f8300c380bb0d082a203707c00a41a8028052804409c00902400202d80280b400702e86400b580d02ce0280b080701a63340b500d02c001c0b80cd02dec3806900a414801102380202d83340b6b0e02d692c0b5010414601102300202d03340b20c702c83340b3b0e02cc6350b298802c631e06880a414401102280201a00280b0b0e02c004106780a40880080b9bd102e434d0670cd414231d0218c502e20420b701002d20340b100a02be01c0ae25002b63400ab99002aa3400ac31202ae9400aaa5002a60400a981001400100aec9402b4f440acb1382ac64e0aa0d382a404e0a8813413e01102100200820400a7804025e64c0928d3022c04c0a7009011601004f004029601009fbd1026cc380a600a429402604e804411201001d002028ec3c0910d001100100a28ca010c0100a2b10022a0400a3bd301a49340a318a028832808a013010a010079810010801007901002846400a08d001e204c041804010401009e8ca01de04004080401dc03409e8ca01da04009fbd1026a92c096990827c6360908d0827833608981081fc0410760100138011040004027401c09c80402586400900d0027004808881000fa01009a0d000f80100998cd01ca04003d80401c603409a30e02666200958cd822003607e00d41c403401c802026cf4409aa4b025464208f8d0826433408781081f6041070810013601103d004007000803c80400f001003b80400ec01003a804025632803a004025263c0983d1025ec3809724f425a92c09618d42546200940d0823833608700d8134011039804006e00808481000e0040091b10020e040091a4c00de04008300d00da034036010020803408180a023c63c08100a00d603408580a024cf44092b0e024893d09124d424292c09018d423e62008e8d0823833608d8108132041035010021403608c80d420203401b002013234c08c8d001a603c04b8040210040038010022a01c037810020c03408280d00da034036010020803408800a00d603408580a021a33c08580a0206330084b0e021092c08398c420c6200828c9820831408100d822ef4408b30e0228931089a4b022463e08898d421e6200870cd8218042035010021403608080d012a01004a004012601007e0cd012401007d18f01fef4407f30e01fa93e07da4b01f234204b004412001001f80201be034075a4f01ee62806f01001e0c3807424b01ea6290798cd01e403407700701dc01c07830e01d463207298801de32a06e80d81da02a075b0e01d492c06c00d81c803406b80d01ce02807180a01c892c0718c501d0c3807324c81ca62006b00d81c402806d98c01be31c06d0cc01b692c06d18801ae62407030e01bc92c06e98801b833206c8cc01b032606b0c501ecc3907a30e01e292d07624b01d263207098801aa036068004010e01004780401a00400698d3011c31c06900d01a2028067807029af450a4bd10290c430a1b0fc280c3909db0e026e943098a4b024e64208d0d0823004308001081f004106a010019c03f04680440c001001f002406a00804600a018264c05d8d3019832404580d011403404f00d0188f440650c9815c31404e80d411203406480a405c00803f807018e31c03f00a01806400630d2017234003e80a00f80340623d1017e64205c0d0815a314053810413602903d00a005a00803c80a00f002803a80700e801c0613d10182c3806024d417e92c05b8cd815831404d00740e601c01600200e402803880a00e002803700a00da01c03600700d601005e3d10176c3805d24f817293505c24b016e33604c80740d401c01580200d202803400a016a34005a0cd016632803380d00cc02803280700c802803180700c4010057b10415cc38056a4b015833605300d413001d030807012e02804a80d012603404900a012201c054bd10150c3e053b0e014c31405000d812c02904800a006600804380a011e0280470cd014804005180d0144028050013013c02804a010012404004880d012ac3804a24b0126632049188012200804380a011e01c04ebd10138c3804da4b013464204c8d0813031404b810812c041048010011c03e01880200f0340038010011801804130e00f892c04500680c800804398a010c31c0420cd0104c3803d98800ec3360408ca80de03603f80400ea33403f00f00da03403e30e00f662003a0cd80d803603180200f2c3803c24b00ee63103b18800ea32903a0c500d602a03100200e2c3803824b00de6200370cc80da3290360c500d602a03480a00d001c032a4d40c892c0318c500c402a045b0e4112c3804424dc10a933041a4b410092c03e98dc0f46200398cd80e403703500d80ce03303300240c2008065bd14190f44062b10c186c3805f190817a34305b0d0816433f0588cdc1603150558c50154043052810414203f04f80dc11a02903000a0060009015002007a02802e8100078028017804008202802b30e00b604102000a406801101d80d00b294801d00d004602801700400aa33402ab0f009803401c80700acf4802a0cd009604001c00a005a01001b807005801001581000a003401b007005604002800d007e028019804009802802518c0038c3e00f30e009a932025a4b009203602380d008c028022807008801002081000640100203d2007e040018804007663c01c80a007ac4101e30f8074c3801c188006e33601b00d806402801930f0068f480198100062028017b0f805cc38016a4b005833601580d80bcf4d02e3d280b4f4802c3d100aec4d029b0e00a46420288d0809e042027010409004002180f808403601f00a406a0280180044054010013b0f004ef4c0130cd001204001280d0046c3800ca4b004433601080d80243400040100030c3800f18f8038c480088cd000e03400b80a002c03400ba4c802c92c00800a8032c3e00c30e001e33600300d802a0280080070026c3800924b0022629007988001c03600200a8018034005b0f8014c38004a4f801092c00398a400c62000280d800802a014310c048c3f01030f803ec3900eb0e003694300d24dc02892c0068cd80060360f5bd143ccf440efb10c3aec380dc19083463420c6810c2ea0410af00fc2a003706680a40be011014802400400847dbd151e6f44463b10d114c4243f30e0f169423831908d423433380d04c7433f2d20cdc83231d1610c543de31400080d800003f 18 5 13 12 1 5
def s16Data : (Nat → Nat × Nat) := fun i => decodeNode 12 25 0x1a147e8ca63f46511fa3318fc7a2800b0f63d066b1e834e8f5194c7a98823d86511ea3338f47a200098a23ca4a319062a8ec3144760d323b46511da3258ec9284643d1232069f1906588e519a4728ca23940211ca34b8c89284648cd6325e891ba92c8dd31546e8c723780551ba3348c919a46d8ca6325e891aa6298d531046a8ca235803d1aa3288c918a46480d23440511a20128c97a246500d63280531940288cc00ec6500223280211923498c862180098aa304c511823298c11a04610ca230864b182f4588b31545c18a22f86571706348b919445d8d322e46511723278b87a244598a22d9e8b16ac3888b314459bd122c587116234388b9284463d12230c9d11864d88c19ac463d1228987114492c8a249e45398aa2886831446308a418e45180aa2886691183348a0194c463d1226587113262989931044c8ca226803d13232888c18a44600d225405112a01288c7a2446b0e223468311a02988d014447807623401111a01088c19fc45b108004c55112c3c8861944438cc6219e8b0fe62a88461ec400cd62006511023338807a243fb0e00046810f832887c192c3dbd15e306990f0328878193c3bbd11e31870f186288749284373d121b98710dc32886f0084378d261b9286f1862886c928433bd1219c6510d00108681a4c33a4dde30c510caf4585b315431bd1216de890c2c3885b1a1c2d8d021706510b801085c19fc2da4d9e30c510b2f4584e31542bbd1213987309cf4485461c4270d0e138c9909e32884f0084278cfe13926af1862a8483144240ca612065109232584861cc0e18aa104c5108a32b84131a4210ca210864f082c3881c7a241e8ca20f864b07a92d81c31441db0e60d8c55072c3883619441b8c9e0d925903862883461c41924b20c866f038f4481d61c40e990a074c8303a33681d194c0eb0e209d25904e62082700f4138ca207462903a02882400940eb0e207925903c33581e00ec0f002207802103a33381c49a3c63d16059e8902c62a81849840bb0e2059258f18f457d818ec09bd11f6066902231981061c3ec3d12039258fb06437d831bbec3d1201987100c92c8060084038cf6018c6afb062b7d87a2400b0fa00587100262a7d87a23feb0e1ff5258ffa6297d861cbf2b0e1f9526efca9337e561c3fa9881fd463afea9327e5496bf2b0e1fc463afe292c7e561c3f6a4c9fb4632fda6207e519bbf2b0f1f98668fcc3287e64983f38041f98666fca6287d87a23f030e1f80c48fc292c7e03103ec18a1f78686fb09347d91943ec98a1f68020fb233f7d83213c63d11f39290faac387ce49b3e73d11f45258fa29347ce3143e79909f38686f18c4178d7a23e5b101e35870f1af447bf49abdfb0e1f0cc50f8a9327c34963e1a4d1efd258f7e6287c03213dfa531e35880f7a64d78d4a03dc98d1ee8c98f7233678d4963d7b0e1ed0c62f686207b43203d78d05ebc660f623407b00153d78cd1e3526af4cc387ac49a3d324b1e98c50f526207a649a3d38079e98650f1a93578e61c3d1a4d1e39258f1cc38799314bcca4b1e6c638f3a62679b3103cd98a1e64c40f3264078e49a3cb8d05e38c80f2a02978e49a3c98075e38c50f1e31c79019a3c78021e38020f1a33f78c4a1000bd11c1d870e0f2507851943c30041e18692f0a9437079283c00ca1e04020f0234978049bb83bd15de5e88ef23437791943bd0041de867eef29367077a2bb8bd11dc5870ee23437711943b90041dc867eee293570718ebb68cd1db8632edac3974c18fbb418a1da4680ed231b76861c3a630e5d95870eca92c74c61c3b124b1d8866ee98f4474d61c3a69909d34c82e9a32974d61c3aba4b1d5cc40eae33575700f3ab8ca1d34628e9a0287540093a6b0e1d39258e9c33574e00eba70021d38020e9a33374c49a383bd11d21260e92c38748496383bd15c99e88e4c6437267a23a030e1d00020e8233d74031ab933d11cf5870e7a62972661cb98b0e1cc526ee62933731496b98b0e1cd9258e6233773119a3990041cc8666e626287267a23979881c98c50e5a34372649a39398a1ca8650e4e6287280083938cfdc98c84e0ef44713321b89bd11c85870e4262971361cb8c30e1c61870e3a92c71819bb8c0cd1c64020e32333718314389bd11c58c40e266287141a1b8998d9c1d280e232507084a0b8424d5c21e88e14c3870a0083858cf9c29268e1092c7081a1b839908004068e0b2516a2626b7fa531c0806cdfe94170001a37fc941a88650dfa3316fc7a2351313da88020df23546f8621b514941bc8068deaf446f20083798d29bc9884d446286f09283753d11ba8020dda34a6ea1943758d25ba9882d452506e77a2373b0e1a8a4a0dae0286e47a236b8041b88690dc29356d77a236db0e1b6d258db60106dc19f36da4d1b5d258dae6286d832736ba509a8a4a0d980286d47a236630e1b31282d989366cc49ab6624b1b30c50d9a6366cc32735100a1b29e88d7a9356bd7a236224b1b10020d8a33e6c449a35ea4b1af5e88d7c01c6c049635f1881af8c68d7a6426a27a235180a1ae9872d46f446b501535ab0e1ad8050d6ac386a30083598d21ac9286d469376a37a235730e1ab9258d46f446a400e355a4b1a90020d5233c6a831ab521881a90020d4a33e6a43213519901a88686002c4269c19b34e00a1a7806cd3803469c7a2b38b10da4866ed243366924a134a80a9a54052d2a036692015b4980d1a49e88ce20346907a2347b10d9c4068d1af4568861e3458cd9a2406cd12f4468861c33880a1a19e8ace432a68200e34180a9a09e88ce402868061cb3924d99ec654cf602a67b01433db0e19c9286ce493767261c33ba4d59c9e88ce602867461c339a4b19c8c84ce23410017a231d8d019b4080cdb25066a7a233525399a8c9ac766406687a23328d35994084cca34263b320331b0e5960c6ccc2c3865819a32e8ca1974020cba33365819a32db0e1965258cb20366581a031db0e191126ec8892c65449632230e1939258c9c63664e194b2700a9938c54c88c386454963228ca9915258c8c62064618a3230075918638c8a02a64419a31db0e18f8068c82f4463f61c31f8d058f8650c76c3863c00831d8cfc005890c6e31c63819831bc945695892c6433563218e3198cc98ca4a0b4af4f5a592c315a4d18ade98c5a63462b01a315bd2d695298c5064c6287a2ad2c94187d884c3e94261f31a311990987de88c4063662032030fbd11694c50c3b25060f61e30dbd1183d268c3063461861eb0798d1859870c1e32861318e3098d2983c668c200106101a4b07b1396964a0bf0f445f8624afc31217e0c68c12c385f84a72fc25097e1e88bfec385ff498aff98a1809258bfe31c60019f2ffa5017e1290bf26305fc3202fc98c17e8c68bf264e5f84a72d2a4f17da4a0bbaf445dd624aeeb0f17c9882bbac385dd4a72eea509775e88bce9305ec61c2f3a4c579d258bce31c5e819f2f3a501775290bc26305e43202f098c1788c68bc264e5dd31a2ef990977469cbba64e5a53262ed8d3d6964a0b92f445c91942ebb0f5724668baac385c93212e48d39724668ba23425c97a22e530e172927ab9492c5ca31e2e58d09728680b9234e5a59282e21901719e88b8864e5c41a6ad2a4d1704050b82f455ad49aade98d16f8054b7af445ad3202dd0d016e9872b5af445b449b2da18d96d0650b6a3365b461c2d6bd116b8c50b6001c5b061c2d724b16b8684b5a34c5a532c2d30d01698668b4c34c5a81942d30041698696b4a337001318ad098c1684662b42f4541a61eacd98cd66cc64b3633559b199acdbd1106a4a0b0cf445863142cb9929618c68b2801c594324ac33d11628c52b14c3858e3102c70079638c50b1462058a1942c58079628c90b0c3345870082c38d256198868346285847a2ab518a9609e88ad4c3856a321ab518d15f4038afa63f56a7a22b8b0e15c4c52ae2c385754962ba98815d403caea6285713102b88ca15c803cae263e56a3142b798f15b8686ad433456b0082b58cfd5a9884834c3c5673182b3bd1558987aac663256319aab1bd115898708346345603122afbd15444c80aba62655c7a2288b0e1444c90ab29435113242aba4dd445e88aa6c3855331f2a9a4d9445e88a9ec3854f31f2a7a4d5444c50a9ac395393152a5b0e14e4c48a9292d53961c2a31899519258a7263753900e2a198cd4e5870a7c92c53e31029f00794f8c64a7263053c19ba9c80414e8666a729345117a229aa4c14d9870a6a92c51149a299990d445870a5663c53049629598a94ad870a5862052c3142959909445880a489345284a629218d1491268a4a01c52431fa88a4d1488686a22c4051249a28fa531449268a3a64c51231828d9901464680a3233451249a28998a1458c80a266285141a0289804144867ea2294241a928284bd11425884a12c4150961c284a4d1429284a1264341a014283bd153b1282a06640504015281bd113b127ca02c384ec4a1a7624dd3b1e889f8c384fc49b2763d113e58709f29354ec7a227b30e13d92589d8f444ed61c27698a53b58709de92c4ef31027798a13b4c409da6364ec32120d3d1137529a9ba6424dd61c27218a1398c649c80364e432026eb0e13812589c002a4e031a26eb0e13780389ba63f41a92826abd1135589c9aac484d74a026ba539354c9c9aa63741a7a6a62bd1131589a98ac424c561c262a4d133928498ac4c4cc321262993131cc6898e6284c700e26398f9314c6c98a62141a621a4f3105279e9897c9344be31a25f0cd12f987e93cf4c4bc61ca4f24f52e12629703294b861c24f250d279e9096a93749e61ea5830e12c128296092c4b049b24f31052b587095a92c49e620a4fb0e127d28293e92c49f32025398a927cc5293e9314a149625098d5284c4094262849f31024f98d9278c4083403449c92824818c1269e88920c4249032424bb1052418709209344944a124818f52418989226204901a1a0d00d1239e8a90033648a01b24500d1229e88900c434807a2243b0e1200c6e900621480014241b0e12052589026204801a0a0d3d111b06988fa92c46c326a360d091b18708ea62847831923a98811d406c8ea34046c61c23824b11c0c408e002a47019a23630e11b4c408da01046c19fa0d0cd11aa4a08acf4445631223398a1198c908cac4e456624231250118929c8ac64e45631022b0d3915869a8acf4445a61c22d0c511686988ac32845700822b8d2915866e8343244547a2a0d8c99149e88836c4341b31422700a113987e83664044c61ca0dbd1112126c89063644861c20dbd110f187087893d43c314221a4c50f125887831c44019f21e0ca10f402087a33d43c4a120dbd110bd87085e93d42f49621799090bcc6c85ec3843049621818950c0c4086033243031a217990906c686836f4442961c214a4b10a466c85234241b19a2128ca109402084a33f41b4a62118c5506d882838c3841c32120e18d907065083a33641c18a20d8cd906863a002f4f2c37a6961c9610498808249404123202090d01049e96586c4240949a207a50902526881a6424091a0a048cd9028680812f4a2c33212038d05019e9058725840362a201bd14b0c068802c493f801b1ffb120fe1e907fac3d3f86241fd8cd4fe06387f23323f87a2161b13cb0c6807eaf4a3f26241f9bd10fc989a5872583ea92a1f53160fa86507d631c3eb0081f58d20fa9886586f4d3df7a49efbd10f7d89a7bec383df1a11ef8ca0f806387c00103e019f1efb108b0de9a7ae3403dc7a51eb8d04f69e907aec483d87a21ebb0e0b0de9a75cf443ae6269d730e0eb929a75c94c3d049b1d72530f3926a75cc413c461e9e230e0f1128278892c3c419b1e20c70f1402078a3323c449a1d724b0eb9e9077ac4c3bd49e1df1900ef8c5077a6423ae3141dd8d08eb926875e6283b83201d78cd0ed865075e6283b418e1d798a0ec06387623343b00081d78cf8eb9284586f4d3893201d5bd28e25290752f443896269c4a4d0e9466874ac4a3894a41d1b0e0e2529a71294c3a049b1c4bd20e7529873a9353896209c9b0f4e4d8707269413934961c98cd8e4c6387280103941991c9a4d0e25258712c4c38e3201c798a0e38c8471262838c31b1c498a0e286847126422c37ac1c31900e18686586c4e37361c1b9a534dcd26c6e694c38049a9b9a4b0dccc506fa6363731a11b998a0de46506f233637361c1ba1904dd0c406e833637419a1b98d08b0de946d60343707a21b5bd20db989a6d6c3836b3211b58d04b0d2686ce63436719a1b3b0fcd340506cac3934d6241b1a50cd3587c6be63436061e9afa504d35e906b894c35c49b9a6b0f8d6925869a33435861f1a730e0d380386aa92c34e19a1a9b0f0d48c8269c6403503149a71880d3866c69a3402c33261a28d60d1468068a3343451a01a38ca0d1402068a33f2c361c19a0d38cd066c66892c33f01519f8cd0cd125867262033918f19c8040ce803c67232833449619b8c70cd125866a01033419f1618d30cca4a865cc5832e4a61978d30cb866e586f4d3227a51912520ca9e8864494e3224a119124f0c94c6864a64232231a1918d08c8866c586f4d3071a018fbd28c1c68263af4830762418dbd10c1d89a60ec423077a418bb0e0c1d26862a9423073211838d08c1c68260e94130f4961878d00c1c66861632830b0081858cf8c1de9061094c30819b1838c74b0d886588f4c30149a18098d0c04668602c3f2c461c17e24d8bf0c505fa6362fc61f1620c90be98725880282f849f17aa4c4bd464c5eac382c4624179a50cb1187c5e0c382f04a09622530bb06385da33c2ec49b96230e0b9d2585ce31c2e8199173a4d8b1187c5c8c382e449616230e0b592585ac6412d631516b1900b78c525ac92c2da31016d0c98b68c505ac6202d618e16b8cd8b58c6c5883372c4314169a4f8b292585946412ca3151651900b38c525946202ca18e1658ca8b2866c5883342c61941630040b1866658832b2c418e1618c540046385832502c06218f83d38ad9e9856c9352b661c15da4d0ad98705703362b831a15b0cd0ad987e3e0c382a549b952b0e0ac926c54ac382aa31495524b0ab4c4055a6282aa18e1558cd8aa8c6c54a6292a649615398a0a9866c54ac3e1f04a4151bd38a8005054294a2a061c8f800a0a7927e52c92c29901514c9880a6805053293e29661f14ba4c4a598703e0c4828f620947b0f8a3d29052093c29061c147a50c7c1e9c508f4a28418e145bd10a10c6851033428862514230e0a1187850a94e28449b8f8310c9e9e98502c3f27a18e13fb0e49e863c4fac3827a4a193d24b09e926c3e0c4326b7a613a98d09d46684eac3f26b61c13898d89c466c4e2c3e26b498137b0e49ad27c4d893126c61c135a4b07c188645ef4c2664a01338cd099987e45ec3922f61c117a50c8bd25845e64322f31b91798ac8bd8704b692c25b32112d98a88bd8704ae92c25732112b98a48bd26e48ec402544999238c7094925a48e31e25049612398dc91d28049633424c18e12598cc91cc4248e92c24831012398a08bd87048662424449612198808bd87c460c3823049811fa5088c12584606202301949180c788c063a46092c23231911918988c8c4046432423419b1190c508c863846031423019b11798d87c18863e292c22c19a115b0f87c4c7c452c381f14a18f898a489125844a62822449f0f88070888c7c44292c1f13218f898dc7c4c563e2c3821b32110d98a87c587c426c3821319410ba4f884d25842693021432110998a47c526e414c4021049990524b482925841463720a4961059880828c503e233420861f101b0e080d27c40662420449610198807c58703f29421f91948fc8c747e52583f66201fb19b0fd8c707e46283f23361f161c0f90c747c92583e86201f418e0f90c507c86543e23361f018a00080d07b40383da0251ec7a280100a479c0803d001c1e80138f3bd100086383cb2501e07a20f000a07840383c20491e06218013d147600523baf441d861c8ec80747698703b23341d861c0013d146e5e88372c381b90240e9a50c6e526e372f441cf61c0e7a4d46e5e88392c381c961c0e524b072865039292c1b97a20e0b0e070525838203c1c431a8e098a4704c403823421b93260dd0d006f80683743401bc0140dd00706e807e3726420027a20d230e06912863489371a47a20d930e06c926a348f441af61c0d7a4b0691e883546351aa3148d518806a8684348f441a63148d3188069866c3480431a41a10014940639e8831cc4a18e6208c70cd067989033833419c61c0c7190863929033093c1981a70c70cd065868431cf4418f61c0c7a4c863d26032292c18f1a10c78d0063808600494018c7a28bb2504624054312f441767a20c3b0f85d9e8830233418461f0c0b0e0608668302c381767a20bb98d05f98702ee93e17761c0bda4f05dd2642ee9301784960bb8d085d80820046401747a20af8d3457c0842be33417061c0b7810057d8702d433416c4960b501045a80682be33416861c0b198d458cc402c633416418f0b180a057d8702c004116000e0af80fc00a4a02a294015b1a00adbd1054589c2a2c481574a00ab99385452802aa34e1510200a9813854409a2a20370020080a78090539e8a19c02914a0080a58098529e8819cc430ce7a60a218a051188028a32814461f8671900504680282c390ce7a209e18d84f065027a33613c61c06700704e40202720481384a18673d104c9258264c381333100998cd04c925819cf4412861c09424f44a125825063512819409598804a0c782523421283210673d1046d87023693d11b498091a4d446d25823663511b31008d98f047868423633611b02108d8d083386802320430ce7a2080b0e040403822a93110149608098f8404c6a2020281103100808cd840467821a04210101408580d840587020492c102318881188040864c20431410219808180d84080682020420ce7a207cb0e03e527c1f23340fc49607c98f03e86841f20410ce31407bb0e4354c521eac380d519a07900d03c925a1aac380ed19507680703b80541da92c0d561c07524b03a8c641aac380e2014073a4c8388c401c492c0e318a07180a0388c401aac380d618e06fa4b0358c401ac3320d649606d18803686601ac3260d631206b8c5035806c1aa0400ce1a606780d033c05019e0400d000e06780fc3380520043240cc7a28300c98324052192f4406018e0638d203198860c0f440c461c0303d102fd87017e9350bf49605f99081806860c0f440b761c05ba4f82dd26a16e92c0b719b05b8d081806801663340b31940598cfc18066e0c031506062085630e02b12581583360ac18a030010c181e8814cc3e0a661c0530c502980820c00400a201a05100a028807e0c004c0a001b83000a0279e8811cc3808e496047190823868411c31408e021047010423987012292c091319048988024401012204008e00e04780f82380520c001808c61c83080682298700c29370613140430c702192660c2334084496830b0e020465410292c06100803f80f01f8c6e0c2c3807b31003d98801858700e892c07431883a18801d06520e831407419b03080dc1858700d692c06b3100358cc81ac6520d631406b01503580d81840500d001c068019830802418526a0c492c06218a03100a81880100c20280600088013d340a80800baf4a02a02082dbd200a92900b2f4402a6268153d201518780aa33405461c01519080a868405403405002101501040a926409202804c49602498c012806c09204002a01a02200a011003808801004401f01500d80a8080082f4803f02001f80a40a988206cc3e03631e01db0e00d805007262003619b01b00d80d8050054f48031020018b0f00c805006201102a61f015b0e00ad25805633602b01b01580400a8012004c430037a60128cd009406804ac3f00361c0108cd808406c042c3e00361c80198f8079870006c4801c4a1801a4dc00d87c02ac3801549900b24b005805002a92c00361c00724b0038c5201c01c01031000700d803866c00603400c61f00230e001127c00892c004314802188001006c00802a00401b001802000806c00203f000 i
def s16Tags := dagTraceTags s16Mask 52 (dagTagBases s16StockWords 0xfe00fe000f800000001f0007f80000000f000ff01f00000e0000ffff0000000000000fffff 0xc4a4f108e90887a5348c455e4427c82422308e0103611800c40c09090e77023330000021102113 52) 10 s16Data
def s16States := dagTrace s16Mask s16StockWords 10 s16Data
def s16MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s16Moves := dagMoves s16MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Autos : DagMovesOK s16Mask s16Goal 21 s16Moves := dagMovesOfCheck (by decide +kernel)
def s16Check := dagCheckNode s16Mask s16Goal s16Chart (dagKnownCloses s16Goal s16Cuts) 2304 s16States s16Moves s16Links s16Sample s16Tags
def s16RootAt (token : Nat) : Bool :=
  let s := rootState s16StockWords 10 token
  !dagAllowedRoot s16Witnesses s.2.1 || dagLocal s16Mask s16Goal s16Chart (dagKnownCloses s16Goal s16Cuts) s ||
  dagRef 2304 s16States s16Moves s16Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16RootBlock0 : treeBlock 0 64 s16RootAt = true := by decide +kernel
theorem s16Roots : dagCheckRoots s16Mask s16Goal s16Chart (dagKnownCloses s16Goal s16Cuts) s16Witnesses (dagRef 2304 s16States s16Moves s16Links 0) s16StockWords 10 = true := s16RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block0 : treeBlock 0 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block16 : treeBlock 16 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block32 : treeBlock 32 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block48 : treeBlock 48 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block64 : treeBlock 64 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block80 : treeBlock 80 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block96 : treeBlock 96 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block112 : treeBlock 112 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block128 : treeBlock 128 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block144 : treeBlock 144 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block160 : treeBlock 160 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block176 : treeBlock 176 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block192 : treeBlock 192 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block208 : treeBlock 208 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block224 : treeBlock 224 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block240 : treeBlock 240 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block256 : treeBlock 256 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block272 : treeBlock 272 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block288 : treeBlock 288 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block304 : treeBlock 304 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block320 : treeBlock 320 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block336 : treeBlock 336 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block352 : treeBlock 352 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block368 : treeBlock 368 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block384 : treeBlock 384 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block400 : treeBlock 400 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block416 : treeBlock 416 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block432 : treeBlock 432 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block448 : treeBlock 448 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block464 : treeBlock 464 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block480 : treeBlock 480 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block496 : treeBlock 496 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block512 : treeBlock 512 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block528 : treeBlock 528 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block544 : treeBlock 544 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block560 : treeBlock 560 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block576 : treeBlock 576 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block592 : treeBlock 592 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block608 : treeBlock 608 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block624 : treeBlock 624 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block640 : treeBlock 640 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block656 : treeBlock 656 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block672 : treeBlock 672 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block688 : treeBlock 688 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block704 : treeBlock 704 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block720 : treeBlock 720 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block736 : treeBlock 736 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block752 : treeBlock 752 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block768 : treeBlock 768 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block784 : treeBlock 784 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block800 : treeBlock 800 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block816 : treeBlock 816 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block832 : treeBlock 832 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block848 : treeBlock 848 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block864 : treeBlock 864 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block880 : treeBlock 880 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block896 : treeBlock 896 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block912 : treeBlock 912 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block928 : treeBlock 928 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block944 : treeBlock 944 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block960 : treeBlock 960 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block976 : treeBlock 976 1 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block977 : treeBlock 977 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block993 : treeBlock 993 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1009 : treeBlock 1009 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1025 : treeBlock 1025 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1041 : treeBlock 1041 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1057 : treeBlock 1057 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1073 : treeBlock 1073 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1089 : treeBlock 1089 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1105 : treeBlock 1105 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1121 : treeBlock 1121 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1137 : treeBlock 1137 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1153 : treeBlock 1153 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1169 : treeBlock 1169 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1185 : treeBlock 1185 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1201 : treeBlock 1201 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1217 : treeBlock 1217 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1233 : treeBlock 1233 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1249 : treeBlock 1249 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1265 : treeBlock 1265 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1281 : treeBlock 1281 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1297 : treeBlock 1297 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1313 : treeBlock 1313 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1329 : treeBlock 1329 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1345 : treeBlock 1345 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1361 : treeBlock 1361 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1377 : treeBlock 1377 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1393 : treeBlock 1393 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1409 : treeBlock 1409 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1425 : treeBlock 1425 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1441 : treeBlock 1441 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1457 : treeBlock 1457 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1473 : treeBlock 1473 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1489 : treeBlock 1489 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1505 : treeBlock 1505 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1521 : treeBlock 1521 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1537 : treeBlock 1537 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1553 : treeBlock 1553 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1569 : treeBlock 1569 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1585 : treeBlock 1585 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1601 : treeBlock 1601 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1617 : treeBlock 1617 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1633 : treeBlock 1633 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1649 : treeBlock 1649 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1665 : treeBlock 1665 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1681 : treeBlock 1681 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1697 : treeBlock 1697 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1713 : treeBlock 1713 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1729 : treeBlock 1729 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1745 : treeBlock 1745 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1761 : treeBlock 1761 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1777 : treeBlock 1777 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1793 : treeBlock 1793 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1809 : treeBlock 1809 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1825 : treeBlock 1825 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1841 : treeBlock 1841 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1857 : treeBlock 1857 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1873 : treeBlock 1873 2 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1875 : treeBlock 1875 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1891 : treeBlock 1891 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1907 : treeBlock 1907 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1923 : treeBlock 1923 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1939 : treeBlock 1939 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1955 : treeBlock 1955 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1971 : treeBlock 1971 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block1987 : treeBlock 1987 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block2003 : treeBlock 2003 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block2019 : treeBlock 2019 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block2035 : treeBlock 2035 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block2051 : treeBlock 2051 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block2067 : treeBlock 2067 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block2083 : treeBlock 2083 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block2099 : treeBlock 2099 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block2115 : treeBlock 2115 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block2131 : treeBlock 2131 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block2147 : treeBlock 2147 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block2163 : treeBlock 2163 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block2179 : treeBlock 2179 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block2195 : treeBlock 2195 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block2211 : treeBlock 2211 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block2227 : treeBlock 2227 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block2243 : treeBlock 2243 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block2259 : treeBlock 2259 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block2275 : treeBlock 2275 16 s16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Block2291 : treeBlock 2291 13 s16Check = true := by decide +kernel
theorem s16Verified : treeBlock 0 2304 s16Check = true := (@treeBlock_merge 0 1153 1151 s16Check (@treeBlock_merge 0 576 577 s16Check (@treeBlock_merge 0 288 288 s16Check (@treeBlock_merge 0 144 144 s16Check (@treeBlock_merge 0 64 80 s16Check (@treeBlock_merge 0 32 32 s16Check (@treeBlock_merge 0 16 16 s16Check s16Block0 s16Block16) (@treeBlock_merge 32 16 16 s16Check s16Block32 s16Block48)) (@treeBlock_merge 64 32 48 s16Check (@treeBlock_merge 64 16 16 s16Check s16Block64 s16Block80) (@treeBlock_merge 96 16 32 s16Check s16Block96 (@treeBlock_merge 112 16 16 s16Check s16Block112 s16Block128)))) (@treeBlock_merge 144 64 80 s16Check (@treeBlock_merge 144 32 32 s16Check (@treeBlock_merge 144 16 16 s16Check s16Block144 s16Block160) (@treeBlock_merge 176 16 16 s16Check s16Block176 s16Block192)) (@treeBlock_merge 208 32 48 s16Check (@treeBlock_merge 208 16 16 s16Check s16Block208 s16Block224) (@treeBlock_merge 240 16 32 s16Check s16Block240 (@treeBlock_merge 256 16 16 s16Check s16Block256 s16Block272))))) (@treeBlock_merge 288 144 144 s16Check (@treeBlock_merge 288 64 80 s16Check (@treeBlock_merge 288 32 32 s16Check (@treeBlock_merge 288 16 16 s16Check s16Block288 s16Block304) (@treeBlock_merge 320 16 16 s16Check s16Block320 s16Block336)) (@treeBlock_merge 352 32 48 s16Check (@treeBlock_merge 352 16 16 s16Check s16Block352 s16Block368) (@treeBlock_merge 384 16 32 s16Check s16Block384 (@treeBlock_merge 400 16 16 s16Check s16Block400 s16Block416)))) (@treeBlock_merge 432 64 80 s16Check (@treeBlock_merge 432 32 32 s16Check (@treeBlock_merge 432 16 16 s16Check s16Block432 s16Block448) (@treeBlock_merge 464 16 16 s16Check s16Block464 s16Block480)) (@treeBlock_merge 496 32 48 s16Check (@treeBlock_merge 496 16 16 s16Check s16Block496 s16Block512) (@treeBlock_merge 528 16 32 s16Check s16Block528 (@treeBlock_merge 544 16 16 s16Check s16Block544 s16Block560)))))) (@treeBlock_merge 576 288 289 s16Check (@treeBlock_merge 576 144 144 s16Check (@treeBlock_merge 576 64 80 s16Check (@treeBlock_merge 576 32 32 s16Check (@treeBlock_merge 576 16 16 s16Check s16Block576 s16Block592) (@treeBlock_merge 608 16 16 s16Check s16Block608 s16Block624)) (@treeBlock_merge 640 32 48 s16Check (@treeBlock_merge 640 16 16 s16Check s16Block640 s16Block656) (@treeBlock_merge 672 16 32 s16Check s16Block672 (@treeBlock_merge 688 16 16 s16Check s16Block688 s16Block704)))) (@treeBlock_merge 720 64 80 s16Check (@treeBlock_merge 720 32 32 s16Check (@treeBlock_merge 720 16 16 s16Check s16Block720 s16Block736) (@treeBlock_merge 752 16 16 s16Check s16Block752 s16Block768)) (@treeBlock_merge 784 32 48 s16Check (@treeBlock_merge 784 16 16 s16Check s16Block784 s16Block800) (@treeBlock_merge 816 16 32 s16Check s16Block816 (@treeBlock_merge 832 16 16 s16Check s16Block832 s16Block848))))) (@treeBlock_merge 864 129 160 s16Check (@treeBlock_merge 864 64 65 s16Check (@treeBlock_merge 864 32 32 s16Check (@treeBlock_merge 864 16 16 s16Check s16Block864 s16Block880) (@treeBlock_merge 896 16 16 s16Check s16Block896 s16Block912)) (@treeBlock_merge 928 32 33 s16Check (@treeBlock_merge 928 16 16 s16Check s16Block928 s16Block944) (@treeBlock_merge 960 16 17 s16Check s16Block960 (@treeBlock_merge 976 1 16 s16Check s16Block976 s16Block977)))) (@treeBlock_merge 993 80 80 s16Check (@treeBlock_merge 993 32 48 s16Check (@treeBlock_merge 993 16 16 s16Check s16Block993 s16Block1009) (@treeBlock_merge 1025 16 32 s16Check s16Block1025 (@treeBlock_merge 1041 16 16 s16Check s16Block1041 s16Block1057))) (@treeBlock_merge 1073 32 48 s16Check (@treeBlock_merge 1073 16 16 s16Check s16Block1073 s16Block1089) (@treeBlock_merge 1105 16 32 s16Check s16Block1105 (@treeBlock_merge 1121 16 16 s16Check s16Block1121 s16Block1137))))))) (@treeBlock_merge 1153 576 575 s16Check (@treeBlock_merge 1153 288 288 s16Check (@treeBlock_merge 1153 144 144 s16Check (@treeBlock_merge 1153 64 80 s16Check (@treeBlock_merge 1153 32 32 s16Check (@treeBlock_merge 1153 16 16 s16Check s16Block1153 s16Block1169) (@treeBlock_merge 1185 16 16 s16Check s16Block1185 s16Block1201)) (@treeBlock_merge 1217 32 48 s16Check (@treeBlock_merge 1217 16 16 s16Check s16Block1217 s16Block1233) (@treeBlock_merge 1249 16 32 s16Check s16Block1249 (@treeBlock_merge 1265 16 16 s16Check s16Block1265 s16Block1281)))) (@treeBlock_merge 1297 64 80 s16Check (@treeBlock_merge 1297 32 32 s16Check (@treeBlock_merge 1297 16 16 s16Check s16Block1297 s16Block1313) (@treeBlock_merge 1329 16 16 s16Check s16Block1329 s16Block1345)) (@treeBlock_merge 1361 32 48 s16Check (@treeBlock_merge 1361 16 16 s16Check s16Block1361 s16Block1377) (@treeBlock_merge 1393 16 32 s16Check s16Block1393 (@treeBlock_merge 1409 16 16 s16Check s16Block1409 s16Block1425))))) (@treeBlock_merge 1441 144 144 s16Check (@treeBlock_merge 1441 64 80 s16Check (@treeBlock_merge 1441 32 32 s16Check (@treeBlock_merge 1441 16 16 s16Check s16Block1441 s16Block1457) (@treeBlock_merge 1473 16 16 s16Check s16Block1473 s16Block1489)) (@treeBlock_merge 1505 32 48 s16Check (@treeBlock_merge 1505 16 16 s16Check s16Block1505 s16Block1521) (@treeBlock_merge 1537 16 32 s16Check s16Block1537 (@treeBlock_merge 1553 16 16 s16Check s16Block1553 s16Block1569)))) (@treeBlock_merge 1585 64 80 s16Check (@treeBlock_merge 1585 32 32 s16Check (@treeBlock_merge 1585 16 16 s16Check s16Block1585 s16Block1601) (@treeBlock_merge 1617 16 16 s16Check s16Block1617 s16Block1633)) (@treeBlock_merge 1649 32 48 s16Check (@treeBlock_merge 1649 16 16 s16Check s16Block1649 s16Block1665) (@treeBlock_merge 1681 16 32 s16Check s16Block1681 (@treeBlock_merge 1697 16 16 s16Check s16Block1697 s16Block1713)))))) (@treeBlock_merge 1729 274 301 s16Check (@treeBlock_merge 1729 144 130 s16Check (@treeBlock_merge 1729 64 80 s16Check (@treeBlock_merge 1729 32 32 s16Check (@treeBlock_merge 1729 16 16 s16Check s16Block1729 s16Block1745) (@treeBlock_merge 1761 16 16 s16Check s16Block1761 s16Block1777)) (@treeBlock_merge 1793 32 48 s16Check (@treeBlock_merge 1793 16 16 s16Check s16Block1793 s16Block1809) (@treeBlock_merge 1825 16 32 s16Check s16Block1825 (@treeBlock_merge 1841 16 16 s16Check s16Block1841 s16Block1857)))) (@treeBlock_merge 1873 50 80 s16Check (@treeBlock_merge 1873 18 32 s16Check (@treeBlock_merge 1873 2 16 s16Check s16Block1873 s16Block1875) (@treeBlock_merge 1891 16 16 s16Check s16Block1891 s16Block1907)) (@treeBlock_merge 1923 32 48 s16Check (@treeBlock_merge 1923 16 16 s16Check s16Block1923 s16Block1939) (@treeBlock_merge 1955 16 32 s16Check s16Block1955 (@treeBlock_merge 1971 16 16 s16Check s16Block1971 s16Block1987))))) (@treeBlock_merge 2003 144 157 s16Check (@treeBlock_merge 2003 64 80 s16Check (@treeBlock_merge 2003 32 32 s16Check (@treeBlock_merge 2003 16 16 s16Check s16Block2003 s16Block2019) (@treeBlock_merge 2035 16 16 s16Check s16Block2035 s16Block2051)) (@treeBlock_merge 2067 32 48 s16Check (@treeBlock_merge 2067 16 16 s16Check s16Block2067 s16Block2083) (@treeBlock_merge 2099 16 32 s16Check s16Block2099 (@treeBlock_merge 2115 16 16 s16Check s16Block2115 s16Block2131)))) (@treeBlock_merge 2147 80 77 s16Check (@treeBlock_merge 2147 32 48 s16Check (@treeBlock_merge 2147 16 16 s16Check s16Block2147 s16Block2163) (@treeBlock_merge 2179 16 32 s16Check s16Block2179 (@treeBlock_merge 2195 16 16 s16Check s16Block2195 s16Block2211))) (@treeBlock_merge 2227 32 45 s16Check (@treeBlock_merge 2227 16 16 s16Check s16Block2227 s16Block2243) (@treeBlock_merge 2259 16 29 s16Check s16Block2259 (@treeBlock_merge 2275 16 13 s16Check s16Block2275 s16Block2291))))))))
theorem s16Blocks : treeBlock 0 2304 s16Check = true := s16Verified
theorem s16Known : Known s16Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s1Stock) s4Stock) s3Stock) s2Stock) s0Stock) s10Stock) s7Stock) s6Stock) s5Stock) s12Stock) s9Stock) s8Stock) s11Stock) s15Stock) s14Stock) s13Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Stock : Lower s16Mask s16StockWords s16Goal 11 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end PEqualNP.Outside.L_meta_60723

open PEqualNP.Outside.L_meta_60723 in
theorem PEqualNP.Outside.L_meta_60723 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (270584253 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  rintro ⟨C, fan, size, eval⟩
  let pair (r : Fin 21) : Fin 6 × Fin 6 := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 5)].getD r.val (0, 0)
  let raw : List (BitVec 21) := [0x3f, 0x7c2, 0x7884, 0x39108, 0xd2210, 0x1a4420]
  let goal : BitVec 21 := 0x49cfd
  let stock : List Nat := [0x3f, 0x7c2, 0x7884, 0x39108, 0xd2210, 0x1a4420]
  have checked : Lower (fullMask 21) (stock) goal.toNat (10 + 1) :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s16Stock
  have root := promiseLowerStock (raw := raw.map BitVec.toNat) (by decide +kernel) checked
  refine twolitLower pair raw goal 270584253 ?_ ?_ root C fan size eval
  · decide +kernel
  · decide +kernel

