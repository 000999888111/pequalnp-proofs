import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_60684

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
def sGoal : Nat := 0x13c27
def s0Mask : Nat := 0x58019
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [0, 3, 4]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0StockWords, 4, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 4, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3], rfl⟩
def s0Sample : (Nat × Nat) := (0x2410078402400078000600, 5)
def s0Witnesses := unpackWitnesses s0StockWords [270354, 532495]
def s0Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x142 0x58a102180e006 5 2 10 2 1 2
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 3 13 0x1c6284082030 i
def s0Tags := dagTraceTags s0Mask 5 (dagTagBases s0StockWords 0x6307 0x5161 5) 3 s0Data
def s0States := dagTrace s0Mask s0StockWords 3 s0Data
def s0MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s0Moves := dagMoves s0MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Autos : DagMovesOK s0Mask s0Goal 21 s0Moves := dagMovesOfCheck (by decide +kernel)
def s0Check := dagCheckNode s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) 4 s0States s0Moves s0Links s0Sample s0Tags
def s0RootAt (token : Nat) : Bool :=
  let s := rootState s0StockWords 3 token
  !dagAllowedRoot s0Witnesses s.2.1 || dagLocal s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s ||
  dagRef 4 s0States s0Moves s0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RootBlock0 : treeBlock 0 8 s0RootAt = true := by decide +kernel
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 4 s0States s0Moves s0Links 0) s0StockWords 3 = true := s0RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block0 : treeBlock 0 4 s0Check = true := by decide +kernel
theorem s0Blocks : treeBlock 0 4 s0Check = true := s0Block0
theorem s0Known : Known s0Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Stock : Lower s0Mask s0StockWords s0Goal 4 := by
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
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 4, s1Goal)
def s1Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x139522a341ed6250520c4e3840b 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 4 := by
  apply lowerRelabelMasked s1Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s2Mask : Nat := 0x99cf
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [0, 1, 2, 3]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 5, s2Goal)
def s2Cuts : List (Nat × List Nat × Nat × Nat) := []
def s2Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 11, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 3, 8, 7, 7, 7, 7, 7, 7, 7, 7, 7], rfl⟩
def s2Sample : (Nat × Nat) := (0x1e0c040300e0c018301001030000600, 7)
def s2Witnesses := unpackWitnesses s2StockWords [786435, 518, 267783, 530447]
def s2Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x1 0xf 2 1 4 1 1 1
def s2Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x1e i
def s2Tags := dagTraceTags s2Mask 7 (dagTagBases s2StockWords 0xf1e0207 0xda41b09 7) 4 s2Data
def s2States := dagTrace s2Mask s2StockWords 4 s2Data
def s2MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s2Moves := dagMoves s2MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Autos : DagMovesOK s2Mask s2Goal 21 s2Moves := dagMovesOfCheck (by decide +kernel)
def s2Check := dagCheckNode s2Mask s2Goal s2Chart (dagKnownCloses s2Goal s2Cuts) 1 s2States s2Moves s2Links s2Sample s2Tags
def s2RootAt (token : Nat) : Bool :=
  let s := rootState s2StockWords 4 token
  !dagAllowedRoot s2Witnesses s.2.1 || dagLocal s2Mask s2Goal s2Chart (dagKnownCloses s2Goal s2Cuts) s ||
  dagRef 1 s2States s2Moves s2Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2RootBlock0 : treeBlock 0 16 s2RootAt = true := by decide +kernel
theorem s2Roots : dagCheckRoots s2Mask s2Goal s2Chart (dagKnownCloses s2Goal s2Cuts) s2Witnesses (dagRef 1 s2States s2Moves s2Links 0) s2StockWords 4 = true := s2RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block0 : treeBlock 0 1 s2Check = true := by decide +kernel
theorem s2Blocks : treeBlock 0 1 s2Check = true := s2Block0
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
def s3Mask : Nat := 0x42ad7
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [0, 1, 2, 4]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 5, s3Goal)
def s3Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149c60f9398d5a909398a320820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 5 := by
  apply lowerRelabelMasked s3Rows s2Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s4Mask : Nat := 0x5835b
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [0, 1, 3, 4]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4StockWords, 5, s4Goal)
def s4Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact]
def s4Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 8, 4, 9, 3, 3, 3, 3, 3, 3, 3, 3], rfl⟩
def s4Sample : (Nat × Nat) := (0x2410078400c01020000600, 5)
def s4Witnesses := unpackWitnesses s4StockWords [532498, 794639, 518]
def s4Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x341 0x17102314303c4048404000d 6 3 11 3 1 3
def s4Data : (Nat → Nat × Nat) := fun i => decodeNode 3 14 0xc4058a103c40910104068 i
def s4Tags := dagTraceTags s4Mask 5 (dagTagBases s4StockWords 0xc6087 0x92483 5) 4 s4Data
def s4States := dagTrace s4Mask s4StockWords 4 s4Data
def s4MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := []
def s4Moves := dagMoves s4MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Autos : DagMovesOK s4Mask s4Goal 21 s4Moves := dagMovesOfCheck (by decide +kernel)
def s4Check := dagCheckNode s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) 6 s4States s4Moves s4Links s4Sample s4Tags
def s4RootAt (token : Nat) : Bool :=
  let s := rootState s4StockWords 4 token
  !dagAllowedRoot s4Witnesses s.2.1 || dagLocal s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) s ||
  dagRef 6 s4States s4Moves s4Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4RootBlock0 : treeBlock 0 16 s4RootAt = true := by decide +kernel
theorem s4Roots : dagCheckRoots s4Mask s4Goal s4Chart (dagKnownCloses s4Goal s4Cuts) s4Witnesses (dagRef 6 s4States s4Moves s4Links 0) s4StockWords 4 = true := s4RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Block0 : treeBlock 0 6 s4Check = true := by decide +kernel
theorem s4Blocks : treeBlock 0 6 s4Check = true := s4Block0
theorem s4Known : Known s4Cuts := extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s0Stock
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
    rcases h with rfl <;> decide +kernel
def s5Mask : Nat := 0x5b81d
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [0, 2, 3, 4]
def s5Fact : (Nat × List Nat × Nat × Nat) := (s5Mask, s5StockWords, 5, s5Goal)
def s5Witnesses := unpackWitnesses s5StockWords [532498, 794639, 268818]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5StockWords s5Goal 5 := by
  apply essentialLift (witnesses := s5Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s6Mask : Nat := 0x104ce7
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [0, 1, 2, 5]
def s6Fact : (Nat × List Nat × Nat × Nat) := (s6Mask, s6StockWords, 5, s6Goal)
def s6Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x139522a340a103dac4a08e3886b 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6StockWords s6Goal 5 := by
  apply lowerRelabelMasked s6Rows s5Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s7Mask : Nat := 0x12d82d
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [0, 2, 3, 5]
def s7Fact : (Nat × List Nat × Nat × Nat) := (s7Mask, s7StockWords, 5, s7Goal)
def s7Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x13941aa7a50c59cd175081188a0 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7StockWords s7Goal 5 := by
  apply lowerRelabelMasked s7Rows s2Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s8Mask : Nat := 0x12ddc0
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [1, 2, 3, 5]
def s8Fact : (Nat × List Nat × Nat × Nat) := (s8Mask, s8StockWords, 5, s8Goal)
def s8Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x139520a3352520e2813c2e3818b 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8StockWords s8Goal 5 := by
  apply lowerRelabelMasked s8Rows s4Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s9Mask : Nat := 0x1c6835
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [0, 2, 4, 5]
def s9Fact : (Nat × List Nat × Nat × Nat) := (s9Mask, s9StockWords, 5, s9Goal)
def s9Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x1183d8a9250d59cd375061208a0 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 5 := by
  apply lowerRelabelMasked s9Rows s2Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s10Mask : Nat := 0x1c6ec0
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [1, 2, 4, 5]
def s10Fact : (Nat × List Nat × Nat × Nat) := (s10Mask, s10StockWords, 5, s10Goal)
def s10Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x11851ea3310520e691482e381ab 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 5 := by
  apply lowerRelabelMasked s10Rows s4Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s11Mask : Nat := 0x1f8039
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [0, 3, 4, 5]
def s11Fact : (Nat × List Nat × Nat × Nat) := (s11Mask, s11StockWords, 5, s11Goal)
def s11Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0xe6c9907ad4941e7135044184a0 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 5 := by
  apply lowerRelabelMasked s11Rows s4Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s12Mask : Nat := 0x5bbdf
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [0, 1, 2, 3, 4]
def s12Fact : (Nat × List Nat × Nat × Nat) := (s12Mask, s12StockWords, 8, s12Goal)
def s12Cuts : List (Nat × List Nat × Nat × Nat) := [s2Fact, s3Fact, s4Fact, s5Fact, s0Fact]
def s12Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 11, 16, 0, 0, 0, 0, 0, 0, 0, 0, 0, 7, 3, 8, 4, 9, 7, 7, 7, 7, 7, 7, 7], rfl⟩
def s12Sample : (Nat × Nat) := (0x241007840121004040081001840240d048340e0d020341e0c040300e0c018300e0b0302c0e02020080602078041001038040c01020040601090000c00020000600, 29)
def s12Witnesses := unpackWitnesses s12StockWords [794642, 1056783, 518, 267783, 530962]
def s12Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xb20800299946300051068053e10004f0660c000970c7240010c8000428400000000042040000000003cac0000000003998000d8700033199040006308000000c41000308400000000000000000005560000000000000000138e0000002684000000000000130280c0000000f840000001e84000000000000000000030680000005c20000000000000000168400000000016040000000000e40076001 0x4b3405dc38da63550620cc336c43354031d3e314ba0362c01e2701d1b0110d008d76402b03435028563285563459328b60285631cd592c55620d302a5301e1a0110a008533345ac385892c5763654634c8336b70365202a1901109008d092c50620c732a4731eb402a3401e18011080084e0304a0284cc384b9364992c4833547314b3036170294602629012240110500844c384392cb2036420262301d04008c0c384092cb00363002a1e01d1d01103008be92c3e620af02a2f01e200110200817334140103b6303631c363343ac38399313892c373352b3293531d3431433036320353102a300112f008acc382c92cab6362b62a2a620a90362902a2633421330a7c382792c25620a4336a33352432a233291e31d2231a2031413011110081e6281d3281a6349bc381b92c996351962918620973361732a1631d15314940361402a1301d100081101c100100a328066308e9358d92c0e6350d6200c3350b332893290931d08314070328502a840290501e0401d0301102008dcc385e9375c92cdb637d16355b62b516294f620cd337c5336c13354d32b4532a413293f31d3d314bc037ae0363c02b2e02a2d01f2801e1f01d1c013120110f009010080001f 13 5 12 7 1 5
def s12Data : (Nat → Nat × Nat) := fun i => decodeNode 7 19 0x126e070e2ec960162b0387148ca2cc9652636a463959882ab1a52334a6055498a40b10506200206138cac0e1c469368c0512a4b2319ac63148c04d18ca80e1c4292c8404d08ca40c964031d02c40f8c5008158163077870be4c57c962f3355e668d8c75798a2f0365e06abc0a97808af0085e0540407c0c962962a52c40a40a9480f0192c40668998810195203294063480cc1098a2001d02c5074ca0e8098192c26c68698a49b101332a2663a4cc5098151301d260220407080081000902c6a09880119a823320465028c74118a0203204c6018078100e820110401008020080f80 i
def s12Tags := dagTraceTags s12Mask 29 (dagTagBases s12StockWords 0x1ff80000fc3c00001fff00000007e00001fff 0x1568082a543438880454200c66e3881888c33 29) 7 s12Data
def s12States := dagTrace s12Mask s12StockWords 7 s12Data
def s12Move0Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149be309398d5a909398a320820 5 i.val)
def s12Move0Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x149be309398d5a909398a320820 5 i.val)
def s12MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := [([([(0x1b4ce7, 0), (0x1108, 1), (0x8000, 3)], [(0x2210, 1), (0x40000, 3)])], s12Move0Map, s12Move0Inverse)]
def s12Moves := dagMoves s12MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Autos : DagMovesOK s12Mask s12Goal 21 s12Moves := dagMovesOfCheck (by decide +kernel)
def s12Check := dagCheckNode s12Mask s12Goal s12Chart (dagKnownCloses s12Goal s12Cuts) 95 s12States s12Moves s12Links s12Sample s12Tags
def s12RootAt (token : Nat) : Bool :=
  let s := rootState s12StockWords 7 token
  !dagAllowedRoot s12Witnesses s.2.1 || dagLocal s12Mask s12Goal s12Chart (dagKnownCloses s12Goal s12Cuts) s ||
  dagRef 95 s12States s12Moves s12Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12RootBlock0 : treeBlock 0 32 s12RootAt = true := by decide +kernel
theorem s12Roots : dagCheckRoots s12Mask s12Goal s12Chart (dagKnownCloses s12Goal s12Cuts) s12Witnesses (dagRef 95 s12States s12Moves s12Links 0) s12StockWords 7 = true := s12RootBlock0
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
theorem s12Block80 : treeBlock 80 15 s12Check = true := by decide +kernel
theorem s12Verified : treeBlock 0 95 s12Check = true := (@treeBlock_merge 0 48 47 s12Check (@treeBlock_merge 0 16 32 s12Check s12Block0 (@treeBlock_merge 16 16 16 s12Check s12Block16 s12Block32)) (@treeBlock_merge 48 16 31 s12Check s12Block48 (@treeBlock_merge 64 16 15 s12Check s12Block64 s12Block80)))
theorem s12Blocks : treeBlock 0 95 s12Check = true := s12Verified
theorem s12Known : Known s12Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s0Stock) s5Stock) s4Stock) s3Stock) s2Stock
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
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s13Mask : Nat := 0x12ddef
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [0, 1, 2, 3, 5]
def s13Fact : (Nat × List Nat × Nat × Nat) := (s13Mask, s13StockWords, 8, s13Goal)
def s13Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x139520a334a1026281bc8e3898b 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13StockWords s13Goal 8 := by
  apply lowerRelabelMasked s13Rows s12Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s14Mask : Nat := 0x1c6ef7
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14StockWords : List Nat := projectDAGStock s14Mask sBase [0, 1, 2, 4, 5]
def s14Fact : (Nat × List Nat × Nat × Nat) := (s14Mask, s14StockWords, 8, s14Goal)
def s14Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x11851ea330a1022692486e389ab 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14StockWords s14Goal 8 := by
  apply lowerRelabelMasked s14Rows s12Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s15Mask : Nat := 0x1f877b
abbrev s15Goal : Nat := sGoal &&& s15Mask
abbrev s15StockWords : List Nat := projectDAGStock s15Mask sBase [0, 1, 3, 4, 5]
def s15Fact : (Nat × List Nat × Nat × Nat) := (s15Mask, s15StockWords, 7, s15Goal)
def s15Cuts : List (Nat × List Nat × Nat × Nat) := [s4Fact, s11Fact]
def s15Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 16, 10, 0, 0, 0, 0, 0, 0, 0, 0, 0, 3, 8, 4, 9, 17, 19, 3, 3, 3, 3, 3, 3], rfl⟩
def s15Sample : (Nat × Nat) := (0x261009040221007840121004040280a088280c0a0a0142205078040c01020000600, 15)
def s15Witnesses := unpackWitnesses s15StockWords [532498, 794639, 2580, 267284, 1053702]
def s15Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xc1001b01 0x3034ec9aba4b2ac6a6620699514c7a406ac02a200f080442010001f 8 4 12 3 2 4
def s15Data : (Nat → Nat × Nat) := fun i => decodeNode 3 14 0x310163c40f1068c08901040f8 i
def s15Tags := dagTraceTags s15Mask 15 (dagTagBases s15StockWords 0x1f0fc01f8000e6003f 0x51b0c8046a643220003 15) 6 s15Data
def s15States := dagTrace s15Mask s15StockWords 6 s15Data
def s15Move0Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be70939ac5a909398a320820 5 i.val)
def s15Move0Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be70939ac5a909398a320820 5 i.val)
def s15Move1Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x64c9107b9ac5aa713d024188a0 5 i.val)
def s15Move1Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x64c9107b9ac5aa713d024188a0 5 i.val)
def s15Move2Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x643d30939ac5aa333d023208a0 5 i.val)
def s15Move2Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x643d30939ac5aa333d023208a0 5 i.val)
def s15MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := [([([(0x117ce7, 0), (0x108, 1), (0x20000, 2), (0x8000, 3)], [(0x210, 1), (0x80000, 2), (0x40000, 3)])], s15Move0Map, s15Move0Inverse), ([([(0x5fc9d, 0), (0x2, 4), (0x100, 9), (0x200, 10), (0x40, 14)], [(0x20, 4), (0x20000, 9), (0x80000, 10), (0x100000, 14)])], s15Move1Map, s15Move1Inverse), ([([(0x17c85, 0), (0x8, 1), (0x8000, 3), (0x2, 4), (0x200, 8), (0x100, 11), (0x40, 14)], [(0x10, 1), (0x40000, 3), (0x20, 4), (0x20000, 8), (0x80000, 11), (0x100000, 14)])], s15Move2Map, s15Move2Inverse)]
def s15Moves := dagMoves s15MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Autos : DagMovesOK s15Mask s15Goal 21 s15Moves := dagMovesOfCheck (by decide +kernel)
def s15Check := dagCheckNode s15Mask s15Goal s15Chart (dagKnownCloses s15Goal s15Cuts) 7 s15States s15Moves s15Links s15Sample s15Tags
def s15RootAt (token : Nat) : Bool :=
  let s := rootState s15StockWords 6 token
  !dagAllowedRoot s15Witnesses s.2.1 || dagLocal s15Mask s15Goal s15Chart (dagKnownCloses s15Goal s15Cuts) s ||
  dagRef 7 s15States s15Moves s15Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15RootBlock0 : treeBlock 0 32 s15RootAt = true := by decide +kernel
theorem s15Roots : dagCheckRoots s15Mask s15Goal s15Chart (dagKnownCloses s15Goal s15Cuts) s15Witnesses (dagRef 7 s15States s15Moves s15Links 0) s15StockWords 6 = true := s15RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Block0 : treeBlock 0 7 s15Check = true := by decide +kernel
theorem s15Blocks : treeBlock 0 7 s15Check = true := s15Block0
theorem s15Known : Known s15Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s11Stock) s4Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : Lower s15Mask s15StockWords s15Goal 7 := by
  apply lowerDag _ _ _ _ s15Autos _ _ _ s15Known _ s15Roots s15Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s15StockWords; decide +kernel
  · decide +kernel
  · simp only [s15Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s16Mask : Nat := 0x1ff83d
abbrev s16Goal : Nat := sGoal &&& s16Mask
abbrev s16StockWords : List Nat := projectDAGStock s16Mask sBase [0, 2, 3, 4, 5]
def s16Fact : (Nat × List Nat × Nat × Nat) := (s16Mask, s16StockWords, 8, s16Goal)
def s16Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0xa4c91079dac59a7175024188a0 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Stock : Lower s16Mask s16StockWords s16Goal 8 := by
  apply lowerRelabelMasked s16Rows s12Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s17Mask : Nat := 0x1fffc0
abbrev s17Goal : Nat := sGoal &&& s17Mask
abbrev s17StockWords : List Nat := projectDAGStock s17Mask sBase [1, 2, 3, 4, 5]
def s17Fact : (Nat × List Nat × Nat × Nat) := (s17Mask, s17StockWords, 7, s17Goal)
def s17Rows (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x129d12a31483142280bdae3818b 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Stock : Lower s17Mask s17StockWords s17Goal 7 := by
  apply lowerRelabelMasked s17Rows s15Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s18Mask : Nat := 0x1fffff
abbrev s18Goal : Nat := sGoal &&& s18Mask
abbrev s18StockWords : List Nat := projectDAGStock s18Mask sBase [0, 1, 2, 3, 4, 5]
def s18Cuts : List (Nat × List Nat × Nat × Nat) := [s12Fact, s13Fact, s14Fact, s16Fact, s15Fact, s17Fact, s2Fact, s3Fact, s4Fact, s5Fact, s6Fact, s7Fact, s8Fact, s9Fact, s10Fact, s11Fact, s0Fact, s1Fact]
def s18Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 11, 16, 10, 0, 0, 0, 0, 0, 0, 0, 0, 7, 3, 8, 4, 9, 14, 17, 19, 7, 7, 7, 7], rfl⟩
def s18Sample : (Nat × Nat) := (0x98402410088401e1007040121004040081001840260d09034220d07034120d03834080d01834220c078301c0c040300e0c02030060c0a02c240b0782c1c0b0382c280a09828220a07028120a040280e0a03028060a0a0142605088141c05040140e050201406050a0082402070081202040080e020200806020a0042201070041201040040e01030040801018042800090001e00038000c00020000600, 70)
def s18Witnesses := unpackWitnesses s18StockWords [794642, 1056783, 2580, 267783, 1316366, 530962]
def s18Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x9a38c9a3419a2839a202000009a1c10000099fc80000099f4299bce999890000000000000009970a992d19928100000991840000098f88985a898349000009830100000982c100000982810000097d949789400000978419780100000977c1000009778100000977410000097701971570000000000000009710196bd596b81962260000095e100000095d8295d410000095d010000095c439575400000956c2000009564295058000009500194fc100000000000000094f8194d889485500000947c2000009474200000946c29444a00000944010000094382000000000000000943020000000000942c1942810000094241000009400993b92000000000093b4100000000000000093b0193a04935530000000000000009350100000934c1930d092e890000092e410000092c870000092ac70000000000927cc000009278100000926840000000000926419254491f1991ec10000091e8191e4191e0191d4391d0191c8291c4191c019161891543913c60000000000912c400000000000000091146910c200000000000000090f8590ccb0000090c8190c4190c0190bc10000090b8190b4190ac29055690483903c390342902440000090144000000000000000900c28fe4a00000000008fdc200000000000000000000000008fb4a8fac200000000000000000000000008f8898f4518ec9f8e85100000000008e41100000000008e208000008e1c18e1420000000000000008e0c28dc520000000000000008da09000008d9c18d9818d90200000000008d8820000000000000008d8028d29600000000008d24100000000008d0c6000008d0810000000000000008d0418cb5400000000008c9c6000008c8078c2d58bb5e8b6d28b6428b2508ad938ac848aa0a8a9828a749000008a6838a6418a6018a5c18a1d0000008a1428a1018a0c18a08100000000008a00289a57899c20000089942898440000000000898018968689641892ce0000089281892410000089201891c10000089181000008910288ad988a03886cd000000000088681886020000088582000008854187f970000087f0287e828795586d7086c448698b8651286053000008600185d0c85cc100000859cc8564e852ce00000000008514684f4884cca000000000084c420000084ac6849078429a00000842410000000000841830000000000841410000083f48000008391983747836830000000000835458320d00000831c100000831810000000000830c383081000008304182b9300000000000000082b41000000000082711000000000000000825080000082482000008234582301000000000000000822430000081dd20000081d81000000000081c06000000000000000819c900000819420000000000818c2818810000081841000000000000000818018158a815410000000000000008148300000814410000081401813c18128580d160000080cc10000080c8180c020000080bc180b8180b4180a8380a410000000000000000000080a01809c18045680383000000000000000801880000000000800067ffc17fe467fc097fbc17fb817fb027fac17fa817fa027f7c97f7817f702000007f6827f5847f5027f4c17f4037f3c17f3427f2c2000007f2427edd200000000007ed81000000000000000000007ed02000007ecc17e9cc000007e9427e7c6000007e7037e5080000000000000007e4c17e4817e3450000000000000007e2837e2020000000000000007e1c1000007e181000007e141000007de8b7d916000007d8c100000000007d8817d649000007d487000007d4417d4017d343000007d3017d2827d145000007d1017ca5b7c9c27c9817c9417c8c27c7c47c781000007c7417c644000007c5447c501000007c4827c4020000000000000007c3437c2c27c2817c2417c1c27bb9900000000007bac37ba81000007b9c3000000000000000000007b9817b8847b70600000000007b6c17b681000007b641000007b48700000000007b402000007b3c1000007b381000000000000000000007b34100000000007b1097ac537aa8700000000007a906000007a7c57a78100000000007a6457a448000007a40100000000007a3c17a1c8000007a181000007a1417a10179f4779ec20000079e8179e020000079d820000079d41000000000000000000000000079d0179a0c7994379883000000000079841000007980179782797410000079701796820000079641794c6000007948100000794417934478e157865f000007860177e2077bc9779c800000000000000000000779810000000000779410000000000778c2000007788100000778410000077783771d700000000000000000000000000000076c5676b440000000000000000000076b0100000000000000076ac176a810000076a410000076419757b2753907524574cd60000074c8100000000000000074c0274bc10000074b8174616000000000000000745c10000073fd80000073f8173f020000073bcd00000000007388d7380200000000007348e72c220000072bc10000072b4272b010000072a820000072a020000072943723d6000000000000000723810000000000000000000000000723020000000000722c1000000000071d560000071c8371b84000000000071b41000000000071a0500000000000000000000000007178a0000000000000000000071702000000000000000000000000000000000007144b7140170e960000070d840000070c4570a8700000000000000070984000007094100000000000000000000000007070900000706c1000000000000000706420000000000000000000000000000000000000000703ca703816fe1600000000006fdc10000000000000000000000000000006fd8100000000006f8556f74400000000006f644000006f4c6000006f481000000000000000000006f288000006f24100000000000000000000000000000000000000006ef8b6ea556e9446e8c26e8816e8026e3d16dba16da456d9446d883000006d60a6d5436d4c26d20b6d1046d0046cf436cc4c6cb836cac300000000000000000000000006c9c4000006c9036c54f6c3c600000000006c2c4000006c1c400000000006c046000006bec600000000000000000000000006bdc40000000000000006bcc400000000006bb4600000000000000000000000006b9c66b4d46addc6a8d46a60b000006a54300000000006a5016a01469f820000069f410000069ec269956698c26960b6958269502694436938368d9868acb68a8168a416898368941000006890168843000006839300000683026804b67fc200000000000000067ad467a030000000000679c1679816790200000678c1678810000067841678016725767183000006714100000000000000000000000000000066b580000066b010000066ac166a8166a41669c20000066981664160000066343661c60000000000660c4000000000065f070000065ec10000065e8100000000000000065c8800000000000000065ac7000000000065a810000065a41659830000000000000000000000000659410000065901655cd65056000000000064fc264f4264d8764d410000064c4464c0164b040000064ac164a03649c164942648c264881648410000064783647416401d63fc163f8163ec363e8163e4163e0163d4363c8363c4163c0163bc163b816351a0000000000634c1634816344163401633c100000633426330163243000006320100000631c1631816310262a9a62a0262982629026288262802627c162703626436258362502624826244162383622c361a2300000618476154c6148300000000006120a000000000060e4f0000060d440000060d010000060cc160c81608516078360741606c2606810000000000604886018c60102600c16004200000600015ffc15ff815ff025fe825fe415fe015fdc1000005fd42000005fd015fcc15f94e000005f9015f8c1000005f8815f8025f3535f3015f243000005f201000005f1825f1025ec92000005ec415ec015eb4300000000005e9c65e942000005e901000005e8c15e881000005e8415e8015e7825e7025e2535e2015e1825e1025e0c1000005e04200000000005df0500000000005de825dc885d2e75d2815d2415d0c65d0035cfc15cf0300000000005ce8200000000005ce0200000000005c8d5000005c842000005c7830000000000000005c70200000000005c68200000000005c34d5bd585bcc25bc035bac55ba815ba415ba015b9825b9025b8c15b8815b8415b7c2000005b781000005b741000005b701000005b643000005b601000005b5825b502000005b4c100000000005b481000000000000000000000000000000000005b4025b3c15b381000005b3415af505a9585a9015a843000000000000000000005a8010000000000000005a7c10000000000000005a781000005a741000005a701000005a6c15a0995a0415a00159f8259f0259ec159e8159e020000059dc159d4259d0159cc10000059c0359b825961658a30583d9583425824458201581c15808500000579db579810000000000579415768b00000576415758300000574c30000000000000005740300000573c10000057303572c10000000000000000000057281000005724156f4c5689b56841000000000000000568015650c00000564825638400000562c356281000000000056184561020000000000560c155fc455f810000055f0200000000000000055ec155e810000055e410000055e0155a4f5535c552c2552030000000000551c1000005504654f8354a945484954783000000000054741545480000000000545015438600000541c753b1b53a4353a015394353883537c300000536c452ee052e03000000000052d8252d41529ce5298152884527c35278152741526c2526815248852441523c25208d51fc351f8151f4151f0151c8a51c4151c0151b4351b015149a514025138251302512820000051184510c35100350f4350e8350dc350d8150c840000050c0250b04503dd50246000005020100000501c14ff89000004fd0a4fc824fc414fb444f2e24f281000004f2024f1c14f181000004f0c34f0034ea5700000000004ea014e9c14e9814e9024e8c14e8814e8414e8014e782000004e7024e6c14e6814e5c34e5424e5014e4c14de1b4dc084db430000000000000004d94800000000004d8054d7c14d781000004d6454d4484d4014d3c14d342000004d3014d2c14d0c84d0814d0414cfc24cec4000004ce42000004ce014cdc14cd4200000000004ccc24c8d04c8034c7c14c7814c7024c6c14c642000004c5c24c5814c30a4c28200000000004c2414c2014c1c14bf0b4bec1000004be814bdc34b75a000004b70100000000004b6824b6414b6014b5c14b5814b5414b5014b482000004b4414ad1d000004ab864a9494a88300000000004a6c7000004a681000004a3cb000004a285000004a241000004a2014a1c149ecc49e8149e4149e0149b4b49b010000049ac100000499c4499420000000000498c2498424980100000497824974100000000004960549114490c1490814891e48882487c3486c44860348543484834844100000483050000000000000000000047f4f0000047f0147e04000000000047dc147d81000000000047d4147d0147cc14790f472d9472814720247143470c24700346f4346f010000046e4346e0146dc146d4246cc246c4246c01000000000000000000004698a4649400000464024638246302462c1462814624146183461414610100000460c10000046081460414600145c100000045bc145ac44531f45243451c244ecc44dc444d81448d344842447440000044701000004444b00000443c2000004408d440410000043ec60000043e420000043e0143dc143a0f43982439414390100000438c14378543702436c1436424360143582435024348243441433830000043302432c10000000000000000000000000000004304a42a974294500000428c24288142802427c142742427014238e4230242204421c142103420c142081420414200141f8241b51411e641103410c1410030000040f0440ec140e810000040e4140e0140acd40a4240a0140943000004090140843402580000040201401434010100000400c13fc913fc0200000000003fbc1000003fb813f79000000000003f6063f5c1000003f5813f24d3f2013f1c100000000000000000000000003ee8d3ee413ed833ed023ec82000003ec023ebc1000003eb42000003e4da3e442000003e24800000000003e1c23e181000003df49000003dec23de81000003de41000000000000000000003dcc6000003dc813da0a0000000000000000000000000000003d84700000000003d7c23d1d83d1813d141000003d0053cf823cf023cec13ce813ce413cd83000003ccc33c90f000003c8433c801000003c7c13c7423c7013c6c1000003c6810000000000000003c641000003c60100000000003c4473c4013c10c000003c0c1000000000000000000003be0b3bd8200000000003bd413bc440000000000000003bbc23bb81000003ba453ba013b9c13b903000003b8c13b88100000000003b802000003b782000000000000000000003b741000003b4ca3b4423b0113a8203a6083a504000003a4c13a4813a4413a4013a0cd3a081000003a00239fc139f8100000000000000039f4139cca000000000039bc40000039b810000039ac339a8139a02399c1000003998100000399413955038d60389ce3888538355000000000038301382c10000038281000003824137d5437c4437c0137bc10000037989000000000000000377c7000003764637154000003710100000000003708236a590000000000000000000036a01365d13658100000365410000000000000000000000000363090000035e530000035e010000000000000000000035dc1000000000035d420000035d010000035cc100000357d40000000000000000000000000357810000000000357410000035254000000000000000350c60000000000000000000034f07000000000034ec100000000000000034c8900000000000000034716346c1000003468100000346413460100000000000000034486340cf34081340020000033fc1000000000033d4a0000033d010000033cc1000000000033c810000033c020000000000000000000033a080000033982334163338200000333023304b32fc20000032d4a0000032d010000032cc100000000000000032ac8000000000032a4200000000000000000000000000000032a013270c0000000000000000000000000326c10000032507000003248232441323c23238132341000003230100000322c10000000000000003220331fc93195a3121d311c131181311413110130f4730f0130e820000030dc330d8130d020000030c8230c4130c0130b040000030a8230a410000030a0100000309c1307c8303d0301893008400000000002fe880000000000000002fcc7000002fa8900000000000000000000000002fa412f70d00000000002f6822f4c7000002f4812f3c300000000002f1c8000002f181000002f141000002f00500000000002ef432edc600000000002ed8100000000002ed412e8542e7c22e781000002e54900000000000000000000000002e5012e1cd000000000000000000002df0b2dec12de812dd06000002dcc10000000000000002dc81000002da8800000000002d9842d9412d9012d8822d8022d7c10000000000000002d6852d6412d5c200000000002d5032d18e000002d1412d1012d0c100000000002d081000002d0412d0012cfc12cf812cf41000000000000000000000000000000000000000000000000002cd09000002ccc12c852000002c80100000000002c782000002c74100000000002c6830000000000000002c488000002c441000002c40100000000002c3c100000000000000000000000002c381000002c20600000000000000000000000002c1c1000002c1812be0e2bd8200000000002bd41000002bd012bc042bb8200000000002bb41000002bb012ba042b9c12b9812b9412b9012b8822b8412b801000000000000000000002b7c12b607000002b5c12b581000000000000000000000000000000000002b2cb000000000000000000002b242000002b20100000000002b143000002b1012ac532a51d00000000002a4c12a4812a4412a4012a3c12a3812a3412a2c22a2812a241000002a1c22a181000002a10200000000000000000000000002a0c100000000000000029b560000029b012945b2920929143000000000028f48000000000028dc6000000000028bc828b8128b4128b0128ac12884a28801287c128781000000000028741287010000028310282c12828100000000002824128201281c12800727fc10000027f810000027f4127f0127ec127b4e0000027ac227a8127a0200000279c100000279812794127901278c1274d02748100000274410000027401273c1000002738126fcf26e8500000000000000026c8800000000000000000000000000000026a88000000000026a4100000000000000000000267ca2615a0000000000000000000026044000000000000000260010000025fc10000025f8125d492561d24c672488f24706000002458624094000002400223e4723dc223d8123d0223c4323b8323ac30000023a8123a022361000000235c122fd80000022e4622cc60000022b46229c622981228450000000000227440000022683000002230e222c100000221c422103220c12200300000000000000021f0421e820000021a51219c221981218c3216c821642000002150521404213c121381211c700000211032108220fc320ec40000020e81209d32094200000208c22045200000203830000020302202c10000020185201412004400000000001fec61fe81000001fe021fd041fc821fc411fbc21fb031f653000001f4c61f403000001f3c1000001f34200000000001f2c2000001f242000001f1831ed5100000000001ed01000001ecc100000000001ec810000000000000001e6981e4c7000001e481000001e40200000000001e2c500000000000000000000000001e0c800000000000000000000000001de891d8591d8011d7431d6c21d6421d5c200000000001d54200000000000000000000000001d501000000000000000000001d2c90000000000000001d24200000000001d1c2000001d1811d14100000000001d101000001ce0c1c89600000000001c58c1c30a00000000001c108000001c0c11bf85000001bf41000001bd871bc8400000000001bc41000001ba481ba011b9c11b9421b90100000000001b8c11b8811b8410000000000000001b80100000000001b6861b34d000001b2c20000000000000001b2810000000000000001b1060000000000000001b082000001b0411b001000001af8200000000001ae4500000000001ab4c00000000001aa8300000000001aa411a9c21a31b19a24194d5190d018ec818d85187981858817f1a17ec100000000000000017b8d17b02175961738817341000001730100000000001710816d8e16d4116c44000000000016c01000001698a1631a162c1162811624100000000000000016183000001614115d5015d0115cc10000015c81000000000015bc3154dc151cc14ecc0000014ad014a8114a4114a01149c11490300000148821484100000147c2142d4000001428113f0e000000000013e820000013e410000013c48000000000013c011381000000137c100000135c81320f13008000000000000000000000000012f820000000000000000000012ccb12717126c100000126811260211e2011d820000011a0e119c11190300000118c1117c4114cc114811144100000000001140100000113c11104e10a1910904000001058e00000000001024d0fb1d0f986000000f8060f7c1000000f7810000000000000000f6450f34c00000000000f2830000000000000000ef4d0ef01000000eec100000000000ed070e814000000e782000000e702000000e6820e6410e5c20e542000000e4c2000000e3c40e3420dd580dd01000000dcc1000000dc81000000dc02000000dbc10000000000000000d94a000000000000000000000d9010d804000000d7c1000000d74200000000000d1970d0450cec6000000ce810cdc30ccc4000000cc810cbc3000000cb810c9c7000000c981000000c94100000000000c8050000000000000000c7c1000000c78100000000000c44d000000c2c6000000c2810000000000000000c106000000c0c10c0810000000000000000c04100000000000bd8b000000bd4100000000000bcc200000000000bc030b5d9000000b4070b208000000b1c10b00700000000000ae47000000ac09000000abc1000000ab81000000000000000000000a988000000a94100000000000000000000000000000000000000000a60d00000000000000000000000000a38a00000000000a3020000000000000000000000000000000a2c1000000a281000000a00a09fc109f4209f0109ec109e81000000000009e4109b0d0000009ac1000000000009a4200000000000000000000099050000000000000000000000000098c10000000000000000988100000000000954d08f1908e0408d0408c0408b4308a830000008a02089c108942089010884308801087c108781000000000008741087010838e082c3082810818400000000000000000000081410000007eca0000007e4207d4407d010000007cc107c4207c010000007bc10000007b0307ac107a8100000000000000007a4107a01079820000007941000000000000000000000000000000000000778700000073cf000000734200000072c2000000728106aa000000068c70668900000066410000000000064c6064810000000000062880000006241000000000000000000000000005fca0000005f42000000000005f01000000000005ec10000005c4a05bc200000000000000005a4605a01059820594105901000000000000000058c1000000584200000000000580100000000000000000000056860534d00000052c20000000000000000000005281000000000000000000000524104ece0491700000000000458e00000043c70000004381040cb0000003e890000003e4100000000000000003c09000000000000000000000398a0000003941000000000000000000000000000000000000364c000000000000000000000338b0000003302000000000000000000000000000000032c1000000300b0000002ec5000000000002dc4000000000002d8102d410000002cc202c420000002c010298a02941028c2028810284102801027c10278100000000000274102701026820264102601025c10000002581000000254100000000000000000000000000250100000022c901ed000000000000000001dc40000000000000000000000000000000000000000000000000000000019d00139900ae30006a00001 0x798cf4db7f2f44598c94d97f292c398c342198c32a519c04d370c042170c02a141e01d119c011034c00839c6c4c39c4c4c19b664c19cc05419c2c4c19b464c19c604839c2f4419c2c3839be03e19be032519a029141c01d119a011034800819be94019b264019c925019c494119c0940798a935b7fc92c19b0640398a32a19bc04a19ac0415198035370a02a141a01d119801103460081998f585986f4cb986c587980c4c9986958598094c19863403980334198032819b4f44797e629b7ec620397e31e19b203e1416035519202936fc01e1192011033e00839b694139b0940797c935b7ea92c19b664119b0640597c63597ea620397c32a197c31e141404d19aa041519003536fa02a16fa01e1190011033c008141664039acc4c19ac94c141465819aa64c7978c41b7eec38597894197ee92c3978336197832a39a603619a602a19cf25039cac4f39bac4eb990c4d3908c4c7976c41b7e8c3819ca94f19ba94e999094d190894c597694119b893797e892c19ae64e97d664d975864cd7d2641b284637af0a635928462b8f0a629847a6203976336197632a97d231e19a804f125604d19a4048518404137ce03736f803617ce02b16f802a14b601f946001e140a01d1184011063c00903340081998c585974c4cb974c40d974958596e94c99889403974358198834c396e340199e648199b250199664057ff2501998f4e1994f44b974c4e997494ed6f664e9248641199263eb17a635917a6298326620198634e979031e4f1804d378e035178e029940601e140201d11780110324008583cf447966c42f966c41b83cc3899729429984936d6f4642afa46359176629832262019843421972336978c31e4fa404136f4036178c029940001e140001d11760110322008197e3401982634197a03c1982940197e940197a92c198d250198ac4e3974c4d1988c41b7f0c381986936198492c1980636197c34ed7cc341af0c3359240329917231d8316314116c04d1978048519604136ec036118c029178601d93fc01213ee01103040081970940583b2503974f4e3972f44396ec4e197494e197292c196e64ed6f234eb242341b1743359242329917431d83183144fa204d116a0413784035316a029178401d93fe01213ec01103020084f9a058583925019a0f4f7964f4ef964f4db838f44999cc4f9990c4e199cc431990c42198ec38996c94e9976942d7ca64fd6ea64eb2a0643af98641996a637923c635916062986386218300620197634e196c342978231e52a004f4f9804d37ca04336ea042196a037123c035178202914b401f93ea01e13ea01d131001b1160011063800903000081967250190694d1944941190093518e292cf24e64df794641f17e6358e3262982f8620725004d7180041779603593e801e13ac01d0288008195e93c1962048195c628195c940195ec4c195a628195802878f4f4578def441960943195693f18f492d18de92c78c0643ee2464118c062b8e2462982f6620788a043787803f188a02b187802714b201f93e601e13aa01d06220090286008f9526481952048f94e628194e028f8f2f45f8daf441950943194c93f18f292d18da92cf888643f87663f18bc62b8e2a62918aa627e61e621e280620f8bc0436e2a041f8aa03f188802b187602714b001ff3a601e13a601d130e01b061e00902800081948034194003caf523341940c41b818c3818f092caf5063518b462982e2620193e036193c01e19472501906c4d1944c41b816c3818fe93618ee92cd7c464dd7c2641af4e63518b262982e0620529a04d194204a193a048529804136c80361882029187402593de01e13a201d0274008191804819360281932640192e01c592e640192e01cb7fac385930941af1663582de620193032a36c6036192c02a93dc01e13a001d02700081928048af106281924048191e034191c028191001caf1432819100281918f44b7f892caf1262982dc620191602a1914029191201e190e01d190c0081934f45192af441926943b7f692c1922643b28662baf0e62982da6201920043191a03f190a03e37bc02b36c202a14ae01f93d801e139c01d061a009026a00819046404f8c04018ec92c4f8a04118fa01d026800858312501906f4e1902f441900c4e18fe94e18ea92cd6e864eb29064118fc63e18f863cb28e63518b062982e46204f8804d37b6035188002993e201e139801d026600818f003c18ec6305836f4418f4c4218f2c41b820c3818ee94218ea936d6e6642af5e63518ae62982d86204f9604136c0036187e02993d601e139601d026400818e4935b81e92caf5c62982ce620529e03536be02a93d401e139401d026000818e4c4018e0f44ee2864118d863582cc62093d201e139201d025c00818dcf4418d6635e2826206e30041f3a801e139001d025a0085834c3818d893618d6935b81c92cd7c8636af5a62982ea6204f9403536bc02a93ce01e14ac01d0256008af58628af5693418d263418d031c18ce01c4f920344f9034018ca04018c802818c601c18e6c415832c3818e293718de93618da935b81a92c18d464118cc63fd7c6637d6e2636b29262baf54629863262182c862018c403f529c0374f8e03537ba02b36ba02a14aa01f93cc01e138c01d130c01b06180090254008ee2664c18bec48af2e64caf3463418b8f4caf32634916434caf2c634af2a63418b4048b28c634af30634582d25018c0f4e18bcf4db80af44d7c4c4e18bac49b290c4218b6c3818b294e18b094218ae92cd7c064eb28a642af36641af1e64086266204f8404d369e04214a8035187c029187202593b001e14a401d021600818a664c18a4640189601c18a6c41b808c384f80041369c03614a201d021400818a6f4c18a4c4c369a040369803418a0c41189ec384f82041189c03614a001d02120084f8064c4f7e04c1896c41b806c381894341369a336189231418aaf4db804f4418a864c18a2642189a6404f7c04d3696042149e029189801d189001c0210008188cc486e2c04c4f6c04c4f700404f6a04c4f6e040af286404f6804c582b250188af4e1888f4db812f44529ac4e1886c3d1884c38188294e1880942187e92cd6d864eaf4a64114a8635187c62982a0620529604e4f7204d4f6204c37b4042149c01e136c01d060c008185c04c1870040184e028186204c1860040184c0281856034184a028af24940149a328186604c1854040185cc4c1870c40d6d464cd6d2640af26634149801c186cf44186ac421862c41b810c381868642af486351866629829c62037b2036149601e1862f4c1860c4c5828f44185cc42185ac411858c381856942d6d6642af466351854629829e620149401eaf46940af446405826f44184ec42184cc41b80ec38184a942d6d46421848635184662037b003658252501878f4e1876f4db80cf441874c4ed6d094eaf429411872935829a92c37ae342149232a186e04e186404c185e0421852040185002a18440285822f441964c431954c42194ac41b802c381938943190894218f693718e892d18c292cd7be643d6cc642b288637af1c63518ac62b8dc4629188e6278624621829262052940434f6004137ac0373688036187a02b1842027149001f93ae01e136a01d130801b060a00901ea008b7dec38180063797de620b27c337aef2335927c31f8ef231d8476314377c0373534036177c01f153401e148c013945e012134e01105d800900ca008183cf4417fe941183a93537e692c17f062ad24a341d792335af06329d17c31dc32e31452520415182035353202a177001dd408012134c01100c2008b7e492caefc329183431dc2ca314353002ad3d0012134a01100be008aefa31c182ef48aef831c1828028182601c1836c391832c381830637b7e2620182c337ce1a335b27e31faef631dc2f4314182a0371824033377a01f352e01e148a013d3e4012134801105d400900ba00837e4c38181e936af04335c258314352c036181c029d38e012134601100b4008181833caf023281814f48af003281810334180e0101808034180601c1820c39181ac38181693717f693537e292c1812337180c333b28032baefe329c61c315c27c314180a0374e340351804033377802b352a02a1488013d3a40121344011130600f05ce00900b000817ec03417fac3817f8332c26c314d39e012134201100ae00817f4c4817ec9401800f4417fec4217fcc4117f6c4017f2c3837f094217f0642d706342925a33517ee330b194329919431d83443144f1a04117ea036376e029176e01d9418012134001100ac00817e4c3880a23146e22035933c012133a01100a000817e092cd52832a80a63144ef4029933e0121338011009e00897de92c17e662b97e262a17e262917de620d77632bd52032ab28231faf0831d85ca315809c314528202b4f08029377601f352001e148601393360121336011130400f05ca009009c008183ec3838389373822936380293537dc92c18386371822636180263517e862b17dc620d7d8337d75c336b27a32baef0329927a31f8ef031d866a315847431452a20374fa6035376c02b34c002a176c01f14c001e1482013945c012131e011130200f05b200900040085777250524ac4e4e1ac4c579294ef4e864e9236635915e629a078620124a3350e1a3341792329b4e831d1776314504004e48f604c147e01e104001208f601048b004c08b00105772f4457b8c425788942d594642aeee635915062981c262017b83351788329959431d1772314503a04248aa040147c01e103a01208aa010576f250578ef4e57ccc4e524094ed58864e914c641b18e635918a6298168620178e34117cc3351240329958831d176e314503604e489204c147a01e10360120892010579ac58179a3344854058085401017bcf581248c58518cc4c1790958578694c118c33417863281030058502204c1022010489604c10200104e32c58178e94c17cc940316a33417843284908058102e04c3768040101e0104e2894c490004c17c804048fe04c48fc04c4e2664c577925017c6f44524e94e4e2494c17c4942579464e17c2642d5ae34e9234329915c31d81e4314504204e48fa04c17c0042080604014740124e30c4c490604c48ac040490404c4e2c94c17b204c17b001c577b25017bcf4e17baf445250c4e57a8c4d4e2ac4c17b8c38579694e17b6942d5ac64eadee6419232635915a62981e2620504404e493a04d490204c17b404217ae03e147201e131a01d130001a05a400857a2c5848f405817a093448e603417a6c4c179e940092064c48e204017a0940579ef44179e92caeec335915431d81d63141470012485604c577525017a8f4e17a4c3817a294e179c94c578a64ed59834eaeea341179a329915231d81d4314503c04e48e004c146e012480c04c48a404c489804c48a804048a204048a604c176a03457712501796f4e1794f4d1792f441790c4e178ec42178cc38524294e178a94d178892cd58664eaee8641914a63591686298164620178634e1784342178031e503804e493204d489c04c1768042146c01e131801d05a2008a88e340488e04c146a0104deef58adee94c914a934a88c64c902c640901c634114a3401780334488c058102c028146801c12fe018101c01048160404e2294048f80400634f4848ae034489a040177cf44177ac421778c411776c38525294217749414e34940177292c1770642176e636d5a8342aee63359230329915831d81e03145046042493c041490a04017660361466012131601112fc00e0596008480cf4c176a0344816c4068166405767250502ef4e4806f4c7768c4e702e94e680694c576864ed59234eb22a341b14e335922a329914e31d81aa314102e04108060403768035302e0292806028176801d95920111766008576d25057caf4f57acf4e57bef4d17d8f4457aac4f523cc4e5798c4d4dc4c4c17d6c4217d4c38578294e17d2942577e64fd58064eb278643aee064117d0637922863591426298602621816262017ce34f17ca34317be34217ac34117aa3371798336123c3350dc43341782329177e31f958031d176c314504804f4ff604e490c04d476e04c1764042148001f146401e131401d12fa01a10480130ff6012090c011076e01005940085524c389140329a5c031415240085522c3855aa337f4e6336913e329176031da5be315a072314170803715aa013b4e601115220085520f44567e943564e941175e930174492c55a8343f4cc342172e32b920e329913c31da5bc315a05e3141706043167e02b164e02a15a8013b4cc01115200085511250567af4e5646f4c56f0c4e567094e55ca94cd57834eb26e341b26a3351726329911c31d8124314167a041164604016f0035167002915ca02895780111510008911231c550af4455a4642a714635175662055a2342a7143359116329911032885f231415a401d15a2011150a008956e010550cf4417046421752620d57234217203359118329175031e15a431d811e314170204215a001295680105508f44574e642559e343d566342171e335910e329175431d85f0315811c3141700043174e01d159e013956601115080085500f4456aec42566e94255c6940d54c342aede335171c32990d831d80f231416ae035166e02915c6028954c011150000854f0c38f4e433690d631da070314b4e401114f000854ee92c56a462ad53a32aaedc31d80de31416a401d953a01114ee00854ecc3856a2936559c336aed63298d5c31d8d5631c812831416a2029159c01114ec008173e334173c32854fa92c56ac62a1738314d54a02aaeda01d80ea00854f8c3856aa936d548336aed832990d431d80e8314173601c5734c3e54eac381748941174694056ee93756a093656da935174492c17426421740341173a33f559a337d538336b27632baed432990cc31d85ea31580dc314173403e16fe03716ee02b16da02a16a0029159a013953801114ea0081730c3c172ac4c1722930147864c172494054caf441722c38572064290a4329a71431d85e8314172001d14ca00854c92505692f4e56cef4d172ef445596c4eb26ec42172cc3d1728c38566c94e55b294d1726942171e93c171c92c559034eb268342aeac34190a231d85e631416ce0421692041159603515b202a166c029159001114c800854c4f44568ec42558c342909431c168e035158c01114c4008908e628168e340168c04054c6f445690c42558e3421714035171200854c3250568af4e558a64e908c628571634e571034c171834090be328168a041158a01d1716011171001014c200816fc3401708930170464c5702640170201c16a894016fc940170d250170ac4e16f6c4d16c2c4c56ecc411706c38167c94d5668941170093116fe92c16fa34e5588341aebc33591fe329912a31d814631416ec036166802a158801255d094c553325016f6f4e16f4f4416f2c4e566294d167a94116f093516ee92c557e34eb23e341b170335920c329913a31d815831416ec04e166602a1586012552cf44565864116e463516dc620557c042920a01d91380118156008565664c16e003c54f2c3816dc92cd54603690d201180e6008913601016d604c16d402816d201c552af4416e8c4316e6c3916e2c385682643565464116de637164663516da62055ac043557a04216d803716d003316ce01f920801d91340118600009815200816ca94816c6f4416c493e16a892c9200329912c31d81483145530f4416bec42566094116a692cd57c34216bc3359206329913231d814e314565c94c16b833c16b464c16b231c55c894016ac6348d5a31c16aac3e54f4c3816a893616a692c16a464216a2341d544336adec32990d031d80e4314913031c169c34c169a33416983281694c3c909231c909031c90a0628169034c168e34090c2328168c010552ef4416c8c4316c2c4216c0c3916bac385684943565a94116b693716b093316ae92d16a092c55ae343d57a342169e337addc3351696333169232b9202329168a327912e31d85fc315814a3141686c485618c401680c3c561494c55d494c561cc4c56209341676c4c561e940102864c166a040166a640561a64c551f2501684f4e1682f4d167ef44167cc4e167ac421678c3d1674c38167294e562294d560e94c1670942166e92cd56434eaed03411596335166c329910c31d8118314166804e1666042158201215d464c161a64015d06341660f44165e93d162e92c165c64215c8620ede8041910401181100081658f44162c92c165664215d26409106011811200816069405518c3816169361604934f4e2036910a01da06a0085516f4416529311650930162a92c16146421602640f4e00429108011a064008160064015fc64015fa64c164a03c55d2640d56203415f8940910001c551af44163cc38161294215f69401644342d56004290fe01d1642011810c00815f463415f2934163a640163a62415f0334163ec4c163c93015ee640163834c15ea628162833415e8634160c62915e462814fe620079633415ce640079433415dc6340792340162863415da328551cc38163494216329411630940162e936162c935162a92c1610636160a63515d863415cc62a14fc6201626342078a340d55e036aece02990fc01181080081620934161893c16166240790340161ef4415d4941161c93e161a935161492c1600635161262516106205584035aec802990f80118102008160c940078e340560af44160a92caeca03515b401d90f6011810000855de92c90f401da06800855dcc38560693256049301606625160462415dc62090f2011a06600815fc03090f001c55e0c3815f292c90ee01d15f801180fc00815f494015f262415f034015e693455e662815e662015e263415de62415ec92c15ea63615e863515e463415ce62915e062615dc62015da336aec601d90ec01180fa00855eec3955d8c3855fa93715d293555f6932160292c160063715fe63315fa62b55d262a15f662515ee62115d862055c203755be033b27402baec402915c201f15be01b90ea01185ee00980f800815ce62015ce9345512f4415d4c4215d2c4015d094215cc620d558042b26c02990fa01181060085502c3815c893614fc620d54e036aecc02990da01180f400815c493c15c264c90e431c15ba03490e801c90e201015ba64090e001015be94c90de31c15bc04c15b804090e601c15b464c5514f441662c43165ac421654c41164ec38164c943164893716469361640931163692d162492c1622643160e642160864115d664015ca63615c662055a6043d556042b272037aebe03515c002b15b602715b201f90dc01185ec00980f6008a80a34c90143289016328901a33415aac3c9018328ade8640a888340900032815840349006328900402815a4628900233415a232815a0028adec634159c34ca88a3348ffe328900e328a884334900c31ca80ac4ce80a334158e34c158c3408ffc328a87e034900801c900a01ca882034158494ca88004054e925015aef4e15acf4d15a8f4415a6c4d159ec3d159ac38b23e6421598641addc64015966361594620159234eb034342a930341a87c3401590336904c335158a332904a3298ff8328859e314158804e15860421582036157cf44954692c15443141558334156a3341576328956a028156c01cb4d4c38156e92c156a6319540620b4d2f441574c3d953ec381572342157033615683281562634a77e034155cc3c54e0f441560c3d155ec38155a941954292c1558342154e314955234c1552340154e334154a028154001054e4c38154893e15469361544935b4ce92c1542635153e625153c620153a04254ccf44157ec43957ac42157ac41b4ccc389564943955694195789379566931954c92d953892c1578343156633d15643371556335155432b1550327154c31515383141528c38150e63114f6620aeb603591f401d9120011813c0081530c3814f4620ede403591f601d9122011813e008152cc3814f262091f801d912401181400081526630152692c14dc02a912801d1524011a0620081528c381516635152262414f062014da03691fa01d9126011a06000847983281518930151cc38151a932151692c151262a1502620aeb8029d102011c10e008151264014d4028911401c150ec38150c33614d203614ca029911a01d150a01181200081504634059c3401504c3c1506f48150263414fe634078c33414fa3288d5801014fcc3d14f893214f692c14f462a14f262914f062014ee33614ec03514ce02aaeba01d90ce01180e2008ede4940e886028d012010f4dc62014d831914d031414e2c3c14de930f4dcc3c14dc31814d602814d663014d8c3c14d402814d093c14e6c3c14e4c3814e063614da62014d231914ce31414ca6309098010909e31c14c604014c403490c001c1534c381532937152e936152a935152092c151e6371514635151062b1508625150062114ea62014e803714cc036b27002baeb402914c801f91f201d14c201b911e01185fa009813a00854c0f4456eac435688c4256ccc41175cc38566494355b0941175a9371758936174c931174a92d173292c55803435536342b266337aeaa335171a32b91ca329170e327908a31d85e431580da31416f804316ea03716cc0361688035166402b15b002a1580013153601114c0008947831c54baf4d5484f44b4bac4d74a6c42f4a6c41b484c3894ba94d54a6942d4a6941948492cd476642afe4636a7606358fe462a876062983b462014ba34db4a633634a633594a632a14a6329947631d14843144fe404247600413476036147602a943a01e143a01d0fe4012076001103b400834aef5814aec58518a94cd47a64c118a328947a31c0fde0584fd004c0fd001091689348fdc6408fcc6341168328946c31c0fdc040146c0340fcc01014ac64c149a02414a264c14a064014980401498328149a634149604c1494040548b25014b2f4e14b0f4db488f4414aec4e14aac38523494eb23294214a893614a692cd47464eafec642a76864114a46368758635149e63285846204fee04e476a04d3472042149c03614920320582008148cf44348ac423488c413486c38148a9421488941148692c5236642b230636923062a1484620d47e342afea336a7663358fea32a876632985923144ff0042476c0413466036146602a057e0084758f58075834047340580734010147864c147094c146a010146a02854672505472f4e5474f4d147ef444fdcc4e546ec4d147cc38546c94e147a942502c64eb22a6421476620546834eafe2342a75e3418ff4329858031414740421472041146e0360fdc035146c029102c01d14680111466008548325074b4f4f7490f4ef490f4db482f4454b4c4f5490c4ed490c4d94b6c439482c38548e94f522894eb48e943b228942948e937922893614bc92d14b892cd48064fd46464eaff2643afca642a7326418ff26378fca6368732635857c62014b634f34b4343b490342349034114b433794903361490335148e32b1228329948031f946431d14823144ff204f4fca04e473204d34800433464042148003714640360ff20130fca0120732011057c00853412505402f4e53d8f4c73fcc4e53fc94e51fe64e1456641344e635144e6291436620140234113d834033fc33513fc32911fe31d13403145338c3851f4636143462011f431d13383145336c38740893773a493673e4935145e92c536263751f2636345862b144462114326201418337340832b33e432a33a4329136231f11f231d13363144fc2037471c0350fc2013071c011057a008145ac3c1452c4c8fd604c144c634144c63453312507388f4e73caf4d1458f44535ec4e1456c421454c3d1450c3853f494e144e942535864e144a642144262033ca3423388341135e33513f4329135831d1330314471004d0710011057600811e031c5440f4d532ef443446c4d737ec4273c0c413444c38144694d537e94253c0941144492c53566423442636144262a144034d33c0336337e33513c032a137e329135631d132e314143e04e470e041070e0110574008142804053b8c4013b8334542e941532492c737662a73ba6291434620142e34133ba31e337631d13243141426042470402907040118018008140ec41532cc38737c93673be935342e92c537c63653be635142e62033f232a13f231e470c0350fbe011838e00847020340702010532292c3428635737062a73b462934266201428335537032a53b4329142631433b401e337001d13b401213700111322008143af455430c43542cc415320c38343894373f0937736e93673b2935343292c143864353f0637536e63653b2635143662b14326201430343142c341140c33733f032b33b232a336e32913f031f13b231e136e31d1320314142a04314240424fbc0374700035331c02b131c01f0fbc0130700011838c0081420630141c9401416640339e9403416940141664034126401412634140ef4c33749401374640141f250341ac4e3406c4d339cc4c73eec413418c38141a94e140694d139c94c53ee941141892c141464e14106495354641140c62033ee33613ee32a135431e0fba04d4fb40410fb40110572008140463c13fa64c13f864013f234c534d25073acf4e73e8f4d1408f441406c4e1402c421400c3813fe94e13fc942520c64e135e63513f663113f462913f062013ee34e13ec342135231e472e04d0fb803513180290fb2011057000873d2f4413d292c13bc314733af4413d092c71f634213ba31413e033c5342f4413dcc38520034213da33213b83145346c3813d494173a893613d293513d092c520633613b631413ce0414726035056e00813c634c13c434013bec415326c38737893613bc93513ba92c13b862a13b662013b4042470603506f201d8202008472404c5344f4413e8c4373a6c4213e6c4113e4c3813e294313de93713d893613d692d13cc92c5364343520234213ca33713c832b13c232713c031513b23144fc4043472204113b002b06f0029056c0087392f44139292c137a620056a00813a8f44139092c137862066f80410568008733cf44139e942138e92c71f86421376620671e041056600813a0f44139e92c13746200564008139a63c1394c41534ac3813929361390935138e92c520a6361372620472c0350562008138a93c138464c1382640137cc415328c38137a9361378935137692c13746361372620137004247080350204008472a04c5348f4413acc4313aac4213a6c4113a4c3813a2943139c9421398937139692d138c92c536864352086421388637138662b1380627137e621136e6204fc60434728041331a037136c02b0560008136694811e034c53332503368f4e3364f4d3362f441368c4e1364c4d1362c381360949335e942135e936135c92c135a64e335864213586361356620135434e33523421352336471a04d06ee011055e008333ec38133e620132a314055c008134ac38333c6201328314055a0081346c381342935333a92c132631446fa03505580081342c40133e92c133c62a133a629133862051fa32a1324314472002905560081334f48132c935132a92c332862a33266293324620132832a132632913243141322036470a029001a008134ec38334c93733489363344935333692c134c63713486361344635134062b13366201332337520e336333032b133031f132e31513203144fc80374730035331602b131601f055400846f294006f2328467a040067a01046f8c4c468804c468004c46fa940468a0405317250531af4e4fb8c4e46f0c4c531894e504c64e131c620131a3410fb833506f03341318329104c31d13163144fac04e467004c0fac0120670010531ef4473eac43736ac4273aec41345cc3853ea943536a94253ae9411460937145c92c535064351ca6423448637144862b143c6211422620140a34333ea33733ae336336a33513ea32b13ae32a136a329135031f11ca31d131e3144faa043466e0413314037131402b0faa013066e011055200852e0058b2e004c12f404092f203412f201c72c804cf2f004092c803412f001c52de040b2da03412ec01c130ef4db306f44130cc38330034252dc04cb2f8042b2d8040130a03692c203412ea01c52ca040b2d4034d2ee02852d6034b2d60283306c413304c381306941130492c32fc33612fc32a52e2040b2f6036b2d203492f602a92d202852b004cb2c404090c202812e801052ae04cb2ae0408ffc0280ffc01052b2040b2d003490c001c52fd2505300f4e52fe64e130034112fe31d12fc31452e604e52a804cb2ce04090be02812e601212a8010b2c864032f034010c2328b2ca63432ee33410c032812f0c4112eec3812ec92c32e8036b2c434012e80400ffc01c32f8f4d32f6f4412f8c4d12f6c3832f4642b2c264012f463692c263432f234232ea34012f233612ea33410be32832e604212e603632d6f4412d692c32ca34212ca32a32b204212b202a12def4432d492c32c832a32b002a12daf4432c033510c231d12b831412d6c3812d493612d063632be32910c031d12b631432d092c12d062032c432a12c431e32ae02a12ae01e12caf4412c8c4212c692c12c434212c0c4112bec3812bc92c32ac03632b893532b692c12b863512b662032aa02a12aa01e12b2f4412b0c4212ae34212ac0350ffc01112aa00812e2f4432e0c4332dcc4232d8c4132d2c3812e094312dc94212d894112d292c12ce64232cc33732c233632ba33512cc32b12c232a12ba32910be31d12b431432a803612a802a53032507310f4f7308f4ef308f4db302f445310c4f5308c4ed308c4d9302c38d2fa94e3310643b308642330864113106379308636130863592fa629130262032fa34212fa33652e404e52a604cb2e4042b2a604092e403692a603412e401e12a601c32832501282c38aea294d8ea2935843e92c325264e1252636123662a1224629120e62811b2620318234e1182336115e32a113c328304604e10460360ff002a0fc8029054e0081248658516c64c1242634120c628117a358119634c1174334113a328103e058506804c1038034120a628129e3341138328113601c129d2503280c38cdda94daea4935c2b492c129a64e3250636123462a1222629120862811ae620129834e3180336115c32a1134328129604e30440360fee02a0fc6029054c00812066281132328128c040128c040113001c12932501286f4d327ef44aea6941c22892c129064e324e642123262a1220629120262811ac620128e34e317e342115a32a112e328128a04e4c1804d4b3a04c30420420fec02a0fc4029054a0081200628112c32812872583240640124063411fe628117834c31723401172334112a3284bee0583036040103603411fa628112632811f8628112432811f662811223286b5804c11f462811203284be80401282f441280c42127ec41127cc381270942aea8935805a92c125a642324a636123062a121e62911f262811aa6201194342317c336115832a111e32810820424c2e0414be604030400360fea02a0fc20290548008eddaf58cddac58e876940c876934514c64c122a628118e34c114e3280fe8058506404c0fe2028505404c50580281274940126c3405056034505e034505a028326c940126c640505c03412772503272c4e3270c38127294e127092c126e64e323e636123e62a11a0620126a34e3170336117032a126804e0fc004d508604150500403034036103402a0546008926434c1264340ab7694c126263c91566348fe66281156340116e33490323284b760580fe604010320340fe0028121862810ca328125d2503248c4d716cc41325ac38124894d516c941125a92c125864e514c641ae9c6358e9c6298438620316c336116c32a114c31e3030036103002a0fde01e0fba01d0540008121662810c83284c00058481204c48ec040124cc3c48ea04c48f004c48f2040489404c501004012532501250f4e124ef4d124af441248c4e1246c3d1244c38124294e1240942123e64eae9e641915662981d8620118c34e316a342114a31e503e04e493804d48e804c302e0420fdc01e0fb801d053e00811c862410a23284be4058123893c12372503234f4e3232f4d3230f441234c4e1232c4d1230c38122e949122c92c122a64eafe6642a7626418fe663687626358590620118a34e316834211683364fe804e476404d302c042102c0360756011053c008122693c4b5204c4bda0404bd80280fbe34c4be20404bde04c12252503222f4e3220f4d321ef441222c4e1220c4d121ec38121c949121a92c121864e3216642121663611b8620118834e31663421166336108004e4c2c04d4bd604c302a042102a036053a00831fcc3811fc92c053800831faf4411fa92c1212631121063011da6200536008120af4431f892c11d862005340081206f441200c4131f6c38120463d11d662046f404105320081200f4c11fc62411fac3811f893611f693511f492c11ee63111d46204716035053000831eef4411eec3811e492c31ec64211ec636471401d052e00811e234011e233011e6f4c11e463c11e034c11d003411d003411dcc4211dac3831d893631d693531d492c11d863611d663511d462011d234211ce0424718035841001100f0008120ef44320cc433208c423202c4131f2c38120c9431208942120294111fe93711f292c11f064311ea63d31e863711e862b11de62111cc6204fc00434712041304c037104c02b06e0011052c00811c604c0fda02811483284bd404c11c8934114663411c435831c234c11c23404bd20580fd80344c0e040866062811be3284c0c04c11bc0284be004011ba95411b862810bc3284c0a04c10b831c11643284c08040102802810b631c10b431c4b5e04010b231c4bec0340fd601c4c0603411a631c4c0404011a401c506203411b4f4d11b2f4431b0c4d31aec4231acc4131aac3811b094d11ae94211ac94111aa92c11a864d11a264a11a0642ae9a6358e9a629843462011863423162336116232a114431e10a631c107e0424c320414c020403026036102602a0fd401e0fb601d0cc0011107c04c107a028119a94011926401078034102404c10760341074028319294011926401072034e878634c8786280fd204c50240404fd20401070040106e034119d2503198c4e317ac4d3196c413194c38119894e117a94d1196941119492c119064e118e641ae966358e96629842c620318c336118c32a118a31e118831d11863141088041106c0403022036102202a0fd001e0fb401d052a0086b5c04c6bea04c106a0404bf204c4bfe0404bf004c30200345060040ab7a6404b7a04c0fce01c68ee04c4bdc04c4bfc034116464c4bfa04011832501180f4e117ef4d117cf44117ac4e1178c421176c38117494e1172942117064eae986411156635116e629830a620116c34e116a342116831e116631d1162314106804e4c3004d4bf404c301e0420fcc01e0fb201d0528008a84c64c884c634880864ca84e634a8506404b5004ca8526344bc8040a8446404b7c04c4bcc0401154940a8426404bca04ca84063488406284bd0040a808c4c880894c1066040a8483348848328a84a340489004c4bc6040314834011483344bc404ca84633488463284bce040115f250315cf4e315af4d3158f44115cc4e115ac4d1158c383156942315294111569361152935115092c114e64eb032642a928641a82264090326368928635882263485a8620114c34e314a342114a336075632910a231d11463191144314106404e4c2a04d4bc004c301c042101c03607560290ff401d05240083128c38112892c10ba314301a036101a02a114001d05200083126f44112692c3108641113e630110862910d662006ea31d10b83143018042101802a06ea01d051e008101004c1060040100a0281138f44312492c310662910d262006e831d10b63141136042301602a06e801d051c0081132f44112cc413122c38310463510d062006e631d10c231a10b431411300424c1a0414b3e040301403606e601d10a001a051a008112cf4c4b9004c3008034100802811286246b440404b880341126c3811249361122935112092c111a631310262910ce62006e431d10c031a10b2314105e0364c200354b86034301202a06e401d109e01a051800830fa63410fa628105c040111401c1006034100402806a00283114c38111492c3006336100632a06a031d111231406a001d10b0008311af44111ac383118642111863610a432910ae3143002042100203610a4029111601d111001c051600830f86404baa04c10f4634110a93010f26406b480406b8a04010f033410ee640110002810ec6284ba8034105a0344ba00404ba204030f493010f462410f001c4b9e02810f2c3830ee93130ec92c10ee63110ec62030e832610e831a10ac31410580364c240354b9a03430e402610e401a051400810e863410e203410e232810e463410e00401108f441106c421104c411102c3810fe93d10fc92c10fa64210f863610f663510ea63410da62010e632610aa31410560424c220414b94040300003610de02605120084ba603430da63410da6284bbe0404bbc0340d5a0404b4e0340d580404b8e02810d6c3830d493e30d293630d093530ce92c10d463e10d263610d063510ce62010a83140d5c0410d5604010540364c280354bba0342ffe02a0ffe01e05100084b9204c4bb604030c634010c63344bb404c30c2c4130c0c3810c294110c092c2ffc0360ffc02a06da31c4bb204010ba3244b4c0344b8c02810b00104b9c02810ac3284ba4034840a0344bb002810b8c3830b693630b493530b292c10b663610b463510b262005de33e10ae33130aa32910aa31d10a831410520364c260354bae0342ffa02a0ffa01e06da011109a00e06a001c10a46484bb804c109204010900281098034109c04010960343092935309892c1092635109862010960081092940109064030a0c41309ec3810a0941109e92c109a3141094040308e036108e02a113cf44313ac433134c42312ec41311ec38113a9431134942112e941112a937111e92c111c643110e63d310c63730dc635110c62b10dc62910d862110cc62010ca34330c833710c832b10a231f06e031d10c431b10be31a10bc31510a6314108604310500424c1e0414b7e040304a0372ff8036104a02b0ff802a10a201f06e001d108c01a050e0080fb001c06ba01c0fc0958508694c4fc0628108834c10863280fae028505e6341076034105e01c10700405062334106e0341052010107a634107433430746341074334107cf44506ec383078942306a9413024935307692c1078642106a64110246351076620107234250703360fd2335ae923298e9231d8422314702402a502401e4fd20121070011106e008106a94050603401066340a83c334883c328305a328105a31c105a33410583281062f4430109413060935305e92c10106411060635105e620105c3353056329105631d105431406ba0111052008507f250303ec4d7068c413082c38103e94d5068941108292c508064e0fe864d50646415050640ae906358e906298420620703e336503e32a4fe831e108031d107e314106c0403068036106802a106401e105001c46f4c4c467e04c4c1ac4c491c04c067601c4c18f58104c628104a328491a0580fac028101801c101601c101401c4b58c4c101201c1024040101001c100e01c100c01c100a01c1020034100801cab78640681294c4b52c4c4b5e940102864c0ffa01010249404b5c94c10206344b50c4ca83e340101a3304b44940100633410043284b489404b4e6344b4c6341018f441016c421014c411012c381010942100e9414b3e940100c92c100a6421008636100233d10003350ffe31406760110ffc00e0ffa00810472501044f4e1042f4d1040f44103ec4e103cc4d4b3ac4c103ac38103894e1036942103464eae946410fe6635103262981a2620103034e102e342102c31e102a31d1026314102204e101e042101c01e0ff801c474e04c07563340ff4328474c0580fd20400fce0280fda04c0fd634c0fd26400fce3280ff12502feef4e2fecf4d2feaf440feec4e0fecc4d0feac380fe894e2fe69420fe69360fe492c0fe264e2fe0642a75c6410fe0636875c635858e6200fde34e2fdc3420fdc3360fd83190fd43140fd004e2fcc0420fcc03606ea32806e832806e632846bc04c06e432846c204046ba04046c00340fbe34c46be040468604c06da31c46c60400fb004046c404c46ba6400fb004006ba01c46bcc4c067601c0fc92502fc6f4e2fc4f4d2fc2f440fc6c4e0fc4c4d0fc2c380fc094e0fbc92c0fba64e2fb86420fb86360fb66200fb434e2fb23420fb233606ee32a06e03280fae04e46b604c2fac0420fac03612a325032a0f4f3294f4e3288f4d327af4412a0c4f1294c4e1288c4d1284c43127ac38127894f126694e3260943ae8894112609378e88935865c92d841e92c125e64f125664e3254643323c6421254637123c636123a62b122862a121462911ca62811c062711b6621119e620118434e31603421160336114232a108a328108404f104e04e4c1004d4aea04c30480432ff604210480370ff60360ff202b0fca02a0faa029050c0082f08f440f1a9430f0892c2ea8643ae786410ea862b8e78629865a621841a6202e5c3432e343420e5c32b0e3432a0dc031f0da031d0d4c31b0d123150cbc314293c043290a042093c02b090a02a076c01f073001d05040080bfe04c08a802828ee04c08ee04028a603408a602808a00280bf80400e6c64c0fa03400f9e3280bf604c089e0340fa52500f18c4d0fa2c412f06c380f0c9360e9e64d0ee86412e866350e98629c30e6200e5034d0f9c3490e6a3412e323360e463290d9e31d0cb23140f9a04e093804d08e804c0c300410bf404029080360932029089c028072e01d05020080f6e04c0f920402f04c38ae846350f94629c2a86202e303360d9c31d0cb031429060360f90026072c01d05000080f8c01c0f8a6480f6a0402904028ae7e6280f863480f680400f826340f8031c0f7e01c0f660400f783340f763280f6404c072a01cae8031c0f660280f70f440f6ec380f6c63e0f6a6352f006200f68335ae8231dc2a23140f640312e2c01e0d9a0110cac0080f96f450f8ef440f889432efe92c0f84643cdce6410f7c63f2ea662bae7c629c628621c2a46200f7a3430f7433f2e5832b2e2a32a0dbe31f0d9831d0d4a31b0d0e3150caa3140f720430f62042293a02b290202a076a01f072801d04fe0080f3004c0f580282efcf440f5cc422e84641c21e6202e283420d9631d0ca831429000420f5a0350f56032072601d04fa0080f2c0400f5201c0f5064828fe04c0f2a04028fc0342e826340f4c3480f280400f260400f486400f4631c0f2404c0f4401c0f3e33c08b80400f220400f3e64c0f3c3400f3a3280f2004c072401c0f349340bfc6280f2c33c2e803280f263340f2201c0f32f440f30c3828fe9410f2e93e0f2a9352ef892c0f283350f243312e7e329c21831408b80350f200312e2602a0d920110ca40080f5ef450f54f440f4ec430f0ec412ef6c380f4a6430f4263f2ea46372e7c635c60e621c21a6200f403430f3833f2e563372e243360dba31f0d9031d0d4831b0d0c3150ca23140f360430f1e042093404108b204028fa036076801f072201d04f8008289a040089a0280bf2040289803408980280f1401c0f16f440f1263ec2206200d8e31d0c9e3140f10042089404c0bf004028960280f1b2500f18f4e0f0ef4c2f0cc4e0f0c94e0ebc64e0e9c6412e966350e9662983386200e4e3412e443350e443290d8c31d0c9c3140bee04e0aa404c08b0040289203408920280ef4c382e7a635804c6202e223360d8831d0c9a31428f8036072001d04f400828ea04c0bea03428a40280f0293c0f04f44edd8641804e6200d8631d0c963140f00042071e01d04f20080efa93c0efcf4480506200d8431d0c943140ef804228c00400ef4c380eb663680546200d8231d0c923140be80360aa20340f08c380f069370efe9360ef69350ef292c0ee66370eb46362ea262b2e7862985b462180266200e683372e5232b2e1a32a0db831f0d8031d0d4631b0d0a3150c903140c2e0370be60360ae80350aa003428f602a076601f071c01d04f0008e862640c8626280bd004c0bcc0280eec940e86c6280bca034e860634089004c088e028edd8940e8746280bc80340e6464c2ee43400ee43340bc204c0eef2502eeac4e2e9ec4dedcec4c2ee8c412ee6c380eea94e0e9e94dcdce94c0ee89410ee692c2e94636e92c635e8586340e9462ac92c629c858628c5ac6200ee23490e623412dee3360dee32a0db031d0d443190c5a314076404d0c2a0410bc0040288c036088c02a075e01d04ee0082eccc4c0ecc64c0bbe0400eda6400bbc0404aca0402ebac380edc9412ed89310ed86260eba6202dec3360dec31e0c543140c280410bba040288a0360ed6029088a01e04ec0080bac0342ec89400ed23480baa034088001c0ec6940c7786340ba80340ba60340ba201c0ba0028288201c0b9e0282ec6c380ec692c2ec23320ec23260c503140c2401d0b9a01c04ea0080b9801c0ec26340b960280ecef440eccc380eca6360ec86350ec46342eb86200ec033e2de831e0c4e3140c220290b94028288801e04e80080b90040287e028087e01c0b8e0340b8a01c0b880280ebac380eb86360eb66202de431e0c4c31407160350c200290b86028288601e04e60080b840340b820342eb03340eb03280b800400bb80340edef450ed4f442ed09432ebe9422eb492c0ed06430ebe6420ebc62b0eb46200eb23430eae33f2e4232b2ddc32a0e4231f0ddc31e0ce63150c4a3140eac04307120410c1e0350b7e034293002b287c02a093001f087c01e04e4008ab7064c0852028eb3c64c0850028287a04c084e0280a9e04c084c028e86e6340ea03480b7c040084a0280a9c04c28480340848028ab746340a9a0400846028ab72634084404c0b7a0400e926340a9804c2878034eb3cc4c0b78040083e01c0a960400e926340a9404c283c034083c01c0a9204008260280e8e34c0e8c3400a9004c08240340ea92500ea6f4e0ea4f4d0ea2f440e9ec4e0e9cc420e9ac380e9894e0e969420e9464e0e90642ac1c641ab6464085426202dda3420db43350e8a3310e3c3290dae31d0c463140b7604e0ae604d0a8e04c2876042076203509280290822028075c01d04e2008c86e64cc8606408b72634286e04c0b7204028600340e800340e803340e84f448c4092c0e8264284dc6200c3e3140e7e042292e041286404004da0080e7af44cdd89428c4492cc87464284de6200c3c3140b700420ae40410a8c04004d80088a726400a7204c0a6e0408a6c9408e7434c0e743400a6c04c8e78f440e86c438e7cc420e7cc410e78c38ce3e943cdce9428e609378ce492d8c3692cc92c643c8586428c1c6378b646368ada6358a6a63484c26200e603432e3e3372dce3360e7632b0e723270dac31f0ce43150c363140c1c0430b640420ada0410a6a040292c03728580368dac02b075a01f04c20080a6804c0e6c348082004c0a660340a64034e85e634c85e6280e64348c85e6408a8a6340a600400e6f2502e50c4d2e6ac412e68c380e5094d0e6a9410e6892c0e6664e0e626412e606350e6062984126202e3a3360e3a32a0daa31e0d5231d0ce23140ad80410a5e040281e036081e02a06fe01d04bc0080e5ac48281c04c0a460400e54c3c0a4404c0a420400a4004c0a3e04c0a3c0340e4ac4c0a3a0400a3804c281a0340b620400a360400e40c3cab6e6280a3404cab6e6400a3004c48200400a2a04c0e5d2500e58f4e0e56f4d0e52f440e50c4e0e4ec420e4cc3d0e48c380e4694e0e449420e4264e0e3e6410db46350e3c62983b86200e3a34e0e383420da831e0d5031d0d4231a0cdc3140b6004e0ad204d0a2804c281804206fc01d04ba0080e22f440e1293d0e0292c0dd834181ca314281604206fa01104b6008281204c0b5c040280c0340e30f440e2e93d0dfe92c0dd434181cc3140e2c04206f801104b40080e28f440dfc92c81ce3140e26042280e0400e1e93c48c40400e1ec380de6336a0483140b5a03648c20340e22f440e209310e1c9300dfa92c0de4342a0463140b5804248c004048b804048d20400e1633c48d004c0de233448ca0400e12f440e06c380e106420de03420e0e31d81c83140b5604248c804048de03448ce0280e0894048cc0340e0ac4c0e069300ce064c48da0400df603448d8028281004048c60340df403448d60280df66340df43340e02c380e009420dfe9360dfc9350dfa92c0df86420dde3360dd032981c63140df20420b54036493603548d4034281402a06f601102d60080dd4c4ce8723340b500400b4e0400b4a0280dea63c0b480280b460280de66240b440340de23340b420340b400280decf440de89420de492c0de06250dde62006f40410c1a0350b3e034280a02a04b2008487a04c28080340dd693c4868040486a0340dd8f440dd4c42ac3ac380dd29310dd092ce872342a4d63140b3c042492e041486404004b000848be04c48bc0400dca34c0dc834048ba04c0e34f440e32c430e2ac420e24c410e1ac380e189430e149370e0c9310e0492d0df092c0dee3430ddc3420dda3370dce3350dcc32b0dc6327860831581c43140c180430b3a042493404148b20402806036075801306f001104ae0080dc293c0dbc948080404c0a260400a2401c0a2204c0a200400b380400a1a04c8adc6400a1604c0a1404c0dc12502dbef4e2dbaf4d2db8f440dbec4e0dbac4d0db8c380db69492db49420db49360db292c0db064e2dae6422dac6410dae6360dac63586446200daa34e2da83420da83360d403190cda3140b3604e0ad004d0a1204c2802042080203606ee01d04ac0082d8ac380d8a92c0cd63142800036080002a04a80082d88f440d8892c0da46310da26300d6a6200cd431427fe04207fe02a04a600807f604c0b3204007e20280d9cf442d8692c0d686200cd23140d9a04227fc02a04a400807ea01c0d96f440d8ec412d84c380d9463d0d666200cd03140d92042092604107e804027fa03604a20080d8ef4c0a0e04c07e604027e003407e00280d8a62427ec0400a0c0340d88c380d869360d849350d8292c0d7c6310d646200cce3140b300360ace0350a0a03427f802a04a00080a080400a0401c07de0342d7cf440d7cc380d7292c2d7a6420d7a6360ccc31427dc04207dc0360acc01d0a0001c049400809fe04c09fc01c0d74f4c0d7263c0d7004c09fa04009f80400d600340d5a04007da0340d5804009f602809f402809f89400d609340aca0342d5a6292d586200d5a3290d58314840a0088658f440d6cc420d6ac382d689362d669352d6492c0d686360d666350d646200d6234284083140d5e0420d5c0410d560400b2e0360ac803509f203427d802a07d801e049200809f004009ec04c0da0f442d9ec432d98c422d90c412d80c380d9e9430d989420d909410d8c9370d8092c0d7e6430d7863d2d766370d7662b0d6e6210d546200d523432d503370d5032b0cd83150cca3140c160430b2c0420ac604109ea040292403727d6036092402b07d602a04900082d2a34c0d2a3340d2234c0d3e3402d283340d3034c2d263400d2e33407d404c0d363402d2433409e80402d1c3340d1c3280b2a0400d3434c2d1a34009e404c09e204c2d22c4c2d3ec400d2294c0d3e9400b280400d3af442d38c422d30c412d36c380d389420d309410d3692c2d343360d3432a0cc83140ac404127d203607d202a075401d048e00807cc0400d30c4c0d2e94c09de04c07ca02827d004009dc04009da0340b2603409d80400d2af440d28c420d26c410d24c380d229420d209410d1e92c0d1c6420d1a3360cc63140b240420ac204109d604027ce036048c0080d4d2502d4af4e2d48f4d2d46f440d4ac4e0d48c4d0d46c380d4494e2d426420d426360d406290cc46200d3c34e0d3234c2d2c3422d183400d2c3360d183340b2204e0ac004d09d404c27c804207c80360752029048a0080b200400d026480cd431c0ce032809d204007c40280d006480cd231c0cfe6480cd031c07c60400cfc6480cce31c09d003409ce04006da31c09cc0400d0601c0cf601c0cf401c07c20400cf201c09ca0340cf001c0b1e0400b1c0340abe0400cf6c382cf49362cf29352cf092c0cf46360cf26350cf06200b1e336839831405e00080d02f442d00c422cfec412cfcc380d009420cfe9410cfc92c0cfa6422cde3360cde32a865831d05de3140b1a0420abc04109c604027c003607c002a0cf801d0cee01c04880080cea04009c40340ce8f480b180348a8863409be04009bc03448dc03409b60400ce064c0cde34809b404009b204009b00400cd632407be03409ae02809ac0100cd4c382cd29362cd09352cce92c0cd26360cd06350cce62005de33e0ccc33184083140b160360aba03509aa03427bc02a07bc01e048400809a80340cc83402cc63340cc632809a60400d14f4d0d12f442d10c4d2d0ec422d0cc412d0ac380d1094d0d0e9420d0c9410d0a92c0d0864d0d0464a0cec6480ce66422ce46350ce4629840c6200ce23422cdc3360cdc32a0cda31e0cd831d0cca31c0cc431a0b140420ab804109a404027ba03607ba02a06d801d04820080c8264806da31c09a204005de3480b100342cb8c412c9ac380cb86410c9a6200c8033e2c443350c4431d840431427b803607b801e06d601140cc00805de3480c7e33c099a034079a01c079801c0cb8c380ca09412cae9362ca69352c9892c0cb46360c7e33e0c523362c423290c4831d84023140b0e0360ab4035099603427b602a092001d078a01c06d401100d800807900340b0c0280cb464c07ae0400b0a034078801c279601c0cb0c380cae6412c966200c7c33e0c3a3352c4031dc2ae3140cac03627b401e06d201100c000807a803427940280ca8c380ca69410c9e9352c9492c0c7a33e2c3e329c2223140ca4036092203507a003427b202a06d001100b800809900340ca0c4c0c9ec40098e040079e0342786028078601c098a028279201c27a203409880280c9a92c0c986410c9662a0c946290c926200c7833e0c4c32a2c3c31d80443140b0802a0ab2029098602827b001e06ce01100aa0080c8c33c09840340c8801009820340c883400c8c64c2c8a3340c8a32809800400c86010097e0400c6a01c0c68010097a034078201c0c6601007840340c6401009780280c620100b060340b0402809740280c7432809720340c700102c700280c7001c0ab00340c6ac380c6892c2c6662a2c646292c626200c6632a0c643290c623140b0602a0c600080c82f440c80c382c7e9412c7c9362c7a9352c7892c0c7e6410c7c6360c7a6350c786200c763362c723290c7231d840e3140b020360aae0350970034278002a078001e0c6e0120c6c0110c5e01000d60082c3a9400c3a640e870328c87031c0afe0340c58034096c0280afc0340af8028077e0100af60100c503280af401c0af201c0c56c3e0c54c382c526412c4e6362c4c6200c523410c4e3360c4c31406cc0350c140290af0028277c01e077c0120076008ab6c328095a0340c4864cab6a3340958040077201c8a863348b6c32809540342778028c866334277a0340952034e86631c895031c09500280c44c380c429410c409360c3e9350c3c92c0c3a6360c38620c8703368b6a32a8ae23298a8432884d43140aee0360aaa0350942034277602a00580080cc0f450cbec430cbcc382cba9432cb69412cb29372caa9362ca29352c9092c0cba6430cb66410cb26370caa6360ca26350c9c62b0c906200c8e3430c8433f0c5c33e0c5a3370c4a3362c4632b2c363290c4631f0c3631d865431584003140c120370aec0360aa80350940034291e02b277002a091e01f077001e075001306c801100d40080c2664c49a204c06c601c06c401c07166400c2063406c201ce83a634c83a628473e04c074e01c4aca028469a0400c2463446a20340c28f440c26c382c229422c2092c0c226420c206202c1a32a0c1a31e0c143140bb8042469e040291c02a091c01ec83a6408a82634467804006f434c0c1a34006bc01044aa03406cc3400c1433406b80100c332502938c4d2c30c412c2ec38093894d0c309410c2e92c0c2c64e076464d071264c0c2a6410c1e6402c1c6350c1c62983f46200ad83412c183360c1832a0c1631d0c12314291a036091a02a074c01e06b601c0c0e3340be034c0bb23400c0c3240bfc6400c063402bfac412becc382c089360bfa6410c086290bec6200bce3410bae3402b743350c043260b7431d83f031449bc0412b5e0360b5e01e0b340110b120080bde3400b923340bfc6280bf801c0bfef440bfac380bf294128ee9352bea92c0bf062a0b7c3410bdc3362b723290b7a31dc30c3140a420410bf603d2b5c02a0b320110b0a0080bf2c40289494c2bf0940089464c0bf06400b903400b8c3340b883280becc3828ea6350bea6290be86200bda3360bc83290b863282b7031d803c3140a660292b5801e0b300110b080080bb833406c06340be2f440be0c382bde6352bdc6292bda6200bde3350bdc3290bda3140bd803e49f00292b5201e0b520120b000080bc63340bc46402bd43340bd4328e82a334c82a31ce830334c83031c0bcc634e82c31ce83831c2bc63280bc631c0bd0f44473ec410bcec382bca9422b7c94128909352bc892c0bca6420b7c64108906350bc86200bb83360bc43322b7832ae92a329e8283280b7831ec92a31dc82831cc5aa3140bc203d2b5002a0b5001e0b380110b2a00d0afe0082ba69400ba63400bb0c382b8e92c2bbc6250bbc31a0b8e3142b4e02a0b4e0120afc0082bb66280bb6328469ac400bb0c382ba49362b8c92c05086310ba43360b8c3142b4c02a0b4c0120afa0082ba06340bac03c0b9e6340b9c6282b9e92c0b9e6200b9c3142b980260b9801a0af60080b983280ba8c380ba692c0ba46200ba232a0ba03290b9a3282b8a3140b960322b480120af40080b8e92c46a26290b8c6200b8a32a0b883142b440120af20082b820280b8201c0bbec390bbac380bb8937469e9350bb49330bb292d0bae92c2baa6372b946362b9262b2b866200baa3370b943360b9232b0b9031f0b863140b840370b800332b6201f2b3e01e0b620130b3e0120b180090af0008e82e3282b683280b7c940084464c0b7a6400b783402b66334c8303408a80334c82e3400b68328c838334ca32328894e31c0b6c940c774328894c31cc82e934282e6400b686340b74f44286e9410b729350b7092c0b6e6350b6a620c92a335c8283340b6632a8ae03298a7c32884d03140a600352b3c02a0aee0080a429400b6234048200400b4c0400b460280b5a6240b440340b420340b40028e8360280b4a3300b463180b4ec3846789350b4c92c0b486360b446200b423190b40314e8360340b5ef4428129410b5c9350b5892c48b86350b566250b546200b520420b500350b3e0340b3c029c1a40080b383400b34f4427f69412b329352b3092c07f66410b326350b306200a083350b2e31409f00350b160082b260280b2601c0b263340b2a6400b280402b240340b240280b1e3400b1c33409c4c3c0b20c4c0b1a3480b1833409bc0340b160100afa034450803c07903340b0c3280af80280b0c3400af201c0b060340b04028e83401cc8340100af601c096c9320afc92c44aa6290afa6202af83352af432a2af23140af80350af402a0af2008c8340288a7e01c0b12c380b109422b0e64127ae6352b0a6292b086200b0e34107ae3350b0a3290b083140b0203e0b000360afe0290af00282aee01d0aee01183e60080c0af450c02f442c0094328e89412bf49352be692c0c0064308e86410bf46350bee62b0be66200be43430bd63420bd233f0bc03350b7e3342b7632b2b643290b7631f0b6431d865231583e43140a5e0352b6002b2b3a02a0b6001f0b3a01e0b360130b2c0110b2200f0b140090aec0084ab2c384ace6362ae462980386200ace31d0ab2314074a01e06b401c2ae064007480340914028074401c894a6282916028074201c8a183344aaaf44292ec410ae4c380ae292c0ae06360ade6358a7863484ce620692e3360aaa31429180360adc02a074001e06aa01c0ad632806a802806a601c06a401c0aca0404aacf442926c412acec3809269410ace92c0acc63d0ac86200aba3142912036091202a0ac434c2ac23400ac2334073c0280abe01c0abc6480aba31c069801c069601048e401c069401006920100ab00108a7a3280ab6c382ab494129229352ab292c0ab464109226350ab26200aae33e0aac3362aaa3290aaa31d83e0314291002a091001e073a012068e0104ab8f454aa8f446ad2c432934c412ae8c384ad294309349410ae892c4ad06434ac66424ac063f2ae66372ada6350ae662b0ada629865062183da6200ad83430ad433f2ad233769343360ad232b493432a0ad031f0ac631d0ac031b0ab83150aa8314290e036090e02a073801e068c01c498ef444a40c426a389424a386424a0e3420a9c3352a983290a9831d833a3140a400352a380290a3801d0a0e011098e008498892c4a0c32a80323140a0c011098800849d092d498692c6a4462b28c06290aa26204a2632b4a0a32a49e83272a9e31f2a8c31d85b631580283140a6602b0a5c0272a4401f68c001e0a260130a0a01109e800f09d000909860082a803280a963280a963280a920344958f44287ac410a9ec384a229424a9093e0a9c9360a9a92c4a306420a986364a1a3420a943362a823352a7c3348544314687a0360a220290a900250a3001d0a1a01109580084952c380a8662084ca31409520088a6232889c0328495092c28666290a866200a7e31e0a7a31d894431c8036314686601e0950008494cc380a8092c6a326368a6231d0a7e3142a3201d094c008494ac382a7a92c0a7a6204a183360a18011094a00849c092d494492c6a7462b6a70627a9c0621a9446204a7432b4a703278a6231f8a5a31b89c031589443140a6202b0a5a0272a7401f2a7001b0a740130a7000f09c000909440080a743340a706340a6e03449bec394942c386a3493728649350a8c92c4a726374a6c6330a8a62b0a886210a846204a163370a8232b0a7c32a0a783290a7632884c43140a600370a580332a3402b686402a0a7201f0a6c01b0a1601309be00909420080a623280a68f4449bcc382a4294128209352a6692c0a4264108206350a666200a6434249f03362a603290a6031d83d4314682002a482001e09f001109bc0080a5001c0a5a63449bac386a2e9352a5092c4a2e6350a506200a4e3142a2e02a0a2e01e09ba00849b8f446a2cc412a5cc384a2c9410a5c92c49ee6422a586350a5862983d26202a2c3360a2c32a09ee31d09b83142a560360a5602a0a5401e0a5201d0a4c01c0a4a0080a469300a3c9400a369300a3231c0a323340a2e0104992f44281cc410a44c380a429420a409360a3e9310a3a92c0a386364a103420a343350a223290a3031d83ba31448200420a2c03e0a2a0360a1401209ec01109e400e09b40080a1e33c0a18334496ef442804c412a26c3808049410a2692c0a2463d2a226360a2262a0a206200a1c34249e633e2a1a3362a163350a1a32a0a1632986463142a140360a1402a09e200d09b2008496292c27ec6290a0c6200a0432509f631409ae0082a04c380a0492c09fc62027de33607de32a0a0231409ac00809fc330864ec3809f8936496a92c27da62929f662007da32909f631409f403683ca00849c2c394960c382a1093727e89352a0a92c0a1063707e86350a0e62b0a0a6200a083370a063330a0033129fe32b09fe31f09fa31509f231409f003709ee03329ec02b09ec01f09b000909aa00829dc02829d8034c64e34007cc640495ec3827d093509dc92c09da62009d802a09a8008495cf4427d4c4129e8c3807d494109e892c09e664229e433609e432a09e231d09a631409e004229de03629d603409de02a09d602848dc01c09ca33c09ae010069a01049a0c3827c293529ca92c07c263509ca62009c833629b602a09b601e864e011450800809c4c3c09c032809ba01048dc34009b603c496892c27be62929ae62007be32909ae314450803209ac02583ca00829a802809a801c499ec3829d294127c693529d092c09d264107c663509d062009ce34109cc33e09c633c09c233629be32909be31d83cc31409bc03609b803229b402a09b401e09b201209b001109aa01009a600e097e33c069a010096803409a00182998935298c92c699862a0998335499831d098c314097c0322956029497c01a095601183c6008450803c097a030099892c099063527a8629298a620099432a097a032096402a295401d095a01183c400809943400990940098c620098a33527a231d09883140978032096201e2952011802a0082982028098201c097401c097ec38097c92c297a63527846292978620097a33507843290978314097602a297201d097201183ce0080966930096c932096a92c09686202964335296231409640350962008295e028095e01c294e01c095a340294c0280948028094e01c0946010094e334094862029463140946008095692c0954635277a62909526200950314094c01e094a01d094401c84c600809a2c39099e92d099c92c299a6372996635299262b27a06292986620099a3370996335099232b07a0329098e31f0986314098403709800330970032096e02b096002a095c027295801f294201d09580130942011864a00983c200849a4c394940c386a2893728b29352aa092c4a2863708b26350aa462b0aa06204a1233749ea33649d43332a8e32b2a6a3290a8e31f0a6a31d864831583c03140a5e0370a480332a2802b68b202a0a2801f48b201e0a1201309ea01109d400f09a40090940008068a01c068801c068601c068401c0936f44092e63581a0620092631d0922314073601e068201c068001c067e04c091c040092ec4c092a628091804c0916040092a640091404c0926c4c091204c067401048e40340922940092064c09100400672010067e34c091c340091631c091633448e43404910f44491234209183350748329091431d819a31409120110910008093d250093af4e0938c4e0934c4c093294e093064e092c641076263509286298198620092431d091e314091a04e090e04c073401e067001c08f8f4408ae92c089a6420874341085231d818e314081604207fe01107b800808ee940089864c08a664008966340906f4408ac92c09046420872341085031d819031407fc01107b40080900f4408fe94208fc642084e31d819231407fa01107b200808f8f4408ea94208c094008a46420886342084c31da04031407f801107b000808ec93c08f2f4408f093e08ee93508ea92c089462a0890335086e329084431d81843140820035081202a07f601107ae00808e6c4008e463408e2f44086c3350856329084231d818231407f401107ac00808ce93008ccc3c08de93408dc62808c6c3808d893508d662a086a335817c314681003607f201107aa00808d233c08ce62808ccc3808ca329817e31407f001107a6008e02e31407ee01107a400808c6c3808c493208c2930e02c31407ec01107a200808bc33408b601c08dac3908d4c3808d093708c893208c092c08be33708ba333087a32b08643298606315817431408b803708b4033081c02b080e02a080401307e801107d400f07c600907a000807e6011079e00804fc93c08aec3808ac93608a263608843360862329084031d817231407e4011079c00808a003408a8f44089894108a693508a492c08a2620084a341088e3350860329c166314089e03d080c02a07e20110788008089af440898c4208969420894642087e34208483350878329816a314081a02907e00110786008e832328085c3280872c4c0890940084a64c088e640085a334083e31c08823340882634088af440888942088692c08846200880342087e32a080a02a077c008087a94c08486400878634083c31c083831c083631c0866940083431ce832334082e31c082c31c086ac380868932086692ce4c8314077a008082a31c0832340085c334e8326340832340085c3340874f440872c420870c38086e942086c9410864940086292c0860642085e636085a342083a31d082831ca4d23140776008085694c0838340083634008323280830328082e328082c334082a32808369400838c380836936083492c08326360830620082e336082c335082a314077400808260340852f440850c42084ec41084cc38084a9420848936084692c084464208426410840620083e342083c336083a335082833485263140808036082402507720080820940081c94c081a63408106406810c38081092c81780080816f440814c380812642080e640080c342080a0420808011818a0080804c4c080033007ec94007ee93007f2c3807f093207ec92c07ea33107da31407be00807de33407da63407fef4407fcc4207fac4107f8c3807f694207f494107e894007e693607e492c07e264207e063607dc33d07d831407bc00807d003407cc02807d094007cc64007d4c4c07d204c07ce04007ca02807c233c07be01007c294007be63407c694007c464c07c034807bc010079834007a86340796340079434007a263407923400790340078e34007a462407aa92c07a863507a662607a26200784032077a01d8176008078c3400782030079892c079662a07946290792620079032a078e329078c3140782032077e02a077801d810a00807846340782340077e040077a63407783400774010077402807b8c3807b694107b493607b293507b092c07ae63607ac63507a0634079e62a079c620079a342078a3400788336078632a078003e077c036077602907720118188008090af440908c430902c4208fac4108f6c3808f494308e894208e094108b294008b093608aa92c089c6420892636088c343087c34208763370858335085432b082231d86043158170314081e04308180370806036080201307d601107c800f07ba0090770008073604c074a040473e040074804c0746040074e040074404c8740640074004c473604c073e04c075434c073c04c073a040473e640074e3400742334473af442736c41274ac380736941074a92c473e6422748636074862a074662046a4342473c33e27443362740335074432a0740329858c3146736036473602a073e01d06a4011073c00d073a0080736c4c076d250276af4e2768f4d2766f44076ac4e0768c4d0766c38076494e27629420762936076092c075e64e275c642275a641075c636075a635858a62027583420758336075632906ee31d07523190750314074c04e073804c273404207340362720f44072092c070a62026fa34206fa32a06ea31d06d6314268a042068a02a068604c06c40400680028072cf44271e92c070862026f832a06e831d06d2314072a042268802a0726f44070662006e631d06d0314072404206820400720c38071e9360716636070462006e431d06ce31406c203606b403446a4040c3d004046a202846a00340718f44271692c0716620071433e26f432a06f431e06cc314469e034267e02a067e01e06b204c06b004006c0034067c03406ae028070cc41070ac3827089362706935270492c07086360706635070462026f232a06f231e06ca314070204206be03606ac034267a02a067a01e06aa04006a604c46840344678034467c03406faf4406f8c4206f692c06f434206f231406bc042468204006a404c06ec630067804006a203406a001c06eaf4426e8c4226e6c4126e4c3806e894206e694106e492c06e263d841062006da31406ba042069e0402676036067602a06de34c069c04c069a03406da31c069804006940340674034069202844aa028069002806d6c3826d494126d293626d093526ce92c06d464106d263606d063506ce62005de33e06cc33606ca31406b8036068e034267202a067201e469a34046a232806c0940467803444aa02806c6f44268694126c493526c292c068664106c463506c262046a4335469e33406be31406aa03526bc02a06bc01e06ba01106b8008469292c46a232a06ae31406a20110692008469092c267c62926ae620067c32906ae314667c01e467c012069000804aac38267893526a292c067863506a262006a033183d0314069a008069a010069692c269463526746292692620069433506743290692314450803244aa02a06900084698c39468ec3866a6937268293526b492c46a6637068263506b462046a4337469e336469c33326b232b06b231f06b031506ac31406aa03706a803326a602b668202a06a601f468201e06a4013069e011069c00f0698009068e0080684c38067c31406780110674008067c63406789400674634068af440688c42068694206829400680642067e342067a314067601106720080730f44272ec432728c422722c41271cc38072e94307289420722941071c92c071a64307126422710637071062b070e621070062006fe34326fc33726f033606fc32b06f032a06ee31f06e031d06dc31b06d831506c831406b6042068c0402670036067002a0fa6f442f98c432f60c422f1cc412ef0c380f989430f609420f1c9410f0a9370ef092c0ee06430eaa6422e886372e706350e8862b0e70629864262183b66200e5e3432e363372dc43360e3632b0dc432a0da631f0d4e31d0d1631b0cc23150c343140c100430aea0420aa6041093e040290c037276e036090c02b076e02a073201f066e01d048000845cac38661c936066864845fa636265a629801e620261c32905fa31d05ca314454803644f0034059201e057a01c054801204f001045c6c38661493646666362614329066631d05c6314662ec412666c38462e941066692c25b003605b002a45c4f44663ac436610c42662cc412668c38463a9434610942462c941066892c4664642263a337262c3362610335063a32b062c32a0610329066431d05c431425ae03605ae02a0660034057801c065ec54265264044e204c059003405a8028058e01c04e201044d804004d8010064e334064c6400658028064a62844d403404d401044d004025aa02804d001044ce040058c01c04ce010064e01c44c602804c601045b6c38264c93d4606936264a92c064c63d6606636064a6200606329260631d05b6314454403644c4034264602a064601e054401204c4010064633445b4f44660ec426628c41065ac3806569494608942065492c460464206526360650635064863484be6202628336260e3350608329060431d05b4314454204244c204025ac036064402a058a01e054201204c20100641254a4be63484be62844be040058801c04be010261ac4c061a94c054004c452a040057201c052a010063a654450204c053e03405a2028057001c052801045d0f446620c4245fe342062a335820c314058601244fc0340634f48063034802ea04044fa034056e01045c8f446616c42063092c062e342062a94864da04004b002845cef44661ec420636948063292c062c34845fc34206283358206314454a04244f8040062602a04ae0280584012056c010056a01c0620f48061664864b4040056801c061464864f2040056601c056401c06126484500034056201c0616c410614c38061292c25a6036260662864dc04045d4f440622c42061ec41061cc38061a942061892c06106484600642060e63506086298294620454c04244fe04025a4036060c02a058201e056001c260663444d604064c8034060663444d20400526010260894006089342604640060463444ee04c053c028058001c0524010053401c051c01005fef4805f864844b2040053201c051a01005f664844e6034053001c0518010049a010049801025f8c4125f6c3805f894105f692c25a003605a002a049601005e802805f201c051601044ea034051401005ee63444e804005120108436f48012804044ec034051001005e833c45bcf442600c4225fcc4125fac38060094205fc94105fa92c05f464805f063d25ec63505ec62905ea620454604244e4040259e036059e02a05e601e052c01c050e010450a034059c01c450803405e001045dac3825e294125d693625d293525cc92c05e264105d663605d263505cc62005de33e05c233625ba32905ba31d83a831445500364506034259a02a059a01e45daf4805da948055c01005d6f48055a01044b803405d2f4805d0c4805c834844b6034055801044f602805ccf4805c634844f4028055601025c893525c692c05c863505c6620259802a059801e452202805c0034452002805c2f4805bec3c4536034451e02805b832844e003444cc02805b8c3c44ca02805baf4805b632844de03405dcf4805d8c3825d493625ce93525ca92c05d463605ce63505ca62005c434805bc33625b432905b431d83a6314454e0364504034259602a059601e057e01205540104598f4445a6c4245b034205a603505b0011059800844b094005aa31c04b002805aa33444b494005a634844b294005a034844b8634059c340059af4844b663405980484596f4445a4c42453e94244ae94045a264205ae348459e34205ac335059032905a831d816c31405a4035053e02904ae02805a201d059e01105960080578948058c3340586948457ef446582c426584c412592c3845829424584941059292c453c6422590636059062a03b46204580342258e336258a335058e32a058a329058831425840362582035058402a0582029053c01d0580011057e008455692c656662a453032a8018314256601d053001105560080578948256494005646404558c386568936056e62045320368202008455ac38056a9360568935056692c0564636056262045343360204314055c92c255a62a25586292556620055a32a05583290556314453602a001a0084554c3865709376560936656c935257a92c45706374560636456c635057a620455e337452c336257632b057631f0574315838c3140572037257002b256c02a2560029057001f056c01e056001d055e013052c0110554008052201c0550c48053631c051e01c053431c051c01c053231c051a01c053031c051801c0544634052601c05383240536c3825349362532935253092c053463605326350530620052e33100f031425263340526328052293c0520324049a33c049833c0514328051ec38251c936251a935251892c051c636051a6350518620049633c05163312512329051231d0510314054ef44254cc42254ac412548c38054c942054a941054892c05466422542635054262983a06200540342253e336053e32a053c31e053a31d052c31c052a0422528036052802a052401e050e01c24f6c38250a936050a62904f662024e0335050832604e031d839c31424b803604b801e04aa01100ce00824f4c38050693c04f462024de33504de31d839a31424b603604b601e04a601140cc0080500c3824f262004d633524dc31dc29631424b401e04a401100c000804fc93c04fac3824da329c20831404a201100b800804f663c04f492c04f262a04e632a24d831d802031404a001100aa00824d694004d664024d232804d231c04ea32804ecc3824e863624e662004e833604e631424b201e04b2012007600824d033404cc33404e093c04ca33424c833404c831c04c631c24c863404cc63004ca92c24c862a24c662004c832a04c6314003600804dec3804dc93604da93504d892c04d663604d462004d233604d032a04ce32904c432804c031424b002a005800824c032804c031c04b893c04b6c3804b493602d662004b203604b0029816e00804aa93c04a8324049a33c049833c249e334049e328249a935249892c049a6350498620048600804a6c3824a493624a293524a092c04a463604a263504a0620049c33d049633c049433104923140484008048e040248c034048c028048603c048833c04840100504c38250293724fe93624f893524f092c050263704fe63604f863504f062004ee33704e433624e232b24c232904e231f04c231d04be315839431404bc03724ba02b24ae02a04ba01f04ae01e04ac0130490011048a00f048200900d400845b2f446638c43660ac426624c41266ac384638943460a9424624941066a92c0662648460264345e4642265c6372642635065c62b0642629063e6218392620063c34326383372624336260a335063832b062432a060a329060231f05e431d05b2314450c04244800402594036059402a057c01e055201c050c012048001040c6c386330937628c93662fc935247892c431a63641e6337415c336244032b241c329042e31d03ac3158386314034a037233002b22fc02a228c029031a01d01e6013015c01100c600840acf444324c4242dac406316942431664241463420438335242c329042c31d8336314032403502da0342316029031601d014601100ac00840a492c632062a414232a243231d8014314232001d014201100a4008409e92c413c32a8012314013c011009e008437e93e409c92c0478641632e62b627c62a62f462904766200472341046e33f046033e41e032b413a32a243e31f241a31d03a63158006314037e03e034402b232e01f22f401e227c01d01e0013013a011009c008409492c624e62a41b832a23fe31d807e314224e01d01b801100940084092c386314937624893662c4935247292c4314637424863642c4635047262041be33741b0336242a32b23fa329042a31f03fa31d03a43140342037231402b22c402a2248029031401f02c401e024801d01be01301b00110092008246a3284090c38624693662c2935046a92c4244636046862041ae336242832a22c202a2246029024401d01ae011009000822446340244628408ef446242c4262c0c41246ec38424294242c0941046e92c41ac6422426636042662a4464342246c3362466334046c32a046632822c0036224203502c002a024202901ac01d0464011008e008408692c623c62a444c32a245c31d8022314223c01d044c01100860082458334045631c408292c623262a2456620423232a0456314223201d023201100820084080c38623493662ba935045c92c4230636045a6204450336045832a045432822ba02a2234029023001d0450011008000822323282230634023062824503340450328044a3284084c38623693662bc935244c92c423663642bc635044c6202448329044831d0446314407cc386312937622c93662b8935246092c4312637422c63642b86350460620444e3374444336245e32b2452329045e31f045231d83a43140340037231202b22b802a222c029031201f02b801e022c01d044e0130444011007c0082424334043264c23f23340436f48043064c23f032823ee31c405cc38622a93662b6935043292c41da636043062041a8336042432a23f832923ec32803a231422b602a222a02901da01d01a8011005c008042232823f63340428334242494c042434c0422328437cf4a405af440440c4d6228c4262b4c41043ec38043c94d043a94a41d89420438936043492c042e64c430a642042c636042a34d042634a41a2342042033623f433523e433403a0314037c04a22b4036222803501d8029030a01d01a2011005a0084052c38631093641d06360406620419433603f832903ec328039e314231002901d001d01940110052008437ac3e404cc38041864141ca636040462003fe341418e336039a314037a03e01ca01d018e011004c008404ac38622493662b0935041892c43be636040e620418c33603ea32a03e232903d8328039631422b002a222402903be01d018c011004a00803d633403d432803d032803ce31c0410f48040e64c03cc328040a33403ca31c03e831c03c431c010a0100408c3d437893e4402935404492c0406641622262a62ae629040462003fc341418832a03e631e03e031d03c231c801c314037803e040203522ae01e222201d0188011004400803de31c4042c38621c93662a693503fe92c41c063603fc620419c33603f632a03dc32822a602a221c02901c001d019c011004200803f894c03f634c03ee640403e92c418662a03ee62061a632a03e8314018601d21a6011003e00803e83404376c3e403cc3803f2941418493603f092c03ec640630c63603ea34161a433603d431d03e6314037603e0184029230c01d21a4011003c00803de340403a92c419e62a23de620619e32a03de314019e01d219e011003a0084374c3e4038c3823e294141a093623e092c03e264161a063603e062003dc340419a336037403e01a002921a001d019a0110038008403092c417a62a23c862043bc32a03ce314017a01d03bc011003000803d0c3c03ce34003ca931437263243c4629402a62003c8335417631e03c6314037203203c40290176011002a0084370932402892c23d863523d663363ba62b417462a23cc62123c262003d833503d633343ba32b617432a03d431f03d231b03cc31503c23140370032033a02b23ba01f017401d03ba0132174011002800803bc32803bc34003be64c03ba334436ec3e4026c38041c941630e937621a93662a4935041a92c0416641041463f43b863741c4636041262b040c621040062003fa3414198337417033603f432b03e432a03da32903c03280394314036e03e0338037230e02b22a402a221a02903b801f01c401d019801301700110026008436cc48036c0484024c3823b2941620e936629893523aa92c03b2641420e636429863503aa620229802a220e029029801e020e01d0024008039831c03aef48239e32803a231c239c31c03aaf4803a8c3c807e34c239a31c402292c620a62ae22e629a07e620420a32ac22e329807e314a22e01e220a01d822e012020a01100220080398c3c03a234c039c6300398c3c436a93e402092c039e641620862a6296629039a6200396341416e32a801c314036a03e229601e220801d016e011002000803b4f4a03b0f484368c4a401ec3823ac94d6206936629493523a692c03ac64d4206636429463503a662003a434c416c33623a032a239432803a031e039431c036804a229402a2206029029401e020601d016c011001e0084366948a36663c836633c0366048401892c238e635620262ae204629a01a620038e335420232ac204329801a314a20401e220201d820401202020110018008038ac3e436493e401492c238864161fe62ae1fc629a010620038834141fe32ac1fc3298010314230801e03080120390c3f838cc3e038cc3d436093e4386935400692ca386641a360632630662b61ec62ae1ec629a00662083863418360332430632b41ec32ac1ec329833631f8006314036003e0386035033602b230601fa1ec01e21ec01d030601381ec01201ec0110006008635e935238092c435e6350380620235e02a035e01e038093c40a892c627e62a414432a237a31d800e3142376334037231c403492c418062a2372620618032a03723144056c38622693662b2935037a92c41d263603786204196336037632a03743290370328036a314235802a036cf48236a328036a31c0366c3d0364935401692c2362632620062ae1fa629a00e6200362332420032ac1fa329800e314235601e0356012035c620035c93c035ec3c40d2c386290936035a6204160036035802903560080382c3c40d0c386332937628e93662fe935237e92c4332637428e63642fe635037e62041e8337415e336237c32b236e329037c31f036e31d03683150360314235402a035401e23509400350640226e940031e6400348634033e334226c634224c940024c640223a940023a640233e634033e3342220940416a334033a328016a01021f063401f0334034ef4a034cf44234a94d23469422326941226a9406304935234492c034a64d03466420326641026a64043046350344620034234d034034a033c34241683352338329033831d0336314230402a030401e0168012032c948032064c032cf480328f48031e64c031c64c40c4c38628a93662fa935032092c031e636031c620415a336031032901da31d8308314218631c031064c2184328030c31c0166010030c334830834c03080400332f4a40c2f440330c4d6288c4262f8c41032ec38032a94a03269420324936032292c031a64c03186420316636031434d031234a4158342030e33501d8329030a31d030631403040420302036016401202f263d02ee63c02d462002b202981fa00840b2c3802fa93602d2620414c03602b602981fe00802fa94c62ccc3802cc62081f800860a0c3802ca620613e036a00c00802f2f4802ec62002ac02981f400802ec93c02eec3c40b6c38628493602ea620415003602aa02981f200802e6f4802e203040aec3802de92c414803602dc02681f000802d063402d064002d6c3e02d493e40b492c02d264102ce635628262a02cc62902ca62002c604102be03e414e02a02a801d81ee0084096c38625093602c662041ba03602a6029822e00802c20344088c38623e93602be62002bc03602ba029820a00802b694c02ac63c02acc3c02b2c3e604ec3802b094161cc93602ae92c02aa63e02a862002a6041619003602a201e029600802a2034029e040029c0340298f48822e04c029602802fec3e40b0c3802fc94102f8937628093602f693502f492c02f063f02e863e02e463702e062b02da62a02d862102c862002c404102c003f02b803e41e2037414a03602b402b02a402902a001f029a01b029400981ec0080290935027e92c027a63d0262620022632901d231d020031440bcc38028a936026e636025e6204154336022a32901d031d01fc314028a94c625cc38025c6200252341024033e61ce33501ce31d01f83140284c3e0282c38025a6200250341023e33e01cc31d01f6314027ec3e60a2c38026c6360258620024e341023c33e614033601ca31da00a314027af480276f480272c3d0270c38026e641026c620024c341023a33e022031d01f03140268330026293e026093540be92c025e641025c62a025a6290258620024a341023833e0256335415632a021e31d01ee3144098c3802529360250935024e92c024c636024a62041bc336021c32901c031d020a31402463340244328023231c0232328408ac380240936023e935023c92c023a636023862002363360234329023031d022e31421a631c022a94c21a431c218031c217a31c217631c219e31c0226c3e6050c38022494161ce936022292c0220636021e620021c3416192336021831e21a031d217431c0208314021833402143400212334020ef48020c63c020a34c0208328016e31c01f433001f46300204c3e0202c3d020093e01fe935400c92c01fc64101fa63201f862a01f6629a00a62001f233201f032a01ee314028ec3e40bac38028c941028893702869360280935027c92c027863f0274637026a636026662b026462102546200248341024233f022c33e41e43374152336022832b021a329021631f01c431d021031b020631501ec31421d263401d26282196334019632821d063401da628219433401a832821ce62801bc34c018a340219232821cc63401ba34c219033421ca62801b834c218e32821de63401de628218632801da64c218433401b634001d663401b434c2182334218032821a63282178334217e334217c31c01d2c3e4046c3801d094101ce93601cc93501ca92c01c863101c662001c0341418a33621a432a21a03292174328016e31401b234c2172328017231c219e32821c063401c0628219c334019c32801b6328407ac3821bc93621ba93521b892c01bc63601ba63501b862021b432901b431d01b231421ae33401ae328218a940018a640618a328418a31c01a632801a634001a864c01a4334019e340019e32801a0634019c34c019a33401803280186328017a328017831c017631c010a03401866400180932602c92c017e625017c620017a335017832a01763140196c3e4040c38019494101929360190935018e92c018c641018a6360188620018432a018232901743280172314016a036216602a216e328016e31c216a028016a01c016603401e8f4a4078f4421e6c4d21e4c4221e2c4121e0c3801e694d01e494201e294101e092c01dc64a21d863621d463521c463401d862a01d462901c462801c262001be34d01b034c01ac34a01aa34221a23362198335217033401a232a01983290170328016c31401680422164036016402a2160935214492c016063501446202116329011631d00ee314406cc382154936214c935214292c015a63601223312114329011a31d00ec314015a64c0156c3801546412140620013433e211231d00e6314013233c0150c3e014ec38014c9410148935213e92c013033e211032900e43140148c40014493e406092c0142641014062a013e629013c620012e33e0120325210e31d00e2314213833401383280132c3c012c3284074c3821349362130935212e92c01346360130635012e620212a329012a31d01283142106328010631c2122c412120c380122941012092c211e336011e32a2104328011a64c210233400fe328010432800fc33400fa31c010a034010464000fe932406692c20fc62520fa62000fc32500fa3140116c3e4064c38011494101129360110935010e92c010c63101086200106336010232a010032900f832800f431420f432800f431c00ea01000e0c3c00f0c3e00ee93e407092c20ec64120e863220e662a20e462920e262000ec34100e833200e632a00e432900e231400de036015ec3e405ec38215c94121589372152936214a935213a92c015c64101586370152636014a635014662b013a620013633f012633e0124337011c331211832b20f6329011831f00f631d00f231500dc31440cc92c20d863520c062a20b862920aa62000d833500c032a00b832900aa31400d6032007602a205801d0058011001c00820d262920a862000d232900a8314205601d0056011001600800cec3c40ccc3e20c894120a692c00cc63e00c834100a6314009a041008c03e20540290054011001200800c892c20bc62a20b262920a462000c432a006c02a205201d005c011001000800c434c00c0c3e00be92c00bc34120a23140098041008a03e00460292050011000c00800b8c3e00b693e00b492c00b264100ae62920a06200096041008803e204e01d000a00800ae93400aac3e00a863e00a662000a434100a231e00a031d009e3140094041008603e006001e204c0110008008009a92c209862a20966292094620009832a00963290094314007a02a204201d004201100220082090028009001c008201c008c92c208a62a20886292086620008a32a00883290086314008402a208001d0080011007e00820466340046334007a04c204001c0040010206e3352062314006e0350062008006e930006801c20686240068324006a930006601c00626300076c3e007493e0072930007092c206c341206432a2060314006c041006402a0060008203e01c005c34c203c028003601c003401c0032028003e01c202c028003001c002e0100048930002c010002a010003a01c202c328003e340003a040002e6240036932003463200326202030335202c31e202a3140030035002c01e002a0080058c3e005693e005492c0052641005062a004e629004c620004a341004632a00443140042041004002a003c01e003801d002801c00200080024c48002204c202001c0020010001cc3e001a93e001893d001663e001462900126202010341200e326200c31e200a31d20083140010041000e026000c01e000a01d000800800d4c3e00d093e00ca92c20c664120c262b20ba62a20b0629209c62000c634100c232b00ba32a00b032900ac31f009c3140092041008e03f007c03e007802b005e02a205a01f202601d005a0130026011001e00900060084352c3e4004c38247c941630093761ea9366292935247492c047c641430063741ea6364292635047a62b04746200470341046233f044233e416233740da336241e32b23b6329041e31f03b631d03923150384314035203e0334037230002b229202a21ea029030001f029201e01ea01d016201300da011000400857daf447968c437840c42f840c41b7dac3859689435840942d84094199a293797da92cd762643d4be642afa8637a66c6358fa862b866c629847e621800262019a23433968337b8403363840335196832b984032a1840329976231f94be31d17da3144fa8043466c041376203734be036176202b14be02a146201f931201e131201d12a401b0fa8013066c011047e0090002008000003f 20 6 13 12 3 6
def s18Data : (Nat → Nat × Nat) := fun i => decodeNode 12 25 0x928669015339929f9a5250cde024671a5073798719c2940cde4a066f812b37929d9a4937cd2320e6c3d1336407d9b2640cd83276692533354c999aa04fcd20156698123348686002f4fcb5324667b10f2d64a199af4ecc9320665bd13324c7d992c42cb561c65ac9432f189d978c41cbc49b65e24b32f1281982636cbc4a065f8d3b2f125997a048cbc1a765aa53b2dd25996e940cb832765b8d0b2d406f96a32b001928659b10f084091962943cab62665625032b8c51958028cac49fe55b10b084091952943ca6014653a4ff299883842034ca492864eb10727409593ac41c9e01b64f007b27809193a943c2101464dbd17214c8193232ac9600e64b80ab259e8990a048c944a1e428123248c8790a043c8501a64700a323807f90af44c8601564300a721803d90c028c8800ee43002321807d90a942c217a763e1903209e898f8c4ec7c4a763e18fb1f003b8fa63cc7c49be10b10b1d58838ea03cc784a163a98c31d926d8ea92dc21620e3131031c926f8c4f44c7049b6313d131b926b8c4936c6b49ae359907188c698ce31cc6700e63398ff1880818c6028c6300e63180ff189259842f4ec5762462fbd3715d8938aef4cc5c61c62b812316929d8ae942c5749662b98af085e9b89064cc487a66293133148c85890c41c4e61c62700db138c8189001dc48620e248d0712462989201cc48313e10b123119e9d87cf4dc3e61ee1f30e30f929d87c942c3e49661f18a70f8057842f4ec227a6e11313b08926b844c40c380276113d130cd885866642c33314e198133089e99860c4cc30021611310b0a9883854c38c2a4a161518a70a808184402ac22621611b10708d285846635c2331061180a308804f84232900161c5f73d1307526b83a637bee61ce090c77069871824637c127a460b8cdf04806f824028c1300e60980cf048c6d7dcc39c0249b60700a703987180433cc0c49be013d2302866f804334c070086038ccf00806f804034c0300e60180cf008c6b7dcf44bf56215fab106fd58717f8332bfc6205fab122fe98717ea642bf51985faa502fd806d7ea62bbee315df7b0e2fc8c537de92cbf03105f79882fb8628002f44bb26215d930e2ec9285764637bb21a7dd92502f98687764040be47a25f0250af80c857c0042be01a15d93d3af5de897aec38bd74a15eb810af5c0997b001cbd801f5eb8d06ec866f764f4ebcd6265e9b0e2f3529d79a940bd04965e7a532f3465379a336bb27a75e13d36f09e89784c4ebc26215e130e2f0929b78492cbc21a75e10d0af08653764334bc018fdd93d12edd88576ec41bb761c5dba506edd25976e642bb731b5db8c52ec806976a01dbb30045d9810aec805600231dbb04985d7b0e298126f4c0936a603105d58c76e9cc4175031eba800edd3a4c698125b4c0941b9a4a05cd24b2e68c85734341b9a19a5cf0ca2e7867f734314b9c00e5cd80fae692594c0c3cb987a25c730f6e3989972ac38b8e4a15c72502e4987172001db9049e5c724b2e386574c0340b88008dc400d6e24011712010b88193d304942df589d6fa930b8461c5be9932e04039702931b7d4965bea502df869d6fa043a607a75bb3d12dd989d6ec935b764965bb013add806f4c0c43b6761cdb398d6dc98716ce03cb7031bdb3a4b2db8c416ce037b670265b480a2da40396d2033b6700fdb380da9812916cac43b457a25b124fad8988568ac39b456215af0cd6d7987168a33cb5c49bda29932d646396b2933b45496da298d2d5987d6a2936b514965a8990ad446836a292cb4519bda28d32d30669698328b4c199da2b0f2d2865768a34cb461a05a30042d1864f68a035a606245a1bd3accde9b666c3cb407a2599b13accd885666c3db3362659db0e2ccd29d666942b334965998ca6cccc8166a04eb3302159980ae9818875b2f44b2e49ed97190acb98855b2f44b2b321595b106b65263650930b2861c56ca50eb6407964a937ad949b56c8d0ac84023642931ad962658e24c2c70c4963a34cb1c496d6ca50ac4d283626940b1349b589a4d6c4d259626634b141a1589a4b2b64c875b2934b107a258424fac2126b61093cb0b312585a4b2c20c4b610620b0832156ca502c1925960a641ad9312d811892c092595d8637aec319d7600c2bf8c575d8011afc312d762502be0c495f0340af8310d7624b2bb4c6d5da635aed31057998d2bb4c695e2626aed3125779882bb466d5da620aec32056cb10ab998815cc942ae649a5739882b98c6d5b2936ae431056ca4f2b88c995c202bad94a656e0132b70c815ba040adc013d6c9932b6803f5b202aa607a7560bd36b058795aaf44ac1626d6098a2b406515a0028ad061ed608d32b39871582641ac131b5609882b0469d582336ac11a65630d02b1866558204eac1021560a532b0806d582013a60621d4e3d12af9883538343a9c19455db0f6ad0685568336ab449655a8072ad8c6356a328ab419ed4e0cdea70c69562c3daac61c55630f2ab9283558342aac19ad4e0caea70681552327a9c19a5538c56a7005154a93ea9d49b54ea4d6a74c6b53a010aa0312d4e9882a7408553a314a9c008d3030e298526f4c2c38a9849b530b0e2a5926b4c2c38a914965490046a48c4952292ca6131bd30b0e2a2d265516930a8c49654598d6984c8151262ba6161c5428cdaa1402350a625a617a4540b0f2a08c69502621a6131a53fb0f69d86514fa932a7649653b18aa9d8c534ec620a7619b53b00d69d8c414c2037a6161e533b0e299d8794e2636a674985378c629b8c414cec3ca6a31853580a29a86334ce93ca6818a53380da984c614ca01fa6102053100d29880374c2008a60015000a4b68c869b4ba92ca321a7d190cde8c9e9d492f4da496275249932959871492936a4949652498da924c994a0640a5031952480da924c69494328a4c0265250102928065492335a32195d193d12909285484941a424965211882908629464037a327a2519b0e28cd28546664ca3c310519810a8cc08346694ca3801b51980a68cc05146a011a3300451980da8c803e00293798a496517a4b262987945af44a25621512b0f6895899452c38a254a151298d2898c8544a62b98a4a6d0fa4b287cc5543e34da1f02750f9886629e8b424643a12315d091882868c41424343a1231050b8d06848087424335a1318a509810a848c41314630a10928503250283929d40c92ca06320505993a818c69412649a067a65039882818687314f449f66274fb18f28098853ecc389f64a74fb250a7d8c993f86409fc318cfb18a67d86993f26209f61a74fb0d0a7d8657314c439d8620cec30e27612873b033c9f049bcec30e27b46653da9369d8496cec250679d26b3ce92c9e7020cf3a4b276066f3b032b9d81a64f10d0278864f3b03159d8620ced24d67692593b462a9da3104ed010a7686293b002b9d81954c5310e6d988536cf449d4620cdb30e26d928736cf449cf4964e7a50a6d8c7939a9379b6496cdb310671d26d38e9359c74964e3a4b26d927938a6379b6315cdb1932704c813826279b6310cdb31066e126d3709359b84964dc18da6e0c413700429b83104db00ae6d8653314c4e9a94a44d9b1366a58713529499a949b4d4a4b26a4c9d3526369a93104d48d3a6a466d35231f98a61c4c818de64187134a63699061c4d198d664188134262b9904964ce18aa670c5333862099c3104c83d2266866f32031f99018acc824d664525932232a991194cc88c5264406d32231499018a4c5188262c68331632998b18a4c580ae62803a0026379537a6cc2b0e261406d30a6359534a0cc124b2608c412a634197e18ecbf0c525f866d2a6c4d97361c4b998da5cc66d2e6c4197661c4bb24b25d86692e604097401b4b9807a54de892a89439547a24b7a50a551e892da94195461c4b524da5a92592a86209683214aa0cae551e892c4c429624964b10d0a5886552a8c4195e61c4af24b25786532a863595b3104ad8c52551e892aac429551a14aa80d65540112aa02a95400e4a9806c0064a0faac4f7d519a4a7c94252cc9d29634e94b0274a5b139f564a128a64e9451a74a2810251809d28ac4d7d592c4a1b10df55e8927cc4293e620c9f30e24f9870faa94f7d592849a25024e929d26892c93432749a19024d869d26804e9344a73ea8d024c8c792629377d5327beac9424b125925864e92c3273ea98ddf564a123ef4e91f7a6c8fb0f2499e8923ec4e91f61ec8fb0e247d29d23e94291f32748f98d9f54c56faa93c91c92848ab13a45589b22ac389154a4c8aa4b2454c9d22a62a7d549e489c94242d89d216c4d90b61c485a52642d25921664e90b31b48598a5f54c632106309087a2473250e399e8920a9428e67a248118f64092831ccf4c90049bc7318923f98711f49368fa49ac7d24b23e92591cc6438e661c47b18da3d8c7b1cc62b8e67a647818f23c06611e234c8f0310c73310a39d8711ce6368e731ac73988239c6851ce0348e80214739882398c50faa9348e10264718d623846811c26277d519446f00a23792a91b86288dc310beabd36341e891a094d8d04a146825063412591a064d8d018e4690072348c951a06428d03103eac94230d28119a94e8c34a0c61a4b230cc8119264e8c3320c618caa30c63d18631d8c318a4618d39f564a1162f4e8b17a6c58bd122c589d162c428b161c458a53a2c528516264e8b1314c588d3a2c468516231e8b118ec5899322c86291623367d5928451313a28989b144c388a249b45125022a926b14492c8a23274510d3a28866d1443348a418cc510c52288654faa01d8a031844fbd1211928708cf4489b02144da50a119e891300428984a0c233d3225926f08c62489461c44824da24126b12092c890496423190e11987111063688800ec4424b222462911201c88831ec2318ae11926110af4486f621437b1061bd8710de02888049ec37a4b21bcc850de63686f31ac3798921e98710ec01c878318c3b18821d8c690de63487419343798d21c06510e204087001343798a6118c510da62184661c43398fa19cc6d0ce635867310433988211868708c32b84619a4318c6e1192830c092c86018d4230c561186490bac3885431b42a18d6150c410a8010858198c2a0ca215863b0a831485418a423192214803f08c941847496423810213862908e62084b004425810211d281090640848015423806a118650faa34c843194421813df5525905031d82818a4143d120dcc6907a64283731041b8cd20e868506e01183700441b81020a128106a02a8281a0419807a0a1e890526358293104148cd60a466905832882c18ec148c520a401105201c8280273ea98a209465104a0377d59283fe3d39ff1e9aff8f447fc6273fe3135ff1870ff894e7fc4a13fe1939ff0c52ff834e7fc1a13fe0c79ff063aff864c81418a3fe250204809cff86348100213fe0079ff066101af447fd6213feb105ff5870ffa9427fd4a0bfea4b1ff4c84ffa6367fd19a4010ca200867affa3357fd18a3fe8039ff4010ffa01c7fc01b3ea8ca1fe8056fab2507e66273f33135f99870fcc94e7e649b3f324b1f98c9cfcc6367e61a73f30cd9f98098fda3197e61a63f58c51f98c80fd204e7e61943f380d9f98054fab2507d66273eb3135f59870fac94e7d61a63efa4b1f58c9cfac6367d63103eb0d39f5866cfac0407d80273eb00d9f58052faa0130017a219bc941f35882f9a3407cf1943e78d25f3409cf9a9433377a2bd898a5f20080f920267c87a23d88071f18c90f8a9437b11a43e1990dec4c68f7e31c7bf00e3df98fdec4686f623347bb1943dd8cfdec4086f62f447b261c3d918f9ec8c6af643357b20143d980c5ec8084f629423377a2bc7b109eac06af560287ac0193d5bd11e3c038f526487a8621bc78d21e98c86f1e6407a218e3d10071e88c7ef1e34378f3263ce8d01e74650f3a33f78f021bc7a4d1e69e88f20c3879049f3c80cf1e5926af2033579019a3c98cc5e40038f220317900213c7a504cde4a0f0cf4e7867a23c40071e28c7cf100427887a63c32539e1926e66ec3877949bbbcbd11e01278f0204278049b3bcbd11df1278efa04277c49abbcb0e1de9258ef292c3379283b8a501dd929cee29417714963b88cd1dc8692ee26433377a2bab2505dacc80eda62676b014bb5bd11d58690ed26437567a23b030e1d80c6cec06357604963b198d1d80c68ec233e7603213ab18add59870eb663675b3103ad9881d58686eac32875819fbab010dd58c8466f2507457a73a2bd35d15e88e8a3487506273a2b109d15870e8a94e7454a13a29939d14c68e926427451a63a30d01d18662e8a62b337621b9cbd11cfcc84e7e33474002139fb105ce5e88e7ac38739195b9c8d01ce864ee726293379283980d21cd9282e6092c7303273980d21cc8c82e606297301a199bc941c71890e5af4e71c7a6b8e30f1ca9e88e38c4e71c62138e30f5c71898e4ac3871c4a738e2509c70c9ce38c3c720320b8e18a5c7069ce3834271c19599bbd11b8d886dc6f4471649eb8b0109c59884dc6f44713021389b105b8de88e1c93170e61c387a4c1c39870dc69436e319e385a4ddb8de88e0e64270718eb83a4c5b8d898e06940704498381a4b5b8d870df29426f949b37ca4d5be5258df26426f931a37d0cd1be8084df292c6e31a1b71bd11bbcc78dea9426ef312379a4b1bbc668de26256ef3103778d09b8c66edc6f446e849e375b109ba1262dd092c6e819ab718cadb8c698dc83406e4193b718ca8cdd278dc32506d462736a2521b7989ada8c386d44a4b6a24d9b51258da864e6d431b36a18d5b5069cda83366d418f99b98c5b44c60da2f446a84a1b543d11b34084d9a9426a87a236498f5b24084d929416a87a6363a4ddaa0c48d8ac386c149b360a4d5b05258d8292c6a8321b5430e1af4c6cd7a63d6a8315b543d31ae0c78d7004c6b8310b543109aad870d566366ab31ab559881aac684d569346b00213558105aac652d583146ac0203559881aa0686d5032b6a818e99bc941a3189cd18c4d68c61c3462539a30c6cd1862968c4a034f8d39a31e88d3494269a49634d0ca9a68698d18c4c6974a634b8cd9a31e88d1ac4268d620b46b0e1a35284d1a94168d4963469909a3466cd1a33468c18d99bbd35989e88cc494d6624a13312505989258cc464d66200e3419929989e88cee9426774a0b3ba4b19dcc84cee01d67761c33c18d99e0c6acf062067800e33b9921988080ceaf4867432133118a5988684cc464c66f1a43378ca998863ccc431d662192335b0e1998c6cccc6356663103330cc5998638cc43406631943318c6998862a66ef4561b621b0db0e186cc86c36c3865c320b0d9931968c6ec36c38656320b2b00d9958c6cc36c386524a0b2900d9948c6ac36c4c64f62032798ad86d258c9264164931532498a5924c40c9262061b1a1b0d993190c650c863406440083218cfd86de88c5ec3862f320b1798d98bcc6ac5e62062f19b3178ca18e863ac5e01c63800931780458bd870c6092c6301953180ca58c0628c600086300083178cf986c66ec3603462c61f31330e1898682c4c32862819b3130c5189866cc3664c62418fb0db0e1871282c3893661c49ab0e24b1870c6cc3862061c18eb0d8c50cde4a0c129416094963049939824c82c12f4461061c30818d1848c84c2062061032030498a5824680c1a32a60918eb048cd1828628c1204333719a3038c91819e8aaec6296021a03018c99809e88aec6435767a22fd98a17f9870bf601c5fc01eafd98d55d9880bf06405f8315abb30e17d0c52be86205f43102bb0d0d5d9e88bd8c385ec19aaf60ca57b0628bd803e5ec1a12bb0ca17a867eaecf445e161c2f098d1798c84bc26205e118e2f18cc978407abc233557661cae00c69779870b809375c01942eda4cd70125ab80c385d84962e000f175866eb80c385cb4962e5988172c654b963295cb3102e70c51738650b963285cc0192e58cd9700656b8031f5c04962e21881710654b883145c418a2e000dd700038b820335c019a2bb25016f0c80b783405bc18fabb3d116cd26ab6692c5b331aad9a5016d8c40b666345b41952d98c755d8680b6201f5767a22cf24d5678c48b5a92c59e312acf1881678084b3c03559e61c2d024b1680660b4a6365a018c2d19881680632b403145a001a2cf00a567803caec34059c009abb3d1165cc6ab2e62059718a2cb80455d8c80b2404059219a2c980a164801eaecc4c58b1a02c70cd1638690b1633458b0082c580255d9870aee9425771a0abb8d01618652aee31457701a2c100a160807caee036577014abba4b15e4c40af203557900e2bd80a95e4010af2028577008abb80215d808466e92c554315aaa30e15b9258adc63656e31aab700a95b8c52aa83435541942b58cfd550656aa831f5544962b218f5590080aca62056418eaaa0d31584668ac231b55400e2af9921574638aba31555461c2aa9905554c40aaa01055819f2aa8cd955463aaaa31455402099b98ad280c40aa26204a061c2a424d9521258a906365481942a58cd9520068a9202554818fa5024b14d8c56a6c6215363102a198814d8656a6c92c53f18a29f8ca94d8c40a7a32953619429b0cd14e803ea6c63453701a29b806d4d863a940f445303102980d094c0650a6231d53001ba5024b1494c68a5a629525015292807949403aa4a62052718a2938071494010a4a0334a0498291b0e1455284a2a936515498a8aa501479258a2a63651549828d8cd5454668a3231d51500828b80f945406ca2a01f4a049628518f5428c54a1462050a19e2878d09428654a1433450c194a8500a94280269406374f6315a7b1881418c409ec3374f6199a7b24b1404628a023314f618fa7b0cc13f862a9ec9364fa18a27d00d93e86289ec0374f6019a7b007d3d802294092c4eb3212758ca93ac63a9d60424eb015275a4b13b0c409d802a4ec014275803d280c829a66204d31a0a698cf934cc409c83364e419e269b0f138866c9a63284e018ea6980d934c0209ba0324d301e26d807934c0249a60114d318a26b00953580209a601c4d400726980252818729420184d0496a50a4b128466e94292c4cc19aa508d013286569429404c818fa50988131066a9883144c418a25080dd2840389820334a161c25ca4b12e466a9723144b901525c80712e80229720324a1015a50a4c92c52589626204b149825980d52c401096202a4a100e257809d28468095a0134a149625118d5288c409443144a219a253807928803a9446204a300425180712880229420084a002019bc94121de9c90ec4e4877a224db13121d29c90e64e48762624b990521cc8092a6294876262498c7521d28092064c49018a2438d0123809c90e33548819a2458c7522002291000848802624380accdde88770c433b87a22411909209884770f4447e4a123f19091f9882770f4447c61c1dc250cee1e888ea93e47549aa3aa4f11d92588ea9423b862023918d11c9e888e29413b849a23718a11b98728b493546b315235b0e11686788d293745a314233b0e11946528ca93245a61c230a4c91852608c292c45a19ba2d0cd11786668b403745a00e22d80cd1692807709363b861c22b24d9159258770f4444f49aa27a4b113cc4089e03445001ea279908ee1e88894c4244a4a12251909128c6c7709404473202238d0cee1e8887e94243f49621f98810fcc6888234243f19521f8d08ee129887863443c19b9dc3d110b588485ac3842d4a1216a5050b5870866932433496219a5010b525885a64242d31b2168cd10b868485a3353b84a62158cacee1e88824c42412620a0930e10492848249364124962091909048c828246204121a12090cd904866a824c3841549b20aa4b1054c6c82a62041519b20a8cd505462882a33441201a209809504863a7709404100219dc2531034c6881a0373b87a220230e1010c8480892c4083202020d0901008480801140401b1dc31310080267703304007a21f63108fb18827d8c383ec4a11f62504fb18707ea9323f54981fba4b0fd46627ea9403ec49b1f624b0fb0c847d86363ec19a1f78cf4fb0c687da3143ec0089dc3130f940987ca9403e80201f29900f980507ca00f3b84a01ef1930f792807c23483de31a1ef8040f78012770c383b94a09dca4d8ee526a77292c3b931b1dc98d4ee52587a26353d13131e89890f48c407a26343b93151dc9880ee468477292c3c63151e318a4f18c4078c32a3c61949e30c50f186807723363b91951dc98d0f0468078203e3b90201df80d8ee4c687783403bc0149dc80a0ee80227720083b801519bc940e6989c734c4d39a61c1cd2538e6926c73492c39a3271cd18d8e68c6a73433639a1949cd0d30ea863273431439a1a01d38138e6925873a62a39d3101ce8ca8e7466874232939d00e9ce8034e7401073a04c39a6261cd80d8e6803e66ef443384a199c3d10e5408472a9423387a21c90108e49282670c3838f49b1c7a4b0ce0c86670f4438a3101c50cf8e28c8467062b33831099c3104e0587070263638131a9c09880e040847026203381a199c0cacce1e886f2c423794961bc8d08de46286f232a33818f99c18c0dd9e886e29423714a09b8a4b0dc4c7a6e231d3381a61b78c6cce06386da31533861c1b29904d94c6c6ca6353653101b28cd8d946286ca3143387a21ae18d4d70c406b894036018a1ae0078d700226b800835c02119c1880d1c63e68e31534718a1ab8c50d1c06e68e03334700f9a3804cd1cc406a03313500089a3803cd1c02069a0093474961a40cd4d206286900083480041a38100ce1e88672c423394a119cb0e0d092806726423391a119c98d0cf862867294033c00899c98d0ce801067202a33800e99b804400525848092c3324961998c74cc8c9048003433062a19798ac90187064402832c4a499124b0c88c6c64463532200e19398f4c94c4064a63432219a19180a8c88c524812543203109200d0c900ca863a32b2404a4189bd20c6925862692c3171a118b8d20c4d29062a3353130151898ca890188460cf4831062098330e0c1928460c92c306620984b0e0c2525861264830631a98300a8c1865248093430231a18198d0c0863e4809422f37a417fa504bcd2585e69412fb49617d9920bcc0385f263d2f331a17b98a4bccc405e633c2f400f1798c74900c825de0102f019f177bd20b692905dac382da7a417598d8b69e905d0c482e831a96d3d20b98c405b46352e33101718d20b69e905be0342e061e16f8cd8b69e905b6c3c2dc19416d8c74b686284800112d81a41658cd4b2c6685aa31d2cb1a416980d4b2c03a5963482d00089658d00b39e905980482cc00416580a890125857e62a2bf19515f8cd0b1865257e3142bf4a416180a8afc05257e0112bf00415f8078900c405549482bc18f9550c54aa806e55401f2aa31015b8078aa926c5629352b149615898d8ac4c4056201d2aa00995524b0aac6545563292ab18a1558020aa8038480c482a87a2143a508a1d28250e92c28732114398d0a88c5250e3422871951438c78a1c63a50e32429c61c14b98d8a5cc6a52e62029719894b8c70a1c08450e02a2871941498078a1d27852032429061c14418d8a20c6a5106202881989440ca0a2863a51031428800e1438048900c5250832628449e141b0e0904c6e482c3828031b120a4f09f98704fa63524131e13da4b09e4c544f262024119b920b0e09cc6504ea33627318a1398cd890463e48293c27061c13124d898926a4c492c26231b131188098866c4c432a26219493118c09992584c632a26318a1318ca098863a48231c26018a92080dc90403e48293c25c61c12c24d896006c4b002925800f120804c9052784a832425461c12498d8924c6a4926202491941278cf4924c6a49862024c19e1248cc492462849201124102012300a091801e48233c24201e12180409080124820102400048009904008c5600464123b31011d9880008c404723410024961190ca88c925846862023419411900448c867e00462022218f91124b08a8c4045432a22a18a1158ca08a863a444328228009911188088c65044a31d22318a111804488867c004c4d21061c10825348412944209362107a410da4b084125843062021832610818d884069a4203342141a51080d3084465042233621018f80125047712583b892c20c3208ee18fc770c563b8f48207326103988477066840ac3d201320900988080406a4026201dc4960ff18807f86823b894c1fb1a60fd8cac7712823e692c1f33100fb99007cc6823e63401f418a0f98ca8770c823dc6201ee18a0f78d007b86523b83351e11998f08c7c7846363c2c3c1e71a00f38c547852623c43351e218a0f100a47886283c23281dc3260ee8d007786683ba01f1dc18e8013d28728c823b2f481ca7a40eb9934729e903a8c3c1d43100e50d307286983a231e1ca3208e598c0738c40396c3c1cc1a08e58c7072862a004c3f1c319a8e3b0f470d87c3883411c401a8e18c5000987835493c1c03100d50c7c6a92583706201b81950dc0ca46e06283723281b818e8d53d206d463836a3151aa61e8d8a4d46c46643623141aa61e0d5a4f06b8c403560291ab0040d580786a807c0046401a87a50cdbd1066cc9a3366341a43210cd988066c69a33634a19b19a0cf8d0866c65033a31d19b18a0cd80dc009e94302c4d18161c0c0bd20659294302f481944a10c0a4d860525830292c18e31b0c71880638c9830264218131b0c08d3460469430264c18819a8c08cd061863a30204018418a0c0810860406c30201f00261f0a525045292982fa93714a49a8a524b0529e902f263f14a61e0baa4f05d8c402ea63e14a7a40b998dc5280602e262b14a4960b700985b8c5429462114a61f0b2a4f8594c822ca64016831a8b298a4594c402ca62014a3100b181045280682c203f14a3100ae80d85740522ba03e14a4a60ad80ac52987c2a69411534960a9b0f0558c7c2a66201530208a980a45280682a201f14a0200a700d0538036294f4814b0140a5802452803c00493514861f07b25043d929828a9370f649b07b30f85058702829350f661f09fa4b03d9e9027a63f0f67a409d98dc3d987a26cc3813632089b18804d8c6c1ec33013431587b18843d927c25693512b32089598a84acc5225662012b19a89598803d926c24a93512549609298d8494c4024a3410f619a0910ca048867e1ec93611749a88ba4b045cc6c22e62011719b08b8ca445c65023231d11718a08b8cf83d929822a32b0f661f087250443925821c63610e3100870d044386521ec33410c18f87b0d0042466821231b0f67a408218f041069820832810418a87b30f83dd87a1ee93e0f749a87b99043dcc641ee62a0f731487b98c03e86641ee32a0f718a07b8c503d803a004f4a0b24a685925082c928216492c0b231407799282c8c981da62a0b231a07598a42c987c1c69410e349b071a4d438d2581c66310e331007198a02c8c401646280e01a685918d8364c6a1b26200d919406d8c743646281b234c0b219406b8d282c868416464c0d21a00698cd03486541646340cd1940678d3033466819a3290b261f05ca5042e526c1729350b949605c99042e4c6c1726200b93200618ca82e46521729320bb31285d98802ec66a17632a0bb18a05d8ca02e46281723280b218e05b8c502c803816a0420b201a05980a82c80260046350b061f03719041b8c9815a63706e61c05519042a8c6c0dcc3e0a661c0532504298c6a0dcc400a431583724f8278c8213c62a09e31484f1880278c400dc32809c19f83718d825187813263509431004a0ca025863a12831409419f0370cdc1b928211e92c08f1950478cc41b8c9811a31f06e61f03e25041f126c0f893507c49603e18c41f006810a62007c19b03e19002086540f832907c49903e8c941f46280fa32807c18e8370c701e862a0dcc3e06f49f0378d041bc0200ea33206f1950378ca41bc6280dec3c07001b0378c501b802200433506b019035b0f800c6520d293e00361e03398f819925800692c0641a08018d30188656006c3e05e49602f0d04178654006c3e05949f02ca4b0164c820b232900349a02b8c7c00d87c09e63e04f3100278d0413c63c09e31d04f18a0278c5000d25809432a04a1948250c5012808200601c04801f801a4b00fc65407e32903f18a01f80a80fc03808201103f00401f80f800c09807a02b00361f01824f80c126006092c03049801b81040c126006632403400e01980a80c0c600620080300150018d300b8026006c3e01449f00a24b0050c8202862a01431480a188005068202893002419500a0c5005008202802a0141a000f807805008003a01d01449900a98c8054c4002a03501531200b807805401002a01c014008801b120040098020010010004801b0f801127c00893d00431f00218a4010c40008041004013002007801003a008008004004001802000801000203f000 i
def s18Tags := dagTraceTags s18Mask 70 (dagTagBases s18StockWords 0x7fffc000003fffe0000000000000ff807f00000000000001ffffe0000ff000000000007fc0003fe00000000000ffffffff 0xa858509783c2838103159409090425211223290e92124a42522442028506241424240806060c08783070783006060c00103030183 70) 10 s18Data
def s18States := dagTrace s18Mask s18StockWords 10 s18Data
def s18Move0Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be709398d5a909398a320820 5 i.val)
def s18Move0Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be709398d5a909398a320820 5 i.val)
def s18Move1Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x64c91079dac5aa7175024188a0 5 i.val)
def s18Move1Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x64c91079dac5aa7175024188a0 5 i.val)
def s18Move2Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x643d3091d8d5aa3375023208a0 5 i.val)
def s18Move2Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x643d3091d8d5aa3375023208a0 5 i.val)
def s18Move3Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x129d12a310a1042281bdae3898b 5 i.val)
def s18Move3Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x129d12a310a1042281bdae3898b 5 i.val)
def s18Move4Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0xf8d10a30ca1042692498e389ab 5 i.val)
def s18Move4Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x1249a6aa1025041111bda77098b 5 i.val)
def s18Move5Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x1249a6aa1025041111bda77098b 5 i.val)
def s18Move5Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0xf8d10a30ca1042692498e389ab 5 i.val)
def s18Move6Map (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0xf41a2aa0c250413324987709ab 5 i.val)
def s18Move6Inverse (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0xf41a2aa0c250413324987709ab 5 i.val)
def s18MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21))) := [([([(0x114ce7, 0), (0x1108, 1), (0x20000, 2), (0x8000, 3)], [(0x2210, 1), (0x80000, 2), (0x40000, 3)])], s18Move0Map, s18Move0Inverse), ([([(0x5bc1d, 0), (0x2, 4), (0x80, 7), (0x100, 9), (0x200, 10), (0x40, 14)], [(0x20, 4), (0x4000, 7), (0x20000, 9), (0x80000, 10), (0x100000, 14)])], s18Move1Map, s18Move1Inverse), ([([(0x10c05, 0), (0x1008, 1), (0x8000, 3), (0x2, 4), (0x80, 7), (0x200, 8), (0x100, 11), (0x40, 14)], [(0x2010, 1), (0x40000, 3), (0x20, 4), (0x4000, 7), (0x20000, 8), (0x80000, 11), (0x100000, 14)])], s18Move2Map, s18Move2Inverse), ([([(0x80104, 0), (0x40000, 2), (0x8, 4), (0x400, 6), (0x220, 8), (0x40, 9), (0x10, 10), (0x3, 11)], [(0x100000, 2), (0x80, 4), (0x10000, 6), (0x22000, 8), (0x8000, 9), (0x4000, 10), (0x1800, 11)])], s18Move3Map, s18Move3Inverse), ([([(0x4, 0), (0x20000, 2), (0x10, 3), (0x8000, 5), (0x400, 6), (0x20, 8), (0x140, 9), (0xb, 11)], [(0x200, 1), (0x100000, 2), (0x80, 4), (0x10000, 6), (0x1000, 7), (0x84000, 10), (0x800, 11), (0x42000, 12)])], s18Move4Map, s18Move4Inverse), ([([(0x4, 0), (0x100, 1), (0x40000, 2), (0x8, 4), (0x400, 6), (0x20, 7), (0x210, 10), (0x1, 11), (0x42, 12)], [(0x80000, 2), (0x80, 3), (0x100000, 5), (0x10000, 6), (0x2000, 8), (0x28000, 9), (0x5800, 11)])], s18Move5Map, s18Move5Inverse), ([([(0x20204, 0), (0x10, 3), (0x8000, 5), (0x400, 6), (0x20, 7), (0x109, 11), (0x42, 12)], [(0x80, 3), (0x100000, 5), (0x10000, 6), (0x1000, 7), (0x84800, 11), (0x42000, 12)])], s18Move6Map, s18Move6Inverse)]
def s18Moves := dagMoves s18MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Autos : DagMovesOK s18Mask s18Goal 21 s18Moves := dagMovesOfCheck (by decide +kernel)
def s18Check := dagCheckNode s18Mask s18Goal s18Chart (dagKnownCloses s18Goal s18Cuts) 3304 s18States s18Moves s18Links s18Sample s18Tags
def s18RootAt (token : Nat) : Bool :=
  let s := rootState s18StockWords 10 token
  !dagAllowedRoot s18Witnesses s.2.1 || dagLocal s18Mask s18Goal s18Chart (dagKnownCloses s18Goal s18Cuts) s ||
  dagRef 3304 s18States s18Moves s18Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18RootBlock0 : treeBlock 0 64 s18RootAt = true := by decide +kernel
theorem s18Roots : dagCheckRoots s18Mask s18Goal s18Chart (dagKnownCloses s18Goal s18Cuts) s18Witnesses (dagRef 3304 s18States s18Moves s18Links 0) s18StockWords 10 = true := s18RootBlock0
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
theorem s18Block928 : treeBlock 928 8 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block936 : treeBlock 936 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block952 : treeBlock 952 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block968 : treeBlock 968 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block984 : treeBlock 984 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1000 : treeBlock 1000 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1016 : treeBlock 1016 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1032 : treeBlock 1032 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1048 : treeBlock 1048 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1064 : treeBlock 1064 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1080 : treeBlock 1080 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1096 : treeBlock 1096 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1112 : treeBlock 1112 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1128 : treeBlock 1128 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1144 : treeBlock 1144 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1160 : treeBlock 1160 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1176 : treeBlock 1176 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1192 : treeBlock 1192 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1208 : treeBlock 1208 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1224 : treeBlock 1224 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1240 : treeBlock 1240 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1256 : treeBlock 1256 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1272 : treeBlock 1272 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1288 : treeBlock 1288 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1304 : treeBlock 1304 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1320 : treeBlock 1320 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1336 : treeBlock 1336 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1352 : treeBlock 1352 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1368 : treeBlock 1368 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1384 : treeBlock 1384 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1400 : treeBlock 1400 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1416 : treeBlock 1416 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1432 : treeBlock 1432 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1448 : treeBlock 1448 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1464 : treeBlock 1464 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1480 : treeBlock 1480 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1496 : treeBlock 1496 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1512 : treeBlock 1512 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1528 : treeBlock 1528 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1544 : treeBlock 1544 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1560 : treeBlock 1560 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1576 : treeBlock 1576 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1592 : treeBlock 1592 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1608 : treeBlock 1608 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1624 : treeBlock 1624 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1640 : treeBlock 1640 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1656 : treeBlock 1656 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1672 : treeBlock 1672 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1688 : treeBlock 1688 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1704 : treeBlock 1704 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1720 : treeBlock 1720 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1736 : treeBlock 1736 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1752 : treeBlock 1752 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1768 : treeBlock 1768 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1784 : treeBlock 1784 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1800 : treeBlock 1800 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1816 : treeBlock 1816 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1832 : treeBlock 1832 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1848 : treeBlock 1848 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1864 : treeBlock 1864 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1880 : treeBlock 1880 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1896 : treeBlock 1896 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1912 : treeBlock 1912 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1928 : treeBlock 1928 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1944 : treeBlock 1944 5 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1949 : treeBlock 1949 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1965 : treeBlock 1965 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1981 : treeBlock 1981 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block1997 : treeBlock 1997 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2013 : treeBlock 2013 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2029 : treeBlock 2029 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2045 : treeBlock 2045 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2061 : treeBlock 2061 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2077 : treeBlock 2077 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2093 : treeBlock 2093 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2109 : treeBlock 2109 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2125 : treeBlock 2125 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2141 : treeBlock 2141 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2157 : treeBlock 2157 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2173 : treeBlock 2173 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2189 : treeBlock 2189 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2205 : treeBlock 2205 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2221 : treeBlock 2221 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2237 : treeBlock 2237 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2253 : treeBlock 2253 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2269 : treeBlock 2269 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2285 : treeBlock 2285 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2301 : treeBlock 2301 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2317 : treeBlock 2317 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2333 : treeBlock 2333 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2349 : treeBlock 2349 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2365 : treeBlock 2365 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2381 : treeBlock 2381 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2397 : treeBlock 2397 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2413 : treeBlock 2413 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2429 : treeBlock 2429 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2445 : treeBlock 2445 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2461 : treeBlock 2461 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2477 : treeBlock 2477 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2493 : treeBlock 2493 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2509 : treeBlock 2509 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2525 : treeBlock 2525 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2541 : treeBlock 2541 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2557 : treeBlock 2557 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2573 : treeBlock 2573 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2589 : treeBlock 2589 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2605 : treeBlock 2605 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2621 : treeBlock 2621 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2637 : treeBlock 2637 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2653 : treeBlock 2653 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2669 : treeBlock 2669 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2685 : treeBlock 2685 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2701 : treeBlock 2701 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2717 : treeBlock 2717 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2733 : treeBlock 2733 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2749 : treeBlock 2749 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2765 : treeBlock 2765 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2781 : treeBlock 2781 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2797 : treeBlock 2797 15 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2812 : treeBlock 2812 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2828 : treeBlock 2828 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2844 : treeBlock 2844 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2860 : treeBlock 2860 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2876 : treeBlock 2876 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2892 : treeBlock 2892 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2908 : treeBlock 2908 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2924 : treeBlock 2924 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2940 : treeBlock 2940 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2956 : treeBlock 2956 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2972 : treeBlock 2972 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block2988 : treeBlock 2988 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3004 : treeBlock 3004 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3020 : treeBlock 3020 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3036 : treeBlock 3036 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3052 : treeBlock 3052 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3068 : treeBlock 3068 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3084 : treeBlock 3084 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3100 : treeBlock 3100 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3116 : treeBlock 3116 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3132 : treeBlock 3132 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3148 : treeBlock 3148 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3164 : treeBlock 3164 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3180 : treeBlock 3180 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3196 : treeBlock 3196 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3212 : treeBlock 3212 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3228 : treeBlock 3228 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3244 : treeBlock 3244 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3260 : treeBlock 3260 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3276 : treeBlock 3276 16 s18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block3292 : treeBlock 3292 12 s18Check = true := by decide +kernel
theorem s18Verified : treeBlock 0 3304 s18Check = true := (@treeBlock_merge 0 1656 1648 s18Check (@treeBlock_merge 0 832 824 s18Check (@treeBlock_merge 0 416 416 s18Check (@treeBlock_merge 0 208 208 s18Check (@treeBlock_merge 0 96 112 s18Check (@treeBlock_merge 0 48 48 s18Check (@treeBlock_merge 0 16 32 s18Check s18Block0 (@treeBlock_merge 16 16 16 s18Check s18Block16 s18Block32)) (@treeBlock_merge 48 16 32 s18Check s18Block48 (@treeBlock_merge 64 16 16 s18Check s18Block64 s18Block80))) (@treeBlock_merge 96 48 64 s18Check (@treeBlock_merge 96 16 32 s18Check s18Block96 (@treeBlock_merge 112 16 16 s18Check s18Block112 s18Block128)) (@treeBlock_merge 144 32 32 s18Check (@treeBlock_merge 144 16 16 s18Check s18Block144 s18Block160) (@treeBlock_merge 176 16 16 s18Check s18Block176 s18Block192)))) (@treeBlock_merge 208 96 112 s18Check (@treeBlock_merge 208 48 48 s18Check (@treeBlock_merge 208 16 32 s18Check s18Block208 (@treeBlock_merge 224 16 16 s18Check s18Block224 s18Block240)) (@treeBlock_merge 256 16 32 s18Check s18Block256 (@treeBlock_merge 272 16 16 s18Check s18Block272 s18Block288))) (@treeBlock_merge 304 48 64 s18Check (@treeBlock_merge 304 16 32 s18Check s18Block304 (@treeBlock_merge 320 16 16 s18Check s18Block320 s18Block336)) (@treeBlock_merge 352 32 32 s18Check (@treeBlock_merge 352 16 16 s18Check s18Block352 s18Block368) (@treeBlock_merge 384 16 16 s18Check s18Block384 s18Block400))))) (@treeBlock_merge 416 208 208 s18Check (@treeBlock_merge 416 96 112 s18Check (@treeBlock_merge 416 48 48 s18Check (@treeBlock_merge 416 16 32 s18Check s18Block416 (@treeBlock_merge 432 16 16 s18Check s18Block432 s18Block448)) (@treeBlock_merge 464 16 32 s18Check s18Block464 (@treeBlock_merge 480 16 16 s18Check s18Block480 s18Block496))) (@treeBlock_merge 512 48 64 s18Check (@treeBlock_merge 512 16 32 s18Check s18Block512 (@treeBlock_merge 528 16 16 s18Check s18Block528 s18Block544)) (@treeBlock_merge 560 32 32 s18Check (@treeBlock_merge 560 16 16 s18Check s18Block560 s18Block576) (@treeBlock_merge 592 16 16 s18Check s18Block592 s18Block608)))) (@treeBlock_merge 624 96 112 s18Check (@treeBlock_merge 624 48 48 s18Check (@treeBlock_merge 624 16 32 s18Check s18Block624 (@treeBlock_merge 640 16 16 s18Check s18Block640 s18Block656)) (@treeBlock_merge 672 16 32 s18Check s18Block672 (@treeBlock_merge 688 16 16 s18Check s18Block688 s18Block704))) (@treeBlock_merge 720 48 64 s18Check (@treeBlock_merge 720 16 32 s18Check s18Block720 (@treeBlock_merge 736 16 16 s18Check s18Block736 s18Block752)) (@treeBlock_merge 768 32 32 s18Check (@treeBlock_merge 768 16 16 s18Check s18Block768 s18Block784) (@treeBlock_merge 800 16 16 s18Check s18Block800 s18Block816)))))) (@treeBlock_merge 832 408 416 s18Check (@treeBlock_merge 832 200 208 s18Check (@treeBlock_merge 832 96 104 s18Check (@treeBlock_merge 832 48 48 s18Check (@treeBlock_merge 832 16 32 s18Check s18Block832 (@treeBlock_merge 848 16 16 s18Check s18Block848 s18Block864)) (@treeBlock_merge 880 16 32 s18Check s18Block880 (@treeBlock_merge 896 16 16 s18Check s18Block896 s18Block912))) (@treeBlock_merge 928 40 64 s18Check (@treeBlock_merge 928 8 32 s18Check s18Block928 (@treeBlock_merge 936 16 16 s18Check s18Block936 s18Block952)) (@treeBlock_merge 968 32 32 s18Check (@treeBlock_merge 968 16 16 s18Check s18Block968 s18Block984) (@treeBlock_merge 1000 16 16 s18Check s18Block1000 s18Block1016)))) (@treeBlock_merge 1032 96 112 s18Check (@treeBlock_merge 1032 48 48 s18Check (@treeBlock_merge 1032 16 32 s18Check s18Block1032 (@treeBlock_merge 1048 16 16 s18Check s18Block1048 s18Block1064)) (@treeBlock_merge 1080 16 32 s18Check s18Block1080 (@treeBlock_merge 1096 16 16 s18Check s18Block1096 s18Block1112))) (@treeBlock_merge 1128 48 64 s18Check (@treeBlock_merge 1128 16 32 s18Check s18Block1128 (@treeBlock_merge 1144 16 16 s18Check s18Block1144 s18Block1160)) (@treeBlock_merge 1176 32 32 s18Check (@treeBlock_merge 1176 16 16 s18Check s18Block1176 s18Block1192) (@treeBlock_merge 1208 16 16 s18Check s18Block1208 s18Block1224))))) (@treeBlock_merge 1240 208 208 s18Check (@treeBlock_merge 1240 96 112 s18Check (@treeBlock_merge 1240 48 48 s18Check (@treeBlock_merge 1240 16 32 s18Check s18Block1240 (@treeBlock_merge 1256 16 16 s18Check s18Block1256 s18Block1272)) (@treeBlock_merge 1288 16 32 s18Check s18Block1288 (@treeBlock_merge 1304 16 16 s18Check s18Block1304 s18Block1320))) (@treeBlock_merge 1336 48 64 s18Check (@treeBlock_merge 1336 16 32 s18Check s18Block1336 (@treeBlock_merge 1352 16 16 s18Check s18Block1352 s18Block1368)) (@treeBlock_merge 1384 32 32 s18Check (@treeBlock_merge 1384 16 16 s18Check s18Block1384 s18Block1400) (@treeBlock_merge 1416 16 16 s18Check s18Block1416 s18Block1432)))) (@treeBlock_merge 1448 96 112 s18Check (@treeBlock_merge 1448 48 48 s18Check (@treeBlock_merge 1448 16 32 s18Check s18Block1448 (@treeBlock_merge 1464 16 16 s18Check s18Block1464 s18Block1480)) (@treeBlock_merge 1496 16 32 s18Check s18Block1496 (@treeBlock_merge 1512 16 16 s18Check s18Block1512 s18Block1528))) (@treeBlock_merge 1544 48 64 s18Check (@treeBlock_merge 1544 16 32 s18Check s18Block1544 (@treeBlock_merge 1560 16 16 s18Check s18Block1560 s18Block1576)) (@treeBlock_merge 1592 32 32 s18Check (@treeBlock_merge 1592 16 16 s18Check s18Block1592 s18Block1608) (@treeBlock_merge 1624 16 16 s18Check s18Block1624 s18Block1640))))))) (@treeBlock_merge 1656 821 827 s18Check (@treeBlock_merge 1656 405 416 s18Check (@treeBlock_merge 1656 208 197 s18Check (@treeBlock_merge 1656 96 112 s18Check (@treeBlock_merge 1656 48 48 s18Check (@treeBlock_merge 1656 16 32 s18Check s18Block1656 (@treeBlock_merge 1672 16 16 s18Check s18Block1672 s18Block1688)) (@treeBlock_merge 1704 16 32 s18Check s18Block1704 (@treeBlock_merge 1720 16 16 s18Check s18Block1720 s18Block1736))) (@treeBlock_merge 1752 48 64 s18Check (@treeBlock_merge 1752 16 32 s18Check s18Block1752 (@treeBlock_merge 1768 16 16 s18Check s18Block1768 s18Block1784)) (@treeBlock_merge 1800 32 32 s18Check (@treeBlock_merge 1800 16 16 s18Check s18Block1800 s18Block1816) (@treeBlock_merge 1832 16 16 s18Check s18Block1832 s18Block1848)))) (@treeBlock_merge 1864 85 112 s18Check (@treeBlock_merge 1864 48 37 s18Check (@treeBlock_merge 1864 16 32 s18Check s18Block1864 (@treeBlock_merge 1880 16 16 s18Check s18Block1880 s18Block1896)) (@treeBlock_merge 1912 16 21 s18Check s18Block1912 (@treeBlock_merge 1928 16 5 s18Check s18Block1928 s18Block1944))) (@treeBlock_merge 1949 48 64 s18Check (@treeBlock_merge 1949 16 32 s18Check s18Block1949 (@treeBlock_merge 1965 16 16 s18Check s18Block1965 s18Block1981)) (@treeBlock_merge 1997 32 32 s18Check (@treeBlock_merge 1997 16 16 s18Check s18Block1997 s18Block2013) (@treeBlock_merge 2029 16 16 s18Check s18Block2029 s18Block2045))))) (@treeBlock_merge 2061 208 208 s18Check (@treeBlock_merge 2061 96 112 s18Check (@treeBlock_merge 2061 48 48 s18Check (@treeBlock_merge 2061 16 32 s18Check s18Block2061 (@treeBlock_merge 2077 16 16 s18Check s18Block2077 s18Block2093)) (@treeBlock_merge 2109 16 32 s18Check s18Block2109 (@treeBlock_merge 2125 16 16 s18Check s18Block2125 s18Block2141))) (@treeBlock_merge 2157 48 64 s18Check (@treeBlock_merge 2157 16 32 s18Check s18Block2157 (@treeBlock_merge 2173 16 16 s18Check s18Block2173 s18Block2189)) (@treeBlock_merge 2205 32 32 s18Check (@treeBlock_merge 2205 16 16 s18Check s18Block2205 s18Block2221) (@treeBlock_merge 2237 16 16 s18Check s18Block2237 s18Block2253)))) (@treeBlock_merge 2269 96 112 s18Check (@treeBlock_merge 2269 48 48 s18Check (@treeBlock_merge 2269 16 32 s18Check s18Block2269 (@treeBlock_merge 2285 16 16 s18Check s18Block2285 s18Block2301)) (@treeBlock_merge 2317 16 32 s18Check s18Block2317 (@treeBlock_merge 2333 16 16 s18Check s18Block2333 s18Block2349))) (@treeBlock_merge 2365 48 64 s18Check (@treeBlock_merge 2365 16 32 s18Check s18Block2365 (@treeBlock_merge 2381 16 16 s18Check s18Block2381 s18Block2397)) (@treeBlock_merge 2413 32 32 s18Check (@treeBlock_merge 2413 16 16 s18Check s18Block2413 s18Block2429) (@treeBlock_merge 2445 16 16 s18Check s18Block2445 s18Block2461)))))) (@treeBlock_merge 2477 415 412 s18Check (@treeBlock_merge 2477 208 207 s18Check (@treeBlock_merge 2477 96 112 s18Check (@treeBlock_merge 2477 48 48 s18Check (@treeBlock_merge 2477 16 32 s18Check s18Block2477 (@treeBlock_merge 2493 16 16 s18Check s18Block2493 s18Block2509)) (@treeBlock_merge 2525 16 32 s18Check s18Block2525 (@treeBlock_merge 2541 16 16 s18Check s18Block2541 s18Block2557))) (@treeBlock_merge 2573 48 64 s18Check (@treeBlock_merge 2573 16 32 s18Check s18Block2573 (@treeBlock_merge 2589 16 16 s18Check s18Block2589 s18Block2605)) (@treeBlock_merge 2621 32 32 s18Check (@treeBlock_merge 2621 16 16 s18Check s18Block2621 s18Block2637) (@treeBlock_merge 2653 16 16 s18Check s18Block2653 s18Block2669)))) (@treeBlock_merge 2685 96 111 s18Check (@treeBlock_merge 2685 48 48 s18Check (@treeBlock_merge 2685 16 32 s18Check s18Block2685 (@treeBlock_merge 2701 16 16 s18Check s18Block2701 s18Block2717)) (@treeBlock_merge 2733 16 32 s18Check s18Block2733 (@treeBlock_merge 2749 16 16 s18Check s18Block2749 s18Block2765))) (@treeBlock_merge 2781 47 64 s18Check (@treeBlock_merge 2781 16 31 s18Check s18Block2781 (@treeBlock_merge 2797 15 16 s18Check s18Block2797 s18Block2812)) (@treeBlock_merge 2828 32 32 s18Check (@treeBlock_merge 2828 16 16 s18Check s18Block2828 s18Block2844) (@treeBlock_merge 2860 16 16 s18Check s18Block2860 s18Block2876))))) (@treeBlock_merge 2892 208 204 s18Check (@treeBlock_merge 2892 96 112 s18Check (@treeBlock_merge 2892 48 48 s18Check (@treeBlock_merge 2892 16 32 s18Check s18Block2892 (@treeBlock_merge 2908 16 16 s18Check s18Block2908 s18Block2924)) (@treeBlock_merge 2940 16 32 s18Check s18Block2940 (@treeBlock_merge 2956 16 16 s18Check s18Block2956 s18Block2972))) (@treeBlock_merge 2988 48 64 s18Check (@treeBlock_merge 2988 16 32 s18Check s18Block2988 (@treeBlock_merge 3004 16 16 s18Check s18Block3004 s18Block3020)) (@treeBlock_merge 3036 32 32 s18Check (@treeBlock_merge 3036 16 16 s18Check s18Block3036 s18Block3052) (@treeBlock_merge 3068 16 16 s18Check s18Block3068 s18Block3084)))) (@treeBlock_merge 3100 96 108 s18Check (@treeBlock_merge 3100 48 48 s18Check (@treeBlock_merge 3100 16 32 s18Check s18Block3100 (@treeBlock_merge 3116 16 16 s18Check s18Block3116 s18Block3132)) (@treeBlock_merge 3148 16 32 s18Check s18Block3148 (@treeBlock_merge 3164 16 16 s18Check s18Block3164 s18Block3180))) (@treeBlock_merge 3196 48 60 s18Check (@treeBlock_merge 3196 16 32 s18Check s18Block3196 (@treeBlock_merge 3212 16 16 s18Check s18Block3212 s18Block3228)) (@treeBlock_merge 3244 32 28 s18Check (@treeBlock_merge 3244 16 16 s18Check s18Block3244 s18Block3260) (@treeBlock_merge 3276 16 12 s18Check s18Block3276 s18Block3292))))))))
theorem s18Blocks : treeBlock 0 3304 s18Check = true := s18Verified
theorem s18Known : Known s18Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s1Stock) s0Stock) s11Stock) s10Stock) s9Stock) s8Stock) s7Stock) s6Stock) s5Stock) s4Stock) s3Stock) s2Stock) s17Stock) s15Stock) s16Stock) s14Stock) s13Stock) s12Stock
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

end PEqualNP.Outside.L_meta_60684

open PEqualNP.Outside.L_meta_60684 in
theorem PEqualNP.Outside.L_meta_60684 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 10 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (4311079 : ℕ).testBit (6 * min i.val j.val + max i.val j.val)) := by
  rintro ⟨C, fan, size, eval⟩
  let pair (r : Fin 21) : Fin 6 × Fin 6 := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 5)].getD r.val (0, 0)
  let raw : List (BitVec 21) := [0x3f, 0x7c2, 0x7884, 0x39108, 0xd2210, 0x1a4420]
  let goal : BitVec 21 := 0x13c27
  let stock : List Nat := [0x3f, 0x7c2, 0x7884, 0x39108, 0xd2210, 0x1a4420]
  have checked : Lower (fullMask 21) (stock) goal.toNat (10 + 1) :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s18Stock
  have root := promiseLowerStock (raw := raw.map BitVec.toNat) (by decide +kernel) checked
  refine twolitLower pair raw goal 4311079 ?_ ?_ root C fan size eval
  · decide +kernel
  · decide +kernel

