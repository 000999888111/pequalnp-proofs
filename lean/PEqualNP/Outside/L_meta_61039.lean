import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61039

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

def moveStages : Array (List (Nat × Nat) × List (Nat × Nat)) := #[]
def sBase : List Nat := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210]
def sGoal : Nat := 0x75af74
def s0Mask : Nat := 0x4411
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [0, 5, 9, 2]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0StockWords, 3, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[4, 10, 4, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], rfl⟩
def s0Sample : (Nat × Nat) := (0x70280004, 2)
def s0Witnesses := unpackWitnesses s0StockWords []
def s0Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x4 0x78a8a83 6 3 4 2 1 3
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 3 7 0xc141418 i
def s0Tags := dagTraceTags s0Mask 2 (dagTagBases s0StockWords 0x99 0xa5 2) 2 s0Data
def s0States := dagTrace s0Mask s0StockWords 2 s0Data
def s0MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s0Moves := dagMoves s0MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Autos : DagMovesOK s0Mask s0Goal 25 s0Moves := dagMovesOfCheck (by decide +kernel)
def s0Check := dagCheckNode s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) 4 s0States s0Moves s0Links s0Sample s0Tags
def s0RootAt (token : Nat) : Bool :=
  let s := rootState s0StockWords 2 token
  !dagAllowedRoot s0Witnesses s.2.1 || dagLocal s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s ||
  dagRef 4 s0States s0Moves s0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RootBlock0 : treeBlock 0 16 s0RootAt = true := by decide +kernel
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 4 s0States s0Moves s0Links 0) s0StockWords 2 = true := s0RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block0 : treeBlock 0 4 s0Check = true := by decide +kernel
theorem s0Blocks : treeBlock 0 4 s0Check = true := s0Block0
theorem s0Known : Known s0Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Stock : Lower s0Mask s0StockWords s0Goal 3 := by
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
def s1Mask : Nat := 0x4812
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [0, 6, 9, 2]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 3, s1Goal)
def s1Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac52d28398a418801 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 3 := by
  apply lowerRelabelMasked s1Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s2Mask : Nat := 0x6018
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [0, 8, 9, 2]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 3, s2Goal)
def s2Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b98b53528398a410403 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 3 := by
  apply lowerRelabelMasked s2Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s3Mask : Nat := 0x1100011
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [0, 5, 9, 4]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 3, s3Goal)
def s3Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17b56728c1ee6e18b55128398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 3 := by
  apply lowerRelabelMasked s3Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s4Mask : Nat := 0x1400280
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [1, 7, 9, 4]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4StockWords, 3, s4Goal)
def s4Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17ad2728c1ee6e18b559062906910407 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4StockWords s4Goal 3 := by
  apply lowerRelabelMasked s4Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s5Mask : Nat := 0x2b5
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [0, 5, 7, 9, 1]
def s5Fact : (Nat × List Nat × Nat × Nat) := (s5Mask, s5StockWords, 4, s5Goal)
def s5Cuts : List (Nat × List Nat × Nat × Nat) := []
def s5Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[2, 4, 5, 9, 2, 2, 2, 2, 2, 2, 2, 2, 0, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0], rfl⟩
def s5Sample : (Nat × Nat) := (0xe09000140004038080002, 5)
def s5Witnesses := unpackWitnesses s5StockWords []
def s5Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x31006 0x5cbcfa966d2b07 6 3 5 2 1 3
def s5Data : (Nat → Nat × Nat) := fun i => decodeNode 3 8 0x68e25838 i
def s5Tags := dagTraceTags s5Mask 5 (dagTagBases s5StockWords 0x18a0d07 0x12049ad 5) 3 s5Data
def s5States := dagTrace s5Mask s5StockWords 3 s5Data
def s5Move0Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a8880184919427 5 i.val)
def s5Move0Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a8880184919427 5 i.val)
def s5MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x1fffd4a, 0), (0x4, 3), (0x10, 5), (0x1, 7)], [(0x20, 3), (0x200, 5), (0x80, 7)])], s5Move0Map, s5Move0Inverse)]
def s5Moves := dagMoves s5MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Autos : DagMovesOK s5Mask s5Goal 25 s5Moves := dagMovesOfCheck (by decide +kernel)
def s5Check := dagCheckNode s5Mask s5Goal s5Chart (dagKnownCloses s5Goal s5Cuts) 4 s5States s5Moves s5Links s5Sample s5Tags
def s5RootAt (token : Nat) : Bool :=
  let s := rootState s5StockWords 3 token
  !dagAllowedRoot s5Witnesses s.2.1 || dagLocal s5Mask s5Goal s5Chart (dagKnownCloses s5Goal s5Cuts) s ||
  dagRef 4 s5States s5Moves s5Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5RootBlock0 : treeBlock 0 32 s5RootAt = true := by decide +kernel
theorem s5Roots : dagCheckRoots s5Mask s5Goal s5Chart (dagKnownCloses s5Goal s5Cuts) s5Witnesses (dagRef 4 s5States s5Moves s5Links 0) s5StockWords 3 = true := s5RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Block0 : treeBlock 0 4 s5Check = true := by decide +kernel
theorem s5Blocks : treeBlock 0 4 s5Check = true := s5Block0
theorem s5Known : Known s5Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5StockWords s5Goal 4 := by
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
def s6Mask : Nat := 0x2d6
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [0, 6, 7, 9, 1]
def s6Fact : (Nat × List Nat × Nat × Nat) := (s6Mask, s6StockWords, 4, s6Goal)
def s6Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a928394c418801 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6StockWords s6Goal 4 := by
  apply lowerRelabelMasked s6Rows s5Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s7Mask : Nat := 0x4631
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [0, 1, 5, 9, 2]
def s7Fact : (Nat × List Nat × Nat × Nat) := (s7Mask, s7StockWords, 4, s7Goal)
def s7Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b58b41d2670c8512820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7StockWords s7Goal 4 := by
  apply lowerRelabelMasked s7Rows s5Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s8Mask : Nat := 0x4a52
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [0, 1, 6, 9, 2]
def s8Fact : (Nat × List Nat × Nat × Nat) := (s8Mask, s8StockWords, 4, s8Goal)
def s8Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b58a41d2570c8612c01 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8StockWords s8Goal 4 := by
  apply lowerRelabelMasked s8Rows s5Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s9Mask : Nat := 0x4c13
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [0, 5, 6, 9, 2]
def s9Fact : (Nat × List Nat × Nat × Nat) := (s9Mask, s9StockWords, 4, s9Goal)
def s9Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s1Fact]
def s9Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[4, 10, 11, 4, 4, 4, 4, 4, 4, 4, 4, 4, 0, 1, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0], rfl⟩
def s9Sample : (Nat × Nat) := (0x702c020b070100204, 4)
def s9Witnesses := unpackWitnesses s9StockWords []
def s9Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x3 0x593809 4 2 5 2 1 2
def s9Data : (Nat → Nat × Nat) := fun i => decodeNode 2 7 0x193024 i
def s9Tags := dagTraceTags s9Mask 4 (dagTagBases s9StockWords 0xc3c03 0xaa505 4) 3 s9Data
def s9States := dagTrace s9Mask s9StockWords 3 s9Data
def s9MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s9Moves := dagMoves s9MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Autos : DagMovesOK s9Mask s9Goal 25 s9Moves := dagMovesOfCheck (by decide +kernel)
def s9Check := dagCheckNode s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) 3 s9States s9Moves s9Links s9Sample s9Tags
def s9RootAt (token : Nat) : Bool :=
  let s := rootState s9StockWords 3 token
  !dagAllowedRoot s9Witnesses s.2.1 || dagLocal s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) s ||
  dagRef 3 s9States s9Moves s9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9RootBlock0 : treeBlock 0 32 s9RootAt = true := by decide +kernel
theorem s9Roots : dagCheckRoots s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) s9Witnesses (dagRef 3 s9States s9Moves s9Links 0) s9StockWords 3 = true := s9RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block0 : treeBlock 0 3 s9Check = true := by decide +kernel
theorem s9Blocks : treeBlock 0 3 s9Check = true := s9Block0
theorem s9Known : Known s9Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s1Stock) s0Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 4 := by
  apply lowerDag _ _ _ _ s9Autos _ _ _ s9Known _ s9Roots s9Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s9StockWords; decide +kernel
  · decide +kernel
  · simp only [s9Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s10Mask : Nat := 0x5415
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [0, 5, 7, 9, 2]
def s10Fact : (Nat × List Nat × Nat × Nat) := (s10Mask, s10StockWords, 4, s10Goal)
def s10Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca30781ab20928398aa185cc 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 4 := by
  apply lowerRelabelMasked s10Rows s9Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s11Mask : Nat := 0x5816
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [0, 6, 7, 9, 2]
def s11Fact : (Nat × List Nat × Nat × Nat) := (s11Mask, s11StockWords, 4, s11Goal)
def s11Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca30785aa20928398ab181cc 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 4 := by
  apply lowerRelabelMasked s11Rows s9Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s12Mask : Nat := 0x6318
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [0, 1, 8, 9, 2]
def s12Fact : (Nat × List Nat × Nat × Nat) := (s12Mask, s12StockWords, 4, s12Goal)
def s12Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b16a39925708880b403 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12StockWords s12Goal 4 := by
  apply lowerRelabelMasked s12Rows s5Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s13Mask : Nat := 0x6419
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [0, 5, 8, 9, 2]
def s13Fact : (Nat × List Nat × Nat × Nat) := (s13Mask, s13StockWords, 4, s13Goal)
def s13Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b98b6a928398a410460 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13StockWords s13Goal 4 := by
  apply lowerRelabelMasked s13Rows s9Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s14Mask : Nat := 0x8c411
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14StockWords : List Nat := projectDAGStock s14Mask sBase [0, 2, 5, 9, 3]
def s14Fact : (Nat × List Nat × Nat × Nat) := (s14Mask, s14StockWords, 4, s14Goal)
def s14Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49460d601697a907314641066e 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14StockWords s14Goal 4 := by
  apply lowerRelabelMasked s14Rows s9Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s15Mask : Nat := 0x98013
abbrev s15Goal : Nat := sGoal &&& s15Mask
abbrev s15StockWords : List Nat := projectDAGStock s15Mask sBase [0, 5, 6, 9, 3]
def s15Fact : (Nat × List Nat × Nat × Nat) := (s15Mask, s15StockWords, 4, s15Goal)
def s15Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab4945cd64d6a83d28398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : Lower s15Mask s15StockWords s15Goal 4 := by
  apply lowerRelabelMasked s15Rows s9Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s16Mask : Nat := 0xa8015
abbrev s16Goal : Nat := sGoal &&& s16Mask
abbrev s16StockWords : List Nat := projectDAGStock s16Mask sBase [0, 5, 7, 9, 3]
def s16Fact : (Nat × List Nat × Nat × Nat) := (s16Mask, s16StockWords, 4, s16Goal)
def s16Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab4941cd6016a20928398af18671 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Stock : Lower s16Mask s16StockWords s16Goal 4 := by
  apply lowerRelabelMasked s16Rows s9Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s17Mask : Nat := 0xc6018
abbrev s17Goal : Nat := sGoal &&& s17Mask
abbrev s17StockWords : List Nat := projectDAGStock s17Mask sBase [0, 2, 8, 9, 3]
def s17Fact : (Nat × List Nat × Nat × Nat) := (s17Mask, s17StockWords, 4, s17Goal)
def s17Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab48c1ec58d4993507314440826e 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Stock : Lower s17Mask s17StockWords s17Goal 4 := by
  apply lowerRelabelMasked s17Rows s9Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s18Mask : Nat := 0xe001c
abbrev s18Goal : Nat := sGoal &&& s18Mask
abbrev s18StockWords : List Nat := projectDAGStock s18Mask sBase [0, 7, 8, 9, 3]
def s18Fact : (Nat × List Nat × Nat × Nat) := (s18Mask, s18StockWords, 4, s18Goal)
def s18Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab483dcd60d6a20928398b208271 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Stock : Lower s18Mask s18StockWords s18Goal 4 := by
  apply lowerRelabelMasked s18Rows s9Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s19Mask : Nat := 0x1100231
abbrev s19Goal : Nat := sGoal &&& s19Mask
abbrev s19StockWords : List Nat := projectDAGStock s19Mask sBase [0, 1, 5, 9, 4]
def s19Fact : (Nat × List Nat × Nat × Nat) := (s19Mask, s19StockWords, 4, s19Goal)
def s19Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17b56728c1ee6b16a41d26c0c8515020 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Stock : Lower s19Mask s19StockWords s19Goal 4 := by
  apply lowerRelabelMasked s19Rows s5Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s20Mask : Nat := 0x1104411
abbrev s20Goal : Nat := sGoal &&& s20Mask
abbrev s20StockWords : List Nat := projectDAGStock s20Mask sBase [0, 2, 5, 9, 4]
def s20Fact : (Nat × List Nat × Nat × Nat) := (s20Mask, s20StockWords, 4, s20Goal)
def s20Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17b56728c1ed60169a2907314641070e 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Stock : Lower s20Mask s20StockWords s20Goal 4 := by
  apply lowerRelabelMasked s20Rows s9Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s21Mask : Nat := 0x1400294
abbrev s21Goal : Nat := sGoal &&& s21Mask
abbrev s21StockWords : List Nat := projectDAGStock s21Mask sBase [0, 1, 7, 9, 4]
def s21Fact : (Nat × List Nat × Nat × Nat) := (s21Mask, s21StockWords, 4, s21Goal)
def s21Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17ad2728c1ee6b16a41885c0d220d807 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Stock : Lower s21Mask s21StockWords s21Goal 4 := by
  apply lowerRelabelMasked s21Rows s5Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s22Mask : Nat := 0x1500015
abbrev s22Goal : Nat := sGoal &&& s22Mask
abbrev s22StockWords : List Nat := projectDAGStock s22Mask sBase [0, 5, 7, 9, 4]
def s22Fact : (Nat × List Nat × Nat × Nat) := (s22Mask, s22StockWords, 4, s22Goal)
def s22Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17ace5183dcd62d4941ec6c168219020 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Stock : Lower s22Mask s22StockWords s22Goal 4 := by
  apply lowerRelabelMasked s22Rows s5Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s23Mask : Nat := 0x15002a0
abbrev s23Goal : Nat := sGoal &&& s23Mask
abbrev s23StockWords : List Nat := projectDAGStock s23Mask sBase [1, 5, 7, 9, 4]
def s23Fact : (Nat × List Nat × Nat × Nat) := (s23Mask, s23StockWords, 4, s23Goal)
def s23Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17ace5183dcd62d4831283c0ac50a407 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Stock : Lower s23Mask s23StockWords s23Goal 4 := by
  apply lowerRelabelMasked s23Rows s5Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s24Mask : Nat := 0x16002c0
abbrev s24Goal : Nat := sGoal &&& s24Mask
abbrev s24StockWords : List Nat := projectDAGStock s24Mask sBase [1, 6, 7, 9, 4]
def s24Fact : (Nat × List Nat × Nat × Nat) := (s24Mask, s24StockWords, 4, s24Goal)
def s24Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17a4e5183dcd62d48292a3c0ac60a407 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Stock : Lower s24Mask s24StockWords s24Goal 4 := by
  apply lowerRelabelMasked s24Rows s5Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s25Mask : Nat := 0x2f7
abbrev s25Goal : Nat := sGoal &&& s25Mask
abbrev s25StockWords : List Nat := projectDAGStock s25Mask sBase [0, 5, 6, 7, 9, 1]
def s25Fact : (Nat × List Nat × Nat × Nat) := (s25Mask, s25StockWords, 5, s25Goal)
def s25Cuts : List (Nat × List Nat × Nat × Nat) := [s5Fact, s6Fact]
def s25Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[2, 4, 5, 6, 9, 2, 2, 2, 2, 2, 2, 2, 0, 1, 7, 0, 0, 0, 0, 0, 0, 0, 0, 0], rfl⟩
def s25Sample : (Nat × Nat) := (0x38240e06008180004038080202, 6)
def s25Witnesses := unpackWitnesses s25StockWords []
def s25Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xcaba0000aa00000000a16f0061590000005100491e03 0x2c0715020be28500c12c50c010601c498f22c7506387b1438091a044b0104818100808040203846201d8f0cc745628181e040ca60e4a0700019 8 3 11 5 1 3
def s25Data : (Nat → Nat × Nat) := fun i => decodeNode 5 16 0xc514039502150314072063cb63ab638b628b024b022b038c010b07000309c40163c163a16281020403c1038203210320 i
def s25Tags := dagTraceTags s25Mask 6 (dagTagBases s25StockWords 0xe240d8007 0xc80c8910d 6) 4 s25Data
def s25States := dagTrace s25Mask s25StockWords 4 s25Data
def s25MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s25Moves := dagMoves s25MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Autos : DagMovesOK s25Mask s25Goal 25 s25Moves := dagMovesOfCheck (by decide +kernel)
def s25Check := dagCheckNode s25Mask s25Goal s25Chart (dagKnownCloses s25Goal s25Cuts) 24 s25States s25Moves s25Links s25Sample s25Tags
def s25RootAt (token : Nat) : Bool :=
  let s := rootState s25StockWords 4 token
  !dagAllowedRoot s25Witnesses s.2.1 || dagLocal s25Mask s25Goal s25Chart (dagKnownCloses s25Goal s25Cuts) s ||
  dagRef 24 s25States s25Moves s25Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25RootBlock0 : treeBlock 0 64 s25RootAt = true := by decide +kernel
theorem s25Roots : dagCheckRoots s25Mask s25Goal s25Chart (dagKnownCloses s25Goal s25Cuts) s25Witnesses (dagRef 24 s25States s25Moves s25Links 0) s25StockWords 4 = true := s25RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Block0 : treeBlock 0 16 s25Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Block16 : treeBlock 16 8 s25Check = true := by decide +kernel
theorem s25Verified : treeBlock 0 24 s25Check = true := (@treeBlock_merge 0 16 8 s25Check s25Block0 s25Block16)
theorem s25Blocks : treeBlock 0 24 s25Check = true := s25Verified
theorem s25Known : Known s25Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s6Stock) s5Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Stock : Lower s25Mask s25StockWords s25Goal 5 := by
  apply lowerDag _ _ _ _ s25Autos _ _ _ s25Known _ s25Roots s25Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s25StockWords; decide +kernel
  · decide +kernel
  · simp only [s25Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s26Mask : Nat := 0x3de
abbrev s26Goal : Nat := sGoal &&& s26Mask
abbrev s26StockWords : List Nat := projectDAGStock s26Mask sBase [0, 6, 7, 8, 9, 1]
def s26Fact : (Nat × List Nat × Nat × Nat) := (s26Mask, s26StockWords, 5, s26Goal)
def s26Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a9253a0c400861 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Stock : Lower s26Mask s26StockWords s26Goal 5 := by
  apply lowerRelabelMasked s26Rows s25Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s27Mask : Nat := 0x5c17
abbrev s27Goal : Nat := sGoal &&& s27Mask
abbrev s27StockWords : List Nat := projectDAGStock s27Mask sBase [0, 5, 6, 7, 9, 2]
def s27Fact : (Nat × List Nat × Nat × Nat) := (s27Mask, s27StockWords, 5, s27Goal)
def s27Cuts : List (Nat × List Nat × Nat × Nat) := [s9Fact, s10Fact, s11Fact]
def s27Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[2, 4, 10, 11, 2, 2, 2, 2, 2, 2, 2, 2, 0, 1, 12, 14, 0, 0, 0, 0, 0, 0, 0, 0], rfl⟩
def s27Sample : (Nat × Nat) := (0x0, 0)
def s27Witnesses := unpackWitnesses s27StockWords []
def s27Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def s27Data : (Nat → Nat × Nat) := fun _ => (0,0)
def s27Tags := dagTraceTags s27Mask 0 (dagTagBases s27StockWords 0x0 0x0 0) 4 s27Data
def s27States := dagTrace s27Mask s27StockWords 4 s27Data
def s27MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s27Moves := dagMoves s27MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Autos : DagMovesOK s27Mask s27Goal 25 s27Moves := dagMovesOfCheck (by decide +kernel)
def s27Check := dagCheckNode s27Mask s27Goal s27Chart (dagKnownCloses s27Goal s27Cuts) 0 s27States s27Moves s27Links s27Sample s27Tags
def s27RootAt (token : Nat) : Bool :=
  let s := rootState s27StockWords 4 token
  !dagAllowedRoot s27Witnesses s.2.1 || dagLocal s27Mask s27Goal s27Chart (dagKnownCloses s27Goal s27Cuts) s ||
  dagRef 0 s27States s27Moves s27Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27RootBlock0 : treeBlock 0 64 s27RootAt = true := by decide +kernel
theorem s27Roots : dagCheckRoots s27Mask s27Goal s27Chart (dagKnownCloses s27Goal s27Cuts) s27Witnesses (dagRef 0 s27States s27Moves s27Links 0) s27StockWords 4 = true := s27RootBlock0
theorem s27Blocks : treeBlock 0 0 s27Check = true := rfl
theorem s27Known : Known s27Cuts := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s11Stock) s10Stock) s9Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Stock : Lower s27Mask s27StockWords s27Goal 5 := by
  apply lowerDag _ _ _ _ s27Autos _ _ _ s27Known _ s27Roots s27Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s27StockWords; decide +kernel
  · decide +kernel
  · simp only [s27Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def s28Mask : Nat := 0x94a52
abbrev s28Goal : Nat := sGoal &&& s28Mask
abbrev s28StockWords : List Nat := projectDAGStock s28Mask sBase [0, 1, 2, 6, 9, 3]
def s28Fact : (Nat × List Nat × Nat × Nat) := (s28Mask, s28StockWords, 5, s28Goal)
def s28Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab4945ed6290728cc20c1690126e 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Stock : Lower s28Mask s28StockWords s28Goal 5 := by
  apply lowerRelabelMasked s28Rows s25Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s29Mask : Nat := 0xb8017
abbrev s29Goal : Nat := sGoal &&& s29Mask
abbrev s29StockWords : List Nat := projectDAGStock s29Mask sBase [0, 5, 6, 7, 9, 3]
def s29Fact : (Nat × List Nat × Nat × Nat) := (s29Mask, s29StockWords, 5, s29Goal)
def s29Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab4939ac5cd5183d28398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Stock : Lower s29Mask s29StockWords s29Goal 5 := by
  apply lowerRelabelMasked s29Rows s27Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s30Mask : Nat := 0xc6318
abbrev s30Goal : Nat := sGoal &&& s30Mask
abbrev s30StockWords : List Nat := projectDAGStock s30Mask sBase [0, 1, 2, 8, 9, 3]
def s30Fact : (Nat × List Nat × Nat × Nat) := (s30Mask, s30StockWords, 5, s30Goal)
def s30Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab48c1ec5a8e6289011c9a90126e 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Stock : Lower s30Mask s30StockWords s30Goal 5 := by
  apply lowerRelabelMasked s30Rows s25Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s31Mask : Nat := 0xe801d
abbrev s31Goal : Nat := sGoal &&& s31Mask
abbrev s31StockWords : List Nat := projectDAGStock s31Mask sBase [0, 5, 7, 8, 9, 3]
def s31Fact : (Nat × List Nat × Nat × Nat) := (s31Mask, s31StockWords, 5, s31Goal)
def s31Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab4839ac5cd5193d28398a408860 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Stock : Lower s31Mask s31StockWords s31Goal 5 := by
  apply lowerRelabelMasked s31Rows s27Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s32Mask : Nat := 0x1104631
abbrev s32Goal : Nat := sGoal &&& s32Mask
abbrev s32StockWords : List Nat := projectDAGStock s32Mask sBase [0, 1, 2, 5, 9, 4]
def s32Fact : (Nat × List Nat × Nat × Nat) := (s32Mask, s32StockWords, 5, s32Goal)
def s32Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17b56728c1ed62d0730ca2051490930e 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32Stock : Lower s32Mask s32StockWords s32Goal 5 := by
  apply lowerRelabelMasked s32Rows s25Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s33Mask : Nat := 0x1700017
abbrev s33Goal : Nat := sGoal &&& s33Mask
abbrev s33StockWords : List Nat := projectDAGStock s33Mask sBase [0, 5, 6, 7, 9, 4]
def s33Fact : (Nat × List Nat × Nat × Nat) := (s33Mask, s33StockWords, 5, s33Goal)
def s33Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x179ca307b9ac5a92839ac5c568219020 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33Stock : Lower s33Mask s33StockWords s33Goal 5 := by
  apply lowerRelabelMasked s33Rows s25Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s34Mask : Nat := 0x17002e0
abbrev s34Goal : Nat := sGoal &&& s34Mask
abbrev s34StockWords : List Nat := projectDAGStock s34Mask sBase [1, 5, 6, 7, 9, 4]
def s34Fact : (Nat × List Nat × Nat × Nat) := (s34Mask, s34StockWords, 4, s34Goal)
def s34Witnesses := unpackWitnesses s34StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Stock : Lower s34Mask s34StockWords s34Goal 4 := by
  apply essentialLift (witnesses := s34Witnesses) (cut := s24Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s24StockWords) (by decide +kernel)
  · exact s24Stock
  · decide +kernel
def s35Mask : Nat := 0x18c6018
abbrev s35Goal : Nat := sGoal &&& s35Mask
abbrev s35StockWords : List Nat := projectDAGStock s35Mask sBase [0, 2, 3, 8, 9, 4]
def s35Fact : (Nat × List Nat × Nat × Nat) := (s35Mask, s35StockWords, 4, s35Goal)
def s35Witnesses := unpackWitnesses s35StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35Stock : Lower s35Mask s35StockWords s35Goal 4 := by
  apply essentialLift (witnesses := s35Witnesses) (cut := s17Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s17StockWords) (by decide +kernel)
  · exact s17Stock
  · decide +kernel
def s36Mask : Nat := 0x1b0001b
abbrev s36Goal : Nat := sGoal &&& s36Mask
abbrev s36StockWords : List Nat := projectDAGStock s36Mask sBase [0, 5, 6, 8, 9, 4]
def s36Fact : (Nat × List Nat × Nat × Nat) := (s36Mask, s36StockWords, 4, s36Goal)
def s36Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x3bda720d6307828e6b16a4a0e4c18a2 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Stock : Lower s36Mask s36StockWords s36Goal 4 := by
  apply lowerRelabelMasked s36Rows s35Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s37Mask : Nat := 0x1e003c0
abbrev s37Goal : Nat := sGoal &&& s37Mask
abbrev s37StockWords : List Nat := projectDAGStock s37Mask sBase [1, 6, 7, 8, 9, 4]
def s37Fact : (Nat × List Nat × Nat × Nat) := (s37Mask, s37StockWords, 5, s37Goal)
def s37Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x149ca307b9ac5a8a4188c13a51505b17 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37Stock : Lower s37Mask s37StockWords s37Goal 5 := by
  apply lowerRelabelMasked s37Rows s25Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s38Mask : Nat := 0x4e73
abbrev s38Goal : Nat := sGoal &&& s38Mask
abbrev s38StockWords : List Nat := projectDAGStock s38Mask sBase [0, 1, 5, 6, 9, 2]
def s38Fact : (Nat × List Nat × Nat × Nat) := (s38Mask, s38StockWords, 5, s38Goal)
def s38Cuts : List (Nat × List Nat × Nat × Nat) := [s7Fact, s8Fact, s9Fact]
def s38Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 6, 4, 9, 10, 11, 5, 5, 5, 5, 5, 5, 0, 1, 14, 0, 0, 0, 0, 0, 0, 0, 0, 0], rfl⟩
def s38Sample : (Nat × Nat) := (0x702c020b070240206070100004, 6)
def s38Witnesses := unpackWitnesses s38StockWords []
def s38Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x61 0x2c64824031 4 2 10 2 1 2
def s38Data : (Nat → Nat × Nat) := fun i => decodeNode 2 12 0xc650490c4 i
def s38Tags := dagTraceTags s38Mask 6 (dagTagBases s38StockWords 0xc0bd00303 0xaaa501015 6) 4 s38Data
def s38States := dagTrace s38Mask s38StockWords 4 s38Data
def s38MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s38Moves := dagMoves s38MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Autos : DagMovesOK s38Mask s38Goal 25 s38Moves := dagMovesOfCheck (by decide +kernel)
def s38Check := dagCheckNode s38Mask s38Goal s38Chart (dagKnownCloses s38Goal s38Cuts) 3 s38States s38Moves s38Links s38Sample s38Tags
def s38RootAt (token : Nat) : Bool :=
  let s := rootState s38StockWords 4 token
  !dagAllowedRoot s38Witnesses s.2.1 || dagLocal s38Mask s38Goal s38Chart (dagKnownCloses s38Goal s38Cuts) s ||
  dagRef 3 s38States s38Moves s38Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38RootBlock0 : treeBlock 0 64 s38RootAt = true := by decide +kernel
theorem s38Roots : dagCheckRoots s38Mask s38Goal s38Chart (dagKnownCloses s38Goal s38Cuts) s38Witnesses (dagRef 3 s38States s38Moves s38Links 0) s38StockWords 4 = true := s38RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Block0 : treeBlock 0 3 s38Check = true := by decide +kernel
theorem s38Blocks : treeBlock 0 3 s38Check = true := s38Block0
theorem s38Known : Known s38Cuts := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s9Stock) s8Stock) s7Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Stock : Lower s38Mask s38StockWords s38Goal 5 := by
  apply lowerDag _ _ _ _ s38Autos _ _ _ s38Known _ s38Roots s38Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s38StockWords; decide +kernel
  · decide +kernel
  · simp only [s38Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def s39Mask : Nat := 0x56b5
abbrev s39Goal : Nat := sGoal &&& s39Mask
abbrev s39StockWords : List Nat := projectDAGStock s39Mask sBase [0, 1, 5, 7, 9, 2]
def s39Fact : (Nat × List Nat × Nat × Nat) := (s39Mask, s39StockWords, 6, s39Goal)
def s39Cuts : List (Nat × List Nat × Nat × Nat) := [s5Fact, s7Fact, s10Fact, s0Fact]
def s39Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 2, 4, 9, 10, 5, 5, 5, 5, 5, 5, 5, 0, 7, 12, 14, 0, 0, 0, 0, 0, 0, 0, 0], rfl⟩
def s39Sample : (Nat × Nat) := (0x7028180a03828000a070240e09038140005070100e04000101802038080002, 14)
def s39Witnesses := unpackWitnesses s39StockWords []
def s39Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xb040000000a4c00a04009c643002310021200201001c40000068991000005500000141001313d00f 0x1f32874c79c01e6c071701c5c041993460c71602850c75262040c750628458a2e3293cc74e01d30ca0b31c218a8592c21882731e1c0a4201d08c70562910c78331c040a7e03ed40f5e03b680eb3039a80de9036800d5502f4c0b8d02d2807c901b1805c000f 10 4 12 5 1 4
def s39Data : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0x3287c0ec031e6c079b01c6c0e8093458c7160105c0a1602f00c75402e018812628398a1031d38074e02d00ca0b31c2c07c001b0188070291c05c062904c78131c04c7020290403c0 i
def s39Tags := dagTraceTags s39Mask 14 (dagTagBases s39StockWords 0xf000338001fcc00f0003f 0xc89222066584492648449 14) 5 s39Data
def s39States := dagTrace s39Mask s39StockWords 5 s39Data
def s39Move0Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca3079dac58928718851a820 5 i.val)
def s39Move0Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca3079dac58928718851a820 5 i.val)
def s39MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x1ffbb4b, 0), (0x10, 1), (0x80, 7), (0x4, 8)], [(0x20, 1), (0x4000, 7), (0x400, 8)])], s39Move0Map, s39Move0Inverse)]
def s39Moves := dagMoves s39MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39Autos : DagMovesOK s39Mask s39Goal 25 s39Moves := dagMovesOfCheck (by decide +kernel)
def s39Check := dagCheckNode s39Mask s39Goal s39Chart (dagKnownCloses s39Goal s39Cuts) 32 s39States s39Moves s39Links s39Sample s39Tags
def s39RootAt (token : Nat) : Bool :=
  let s := rootState s39StockWords 5 token
  !dagAllowedRoot s39Witnesses s.2.1 || dagLocal s39Mask s39Goal s39Chart (dagKnownCloses s39Goal s39Cuts) s ||
  dagRef 32 s39States s39Moves s39Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39RootBlock0 : treeBlock 0 64 s39RootAt = true := by decide +kernel
theorem s39Roots : dagCheckRoots s39Mask s39Goal s39Chart (dagKnownCloses s39Goal s39Cuts) s39Witnesses (dagRef 32 s39States s39Moves s39Links 0) s39StockWords 5 = true := s39RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39Block0 : treeBlock 0 16 s39Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39Block16 : treeBlock 16 16 s39Check = true := by decide +kernel
theorem s39Verified : treeBlock 0 32 s39Check = true := (@treeBlock_merge 0 16 16 s39Check s39Block0 s39Block16)
theorem s39Blocks : treeBlock 0 32 s39Check = true := s39Verified
theorem s39Known : Known s39Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s0Stock) s10Stock) s7Stock) s5Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39Stock : Lower s39Mask s39StockWords s39Goal 6 := by
  apply lowerDag _ _ _ _ s39Autos _ _ _ s39Known _ s39Roots s39Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s39StockWords; decide +kernel
  · decide +kernel
  · simp only [s39Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s40Mask : Nat := 0x5ad6
abbrev s40Goal : Nat := sGoal &&& s40Mask
abbrev s40StockWords : List Nat := projectDAGStock s40Mask sBase [0, 1, 6, 7, 9, 2]
def s40Fact : (Nat × List Nat × Nat × Nat) := (s40Mask, s40StockWords, 6, s40Goal)
def s40Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac52d28394c418801 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40Stock : Lower s40Mask s40StockWords s40Goal 6 := by
  apply lowerRelabelMasked s40Rows s39Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s41Mask : Nat := 0x6739
abbrev s41Goal : Nat := sGoal &&& s41Mask
abbrev s41StockWords : List Nat := projectDAGStock s41Mask sBase [0, 1, 5, 8, 9, 2]
def s41Fact : (Nat × List Nat × Nat × Nat) := (s41Mask, s41StockWords, 5, s41Goal)
def s41Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b98b6a927320a410460 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Stock : Lower s41Mask s41StockWords s41Goal 5 := by
  apply lowerRelabelMasked s41Rows s38Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s42Mask : Nat := 0x98273
abbrev s42Goal : Nat := sGoal &&& s42Mask
abbrev s42StockWords : List Nat := projectDAGStock s42Mask sBase [0, 1, 5, 6, 9, 3]
def s42Fact : (Nat × List Nat × Nat × Nat) := (s42Mask, s42StockWords, 5, s42Goal)
def s42Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab4945cd64d6a83d28398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Stock : Lower s42Mask s42StockWords s42Goal 5 := by
  apply lowerRelabelMasked s42Rows s38Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s43Mask : Nat := 0x9cc13
abbrev s43Goal : Nat := sGoal &&& s43Mask
abbrev s43StockWords : List Nat := projectDAGStock s43Mask sBase [0, 2, 5, 6, 9, 3]
def s43Fact : (Nat × List Nat × Nat × Nat) := (s43Mask, s43StockWords, 4, s43Goal)
def s43Witnesses := unpackWitnesses s43StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Stock : Lower s43Mask s43StockWords s43Goal 4 := by
  apply essentialLift (witnesses := s43Witnesses) (cut := s15Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s15StockWords) (by decide +kernel)
  · exact s15Stock
  · decide +kernel
def s44Mask : Nat := 0xa82b5
abbrev s44Goal : Nat := sGoal &&& s44Mask
abbrev s44StockWords : List Nat := projectDAGStock s44Mask sBase [0, 1, 5, 7, 9, 3]
def s44Fact : (Nat × List Nat × Nat × Nat) := (s44Mask, s44StockWords, 6, s44Goal)
def s44Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab4941cd64d7153d28398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Stock : Lower s44Mask s44StockWords s44Goal 6 := by
  apply lowerRelabelMasked s44Rows s39Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s45Mask : Nat := 0xad415
abbrev s45Goal : Nat := sGoal &&& s45Mask
abbrev s45StockWords : List Nat := projectDAGStock s45Mask sBase [0, 2, 5, 7, 9, 3]
def s45Witnesses := unpackWitnesses s45StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Stock : Lower s45Mask s45StockWords s45Goal 4 := by
  apply essentialLift (witnesses := s45Witnesses) (cut := s16Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s16StockWords) (by decide +kernel)
  · exact s16Stock
  · decide +kernel
def s46Mask : Nat := 0xd681a
abbrev s46Goal : Nat := sGoal &&& s46Mask
abbrev s46StockWords : List Nat := projectDAGStock s46Mask sBase [0, 2, 6, 8, 9, 3]
def s46Fact : (Nat × List Nat × Nat × Nat) := (s46Mask, s46StockWords, 4, s46Goal)
def s46Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c5f28398a6ad28398a410061 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Stock : Lower s46Mask s46StockWords s46Goal 4 := by
  apply lowerRelabelMasked s46Rows s43Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s47Mask : Nat := 0xe701c
abbrev s47Goal : Nat := sGoal &&& s47Mask
abbrev s47StockWords : List Nat := projectDAGStock s47Mask sBase [0, 2, 7, 8, 9, 3]
def s47Fact : (Nat × List Nat × Nat × Nat) := (s47Mask, s47StockWords, 4, s47Goal)
def s47Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c22f9396c53528398a408803 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Stock : Lower s47Mask s47StockWords s47Goal 4 := by
  apply lowerRelabelMasked s47Rows s45Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s48Mask : Nat := 0x1300273
abbrev s48Goal : Nat := sGoal &&& s48Mask
abbrev s48StockWords : List Nat := projectDAGStock s48Mask sBase [0, 1, 5, 6, 9, 4]
def s48Fact : (Nat × List Nat × Nat × Nat) := (s48Mask, s48StockWords, 5, s48Goal)
def s48Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17b4e5183dcd6616aad128398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Stock : Lower s48Mask s48StockWords s48Goal 5 := by
  apply lowerRelabelMasked s48Rows s38Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s49Mask : Nat := 0x15002b5
abbrev s49Goal : Nat := sGoal &&& s49Mask
abbrev s49StockWords : List Nat := projectDAGStock s49Mask sBase [0, 1, 5, 7, 9, 4]
def s49Fact : (Nat × List Nat × Nat × Nat) := (s49Mask, s49StockWords, 6, s49Goal)
def s49Cuts : List (Nat × List Nat × Nat × Nat) := [s19Fact, s21Fact, s22Fact, s23Fact, s4Fact]
def s49Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 2, 4, 9, 20, 22, 5, 5, 5, 5, 5, 5, 0, 7, 24, 0, 0, 0, 0, 0, 0, 0, 0, 0], rfl⟩
def s49Sample : (Nat × Nat) := (0x3016038583014000503009038240e05000143004000100002, 11)
def s49Witnesses := unpackWitnesses s49StockWords []
def s49Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x506440000445e40f 0x18102b8e050a01020471c02144c0f8607b103b801d1b0e5606eec36101aa40bd985c2c2d080f9306c182e000f 9 4 10 3 4 4
def s49Data : (Nat → Nat × Nat) := fun i => decodeNode 3 9 0x21a8af85c20a8278 i
def s49Tags := dagTraceTags s49Mask 11 (dagTagBases s49StockWords 0x3c0066c026603c007 0x2a254446022d1808b 11) 5 s49Data
def s49States := dagTrace s49Mask s49StockWords 5 s49Data
def s49Move0Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x7ba6a59ca307b9ac5aac8c1a8219020 5 i.val)
def s49Move0Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x7ba6a59ca307b9ac5aac8c1a8219020 5 i.val)
def s49Move1Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd2b69ca307b9ac5a8880184919427 5 i.val)
def s49Move1Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd2b69ca307b9ac5a8880184919427 5 i.val)
def s49Move2Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x7b96a99ca307b9ac5a848018961d038 5 i.val)
def s49Move2Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xb92a29ca307b9ac5aa88c1ac51a427 5 i.val)
def s49Move3Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ba6a49ca307b9ac5aac83985419420 5 i.val)
def s49Move3Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18ba6a49ca307b9ac5aac83985419420 5 i.val)
def s49Move4Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x7bdaa29ca307b9ac5a928c18851d020 5 i.val)
def s49Move4Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x7bdaa29ca307b9ac5a928c18851d020 5 i.val)
def s49Move5Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b92a99ca307b9ac5aa88018b618827 5 i.val)
def s49Move5Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b92a99ca307b9ac5aa88018b618827 5 i.val)
def s49Move6Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x7b8ab69ca307b9ac5a8a801a8919038 5 i.val)
def s49Move6Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xbd2a59ca307b9ac5a888c19221d827 5 i.val)
def s49Move7Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xbd2a59ca307b9ac5a888c19221d827 5 i.val)
def s49Move7Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x7b8ab69ca307b9ac5a8a801a8919038 5 i.val)
def s49Move8Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xb92a29ca307b9ac5aa88c1ac51a427 5 i.val)
def s49Move8Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x7b96a99ca307b9ac5a848018961d038 5 i.val)
def s49MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0xaffd4b, 0), (0x4, 2), (0x200, 13), (0x20, 15), (0x80, 17)], [(0x10, 2), (0x400000, 13), (0x100000, 15), (0x1000000, 17)])], s49Move0Map, s49Move0Inverse), ([([(0x1affd4a, 0), (0x100000, 2), (0x4, 3), (0x10, 5), (0x1, 7)], [(0x400000, 2), (0x20, 3), (0x200, 5), (0x80, 7)])], s49Move1Map, s49Move1Inverse), ([([(0xaffd4a, 0), (0x10, 1), (0x5, 7), (0x200, 11), (0xa0, 17)], [(0x500000, 18), (0x1000000, 24)])], s49Move2Map, s49Move2Inverse), ([([(0x1affdcb, 0), (0x4, 3), (0x200, 13), (0x10, 16)], [(0x20, 3), (0x400000, 13), (0x100000, 16)])], s49Move3Map, s49Move3Inverse), ([([(0xefff4b, 0), (0x10, 1), (0x80, 17), (0x4, 18)], [(0x20, 1), (0x1000000, 17), (0x100000, 18)])], s49Move4Map, s49Move4Inverse), ([([(0x1affd6e, 0), (0x1, 7), (0x200, 11), (0x10, 18)], [(0x80, 7), (0x100000, 11), (0x400000, 18)])], s49Move5Map, s49Move5Inverse), ([([(0xaffd4a, 0), (0x20, 4), (0x1, 7), (0x80, 17), (0x4, 20)], [(0x400010, 2), (0x200, 5), (0x100000, 15), (0x1000000, 24)])], s49Move6Map, s49Move6Inverse), ([([(0xaffd4a, 0), (0x100004, 2), (0x10, 5), (0x20, 15), (0x1, 24)], [(0x200, 4), (0x80, 7), (0x1000000, 17), (0x400000, 20)])], s49Move7Map, s49Move7Inverse), ([([(0xaffd4a, 0), (0x14, 18), (0x1, 24)], [(0x20, 1), (0x280, 7), (0x100000, 11), (0x1400000, 17)])], s49Move8Map, s49Move8Inverse)]
def s49Moves := dagMoves s49MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Autos : DagMovesOK s49Mask s49Goal 25 s49Moves := dagMovesOfCheck (by decide +kernel)
def s49Check := dagCheckNode s49Mask s49Goal s49Chart (dagKnownCloses s49Goal s49Cuts) 7 s49States s49Moves s49Links s49Sample s49Tags
def s49RootAt (token : Nat) : Bool :=
  let s := rootState s49StockWords 5 token
  !dagAllowedRoot s49Witnesses s.2.1 || dagLocal s49Mask s49Goal s49Chart (dagKnownCloses s49Goal s49Cuts) s ||
  dagRef 7 s49States s49Moves s49Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49RootBlock0 : treeBlock 0 64 s49RootAt = true := by decide +kernel
theorem s49Roots : dagCheckRoots s49Mask s49Goal s49Chart (dagKnownCloses s49Goal s49Cuts) s49Witnesses (dagRef 7 s49States s49Moves s49Links 0) s49StockWords 5 = true := s49RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Block0 : treeBlock 0 7 s49Check = true := by decide +kernel
theorem s49Blocks : treeBlock 0 7 s49Check = true := s49Block0
theorem s49Known : Known s49Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s4Stock) s23Stock) s22Stock) s21Stock) s19Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Stock : Lower s49Mask s49StockWords s49Goal 6 := by
  apply lowerDag _ _ _ _ s49Autos _ _ _ s49Known _ s49Roots s49Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s49StockWords; decide +kernel
  · decide +kernel
  · simp only [s49Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s50Mask : Nat := 0x1505415
abbrev s50Goal : Nat := sGoal &&& s50Mask
abbrev s50StockWords : List Nat := projectDAGStock s50Mask sBase [0, 2, 5, 7, 9, 4]
def s50Fact : (Nat × List Nat × Nat × Nat) := (s50Mask, s50StockWords, 6, s50Goal)
def s50Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17ace5183dab4b10e3aac6c168219020 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50Stock : Lower s50Mask s50StockWords s50Goal 6 := by
  apply lowerRelabelMasked s50Rows s39Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s51Mask : Nat := 0x1906419
abbrev s51Goal : Nat := sGoal &&& s51Mask
abbrev s51StockWords : List Nat := projectDAGStock s51Mask sBase [0, 2, 5, 8, 9, 4]
def s51Fact : (Nat × List Nat × Nat × Nat) := (s51Mask, s51StockWords, 6, s51Goal)
def s51Cuts : List (Nat × List Nat × Nat × Nat) := [s13Fact, s20Fact, s2Fact, s3Fact]
def s51Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[10, 13, 4, 20, 10, 10, 10, 10, 10, 10, 10, 10, 0, 3, 14, 23, 24, 0, 0, 0, 0, 0, 0, 0], rfl⟩
def s51Sample : (Nat × Nat) := (0xc0502e14000502e0d07034060d000341c0a01828000a0c0101c04018100004, 14)
def s51Witnesses := unpackWitnesses s51StockWords []
def s51Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x2e2002c2002b1002a10029100000a065390400002317d000001c3000004e521001113c80f 0x74c71c01ce98a5a011624d166284407110284ccd1231c400a0c0103007a662a38ca8d01d2c070262020c5220080e4b2662094caa931e24c74731c18c50501d8c020231c08ca0362904c7b703eec0f5b03bd00e99039bc0de0036a80d5702f540b9402d3c07ca01b1005c000f 10 4 12 5 1 4
def s51Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0xc738039c03b0008e80e41269802f0314580b8005a0334818e400a22051001f01952c075603cc01c580d80c74a628831c298a14074a02e0629099408c78201e0 i
def s51Tags := dagTraceTags s51Mask 14 (dagTagBases s51StockWords 0xe00000f1e038701fc000f 0xd02224c548889109109b3 14) 5 s51Data
def s51States := dagTrace s51Mask s51StockWords 5 s51Data
def s51Move0Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x3bdaad9ca307828c5a928398a4c082e 5 i.val)
def s51Move0Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x3bdaad9ca307828c5a928398a4c082e 5 i.val)
def s51MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0xef9ff6, 0), (0x2000, 7), (0x1, 14), (0x8, 21)], [(0x100000, 7), (0x4000, 14), (0x1000000, 21)])], s51Move0Map, s51Move0Inverse)]
def s51Moves := dagMoves s51MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Autos : DagMovesOK s51Mask s51Goal 25 s51Moves := dagMovesOfCheck (by decide +kernel)
def s51Check := dagCheckNode s51Mask s51Goal s51Chart (dagKnownCloses s51Goal s51Cuts) 30 s51States s51Moves s51Links s51Sample s51Tags
def s51RootAt (token : Nat) : Bool :=
  let s := rootState s51StockWords 5 token
  !dagAllowedRoot s51Witnesses s.2.1 || dagLocal s51Mask s51Goal s51Chart (dagKnownCloses s51Goal s51Cuts) s ||
  dagRef 30 s51States s51Moves s51Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51RootBlock0 : treeBlock 0 64 s51RootAt = true := by decide +kernel
theorem s51Roots : dagCheckRoots s51Mask s51Goal s51Chart (dagKnownCloses s51Goal s51Cuts) s51Witnesses (dagRef 30 s51States s51Moves s51Links 0) s51StockWords 5 = true := s51RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Block0 : treeBlock 0 16 s51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Block16 : treeBlock 16 14 s51Check = true := by decide +kernel
theorem s51Verified : treeBlock 0 30 s51Check = true := (@treeBlock_merge 0 16 14 s51Check s51Block0 s51Block16)
theorem s51Blocks : treeBlock 0 30 s51Check = true := s51Verified
theorem s51Known : Known s51Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s3Stock) s2Stock) s20Stock) s13Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Stock : Lower s51Mask s51StockWords s51Goal 6 := by
  apply lowerDag _ _ _ _ s51Autos _ _ _ s51Known _ s51Roots s51Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s51StockWords; decide +kernel
  · decide +kernel
  · simp only [s51Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s52Mask : Nat := 0x19c8019
abbrev s52Goal : Nat := sGoal &&& s52Mask
abbrev s52StockWords : List Nat := projectDAGStock s52Mask sBase [0, 3, 5, 8, 9, 4]
def s52Fact : (Nat × List Nat × Nat × Nat) := (s52Mask, s52StockWords, 6, s52Goal)
def s52Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab48c1cd64e4b53d28398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s52Stock : Lower s52Mask s52StockWords s52Goal 6 := by
  apply lowerRelabelMasked s52Rows s51Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s53Mask : Nat := 0x1c0701c
abbrev s53Goal : Nat := sGoal &&& s53Mask
abbrev s53StockWords : List Nat := projectDAGStock s53Mask sBase [0, 2, 7, 8, 9, 4]
def s53Fact : (Nat × List Nat × Nat × Nat) := (s53Mask, s53StockWords, 6, s53Goal)
def s53Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17c56969ca3078c8b50928398ad7040c 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Stock : Lower s53Mask s53StockWords s53Goal 6 := by
  apply lowerRelabelMasked s53Rows s51Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s54Mask : Nat := 0x1c07380
abbrev s54Goal : Nat := sGoal &&& s54Mask
abbrev s54StockWords : List Nat := projectDAGStock s54Mask sBase [1, 2, 7, 8, 9, 4]
def s54Fact : (Nat × List Nat × Nat × Nat) := (s54Mask, s54StockWords, 6, s54Goal)
def s54Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xc7568d9ca3079d2b520c520c56c0417 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s54Stock : Lower s54Mask s54StockWords s54Goal 6 := by
  apply lowerRelabelMasked s54Rows s51Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s55Mask : Nat := 0x1ce001c
abbrev s55Goal : Nat := sGoal &&& s55Mask
abbrev s55StockWords : List Nat := projectDAGStock s55Mask sBase [0, 3, 7, 8, 9, 4]
def s55Fact : (Nat × List Nat × Nat × Nat) := (s55Mask, s55StockWords, 6, s55Goal)
def s55Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17c569683dcd60c8b50928398b298411 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Stock : Lower s55Mask s55StockWords s55Goal 6 := by
  apply lowerRelabelMasked s55Rows s51Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s56Mask : Nat := 0x1ce0380
abbrev s56Goal : Nat := sGoal &&& s56Mask
abbrev s56StockWords : List Nat := projectDAGStock s56Mask sBase [1, 3, 7, 8, 9, 4]
def s56Fact : (Nat × List Nat × Nat × Nat) := (s56Mask, s56StockWords, 6, s56Goal)
def s56Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x119d69283dcd61d2b520c520c56c0417 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s56Stock : Lower s56Mask s56StockWords s56Goal 6 := by
  apply lowerRelabelMasked s56Rows s51Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s57Mask : Nat := 0x1ce7000
abbrev s57Goal : Nat := sGoal &&& s57Mask
abbrev s57StockWords : List Nat := projectDAGStock s57Mask sBase [2, 3, 7, 8, 9, 4]
def s57Fact : (Nat × List Nat × Nat × Nat) := (s57Mask, s57StockWords, 4, s57Goal)
def s57Cuts : List (Nat × List Nat × Nat × Nat) := []
def s57Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[13, 18, 22, 13, 13, 13, 13, 13, 13, 13, 13, 13, 12, 17, 14, 19, 23, 24, 12, 12, 12, 12, 12, 12], rfl⟩
def s57Sample : (Nat × Nat) := (0x30160b8582216098482e0d, 5)
def s57Witnesses := unpackWitnesses s57StockWords []
def s57Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x3403 0x58e30e086802c 5 2 10 2 1 2
def s57Data : (Nat → Nat × Nat) := fun i => decodeNode 3 13 0xe06388340160 i
def s57Tags := dagTraceTags s57Mask 5 (dagTagBases s57StockWords 0x3801f041 0x332490c0 5) 3 s57Data
def s57States := dagTrace s57Mask s57StockWords 3 s57Data
def s57MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s57Moves := dagMoves s57MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57Autos : DagMovesOK s57Mask s57Goal 25 s57Moves := dagMovesOfCheck (by decide +kernel)
def s57Check := dagCheckNode s57Mask s57Goal s57Chart (dagKnownCloses s57Goal s57Cuts) 4 s57States s57Moves s57Links s57Sample s57Tags
def s57RootAt (token : Nat) : Bool :=
  let s := rootState s57StockWords 3 token
  !dagAllowedRoot s57Witnesses s.2.1 || dagLocal s57Mask s57Goal s57Chart (dagKnownCloses s57Goal s57Cuts) s ||
  dagRef 4 s57States s57Moves s57Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57RootBlock0 : treeBlock 0 64 s57RootAt = true := by decide +kernel
theorem s57Roots : dagCheckRoots s57Mask s57Goal s57Chart (dagKnownCloses s57Goal s57Cuts) s57Witnesses (dagRef 4 s57States s57Moves s57Links 0) s57StockWords 3 = true := s57RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57Block0 : treeBlock 0 4 s57Check = true := by decide +kernel
theorem s57Blocks : treeBlock 0 4 s57Check = true := s57Block0
theorem s57Known : Known s57Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s57Stock : Lower s57Mask s57StockWords s57Goal 4 := by
  apply lowerDag _ _ _ _ s57Autos _ _ _ s57Known _ s57Roots s57Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s57StockWords; decide +kernel
  · decide +kernel
  · simp only [s57Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s58Mask : Nat := 0x3ff
abbrev s58Goal : Nat := sGoal &&& s58Mask
abbrev s58StockWords : List Nat := projectDAGStock s58Mask sBase [0, 5, 6, 7, 8, 9, 1]
def s58Fact : (Nat × List Nat × Nat × Nat) := (s58Mask, s58StockWords, 5, s58Goal)
def s58Witnesses := unpackWitnesses s58StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s58Stock : Lower s58Mask s58StockWords s58Goal 5 := by
  apply essentialLift (witnesses := s58Witnesses) (cut := s26Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s26StockWords) (by decide +kernel)
  · exact s26Stock
  · decide +kernel
def s59Mask : Nat := 0x18c6318
abbrev s59Goal : Nat := sGoal &&& s59Mask
abbrev s59StockWords : List Nat := projectDAGStock s59Mask sBase [0, 1, 2, 3, 8, 9, 4]
def s59Fact : (Nat × List Nat × Nat × Nat) := (s59Mask, s59StockWords, 5, s59Goal)
def s59Witnesses := unpackWitnesses s59StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s59Stock : Lower s59Mask s59StockWords s59Goal 5 := by
  apply essentialLift (witnesses := s59Witnesses) (cut := s30Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s30StockWords) (by decide +kernel)
  · exact s30Stock
  · decide +kernel
def s60Mask : Nat := 0x1f0001f
abbrev s60Goal : Nat := sGoal &&& s60Mask
abbrev s60StockWords : List Nat := projectDAGStock s60Mask sBase [0, 5, 6, 7, 8, 9, 4]
def s60Fact : (Nat × List Nat × Nat × Nat) := (s60Mask, s60StockWords, 5, s60Goal)
def s60Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x3bce510d60f7028d62c5652504c1cc5 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s60Stock : Lower s60Mask s60StockWords s60Goal 5 := by
  apply lowerRelabelMasked s60Rows s59Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s61Mask : Nat := 0x1f003e0
abbrev s61Goal : Nat := sGoal &&& s61Mask
abbrev s61StockWords : List Nat := projectDAGStock s61Mask sBase [1, 5, 6, 7, 8, 9, 4]
def s61Fact : (Nat × List Nat × Nat × Nat) := (s61Mask, s61StockWords, 5, s61Goal)
def s61Witnesses := unpackWitnesses s61StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s61Stock : Lower s61Mask s61StockWords s61Goal 5 := by
  apply essentialLift (witnesses := s61Witnesses) (cut := s37Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s37StockWords) (by decide +kernel)
  · exact s37Stock
  · decide +kernel
def s62Mask : Nat := 0x1f07c00
abbrev s62Goal : Nat := sGoal &&& s62Mask
abbrev s62StockWords : List Nat := projectDAGStock s62Mask sBase [2, 5, 6, 7, 8, 9, 4]
def s62Fact : (Nat × List Nat × Nat × Nat) := (s62Mask, s62StockWords, 5, s62Goal)
def s62Cuts : List (Nat × List Nat × Nat × Nat) := []
def s62Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[10, 11, 13, 20, 21, 22, 10, 10, 10, 10, 10, 10, 12, 14, 23, 24, 12, 12, 12, 12, 12, 12, 12, 12], rfl⟩
def s62Sample : (Nat × Nat) := (0x30160b85818160b8341c0d0c02c180a, 7)
def s62Witnesses := unpackWitnesses s62StockWords []
def s62Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x2 0x2f039 4 2 7 1 1 2
def s62Data : (Nat → Nat × Nat) := fun i => decodeNode 1 7 0x72 i
def s62Tags := dagTraceTags s62Mask 7 (dagTagBases s62StockWords 0x1c000ce00808f 0x1aa3282200015 7) 4 s62Data
def s62States := dagTrace s62Mask s62StockWords 4 s62Data
def s62Move0Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xe6356a9ca307e2d7ad128398a418820 5 i.val)
def s62Move0Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xe6356a9ca307e2d7ad128398a418820 5 i.val)
def s62MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0xf83ff, 0), (0x2000, 9), (0x4c00, 10), (0x1000, 11)], [(0x400000, 9), (0x1300000, 10), (0x800000, 11)])], s62Move0Map, s62Move0Inverse)]
def s62Moves := dagMoves s62MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s62Autos : DagMovesOK s62Mask s62Goal 25 s62Moves := dagMovesOfCheck (by decide +kernel)
def s62Check := dagCheckNode s62Mask s62Goal s62Chart (dagKnownCloses s62Goal s62Cuts) 1 s62States s62Moves s62Links s62Sample s62Tags
def s62RootAt (token : Nat) : Bool :=
  let s := rootState s62StockWords 4 token
  !dagAllowedRoot s62Witnesses s.2.1 || dagLocal s62Mask s62Goal s62Chart (dagKnownCloses s62Goal s62Cuts) s ||
  dagRef 1 s62States s62Moves s62Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s62RootBlock0 : treeBlock 0 64 s62RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s62RootBlock64 : treeBlock 64 64 s62RootAt = true := by decide +kernel
theorem s62RootVerified : treeBlock 0 128 s62RootAt = true := (@treeBlock_merge 0 64 64 s62RootAt s62RootBlock0 s62RootBlock64)
theorem s62Roots : dagCheckRoots s62Mask s62Goal s62Chart (dagKnownCloses s62Goal s62Cuts) s62Witnesses (dagRef 1 s62States s62Moves s62Links 0) s62StockWords 4 = true := s62RootVerified
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s62Block0 : treeBlock 0 1 s62Check = true := by decide +kernel
theorem s62Blocks : treeBlock 0 1 s62Check = true := s62Block0
theorem s62Known : Known s62Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s62Stock : Lower s62Mask s62StockWords s62Goal 5 := by
  apply lowerDag _ _ _ _ s62Autos _ _ _ s62Known _ s62Roots s62Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s62StockWords; decide +kernel
  · decide +kernel
  · simp only [s62Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s63Mask : Nat := 0x1ff8000
abbrev s63Goal : Nat := sGoal &&& s63Mask
abbrev s63StockWords : List Nat := projectDAGStock s63Mask sBase [3, 5, 6, 7, 8, 9, 4]
def s63Fact : (Nat × List Nat × Nat × Nat) := (s63Mask, s63StockWords, 5, s63Goal)
def s63Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab47358b54e5183d28398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s63Stock : Lower s63Mask s63StockWords s63Goal 5 := by
  apply lowerRelabelMasked s63Rows s62Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s64Mask : Nat := 0x5ef7
abbrev s64Goal : Nat := sGoal &&& s64Mask
abbrev s64StockWords : List Nat := projectDAGStock s64Mask sBase [0, 1, 5, 6, 7, 9, 2]
def s64Fact : (Nat × List Nat × Nat × Nat) := (s64Mask, s64StockWords, 7, s64Goal)
def s64Cuts : List (Nat × List Nat × Nat × Nat) := [s39Fact, s40Fact, s25Fact, s27Fact, s38Fact]
def s64Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 6, 2, 4, 9, 10, 11, 5, 5, 5, 5, 5, 0, 1, 7, 12, 14, 0, 0, 0, 0, 0, 0, 0], rfl⟩
def s64Sample : (Nat × Nat) := (0x702c180b0082c1c09038240209008180e05070100e04008101802038080002, 14)
def s64Witnesses := unpackWitnesses s64StockWords []
def s64Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xae400ac400a8a9200282000009c8000000096e27848000020200000001eb00000769b5688006100000172001695300050539001314a4000012141000000f2318002c800000a200092000821c8001a4001844b09404 0x3f628413283f6343a01c3901c370183c6203701a3a31c3901c373283601c35010429354092c3e62a3d32a3b3283802a34026303282d028303142c0122e6202d3142c0122a3152931432621316202f31e2b01e2801c2031c1901c266341f3281802825018236292201a203281f314170121d011150101d31c1601c1a31819328160081b620183141701215010130341201c24621216201e31e1c01f1401e1101b0a6340f3280d32a0c3280a6200801d08628060240501c03010050280302806334040280201c0e92d0b92c0962a0702b0102733073270721007100033 10 3 12 7 1 3
def s64Data : (Nat → Nat × Nat) := fun i => decodeNode 7 19 0x126ad0ca20c96346347ec54d0ca9a3103c32868638e4071c815343286a038d4041a8133407300c42a1881418a3031e50c40b0c5160092c01e5062aa4c51480e2807200c68940612b109162944034898808994203143e63c44c70e80f916202a63068ca0c98a150122a01058040a80f11034240384806c8838803281f25a04ca861940c92c02c40298a80b140802b02668080a0281402028060380809c081980 i
def s64Tags := dagTraceTags s64Mask 14 (dagTagBases s64StockWords 0x38001ce0007e2000401f0003f 0x3424908125626200010948989 14) 6 s64Data
def s64States := dagTrace s64Mask s64StockWords 6 s64Data
def s64MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s64Moves := dagMoves s64MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Autos : DagMovesOK s64Mask s64Goal 25 s64Moves := dagMovesOfCheck (by decide +kernel)
def s64Check := dagCheckNode s64Mask s64Goal s64Chart (dagKnownCloses s64Goal s64Cuts) 67 s64States s64Moves s64Links s64Sample s64Tags
def s64RootAt (token : Nat) : Bool :=
  let s := rootState s64StockWords 6 token
  !dagAllowedRoot s64Witnesses s.2.1 || dagLocal s64Mask s64Goal s64Chart (dagKnownCloses s64Goal s64Cuts) s ||
  dagRef 67 s64States s64Moves s64Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64RootBlock0 : treeBlock 0 64 s64RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64RootBlock64 : treeBlock 64 64 s64RootAt = true := by decide +kernel
theorem s64RootVerified : treeBlock 0 128 s64RootAt = true := (@treeBlock_merge 0 64 64 s64RootAt s64RootBlock0 s64RootBlock64)
theorem s64Roots : dagCheckRoots s64Mask s64Goal s64Chart (dagKnownCloses s64Goal s64Cuts) s64Witnesses (dagRef 67 s64States s64Moves s64Links 0) s64StockWords 6 = true := s64RootVerified
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block0 : treeBlock 0 16 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block16 : treeBlock 16 16 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block32 : treeBlock 32 16 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block48 : treeBlock 48 16 s64Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Block64 : treeBlock 64 3 s64Check = true := by decide +kernel
theorem s64Verified : treeBlock 0 67 s64Check = true := (@treeBlock_merge 0 32 35 s64Check (@treeBlock_merge 0 16 16 s64Check s64Block0 s64Block16) (@treeBlock_merge 32 16 19 s64Check s64Block32 (@treeBlock_merge 48 16 3 s64Check s64Block48 s64Block64)))
theorem s64Blocks : treeBlock 0 67 s64Check = true := s64Verified
theorem s64Known : Known s64Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s38Stock) s27Stock) s25Stock) s40Stock) s39Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s64Stock : Lower s64Mask s64StockWords s64Goal 7 := by
  apply lowerDag _ _ _ _ s64Autos _ _ _ s64Known _ s64Roots s64Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s64StockWords; decide +kernel
  · decide +kernel
  · simp only [s64Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s65Mask : Nat := 0x7bde
abbrev s65Goal : Nat := sGoal &&& s65Mask
abbrev s65StockWords : List Nat := projectDAGStock s65Mask sBase [0, 1, 6, 7, 8, 9, 2]
def s65Fact : (Nat × List Nat × Nat × Nat) := (s65Mask, s65StockWords, 7, s65Goal)
def s65Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b94c6ad253a0c400861 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s65Stock : Lower s65Mask s65StockWords s65Goal 7 := by
  apply lowerRelabelMasked s65Rows s64Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s66Mask : Nat := 0x9ce73
abbrev s66Goal : Nat := sGoal &&& s66Mask
abbrev s66StockWords : List Nat := projectDAGStock s66Mask sBase [0, 1, 2, 5, 6, 9, 3]
def s66Fact : (Nat × List Nat × Nat × Nat) := (s66Mask, s66StockWords, 5, s66Goal)
def s66Witnesses := unpackWitnesses s66StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s66Stock : Lower s66Mask s66StockWords s66Goal 5 := by
  apply essentialLift (witnesses := s66Witnesses) (cut := s42Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s42StockWords) (by decide +kernel)
  · exact s42Stock
  · decide +kernel
def s67Mask : Nat := 0xad6b5
abbrev s67Goal : Nat := sGoal &&& s67Mask
abbrev s67StockWords : List Nat := projectDAGStock s67Mask sBase [0, 1, 2, 5, 7, 9, 3]
def s67Witnesses := unpackWitnesses s67StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s67Stock : Lower s67Mask s67StockWords s67Goal 6 := by
  apply essentialLift (witnesses := s67Witnesses) (cut := s44Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s44StockWords) (by decide +kernel)
  · exact s44Stock
  · decide +kernel
def s68Mask : Nat := 0xb5ad6
abbrev s68Goal : Nat := sGoal &&& s68Mask
abbrev s68StockWords : List Nat := projectDAGStock s68Mask sBase [0, 1, 2, 6, 7, 9, 3]
def s68Fact : (Nat × List Nat × Nat × Nat) := (s68Mask, s68StockWords, 6, s68Goal)
def s68Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca2f839ac52d28394c418801 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s68Stock : Lower s68Mask s68StockWords s68Goal 6 := by
  apply lowerRelabelMasked s68Rows s67Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s69Mask : Nat := 0xb82f7
abbrev s69Goal : Nat := sGoal &&& s69Mask
abbrev s69StockWords : List Nat := projectDAGStock s69Mask sBase [0, 1, 5, 6, 7, 9, 3]
def s69Fact : (Nat × List Nat × Nat × Nat) := (s69Mask, s69StockWords, 7, s69Goal)
def s69Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab4939ac5cd5183d28398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s69Stock : Lower s69Mask s69StockWords s69Goal 7 := by
  apply lowerRelabelMasked s69Rows s64Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s70Mask : Nat := 0xbdc17
abbrev s70Goal : Nat := sGoal &&& s70Mask
abbrev s70StockWords : List Nat := projectDAGStock s70Mask sBase [0, 2, 5, 6, 7, 9, 3]
def s70Fact : (Nat × List Nat × Nat × Nat) := (s70Mask, s70StockWords, 5, s70Goal)
def s70Witnesses := unpackWitnesses s70StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s70Stock : Lower s70Mask s70StockWords s70Goal 5 := by
  apply essentialLift (witnesses := s70Witnesses) (cut := s29Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s29StockWords) (by decide +kernel)
  · exact s29Stock
  · decide +kernel
def s71Mask : Nat := 0xdec1b
abbrev s71Goal : Nat := sGoal &&& s71Mask
abbrev s71StockWords : List Nat := projectDAGStock s71Mask sBase [0, 2, 5, 6, 8, 9, 3]
def s71Witnesses := unpackWitnesses s71StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s71Stock : Lower s71Mask s71StockWords s71Goal 4 := by
  apply essentialLift (witnesses := s71Witnesses) (cut := s46Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s46StockWords) (by decide +kernel)
  · exact s46Stock
  · decide +kernel
def s72Mask : Nat := 0xef41d
abbrev s72Goal : Nat := sGoal &&& s72Mask
abbrev s72StockWords : List Nat := projectDAGStock s72Mask sBase [0, 2, 5, 7, 8, 9, 3]
def s72Fact : (Nat × List Nat × Nat × Nat) := (s72Mask, s72StockWords, 5, s72Goal)
def s72Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c2327b96c6a928398a408860 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s72Stock : Lower s72Mask s72StockWords s72Goal 5 := by
  apply lowerRelabelMasked s72Rows s70Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s73Mask : Nat := 0xf781e
abbrev s73Goal : Nat := sGoal &&& s73Mask
abbrev s73StockWords : List Nat := projectDAGStock s73Mask sBase [0, 2, 6, 7, 8, 9, 3]
def s73Fact : (Nat × List Nat × Nat × Nat) := (s73Mask, s73StockWords, 5, s73Goal)
def s73Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49be328394c6ad28398a400861 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s73Stock : Lower s73Mask s73StockWords s73Goal 5 := by
  apply lowerRelabelMasked s73Rows s70Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s74Mask : Nat := 0x1398273
abbrev s74Goal : Nat := sGoal &&& s74Mask
abbrev s74StockWords : List Nat := projectDAGStock s74Mask sBase [0, 1, 3, 5, 6, 9, 4]
def s74Fact : (Nat × List Nat × Nat × Nat) := (s74Mask, s74StockWords, 5, s74Goal)
def s74Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17b4a2ec3595a4d6a83d28398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s74Stock : Lower s74Mask s74StockWords s74Goal 5 := by
  apply lowerRelabelMasked s74Rows s66Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s75Mask : Nat := 0x139cc13
abbrev s75Goal : Nat := sGoal &&& s75Mask
abbrev s75StockWords : List Nat := projectDAGStock s75Mask sBase [0, 2, 3, 5, 6, 9, 4]
def s75Fact : (Nat × List Nat × Nat × Nat) := (s75Mask, s75StockWords, 4, s75Goal)
def s75Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17b4a2d0d590582897a90731464c0a6e 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s75Stock : Lower s75Mask s75StockWords s75Goal 4 := by
  apply lowerRelabelMasked s75Rows s71Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s76Mask : Nat := 0x15056b5
abbrev s76Goal : Nat := sGoal &&& s76Mask
abbrev s76StockWords : List Nat := projectDAGStock s76Mask sBase [0, 1, 2, 5, 7, 9, 4]
def s76Fact : (Nat × List Nat × Nat × Nat) := (s76Mask, s76StockWords, 7, s76Goal)
def s76Cuts : List (Nat × List Nat × Nat × Nat) := [s49Fact, s50Fact]
def s76Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 10, 2, 4, 9, 20, 22, 5, 5, 5, 5, 5, 0, 7, 12, 14, 24, 0, 0, 0, 0, 0, 0, 0], rfl⟩
def s76Sample : (Nat × Nat) := (0x0, 0)
def s76Witnesses := unpackWitnesses s76StockWords []
def s76Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def s76Data : (Nat → Nat × Nat) := fun _ => (0,0)
def s76Tags := dagTraceTags s76Mask 0 (dagTagBases s76StockWords 0x0 0x0 0) 6 s76Data
def s76States := dagTrace s76Mask s76StockWords 6 s76Data
def s76MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s76Moves := dagMoves s76MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s76Autos : DagMovesOK s76Mask s76Goal 25 s76Moves := dagMovesOfCheck (by decide +kernel)
def s76Check := dagCheckNode s76Mask s76Goal s76Chart (dagKnownCloses s76Goal s76Cuts) 0 s76States s76Moves s76Links s76Sample s76Tags
def s76RootAt (token : Nat) : Bool :=
  let s := rootState s76StockWords 6 token
  !dagAllowedRoot s76Witnesses s.2.1 || dagLocal s76Mask s76Goal s76Chart (dagKnownCloses s76Goal s76Cuts) s ||
  dagRef 0 s76States s76Moves s76Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s76RootBlock0 : treeBlock 0 64 s76RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s76RootBlock64 : treeBlock 64 64 s76RootAt = true := by decide +kernel
theorem s76RootVerified : treeBlock 0 128 s76RootAt = true := (@treeBlock_merge 0 64 64 s76RootAt s76RootBlock0 s76RootBlock64)
theorem s76Roots : dagCheckRoots s76Mask s76Goal s76Chart (dagKnownCloses s76Goal s76Cuts) s76Witnesses (dagRef 0 s76States s76Moves s76Links 0) s76StockWords 6 = true := s76RootVerified
theorem s76Blocks : treeBlock 0 0 s76Check = true := rfl
theorem s76Known : Known s76Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s50Stock) s49Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s76Stock : Lower s76Mask s76StockWords s76Goal 7 := by
  apply lowerDag _ _ _ _ s76Autos _ _ _ s76Known _ s76Roots s76Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s76StockWords; decide +kernel
  · decide +kernel
  · simp only [s76Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s77Mask : Nat := 0x15ad415
abbrev s77Goal : Nat := sGoal &&& s77Mask
abbrev s77StockWords : List Nat := projectDAGStock s77Mask sBase [0, 2, 3, 5, 7, 9, 4]
def s77Fact : (Nat × List Nat × Nat × Nat) := (s77Mask, s77StockWords, 6, s77Goal)
def s77Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17aca0d8ae697b10e3aac6c168219020 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s77Stock : Lower s77Mask s77StockWords s77Goal 6 := by
  apply lowerRelabelMasked s77Rows s67Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s78Mask : Nat := 0x1605ad6
abbrev s78Goal : Nat := sGoal &&& s78Mask
abbrev s78StockWords : List Nat := projectDAGStock s78Mask sBase [0, 1, 2, 6, 7, 9, 4]
def s78Fact : (Nat × List Nat × Nat × Nat) := (s78Mask, s78StockWords, 7, s78Goal)
def s78Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bda959ca307b9ac52d28394c418801 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s78Stock : Lower s78Mask s78StockWords s78Goal 7 := by
  apply lowerRelabelMasked s78Rows s76Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s79Mask : Nat := 0x1705c17
abbrev s79Goal : Nat := sGoal &&& s79Mask
abbrev s79StockWords : List Nat := projectDAGStock s79Mask sBase [0, 2, 5, 6, 7, 9, 4]
def s79Fact : (Nat × List Nat × Nat × Nat) := (s79Mask, s79StockWords, 7, s79Goal)
def s79Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x179ca307b5283b0ce5aac5c568219020 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s79Stock : Lower s79Mask s79StockWords s79Goal 7 := by
  apply lowerRelabelMasked s79Rows s64Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s80Mask : Nat := 0x1705ee0
abbrev s80Goal : Nat := sGoal &&& s80Mask
abbrev s80StockWords : List Nat := projectDAGStock s80Mask sBase [1, 2, 5, 6, 7, 9, 4]
def s80Cuts : List (Nat × List Nat × Nat × Nat) := [s34Fact]
def s80Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 10, 6, 11, 9, 20, 21, 22, 5, 5, 5, 5, 7, 12, 14, 24, 7, 7, 7, 7, 7, 7, 7, 7], rfl⟩
def s80Sample : (Nat × Nat) := (0x3016060580e160c054180b070240e05, 7)
def s80Witnesses := unpackWitnesses s80StockWords []
def s80Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x1 0x71 2 1 7 1 1 1
def s80Data : (Nat → Nat × Nat) := fun i => decodeNode 1 8 0xe2 i
def s80Tags := dagTraceTags s80Mask 7 (dagTagBases s80StockWords 0x1e01701804203 0x1225350001311 7) 4 s80Data
def s80States := dagTrace s80Mask s80StockWords 4 s80Data
def s80MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s80Moves := dagMoves s80MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s80Autos : DagMovesOK s80Mask s80Goal 25 s80Moves := dagMovesOfCheck (by decide +kernel)
def s80Check := dagCheckNode s80Mask s80Goal s80Chart (dagKnownCloses s80Goal s80Cuts) 1 s80States s80Moves s80Links s80Sample s80Tags
def s80RootAt (token : Nat) : Bool :=
  let s := rootState s80StockWords 4 token
  !dagAllowedRoot s80Witnesses s.2.1 || dagLocal s80Mask s80Goal s80Chart (dagKnownCloses s80Goal s80Cuts) s ||
  dagRef 1 s80States s80Moves s80Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s80RootBlock0 : treeBlock 0 64 s80RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s80RootBlock64 : treeBlock 64 64 s80RootAt = true := by decide +kernel
theorem s80RootVerified : treeBlock 0 128 s80RootAt = true := (@treeBlock_merge 0 64 64 s80RootAt s80RootBlock0 s80RootBlock64)
theorem s80Roots : dagCheckRoots s80Mask s80Goal s80Chart (dagKnownCloses s80Goal s80Cuts) s80Witnesses (dagRef 1 s80States s80Moves s80Links 0) s80StockWords 4 = true := s80RootVerified
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s80Block0 : treeBlock 0 1 s80Check = true := by decide +kernel
theorem s80Blocks : treeBlock 0 1 s80Check = true := s80Block0
theorem s80Known : Known s80Cuts := extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s34Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s80Stock : Lower s80Mask s80StockWords s80Goal 5 := by
  apply lowerDag _ _ _ _ s80Autos _ _ _ s80Known _ s80Roots s80Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s80StockWords; decide +kernel
  · decide +kernel
  · simp only [s80Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def s81Mask : Nat := 0x17b82e0
abbrev s81Goal : Nat := sGoal &&& s81Mask
abbrev s81StockWords : List Nat := projectDAGStock s81Mask sBase [1, 3, 5, 6, 7, 9, 4]
def s81Fact : (Nat × List Nat × Nat × Nat) := (s81Mask, s81StockWords, 5, s81Goal)
def s81Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab4939ac5cd5183d28398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s81Stock : Lower s81Mask s81StockWords s81Goal 5 := by
  apply lowerRelabelMasked s81Rows s80Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s82Mask : Nat := 0x1906739
abbrev s82Goal : Nat := sGoal &&& s82Mask
abbrev s82StockWords : List Nat := projectDAGStock s82Mask sBase [0, 1, 2, 5, 8, 9, 4]
def s82Cuts : List (Nat × List Nat × Nat × Nat) := [s51Fact, s32Fact, s41Fact, s12Fact, s13Fact, s19Fact, s3Fact]
def s82Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 10, 8, 13, 4, 9, 20, 5, 5, 5, 5, 5, 0, 3, 14, 23, 24, 0, 0, 0, 0, 0, 0, 0], rfl⟩
def s82Sample : (Nat × Nat) := (0xc0502e14000502e0d07034060d000342e0a07028060a0c0241c090b8200608000141c04018100004, 18)
def s82Witnesses := unpackWitnesses s82StockWords []
def s82Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xac6a1a44000000098e24808007c400001e169191000005c800584000011500000404003c400000e11640010404 0x3e0a0f0283a0a0fb343c070e810459010b2840c70e03432078b00832040b01034c70c02a2e074a8081ec70933422c707b341aca46314120a4381e080204b1c0e040201026cd483261cc745b1c14c5040350c0a8281d060200808361f4a075041b4005d 10 4 11 6 1 4
def s82Data : (Nat → Nat × Nat) := fun i => decodeNode 6 17 0x640719438c71c668e81c74083a0d1c0fa031c5408320a9503aa81058042a1d4066a1b34458e22c9836687b1d0d9498c50c6381b140d8e120d43020382a0c0e860404010186d0004021740 i
def s82Tags := dagTraceTags s82Mask 18 (dagTagBases s82StockWords 0x380000031c7830e1c207f00003e00007 0x344a088b11553222024224400000991b 18) 6 s82Data
def s82States := dagTrace s82Mask s82StockWords 6 s82Data
def s82MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s82Moves := dagMoves s82MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82Autos : DagMovesOK s82Mask s82Goal 25 s82Moves := dagMovesOfCheck (by decide +kernel)
def s82Check := dagCheckNode s82Mask s82Goal s82Chart (dagKnownCloses s82Goal s82Cuts) 35 s82States s82Moves s82Links s82Sample s82Tags
def s82RootAt (token : Nat) : Bool :=
  let s := rootState s82StockWords 6 token
  !dagAllowedRoot s82Witnesses s.2.1 || dagLocal s82Mask s82Goal s82Chart (dagKnownCloses s82Goal s82Cuts) s ||
  dagRef 35 s82States s82Moves s82Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82RootBlock0 : treeBlock 0 64 s82RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82RootBlock64 : treeBlock 64 64 s82RootAt = true := by decide +kernel
theorem s82RootVerified : treeBlock 0 128 s82RootAt = true := (@treeBlock_merge 0 64 64 s82RootAt s82RootBlock0 s82RootBlock64)
theorem s82Roots : dagCheckRoots s82Mask s82Goal s82Chart (dagKnownCloses s82Goal s82Cuts) s82Witnesses (dagRef 35 s82States s82Moves s82Links 0) s82StockWords 6 = true := s82RootVerified
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82Block0 : treeBlock 0 16 s82Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82Block16 : treeBlock 16 16 s82Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82Block32 : treeBlock 32 3 s82Check = true := by decide +kernel
theorem s82Verified : treeBlock 0 35 s82Check = true := (@treeBlock_merge 0 16 19 s82Check s82Block0 (@treeBlock_merge 16 16 3 s82Check s82Block16 s82Block32))
theorem s82Blocks : treeBlock 0 35 s82Check = true := s82Verified
theorem s82Known : Known s82Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s3Stock) s19Stock) s13Stock) s12Stock) s41Stock) s32Stock) s51Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s82Stock : Lower s82Mask s82StockWords s82Goal 7 := by
  apply lowerDag _ _ _ _ s82Autos _ _ _ s82Known _ s82Roots s82Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s82StockWords; decide +kernel
  · decide +kernel
  · simp only [s82Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s83Mask : Nat := 0x19ce419
abbrev s83Goal : Nat := sGoal &&& s83Mask
abbrev s83StockWords : List Nat := projectDAGStock s83Mask sBase [0, 2, 3, 5, 8, 9, 4]
def s83Fact : (Nat × List Nat × Nat × Nat) := (s83Mask, s83StockWords, 6, s83Goal)
def s83Witnesses := unpackWitnesses s83StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s83Stock : Lower s83Mask s83StockWords s83Goal 6 := by
  apply essentialLift (witnesses := s83Witnesses) (cut := s52Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s52StockWords) (by decide +kernel)
  · exact s52Stock
  · decide +kernel
def s84Mask : Nat := 0x1a06b5a
abbrev s84Goal : Nat := sGoal &&& s84Mask
abbrev s84StockWords : List Nat := projectDAGStock s84Mask sBase [0, 1, 2, 6, 8, 9, 4]
def s84Fact : (Nat × List Nat × Nat × Nat) := (s84Mask, s84StockWords, 7, s84Goal)
def s84Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bda959ca307b9ac52d28394c418801 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s84Stock : Lower s84Mask s84StockWords s84Goal 7 := by
  apply lowerRelabelMasked s84Rows s82Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s85Mask : Nat := 0x1bd801b
abbrev s85Goal : Nat := sGoal &&& s85Mask
abbrev s85StockWords : List Nat := projectDAGStock s85Mask sBase [0, 3, 5, 6, 8, 9, 4]
def s85Fact : (Nat × List Nat × Nat × Nat) := (s85Mask, s85StockWords, 6, s85Goal)
def s85Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x3bda320d5cd8028c5bd4941cc4c1453 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s85Stock : Lower s85Mask s85StockWords s85Goal 6 := by
  apply lowerRelabelMasked s85Rows s83Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s86Mask : Nat := 0x1c0739c
abbrev s86Goal : Nat := sGoal &&& s86Mask
abbrev s86StockWords : List Nat := projectDAGStock s86Mask sBase [0, 1, 2, 7, 8, 9, 4]
def s86Cuts : List (Nat × List Nat × Nat × Nat) := [s53Fact, s54Fact]
def s86Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[2, 8, 13, 4, 9, 22, 2, 2, 2, 2, 2, 2, 7, 12, 3, 14, 23, 24, 7, 7, 7, 7, 7, 7], rfl⟩
def s86Sample : (Nat × Nat) := (0x0, 0)
def s86Witnesses := unpackWitnesses s86StockWords []
def s86Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def s86Data : (Nat → Nat × Nat) := fun _ => (0,0)
def s86Tags := dagTraceTags s86Mask 0 (dagTagBases s86StockWords 0x0 0x0 0) 6 s86Data
def s86States := dagTrace s86Mask s86StockWords 6 s86Data
def s86MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s86Moves := dagMoves s86MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s86Autos : DagMovesOK s86Mask s86Goal 25 s86Moves := dagMovesOfCheck (by decide +kernel)
def s86Check := dagCheckNode s86Mask s86Goal s86Chart (dagKnownCloses s86Goal s86Cuts) 0 s86States s86Moves s86Links s86Sample s86Tags
def s86RootAt (token : Nat) : Bool :=
  let s := rootState s86StockWords 6 token
  !dagAllowedRoot s86Witnesses s.2.1 || dagLocal s86Mask s86Goal s86Chart (dagKnownCloses s86Goal s86Cuts) s ||
  dagRef 0 s86States s86Moves s86Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s86RootBlock0 : treeBlock 0 64 s86RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s86RootBlock64 : treeBlock 64 64 s86RootAt = true := by decide +kernel
theorem s86RootVerified : treeBlock 0 128 s86RootAt = true := (@treeBlock_merge 0 64 64 s86RootAt s86RootBlock0 s86RootBlock64)
theorem s86Roots : dagCheckRoots s86Mask s86Goal s86Chart (dagKnownCloses s86Goal s86Cuts) s86Witnesses (dagRef 0 s86States s86Moves s86Links 0) s86StockWords 6 = true := s86RootVerified
theorem s86Blocks : treeBlock 0 0 s86Check = true := rfl
theorem s86Known : Known s86Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s54Stock) s53Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s86Stock : Lower s86Mask s86StockWords s86Goal 7 := by
  apply lowerDag _ _ _ _ s86Autos _ _ _ s86Known _ s86Roots s86Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s86StockWords; decide +kernel
  · decide +kernel
  · simp only [s86Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s87Mask : Nat := 0x1ce039c
abbrev s87Goal : Nat := sGoal &&& s87Mask
abbrev s87StockWords : List Nat := projectDAGStock s87Mask sBase [0, 1, 3, 7, 8, 9, 4]
def s87Fact : (Nat × List Nat × Nat × Nat) := (s87Mask, s87StockWords, 7, s87Goal)
def s87Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab483dcd64e515a928398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s87Stock : Lower s87Mask s87StockWords s87Goal 7 := by
  apply lowerRelabelMasked s87Rows s86Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s88Mask : Nat := 0x1ce701c
abbrev s88Goal : Nat := sGoal &&& s88Mask
abbrev s88StockWords : List Nat := projectDAGStock s88Mask sBase [0, 2, 3, 7, 8, 9, 4]
def s88Fact : (Nat × List Nat × Nat × Nat) := (s88Mask, s88StockWords, 7, s88Goal)
def s88Cuts : List (Nat × List Nat × Nat × Nat) := [s53Fact, s55Fact, s17Fact, s18Fact, s35Fact, s47Fact, s57Fact]
def s88Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[2, 13, 18, 4, 22, 2, 2, 2, 2, 2, 2, 2, 12, 17, 3, 14, 19, 23, 24, 12, 12, 12, 12, 12], rfl⟩
def s88Sample : (Nat × Nat) := (0xc0582e16098582216098482212018482e0d0c0102604018102602060080602, 14)
def s88Witnesses := unpackWitnesses s88StockWords []
def s88Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x7c57937817620000007427317210007116e30006d16496310000005d60005c15b10000005920000005720005250000005020000000000004a600000048200045336f3240003020002c40002a20000000002730000000002431e61b30001921631511231111010000000e20000a4000091045004 0x3831e490294701d440113f008499344601c4301042010499344101047934460344202842628426284493443034410283f6284c9354b9343532a3731e4a035480294501d400113e0082a0293a92c386201c3142d0292c01d220083893431028346302701c323263101d2d6292f6260d6201a314250122d9342c6342a92c2962928620163142702a2401225034240282231d02314120083c92c3b62b39629376210f6203632b353151b3143302b3002a2e0292b01f2601d23013210081c31e180291701d140081e01f130081c3291a0291601112008186291a31e18934176341631c1431d1331c120121f6291d6281b31e190291501f110080d0290901d020080e6240701c0d31e0b01e050100701c093280b03404010070280602807012060080931e08314050280401e020120f31e0c0290a01f03011010083d079200711006900059 12 4 12 7 1 4
def s88Data : (Nat → Nat × Nat) := fun i => decodeNode 7 19 0x49abe9347c06afa4d24814be9348c06918075f49a4103482c51080a20808be6287e010f81e404962162b43258e98a50c9a386214265684c550b183402b4264cc40758815216265e052864d1631a2c01f432589d8a53b102702a4e03a840d12014240134263a880210838806292203e798a089949c31e2263c680a48c9a166342c6385807c898e9231c240244802088348031e02c4838c786814810341603e04c78218a040120c010180a0200f040110202408020082c80 i
def s88Tags := dagTraceTags s88Mask 14 (dagTagBases s88StockWords 0x3c0000e03c0f01c380010003f 0x3060a8d10c91408f140008089 14) 6 s88Data
def s88States := dagTrace s88Mask s88StockWords 6 s88Data
def s88MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s88Moves := dagMoves s88MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s88Autos : DagMovesOK s88Mask s88Goal 25 s88Moves := dagMovesOfCheck (by decide +kernel)
def s88Check := dagCheckNode s88Mask s88Goal s88Chart (dagKnownCloses s88Goal s88Cuts) 77 s88States s88Moves s88Links s88Sample s88Tags
def s88RootAt (token : Nat) : Bool :=
  let s := rootState s88StockWords 6 token
  !dagAllowedRoot s88Witnesses s.2.1 || dagLocal s88Mask s88Goal s88Chart (dagKnownCloses s88Goal s88Cuts) s ||
  dagRef 77 s88States s88Moves s88Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s88RootBlock0 : treeBlock 0 64 s88RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s88RootBlock64 : treeBlock 64 64 s88RootAt = true := by decide +kernel
theorem s88RootVerified : treeBlock 0 128 s88RootAt = true := (@treeBlock_merge 0 64 64 s88RootAt s88RootBlock0 s88RootBlock64)
theorem s88Roots : dagCheckRoots s88Mask s88Goal s88Chart (dagKnownCloses s88Goal s88Cuts) s88Witnesses (dagRef 77 s88States s88Moves s88Links 0) s88StockWords 6 = true := s88RootVerified
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s88Block0 : treeBlock 0 16 s88Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s88Block16 : treeBlock 16 16 s88Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s88Block32 : treeBlock 32 16 s88Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s88Block48 : treeBlock 48 16 s88Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s88Block64 : treeBlock 64 13 s88Check = true := by decide +kernel
theorem s88Verified : treeBlock 0 77 s88Check = true := (@treeBlock_merge 0 32 45 s88Check (@treeBlock_merge 0 16 16 s88Check s88Block0 s88Block16) (@treeBlock_merge 32 16 29 s88Check s88Block32 (@treeBlock_merge 48 16 13 s88Check s88Block48 s88Block64)))
theorem s88Blocks : treeBlock 0 77 s88Check = true := s88Verified
theorem s88Known : Known s88Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s57Stock) s47Stock) s35Stock) s18Stock) s17Stock) s55Stock) s53Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s88Stock : Lower s88Mask s88StockWords s88Goal 7 := by
  apply lowerDag _ _ _ _ s88Autos _ _ _ s88Known _ s88Roots s88Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s88StockWords; decide +kernel
  · decide +kernel
  · simp only [s88Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s89Mask : Nat := 0x1ce7380
abbrev s89Goal : Nat := sGoal &&& s89Mask
abbrev s89StockWords : List Nat := projectDAGStock s89Mask sBase [1, 2, 3, 7, 8, 9, 4]
def s89Fact : (Nat × List Nat × Nat × Nat) := (s89Mask, s89StockWords, 6, s89Goal)
def s89Witnesses := unpackWitnesses s89StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s89Stock : Lower s89Mask s89StockWords s89Goal 6 := by
  apply essentialLift (witnesses := s89Witnesses) (cut := s56Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s56StockWords) (by decide +kernel)
  · exact s56Stock
  · decide +kernel
def s90Mask : Nat := 0x1d0741d
abbrev s90Goal : Nat := sGoal &&& s90Mask
abbrev s90StockWords : List Nat := projectDAGStock s90Mask sBase [0, 2, 5, 7, 8, 9, 4]
def s90Fact : (Nat × List Nat × Nat × Nat) := (s90Mask, s90StockWords, 7, s90Goal)
def s90Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18712b39460f5dda34a28a01cd6608a1 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s90Stock : Lower s90Mask s90StockWords s90Goal 7 := by
  apply lowerRelabelMasked s90Rows s86Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s91Mask : Nat := 0x1d077a0
abbrev s91Goal : Nat := sGoal &&& s91Mask
abbrev s91StockWords : List Nat := projectDAGStock s91Mask sBase [1, 2, 5, 7, 8, 9, 4]
def s91Fact : (Nat × List Nat × Nat × Nat) := (s91Mask, s91StockWords, 7, s91Goal)
def s91Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18756699460f5dda62228a188b660407 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s91Stock : Lower s91Mask s91StockWords s91Goal 7 := by
  apply lowerRelabelMasked s91Rows s82Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s92Mask : Nat := 0x1de801d
abbrev s92Goal : Nat := sGoal &&& s92Mask
abbrev s92StockWords : List Nat := projectDAGStock s92Mask sBase [0, 3, 5, 7, 8, 9, 4]
def s92Fact : (Nat × List Nat × Nat × Nat) := (s92Mask, s92StockWords, 7, s92Goal)
def s92Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18992b07358b55e434a28f01cd6888a1 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s92Stock : Lower s92Mask s92StockWords s92Goal 7 := by
  apply lowerRelabelMasked s92Rows s86Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s93Mask : Nat := 0x1de83a0
abbrev s93Goal : Nat := sGoal &&& s93Mask
abbrev s93StockWords : List Nat := projectDAGStock s93Mask sBase [1, 3, 5, 7, 8, 9, 4]
def s93Fact : (Nat × List Nat × Nat × Nat) := (s93Mask, s93StockWords, 7, s93Goal)
def s93Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x189d6097358b55e462228f188b688407 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s93Stock : Lower s93Mask s93StockWords s93Goal 7 := by
  apply lowerRelabelMasked s93Rows s82Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s94Mask : Nat := 0x1def400
abbrev s94Goal : Nat := sGoal &&& s94Mask
abbrev s94StockWords : List Nat := projectDAGStock s94Mask sBase [2, 3, 5, 7, 8, 9, 4]
def s94Fact : (Nat × List Nat × Nat × Nat) := (s94Mask, s94StockWords, 5, s94Goal)
def s94Cuts : List (Nat × List Nat × Nat × Nat) := [s57Fact]
def s94Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[10, 15, 13, 18, 20, 22, 10, 10, 10, 10, 10, 10, 12, 17, 14, 19, 23, 24, 12, 12, 12, 12, 12, 12], rfl⟩
def s94Sample : (Nat × Nat) := (0x30160b85822160c0502e1409848180a, 7)
def s94Witnesses := unpackWitnesses s94StockWords []
def s94Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x1 0x78 2 1 7 1 1 1
def s94Data : (Nat → Nat × Nat) := fun i => decodeNode 1 8 0xf0 i
def s94Tags := dagTraceTags s94Mask 7 (dagTagBases s94StockWords 0x1f0002e034101 0x1b25242200901 7) 4 s94Data
def s94States := dagTrace s94Mask s94StockWords 4 s94Data
def s94MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s94Moves := dagMoves s94MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s94Autos : DagMovesOK s94Mask s94Goal 25 s94Moves := dagMovesOfCheck (by decide +kernel)
def s94Check := dagCheckNode s94Mask s94Goal s94Chart (dagKnownCloses s94Goal s94Cuts) 1 s94States s94Moves s94Links s94Sample s94Tags
def s94RootAt (token : Nat) : Bool :=
  let s := rootState s94StockWords 4 token
  !dagAllowedRoot s94Witnesses s.2.1 || dagLocal s94Mask s94Goal s94Chart (dagKnownCloses s94Goal s94Cuts) s ||
  dagRef 1 s94States s94Moves s94Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s94RootBlock0 : treeBlock 0 64 s94RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s94RootBlock64 : treeBlock 64 64 s94RootAt = true := by decide +kernel
theorem s94RootVerified : treeBlock 0 128 s94RootAt = true := (@treeBlock_merge 0 64 64 s94RootAt s94RootBlock0 s94RootBlock64)
theorem s94Roots : dagCheckRoots s94Mask s94Goal s94Chart (dagKnownCloses s94Goal s94Cuts) s94Witnesses (dagRef 1 s94States s94Moves s94Links 0) s94StockWords 4 = true := s94RootVerified
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s94Block0 : treeBlock 0 1 s94Check = true := by decide +kernel
theorem s94Blocks : treeBlock 0 1 s94Check = true := s94Block0
theorem s94Known : Known s94Cuts := extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s57Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s94Stock : Lower s94Mask s94StockWords s94Goal 5 := by
  apply lowerDag _ _ _ _ s94Autos _ _ _ s94Known _ s94Roots s94Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s94StockWords; decide +kernel
  · decide +kernel
  · simp only [s94Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def s95Mask : Nat := 0x1e003de
abbrev s95Goal : Nat := sGoal &&& s95Mask
abbrev s95StockWords : List Nat := projectDAGStock s95Mask sBase [0, 1, 6, 7, 8, 9, 4]
def s95Fact : (Nat × List Nat × Nat × Nat) := (s95Mask, s95StockWords, 7, s95Goal)
def s95Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18a12699460f75da3622ab0a8d628807 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s95Stock : Lower s95Mask s95StockWords s95Goal 7 := by
  apply lowerRelabelMasked s95Rows s76Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s96Mask : Nat := 0x1e0781e
abbrev s96Goal : Nat := sGoal &&& s96Mask
abbrev s96StockWords : List Nat := projectDAGStock s96Mask sBase [0, 2, 6, 7, 8, 9, 4]
def s96Fact : (Nat × List Nat × Nat × Nat) := (s96Mask, s96StockWords, 7, s96Goal)
def s96Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18712939460f55da34a2ab09cd6608a0 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s96Stock : Lower s96Mask s96StockWords s96Goal 7 := by
  apply lowerRelabelMasked s96Rows s86Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s97Mask : Nat := 0x1ef7800
abbrev s97Goal : Nat := sGoal &&& s97Mask
abbrev s97StockWords : List Nat := projectDAGStock s97Mask sBase [2, 3, 6, 7, 8, 9, 4]
def s97Fact : (Nat × List Nat × Nat × Nat) := (s97Mask, s97StockWords, 5, s97Goal)
def s97Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bda959ca2f839ac52d28398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s97Stock : Lower s97Mask s97StockWords s97Goal 5 := by
  apply lowerRelabelMasked s97Rows s94Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s98Mask : Nat := 0x7fff
abbrev s98Goal : Nat := sGoal &&& s98Mask
abbrev s98StockWords : List Nat := projectDAGStock s98Mask sBase [0, 1, 5, 6, 7, 8, 9, 2]
def s98Witnesses := unpackWitnesses s98StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s98Stock : Lower s98Mask s98StockWords s98Goal 7 := by
  apply essentialLift (witnesses := s98Witnesses) (cut := s65Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s65StockWords) (by decide +kernel)
  · exact s65Stock
  · decide +kernel
def s99Mask : Nat := 0xf83ff
abbrev s99Goal : Nat := sGoal &&& s99Mask
abbrev s99StockWords : List Nat := projectDAGStock s99Mask sBase [0, 1, 5, 6, 7, 8, 9, 3]
def s99Fact : (Nat × List Nat × Nat × Nat) := (s99Mask, s99StockWords, 7, s99Goal)
def s99Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab47358b54e5183d28398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s99Stock : Lower s99Mask s99StockWords s99Goal 7 := by
  apply lowerRelabelMasked s99Rows s98Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s100Mask : Nat := 0xffc1f
abbrev s100Goal : Nat := sGoal &&& s100Mask
abbrev s100StockWords : List Nat := projectDAGStock s100Mask sBase [0, 2, 5, 6, 7, 8, 9, 3]
def s100Fact : (Nat × List Nat × Nat × Nat) := (s100Mask, s100StockWords, 5, s100Goal)
def s100Witnesses := unpackWitnesses s100StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s100Stock : Lower s100Mask s100StockWords s100Goal 5 := by
  apply essentialLift (witnesses := s100Witnesses) (cut := s73Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s73StockWords) (by decide +kernel)
  · exact s73Stock
  · decide +kernel
def s101Mask : Nat := 0xfffe0
abbrev s101Goal : Nat := sGoal &&& s101Mask
abbrev s101StockWords : List Nat := projectDAGStock s101Mask sBase [1, 2, 5, 6, 7, 8, 9, 3]
def s101Fact : (Nat × List Nat × Nat × Nat) := (s101Mask, s101StockWords, 4, s101Goal)
def s101Cuts : List (Nat × List Nat × Nat × Nat) := []
def s101Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 10, 6, 11, 8, 13, 9, 15, 16, 18, 5, 5, 7, 12, 14, 17, 19, 7, 7, 7, 7, 7, 7, 7], rfl⟩
def s101Sample : (Nat × Nat) := (0x2612088482609038242208, 5)
def s101Witnesses := unpackWitnesses s101StockWords []
def s101Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x1 0x51 2 1 7 1 1 1
def s101Data : (Nat → Nat × Nat) := fun i => decodeNode 1 8 0xa2 i
def s101Tags := dagTraceTags s101Mask 5 (dagTagBases s101StockWords 0xc1b2000007 0xed00b00002 5) 3 s101Data
def s101States := dagTrace s101Mask s101StockWords 3 s101Data
def s101MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s101Moves := dagMoves s101MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s101Autos : DagMovesOK s101Mask s101Goal 25 s101Moves := dagMovesOfCheck (by decide +kernel)
def s101Check := dagCheckNode s101Mask s101Goal s101Chart (dagKnownCloses s101Goal s101Cuts) 1 s101States s101Moves s101Links s101Sample s101Tags
def s101RootAt (token : Nat) : Bool :=
  let s := rootState s101StockWords 3 token
  !dagAllowedRoot s101Witnesses s.2.1 || dagLocal s101Mask s101Goal s101Chart (dagKnownCloses s101Goal s101Cuts) s ||
  dagRef 1 s101States s101Moves s101Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s101RootBlock0 : treeBlock 0 64 s101RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s101RootBlock64 : treeBlock 64 64 s101RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s101RootBlock128 : treeBlock 128 64 s101RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s101RootBlock192 : treeBlock 192 64 s101RootAt = true := by decide +kernel
theorem s101RootVerified : treeBlock 0 256 s101RootAt = true := (@treeBlock_merge 0 128 128 s101RootAt (@treeBlock_merge 0 64 64 s101RootAt s101RootBlock0 s101RootBlock64) (@treeBlock_merge 128 64 64 s101RootAt s101RootBlock128 s101RootBlock192))
theorem s101Roots : dagCheckRoots s101Mask s101Goal s101Chart (dagKnownCloses s101Goal s101Cuts) s101Witnesses (dagRef 1 s101States s101Moves s101Links 0) s101StockWords 3 = true := s101RootVerified
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s101Block0 : treeBlock 0 1 s101Check = true := by decide +kernel
theorem s101Blocks : treeBlock 0 1 s101Check = true := s101Block0
theorem s101Known : Known s101Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s101Stock : Lower s101Mask s101StockWords s101Goal 4 := by
  apply lowerDag _ _ _ _ s101Autos _ _ _ s101Known _ s101Roots s101Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s101StockWords; decide +kernel
  · decide +kernel
  · simp only [s101Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s102Mask : Nat := 0x139ce73
abbrev s102Goal : Nat := sGoal &&& s102Mask
abbrev s102StockWords : List Nat := projectDAGStock s102Mask sBase [0, 1, 2, 3, 5, 6, 9, 4]
def s102Fact : (Nat × List Nat × Nat × Nat) := (s102Mask, s102StockWords, 5, s102Goal)
def s102Witnesses := unpackWitnesses s102StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s102Stock : Lower s102Mask s102StockWords s102Goal 5 := by
  apply essentialLift (witnesses := s102Witnesses) (cut := s74Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s74StockWords) (by decide +kernel)
  · exact s74Stock
  · decide +kernel
def s103Mask : Nat := 0x1ce739c
abbrev s103Goal : Nat := sGoal &&& s103Mask
abbrev s103StockWords : List Nat := projectDAGStock s103Mask sBase [0, 1, 2, 3, 7, 8, 9, 4]
def s103Fact : (Nat × List Nat × Nat × Nat) := (s103Mask, s103StockWords, 8, s103Goal)
def s103Cuts : List (Nat × List Nat × Nat × Nat) := [s87Fact, s88Fact]
def s103Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[2, 8, 13, 18, 4, 9, 22, 2, 2, 2, 2, 2, 7, 12, 17, 3, 14, 19, 23, 24, 7, 7, 7, 7], rfl⟩
def s103Sample : (Nat × Nat) := (0x0, 0)
def s103Witnesses := unpackWitnesses s103StockWords []
def s103Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def s103Data : (Nat → Nat × Nat) := fun _ => (0,0)
def s103Tags := dagTraceTags s103Mask 0 (dagTagBases s103StockWords 0x0 0x0 0) 7 s103Data
def s103States := dagTrace s103Mask s103StockWords 7 s103Data
def s103MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s103Moves := dagMoves s103MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103Autos : DagMovesOK s103Mask s103Goal 25 s103Moves := dagMovesOfCheck (by decide +kernel)
def s103Check := dagCheckNode s103Mask s103Goal s103Chart (dagKnownCloses s103Goal s103Cuts) 0 s103States s103Moves s103Links s103Sample s103Tags
def s103RootAt (token : Nat) : Bool :=
  let s := rootState s103StockWords 7 token
  !dagAllowedRoot s103Witnesses s.2.1 || dagLocal s103Mask s103Goal s103Chart (dagKnownCloses s103Goal s103Cuts) s ||
  dagRef 0 s103States s103Moves s103Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103RootBlock0 : treeBlock 0 64 s103RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103RootBlock64 : treeBlock 64 64 s103RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103RootBlock128 : treeBlock 128 64 s103RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103RootBlock192 : treeBlock 192 64 s103RootAt = true := by decide +kernel
theorem s103RootVerified : treeBlock 0 256 s103RootAt = true := (@treeBlock_merge 0 128 128 s103RootAt (@treeBlock_merge 0 64 64 s103RootAt s103RootBlock0 s103RootBlock64) (@treeBlock_merge 128 64 64 s103RootAt s103RootBlock128 s103RootBlock192))
theorem s103Roots : dagCheckRoots s103Mask s103Goal s103Chart (dagKnownCloses s103Goal s103Cuts) s103Witnesses (dagRef 0 s103States s103Moves s103Links 0) s103StockWords 7 = true := s103RootVerified
theorem s103Blocks : treeBlock 0 0 s103Check = true := rfl
theorem s103Known : Known s103Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s88Stock) s87Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s103Stock : Lower s103Mask s103StockWords s103Goal 8 := by
  apply lowerDag _ _ _ _ s103Autos _ _ _ s103Known _ s103Roots s103Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s103StockWords; decide +kernel
  · decide +kernel
  · simp only [s103Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s104Mask : Nat := 0x1f003ff
abbrev s104Goal : Nat := sGoal &&& s104Mask
abbrev s104StockWords : List Nat := projectDAGStock s104Mask sBase [0, 1, 5, 6, 7, 8, 9, 4]
def s104Fact : (Nat × List Nat × Nat × Nat) := (s104Mask, s104StockWords, 7, s104Goal)
def s104Witnesses := unpackWitnesses s104StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s104Stock : Lower s104Mask s104StockWords s104Goal 7 := by
  apply essentialLift (witnesses := s104Witnesses) (cut := s95Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s95StockWords) (by decide +kernel)
  · exact s95Stock
  · decide +kernel
def s105Mask : Nat := 0x1f07c1f
abbrev s105Goal : Nat := sGoal &&& s105Mask
abbrev s105StockWords : List Nat := projectDAGStock s105Mask sBase [0, 2, 5, 6, 7, 8, 9, 4]
def s105Cuts : List (Nat × List Nat × Nat × Nat) := [s79Fact, s90Fact, s96Fact]
def s105Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[10, 11, 2, 13, 4, 20, 21, 22, 10, 10, 10, 10, 0, 1, 12, 3, 14, 23, 24, 0, 0, 0, 0, 0], rfl⟩
def s105Sample : (Nat × Nat) := (0x0, 0)
def s105Witnesses := unpackWitnesses s105StockWords []
def s105Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def s105Data : (Nat → Nat × Nat) := fun _ => (0,0)
def s105Tags := dagTraceTags s105Mask 0 (dagTagBases s105StockWords 0x0 0x0 0) 7 s105Data
def s105States := dagTrace s105Mask s105StockWords 7 s105Data
def s105MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s105Moves := dagMoves s105MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s105Autos : DagMovesOK s105Mask s105Goal 25 s105Moves := dagMovesOfCheck (by decide +kernel)
def s105Check := dagCheckNode s105Mask s105Goal s105Chart (dagKnownCloses s105Goal s105Cuts) 0 s105States s105Moves s105Links s105Sample s105Tags
def s105RootAt (token : Nat) : Bool :=
  let s := rootState s105StockWords 7 token
  !dagAllowedRoot s105Witnesses s.2.1 || dagLocal s105Mask s105Goal s105Chart (dagKnownCloses s105Goal s105Cuts) s ||
  dagRef 0 s105States s105Moves s105Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s105RootBlock0 : treeBlock 0 64 s105RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s105RootBlock64 : treeBlock 64 64 s105RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s105RootBlock128 : treeBlock 128 64 s105RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s105RootBlock192 : treeBlock 192 64 s105RootAt = true := by decide +kernel
theorem s105RootVerified : treeBlock 0 256 s105RootAt = true := (@treeBlock_merge 0 128 128 s105RootAt (@treeBlock_merge 0 64 64 s105RootAt s105RootBlock0 s105RootBlock64) (@treeBlock_merge 128 64 64 s105RootAt s105RootBlock128 s105RootBlock192))
theorem s105Roots : dagCheckRoots s105Mask s105Goal s105Chart (dagKnownCloses s105Goal s105Cuts) s105Witnesses (dagRef 0 s105States s105Moves s105Links 0) s105StockWords 7 = true := s105RootVerified
theorem s105Blocks : treeBlock 0 0 s105Check = true := rfl
theorem s105Known : Known s105Cuts := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s96Stock) s90Stock) s79Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s105Stock : Lower s105Mask s105StockWords s105Goal 8 := by
  apply lowerDag _ _ _ _ s105Autos _ _ _ s105Known _ s105Roots s105Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s105StockWords; decide +kernel
  · decide +kernel
  · simp only [s105Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def s106Mask : Nat := 0x1ff801f
abbrev s106Goal : Nat := sGoal &&& s106Mask
abbrev s106StockWords : List Nat := projectDAGStock s106Mask sBase [0, 3, 5, 6, 7, 8, 9, 4]
def s106Fact : (Nat × List Nat × Nat × Nat) := (s106Mask, s106StockWords, 8, s106Goal)
def s106Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab47358b54e5183d28398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s106Stock : Lower s106Mask s106StockWords s106Goal 8 := by
  apply lowerRelabelMasked s106Rows s105Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s107Mask : Nat := 0x1fffc00
abbrev s107Goal : Nat := sGoal &&& s107Mask
abbrev s107StockWords : List Nat := projectDAGStock s107Mask sBase [2, 3, 5, 6, 7, 8, 9, 4]
def s107Fact : (Nat × List Nat × Nat × Nat) := (s107Mask, s107StockWords, 6, s107Goal)
def s107Cuts : List (Nat × List Nat × Nat × Nat) := [s62Fact, s63Fact, s94Fact, s97Fact]
def s107Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[10, 15, 11, 16, 13, 18, 20, 21, 22, 10, 10, 10, 12, 17, 14, 19, 23, 24, 12, 12, 12, 12, 12, 12], rfl⟩
def s107Sample : (Nat × Nat) := (0x30160b85822160c0542e150b8482612098402210, 9)
def s107Witnesses := unpackWitnesses s107StockWords []
def s107Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x32200006040162a88000000a0cc401210040800f1690003801 0x10638931c419416040802058100c08100706638201c100c0ac903038a6294f1022c98f63c731d358a180a8a03c481d1c0904044101000f0 9 4 11 5 1 4
def s107Data : (Nat → Nat × Nat) := fun i => decodeNode 5 16 0xc521c401639264c1651063c163a162810541020b03c103a1038802416386648303040383022101011e00 i
def s107Tags := dagTraceTags s107Mask 9 (dagTagBases s107StockWords 0xf800019c0198001e00 0xdc4993041000008e00 9) 5 s107Data
def s107States := dagTrace s107Mask s107StockWords 5 s107Data
def s107MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s107Moves := dagMoves s107MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s107Autos : DagMovesOK s107Mask s107Goal 25 s107Moves := dagMovesOfCheck (by decide +kernel)
def s107Check := dagCheckNode s107Mask s107Goal s107Chart (dagKnownCloses s107Goal s107Cuts) 21 s107States s107Moves s107Links s107Sample s107Tags
def s107RootAt (token : Nat) : Bool :=
  let s := rootState s107StockWords 5 token
  !dagAllowedRoot s107Witnesses s.2.1 || dagLocal s107Mask s107Goal s107Chart (dagKnownCloses s107Goal s107Cuts) s ||
  dagRef 21 s107States s107Moves s107Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s107RootBlock0 : treeBlock 0 64 s107RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s107RootBlock64 : treeBlock 64 64 s107RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s107RootBlock128 : treeBlock 128 64 s107RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s107RootBlock192 : treeBlock 192 64 s107RootAt = true := by decide +kernel
theorem s107RootVerified : treeBlock 0 256 s107RootAt = true := (@treeBlock_merge 0 128 128 s107RootAt (@treeBlock_merge 0 64 64 s107RootAt s107RootBlock0 s107RootBlock64) (@treeBlock_merge 128 64 64 s107RootAt s107RootBlock128 s107RootBlock192))
theorem s107Roots : dagCheckRoots s107Mask s107Goal s107Chart (dagKnownCloses s107Goal s107Cuts) s107Witnesses (dagRef 21 s107States s107Moves s107Links 0) s107StockWords 5 = true := s107RootVerified
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s107Block0 : treeBlock 0 16 s107Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s107Block16 : treeBlock 16 5 s107Check = true := by decide +kernel
theorem s107Verified : treeBlock 0 21 s107Check = true := (@treeBlock_merge 0 16 5 s107Check s107Block0 s107Block16)
theorem s107Blocks : treeBlock 0 21 s107Check = true := s107Verified
theorem s107Known : Known s107Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s97Stock) s94Stock) s63Stock) s62Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s107Stock : Lower s107Mask s107StockWords s107Goal 6 := by
  apply lowerDag _ _ _ _ s107Autos _ _ _ s107Known _ s107Roots s107Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s107StockWords; decide +kernel
  · decide +kernel
  · simp only [s107Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s108Mask : Nat := 0xbdef7
abbrev s108Goal : Nat := sGoal &&& s108Mask
abbrev s108StockWords : List Nat := projectDAGStock s108Mask sBase [0, 1, 2, 5, 6, 7, 9, 3]
def s108Fact : (Nat × List Nat × Nat × Nat) := (s108Mask, s108StockWords, 7, s108Goal)
def s108Witnesses := unpackWitnesses s108StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s108Stock : Lower s108Mask s108StockWords s108Goal 7 := by
  apply essentialLift (witnesses := s108Witnesses) (cut := s69Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s69StockWords) (by decide +kernel)
  · exact s69Stock
  · decide +kernel
def s109Mask : Nat := 0xf7bde
abbrev s109Goal : Nat := sGoal &&& s109Mask
abbrev s109StockWords : List Nat := projectDAGStock s109Mask sBase [0, 1, 2, 6, 7, 8, 9, 3]
def s109Fact : (Nat × List Nat × Nat × Nat) := (s109Mask, s109StockWords, 7, s109Goal)
def s109Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49be328394c6ad253a0c400861 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s109Stock : Lower s109Mask s109StockWords s109Goal 7 := by
  apply lowerRelabelMasked s109Rows s108Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s110Mask : Nat := 0x1705ef7
abbrev s110Goal : Nat := sGoal &&& s110Mask
abbrev s110StockWords : List Nat := projectDAGStock s110Mask sBase [0, 1, 2, 5, 6, 7, 9, 4]
def s110Fact : (Nat × List Nat × Nat × Nat) := (s110Mask, s110StockWords, 8, s110Goal)
def s110Cuts : List (Nat × List Nat × Nat × Nat) := [s64Fact, s76Fact, s78Fact, s79Fact]
def s110Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 10, 6, 11, 2, 4, 9, 20, 21, 22, 5, 5, 0, 1, 7, 12, 14, 24, 0, 0, 0, 0, 0, 0], rfl⟩
def s110Sample : (Nat × Nat) := (0x0, 0)
def s110Witnesses := unpackWitnesses s110StockWords []
def s110Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def s110Data : (Nat → Nat × Nat) := fun _ => (0,0)
def s110Tags := dagTraceTags s110Mask 0 (dagTagBases s110StockWords 0x0 0x0 0) 7 s110Data
def s110States := dagTrace s110Mask s110StockWords 7 s110Data
def s110MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s110Moves := dagMoves s110MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s110Autos : DagMovesOK s110Mask s110Goal 25 s110Moves := dagMovesOfCheck (by decide +kernel)
def s110Check := dagCheckNode s110Mask s110Goal s110Chart (dagKnownCloses s110Goal s110Cuts) 0 s110States s110Moves s110Links s110Sample s110Tags
def s110RootAt (token : Nat) : Bool :=
  let s := rootState s110StockWords 7 token
  !dagAllowedRoot s110Witnesses s.2.1 || dagLocal s110Mask s110Goal s110Chart (dagKnownCloses s110Goal s110Cuts) s ||
  dagRef 0 s110States s110Moves s110Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s110RootBlock0 : treeBlock 0 64 s110RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s110RootBlock64 : treeBlock 64 64 s110RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s110RootBlock128 : treeBlock 128 64 s110RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s110RootBlock192 : treeBlock 192 64 s110RootAt = true := by decide +kernel
theorem s110RootVerified : treeBlock 0 256 s110RootAt = true := (@treeBlock_merge 0 128 128 s110RootAt (@treeBlock_merge 0 64 64 s110RootAt s110RootBlock0 s110RootBlock64) (@treeBlock_merge 128 64 64 s110RootAt s110RootBlock128 s110RootBlock192))
theorem s110Roots : dagCheckRoots s110Mask s110Goal s110Chart (dagKnownCloses s110Goal s110Cuts) s110Witnesses (dagRef 0 s110States s110Moves s110Links 0) s110StockWords 7 = true := s110RootVerified
theorem s110Blocks : treeBlock 0 0 s110Check = true := rfl
theorem s110Known : Known s110Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s79Stock) s78Stock) s76Stock) s64Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s110Stock : Lower s110Mask s110StockWords s110Goal 8 := by
  apply lowerDag _ _ _ _ s110Autos _ _ _ s110Known _ s110Roots s110Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s110StockWords; decide +kernel
  · decide +kernel
  · simp only [s110Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s111Mask : Nat := 0x17b82f7
abbrev s111Goal : Nat := sGoal &&& s111Mask
abbrev s111StockWords : List Nat := projectDAGStock s111Mask sBase [0, 1, 3, 5, 6, 7, 9, 4]
def s111Fact : (Nat × List Nat × Nat × Nat) := (s111Mask, s111StockWords, 8, s111Goal)
def s111Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab4939ac5cd5183d28398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s111Stock : Lower s111Mask s111StockWords s111Goal 8 := by
  apply lowerRelabelMasked s111Rows s110Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s112Mask : Nat := 0x17bdc17
abbrev s112Goal : Nat := sGoal &&& s112Mask
abbrev s112StockWords : List Nat := projectDAGStock s112Mask sBase [0, 2, 3, 5, 6, 7, 9, 4]
def s112Fact : (Nat × List Nat × Nat × Nat) := (s112Mask, s112StockWords, 7, s112Goal)
def s112Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x179352889e707b0ce5aac5c568219020 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s112Stock : Lower s112Mask s112StockWords s112Goal 7 := by
  apply lowerRelabelMasked s112Rows s108Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s113Mask : Nat := 0x17bdee0
abbrev s113Goal : Nat := sGoal &&& s113Mask
abbrev s113StockWords : List Nat := projectDAGStock s113Mask sBase [1, 2, 3, 5, 6, 7, 9, 4]
def s113Fact : (Nat × List Nat × Nat × Nat) := (s113Mask, s113StockWords, 5, s113Goal)
def s113Witnesses := unpackWitnesses s113StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s113Stock : Lower s113Mask s113StockWords s113Goal 5 := by
  apply essentialLift (witnesses := s113Witnesses) (cut := s81Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s81StockWords) (by decide +kernel)
  · exact s81Stock
  · decide +kernel
def s114Mask : Nat := 0x1b06f7b
abbrev s114Goal : Nat := sGoal &&& s114Mask
abbrev s114StockWords : List Nat := projectDAGStock s114Mask sBase [0, 1, 2, 5, 6, 8, 9, 4]
def s114Witnesses := unpackWitnesses s114StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s114Stock : Lower s114Mask s114StockWords s114Goal 7 := by
  apply essentialLift (witnesses := s114Witnesses) (cut := s84Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s84StockWords) (by decide +kernel)
  · exact s84Stock
  · decide +kernel
def s115Mask : Nat := 0x1bd837b
abbrev s115Goal : Nat := sGoal &&& s115Mask
abbrev s115StockWords : List Nat := projectDAGStock s115Mask sBase [0, 1, 3, 5, 6, 8, 9, 4]
def s115Fact : (Nat × List Nat × Nat × Nat) := (s115Mask, s115StockWords, 7, s115Goal)
def s115Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab48b9ac5ce4a83d28398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s115Stock : Lower s115Mask s115StockWords s115Goal 7 := by
  apply lowerRelabelMasked s115Rows s114Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s116Mask : Nat := 0x1bdec1b
abbrev s116Goal : Nat := sGoal &&& s116Mask
abbrev s116StockWords : List Nat := projectDAGStock s116Mask sBase [0, 2, 3, 5, 6, 8, 9, 4]
def s116Fact : (Nat × List Nat × Nat × Nat) := (s116Mask, s116StockWords, 6, s116Goal)
def s116Witnesses := unpackWitnesses s116StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s116Stock : Lower s116Mask s116StockWords s116Goal 6 := by
  apply essentialLift (witnesses := s116Witnesses) (cut := s85Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s85StockWords) (by decide +kernel)
  · exact s85Stock
  · decide +kernel
def s117Mask : Nat := 0x1d077bd
abbrev s117Goal : Nat := sGoal &&& s117Mask
abbrev s117StockWords : List Nat := projectDAGStock s117Mask sBase [0, 1, 2, 5, 7, 8, 9, 4]
def s117Fact : (Nat × List Nat × Nat × Nat) := (s117Mask, s117StockWords, 8, s117Goal)
def s117Cuts : List (Nat × List Nat × Nat × Nat) := [s90Fact, s91Fact]
def s117Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 10, 2, 8, 13, 4, 9, 20, 22, 5, 5, 5, 0, 7, 12, 3, 14, 23, 24, 0, 0, 0, 0, 0], rfl⟩
def s117Sample : (Nat × Nat) := (0x0, 0)
def s117Witnesses := unpackWitnesses s117StockWords []
def s117Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def s117Data : (Nat → Nat × Nat) := fun _ => (0,0)
def s117Tags := dagTraceTags s117Mask 0 (dagTagBases s117StockWords 0x0 0x0 0) 7 s117Data
def s117States := dagTrace s117Mask s117StockWords 7 s117Data
def s117MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s117Moves := dagMoves s117MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s117Autos : DagMovesOK s117Mask s117Goal 25 s117Moves := dagMovesOfCheck (by decide +kernel)
def s117Check := dagCheckNode s117Mask s117Goal s117Chart (dagKnownCloses s117Goal s117Cuts) 0 s117States s117Moves s117Links s117Sample s117Tags
def s117RootAt (token : Nat) : Bool :=
  let s := rootState s117StockWords 7 token
  !dagAllowedRoot s117Witnesses s.2.1 || dagLocal s117Mask s117Goal s117Chart (dagKnownCloses s117Goal s117Cuts) s ||
  dagRef 0 s117States s117Moves s117Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s117RootBlock0 : treeBlock 0 64 s117RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s117RootBlock64 : treeBlock 64 64 s117RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s117RootBlock128 : treeBlock 128 64 s117RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s117RootBlock192 : treeBlock 192 64 s117RootAt = true := by decide +kernel
theorem s117RootVerified : treeBlock 0 256 s117RootAt = true := (@treeBlock_merge 0 128 128 s117RootAt (@treeBlock_merge 0 64 64 s117RootAt s117RootBlock0 s117RootBlock64) (@treeBlock_merge 128 64 64 s117RootAt s117RootBlock128 s117RootBlock192))
theorem s117Roots : dagCheckRoots s117Mask s117Goal s117Chart (dagKnownCloses s117Goal s117Cuts) s117Witnesses (dagRef 0 s117States s117Moves s117Links 0) s117StockWords 7 = true := s117RootVerified
theorem s117Blocks : treeBlock 0 0 s117Check = true := rfl
theorem s117Known : Known s117Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s91Stock) s90Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s117Stock : Lower s117Mask s117StockWords s117Goal 8 := by
  apply lowerDag _ _ _ _ s117Autos _ _ _ s117Known _ s117Roots s117Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s117StockWords; decide +kernel
  · decide +kernel
  · simp only [s117Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s118Mask : Nat := 0x1de83bd
abbrev s118Goal : Nat := sGoal &&& s118Mask
abbrev s118StockWords : List Nat := projectDAGStock s118Mask sBase [0, 1, 3, 5, 7, 8, 9, 4]
def s118Fact : (Nat × List Nat × Nat × Nat) := (s118Mask, s118StockWords, 8, s118Goal)
def s118Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab4839ac5ce5153d28398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s118Stock : Lower s118Mask s118StockWords s118Goal 8 := by
  apply lowerRelabelMasked s118Rows s117Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s119Mask : Nat := 0x1def41d
abbrev s119Goal : Nat := sGoal &&& s119Mask
abbrev s119StockWords : List Nat := projectDAGStock s119Mask sBase [0, 2, 3, 5, 7, 8, 9, 4]
def s119Fact : (Nat × List Nat × Nat × Nat) := (s119Mask, s119StockWords, 8, s119Goal)
def s119Cuts : List (Nat × List Nat × Nat × Nat) := [s88Fact, s90Fact, s92Fact, s77Fact, s83Fact, s31Fact, s72Fact, s94Fact, s14Fact, s17Fact, s22Fact, s35Fact]
def s119Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[10, 15, 2, 13, 18, 4, 20, 22, 10, 10, 10, 10, 0, 12, 17, 3, 14, 19, 23, 24, 0, 0, 0, 0], rfl⟩
def s119Sample : (Nat × Nat) := (0x30160b85822160c0502e14000502e120984806120983c220f0c0102604018100004060080002, 17)
def s119Witnesses := unpackWitnesses s119StockWords []
def s119Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x21a0072b6594c15ca8d3200450010200001c89a00000e81c01 0x54cd9332a3c0a4c01d0c0213635440d4e01d28044200824041132a20070701c18040f94038ca0501c1c0a0903418070901e1d8d0601c324d4b62028ca88034140a8362908079493548ca90035340ac401d0402000f1 9 3 12 5 1 3
def s119Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0xcdab26a1635999504caa206a19407194380ac326a562029951407920685634300e180a8a03a1629100f0802021e20 i
def s119Tags := dagTraceTags s119Mask 17 (dagTagBases s119StockWords 0xfc00000f00e01c0031c6001f000000003f 0xda1048ac12a104042040290b400004090d 17) 7 s119Data
def s119States := dagTrace s119Mask s119StockWords 7 s119Data
def s119MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s119Moves := dagMoves s119MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119Autos : DagMovesOK s119Mask s119Goal 25 s119Moves := dagMovesOfCheck (by decide +kernel)
def s119Check := dagCheckNode s119Mask s119Goal s119Chart (dagKnownCloses s119Goal s119Cuts) 22 s119States s119Moves s119Links s119Sample s119Tags
def s119RootAt (token : Nat) : Bool :=
  let s := rootState s119StockWords 7 token
  !dagAllowedRoot s119Witnesses s.2.1 || dagLocal s119Mask s119Goal s119Chart (dagKnownCloses s119Goal s119Cuts) s ||
  dagRef 22 s119States s119Moves s119Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootBlock0 : treeBlock 0 64 s119RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootBlock64 : treeBlock 64 64 s119RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootBlock128 : treeBlock 128 64 s119RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119RootBlock192 : treeBlock 192 64 s119RootAt = true := by decide +kernel
theorem s119RootVerified : treeBlock 0 256 s119RootAt = true := (@treeBlock_merge 0 128 128 s119RootAt (@treeBlock_merge 0 64 64 s119RootAt s119RootBlock0 s119RootBlock64) (@treeBlock_merge 128 64 64 s119RootAt s119RootBlock128 s119RootBlock192))
theorem s119Roots : dagCheckRoots s119Mask s119Goal s119Chart (dagKnownCloses s119Goal s119Cuts) s119Witnesses (dagRef 22 s119States s119Moves s119Links 0) s119StockWords 7 = true := s119RootVerified
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119Block0 : treeBlock 0 16 s119Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119Block16 : treeBlock 16 6 s119Check = true := by decide +kernel
theorem s119Verified : treeBlock 0 22 s119Check = true := (@treeBlock_merge 0 16 6 s119Check s119Block0 s119Block16)
theorem s119Blocks : treeBlock 0 22 s119Check = true := s119Verified
theorem s119Known : Known s119Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s35Stock) s22Stock) s17Stock) s14Stock) s94Stock) s72Stock) s31Stock) s83Stock) s77Stock) s92Stock) s90Stock) s88Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s119Stock : Lower s119Mask s119StockWords s119Goal 8 := by
  apply lowerDag _ _ _ _ s119Autos _ _ _ s119Known _ s119Roots s119Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s119StockWords; decide +kernel
  · decide +kernel
  · simp only [s119Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s120Mask : Nat := 0x1def7a0
abbrev s120Goal : Nat := sGoal &&& s120Mask
abbrev s120StockWords : List Nat := projectDAGStock s120Mask sBase [1, 2, 3, 5, 7, 8, 9, 4]
def s120Witnesses := unpackWitnesses s120StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s120Stock : Lower s120Mask s120StockWords s120Goal 7 := by
  apply essentialLift (witnesses := s120Witnesses) (cut := s93Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s93StockWords) (by decide +kernel)
  · exact s93Stock
  · decide +kernel
def s121Mask : Nat := 0x1e07bde
abbrev s121Goal : Nat := sGoal &&& s121Mask
abbrev s121StockWords : List Nat := projectDAGStock s121Mask sBase [0, 1, 2, 6, 7, 8, 9, 4]
def s121Fact : (Nat × List Nat × Nat × Nat) := (s121Mask, s121StockWords, 8, s121Goal)
def s121Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bda959ca307b9ac52d28394c418801 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s121Stock : Lower s121Mask s121StockWords s121Goal 8 := by
  apply lowerRelabelMasked s121Rows s117Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s122Mask : Nat := 0x1ef781e
abbrev s122Goal : Nat := sGoal &&& s122Mask
abbrev s122StockWords : List Nat := projectDAGStock s122Mask sBase [0, 2, 3, 6, 7, 8, 9, 4]
def s122Fact : (Nat × List Nat × Nat × Nat) := (s122Mask, s122StockWords, 8, s122Goal)
def s122Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bda959ca2f839ac52d28398a418801 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s122Stock : Lower s122Mask s122StockWords s122Goal 8 := by
  apply lowerRelabelMasked s122Rows s119Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s123Mask : Nat := 0x1ef7bc0
abbrev s123Goal : Nat := sGoal &&& s123Mask
abbrev s123StockWords : List Nat := projectDAGStock s123Mask sBase [1, 2, 3, 6, 7, 8, 9, 4]
def s123Fact : (Nat × List Nat × Nat × Nat) := (s123Mask, s123StockWords, 7, s123Goal)
def s123Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bda959ca2f839ac52d28394c418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s123Stock : Lower s123Mask s123StockWords s123Goal 7 := by
  apply lowerRelabelMasked s123Rows s120Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s124Mask : Nat := 0xfffff
abbrev s124Goal : Nat := sGoal &&& s124Mask
abbrev s124StockWords : List Nat := projectDAGStock s124Mask sBase [0, 1, 2, 5, 6, 7, 8, 9, 3]
def s124Fact : (Nat × List Nat × Nat × Nat) := (s124Mask, s124StockWords, 7, s124Goal)
def s124Witnesses := unpackWitnesses s124StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s124Stock : Lower s124Mask s124StockWords s124Goal 7 := by
  apply essentialLift (witnesses := s124Witnesses) (cut := s109Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s109StockWords) (by decide +kernel)
  · exact s109Stock
  · decide +kernel
def s125Mask : Nat := 0x17bdef7
abbrev s125Goal : Nat := sGoal &&& s125Mask
abbrev s125StockWords : List Nat := projectDAGStock s125Mask sBase [0, 1, 2, 3, 5, 6, 7, 9, 4]
def s125Fact : (Nat × List Nat × Nat × Nat) := (s125Mask, s125StockWords, 8, s125Goal)
def s125Witnesses := unpackWitnesses s125StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s125Stock : Lower s125Mask s125StockWords s125Goal 8 := by
  apply essentialLift (witnesses := s125Witnesses) (cut := s111Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s111StockWords) (by decide +kernel)
  · exact s111Stock
  · decide +kernel
def s126Mask : Nat := 0x1bdef7b
abbrev s126Goal : Nat := sGoal &&& s126Mask
abbrev s126StockWords : List Nat := projectDAGStock s126Mask sBase [0, 1, 2, 3, 5, 6, 8, 9, 4]
def s126Fact : (Nat × List Nat × Nat × Nat) := (s126Mask, s126StockWords, 7, s126Goal)
def s126Witnesses := unpackWitnesses s126StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s126Stock : Lower s126Mask s126StockWords s126Goal 7 := by
  apply essentialLift (witnesses := s126Witnesses) (cut := s115Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s115StockWords) (by decide +kernel)
  · exact s115Stock
  · decide +kernel
def s127Mask : Nat := 0x1def7bd
abbrev s127Goal : Nat := sGoal &&& s127Mask
abbrev s127StockWords : List Nat := projectDAGStock s127Mask sBase [0, 1, 2, 3, 5, 7, 8, 9, 4]
def s127Fact : (Nat × List Nat × Nat × Nat) := (s127Mask, s127StockWords, 9, s127Goal)
def s127Cuts : List (Nat × List Nat × Nat × Nat) := [s118Fact, s119Fact]
def s127Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 10, 15, 2, 8, 13, 18, 4, 9, 20, 22, 5, 0, 7, 12, 17, 3, 14, 19, 23, 24, 0, 0, 0], rfl⟩
def s127Sample : (Nat × Nat) := (0x0, 0)
def s127Witnesses := unpackWitnesses s127StockWords []
def s127Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def s127Data : (Nat → Nat × Nat) := fun _ => (0,0)
def s127Tags := dagTraceTags s127Mask 0 (dagTagBases s127StockWords 0x0 0x0 0) 8 s127Data
def s127States := dagTrace s127Mask s127StockWords 8 s127Data
def s127MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s127Moves := dagMoves s127MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s127Autos : DagMovesOK s127Mask s127Goal 25 s127Moves := dagMovesOfCheck (by decide +kernel)
def s127Check := dagCheckNode s127Mask s127Goal s127Chart (dagKnownCloses s127Goal s127Cuts) 0 s127States s127Moves s127Links s127Sample s127Tags
def s127RootAt (token : Nat) : Bool :=
  let s := rootState s127StockWords 8 token
  !dagAllowedRoot s127Witnesses s.2.1 || dagLocal s127Mask s127Goal s127Chart (dagKnownCloses s127Goal s127Cuts) s ||
  dagRef 0 s127States s127Moves s127Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s127RootBlock0 : treeBlock 0 64 s127RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s127RootBlock64 : treeBlock 64 64 s127RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s127RootBlock128 : treeBlock 128 64 s127RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s127RootBlock192 : treeBlock 192 64 s127RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s127RootBlock256 : treeBlock 256 64 s127RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s127RootBlock320 : treeBlock 320 64 s127RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s127RootBlock384 : treeBlock 384 64 s127RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s127RootBlock448 : treeBlock 448 64 s127RootAt = true := by decide +kernel
theorem s127RootVerified : treeBlock 0 512 s127RootAt = true := (@treeBlock_merge 0 256 256 s127RootAt (@treeBlock_merge 0 128 128 s127RootAt (@treeBlock_merge 0 64 64 s127RootAt s127RootBlock0 s127RootBlock64) (@treeBlock_merge 128 64 64 s127RootAt s127RootBlock128 s127RootBlock192)) (@treeBlock_merge 256 128 128 s127RootAt (@treeBlock_merge 256 64 64 s127RootAt s127RootBlock256 s127RootBlock320) (@treeBlock_merge 384 64 64 s127RootAt s127RootBlock384 s127RootBlock448)))
theorem s127Roots : dagCheckRoots s127Mask s127Goal s127Chart (dagKnownCloses s127Goal s127Cuts) s127Witnesses (dagRef 0 s127States s127Moves s127Links 0) s127StockWords 8 = true := s127RootVerified
theorem s127Blocks : treeBlock 0 0 s127Check = true := rfl
theorem s127Known : Known s127Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s119Stock) s118Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s127Stock : Lower s127Mask s127StockWords s127Goal 9 := by
  apply lowerDag _ _ _ _ s127Autos _ _ _ s127Known _ s127Roots s127Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s127StockWords; decide +kernel
  · decide +kernel
  · simp only [s127Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s128Mask : Nat := 0x1ef7bde
abbrev s128Goal : Nat := sGoal &&& s128Mask
abbrev s128StockWords : List Nat := projectDAGStock s128Mask sBase [0, 1, 2, 3, 6, 7, 8, 9, 4]
def s128Fact : (Nat × List Nat × Nat × Nat) := (s128Mask, s128StockWords, 9, s128Goal)
def s128Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bda959ca2f839ac52d28394c418801 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s128Stock : Lower s128Mask s128StockWords s128Goal 9 := by
  apply lowerRelabelMasked s128Rows s127Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s129Mask : Nat := 0x1f07fff
abbrev s129Goal : Nat := sGoal &&& s129Mask
abbrev s129StockWords : List Nat := projectDAGStock s129Mask sBase [0, 1, 2, 5, 6, 7, 8, 9, 4]
def s129Fact : (Nat × List Nat × Nat × Nat) := (s129Mask, s129StockWords, 9, s129Goal)
def s129Cuts : List (Nat × List Nat × Nat × Nat) := [s110Fact, s117Fact, s121Fact]
def s129Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 10, 6, 11, 2, 8, 13, 4, 9, 20, 21, 22, 0, 1, 7, 12, 3, 14, 23, 24, 0, 0, 0, 0], rfl⟩
def s129Sample : (Nat × Nat) := (0x0, 0)
def s129Witnesses := unpackWitnesses s129StockWords []
def s129Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x0 0x0 2 1 1 1 1 1
def s129Data : (Nat → Nat × Nat) := fun _ => (0,0)
def s129Tags := dagTraceTags s129Mask 0 (dagTagBases s129StockWords 0x0 0x0 0) 8 s129Data
def s129States := dagTrace s129Mask s129StockWords 8 s129Data
def s129MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s129Moves := dagMoves s129MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s129Autos : DagMovesOK s129Mask s129Goal 25 s129Moves := dagMovesOfCheck (by decide +kernel)
def s129Check := dagCheckNode s129Mask s129Goal s129Chart (dagKnownCloses s129Goal s129Cuts) 0 s129States s129Moves s129Links s129Sample s129Tags
def s129RootAt (token : Nat) : Bool :=
  let s := rootState s129StockWords 8 token
  !dagAllowedRoot s129Witnesses s.2.1 || dagLocal s129Mask s129Goal s129Chart (dagKnownCloses s129Goal s129Cuts) s ||
  dagRef 0 s129States s129Moves s129Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s129RootBlock0 : treeBlock 0 64 s129RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s129RootBlock64 : treeBlock 64 64 s129RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s129RootBlock128 : treeBlock 128 64 s129RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s129RootBlock192 : treeBlock 192 64 s129RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s129RootBlock256 : treeBlock 256 64 s129RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s129RootBlock320 : treeBlock 320 64 s129RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s129RootBlock384 : treeBlock 384 64 s129RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s129RootBlock448 : treeBlock 448 64 s129RootAt = true := by decide +kernel
theorem s129RootVerified : treeBlock 0 512 s129RootAt = true := (@treeBlock_merge 0 256 256 s129RootAt (@treeBlock_merge 0 128 128 s129RootAt (@treeBlock_merge 0 64 64 s129RootAt s129RootBlock0 s129RootBlock64) (@treeBlock_merge 128 64 64 s129RootAt s129RootBlock128 s129RootBlock192)) (@treeBlock_merge 256 128 128 s129RootAt (@treeBlock_merge 256 64 64 s129RootAt s129RootBlock256 s129RootBlock320) (@treeBlock_merge 384 64 64 s129RootAt s129RootBlock384 s129RootBlock448)))
theorem s129Roots : dagCheckRoots s129Mask s129Goal s129Chart (dagKnownCloses s129Goal s129Cuts) s129Witnesses (dagRef 0 s129States s129Moves s129Links 0) s129StockWords 8 = true := s129RootVerified
theorem s129Blocks : treeBlock 0 0 s129Check = true := rfl
theorem s129Known : Known s129Cuts := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s121Stock) s117Stock) s110Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s129Stock : Lower s129Mask s129StockWords s129Goal 9 := by
  apply lowerDag _ _ _ _ s129Autos _ _ _ s129Known _ s129Roots s129Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s129StockWords; decide +kernel
  · decide +kernel
  · simp only [s129Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def s130Mask : Nat := 0x1ff83ff
abbrev s130Goal : Nat := sGoal &&& s130Mask
abbrev s130StockWords : List Nat := projectDAGStock s130Mask sBase [0, 1, 3, 5, 6, 7, 8, 9, 4]
def s130Fact : (Nat × List Nat × Nat × Nat) := (s130Mask, s130StockWords, 9, s130Goal)
def s130Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab47358b54e5183d28398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s130Stock : Lower s130Mask s130StockWords s130Goal 9 := by
  apply lowerRelabelMasked s130Rows s129Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s131Mask : Nat := 0x1fffc1f
abbrev s131Goal : Nat := sGoal &&& s131Mask
abbrev s131StockWords : List Nat := projectDAGStock s131Mask sBase [0, 2, 3, 5, 6, 7, 8, 9, 4]
def s131Fact : (Nat × List Nat × Nat × Nat) := (s131Mask, s131StockWords, 8, s131Goal)
def s131Witnesses := unpackWitnesses s131StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s131Stock : Lower s131Mask s131StockWords s131Goal 8 := by
  apply essentialLift (witnesses := s131Witnesses) (cut := s122Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s122StockWords) (by decide +kernel)
  · exact s122Stock
  · decide +kernel
def s132Mask : Nat := 0x1ffffe0
abbrev s132Goal : Nat := sGoal &&& s132Mask
abbrev s132StockWords : List Nat := projectDAGStock s132Mask sBase [1, 2, 3, 5, 6, 7, 8, 9, 4]
def s132Fact : (Nat × List Nat × Nat × Nat) := (s132Mask, s132StockWords, 7, s132Goal)
def s132Witnesses := unpackWitnesses s132StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s132Stock : Lower s132Mask s132StockWords s132Goal 7 := by
  apply essentialLift (witnesses := s132Witnesses) (cut := s123Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s123StockWords) (by decide +kernel)
  · exact s123Stock
  · decide +kernel
def s133Mask : Nat := 0x1ffffff
abbrev s133Goal : Nat := sGoal &&& s133Mask
abbrev s133StockWords : List Nat := projectDAGStock s133Mask sBase [0, 1, 2, 3, 5, 6, 7, 8, 9, 4]
def s133Cuts : List (Nat × List Nat × Nat × Nat) := [s127Fact, s128Fact, s129Fact, s130Fact, s103Fact, s106Fact, s125Fact, s131Fact, s69Fact, s88Fact, s99Fact, s104Fact, s108Fact, s112Fact, s124Fact, s126Fact, s132Fact, s68Fact, s89Fact, s107Fact, s116Fact, s25Fact, s28Fact, s30Fact, s33Fact, s48Fact, s58Fact, s59Fact, s60Fact, s61Fact, s66Fact, s70Fact, s100Fact, s102Fact, s113Fact, s36Fact, s43Fact, s75Fact, s101Fact]
def s133Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[5, 10, 15, 6, 11, 16, 2, 8, 13, 18, 4, 9, 0, 1, 7, 12, 17, 3, 14, 19, 23, 24, 0, 0], rfl⟩
def s133Sample : (Nat × Nat) := (0x30160b85822160385830150b8542215008542e120984806120984022100b8242609088240e090182422080382006080381400050c01026040181000040b8082602060080e02018080002, 33)
def s133Witnesses := unpackWitnesses s133StockWords []
def s133Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xca42ca02c984c9420000c9020000c8c2c7a9c762c741c721c6c3c58ac523c485c1d6c163c122c0280000bfe2bfc10000bf63be87be61be03bc6dbbe40000bb640000bb22ba280000b966b903b8e1b8a2b824b728b6c3b5c8b44c0000b4020000b3c2b2a9b2620000b241b1e30000b1c1b0e70000b0a2afe6af640000af03ad4eace3abe8ab07aae1aa64a9680000a8c5a7a9a705a627a601a5c20000a52500000000a501a4460000a402a1f1a1c10000a1440000a1029fe900009f649f419ea59d89000000009ce500009cc100009c4400009b0a00009a659a03996597cd000096c8964495a595819504000094e194459348924891e391c191069084904290218fe28f268ec38e068da38d818d618ca68c058ba38b628ac58a638a4189e389c189828923890188c28882886187498721000086e2866484cd8425838582e58283822381c3804c80217fa47f627f417ec47ea17e437de37dc17d257c667be47b837b617b227a667a0379a3790578a3782477e2778377427721770176e175e875c175a17562750374e174c1746374417402726d71e4000071a20000716270a66e726e226e016dc26d826d616b516b0200006aa369e669c1698268c600006844682100006801670866656568652264e264a264810000634a63210000622861e26164612200006066604160215fe25fc15f635f035ee15ea25e815d4a5ce35cc15ca15c245c015b275b0100005a845a425a2100005a015965592258c358a15881580457845761570356c2000056a1000056815661000056410000558600000000554253cc5382532352e252c152a1000052815261510b000050c200005082506150224fc34fa14f8100004ee54ec14e82000000004e424e2100004dc34bef49d148e7488348044765472246e2462645a44543000044e3442643c343a143624322424741e3000041c141a100004143000040e33fe83fa23f623f413f213ea43e053da33d813d423d213d013c273ba43b813b2300003ae23aa200003a813a04000039e139833961394100000000390238a30000388137a7374300003702000036c20000000036820000366135c535633522350134c23482000034610000000033e4000033c1000033a13381000000003361000032e431c9302d2fe22f642f412ee32d4d2d212c852c422c022be100002bc12b822ac62a8229e529832942000028e328c127c827632722000026c326a1260525c225442521250124e1000023aa000023242301000022a32281226121c521a12181212320091fe11f831f611f221ee21ea21e81000000001e041dc2000000001d821d6100001d2200001d01000000001ce1000000001c261b091aa31a4319e319c119a1198118a71881186100001803000017c217a100001743170216c216a10000168116040000000015c215a115621541150214e10000000000000000144500000000142100000000000013e2000013c112a9110d0f8c0f610f220dcb0d8200000d610ce4000000000c830c6100000c410bc40b630ae40aa20a8100000a61000009c509820942092108e20000086408410802000000000727000006e2000006c10682000000000642000000000621052804e204c10482046100000441040203a3024b00310001 0x47ec807f8ca11f3201fe32847b2989258d0fe99a24831c3f8668914c70fe31a245334434c6c90cca50cca12466353f6668910c792118e1aa0412f206a2b80441b0041fa3283b46387e4c70fc98e23f6283f06508f8c711ee1c23792c44cc548918a0fb98e23b0353500525d807456808835008446c507d8c7056008222934476c807d4ca0ba8140ab01048fe8a907d111c61ca36c3844b26c8864d120321a3c64243ec6e8618d90f31aa07629400c407d0ca0ec98f23a04335606e69c0d4ba01490a01f1540220d00210bb202333343e66508c8ca0f918e23764246a66c8c4cd0f899422f0352e60522a404419804235f4c426680858cd11919b17201d0640108cf10518e2021533639c0826980d4b880e8310083e06508bfd31093201ef328471e9a8dbd310a32121164046866c8c0cd0f71941cd04d34a0828b80d4b80148a801106001072c1051481496f01d05e0107240d51581596e01d05c0108a4cd0f699422c3364546687b0ca0e4020a280372da05229c04416804226642420c5483d8a0d08148a601105801088c0a45280882b00814802088d8d05180822463644406e288044150042259414432808398a906b141c7041340056284044148042066283d6650758c7102b141ea3283aa6384240d4b301490201d1400220a00210fe26a1ec4c408c507a4ca0e898e1c604d2100826700d4b28148ff01d13e02209c0210e1941e831c3ce650868c710cfa221792c420c5483d8a0f318e19f0292c803a278044130042163283ca63885a5010be262153283c863878cc71099951e231c38a0828480a4b180e89d01104a0102700441200421064141ec80710104cf00e89b01104601070c0d50600f89a0110440108318a0f098e16001c4378728625050a496a1192c41cc548358a0f018e1c204141606e6740accb81495f01d13202208402101b141df3282ba0508098a0ef1941c104141206e5700a47d00e8980110400108198d902b1a1d832832c06a4180a44b80881f0083a863874cc708080e89601103c01081a50502ca01d231c3800826540a48000e89501103a0106fc0d5018158fc01d12802207002103e20a04636404c6875cca0df02099403720805224c0440d8041dd31c3260525640744900881a008401282770c70de82099202b2ae03a2440440c8041f93343f0c807f8ca0f3b1b1fc32931c06a2400a40c0041f931c3f12587c9880fb01498c01d11c02205c020fb19a08d01c3fb8727ef0e0f9c969f192c3f466e7dccd8f59959e632a3d4652760c74ee98a1f503731e05662c0a44600e8f901302c010794cd0f919b1f002911603a054020f86201e33343e78827c7100f219b1e23343760826280d4f781488a01d0280106e40d4f681588901d026010750c70e998e0f802911003a3d4044090041eb9413d5280748c70dc0208f703530e05221c0747a0088110083cf870795880c480e886011020010796500db81a9e301d10a02203c020f44969e66353c8c42789880db01a9e102b31003e6100744200880e00836a06a77c0ac4180e8f201101a01060c0744100880c0083bac6a6d00d4c100f8810110160107d24d4f74969ec92c3d2656780ca8ef1949d731d3b86286cc0d4c081588001d1e2026028020ec3141da3423ac66c754cd0c001a94c0291d4022024020ea1951d33282fe052020020ec49a9d232a36406a5f80ac038041d431c3a66383a40a4a500e80600800a0107518d4e9b1a1b10352fa03a010020eb4a09d59403a46386c01047401a97c02929203a00c020ece209d76283a266c6bc104bd81b9470291ca022008020de1941460280fe020514070e7e241c564039c6686ecca0a201407e0103946806e8ca0a181407d010395278508070a080e1ca9312800387330f4e599b1c93343726504fc0a03e0081c462a386c501ec040e03141b83283606384f40a07000e07a01036e6384f00703c8080780100ee0207164b0e23151c362836c6384e80703b0081bf62836a6504e40a06e00e0750103626383840703a0080dd01c0e60207018d8dfb1a1b23281c40501c8040da18e13601c0e20201c0070de49e1b73340de0381b8070dd49886d01c3626381b00706d80806b01036ec401a80403480e0da0100d00206ee4b4dcc961b832b36c6546d4ca4d918e9b43140ce038364048d89951b131c2580386c98a0d819b12a0281a20207370e4e461c1c793638cc6e7098d8e0b1a9be62937ac406ccca0d798f1290281a003c198040d24a019b6343226504a00a0328081a9f4c334c80640ca09381406401034326867d8d0c79941260280c6020638cd09281a06201031a6504900a03080818c31c242038180040d57a21a9c3834726c6a190884b1a996629326c4062cca0c018f12002819e03c17c0408f80e1a63343146504780a02f0081996280ba020170040d26261a394c330c5016c0402d0081a194c33cc50164040c498e11b01c0b002015c040cfca619e6283106384680702b00819562830e6505f0c708c8140cb01c0aa0206658a0c318e11801c0a8020614c708b80e0530100a40206659002880819b9413352586618a8c218e11501c0a00205fcca06701404f0102fa63833007027008196c4c32ac685f8ca06681404d0103066384500702600819394c30463844c07025808186328094038637100c299a04901c3126501200702381404601c08802063b0e0c6c9618c3361f06525fcc74c198a04301c194024108070208081896400800205f4c701f80e0c901007c0200f4040c331a9856200780200ec040c1b2003a0103238826430e0c7ca098b9403152583dccd4c41951873293086505f8c74c118a03901c1900245fd8a07499a10f02818e0205fe500be99417d31c21c038603130bf3140e83402f86684340a0630081adf4d359e886af134d3e261a5c383452846824d88432099d636338c6a65d8d0ca3149926203026505ecc78860140c501e070020240cd0928201230282f06504880d04718e12102811a0385e7d10b9e1c17793e2d926a5aa4b0bb3211646362ccc6a4198a4acb1015632a118650530c78ba821126036240068310078b919a08b3282e58805141008f81a173f4c2c6c805c4cd04519414404c23c080508100b4b101400342d12585bccd8b719a15532a1126504fc100b66261626342a86504f81308e8141693282d52825a24b0b0b1515e6292b0c4052cc788e0150c301e202c50220ca0a518e0c203417e03859b130803140873282926384f41306082011903417c038218c708d81408531c27808054cc709d82011601c2c928258e4b0b13149616202a463c210c709d0201600362340544540a05e80e15e92c2b6c543f18a0a89950833282720805740d85d80e15031c27008056d900a799414831c26e098208c708a0141599412b0c40538c784098e1360402260544480d09a8201533282680804cc0d0a9994132040222050540c70988200ba010260068540cd09782012e0402ad8825570e0aa31b1523362a266a53cc74a718a12d04022006c2e4048a519a10f03416c0202d40405a01414a9402580802cc0d08701412b04029988252e4b0a499b14832a2540804340d85880807001c28d2784f0cd0a281406f01c2820681b8070a0b181416252872625080a8a001413501e0da0384ecca09a00e0e131c0d80384b004035808133010278c404ecc749900906a01027063c374c709880f06901c2600204e0cd09780e12b01025c0241a00409980e13301c2600204c00a09ac9613432a2640544c40a49780892e0082580544ac078a249693f92c27cc564f4cac9d19513932926e63e388c749b18a12d01e0ce0384a80488c19404a01c24988045ccd02480e11b32809003811c0a02300e12301c0880204970e09249612263223ac40484cd8611948ce31d2286284480782180e10f01223e0501080708eb2011631c08202046d900200080cc31c07e0384380401f00803d010230c6a45d8808b18a1110120780200ec0408a32003a0102252804440a05a01410f9401660684380a094620927c3824d2824825008f49611c62018266a468ca88c99491532819a63a44cc508800f03901c21a0245d3104b861c96dc382d726e59e4b0b2b1b95f6362b8c6a5698ac8231495762029a654200ca0a398f12904021806c2c007884ca0106934204c803e4cd07518e0cf0401880683e0ca07498e0c20282138983dcca07418e0c10281fcc803c0cd0779940e731c1c80984058d06701a0fd3341c608041b1048031b0fc63420a6543881006681b0fb6341ec650398c70600141016281ea6502fc0a080ca00e104019805040b130803140f43281c009832c0d05f0140ee3281da63837c1006f01a0fd31e1ba0683ccc705e00e0fe6291f8c503ed880791940ec31e1b80802ec0a07c31a0f53341940683e2500799940f59401b60803240a07718e8f33141b40683e71047bb1b0f06291ecc403d0cd87919a0d904019006c3b8cd06c0200ed3341ae0803580d06a81a0ee6281da6503501005c0140f09341dec683b0d00698260b70341d266831c0d05b0140b401c1d32802cc070690200b201c1d58823a0cd8739948e63141a20803180d8588140df3341b005035c070690080de0281c2654374ca07180f0e131c1b60383580706a8080de0121be63a374c706d00e0d40121ac022360c746d8150da0281ac0503540a06b18e0d501c1b0c5035cca06a01a0d201d1c8c523898a07019b0dc3341b205034c078688080ce62819405031c040674a00cc328198638324070654a00c902818f28033f13066b140cb3341900503180406131a0bf33416c0202f4ca05a8080b40101852802cc0405e1940b201017f2802f58805e18a0ba01e1700242e80d05c01a0b4028168c682da4d45ab100b302a16401031310461c960c1636180c402f8cd85d99a0b902a16e03c2c4040857a690894220f26a4124d081c960ff6421f4c803c4cd0759950e531c1a00983141085801a0903340c40802958a04718e0ac0340c0050290c7051b140ac33411a0382bbd1054e1c0a69361452682b59084f31b0a063512ec52249880461940ab0420c606c17c0d0459940a9f4c13ac80228ca03f02605e0401126501f01004e31405a028148050290ca052b1b0a303614d28228a5004db1509a6280f60801640a84b3140883281418982558a04399407a04c0aa0682718a04318e05802810a6381e41004e3200780400ae0381dc0d04f4a089d92c136c542698a04218e0760400ac0541400a04a3140833280ea0802598d02781a0969400e80801380a03981a097c4112ac6c2518d03902004d0361046381300a0494a088131c0e208012c0a82381a0450280880382430e045c9608f63211c66c218ca84419488231411a06c1200a82181408bc4010a6681bc1002101a06d0341112801b01001f81404101c0d60682198d442b1006a03408003c0f00703481a03b01c104c6a1a00d01d00f08c93511525a2264b04399588432a106652204c503381a03902a0e00381fe4f03c99a06f01c0dc0381f64c43680e07831e0ee6381d0c703600e06b0100f2c401e0c783b98e06a0100e66381a40703a1950733280d00201c18c03581406e6250d66281bd88436b1006c01f0d403c1a40743400407e92d0f92581ed8a83d19587632a0ea6521c8c743898a06701c0bac68150ca02500e061c400a66681240702d31405832809003811c0a02300e0440100c58701864b02e31506033609e63a130c502180e04201c0a46381765002e32005131c0b4c8015cc70208080586400ae6381000402718e03f01c0a46380f80401e8080523340a8c6a14d8802898f03c01009f280138ca01d80804c6400740200f80702349a03d02808203811e4b0233100453260880540ec0202099a03e32907a6280eccd02549a84992c090c6a10d8d02131004001e07e03a0f00701d004065c410c987018e5042fca005e92c0b6c6c1658a82b1950553290a0650134c742598a03901c1558822a30e453e1c0a193613ec6e2658d84c31a893629122c40200ca0330200380360300500acc700b808036c380672580b18a81531403533604c6540a0ca40f98e81a31402c0380240481901401501c0652680cf1001299a0310280280380bc0a81701401301c0486380acca81631a82a63404663c088c700f18e01201c00c0200a25000e98e01101c006020090c700800800f0100486680998d412b1002331e0446380380400e18e00d01c03c6500200700280801e63400802007e4d40e99501c32800e0380300400d31a80b0100312580558800b81501001e02403a0200440600401593401e0500140400931a00401002065203cc5006194816629028c4204d8800880f80e01e01a03a01c0440580400831c00c0500140700431480401e00a020014ca00331a00401001326a01cc700181503493506125a0b64b014b1502732b042654080ca40d98e8193140140380080491ce20a2dc3944f8708824d90eb1ba0a636410c6a8058a4ffb101db3283a063c6b8104bd01b90b02915e03e0dc044008040003c3 16 5 12 10 1 5
def s133Data : (Nat → Nat × Nat) := fun i => decodeNode 10 22 0x634920c7248f458e98d642334914c7a4232990cc7242f448e990e3a6288f8c723ec388f590a3a6408ec10e3ac41007d362e6428dfd322ef4c8d4cda2ec418c4cda32c408c4cd22ef4c8bc0d62ec39004cda2802b8accd2283348a40de28c3800590a269418858da2263488c0de229408864d801c4d87b1321e637004ca21cc3982cc721af448665060bc4c856502163288564b60b32a8480a61292c82d9060f64083d8aa0b62882d8a20c03782d8d8010378258d401c4180a506059408158da0202b80d8d20262900650600620004ca1fec397d4ca5fcc387d4cddf531c7e64b1f83367d4cd1f60377d64d5dcc417bccd9f2c407bf101f00297be4b5dc02b7b64b1dc9417aa501ea32b7724b5e1c3879d8d5e1940795885e101d78d881e102b784ca9dc02b77cca5dc635774c51dc328004d09dac417464d5d8628746505d29407498d5d363474cc71d2336744c7801c48738cd1cec396bf0f5c93367264c5ca3347270e1af9366bd8ddaf92c70d8a9c362870d8d9af6356bd8d9bf6346fd8a5af6206be4f1bc92d6d24c5ba92c6d0cadb46206dcca9b43296d0c51b43286bd8a1b031c6c4cd9b031e6bc10401f4d5efd117bc4d5efd11a8c386a1909a8c4c5eccd1a6c385ef131a394c68e5097b94c6864d97b94c6798a19e6365ed8d57b9416624b1986406658a9986345ef131956346558a57b94c64d8817bc4160b0e18294160b0e18c92c630cd98c94060a4b182640624ca9823296098d585620614ca18264060cc51823285ef1317c9405fd8a17c31c5f4cd17c31e5ec0dc01f445d4ca17893e5d5909750425d71050cf4c5c7101723345c70e50c3365b8cd16ec384331316c937432505683285a64b16892c433131666374325056092c5818a5606205800d9606364324b15d0365758d50c64056d8ad0c941561881586204331054ec385398d94e32854ccd94e335538cd15031d538c514e32a4331054892c5225014a336520ca94831e4324f1450285164b52a9315000a9406255040a14092c4a98ad2a32b4a98813b31d4ecca92a3294a8cd13831f4a8c512a92c4b8ca92e01c4cc0a92e0294b80a1300114b80212e01e4a80a92b01e4ac0492a0404331050dc384365050dc384864b12101c48d8c9213364865010d02847e4b10d6404758810d64046cca90d3294358d516620458c511632843590114314436501110284440790d9404380a10e0124340d90c029007d34b0c4c426508b09352c31050532a4164d0b092c2c3131009404058a1006422c18a4fb31e3f58a0fb6203ed900b0c413ca500f86363c9880f29403d4cd8f23143cccd0f23342c24d0ec6343b18a0ed3283b4d00ec32a2c3104e69403a4cd8e6329398c50e631c2c18a4d101e38d8a0d131c384cd8d131d374048de31c374cd0d102a3680a0da0283458a0d4328350c70d501c3540d0d401e344074d2010344130b0c4c31a500ce628318c70cc33431a500c90283240a0c694031c040c60422c3104b192c2c6500c26362c5880b19402fccd8b16202f0c50bc3342c40d0ba02a2c40d0b801e2c64d4b26202c98d0b402a2c8020b20102c40d0b001f007d10ab6422accd0ac0422af10438f4c2a70e438c380e2504a263628cca0a403628e500a29360e3130a06370e25049a92c2699009c62a2698a09a6360e18d438c41252500966362518d0946290e2504926200e30e08d632234cd88d0362364d481c4022e4b48192c2065008832b2058d485620214ca8813292058d482314204ca03893c1fe4b4679311f64b06762a19ccac676201dcc787731c1dcca86732919cca8733281ccc746731419d8c0706211a18946e6201a007c683141ac0786801d1a00206801c19c10038c410e70e0399410e70e06092c180cd8609400e64b0399401719005c6360e59005a62a0e59005731c15cca8393290e58d451620144cd05231e144ca039940138ca04e31d0e59004c3140e64d43a92c0e98d43a92c111880443261100a8446340e98803a3341040783a01d0e8ca43d3140f40703a3340ec0203a01c0e40d8380110070e0353360d64d402c400c64d0320280c64b40202a0b80a02e92c0098d42a32a0ad8d02a62a00a5002832b0098d422620088cd02431e088c702232a008ca4029350718d01e32a070ca01c31d0098d41a31400a4b01702a05d8a40b9340558840b62002d8d01201f02cca40f31403c0780b01d02cca40c00802c0700293500d8a40831c00d8d0043280140400402a00c04802008004f0c00 i
def s133Tags := dagTraceTags s133Mask 33 (dagTagBases s133StockWords 0x3fc000000000f83c000e038007800000fc3c60000000000c0000f80000000000000001ff800000003ff 0x33210044110a4031044a448511904da0300400000000000441225b208800000002040025008024094c3 33) 9 s133Data
def s133States := dagTrace s133Mask s133StockWords 9 s133Data
def s133MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s133Moves := dagMoves s133MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Autos : DagMovesOK s133Mask s133Goal 25 s133Moves := dagMovesOfCheck (by decide +kernel)
def s133Check := dagCheckNode s133Mask s133Goal s133Chart (dagKnownCloses s133Goal s133Cuts) 586 s133States s133Moves s133Links s133Sample s133Tags
def s133RootAt (token : Nat) : Bool :=
  let s := rootState s133StockWords 9 token
  !dagAllowedRoot s133Witnesses s.2.1 || dagLocal s133Mask s133Goal s133Chart (dagKnownCloses s133Goal s133Cuts) s ||
  dagRef 586 s133States s133Moves s133Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133RootBlock0 : treeBlock 0 64 s133RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133RootBlock64 : treeBlock 64 64 s133RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133RootBlock128 : treeBlock 128 64 s133RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133RootBlock192 : treeBlock 192 64 s133RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133RootBlock256 : treeBlock 256 64 s133RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133RootBlock320 : treeBlock 320 64 s133RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133RootBlock384 : treeBlock 384 64 s133RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133RootBlock448 : treeBlock 448 64 s133RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133RootBlock512 : treeBlock 512 64 s133RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133RootBlock576 : treeBlock 576 64 s133RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133RootBlock640 : treeBlock 640 64 s133RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133RootBlock704 : treeBlock 704 64 s133RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133RootBlock768 : treeBlock 768 64 s133RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133RootBlock832 : treeBlock 832 64 s133RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133RootBlock896 : treeBlock 896 64 s133RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133RootBlock960 : treeBlock 960 64 s133RootAt = true := by decide +kernel
theorem s133RootVerified : treeBlock 0 1024 s133RootAt = true := (@treeBlock_merge 0 512 512 s133RootAt (@treeBlock_merge 0 256 256 s133RootAt (@treeBlock_merge 0 128 128 s133RootAt (@treeBlock_merge 0 64 64 s133RootAt s133RootBlock0 s133RootBlock64) (@treeBlock_merge 128 64 64 s133RootAt s133RootBlock128 s133RootBlock192)) (@treeBlock_merge 256 128 128 s133RootAt (@treeBlock_merge 256 64 64 s133RootAt s133RootBlock256 s133RootBlock320) (@treeBlock_merge 384 64 64 s133RootAt s133RootBlock384 s133RootBlock448))) (@treeBlock_merge 512 256 256 s133RootAt (@treeBlock_merge 512 128 128 s133RootAt (@treeBlock_merge 512 64 64 s133RootAt s133RootBlock512 s133RootBlock576) (@treeBlock_merge 640 64 64 s133RootAt s133RootBlock640 s133RootBlock704)) (@treeBlock_merge 768 128 128 s133RootAt (@treeBlock_merge 768 64 64 s133RootAt s133RootBlock768 s133RootBlock832) (@treeBlock_merge 896 64 64 s133RootAt s133RootBlock896 s133RootBlock960))))
theorem s133Roots : dagCheckRoots s133Mask s133Goal s133Chart (dagKnownCloses s133Goal s133Cuts) s133Witnesses (dagRef 586 s133States s133Moves s133Links 0) s133StockWords 9 = true := s133RootVerified
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block0 : treeBlock 0 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block16 : treeBlock 16 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block32 : treeBlock 32 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block48 : treeBlock 48 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block64 : treeBlock 64 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block80 : treeBlock 80 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block96 : treeBlock 96 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block112 : treeBlock 112 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block128 : treeBlock 128 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block144 : treeBlock 144 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block160 : treeBlock 160 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block176 : treeBlock 176 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block192 : treeBlock 192 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block208 : treeBlock 208 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block224 : treeBlock 224 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block240 : treeBlock 240 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block256 : treeBlock 256 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block272 : treeBlock 272 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block288 : treeBlock 288 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block304 : treeBlock 304 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block320 : treeBlock 320 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block336 : treeBlock 336 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block352 : treeBlock 352 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block368 : treeBlock 368 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block384 : treeBlock 384 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block400 : treeBlock 400 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block416 : treeBlock 416 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block432 : treeBlock 432 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block448 : treeBlock 448 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block464 : treeBlock 464 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block480 : treeBlock 480 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block496 : treeBlock 496 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block512 : treeBlock 512 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block528 : treeBlock 528 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block544 : treeBlock 544 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block560 : treeBlock 560 16 s133Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Block576 : treeBlock 576 10 s133Check = true := by decide +kernel
theorem s133Verified : treeBlock 0 586 s133Check = true := (@treeBlock_merge 0 288 298 s133Check (@treeBlock_merge 0 144 144 s133Check (@treeBlock_merge 0 64 80 s133Check (@treeBlock_merge 0 32 32 s133Check (@treeBlock_merge 0 16 16 s133Check s133Block0 s133Block16) (@treeBlock_merge 32 16 16 s133Check s133Block32 s133Block48)) (@treeBlock_merge 64 32 48 s133Check (@treeBlock_merge 64 16 16 s133Check s133Block64 s133Block80) (@treeBlock_merge 96 16 32 s133Check s133Block96 (@treeBlock_merge 112 16 16 s133Check s133Block112 s133Block128)))) (@treeBlock_merge 144 64 80 s133Check (@treeBlock_merge 144 32 32 s133Check (@treeBlock_merge 144 16 16 s133Check s133Block144 s133Block160) (@treeBlock_merge 176 16 16 s133Check s133Block176 s133Block192)) (@treeBlock_merge 208 32 48 s133Check (@treeBlock_merge 208 16 16 s133Check s133Block208 s133Block224) (@treeBlock_merge 240 16 32 s133Check s133Block240 (@treeBlock_merge 256 16 16 s133Check s133Block256 s133Block272))))) (@treeBlock_merge 288 144 154 s133Check (@treeBlock_merge 288 64 80 s133Check (@treeBlock_merge 288 32 32 s133Check (@treeBlock_merge 288 16 16 s133Check s133Block288 s133Block304) (@treeBlock_merge 320 16 16 s133Check s133Block320 s133Block336)) (@treeBlock_merge 352 32 48 s133Check (@treeBlock_merge 352 16 16 s133Check s133Block352 s133Block368) (@treeBlock_merge 384 16 32 s133Check s133Block384 (@treeBlock_merge 400 16 16 s133Check s133Block400 s133Block416)))) (@treeBlock_merge 432 80 74 s133Check (@treeBlock_merge 432 32 48 s133Check (@treeBlock_merge 432 16 16 s133Check s133Block432 s133Block448) (@treeBlock_merge 464 16 32 s133Check s133Block464 (@treeBlock_merge 480 16 16 s133Check s133Block480 s133Block496))) (@treeBlock_merge 512 32 42 s133Check (@treeBlock_merge 512 16 16 s133Check s133Block512 s133Block528) (@treeBlock_merge 544 16 26 s133Check s133Block544 (@treeBlock_merge 560 16 10 s133Check s133Block560 s133Block576))))))
theorem s133Blocks : treeBlock 0 586 s133Check = true := s133Verified
theorem s133Known : Known s133Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s101Stock) s75Stock) s43Stock) s36Stock) s113Stock) s102Stock) s100Stock) s70Stock) s66Stock) s61Stock) s60Stock) s59Stock) s58Stock) s48Stock) s33Stock) s30Stock) s28Stock) s25Stock) s116Stock) s107Stock) s89Stock) s68Stock) s132Stock) s126Stock) s124Stock) s112Stock) s108Stock) s104Stock) s99Stock) s88Stock) s69Stock) s131Stock) s125Stock) s106Stock) s103Stock) s130Stock) s129Stock) s128Stock) s127Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s133Stock : Lower s133Mask s133StockWords s133Goal 10 := by
  apply lowerDag _ _ _ _ s133Autos _ _ _ s133Known _ s133Roots s133Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s133StockWords; decide +kernel
  · decide +kernel
  · simp only [s133Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

end PEqualNP.Outside.L_meta_61039

open PEqualNP.Outside.L_meta_61039 in
theorem PEqualNP.Outside.L_meta_61039 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 9 ∧ PEqualNP.Represents.Represents (fun u v : Fin 5 => (7712628 : ℕ).testBit (5 * u.val + v.val)) C) := by
  let raw : List (BitVec (5 * 5)) := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210]
  let target : BitVec (5 * 5) := 0x75af74
  let stock : List Nat := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210, 0x1f00000]
  have checked : Lower (fullMask (5 * 5)) (stock) target.toNat 10 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s133Stock
  have root := promiseLowerStock (raw := raw.map BitVec.toNat) (by decide +kernel) checked
  refine promiseLower raw target _ ?_ ?_ root (by decide +kernel)
  · decide +kernel
  · decide +kernel

