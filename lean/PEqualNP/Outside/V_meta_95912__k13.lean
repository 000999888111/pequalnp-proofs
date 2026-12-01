import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95912__k13_aux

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

def moveStage0 : (List (Nat × Nat) × List (Nat × Nat)) := ([((14106333703424951235 * 18446744073709551616 + 14106333703424951235), 0), ((868082074056920076 * 18446744073709551616 + 868082074056920076), 2)], [((3472328296227680304 * 18446744073709551616 + 3472328296227680304), 2)])
def moveStage1 : (List (Nat × Nat) × List (Nat × Nat)) := ([((14757395256390660915 * 18446744073709551616 + 14757395256390660915), 0), ((3435973836 * 18446744073709551616 + 3435973836), 30)], [((3689348813882916864 * 18446744073709551616 + 3689348813882916864), 30)])
def moveStage2 : (List (Nat × Nat) × List (Nat × Nat)) := ([((18446462598732906495 * 18446744073709551616 + 18446462598732906495), 0), ((4294901760 * 18446744073709551616 + 4294901760), 16)], [((281470681743360 * 18446744073709551616 + 281470681743360), 16)])
def moveStage3 : (List (Nat × Nat) × List (Nat × Nat)) := ([((11068046444225730969 * 18446744073709551616 + 11068046444225730969), 0), ((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1)], [((4919131752989213764 * 18446744073709551616 + 4919131752989213764), 1)])
def moveStage4 : (List (Nat × Nat) × List (Nat × Nat)) := ([((17298308644996116495 * 18446744073709551616 + 17298308644996116495), 0), ((67555025218437360 * 18446744073709551616 + 67555025218437360), 4)], [((1080880403494997760 * 18446744073709551616 + 1080880403494997760), 4)])
def moveStage5 : (List (Nat × Nat) × List (Nat × Nat)) := ([((18446462603027742720 * 18446744073709551616 + 281470681808895), 0), (0xffff0000ffff0000, 48)], [((281470681808895 * 18446744073709551616 + 0), 48)])
def moveStage6 : (List (Nat × Nat) × List (Nat × Nat)) := ([((17361393124654452495 * 18446744073709551616 + 17361393124654452495), 0), ((264913582878960 * 18446744073709551616 + 264913582878960), 12)], [((1085086035472220160 * 18446744073709551616 + 1085086035472220160), 12)])
def moveStage7 : (List (Nat × Nat) × List (Nat × Nat)) := ([((18374966859414961920 * 18446744073709551616 + 71777214294589695), 0), (0xff00ff00ff00ff00, 56)], [((71777214294589695 * 18446744073709551616 + 0), 56)])
def moveStage8 : (List (Nat × Nat) × List (Nat × Nat)) := ([((17361641481138401520 * 18446744073709551616 + 1085102592571150095), 0), (0xf0f0f0f0f0f0f0f0, 60)], [((1085102592571150095 * 18446744073709551616 + 0), 60)])
def moveStage9 : (List (Nat × Nat) × List (Nat × Nat)) := ([((18374687579166474495 * 18446744073709551616 + 18374687579166474495), 0), ((280375465148160 * 18446744073709551616 + 280375465148160), 8)], [((71776119077928960 * 18446744073709551616 + 71776119077928960), 8)])
def moveStage10 : (List (Nat × Nat) × List (Nat × Nat)) := ([((14757395258967641292 * 18446744073709551616 + 3689348814741910323), 0), (0xcccccccccccccccc, 62)], [((3689348814741910323 * 18446744073709551616 + 0), 62)])
def moveStage11 : (List (Nat × Nat) × List (Nat × Nat)) := ([((12297829381041378645 * 18446744073709551616 + 12297829381041378645), 0), ((2863311530 * 18446744073709551616 + 2863311530), 31)], [((6148914689804861440 * 18446744073709551616 + 6148914689804861440), 31)])
def moveStage12 : (List (Nat × Nat) × List (Nat × Nat)) := ([((14714328930390887475 * 18446744073709551616 + 14714328930390887475), 0), ((57421771435671756 * 18446744073709551616 + 57421771435671756), 6)], [((3674993371882992384 * 18446744073709551616 + 3674993371882992384), 6)])
def moveStage13 : (List (Nat × Nat) × List (Nat × Nat)) := ([((12297735558912431445 * 18446744073709551616 + 12297735558912431445), 0), ((187647121205930 * 18446744073709551616 + 187647121205930), 15)], [((6148820867675914240 * 18446744073709551616 + 6148820867675914240), 15)])
def moveStage14 : (List (Nat × Nat) × List (Nat × Nat)) := ([((11936128518282651045 * 18446744073709551616 + 11936128518282651045), 0), ((723401728380766730 * 18446744073709551616 + 723401728380766730), 3)], [((5787213827046133840 * 18446744073709551616 + 5787213827046133840), 3)])
def moveStage15 : (List (Nat × Nat) × List (Nat × Nat)) := ([((17361641477348724495 * 18446744073709551616 + 17361641477348724495), 0), ((4042322160 * 18446744073709551616 + 4042322160), 28)], [((1085102592318504960 * 18446744073709551616 + 1085102592318504960), 28)])
def moveStage16 : (List (Nat × Nat) × List (Nat × Nat)) := ([((14757226376558555955 * 18446744073709551616 + 14757226376558555955), 0), ((225176545447116 * 18446744073709551616 + 225176545447116), 14)], [((3689292520605548544 * 18446744073709551616 + 3689292520605548544), 14)])
def moveStage17 : (List (Nat × Nat) × List (Nat × Nat)) := ([((18374966855153418495 * 18446744073709551616 + 18374966855153418495), 0), ((4278255360 * 18446744073709551616 + 4278255360), 24)], [((71777214277877760 * 18446744073709551616 + 71777214277877760), 24)])
def moveStages : Array (List (Nat × Nat) × List (Nat × Nat)) := #[moveStage0, moveStage1, moveStage2, moveStage3, moveStage4, moveStage5, moveStage6, moveStage7, moveStage8, moveStage9, moveStage10, moveStage11, moveStage12, moveStage13, moveStage14, moveStage15, moveStage16, moveStage17]
def sBase : List Nat := [(12297829382473034410 * 18446744073709551616 + 12297829382473034410), (14757395258967641292 * 18446744073709551616 + 14757395258967641292), (17361641481138401520 * 18446744073709551616 + 17361641481138401520), (18374966859414961920 * 18446744073709551616 + 18374966859414961920), (18446462603027742720 * 18446744073709551616 + 18446462603027742720), (18446744069414584320 * 18446744073709551616 + 18446744069414584320), (18446744073709551615 * 18446744073709551616 + 0)]
def sGoal : Nat := (240765968718462975 * 18446744073709551616 + 288089636515839999)
def s0Mask : Nat := 0xaa000000aa000000
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [1, 2, 5]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0StockWords, 5, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s0Sample : (Nat × Nat) := ((1066971568926 * 18446744073709551616 + 9746882309963151929), 6)
def s0Witnesses := unpackWitnesses s0StockWords [14879, 275999, 538171]
def s0Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x40e1 0xb881b142020007 5 2 11 1 2 3
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x22e i
def s0Tags := dagTraceTags s0Mask 6 (dagTagBases s0StockWords 0x3330 0x1bb76 6) 4 s0Data
def s0States := dagTrace s0Mask s0StockWords 4 s0Data
def s0Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 3, 4, 5, 6] 0 i.val)
def s0Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 3, 4, 5, 6] 0 i.val)
def s0Move1Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 5, 1, 3, 4, 2, 6] 0 i.val)
def s0Move1Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 5, 3, 4, 1, 6] 0 i.val)
def s0MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [0]), s0Move0Map, s0Move0Inverse), ((moveSchedule moveStages [0, 1]), s0Move1Map, s0Move1Inverse)]
def s0Moves := dagMoves s0MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Autos : DagMovesOK s0Mask s0Goal 128 s0Moves := dagMovesOfCheck (by decide +kernel)
def s0Check := dagCheckNode s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) 2 s0States s0Moves s0Links s0Sample s0Tags
def s0RootAt (token : Nat) : Bool :=
  let s := rootState s0StockWords 4 token
  !dagAllowedRoot s0Witnesses s.2.1 || dagLocal s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s ||
  dagRef 2 s0States s0Moves s0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RootBlock0 : treeBlock 0 8 s0RootAt = true := by decide +kernel
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 2 s0States s0Moves s0Links 0) s0StockWords 4 = true := s0RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block0 : treeBlock 0 2 s0Check = true := by decide +kernel
theorem s0Blocks : treeBlock 0 2 s0Check = true := s0Block0
theorem s0Known : Known s0Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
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
def s1Mask : Nat := (12249790989299875840 * 18446744073709551616 + 12249790989299875840)
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [1, 2, 5, 6]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 6, s1Goal)
def s1Witnesses := unpackWitnesses s1StockWords [14879, 275999, 538171, 800347]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 6 := by
  apply essentialLift (witnesses := s1Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s2Mask : Nat := 0xaa00aa00aa00aa00
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [1, 2, 4, 5]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 6, s2Goal)
def s2Witnesses := unpackWitnesses s2StockWords [6671, 267791, 546363, 800315]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 6 := by
  apply essentialLift (witnesses := s2Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s3Mask : Nat := 0xaa00aa0000000000
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [1, 2, 4]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 5, s3Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [2]) s0Stock (by decide +kernel)
def s4Mask : Nat := (12249977903424471040 * 18446744073709551616 + 12249977903424471040)
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [1, 2, 4, 6]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4StockWords, 6, s4Goal)
def s4Witnesses := unpackWitnesses s4StockWords [23087, 284207, 546363, 809581]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4StockWords s4Goal 6 := by
  apply essentialLift (witnesses := s4Witnesses) (cut := s3Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s3StockWords) (by decide +kernel)
  · exact s3Stock
  · decide +kernel
def s5Mask : Nat := (13889101254044418048 * 18446744073709551616 + 13889101254044418048)
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [0, 3, 5, 6]
def s5Fact : (Nat × List Nat × Nat × Nat) := (s5Mask, s5StockWords, 5, s5Goal)
def s5Cuts : List (Nat × List Nat × Nat × Nat) := []
def s5Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s5Sample : (Nat × Nat) := (((3973 * 18446744073709551616 + 14619090077896941087) * 18446744073709551616 + 976968255364725878), 8)
def s5Witnesses := unpackWitnesses s5StockWords [15391, 273951, 539710, 798295]
def s5Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x9 0xf 2 1 4 1 1 2
def s5Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x1e i
def s5Tags := dagTraceTags s5Mask 8 (dagTagBases s5StockWords 0x30f30c4 0x471fb9e6 8) 4 s5Data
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
def s6Mask : Nat := (12249977906276641280 * 18446744073709551616 + 0)
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [1, 2, 4, 5]
def s6Fact : (Nat × List Nat × Nat × Nat) := (s6Mask, s6StockWords, 5, s6Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6StockWords s6Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [3, 4, 5]) s5Stock (by decide +kernel)
def s7Mask : Nat := (12249977906276641280 * 18446744073709551616 + 12249977906276641280)
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [1, 2, 4, 5, 6]
def s7Fact : (Nat × List Nat × Nat × Nat) := (s7Mask, s7StockWords, 9, s7Goal)
def s7Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact, s2Fact, s4Fact, s6Fact, s0Fact, s3Fact]
def s7Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s7Sample : (Nat × Nat) := (((((((((((((129035503297 * 18446744073709551616 + 16200248771633552778) * 18446744073709551616 + 14385009482192538383) * 18446744073709551616 + 9710853513212622393) * 18446744073709551616 + 1696394317431092382) * 18446744073709551616 + 5417152295136852340) * 18446744073709551616 + 15738118667644490217) * 18446744073709551616 + 8403256405095867858) * 18446744073709551616 + 15685182601902344038) * 18446744073709551616 + 12928053847361817409) * 18446744073709551616 + 16488374967385800606) * 18446744073709551616 + 5467880642674580799) * 18446744073709551616 + 10900864575140592249), 45)
def s7Witnesses := unpackWitnesses s7StockWords [6671, 267791, 546363, 800315, 1062491]
def s7Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks ((((((((((((((((((((761949 * 18446744073709551616 + 209442949439017006) * 18446744073709551616 + 9328093511574284311) * 18446744073709551616 + 4664046755787142155) * 18446744073709551616 + 11555395414748346885) * 18446744073709551616 + 15001069744228949250) * 18446744073709551616 + 16723906908967218561) * 18446744073709551616 + 7645759052907558464) * 18446744073709551616 + 12548550746604964529) * 18446744073709551616 + 6091857594436420896) * 18446744073709551616 + 12160636167260179044) * 18446744073709551616 + 15213327786814325036) * 18446744073709551616 + 1819814967525884044) * 18446744073709551616 + 1468211966127947845) * 18446744073709551616 + 9668121340066676770) * 18446744073709551616 + 76570540646995024) * 18446744073709551616 + 9332043437362446872) * 18446744073709551616 + 1170669787206941963) * 18446744073709551616 + 16726158983688304173) * 18446744073709551616 + 10172509327607369566) * 18446744073709551616 + 6557811191744692225) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((225 * 18446744073709551616 + 3628989892048032960) * 18446744073709551616 + 603484053981383522) * 18446744073709551616 + 442267979708494629) * 18446744073709551616 + 14569502135971242758) * 18446744073709551616 + 1819560019569819740) * 18446744073709551616 + 127754576880403910) * 18446744073709551616 + 2655315932199573651) * 18446744073709551616 + 988887957190850876) * 18446744073709551616 + 6526566453508346565) * 18446744073709551616 + 8512031106387676750) * 18446744073709551616 + 37510115502392662) * 18446744073709551616 + 3518159329602098322) * 18446744073709551616 + 14215085339508527112) * 18446744073709551616 + 5981911840938066693) * 18446744073709551616 + 1163142788120195150) * 18446744073709551616 + 7081016787195790521) * 18446744073709551616 + 3226936905656454034) * 18446744073709551616 + 14161041581385489464) * 18446744073709551616 + 14452830234531529738) * 18446744073709551616 + 6206410407734877998) * 18446744073709551616 + 3581016003795043430) * 18446744073709551616 + 4703275355377547827) * 18446744073709551616 + 2032000533817553684) * 18446744073709551616 + 4179995969778614673) * 18446744073709551616 + 8072775530311985060) * 18446744073709551616 + 7068828563208827715) * 18446744073709551616 + 2246506430558705201) * 18446744073709551616 + 4905332130122440712) * 18446744073709551616 + 4653005210964419074) * 18446744073709551616 + 1374793073000726584) * 18446744073709551616 + 172210040839709632) * 18446744073709551616 + 593282746176125282) * 18446744073709551616 + 6432864491928683284) * 18446744073709551616 + 4036108655503278499) * 18446744073709551616 + 6919840150806345780) * 18446744073709551616 + 10575355988609805078) * 18446744073709551616 + 3580470568935633250) * 18446744073709551616 + 5982508940935164692) * 18446744073709551616 + 12322097826247934082) * 18446744073709551616 + 17241096328706600108) * 18446744073709551616 + 7145495309654846131) * 18446744073709551616 + 2173886022664071684) * 18446744073709551616 + 1337640179683979314) * 18446744073709551616 + 2883027721844555906) * 18446744073709551616 + 6864652154141486226) * 18446744073709551616 + 7062245932602171907) * 18446744073709551616 + 2746969143966833923) * 18446744073709551616 + 2431985696217604122) * 18446744073709551616 + 1856469897557009009) * 18446744073709551616 + 7358905101811132179) * 18446744073709551616 + 3580681752125980928) * 18446744073709551616 + 3967392480556158209) * 18446744073709551616 + 3512824249277525048) * 18446744073709551616 + 9841139886890443272) * 18446744073709551616 + 8302250889895418754) * 18446744073709551616 + 3555612882546946144) * 18446744073709551616 + 2811655398863602432) * 18446744073709551616 + 17302839668265451551) 13 5 12 7 1 6
def s7Data : (Nat → Nat × Nat) := fun i => decodeNode 6 18 (((((((((((((((((((((((((((6900506000411195 * 18446744073709551616 + 7209841287396123017) * 18446744073709551616 + 4076827095721588934) * 18446744073709551616 + 5418219631460673072) * 18446744073709551616 + 12792520938386150032) * 18446744073709551616 + 2638212327841208466) * 18446744073709551616 + 234325238464300493) * 18446744073709551616 + 93511580734587907) * 18446744073709551616 + 15637806600642103809) * 18446744073709551616 + 15178450790577752839) * 18446744073709551616 + 293227658380975106) * 18446744073709551616 + 559433323460830488) * 18446744073709551616 + 902410843363241796) * 18446744073709551616 + 1606383618359859286) * 18446744073709551616 + 2672192610126363920) * 18446744073709551616 + 5272607721436336385) * 18446744073709551616 + 306315212297077345) * 18446744073709551616 + 9094352983688082) * 18446744073709551616 + 13892769441483901315) * 18446744073709551616 + 3594097250498907145) * 18446744073709551616 + 9440073410932389898) * 18446744073709551616 + 5404990738532410167) * 18446744073709551616 + 633250741293437987) * 18446744073709551616 + 1443418807487987820) * 18446744073709551616 + 2311199846003937456) * 18446744073709551616 + 16147136418693579632) * 18446744073709551616 + 4655613823011832064) * 18446744073709551616 + 17311876618884745152) i
def s7Tags := dagTraceTags s7Mask 45 (dagTagBases s7StockWords (((17168375 * 18446744073709551616 + 8930868755609535401) * 18446744073709551616 + 4339489029745315294) * 18446744073709551616 + 9335709795115786752) (((822474162 * 18446744073709551616 + 3293523251627347883) * 18446744073709551616 + 18174484547250282238) * 18446744073709551616 + 10943745572932145128) 45) 8 s7Data
def s7States := dagTrace s7Mask s7StockWords 8 s7Data
def s7Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 3, 5, 4, 6] 0 i.val)
def s7Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 3, 5, 4, 6] 0 i.val)
def s7MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [0, 2]), s7Move0Map, s7Move0Inverse)]
def s7Moves := dagMoves s7MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Autos : DagMovesOK s7Mask s7Goal 128 s7Moves := dagMovesOfCheck (by decide +kernel)
def s7Check := dagCheckNode s7Mask s7Goal s7Chart (dagKnownCloses s7Goal s7Cuts) 99 s7States s7Moves s7Links s7Sample s7Tags
def s7RootAt (token : Nat) : Bool :=
  let s := rootState s7StockWords 8 token
  !dagAllowedRoot s7Witnesses s.2.1 || dagLocal s7Mask s7Goal s7Chart (dagKnownCloses s7Goal s7Cuts) s ||
  dagRef 99 s7States s7Moves s7Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7RootBlock0 : treeBlock 0 32 s7RootAt = true := by decide +kernel
theorem s7Roots : dagCheckRoots s7Mask s7Goal s7Chart (dagKnownCloses s7Goal s7Cuts) s7Witnesses (dagRef 99 s7States s7Moves s7Links 0) s7StockWords 8 = true := s7RootBlock0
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
theorem s7Block48 : treeBlock 48 16 s7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Block64 : treeBlock 64 16 s7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Block80 : treeBlock 80 16 s7Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Block96 : treeBlock 96 3 s7Check = true := by decide +kernel
theorem s7Blocks : treeBlock 0 99 s7Check = true := (@treeBlock_merge 0 48 51 s7Check (@treeBlock_merge 0 16 32 s7Check s7Block0 (@treeBlock_merge 16 16 16 s7Check s7Block16 s7Block32)) (@treeBlock_merge 48 32 19 s7Check (@treeBlock_merge 48 16 16 s7Check s7Block48 s7Block64) (@treeBlock_merge 80 16 3 s7Check s7Block80 s7Block96)))
theorem s7Known : Known s7Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s3Stock) s0Stock) s6Stock) s4Stock) s2Stock) s1Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7StockWords s7Goal 9 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s8Mask : Nat := (9838263505978427528 * 18446744073709551616 + 9838263505978427528)
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [2, 3, 4, 5, 6]
def s8Fact : (Nat × List Nat × Nat × Nat) := (s8Mask, s8StockWords, 8, s8Goal)
def s8Cuts : List (Nat × List Nat × Nat × Nat) := []
def s8Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s8Sample : (Nat × Nat) := (((((((((7871654 * 18446744073709551616 + 1371208404406843548) * 18446744073709551616 + 8514947425530639032) * 18446744073709551616 + 6680557005553754928) * 18446744073709551616 + 17900786158062390116) * 18446744073709551616 + 12860499456237736394) * 18446744073709551616 + 7237804519028098961) * 18446744073709551616 + 14872629218098703161) * 18446744073709551616 + 10145031278549595755), 30)
def s8Witnesses := unpackWitnesses s8StockWords [5647, 265743, 546363, 800315, 1058387]
def s8Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks ((((1753202712780 * 18446744073709551616 + 1838366287756105779) * 18446744073709551616 + 459591571939023963) * 18446744073709551616 + 9327004364317160454) * 18446744073709551616 + 8126808203934691329) (((((((((((((((451 * 18446744073709551616 + 1020146005252776034) * 18446744073709551616 + 9457595267690267274) * 18446744073709551616 + 15165975425866867024) * 18446744073709551616 + 3758471646046885914) * 18446744073709551616 + 1297742821549296391) * 18446744073709551616 + 12754443820188375216) * 18446744073709551616 + 16649276107911918182) * 18446744073709551616 + 3624067056422762374) * 18446744073709551616 + 14299518903449272930) * 18446744073709551616 + 1741838180917877146) * 18446744073709551616 + 9451734438305889609) * 18446744073709551616 + 10205773943062145037) * 18446744073709551616 + 14159766379675124961) * 18446744073709551616 + 9258318972481253472) * 18446744073709551616 + 2163982097004363807) 11 5 12 5 2 6
def s8Data : (Nat → Nat × Nat) := fun i => decodeNode 4 16 ((((((856228488 * 18446744073709551616 + 10594491928991392517) * 18446744073709551616 + 235315849769161410) * 18446744073709551616 + 7062261325216518865) * 18446744073709551616 + 10574737183962366641) * 18446744073709551616 + 175923995071283505) * 18446744073709551616 + 67836092165980656) i
def s8Tags := dagTraceTags s8Mask 30 (dagTagBases s8StockWords ((34925 * 18446744073709551616 + 17801628225781588256) * 18446744073709551616 + 9458927065289494144) ((1226861 * 18446744073709551616 + 6853412166261761124) * 18446744073709551616 + 15804818485955770802) 30) 7 s8Data
def s8States := dagTrace s8Mask s8StockWords 7 s8Data
def s8Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 3, 2, 6, 5, 4] 0 i.val)
def s8Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 3, 2, 6, 5, 4] 0 i.val)
def s8Move1Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 4, 6, 2, 5, 3] 0 i.val)
def s8Move1Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 4, 6, 2, 5, 3] 0 i.val)
def s8Move2Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 6, 4, 3, 5, 2] 0 i.val)
def s8Move2Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 6, 4, 3, 5, 2] 0 i.val)
def s8MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [4, 5]), s8Move0Map, s8Move0Inverse), ((moveSchedule moveStages [6, 7]), s8Move1Map, s8Move1Inverse), ((moveSchedule moveStages [8, 9]), s8Move2Map, s8Move2Inverse)]
def s8Moves := dagMoves s8MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Autos : DagMovesOK s8Mask s8Goal 128 s8Moves := dagMovesOfCheck (by decide +kernel)
def s8Check := dagCheckNode s8Mask s8Goal s8Chart (dagKnownCloses s8Goal s8Cuts) 26 s8States s8Moves s8Links s8Sample s8Tags
def s8RootAt (token : Nat) : Bool :=
  let s := rootState s8StockWords 7 token
  !dagAllowedRoot s8Witnesses s.2.1 || dagLocal s8Mask s8Goal s8Chart (dagKnownCloses s8Goal s8Cuts) s ||
  dagRef 26 s8States s8Moves s8Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8RootBlock0 : treeBlock 0 32 s8RootAt = true := by decide +kernel
theorem s8Roots : dagCheckRoots s8Mask s8Goal s8Chart (dagKnownCloses s8Goal s8Cuts) s8Witnesses (dagRef 26 s8States s8Moves s8Links 0) s8StockWords 7 = true := s8RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Block0 : treeBlock 0 16 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Block16 : treeBlock 16 10 s8Check = true := by decide +kernel
theorem s8Blocks : treeBlock 0 26 s8Check = true := (@treeBlock_merge 0 16 10 s8Check s8Block0 s8Block16)
theorem s8Known : Known s8Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8StockWords s8Goal 8 := by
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
    exact False.elim h
def s9Mask : Nat := (11574427654092267680 * 18446744073709551616 + 11574427654092267680)
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [1, 3, 4, 5, 6]
def s9Fact : (Nat × List Nat × Nat × Nat) := (s9Mask, s9StockWords, 8, s9Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [0, 2]) s8Stock (by decide +kernel)
def s10Mask : Nat := (12297641735351828480 * 18446744073709551616 + 12297641735351828480)
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [1, 2, 3, 5, 6]
def s10Fact : (Nat × List Nat × Nat × Nat) := (s10Mask, s10StockWords, 7, s10Goal)
def s10Witnesses := unpackWitnesses s10StockWords [14879, 275999, 536095, 800315, 1058387]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 7 := by
  apply essentialLift (witnesses := s10Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s11Mask : Nat := 0xaaaaaaaaaaaaaaaa
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [1, 2, 3, 4, 5]
def s11Fact : (Nat × List Nat × Nat × Nat) := (s11Mask, s11StockWords, 7, s11Goal)
def s11Witnesses := unpackWitnesses s11StockWords [6671, 267791, 527887, 808507, 1062459]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 7 := by
  apply essentialLift (witnesses := s11Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s12Mask : Nat := (12297829379609722880 * 18446744073709551616 + 12297829379609722880)
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [1, 2, 3, 4, 6]
def s12Fact : (Nat × List Nat × Nat × Nat) := (s12Mask, s12StockWords, 7, s12Goal)
def s12Witnesses := unpackWitnesses s12StockWords [23087, 284207, 544303, 808507, 1067621]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12StockWords s12Goal 7 := by
  apply essentialLift (witnesses := s12Witnesses) (cut := s3Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s3StockWords) (by decide +kernel)
  · exact s3Stock
  · decide +kernel
def s13Mask : Nat := 0xaaaa0000aaaa0000
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [1, 2, 3, 5]
def s13Fact : (Nat × List Nat × Nat × Nat) := (s13Mask, s13StockWords, 6, s13Goal)
def s13Witnesses := unpackWitnesses s13StockWords [14879, 275999, 536095, 800315]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13StockWords s13Goal 6 := by
  apply essentialLift (witnesses := s13Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s14Mask : Nat := 0xaaaaaaaa00000000
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14StockWords : List Nat := projectDAGStock s14Mask sBase [1, 2, 3, 4]
def s14Fact : (Nat × List Nat × Nat × Nat) := (s14Mask, s14StockWords, 6, s14Goal)
def s14Witnesses := unpackWitnesses s14StockWords [23087, 284207, 544303, 808507]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14StockWords s14Goal 6 := by
  apply essentialLift (witnesses := s14Witnesses) (cut := s3Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s3StockWords) (by decide +kernel)
  · exact s3Stock
  · decide +kernel
def s15Mask : Nat := (12297829382473034410 * 18446744073709551616 + 0)
abbrev s15Goal : Nat := sGoal &&& s15Mask
abbrev s15StockWords : List Nat := projectDAGStock s15Mask sBase [1, 2, 3, 4, 5]
def s15Fact : (Nat × List Nat × Nat × Nat) := (s15Mask, s15StockWords, 6, s15Goal)
def s15Witnesses := unpackWitnesses s15StockWords [39503, 300623, 560719, 820819, 1084005]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : Lower s15Mask s15StockWords s15Goal 6 := by
  apply essentialLift (witnesses := s15Witnesses) (cut := s6Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s6StockWords) (by decide +kernel)
  · exact s6Stock
  · decide +kernel
def s16Mask : Nat := (12297829382473034410 * 18446744073709551616 + 12297829382473034410)
abbrev s16Goal : Nat := sGoal &&& s16Mask
abbrev s16StockWords : List Nat := projectDAGStock s16Mask sBase [1, 2, 3, 4, 5, 6]
def s16Fact : (Nat × List Nat × Nat × Nat) := (s16Mask, s16StockWords, 11, s16Goal)
def s16Cuts : List (Nat × List Nat × Nat × Nat) := [s7Fact, s8Fact, s9Fact, s10Fact, s11Fact, s12Fact, s13Fact, s14Fact, s15Fact]
def s16Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s16Sample : (Nat × Nat) := ((((((((((((((((((540926601074330654 * 18446744073709551616 + 945059710272399476) * 18446744073709551616 + 8514916587783090872) * 18446744073709551616 + 6646779913775571376) * 18446744073709551616 + 17903161223555139042) * 18446744073709551616 + 8208009291571830341) * 18446744073709551616 + 16335515948117596043) * 18446744073709551616 + 5469009773201351483) * 18446744073709551616 + 10217230851329805863) * 18446744073709551616 + 4439073562689107070) * 18446744073709551616 + 3979665051162372324) * 18446744073709551616 + 13139583496305824568) * 18446744073709551616 + 15897246240724444627) * 18446744073709551616 + 2991756266437462886) * 18446744073709551616 + 12945971952333850316) * 18446744073709551616 + 11768602008210978455) * 18446744073709551616 + 4748046525826232623) * 18446744073709551616 + 9749627798012348997), 64)
def s16Witnesses := unpackWitnesses s16StockWords [6671, 267791, 527887, 808507, 1062459, 1320531]
def s16Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((1323852400611365 * 18446744073709551616 + 10433468791444441687) * 18446744073709551616 + 337217296511034688) * 18446744073709551616 + 14591826624912708612) * 18446744073709551616 + 12108297114088718410) * 18446744073709551616 + 9265313088323978408) * 18446744073709551616 + 671056823504194080) * 18446744073709551616 + 10682864331269644809) * 18446744073709551616 + 4905132636928352404) * 18446744073709551616 + 4695145896015431996) * 18446744073709551616 + 5942540322765575105) * 18446744073709551616 + 2846924795701443602) * 18446744073709551616 + 8657308583803994407) * 18446744073709551616 + 9389728824897049208) * 18446744073709551616 + 2661708608676374402) * 18446744073709551616 + 5693849591402887204) * 18446744073709551616 + 17314480823871014474) * 18446744073709551616 + 329898740415472800) * 18446744073709551616 + 5260927315726190084) * 18446744073709551616 + 10090622906496475208) * 18446744073709551616 + 13876013914267190412) * 18446744073709551616 + 655293743760427169) * 18446744073709551616 + 10466684951884761113) * 18446744073709551616 + 1158023394257043600) * 18446744073709551616 + 14060526392240769288) * 18446744073709551616 + 1301580013379817415) * 18446744073709551616 + 2270446450675088401) * 18446744073709551616 + 17880399136051610909) * 18446744073709551616 + 9383553778611130824) * 18446744073709551616 + 2562626259972725510) * 18446744073709551616 + 3822546769815904291) * 18446744073709551616 + 4631530608854139443) * 18446744073709551616 + 316950496337732400) * 18446744073709551616 + 5071207142514634260) * 18446744073709551616 + 6631752836078288965) * 18446744073709551616 + 9262430080786433110) * 18446744073709551616 + 624893518534428000) * 18446744073709551616 + 9963392299893542440) * 18446744073709551616 + 11245831464824389769) * 18446744073709551616 + 9300780017754310808) * 18446744073709551616 + 1238527694392559939) * 18446744073709551616 + 1333669139942246449) * 18446744073709551616 + 1162510088360444175) * 18446744073709551616 + 9952405670191239274) * 18446744073709551616 + 2333920166045744273) * 18446744073709551616 + 17454795502486773790) * 18446744073709551616 + 3800018255262588372) * 18446744073709551616 + 3719506174486862850) * 18446744073709551616 + 13206363391851607043) * 18446744073709551616 + 7216641327291334708) * 18446744073709551616 + 7307234227515296576) * 18446744073709551616 + 461843889662276003) * 18446744073709551616 + 6959958758218982053) * 18446744073709551616 + 12730323293621192280) * 18446744073709551616 + 48995724506043717) * 18446744073709551616 + 756698196572983744) * 18446744073709551616 + 11537442873915267209) * 18446744073709551616 + 10453683376174387855) * 18446744073709551616 + 367643918069164192) * 18446744073709551616 + 10440225470796432008) * 18446744073709551616 + 18318937270992214286) * 18446744073709551616 + 14095392968927186139) * 18446744073709551616 + 4732794204437089412) * 18446744073709551616 + 1749135637624431969) * 18446744073709551616 + 3797199022700616206) * 18446744073709551616 + 7645515899802589311) * 18446744073709551616 + 6961193606499172353) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((1155078 * 18446744073709551616 + 7161620912881044888) * 18446744073709551616 + 10455696844717755436) * 18446744073709551616 + 14125761011099208289) * 18446744073709551616 + 3186369657804992739) * 18446744073709551616 + 590255397817047041) * 18446744073709551616 + 619466023909860096) * 18446744073709551616 + 2037342787388584215) * 18446744073709551616 + 54655368026940936) * 18446744073709551616 + 11010194237603070780) * 18446744073709551616 + 4936024949965001522) * 18446744073709551616 + 4765481050384533643) * 18446744073709551616 + 1085650695138521155) * 18446744073709551616 + 15159264784111501730) * 18446744073709551616 + 1873783524294154827) * 18446744073709551616 + 1189399867715502686) * 18446744073709551616 + 9908522472970502668) * 18446744073709551616 + 3549984819700814096) * 18446744073709551616 + 4942174127977976408) * 18446744073709551616 + 9525431000822581492) * 18446744073709551616 + 4904849938469490775) * 18446744073709551616 + 11826610144783397192) * 18446744073709551616 + 10989504685588923275) * 18446744073709551616 + 8676104318130647434) * 18446744073709551616 + 2143780747320912896) * 18446744073709551616 + 10703367747913618433) * 18446744073709551616 + 9730019078921357855) * 18446744073709551616 + 13849472379091877948) * 18446744073709551616 + 9871967250029442151) * 18446744073709551616 + 14404980069113566880) * 18446744073709551616 + 1814035968957620981) * 18446744073709551616 + 8801470055021830983) * 18446744073709551616 + 7498364943090024456) * 18446744073709551616 + 11639034647559308800) * 18446744073709551616 + 4974896502341322104) * 18446744073709551616 + 472790017646540981) * 18446744073709551616 + 906175808580890881) * 18446744073709551616 + 12120263089570717893) * 18446744073709551616 + 3432205648370180230) * 18446744073709551616 + 2917489391259691268) * 18446744073709551616 + 37126427847151887) * 18446744073709551616 + 3899090497685179456) * 18446744073709551616 + 7533612335427350529) * 18446744073709551616 + 11808440180192448368) * 18446744073709551616 + 585132893590286697) * 18446744073709551616 + 11022211755622687235) * 18446744073709551616 + 605210751292876706) * 18446744073709551616 + 6586865899626067352) * 18446744073709551616 + 18206981514374284244) * 18446744073709551616 + 14498971266972848158) * 18446744073709551616 + 9460126878471300342) * 18446744073709551616 + 9244027274990317764) * 18446744073709551616 + 547192367617298281) * 18446744073709551616 + 3182580723103596785) * 18446744073709551616 + 43312390924191284) * 18446744073709551616 + 6451422897118331668) * 18446744073709551616 + 4241978972980015689) * 18446744073709551616 + 7027924300445566736) * 18446744073709551616 + 14199470990681517104) * 18446744073709551616 + 14302672158343461537) * 18446744073709551616 + 15710036578527567876) * 18446744073709551616 + 1060923293571527442) * 18446744073709551616 + 8879027745042625844) * 18446744073709551616 + 3630891283302057038) * 18446744073709551616 + 9227333440217141906) * 18446744073709551616 + 8296950911558587955) * 18446744073709551616 + 1854465479067569729) * 18446744073709551616 + 11537202174360854640) * 18446744073709551616 + 12745972211187868163) * 18446744073709551616 + 9225138917790824744) * 18446744073709551616 + 1913829950943345828) * 18446744073709551616 + 12729759910547726956) * 18446744073709551616 + 7261465907244182043) * 18446744073709551616 + 11552917074621861152) * 18446744073709551616 + 15852813311944120809) * 18446744073709551616 + 14304506694227381929) * 18446744073709551616 + 3182369608926312602) * 18446744073709551616 + 1815364277786642470) * 18446744073709551616 + 14412729946027519048) * 18446744073709551616 + 3861960283608479793) * 18446744073709551616 + 94067218035312292) * 18446744073709551616 + 10668244261676011060) * 18446744073709551616 + 6372707379401798028) * 18446744073709551616 + 17033179594192465936) * 18446744073709551616 + 5449360059090116050) * 18446744073709551616 + 6364317005286863154) * 18446744073709551616 + 3630813795897151242) * 18446744073709551616 + 4724865485994426424) * 18446744073709551616 + 5440454785906088180) * 18446744073709551616 + 4840465620637027491) * 18446744073709551616 + 1159430648647684708) * 18446744073709551616 + 3522033824377090371) * 18446744073709551616 + 1839586479413416358) * 18446744073709551616 + 1770565774332158256) * 18446744073709551616 + 16195280628380467968) * 18446744073709551616 + 262537016551408663) * 18446744073709551616 + 13856502262745939216) * 18446744073709551616 + 13502479379126740166) * 18446744073709551616 + 3718152544733435648) * 18446744073709551616 + 4480448539616952492) * 18446744073709551616 + 8801531845102847956) * 18446744073709551616 + 15623701453272687380) * 18446744073709551616 + 3287249885099766810) * 18446744073709551616 + 11623283775396021648) * 18446744073709551616 + 939872616859453484) * 18446744073709551616 + 472974173017616961) * 18446744073709551616 + 5490946466333898764) * 18446744073709551616 + 743971430990621504) * 18446744073709551616 + 2330130399314453840) * 18446744073709551616 + 10656225258388901769) * 18446744073709551616 + 4722610524161467552) * 18446744073709551616 + 6070026183862471875) * 18446744073709551616 + 16327104480209242673) * 18446744073709551616 + 9949507336273924176) * 18446744073709551616 + 81806286332806018) * 18446744073709551616 + 9883471583380111788) * 18446744073709551616 + 1434744096750063232) * 18446744073709551616 + 13879278219162862190) * 18446744073709551616 + 5333620753475968019) * 18446744073709551616 + 18337382135431200) * 18446744073709551616 + 10777823269194191239) * 18446744073709551616 + 1484375371600712256) * 18446744073709551616 + 4477845097405776017) * 18446744073709551616 + 58855707492059107) * 18446744073709551616 + 17513944329361442355) * 18446744073709551616 + 1930989018224037706) * 18446744073709551616 + 5268248950001206376) * 18446744073709551616 + 15152221964590060698) * 18446744073709551616 + 5055362809995223488) * 18446744073709551616 + 17177812653868082129) * 18446744073709551616 + 614215301746728664) * 18446744073709551616 + 8086381143172120854) * 18446744073709551616 + 248306598454956552) * 18446744073709551616 + 9663617468800337448) * 18446744073709551616 + 3786489925218667059) * 18446744073709551616 + 15105181469889529911) * 18446744073709551616 + 11677812084603788352) * 18446744073709551616 + 11867114871774261841) * 18446744073709551616 + 11268714369561130527) * 18446744073709551616 + 1010549152188219197) * 18446744073709551616 + 1188213736087982573) * 18446744073709551616 + 9728806042138251279) * 18446744073709551616 + 4627200559680339256) * 18446744073709551616 + 8609229838941803911) * 18446744073709551616 + 261441354651471459) * 18446744073709551616 + 1449214188160094320) * 18446744073709551616 + 7043874135914080195) * 18446744073709551616 + 7549447804851941188) * 18446744073709551616 + 11139802338678433377) * 18446744073709551616 + 14756822090689045322) * 18446744073709551616 + 5748427778003907353) * 18446744073709551616 + 10545797160385720576) * 18446744073709551616 + 6643284939264696326) * 18446744073709551616 + 9673740016404403992) * 18446744073709551616 + 9091132546115304606) * 18446744073709551616 + 7149588395608035268) * 18446744073709551616 + 1268191705661113897) * 18446744073709551616 + 3566970077342909636) * 18446744073709551616 + 10485938020405872129) * 18446744073709551616 + 11873743937401661487) * 18446744073709551616 + 9305647399302726224) * 18446744073709551616 + 12682665106566390154) * 18446744073709551616 + 387326084251660093) * 18446744073709551616 + 2476163872234488180) * 18446744073709551616 + 549808606574281739) * 18446744073709551616 + 10543090960918294752) * 18446744073709551616 + 6578202922715276581) * 18446744073709551616 + 11728018996570605411) * 18446744073709551616 + 4436897098072104498) * 18446744073709551616 + 1813868941935642593) * 18446744073709551616 + 16144493925309800487) * 18446744073709551616 + 900801377385321472) * 18446744073709551616 + 4660368378750861995) * 18446744073709551616 + 1127011649627500934) * 18446744073709551616 + 5494432832849320328) * 18446744073709551616 + 5778593639009788881) * 18446744073709551616 + 375524496800027736) * 18446744073709551616 + 8151261124012081300) * 18446744073709551616 + 3688620045452231941) * 18446744073709551616 + 7813293373908128) * 18446744073709551616 + 2827434065609136323) * 18446744073709551616 + 17378695118584685443) * 18446744073709551616 + 2289770610538866439) * 18446744073709551616 + 10988862266233717985) * 18446744073709551616 + 1731319768411217945) * 18446744073709551616 + 612519820255306112) * 18446744073709551616 + 2612651010906456321) * 18446744073709551616 + 16853028156803097095) * 18446744073709551616 + 12415877820576542968) * 18446744073709551616 + 4206855124476289222) * 18446744073709551616 + 7041813840661578947) * 18446744073709551616 + 1877298036221229108) * 18446744073709551616 + 150982754627487681) * 18446744073709551616 + 9801734944492748809) * 18446744073709551616 + 846694422145150354) * 18446744073709551616 + 9536641559863849283) * 18446744073709551616 + 15087753239406071562) * 18446744073709551616 + 15606684859100652024) * 18446744073709551616 + 5819654149743128975) * 18446744073709551616 + 9394958542820018432) * 18446744073709551616 + 11245911779659881538) * 18446744073709551616 + 286119347130207682) * 18446744073709551616 + 1160103515398848530) * 18446744073709551616 + 1080899221544515828) * 18446744073709551616 + 4642516740328112534) * 18446744073709551616 + 2054499289766462987) * 18446744073709551616 + 2665028485862953776) * 18446744073709551616 + 5559025865242775967) * 18446744073709551616 + 9368387741165684492) * 18446744073709551616 + 5768401010367416365) * 18446744073709551616 + 9831449314205244608) * 18446744073709551616 + 14715514885647967484) * 18446744073709551616 + 669268400969620773) * 18446744073709551616 + 11543371397084463203) * 18446744073709551616 + 3711254504311377925) * 18446744073709551616 + 141872198046188768) * 18446744073709551616 + 1153977104556097599) 15 5 13 9 1 6
def s16Data : (Nat → Nat × Nat) := fun i => decodeNode 9 22 (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((211062433297 * 18446744073709551616 + 1593207846916260035) * 18446744073709551616 + 110632598399342736) * 18446744073709551616 + 12119822802279364126) * 18446744073709551616 + 2974126886478838790) * 18446744073709551616 + 9930446140882851657) * 18446744073709551616 + 7078962660538195736) * 18446744073709551616 + 10410352570874267319) * 18446744073709551616 + 11824867711540904345) * 18446744073709551616 + 9729523541427646562) * 18446744073709551616 + 1844655083449584152) * 18446744073709551616 + 4616295172269410597) * 18446744073709551616 + 13341938360694407297) * 18446744073709551616 + 6766805100986173074) * 18446744073709551616 + 6052997662985494537) * 18446744073709551616 + 10704064903098484202) * 18446744073709551616 + 9574699071032020114) * 18446744073709551616 + 9308351661431362240) * 18446744073709551616 + 4056136092349727873) * 18446744073709551616 + 11858547916820054294) * 18446744073709551616 + 5333447352881538115) * 18446744073709551616 + 58843158704826896) * 18446744073709551616 + 4620764215655532579) * 18446744073709551616 + 17296232529245659712) * 18446744073709551616 + 17980344311405847712) * 18446744073709551616 + 4357831811204892188) * 18446744073709551616 + 1089457948905760771) * 18446744073709551616 + 9487158131139557426) * 18446744073709551616 + 8133716446445604248) * 18446744073709551616 + 8085679081179808593) * 18446744073709551616 + 11965260055470285005) * 18446744073709551616 + 9728675826353846835) * 18446744073709551616 + 18238739736766476) * 18446744073709551616 + 2200061617327146947) * 18446744073709551616 + 223082115266248912) * 18446744073709551616 + 13973124637325477544) * 18446744073709551616 + 3243331376723970346) * 18446744073709551616 + 776466500163775494) * 18446744073709551616 + 9412532061935249530) * 18446744073709551616 + 2350881352840645086) * 18446744073709551616 + 9810918549068694134) * 18446744073709551616 + 2020370741456314525) * 18446744073709551616 + 2964024508140662820) * 18446744073709551616 + 5323409129303285768) * 18446744073709551616 + 9266194245931624578) * 18446744073709551616 + 1593157441336443376) * 18446744073709551616 + 9511886195052238960) * 18446744073709551616 + 2240981151948861453) * 18446744073709551616 + 540491454712672553) * 18446744073709551616 + 126563164782860545) * 18446744073709551616 + 13287177052703950360) * 18446744073709551616 + 8077234829871612257) * 18446744073709551616 + 11422717037357178965) * 18446744073709551616 + 3008779029372110868) * 18446744073709551616 + 7057230675131638148) * 18446744073709551616 + 15596549770096412385) * 18446744073709551616 + 4118546663622146592) * 18446744073709551616 + 5010150226804360860) * 18446744073709551616 + 1231910721835567010) * 18446744073709551616 + 295108990058119271) * 18446744073709551616 + 13907548874593668986) * 18446744073709551616 + 2323057379679110098) * 18446744073709551616 + 7930638387032465652) * 18446744073709551616 + 10809694757345851445) * 18446744073709551616 + 9881115440422752780) * 18446744073709551616 + 164436263206657666) * 18446744073709551616 + 11862491633941817792) * 18446744073709551616 + 10706888454295847224) * 18446744073709551616 + 2731609671906500232) * 18446744073709551616 + 532014221083309596) * 18446744073709551616 + 126221768368068072) * 18446744073709551616 + 9247622321340810593) * 18446744073709551616 + 14417578217560441152) * 18446744073709551616 + 11386509913271754832) * 18446744073709551616 + 1837820723700189204) * 18446744073709551616 + 72155622390275588) * 18446744073709551616 + 8802305161977800449) * 18446744073709551616 + 1764852922661832448) * 18446744073709551616 + 4836726415070343560) * 18446744073709551616 + 1155701345534148742) * 18446744073709551616 + 288784598861627405) * 18446744073709551616 + 9295449439286071882) * 18446744073709551616 + 2321931066985546594) * 18446744073709551616 + 6344877396841169112) * 18446744073709551616 + 8215517622723559472) * 18446744073709551616 + 2846486740796069900) * 18446744073709551616 + 495448845103162371) * 18446744073709551616 + 20279396761313920) * 18446744073709551616 + 11423383075158591456) * 18446744073709551616 + 2746211264991742488) * 18446744073709551616 + 659742318265406054) * 18446744073709551616 + 164777249868882335) * 18446744073709551616 + 9261201842933074018) * 18446744073709551616 + 9234528233171976522) * 18446744073709551616 + 1730833475165716562) * 18446744073709551616 + 7350236777957130256) * 18446744073709551616 + 2269885019042428932) * 18446744073709551616 + 135125598191255040) i
def s16Tags := dagTraceTags s16Mask 64 (dagTagBases s16StockWords (((((18326069955752913 * 18446744073709551616 + 362817653819823158) * 18446744073709551616 + 3080066648413941146) * 18446744073709551616 + 6563502651212123052) * 18446744073709551616 + 10872784396897527277) * 18446744073709551616 + 16860708564637899330) (((((2622532593140102847 * 18446744073709551616 + 1083677267662157239) * 18446744073709551616 + 3170173827486118170) * 18446744073709551616 + 15825367490912144332) * 18446744073709551616 + 15488987424007892973) * 18446744073709551616 + 18014211454360935002) 64) 10 s16Data
def s16States := dagTrace s16Mask s16StockWords 10 s16Data
def s16Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 3, 5, 4, 6] 0 i.val)
def s16Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 3, 5, 4, 6] 0 i.val)
def s16MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [0, 2]), s16Move0Map, s16Move0Inverse)]
def s16Moves := dagMoves s16MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Autos : DagMovesOK s16Mask s16Goal 128 s16Moves := dagMovesOfCheck (by decide +kernel)
def s16Check := dagCheckNode s16Mask s16Goal s16Chart (dagKnownCloses s16Goal s16Cuts) 284 s16States s16Moves s16Links s16Sample s16Tags
def s16RootAt (token : Nat) : Bool :=
  let s := rootState s16StockWords 10 token
  !dagAllowedRoot s16Witnesses s.2.1 || dagLocal s16Mask s16Goal s16Chart (dagKnownCloses s16Goal s16Cuts) s ||
  dagRef 284 s16States s16Moves s16Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16RootBlock0 : treeBlock 0 64 s16RootAt = true := by decide +kernel
theorem s16Roots : dagCheckRoots s16Mask s16Goal s16Chart (dagKnownCloses s16Goal s16Cuts) s16Witnesses (dagRef 284 s16States s16Moves s16Links 0) s16StockWords 10 = true := s16RootBlock0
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
theorem s16Block272 : treeBlock 272 12 s16Check = true := by decide +kernel
theorem s16Blocks : treeBlock 0 284 s16Check = true := (@treeBlock_merge 0 144 140 s16Check (@treeBlock_merge 0 64 80 s16Check (@treeBlock_merge 0 32 32 s16Check (@treeBlock_merge 0 16 16 s16Check s16Block0 s16Block16) (@treeBlock_merge 32 16 16 s16Check s16Block32 s16Block48)) (@treeBlock_merge 64 32 48 s16Check (@treeBlock_merge 64 16 16 s16Check s16Block64 s16Block80) (@treeBlock_merge 96 16 32 s16Check s16Block96 (@treeBlock_merge 112 16 16 s16Check s16Block112 s16Block128)))) (@treeBlock_merge 144 64 76 s16Check (@treeBlock_merge 144 32 32 s16Check (@treeBlock_merge 144 16 16 s16Check s16Block144 s16Block160) (@treeBlock_merge 176 16 16 s16Check s16Block176 s16Block192)) (@treeBlock_merge 208 32 44 s16Check (@treeBlock_merge 208 16 16 s16Check s16Block208 s16Block224) (@treeBlock_merge 240 16 28 s16Check s16Block240 (@treeBlock_merge 256 16 12 s16Check s16Block256 s16Block272)))))
theorem s16Known : Known s16Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s15Stock) s14Stock) s13Stock) s12Stock) s11Stock) s10Stock) s9Stock) s8Stock) s7Stock)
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s17Mask : Nat := (14699973487531969536 * 18446744073709551616 + 0)
abbrev s17Goal : Nat := sGoal &&& s17Mask
abbrev s17StockWords : List Nat := projectDAGStock s17Mask sBase [0, 2, 4, 5]
def s17Fact : (Nat × List Nat × Nat × Nat) := (s17Mask, s17StockWords, 5, s17Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Stock : Lower s17Mask s17StockWords s17Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [8, 4, 9]) s5Stock (by decide +kernel)
def s18Mask : Nat := (17294086455919964160 * 18446744073709551616 + 0)
abbrev s18Goal : Nat := sGoal &&& s18Mask
abbrev s18StockWords : List Nat := projectDAGStock s18Mask sBase [0, 1, 4, 5]
def s18Fact : (Nat × List Nat × Nat × Nat) := (s18Mask, s18StockWords, 5, s18Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Stock : Lower s18Mask s18StockWords s18Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [10, 0, 4, 2, 9]) s5Stock (by decide +kernel)
def s19Mask : Nat := (18374686483949813760 * 18446744073709551616 + 0)
abbrev s19Goal : Nat := sGoal &&& s19Mask
abbrev s19StockWords : List Nat := projectDAGStock s19Mask sBase [0, 1, 2, 5]
def s19Fact : (Nat × List Nat × Nat × Nat) := (s19Mask, s19StockWords, 5, s19Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Stock : Lower s19Mask s19StockWords s19Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [11, 12, 8, 6]) s5Stock (by decide +kernel)
def s20Mask : Nat := (18374966855136706560 * 18446744073709551616 + 0)
abbrev s20Goal : Nat := sGoal &&& s20Mask
abbrev s20StockWords : List Nat := projectDAGStock s20Mask sBase [0, 1, 2, 4]
def s20Fact : (Nat × List Nat × Nat × Nat) := (s20Mask, s20StockWords, 5, s20Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Stock : Lower s20Mask s20StockWords s20Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [11, 10, 4, 0, 13, 6]) s5Stock (by decide +kernel)
def s21Mask : Nat := (18374966859414961920 * 18446744073709551616 + 0)
abbrev s21Goal : Nat := sGoal &&& s21Mask
abbrev s21StockWords : List Nat := projectDAGStock s21Mask sBase [0, 1, 2, 4, 5]
def s21Fact : (Nat × List Nat × Nat × Nat) := (s21Mask, s21StockWords, 8, s21Goal)
def s21Cuts : List (Nat × List Nat × Nat × Nat) := [s6Fact, s17Fact, s18Fact, s19Fact, s20Fact]
def s21Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s21Sample : (Nat × Nat) := (((((((165982937 * 18446744073709551616 + 3231980514962261410) * 18446744073709551616 + 8734931971418262950) * 18446744073709551616 + 10651480249780280847) * 18446744073709551616 + 9710835985746048923) * 18446744073709551616 + 10360218036765089063) * 18446744073709551616 + 10920568168849667705), 23)
def s21Witnesses := unpackWitnesses s21StockWords [40015, 301647, 562767, 824923, 1088109]
def s21Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x5028140a04103e01 (((((123972230802977024 * 18446744073709551616 + 4833615324012400012) * 18446744073709551616 + 10820570135812531592) * 18446744073709551616 + 1268214245852865380) * 18446744073709551616 + 5498992011614777664) * 18446744073709551616 + 3893366003182075935) 9 4 12 3 4 5
def s21Data : (Nat → Nat × Nat) := fun i => decodeNode 2 14 (601228 * 18446744073709551616 + 5909413220787437692) i
def s21Tags := dagTraceTags s21Mask 23 (dagTagBases s21StockWords (8789393762086 * 18446744073709551616 + 9599338288678256945) (360637477022326 * 18446744073709551616 + 10916505394268066237) 23) 7 s21Data
def s21States := dagTrace s21Mask s21StockWords 7 s21Data
def s21Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 3, 5, 4, 6] 0 i.val)
def s21Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 3, 5, 4, 6] 0 i.val)
def s21Move1Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [1, 0, 4, 3, 2, 5, 6] 0 i.val)
def s21Move1Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [1, 0, 4, 3, 2, 5, 6] 0 i.val)
def s21Move2Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [2, 0, 5, 3, 1, 4, 6] 0 i.val)
def s21Move2Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [1, 4, 0, 3, 5, 2, 6] 0 i.val)
def s21Move3Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [1, 4, 0, 3, 5, 2, 6] 0 i.val)
def s21Move3Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [2, 0, 5, 3, 1, 4, 6] 0 i.val)
def s21Move4Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [2, 5, 0, 3, 4, 1, 6] 0 i.val)
def s21Move4Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [2, 5, 0, 3, 4, 1, 6] 0 i.val)
def s21Move5Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [4, 1, 5, 3, 0, 2, 6] 0 i.val)
def s21Move5Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [4, 1, 5, 3, 0, 2, 6] 0 i.val)
def s21Move6Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [5, 2, 4, 3, 0, 1, 6] 0 i.val)
def s21Move6Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [4, 5, 1, 3, 2, 0, 6] 0 i.val)
def s21Move7Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [4, 5, 1, 3, 2, 0, 6] 0 i.val)
def s21Move7Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [5, 2, 4, 3, 0, 1, 6] 0 i.val)
def s21MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [0, 2]), s21Move0Map, s21Move0Inverse), ((moveSchedule moveStages [3, 6]), s21Move1Map, s21Move1Inverse), ((moveSchedule moveStages [3, 13, 14, 15]), s21Move2Map, s21Move2Inverse), ((moveSchedule moveStages [14, 3, 1, 16]), s21Move3Map, s21Move3Inverse), ((moveSchedule moveStages [14, 1]), s21Move4Map, s21Move4Inverse), ((moveSchedule moveStages [13, 15]), s21Move5Map, s21Move5Inverse), ((moveSchedule moveStages [13, 1, 0, 14]), s21Move6Map, s21Move6Inverse), ((moveSchedule moveStages [11, 0, 16, 3]), s21Move7Map, s21Move7Inverse)]
def s21Moves := dagMoves s21MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Autos : DagMovesOK s21Mask s21Goal 128 s21Moves := dagMovesOfCheck (by decide +kernel)
def s21Check := dagCheckNode s21Mask s21Goal s21Chart (dagKnownCloses s21Goal s21Cuts) 6 s21States s21Moves s21Links s21Sample s21Tags
def s21RootAt (token : Nat) : Bool :=
  let s := rootState s21StockWords 7 token
  !dagAllowedRoot s21Witnesses s.2.1 || dagLocal s21Mask s21Goal s21Chart (dagKnownCloses s21Goal s21Cuts) s ||
  dagRef 6 s21States s21Moves s21Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21RootBlock0 : treeBlock 0 32 s21RootAt = true := by decide +kernel
theorem s21Roots : dagCheckRoots s21Mask s21Goal s21Chart (dagKnownCloses s21Goal s21Cuts) s21Witnesses (dagRef 6 s21States s21Moves s21Links 0) s21StockWords 7 = true := s21RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Block0 : treeBlock 0 6 s21Check = true := by decide +kernel
theorem s21Blocks : treeBlock 0 6 s21Check = true := s21Block0
theorem s21Known : Known s21Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s20Stock) s19Stock) s18Stock) s17Stock) s6Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Stock : Lower s21Mask s21StockWords s21Goal 8 := by
  apply lowerDag _ _ _ _ s21Autos _ _ _ s21Known _ s21Roots s21Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s21StockWords; decide +kernel
  · decide +kernel
  · simp only [s21Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s22Mask : Nat := (18374686483949813760 * 18446744073709551616 + 18374686483949813760)
abbrev s22Goal : Nat := sGoal &&& s22Mask
abbrev s22StockWords : List Nat := projectDAGStock s22Mask sBase [0, 1, 2, 5, 6]
def s22Fact : (Nat × List Nat × Nat × Nat) := (s22Mask, s22StockWords, 7, s22Goal)
def s22Witnesses := unpackWitnesses s22StockWords [15391, 277023, 538143, 799802, 1062491]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Stock : Lower s22Mask s22StockWords s22Goal 7 := by
  apply essentialLift (witnesses := s22Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s23Mask : Nat := (18374966855136706560 * 18446744073709551616 + 18374966855136706560)
abbrev s23Goal : Nat := sGoal &&& s23Mask
abbrev s23StockWords : List Nat := projectDAGStock s23Mask sBase [0, 1, 2, 4, 6]
def s23Fact : (Nat × List Nat × Nat × Nat) := (s23Mask, s23StockWords, 7, s23Goal)
def s23Witnesses := unpackWitnesses s23StockWords [23599, 285231, 546351, 807994, 1071725]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Stock : Lower s23Mask s23StockWords s23Goal 7 := by
  apply essentialLift (witnesses := s23Witnesses) (cut := s3Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s3StockWords) (by decide +kernel)
  · exact s3Stock
  · decide +kernel
def s24Mask : Nat := (14699973487531969536 * 18446744073709551616 + 14699973487531969536)
abbrev s24Goal : Nat := sGoal &&& s24Mask
abbrev s24StockWords : List Nat := projectDAGStock s24Mask sBase [0, 2, 4, 5, 6]
def s24Fact : (Nat × List Nat × Nat × Nat) := (s24Mask, s24StockWords, 6, s24Goal)
def s24Witnesses := unpackWitnesses s24StockWords [7183, 267791, 545850, 799802, 1062491]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Stock : Lower s24Mask s24StockWords s24Goal 6 := by
  apply essentialLift (witnesses := s24Witnesses) (cut := s17Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s17StockWords) (by decide +kernel)
  · exact s17Stock
  · decide +kernel
def s25Mask : Nat := 0xff00ff00ff00ff00
abbrev s25Goal : Nat := sGoal &&& s25Mask
abbrev s25StockWords : List Nat := projectDAGStock s25Mask sBase [0, 1, 2, 4, 5]
def s25Fact : (Nat × List Nat × Nat × Nat) := (s25Mask, s25StockWords, 7, s25Goal)
def s25Witnesses := unpackWitnesses s25StockWords [7183, 268815, 529935, 807994, 1061946]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Stock : Lower s25Mask s25StockWords s25Goal 7 := by
  apply essentialLift (witnesses := s25Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s26Mask : Nat := 0xff000000ff000000
abbrev s26Goal : Nat := sGoal &&& s26Mask
abbrev s26StockWords : List Nat := projectDAGStock s26Mask sBase [0, 1, 2, 5]
def s26Fact : (Nat × List Nat × Nat × Nat) := (s26Mask, s26StockWords, 6, s26Goal)
def s26Witnesses := unpackWitnesses s26StockWords [15391, 277023, 538143, 799802]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Stock : Lower s26Mask s26StockWords s26Goal 6 := by
  apply essentialLift (witnesses := s26Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s27Mask : Nat := 0xff00ff0000000000
abbrev s27Goal : Nat := sGoal &&& s27Mask
abbrev s27StockWords : List Nat := projectDAGStock s27Mask sBase [0, 1, 2, 4]
def s27Fact : (Nat × List Nat × Nat × Nat) := (s27Mask, s27StockWords, 6, s27Goal)
def s27Witnesses := unpackWitnesses s27StockWords [23599, 285231, 546351, 807994]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Stock : Lower s27Mask s27StockWords s27Goal 6 := by
  apply essentialLift (witnesses := s27Witnesses) (cut := s3Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s3StockWords) (by decide +kernel)
  · exact s3Stock
  · decide +kernel
def s28Mask : Nat := (17294086455919964160 * 18446744073709551616 + 17294086455919964160)
abbrev s28Goal : Nat := sGoal &&& s28Mask
abbrev s28StockWords : List Nat := projectDAGStock s28Mask sBase [0, 1, 4, 5, 6]
def s28Fact : (Nat × List Nat × Nat × Nat) := (s28Mask, s28StockWords, 6, s28Goal)
def s28Witnesses := unpackWitnesses s28StockWords [7183, 268815, 546876, 800828, 1071725]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Stock : Lower s28Mask s28StockWords s28Goal 6 := by
  apply essentialLift (witnesses := s28Witnesses) (cut := s18Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s18StockWords) (by decide +kernel)
  · exact s18Stock
  · decide +kernel
def s29Mask : Nat := (18374966859414961920 * 18446744073709551616 + 18374966859414961920)
abbrev s29Goal : Nat := sGoal &&& s29Mask
abbrev s29StockWords : List Nat := projectDAGStock s29Mask sBase [0, 1, 2, 4, 5, 6]
def s29Fact : (Nat × List Nat × Nat × Nat) := (s29Mask, s29StockWords, 11, s29Goal)
def s29Cuts : List (Nat × List Nat × Nat × Nat) := [s7Fact, s21Fact, s22Fact, s23Fact, s24Fact, s25Fact, s26Fact, s27Fact, s28Fact, s17Fact, s18Fact, s4Fact, s19Fact, s20Fact, s1Fact]
def s29Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s29Sample : (Nat × Nat) := ((((((((((((((((((541208076820690102 * 18446744073709551616 + 1953724991357020340) * 18446744073709551616 + 8654809658667745528) * 18446744073709551616 + 7843700644073693649) * 18446744073709551616 + 15595079634689118119) * 18446744073709551616 + 10653797486622640967) * 18446744073709551616 + 11949142590615328666) * 18446744073709551616 + 14818690472014147102) * 18446744073709551616 + 11405193101631093341) * 18446744073709551616 + 3284885428738580602) * 18446744073709551616 + 2103065903172352376) * 18446744073709551616 + 16026971434048217576) * 18446744073709551616 + 16462408289147118258) * 18446744073709551616 + 8751893119115332454) * 18446744073709551616 + 12813137702156075721) * 18446744073709551616 + 16488375017442842507) * 18446744073709551616 + 9783475322341439783) * 18446744073709551616 + 11153031178334272558), 64)
def s29Witnesses := unpackWitnesses s29StockWords [7183, 268815, 529935, 807994, 1061946, 1324635]
def s29Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((52 * 18446744073709551616 + 6348435059447859971) * 18446744073709551616 + 5008463209642879152) * 18446744073709551616 + 3771793464423220875) * 18446744073709551616 + 235737091526451304) * 18446744073709551616 + 12696870118895719942) * 18446744073709551616 + 10016926419285758304) * 18446744073709551616 + 7534720364536925456) * 18446744073709551616 + 470629749566324944) * 18446744073709551616 + 11630616905183268877) * 18446744073709551616 + 578294751674343489) * 18446744073709551616 + 14988234647459076608) * 18446744073709551616 + 936755869373137823) * 18446744073709551616 + 13893570112477460505) * 18446744073709551616 + 18162170701132545921) * 18446744073709551616 + 11511429210282406904) * 18446744073709551616 + 1872385830249497407) * 18446744073709551616 + 9340396151245369395) * 18446744073709551616 + 17877597328555540227) * 18446744073709551616 + 4576114346855262192) * 18446744073709551616 + 3744771660498994815) * 18446744073709551616 + 234048228781187175) * 18446744073709551616 + 17308450583401528838) * 18446744073709551616 + 9152228693710524384) * 18446744073709551616 + 7489543320997989630) * 18446744073709551616 + 468096457562374351) * 18446744073709551616 + 16170139775519028236) * 18446744073709551616 + 18016224812229304128) * 18446744073709551616 + 14961072106046495220) * 18446744073709551616 + 935067006627905951) * 18446744073709551616 + 4670127706341632025) * 18446744073709551616 + 17585705550749056641) * 18446744073709551616 + 11475400138383438824) * 18446744073709551616 + 1870134013255811902) * 18446744073709551616 + 9340255412683264051) * 18446744073709551616 + 16724667027788561667) * 18446744073709551616 + 4504056203057326032) * 18446744073709551616 + 3740268026511623805) * 18446744073709551616 + 233766751656976487) * 18446744073709551616 + 15002589981867571718) * 18446744073709551616 + 9008112406114652064) * 18446744073709551616 + 7480535985376988406) * 18446744073709551616 + 466693467873870286) * 18446744073709551616 + 16206045151418237036) * 18446744073709551616 + 16142713073474706305) * 18446744073709551616 + 14817096555938978228) * 18446744073709551616 + 926059738653163931) * 18446744073709551616 + 4669564752093204601) * 18446744073709551616 + 11825557646525018885) * 18446744073709551616 + 11043332750572532520) * 18446744073709551616 + 1843112209331521330) * 18446744073709551616 + 115124143802155314) * 18446744073709551616 + 17886463789248175371) * 18446744073709551616 + 3244727536449578336) * 18446744073709551616 + 12875819166789406291) * 18446744073709551616 + 227855723592761572) * 18446744073709551616 + 8138594522223117830) * 18446744073709551616 + 4545010007917446818) * 18446744073709551616 + 16361913145052372046) * 18446744073709551616 + 1595139658927882436) * 18446744073709551616 + 6945166562774518796) * 18446744073709551616 + 5045758928600795328) * 18446744073709551616 + 14141551457831262328) * 18446744073709551616 + 881586353027875207) * 18446744073709551616 + 9278471183654774808) * 18446744073709551616 + 8362122406051122817) * 18446744073709551616 + 9746004416647934168) * 18446744073709551616 + 1759794980565222157) * 18446744073709551616 + 9333359223140102192) * 18446744073709551616 + 15003856560206518787) * 18446744073709551616 + 937178085059486112) * 18446744073709551616 + 3517338144136758810) * 18446744073709551616 + 219833634008547425) * 18446744073709551616 + 11542937330619526150) * 18446744073709551616 + 1586123053757153952) * 18446744073709551616 + 7012158050689887264) * 18446744073709551616 + 1013313249078411458) * 18446744073709551616 + 27303281048436748) * 18446744073709551616 + 2307549464270963585) * 18446744073709551616 + 13961265293203871796) * 18446744073709551616 + 870353647882699649) * 18446744073709551616 + 9349649711171113016) * 18446744073709551616 + 12384924679208449) * 18446744073709551616 + 9116058743654707088) * 18446744073709551616 + 1713632732194669305) * 18446744073709551616 + 107032775992741935) * 18446744073709551616 + 9806509280856501258) * 18446744073709551616 + 17691118188296756816) * 18446744073709551616 + 12621363880326202853) * 18446744073709551616 + 212235950678114398) * 18446744073709551616 + 4624950627707633173) * 18446744073709551616 + 16069668677397756673) * 18446744073709551616 + 6737436445105740710) * 18446744073709551616 + 419405313120436409) * 18446744073709551616 + 11735466309311737867) * 18446744073709551616 + 10954385981444682115) * 18446744073709551616 + 13312741796082636532) * 18446744073709551616 + 4284081830285312878) * 18446744073709551616 + 123567906183024662) * 18446744073709551616 + 14414725007854458117) * 18446744073709551616 + 7674332917743594776) * 18446744073709551616 + 1624685960944091857) * 18446744073709551616 + 9324914909413781549) * 18446744073709551616 + 1735728686445208322) * 18446744073709551616 + 15096462602791836208) * 18446744073709551616 + 3247155289266587042) * 18446744073709551616 + 202806467017040217) * 18446744073709551616 + 17306471584810875909) * 18446744073709551616 + 11385890412884439968) * 18446744073709551616 + 15695093975237270320) * 18446744073709551616 + 976765203396133041) * 18446744073709551616 + 11590242530181395467) * 18446744073709551616 + 1875059862929498944) * 18446744073709551616 + 12790461261622023728) * 18446744073709551616 + 799395024302571874) * 18446744073709551616 + 9273263857121120278) * 18446744073709551616 + 2885422000283763969) * 18446744073709551616 + 7097867902658817104) * 18446744073709551616 + 1595429932212224708) * 18446744073709551616 + 9323085308106412076) * 18446744073709551616 + 5194378850184038406) * 18446744073709551616 + 14123677120345495584) * 18446744073709551616 + 12398433947216256380) * 18446744073709551616 + 197596941195903063) * 18446744073709551616 + 13847407864106907653) * 18446744073709551616 + 8935913523754610560) * 18446744073709551616 + 6323102118268639986) * 18446744073709551616 + 1546716793242714542) * 18446744073709551616 + 9247878963615086650) * 18446744073709551616 + 15286735658337524032) * 18446744073709551616 + 12439037073118729616) * 18446744073709551616 + 1929798367428346201) * 18446744073709551616 + 48554803926343701) * 18446744073709551616 + 10379328216707019265) * 18446744073709551616 + 6413315536578423584) * 18446744073709551616 + 1553753725642998450) * 18446744073709551616 + 97109607852687403) * 18446744073709551616 + 2311912359704486662) * 18446744073709551616 + 12790601460087805440) * 18446744073709551616 + 7710186184827077982) * 18446744073709551616 + 481605160484454485) * 18446744073709551616 + 16152978329795475973) * 18446744073709551616 + 6702111066018589600) * 18446744073709551616 + 6174622934173493938) * 18446744073709551616 + 385342183044432043) * 18446744073709551616 + 2329926895653970954) * 18446744073709551616 + 12827756981653689920) * 18446744073709551616 + 12330949722128790872) * 18446744073709551616 + 767887182804813651) * 18446744073709551616 + 9415267966765395989) * 18446744073709551616 + 4038211562472121985) * 18446744073709551616 + 5998981209740290664) * 18446744073709551616 + 1527857830215615140) * 18446744073709551616 + 9895042426422464554) * 18446744073709551616 + 5194088714338649606) * 18446744073709551616 + 11745758916183675952) * 18446744073709551616 + 7640450243678569793) * 18446744073709551616 + 189293366031687764) * 18446744073709551616 + 1164752339983827461) * 18446744073709551616 + 4684483039676377088) * 18446744073709551616 + 15276256048235154044) * 18446744073709551616 + 377742296462852263) * 18446744073709551616 + 9246945746007420938) * 18446744073709551616 + 8648384641373392640) * 18446744073709551616 + 12069739086154306800) * 18446744073709551616 + 754358692884644174) * 18446744073709551616 + 4874831393569988788) * 18446744073709551616 + 10698921439211980061) * 18446744073709551616 + 4756540367421106152) * 18446744073709551616 + 6036171330886703726) * 18446744073709551616 + 10607533589720224101) * 18446744073709551616 + 17362168939446841106) * 18446744073709551616 + 6021637648591210737) * 18446744073709551616 + 2614570449872772203) * 18446744073709551616 + 2463632920167466053) * 18446744073709551616 + 45722439635205668) * 18446744073709551616 + 4398358278682740160) * 18446744073709551616 + 14028960506140723260) * 18446744073709551616 + 1449321291193794945) * 18446744073709551616 + 11691434930586250391) * 18446744073709551616 + 17727278803140933836) * 18446744073709551616 + 8944497559197519644) * 18446744073709551616 + 3999816306199600362) * 18446744073709551616 + 9616628563387940974) * 18446744073709551616 + 8657928818613928086) * 18446744073709551616 + 16141305685702024040) * 18446744073709551616 + 17124997825015386543) * 18446744073709551616 + 491964834254180570) * 18446744073709551616 + 1183554819260096069) * 18446744073709551616 + 10233522246014578898) * 18446744073709551616 + 6317155738461799143) * 18446744073709551616 + 1256936093867730477) * 18446744073709551616 + 3465089502512780810) * 18446744073709551616 + 14415280901204497986) * 18446744073709551616 + 12286546835708065094) * 18446744073709551616 + 1340701926599347792) * 18446744073709551616 + 11756734874355620036) * 18446744073709551616 + 17006282725839772419) * 18446744073709551616 + 5478107778502895976) * 18446744073709551616 + 6101289335278471827) * 18446744073709551616 + 4704155651772895560) * 18446744073709551616 + 15583699367178866962) * 18446744073709551616 + 9835935140199551120) * 18446744073709551616 + 9816778557425845506) * 18446744073709551616 + 900724594172711119) * 18446744073709551616 + 8135612967436278284) * 18446744073709551616 + 16616718600694602592) * 18446744073709551616 + 10200801163574266260) * 18446744073709551616 + 2937361104406184214) * 18446744073709551616 + 12775358255216112673) * 18446744073709551616 + 5846981320622548740) * 18446744073709551616 + 1365233469818999268) * 18446744073709551616 + 9290104069587737622) * 18446744073709551616 + 9658382008805575264) * 18446744073709551616 + 7135982592019529729) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((100 * 18446744073709551616 + 7147323110367463728) * 18446744073709551616 + 7214819810816844864) * 18446744073709551616 + 3487027668053078116) * 18446744073709551616 + 2319464073603066160) * 18446744073709551616 + 7206630646602032137) * 18446744073709551616 + 3482446982346180707) * 18446744073709551616 + 13838545471223857944) * 18446744073709551616 + 7179609047178961807) * 18446744073709551616 + 4963754281863294164) * 18446744073709551616 + 441445135686000701) * 18446744073709551616 + 7152591845848539936) * 18446744073709551616 + 928564202017529955) * 18446744073709551616 + 2360527722562328) * 18446744073709551616 + 15271499988672733862) * 18446744073709551616 + 2621805475452958932) * 18446744073709551616 + 5272685085007700756) * 18446744073709551616 + 7079668319932667654) * 18446744073709551616 + 2333194719789789282) * 18446744073709551616 + 2319461587018088508) * 18446744073709551616 + 7055236675932021193) * 18446744073709551616 + 4350551168788283489) * 18446744073709551616 + 14715619574324259116) * 18446744073709551616 + 7036370160254476003) * 18446744073709551616 + 3557460136436110433) * 18446744073709551616 + 14716744649244911153) * 18446744073709551616 + 6252721283058655657) * 18446744073709551616 + 4350656668229447777) * 18446744073709551616 + 7579946614746220081) * 18446744073709551616 + 6243713534534639552) * 18446744073709551616 + 3486116224396636384) * 18446744073709551616 + 2319460513284671036) * 18446744073709551616 + 6972469836978642944) * 18446744073709551616 + 3486042557115871328) * 18446744073709551616 + 11978554525588933688) * 18446744073709551616 + 6956162981787623430) * 18446744073709551616 + 3878591177683054934) * 18446744073709551616 + 9445280199057058092) * 18446744073709551616 + 6225699132317392905) * 18446744073709551616 + 4350445561967554655) * 18446744073709551616 + 12410899866411043116) * 18446744073709551616 + 6819349646034656684) * 18446744073709551616 + 4350311473080187999) * 18446744073709551616 + 2326206678336209704) * 18446744073709551616 + 6848915484177882534) * 18446744073709551616 + 3773709983280020574) * 18446744073709551616 + 17022584746739158076) * 18446744073709551616 + 6811189066490732201) * 18446744073709551616 + 4350068463816485974) * 18446744073709551616 + 4833591929656451084) * 18446744073709551616 + 6369818709110840841) * 18446744073709551616 + 3485131061921525853) * 18446744073709551616 + 6927765396009075504) * 18446744073709551616 + 6767846315489253571) * 18446744073709551616 + 1825685269323200603) * 18446744073709551616 + 5272691656374455352) * 18446744073709551616 + 6730966494322908454) * 18446744073709551616 + 2762398807432904028) * 18446744073709551616 + 16143254844832770364) * 18446744073709551616 + 6658906688225336271) * 18446744073709551616 + 5213486374910835804) * 18446744073709551616 + 12410896391656459324) * 18446744073709551616 + 6567146403880524547) * 18446744073709551616 + 4349473696707987546) * 18446744073709551616 + 16374063776172617540) * 18446744073709551616 + 6631881249352342505) * 18446744073709551616 + 3196443340445596762) * 18446744073709551616 + 14064842582041267256) * 18446744073709551616 + 6615581537078924777) * 18446744073709551616 + 3231409863097983067) * 18446744073709551616 + 12630445825845849144) * 18446744073709551616 + 15404893307262096774) * 18446744073709551616 + 2331527671085549786) * 18446744073709551616 + 17022580885370376004) * 18446744073709551616 + 6560680718518213356) * 18446744073709551616 + 4060779206364118362) * 18446744073709551616 + 6920021260937899068) * 18446744073709551616 + 6523825638128507497) * 18446744073709551616 + 3520142844986407001) * 18446744073709551616 + 2527744587424473128) * 18446744073709551616 + 6489480741070099753) * 18446744073709551616 + 3194466246703922521) * 18446744073709551616 + 222041765876190264) * 18446744073709551616 + 15332835148972448067) * 18446744073709551616 + 1466379111408355417) * 18446744073709551616 + 7799206800210341700) * 18446744073709551616 + 15639937561008067750) * 18446744073709551616 + 2329666215043154264) * 18446744073709551616 + 14500562384111316028) * 18446744073709551616 + 6378830282404681804) * 18446744073709551616 + 4348309245107186775) * 18446744073709551616 + 7139428080410943560) * 18446744073709551616 + 15568737581795956713) * 18446744073709551616 + 4527394348960461396) * 18446744073709551616 + 9664961896462656306) * 18446744073709551616 + 6305906270365308832) * 18446744073709551616 + 5212779440432036951) * 18446744073709551616 + 4621914938927162912) * 18446744073709551616 + 6271593240942630630) * 18446744073709551616 + 4347806785450097750) * 18446744073709551616 + 7366858650026428716) * 18446744073709551616 + 6243713489436759657) * 18446744073709551616 + 3229896909338847318) * 18446744073709551616 + 2971344425652169788) * 18446744073709551616 + 6135644687932609798) * 18446744073709551616 + 3482802175907477589) * 18446744073709551616 + 14496195797765696568) * 18446744073709551616 + 6163506309793600873) * 18446744073709551616 + 5248181464247906388) * 18446744073709551616 + 16583473376297027884) * 18446744073709551616 + 6117612692254315683) * 18446744073709551616 + 1464940125478921299) * 18446744073709551616 + 17241136773163402800) * 18446744073709551616 + 6062742654903407616) * 18446744073709551616 + 1753007756698990675) * 18446744073709551616 + 17240995898236053052) * 18446744073709551616 + 6008712655661978572) * 18446744073709551616 + 4058594425100775507) * 18446744073709551616 + 12409760621939320352) * 18446744073709551616 + 6011241530795250496) * 18446744073709551616 + 2041023745271544914) * 18446744073709551616 + 16586848425896742724) * 18446744073709551616 + 5948191135628808847) * 18446744073709551616 + 4923116331823679698) * 18446744073709551616 + 2323947705993389600) * 18446744073709551616 + 5912162334698131948) * 18446744073709551616 + 5211170803284128035) * 18446744073709551616 + 7139420920297383473) * 18446744073709551616 + 11846191802180805414) * 18446744073709551616 + 2322840493507156782) * 18446744073709551616 + 2527965399415458092) * 18446744073709551616 + 3838797711493051683) * 18446744073709551616 + 2761061801090889923) * 18446744073709551616 + 12198492348868651308) * 18446744073709551616 + 4874650992403096294) * 18446744073709551616 + 2364265852947937361) * 18446744073709551616 + 2966961098421159477) * 18446744073709551616 + 14998716989506079683) * 18446744073709551616 + 4702711499353957666) * 18446744073709551616 + 11751106578618581004) * 18446744073709551616 + 5832813313884704300) * 18446744073709551616 + 4090193416341239202) * 18446744073709551616 + 9884358459602978353) * 18446744073709551616 + 2487711375364313248) * 18446744073709551616 + 2760882606458277200) * 18446744073709551616 + 6920980545775076132) * 18446744073709551616 + 14947240795586711622) * 18446744073709551616 + 3576533342935531075) * 18446744073709551616 + 14062015037901375028) * 18446744073709551616 + 5756489071417905088) * 18446744073709551616 + 1175350735694220622) * 18446744073709551616 + 3186511730571176245) * 18446744073709551616 + 13837645905302145894) * 18446744073709551616 + 4706057330144719138) * 18446744073709551616 + 441439763058020164) * 18446744073709551616 + 5705003337149992675) * 18446744073709551616 + 2675669332137034916) * 18446744073709551616 + 2966832867886147110) * 18446744073709551616 + 3810931828283952655) * 18446744073709551616 + 4955134142037375395) * 18446744073709551616 + 17021434820833323319) * 18446744073709551616 + 3794620432241205673) * 18446744073709551616 + 3225435216980752456) * 18446744073709551616 + 12194940239026741302) * 18446744073709551616 + 5638553248501747215) * 18446744073709551616 + 4948765744699291708) * 18446744073709551616 + 664057233934223661) * 18446744073709551616 + 2407504187231784227) * 18446744073709551616 + 3156214337899604813) * 18446744073709551616 + 16146334615773382961) * 18446744073709551616 + 11802013010514223430) * 18446744073709551616 + 2327674105939902118) * 18446744073709551616 + 14715703549170017845) * 18446744073709551616 + 5568192007733529903) * 18446744073709551616 + 4945986173593534011) * 18446744073709551616 + 16804703624032020780) * 18446744073709551616 + 3775760508165049539) * 18446744073709551616 + 2759760047968887980) * 18446744073709551616 + 16582710701369598747) * 18446744073709551616 + 3180408076561304681) * 18446744073709551616 + 3191334929638502856) * 18446744073709551616 + 2748778408556143409) * 18446744073709551616 + 3171400880476736553) * 18446744073709551616 + 3191933018925574060) * 18446744073709551616 + 14276867417278817063) * 18446744073709551616 + 3747869190209686380) * 18446744073709551616 + 4056557223196306507) * 18446744073709551616 + 5061283908948706869) * 18446744073709551616 + 11467888966891552675) * 18446744073709551616 + 2678448895301794891) * 18446744073709551616 + 10108412291873163592) * 18446744073709551616 + 5288149875114724009) * 18446744073709551616 + 4368396171220496683) * 18446744073709551616 + 11970648362673982525) * 18446744073709551616 + 5416766890598385737) * 18446744073709551616 + 3651479407692231243) * 18446744073709551616 + 441431529922560805) * 18446744073709551616 + 2657995879752157929) * 18446744073709551616 + 3551872452498369610) * 18446744073709551616 + 9667902827687200289) * 18446744073709551616 + 5342993499437482339) * 18446744073709551616 + 2860070653583889482) * 18446744073709551616 + 885179343239244104) * 18446744073709551616 + 5316847671863429539) * 18446744073709551616 + 3479347684104482889) * 18446744073709551616 + 9885763373135120684) * 18446744073709551616 + 5270948551980461190) * 18446744073709551616 + 2422661860152256307) * 18446744073709551616 + 16364721238083948356) * 18446744073709551616 + 13991639088713181993) * 18446744073709551616 + 3188590586869723718) * 18446744073709551616 + 441432681090026552) * 18446744073709551616 + 3101058503591936006) * 18446744073709551616 + 4487492016909201966) * 18446744073709551616 + 5053119072905012016) * 18446744073709551616 + 4604433952728172754) * 18446744073709551616 + 5785066431205621150) * 18446744073709551616 + 12409747702926731564) * 18446744073709551616 + 5135877390894280806) * 18446744073709551616 + 3622554501619129672) * 18446744073709551616 + 8018738603029439292) * 18446744073709551616 + 5188213050182217731) * 18446744073709551616 + 2614282650804370759) * 18446744073709551616 + 9888953056349889330) * 18446744073709551616 + 5026883906117584716) * 18446744073709551616 + 4089806387486993450) * 18446744073709551616 + 11970646026043679526) * 18446744073709551616 + 5053905502068557606) * 18446744073709551616 + 6361059871821083704) * 18446744073709551616 + 10108542296439276324) * 18446744073709551616 + 5102371973161860617) * 18446744073709551616 + 4521026046040552130) * 18446744073709551616 + 5061539944244871956) * 18446744073709551616 + 5072839089128228390) * 18446744073709551616 + 6360791659291034693) * 18446744073709551616 + 17021567861713144108) * 18446744073709551616 + 5027777656983143840) * 18446744073709551616 + 5279767138807067205) * 18446744073709551616 + 4622458136920631613) * 18446744073709551616 + 11576832974920952422) * 18446744073709551616 + 2325316752869444932) * 18446744073709551616 + 17021569085781222961) * 18446744073709551616 + 11584982554518039107) * 18446744073709551616 + 1460516789936932034) * 18446744073709551616 + 14501218242527528525) * 18446744073709551616 + 14025966552984076483) * 18446744073709551616 + 3541204904240682052) * 18446744073709551616 + 3625472120177437757) * 18446744073709551616 + 11568683335730473481) * 18446744073709551616 + 3188590636261847613) * 18446744073709551616 + 7358956073794930248) * 18446744073709551616 + 4917961872316056335) * 18446744073709551616 + 4918507201861793857) * 18446744073709551616 + 666870471855827244) * 18446744073709551616 + 4514355257986399558) * 18446744073709551616 + 2324983587941653827) * 18446744073709551616 + 14282111937688089168) * 18446744073709551616 + 4868184778581295948) * 18446744073709551616 + 4053953512890511776) * 18446744073709551616 + 5272661308620351030) * 18446744073709551616 + 3676668106654105731) * 18446744073709551616 + 4701937460052175421) * 18446744073709551616 + 2527719023716625464) * 18446744073709551616 + 3668518525983277030) * 18446744073709551616 + 4485134661831766573) * 18446744073709551616 + 5053112364501747272) * 18446744073709551616 + 4801761078416031689) * 18446744073709551616 + 4337747301641701442) * 18446744073709551616 + 7145013598874650152) * 18446744073709551616 + 4450458297717764963) * 18446744073709551616 + 2612706054115378346) * 18446744073709551616 + 14715584252720695614) * 18446744073709551616 + 4740368678832456102) * 18446744073709551616 + 3038106896690263480) * 18446744073709551616 + 9451428491657339688) * 18446744073709551616 + 4396379929244615052) * 18446744073709551616 + 4341867274788092993) * 18446744073709551616 + 4632023835737132868) * 18446744073709551616 + 4678182560905404425) * 18446744073709551616 + 3185072044641555520) * 18446744073709551616 + 12414243343897223996) * 18446744073709551616 + 4640480304940990514) * 18446744073709551616 + 5782638707348355135) * 18446744073709551616 + 14500920274876081729) * 18446744073709551616 + 2983107260337438563) * 18446744073709551616 + 2972168118971082303) * 18446744073709551616 + 2527714612845489212) * 18446744073709551616 + 4533220687621668227) * 18446744073709551616 + 2611736147364103230) * 18446744073709551616 + 10105583248386967870) * 18446744073709551616 + 4479177541536595433) * 18446744073709551616 + 3476152406314785065) * 18446744073709551616 + 4833556058087458356) * 18446744073709551616 + 4427689607911718188) * 18446744073709551616 + 4480321008729403807) * 18446744073709551616 + 16801871269245117990) * 18446744073709551616 + 2433668093935762592) * 18446744073709551616 + 3547851510315634748) * 18446744073709551616 + 3406053291983490120) * 18446744073709551616 + 4281865763683055427) * 18446744073709551616 + 3511023512207309879) * 18446744073709551616 + 2316042570112452936) * 18446744073709551616 + 13477369584137811712) * 18446744073709551616 + 2646684227468868666) * 18446744073709551616 + 12191304527608646728) * 18446744073709551616 + 4236827555349412914) * 18446744073709551616 + 5781512807370213819) * 18446744073709551616 + 5494033569493380156) * 18446744073709551616 + 4083701261309620710) * 18446744073709551616 + 2752198710204440632) * 18446744073709551616 + 230306605466116149) * 18446744073709551616 + 4305497025498069935) * 18446744073709551616 + 4952706467805022267) * 18446744073709551616 + 10105578712968192048) * 18446744073709551616 + 12170450443261651171) * 18446744073709551616 + 1457913199913093175) * 18446744073709551616 + 13848634216322649924) * 18446744073709551616 + 4263864564682210028) * 18446744073709551616 + 4484120920875155002) * 18446744073709551616 + 9884478168669668896) * 18446744073709551616 + 4045131529324210307) * 18446744073709551616 + 1457599768234313786) * 18446744073709551616 + 3188049410449336620) * 18446744073709551616 + 4008256693208365484) * 18446744073709551616 + 4555826675466385465) * 18446744073709551616 + 5278000137484437811) * 18446744073709551616 + 4100858657614116934) * 18446744073709551616 + 3726876196540391480) * 18446744073709551616 + 7148118757199717147) * 18446744073709551616 + 12791096127425657007) * 18446744073709551616 + 4915868350741760056) * 18446744073709551616 + 7799168578891566152) * 18446744073709551616 + 4047676369338939407) * 18446744073709551616 + 4915692428870633655) * 18446744073709551616 + 14501229787667220786) * 18446744073709551616 + 4010789958083753824) * 18446744073709551616 + 592029032572010422) * 18446744073709551616 + 14715994108203575615) * 18446744073709551616 + 3965761655856641737) * 18446744073709551616 + 3257977389952938934) * 18446744073709551616 + 9666880006876726067) * 18446744073709551616 + 3919019196496422947) * 18446744073709551616 + 1456422169736134070) * 18446744073709551616 + 15681098255564843) * 18446744073709551616 + 3882145990601946528) * 18446744073709551616 + 627322305662370995) * 18446744073709551616 + 5497391065595070782) * 18446744073709551616 + 2884886172986388614) * 18446744073709551616 + 4480947627151597109) * 18446744073709551616 + 8238408944716170824) * 18446744073709551616 + 3828984041987126022) * 18446744073709551616 + 4338377338720038962) * 18446744073709551616 + 16806360987655790632) * 18446744073709551616 + 3801069098156176527) * 18446744073709551616 + 4950349063027177649) * 18446744073709551616 + 16804673799829571884) * 18446744073709551616 + 3559617975507890022) * 18446744073709551616 + 2320585438089190708) * 18446744073709551616 + 3626580827303905608) * 18446744073709551616 + 3738067622949303238) * 18446744073709551616 + 3797487866400354355) * 18446744073709551616 + 12195804442413720344) * 18446744073709551616 + 3698106424791151372) * 18446744073709551616 + 4481904305301438002) * 18446744073709551616 + 12191710011301463593) * 18446744073709551616 + 3631625545475502307) * 18446744073709551616 + 3832848181750862898) * 18446744073709551616 + 5500216948185771068) * 18446744073709551616 + 3602932692922151372) * 18446744073709551616 + 4049203624566930479) * 18446744073709551616 + 2527840382305266744) * 18446744073709551616 + 12774810706758086982) * 18446744073709551616 + 3613969516578684464) * 18446744073709551616 + 14065357101135372360) * 18446744073709551616 + 3532577138436747427) * 18446744073709551616 + 3472493394778275888) * 18446744073709551616 + 10542979982117850168) * 18446744073709551616 + 12054214424288833571) * 18446744073709551616 + 5561949105428829231) * 18446744073709551616 + 14292225783113945680) * 18446744073709551616 + 12641397649522077513) * 18446744073709551616 + 4511631749583090351) * 18446744073709551616 + 2750062363408107040) * 18446744073709551616 + 3386787935217921760) * 18446744073709551616 + 3652067613774715182) * 18446744073709551616 + 10542976958468049976) * 18446744073709551616 + 3110098562080188425) * 18446744073709551616 + 3614993331387582510) * 18446744073709551616 + 11533769851641106244) * 18446744073709551616 + 11352510515499903465) * 18446744073709551616 + 4479156616971235878) * 18446744073709551616 + 233665476149166898) * 18446744073709551616 + 3341716202129010226) * 18446744073709551616 + 6065792655156464681) * 18446744073709551616 + 14284337636983611464) * 18446744073709551616 + 3305699480027538915) * 18446744073709551616 + 4336333191946326061) * 18446744073709551616 + 10323549608842340674) * 18446744073709551616 + 3092070965135681481) * 18446744073709551616 + 3613720053949871652) * 18446744073709551616 + 11759511468048728081) * 18446744073709551616 + 3253367129374205862) * 18446744073709551616 + 3469819158965793837) * 18446744073709551616 + 11308405489454920) * 18446744073709551616 + 3217325145680783750) * 18446744073709551616 + 4334475103172569128) * 18446744073709551616 + 5274884533736948528) * 18446744073709551616 + 1711407630872780137) * 18446744073709551616 + 3182971023667051819) * 18446744073709551616 + 16806356052553214252) * 18446744073709551616 + 3136261447118265606) * 18446744073709551616 + 2318020358914068523) * 18446744073709551616 + 1100051403028220221) * 18446744073709551616 + 11306616901180664166) * 18446744073709551616 + 3614849166523901476) * 18446744073709551616 + 441399420855667774) * 18446744073709551616 + 3037169550264117778) * 18446744073709551616 + 5776411073117437481) * 18446744073709551616 + 12409714442439043372) * 18446744073709551616 + 2983140150171281190) * 18446744073709551616 + 2747695089026344489) * 18446744073709551616 + 3405892350657489224) * 18446744073709551616 + 2938948576194865289) * 18446744073709551616 + 3614254356519854120) * 18446744073709551616 + 2532192949608378180) * 18446744073709551616 + 2867728805722466185) * 18446744073709551616 + 3181624143317974567) * 18446744073709551616 + 2752293684667334706) * 18446744073709551616 + 2810278220388640463) * 18446744073709551616 + 4910801822333810844) * 18446744073709551616 + 12190160550980112200) * 18446744073709551616 + 2748950756718814700) * 18446744073709551616 + 4079356553940313637) * 18446744073709551616 + 11975112706432003128) * 18446744073709551616 + 2686746982029075718) * 18446744073709551616 + 4477953678183973924) * 18446744073709551616 + 12409835663504213554) * 18446744073709551616 + 2589363227544461740) * 18446744073709551616 + 4044383369571152669) * 18446744073709551616 + 14496274013612434219) * 18446744073709551616 + 2622842778297574464) * 18446744073709551616 + 3828847196146251808) * 18446744073709551616 + 7583388773331403581) * 18446744073709551616 + 2603126918728524783) * 18446744073709551616 + 4909535167672760351) * 18446744073709551616 + 12193248228184795437) * 18446744073709551616 + 11225552035895515363) * 18446744073709551616 + 3681766547730409251) * 18446744073709551616 + 13850578349826736147) * 18446744073709551616 + 2550771440364299072) * 18446744073709551616 + 2964264966611680540) * 18446744073709551616 + 2747234196817891140) * 18446744073709551616 + 2453397618530525833) * 18446744073709551616 + 3179618565253117218) * 18446744073709551616 + 7361448215093970464) * 18446744073709551616 + 1900586221947920960) * 18446744073709551616 + 2963983474438716958) * 18446744073709551616 + 9885713345336099633) * 18446744073709551616 + 2440997322479509935) * 18446744073709551616 + 4909359245812316192) * 18446744073709551616 + 12193249877452228909) * 18446744073709551616 + 2002180003872578115) * 18446744073709551616 + 3681731363356223265) * 18446744073709551616 + 4627203564192727059) * 18446744073709551616 + 2119273619365109961) * 18446744073709551616 + 4404706442549276957) * 18446744073709551616 + 5053074594691313476) * 18446744073709551616 + 2327302315833827337) * 18446744073709551616 + 4691951656251044383) * 18446744073709551616 + 16582283241006276649) * 18446744073709551616 + 2287860632625880972) * 18446744073709551616 + 5196991509077703711) * 18446744073709551616 + 2971846228169262624) * 18446744073709551616 + 2234682749274300114) * 18446744073709551616 + 5773244479440697374) * 18446744073709551616 + 7580997335541237325) * 18446744073709551616 + 2172492168925550880) * 18446744073709551616 + 3827461673993785373) * 18446744073709551616 + 12629251743127791946) * 18446744073709551616 + 2110290593413209353) * 18446744073709551616 + 3899247778748115223) * 18446744073709551616 + 2532461977467134002) * 18446744073709551616 + 2053661343416097868) * 18446744073709551616 + 4583516777950754844) * 18446744073709551616 + 5277968251645331763) * 18446744073709551616 + 2011188305960115043) * 18446744073709551616 + 4547126230840980249) * 18446744073709551616 + 228303295135572031) * 18446744073709551616 + 11024873016465267360) * 18446744073709551616 + 3141859042383631131) * 18446744073709551616 + 9227624300030935082) * 18446744073709551616 + 1957162699396487910) * 18446744073709551616 + 4403049499910873114) * 18446744073709551616 + 10323405298023943224) * 18446744073709551616 + 1885086409214794223) * 18446744073709551616 + 4907177879037296153) * 18446744073709551616 + 10104979603716654641) * 18446744073709551616 + 1812176689470380271) * 18446744073709551616 + 4906896335324130328) * 18446744073709551616 + 9235220865125732164) * 18446744073709551616 + 1741828831770974185) * 18446744073709551616 + 3609574817573256727) * 18446744073709551616 + 9664750089542266692) * 18446744073709551616 + 1678778433228510979) * 18446744073709551616 + 3068375506231246613) * 18446744073709551616 + 880612233985583411) * 18446744073709551616 + 9856459307811082982) * 18446744073709551616 + 4544174024728914699) * 18446744073709551616 + 7360861763010872864) * 18446744073709551616 + 1650051980357371046) * 18446744073709551616 + 2312250039787003659) * 18446744073709551616 + 4835467709120791316) * 18446744073709551616 + 1634605001093253158) * 18446744073709551616 + 2415097219435937037) * 18446744073709551616 + 4836596770224481045) * 18446744073709551616 + 298104086976304495) * 18446744073709551616 + 4905946357237894422) * 18446744073709551616 + 2967051958165161535) * 18446744073709551616 + 10351028498452550310) * 18446744073709551616 + 3717130142334986645) * 18446744073709551616 + 11972694566316279329) * 18446744073709551616 + 9513326532119040675) * 18446744073709551616 + 4544065173113221397) * 18446744073709551616 + 16369201198560289575) * 18446744073709551616 + 1027705878324644611) * 18446744073709551616 + 1947810227634246677) * 18446744073709551616 + 10323821476177079358) * 18446744073709551616 + 10441951496944718537) * 18446744073709551616 + 3569253533281233939) * 18446744073709551616 + 11980439801528550961) * 18446744073709551616 + 938484898164312038) * 18446744073709551616 + 2378998053651622421) * 18446744073709551616 + 2314310413825928249) * 18446744073709551616 + 1498634970509840361) * 18446744073709551616 + 3713333536982903827) * 18446744073709551616 + 9671218954953877035) * 18446744073709551616 + 776350900110296006) * 18446744073709551616 + 2311648667175496468) * 18446744073709551616 + 6926403912601938220) * 18446744073709551616 + 767343697097397315) * 18446744073709551616 + 3032100435747486995) * 18446744073709551616 + 16806329664272574765) * 18446744073709551616 + 1407704820361270086) * 18446744073709551616 + 4328845635412699015) * 18446744073709551616 + 5053464594095407921) * 18446744073709551616 + 1072744062347052739) * 18446744073709551616 + 1446500163331969042) * 18446744073709551616 + 14935082795269262393) * 18446744073709551616 + 1327498177690963721) * 18446744073709551616 + 4400660286771114887) * 18446744073709551616 + 2967171942363301441) * 18446744073709551616 + 1172685289570896870) * 18446744073709551616 + 3101403611199316230) * 18446744073709551616 + 9664744468285342519) * 18446744073709551616 + 1270915656198525315) * 18446744073709551616 + 3103370650564372361) * 18446744073709551616 + 2532730682817446676) * 18446744073709551616 + 1220269962539831468) * 18446744073709551616 + 4472222054705676048) * 18446744073709551616 + 7363815875885106720) * 18446744073709551616 + 1171849660145666627) * 18446744073709551616 + 1947352826706546704) * 18446744073709551616 + 1100303204275440703) * 18446744073709551616 + 1129345843061067625) * 18446744073709551616 + 4832161460377957135) * 18446744073709551616 + 662459506005076268) * 18446744073709551616 + 1073619291909066406) * 18446744073709551616 + 3822366596910163722) * 18446744073709551616 + 443048511614101024) * 18446744073709551616 + 1045753267553766979) * 18446744073709551616 + 4471550147851135501) * 18446744073709551616 + 16368061417268298517) * 18446744073709551616 + 982651192218783087) * 18446744073709551616 + 5444024315952448525) * 18446744073709551616 + 7803345400543128639) * 18446744073709551616 + 940189149879078089) * 18446744073709551616 + 5263768193549811596) * 18446744073709551616 + 7583653068731590972) * 18446744073709551616 + 903309328662006857) * 18446744073709551616 + 3534245093916093579) * 18446744073709551616 + 14285290363865663008) * 18446744073709551616 + 856597673882618339) * 18446744073709551616 + 1984331627433761030) * 18446744073709551616 + 221815064108957732) * 18446744073709551616 + 824810241023249135) * 18446744073709551616 + 5011045426557373195) * 18446744073709551616 + 3189405108333636665) * 18446744073709551616 + 778059003825195593) * 18446744073709551616 + 4866747700202782346) * 18446744073709551616 + 9887523691355826477) * 18446744073709551616 + 9640284901614488198) * 18446744073709551616 + 4830785971249624842) * 18446744073709551616 + 2752554818979096107) * 18446744073709551616 + 9927668650052486630) * 18446744073709551616 + 2379525819038125321) * 18446744073709551616 + 9460806501649695551) * 18446744073709551616 + 9881810217421179203) * 18446744073709551616 + 3677509268531254536) * 18446744073709551616 + 16362713045522755403) * 18446744073709551616 + 616787576501831756) * 18446744073709551616 + 5406620019067731719) * 18446744073709551616 + 17021644840318249291) * 18446744073709551616 + 543038929184425801) * 18446744073709551616 + 3965183296061123971) * 18446744073709551616 + 660910831470822978) * 18446744073709551616 + 479139707616101990) * 18446744073709551616 + 3892876112868815366) * 18446744073709551616 + 444173999304721958) * 18446744073709551616 + 405397657368790368) * 18446744073709551616 + 3964645630548126469) * 18446744073709551616 + 11827309778882372) * 18446744073709551616 + 336713360910910572) * 18446744073709551616 + 4036431701032384260) * 18446744073709551616 + 662877870171081004) * 18446744073709551616 + 262966912616956774) * 18446744073709551616 + 3675858871414826755) * 18446744073709551616 + 441637425861804095) * 18446744073709551616 + 189211668229849696) * 18446744073709551616 + 3099110029867884290) * 18446744073709551616 + 7601951529356351) * 18446744073709551616 + 9325892155869757897) * 18446744073709551616 + 4540095953080234753) * 18446744073709551616 + 7578715161725314623) * 18446744073709551616 + 9279165107927220486) * 18446744073709551616 + 3134758397980057984) * 18446744073709551616 + 2747197023588516663) * 18446744073709551616 + 63950898080710819) * 18446744073709551616 + 2810390336652909312) * 18446744073709551616 + 4833769925711495231) 17 6 13 10 1 7
def s29Data : (Nat → Nat × Nat) := fun i => decodeNode 10 23 (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((150576 * 18446744073709551616 + 15319100549723329121) * 18446744073709551616 + 9197690490366270100) * 18446744073709551616 + 14565882630178416704) * 18446744073709551616 + 2220418826799946047) * 18446744073709551616 + 9233070938527379849) * 18446744073709551616 + 14466850094108270986) * 18446744073709551616 + 5530429796714098853) * 18446744073709551616 + 457196058989283677) * 18446744073709551616 + 2851526284198320330) * 18446744073709551616 + 5272752646332625138) * 18446744073709551616 + 5713348963429071047) * 18446744073709551616 + 10552585270876064172) * 18446744073709551616 + 4364859372445430346) * 18446744073709551616 + 1838757288633534225) * 18446744073709551616 + 16882627024223854652) * 18446744073709551616 + 10070208276264522849) * 18446744073709551616 + 16436102104607068147) * 18446744073709551616 + 1017730598210380926) * 18446744073709551616 + 9230405770610696643) * 18446744073709551616 + 16470446455615619854) * 18446744073709551616 + 2226072606475058060) * 18446744073709551616 + 5545902522390037468) * 18446744073709551616 + 218320710542609438) * 18446744073709551616 + 550630064085343880) * 18446744073709551616 + 16839277660594217204) * 18446744073709551616 + 5130137698296732790) * 18446744073709551616 + 2033621592986116320) * 18446744073709551616 + 12745679946559296198) * 18446744073709551616 + 17980496074839409816) * 18446744073709551616 + 4003498232118303805) * 18446744073709551616 + 1276315036377384648) * 18446744073709551616 + 75878474708295222) * 18446744073709551616 + 2542400593173357745) * 18446744073709551616 + 12538596804797035911) * 18446744073709551616 + 10140287877936722604) * 18446744073709551616 + 4063181830062399882) * 18446744073709551616 + 3572220921918261516) * 18446744073709551616 + 4094361350626557988) * 18446744073709551616 + 6812900283441569865) * 18446744073709551616 + 9995900749646924514) * 18446744073709551616 + 5500501076969138259) * 18446744073709551616 + 1330995713039622594) * 18446744073709551616 + 10129375225340109387) * 18446744073709551616 + 1460472672645304536) * 18446744073709551616 + 8115808347236663940) * 18446744073709551616 + 3734900685289869843) * 18446744073709551616 + 13948250879796151904) * 18446744073709551616 + 10232285098257029315) * 18446744073709551616 + 9506402855977521046) * 18446744073709551616 + 2026338478615728244) * 18446744073709551616 + 12749946943926579971) * 18446744073709551616 + 11955094467524818460) * 18446744073709551616 + 2010373686882234032) * 18446744073709551616 + 16198711468496241444) * 18446744073709551616 + 7360500323972225174) * 18446744073709551616 + 16362753205082849328) * 18446744073709551616 + 12867489343334433795) * 18446744073709551616 + 5010258206375941670) * 18446744073709551616 + 3543163783744114862) * 18446744073709551616 + 1819836883844589701) * 18446744073709551616 + 7139132042579904053) * 18446744073709551616 + 3105368650353781529) * 18446744073709551616 + 2978678028697388368) * 18446744073709551616 + 435336352171567658) * 18446744073709551616 + 10225720410701977) * 18446744073709551616 + 5662100710161200081) * 18446744073709551616 + 744816961924442462) * 18446744073709551616 + 9822954387575247176) * 18446744073709551616 + 3630623011018639626) * 18446744073709551616 + 3789238303562666584) * 18446744073709551616 + 5771552726495871124) * 18446744073709551616 + 15167320373131872742) * 18446744073709551616 + 2167300408716324942) * 18446744073709551616 + 1765582893577835218) * 18446744073709551616 + 7864838394143683347) * 18446744073709551616 + 10621213221719133617) * 18446744073709551616 + 2349271799542563432) * 18446744073709551616 + 7351231716869314195) * 18446744073709551616 + 2966788363837544656) * 18446744073709551616 + 10808886681109942760) * 18446744073709551616 + 9556646420596134502) * 18446744073709551616 + 4333806961368821907) * 18446744073709551616 + 1819776146557183908) * 18446744073709551616 + 9966194497502186552) * 18446744073709551616 + 2597644904494566937) * 18446744073709551616 + 11609422504590247010) * 18446744073709551616 + 5514872337753060386) * 18446744073709551616 + 14749364960556048833) * 18446744073709551616 + 1325204136335263759) * 18446744073709551616 + 5228706728721654366) * 18446744073709551616 + 9818745714260427020) * 18446744073709551616 + 14159904266799649608) * 18446744073709551616 + 4832380542582285472) * 18446744073709551616 + 4611972441221693539) * 18446744073709551616 + 4755319637385742310) * 18446744073709551616 + 2778664036530416703) * 18446744073709551616 + 4400154696891262081) * 18446744073709551616 + 17323381718673502612) * 18446744073709551616 + 1109618470269500605) * 18446744073709551616 + 1187061791395594724) * 18446744073709551616 + 14214428114322498575) * 18446744073709551616 + 20299210251025680) * 18446744073709551616 + 8530364068086798729) * 18446744073709551616 + 264321527265496707) * 18446744073709551616 + 3755197934878920819) * 18446744073709551616 + 7043883339761895459) * 18446744073709551616 + 11012223792122323752) * 18446744073709551616 + 2073388906700632649) * 18446744073709551616 + 16205080665403196299) * 18446744073709551616 + 1118887342177336860) * 18446744073709551616 + 5942561988704029056) * 18446744073709551616 + 16312919401039104397) * 18446744073709551616 + 506980472832924568) * 18446744073709551616 + 8950663210503088348) * 18446744073709551616 + 279706988377540998) * 18446744073709551616 + 16801256105691505824) * 18446744073709551616 + 3764182902442086403) * 18446744073709551616 + 2423473724831630937) * 18446744073709551616 + 2885838983879234610) * 18446744073709551616 + 3533184279486448513) * 18446744073709551616 + 10459543211646273442) * 18446744073709551616 + 895169697488318896) * 18446744073709551616 + 17321769271800643977) * 18446744073709551616 + 9791690966860962828) * 18446744073709551616 + 5277964305494516940) * 18446744073709551616 + 7082307082501851527) * 18446744073709551616 + 219288823939337228) * 18446744073709551616 + 5194858705902952542) * 18446744073709551616 + 5350483697423951362) * 18446744073709551616 + 17298965947126370116) * 18446744073709551616 + 1680544349762116937) * 18446744073709551616 + 11005270067744441064) * 18446744073709551616 + 14755430185782230807) * 18446744073709551616 + 4646077095768555832) * 18446744073709551616 + 13402872418473797639) * 18446744073709551616 + 9640282705275393670) * 18446744073709551616 + 10388974004399587504) * 18446744073709551616 + 126490334556049669) * 18446744073709551616 + 8076232726947423400) * 18446744073709551616 + 3076275569952860771) * 18446744073709551616 + 4706587077075862817) * 18446744073709551616 + 10090968418969618472) * 18446744073709551616 + 12752031825185117153) * 18446744073709551616 + 4982708011857679120) * 18446744073709551616 + 733053284641155072) * 18446744073709551616 + 13857710333940171069) * 18446744073709551616 + 2864986792765299721) * 18446744073709551616 + 14281498811240487152) * 18446744073709551616 + 5490310812767694024) * 18446744073709551616 + 170173633646430540) * 18446744073709551616 + 4040439812309448778) * 18446744073709551616 + 1774581416863206018) * 18446744073709551616 + 5518040417478182450) * 18446744073709551616 + 1300504706994685953) * 18446744073709551616 + 10416827660926845484) * 18446744073709551616 + 10665720274453795089) * 18446744073709551616 + 2641397573251891616) * 18446744073709551616 + 9367769809250548689) * 18446744073709551616 + 283749350336696268) * 18446744073709551616 + 10384879216460734582) * 18446744073709551616 + 17618342083894497027) * 18446744073709551616 + 12687774021938208400) * 18446744073709551616 + 1991985453504425619) * 18446744073709551616 + 1215168713554084723) * 18446744073709551616 + 2163666518068731930) * 18446744073709551616 + 13623447566752060368) * 18446744073709551616 + 15332964155904972706) * 18446744073709551616 + 471820286730312265) * 18446744073709551616 + 4625894046811021513) * 18446744073709551616 + 9728217526338526982) * 18446744073709551616 + 5055867406704488672) * 18446744073709551616 + 3551722048267011367) * 18446744073709551616 + 9334357303548708390) * 18446744073709551616 + 2309297984401653807) * 18446744073709551616 + 8800137865653462977) * 18446744073709551616 + 8812140339227125310) * 18446744073709551616 + 850164481768304434) * 18446744073709551616 + 4637850275045417323) * 18446744073709551616 + 1009606391722100747) * 18446744073709551616 + 898492577180508608) * 18446744073709551616 + 6224643930152063953) * 18446744073709551616 + 186367243074800210) * 18446744073709551616 + 7211557094935832658) * 18446744073709551616 + 17600244944977628290) * 18446744073709551616 + 9447009129421439060) * 18446744073709551616 + 1333144815501592579) * 18446744073709551616 + 8110988843601412675) * 18446744073709551616 + 1478412307043094545) * 18446744073709551616 + 1798100163840111680) * 18446744073709551616 + 9595377546669724436) * 18446744073709551616 + 9520654728183681072) * 18446744073709551616 + 17879291964843696257) * 18446744073709551616 + 16753666652473007107) * 18446744073709551616 + 16156390710873915468) * 18446744073709551616 + 2234040762051360037) * 18446744073709551616 + 9289962866723652492) * 18446744073709551616 + 4397510430703289372) * 18446744073709551616 + 3530883688301717632) * 18446744073709551616 + 15785681525603003452) * 18446744073709551616 + 491591706974624513) * 18446744073709551616 + 9238893844280934611) * 18446744073709551616 + 1009268775042043142) * 18446744073709551616 + 10122980461301596392) * 18446744073709551616 + 3829467495840926478) * 18446744073709551616 + 113897323586782802) * 18446744073709551616 + 8938700608467734578) * 18446744073709551616 + 279333154916402305) * 18446744073709551616 + 10926298984201196142) * 18446744073709551616 + 875048632299565202) * 18446744073709551616 + 13862082267607974276) * 18446744073709551616 + 10809448526733539851) * 18446744073709551616 + 2643637384870912784) * 18446744073709551616 + 6396238143078618654) * 18446744073709551616 + 9415962516432358016) * 18446744073709551616 + 12111721051424325713) * 18446744073709551616 + 9781997675489828610) * 18446744073709551616 + 9669515425281087616) * 18446744073709551616 + 1475527178778070309) * 18446744073709551616 + 9266167783440777807) * 18446744073709551616 + 4901209901443119122) * 18446744073709551616 + 5300776974124894144) * 18446744073709551616 + 10486633002065603640) * 18446744073709551616 + 311408117984792881) * 18446744073709551616 + 5196646615127490672) * 18446744073709551616 + 14934192722396400899) * 18446744073709551616 + 5934062763412101464) * 18446744073709551616 + 1887729748526787537) * 18446744073709551616 + 4667452155121763072) * 18446744073709551616 + 4325211631255668758) * 18446744073709551616 + 14087308042460203712) * 18446744073709551616 + 12686500938232536720) * 18446744073709551616 + 334660593063563923) * 18446744073709551616 + 1163377449116565651) * 18446744073709551616 + 2198080132311963140) * 18446744073709551616 + 9290936556083803200) * 18446744073709551616 + 2416146303714100764) * 18446744073709551616 + 74651350866461721) * 18446744073709551616 + 290511210216124448) * 18446744073709551616 + 7376967429190161665) * 18446744073709551616 + 227152531703467088) * 18446744073709551616 + 610844744154619271) * 18446744073709551616 + 13851261285193777379) * 18446744073709551616 + 4540161275266405382) * 18446744073709551616 + 8800047707568310208) * 18446744073709551616 + 3678878377814575423) * 18446744073709551616 + 113265104325445170) * 18446744073709551616 + 1732869839489769520) * 18446744073709551616 + 15042130093105430017) * 18446744073709551616 + 9679927801972922680) * 18446744073709551616 + 878571467975963796) * 18446744073709551616 + 24248082573230424) * 18446744073709551616 + 9080014292121665546) * 18446744073709551616 + 10705079580100283584) * 18446744073709551616 + 6095904297294320224) * 18446744073709551616 + 190470620213414451) * 18446744073709551616 + 3464399236706664537) * 18446744073709551616 + 2882458015285937666) * 18446744073709551616 + 3529701025965982592) * 18446744073709551616 + 1209603672204395295) * 18446744073709551616 + 9261150161376510488) * 18446744073709551616 + 14412698961659990032) * 18446744073709551616 + 7611119459796884352) * 18446744073709551616 + 9453901169740090452) * 18446744073709551616 + 295161736728677865) * 18446744073709551616 + 6925358925753745516) * 18446744073709551616 + 5404557622910188547) * 18446744073709551616 + 7045889053757876576) * 18446744073709551616 + 1896226775369804087) * 18446744073709551616 + 59221902353498930) * 18446744073709551616 + 5766406461710655513) * 18446744073709551616 + 10340320935506490112) * 18446744073709551616 + 14727898436573802808) * 18446744073709551616 + 460035716741601295) * 18446744073709551616 + 9236913073920540864) * 18446744073709551616 + 6197376021331783686) * 18446744073709551616 + 17600077822948478528) * 18446744073709551616 + 2746070187378774638) * 18446744073709551616 + 82415003393066130) * 18446744073709551616 + 13837529620276953123) * 18446744073709551616 + 1837545798473895425) * 18446744073709551616 + 1766539363312993264) * 18446744073709551616 + 578395961701703701) * 18446744073709551616 + 9241429318469288192) * 18446744073709551616 + 7782917383950430213) * 18446744073709551616 + 2801250292980815488) * 18446744073709551616 + 2966746557291990236) * 18446744073709551616 + 79261603663447140) * 18446744073709551616 + 16143372492051677219) * 18446744073709551616 + 1513286612417575936) i
def s29Tags := dagTraceTags s29Mask 64 (dagTagBases s29StockWords (((((7290706645448270 * 18446744073709551616 + 454998785685050013) * 18446744073709551616 + 1850529797029667186) * 18446744073709551616 + 7193670492996437735) * 18446744073709551616 + 15900681500363095019) * 18446744073709551616 + 12837507369989987608) (((((1304322416159710778 * 18446744073709551616 + 1104366921639112919) * 18446744073709551616 + 2156915326371883127) * 18446744073709551616 + 16426140740556101615) * 18446744073709551616 + 18207694538864521211) * 18446744073709551616 + 17491977653630427064) 64) 10 s29Data
def s29States := dagTrace s29Mask s29StockWords 10 s29Data
def s29Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 3, 5, 4, 6] 0 i.val)
def s29Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 3, 5, 4, 6] 0 i.val)
def s29MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [0, 2]), s29Move0Map, s29Move0Inverse)]
def s29Moves := dagMoves s29MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Autos : DagMovesOK s29Mask s29Goal 128 s29Moves := dagMovesOfCheck (by decide +kernel)
def s29Check := dagCheckNode s29Mask s29Goal s29Chart (dagKnownCloses s29Goal s29Cuts) 805 s29States s29Moves s29Links s29Sample s29Tags
def s29RootAt (token : Nat) : Bool :=
  let s := rootState s29StockWords 10 token
  !dagAllowedRoot s29Witnesses s.2.1 || dagLocal s29Mask s29Goal s29Chart (dagKnownCloses s29Goal s29Cuts) s ||
  dagRef 805 s29States s29Moves s29Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29RootBlock0 : treeBlock 0 64 s29RootAt = true := by decide +kernel
theorem s29Roots : dagCheckRoots s29Mask s29Goal s29Chart (dagKnownCloses s29Goal s29Cuts) s29Witnesses (dagRef 805 s29States s29Moves s29Links 0) s29StockWords 10 = true := s29RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block0 : treeBlock 0 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block16 : treeBlock 16 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block32 : treeBlock 32 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block48 : treeBlock 48 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block64 : treeBlock 64 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block80 : treeBlock 80 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block96 : treeBlock 96 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block112 : treeBlock 112 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block128 : treeBlock 128 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block144 : treeBlock 144 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block160 : treeBlock 160 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block176 : treeBlock 176 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block192 : treeBlock 192 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block208 : treeBlock 208 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block224 : treeBlock 224 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block240 : treeBlock 240 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block256 : treeBlock 256 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block272 : treeBlock 272 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block288 : treeBlock 288 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block304 : treeBlock 304 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block320 : treeBlock 320 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block336 : treeBlock 336 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block352 : treeBlock 352 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block368 : treeBlock 368 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block384 : treeBlock 384 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block400 : treeBlock 400 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block416 : treeBlock 416 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block432 : treeBlock 432 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block448 : treeBlock 448 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block464 : treeBlock 464 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block480 : treeBlock 480 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block496 : treeBlock 496 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block512 : treeBlock 512 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block528 : treeBlock 528 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block544 : treeBlock 544 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block560 : treeBlock 560 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block576 : treeBlock 576 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block592 : treeBlock 592 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block608 : treeBlock 608 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block624 : treeBlock 624 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block640 : treeBlock 640 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block656 : treeBlock 656 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block672 : treeBlock 672 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block688 : treeBlock 688 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block704 : treeBlock 704 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block720 : treeBlock 720 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block736 : treeBlock 736 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block752 : treeBlock 752 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block768 : treeBlock 768 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block784 : treeBlock 784 16 s29Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Block800 : treeBlock 800 5 s29Check = true := by decide +kernel
theorem s29Blocks : treeBlock 0 805 s29Check = true := (@treeBlock_merge 0 400 405 s29Check (@treeBlock_merge 0 192 208 s29Check (@treeBlock_merge 0 96 96 s29Check (@treeBlock_merge 0 48 48 s29Check (@treeBlock_merge 0 16 32 s29Check s29Block0 (@treeBlock_merge 16 16 16 s29Check s29Block16 s29Block32)) (@treeBlock_merge 48 16 32 s29Check s29Block48 (@treeBlock_merge 64 16 16 s29Check s29Block64 s29Block80))) (@treeBlock_merge 96 48 48 s29Check (@treeBlock_merge 96 16 32 s29Check s29Block96 (@treeBlock_merge 112 16 16 s29Check s29Block112 s29Block128)) (@treeBlock_merge 144 16 32 s29Check s29Block144 (@treeBlock_merge 160 16 16 s29Check s29Block160 s29Block176)))) (@treeBlock_merge 192 96 112 s29Check (@treeBlock_merge 192 48 48 s29Check (@treeBlock_merge 192 16 32 s29Check s29Block192 (@treeBlock_merge 208 16 16 s29Check s29Block208 s29Block224)) (@treeBlock_merge 240 16 32 s29Check s29Block240 (@treeBlock_merge 256 16 16 s29Check s29Block256 s29Block272))) (@treeBlock_merge 288 48 64 s29Check (@treeBlock_merge 288 16 32 s29Check s29Block288 (@treeBlock_merge 304 16 16 s29Check s29Block304 s29Block320)) (@treeBlock_merge 336 32 32 s29Check (@treeBlock_merge 336 16 16 s29Check s29Block336 s29Block352) (@treeBlock_merge 368 16 16 s29Check s29Block368 s29Block384))))) (@treeBlock_merge 400 208 197 s29Check (@treeBlock_merge 400 96 112 s29Check (@treeBlock_merge 400 48 48 s29Check (@treeBlock_merge 400 16 32 s29Check s29Block400 (@treeBlock_merge 416 16 16 s29Check s29Block416 s29Block432)) (@treeBlock_merge 448 16 32 s29Check s29Block448 (@treeBlock_merge 464 16 16 s29Check s29Block464 s29Block480))) (@treeBlock_merge 496 48 64 s29Check (@treeBlock_merge 496 16 32 s29Check s29Block496 (@treeBlock_merge 512 16 16 s29Check s29Block512 s29Block528)) (@treeBlock_merge 544 32 32 s29Check (@treeBlock_merge 544 16 16 s29Check s29Block544 s29Block560) (@treeBlock_merge 576 16 16 s29Check s29Block576 s29Block592)))) (@treeBlock_merge 608 96 101 s29Check (@treeBlock_merge 608 48 48 s29Check (@treeBlock_merge 608 16 32 s29Check s29Block608 (@treeBlock_merge 624 16 16 s29Check s29Block624 s29Block640)) (@treeBlock_merge 656 16 32 s29Check s29Block656 (@treeBlock_merge 672 16 16 s29Check s29Block672 s29Block688))) (@treeBlock_merge 704 48 53 s29Check (@treeBlock_merge 704 16 32 s29Check s29Block704 (@treeBlock_merge 720 16 16 s29Check s29Block720 s29Block736)) (@treeBlock_merge 752 32 21 s29Check (@treeBlock_merge 752 16 16 s29Check s29Block752 s29Block768) (@treeBlock_merge 784 16 5 s29Check s29Block784 s29Block800))))))
theorem s29Known : Known s29Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s1Stock) s20Stock) s19Stock) s4Stock) s18Stock) s17Stock) s28Stock) s27Stock) s26Stock) s25Stock) s24Stock) s23Stock) s22Stock) s21Stock) s7Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Stock : Lower s29Mask s29StockWords s29Goal 11 := by
  apply lowerDag _ _ _ _ s29Autos _ _ _ s29Known _ s29Roots s29Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s29StockWords; decide +kernel
  · decide +kernel
  · simp only [s29Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s30Mask : Nat := (13889313184910721216 * 18446744073709551616 + 0)
abbrev s30Goal : Nat := sGoal &&& s30Mask
abbrev s30StockWords : List Nat := projectDAGStock s30Mask sBase [0, 3, 4, 5]
def s30Fact : (Nat × List Nat × Nat × Nat) := (s30Mask, s30StockWords, 7, s30Goal)
def s30Cuts : List (Nat × List Nat × Nat × Nat) := []
def s30Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s30Sample : (Nat × Nat) := ((((9 * 18446744073709551616 + 16461423121363582743) * 18446744073709551616 + 9936317305211213375) * 18446744073709551616 + 2129330036606021214), 11)
def s30Witnesses := unpackWitnesses s30StockWords [40015, 298575, 560727, 822887]
def s30Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks ((154006826534408 * 18446744073709551616 + 13913908484258401937) * 18446744073709551616 + 12768309952703995905) ((((((((((3720711 * 18446744073709551616 + 3549356764795503244) * 18446744073709551616 + 5784878241324043336) * 18446744073709551616 + 7785885383537536084) * 18446744073709551616 + 14124005657820804754) * 18446744073709551616 + 15470525670570045754) * 18446744073709551616 + 7359245471875640505) * 18446744073709551616 + 10630801831132272837) * 18446744073709551616 + 4798764898964604137) * 18446744073709551616 + 35210818417143904) * 18446744073709551616 + 2163982097004363791) 11 5 12 4 3 6
def s30Data : (Nat → Nat × Nat) := fun i => decodeNode 4 15 (((6612521014 * 18446744073709551616 + 2616679947078484273) * 18446744073709551616 + 17393854785249740819) * 18446744073709551616 + 1161401093977047280) i
def s30Tags := dagTraceTags s30Mask 11 (dagTagBases s30StockWords 0x5826c71f00 0x358aee75757 11) 6 s30Data
def s30States := dagTrace s30Mask s30StockWords 6 s30Data
def s30Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 3, 5, 4, 6] 0 i.val)
def s30Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 3, 5, 4, 6] 0 i.val)
def s30Move1Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 4, 3, 5, 6] 0 i.val)
def s30Move1Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 4, 3, 5, 6] 0 i.val)
def s30Move2Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 5, 3, 4, 6] 0 i.val)
def s30Move2Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 4, 5, 3, 6] 0 i.val)
def s30Move3Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 4, 5, 3, 6] 0 i.val)
def s30Move3Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 5, 3, 4, 6] 0 i.val)
def s30MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [2]), s30Move0Map, s30Move0Inverse), ((moveSchedule moveStages [9]), s30Move1Map, s30Move1Inverse), ((moveSchedule moveStages [9, 17]), s30Move2Map, s30Move2Inverse), ((moveSchedule moveStages [17, 9]), s30Move3Map, s30Move3Inverse)]
def s30Moves := dagMoves s30MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Autos : DagMovesOK s30Mask s30Goal 128 s30Moves := dagMovesOfCheck (by decide +kernel)
def s30Check := dagCheckNode s30Mask s30Goal s30Chart (dagKnownCloses s30Goal s30Cuts) 15 s30States s30Moves s30Links s30Sample s30Tags
def s30RootAt (token : Nat) : Bool :=
  let s := rootState s30StockWords 6 token
  !dagAllowedRoot s30Witnesses s.2.1 || dagLocal s30Mask s30Goal s30Chart (dagKnownCloses s30Goal s30Cuts) s ||
  dagRef 15 s30States s30Moves s30Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30RootBlock0 : treeBlock 0 16 s30RootAt = true := by decide +kernel
theorem s30Roots : dagCheckRoots s30Mask s30Goal s30Chart (dagKnownCloses s30Goal s30Cuts) s30Witnesses (dagRef 15 s30States s30Moves s30Links 0) s30StockWords 6 = true := s30RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block0 : treeBlock 0 15 s30Check = true := by decide +kernel
theorem s30Blocks : treeBlock 0 15 s30Check = true := s30Block0
theorem s30Known : Known s30Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Stock : Lower s30Mask s30StockWords s30Goal 7 := by
  apply lowerDag _ _ _ _ s30Autos _ _ _ s30Known _ s30Roots s30Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s30StockWords; decide +kernel
  · decide +kernel
  · simp only [s30Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s31Mask : Nat := (13889313184910721216 * 18446744073709551616 + 13889313184910721216)
abbrev s31Goal : Nat := sGoal &&& s31Mask
abbrev s31StockWords : List Nat := projectDAGStock s31Mask sBase [0, 3, 4, 5, 6]
def s31Fact : (Nat × List Nat × Nat × Nat) := (s31Mask, s31StockWords, 8, s31Goal)
def s31Witnesses := unpackWitnesses s31StockWords [7183, 265743, 547902, 801854, 1060439]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Stock : Lower s31Mask s31StockWords s31Goal 8 := by
  apply essentialLift (witnesses := s31Witnesses) (cut := s30Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s30StockWords) (by decide +kernel)
  · exact s30Stock
  · decide +kernel
def s32Mask : Nat := (14757395258967641292 * 18446744073709551616 + 0)
abbrev s32Goal : Nat := sGoal &&& s32Mask
abbrev s32StockWords : List Nat := projectDAGStock s32Mask sBase [0, 2, 3, 4, 5]
def s32Fact : (Nat × List Nat × Nat × Nat) := (s32Mask, s32StockWords, 8, s32Goal)
def s32Witnesses := unpackWitnesses s32StockWords [40015, 300623, 560719, 820819, 1085031]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32Stock : Lower s32Mask s32StockWords s32Goal 8 := by
  apply essentialLift (witnesses := s32Witnesses) (cut := s30Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s30StockWords) (by decide +kernel)
  · exact s30Stock
  · decide +kernel
def s33Mask : Nat := (13889313181676863488 * 18446744073709551616 + 13889313181676863488)
abbrev s33Goal : Nat := sGoal &&& s33Mask
abbrev s33StockWords : List Nat := projectDAGStock s33Mask sBase [0, 3, 4, 6]
def s33Fact : (Nat × List Nat × Nat × Nat) := (s33Mask, s33StockWords, 5, s33Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33Stock : Lower s33Mask s33StockWords s33Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [2]) s5Stock (by decide +kernel)
def s34Mask : Nat := (14757395255531667456 * 18446744073709551616 + 14757395255531667456)
abbrev s34Goal : Nat := sGoal &&& s34Mask
abbrev s34StockWords : List Nat := projectDAGStock s34Mask sBase [0, 2, 3, 4, 6]
def s34Fact : (Nat × List Nat × Nat × Nat) := (s34Mask, s34StockWords, 6, s34Goal)
def s34Witnesses := unpackWitnesses s34StockWords [23599, 284207, 544303, 807994, 1068647]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Stock : Lower s34Mask s34StockWords s34Goal 6 := by
  apply essentialLift (witnesses := s34Witnesses) (cut := s33Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s33StockWords) (by decide +kernel)
  · exact s33Stock
  · decide +kernel
def s35Mask : Nat := (14757170082422194176 * 18446744073709551616 + 14757170082422194176)
abbrev s35Goal : Nat := sGoal &&& s35Mask
abbrev s35StockWords : List Nat := projectDAGStock s35Mask sBase [0, 2, 3, 5, 6]
def s35Fact : (Nat × List Nat × Nat × Nat) := (s35Mask, s35StockWords, 6, s35Goal)
def s35Witnesses := unpackWitnesses s35StockWords [15391, 275999, 536095, 799802, 1058387]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35Stock : Lower s35Mask s35StockWords s35Goal 6 := by
  apply essentialLift (witnesses := s35Witnesses) (cut := s5Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s5StockWords) (by decide +kernel)
  · exact s5Stock
  · decide +kernel
def s36Mask : Nat := (14757395258967641292 * 18446744073709551616 + 14757395258967641292)
abbrev s36Goal : Nat := sGoal &&& s36Mask
abbrev s36StockWords : List Nat := projectDAGStock s36Mask sBase [0, 2, 3, 4, 5, 6]
def s36Fact : (Nat × List Nat × Nat × Nat) := (s36Mask, s36StockWords, 10, s36Goal)
def s36Cuts : List (Nat × List Nat × Nat × Nat) := [s8Fact, s31Fact, s32Fact, s24Fact, s34Fact, s35Fact, s33Fact]
def s36Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s36Sample : (Nat × Nat) := ((((((((((((((33015539614176 * 18446744073709551616 + 16327884510571235783) * 18446744073709551616 + 4801603683682553735) * 18446744073709551616 + 10152365596154927887) * 18446744073709551616 + 9639359561971068534) * 18446744073709551616 + 1696387432069494966) * 18446744073709551616 + 6500835592919816648) * 18446744073709551616 + 12562297606663008889) * 18446744073709551616 + 2071196454349563569) * 18446744073709551616 + 17896361890641988452) * 18446744073709551616 + 12941529994212380105) * 18446744073709551616 + 16479402816137014173) * 18446744073709551616 + 9358886813251286815) * 18446744073709551616 + 1697793167345622638), 49)
def s36Witnesses := unpackWitnesses s36StockWords [7183, 267791, 527887, 807994, 1061946, 1320531]
def s36Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks (((((1136016497207919600 * 18446744073709551616 + 18176263439392996126) * 18446744073709551616 + 14101030171691954412) * 18446744073709551616 + 4255553798001987139) * 18446744073709551616 + 9358539590742874400) * 18446744073709551616 + 7460658450247217153) ((((((((((((((((((27645749532196 * 18446744073709551616 + 17619313816037626234) * 18446744073709551616 + 4763744359974170866) * 18446744073709551616 + 16005459663863839298) * 18446744073709551616 + 5416108297410851110) * 18446744073709551616 + 16547575903779001035) * 18446744073709551616 + 13866152290534682025) * 18446744073709551616 + 3575054941169967010) * 18446744073709551616 + 1928694820370008842) * 18446744073709551616 + 12795173081356731888) * 18446744073709551616 + 17921971714200318552) * 18446744073709551616 + 6165298357972452505) * 18446744073709551616 + 9729082482444800195) * 18446744073709551616 + 10518280325439080856) * 18446744073709551616 + 14496268225446206536) * 18446744073709551616 + 1551705099040004685) * 18446744073709551616 + 16341764423561717121) * 18446744073709551616 + 11014726177236627564) * 18446744073709551616 + 5623175421177626687) 10 4 12 6 1 5
def s36Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 (((((((((8604435623683135 * 18446744073709551616 + 1015993870275903834) * 18446744073709551616 + 2663006684888446496) * 18446744073709551616 + 11063107776963404538) * 18446744073709551616 + 2384929283950724124) * 18446744073709551616 + 11461182246675989377) * 18446744073709551616 + 5312176957945424172) * 18446744073709551616 + 1160670908823052739) * 18446744073709551616 + 9273395799254652438) * 18446744073709551616 + 2813360557921535968) i
def s36Tags := dagTraceTags s36Mask 49 (dagTagBases s36StockWords ((((1214478254 * 18446744073709551616 + 17429142183525202737) * 18446744073709551616 + 10217469758033581635) * 18446744073709551616 + 16163793165388239861) * 18446744073709551616 + 1296943778655305584) ((((22789978030 * 18446744073709551616 + 17501485676357714913) * 18446744073709551616 + 13676234286199953011) * 18446744073709551616 + 17571767836863321085) * 18446744073709551616 + 1873475454208311281) 49) 9 s36Data
def s36States := dagTrace s36Mask s36StockWords 9 s36Data
def s36Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 6, 4, 3, 5, 2] 0 i.val)
def s36Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 6, 4, 3, 5, 2] 0 i.val)
def s36MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [8, 9]), s36Move0Map, s36Move0Inverse)]
def s36Moves := dagMoves s36MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Autos : DagMovesOK s36Mask s36Goal 128 s36Moves := dagMovesOfCheck (by decide +kernel)
def s36Check := dagCheckNode s36Mask s36Goal s36Chart (dagKnownCloses s36Goal s36Cuts) 37 s36States s36Moves s36Links s36Sample s36Tags
def s36RootAt (token : Nat) : Bool :=
  let s := rootState s36StockWords 9 token
  !dagAllowedRoot s36Witnesses s.2.1 || dagLocal s36Mask s36Goal s36Chart (dagKnownCloses s36Goal s36Cuts) s ||
  dagRef 37 s36States s36Moves s36Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36RootBlock0 : treeBlock 0 64 s36RootAt = true := by decide +kernel
theorem s36Roots : dagCheckRoots s36Mask s36Goal s36Chart (dagKnownCloses s36Goal s36Cuts) s36Witnesses (dagRef 37 s36States s36Moves s36Links 0) s36StockWords 9 = true := s36RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Block0 : treeBlock 0 16 s36Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Block16 : treeBlock 16 16 s36Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Block32 : treeBlock 32 5 s36Check = true := by decide +kernel
theorem s36Blocks : treeBlock 0 37 s36Check = true := (@treeBlock_merge 0 16 21 s36Check s36Block0 (@treeBlock_merge 16 16 5 s36Check s36Block16 s36Block32))
theorem s36Known : Known s36Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s33Stock) s35Stock) s34Stock) s24Stock) s32Stock) s31Stock) s8Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Stock : Lower s36Mask s36StockWords s36Goal 10 := by
  apply lowerDag _ _ _ _ s36Autos _ _ _ s36Known _ s36Roots s36Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s36StockWords; decide +kernel
  · decide +kernel
  · simp only [s36Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s37Mask : Nat := (17361641481138401520 * 18446744073709551616 + 17361641481138401520)
abbrev s37Goal : Nat := sGoal &&& s37Mask
abbrev s37StockWords : List Nat := projectDAGStock s37Mask sBase [0, 1, 3, 4, 5, 6]
def s37Fact : (Nat × List Nat × Nat × Nat) := (s37Mask, s37StockWords, 10, s37Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37Stock : Lower s37Mask s37StockWords s37Goal 10 := dagShiftLower (width := 128) (moveSchedule moveStages [0, 2]) s36Stock (by decide +kernel)
def s38Mask : Nat := (17361641481138401520 * 18446744073709551616 + 0)
abbrev s38Goal : Nat := sGoal &&& s38Mask
abbrev s38StockWords : List Nat := projectDAGStock s38Mask sBase [0, 1, 3, 4, 5]
def s38Fact : (Nat × List Nat × Nat × Nat) := (s38Mask, s38StockWords, 8, s38Goal)
def s38Witnesses := unpackWitnesses s38StockWords [40015, 301647, 560719, 822871, 1084005]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Stock : Lower s38Mask s38StockWords s38Goal 8 := by
  apply essentialLift (witnesses := s38Witnesses) (cut := s30Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s30StockWords) (by decide +kernel)
  · exact s30Stock
  · decide +kernel
def s39Mask : Nat := (17361376567555522560 * 18446744073709551616 + 0)
abbrev s39Goal : Nat := sGoal &&& s39Mask
abbrev s39StockWords : List Nat := projectDAGStock s39Mask sBase [0, 1, 3, 5]
def s39Fact : (Nat × List Nat × Nat × Nat) := (s39Mask, s39StockWords, 5, s39Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39Stock : Lower s39Mask s39StockWords s39Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [10, 0, 17, 6]) s5Stock (by decide +kernel)
def s40Mask : Nat := (18446462603027742720 * 18446744073709551616 + 0)
abbrev s40Goal : Nat := sGoal &&& s40Mask
abbrev s40StockWords : List Nat := projectDAGStock s40Mask sBase [0, 1, 2, 3, 5]
def s40Fact : (Nat × List Nat × Nat × Nat) := (s40Mask, s40StockWords, 6, s40Goal)
def s40Witnesses := unpackWitnesses s40StockWords [42067, 303699, 582261, 844922, 1092213]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40Stock : Lower s40Mask s40StockWords s40Goal 6 := by
  apply essentialLift (witnesses := s40Witnesses) (cut := s39Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s39StockWords) (by decide +kernel)
  · exact s39Stock
  · decide +kernel
def s41Mask : Nat := (14757395255531667456 * 18446744073709551616 + 0)
abbrev s41Goal : Nat := sGoal &&& s41Mask
abbrev s41StockWords : List Nat := projectDAGStock s41Mask sBase [0, 2, 3, 4]
def s41Fact : (Nat × List Nat × Nat × Nat) := (s41Mask, s41StockWords, 5, s41Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Stock : Lower s41Mask s41StockWords s41Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [8, 17, 9, 6]) s5Stock (by decide +kernel)
def s42Mask : Nat := (18446744069414584320 * 18446744073709551616 + 0)
abbrev s42Goal : Nat := sGoal &&& s42Mask
abbrev s42StockWords : List Nat := projectDAGStock s42Mask sBase [0, 1, 2, 3, 4]
def s42Fact : (Nat × List Nat × Nat × Nat) := (s42Mask, s42StockWords, 6, s42Goal)
def s42Witnesses := unpackWitnesses s42StockWords [51301, 320115, 574053, 844922, 1099379]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Stock : Lower s42Mask s42StockWords s42Goal 6 := by
  apply essentialLift (witnesses := s42Witnesses) (cut := s41Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s41StockWords) (by decide +kernel)
  · exact s41Stock
  · decide +kernel
def s43Mask : Nat := (18446744073709551615 * 18446744073709551616 + 0)
abbrev s43Goal : Nat := sGoal &&& s43Mask
abbrev s43StockWords : List Nat := projectDAGStock s43Mask sBase [0, 1, 2, 3, 4, 5]
def s43Fact : (Nat × List Nat × Nat × Nat) := (s43Mask, s43StockWords, 10, s43Goal)
def s43Cuts : List (Nat × List Nat × Nat × Nat) := [s32Fact, s38Fact, s21Fact, s15Fact, s40Fact, s42Fact, s6Fact, s39Fact]
def s43Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s43Sample : (Nat × Nat) := ((((((((((((((((174338857 * 18446744073709551616 + 1485703162370843858) * 18446744073709551616 + 11044126244761538503) * 18446744073709551616 + 7181364325753526477) * 18446744073709551616 + 11876758701408272030) * 18446744073709551616 + 5595373825072848447) * 18446744073709551616 + 1985884592315627115) * 18446744073709551616 + 4403550557661417716) * 18446744073709551616 + 6501681677899889080) * 18446744073709551616 + 17182989714155025273) * 18446744073709551616 + 3236523714225759458) * 18446744073709551616 + 17976344851047403334) * 18446744073709551616 + 16404771650529991310) * 18446744073709551616 + 7400533184430552734) * 18446744073709551616 + 5684796075907112254) * 18446744073709551616 + 1697793710793215606), 55)
def s43Witnesses := unpackWitnesses s43StockWords [40015, 301647, 562767, 822863, 1082963, 1346149]
def s43Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks (((((((38136456068 * 18446744073709551616 + 8110439504806349025) * 18446744073709551616 + 2027609876201571873) * 18446744073709551616 + 4902211093063790972) * 18446744073709551616 + 3389486743001559069) * 18446744073709551616 + 10065674972926851847) * 18446744073709551616 + 4821134269421881696) * 18446744073709551616 + 18093601452537733121) ((((((((((((((((((((((1094 * 18446744073709551616 + 2329702983459688132) * 18446744073709551616 + 9568258367676550980) * 18446744073709551616 + 5689247886270460996) * 18446744073709551616 + 9445251297273922626) * 18446744073709551616 + 329220207201813487) * 18446744073709551616 + 4918145792176891395) * 18446744073709551616 + 15141155926377747024) * 18446744073709551616 + 4536429134340305219) * 18446744073709551616 + 14935408560153248680) * 18446744073709551616 + 3743022444994184064) * 18446744073709551616 + 4843059769219494644) * 18446744073709551616 + 11749689317717624380) * 18446744073709551616 + 3040988107070960802) * 18446744073709551616 + 5711721225301019168) * 18446744073709551616 + 38828497739991491) * 18446744073709551616 + 5340200335841793268) * 18446744073709551616 + 4732231082105203769) * 18446744073709551616 + 1496190272874349432) * 18446744073709551616 + 14935496520912093966) * 18446744073709551616 + 14119009377172293760) * 18446744073709551616 + 4865580778898523651) * 18446744073709551616 + 3476788816532996159) 11 4 13 6 1 5
def s43Data : (Nat → Nat × Nat) := fun i => decodeNode 5 18 ((((((((((((24 * 18446744073709551616 + 10508204656882711078) * 18446744073709551616 + 2200421432098461185) * 18446744073709551616 + 9538211350927738632) * 18446744073709551616 + 8814070631766300680) * 18446744073709551616 + 7350043524212434197) * 18446744073709551616 + 16790908017720185246) * 18446744073709551616 + 1606101140504479808) * 18446744073709551616 + 2670635697771169404) * 18446744073709551616 + 3900549968991209624) * 18446744073709551616 + 8079488009015222776) * 18446744073709551616 + 6373180732265128193) * 18446744073709551616 + 10970788552270677984) i
def s43Tags := dagTraceTags s43Mask 55 (dagTagBases s43StockWords (((((2 * 18446744073709551616 + 5656343625210539545) * 18446744073709551616 + 7769169071481864170) * 18446744073709551616 + 15915148569851857891) * 18446744073709551616 + 15607203536812357551) * 18446744073709551616 + 2881809682445415920) (((((259 * 18446744073709551616 + 17221727247936532027) * 18446744073709551616 + 18130832357444861950) * 18446744073709551616 + 15913882490842258415) * 18446744073709551616 + 16771387339072845743) * 18446744073709551616 + 11817373830744094707) 55) 9 s43Data
def s43States := dagTrace s43Mask s43StockWords 9 s43Data
def s43Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 3, 5, 4, 6] 0 i.val)
def s43Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 3, 5, 4, 6] 0 i.val)
def s43MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [0, 2]), s43Move0Map, s43Move0Inverse)]
def s43Moves := dagMoves s43MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Autos : DagMovesOK s43Mask s43Goal 128 s43Moves := dagMovesOfCheck (by decide +kernel)
def s43Check := dagCheckNode s43Mask s43Goal s43Chart (dagKnownCloses s43Goal s43Cuts) 43 s43States s43Moves s43Links s43Sample s43Tags
def s43RootAt (token : Nat) : Bool :=
  let s := rootState s43StockWords 9 token
  !dagAllowedRoot s43Witnesses s.2.1 || dagLocal s43Mask s43Goal s43Chart (dagKnownCloses s43Goal s43Cuts) s ||
  dagRef 43 s43States s43Moves s43Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43RootBlock0 : treeBlock 0 64 s43RootAt = true := by decide +kernel
theorem s43Roots : dagCheckRoots s43Mask s43Goal s43Chart (dagKnownCloses s43Goal s43Cuts) s43Witnesses (dagRef 43 s43States s43Moves s43Links 0) s43StockWords 9 = true := s43RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Block0 : treeBlock 0 16 s43Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Block16 : treeBlock 16 16 s43Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Block32 : treeBlock 32 11 s43Check = true := by decide +kernel
theorem s43Blocks : treeBlock 0 43 s43Check = true := (@treeBlock_merge 0 16 27 s43Check s43Block0 (@treeBlock_merge 16 16 11 s43Check s43Block16 s43Block32))
theorem s43Known : Known s43Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s39Stock) s6Stock) s42Stock) s40Stock) s15Stock) s21Stock) s38Stock) s32Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Stock : Lower s43Mask s43StockWords s43Goal 10 := by
  apply lowerDag _ _ _ _ s43Autos _ _ _ s43Known _ s43Roots s43Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s43StockWords; decide +kernel
  · decide +kernel
  · simp only [s43Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s44Mask : Nat := 0xffff0000ffff0000
abbrev s44Goal : Nat := sGoal &&& s44Mask
abbrev s44StockWords : List Nat := projectDAGStock s44Mask sBase [0, 1, 2, 3, 5]
def s44Fact : (Nat × List Nat × Nat × Nat) := (s44Mask, s44StockWords, 7, s44Goal)
def s44Witnesses := unpackWitnesses s44StockWords [15391, 277023, 538143, 798239, 1061946]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Stock : Lower s44Mask s44StockWords s44Goal 7 := by
  apply essentialLift (witnesses := s44Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s45Mask : Nat := (17361376567555522560 * 18446744073709551616 + 17361376567555522560)
abbrev s45Goal : Nat := sGoal &&& s45Mask
abbrev s45StockWords : List Nat := projectDAGStock s45Mask sBase [0, 1, 3, 5, 6]
def s45Fact : (Nat × List Nat × Nat × Nat) := (s45Mask, s45StockWords, 6, s45Goal)
def s45Witnesses := unpackWitnesses s45StockWords [15391, 277023, 536095, 800828, 1060439]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Stock : Lower s45Mask s45StockWords s45Goal 6 := by
  apply essentialLift (witnesses := s45Witnesses) (cut := s5Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s5StockWords) (by decide +kernel)
  · exact s5Stock
  · decide +kernel
def s46Mask : Nat := (18446462603027742720 * 18446744073709551616 + 18446462603027742720)
abbrev s46Goal : Nat := sGoal &&& s46Mask
abbrev s46StockWords : List Nat := projectDAGStock s46Mask sBase [0, 1, 2, 3, 5, 6]
def s46Fact : (Nat × List Nat × Nat × Nat) := (s46Mask, s46StockWords, 9, s46Goal)
def s46Cuts : List (Nat × List Nat × Nat × Nat) := [s10Fact, s22Fact, s44Fact, s35Fact, s5Fact, s45Fact]
def s46Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s46Sample : (Nat × Nat) := ((((((((((((10628 * 18446744073709551616 + 14114687847071881999) * 18446744073709551616 + 9746882378546575388) * 18446744073709551616 + 4512126208826698982) * 18446744073709551616 + 3683395901822589412) * 18446744073709551616 + 8510446045512557521) * 18446744073709551616 + 16210839051594278227) * 18446744073709551616 + 12233094168705387493) * 18446744073709551616 + 15269864544683394891) * 18446744073709551616 + 16565349766462782349) * 18446744073709551616 + 14620201516388343353) * 18446744073709551616 + 11263299412514879097), 40)
def s46Witnesses := unpackWitnesses s46StockWords [15391, 277023, 538143, 798239, 1061946, 1320531]
def s46Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x2c58b12a44180e4701 ((154442815979141182 * 18446744073709551616 + 2025228174983717681) * 18446744073709551616 + 12754348953154617407) 7 3 12 4 1 4
def s46Data : (Nat → Nat × Nat) := fun i => decodeNode 3 15 ((97 * 18446744073709551616 + 14178322867414764313) * 18446744073709551616 + 10817688525752795640) i
def s46Tags := dagTraceTags s46Mask 40 (dagTagBases s46StockWords (((579685744386 * 18446744073709551616 + 11419460211575075053) * 18446744073709551616 + 3552579576537478769) * 18446744073709551616 + 13841519717397817737) (((141798345211683 * 18446744073709551616 + 11492680192374845679) * 18446744073709551616 + 3989569555189137011) * 18446744073709551616 + 16275725228855786953) 40) 8 s46Data
def s46States := dagTrace s46Mask s46StockWords 8 s46Data
def s46MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s46Moves := dagMoves s46MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Autos : DagMovesOK s46Mask s46Goal 128 s46Moves := dagMovesOfCheck (by decide +kernel)
def s46Check := dagCheckNode s46Mask s46Goal s46Chart (dagKnownCloses s46Goal s46Cuts) 9 s46States s46Moves s46Links s46Sample s46Tags
def s46RootAt (token : Nat) : Bool :=
  let s := rootState s46StockWords 8 token
  !dagAllowedRoot s46Witnesses s.2.1 || dagLocal s46Mask s46Goal s46Chart (dagKnownCloses s46Goal s46Cuts) s ||
  dagRef 9 s46States s46Moves s46Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46RootBlock0 : treeBlock 0 64 s46RootAt = true := by decide +kernel
theorem s46Roots : dagCheckRoots s46Mask s46Goal s46Chart (dagKnownCloses s46Goal s46Cuts) s46Witnesses (dagRef 9 s46States s46Moves s46Links 0) s46StockWords 8 = true := s46RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block0 : treeBlock 0 9 s46Check = true := by decide +kernel
theorem s46Blocks : treeBlock 0 9 s46Check = true := s46Block0
theorem s46Known : Known s46Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s45Stock) s5Stock) s35Stock) s44Stock) s22Stock) s10Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Stock : Lower s46Mask s46StockWords s46Goal 9 := by
  apply lowerDag _ _ _ _ s46Autos _ _ _ s46Known _ s46Roots s46Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s46StockWords; decide +kernel
  · decide +kernel
  · simp only [s46Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s47Mask : Nat := (18446744069414584320 * 18446744073709551616 + 18446744069414584320)
abbrev s47Goal : Nat := sGoal &&& s47Mask
abbrev s47StockWords : List Nat := projectDAGStock s47Mask sBase [0, 1, 2, 3, 4, 6]
def s47Fact : (Nat × List Nat × Nat × Nat) := (s47Mask, s47StockWords, 9, s47Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Stock : Lower s47Mask s47StockWords s47Goal 9 := dagShiftLower (width := 128) (moveSchedule moveStages [0, 2]) s46Stock (by decide +kernel)
def s48Mask : Nat := 0xffffffffffffffff
abbrev s48Goal : Nat := sGoal &&& s48Mask
abbrev s48StockWords : List Nat := projectDAGStock s48Mask sBase [0, 1, 2, 3, 4, 5]
def s48Fact : (Nat × List Nat × Nat × Nat) := (s48Mask, s48StockWords, 8, s48Goal)
def s48Witnesses := unpackWitnesses s48StockWords [7183, 268815, 529935, 790031, 1070138, 1324090]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Stock : Lower s48Mask s48StockWords s48Goal 8 := by
  apply essentialLift (witnesses := s48Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s49Mask : Nat := 0xffffffff00000000
abbrev s49Goal : Nat := sGoal &&& s49Mask
abbrev s49StockWords : List Nat := projectDAGStock s49Mask sBase [0, 1, 2, 3, 4]
def s49Fact : (Nat × List Nat × Nat × Nat) := (s49Mask, s49StockWords, 7, s49Goal)
def s49Witnesses := unpackWitnesses s49StockWords [23599, 285231, 546351, 806447, 1070138]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Stock : Lower s49Mask s49StockWords s49Goal 7 := by
  apply essentialLift (witnesses := s49Witnesses) (cut := s3Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s3StockWords) (by decide +kernel)
  · exact s3Stock
  · decide +kernel
def s50Mask : Nat := (17361641477096079360 * 18446744073709551616 + 17361641477096079360)
abbrev s50Goal : Nat := sGoal &&& s50Mask
abbrev s50StockWords : List Nat := projectDAGStock s50Mask sBase [0, 1, 3, 4, 6]
def s50Fact : (Nat × List Nat × Nat × Nat) := (s50Mask, s50StockWords, 6, s50Goal)
def s50Witnesses := unpackWitnesses s50StockWords [23599, 285231, 544303, 809020, 1067621]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50Stock : Lower s50Mask s50StockWords s50Goal 6 := by
  apply essentialLift (witnesses := s50Witnesses) (cut := s33Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s33StockWords) (by decide +kernel)
  · exact s33Stock
  · decide +kernel
def s51Mask : Nat := (18446744073709551615 * 18446744073709551616 + 18446744073709551615)
abbrev s51Goal : Nat := sGoal &&& s51Mask
abbrev s51StockWords : List Nat := projectDAGStock s51Mask sBase [0, 1, 2, 3, 4, 5, 6]
def s51Cuts : List (Nat × List Nat × Nat × Nat) := [s16Fact, s29Fact, s36Fact, s37Fact, s43Fact, s46Fact, s47Fact, s30Fact, s48Fact, s44Fact, s49Fact, s35Fact, s31Fact, s5Fact, s34Fact, s33Fact, s32Fact, s41Fact, s50Fact, s45Fact, s42Fact, s40Fact]
def s51Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s51Sample : (Nat × Nat) := ((((((((((((((((((540926601038674086 * 18446744073709551616 + 1371208953624649840) * 18446744073709551616 + 12558023153137345336) * 18446744073709551616 + 11275374161784660339) * 18446744073709551616 + 4115404317413690786) * 18446744073709551616 + 15193012356966616271) * 18446744073709551616 + 12074952595634273690) * 18446744073709551616 + 14403482928958306619) * 18446744073709551616 + 10218076781088110123) * 18446744073709551616 + 1696534236223874270) * 18446744073709551616 + 7939163118253537564) * 18446744073709551616 + 17904129714728292472) * 18446744073709551616 + 12996868651386398179) * 18446744073709551616 + 12236489495248832417) * 18446744073709551616 + 15247438440710773127) * 18446744073709551616 + 9476666328488617875) * 18446744073709551616 + 5144116662991741242) * 18446744073709551616 + 11263119298894527542), 64)
def s51Witnesses := unpackWitnesses s51StockWords [7183, 268815, 529935, 790031, 1070138, 1324090, 1582675]
def s51Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((170701784914721 * 18446744073709551616 + 11178104839477435168) * 18446744073709551616 + 11178104839477435137) * 18446744073709551616 + 11160371641062562528) * 18446744073709551616 + 11160090166085851872) * 18446744073709551616 + 11142638442647689888) * 18446744073709551616 + 11142075492694268576) * 18446744073709551616 + 11142075492694268576) * 18446744073709551616 + 11142075492694268576) * 18446744073709551616 + 11142075492694268576) * 18446744073709551616 + 11133349630975187584) * 18446744073709551616 + 11133068155998476928) * 18446744073709551616 + 11133068155998476928) * 18446744073709551616 + 11133068155998476928) * 18446744073709551616 + 11133068155998476928) * 18446744073709551616 + 11133068155998476866) * 18446744073709551616 + 11097601759168731648) * 18446744073709551616 + 11088312814350145953) * 18446744073709551616 + 11070016799127935392) * 18446744073709551616 + 11070016799127935392) * 18446744073709551616 + 11052565075687741729) * 18446744073709551616 + 11025261590625687808) * 18446744073709551616 + 11024980115640850560) * 18446744073709551616 + 10980224907146729537) * 18446744073709551616 + 10970936095474227264) * 18446744073709551616 + 10962210233755146272) * 18446744073709551616 + 10961928758778435616) * 18446744073709551616 + 10961928758778435616) * 18446744073709551616 + 10961928758776403968) * 18446744073709551616 + 10952920889498310497) * 18446744073709551616 + 10907884738601654049) * 18446744073709551616 + 10889870065212102370) * 18446744073709551616 + 10871855391820519105) * 18446744073709551616 + 10862847921978644097) * 18446744073709551616 + 10836107520014063200) * 18446744073709551616 + 10835826045037352544) * 18446744073709551616 + 10835826045037352544) * 18446744073709551616 + 10835826045037352544) * 18446744073709551616 + 10835826045037352544) * 18446744073709551616 + 10835826045037352544) * 18446744073709551616 + 10835826045037352513) * 18446744073709551616 + 10818092846622479811) * 18446744073709551616 + 10790789228412310944) * 18446744073709551616 + 10781782024862602656) * 18446744073709551616 + 10781781625424352576) * 18446744073709551616 + 10702404844458710112) * 18446744073709551616 + 10674255869297857188) * 18446744073709551616 + 10565605811001266560) * 18446744073709551616 + 10475813919036313889) * 18446744073709551616 + 10457517903812071618) * 18446744073709551616 + 10369413929660419680) * 18446744073709551616 + 10259356496496528770) * 18446744073709551616 + 10143949569873251109) * 18446744073709551616 + 9981535768090282464) * 18446744073709551616 + 9917640652020025760) * 18446744073709551616 + 9908351707199408448) * 18446744073709551616 + 9890055691973134560) * 18446744073709551616 + 9828130235003340673) * 18446744073709551616 + 9763952978238146432) * 18446744073709551616 + 9763952978236114784) * 18446744073709551616 + 9728768056385111808) * 18446744073709551616 + 9727923631452948192) * 18446744073709551616 + 9718916028456863232) * 18446744073709551616 + 9638413081302369664) * 18446744073709551616 + 9593658005946205316) * 18446744073709551616 + 9504147588933583680) * 18446744073709551616 + 9457703530581230369) * 18446744073709551616 + 9413792747005051302) * 18446744073709551616 + 9340608020369539136) * 18446744073709551616 + 9224075460139712225) * 18446744073709551616 + 9098817038190804384) * 18446744073709551616 + 9052373246118427936) * 18446744073709551616 + 9007618170768358594) * 18446744073709551616 + 8980595761240701984) * 18446744073709551616 + 8944285205775023104) * 18446744073709551616 + 8917826278781057795) * 18446744073709551616 + 8863218509782481255) * 18446744073709551616 + 8746123532175440128) * 18446744073709551616 + 8692924336362977003) * 18446744073709551616 + 8565977197697857248) * 18446744073709551616 + 8565977197697857248) * 18446744073709551616 + 8565976798257575427) * 18446744073709551616 + 8441844808793748520) * 18446744073709551616 + 8341637938936967938) * 18446744073709551616 + 8278023765263151808) * 18446744073709551616 + 8242557501575426530) * 18446744073709551616 + 8205683330423877859) * 18446744073709551616 + 8124898508846296746) * 18446744073709551616 + 7962766714616245667) * 18446744073709551616 + 7899434015917108483) * 18446744073709551616 + 7845671737007172737) * 18446744073709551616 + 7792190267349625729) * 18446744073709551616 + 7746309558380817218) * 18446744073709551616 + 7728294485550983842) * 18446744073709551616 + 7639628892910807488) * 18446744073709551616 + 7620206844623480993) * 18446744073709551616 + 7521688824637122401) * 18446744073709551616 + 7396711877664925061) * 18446744073709551616 + 7287779279237178464) * 18446744073709551616 + 7206713515263157025) * 18446744073709551616 + 7125366143172436576) * 18446744073709551616 + 7071322122993623361) * 18446744073709551616 + 6998981688164507683) * 18446744073709551616 + 6900463801314074242) * 18446744073709551616 + 6774642429379238504) * 18446744073709551616 + 6442496605278066318) * 18446744073709551616 + 6032380443031588809) * 18446744073709551616 + 5703049639260277733) * 18446744073709551616 + 5397645548556077344) * 18446744073709551616 + 5260565972170917863) * 18446744073709551616 + 5153039949746160873) * 18446744073709551616 + 4858330447832825922) * 18446744073709551616 + 4629770928466443843) * 18446744073709551616 + 4468200486438845094) * 18446744073709551616 + 4102276849059771691) * 18446744073709551616 + 3671051386416672516) * 18446744073709551616 + 3325677032999759140) * 18446744073709551616 + 3129484485914273893) * 18446744073709551616 + 2787207156066886662) * 18446744073709551616 + 2550482594609701062) * 18446744073709551616 + 2298840117080956199) * 18446744073709551616 + 2055077878024378503) * 18446744073709551616 + 1695630166587741292) * 18446744073709551616 + 1328581028687252652) * 18446744073709551616 + 805029866728850742) * 18446744073709551616 + 282040589547077633) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((2052882 * 18446744073709551616 + 4515197814375052324) * 18446744073709551616 + 12819550232157341613) * 18446744073709551616 + 2850665920541991485) * 18446744073709551616 + 4834751220326943057) * 18446744073709551616 + 17366522046041276419) * 18446744073709551616 + 1117326048071531971) * 18446744073709551616 + 3493637315933049326) * 18446744073709551616 + 7044713938081285263) * 18446744073709551616 + 6974983540005760072) * 18446744073709551616 + 8853665601285122609) * 18446744073709551616 + 4887076330698936138) * 18446744073709551616 + 5917333693132711033) * 18446744073709551616 + 4625463056727040451) * 18446744073709551616 + 15057019691544295626) * 18446744073709551616 + 2189193883311962520) * 18446744073709551616 + 8138735160264918758) * 18446744073709551616 + 10576185601157597214) * 18446744073709551616 + 3899198412955323495) * 18446744073709551616 + 13301524298940998193) * 18446744073709551616 + 5156247799541668419) * 18446744073709551616 + 2196478283265384927) * 18446744073709551616 + 12778806032881063061) * 18446744073709551616 + 13917705083599851923) * 18446744073709551616 + 4346629978299021220) * 18446744073709551616 + 12785210283129079686) * 18446744073709551616 + 12366555359422685815) * 18446744073709551616 + 12198522212434975017) * 18446744073709551616 + 12480023301095653964) * 18446744073709551616 + 1082368155219803104) * 18446744073709551616 + 2627615915726631390) * 18446744073709551616 + 12314942086740518285) * 18446744073709551616 + 15676844154975658022) * 18446744073709551616 + 8592926287263292306) * 18446744073709551616 + 9764583952588815251) * 18446744073709551616 + 1016323285294066807) * 18446744073709551616 + 3078726227375579587) * 18446744073709551616 + 6094660680732758997) * 18446744073709551616 + 8549980788858640728) * 18446744073709551616 + 8137314563388457672) * 18446744073709551616 + 10576543933268169334) * 18446744073709551616 + 10816569235266242148) * 18446744073709551616 + 17045169536948683971) * 18446744073709551616 + 9754906670048687639) * 18446744073709551616 + 11685763756273204459) * 18446744073709551616 + 11009566483424134301) * 18446744073709551616 + 15386282742313780374) * 18446744073709551616 + 4239396283201668120) * 18446744073709551616 + 14233399206980224850) * 18446744073709551616 + 12366360189023427632) * 18446744073709551616 + 16587448798170142065) * 18446744073709551616 + 12414932788254780714) * 18446744073709551616 + 10183295291196586345) * 18446744073709551616 + 3203262556883219285) * 18446744073709551616 + 8801989238796084526) * 18446744073709551616 + 10184641007492443209) * 18446744073709551616 + 15391175866743113801) * 18446744073709551616 + 7129307092789399153) * 18446744073709551616 + 10600576425385796722) * 18446744073709551616 + 16474418181970722947) * 18446744073709551616 + 10904849472093319950) * 18446744073709551616 + 2049587755122520740) * 18446744073709551616 + 12170020463438341006) * 18446744073709551616 + 17602045004629563420) * 18446744073709551616 + 7031307407262132920) * 18446744073709551616 + 14746106540034065970) * 18446744073709551616 + 10887077776176870838) * 18446744073709551616 + 2031344650241720545) * 18446744073709551616 + 15380278241423311751) * 18446744073709551616 + 632276779471130642) * 18446744073709551616 + 4050245075536501145) * 18446744073709551616 + 7320092135388366420) * 18446744073709551616 + 7101628330185140341) * 18446744073709551616 + 3191318585817605321) * 18446744073709551616 + 10678320039801061035) * 18446744073709551616 + 10228965148918822636) * 18446744073709551616 + 5320889094822480305) * 18446744073709551616 + 3633039726869743181) * 18446744073709551616 + 16143535127911557462) * 18446744073709551616 + 7679385983913147050) * 18446744073709551616 + 16625306606150077386) * 18446744073709551616 + 5736336969030439264) * 18446744073709551616 + 10115326420542703971) * 18446744073709551616 + 171988737248235717) * 18446744073709551616 + 1730682107930631692) * 18446744073709551616 + 6979239261616260946) * 18446744073709551616 + 14215279651802679323) * 18446744073709551616 + 5772126611959506088) * 18446744073709551616 + 15571567013607466837) * 18446744073709551616 + 14324343536601864964) * 18446744073709551616 + 12839702324006533335) * 18446744073709551616 + 10111055270984286982) * 18446744073709551616 + 12971648293126453544) * 18446744073709551616 + 3775740982247085385) * 18446744073709551616 + 4851047240126651872) * 18446744073709551616 + 14288999711954873909) * 18446744073709551616 + 5931357637913981153) * 18446744073709551616 + 12047598427625130180) * 18446744073709551616 + 958303793334072355) * 18446744073709551616 + 1471028501455638950) * 18446744073709551616 + 1775346667383686669) * 18446744073709551616 + 2308405123337089616) * 18446744073709551616 + 7538613255970181449) * 18446744073709551616 + 7151721252636830960) * 18446744073709551616 + 691812796517590118) * 18446744073709551616 + 13849357021223490227) * 18446744073709551616 + 1888528137945130133) * 18446744073709551616 + 1783894064510297706) * 18446744073709551616 + 13315087080848737018) * 18446744073709551616 + 10603211190576354137) * 18446744073709551616 + 8072898961509541036) * 18446744073709551616 + 14576253770626442388) * 18446744073709551616 + 10826978662252484547) * 18446744073709551616 + 1383258557965832381) * 18446744073709551616 + 11007239022721406118) * 18446744073709551616 + 4461532800324524718) * 18446744073709551616 + 3572005840130983253) * 18446744073709551616 + 8323886463650661924) * 18446744073709551616 + 224101451050460272) * 18446744073709551616 + 8022281282853810515) * 18446744073709551616 + 9683375877907682890) * 18446744073709551616 + 11241852288629223337) * 18446744073709551616 + 3197978612563530117) * 18446744073709551616 + 10557291796860840268) * 18446744073709551616 + 743683015027225168) * 18446744073709551616 + 6924449080177558138) * 18446744073709551616 + 5982175130236292099) * 18446744073709551616 + 15075769648918637663) * 18446744073709551616 + 10129369174174806274) * 18446744073709551616 + 18214041192076403666) * 18446744073709551616 + 10931544091801181796) * 18446744073709551616 + 11581877811090090739) * 18446744073709551616 + 2667785509719544855) * 18446744073709551616 + 9773425694181532832) * 18446744073709551616 + 13351296465054648564) * 18446744073709551616 + 5019906283547137873) * 18446744073709551616 + 12082794258584736676) * 18446744073709551616 + 2644019227774756101) * 18446744073709551616 + 14864704968460806830) * 18446744073709551616 + 3238739438612297917) * 18446744073709551616 + 5868016329186198938) * 18446744073709551616 + 5335441544926502633) * 18446744073709551616 + 7578533860354765025) * 18446744073709551616 + 8118550726321743434) * 18446744073709551616 + 825237997894118345) * 18446744073709551616 + 5283586960064026988) * 18446744073709551616 + 63847909101030091) * 18446744073709551616 + 3788959606809384284) * 18446744073709551616 + 6495506411691657825) * 18446744073709551616 + 14038284180895959869) * 18446744073709551616 + 6275318752052462679) * 18446744073709551616 + 5950004033909115234) * 18446744073709551616 + 14638129847529570515) * 18446744073709551616 + 15440916969902856484) * 18446744073709551616 + 12442936856702730950) * 18446744073709551616 + 82624218781126166) * 18446744073709551616 + 1155643987140792978) * 18446744073709551616 + 12512395355559737637) * 18446744073709551616 + 382006945169806823) * 18446744073709551616 + 11685440394117818537) * 18446744073709551616 + 2675521437962244805) * 18446744073709551616 + 7784941241389912078) * 18446744073709551616 + 3102779301436107173) * 18446744073709551616 + 5860751579762836824) * 18446744073709551616 + 372299671221347626) * 18446744073709551616 + 9231346677127396625) * 18446744073709551616 + 5850460277180808195) * 18446744073709551616 + 9976761891796183410) * 18446744073709551616 + 5787933149609648970) * 18446744073709551616 + 10557166453997037738) * 18446744073709551616 + 5463170363530170196) * 18446744073709551616 + 11676778594873544009) * 18446744073709551616 + 6993072095483972144) * 18446744073709551616 + 483086560471362641) * 18446744073709551616 + 912615097288110337) * 18446744073709551616 + 590328988196673928) * 18446744073709551616 + 743531064769925418) * 18446744073709551616 + 13348991111590392134) * 18446744073709551616 + 3631322292164581138) * 18446744073709551616 + 15647801088790191753) * 18446744073709551616 + 8585372625020008596) * 18446744073709551616 + 13609077587477227540) * 18446744073709551616 + 10818638439093409397) * 18446744073709551616 + 1811915112866276306) * 18446744073709551616 + 343410342387159850) * 18446744073709551616 + 16385865321147482136) * 18446744073709551616 + 9289829034478473716) * 18446744073709551616 + 7100510393021635751) * 18446744073709551616 + 7798187317970802894) * 18446744073709551616 + 9165109371824369762) * 18446744073709551616 + 9942770599512958598) * 18446744073709551616 + 4440210859814102324) * 18446744073709551616 + 1867012737098892291) * 18446744073709551616 + 15043452241671886178) * 18446744073709551616 + 14621702138779741074) * 18446744073709551616 + 9403223739042806170) * 18446744073709551616 + 5721705224044169548) * 18446744073709551616 + 14734155756630573362) * 18446744073709551616 + 8935604515027674261) * 18446744073709551616 + 17562115933933162270) * 18446744073709551616 + 12582421124538312256) * 18446744073709551616 + 10771393327390675569) * 18446744073709551616 + 11862427581821750446) * 18446744073709551616 + 10167207022432995427) * 18446744073709551616 + 15170591827281056672) * 18446744073709551616 + 3163532618583002268) * 18446744073709551616 + 9254114385497917060) * 18446744073709551616 + 15757067419330500913) * 18446744073709551616 + 2680293020397771197) * 18446744073709551616 + 1361013608088328669) * 18446744073709551616 + 2704843453620130598) * 18446744073709551616 + 221885753189487985) * 18446744073709551616 + 3283887106836691337) * 18446744073709551616 + 3774876381338115145) * 18446744073709551616 + 5268528048296272172) * 18446744073709551616 + 10567066253608978739) * 18446744073709551616 + 12325808491655342409) * 18446744073709551616 + 2112848580757890962) * 18446744073709551616 + 9649688678936971449) * 18446744073709551616 + 10576478394348035147) * 18446744073709551616 + 2639274020975311397) * 18446744073709551616 + 15750420080496300623) * 18446744073709551616 + 17029410706265228684) * 18446744073709551616 + 10850465613616376128) * 18446744073709551616 + 7093671632379876434) * 18446744073709551616 + 6424488687662438512) * 18446744073709551616 + 9954411416446453300) * 18446744073709551616 + 17626607456271657076) * 18446744073709551616 + 10818321727676498068) * 18446744073709551616 + 6156745676660196505) * 18446744073709551616 + 15098045700321703065) * 18446744073709551616 + 10225753123115537097) * 18446744073709551616 + 4836692675799516285) * 18446744073709551616 + 2982775264794416676) * 18446744073709551616 + 9228800234368345382) * 18446744073709551616 + 17458746094505985225) * 18446744073709551616 + 2659808541976568818) * 18446744073709551616 + 5784907293234118942) * 18446744073709551616 + 12313467164213791272) * 18446744073709551616 + 11859122149108803146) * 18446744073709551616 + 4615134695658951546) * 18446744073709551616 + 2417364156394735812) * 18446744073709551616 + 10687368644145204120) * 18446744073709551616 + 10984426384084251221) * 18446744073709551616 + 2477864207371346130) * 18446744073709551616 + 10507355464446265136) * 18446744073709551616 + 15027902316371149364) * 18446744073709551616 + 17603279200670863206) * 18446744073709551616 + 3789306584836834856) * 18446744073709551616 + 10151572162388045606) * 18446744073709551616 + 2619488419659993334) * 18446744073709551616 + 2651683638249034337) * 18446744073709551616 + 11034544977634550276) * 18446744073709551616 + 6053832567827806507) * 18446744073709551616 + 11696499928482671665) * 18446744073709551616 + 2766443557406733332) * 18446744073709551616 + 14300223545800855711) * 18446744073709551616 + 9664799843054780535) * 18446744073709551616 + 1128963280003072298) * 18446744073709551616 + 15553826778016719299) * 18446744073709551616 + 2936564988938851471) * 18446744073709551616 + 1810999216637889032) * 18446744073709551616 + 5301458597746677864) * 18446744073709551616 + 4821869233652815714) * 18446744073709551616 + 12448727292325939265) * 18446744073709551616 + 10597043698395390017) * 18446744073709551616 + 14297382408709085346) * 18446744073709551616 + 803052578698434770) * 18446744073709551616 + 10387878134053224490) * 18446744073709551616 + 13294552832125065722) * 18446744073709551616 + 17605681349584376399) * 18446744073709551616 + 13015345650454134918) * 18446744073709551616 + 8971444201777655125) * 18446744073709551616 + 15262324785470099113) * 18446744073709551616 + 3106448347415492200) * 18446744073709551616 + 1827554569344541202) * 18446744073709551616 + 14178465967940474795) * 18446744073709551616 + 2093984923440151437) * 18446744073709551616 + 3508331193475433430) * 18446744073709551616 + 12414010286392551964) * 18446744073709551616 + 3625599291477504294) * 18446744073709551616 + 7593562895454256330) * 18446744073709551616 + 11973264951354136038) * 18446744073709551616 + 2323013225355243759) * 18446744073709551616 + 10572693964944410982) * 18446744073709551616 + 14056410113159424306) * 18446744073709551616 + 3840636297111442225) * 18446744073709551616 + 10478295315579668368) * 18446744073709551616 + 1391348469142134075) * 18446744073709551616 + 16913398457983834801) * 18446744073709551616 + 6499050207928872279) * 18446744073709551616 + 1065436789340387282) * 18446744073709551616 + 12280512607307820246) * 18446744073709551616 + 10575130069340047754) * 18446744073709551616 + 13945991448562918574) * 18446744073709551616 + 8379326333318188277) * 18446744073709551616 + 8328818890449694196) * 18446744073709551616 + 11933352953971375968) * 18446744073709551616 + 11886805129886851683) * 18446744073709551616 + 5794697345900450195) * 18446744073709551616 + 10845535601095635285) * 18446744073709551616 + 8133943522356429685) * 18446744073709551616 + 9904368917458229529) * 18446744073709551616 + 14288567897982277834) * 18446744073709551616 + 15972831637551677002) * 18446744073709551616 + 12030404391323850825) * 18446744073709551616 + 5382736772572979882) * 18446744073709551616 + 5287558440297196230) * 18446744073709551616 + 7554027588735959848) * 18446744073709551616 + 12521779770034523929) * 18446744073709551616 + 2401598666984621780) * 18446744073709551616 + 10785035524906374710) * 18446744073709551616 + 7251477411896183389) * 18446744073709551616 + 9409325124760789202) * 18446744073709551616 + 14596599714600989988) * 18446744073709551616 + 12422503753413886375) * 18446744073709551616 + 9692672925736096268) * 18446744073709551616 + 11647463228416715448) * 18446744073709551616 + 7442551110074210500) * 18446744073709551616 + 11069151913387527347) * 18446744073709551616 + 3537936326819865689) * 18446744073709551616 + 1765632165983171363) * 18446744073709551616 + 2333575154942896427) * 18446744073709551616 + 11002945011517907389) * 18446744073709551616 + 1207609398392034049) * 18446744073709551616 + 2878647108166069143) * 18446744073709551616 + 14062823290448612504) * 18446744073709551616 + 13553769403669211819) * 18446744073709551616 + 9641245328727021283) * 18446744073709551616 + 6209813870137405620) * 18446744073709551616 + 10570342389271546565) * 18446744073709551616 + 10184621216335524433) * 18446744073709551616 + 3144814734216047738) * 18446744073709551616 + 6437601696832644426) * 18446744073709551616 + 5721370972341544490) * 18446744073709551616 + 44564860518138161) * 18446744073709551616 + 5428538019441615253) * 18446744073709551616 + 734555492350437412) * 18446744073709551616 + 11552081669289325874) * 18446744073709551616 + 10755274073765941801) * 18446744073709551616 + 2426052904485406332) * 18446744073709551616 + 5155762441012986149) * 18446744073709551616 + 7670064218067052867) * 18446744073709551616 + 3103585184560489039) * 18446744073709551616 + 5278952559869322402) * 18446744073709551616 + 8361465853581572392) * 18446744073709551616 + 1391413438048390205) * 18446744073709551616 + 1195505938587759188) * 18446744073709551616 + 14124595288131315730) * 18446744073709551616 + 5713700540681555244) * 18446744073709551616 + 10311643478345527882) * 18446744073709551616 + 2617880046960349231) * 18446744073709551616 + 5412656643663794315) * 18446744073709551616 + 10556748637916990116) * 18446744073709551616 + 221459191683828797) * 18446744073709551616 + 2024491479886498706) * 18446744073709551616 + 12753337152002630523) * 18446744073709551616 + 15061942214800785303) * 18446744073709551616 + 1321882671550790232) * 18446744073709551616 + 16786131570028388943) * 18446744073709551616 + 16552019530793296420) * 18446744073709551616 + 12268871088707623160) * 18446744073709551616 + 17627596815032586888) * 18446744073709551616 + 7357774262337348780) * 18446744073709551616 + 4740408602903755874) * 18446744073709551616 + 145992621437077497) * 18446744073709551616 + 3102929909847076414) * 18446744073709551616 + 4420408903128761713) * 18446744073709551616 + 16828478234508625436) * 18446744073709551616 + 965541747517174168) * 18446744073709551616 + 18192063751918915956) * 18446744073709551616 + 14124332241754073230) * 18446744073709551616 + 10542958470372080936) * 18446744073709551616 + 7586974123575832869) * 18446744073709551616 + 9479114073622023663) * 18446744073709551616 + 4979748120815795291) * 18446744073709551616 + 5287465674081454595) * 18446744073709551616 + 6616569225883234117) * 18446744073709551616 + 1882091449478832177) * 18446744073709551616 + 17351351223307608868) * 18446744073709551616 + 10666273951636735000) * 18446744073709551616 + 5518651277998764292) * 18446744073709551616 + 13327375525883343632) * 18446744073709551616 + 14255616354701350616) * 18446744073709551616 + 8153284741614960816) * 18446744073709551616 + 17649978477461623108) * 18446744073709551616 + 9773451147083764351) * 18446744073709551616 + 838989216071835747) * 18446744073709551616 + 17319933783395624057) * 18446744073709551616 + 2885240879543391269) * 18446744073709551616 + 4400105219131884425) * 18446744073709551616 + 921744209464255263) * 18446744073709551616 + 14323190114551864845) * 18446744073709551616 + 3182947590797987916) * 18446744073709551616 + 7098452940233976586) * 18446744073709551616 + 15155902802125461632) * 18446744073709551616 + 6132293257397291106) * 18446744073709551616 + 9414026413472467538) * 18446744073709551616 + 6238159072919379026) * 18446744073709551616 + 8840727646293035746) * 18446744073709551616 + 9445601986055097400) * 18446744073709551616 + 10397878146990746162) * 18446744073709551616 + 5509701116117807369) * 18446744073709551616 + 10115387197627782926) * 18446744073709551616 + 14309648561286552040) * 18446744073709551616 + 11111278050860392646) * 18446744073709551616 + 13912052497689350884) * 18446744073709551616 + 11755319992843415698) * 18446744073709551616 + 17629544328997785441) * 18446744073709551616 + 6095067144180616314) * 18446744073709551616 + 979704512308613413) * 18446744073709551616 + 80476976347956311) * 18446744073709551616 + 11693677021276307210) * 18446744073709551616 + 2643683566242915312) * 18446744073709551616 + 7549405687957438497) * 18446744073709551616 + 9832014466473009341) * 18446744073709551616 + 3188682815851241616) * 18446744073709551616 + 7476535406581328775) * 18446744073709551616 + 12848786361332645164) * 18446744073709551616 + 4213724875548302633) * 18446744073709551616 + 8156672325062738345) * 18446744073709551616 + 3174411763446536245) * 18446744073709551616 + 1880367416715012033) * 18446744073709551616 + 11009578710717580053) * 18446744073709551616 + 884438461802622866) * 18446744073709551616 + 13284815229520839011) * 18446744073709551616 + 15403075597094570506) * 18446744073709551616 + 6811716586284993016) * 18446744073709551616 + 5517991708412922249) * 18446744073709551616 + 9390475283671681222) * 18446744073709551616 + 11389899415781789760) * 18446744073709551616 + 3634510885138515265) * 18446744073709551616 + 16251876363592967328) * 18446744073709551616 + 1062071180138657524) * 18446744073709551616 + 5794418104156193171) * 18446744073709551616 + 2252647855078931467) * 18446744073709551616 + 14501615514854028368) * 18446744073709551616 + 5902108715191969313) * 18446744073709551616 + 9379941410728445872) * 18446744073709551616 + 16144896655834165296) * 18446744073709551616 + 14123390222706648512) * 18446744073709551616 + 17241329266344669484) * 18446744073709551616 + 676129354344832391) * 18446744073709551616 + 2320213765022662758) * 18446744073709551616 + 4575952332916293637) * 18446744073709551616 + 1898276262100362848) * 18446744073709551616 + 1208864731557789823) 16 5 13 9 1 6
def s51Data : (Nat → Nat × Nat) := fun i => decodeNode 9 22 ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((26247610489 * 18446744073709551616 + 14950304649186058276) * 18446744073709551616 + 7785687627386484103) * 18446744073709551616 + 1859991487712958586) * 18446744073709551616 + 2740870935264648996) * 18446744073709551616 + 12209111415256454403) * 18446744073709551616 + 1176605677878707462) * 18446744073709551616 + 5373861630371873078) * 18446744073709551616 + 82409133406424395) * 18446744073709551616 + 16913600087569753682) * 18446744073709551616 + 8183966220339720596) * 18446744073709551616 + 10856932081264028345) * 18446744073709551616 + 2463755464778791598) * 18446744073709551616 + 4928240987871134921) * 18446744073709551616 + 10407845409531168682) * 18446744073709551616 + 16426398671926738654) * 18446744073709551616 + 9870335827948310362) * 18446744073709551616 + 12555147986866987972) * 18446744073709551616 + 14289669478269602022) * 18446744073709551616 + 12313851054194170169) * 18446744073709551616 + 4632766957073640334) * 18446744073709551616 + 1158753589743686275) * 18446744073709551616 + 9072798111767094432) * 18446744073709551616 + 15540483372413167522) * 18446744073709551616 + 3795048818882585606) * 18446744073709551616 + 905243532849628842) * 18446744073709551616 + 16362221812817866916) * 18446744073709551616 + 11583111057308552144) * 18446744073709551616 + 1742682261979587313) * 18446744073709551616 + 16756703050151793340) * 18446744073709551616 + 138186641977119407) * 18446744073709551616 + 20472909913915915) * 18446744073709551616 + 769600692555808906) * 18446744073709551616 + 13739227684841137312) * 18446744073709551616 + 12428284270832433448) * 18446744073709551616 + 3067677756115559626) * 18446744073709551616 + 9987486619673864338) * 18446744073709551616 + 9412148882056161496) * 18446744073709551616 + 12150204518072166857) * 18446744073709551616 + 2893174120178156133) * 18446744073709551616 + 16801109023966267544) * 18446744073709551616 + 3549506703961172005) * 18446744073709551616 + 11426923400499037097) * 18446744073709551616 + 5271503627151743138) * 18446744073709551616 + 4776640227536179858) * 18446744073709551616 + 9985186340532648234) * 18446744073709551616 + 2263824594998781418) * 18446744073709551616 + 14380014630841382912) * 18446744073709551616 + 9356979773467303268) * 18446744073709551616 + 11562054030172227386) * 18446744073709551616 + 12545942984979419586) * 18446744073709551616 + 5334214732728154222) * 18446744073709551616 + 5353014040450378266) * 18446744073709551616 + 11862596877577094438) * 18446744073709551616 + 10380262909743168033) * 18446744073709551616 + 11242434209166966840) * 18446744073709551616 + 7102881974448427792) * 18446744073709551616 + 1747463042744026698) * 18446744073709551616 + 434925120921820794) * 18446744073709551616 + 5869853488063846144) * 18446744073709551616 + 9681614610649793961) * 18446744073709551616 + 2888472813467378010) * 18446744073709551616 + 5369764325083104336) * 18446744073709551616 + 8867939524056624659) * 18446744073709551616 + 16045849910745762532) * 18446744073709551616 + 17297644197520589633) * 18446744073709551616 + 4227829918535491268) * 18446744073709551616 + 5654868811479048596) * 18446744073709551616 + 10630228289203023874) * 18446744073709551616 + 345279716541876858) * 18446744073709551616 + 2965945692542964394) * 18446744073709551616 + 13278743315701974137) * 18446744073709551616 + 2887229738003915029) * 18446744073709551616 + 2964585871239448642) * 18446744073709551616 + 10556726335254929423) * 18446744073709551616 + 8129064032825108611) * 18446744073709551616 + 14714402283802301200) * 18446744073709551616 + 17170751690220956344) * 18446744073709551616 + 4220639117203185679) * 18446744073709551616 + 10268271173645165669) * 18446744073709551616 + 259282494964118954) * 18446744073709551616 + 16201218087653018956) * 18446744073709551616 + 10967700680439137113) * 18446744073709551616 + 2885976766883188946) * 18446744073709551616 + 5333162617960314930) * 18446744073709551616 + 8843039872570073740) * 18446744073709551616 + 11423435748113123427) * 18446744073709551616 + 2314582478665423456) * 18446744073709551616 + 14054893287828602936) * 18446744073709551616 + 3434804746863697935) * 18446744073709551616 + 10052098340400707341) * 18446744073709551616 + 201164496256117882) * 18446744073709551616 + 2356134133008927460) * 18446744073709551616 + 12406170679893484215) * 18446744073709551616 + 11712418457353582766) * 18446744073709551616 + 12358626319047893034) * 18446744073709551616 + 10567879364573734922) * 18446744073709551616 + 5066595394681719490) * 18446744073709551616 + 9883300997297031768) * 18446744073709551616 + 11323600301510468780) * 18446744073709551616 + 2793147192595072932) * 18446744073709551616 + 662257996832738890) * 18446744073709551616 + 159361604055606067) * 18446744073709551616 + 1192551211628923078) * 18446744073709551616 + 2892343267071549993) * 18446744073709551616 + 2884730032070729865) * 18446744073709551616 + 2981986192357228066) * 18446744073709551616 + 1925438808646587272) * 18446744073709551616 + 9667577039272192898) * 18446744073709551616 + 1813552400345143984) * 18446744073709551616 + 9731436614710207660) * 18446744073709551616 + 2320216378369510062) * 18446744073709551616 + 568770903581163082) * 18446744073709551616 + 141770513328775034) * 18446744073709551616 + 5799837395815663552) * 18446744073709551616 + 11393828126971970042) * 18446744073709551616 + 12684261529199747193) * 18446744073709551616 + 16753902569748999196) * 18446744073709551616 + 10558810590505084806) * 18446744073709551616 + 16474759603396667745) * 18446744073709551616 + 12080068853449247312) * 18446744073709551616 + 7550673603239781538) * 18446744073709551616 + 1842676372743493538) * 18446744073709551616 + 452213847157138530) * 18446744073709551616 + 9338110498672481938) * 18446744073709551616 + 12707550668079072612) * 18446744073709551616 + 12255581565803233610) * 18446744073709551616 + 12539398690220187724) * 18446744073709551616 + 14492929594931588626) * 18446744073709551616 + 10570030007145966468) * 18446744073709551616 + 11433533769194769089) * 18446744073709551616 + 2746215663039295896) * 18446744073709551616 + 5380536124878120096) * 18446744073709551616 + 1259512860116064552) * 18446744073709551616 + 296839622966133224) * 18446744073709551616 + 9295466482326572922) * 18446744073709551616 + 6358494576719856606) * 18446744073709551616 + 9804109856049987833) * 18446744073709551616 + 2919357990810835001) * 18446744073709551616 + 16753640364078568462) * 18446744073709551616 + 3530885365761449859) * 18446744073709551616 + 6373171136170445472) * 18446744073709551616 + 13122366621384086192) * 18446744073709551616 + 3047389529607678648) * 18446744073709551616 + 683060766491842091) * 18446744073709551616 + 9392446179176359303) * 18446744073709551616 + 40982657038289042) * 18446744073709551616 + 9809379576020009508) * 18446744073709551616 + 11531319889782939767) * 18446744073709551616 + 11673823391006238746) * 18446744073709551616 + 5332375919348582406) * 18446744073709551616 + 12312865892078266369) * 18446744073709551616 + 6822396508534859936) * 18446744073709551616 + 6314611081340066488) * 18446744073709551616 + 1471199685124376190) * 18446744073709551616 + 367386504812581258) * 18446744073709551616 + 102096271350174282) * 18446744073709551616 + 2326434667788371066) * 18446744073709551616 + 6346109812230717714) * 18446744073709551616 + 10809846335384559681) * 18446744073709551616 + 12358166188354336784) * 18446744073709551616 + 7593141148689255940) * 18446744073709551616 + 1776688068242679680) * 18446744073709551616 + 16039010946119493760) * 18446744073709551616 + 3683663872696488576) * 18446744073709551616 + 714207739261263496) * 18446744073709551616 + 171796533759452703) * 18446744073709551616 + 9266281587870271687) * 18446744073709551616 + 16150780728580244114) * 18446744073709551616 + 9224930457519489112) * 18446744073709551616 + 9079645835469717521) * 18446744073709551616 + 11925609320275351556) * 18446744073709551616 + 7160742691926507008) i
def s51Tags := dagTraceTags s51Mask 64 (dagTagBases s51StockWords ((((((72910490787883962 * 18446744073709551616 + 14018626985312125) * 18446744073709551616 + 1642898357448832847) * 18446744073709551616 + 7951517148557202914) * 18446744073709551616 + 12391603146872834695) * 18446744073709551616 + 17721149753394472993) * 18446744073709551616 + 15690256327886065918) ((((((1236070682032319422 * 18446744073709551616 + 446927287193108319) * 18446744073709551616 + 1719460105299162991) * 18446744073709551616 + 17211067790933219299) * 18446744073709551616 + 17005545381967683231) * 18446744073709551616 + 18297628168757783009) * 18446744073709551616 + 18014398509456783614) 64) 12 s51Data
def s51States := dagTrace s51Mask s51StockWords 12 s51Data
def s51Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 3, 5, 4, 6] 0 i.val)
def s51Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 3, 5, 4, 6] 0 i.val)
def s51MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [0, 2]), s51Move0Map, s51Move0Inverse)]
def s51Moves := dagMoves s51MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Autos : DagMovesOK s51Mask s51Goal 128 s51Moves := dagMovesOfCheck (by decide +kernel)
def s51Check := dagCheckNode s51Mask s51Goal s51Chart (dagKnownCloses s51Goal s51Cuts) 502 s51States s51Moves s51Links s51Sample s51Tags
def s51RootAt (token : Nat) : Bool :=
  let s := rootState s51StockWords 12 token
  !dagAllowedRoot s51Witnesses s.2.1 || dagLocal s51Mask s51Goal s51Chart (dagKnownCloses s51Goal s51Cuts) s ||
  dagRef 502 s51States s51Moves s51Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51RootBlock0 : treeBlock 0 64 s51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51RootBlock64 : treeBlock 64 64 s51RootAt = true := by decide +kernel
theorem s51Roots : dagCheckRoots s51Mask s51Goal s51Chart (dagKnownCloses s51Goal s51Cuts) s51Witnesses (dagRef 502 s51States s51Moves s51Links 0) s51StockWords 12 = true := (@treeBlock_merge 0 64 64 s51RootAt s51RootBlock0 s51RootBlock64)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Block0 : treeBlock 0 16 s51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Block16 : treeBlock 16 16 s51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Block32 : treeBlock 32 16 s51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Block48 : treeBlock 48 16 s51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Block64 : treeBlock 64 16 s51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Block80 : treeBlock 80 16 s51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Block96 : treeBlock 96 16 s51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Block112 : treeBlock 112 16 s51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Block128 : treeBlock 128 16 s51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Block144 : treeBlock 144 16 s51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Block160 : treeBlock 160 16 s51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Block176 : treeBlock 176 16 s51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Block192 : treeBlock 192 16 s51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Block208 : treeBlock 208 16 s51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Block224 : treeBlock 224 16 s51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Block240 : treeBlock 240 16 s51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Block256 : treeBlock 256 16 s51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Block272 : treeBlock 272 16 s51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Block288 : treeBlock 288 16 s51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Block304 : treeBlock 304 16 s51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Block320 : treeBlock 320 16 s51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Block336 : treeBlock 336 16 s51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Block352 : treeBlock 352 16 s51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Block368 : treeBlock 368 16 s51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Block384 : treeBlock 384 16 s51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Block400 : treeBlock 400 16 s51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Block416 : treeBlock 416 16 s51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Block432 : treeBlock 432 16 s51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Block448 : treeBlock 448 16 s51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Block464 : treeBlock 464 16 s51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Block480 : treeBlock 480 16 s51Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Block496 : treeBlock 496 6 s51Check = true := by decide +kernel
theorem s51Blocks : treeBlock 0 502 s51Check = true := (@treeBlock_merge 0 256 246 s51Check (@treeBlock_merge 0 128 128 s51Check (@treeBlock_merge 0 64 64 s51Check (@treeBlock_merge 0 32 32 s51Check (@treeBlock_merge 0 16 16 s51Check s51Block0 s51Block16) (@treeBlock_merge 32 16 16 s51Check s51Block32 s51Block48)) (@treeBlock_merge 64 32 32 s51Check (@treeBlock_merge 64 16 16 s51Check s51Block64 s51Block80) (@treeBlock_merge 96 16 16 s51Check s51Block96 s51Block112))) (@treeBlock_merge 128 64 64 s51Check (@treeBlock_merge 128 32 32 s51Check (@treeBlock_merge 128 16 16 s51Check s51Block128 s51Block144) (@treeBlock_merge 160 16 16 s51Check s51Block160 s51Block176)) (@treeBlock_merge 192 32 32 s51Check (@treeBlock_merge 192 16 16 s51Check s51Block192 s51Block208) (@treeBlock_merge 224 16 16 s51Check s51Block224 s51Block240)))) (@treeBlock_merge 256 128 118 s51Check (@treeBlock_merge 256 64 64 s51Check (@treeBlock_merge 256 32 32 s51Check (@treeBlock_merge 256 16 16 s51Check s51Block256 s51Block272) (@treeBlock_merge 288 16 16 s51Check s51Block288 s51Block304)) (@treeBlock_merge 320 32 32 s51Check (@treeBlock_merge 320 16 16 s51Check s51Block320 s51Block336) (@treeBlock_merge 352 16 16 s51Check s51Block352 s51Block368))) (@treeBlock_merge 384 64 54 s51Check (@treeBlock_merge 384 32 32 s51Check (@treeBlock_merge 384 16 16 s51Check s51Block384 s51Block400) (@treeBlock_merge 416 16 16 s51Check s51Block416 s51Block432)) (@treeBlock_merge 448 32 22 s51Check (@treeBlock_merge 448 16 16 s51Check s51Block448 s51Block464) (@treeBlock_merge 480 16 6 s51Check s51Block480 s51Block496)))))
theorem s51Known : Known s51Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s40Stock) s42Stock) s45Stock) s50Stock) s41Stock) s32Stock) s33Stock) s34Stock) s5Stock) s31Stock) s35Stock) s49Stock) s44Stock) s48Stock) s30Stock) s47Stock) s46Stock) s43Stock) s37Stock) s36Stock) s29Stock) s16Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Stock : Lower s51Mask s51StockWords s51Goal 13 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((240765968718462975 * 18446744073709551616 + 288089636515839999) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t := by
  intro t h
  let raw : List (BitVec 128) := [(12297829382473034410 * 18446744073709551616 + 12297829382473034410), (14757395258967641292 * 18446744073709551616 + 14757395258967641292), (17361641481138401520 * 18446744073709551616 + 17361641481138401520), (18374966859414961920 * 18446744073709551616 + 18374966859414961920), (18446462603027742720 * 18446744073709551616 + 18446462603027742720), (18446744069414584320 * 18446744073709551616 + 18446744069414584320), (18446744073709551615 * 18446744073709551616 + 0)]
  let goal : BitVec 128 := (240765968718462975 * 18446744073709551616 + 288089636515839999)
  have root : Lower (fullMask 128) (raw.map BitVec.toNat) goal.toNat 13 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s51Stock
  exact hcsLower (n := 7) raw goal 13 _ (by decide +kernel) (by decide +kernel) root t h

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.and, [7, 2]⟩, ⟨.and, [8, 3]⟩, ⟨.and, [0, 6]⟩, ⟨.and, [1, 4]⟩, ⟨.and, [2, 5]⟩, ⟨.or, [11, 12]⟩, ⟨.and, [3, 4]⟩, ⟨.and, [14, 5]⟩, ⟨.or, [10, 15]⟩, ⟨.and, [13, 16]⟩, ⟨.or, [9, 17]⟩, ⟨.not, [18]⟩], 19⟩
end PEqualNP.Outside.V_meta_95912__k13_aux

open PEqualNP.Outside.V_meta_95912__k13_aux in
theorem PEqualNP.Outside.V_meta_95912__k13 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((240765968718462975 * 18446744073709551616 + 288089636515839999) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 13 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((240765968718462975 * 18446744073709551616 + 288089636515839999) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 13 ≤ t := by
  exact ⟨⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩, lower⟩
