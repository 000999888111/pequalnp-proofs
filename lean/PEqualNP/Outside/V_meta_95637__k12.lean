import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_95637__k12_aux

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

def moveStage0 : (List (Nat × Nat) × List (Nat × Nat)) := ([((11068046444225730969 * 18446744073709551616 + 11068046444225730969), 0), ((2459565876494606882 * 18446744073709551616 + 2459565876494606882), 1)], [((4919131752989213764 * 18446744073709551616 + 4919131752989213764), 1)])
def moveStage1 : (List (Nat × Nat) × List (Nat × Nat)) := ([((18374687579166474495 * 18446744073709551616 + 18374687579166474495), 0), ((280375465148160 * 18446744073709551616 + 280375465148160), 8)], [((71776119077928960 * 18446744073709551616 + 71776119077928960), 8)])
def moveStage2 : (List (Nat × Nat) × List (Nat × Nat)) := ([((12273903644374837845 * 18446744073709551616 + 12273903644374837845), 0), ((47851476196393130 * 18446744073709551616 + 47851476196393130), 7)], [((6124988953138320640 * 18446744073709551616 + 6124988953138320640), 7)])
def moveStage3 : (List (Nat × Nat) × List (Nat × Nat)) := ([((14757226376558555955 * 18446744073709551616 + 14757226376558555955), 0), ((225176545447116 * 18446744073709551616 + 225176545447116), 14)], [((3689292520605548544 * 18446744073709551616 + 3689292520605548544), 14)])
def moveStage4 : (List (Nat × Nat) × List (Nat × Nat)) := ([((12297735558912431445 * 18446744073709551616 + 12297735558912431445), 0), ((187647121205930 * 18446744073709551616 + 187647121205930), 15)], [((6148820867675914240 * 18446744073709551616 + 6148820867675914240), 15)])
def moveStage5 : (List (Nat × Nat) × List (Nat × Nat)) := ([((14714328930390887475 * 18446744073709551616 + 14714328930390887475), 0), ((57421771435671756 * 18446744073709551616 + 57421771435671756), 6)], [((3674993371882992384 * 18446744073709551616 + 3674993371882992384), 6)])
def moveStage6 : (List (Nat × Nat) × List (Nat × Nat)) := ([((4294967295 * 18446744073709551616 + 4294967295), 32)], [((18446744069414584320 * 18446744073709551616 + 18446744069414584320), 32)])
def moveStage7 : (List (Nat × Nat) × List (Nat × Nat)) := ([((14106333703424951235 * 18446744073709551616 + 14106333703424951235), 0), ((868082074056920076 * 18446744073709551616 + 868082074056920076), 2)], [((3472328296227680304 * 18446744073709551616 + 3472328296227680304), 2)])
def moveStage8 : (List (Nat × Nat) × List (Nat × Nat)) := ([(0xffffffffffffffff, 64)], [((18446744073709551615 * 18446744073709551616 + 0), 64)])
def moveStage9 : (List (Nat × Nat) × List (Nat × Nat)) := ([((18374966855153418495 * 18446744073709551616 + 18374966855153418495), 0), ((4278255360 * 18446744073709551616 + 4278255360), 24)], [((71777214277877760 * 18446744073709551616 + 71777214277877760), 24)])
def moveStage10 : (List (Nat × Nat) × List (Nat × Nat)) := ([((18446462603027742720 * 18446744073709551616 + 281470681808895), 0), (0xffff0000ffff0000, 48)], [((281470681808895 * 18446744073709551616 + 0), 48)])
def moveStage11 : (List (Nat × Nat) × List (Nat × Nat)) := ([((14757395256390660915 * 18446744073709551616 + 14757395256390660915), 0), ((3435973836 * 18446744073709551616 + 3435973836), 30)], [((3689348813882916864 * 18446744073709551616 + 3689348813882916864), 30)])
def moveStage12 : (List (Nat × Nat) × List (Nat × Nat)) := ([((281470681808895 * 18446744073709551616 + 281470681808895), 16)], [((18446462603027742720 * 18446744073709551616 + 18446462603027742720), 16)])
def moveStage13 : (List (Nat × Nat) × List (Nat × Nat)) := ([((71777214294589695 * 18446744073709551616 + 71777214294589695), 8)], [((18374966859414961920 * 18446744073709551616 + 18374966859414961920), 8)])
def moveStages : Array (List (Nat × Nat) × List (Nat × Nat)) := #[moveStage0, moveStage1, moveStage2, moveStage3, moveStage4, moveStage5, moveStage6, moveStage7, moveStage8, moveStage9, moveStage10, moveStage11, moveStage12, moveStage13]
def sBase : List Nat := [(12297829382473034410 * 18446744073709551616 + 12297829382473034410), (14757395258967641292 * 18446744073709551616 + 14757395258967641292), (17361641481138401520 * 18446744073709551616 + 17361641481138401520), (18374966859414961920 * 18446744073709551616 + 18374966859414961920), (18446462603027742720 * 18446744073709551616 + 18446462603027742720), (18446744069414584320 * 18446744073709551616 + 18446744069414584320), (18446744073709551615 * 18446744073709551616 + 0)]
def sGoal : Nat := (519980450718898047 * 18446744073709551616 + 538030033604671359)
def s0Mask : Nat := (17361641477096079360 * 18446744073709551616 + 17361641477096079360)
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [0, 1, 3, 4, 6]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0StockWords, 8, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s0Sample : (Nat × Nat) := ((((((((80020 * 18446744073709551616 + 8659317665034326960) * 18446744073709551616 + 15598274718502085329) * 18446744073709551616 + 16768163850012560806) * 18446744073709551616 + 13972651955943872838) * 18446744073709551616 + 16380702046219017101) * 18446744073709551616 + 9782772190014238227) * 18446744073709551616 + 10199992225920248933), 26)
def s0Witnesses := unpackWitnesses s0StockWords [19495, 281127, 550972, 809020, 1071725]
def s0Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks ((((1753202712780 * 18446744073709551616 + 1838366287756105779) * 18446744073709551616 + 459591571939023963) * 18446744073709551616 + 4854995971607630850) * 18446744073709551616 + 8126808203934691329) (((((((((((((((455 * 18446744073709551616 + 1020286743009567330) * 18446744073709551616 + 9457595267790930754) * 18446744073709551616 + 17904580989092987216) * 18446744073709551616 + 4623164390483529754) * 18446744073709551616 + 1297742821549296391) * 18446744073709551616 + 12754443820188369712) * 18446744073709551616 + 16455621332524937831) * 18446744073709551616 + 9965182610766706578) * 18446744073709551616 + 14299237427935691362) * 18446744073709551616 + 1741838249637484954) * 18446744073709551616 + 7145887031037295929) * 18446744073709551616 + 10205773943062145037) * 18446744073709551616 + 14159766379675124961) * 18446744073709551616 + 9258318972481253472) * 18446744073709551616 + 2163982097004363807) 11 5 12 5 2 6
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 4 16 ((((((868942666 * 18446744073709551616 + 14107863421530170309) * 18446744073709551616 + 289359045297607362) * 18446744073709551616 + 7062261325216531345) * 18446744073709551616 + 14087544893311353521) * 18446744073709551616 + 175923995071283505) * 18446744073709551616 + 67836092165980656) i
def s0Tags := dagTraceTags s0Mask 26 (dagTagBases s0StockWords (602135500084614268 * 18446744073709551616 + 2549747742227180545) (7519647213651252734 * 18446744073709551616 + 2831240791967329470) 26) 7 s0Data
def s0States := dagTrace s0Mask s0StockWords 7 s0Data
def s0Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [1, 0, 2, 4, 3, 5, 6] 0 i.val)
def s0Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [1, 0, 2, 4, 3, 5, 6] 0 i.val)
def s0Move1Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [3, 4, 2, 0, 1, 5, 6] 0 i.val)
def s0Move1Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [3, 4, 2, 0, 1, 5, 6] 0 i.val)
def s0Move2Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [4, 3, 2, 1, 0, 5, 6] 0 i.val)
def s0Move2Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [4, 3, 2, 1, 0, 5, 6] 0 i.val)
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
def s1Mask : Nat := (4042322160 * 18446744073709551616 + 4042322160)
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [0, 1, 3, 4, 6]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 8, s1Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 8 := dagShiftLower (width := 128) (moveSchedule moveStages [6]) s0Stock (by decide +kernel)
def s2Mask : Nat := (2863267840 * 18446744073709551616 + 0)
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [1, 2, 3]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 5, s2Goal)
def s2Cuts : List (Nat × List Nat × Nat × Nat) := []
def s2Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s2Sample : (Nat × Nat) := ((2994879222574 * 18446744073709551616 + 10757662803925187161), 6)
def s2Witnesses := unpackWitnesses s2StockWords [43607, 304727, 566875]
def s2Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x40e1 0xb881b142020007 5 2 11 1 2 3
def s2Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x22e i
def s2Tags := dagTraceTags s2Mask 6 (dagTagBases s2StockWords 0x3330 0x1bb76 6) 4 s2Data
def s2States := dagTrace s2Mask s2StockWords 4 s2Data
def s2Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 3, 4, 5, 6] 0 i.val)
def s2Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 1, 3, 4, 5, 6] 0 i.val)
def s2Move1Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 3, 1, 2, 4, 5, 6] 0 i.val)
def s2Move1Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 2, 3, 1, 4, 5, 6] 0 i.val)
def s2MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [7]), s2Move0Map, s2Move0Inverse), ((moveSchedule moveStages [7, 5]), s2Move1Map, s2Move1Inverse)]
def s2Moves := dagMoves s2MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Autos : DagMovesOK s2Mask s2Goal 128 s2Moves := dagMovesOfCheck (by decide +kernel)
def s2Check := dagCheckNode s2Mask s2Goal s2Chart (dagKnownCloses s2Goal s2Cuts) 2 s2States s2Moves s2Links s2Sample s2Tags
def s2RootAt (token : Nat) : Bool :=
  let s := rootState s2StockWords 4 token
  !dagAllowedRoot s2Witnesses s.2.1 || dagLocal s2Mask s2Goal s2Chart (dagKnownCloses s2Goal s2Cuts) s ||
  dagRef 2 s2States s2Moves s2Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2RootBlock0 : treeBlock 0 8 s2RootAt = true := by decide +kernel
theorem s2Roots : dagCheckRoots s2Mask s2Goal s2Chart (dagKnownCloses s2Goal s2Cuts) s2Witnesses (dagRef 2 s2States s2Moves s2Links 0) s2StockWords 4 = true := s2RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Block0 : treeBlock 0 2 s2Check = true := by decide +kernel
theorem s2Blocks : treeBlock 0 2 s2Check = true := s2Block0
theorem s2Known : Known s2Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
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
def s3Mask : Nat := 0xcccc0000
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [0, 2, 3]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 5, s3Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [0, 8]) s2Stock (by decide +kernel)
def s4Mask : Nat := (3435921408 * 18446744073709551616 + 3435921408)
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [0, 2, 3, 6]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4StockWords, 6, s4Goal)
def s4Witnesses := unpackWitnesses s4StockWords [11287, 271895, 534043, 797782]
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
def s5Mask : Nat := (4294901760 * 18446744073709551616 + 0)
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [0, 1, 2, 3]
def s5Fact : (Nat × List Nat × Nat × Nat) := (s5Mask, s5StockWords, 6, s5Goal)
def s5Witnesses := unpackWitnesses s5StockWords [46171, 305238, 566358, 829019]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5StockWords s5Goal 6 := by
  apply essentialLift (witnesses := s5Witnesses) (cut := s2Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s2StockWords) (by decide +kernel)
  · exact s2Stock
  · decide +kernel
def s6Mask : Nat := 0xaaaa0000
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [1, 2, 3]
def s6Fact : (Nat × List Nat × Nat × Nat) := (s6Mask, s6StockWords, 5, s6Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6StockWords s6Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [8]) s2Stock (by decide +kernel)
def s7Mask : Nat := 0xffff0000
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [0, 1, 2, 3]
def s7Fact : (Nat × List Nat × Nat × Nat) := (s7Mask, s7StockWords, 6, s7Goal)
def s7Witnesses := unpackWitnesses s7StockWords [11287, 272919, 534039, 796187]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7StockWords s7Goal 6 := by
  apply essentialLift (witnesses := s7Witnesses) (cut := s6Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s6StockWords) (by decide +kernel)
  · exact s6Stock
  · decide +kernel
def s8Mask : Nat := (4294901760 * 18446744073709551616 + 4294901760)
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [0, 1, 2, 3, 6]
def s8Fact : (Nat × List Nat × Nat × Nat) := (s8Mask, s8StockWords, 8, s8Goal)
def s8Cuts : List (Nat × List Nat × Nat × Nat) := [s4Fact, s5Fact, s2Fact, s7Fact]
def s8Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s8Sample : (Nat × Nat) := ((((((49472037168 * 18446744073709551616 + 13282302860294718177) * 18446744073709551616 + 6980685715685082691) * 18446744073709551616 + 7034861661711444756) * 18446744073709551616 + 9484951283421566251) * 18446744073709551616 + 1624503840165639769), 20)
def s8Witnesses := unpackWitnesses s8StockWords [11287, 272919, 534039, 796187, 1059926]
def s8Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x162c58b14614080e4701 ((136428667113844796 * 18446744073709551616 + 10816040241207730865) * 18446744073709551616 + 12770124436854538271) 7 3 12 4 1 4
def s8Data : (Nat → Nat × Nat) := fun i => decodeNode 3 15 ((836225 * 18446744073709551616 + 9624972119138568981) * 18446744073709551616 + 10819665293245186296) i
def s8Tags := dagTraceTags s8Mask 20 (dagTagBases s8StockWords (329188064 * 18446744073709551616 + 15262825359717828947) (2442089207 * 18446744073709551616 + 6625070951887163223) 20) 7 s8Data
def s8States := dagTrace s8Mask s8StockWords 7 s8Data
def s8MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s8Moves := dagMoves s8MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Autos : DagMovesOK s8Mask s8Goal 128 s8Moves := dagMovesOfCheck (by decide +kernel)
def s8Check := dagCheckNode s8Mask s8Goal s8Chart (dagKnownCloses s8Goal s8Cuts) 10 s8States s8Moves s8Links s8Sample s8Tags
def s8RootAt (token : Nat) : Bool :=
  let s := rootState s8StockWords 7 token
  !dagAllowedRoot s8Witnesses s.2.1 || dagLocal s8Mask s8Goal s8Chart (dagKnownCloses s8Goal s8Cuts) s ||
  dagRef 10 s8States s8Moves s8Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8RootBlock0 : treeBlock 0 32 s8RootAt = true := by decide +kernel
theorem s8Roots : dagCheckRoots s8Mask s8Goal s8Chart (dagKnownCloses s8Goal s8Cuts) s8Witnesses (dagRef 10 s8States s8Moves s8Links 0) s8StockWords 7 = true := s8RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Block0 : treeBlock 0 10 s8Check = true := by decide +kernel
theorem s8Blocks : treeBlock 0 10 s8Check = true := s8Block0
theorem s8Known : Known s8Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s7Stock) s2Stock) s5Stock) s4Stock)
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
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s9Mask : Nat := (57420895262343168 * 18446744073709551616 + 57420895262343168)
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [0, 2, 5, 6]
def s9Fact : (Nat × List Nat × Nat × Nat) := (s9Mask, s9StockWords, 5, s9Goal)
def s9Cuts : List (Nat × List Nat × Nat × Nat) := []
def s9Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s9Sample : (Nat × Nat) := (((2948 * 18446744073709551616 + 14294760260570453529) * 18446744073709551616 + 10128247444552084594), 8)
def s9Witnesses := unpackWitnesses s9StockWords [11287, 271895, 534067, 797782]
def s9Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x9 0xf 2 1 4 1 1 2
def s9Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x1e i
def s9Tags := dagTraceTags s9Mask 8 (dagTagBases s9StockWords 0x30f34c0 0x174fb5ea 8) 4 s9Data
def s9States := dagTrace s9Mask s9StockWords 4 s9Data
def s9MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s9Moves := dagMoves s9MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Autos : DagMovesOK s9Mask s9Goal 128 s9Moves := dagMovesOfCheck (by decide +kernel)
def s9Check := dagCheckNode s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) 1 s9States s9Moves s9Links s9Sample s9Tags
def s9RootAt (token : Nat) : Bool :=
  let s := rootState s9StockWords 4 token
  !dagAllowedRoot s9Witnesses s.2.1 || dagLocal s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) s ||
  dagRef 1 s9States s9Moves s9Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9RootBlock0 : treeBlock 0 16 s9RootAt = true := by decide +kernel
theorem s9Roots : dagCheckRoots s9Mask s9Goal s9Chart (dagKnownCloses s9Goal s9Cuts) s9Witnesses (dagRef 1 s9States s9Moves s9Links 0) s9StockWords 4 = true := s9RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Block0 : treeBlock 0 1 s9Check = true := by decide +kernel
theorem s9Blocks : treeBlock 0 1 s9Check = true := s9Block0
theorem s9Known : Known s9Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 5 := by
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
    exact False.elim h
def s10Mask : Nat := (3435973836 * 18446744073709551616 + 0)
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [0, 2, 3, 4]
def s10Fact : (Nat × List Nat × Nat × Nat) := (s10Mask, s10StockWords, 5, s10Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [9, 10]) s9Stock (by decide +kernel)
def s11Mask : Nat := (4278255360 * 18446744073709551616 + 0)
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [0, 1, 2, 4]
def s11Fact : (Nat × List Nat × Nat × Nat) := (s11Mask, s11StockWords, 5, s11Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [11, 5, 10]) s9Stock (by decide +kernel)
def s12Mask : Nat := 0xaaaa0000000000000000
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [1, 2, 3]
def s12Fact : (Nat × List Nat × Nat × Nat) := (s12Mask, s12StockWords, 5, s12Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12StockWords s12Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [12]) s2Stock (by decide +kernel)
def s13Mask : Nat := 0xffff0000000000000000
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [0, 1, 2, 3]
def s13Fact : (Nat × List Nat × Nat × Nat) := (s13Mask, s13StockWords, 6, s13Goal)
def s13Witnesses := unpackWitnesses s13StockWords [35911, 297543, 558663, 820811]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13StockWords s13Goal 6 := by
  apply essentialLift (witnesses := s13Witnesses) (cut := s12Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s12StockWords) (by decide +kernel)
  · exact s12Stock
  · decide +kernel
def s14Mask : Nat := (4294967295 * 18446744073709551616 + 0)
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14StockWords : List Nat := projectDAGStock s14Mask sBase [0, 1, 2, 3, 4]
def s14Fact : (Nat × List Nat × Nat × Nat) := (s14Mask, s14StockWords, 8, s14Goal)
def s14Cuts : List (Nat × List Nat × Nat × Nat) := [s5Fact, s2Fact, s10Fact, s11Fact, s13Fact]
def s14Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s14Sample : (Nat × Nat) := (((((((569 * 18446744073709551616 + 906986195006317650) * 18446744073709551616 + 12761119166070720868) * 18446744073709551616 + 11698421752142402314) * 18446744073709551616 + 14205014480950340373) * 18446744073709551616 + 830143207851316527) * 18446744073709551616 + 1408330990004780122), 22)
def s14Witnesses := unpackWitnesses s14StockWords [35911, 297543, 558663, 820811, 1084502]
def s14Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x60c182950a108781 ((16801916599470417440 * 18446744073709551616 + 11037379474657199648) * 18446744073709551616 + 3685953419217207327) 7 3 12 3 1 4
def s14Data : (Nat → Nat × Nat) := fun i => decodeNode 2 14 (161394270282072 * 18446744073709551616 + 9309631777021902972) i
def s14Tags := dagTraceTags s14Mask 22 (dagTagBases s14StockWords (34208999612 * 18446744073709551616 + 17910128049948799252) (2774536809918 * 18446744073709551616 + 18000253953538620212) 22) 7 s14Data
def s14States := dagTrace s14Mask s14StockWords 7 s14Data
def s14Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 3, 2, 1, 4, 5, 6] 0 i.val)
def s14Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 3, 2, 1, 4, 5, 6] 0 i.val)
def s14MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [5]), s14Move0Map, s14Move0Inverse)]
def s14Moves := dagMoves s14MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Autos : DagMovesOK s14Mask s14Goal 128 s14Moves := dagMovesOfCheck (by decide +kernel)
def s14Check := dagCheckNode s14Mask s14Goal s14Chart (dagKnownCloses s14Goal s14Cuts) 8 s14States s14Moves s14Links s14Sample s14Tags
def s14RootAt (token : Nat) : Bool :=
  let s := rootState s14StockWords 7 token
  !dagAllowedRoot s14Witnesses s.2.1 || dagLocal s14Mask s14Goal s14Chart (dagKnownCloses s14Goal s14Cuts) s ||
  dagRef 8 s14States s14Moves s14Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14RootBlock0 : treeBlock 0 32 s14RootAt = true := by decide +kernel
theorem s14Roots : dagCheckRoots s14Mask s14Goal s14Chart (dagKnownCloses s14Goal s14Cuts) s14Witnesses (dagRef 8 s14States s14Moves s14Links 0) s14StockWords 7 = true := s14RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Block0 : treeBlock 0 8 s14Check = true := by decide +kernel
theorem s14Blocks : treeBlock 0 8 s14Check = true := s14Block0
theorem s14Known : Known s14Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s13Stock) s11Stock) s10Stock) s2Stock) s5Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14StockWords s14Goal 8 := by
  apply lowerDag _ _ _ _ s14Autos _ _ _ s14Known _ s14Roots s14Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s14StockWords; decide +kernel
  · decide +kernel
  · simp only [s14Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s15Mask : Nat := (2863311530 * 18446744073709551616 + 2863311530)
abbrev s15Goal : Nat := sGoal &&& s15Mask
abbrev s15StockWords : List Nat := projectDAGStock s15Mask sBase [1, 2, 3, 4, 6]
def s15Fact : (Nat × List Nat × Nat × Nat) := (s15Mask, s15StockWords, 7, s15Goal)
def s15Witnesses := unpackWitnesses s15StockWords [2567, 263687, 525835, 793117, 1055309]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : Lower s15Mask s15StockWords s15Goal 7 := by
  apply essentialLift (witnesses := s15Witnesses) (cut := s2Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s2StockWords) (by decide +kernel)
  · exact s2Stock
  · decide +kernel
def s16Mask : Nat := (3435973836 * 18446744073709551616 + 3435973836)
abbrev s16Goal : Nat := sGoal &&& s16Mask
abbrev s16StockWords : List Nat := projectDAGStock s16Mask sBase [0, 2, 3, 4, 6]
def s16Fact : (Nat × List Nat × Nat × Nat) := (s16Mask, s16StockWords, 7, s16Goal)
def s16Witnesses := unpackWitnesses s16StockWords [3079, 263687, 525835, 793630, 1059926]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Stock : Lower s16Mask s16StockWords s16Goal 7 := by
  apply essentialLift (witnesses := s16Witnesses) (cut := s3Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s3StockWords) (by decide +kernel)
  · exact s3Stock
  · decide +kernel
def s17Mask : Nat := (4278255360 * 18446744073709551616 + 4278255360)
abbrev s17Goal : Nat := sGoal &&& s17Mask
abbrev s17StockWords : List Nat := projectDAGStock s17Mask sBase [0, 1, 2, 4, 6]
def s17Fact : (Nat × List Nat × Nat × Nat) := (s17Mask, s17StockWords, 6, s17Goal)
def s17Witnesses := unpackWitnesses s17StockWords [5131, 266763, 536604, 792604, 1055309]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Stock : Lower s17Mask s17StockWords s17Goal 6 := by
  apply essentialLift (witnesses := s17Witnesses) (cut := s11Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s11StockWords) (by decide +kernel)
  · exact s11Stock
  · decide +kernel
def s18Mask : Nat := 0xffffffff
abbrev s18Goal : Nat := sGoal &&& s18Mask
abbrev s18StockWords : List Nat := projectDAGStock s18Mask sBase [0, 1, 2, 3, 4]
def s18Fact : (Nat × List Nat × Nat × Nat) := (s18Mask, s18StockWords, 7, s18Goal)
def s18Witnesses := unpackWitnesses s18StockWords [3079, 264711, 525831, 787979, 1054748]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Stock : Lower s18Mask s18StockWords s18Goal 7 := by
  apply essentialLift (witnesses := s18Witnesses) (cut := s6Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s6StockWords) (by decide +kernel)
  · exact s6Stock
  · decide +kernel
def s19Mask : Nat := 0xffff000000000000ffff
abbrev s19Goal : Nat := sGoal &&& s19Mask
abbrev s19StockWords : List Nat := projectDAGStock s19Mask sBase [0, 1, 2, 3, 6]
def s19Fact : (Nat × List Nat × Nat × Nat) := (s19Mask, s19StockWords, 7, s19Goal)
def s19Witnesses := unpackWitnesses s19StockWords [3079, 264711, 525831, 787979, 1055309]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Stock : Lower s19Mask s19StockWords s19Goal 7 := by
  apply essentialLift (witnesses := s19Witnesses) (cut := s12Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s12StockWords) (by decide +kernel)
  · exact s12Stock
  · decide +kernel
def s20Mask : Nat := (4294967295 * 18446744073709551616 + 4294967295)
abbrev s20Goal : Nat := sGoal &&& s20Mask
abbrev s20StockWords : List Nat := projectDAGStock s20Mask sBase [0, 1, 2, 3, 4, 6]
def s20Fact : (Nat × List Nat × Nat × Nat) := (s20Mask, s20StockWords, 10, s20Goal)
def s20Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact, s8Fact, s14Fact, s15Fact, s16Fact, s17Fact, s18Fact, s19Fact]
def s20Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s20Sample : (Nat × Nat) := ((((((((((((((((14692576 * 18446744073709551616 + 3462710826463453280) * 18446744073709551616 + 6344635185782653280) * 18446744073709551616 + 10401108120235311939) * 18446744073709551616 + 13898866119547299475) * 18446744073709551616 + 848260955680674571) * 18446744073709551616 + 9602735299928534613) * 18446744073709551616 + 3320853617039723694) * 18446744073709551616 + 6134907146898401556) * 18446744073709551616 + 10254184069493772344) * 18446744073709551616 + 3762841217235805410) * 18446744073709551616 + 15658063788190780321) * 18446744073709551616 + 5827755466392240907) * 18446744073709551616 + 9313505981018538897) * 18446744073709551616 + 10062469495269119245) * 18446744073709551616 + 10829861410463594074), 55)
def s20Witnesses := unpackWitnesses s20StockWords [3079, 264711, 525831, 787979, 1054748, 1317453]
def s20Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks (((5244735015 * 18446744073709551616 + 1376277131527493708) * 18446744073709551616 + 2743546822743229557) * 18446744073709551616 + 12904370197918391809) ((((((((((1684915638033263705 * 18446744073709551616 + 10111814835034698516) * 18446744073709551616 + 5586732043876454764) * 18446744073709551616 + 4059085823806685217) * 18446744073709551616 + 5272956823038751244) * 18446744073709551616 + 5849111887333962147) * 18446744073709551616 + 4641240926399630899) * 18446744073709551616 + 2540250916933487434) * 18446744073709551616 + 10575099110117088843) * 18446744073709551616 + 5085339464038028300) * 18446744073709551616 + 703125523691208767) 9 3 12 5 1 4
def s20Data : (Nat → Nat × Nat) := fun i => decodeNode 4 16 (((((10577200180976063189 * 18446744073709551616 + 10576074273297006724) * 18446744073709551616 + 14088160284814540931) * 18446744073709551616 + 10579679837414371650) * 18446744073709551616 + 10579398358142628161) * 18446744073709551616 + 175922895539733488) i
def s20Tags := dagTraceTags s20Mask 55 (dagTagBases s20StockWords ((((11398609490924804375 * 18446744073709551616 + 13766429253712189584) * 18446744073709551616 + 12079500753222486015) * 18446744073709551616 + 6911938643367462865) * 18446744073709551616 + 13896516602886799486) (((((72 * 18446744073709551616 + 11387350003769547255) * 18446744073709551616 + 18396412107703688336) * 18446744073709551616 + 15852578326816751615) * 18446744073709551616 + 6916591916238672833) * 18446744073709551616 + 15482945314497743565) 55) 9 s20Data
def s20States := dagTrace s20Mask s20StockWords 9 s20Data
def s20MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s20Moves := dagMoves s20MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Autos : DagMovesOK s20Mask s20Goal 128 s20Moves := dagMovesOfCheck (by decide +kernel)
def s20Check := dagCheckNode s20Mask s20Goal s20Chart (dagKnownCloses s20Goal s20Cuts) 24 s20States s20Moves s20Links s20Sample s20Tags
def s20RootAt (token : Nat) : Bool :=
  let s := rootState s20StockWords 9 token
  !dagAllowedRoot s20Witnesses s.2.1 || dagLocal s20Mask s20Goal s20Chart (dagKnownCloses s20Goal s20Cuts) s ||
  dagRef 24 s20States s20Moves s20Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20RootBlock0 : treeBlock 0 64 s20RootAt = true := by decide +kernel
theorem s20Roots : dagCheckRoots s20Mask s20Goal s20Chart (dagKnownCloses s20Goal s20Cuts) s20Witnesses (dagRef 24 s20States s20Moves s20Links 0) s20StockWords 9 = true := s20RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block0 : treeBlock 0 16 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Block16 : treeBlock 16 8 s20Check = true := by decide +kernel
theorem s20Blocks : treeBlock 0 24 s20Check = true := (@treeBlock_merge 0 16 8 s20Check s20Block0 s20Block16)
theorem s20Known : Known s20Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s19Stock) s18Stock) s17Stock) s16Stock) s15Stock) s14Stock) s8Stock) s1Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Stock : Lower s20Mask s20StockWords s20Goal 10 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s21Mask : Nat := (18446462603027742720 * 18446744073709551616 + 18446462603027742720)
abbrev s21Goal : Nat := sGoal &&& s21Mask
abbrev s21StockWords : List Nat := projectDAGStock s21Mask sBase [0, 1, 2, 3, 5, 6]
def s21Fact : (Nat × List Nat × Nat × Nat) := (s21Mask, s21StockWords, 9, s21Goal)
def s21Witnesses := unpackWitnesses s21StockWords [11287, 272919, 534039, 796187, 1058355, 1322070]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Stock : Lower s21Mask s21StockWords s21Goal 9 := by
  apply essentialLift (witnesses := s21Witnesses) (cut := s8Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s8StockWords) (by decide +kernel)
  · exact s8Stock
  · decide +kernel
def s22Mask : Nat := (18446744073709551615 * 18446744073709551616 + 0)
abbrev s22Goal : Nat := sGoal &&& s22Mask
abbrev s22StockWords : List Nat := projectDAGStock s22Mask sBase [0, 1, 2, 3, 4, 5]
def s22Fact : (Nat × List Nat × Nat × Nat) := (s22Mask, s22StockWords, 9, s22Goal)
def s22Witnesses := unpackWitnesses s22StockWords [35911, 297543, 558663, 820811, 1084502, 1345123]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Stock : Lower s22Mask s22StockWords s22Goal 9 := by
  apply essentialLift (witnesses := s22Witnesses) (cut := s14Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s14StockWords) (by decide +kernel)
  · exact s14Stock
  · decide +kernel
def s23Mask : Nat := (18446744069414584320 * 18446744073709551616 + 18446744069414584320)
abbrev s23Goal : Nat := sGoal &&& s23Mask
abbrev s23StockWords : List Nat := projectDAGStock s23Mask sBase [0, 1, 2, 3, 4, 6]
def s23Fact : (Nat × List Nat × Nat × Nat) := (s23Mask, s23StockWords, 9, s23Goal)
def s23Witnesses := unpackWitnesses s23StockWords [17443, 279075, 553020, 813116, 1071164, 1333869]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Stock : Lower s23Mask s23StockWords s23Goal 9 := by
  apply essentialLift (witnesses := s23Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s24Mask : Nat := (14757395258967641292 * 18446744073709551616 + 14757395258967641292)
abbrev s24Goal : Nat := sGoal &&& s24Mask
abbrev s24StockWords : List Nat := projectDAGStock s24Mask sBase [0, 2, 3, 4, 5, 6]
def s24Fact : (Nat × List Nat × Nat × Nat) := (s24Mask, s24StockWords, 8, s24Goal)
def s24Witnesses := unpackWitnesses s24StockWords [3079, 263687, 525835, 793630, 1050147, 1322070]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Stock : Lower s24Mask s24StockWords s24Goal 8 := by
  apply essentialLift (witnesses := s24Witnesses) (cut := s3Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s3StockWords) (by decide +kernel)
  · exact s3Stock
  · decide +kernel
def s25Mask : Nat := (12297829382473034410 * 18446744073709551616 + 12297829382473034410)
abbrev s25Goal : Nat := sGoal &&& s25Mask
abbrev s25StockWords : List Nat := projectDAGStock s25Mask sBase [1, 2, 3, 4, 5, 6]
def s25Fact : (Nat × List Nat × Nat × Nat) := (s25Mask, s25StockWords, 8, s25Goal)
def s25Witnesses := unpackWitnesses s25StockWords [2567, 263687, 525835, 793117, 1050147, 1317453]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Stock : Lower s25Mask s25StockWords s25Goal 8 := by
  apply essentialLift (witnesses := s25Witnesses) (cut := s2Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s2StockWords) (by decide +kernel)
  · exact s2Stock
  · decide +kernel
def s26Mask : Nat := (281470681808895 * 18446744073709551616 + 281470681808895)
abbrev s26Goal : Nat := sGoal &&& s26Mask
abbrev s26StockWords : List Nat := projectDAGStock s26Mask sBase [0, 1, 2, 3, 5, 6]
def s26Fact : (Nat × List Nat × Nat × Nat) := (s26Mask, s26StockWords, 8, s26Goal)
def s26Witnesses := unpackWitnesses s26StockWords [3079, 264711, 525831, 787979, 1050147, 1317453]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Stock : Lower s26Mask s26StockWords s26Goal 8 := by
  apply essentialLift (witnesses := s26Witnesses) (cut := s12Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s12StockWords) (by decide +kernel)
  · exact s12Stock
  · decide +kernel
def s27Mask : Nat := 0xffffffffffffffff
abbrev s27Goal : Nat := sGoal &&& s27Mask
abbrev s27StockWords : List Nat := projectDAGStock s27Mask sBase [0, 1, 2, 3, 4, 5]
def s27Fact : (Nat × List Nat × Nat × Nat) := (s27Mask, s27StockWords, 8, s27Goal)
def s27Witnesses := unpackWitnesses s27StockWords [3079, 264711, 525831, 787979, 1054748, 1312291]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Stock : Lower s27Mask s27StockWords s27Goal 8 := by
  apply essentialLift (witnesses := s27Witnesses) (cut := s6Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s6StockWords) (by decide +kernel)
  · exact s6Stock
  · decide +kernel
def s28Mask : Nat := (187647121205930 * 18446744073709551616 + 187647121205930)
abbrev s28Goal : Nat := sGoal &&& s28Mask
abbrev s28StockWords : List Nat := projectDAGStock s28Mask sBase [1, 2, 3, 5, 6]
def s28Fact : (Nat × List Nat × Nat × Nat) := (s28Mask, s28StockWords, 7, s28Goal)
def s28Witnesses := unpackWitnesses s28StockWords [2567, 263687, 525835, 788003, 1055309]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Stock : Lower s28Mask s28StockWords s28Goal 7 := by
  apply essentialLift (witnesses := s28Witnesses) (cut := s12Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s12StockWords) (by decide +kernel)
  · exact s12Stock
  · decide +kernel
def s29Mask : Nat := 0xaaaaaaaaaaaaaaaa
abbrev s29Goal : Nat := sGoal &&& s29Mask
abbrev s29StockWords : List Nat := projectDAGStock s29Mask sBase [1, 2, 3, 4, 5]
def s29Fact : (Nat × List Nat × Nat × Nat) := (s29Mask, s29StockWords, 7, s29Goal)
def s29Witnesses := unpackWitnesses s29StockWords [2567, 263687, 525835, 793117, 1050147]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Stock : Lower s29Mask s29StockWords s29Goal 7 := by
  apply essentialLift (witnesses := s29Witnesses) (cut := s6Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s6StockWords) (by decide +kernel)
  · exact s6Stock
  · decide +kernel
def s30Mask : Nat := 0xcccccccccccccccc
abbrev s30Goal : Nat := sGoal &&& s30Mask
abbrev s30StockWords : List Nat := projectDAGStock s30Mask sBase [0, 2, 3, 4, 5]
def s30Fact : (Nat × List Nat × Nat × Nat) := (s30Mask, s30StockWords, 7, s30Goal)
def s30Witnesses := unpackWitnesses s30StockWords [3079, 263687, 525835, 793630, 1050147]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Stock : Lower s30Mask s30StockWords s30Goal 7 := by
  apply essentialLift (witnesses := s30Witnesses) (cut := s3Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s3StockWords) (by decide +kernel)
  · exact s3Stock
  · decide +kernel
def s31Mask : Nat := (18374966855136706560 * 18446744073709551616 + 0)
abbrev s31Goal : Nat := sGoal &&& s31Mask
abbrev s31StockWords : List Nat := projectDAGStock s31Mask sBase [0, 1, 2, 4]
def s31Fact : (Nat × List Nat × Nat × Nat) := (s31Mask, s31StockWords, 5, s31Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Stock : Lower s31Mask s31StockWords s31Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [11, 5, 10, 13]) s9Stock (by decide +kernel)
def s32Mask : Nat := (18374966855136706560 * 18446744073709551616 + 18374966855136706560)
abbrev s32Goal : Nat := sGoal &&& s32Mask
abbrev s32StockWords : List Nat := projectDAGStock s32Mask sBase [0, 1, 2, 4, 6]
def s32Fact : (Nat × List Nat × Nat × Nat) := (s32Mask, s32StockWords, 6, s32Goal)
def s32Witnesses := unpackWitnesses s32StockWords [21547, 283179, 553020, 809020, 1071725]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32Stock : Lower s32Mask s32StockWords s32Goal 6 := by
  apply essentialLift (witnesses := s32Witnesses) (cut := s31Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s31StockWords) (by decide +kernel)
  · exact s31Stock
  · decide +kernel
def s33Mask : Nat := (71777214294589695 * 18446744073709551616 + 71777214294589695)
abbrev s33Goal : Nat := sGoal &&& s33Mask
abbrev s33StockWords : List Nat := projectDAGStock s33Mask sBase [0, 1, 2, 4, 5, 6]
def s33Fact : (Nat × List Nat × Nat × Nat) := (s33Mask, s33StockWords, 7, s33Goal)
def s33Witnesses := unpackWitnesses s33StockWords [3079, 264711, 525831, 822358, 1050147, 1322070]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33Stock : Lower s33Mask s33StockWords s33Goal 7 := by
  apply essentialLift (witnesses := s33Witnesses) (cut := s9Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s9StockWords) (by decide +kernel)
  · exact s9Stock
  · decide +kernel
def s34Mask : Nat := (57421771435671756 * 18446744073709551616 + 57421771435671756)
abbrev s34Goal : Nat := sGoal &&& s34Mask
abbrev s34StockWords : List Nat := projectDAGStock s34Mask sBase [0, 2, 4, 5, 6]
def s34Fact : (Nat × List Nat × Nat × Nat) := (s34Mask, s34StockWords, 6, s34Goal)
def s34Witnesses := unpackWitnesses s34StockWords [3079, 263687, 560214, 788003, 1059926]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Stock : Lower s34Mask s34StockWords s34Goal 6 := by
  apply essentialLift (witnesses := s34Witnesses) (cut := s9Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s9StockWords) (by decide +kernel)
  · exact s9Stock
  · decide +kernel
def s35Mask : Nat := (14757170082422194176 * 18446744073709551616 + 14757170082422194176)
abbrev s35Goal : Nat := sGoal &&& s35Mask
abbrev s35StockWords : List Nat := projectDAGStock s35Mask sBase [0, 2, 3, 5, 6]
def s35Fact : (Nat × List Nat × Nat × Nat) := (s35Mask, s35StockWords, 7, s35Goal)
def s35Witnesses := unpackWitnesses s35StockWords [11287, 271895, 534043, 796211, 1059926]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35Stock : Lower s35Mask s35StockWords s35Goal 7 := by
  apply essentialLift (witnesses := s35Witnesses) (cut := s3Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s3StockWords) (by decide +kernel)
  · exact s3Stock
  · decide +kernel
def s36Mask : Nat := (281470681808895 * 18446744073709551616 + 0)
abbrev s36Goal : Nat := sGoal &&& s36Mask
abbrev s36StockWords : List Nat := projectDAGStock s36Mask sBase [0, 1, 2, 3, 5]
def s36Fact : (Nat × List Nat × Nat × Nat) := (s36Mask, s36StockWords, 7, s36Goal)
def s36Witnesses := unpackWitnesses s36StockWords [35911, 297543, 558663, 820811, 1082979]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Stock : Lower s36Mask s36StockWords s36Goal 7 := by
  apply essentialLift (witnesses := s36Witnesses) (cut := s12Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s12StockWords) (by decide +kernel)
  · exact s12Stock
  · decide +kernel
def s37Mask : Nat := (12297641735351828480 * 18446744073709551616 + 0)
abbrev s37Goal : Nat := sGoal &&& s37Mask
abbrev s37StockWords : List Nat := projectDAGStock s37Mask sBase [1, 2, 3, 5]
def s37Fact : (Nat × List Nat × Nat × Nat) := (s37Mask, s37StockWords, 6, s37Goal)
def s37Witnesses := unpackWitnesses s37StockWords [43607, 304727, 566875, 829043]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37Stock : Lower s37Mask s37StockWords s37Goal 6 := by
  apply essentialLift (witnesses := s37Witnesses) (cut := s2Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s2StockWords) (by decide +kernel)
  · exact s2Stock
  · decide +kernel
def s38Mask : Nat := (71776119077928960 * 18446744073709551616 + 71776119077928960)
abbrev s38Goal : Nat := sGoal &&& s38Mask
abbrev s38StockWords : List Nat := projectDAGStock s38Mask sBase [0, 1, 2, 5, 6]
def s38Fact : (Nat × List Nat × Nat × Nat) := (s38Mask, s38StockWords, 6, s38Goal)
def s38Witnesses := unpackWitnesses s38StockWords [11287, 272919, 534039, 796211, 1059926]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Stock : Lower s38Mask s38StockWords s38Goal 6 := by
  apply essentialLift (witnesses := s38Witnesses) (cut := s9Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s9StockWords) (by decide +kernel)
  · exact s9Stock
  · decide +kernel
def s39Mask : Nat := (57421771435671756 * 18446744073709551616 + 0)
abbrev s39Goal : Nat := sGoal &&& s39Mask
abbrev s39StockWords : List Nat := projectDAGStock s39Mask sBase [0, 2, 4, 5]
def s39Fact : (Nat × List Nat × Nat × Nat) := (s39Mask, s39StockWords, 5, s39Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39Stock : Lower s39Mask s39StockWords s39Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [10]) s9Stock (by decide +kernel)
def s40Mask : Nat := (71777214294589695 * 18446744073709551616 + 0)
abbrev s40Goal : Nat := sGoal &&& s40Mask
abbrev s40StockWords : List Nat := projectDAGStock s40Mask sBase [0, 1, 2, 4, 5]
def s40Fact : (Nat × List Nat × Nat × Nat) := (s40Mask, s40StockWords, 6, s40Goal)
def s40Witnesses := unpackWitnesses s40StockWords [35911, 297543, 558663, 822358, 1082979]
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
def s41Mask : Nat := 0xffff0000ffff0000
abbrev s41Goal : Nat := sGoal &&& s41Mask
abbrev s41StockWords : List Nat := projectDAGStock s41Mask sBase [0, 1, 2, 3, 5]
def s41Fact : (Nat × List Nat × Nat × Nat) := (s41Mask, s41StockWords, 7, s41Goal)
def s41Witnesses := unpackWitnesses s41StockWords [11287, 272919, 534039, 796187, 1058355]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Stock : Lower s41Mask s41StockWords s41Goal 7 := by
  apply essentialLift (witnesses := s41Witnesses) (cut := s6Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s6StockWords) (by decide +kernel)
  · exact s6Stock
  · decide +kernel
def s42Mask : Nat := 0xcccc0000cccc0000
abbrev s42Goal : Nat := sGoal &&& s42Mask
abbrev s42StockWords : List Nat := projectDAGStock s42Mask sBase [0, 2, 3, 5]
def s42Fact : (Nat × List Nat × Nat × Nat) := (s42Mask, s42StockWords, 6, s42Goal)
def s42Witnesses := unpackWitnesses s42StockWords [11287, 271895, 534043, 796211]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Stock : Lower s42Mask s42StockWords s42Goal 6 := by
  apply essentialLift (witnesses := s42Witnesses) (cut := s3Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s3StockWords) (by decide +kernel)
  · exact s3Stock
  · decide +kernel
def s43Mask : Nat := (187647121205930 * 18446744073709551616 + 0)
abbrev s43Goal : Nat := sGoal &&& s43Mask
abbrev s43StockWords : List Nat := projectDAGStock s43Mask sBase [1, 2, 3, 5]
def s43Fact : (Nat × List Nat × Nat × Nat) := (s43Mask, s43StockWords, 6, s43Goal)
def s43Witnesses := unpackWitnesses s43StockWords [35399, 296519, 558667, 820835]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Stock : Lower s43Mask s43StockWords s43Goal 6 := by
  apply essentialLift (witnesses := s43Witnesses) (cut := s12Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s12StockWords) (by decide +kernel)
  · exact s12Stock
  · decide +kernel
def s44Mask : Nat := 0xaaaa0000aaaa0000
abbrev s44Goal : Nat := sGoal &&& s44Mask
abbrev s44StockWords : List Nat := projectDAGStock s44Mask sBase [1, 2, 3, 5]
def s44Fact : (Nat × List Nat × Nat × Nat) := (s44Mask, s44StockWords, 6, s44Goal)
def s44Witnesses := unpackWitnesses s44StockWords [10775, 271895, 534043, 796211]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Stock : Lower s44Mask s44StockWords s44Goal 6 := by
  apply essentialLift (witnesses := s44Witnesses) (cut := s6Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s6StockWords) (by decide +kernel)
  · exact s6Stock
  · decide +kernel
def s45Mask : Nat := (18446462603027742720 * 18446744073709551616 + 0)
abbrev s45Goal : Nat := sGoal &&& s45Mask
abbrev s45StockWords : List Nat := projectDAGStock s45Mask sBase [0, 1, 2, 3, 5]
def s45Fact : (Nat × List Nat × Nat × Nat) := (s45Mask, s45StockWords, 7, s45Goal)
def s45Witnesses := unpackWitnesses s45StockWords [46171, 305238, 566358, 829019, 1091187]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Stock : Lower s45Mask s45StockWords s45Goal 7 := by
  apply essentialLift (witnesses := s45Witnesses) (cut := s2Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s2StockWords) (by decide +kernel)
  · exact s2Stock
  · decide +kernel
def s46Mask : Nat := (18446744073709551615 * 18446744073709551616 + 18446744073709551615)
abbrev s46Goal : Nat := sGoal &&& s46Mask
abbrev s46StockWords : List Nat := projectDAGStock s46Mask sBase [0, 1, 2, 3, 4, 5, 6]
def s46Cuts : List (Nat × List Nat × Nat × Nat) := [s20Fact, s0Fact, s21Fact, s22Fact, s23Fact, s24Fact, s25Fact, s26Fact, s27Fact, s28Fact, s29Fact, s30Fact, s32Fact, s33Fact, s34Fact, s35Fact, s36Fact, s37Fact, s38Fact, s40Fact, s41Fact, s31Fact, s42Fact, s43Fact, s9Fact, s39Fact, s44Fact, s45Fact, s15Fact, s16Fact]
def s46Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s46Sample : (Nat × Nat) := ((((((((((((((((((252414198017428536 * 18446744073709551616 + 875531492234639384) * 18446744073709551616 + 1587806401923866856) * 18446744073709551616 + 3763898891340064595) * 18446744073709551616 + 12813000863421664678) * 18446744073709551616 + 14117065729105632843) * 18446744073709551616 + 11912840580961602436) * 18446744073709551616 + 14674788522554714406) * 18446744073709551616 + 11119078872372493334) * 18446744073709551616 + 4149156400638545020) * 18446744073709551616 + 7944101849100052708) * 18446744073709551616 + 7941550997296857961) * 18446744073709551616 + 10731077558818555296) * 18446744073709551616 + 17381777130014329540) * 18446744073709551616 + 7041893647430095434) * 18446744073709551616 + 16515792613745567385) * 18446744073709551616 + 5748532013224834311) * 18446744073709551616 + 9479486650778401305), 64)
def s46Witnesses := unpackWitnesses s46StockWords [3079, 264711, 525831, 787979, 1054748, 1312291, 1579597]
def s46Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((3102845486416257 * 18446744073709551616 + 6971766151012428824) * 18446744073709551616 + 1588656889045123777) * 18446744073709551616 + 9322663092420096044) * 18446744073709551616 + 1735587947883102978) * 18446744073709551616 + 13943532302024857648) * 18446744073709551616 + 3177313778090247555) * 18446744073709551616 + 198582111130640472) * 18446744073709551616 + 3471175895766205957) * 18446744073709551616 + 9440320530340163680) * 18446744073709551616 + 6354627556180495110) * 18446744073709551616 + 397164222261273008) * 18446744073709551616 + 5789421490765433355) * 18446744073709551616 + 361838843168776289) * 18446744073709551616 + 12695744077253842430) * 18446744073709551616 + 792358104653087071) * 18446744073709551616 + 16190423446036674613) * 18446744073709551616 + 18161607746884124545) * 18446744073709551616 + 6899708007214492664) * 18446744073709551616 + 1584153255057752767) * 18446744073709551616 + 9322381615295883371) * 18446744073709551616 + 17588238844866952710) * 18446744073709551616 + 13763386942530017248) * 18446744073709551616 + 3166054651513869690) * 18446744073709551616 + 485477669965606999) * 18446744073709551616 + 10965082112189461253) * 18446744073709551616 + 8720864992267644704) * 18446744073709551616 + 6307409768057277169) * 18446744073709551616 + 394208712457068719) * 18446744073709551616 + 1177559549135413770) * 18446744073709551616 + 17367420040923668000) * 18446744073709551616 + 12614678798626199010) * 18446744073709551616 + 788417424914137438) * 18446744073709551616 + 2355119098270827541) * 18446744073709551616 + 16288096008137784385) * 18446744073709551616 + 6782613523542846404) * 18446744073709551616 + 1576834849828243132) * 18446744073709551616 + 98516993473740843) * 18446744073709551616 + 13841215367374272514) * 18446744073709551616 + 13547212511136208768) * 18446744073709551616 + 3152543791159707000) * 18446744073709551616 + 197033986947481687) * 18446744073709551616 + 9235686661038993413) * 18446744073709551616 + 8647680948562865920) * 18446744073709551616 + 6305087582319414000) * 18446744073709551616 + 394067973894963375) * 18446744073709551616 + 24629248368435210) * 18446744073709551616 + 17295361897125731840) * 18446744073709551616 + 12610175164638828000) * 18446744073709551616 + 788135947789926750) * 18446744073709551616 + 49258496736870421) * 18446744073709551616 + 16143979720541912065) * 18446744073709551616 + 6773606255568104384) * 18446744073709551616 + 1576271895579853500) * 18446744073709551616 + 98516993473740843) * 18446744073709551616 + 13841215367374272514) * 18446744073709551616 + 13547212511136208768) * 18446744073709551616 + 3152543791159643511) * 18446744073709551616 + 9420267484263407703) * 18446744073709551616 + 7524301347659376901) * 18446744073709551616 + 8395477445268057712) * 18446744073709551616 + 15508193249587890917) * 18446744073709551616 + 968980599934836910) * 18446744073709551616 + 2366360865794801178) * 18446744073709551616 + 16070373452560817089) * 18446744073709551616 + 12529109752866149820) * 18446744073709551616 + 783069359554134363) * 18446744073709551616 + 13883999890254297109) * 18446744073709551616 + 13549886543816210305) * 18446744073709551616 + 6611475432022240116) * 18446744073709551616 + 1565575764859847351) * 18446744073709551616 + 241928488479021099) * 18446744073709551616 + 7509105912410631426) * 18446744073709551616 + 13150892720247559888) * 18446744073709551616 + 3127773804229166445) * 18446744073709551616 + 195485862764322902) * 18446744073709551616 + 15000197426311780869) * 18446744073709551616 + 7855041366785568160) * 18446744073709551616 + 6255547608458332890) * 18446744073709551616 + 390971725528645805) * 18446744073709551616 + 11553650778914010122) * 18446744073709551616 + 15640276389586885408) * 18446744073709551616 + 12506591582929294770) * 18446744073709551616 + 781661973933080923) * 18446744073709551616 + 2354696882584511509) * 18446744073709551616 + 12829305105836848705) * 18446744073709551616 + 6566439092149037924) * 18446744073709551616 + 1562778585803784886) * 18446744073709551616 + 97638476972210219) * 18446744073709551616 + 6635400987580656514) * 18446744073709551616 + 13096849112399107768) * 18446744073709551616 + 3124396078738638187) * 18446744073709551616 + 9418646791775940694) * 18446744073709551616 + 13270801975161313029) * 18446744073709551616 + 7746954151088663920) * 18446744073709551616 + 6248792157477276375) * 18446744073709551616 + 390413166206124973) * 18446744073709551616 + 24347770854151178) * 18446744073709551616 + 14557149769883146209) * 18446744073709551616 + 12389497099255870830) * 18446744073709551616 + 1925013250075590998) * 18446744073709551616 + 2570114843284249621) * 18446744073709551616 + 5623488595722676545) * 18446744073709551616 + 6098061024317418116) * 18446744073709551616 + 6143484520060388007) * 18446744073709551616 + 9463119077881210986) * 18446744073709551616 + 8364655700169019010) * 18446744073709551616 + 12034554441331954904) * 18446744073709551616 + 3055750844803319116) * 18446744073709551616 + 9702446102244569812) * 18446744073709551616 + 8172406136938071325) * 18446744073709551616 + 4722762846216562467) * 18446744073709551616 + 15240367764826655335) * 18446744073709551616 + 374241420502581669) * 18446744073709551616 + 11552465221376582170) * 18446744073709551616 + 5419275241283340136) * 18446744073709551616 + 11786291453495096420) * 18446744073709551616 + 1887304117765443397) * 18446744073709551616 + 4657461235752151060) * 18446744073709551616 + 6055697785100339713) * 18446744073709551616 + 4972152660619700380) * 18446744073709551616 + 3768961096700068489) * 18446744073709551616 + 4847175717950136424) * 18446744073709551616 + 10382002249387020802) * 18446744073709551616 + 9872247044296429848) * 18446744073709551616 + 2921732549306942737) * 18446744073709551616 + 9405775810413056464) * 18446744073709551616 + 16728748446089616645) * 18446744073709551616 + 975740433896350128) * 18446744073709551616 + 5825450562664401435) * 18446744073709551616 + 364090660166525089) * 18446744073709551616 + 12704892216675673674) * 18446744073709551616 + 1230898897233199523) * 18446744073709551616 + 11587850116360066056) * 18446744073709551616 + 4179381134091520830) * 18446744073709551616 + 9700525790288391379) * 18446744073709551616 + 14864660727689803205) * 18446744073709551616 + 4198934923101906744) * 18446744073709551616 + 3718312798206592626) * 18446744073709551616 + 4699755372167964711) * 18446744073709551616 + 1446647419190959882) * 18446744073709551616 + 7964957900318756280) * 18446744073709551616 + 2793590086899401944) * 18446744073709551616 + 462746191602041037) * 18446744073709551616 + 6369959400695242572) * 18446744073709551616 + 14882821448335923664) * 18446744073709551616 + 5541721621460027805) * 18446744073709551616 + 346357601341251737) * 18446744073709551616 + 15009618388690614281) * 18446744073709551616 + 11102723326408209090) * 18446744073709551616 + 11047554908509188904) * 18446744073709551616 + 689909227533418802) * 18446744073709551616 + 6960647804606106643) * 18446744073709551616 + 2740883497001575617) * 18446744073709551616 + 3630069732383139404) * 18446744073709551616 + 1379800862880793188) * 18446744073709551616 + 4985981323581344038) * 18446744073709551616 + 1761765114274693890) * 18446744073709551616 + 7025950497422986288) * 18446744073709551616 + 2744964915302630595) * 18446744073709551616 + 171423965650592843) * 18446744073709551616 + 13881747798380606500) * 18446744073709551616 + 13298668184688170768) * 18446744073709551616 + 5440460175558588778) * 18446744073709551616 + 339043588957235605) * 18446744073709551616 + 12703203354125448201) * 18446744073709551616 + 6207274212932135584) * 18446744073709551616 + 10750455736258794146) * 18446744073709551616 + 670504896068534569) * 18446744073709551616 + 11571102360355023890) * 18446744073709551616 + 10532029487871316545) * 18446744073709551616 + 2963531902252229924) * 18446744073709551616 + 1338142248497611346) * 18446744073709551616 + 4695319908958488613) * 18446744073709551616 + 2599294112529424650) * 18446744073709551616 + 5800962052858071560) * 18446744073709551616 + 7278963230804739231) * 18446744073709551616 + 9389936125106450505) * 18446744073709551616 + 17880689316280745228) * 18446744073709551616 + 11421778746221302736) * 18446744073709551616 + 5325547173422963001) * 18446744073709551616 + 1484659886634920338) * 18446744073709551616 + 12702781138504144393) * 18446744073709551616 + 3099766830366139712) * 18446744073709551616 + 10565525334372389456) * 18446744073709551616 + 2965625388363546917) * 18446744073709551616 + 41236398696862834) * 18446744073709551616 + 4915996806091261891) * 18446744073709551616 + 2576500787742008432) * 18446744073709551616 + 1312809307318617670) * 18446744073709551616 + 4981861422364934244) * 18446744073709551616 + 6922648392837663746) * 18446744073709551616 + 5026899823837628576) * 18446744073709551616 + 7228297356768380041) * 18446744073709551616 + 9386839876220023240) * 18446744073709551616 + 8098659680317410068) * 18446744073709551616 + 9550518540998578273) * 18446744073709551616 + 5199515790520879364) * 18446744073709551616 + 324824601339118223) * 18446744073709551616 + 17422157995595392184) * 18446744073709551616 + 17229772882415262848) * 18446744073709551616 + 10250270955256418758) * 18446744073709551616 + 1793281958025332507) * 18446744073709551616 + 7173532472098107793) * 18446744073709551616 + 10955218696054648023) * 18446744073709551616 + 1594990053470315184) * 18446744073709551616 + 1249758431495455274) * 18446744073709551616 + 5122001844792791266) * 18446744073709551616 + 8966997366934883074) * 18446744073709551616 + 2702461869546816688) * 18446744073709551616 + 2474746876060179529) * 18446744073709551616 + 9377696267209601092) * 18446744073709551616 + 8656547477910490372) * 18446744073709551616 + 5080662092002920656) * 18446744073709551616 + 4927045834425903234) * 18446744073709551616 + 882852999013057159) * 18446744073709551616 + 16160023916361872392) * 18446744073709551616 + 8722413107860803360) * 18446744073709551616 + 9755293429109657826) * 18446744073709551616 + 1761193570026128141) * 18446744073709551616 + 11783334462859881520) * 18446744073709551616 + 14724630084741109893) * 18446744073709551616 + 882853000086315396) * 18446744073709551616 + 1207536858703006231) * 18446744073709551616 + 4831097436741228641) * 18446744073709551616 + 7507698526773324930) * 18446744073709551616 + 1586123590631211696) * 18446744073709551616 + 7011102578315559977) * 18446744073709551616 + 9373328974778015938) * 18446744073709551616 + 10385661451904241164) * 18446744073709551616 + 2810830296077862096) * 18446744073709551616 + 4782929630045677638) * 18446744073709551616 + 1450869436549956483) * 18446744073709551616 + 17348420060094428728) * 18446744073709551616 + 3973331016638072513) * 18446744073709551616 + 9466638641453863020) * 18446744073709551616 + 591392234059662086) * 18446744073709551616 + 9260315909407428624) * 18446744073709551616 + 7496298771979046145) * 18446744073709551616 + 468518673248690384) * 18446744073709551616 + 1182203921684826636) * 18446744073709551616 + 9297121242421229664) * 18446744073709551616 + 13551434667983116034) * 18446744073709551616 + 811498544804413800) * 18446744073709551616 + 2356526483891690515) * 18446744073709551616 + 10234446662542155968) * 18446744073709551616 + 17302944736914971140) * 18446744073709551616 + 937318024745288000) * 18446744073709551616 + 4656757542941624340) * 18446744073709551616 + 290911002797646720) * 18446744073709551616 + 13889164335175957511) * 18446744073709551616 + 18233947350626271136) * 18446744073709551616 + 9209931504173207538) * 18446744073709551616 + 2880337813486503166) * 18446744073709551616 + 7025352908155631695) * 18446744073709551616 + 15017226586166524416) * 18446744073709551616 + 18230710380877340568) * 18446744073709551616 + 3444136499521716729) * 18446744073709551616 + 9294481294610079775) * 18446744073709551616 + 10380735602328072705) * 18446744073709551616 + 17942618544248209184) * 18446744073709551616 + 2274335155300795377) * 18446744073709551616 + 430235585316003903) * 18446744073709551616 + 1161796830179614243) * 18446744073709551616 + 17082705096552316132) * 18446744073709551616 + 4496948855204616137) * 18446744073709551616 + 280082931688972412) * 18446744073709551616 + 5782103085470942743) * 18446744073709551616 + 14052323210528225344) * 18446744073709551616 + 8944217098918825858) * 18446744073709551616 + 1711380915133874424) * 18446744073709551616 + 34903163272100879) * 18446744073709551616 + 8802211821034532672) * 18446744073709551616 + 17843397458525281980) * 18446744073709551616 + 3409356481421394401) * 18446744073709551616 + 16352817053565716573) * 18446744073709551616 + 16505391537594807597) * 18446744073709551616 + 15692489734692715185) * 18446744073709551616 + 15939697678586239903) * 18446744073709551616 + 706789057299166009) * 18446744073709551616 + 8168584892555666179) * 18446744073709551616 + 10484882138281964017) * 18446744073709551616 + 4081066298955417349) * 18446744073709551616 + 1404601635029527151) * 18446744073709551616 + 1168526716728878886) * 18446744073709551616 + 13529749332932220065) * 18446744073709551616 + 7651955486374767906) * 18446744073709551616 + 15457325058768096462) * 18446744073709551616 + 11702376254410441804) * 18446744073709551616 + 16007601854821275984) * 18446744073709551616 + 14736171349074008420) * 18446744073709551616 + 5519942248308704653) * 18446744073709551616 + 9711627093870217368) * 18446744073709551616 + 13009872406105494789) * 18446744073709551616 + 9962741402850963642) * 18446744073709551616 + 6356070048862982904) * 18446744073709551616 + 11923727221704709294) * 18446744073709551616 + 7644619074256094226) * 18446744073709551616 + 16076001345742265024) * 18446744073709551616 + 12469014364297270676) * 18446744073709551616 + 1929538876342298456) * 18446744073709551616 + 2354231785216993829) * 18446744073709551616 + 8431502789091831073) * 18446744073709551616 + 6237532972648295100) * 18446744073709551616 + 1539398392241032874) * 18446744073709551616 + 9391449064120590538) * 18446744073709551616 + 9540095443389992008) * 18446744073709551616 + 11935755700146394224) * 18446744073709551616 + 14566493945334080830) * 18446744073709551616 + 6818067543059017875) * 18446744073709551616 + 8163256000080668049) * 18446744073709551616 + 3587284393451890168) * 18446744073709551616 + 5977483385520259677) * 18446744073709551616 + 9596615101067772325) * 18446744073709551616 + 9859158078780649218) * 18446744073709551616 + 6305367994275220018) * 18446744073709551616 + 2664180895291016342) * 18446744073709551616 + 2469979357000590152) * 18446744073709551616 + 11575413853336961060) * 18446744073709551616 + 9154195820898848043) * 18446744073709551616 + 5062788255958247600) * 18446744073709551616 + 2617482164099629705) * 18446744073709551616 + 7369123338235477032) * 18446744073709551616 + 7963536676164536516) * 18446744073709551616 + 9503793014106509388) * 18446744073709551616 + 5196120480897402114) * 18446744073709551616 + 468553857603987919) * 18446744073709551616 + 17025838891906758668) * 18446744073709551616 + 18088845626803560194) * 18446744073709551616 + 1107084578599999962) * 18446744073709551616 + 13613130926203155740) * 18446744073709551616 + 9839825905226316041) * 18446744073709551616 + 13583097648967857664) * 18446744073709551616 + 11153671781651100483) * 18446744073709551616 + 6457221565378816562) * 18446744073709551616 + 11572326126187851939) * 18446744073709551616 + 1590195392401399651) * 18446744073709551616 + 3410095153651418572) * 18446744073709551616 + 5972645501944170075) * 18446744073709551616 + 9380211418982977701) * 18446744073709551616 + 8264866355801794706) * 18446744073709551616 + 5974913760257362380) * 18446744073709551616 + 9570345342963820691) * 18446744073709551616 + 10684976084942934664) * 18446744073709551616 + 9314608352274219176) * 18446744073709551616 + 9119293842931257011) * 18446744073709551616 + 14358781236778055883) * 18446744073709551616 + 8385342067728369034) * 18446744073709551616 + 12521485405666750096) * 18446744073709551616 + 10147811503905181688) * 18446744073709551616 + 519676711072223403) * 18446744073709551616 + 12128924040036486151) * 18446744073709551616 + 14556537250853716960) * 18446744073709551616 + 3636674600533622785) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((1359047 * 18446744073709551616 + 9972152396928877209) * 18446744073709551616 + 3522180300340028180) * 18446744073709551616 + 5980784881327215800) * 18446744073709551616 + 14270306542894789002) * 18446744073709551616 + 10815536666503587008) * 18446744073709551616 + 959794504082703892) * 18446744073709551616 + 10953610032469847321) * 18446744073709551616 + 16327264923665445029) * 18446744073709551616 + 7147302837849508048) * 18446744073709551616 + 1488446868030752041) * 18446744073709551616 + 7044352249250168848) * 18446744073709551616 + 11882237797271611713) * 18446744073709551616 + 10093869031406580677) * 18446744073709551616 + 2738719167475697862) * 18446744073709551616 + 5234449526037878825) * 18446744073709551616 + 1210646414930625027) * 18446744073709551616 + 4980983397900939591) * 18446744073709551616 + 14296857088697164190) * 18446744073709551616 + 2935169467950565596) * 18446744073709551616 + 3572478311194826881) * 18446744073709551616 + 1965313811172053465) * 18446744073709551616 + 2893813247714625289) * 18446744073709551616 + 14583609952752012672) * 18446744073709551616 + 4126808574261800007) * 18446744073709551616 + 2527402783210236002) * 18446744073709551616 + 9955475551987262008) * 18446744073709551616 + 10995849953949197076) * 18446744073709551616 + 5116524758662648933) * 18446744073709551616 + 16756247984771248386) * 18446744073709551616 + 5191763183764022016) * 18446744073709551616 + 1896430148668608788) * 18446744073709551616 + 6109458300074792850) * 18446744073709551616 + 9406358212234199202) * 18446744073709551616 + 14276488340988477637) * 18446744073709551616 + 1465440136252900515) * 18446744073709551616 + 5287846742493137984) * 18446744073709551616 + 10161007314443315299) * 18446744073709551616 + 15227692785190749396) * 18446744073709551616 + 16672821166167374226) * 18446744073709551616 + 6386751026326967848) * 18446744073709551616 + 9966488240565919235) * 18446744073709551616 + 4976022126411456835) * 18446744073709551616 + 2200186140635486114) * 18446744073709551616 + 2722861735831931156) * 18446744073709551616 + 3680557005669809425) * 18446744073709551616 + 4706985725599174499) * 18446744073709551616 + 2639023104674908682) * 18446744073709551616 + 618071358770936472) * 18446744073709551616 + 17653349954831465808) * 18446744073709551616 + 13232179312587690180) * 18446744073709551616 + 726368738918679172) * 18446744073709551616 + 11047683982650041892) * 18446744073709551616 + 5711026294923268829) * 18446744073709551616 + 2867093538638993706) * 18446744073709551616 + 3210051671227408527) * 18446744073709551616 + 4921137652566167699) * 18446744073709551616 + 16772540568165439512) * 18446744073709551616 + 14553677213926326432) * 18446744073709551616 + 14065950362987670676) * 18446744073709551616 + 1446192631889708281) * 18446744073709551616 + 3531439537678304818) * 18446744073709551616 + 9089130807600392211) * 18446744073709551616 + 15137390846535021317) * 18446744073709551616 + 72588109422870482) * 18446744073709551616 + 8977647840886098471) * 18446744073709551616 + 17297292576361595904) * 18446744073709551616 + 15271706621996761406) * 18446744073709551616 + 16474342599718573596) * 18446744073709551616 + 2709351207459301342) * 18446744073709551616 + 3550235087074230369) * 18446744073709551616 + 4449697851412597220) * 18446744073709551616 + 10818835493634753736) * 18446744073709551616 + 12840436465659968189) * 18446744073709551616 + 1236047163076001349) * 18446744073709551616 + 16362465408454844516) * 18446744073709551616 + 14545555066862035579) * 18446744073709551616 + 5278567714482522412) * 18446744073709551616 + 5031386237962293596) * 18446744073709551616 + 7262575779256729834) * 18446744073709551616 + 4759391370746044015) * 18446744073709551616 + 4922189857223656722) * 18446744073709551616 + 2307153687212257562) * 18446744073709551616 + 157076648762572957) * 18446744073709551616 + 17460542512080317198) * 18446744073709551616 + 1326525633298375771) * 18446744073709551616 + 1788621746157043792) * 18446744073709551616 + 10595048314570942283) * 18446744073709551616 + 1014336767830954692) * 18446744073709551616 + 16751739646594065816) * 18446744073709551616 + 8105820912098027556) * 18446744073709551616 + 12325806483673042581) * 18446744073709551616 + 4964736463755854137) * 18446744073709551616 + 5055442039672320004) * 18446744073709551616 + 2797385262251346078) * 18446744073709551616 + 3568062569953502453) * 18446744073709551616 + 3680101261432867968) * 18446744073709551616 + 1775095566567997705) * 18446744073709551616 + 14020766432936207884) * 18446744073709551616 + 7003660888537053262) * 18446744073709551616 + 3679483930413859207) * 18446744073709551616 + 9910790850705269359) * 18446744073709551616 + 11885334795470520380) * 18446744073709551616 + 5622214337428738932) * 18446744073709551616 + 14126035027926581353) * 18446744073709551616 + 17618118267085298665) * 18446744073709551616 + 3192422184965375569) * 18446744073709551616 + 2594539372145860194) * 18446744073709551616 + 7092788093951047835) * 18446744073709551616 + 446222582357088463) * 18446744073709551616 + 1398376104850412519) * 18446744073709551616 + 18695703890235992) * 18446744073709551616 + 9863755364586628785) * 18446744073709551616 + 10111509993236857812) * 18446744073709551616 + 5044148072907617816) * 18446744073709551616 + 9411094097904836774) * 18446744073709551616 + 10541540607647131746) * 18446744073709551616 + 345934026856477945) * 18446744073709551616 + 4673376669738142) * 18446744073709551616 + 2777120438732818568) * 18446744073709551616 + 3572448624378347829) * 18446744073709551616 + 3716165243898709041) * 18446744073709551616 + 10098867289008711049) * 18446744073709551616 + 11008280504488321432) * 18446744073709551616 + 13921337353758263372) * 18446744073709551616 + 9233544687498950662) * 18446744073709551616 + 688492005340234338) * 18446744073709551616 + 11872949672619803412) * 18446744073709551616 + 5503432442826068757) * 18446744073709551616 + 9730458424478662954) * 18446744073709551616 + 6845507927174322083) * 18446744073709551616 + 1462584240650211411) * 18446744073709551616 + 82623344114187825) * 18446744073709551616 + 9970574305651622551) * 18446744073709551616 + 7364594536185975371) * 18446744073709551616 + 1119145647423177910) * 18446744073709551616 + 5350938972542353552) * 18446744073709551616 + 10882456242486781363) * 18446744073709551616 + 15065338479462867796) * 18446744073709551616 + 12912104185997372358) * 18446744073709551616 + 2919317777830380576) * 18446744073709551616 + 15620193007843238500) * 18446744073709551616 + 9561144113173111084) * 18446744073709551616 + 914395114704139044) * 18446744073709551616 + 2697676048333932890) * 18446744073709551616 + 10647824544710036580) * 18446744073709551616 + 17854002338514355217) * 18446744073709551616 + 10530920078191962377) * 18446744073709551616 + 6107871381862621068) * 18446744073709551616 + 7275431231679243331) * 18446744073709551616 + 17407016466616851657) * 18446744073709551616 + 2862708285255051758) * 18446744073709551616 + 1765738590829334340) * 18446744073709551616 + 5347492550130110488) * 18446744073709551616 + 14125903281688609002) * 18446744073709551616 + 5908798752641678182) * 18446744073709551616 + 2326696512719097682) * 18446744073709551616 + 6451133463369392226) * 18446744073709551616 + 741599568907622523) * 18446744073709551616 + 441434222304227730) * 18446744073709551616 + 5718661170873992349) * 18446744073709551616 + 3596664267910709392) * 18446744073709551616 + 10678685945309177057) * 18446744073709551616 + 10326565671529219028) * 18446744073709551616 + 11426338479283447576) * 18446744073709551616 + 8111060110535757860) * 18446744073709551616 + 15622303659445527041) * 18446744073709551616 + 15319276201462010150) * 18446744073709551616 + 2639270911807046424) * 18446744073709551616 + 11430566941702949164) * 18446744073709551616 + 14088336371480178912) * 18446744073709551616 + 17623245679471118678) * 18446744073709551616 + 2026208937346384905) * 18446744073709551616 + 2910597026523793689) * 18446744073709551616 + 2388111289150026056) * 18446744073709551616 + 13945999328315323494) * 18446744073709551616 + 2960607975555850822) * 18446744073709551616 + 10155937944663344712) * 18446744073709551616 + 5247155517013496365) * 18446744073709551616 + 9874439486090654274) * 18446744073709551616 + 4798903310009534371) * 18446744073709551616 + 2613145016396155154) * 18446744073709551616 + 2595068512980731794) * 18446744073709551616 + 9386413192153428112) * 18446744073709551616 + 5053118228514070726) * 18446744073709551616 + 10523894766419158145) * 18446744073709551616 + 18648924648654480) * 18446744073709551616 + 10376373014539674073) * 18446744073709551616 + 9912955366675461060) * 18446744073709551616 + 4114251835457474054) * 18446744073709551616 + 3499271880603639331) * 18446744073709551616 + 16719351886264168034) * 18446744073709551616 + 4934926916025114910) * 18446744073709551616 + 443762206585631136) * 18446744073709551616 + 2583464270018840820) * 18446744073709551616 + 289490733805383921) * 18446744073709551616 + 2186621378673787729) * 18446744073709551616 + 10170186028390597640) * 18446744073709551616 + 16759376863171853104) * 18446744073709551616 + 16221205273009476679) * 18446744073709551616 + 5054907518121267591) * 18446744073709551616 + 641414970565894711) * 18446744073709551616 + 959579310774920008) * 18446744073709551616 + 4769769544225919108) * 18446744073709551616 + 578964499268205090) * 18446744073709551616 + 3796781961023621190) * 18446744073709551616 + 2325829444699735312) * 18446744073709551616 + 14990697939248358913) * 18446744073709551616 + 12252605878163124357) * 18446744073709551616 + 9461009835545031828) * 18446744073709551616 + 1276181743745074254) * 18446744073709551616 + 3580960493084411432) * 18446744073709551616 + 10196234522364781392) * 18446744073709551616 + 149081446023181444) * 18446744073709551616 + 7429147403218917778) * 18446744073709551616 + 6380660951493061154) * 18446744073709551616 + 14471492292781325412) * 18446744073709551616 + 9536401082560094487) * 18446744073709551616 + 5517062252303636776) * 18446744073709551616 + 2532097288831436996) * 18446744073709551616 + 7161956170542779593) * 18446744073709551616 + 1731137628886287120) * 18446744073709551616 + 2783594075690894920) * 18446744073709551616 + 2738334119456026429) * 18446744073709551616 + 1231550263475975748) * 18446744073709551616 + 220714730553175138) * 18446744073709551616 + 9826859696189999629) * 18446744073709551616 + 9279953455253152600) * 18446744073709551616 + 4792294146948731238) * 18446744073709551616 + 5334708321785438658) * 18446744073709551616 + 2276711513167528003) * 18446744073709551616 + 1460679373205540945) * 18446744073709551616 + 5766481803867345408) * 18446744073709551616 + 4764132142022551687) * 18446744073709551616 + 4838067860966376011) * 18446744073709551616 + 1237477008883139656) * 18446744073709551616 + 3567457341929652368) * 18446744073709551616 + 9865469530940383825) * 18446744073709551616 + 10092901467587515332) * 18446744073709551616 + 4114357279043687058) * 18446744073709551616 + 10991361704381747746) * 18446744073709551616 + 4778408390265703524) * 18446744073709551616 + 1460628123498873104) * 18446744073709551616 + 14282181206450823206) * 18446744073709551616 + 11567497915086211202) * 18446744073709551616 + 3784182682341087521) * 18446744073709551616 + 1136754865019569121) * 18446744073709551616 + 10674069405403449608) * 18446744073709551616 + 8557899476256300184) * 18446744073709551616 + 15640381658438507843) * 18446744073709551616 + 5875545841268178945) * 18446744073709551616 + 608658594055946779) * 18446744073709551616 + 11885295814345926972) * 18446744073709551616 + 4846335138219561162) * 18446744073709551616 + 5370650739493313090) * 18446744073709551616 + 1693671268351509923) * 18446744073709551616 + 5206935380600818960) * 18446744073709551616 + 12531556596691773722) * 18446744073709551616 + 4761431947447001220) * 18446744073709551616 + 16806380896572745746) * 18446744073709551616 + 1193462732923651107) * 18446744073709551616 + 7089248214821930618) * 18446744073709551616 + 9494454713397977088) * 18446744073709551616 + 148760794492736452) * 18446744073709551616 + 2326850345565751186) * 18446744073709551616 + 10989803610476586016) * 18446744073709551616 + 15623568096248738305) * 18446744073709551616 + 294987571090489605) * 18446744073709551616 + 9691890035569291290) * 18446744073709551616 + 2357652067335997482) * 18446744073709551616 + 3549961307871120673) * 18446744073709551616 + 345810160549642432) * 18446744073709551616 + 1306185505872070152) * 18446744073709551616 + 2347435399942637325) * 18446744073709551616 + 2378956858143554624) * 18446744073709551616 + 16260845039164338473) * 18446744073709551616 + 9802139032161935877) * 18446744073709551616 + 3522098085469651738) * 18446744073709551616 + 4657606160588869644) * 18446744073709551616 + 7244044611340533986) * 18446744073709551616 + 301988570724335843) * 18446744073709551616 + 3909161366569141776) * 18446744073709551616 + 1785967567958180890) * 18446744073709551616 + 4755815298304348288) * 18446744073709551616 + 4848195449617646163) * 18446744073709551616 + 1151908338813076478) * 18446744073709551616 + 3623689713962866800) * 18446744073709551616 + 9198106624425730036) * 18446744073709551616 + 10669016421325915011) * 18446744073709551616 + 16947522515385777926) * 18446744073709551616 + 2918156710758034463) * 18446744073709551616 + 14687100308724118211) * 18446744073709551616 + 9509405493976137981) * 18446744073709551616 + 10996239618809898134) * 18446744073709551616 + 2281935570660165554) * 18446744073709551616 + 10575534054994292960) * 18446744073709551616 + 18216095649351352150) * 18446744073709551616 + 2026498402037580807) * 18446744073709551616 + 17150978375976876720) * 18446744073709551616 + 16211916847554371647) * 18446744073709551616 + 4620305762576484840) * 18446744073709551616 + 9791603511043133935) * 18446744073709551616 + 1765688158449427220) * 18446744073709551616 + 4368507716491300688) * 18446744073709551616 + 14125499289535990113) * 18446744073709551616 + 17739926273244298674) * 18446744073709551616 + 5782276795664059151) * 18446744073709551616 + 11296725331890923081) * 18446744073709551616 + 9364445017894838397) * 18446744073709551616 + 665475653107139151) * 18446744073709551616 + 1125099633313498085) * 18446744073709551616 + 3605679164884569152) * 18446744073709551616 + 8782091008479600393) * 18446744073709551616 + 10524772044925580675) * 18446744073709551616 + 16082989714468042584) * 18446744073709551616 + 11131574708409247390) * 18446744073709551616 + 11117997085384225475) * 18446744073709551616 + 9499861870411297015) * 18446744073709551616 + 7250931242235704470) * 18446744073709551616 + 2223391797966145458) * 18446744073709551616 + 14088341872924337412) * 18446744073709551616 + 17659285365689433315) * 18446744073709551616 + 2350457687707322119) * 18446744073709551616 + 12620497750073666212) * 18446744073709551616 + 12751124791339143229) * 18446744073709551616 + 2746103452102770981) * 18446744073709551616 + 9771793059987685863) * 18446744073709551616 + 2643880490628131148) * 18446744073709551616 + 4378382975504617256) * 18446744073709551616 + 7568179279041362473) * 18446744073709551616 + 15653686461324749900) * 18446744073709551616 + 4554817198782927118) * 18446744073709551616 + 16539196473285466161) * 18446744073709551616 + 135263177025140275) * 18446744073709551616 + 4833553740715674772) * 18446744073709551616 + 1071160752907473623) * 18446744073709551616 + 3531349929082586678) * 18446744073709551616 + 3684811170350898747) * 18446744073709551616 + 15064216977554301794) * 18446744073709551616 + 16731156165345210694) * 18446744073709551616 + 3060340069439119253) * 18446744073709551616 + 2309723271704577537) * 18446744073709551616 + 3729543961652507762) * 18446744073709551616 + 5122624811964712) * 18446744073709551616 + 2162802108045666154) * 18446744073709551616 + 14088177940190566604) * 18446744073709551616 + 13388148749904128561) * 18446744073709551616 + 11174029663608267587) * 18446744073709551616 + 10246045114878779136) * 18446744073709551616 + 7822823146832005435) * 18446744073709551616 + 13836216788403021291) * 18446744073709551616 + 498989795953983691) * 18446744073709551616 + 10989044880591254876) * 18446744073709551616 + 4285076215210266209) * 18446744073709551616 + 9918820578185588993) * 18446744073709551616 + 15712154119251979945) * 18446744073709551616 + 4410647559103631942) * 18446744073709551616 + 6080571375515580514) * 18446744073709551616 + 6474963369379789402) * 18446744073709551616 + 11970615095624313039) * 18446744073709551616 + 5381914136541245894) * 18446744073709551616 + 1776892207243596458) * 18446744073709551616 + 8280234282955709859) * 18446744073709551616 + 15063530053892071938) * 18446744073709551616 + 10239365627027450258) * 18446744073709551616 + 12280868945499821585) * 18446744073709551616 + 17926092643499468532) * 18446744073709551616 + 4874384264514565336) * 18446744073709551616 + 5936425083406725904) * 18446744073709551616 + 716289008059582250) * 18446744073709551616 + 14182804316865966304) * 18446744073709551616 + 13696121954747819891) * 18446744073709551616 + 1842519296610190343) * 18446744073709551616 + 2924194429917059401) * 18446744073709551616 + 4677296705264959797) * 18446744073709551616 + 7357781980136293669) * 18446744073709551616 + 9578139574936352967) * 18446744073709551616 + 10989042877894845211) * 18446744073709551616 + 3964890171589922445) * 18446744073709551616 + 9990858381049559585) * 18446744073709551616 + 7504316820707373612) * 18446744073709551616 + 5563887408780086798) * 18446744073709551616 + 13917890168331799832) * 18446744073709551616 + 11660014413277592170) * 18446744073709551616 + 5492179066315104648) * 18446744073709551616 + 1027253538805482414) * 18446744073709551616 + 3648433124841032776) * 18446744073709551616 + 8462057240854698851) * 18446744073709551616 + 1102609531946308289) * 18446744073709551616 + 14209140312547584286) * 18446744073709551616 + 9832782147149306397) * 18446744073709551616 + 5518051532001982612) * 18446744073709551616 + 1412803591430272179) * 18446744073709551616 + 10106167325365936522) * 18446744073709551616 + 2105444433347692362) * 18446744073709551616 + 64075664173376688) * 18446744073709551616 + 12919772106368686225) * 18446744073709551616 + 9952137207727261031) * 18446744073709551616 + 4756280181264076733) * 18446744073709551616 + 2659268448238912569) * 18446744073709551616 + 14275316646021065095) * 18446744073709551616 + 518745478207226311) * 18446744073709551616 + 11035162193767794208) * 18446744073709551616 + 4044694897541564640) * 18446744073709551616 + 7161585636222454113) * 18446744073709551616 + 14756397011052950124) * 18446744073709551616 + 4051237585369533643) * 18446744073709551616 + 3225710939144882969) * 18446744073709551616 + 11032566109298894962) * 18446744073709551616 + 17021417264707424453) * 18446744073709551616 + 1036365056574743436) * 18446744073709551616 + 3623579214180142144) * 18446744073709551616 + 8071375396036709424) * 18446744073709551616 + 14199383470943970563) * 18446744073709551616 + 10692207188121801676) * 18446744073709551616 + 10840558191117539735) * 18446744073709551616 + 3569185308790840884) * 18446744073709551616 + 12934085144784718996) * 18446744073709551616 + 9673246853425807754) * 18446744073709551616 + 10099538829507012386) * 18446744073709551616 + 140614345633024320) * 18446744073709551616 + 16401696914732431558) * 18446744073709551616 + 2061622845322872422) * 18446744073709551616 + 2621977775824815372) * 18446744073709551616 + 18222204482450830904) * 18446744073709551616 + 8185745531005178978) * 18446744073709551616 + 9607308245706324292) * 18446744073709551616 + 9280948239031762969) * 18446744073709551616 + 4053250230655895744) * 18446744073709551616 + 118085352241233985) * 18446744073709551616 + 13927734655022821388) * 18446744073709551616 + 4123034584435232204) * 18446744073709551616 + 4955760351281071921) * 18446744073709551616 + 91211965481247814) * 18446744073709551616 + 7141340261133455557) * 18446744073709551616 + 1006562105824076668) * 18446744073709551616 + 115331625023078454) * 18446744073709551616 + 5044060408596700096) * 18446744073709551616 + 147238643028603666) * 18446744073709551616 + 14202279250468592734) * 18446744073709551616 + 9827389020899053595) * 18446744073709551616 + 12380692083449981685) * 18446744073709551616 + 7163056612853461198) * 18446744073709551616 + 14736448434767409936) * 18446744073709551616 + 1454890595643695878) * 18446744073709551616 + 3549808480312983656) * 18446744073709551616 + 15888730744979207764) * 18446744073709551616 + 10816082330411648357) * 18446744073709551616 + 14295008792482494988) * 18446744073709551616 + 14162631389236892727) * 18446744073709551616 + 10585514017929219) * 18446744073709551616 + 16634610043769092533) * 18446744073709551616 + 13642769546177490756) * 18446744073709551616 + 3928858628170140420) * 18446744073709551616 + 7099587002959749569) * 18446744073709551616 + 11320040394754251846) * 18446744073709551616 + 2390288869936582925) * 18446744073709551616 + 10198338431235490072) * 18446744073709551616 + 11651187652119898159) * 18446744073709551616 + 16362762788609454277) * 18446744073709551616 + 972779472630858590) * 18446744073709551616 + 7046352417927123558) * 18446744073709551616 + 6325635703323070809) * 18446744073709551616 + 9927605678324486851) * 18446744073709551616 + 6886709367494989208) * 18446744073709551616 + 8097834089116374548) * 18446744073709551616 + 2417527727174383202) * 18446744073709551616 + 242175964441796783) * 18446744073709551616 + 882824091083855778) * 18446744073709551616 + 1937415961871631956) * 18446744073709551616 + 10615838958084269232) * 18446744073709551616 + 12073141594617878435) * 18446744073709551616 + 1160468593446748998) * 18446744073709551616 + 12764612392698620720) * 18446744073709551616 + 16200383090540491566) * 18446744073709551616 + 330616353092974793) * 18446744073709551616 + 7301007013665921300) * 18446744073709551616 + 10996787588084213280) * 18446744073709551616 + 3841611828187417932) * 18446744073709551616 + 389178748245704953) * 18446744073709551616 + 12105795451973298668) * 18446744073709551616 + 5563324458823519757) * 18446744073709551616 + 4433519629352258330) * 18446744073709551616 + 1271898424426130537) * 18446744073709551616 + 9893340425343357324) * 18446744073709551616 + 5558783372559700807) * 18446744073709551616 + 7044091822021400688) * 18446744073709551616 + 7550651136610802177) * 18446744073709551616 + 10614123162085384707) * 18446744073709551616 + 4992813722456084364) * 18446744073709551616 + 9396028486082505242) * 18446744073709551616 + 3102712759096608820) * 18446744073709551616 + 9458406157455508680) * 18446744073709551616 + 13862155519568347140) * 18446744073709551616 + 1878868615215154806) * 18446744073709551616 + 10651920531665298624) * 18446744073709551616 + 14596826533129695777) * 18446744073709551616 + 10957601792595878534) * 18446744073709551616 + 9278896546777243440) * 18446744073709551616 + 17351820022500051250) * 18446744073709551616 + 8077374191529662465) * 18446744073709551616 + 11739758892303425949) * 18446744073709551616 + 12745413249305364000) * 18446744073709551616 + 3495243119275756672) * 18446744073709551616 + 541810752833781864) * 18446744073709551616 + 13438777358692673289) * 18446744073709551616 + 5490860593079488332) * 18446744073709551616 + 15331384408814022656) * 18446744073709551616 + 14488643176102891622) * 18446744073709551616 + 9890242557631893904) * 18446744073709551616 + 5531764110445908783) * 18446744073709551616 + 3531269611184668726) * 18446744073709551616 + 4926952405985430424) * 18446744073709551616 + 147688096313820099) * 18446744073709551616 + 3047073840721611078) * 18446744073709551616 + 7089760034281852043) * 18446744073709551616 + 10431758016992137411) * 18446744073709551616 + 9450604160360969417) * 18446744073709551616 + 5933578421930811786) * 18446744073709551616 + 1405133583055652422) * 18446744073709551616 + 10669909640735660292) * 18446744073709551616 + 14415004688508269024) * 18446744073709551616 + 979788015523070214) * 18446744073709551616 + 3226146402363606448) * 18446744073709551616 + 16166873901621333296) * 18446744073709551616 + 11969454557333580809) * 18446744073709551616 + 2512446205185927562) * 18446744073709551616 + 3545673866303056952) * 18446744073709551616 + 1648750777768643685) * 18446744073709551616 + 16755132457452771649) * 18446744073709551616 + 9226838223640735136) * 18446744073709551616 + 590370322133012748) * 18446744073709551616 + 5874671000893985330) * 18446744073709551616 + 4715155013646070367) * 18446744073709551616 + 16362757291546462211) * 18446744073709551616 + 5021514710339715855) * 18446744073709551616 + 12313271552551637592) * 18446744073709551616 + 6991348236389718048) * 18446744073709551616 + 15441770433870573890) * 18446744073709551616 + 7998824994743540416) * 18446744073709551616 + 1165658282480283160) * 18446744073709551616 + 6039621930599190163) * 18446744073709551616 + 7123930868704961727) * 18446744073709551616 + 5494458491468157322) * 18446744073709551616 + 1747835687459357392) * 18446744073709551616 + 36880139690353972) * 18446744073709551616 + 13912316753400836129) * 18446744073709551616 + 11964718416482822918) * 18446744073709551616 + 145402690431136512) * 18446744073709551616 + 2359906727705005359) * 18446744073709551616 + 16473771519504651362) * 18446744073709551616 + 9653468425409819005) * 18446744073709551616 + 963979358603437600) * 18446744073709551616 + 2454904415187256716) * 18446744073709551616 + 7099343120482185745) * 18446744073709551616 + 8581750411663916099) * 18446744073709551616 + 1807669177420926987) * 18446744073709551616 + 16457989159844509562) * 18446744073709551616 + 2408903192164974659) * 18446744073709551616 + 16367521481469135045) * 18446744073709551616 + 852419091962610206) * 18446744073709551616 + 56488509937845888) * 18446744073709551616 + 6831758527864248192) * 18446744073709551616 + 14703076205090214882) * 18446744073709551616 + 17445020182078602304) * 18446744073709551616 + 7080679017219621911) * 18446744073709551616 + 9335968040510414677) * 18446744073709551616 + 14046298571958968507) * 18446744073709551616 + 1325258420694405514) * 18446744073709551616 + 1682098345285453268) * 18446744073709551616 + 54863538064490752) * 18446744073709551616 + 13406248919399735713) * 18446744073709551616 + 10127145052910750117) * 18446744073709551616 + 14322523101122883108) * 18446744073709551616 + 14449320335902122030) * 18446744073709551616 + 7357781358527872198) * 18446744073709551616 + 5028326786033305772) * 18446744073709551616 + 10110784429356763436) * 18446744073709551616 + 3306520719643134044) * 18446744073709551616 + 7143465684584497681) * 18446744073709551616 + 8106664837904358313) * 18446744073709551616 + 3612277307415824395) * 18446744073709551616 + 7234687273748586057) * 18446744073709551616 + 16820562735531436123) * 18446744073709551616 + 10103876011282071750) * 18446744073709551616 + 4995726213057336025) * 18446744073709551616 + 3531115128585256976) * 18446744073709551616 + 6560703613480212066) * 18446744073709551616 + 6001909790379119298) * 18446744073709551616 + 7724017134828828120) * 18446744073709551616 + 9392868592614416533) * 18446744073709551616 + 16882598248590778978) * 18446744073709551616 + 205074867600548021) * 18446744073709551616 + 5933592303651946905) * 18446744073709551616 + 10709782869538153120) * 18446744073709551616 + 3549598470499539252) * 18446744073709551616 + 12613527414539824356) * 18446744073709551616 + 12292093954556241829) * 18446744073709551616 + 8544105380524369816) * 18446744073709551616 + 9274319335573166637) * 18446744073709551616 + 2965645141115352361) * 18446744073709551616 + 2706826184406702433) * 18446744073709551616 + 2649434424371111475) * 18446744073709551616 + 2779586894710195512) * 18446744073709551616 + 14124821374295087353) * 18446744073709551616 + 7494162075782371788) * 18446744073709551616 + 4119903175220710597) * 18446744073709551616 + 3774726330487327585) * 18446744073709551616 + 13935585083551537753) * 18446744073709551616 + 660952111820124364) * 18446744073709551616 + 14576011678454018488) * 18446744073709551616 + 1776852624821059670) * 18446744073709551616 + 6223995766438630953) * 18446744073709551616 + 10199265890240218002) * 18446744073709551616 + 14006688936724574220) * 18446744073709551616 + 4634172350416392842) * 18446744073709551616 + 6396530785874443777) * 18446744073709551616 + 17386736392784658607) * 18446744073709551616 + 6372689719509890198) * 18446744073709551616 + 10795773765578286368) * 18446744073709551616 + 7111885511443847300) * 18446744073709551616 + 5930185550725851937) * 18446744073709551616 + 10346398142596670819) * 18446744073709551616 + 7796101800047762457) * 18446744073709551616 + 3795914886757097492) * 18446744073709551616 + 8181375497579188615) * 18446744073709551616 + 389162050469323096) * 18446744073709551616 + 10995707567188347960) * 18446744073709551616 + 3100636076727028409) * 18446744073709551616 + 9729286763807924673) * 18446744073709551616 + 6210710912472601862) * 18446744073709551616 + 2317884500142134090) * 18446744073709551616 + 11927507973141867361) * 18446744073709551616 + 13931068667594555477) * 18446744073709551616 + 3186343279148221203) * 18446744073709551616 + 5376601986979648165) * 18446744073709551616 + 5287597653912667746) * 18446744073709551616 + 5945618104488039682) * 18446744073709551616 + 5497339497214927634) * 18446744073709551616 + 10606260045662431302) * 18446744073709551616 + 10543880215399074325) * 18446744073709551616 + 220124962768629810) * 18446744073709551616 + 5950971210401337511) * 18446744073709551616 + 10545270088425603856) * 18446744073709551616 + 1434618077832127800) * 18446744073709551616 + 14087993328264881328) * 18446744073709551616 + 11947007829365238113) * 18446744073709551616 + 10598316571717871493) * 18446744073709551616 + 3342729298374118040) * 18446744073709551616 + 17340286394276850729) * 18446744073709551616 + 2532875158927589572) * 18446744073709551616 + 368737521835886914) * 18446744073709551616 + 12745365996644109368) * 18446744073709551616 + 1964002732810783273) * 18446744073709551616 + 9918347789543367104) * 18446744073709551616 + 15679423542412464559) * 18446744073709551616 + 4911196353366902407) * 18446744073709551616 + 12106596055253159082) * 18446744073709551616 + 16232588311071846481) * 18446744073709551616 + 2758780240360915154) * 18446744073709551616 + 5340258724696138162) * 18446744073709551616 + 1774687085532200976) * 18446744073709551616 + 5822947781585670288) * 18446744073709551616 + 14305578677267857537) * 18446744073709551616 + 12761126852575142174) * 18446744073709551616 + 9822469775738312211) * 18446744073709551616 + 16829257211493703778) * 18446744073709551616 + 137106012918009988) * 18446744073709551616 + 452699998831252650) * 18446744073709551616 + 10665178444811707644) * 18446744073709551616 + 10574926025051773056) * 18446744073709551616 + 7747924531009103796) * 18446744073709551616 + 12003168669856507267) * 18446744073709551616 + 2463823554331884477) * 18446744073709551616 + 1196499927524845086) * 18446744073709551616 + 3572219582943451624) * 18446744073709551616 + 9571436470228562226) * 18446744073709551616 + 939133040507683604) * 18446744073709551616 + 2834492682675882457) * 18446744073709551616 + 16754772441203034465) * 18446744073709551616 + 475297347295788067) * 18446744073709551616 + 2748727985428958793) * 18446744073709551616 + 15098041663340310321) * 18446744073709551616 + 11040179231832948801) * 18446744073709551616 + 9446905293864894476) * 18446744073709551616 + 14517357679736894042) * 18446744073709551616 + 20594952847020688) * 18446744073709551616 + 5641106146755219544) * 18446744073709551616 + 14270148032826623106) * 18446744073709551616 + 7926582969188254348) * 18446744073709551616 + 5205038723137275923) * 18446744073709551616 + 6725855193856266947) * 18446744073709551616 + 9396841852521971864) * 18446744073709551616 + 9686198962845282318) * 18446744073709551616 + 10605981836251759818) * 18446744073709551616 + 10701220124652879120) * 18446744073709551616 + 11008594418836186640) * 18446744073709551616 + 1336821430171568388) * 18446744073709551616 + 13705581396064546609) * 18446744073709551616 + 2342511929425139749) * 18446744073709551616 + 15430478979949751304) * 18446744073709551616 + 339111936088793388) * 18446744073709551616 + 4400181592770398524) * 18446744073709551616 + 2689511064462592336) * 18446744073709551616 + 235487238271742529) * 18446744073709551616 + 2968211440083683785) * 18446744073709551616 + 6063134383510064649) * 18446744073709551616 + 3803998668273634097) * 18446744073709551616 + 10459663875666257993) * 18446744073709551616 + 5274318753231958798) * 18446744073709551616 + 663482307018146379) * 18446744073709551616 + 5361857670872717424) * 18446744073709551616 + 5261928555627713011) * 18446744073709551616 + 15062536941466993538) * 18446744073709551616 + 2398607738365573318) * 18446744073709551616 + 7222369812463724177) * 18446744073709551616 + 16992372616635634883) * 18446744073709551616 + 9376575311423522941) * 18446744073709551616 + 469566520454640010) * 18446744073709551616 + 1314302362863043712) * 18446744073709551616 + 14087898666645067992) * 18446744073709551616 + 9695194778006266929) * 18446744073709551616 + 11821184607999232804) * 18446744073709551616 + 9512889120821673729) * 18446744073709551616 + 323626310786102301) * 18446744073709551616 + 6918674735233015080) * 18446744073709551616 + 323698706759737630) * 18446744073709551616 + 13623545934016597069) * 18446744073709551616 + 2519234650938673277) * 18446744073709551616 + 2757384477759844752) * 18446744073709551616 + 15283106629280743331) * 18446744073709551616 + 4692207210840245512) * 18446744073709551616 + 17295129299820614681) * 18446744073709551616 + 17363910974230264903) * 18446744073709551616 + 4623265594191290370) * 18446744073709551616 + 640262682325566006) * 18446744073709551616 + 7043940537229708432) * 18446744073709551616 + 4955707957528498584) * 18446744073709551616 + 15152581299654767393) * 18446744073709551616 + 12040550633760394304) * 18446744073709551616 + 10540112287677554831) * 18446744073709551616 + 5191673230955667188) * 18446744073709551616 + 4766270829431914628) * 18446744073709551616 + 9690692529898328097) * 18446744073709551616 + 1098895388955714650) * 18446744073709551616 + 180656358604871872) * 18446744073709551616 + 10016093830523921063) * 18446744073709551616 + 11678197832393238212) * 18446744073709551616 + 3211842863370392344) * 18446744073709551616 + 9259619302741590302) * 18446744073709551616 + 17409525521154786402) * 18446744073709551616 + 9534284041466503443) * 18446744073709551616 + 1816227511298983473) * 18446744073709551616 + 2464339882689431596) * 18446744073709551616 + 7152642208615760584) * 18446744073709551616 + 16717397531608237109) * 18446744073709551616 + 6638877193348517384) * 18446744073709551616 + 8729739945270451249) * 18446744073709551616 + 74323449245744180) * 18446744073709551616 + 9445209572341958672) * 18446744073709551616 + 5132978792872333849) * 18446744073709551616 + 7043924646118675066) * 18446744073709551616 + 4812426195508595993) * 18446744073709551616 + 9802085049134887777) * 18446744073709551616 + 16147991654128715072) * 18446744073709551616 + 7799531142599977616) * 18446744073709551616 + 11120311383942767250) * 18446744073709551616 + 13983730929424716915) * 18446744073709551616 + 9227948158550599586) * 18446744073709551616 + 1183054755462087702) * 18446744073709551616 + 7161297563059260532) * 18446744073709551616 + 9369220329602883456) * 18446744073709551616 + 2345926813841983908) * 18446744073709551616 + 919721708152750629) * 18446744073709551616 + 3783254963468514848) * 18446744073709551616 + 1374459910041369700) * 18446744073709551616 + 14108654351937454335) * 18446744073709551616 + 3545598824464484685) * 18446744073709551616 + 2284625251529328612) * 18446744073709551616 + 14178440151074931120) * 18446744073709551616 + 17474134187845893868) * 18446744073709551616 + 6349901305341285127) * 18446744073709551616 + 12395599323449127754) * 18446744073709551616 + 6987644147495369278) * 18446744073709551616 + 446171867381723337) * 18446744073709551616 + 5166862990905069986) * 18446744073709551616 + 18284384456708778) * 18446744073709551616 + 4407138503828082490) * 18446744073709551616 + 5406153961357719105) * 18446744073709551616 + 16508613976595134698) * 18446744073709551616 + 13275572955562515471) * 18446744073709551616 + 110345339348958725) * 18446744073709551616 + 10510840817713730679) * 18446744073709551616 + 29338681216967090) * 18446744073709551616 + 1065333340546761646) * 18446744073709551616 + 17600584536895959264) * 18446744073709551616 + 8435992219869846820) * 18446744073709551616 + 11425221359534393027) * 18446744073709551616 + 11412791836549375756) * 18446744073709551616 + 14443965722849907740) * 18446744073709551616 + 13847036513235707911) * 18446744073709551616 + 11786485793745387748) * 18446744073709551616 + 1811694498761728840) * 18446744073709551616 + 1964019194844841753) * 18446744073709551616 + 16934491602473058496) * 18446744073709551616 + 16298866182481524521) * 18446744073709551616 + 3178084591613348231) * 18446744073709551616 + 1442035375991276338) * 18446744073709551616 + 5250098205529903158) * 18446744073709551616 + 4841961624376805583) * 18446744073709551616 + 479743875125346753) * 18446744073709551616 + 90318493075755608) * 18446744073709551616 + 3892854016821103848) * 18446744073709551616 + 14809802770805961665) * 18446744073709551616 + 11896470417640025920) * 18446744073709551616 + 4050006155991288845) * 18446744073709551616 + 16142878590994970113) * 18446744073709551616 + 124520142224810094) * 18446744073709551616 + 1340444214191387417) * 18446744073709551616 + 964203005671293804) * 18446744073709551616 + 347257660184867124) * 18446744073709551616 + 7843142129526053652) * 18446744073709551616 + 10992585524228441091) * 18446744073709551616 + 6644165878775599244) * 18446744073709551616 + 7522214416128686106) * 18446744073709551616 + 14055749112079755366) * 18446744073709551616 + 4845927769451948244) * 18446744073709551616 + 3521931261854927148) * 18446744073709551616 + 1896889611264296588) * 18446744073709551616 + 14124207843835976080) * 18446744073709551616 + 14991524749478736870) * 18446744073709551616 + 3538108651089266694) * 18446744073709551616 + 8099199695534004834) * 18446744073709551616 + 7551323695195123761) * 18446744073709551616 + 670218396302565963) * 18446744073709551616 + 415675193162363218) * 18446744073709551616 + 3531047168513513586) * 18446744073709551616 + 3597311880049232898) * 18446744073709551616 + 5532088462659838769) * 18446744073709551616 + 7075498786339972772) * 18446744073709551616 + 11543618889335477900) * 18446744073709551616 + 11694447868522983474) * 18446744073709551616 + 12785465598348645460) * 18446744073709551616 + 443648132166930441) * 18446744073709551616 + 10141357620698055466) * 18446744073709551616 + 14182279851817641300) * 18446744073709551616 + 7030851500993484788) * 18446744073709551616 + 10992110535190562466) * 18446744073709551616 + 15880555742860714637) * 18446744073709551616 + 3769238466313856537) * 18446744073709551616 + 2309515962241925706) * 18446744073709551616 + 224831992536647874) * 18446744073709551616 + 11890735097993701676) * 18446744073709551616 + 1590636580333700408) * 18446744073709551616 + 14124001138595600632) * 18446744073709551616 + 14339633163641172352) * 18446744073709551616 + 1952503993520557638) * 18446744073709551616 + 2704133237444267288) * 18446744073709551616 + 11584464682372067376) * 18446744073709551616 + 14496269527149191375) * 18446744073709551616 + 5032884058794914137) * 18446744073709551616 + 1776852624814817366) * 18446744073709551616 + 2765231165913467923) * 18446744073709551616 + 1010447229771985713) * 18446744073709551616 + 6348009103755862122) * 18446744073709551616 + 13272124886995049483) * 18446744073709551616 + 17404166980799479858) * 18446744073709551616 + 5863151014924537934) * 18446744073709551616 + 4641574730688088360) * 18446744073709551616 + 854291972866024178) * 18446744073709551616 + 10574858956309829788) * 18446744073709551616 + 6182389132973577089) * 18446744073709551616 + 10775302771153381794) * 18446744073709551616 + 17191015441022630552) * 18446744073709551616 + 17608243733913284631) * 18446744073709551616 + 2526531763841600521) * 18446744073709551616 + 11737319343161745591) * 18446744073709551616 + 12768931553777396053) * 18446744073709551616 + 1640619281715512745) * 18446744073709551616 + 2747990250401313200) * 18446744073709551616 + 12328745103000743107) * 18446744073709551616 + 5554593737095038213) * 18446744073709551616 + 579173006988895146) * 18446744073709551616 + 16190789275784605740) * 18446744073709551616 + 662615541672507597) * 18446744073709551616 + 9617549441027359023) * 18446744073709551616 + 65493510766647450) * 18446744073709551616 + 3119930307200322242) * 18446744073709551616 + 5712074118076850977) * 18446744073709551616 + 6138741233204614400) * 18446744073709551616 + 7794147735898761226) * 18446744073709551616 + 10019951998350302866) * 18446744073709551616 + 15082072881571112019) * 18446744073709551616 + 901328394314359571) * 18446744073709551616 + 9964645205596971628) * 18446744073709551616 + 3652779946346250412) * 18446744073709551616 + 5872735870169977924) * 18446744073709551616 + 10811481114624419042) * 18446744073709551616 + 9381368834522390449) * 18446744073709551616 + 3769399020601560339) * 18446744073709551616 + 14165520508023793862) * 18446744073709551616 + 2482154445609173147) * 18446744073709551616 + 10143317499339779149) * 18446744073709551616 + 1388828362659808457) * 18446744073709551616 + 2702830904273809712) * 18446744073709551616 + 10920270647016301996) * 18446744073709551616 + 5553613563242941956) * 18446744073709551616 + 2677849551042311753) * 18446744073709551616 + 10986571630193174040) * 18446744073709551616 + 11972550036010836172) * 18446744073709551616 + 13968025160648863793) * 18446744073709551616 + 1774583339719152218) * 18446744073709551616 + 2551619113313535913) * 18446744073709551616 + 9926985553693975809) * 18446744073709551616 + 3126070515327059608) * 18446744073709551616 + 8079995706497343623) * 18446744073709551616 + 11694937532339955299) * 18446744073709551616 + 3513987727288205344) * 18446744073709551616 + 14296130161031365005) * 18446744073709551616 + 9331675051726578246) * 18446744073709551616 + 14087547922962847988) * 18446744073709551616 + 4272860677117317830) * 18446744073709551616 + 2704793166978558306) * 18446744073709551616 + 5661923179865084068) * 18446744073709551616 + 12698539710006639886) * 18446744073709551616 + 3574036113687529572) * 18446744073709551616 + 16242849228602777679) * 18446744073709551616 + 84523858921717811) * 18446744073709551616 + 644038403662922128) * 18446744073709551616 + 171336900987060296) * 18446744073709551616 + 1693388961429988364) * 18446744073709551616 + 4039978637563892547) * 18446744073709551616 + 12737307321981512216) * 18446744073709551616 + 11570685808400576036) * 18446744073709551616 + 10323396269699568403) * 18446744073709551616 + 4937503759006949650) * 18446744073709551616 + 5384201399162704538) * 18446744073709551616 + 2308445620691437466) * 18446744073709551616 + 5495426346923877200) * 18446744073709551616 + 15073979378391853644) * 18446744073709551616 + 4617213637200813956) * 18446744073709551616 + 8128225489134348338) * 18446744073709551616 + 8095810596673180683) * 18446744073709551616 + 9667016045769121805) * 18446744073709551616 + 641766814288314934) * 18446744073709551616 + 14173138509455992108) * 18446744073709551616 + 4833086018024443892) * 18446744073709551616 + 11063042234653418881) * 18446744073709551616 + 15016321543101243544) * 18446744073709551616 + 11253664521828835337) * 18446744073709551616 + 13953704915361713252) * 18446744073709551616 + 16196688018241280031) * 18446744073709551616 + 888347422447837259) * 18446744073709551616 + 1261035970657633368) * 18446744073709551616 + 279832313604604056) * 18446744073709551616 + 9907985445528150572) * 18446744073709551616 + 4040013755369378052) * 18446744073709551616 + 4145530586595920993) * 18446744073709551616 + 13872662298961395738) * 18446744073709551616 + 230539488689127436) * 18446744073709551616 + 13934139310145044745) * 18446744073709551616 + 10556582873287219312) * 18446744073709551616 + 2362502013043443746) * 18446744073709551616 + 5423474306003645617) * 18446744073709551616 + 151407632589797062) * 18446744073709551616 + 6204239718510594693) * 18446744073709551616 + 3514217747269681667) * 18446744073709551616 + 15029921084948392991) * 18446744073709551616 + 13857026572802158599) * 18446744073709551616 + 9360734302276485632) * 18446744073709551616 + 14092044029348747480) * 18446744073709551616 + 3712767181634932697) * 18446744073709551616 + 2884523756090132257) * 18446744073709551616 + 17637082373482380312) * 18446744073709551616 + 9239564089787889420) * 18446744073709551616 + 15103252053058832482) * 18446744073709551616 + 11621592991491266617) * 18446744073709551616 + 41681936556834824) * 18446744073709551616 + 1110891606071165905) * 18446744073709551616 + 16753925816151322880) * 18446744073709551616 + 7353468002132170563) * 18446744073709551616 + 1804309069571298754) * 18446744073709551616 + 5766825332534443265) * 18446744073709551616 + 9833751056868192778) * 18446744073709551616 + 11533441293963315202) * 18446744073709551616 + 270860299488506094) * 18446744073709551616 + 7043760268991205990) * 18446744073709551616 + 2119274640568616745) * 18446744073709551616 + 10575437939526754992) * 18446744073709551616 + 14641545816725268620) * 18446744073709551616 + 4617072848168655236) * 18446744073709551616 + 5821678706558550577) * 18446744073709551616 + 17317493783634138122) * 18446744073709551616 + 443636639404557852) * 18446744073709551616 + 520820256712139210) * 18446744073709551616 + 10574702724051480884) * 18446744073709551616 + 4078132728838295044) * 18446744073709551616 + 10810604023220635521) * 18446744073709551616 + 13444600432150211993) * 18446744073709551616 + 3762348994784014605) * 18446744073709551616 + 9446307612330240100) * 18446744073709551616 + 13955532716142329912) * 18446744073709551616 + 9253794149642485769) * 18446744073709551616 + 175644812057707341) * 18446744073709551616 + 16753853254018884032) * 18446744073709551616 + 7504496935636179401) * 18446744073709551616 + 4543239901434498115) * 18446744073709551616 + 3253148780167479089) * 18446744073709551616 + 4060022002952876569) * 18446744073709551616 + 237859143904803013) * 18446744073709551616 + 164390049616719984) * 18446744073709551616 + 87865274525646886) * 18446744073709551616 + 621511057529405744) * 18446744073709551616 + 144984538874442816) * 18446744073709551616 + 14078807006452658264) * 18446744073709551616 + 8077216042242480517) * 18446744073709551616 + 8757252741339904563) * 18446744073709551616 + 8123396073143979054) * 18446744073709551616 + 9683890538197778826) * 18446744073709551616 + 326528299352645878) * 18446744073709551616 + 229772645064245348) * 18446744073709551616 + 3296676806388548656) * 18446744073709551616 + 468866952129151233) * 18446744073709551616 + 7693503536608336293) * 18446744073709551616 + 3759540842002983947) * 18446744073709551616 + 223215676087736422) * 18446744073709551616 + 16203443967270373403) * 18446744073709551616 + 10111716985400574006) * 18446744073709551616 + 781700013927301805) * 18446744073709551616 + 2891685426901895528) * 18446744073709551616 + 6063164691919803590) * 18446744073709551616 + 4686649731305278530) * 18446744073709551616 + 10143479944563429401) * 18446744073709551616 + 10971486313102331405) * 18446744073709551616 + 14058834379237562565) * 18446744073709551616 + 181278823902523551) * 18446744073709551616 + 42871269207005298) * 18446744073709551616 + 1408562397796795602) * 18446744073709551616 + 5531094504120042704) * 18446744073709551616 + 10908219997736150354) * 18446744073709551616 + 11102086883712472580) * 18446744073709551616 + 10487971232855695458) * 18446744073709551616 + 40332733400264739) * 18446744073709551616 + 5519743561341907731) * 18446744073709551616 + 9534551428902035728) * 18446744073709551616 + 3634553440065227860) * 18446744073709551616 + 2397647897050351690) * 18446744073709551616 + 12539177847002597793) * 18446744073709551616 + 199144097031143333) * 18446744073709551616 + 3755881667196694791) * 18446744073709551616 + 14165513910794447044) * 18446744073709551616 + 68173433604225063) * 18446744073709551616 + 895111618181374740) * 18446744073709551616 + 540474300575613204) * 18446744073709551616 + 234448866545937120) * 18446744073709551616 + 4232556941948358252) * 18446744073709551616 + 4037235852043718081) * 18446744073709551616 + 13890896608915123761) * 18446744073709551616 + 15354456862766601) * 18446744073709551616 + 7141023739172577293) * 18446744073709551616 + 13955536770574790761) * 18446744073709551616 + 112647167370969142) * 18446744073709551616 + 603510964750680872) * 18446744073709551616 + 144556683346494336) * 18446744073709551616 + 7082587922124249100) * 18446744073709551616 + 12109025125637231362) * 18446744073709551616 + 17102139698706429636) * 18446744073709551616 + 15013419820164112406) * 18446744073709551616 + 1344899435859371166) * 18446744073709551616 + 9415422364145254566) * 18446744073709551616 + 7160813780478761116) * 18446744073709551616 + 1444613185878361313) * 18446744073709551616 + 11061518862325408992) * 18446744073709551616 + 10822818627097470209) * 18446744073709551616 + 7210896880614520580) * 18446744073709551616 + 8078052762014782470) * 18446744073709551616 + 4649969296443781153) * 18446744073709551616 + 10150966494497869) * 18446744073709551616 + 285446970838745333) * 18446744073709551616 + 2999529925393467744) * 18446744073709551616 + 2096667580510373638) * 18446744073709551616 + 2811217107141888000) * 18446744073709551616 + 15304991199931151128) * 18446744073709551616 + 14995017362227634182) * 18446744073709551616 + 880456976839045707) * 18446744073709551616 + 4662674222381043755) * 18446744073709551616 + 3605154697822489678) * 18446744073709551616 + 362012014917550384) * 18446744073709551616 + 14537782751689978192) * 18446744073709551616 + 2528947185660463168) * 18446744073709551616 + 6198079068806129664) * 18446744073709551616 + 17515273511805925524) * 18446744073709551616 + 12689817773487213574) * 18446744073709551616 + 5934058796941931301) * 18446744073709551616 + 9273353912730525736) * 18446744073709551616 + 7147233712093599900) * 18446744073709551616 + 309692851771080945) * 18446744073709551616 + 11060964700932302048) * 18446744073709551616 + 1743368092473885964) * 18446744073709551616 + 5765241485993718528) * 18446744073709551616 + 8076502450569221123) * 18446744073709551616 + 6919782133175187457) * 18446744073709551616 + 10133374307926143) 17 5 13 11 1 6
def s46Data : (Nat → Nat × Nat) := fun i => decodeNode 11 24 (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((97 * 18446744073709551616 + 14194863979783800062) * 18446744073709551616 + 3541224693213960676) * 18446744073709551616 + 15650541771111574018) * 18446744073709551616 + 312263245024584779) * 18446744073709551616 + 1865696418112018916) * 18446744073709551616 + 5116340166822478873) * 18446744073709551616 + 11835461625303917605) * 18446744073709551616 + 1847605156861481603) * 18446744073709551616 + 14229725301653620114) * 18446744073709551616 + 9492877883480265661) * 18446744073709551616 + 10557484472141845123) * 18446744073709551616 + 13148861327065986657) * 18446744073709551616 + 14099444437994259366) * 18446744073709551616 + 118115561734240803) * 18446744073709551616 + 10921936720054424394) * 18446744073709551616 + 4869009825237975953) * 18446744073709551616 + 3540833271347581571) * 18446744073709551616 + 10122442196692733050) * 18446744073709551616 + 4866704424119706505) * 18446744073709551616 + 5328753423838413187) * 18446744073709551616 + 9885968017140188794) * 18446744073709551616 + 2559840930601399174) * 18446744073709551616 + 145105377812314659) * 18446744073709551616 + 9223630973892263449) * 18446744073709551616 + 10051500020622033787) * 18446744073709551616 + 10557415516974703043) * 18446744073709551616 + 8719201395254981377) * 18446744073709551616 + 11776203442913182551) * 18446744073709551616 + 5378232855699789987) * 18446744073709551616 + 5006493415926610689) * 18446744073709551616 + 16373682980027220792) * 18446744073709551616 + 5288132382685612643) * 18446744073709551616 + 3911907572850046209) * 18446744073709551616 + 16948454882369735474) * 18446744073709551616 + 7044529535734395403) * 18446744073709551616 + 3616675490286481737) * 18446744073709551616 + 16370947532383675184) * 18446744073709551616 + 174286104486169059) * 18446744073709551616 + 3342413280183528218) * 18446744073709551616 + 4839709625299387176) * 18446744073709551616 + 138243804223398339) * 18446744073709551616 + 2391696318610481225) * 18446744073709551616 + 16365880982484116253) * 18446744073709551616 + 3606008025264763139) * 18446744073709551616 + 2090245397875464265) * 18446744073709551616 + 7140459696337584916) * 18446744073709551616 + 10557303366781985219) * 18446744073709551616 + 1383074659494466304) * 18446744073709551616 + 16362195659638620930) * 18446744073709551616 + 3621738535050037730) * 18446744073709551616 + 18231207887361992801) * 18446744073709551616 + 14043967132434203365) * 18446744073709551616 + 10557237396080367778) * 18446744073709551616 + 15492535375014581762) * 18446744073709551616 + 4812820242220827337) * 18446744073709551616 + 138144369684806178) * 18446744073709551616 + 14439036045006915608) * 18446744073709551616 + 11729625825556988611) * 18446744073709551616 + 7044405602163581378) * 18446744073709551616 + 13488917183820117554) * 18446744073709551616 + 4806495576101241508) * 18446744073709551616 + 162866475241839170) * 18446744073709551616 + 11248376228677325570) * 18446744073709551616 + 4794927201245594249) * 18446744073709551616 + 10557150534656614850) * 18446744073709551616 + 9807057165081544754) * 18446744073709551616 + 4792140351349604988) * 18446744073709551616 + 5323943371162601954) * 18446744073709551616 + 8025909768417861705) * 18446744073709551616 + 16311019437745103446) * 18446744073709551616 + 3531477836660617474) * 18446744073709551616 + 5936239425754385810) * 18446744073709551616 + 9386761810936916548) * 18446744073709551616 + 1775056599178705442) * 18446744073709551616 + 4756480988191277568) * 18446744073709551616 + 4774433815107617345) * 18446744073709551616 + 7044256854015906434) * 18446744073709551616 + 3853430043837609265) * 18446744073709551616 + 12841223798067360309) * 18446744073709551616 + 10557057076162683330) * 18446744073709551616 + 3681950200552895234) * 18446744073709551616 + 158350024784880177) * 18446744073709551616 + 7044246653602169354) * 18446744073709551616 + 3531290710292705536) * 18446744073709551616 + 4769700966990176814) * 18446744073709551616 + 1892119883125711426) * 18446744073709551616 + 2817637252159645258) * 18446744073709551616 + 7072140025492277796) * 18446744073709551616 + 5287828709823492490) * 18446744073709551616 + 2607868013282731058) * 18446744073709551616 + 4763429902100873753) * 18446744073709551616 + 1892102389722788418) * 18446744073709551616 + 1441787486018866433) * 18446744073709551616 + 5335975980440846860) * 18446744073709551616 + 5323830121458190818) * 18446744073709551616 + 655909297900882066) * 18446744073709551616 + 11674792868162716165) * 18446744073709551616 + 162698246731536961) * 18446744073709551616 + 18375321995148655922) * 18446744073709551616 + 4754985652293091837) * 18446744073709551616 + 5323810125699875393) * 18446744073709551616 + 17891220180512666649) * 18446744073709551616 + 16858101409492148721) * 18446744073709551616 + 5323801536301498689) * 18446744073709551616 + 16947680821467277825) * 18446744073709551616 + 4749327839982125541) * 18446744073709551616 + 144641174498252961) * 18446744073709551616 + 15932119024293499930) * 18446744073709551616 + 4743470741159797198) * 18446744073709551616 + 189657074081929825) * 18446744073709551616 + 14648628258202044722) * 18446744073709551616 + 4739758102493118915) * 18446744073709551616 + 1851475542444552769) * 18446744073709551616 + 13338045445654554650) * 18446744073709551616 + 4731085841463140771) * 18446744073709551616 + 1846934972810230305) * 18446744073709551616 + 11031744965755115922) * 18446744073709551616 + 9337476886482250133) * 18446744073709551616 + 162560124870091201) * 18446744073709551616 + 9656255840251905402) * 18446744073709551616 + 2415444258943775109) * 18446744073709551616 + 1774845965514412673) * 18446744073709551616 + 8818542275538811234) * 18446744073709551616 + 4717320917133943157) * 18446744073709551616 + 5334923092113502729) * 18446744073709551616 + 8372624314389853209) * 18446744073709551616 + 4714761116488221031) * 18446744073709551616 + 3621276946297164417) * 18446744073709551616 + 5864180745100152978) * 18446744073709551616 + 9317773636941234510) * 18446744073709551616 + 10556804083783387489) * 18446744073709551616 + 5575950348281006689) * 18446744073709551616 + 13928025479803658569) * 18446744073709551616 + 3567207461809113697) * 18446744073709551616 + 4265543498100454426) * 18446744073709551616 + 4698541394750505258) * 18446744073709551616 + 8800361437901494441) * 18446744073709551616 + 3033351550804765184) * 18446744073709551616 + 8730951911055434025) * 18446744073709551616 + 70132352821035081) * 18446744073709551616 + 2954433002771391770) * 18446744073709551616 + 5270217072278919458) * 18446744073709551616 + 7043948889944234473) * 18446744073709551616 + 2484334567819910802) * 18446744073709551616 + 9303163737823875351) * 18446744073709551616 + 1813005831211659665) * 18446744073709551616 + 1527038124782326833) * 18446744073709551616 + 11605655847748391182) * 18446744073709551616 + 94872463821635697) * 18446744073709551616 + 1043182603441081601) * 18446744073709551616 + 6416785976298862861) * 18446744073709551616 + 8811587865143966241) * 18446744073709551616 + 892206460120402785) * 18446744073709551616 + 13910372956954566917) * 18446744073709551616 + 7057427598305235585) * 18446744073709551616 + 315912799224136705) * 18446744073709551616 + 16790546380258056452) * 18446744073709551616 + 10556722824607916537) * 18446744073709551616 + 243696871216841497) * 18446744073709551616 + 17943213622785847555) * 18446744073709551616 + 1844508926834579617) * 18446744073709551616 + 216341020285666194) * 18446744073709551616 + 9296126863038597378) * 18446744073709551616 + 7043913498606305713) * 18446744073709551616 + 144564896937869824) * 18446744073709551616 + 15637061169749967106) * 18446744073709551616 + 1840001557165013680) * 18446744073709551616 + 18158884215810227200) * 18446744073709551616 + 8141543309043718395) * 18446744073709551616 + 97103373584236760) * 18446744073709551616 + 18086589125009930874) * 18446744073709551616 + 11599718072304386298) * 18446744073709551616 + 1867017343435628992) * 18446744073709551616 + 17976717113769916586) * 18446744073709551616 + 16209862918919975155) * 18446744073709551616 + 10556701043753515552) * 18446744073709551616 + 17033371269970586625) * 18446744073709551616 + 3525193505646477547) * 18446744073709551616 + 7086672818748457560) * 18446744073709551616 + 16933984208997116673) * 18446744073709551616 + 4101372954745559275) * 18446744073709551616 + 7043885428443144640) * 18446744073709551616 + 16594182314501137713) * 18446744073709551616 + 9864344438743089378) * 18446744073709551616 + 7043877630929428960) * 18446744073709551616 + 16004175548079726178) * 18446744073709551616 + 11591528634336321756) * 18446744073709551616 + 7079900927168873032) * 18446744073709551616 + 15887187499601156913) * 18446744073709551616 + 61750500823556314) * 18446744073709551616 + 5323494667446792448) * 18446744073709551616 + 15729394377876887858) * 18446744073709551616 + 637595286078818521) * 18446744073709551616 + 3531060706056667352) * 18446744073709551616 + 15664259305163511881) * 18446744073709551616 + 6978435825040212183) * 18446744073709551616 + 5361772068823583072) * 18446744073709551616 + 15492454011558745673) * 18446744073709551616 + 6977819686191859926) * 18446744073709551616 + 3531057406984716360) * 18446744073709551616 + 15420396412022084353) * 18446744073709551616 + 10435537567936497873) * 18446744073709551616 + 1819684781304085024) * 18446744073709551616 + 15015494633059307570) * 18446744073709551616 + 4670235325335421135) * 18446744073709551616 + 12313068405162658144) * 18446744073709551616 + 14850990094791265402) * 18446744073709551616 + 2363371385150105803) * 18446744073709551616 + 3531045629378316904) * 18446744073709551616 + 14576437624473438746) * 18446744073709551616 + 13891637037239019720) * 18446744073709551616 + 5361755576148183392) * 18446744073709551616 + 14411853918121281562) * 18446744073709551616 + 13891099753932579010) * 18446744073709551616 + 8800247502209960320) * 18446744073709551616 + 13725318811726429465) * 18446744073709551616 + 2935504218916782268) * 18446744073709551616 + 12313045315417104832) * 18446744073709551616 + 13351361694567282968) * 18446744073709551616 + 16192413187330687158) * 18446744073709551616 + 1893964174270411328) * 18446744073709551616 + 12977765216201782089) * 18446744073709551616 + 6967914494590828722) * 18446744073709551616 + 5361730287379237216) * 18446744073709551616 + 12781709080434618417) * 18446744073709551616 + 16766673816739020972) * 18446744073709551616 + 7043819044485227104) * 18446744073709551616 + 12250125968140708498) * 18446744073709551616 + 9271048788015921321) * 18446744073709551616 + 60984832412901824) * 18446744073709551616 + 12146912601359558473) * 18446744073709551616 + 10999841328707756199) * 18446744073709551616 + 1866926083830854064) * 18446744073709551616 + 12002797404694291809) * 18446744073709551616 + 13881556095554617509) * 18446744073709551616 + 69987842866241984) * 18446744073709551616 + 11766103328560816969) * 18446744073709551616 + 6963490128231819425) * 18446744073709551616 + 3596301534291386984) * 18446744073709551616 + 11556729913485074505) * 18446744073709551616 + 6962619108835377310) * 18446744073709551616 + 7043801760864547400) * 18446744073709551616 + 11059363595669247538) * 18446744073709551616 + 5230475496988502161) * 18446744073709551616 + 7043789565975415136) * 18446744073709551616 + 10455749268244303970) * 18446744073709551616 + 4651684364049039501) * 18446744073709551616 + 3530977454150345320) * 18446744073709551616 + 9971462750161373769) * 18446744073709551616 + 6956399652221083784) * 18446744073709551616 + 3594022147364237792) * 18446744073709551616 + 9748719269362828850) * 18446744073709551616 + 7531761889260404870) * 18446744073709551616 + 173535926931323424) * 18446744073709551616 + 9343527219342901345) * 18446744073709551616 + 13871142139269367936) * 18446744073709551616 + 1891653105515211488) * 18446744073709551616 + 9041574924782697728) * 18446744073709551616 + 16175886049091414139) * 18446744073709551616 + 5325642114447126784) * 18446744073709551616 + 8812040855501699145) * 18446744073709551616 + 16751219492683591800) * 18446744073709551616 + 12312969449110266312) * 18446744073709551616 + 8314137988502155849) * 18446744073709551616 + 16173017663616966770) * 18446744073709551616 + 7079782862805885504) * 18446744073709551616 + 8070591753639456634) * 18446744073709551616 + 2337194210757304431) * 18446744073709551616 + 65424242676550208) * 18446744073709551616 + 7888653345949772824) * 18446744073709551616 + 11559615616681918571) * 18446744073709551616 + 1873615514717741632) * 18446744073709551616 + 7501097469816629346) * 18446744073709551616 + 4640865821797261414) * 18446744073709551616 + 7043742284690895104) * 18446744073709551616 + 7350103729216972129) * 18446744073709551616 + 13862979330103165026) * 18446744073709551616 + 7091024685762169448) * 18446744073709551616 + 7010240265955336265) * 18446744073709551616 + 6944658104263966815) * 18446744073709551616 + 12312943060829614664) * 18446744073709551616 + 6636696561298463746) * 18446744073709551616 + 5214044944040902747) * 18446744073709551616 + 81165582759262752) * 18446744073709551616 + 6485509307451332865) * 18446744073709551616 + 5213199419551965272) * 18446744073709551616 + 8800130848744026696) * 18446744073709551616 + 6355212771315439642) * 18446744073709551616 + 4636458326115369048) * 18446744073709551616 + 8800129334902194496) * 18446744073709551616 + 6269362897254634874) * 18446744073709551616 + 2329875860926654548) * 18446744073709551616 + 5287318538008408552) * 18446744073709551616 + 6066780068233892913) * 18446744073709551616 + 23831778460049489) * 18446744073709551616 + 7043719193603158448) * 18446744073709551616 + 5850457739241738594) * 18446744073709551616 + 7516615256690026576) * 18446744073709551616 + 5325594835444302256) * 18446744073709551616 + 5785621725520088649) * 18446744073709551616 + 16739397542960246862) * 18446744073709551616 + 12312925468642533824) * 18446744073709551616 + 5497171438038174769) * 18446744073709551616 + 21419484218171468) * 18446744073709551616 + 7091000496504916648) * 18446744073709551616 + 5425263373684067121) * 18446744073709551616 + 12703301257418309707) * 18446744073709551616 + 1815033535858893248) * 18446744073709551616 + 5353205775360084553) * 18446744073709551616 + 6938412259389026378) * 18446744073709551616 + 7115767785120662112) * 18446744073709551616 + 5294579806784997426) * 18446744073709551616 + 12125996870408439880) * 18446744073709551616 + 3530901380745664672) * 18446744073709551616 + 5188472535846504266) * 18446744073709551616 + 12125460858457942086) * 18446744073709551616 + 5287303044852423264) * 18446744073709551616 + 4972537237790016634) * 18446744073709551616 + 2325090786035695684) * 18446744073709551616 + 200484958937285032) * 18446744073709551616 + 4900374083478242331) * 18446744073709551616 + 2324730833407762498) * 18446744073709551616 + 8800106662305358272) * 18446744073709551616 + 4776815357449486921) * 18446744073709551616 + 16736019843038425154) * 18446744073709551616 + 3544405584302446896) * 18446744073709551616 + 4756549157918360065) * 18446744073709551616 + 16735940472042833985) * 18446744073709551616 + 1891583838962843848) * 18446744073709551616 + 4567142870494494234) * 18446744073709551616 + 4629138842402799676) * 18446744073709551616 + 5323319741874110688) * 18446744073709551616 + 4179586989625981026) * 18446744073709551616 + 7509578381852829751) * 18446744073709551616 + 5287286446010859656) * 18446744073709551616 + 3990866802581190218) * 18446744073709551616 + 7509270278062039094) * 18446744073709551616 + 3530881594903912896) * 18446744073709551616 + 3832844985933247769) * 18446744073709551616 + 10391319914922229812) * 18446744073709551616 + 5361592846135865776) * 18446744073709551616 + 3760840164549604377) * 18446744073709551616 + 12696801356604321844) * 18446744073709551616 + 3569158990911975680) * 18446744073709551616 + 3682123923389952914) * 18446744073709551616 + 9236990313805506608) * 18446744073709551616 + 12312893582803427944) * 18446744073709551616 + 3414397222499921664) * 18446744073709551616 + 15001209503067832366) * 18446744073709551616 + 7043680399979839736) * 18446744073709551616 + 3314887017834753633) * 18446744073709551616 + 14424292659563757612) * 18446744073709551616 + 7043678510999423328) * 18446744073709551616 + 3177826289403308897) * 18446744073709551616 + 13847349359042764842) * 18446744073709551616 + 7043676207151972584) * 18446744073709551616 + 3067655211414726985) * 18446744073709551616 + 7505610931348072488) * 18446744073709551616 + 5287270159493902824) * 18446744073709551616 + 2896245741586491441) * 18446744073709551616 + 11446878780137511) * 18446744073709551616 + 7090960914083957416) * 18446744073709551616 + 2831189833708742473) * 18446744073709551616 + 9810890990573170727) * 18446744073709551616 + 1929835434698283168) * 18446744073709551616 + 2810395871431108218) * 18446744073709551616 + 2316646536232669222) * 18446744073709551616 + 1851021338083727520) * 18446744073709551616 + 2738338271882388833) * 18446744073709551616 + 13845554440583112741) * 18446744073709551616 + 5287266857334944048) * 18446744073709551616 + 2666606127349769618) * 18446744073709551616 + 9233612613886806052) * 18446744073709551616 + 5289517659910845000) * 18446744073709551616 + 2608156085743789105) * 18446744073709551616 + 4045412241959421988) * 18446744073709551616 + 96866976959580520) * 18446744073709551616 + 2542669168492684057) * 18446744073709551616 + 4045104000731226147) * 18446744073709551616 + 7090955416525490792) * 18446744073709551616 + 2470611570580267569) * 18446744073709551616 + 9809456986808451106) * 18446744073709551616 + 1839757936942015080) * 18446744073709551616 + 2405414925207347529) * 18446744073709551616 + 6926872196974456865) * 18446744073709551616 + 1814987562928738944) * 18446744073709551616 + 2045294059701935178) * 18446744073709551616 + 6348978059378550812) * 18446744073709551616 + 7090948034013067960) * 18446744073709551616 + 1907872689841773154) * 18446744073709551616 + 7501416294237990938) * 18446744073709551616 + 85596983713726576) * 18446744073709551616 + 1914733638098360673) * 18446744073709551616 + 13842097507099842585) * 18446744073709551616 + 87847684686807256) * 18446744073709551616 + 1801607084097673569) * 18446744073709551616 + 14418381684694167576) * 18446744073709551616 + 8800059381423497672) * 18446744073709551616 + 1684838941464205105) * 18446744073709551616 + 6635003293358102) * 18446744073709551616 + 7043654325768702360) * 18446744073709551616 + 1605929187063895577) * 18446744073709551616 + 16723556362606462997) * 18446744073709551616 + 7043653120359240320) * 18446744073709551616 + 1468833273039295585) * 18446744073709551616 + 13840742221498875924) * 18446744073709551616 + 1799210775270881976) * 18446744073709551616 + 1403469501495776049) * 18446744073709551616 + 5349090037760018) * 18446744073709551616 + 7086434224711027288) * 18446744073709551616 + 1317751570290971209) * 18446744073709551616 + 6922703776329613329) * 18446744073709551616 + 5361554365508307296) * 18446744073709551616 + 1232209561774461025) * 18446744073709551616 + 13839643465719832592) * 18446744073709551616 + 7106697125035985512) * 18446744073709551616 + 1101517202255253297) * 18446744073709551616 + 16721638401890156559) * 18446744073709551616 + 3530838607110537600) * 18446744073709551616 + 1128961009392815714) * 18446744073709551616 + 7498037907119843342) * 18446744073709551616 + 5361551067241662952) * 18446744073709551616 + 1029503584772820529) * 18446744073709551616 + 12686106646881658894) * 18446744073709551616 + 1774433648897862368) * 18446744073709551616 + 971123911502073185) * 18446744073709551616 + 14415285459767365645) * 18446744073709551616 + 3573620709505440184) * 18446744073709551616 + 943979167221288217) * 18446744073709551616 + 10379979826212151309) * 18446744073709551616 + 42798492125323880) * 18446744073709551616 + 892205360216542281) * 18446744073709551616 + 16720820193390071820) * 18446744073709551616 + 3544346108128694912) * 18446744073709551616 + 820147761877355337) * 18446744073709551616 + 10955931229723648011) * 18446744073709551616 + 3623158209730785688) * 18446744073709551616 + 806575389927803697) * 18446744073709551616 + 3098458311448587) * 18446744073709551616 + 42796713740231112) * 18446744073709551616 + 748090163550751305) * 18446744073709551616 + 10955649720372062217) * 18446744073709551616 + 7045891932459453032) * 18446744073709551616 + 669233185294387505) * 18446744073709551616 + 10955341685297577993) * 18446744073709551616 + 5361544467621360232) * 18446744073709551616 + 590402594929117233) * 18446744073709551616 + 2279871855802376) * 18446744073709551616 + 1790189753871112352) * 18446744073709551616 + 624557821062547298) * 18446744073709551616 + 7496067582165428231) * 18446744073709551616 + 5361543370391374216) * 18446744073709551616 + 525056415572166449) * 18446744073709551616 + 1998568659511303) * 18446744073709551616 + 18022828993837600) * 18446744073709551616 + 459868566703834697) * 18446744073709551616 + 16142644580803778566) * 18446744073709551616 + 3533080715195718040) * 18446744073709551616 + 432829375141905921) * 18446744073709551616 + 10954444861712955398) * 18446744073709551616 + 60805193247621184) * 18446744073709551616 + 460044484269311306) * 18446744073709551616 + 7495477831580950533) * 18446744073709551616 + 3571360213322017504) * 18446744073709551616 + 322605526513353825) * 18446744073709551616 + 14412752184826046468) * 18446744073709551616 + 5361540071856294296) * 18446744073709551616 + 308883620581344305) * 18446744073709551616 + 10953934310330150916) * 18446744073709551616 + 3530826615829567888) * 18446744073709551616 + 295328840823079938) * 18446744073709551616 + 14412646940942645252) * 18446744073709551616 + 121601594830881168) * 18446744073709551616 + 288573440979371008) * 18446744073709551616 + 5189272945589118979) * 18446744073709551616 + 7045885335389293160) * 18446744073709551616 + 236887595297014577) * 18446744073709551616 + 13259496256867219459) * 18446744073709551616 + 3533077416660638096) * 18446744073709551616 + 223262446390870785) * 18446744073709551616 + 12683142054098878466) * 18446744073709551616 + 5334516272921200992) * 18446744073709551616 + 158268111177908785) * 18446744073709551616 + 9800449855736315906) * 18446744073709551616 + 1826211956235835608) * 18446744073709551616 + 151055314473452034) * 18446744073709551616 + 577025179759187970) * 18446744073709551616 + 10556439048451350976) * 18446744073709551616 + 92983504874766665) * 18446744073709551616 + 10953116479788769281) * 18446744073709551616 + 3627650815314965000) * 18446744073709551616 + 86016998790136113) * 18446744073709551616 + 4035560617188939777) * 18446744073709551616 + 1844225255770495288) * 18446744073709551616 + 79050492699214104) * 18446744073709551616 + 11529499098042439681) * 18446744073709551616 + 96828496734650584) * 18446744073709551616 + 72224724108181760) * 18446744073709551616 + 5188428520602466304) i
def s46Tags := dagTraceTags s46Mask 64 (dagTagBases s46StockWords ((((((2091815444316100 * 18446744073709551616 + 20117061488947958) * 18446744073709551616 + 22165913627080465) * 18446744073709551616 + 1851096236045539951) * 18446744073709551616 + 2195456883578626302) * 18446744073709551616 + 16346256310001354060) * 18446744073709551616 + 17090087310632009139) ((((((596707702940131302 * 18446744073709551616 + 2328202766720250468) * 18446744073709551616 + 1188879692361332561) * 18446744073709551616 + 6463931524376927231) * 18446744073709551616 + 11418875753001905919) * 18446744073709551616 + 16707107255914263884) * 18446744073709551616 + 17270301801926737343) 64) 11 s46Data
def s46States := dagTrace s46Mask s46StockWords 11 s46Data
def s46MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s46Moves := dagMoves s46MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Autos : DagMovesOK s46Mask s46Goal 128 s46Moves := dagMovesOfCheck (by decide +kernel)
def s46Check := dagCheckNode s46Mask s46Goal s46Chart (dagKnownCloses s46Goal s46Cuts) 1331 s46States s46Moves s46Links s46Sample s46Tags
def s46RootAt (token : Nat) : Bool :=
  let s := rootState s46StockWords 11 token
  !dagAllowedRoot s46Witnesses s.2.1 || dagLocal s46Mask s46Goal s46Chart (dagKnownCloses s46Goal s46Cuts) s ||
  dagRef 1331 s46States s46Moves s46Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46RootBlock0 : treeBlock 0 64 s46RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46RootBlock64 : treeBlock 64 64 s46RootAt = true := by decide +kernel
theorem s46Roots : dagCheckRoots s46Mask s46Goal s46Chart (dagKnownCloses s46Goal s46Cuts) s46Witnesses (dagRef 1331 s46States s46Moves s46Links 0) s46StockWords 11 = true := (@treeBlock_merge 0 64 64 s46RootAt s46RootBlock0 s46RootBlock64)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block0 : treeBlock 0 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block16 : treeBlock 16 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block32 : treeBlock 32 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block48 : treeBlock 48 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block64 : treeBlock 64 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block80 : treeBlock 80 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block96 : treeBlock 96 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block112 : treeBlock 112 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block128 : treeBlock 128 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block144 : treeBlock 144 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block160 : treeBlock 160 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block176 : treeBlock 176 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block192 : treeBlock 192 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block208 : treeBlock 208 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block224 : treeBlock 224 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block240 : treeBlock 240 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block256 : treeBlock 256 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block272 : treeBlock 272 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block288 : treeBlock 288 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block304 : treeBlock 304 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block320 : treeBlock 320 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block336 : treeBlock 336 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block352 : treeBlock 352 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block368 : treeBlock 368 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block384 : treeBlock 384 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block400 : treeBlock 400 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block416 : treeBlock 416 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block432 : treeBlock 432 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block448 : treeBlock 448 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block464 : treeBlock 464 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block480 : treeBlock 480 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block496 : treeBlock 496 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block512 : treeBlock 512 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block528 : treeBlock 528 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block544 : treeBlock 544 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block560 : treeBlock 560 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block576 : treeBlock 576 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block592 : treeBlock 592 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block608 : treeBlock 608 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block624 : treeBlock 624 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block640 : treeBlock 640 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block656 : treeBlock 656 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block672 : treeBlock 672 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block688 : treeBlock 688 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block704 : treeBlock 704 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block720 : treeBlock 720 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block736 : treeBlock 736 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block752 : treeBlock 752 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block768 : treeBlock 768 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block784 : treeBlock 784 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block800 : treeBlock 800 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block816 : treeBlock 816 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block832 : treeBlock 832 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block848 : treeBlock 848 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block864 : treeBlock 864 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block880 : treeBlock 880 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block896 : treeBlock 896 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block912 : treeBlock 912 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block928 : treeBlock 928 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block944 : treeBlock 944 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block960 : treeBlock 960 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block976 : treeBlock 976 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block992 : treeBlock 992 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block1008 : treeBlock 1008 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block1024 : treeBlock 1024 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block1040 : treeBlock 1040 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block1056 : treeBlock 1056 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block1072 : treeBlock 1072 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block1088 : treeBlock 1088 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block1104 : treeBlock 1104 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block1120 : treeBlock 1120 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block1136 : treeBlock 1136 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block1152 : treeBlock 1152 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block1168 : treeBlock 1168 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block1184 : treeBlock 1184 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block1200 : treeBlock 1200 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block1216 : treeBlock 1216 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block1232 : treeBlock 1232 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block1248 : treeBlock 1248 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block1264 : treeBlock 1264 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block1280 : treeBlock 1280 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block1296 : treeBlock 1296 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block1312 : treeBlock 1312 16 s46Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Block1328 : treeBlock 1328 3 s46Check = true := by decide +kernel
theorem s46Blocks : treeBlock 0 1331 s46Check = true := (@treeBlock_merge 0 672 659 s46Check (@treeBlock_merge 0 336 336 s46Check (@treeBlock_merge 0 160 176 s46Check (@treeBlock_merge 0 80 80 s46Check (@treeBlock_merge 0 32 48 s46Check (@treeBlock_merge 0 16 16 s46Check s46Block0 s46Block16) (@treeBlock_merge 32 16 32 s46Check s46Block32 (@treeBlock_merge 48 16 16 s46Check s46Block48 s46Block64))) (@treeBlock_merge 80 32 48 s46Check (@treeBlock_merge 80 16 16 s46Check s46Block80 s46Block96) (@treeBlock_merge 112 16 32 s46Check s46Block112 (@treeBlock_merge 128 16 16 s46Check s46Block128 s46Block144)))) (@treeBlock_merge 160 80 96 s46Check (@treeBlock_merge 160 32 48 s46Check (@treeBlock_merge 160 16 16 s46Check s46Block160 s46Block176) (@treeBlock_merge 192 16 32 s46Check s46Block192 (@treeBlock_merge 208 16 16 s46Check s46Block208 s46Block224))) (@treeBlock_merge 240 48 48 s46Check (@treeBlock_merge 240 16 32 s46Check s46Block240 (@treeBlock_merge 256 16 16 s46Check s46Block256 s46Block272)) (@treeBlock_merge 288 16 32 s46Check s46Block288 (@treeBlock_merge 304 16 16 s46Check s46Block304 s46Block320))))) (@treeBlock_merge 336 160 176 s46Check (@treeBlock_merge 336 80 80 s46Check (@treeBlock_merge 336 32 48 s46Check (@treeBlock_merge 336 16 16 s46Check s46Block336 s46Block352) (@treeBlock_merge 368 16 32 s46Check s46Block368 (@treeBlock_merge 384 16 16 s46Check s46Block384 s46Block400))) (@treeBlock_merge 416 32 48 s46Check (@treeBlock_merge 416 16 16 s46Check s46Block416 s46Block432) (@treeBlock_merge 448 16 32 s46Check s46Block448 (@treeBlock_merge 464 16 16 s46Check s46Block464 s46Block480)))) (@treeBlock_merge 496 80 96 s46Check (@treeBlock_merge 496 32 48 s46Check (@treeBlock_merge 496 16 16 s46Check s46Block496 s46Block512) (@treeBlock_merge 528 16 32 s46Check s46Block528 (@treeBlock_merge 544 16 16 s46Check s46Block544 s46Block560))) (@treeBlock_merge 576 48 48 s46Check (@treeBlock_merge 576 16 32 s46Check s46Block576 (@treeBlock_merge 592 16 16 s46Check s46Block592 s46Block608)) (@treeBlock_merge 624 16 32 s46Check s46Block624 (@treeBlock_merge 640 16 16 s46Check s46Block640 s46Block656)))))) (@treeBlock_merge 672 336 323 s46Check (@treeBlock_merge 672 160 176 s46Check (@treeBlock_merge 672 80 80 s46Check (@treeBlock_merge 672 32 48 s46Check (@treeBlock_merge 672 16 16 s46Check s46Block672 s46Block688) (@treeBlock_merge 704 16 32 s46Check s46Block704 (@treeBlock_merge 720 16 16 s46Check s46Block720 s46Block736))) (@treeBlock_merge 752 32 48 s46Check (@treeBlock_merge 752 16 16 s46Check s46Block752 s46Block768) (@treeBlock_merge 784 16 32 s46Check s46Block784 (@treeBlock_merge 800 16 16 s46Check s46Block800 s46Block816)))) (@treeBlock_merge 832 80 96 s46Check (@treeBlock_merge 832 32 48 s46Check (@treeBlock_merge 832 16 16 s46Check s46Block832 s46Block848) (@treeBlock_merge 864 16 32 s46Check s46Block864 (@treeBlock_merge 880 16 16 s46Check s46Block880 s46Block896))) (@treeBlock_merge 912 48 48 s46Check (@treeBlock_merge 912 16 32 s46Check s46Block912 (@treeBlock_merge 928 16 16 s46Check s46Block928 s46Block944)) (@treeBlock_merge 960 16 32 s46Check s46Block960 (@treeBlock_merge 976 16 16 s46Check s46Block976 s46Block992))))) (@treeBlock_merge 1008 160 163 s46Check (@treeBlock_merge 1008 80 80 s46Check (@treeBlock_merge 1008 32 48 s46Check (@treeBlock_merge 1008 16 16 s46Check s46Block1008 s46Block1024) (@treeBlock_merge 1040 16 32 s46Check s46Block1040 (@treeBlock_merge 1056 16 16 s46Check s46Block1056 s46Block1072))) (@treeBlock_merge 1088 32 48 s46Check (@treeBlock_merge 1088 16 16 s46Check s46Block1088 s46Block1104) (@treeBlock_merge 1120 16 32 s46Check s46Block1120 (@treeBlock_merge 1136 16 16 s46Check s46Block1136 s46Block1152)))) (@treeBlock_merge 1168 80 83 s46Check (@treeBlock_merge 1168 32 48 s46Check (@treeBlock_merge 1168 16 16 s46Check s46Block1168 s46Block1184) (@treeBlock_merge 1200 16 32 s46Check s46Block1200 (@treeBlock_merge 1216 16 16 s46Check s46Block1216 s46Block1232))) (@treeBlock_merge 1248 48 35 s46Check (@treeBlock_merge 1248 16 32 s46Check s46Block1248 (@treeBlock_merge 1264 16 16 s46Check s46Block1264 s46Block1280)) (@treeBlock_merge 1296 16 19 s46Check s46Block1296 (@treeBlock_merge 1312 16 3 s46Check s46Block1312 s46Block1328)))))))
theorem s46Known : Known s46Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s16Stock) s15Stock) s45Stock) s44Stock) s39Stock) s9Stock) s43Stock) s42Stock) s31Stock) s41Stock) s40Stock) s38Stock) s37Stock) s36Stock) s35Stock) s34Stock) s33Stock) s32Stock) s30Stock) s29Stock) s28Stock) s27Stock) s26Stock) s25Stock) s24Stock) s23Stock) s22Stock) s21Stock) s0Stock) s20Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Stock : Lower s46Mask s46StockWords s46Goal 12 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((519980450718898047 * 18446744073709551616 + 538030033604671359) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  intro t h
  let raw : List (BitVec 128) := [(12297829382473034410 * 18446744073709551616 + 12297829382473034410), (14757395258967641292 * 18446744073709551616 + 14757395258967641292), (17361641481138401520 * 18446744073709551616 + 17361641481138401520), (18374966859414961920 * 18446744073709551616 + 18374966859414961920), (18446462603027742720 * 18446744073709551616 + 18446462603027742720), (18446744069414584320 * 18446744073709551616 + 18446744069414584320), (18446744073709551615 * 18446744073709551616 + 0)]
  let goal : BitVec 128 := (519980450718898047 * 18446744073709551616 + 538030033604671359)
  have root : Lower (fullMask 128) (raw.map BitVec.toNat) goal.toNat 12 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s46Stock
  exact hcsLower (n := 7) raw goal 12 _ (by decide +kernel) (by decide +kernel) root t h

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.and, [0, 1]⟩, ⟨.or, [7, 2]⟩, ⟨.or, [7, 6]⟩, ⟨.and, [0, 9]⟩, ⟨.or, [10, 4]⟩, ⟨.and, [1, 9]⟩, ⟨.or, [2, 5]⟩, ⟨.and, [12, 13]⟩, ⟨.or, [14, 3]⟩, ⟨.and, [8, 15]⟩, ⟨.and, [16, 11]⟩, ⟨.not, [17]⟩], 18⟩
end PEqualNP.Outside.V_meta_95637__k12_aux

open PEqualNP.Outside.V_meta_95637__k12_aux in
theorem PEqualNP.Outside.V_meta_95637__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((519980450718898047 * 18446744073709551616 + 538030033604671359) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((519980450718898047 * 18446744073709551616 + 538030033604671359) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  exact ⟨⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩, lower⟩
