import PEqualNP.Defs

namespace PEqualNP.Outside.V_meta_96642__k12_aux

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
def moveStage1 : (List (Nat × Nat) × List (Nat × Nat)) := ([((12297829381041378645 * 18446744073709551616 + 12297829381041378645), 0), ((2863311530 * 18446744073709551616 + 2863311530), 31)], [((6148914689804861440 * 18446744073709551616 + 6148914689804861440), 31)])
def moveStage2 : (List (Nat × Nat) × List (Nat × Nat)) := ([((18446462598732906495 * 18446744073709551616 + 18446462598732906495), 0), ((4294901760 * 18446744073709551616 + 4294901760), 16)], [((281470681743360 * 18446744073709551616 + 281470681743360), 16)])
def moveStage3 : (List (Nat × Nat) × List (Nat × Nat)) := ([((11936128518282651045 * 18446744073709551616 + 11936128518282651045), 0), ((723401728380766730 * 18446744073709551616 + 723401728380766730), 3)], [((5787213827046133840 * 18446744073709551616 + 5787213827046133840), 3)])
def moveStage4 : (List (Nat × Nat) × List (Nat × Nat)) := ([((18446462603027742720 * 18446744073709551616 + 281470681808895), 0), (0xffff0000ffff0000, 48)], [((281470681808895 * 18446744073709551616 + 0), 48)])
def moveStage5 : (List (Nat × Nat) × List (Nat × Nat)) := ([((17361393124654452495 * 18446744073709551616 + 17361393124654452495), 0), ((264913582878960 * 18446744073709551616 + 264913582878960), 12)], [((1085086035472220160 * 18446744073709551616 + 1085086035472220160), 12)])
def moveStage6 : (List (Nat × Nat) × List (Nat × Nat)) := ([((17361641481138401520 * 18446744073709551616 + 1085102592571150095), 0), (0xf0f0f0f0f0f0f0f0, 60)], [((1085102592571150095 * 18446744073709551616 + 0), 60)])
def moveStage7 : (List (Nat × Nat) × List (Nat × Nat)) := ([((18374966859414961920 * 18446744073709551616 + 71777214294589695), 0), (0xff00ff00ff00ff00, 56)], [((71777214294589695 * 18446744073709551616 + 0), 56)])
def moveStage8 : (List (Nat × Nat) × List (Nat × Nat)) := ([((18374687579166474495 * 18446744073709551616 + 18374687579166474495), 0), ((280375465148160 * 18446744073709551616 + 280375465148160), 8)], [((71776119077928960 * 18446744073709551616 + 71776119077928960), 8)])
def moveStage9 : (List (Nat × Nat) × List (Nat × Nat)) := ([((17298308644996116495 * 18446744073709551616 + 17298308644996116495), 0), ((67555025218437360 * 18446744073709551616 + 67555025218437360), 4)], [((1080880403494997760 * 18446744073709551616 + 1080880403494997760), 4)])
def moveStage10 : (List (Nat × Nat) × List (Nat × Nat)) := ([((71777214294589695 * 18446744073709551616 + 71777214294589695), 8)], [((18374966859414961920 * 18446744073709551616 + 18374966859414961920), 8)])
def moveStage11 : (List (Nat × Nat) × List (Nat × Nat)) := ([((281470681808895 * 18446744073709551616 + 281470681808895), 16)], [((18446462603027742720 * 18446744073709551616 + 18446462603027742720), 16)])
def moveStages : Array (List (Nat × Nat) × List (Nat × Nat)) := #[moveStage0, moveStage1, moveStage2, moveStage3, moveStage4, moveStage5, moveStage6, moveStage7, moveStage8, moveStage9, moveStage10, moveStage11]
def sBase : List Nat := [(12297829382473034410 * 18446744073709551616 + 12297829382473034410), (14757395258967641292 * 18446744073709551616 + 14757395258967641292), (17361641481138401520 * 18446744073709551616 + 17361641481138401520), (18374966859414961920 * 18446744073709551616 + 18374966859414961920), (18446462603027742720 * 18446744073709551616 + 18446462603027742720), (18446744069414584320 * 18446744073709551616 + 18446744069414584320), (18446744073709551615 * 18446744073709551616 + 0)]
def sGoal : Nat := (72340387653813559 * 18446744073709551616 + 76848402510841143)
def s0Mask : Nat := 0xf0000000f0000
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [0, 1, 5]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0StockWords, 5, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s0Sample : (Nat × Nat) := ((653982306585 * 18446744073709551616 + 324928919780222000), 6)
def s0Witnesses := unpackWitnesses s0StockWords [9235, 270867, 533041]
def s0Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x40e1 0xb881b142020007 5 2 11 1 2 3
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x22e i
def s0Tags := dagTraceTags s0Mask 6 (dagTagBases s0StockWords 0x3330 0x1bb76 6) 4 s0Data
def s0States := dagTrace s0Mask s0StockWords 4 s0Data
def s0Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [1, 0, 2, 3, 4, 5, 6] 0 i.val)
def s0Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [1, 0, 2, 3, 4, 5, 6] 0 i.val)
def s0Move1Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [5, 0, 2, 3, 4, 1, 6] 0 i.val)
def s0Move1Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [1, 5, 2, 3, 4, 0, 6] 0 i.val)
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
def s1Mask : Nat := (4222124651642880 * 18446744073709551616 + 4222124651642880)
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [0, 1, 5, 6]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 6, s1Goal)
def s1Witnesses := unpackWitnesses s1StockWords [9235, 270867, 533041, 795217]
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
def s2Mask : Nat := 0xf000f000f000f
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [0, 1, 4, 5]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 6, s2Goal)
def s2Witnesses := unpackWitnesses s2StockWords [1027, 262659, 541233, 795185]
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
def s3Mask : Nat := 0xf000f00000000
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [0, 1, 4]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 5, s3Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [2]) s0Stock (by decide +kernel)
def s4Mask : Nat := (4222189075169280 * 18446744073709551616 + 4222189075169280)
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [0, 1, 4, 6]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4StockWords, 6, s4Goal)
def s4Witnesses := unpackWitnesses s4StockWords [17443, 279075, 541233, 803938]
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
def s5Mask : Nat := (23925373025976320 * 18446744073709551616 + 23925373025976320)
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [1, 2, 5, 6]
def s5Fact : (Nat × List Nat × Nat × Nat) := (s5Mask, s5StockWords, 5, s5Goal)
def s5Cuts : List (Nat × List Nat × Nat × Nat) := []
def s5Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s5Sample : (Nat × Nat) := (((2820 * 18446744073709551616 + 9674049416208061465) * 18446744073709551616 + 868776104360470640), 8)
def s5Witnesses := unpackWitnesses s5StockWords [10262, 271382, 533554, 796756]
def s5Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x9 0xf 2 1 4 1 1 2
def s5Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x1e i
def s5Tags := dagTraceTags s5Mask 8 (dagTagBases s5StockWords 0x30f34c0 0x174fb5ea 8) 4 s5Data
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
def s6Mask : Nat := (4222189076152335 * 18446744073709551616 + 0)
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [0, 1, 4, 5]
def s6Fact : (Nat × List Nat × Nat × Nat) := (s6Mask, s6StockWords, 5, s6Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6StockWords s6Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [0, 3, 2, 4]) s5Stock (by decide +kernel)
def s7Mask : Nat := (4222189076152335 * 18446744073709551616 + 4222189076152335)
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [0, 1, 4, 5, 6]
def s7Fact : (Nat × List Nat × Nat × Nat) := (s7Mask, s7StockWords, 9, s7Goal)
def s7Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact, s2Fact, s4Fact, s6Fact, s0Fact, s3Fact]
def s7Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s7Sample : (Nat × Nat) := (((((((((((((25788187712 * 18446744073709551616 + 6927249005778966664) * 18446744073709551616 + 5062364360792490249) * 18446744073709551616 + 9530286558259733040) * 18446744073709551616 + 1263343550974167174) * 18446744073709551616 + 4695165950299904328) * 18446744073709551616 + 14150311715113542033) * 18446744073709551616 + 5225954751845393698) * 18446744073709551616 + 9909294050811594278) * 18446744073709551616 + 1374024928237029504) * 18446744073709551616 + 7215357609378855324) * 18446744073709551616 + 747914306087309881) * 18446744073709551616 + 10702318543489262704), 45)
def s7Witnesses := unpackWitnesses s7StockWords [1027, 262659, 541233, 795185, 1057361]
def s7Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks ((((((((((((((((((((761949 * 18446744073709551616 + 209442949439017006) * 18446744073709551616 + 9328093511574284311) * 18446744073709551616 + 4664046755787142155) * 18446744073709551616 + 11555395414748346885) * 18446744073709551616 + 15001069744228949250) * 18446744073709551616 + 16723906908967218561) * 18446744073709551616 + 7645759052907558464) * 18446744073709551616 + 12548550746604964529) * 18446744073709551616 + 6091857594436420896) * 18446744073709551616 + 12160636167260179044) * 18446744073709551616 + 15213327786814325036) * 18446744073709551616 + 1819814967525884044) * 18446744073709551616 + 1468211966127947845) * 18446744073709551616 + 9668121340066676770) * 18446744073709551616 + 76570540646995024) * 18446744073709551616 + 9332043437362446872) * 18446744073709551616 + 1170669787206941963) * 18446744073709551616 + 16726158983688304173) * 18446744073709551616 + 10172509327607369566) * 18446744073709551616 + 6557811191744692225) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((225 * 18446744073709551616 + 3628989892048032960) * 18446744073709551616 + 603484053981383522) * 18446744073709551616 + 442267979708494629) * 18446744073709551616 + 14569502135971242758) * 18446744073709551616 + 1819560019569819740) * 18446744073709551616 + 127754576880403910) * 18446744073709551616 + 2655315932199573651) * 18446744073709551616 + 988887957190850876) * 18446744073709551616 + 6526566453508346565) * 18446744073709551616 + 8512031106387676750) * 18446744073709551616 + 37510115502392662) * 18446744073709551616 + 3518159329602098322) * 18446744073709551616 + 14215085339508527112) * 18446744073709551616 + 5981911840938066693) * 18446744073709551616 + 1163142788120195150) * 18446744073709551616 + 7081016787195790521) * 18446744073709551616 + 3226936905656454034) * 18446744073709551616 + 14161041581385489464) * 18446744073709551616 + 14452830234531529738) * 18446744073709551616 + 6206410407734877998) * 18446744073709551616 + 3581016003795043430) * 18446744073709551616 + 4703275355377547827) * 18446744073709551616 + 2032000533817553684) * 18446744073709551616 + 4179995969778614673) * 18446744073709551616 + 8072775530311985060) * 18446744073709551616 + 7068828563208827715) * 18446744073709551616 + 2246506430558705201) * 18446744073709551616 + 4905332130122440712) * 18446744073709551616 + 4653005210964419074) * 18446744073709551616 + 1374793073000726584) * 18446744073709551616 + 172210040839709632) * 18446744073709551616 + 593282746176125282) * 18446744073709551616 + 6432864491928683284) * 18446744073709551616 + 4036108655503278499) * 18446744073709551616 + 6919840150806345780) * 18446744073709551616 + 10575355988609805078) * 18446744073709551616 + 3580470568935633250) * 18446744073709551616 + 5982508940935164692) * 18446744073709551616 + 12322097826247934082) * 18446744073709551616 + 17241096328706600108) * 18446744073709551616 + 7145495309654846131) * 18446744073709551616 + 2173886022664071684) * 18446744073709551616 + 1337640179683979314) * 18446744073709551616 + 2883027721844555906) * 18446744073709551616 + 6864652154141486226) * 18446744073709551616 + 7062245932602171907) * 18446744073709551616 + 2746969143966833923) * 18446744073709551616 + 2431985696217604122) * 18446744073709551616 + 1856469897557009009) * 18446744073709551616 + 7358905101811132179) * 18446744073709551616 + 3580681752125980928) * 18446744073709551616 + 3967392480556158209) * 18446744073709551616 + 3512824249277525048) * 18446744073709551616 + 9841139886890443272) * 18446744073709551616 + 8302250889895418754) * 18446744073709551616 + 3555612882546946144) * 18446744073709551616 + 2811655398863602432) * 18446744073709551616 + 17302839668265451551) 13 5 12 7 1 6
def s7Data : (Nat → Nat × Nat) := fun i => decodeNode 6 18 (((((((((((((((((((((((((((6900506000411195 * 18446744073709551616 + 7209841287396123017) * 18446744073709551616 + 4076827095721588934) * 18446744073709551616 + 5418219631460673072) * 18446744073709551616 + 12792520938386150032) * 18446744073709551616 + 2638212327841208466) * 18446744073709551616 + 234325238464300493) * 18446744073709551616 + 93511580734587907) * 18446744073709551616 + 15637806600642103809) * 18446744073709551616 + 15178450790577752839) * 18446744073709551616 + 293227658380975106) * 18446744073709551616 + 559433323460830488) * 18446744073709551616 + 902410843363241796) * 18446744073709551616 + 1606383618359859286) * 18446744073709551616 + 2672192610126363920) * 18446744073709551616 + 5272607721436336385) * 18446744073709551616 + 306315212297077345) * 18446744073709551616 + 9094352983688082) * 18446744073709551616 + 13892769441483901315) * 18446744073709551616 + 3594097250498907145) * 18446744073709551616 + 9440073410932389898) * 18446744073709551616 + 5404990738532410167) * 18446744073709551616 + 633250741293437987) * 18446744073709551616 + 1443418807487987820) * 18446744073709551616 + 2311199846003937456) * 18446744073709551616 + 16147136418693579632) * 18446744073709551616 + 4655613823011832064) * 18446744073709551616 + 17311876618884745152) i
def s7Tags := dagTraceTags s7Mask 45 (dagTagBases s7StockWords (((17168375 * 18446744073709551616 + 8930868755609535401) * 18446744073709551616 + 4339489029745315294) * 18446744073709551616 + 9335709795115786752) (((822474162 * 18446744073709551616 + 3293523251627347883) * 18446744073709551616 + 18174484547250282238) * 18446744073709551616 + 10943745572932145128) 45) 8 s7Data
def s7States := dagTrace s7Mask s7StockWords 8 s7Data
def s7Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [1, 0, 2, 3, 5, 4, 6] 0 i.val)
def s7Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [1, 0, 2, 3, 5, 4, 6] 0 i.val)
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
def s8Mask : Nat := (1085102592571150095 * 18446744073709551616 + 1085102592571150095)
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [0, 1, 3, 4, 5, 6]
def s8Fact : (Nat × List Nat × Nat × Nat) := (s8Mask, s8StockWords, 10, s8Goal)
def s8Witnesses := unpackWitnesses s8StockWords [1027, 262659, 524809, 803377, 1057329, 1319505]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8StockWords s8Goal 10 := by
  apply essentialLift (witnesses := s8Witnesses) (cut := s7Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s7StockWords) (by decide +kernel)
  · exact s7Stock
  · decide +kernel
def s9Mask : Nat := (71777214294589695 * 18446744073709551616 + 71777214294589695)
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [0, 1, 2, 4, 5, 6]
def s9Fact : (Nat × List Nat × Nat × Nat) := (s9Mask, s9StockWords, 10, s9Goal)
def s9Witnesses := unpackWitnesses s9StockWords [1027, 262659, 525318, 803377, 1057329, 1319505]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 10 := by
  apply essentialLift (witnesses := s9Witnesses) (cut := s7Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s7StockWords) (by decide +kernel)
  · exact s7Stock
  · decide +kernel
def s10Mask : Nat := (23925738092625920 * 18446744073709551616 + 23925738092625920)
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [1, 2, 4, 6]
def s10Fact : (Nat × List Nat × Nat × Nat) := (s10Mask, s10StockWords, 7, s10Goal)
def s10Cuts : List (Nat × List Nat × Nat × Nat) := []
def s10Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s10Sample : (Nat × Nat) := ((((4 * 18446744073709551616 + 13988620834670000653) * 18446744073709551616 + 342910882824859706) * 18446744073709551616 + 2021067305857868852), 11)
def s10Witnesses := unpackWitnesses s10StockWords [18470, 279590, 541746, 803938]
def s10Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks ((154006826534408 * 18446744073709551616 + 13913908484258401937) * 18446744073709551616 + 12768309952703995905) ((((((((((3720711 * 18446744073709551616 + 3549356764795503244) * 18446744073709551616 + 5784878241324043336) * 18446744073709551616 + 7785885383537536084) * 18446744073709551616 + 14124005657820804754) * 18446744073709551616 + 15470525670570045754) * 18446744073709551616 + 7359245471875640505) * 18446744073709551616 + 10630801831132272837) * 18446744073709551616 + 4798764898964604137) * 18446744073709551616 + 35210818417143904) * 18446744073709551616 + 2163982097004363791) 11 5 12 4 3 6
def s10Data : (Nat → Nat × Nat) := fun i => decodeNode 4 15 (((6612521014 * 18446744073709551616 + 2616679947078484273) * 18446744073709551616 + 17393854785249740819) * 18446744073709551616 + 1161401093977047280) i
def s10Tags := dagTraceTags s10Mask 11 (dagTagBases s10StockWords 0x5826c71f00 0x358aee75757 11) 6 s10Data
def s10States := dagTrace s10Mask s10StockWords 6 s10Data
def s10Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 3, 6, 5, 4] 0 i.val)
def s10Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 2, 3, 6, 5, 4] 0 i.val)
def s10Move1Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 4, 3, 2, 5, 6] 0 i.val)
def s10Move1Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 4, 3, 2, 5, 6] 0 i.val)
def s10Move2Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 6, 3, 2, 5, 4] 0 i.val)
def s10Move2Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 4, 3, 6, 5, 2] 0 i.val)
def s10Move3Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 4, 3, 6, 5, 2] 0 i.val)
def s10Move3Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 6, 3, 2, 5, 4] 0 i.val)
def s10MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [4]), s10Move0Map, s10Move0Inverse), ((moveSchedule moveStages [5]), s10Move1Map, s10Move1Inverse), ((moveSchedule moveStages [5, 6]), s10Move2Map, s10Move2Inverse), ((moveSchedule moveStages [6, 5]), s10Move3Map, s10Move3Inverse)]
def s10Moves := dagMoves s10MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Autos : DagMovesOK s10Mask s10Goal 128 s10Moves := dagMovesOfCheck (by decide +kernel)
def s10Check := dagCheckNode s10Mask s10Goal s10Chart (dagKnownCloses s10Goal s10Cuts) 15 s10States s10Moves s10Links s10Sample s10Tags
def s10RootAt (token : Nat) : Bool :=
  let s := rootState s10StockWords 6 token
  !dagAllowedRoot s10Witnesses s.2.1 || dagLocal s10Mask s10Goal s10Chart (dagKnownCloses s10Goal s10Cuts) s ||
  dagRef 15 s10States s10Moves s10Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10RootBlock0 : treeBlock 0 16 s10RootAt = true := by decide +kernel
theorem s10Roots : dagCheckRoots s10Mask s10Goal s10Chart (dagKnownCloses s10Goal s10Cuts) s10Witnesses (dagRef 15 s10States s10Moves s10Links 0) s10StockWords 6 = true := s10RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Block0 : treeBlock 0 15 s10Check = true := by decide +kernel
theorem s10Blocks : treeBlock 0 15 s10Check = true := s10Block0
theorem s10Known : Known s10Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 7 := by
  apply lowerDag _ _ _ _ s10Autos _ _ _ s10Known _ s10Roots s10Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s10StockWords; decide +kernel
  · decide +kernel
  · simp only [s10Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    exact False.elim h
def s11Mask : Nat := 0xff00ff00000000
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [0, 1, 2, 4]
def s11Fact : (Nat × List Nat × Nat × Nat) := (s11Mask, s11StockWords, 6, s11Goal)
def s11Witnesses := unpackWitnesses s11StockWords [17443, 279075, 541734, 803377]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 6 := by
  apply essentialLift (witnesses := s11Witnesses) (cut := s3Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s3StockWords) (by decide +kernel)
  · exact s3Stock
  · decide +kernel
def s12Mask : Nat := (71777214277877760 * 18446744073709551616 + 71777214277877760)
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [0, 1, 2, 4, 6]
def s12Fact : (Nat × List Nat × Nat × Nat) := (s12Mask, s12StockWords, 9, s12Goal)
def s12Cuts : List (Nat × List Nat × Nat × Nat) := [s10Fact, s4Fact, s11Fact, s3Fact]
def s12Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s12Sample : (Nat × Nat) := ((((((((((4706296353 * 18446744073709551616 + 1263405664824232168) * 18446744073709551616 + 3752352836491513992) * 18446744073709551616 + 7652805558846030248) * 18446744073709551616 + 10692724308025558531) * 18446744073709551616 + 9926017365929708615) * 18446744073709551616 + 261649555398957380) * 18446744073709551616 + 16308582724743010588) * 18446744073709551616 + 920708194398396730) * 18446744073709551616 + 10972147837304104048), 34)
def s12Witnesses := unpackWitnesses s12StockWords [17443, 279075, 541734, 803377, 1066082]
def s12Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks ((((((((((((((10595053006438306569 * 18446744073709551616 + 3500151439626940563) * 18446744073709551616 + 662190812902332704) * 18446744073709551616 + 10522977815918318089) * 18446744073709551616 + 2346948391307124882) * 18446744073709551616 + 657686113494894835) * 18446744073709551616 + 10306735735305177864) * 18446744073709551616 + 12721006981895700865) * 18446744073709551616 + 4039868674008024962) * 18446744073709551616 + 8040878544364072214) * 18446744073709551616 + 13937522370320700265) * 18446744073709551616 + 472993437787424370) * 18446744073709551616 + 7423728126588380677) * 18446744073709551616 + 13497750596519951656) * 18446744073709551616 + 17448659854632796161) (((((((((((((((((((((((((((((((((((((((((((((352182702054814504 * 18446744073709551616 + 5476662509556139012) * 18446744073709551616 + 12693476917975724230) * 18446744073709551616 + 7206997678334528630) * 18446744073709551616 + 4630036609261159476) * 18446744073709551616 + 307133442066514752) * 18446744073709551616 + 4828145207084487364) * 18446744073709551616 + 6206035270532535491) * 18446744073709551616 + 289409227666195497) * 18446744073709551616 + 3188937814887972913) * 18446744073709551616 + 15272573017908301865) * 18446744073709551616 + 4107427678544200707) * 18446744073709551616 + 13128197852505712697) * 18446744073709551616 + 3588115701225931657) * 18446744073709551616 + 3219779386781872275) * 18446744073709551616 + 5974354945545238065) * 18446744073709551616 + 1180518629099635363) * 18446744073709551616 + 6926031558220199981) * 18446744073709551616 + 10577220732060873094) * 18446744073709551616 + 2382230528363803650) * 18446744073709551616 + 12911854431308553272) * 18446744073709551616 + 3500072904575365906) * 18446744073709551616 + 10604034499369178158) * 18446744073709551616 + 10579757258326061670) * 18446744073709551616 + 2816827916394998004) * 18446744073709551616 + 5317698561214958648) * 18446744073709551616 + 12219429867667350354) * 18446744073709551616 + 11975679862473367589) * 18446744073709551616 + 3630538076179221103) * 18446744073709551616 + 4911108883548480867) * 18446744073709551616 + 7081405830042104642) * 18446744073709551616 + 11687995602916029090) * 18446744073709551616 + 2533592766185935903) * 18446744073709551616 + 81592628092830153) * 18446744073709551616 + 3898871675200739683) * 18446744073709551616 + 7008468087989177400) * 18446744073709551616 + 1698641313065755489) * 18446744073709551616 + 6211049250073100819) * 18446744073709551616 + 243511254260558044) * 18446744073709551616 + 4075356826511413138) * 18446744073709551616 + 13899844636404916279) * 18446744073709551616 + 865448349024256504) * 18446744073709551616 + 7798131822111042824) * 18446744073709551616 + 10574581852228683827) * 18446744073709551616 + 3964630779591852849) * 18446744073709551616 + 17303697288153006111) 12 4 12 7 1 5
def s12Data : (Nat → Nat × Nat) := fun i => decodeNode 7 19 (((((((((((((((((((((((107545808 * 18446744073709551616 + 1729526293610496523) * 18446744073709551616 + 4666091641076155474) * 18446744073709551616 + 6379779954167128104) * 18446744073709551616 + 4694307550550134431) * 18446744073709551616 + 3549927584761008002) * 18446744073709551616 + 123339043001175152) * 18446744073709551616 + 13012603577791691816) * 18446744073709551616 + 469783216016790019) * 18446744073709551616 + 7093415998288048913) * 18446744073709551616 + 1322402748123168873) * 18446744073709551616 + 3174129822425428752) * 18446744073709551616 + 487374688156487042) * 18446744073709551616 + 12801573380828766540) * 18446744073709551616 + 11540907274211991584) * 18446744073709551616 + 1661267828059746825) * 18446744073709551616 + 2702468568030380946) * 18446744073709551616 + 13865576158214598992) * 18446744073709551616 + 3473970786488854556) * 18446744073709551616 + 10845392207273658760) * 18446744073709551616 + 72435964131410912) * 18446744073709551616 + 11868124756435972140) * 18446744073709551616 + 4613034846887351071) * 18446744073709551616 + 171875985414164352) i
def s12Tags := dagTraceTags s12Mask 34 (dagTagBases s12StockWords ((3338403589 * 18446744073709551616 + 8561395949822009443) * 18446744073709551616 + 9799832802045239102) ((208423058245 * 18446744073709551616 + 18351295768248870891) * 18446744073709551616 + 12138673926970711854) 34) 8 s12Data
def s12States := dagTrace s12Mask s12StockWords 8 s12Data
def s12Move0Map (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 6, 3, 4, 5, 2] 0 i.val)
def s12Move0Inverse (i : Fin 128) : Fin 128 := Fin.ofNat 128 (permuteAxes [0, 1, 6, 3, 4, 5, 2] 0 i.val)
def s12MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := [((moveSchedule moveStages [6]), s12Move0Map, s12Move0Inverse)]
def s12Moves := dagMoves s12MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Autos : DagMovesOK s12Mask s12Goal 128 s12Moves := dagMovesOfCheck (by decide +kernel)
def s12Check := dagCheckNode s12Mask s12Goal s12Chart (dagKnownCloses s12Goal s12Cuts) 79 s12States s12Moves s12Links s12Sample s12Tags
def s12RootAt (token : Nat) : Bool :=
  let s := rootState s12StockWords 8 token
  !dagAllowedRoot s12Witnesses s.2.1 || dagLocal s12Mask s12Goal s12Chart (dagKnownCloses s12Goal s12Cuts) s ||
  dagRef 79 s12States s12Moves s12Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12RootBlock0 : treeBlock 0 32 s12RootAt = true := by decide +kernel
theorem s12Roots : dagCheckRoots s12Mask s12Goal s12Chart (dagKnownCloses s12Goal s12Cuts) s12Witnesses (dagRef 79 s12States s12Moves s12Links 0) s12StockWords 8 = true := s12RootBlock0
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
theorem s12Block64 : treeBlock 64 15 s12Check = true := by decide +kernel
theorem s12Blocks : treeBlock 0 79 s12Check = true := (@treeBlock_merge 0 32 47 s12Check (@treeBlock_merge 0 16 16 s12Check s12Block0 s12Block16) (@treeBlock_merge 32 16 31 s12Check s12Block32 (@treeBlock_merge 48 16 15 s12Check s12Block48 s12Block64)))
theorem s12Known : Known s12Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s3Stock) s11Stock) s4Stock) s10Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12StockWords s12Goal 9 := by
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
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s13Mask : Nat := (18446744069414584320 * 18446744073709551616 + 18446744069414584320)
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [0, 1, 2, 3, 4, 6]
def s13Fact : (Nat × List Nat × Nat × Nat) := (s13Mask, s13StockWords, 10, s13Goal)
def s13Witnesses := unpackWitnesses s13StockWords [17443, 279075, 541734, 803369, 1065521, 1328226]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13StockWords s13Goal 10 := by
  apply essentialLift (witnesses := s13Witnesses) (cut := s12Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s12StockWords) (by decide +kernel)
  · exact s12Stock
  · decide +kernel
def s14Mask : Nat := (6148914691236517205 * 18446744073709551616 + 6148914691236517205)
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14StockWords : List Nat := projectDAGStock s14Mask sBase [1, 2, 3, 4, 5, 6]
def s14Fact : (Nat × List Nat × Nat × Nat) := (s14Mask, s14StockWords, 9, s14Goal)
def s14Witnesses := unpackWitnesses s14StockWords [2054, 263174, 526348, 803890, 1057842, 1321044]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14StockWords s14Goal 9 := by
  apply essentialLift (witnesses := s14Witnesses) (cut := s10Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s10StockWords) (by decide +kernel)
  · exact s10Stock
  · decide +kernel
def s15Mask : Nat := (18446462603027742720 * 18446744073709551616 + 18446462603027742720)
abbrev s15Goal : Nat := sGoal &&& s15Mask
abbrev s15StockWords : List Nat := projectDAGStock s15Mask sBase [0, 1, 2, 3, 5, 6]
def s15Fact : (Nat × List Nat × Nat × Nat) := (s15Mask, s15StockWords, 8, s15Goal)
def s15Witnesses := unpackWitnesses s15StockWords [9235, 270867, 533526, 795161, 1057329, 1319505]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : Lower s15Mask s15StockWords s15Goal 8 := by
  apply essentialLift (witnesses := s15Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s16Mask : Nat := 0xffffffffffffffff
abbrev s16Goal : Nat := sGoal &&& s16Mask
abbrev s16StockWords : List Nat := projectDAGStock s16Mask sBase [0, 1, 2, 3, 4, 5]
def s16Fact : (Nat × List Nat × Nat × Nat) := (s16Mask, s16StockWords, 8, s16Goal)
def s16Witnesses := unpackWitnesses s16StockWords [1027, 262659, 525318, 786953, 1065521, 1319473]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Stock : Lower s16Mask s16StockWords s16Goal 8 := by
  apply essentialLift (witnesses := s16Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s17Mask : Nat := 0xffff0000ffff0000
abbrev s17Goal : Nat := sGoal &&& s17Mask
abbrev s17StockWords : List Nat := projectDAGStock s17Mask sBase [0, 1, 2, 3, 5]
def s17Fact : (Nat × List Nat × Nat × Nat) := (s17Mask, s17StockWords, 7, s17Goal)
def s17Witnesses := unpackWitnesses s17StockWords [9235, 270867, 533526, 795161, 1057329]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Stock : Lower s17Mask s17StockWords s17Goal 7 := by
  apply essentialLift (witnesses := s17Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s18Mask : Nat := (14355223815585792 * 18446744073709551616 + 14355223815585792)
abbrev s18Goal : Nat := sGoal &&& s18Mask
abbrev s18StockWords : List Nat := projectDAGStock s18Mask sBase [0, 2, 5, 6]
def s18Fact : (Nat × List Nat × Nat × Nat) := (s18Mask, s18StockWords, 5, s18Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Stock : Lower s18Mask s18StockWords s18Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [0, 6]) s5Stock (by decide +kernel)
def s19Mask : Nat := (3689348814741910323 * 18446744073709551616 + 3689348814741910323)
abbrev s19Goal : Nat := sGoal &&& s19Mask
abbrev s19StockWords : List Nat := projectDAGStock s19Mask sBase [0, 2, 3, 4, 5, 6]
def s19Fact : (Nat × List Nat × Nat × Nat) := (s19Mask, s19StockWords, 7, s19Goal)
def s19Witnesses := unpackWitnesses s19StockWords [4105, 266252, 524809, 803377, 1057329, 1319505]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Stock : Lower s19Mask s19StockWords s19Goal 7 := by
  apply essentialLift (witnesses := s19Witnesses) (cut := s18Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s18StockWords) (by decide +kernel)
  · exact s18Stock
  · decide +kernel
def s20Mask : Nat := (23925738098196565 * 18446744073709551616 + 0)
abbrev s20Goal : Nat := sGoal &&& s20Mask
abbrev s20StockWords : List Nat := projectDAGStock s20Mask sBase [1, 2, 4, 5]
def s20Fact : (Nat × List Nat × Nat × Nat) := (s20Mask, s20StockWords, 5, s20Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Stock : Lower s20Mask s20StockWords s20Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [4]) s5Stock (by decide +kernel)
def s21Mask : Nat := (18446744073709551615 * 18446744073709551616 + 0)
abbrev s21Goal : Nat := sGoal &&& s21Mask
abbrev s21StockWords : List Nat := projectDAGStock s21Mask sBase [0, 1, 2, 3, 4, 5]
def s21Fact : (Nat × List Nat × Nat × Nat) := (s21Mask, s21StockWords, 7, s21Goal)
def s21Witnesses := unpackWitnesses s21StockWords [33859, 295491, 558150, 819785, 1081937, 1344610]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Stock : Lower s21Mask s21StockWords s21Goal 7 := by
  apply essentialLift (witnesses := s21Witnesses) (cut := s20Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s20StockWords) (by decide +kernel)
  · exact s20Stock
  · decide +kernel
def s22Mask : Nat := (3689292520605548544 * 18446744073709551616 + 3689292520605548544)
abbrev s22Goal : Nat := sGoal &&& s22Mask
abbrev s22StockWords : List Nat := projectDAGStock s22Mask sBase [0, 2, 3, 5, 6]
def s22Fact : (Nat × List Nat × Nat × Nat) := (s22Mask, s22StockWords, 6, s22Goal)
def s22Witnesses := unpackWitnesses s22StockWords [12313, 274460, 533017, 795185, 1057361]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Stock : Lower s22Mask s22StockWords s22Goal 6 := by
  apply essentialLift (witnesses := s22Witnesses) (cut := s18Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s18StockWords) (by decide +kernel)
  · exact s18Stock
  · decide +kernel
def s23Mask : Nat := (93823560581120 * 18446744073709551616 + 93823560581120)
abbrev s23Goal : Nat := sGoal &&& s23Mask
abbrev s23StockWords : List Nat := projectDAGStock s23Mask sBase [1, 2, 3, 6]
def s23Fact : (Nat × List Nat × Nat × Nat) := (s23Mask, s23StockWords, 5, s23Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Stock : Lower s23Mask s23StockWords s23Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [7, 8, 2]) s5Stock (by decide +kernel)
def s24Mask : Nat := (281470681808895 * 18446744073709551616 + 281470681808895)
abbrev s24Goal : Nat := sGoal &&& s24Mask
abbrev s24StockWords : List Nat := projectDAGStock s24Mask sBase [0, 1, 2, 3, 5, 6]
def s24Fact : (Nat × List Nat × Nat × Nat) := (s24Mask, s24StockWords, 7, s24Goal)
def s24Witnesses := unpackWitnesses s24StockWords [1027, 262659, 525318, 786953, 1082466, 1328226]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Stock : Lower s24Mask s24StockWords s24Goal 7 := by
  apply essentialLift (witnesses := s24Witnesses) (cut := s23Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s23StockWords) (by decide +kernel)
  · exact s23Stock
  · decide +kernel
def s25Mask : Nat := (93823560602965 * 18446744073709551616 + 93823560602965)
abbrev s25Goal : Nat := sGoal &&& s25Mask
abbrev s25StockWords : List Nat := projectDAGStock s25Mask sBase [1, 2, 3, 5, 6]
def s25Fact : (Nat × List Nat × Nat × Nat) := (s25Mask, s25StockWords, 6, s25Goal)
def s25Witnesses := unpackWitnesses s25StockWords [2054, 263174, 526348, 820322, 1066082]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Stock : Lower s25Mask s25StockWords s25Goal 6 := by
  apply essentialLift (witnesses := s25Witnesses) (cut := s23Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s23StockWords) (by decide +kernel)
  · exact s23Stock
  · decide +kernel
def s26Mask : Nat := 0x3333000033330000
abbrev s26Goal : Nat := sGoal &&& s26Mask
abbrev s26StockWords : List Nat := projectDAGStock s26Mask sBase [0, 2, 3, 5]
def s26Fact : (Nat × List Nat × Nat × Nat) := (s26Mask, s26StockWords, 5, s26Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Stock : Lower s26Mask s26StockWords s26Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [0, 6, 9, 8, 10, 11]) s5Stock (by decide +kernel)
def s27Mask : Nat := 0x3333333333333333
abbrev s27Goal : Nat := sGoal &&& s27Mask
abbrev s27StockWords : List Nat := projectDAGStock s27Mask sBase [0, 2, 3, 4, 5]
def s27Fact : (Nat × List Nat × Nat × Nat) := (s27Mask, s27StockWords, 6, s27Goal)
def s27Witnesses := unpackWitnesses s27StockWords [4105, 266252, 524809, 803377, 1057329]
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
def s28Mask : Nat := (6148914691236517205 * 18446744073709551616 + 0)
abbrev s28Goal : Nat := sGoal &&& s28Mask
abbrev s28StockWords : List Nat := projectDAGStock s28Mask sBase [1, 2, 3, 4, 5]
def s28Fact : (Nat × List Nat × Nat × Nat) := (s28Mask, s28StockWords, 6, s28Goal)
def s28Witnesses := unpackWitnesses s28StockWords [34886, 296006, 559180, 821332, 1082466]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Stock : Lower s28Mask s28StockWords s28Goal 6 := by
  apply essentialLift (witnesses := s28Witnesses) (cut := s20Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s20StockWords) (by decide +kernel)
  · exact s20Stock
  · decide +kernel
def s29Mask : Nat := (14355442858917939 * 18446744073709551616 + 14355442858917939)
abbrev s29Goal : Nat := sGoal &&& s29Mask
abbrev s29StockWords : List Nat := projectDAGStock s29Mask sBase [0, 2, 4, 5, 6]
def s29Fact : (Nat × List Nat × Nat × Nat) := (s29Mask, s29StockWords, 6, s29Goal)
def s29Witnesses := unpackWitnesses s29StockWords [24625, 303188, 541233, 795185, 1057361]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Stock : Lower s29Mask s29StockWords s29Goal 6 := by
  apply essentialLift (witnesses := s29Witnesses) (cut := s18Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s18StockWords) (by decide +kernel)
  · exact s18Stock
  · decide +kernel
def s30Mask : Nat := (93823560602965 * 18446744073709551616 + 0)
abbrev s30Goal : Nat := sGoal &&& s30Mask
abbrev s30StockWords : List Nat := projectDAGStock s30Mask sBase [1, 2, 3, 5]
def s30Fact : (Nat × List Nat × Nat × Nat) := (s30Mask, s30StockWords, 5, s30Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Stock : Lower s30Mask s30StockWords s30Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [7, 8]) s5Stock (by decide +kernel)
def s31Mask : Nat := (281470681808895 * 18446744073709551616 + 0)
abbrev s31Goal : Nat := sGoal &&& s31Mask
abbrev s31StockWords : List Nat := projectDAGStock s31Mask sBase [0, 1, 2, 3, 5]
def s31Fact : (Nat × List Nat × Nat × Nat) := (s31Mask, s31StockWords, 6, s31Goal)
def s31Witnesses := unpackWitnesses s31StockWords [33859, 295491, 558150, 819785, 1082466]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Stock : Lower s31Mask s31StockWords s31Goal 6 := by
  apply essentialLift (witnesses := s31Witnesses) (cut := s30Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s30StockWords) (by decide +kernel)
  · exact s30Stock
  · decide +kernel
def s32Mask : Nat := 0xff00ff00ff00ff
abbrev s32Goal : Nat := sGoal &&& s32Mask
abbrev s32StockWords : List Nat := projectDAGStock s32Mask sBase [0, 1, 2, 4, 5]
def s32Fact : (Nat × List Nat × Nat × Nat) := (s32Mask, s32StockWords, 7, s32Goal)
def s32Witnesses := unpackWitnesses s32StockWords [1027, 262659, 525318, 803377, 1057329]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32Stock : Lower s32Mask s32StockWords s32Goal 7 := by
  apply essentialLift (witnesses := s32Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s33Mask : Nat := 0x5555000055550000
abbrev s33Goal : Nat := sGoal &&& s33Mask
abbrev s33StockWords : List Nat := projectDAGStock s33Mask sBase [1, 2, 3, 5]
def s33Fact : (Nat × List Nat × Nat × Nat) := (s33Mask, s33StockWords, 5, s33Goal)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33Stock : Lower s33Mask s33StockWords s33Goal 5 := dagShiftLower (width := 128) (moveSchedule moveStages [7, 8, 10, 11]) s5Stock (by decide +kernel)
def s34Mask : Nat := 0x5555555555555555
abbrev s34Goal : Nat := sGoal &&& s34Mask
abbrev s34StockWords : List Nat := projectDAGStock s34Mask sBase [1, 2, 3, 4, 5]
def s34Fact : (Nat × List Nat × Nat × Nat) := (s34Mask, s34StockWords, 6, s34Goal)
def s34Witnesses := unpackWitnesses s34StockWords [2054, 263174, 526348, 803890, 1057842]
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
def s35Mask : Nat := (23925738098196565 * 18446744073709551616 + 23925738098196565)
abbrev s35Goal : Nat := sGoal &&& s35Mask
abbrev s35StockWords : List Nat := projectDAGStock s35Mask sBase [1, 2, 4, 5, 6]
def s35Fact : (Nat × List Nat × Nat × Nat) := (s35Mask, s35StockWords, 8, s35Goal)
def s35Witnesses := unpackWitnesses s35StockWords [2054, 263174, 541746, 795698, 1058900]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35Stock : Lower s35Mask s35StockWords s35Goal 8 := by
  apply essentialLift (witnesses := s35Witnesses) (cut := s10Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s10StockWords) (by decide +kernel)
  · exact s10Stock
  · decide +kernel
def s36Mask : Nat := (6148914689804861440 * 18446744073709551616 + 6148914689804861440)
abbrev s36Goal : Nat := sGoal &&& s36Mask
abbrev s36StockWords : List Nat := projectDAGStock s36Mask sBase [1, 2, 3, 4, 6]
def s36Fact : (Nat × List Nat × Nat × Nat) := (s36Mask, s36StockWords, 8, s36Goal)
def s36Witnesses := unpackWitnesses s36StockWords [18470, 279590, 542764, 803890, 1066082]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Stock : Lower s36Mask s36StockWords s36Goal 8 := by
  apply essentialLift (witnesses := s36Witnesses) (cut := s10Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s10StockWords) (by decide +kernel)
  · exact s10Stock
  · decide +kernel
def s37Mask : Nat := (6148820867675914240 * 18446744073709551616 + 6148820867675914240)
abbrev s37Goal : Nat := sGoal &&& s37Mask
abbrev s37StockWords : List Nat := projectDAGStock s37Mask sBase [1, 2, 3, 5, 6]
def s37Fact : (Nat × List Nat × Nat × Nat) := (s37Mask, s37StockWords, 6, s37Goal)
def s37Witnesses := unpackWitnesses s37StockWords [10262, 271382, 534556, 795698, 1058900]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37Stock : Lower s37Mask s37StockWords s37Goal 6 := by
  apply essentialLift (witnesses := s37Witnesses) (cut := s5Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s5StockWords) (by decide +kernel)
  · exact s5Stock
  · decide +kernel
def s38Mask : Nat := 0xf0f0f0f0f0f0f0f
abbrev s38Goal : Nat := sGoal &&& s38Mask
abbrev s38StockWords : List Nat := projectDAGStock s38Mask sBase [0, 1, 3, 4, 5]
def s38Fact : (Nat × List Nat × Nat × Nat) := (s38Mask, s38StockWords, 7, s38Goal)
def s38Witnesses := unpackWitnesses s38StockWords [1027, 262659, 524809, 803377, 1057329]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Stock : Lower s38Mask s38StockWords s38Goal 7 := by
  apply essentialLift (witnesses := s38Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s39Mask : Nat := (1085086035472220160 * 18446744073709551616 + 1085086035472220160)
abbrev s39Goal : Nat := sGoal &&& s39Mask
abbrev s39StockWords : List Nat := projectDAGStock s39Mask sBase [0, 1, 3, 5, 6]
def s39Fact : (Nat × List Nat × Nat × Nat) := (s39Mask, s39StockWords, 7, s39Goal)
def s39Witnesses := unpackWitnesses s39StockWords [9235, 270867, 533017, 795185, 1057361]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39Stock : Lower s39Mask s39StockWords s39Goal 7 := by
  apply essentialLift (witnesses := s39Witnesses) (cut := s0Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s0StockWords) (by decide +kernel)
  · exact s0Stock
  · decide +kernel
def s40Mask : Nat := (71777214294589695 * 18446744073709551616 + 0)
abbrev s40Goal : Nat := sGoal &&& s40Mask
abbrev s40StockWords : List Nat := projectDAGStock s40Mask sBase [0, 1, 2, 4, 5]
def s40Fact : (Nat × List Nat × Nat × Nat) := (s40Mask, s40StockWords, 6, s40Goal)
def s40Witnesses := unpackWitnesses s40StockWords [33859, 295491, 558150, 819793, 1082466]
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40Stock : Lower s40Mask s40StockWords s40Goal 6 := by
  apply essentialLift (witnesses := s40Witnesses) (cut := s20Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s20StockWords) (by decide +kernel)
  · exact s20Stock
  · decide +kernel
def s41Mask : Nat := (18446744073709551615 * 18446744073709551616 + 18446744073709551615)
abbrev s41Goal : Nat := sGoal &&& s41Mask
abbrev s41StockWords : List Nat := projectDAGStock s41Mask sBase [0, 1, 2, 3, 4, 5, 6]
def s41Cuts : List (Nat × List Nat × Nat × Nat) := [s8Fact, s9Fact, s13Fact, s14Fact, s15Fact, s16Fact, s17Fact, s19Fact, s21Fact, s22Fact, s24Fact, s25Fact, s27Fact, s28Fact, s29Fact, s31Fact, s30Fact, s18Fact, s32Fact, s34Fact, s26Fact, s35Fact, s7Fact, s36Fact, s10Fact, s12Fact, s37Fact, s38Fact, s39Fact, s40Fact]
def s41Chart : Option ({ rows : List Nat // rows.length = 24 }) := none
def s41Sample : (Nat × Nat) := ((((((((((((((((((108157997021661282 * 18446744073709551616 + 1225824116835115040) * 18446744073709551616 + 1730570383429538256) * 18446744073709551616 + 12165394713796813635) * 18446744073709551616 + 15089568271093075525) * 18446744073709551616 + 2319372242667604294) * 18446744073709551616 + 4765742064575002910) * 18446744073709551616 + 730729556948042285) * 18446744073709551616 + 10848756168945328661) * 18446744073709551616 + 4183014636885403718) * 18446744073709551616 + 6996646086645553480) * 18446744073709551616 + 14872325327104856393) * 18446744073709551616 + 9539811694219126290) * 18446744073709551616 + 1838764307481759270) * 18446744073709551616 + 5958623335070703117) * 18446744073709551616 + 2743714447903240458) * 18446744073709551616 + 9882605371311920409) * 18446744073709551616 + 328276383084090970), 64)
def s41Witnesses := unpackWitnesses s41StockWords [1027, 262659, 525318, 786953, 1065521, 1319473, 1581649]
def s41Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((14159371242167599890 * 18446744073709551616 + 55310043914717187) * 18446744073709551616 + 1297252747541744711) * 18446744073709551616 + 509400182797966348) * 18446744073709551616 + 5116953121250095388) * 18446744073709551616 + 884679226585018417) * 18446744073709551616 + 2021068411290829936) * 18446744073709551616 + 3538716906340073668) * 18446744073709551616 + 8084273645163319681) * 18446744073709551616 + 14145930760489861905) * 18446744073709551616 + 4666943285582644483) * 18446744073709551616 + 1243209345854082117) * 18446744073709551616 + 221029068621026316) * 18446744073709551616 + 4972837383416328468) * 18446744073709551616 + 884116274484105265) * 18446744073709551616 + 1444605459955762256) * 18446744073709551616 + 3536465097936421060) * 18446744073709551616 + 5778421839823048961) * 18446744073709551616 + 14136923509963687696) * 18446744073709551616 + 127209582552169991) * 18446744073709551616 + 1117108007603280955) * 18446744073709551616 + 508555754646596620) * 18446744073709551616 + 4252258694247493868) * 18446744073709551616 + 881301513979539504) * 18446744073709551616 + 17009034776989975472) * 18446744073709551616 + 3525206055918158019) * 18446744073709551616 + 12695906886831247040) * 18446744073709551616 + 14100824223672632078) * 18446744073709551616 + 13890139399905884931) * 18446744073709551616 + 1045331613663108151) * 18446744073709551616 + 508205008830910492) * 18446744073709551616 + 3676921372234248384) * 18446744073709551616 + 2030849702970445936) * 18446744073709551616 + 12690065159264256656) * 18446744073709551616 + 8115517482468999618) * 18446744073709551616 + 5796295500290787521) * 18446744073709551616 + 13992737420297306888) * 18446744073709551616 + 9350053851746279175) * 18446744073709551616 + 540926531244923931) * 18446744073709551616 + 506234676477714460) * 18446744073709551616 + 1659301042561511504) * 18446744073709551616 + 2022968373557661808) * 18446744073709551616 + 4903311716613472480) * 18446744073709551616 + 8085118069019689408) * 18446744073709551616 + 11560779946272424448) * 18446744073709551616 + 13866706518436873985) * 18446744073709551616 + 9277520992061359619) * 18446744073709551616 + 108297910413167622) * 18446744073709551616 + 216595820826334236) * 18446744073709551616 + 290201533141757960) * 18446744073709551616 + 2017901804649443439) * 18446744073709551616 + 17878161352267251632) * 18446744073709551616 + 8063725889185005759) * 18446744073709551616 + 9254857771919539521) * 18446744073709551616 + 13781137782186575612) * 18446744073709551616 + 4737505812914368006) * 18446744073709551616 + 18104961643076398056) * 18446744073709551616 + 502645856834393115) * 18446744073709551616 + 16431093801510006664) * 18446744073709551616 + 855973067484958767) * 18446744073709551616 + 9514946040621481472) * 18446744073709551616 + 8034434791979352253) * 18446744073709551616 + 12785552335942645312) * 18446744073709551616 + 13637303519329519348) * 18446744073709551616 + 197296844236901138) * 18446744073709551616 + 17474455290053925831) * 18446744073709551616 + 212024031915732011) * 18446744073709551616 + 13120935430960737996) * 18446744073709551616 + 1995388117602459758) * 18446744073709551616 + 13261880525938866832) * 18446744073709551616 + 3359715730435735738) * 18446744073709551616 + 9236495857707313664) * 18446744073709551616 + 13429926039960946408) * 18446744073709551616 + 13959505654089228550) * 18446744073709551616 + 16717847734072646556) * 18446744073709551616 + 785458918526442539) * 18446744073709551616 + 10810580025993096780) * 18446744073709551616 + 1986657963048767534) * 18446744073709551616 + 3484532680727509184) * 18446744073709551616 + 3328172820598554808) * 18446744073709551616 + 13848058730362626690) * 18446744073709551616 + 13303684048779608802) * 18446744073709551616 + 9275304917919827970) * 18446744073709551616 + 16285219113240890248) * 18446744073709551616 + 207729324972709915) * 18446744073709551616 + 9585596254407110156) * 18446744073709551616 + 1982431424245403758) * 18446744073709551616 + 7739491867539424) * 18446744073709551616 + 3312410153317220791) * 18446744073709551616 + 10425235120998243776) * 18446744073709551616 + 13218115329440680669) * 18446744073709551616 + 4663266779551462402) * 18446744073709551616 + 15924929768656472948) * 18446744073709551616 + 206321944984670219) * 18446744073709551616 + 8359486853497236944) * 18446744073709551616 + 825287777824743469) * 18446744073709551616 + 14414740388944328480) * 18446744073709551616 + 3298899311351070903) * 18446744073709551616 + 2318729334648659072) * 18446744073709551616 + 13195597245404283612) * 18446744073709551616 + 9274900021153328398) * 18446744073709551616 + 15798828498051668844) * 18446744073709551616 + 205689723118528523) * 18446744073709551616 + 7567975924733341080) * 18446744073709551616 + 1974268618782163053) * 18446744073709551616 + 10095770771214480880) * 18446744073709551616 + 7888084837927977141) * 18446744073709551616 + 16153695099304728257) * 18446744073709551616 + 13087580793861636821) * 18446744073709551616 + 14030208919446180614) * 18446744073709551616 + 15312719290193419087) * 18446744073709551616 + 491879397904429083) * 18446744073709551616 + 5406240127810825508) * 18446744073709551616 + 1965828736371945581) * 18446744073709551616 + 1737059059171308528) * 18446744073709551616 + 3241478192830038451) * 18446744073709551616 + 13865716954448711233) * 18446744073709551616 + 12934457822413194957) * 18446744073709551616 + 9273844486030177286) * 18446744073709551616 + 14772003798340340530) * 18446744073709551616 + 489769427037632539) * 18446744073709551616 + 3244503519135313032) * 18446744073709551616 + 8872103118984310828) * 18446744073709551616 + 8654543023868326336) * 18446744073709551616 + 3200963233750352049) * 18446744073709551616 + 10406798508413076865) * 18446744073709551616 + 12776831234157512388) * 18446744073709551616 + 9345286076329824770) * 18446744073709551616 + 14159511980192828178) * 18446744073709551616 + 199425781748484107) * 18446744073709551616 + 1297815699642657860) * 18446744073709551616 + 1950343155550326828) * 18446744073709551616 + 4903031322903097616) * 18446744073709551616 + 3189686599546044593) * 18446744073709551616 + 12455315232703488) * 18446744073709551616 + 12754242798288372420) * 18446744073709551616 + 49803943357385478) * 18446744073709551616 + 14015677717335771914) * 18446744073709551616 + 198862829647569947) * 18446744073709551616 + 649294879390706724) * 18446744073709551616 + 795169842539827244) * 18446744073709551616 + 2597178435226873952) * 18446744073709551616 + 12400673694408589744) * 18446744073709551616 + 5777014459570766081) * 18446744073709551616 + 12695766148537582272) * 18446744073709551616 + 13884650616921981698) * 18446744073709551616 + 13871561979502004994) * 18446744073709551616 + 198299877546656795) * 18446744073709551616 + 1899959043533808) * 18446744073709551616 + 3096799504975749291) * 18446744073709551616 + 15000067636828745440) * 18446744073709551616 + 12371435365305303726) * 18446744073709551616 + 8118745665184118850) * 18446744073709551616 + 12542572774521964215) * 18446744073709551616 + 193004334335318022) * 18446744073709551616 + 13096939820999252692) * 18446744073709551616 + 483224009352889370) * 18446744073709551616 + 14918933814564662056) * 18446744073709551616 + 1929804197846073515) * 18446744073709551616 + 588493853452053440) * 18446744073709551616 + 12315140150986129835) * 18446744073709551616 + 5812682752806005761) * 18446744073709551616 + 12313029071749252778) * 18446744073709551616 + 13955125457865844486) * 18446744073709551616 + 12214230723829181086) * 18446744073709551616 + 767654458030710810) * 18446744073709551616 + 10811635286302304836) * 18446744073709551616 + 1913482984966099178) * 18446744073709551616 + 2029578698109331440) * 18446744073709551616 + 16858146017329971879) * 18446744073709551616 + 10406094818286935425) * 18446744073709551616 + 12060685793051805340) * 18446744073709551616 + 13954157609064492810) * 18446744073709551616 + 11187687702032554600) * 18446744073709551616 + 763785262377046026) * 18446744073709551616 + 7064626102624364912) * 18446744073709551616 + 3051763336902697129) * 18446744073709551616 + 6060247553474340032) * 18446744073709551616 + 16800724903036846500) * 18446744073709551616 + 8100027576565010625) * 18446744073709551616 + 11826567986347051661) * 18446744073709551616 + 9485513650874231818) * 18446744073709551616 + 9980718397674756643) * 18446744073709551616 + 1334974935804173354) * 18446744073709551616 + 1516169654855329840) * 18446744073709551616 + 3029522326642241704) * 18446744073709551616 + 583779146790969328) * 18446744073709551616 + 2880080536229839263) * 18446744073709551616 + 12711383671493262658) * 18446744073709551616 + 11475285943023306363) * 18446744073709551616 + 9412189414873491466) * 18446744073709551616 + 8773467685986245092) * 18446744073709551616 + 466335446325493801) * 18446744073709551616 + 16141592711487563600) * 18446744073709551616 + 707916662830850279) * 18446744073709551616 + 3470528216392244240) * 18446744073709551616 + 16644224218982893467) * 18446744073709551616 + 5811556848571149122) * 18446744073709551616 + 11151025482162768488) * 18446744073709551616 + 9410835086390696974) * 18446744073709551616 + 7244771110999325061) * 18446744073709551616 + 1036111139788125641) * 18446744073709551616 + 6489218952768546128) * 18446744073709551616 + 5282742511730995365) * 18446744073709551616 + 2605693051385058368) * 18446744073709551616 + 11891800175327185299) * 18446744073709551616 + 8098826973973728131) * 18446744073709551616 + 10552466743813801545) * 18446744073709551616 + 113206148975894790) * 18446744073709551616 + 5170855782764005659) * 18446744073709551616 + 163960898902583305) * 18446744073709551616 + 1874137912952497256) * 18446744073709551616 + 655839197563822116) * 18446744073709551616 + 7496551651809989024) * 18446744073709551616 + 2623356790255288465) * 18446744073709551616 + 11539462533530404480) * 18446744073709551616 + 10493427161021153862) * 18446744073709551616 + 9264361986702514690) * 18446744073709551616 + 5080220496665512218) * 18446744073709551616 + 163959799390955529) * 18446744073709551616 + 1874136560032556116) * 18446744073709551616 + 653877658132738148) * 18446744073709551616 + 4326004337122906288) * 18446744073709551616 + 7218154228743782544) * 18446744073709551616 + 8080614456474353984) * 18446744073709551616 + 10394417960004423232) * 18446744073709551616 + 112572827928427282) * 18446744073709551616 + 4468573035800844530) * 18446744073709551616 + 449306144480145432) * 18446744073709551616 + 16935288047475368876) * 18446744073709551616 + 641778588123545827) * 18446744073709551616 + 9243884535312059841) * 18446744073709551616 + 2552442417726275725) * 18446744073709551616 + 12692089642774836420) * 18446744073709551616 + 10169237119639162419) * 18446744073709551616 + 9335030617110791182) * 18446744073709551616 + 3513243187407497406) * 18446744073709551616 + 445300609112004632) * 18446744073709551616 + 12973230615783580348) * 18446744073709551616 + 1778088605593010338) * 18446744073709551616 + 10964194738705697296) * 18446744073709551616 + 11710494410233331849) * 18446744073709551616 + 13898781594250257857) * 18446744073709551616 + 9894586846226351652) * 18446744073709551616 + 4794329065411087362) * 18446744073709551616 + 2504433090217384071) * 18446744073709551616 + 730007036546385944) * 18446744073709551616 + 9297153671700701688) * 18446744073709551616 + 1764573359238525025) * 18446744073709551616 + 16440522407380354912) * 18446744073709551616 + 7050394519583081863) * 18446744073709551616 + 1162412731259034176) * 18446744073709551616 + 9678553926229429782) * 18446744073709551616 + 9549162697990886658) * 18446744073709551616 + 1478171272813480013) * 18446744073709551616 + 725925634343250952) * 18446744073709551616 + 5333971151857131816) * 18446744073709551616 + 595629708931231968) * 18446744073709551616 + 17877101487734227792) * 18446744073709551616 + 16199474441708306818) * 18446744073709551616 + 10439515632478848966) * 18446744073709551616 + 9354152795526727173) * 18446744073709551616 + 14015554847381130518) * 18446744073709551616 + 181129835246536706) * 18446744073709551616 + 1296831632960908327) * 18446744073709551616 + 17874221233022787500) * 18446744073709551616 + 7488080977688678559) * 18446744073709551616 + 8113191907703946544) * 18446744073709551616 + 11466366704027714427) * 18446744073709551616 + 15068736729236761608) * 18446744073709551616 + 8854251313004284393) * 18446744073709551616 + 4862234887506595641) * 18446744073709551616 + 16322584377109526394) * 18446744073709551616 + 999169609302910135) * 18446744073709551616 + 7424704340169907580) * 18446744073709551616 + 3989078577507533021) * 18446744073709551616 + 3762557436901487649) * 18446744073709551616 + 2078630254348108402) * 18446744073709551616 + 16221029310793370176) * 18446744073709551616 + 8241829795954888134) * 18446744073709551616 + 14155236787199872265) * 18446744073709551616 + 14033903155236579077) * 18446744073709551616 + 702706058939593782) * 18446744073709551616 + 18160129186946145212) * 18446744073709551616 + 3958107424320045147) * 18446744073709551616 + 12116628058283404880) * 18446744073709551616 + 6594473686587670894) * 18446744073709551616 + 7740591371040452) * 18446744073709551616 + 7903847462997655990) * 18446744073709551616 + 4642525238205535757) * 18446744073709551616 + 13025374330084153031) * 18446744073709551616 + 986504286808234166) * 18446744073709551616 + 12831222422146423424) * 18446744073709551616 + 1629473642656633050) * 18446744073709551616 + 4050577805539436640) * 18446744073709551616 + 15711993127828931687) * 18446744073709551616 + 10455625738320452802) * 18446744073709551616 + 7426604802000030106) * 18446744073709551616 + 9396339069461880589) * 18446744073709551616 + 10863919872846095952) * 18446744073709551616 + 978130374042913894) * 18446744073709551616 + 4686434140562725080) * 18446744073709551616 + 2752558693313871960) * 18446744073709551616 + 13269341771583873680) * 18446744073709551616 + 6385020303764357985) * 18446744073709551616 + 16183799911216153923) * 18446744073709551616 + 7003264805201776002) * 18446744073709551616 + 9394650213423383561) * 18446744073709551616 + 9242336414884472309) * 18446744073709551616 + 395473850358807605) * 18446744073709551616 + 16938453828404025216) * 18446744073709551616 + 7339760692341076119) * 18446744073709551616 + 4928573006718131329) * 18446744073709551616 + 1663013274199754075) * 18446744073709551616 + 11607711542034392787) * 18446744073709551616 + 6444957092407347555) * 18446744073709551616 + 14148287572788742409) * 18446744073709551616 + 7044289802653144448) * 18446744073709551616 + 963701428186370197) * 18446744073709551616 + 8075335410459383168) * 18446744073709551616 + 10762773350764081429) * 18446744073709551616 + 6063340525808538625) * 18446744073709551616 + 1507673678719683920) * 18446744073709551616 + 16687006796267208964) * 18446744073709551616 + 5773777382984517949) * 18446744073709551616 + 9533857987370999105) * 18446744073709551616 + 3484743505367315631) * 18446744073709551616 + 660279041627162660) * 18446744073709551616 + 11531792031979442800) * 18446744073709551616 + 1484232009076793490) * 18446744073709551616 + 5491174396443969744) * 18446744073709551616 + 10535050419298763336) * 18446744073709551616 + 8093562286059102464) * 18446744073709551616 + 5201747730447140127) * 18446744073709551616 + 13855272103911390213) * 18446744073709551616 + 2198398253284725879) * 18446744073709551616 + 368662157041191972) * 18446744073709551616 + 8145072463469908412) * 18446744073709551616 + 319198238207295569) * 18446744073709551616 + 12683380120249976496) * 18446744073709551616 + 1273397652265533766) * 18446744073709551616 + 10399230059886482630) * 18446744073709551616 + 4958904249662112017) * 18446744073709551616 + 9458704157042294285) * 18446744073709551616 + 1116967337223791674) * 18446744073709551616 + 652600022894952548) * 18446744073709551616 + 3175330225679585388) * 18446744073709551616 + 9518926285766738192) * 18446744073709551616 + 5765754335183519904) * 18446744073709551616 + 5767004466989466687) * 18446744073709551616 + 9335879237348161544) * 18446744073709551616 + 4449854694567062768) * 18446744073709551616 + 4988793556558917400) * 18446744073709551616 + 16792579276500390804) * 18446744073709551616 + 1505263546165756995) * 18446744073709551616 + 9011947238934531520) * 18446744073709551616 + 4857999549638509069) * 18446744073709551616 + 9224322018520937920) * 18446744073709551616 + 14800010720121734452) * 18446744073709551616 + 16198643374814187716) * 18446744073709551616 + 3751653504150601935) * 18446744073709551616 + 230687215334928404) * 18446744073709551616 + 14646606214639923997) * 18446744073709551616 + 3514571536756128803) * 18446744073709551616 + 1081079140785933316) * 18446744073709551616 + 10590809068722372939) * 18446744073709551616 + 9561945858023828705) * 18446744073709551616 + 10025121314025018921) * 18446744073709551616 + 11676220380067962889) * 18446744073709551616 + 2731584051943916683) * 18446744073709551616 + 5774077376920160268) * 18446744073709551616 + 9225658682943234546) * 18446744073709551616 + 899180739143629905) * 18446744073709551616 + 15785244014407927504) * 18446744073709551616 + 7039144269396480198) * 18446744073709551616 + 10115542213175089489) * 18446744073709551616 + 9673821619324933398) * 18446744073709551616 + 11584820034572144706) * 18446744073709551616 + 1427927935246209100) * 18446744073709551616 + 13984504795376985876) * 18446744073709551616 + 5225602533122973955) * 18446744073709551616 + 2323375886356947088) * 18446744073709551616 + 16149967401372484368) * 18446744073709551616 + 12733703833000763906) * 18446744073709551616 + 6696991614324180467) * 18446744073709551616 + 13928719197582284546) * 18446744073709551616 + 450444418995453953) ((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((85 * 18446744073709551616 + 16146014827747571814) * 18446744073709551616 + 9996304270082785966) * 18446744073709551616 + 45412881007330856) * 18446744073709551616 + 6183468860818855248) * 18446744073709551616 + 147130061933910402) * 18446744073709551616 + 12358001989541997216) * 18446744073709551616 + 2041590843484145429) * 18446744073709551616 + 4900913240974118400) * 18446744073709551616 + 16331882322913671337) * 18446744073709551616 + 5058761272219774983) * 18446744073709551616 + 1500828468843234612) * 18446744073709551616 + 63782121672310840) * 18446744073709551616 + 11979606151128164713) * 18446744073709551616 + 9949762209933558533) * 18446744073709551616 + 6341493414833509504) * 18446744073709551616 + 5812493678212749866) * 18446744073709551616 + 9335985546864528386) * 18446744073709551616 + 9608431190616875342) * 18446744073709551616 + 13857759973386457882) * 18446744073709551616 + 3006374942215572076) * 18446744073709551616 + 181609639507001505) * 18446744073709551616 + 5530509017382146832) * 18446744073709551616 + 1885178712702059786) * 18446744073709551616 + 6657240734592308632) * 18446744073709551616 + 11622242872335542357) * 18446744073709551616 + 6923205428387339270) * 18446744073709551616 + 9992927944634393259) * 18446744073709551616 + 3526693718732742704) * 18446744073709551616 + 6133929263563019588) * 18446744073709551616 + 435336664367169922) * 18446744073709551616 + 12033830767642061184) * 18446744073709551616 + 3482602029699927829) * 18446744073709551616 + 2649817045201667841) * 18446744073709551616 + 9413227738933780648) * 18446744073709551616 + 6931132329887402188) * 18446744073709551616 + 1513216117637809471) * 18446744073709551616 + 108836313843597408) * 18446744073709551616 + 12079551761826195928) * 18446744073709551616 + 870576571708236549) * 18446744073709551616 + 4049161144575808704) * 18446744073709551616 + 6965495481527311402) * 18446744073709551616 + 5929856461766816866) * 18446744073709551616 + 373262906017509716) * 18446744073709551616 + 5499082114480772246) * 18446744073709551616 + 3029103222091680346) * 18446744073709551616 + 3550330853846882513) * 18446744073709551616 + 6005682772544345267) * 18446744073709551616 + 2317756278184945034) * 18446744073709551616 + 8098040886775161752) * 18446744073709551616 + 17388411667485823060) * 18446744073709551616 + 5987582025007434854) * 18446744073709551616 + 9981317651253256864) * 18446744073709551616 + 1786045641272058677) * 18446744073709551616 + 6044275632383530160) * 18446744073709551616 + 75004707268657474) * 18446744073709551616 + 11326800789342037766) * 18446744073709551616 + 2329119164267497300) * 18446744073709551616 + 15647627618222945377) * 18446744073709551616 + 16328223766586865830) * 18446744073709551616 + 2755168344799279120) * 18446744073709551616 + 1493373229989020972) * 18446744073709551616 + 1786404632097620088) * 18446744073709551616 + 11910961439791130944) * 18446744073709551616 + 942558563582214917) * 18446744073709551616 + 2882658439929088262) * 18446744073709551616 + 7540260752491385897) * 18446744073709551616 + 56880605652732930) * 18446744073709551616 + 9594639741207224649) * 18446744073709551616 + 13862260798666199066) * 18446744073709551616 + 2967885436959459912) * 18446744073709551616 + 3730426458818022593) * 18446744073709551616 + 5207956278943961652) * 18446744073709551616 + 10820198855891772042) * 18446744073709551616 + 4611832387047952128) * 18446744073709551616 + 11621475584890117201) * 18446744073709551616 + 3572525006742373477) * 18446744073709551616 + 729638686447690367) * 18446744073709551616 + 9255248254283513884) * 18446744073709551616 + 5742105088798168184) * 18446744073709551616 + 7460832918116499586) * 18446744073709551616 + 10275227832801074144) * 18446744073709551616 + 1175845884641462804) * 18446744073709551616 + 8072572573394998321) * 18446744073709551616 + 4795644145647493283) * 18446744073709551616 + 4616279310262069267) * 18446744073709551616 + 1342074927949448358) * 18446744073709551616 + 36682457774882848) * 18446744073709551616 + 10691563425928586504) * 18446744073709551616 + 293438509484499588) * 18446744073709551616 + 11392104084220755584) * 18446744073709551616 + 10998634836465289256) * 18446744073709551616 + 13370926073786217473) * 18446744073709551616 + 331323407806001445) * 18446744073709551616 + 13844244226701352968) * 18446744073709551616 + 2932286539323017512) * 18446744073709551616 + 3586152938378690625) * 18446744073709551616 + 4990024199203997955) * 18446744073709551616 + 1451418613838275466) * 18446744073709551616 + 2882801496695658368) * 18446744073709551616 + 4695987913897283665) * 18446744073709551616 + 3901287789287984616) * 18446744073709551616 + 9954296052683727496) * 18446744073709551616 + 1765767047437992724) * 18446744073709551616 + 5764612095065658429) * 18446744073709551616 + 2849121135256869378) * 18446744073709551616 + 9590698265725149414) * 18446744073709551616 + 3769620228605530132) * 18446744073709551616 + 1181361491216239921) * 18446744073709551616 + 9405232090147098785) * 18446744073709551616 + 9885489850137201231) * 18446744073709551616 + 1450484029027812614) * 18446744073709551616 + 5323964653779374712) * 18446744073709551616 + 11623584276173039682) * 18446744073709551616 + 5409980680686154325) * 18446744073709551616 + 151049243141423506) * 18446744073709551616 + 10421515614244833320) * 18446744073709551616 + 1895755996086272563) * 18446744073709551616 + 4925812651470110998) * 18446744073709551616 + 9232530968987103240) * 18446744073709551616 + 2481702271388453016) * 18446744073709551616 + 3586073773545134321) * 18446744073709551616 + 4616885192358645750) * 18446744073709551616 + 2172970074463536425) * 18446744073709551616 + 17293968792097029376) * 18446744073709551616 + 11619159841542907983) * 18446744073709551616 + 14277580537304705026) * 18446744073709551616 + 716638060843467388) * 18446744073709551616 + 1774761576639480616) * 18446744073709551616 + 5711015294106473420) * 18446744073709551616 + 7388634586591402498) * 18446744073709551616 + 7818426234643192576) * 18446744073709551616 + 2039871860068945939) * 18446744073709551616 + 12422767916708325913) * 18446744073709551616 + 11702041374114992285) * 18446744073709551616 + 2320566026546599946) * 18446744073709551616 + 1413117124167238857) * 18446744073709551616 + 90761441387348048) * 18446744073709551616 + 11025700629549557538) * 18446744073709551616 + 5769973992492798980) * 18446744073709551616 + 14065201717684809792) * 18446744073709551616 + 5809330383107396645) * 18446744073709551616 + 17873119891327384578) * 18446744073709551616 + 9564802568640319791) * 18446744073709551616 + 22684437385551886) * 18446744073709551616 + 2722433752401086830) * 18446744073709551616 + 3694277815564864673) * 18446744073709551616 + 3206625189756422928) * 18446744073709551616 + 1452332604362589065) * 18446744073709551616 + 17020374778908923648) * 18446744073709551616 + 8159852443687984207) * 18446744073709551616 + 5883431057622291559) * 18446744073709551616 + 9896099176597021269) * 18446744073709551616 + 31873495492534300) * 18446744073709551616 + 5702012486052942789) * 18446744073709551616 + 2956980818610756066) * 18446744073709551616 + 5944876009677427840) * 18446744073709551616 + 2038494618687950610) * 18446744073709551616 + 9512598409824215089) * 18446744073709551616 + 11706584899569608849) * 18446744073709551616 + 11537183488661020679) * 18446744073709551616 + 1309534330593428617) * 18446744073709551616 + 1847173148603154488) * 18446744073709551616 + 10421373828538311704) * 18446744073709551616 + 14561199622754845572) * 18446744073709551616 + 16442926192914414790) * 18446744073709551616 + 10416861244066929188) * 18446744073709551616 + 1990100561552116) * 18446744073709551616 + 4966451976840184095) * 18446744073709551616 + 9678393517051675808) * 18446744073709551616 + 2585073967482603766) * 18446744073709551616 + 127488692716372081) * 18446744073709551616 + 2181519707688160966) * 18446744073709551616 + 2027676231392921864) * 18446744073709551616 + 15997283861121873664) * 18446744073709551616 + 11617668697573771334) * 18446744073709551616 + 14991963334575888485) * 18446744073709551616 + 637262117073879604) * 18446744073709551616 + 10133443439864081464) * 18446744073709551616 + 5080498153087701404) * 18446744073709551616 + 254677686916643394) * 18446744073709551616 + 3639032851108760675) * 18446744073709551616 + 2902045579281009169) * 18446744073709551616 + 1757820619191501848) * 18446744073709551616 + 16294472950496389275) * 18446744073709551616 + 4844829350537121999) * 18446744073709551616 + 1343204128065832104) * 18446744073709551616 + 117780445527673960) * 18446744073709551616 + 11168993379245892921) * 18446744073709551616 + 10381738767735063172) * 18446744073709551616 + 15283495778985784518) * 18446744073709551616 + 8688077172988026404) * 18446744073709551616 + 10379129478990864995) * 18446744073709551616 + 4958544425955938611) * 18446744073709551616 + 14733686448323355422) * 18446744073709551616 + 2625820762287966646) * 18446744073709551616 + 3730260328407052513) * 18446744073709551616 + 3982915550536614992) * 18446744073709551616 + 299173562296828840) * 18446744073709551616 + 9799978875529358885) * 18446744073709551616 + 2387689007955001416) * 18446744073709551616 + 8185897995042166789) * 18446744073709551616 + 651336688917389889) * 18446744073709551616 + 10146950665333254444) * 18446744073709551616 + 5495253724656652808) * 18446744073709551616 + 7388348919178270882) * 18446744073709551616 + 7857973347233078057) * 18446744073709551616 + 3768809312940460561) * 18446744073709551616 + 18187375529697792073) * 18446744073709551616 + 7089114969044052623) * 18446744073709551616 + 14065943890287005893) * 18446744073709551616 + 1393874018628699349) * 18446744073709551616 + 1793060476342829176) * 18446744073709551616 + 10277258636142715784) * 18446744073709551616 + 14776689041208640324) * 18446744073709551616 + 15132238134325097496) * 18446744073709551616 + 8113311833223435427) * 18446744073709551616 + 9280248692681055746) * 18446744073709551616 + 10722508357244100891) * 18446744073709551616 + 13857744842014515226) * 18446744073709551616 + 2764033769798437268) * 18446744073709551616 + 3802385097343372449) * 18446744073709551616 + 1945670044982201444) * 18446744073709551616 + 11395048295355410824) * 18446744073709551616 + 15277129579163181629) * 18446744073709551616 + 1238727875629555787) * 18446744073709551616 + 3572659903075013731) * 18446744073709551616 + 5296853855009587763) * 18446744073709551616 + 45370653960609832) * 18446744073709551616 + 5062074719206707592) * 18446744073709551616 + 14305897947947020610) * 18446744073709551616 + 6413303080907479040) * 18446744073709551616 + 4633060636778090258) * 18446744073709551616 + 13836475867804778010) * 18446744073709551616 + 4782414615604646037) * 18446744073709551616 + 13846400512614033418) * 18446744073709551616 + 1366148735204279484) * 18446744073709551616 + 171802543640217208) * 18446744073709551616 + 10763647414983075265) * 18446744073709551616 + 10525718028680455108) * 18446744073709551616 + 13049710271876116120) * 18446744073709551616 + 10418841653426496037) * 18446744073709551616 + 13478731458613439074) * 18446744073709551616 + 6103557281155928364) * 18446744073709551616 + 9260691799008792603) * 18446744073709551616 + 2693166396090828940) * 18446744073709551616 + 37350416477359345) * 18446744073709551616 + 3170649130792405734) * 18446744073709551616 + 2172256809223481225) * 18446744073709551616 + 6198295054522667952) * 18446744073709551616 + 16224237829237384521) * 18446744073709551616 + 1373637850201983079) * 18446744073709551616 + 9855056055579591252) * 18446744073709551616 + 9304753765994530344) * 18446744073709551616 + 5188179910577820317) * 18446744073709551616 + 16755992688693096746) * 18446744073709551616 + 5195044155455344579) * 18446744073709551616 + 3478487047217402385) * 18446744073709551616 + 17583752010212342785) * 18446744073709551616 + 16308151219150944404) * 18446744073709551616 + 4841448421168843155) * 18446744073709551616 + 1290289578002072736) * 18446744073709551616 + 8800684190600514624) * 18446744073709551616 + 10458256942871094512) * 18446744073709551616 + 473569317614387972) * 18446744073709551616 + 10894526610400159500) * 18446744073709551616 + 6957674655087861284) * 18446744073709551616 + 15623851771884529155) * 18446744073709551616 + 14166488390595555621) * 18446744073709551616 + 14734813048175419808) * 18446744073709551616 + 11864955673192335632) * 18446744073709551616 + 221927632452714529) * 18446744073709551616 + 2651574055928088864) * 18446744073709551616 + 1451438709990827401) * 18446744073709551616 + 2189317347151067148) * 18446744073709551616 + 13913807451330714952) * 18446744073709551616 + 15430498227980474374) * 18446744073709551616 + 651390015355101765) * 18446744073709551616 + 3522134120649000485) * 18446744073709551616 + 5220534140676379156) * 18446744073709551616 + 7478449503325133202) * 18446744073709551616 + 3570317806774816876) * 18446744073709551616 + 4127590960790654418) * 18446744073709551616 + 82869085747314249) * 18446744073709551616 + 7079263739749099151) * 18446744073709551616 + 7362056781601950088) * 18446744073709551616 + 5899931054490481782) * 18446744073709551616 + 1844851373235832398) * 18446744073709551616 + 10260074368399614856) * 18446744073709551616 + 14218357028020945780) * 18446744073709551616 + 7926786378026523392) * 18446744073709551616 + 5660285942580119459) * 18446744073709551616 + 5188799468338204356) * 18446744073709551616 + 9540420484768788761) * 18446744073709551616 + 466276919273727906) * 18446744073709551616 + 2524913079635093694) * 18446744073709551616 + 3550065870462943537) * 18446744073709551616 + 1639451599391966689) * 18446744073709551616 + 11394916379701806728) * 18446744073709551616 + 13417283614303989132) * 18446744073709551616 + 17372213696048348229) * 18446744073709551616 + 9449715786002291911) * 18446744073709551616 + 9843236304168542757) * 18446744073709551616 + 10133400979279384388) * 18446744073709551616 + 5005218971201835348) * 18446744073709551616 + 7100109548023906730) * 18446744073709551616 + 2918514056343095520) * 18446744073709551616 + 595743523955855121) * 18446744073709551616 + 5189985841409446681) * 18446744073709551616 + 16296558036913246346) * 18446744073709551616 + 2538980156872226829) * 18446744073709551616 + 1241278845723788364) * 18446744073709551616 + 3531426342397706338) * 18446744073709551616 + 9880950653214532152) * 18446744073709551616 + 14920733869111784388) * 18446744073709551616 + 4842005259296510028) * 18446744073709551616 + 8685381307766973474) * 18446744073709551616 + 2004402041774441058) * 18446744073709551616 + 306245677142044943) * 18446744073709551616 + 5519873166345945872) * 18446744073709551616 + 2391633820377057354) * 18446744073709551616 + 131291585070471457) * 18446744073709551616 + 1046638881705313254) * 18446744073709551616 + 2027160590444921764) * 18446744073709551616 + 16141046225821637016) * 18446744073709551616 + 15351517963486439718) * 18446744073709551616 + 17404758928780802049) * 18446744073709551616 + 610452722228036096) * 18446744073709551616 + 911023750265151516) * 18446744073709551616 + 4589190155944923112) * 18446744073709551616 + 262987792805265473) * 18446744073709551616 + 18194671199716527456) * 18446744073709551616 + 595484623305184079) * 18446744073709551616 + 16141928343381633536) * 18446744073709551616 + 4754535054397427846) * 18446744073709551616 + 12629288881214796170) * 18446744073709551616 + 5306581799188775992) * 18446744073709551616 + 90627247878783010) * 18446744073709551616 + 5548443807865773952) * 18446744073709551616 + 525953595377320068) * 18446744073709551616 + 3997544966140512448) * 18446744073709551616 + 2471561437242796063) * 18446744073709551616 + 7496044251816708096) * 18446744073709551616 + 9505973884583481594) * 18446744073709551616 + 14729695646330532624) * 18446744073709551616 + 2426477094222865984) * 18446744073709551616 + 7102847524944871584) * 18446744073709551616 + 17582117154479744528) * 18446744073709551616 + 296806610053366694) * 18446744073709551616 + 6629600329996573117) * 18446744073709551616 + 1221390543504806181) * 18446744073709551616 + 17294981866797705218) * 18446744073709551616 + 2646991247033582105) * 18446744073709551616 + 4418297893140967240) * 18446744073709551616 + 4364432371542855882) * 18446744073709551616 + 5334622559875916226) * 18446744073709551616 + 1703681221032704224) * 18446744073709551616 + 2034606745416419856) * 18446744073709551616 + 13657455626522171672) * 18446744073709551616 + 16802521538850339403) * 18446744073709551616 + 9445237478481768647) * 18446744073709551616 + 5290712000068076437) * 18446744073709551616 + 1795015457403897402) * 18446744073709551616 + 5414193412906586816) * 18446744073709551616 + 14199366273894343314) * 18446744073709551616 + 6282804914077078924) * 18446744073709551616 + 4649311616520785441) * 18446744073709551616 + 7192545560621263409) * 18446744073709551616 + 4910922960200299669) * 18446744073709551616 + 443728134273507732) * 18446744073709551616 + 2020512360051345152) * 18446744073709551616 + 7152695981607599392) * 18446744073709551616 + 16032876818448335473) * 18446744073709551616 + 9951767734275090438) * 18446744073709551616 + 17294318908832068876) * 18446744073709551616 + 11590647202489906230) * 18446744073709551616 + 9227342617250932202) * 18446744073709551616 + 9822567680559866290) * 18446744073709551616 + 9255135855388655644) * 18446744073709551616 + 3873533400472554856) * 18446744073709551616 + 14197231011512195298) * 18446744073709551616 + 1415485799473375942) * 18446744073709551616 + 2897278096720890384) * 18446744073709551616 + 11090263849553885721) * 18446744073709551616 + 5314964788663559295) * 18446744073709551616 + 2752898190475862020) * 18446744073709551616 + 1182410440558465924) * 18446744073709551616 + 1774906991215214628) * 18446744073709551616 + 9153918324724996008) * 18446744073709551616 + 1156246436496683330) * 18446744073709551616 + 17654578911926083776) * 18446744073709551616 + 1189801462128022684) * 18446744073709551616 + 1208390068902292116) * 18446744073709551616 + 1405485241717008645) * 18446744073709551616 + 10545317642371597072) * 18446744073709551616 + 2384881453176686542) * 18446744073709551616 + 3693926973103472801) * 18446744073709551616 + 596278753611230992) * 18446744073709551616 + 585751978006832776) * 18446744073709551616 + 4482212056472337165) * 18446744073709551616 + 6991808324573083709) * 18446744073709551616 + 8184337915599246345) * 18446744073709551616 + 14257834723747406199) * 18446744073709551616 + 18284381907165236) * 18446744073709551616 + 4737795722627649629) * 18446744073709551616 + 16755548488392919393) * 18446744073709551616 + 8545766125540639599) * 18446744073709551616 + 6071314754466010640) * 18446744073709551616 + 7234619591186716562) * 18446744073709551616 + 9361335272141379694) * 18446744073709551616 + 454352027818944717) * 18446744073709551616 + 5789381336212227093) * 18446744073709551616 + 144689136652304440) * 18446744073709551616 + 9389816386637013120) * 18446744073709551616 + 1589836667212866820) * 18446744073709551616 + 964265002118995724) * 18446744073709551616 + 4642581531447103262) * 18446744073709551616 + 10542095120596443795) * 18446744073709551616 + 4903295889688260827) * 18446744073709551616 + 4661327470957871526) * 18446744073709551616 + 2328800881271015438) * 18446744073709551616 + 3586001210601308225) * 18446744073709551616 + 183592608202571009) * 18446744073709551616 + 10708654762598597192) * 18446744073709551616 + 1180510004107632384) * 18446744073709551616 + 5260710417155509564) * 18446744073709551616 + 17299624382759440580) * 18446744073709551616 + 548368864092135774) * 18446744073709551616 + 9243921215683323424) * 18446744073709551616 + 4382447312975497968) * 18446744073709551616 + 164391235900111426) * 18446744073709551616 + 79201119144279939) * 18446744073709551616 + 2035646462537761808) * 18446744073709551616 + 631638653282798617) * 18446744073709551616 + 5317075850720453760) * 18446744073709551616 + 660973558538695048) * 18446744073709551616 + 1030306750915584695) * 18446744073709551616 + 41093252819894378) * 18446744073709551616 + 8746035801680517968) * 18446744073709551616 + 15423316223226213443) * 18446744073709551616 + 16961050906659714386) * 18446744073709551616 + 6374359469749637150) * 18446744073709551616 + 5822462555251363377) * 18446744073709551616 + 14121734417719054505) * 18446744073709551616 + 9232518913616937004) * 18446744073709551616 + 2285591149974521160) * 18446744073709551616 + 3585980210358176064) * 18446744073709551616 + 18057306382900739396) * 18446744073709551616 + 10816953108198900742) * 18446744073709551616 + 14858751523461094028) * 18446744073709551616 + 8694417026581532991) * 18446744073709551616 + 3686789138298541065) * 18446744073709551616 + 9602801421922206200) * 18446744073709551616 + 9268593026504986452) * 18446744073709551616 + 4537275604555205248) * 18446744073709551616 + 146325848611094849) * 18446744073709551616 + 5728650129954067395) * 18446744073709551616 + 2035267663593410063) * 18446744073709551616 + 5558998163100230682) * 18446744073709551616 + 8167854586531821693) * 18446744073709551616 + 2316607797838798852) * 18446744073709551616 + 1113838297810060131) * 18446744073709551616 + 198525071822262904) * 18446744073709551616 + 5998812561134853928) * 18446744073709551616 + 14342385923198076227) * 18446744073709551616 + 16384730898491308108) * 18446744073709551616 + 12717046320718779422) * 18446744073709551616 + 1733052839074709285) * 18446744073709551616 + 278767712503933175) * 18446744073709551616 + 1325319469680931622) * 18446744073709551616 + 11444083500257642322) * 18446744073709551616 + 3648957044293602384) * 18446744073709551616 + 15600641004004321648) * 18446744073709551616 + 585118633523463429) * 18446744073709551616 + 3184541739740424960) * 18446744073709551616 + 6986601037348747325) * 18446744073709551616 + 3789247410418320489) * 18446744073709551616 + 14376671584827535690) * 18446744073709551616 + 10119857194678231065) * 18446744073709551616 + 3103028637735258800) * 18446744073709551616 + 146261658156335329) * 18446744073709551616 + 16681404434863389103) * 18446744073709551616 + 5200144676482504202) * 18446744073709551616 + 11818438925482183314) * 18446744073709551616 + 9359800405352160377) * 18446744073709551616 + 665754791487353420) * 18446744073709551616 + 10310188185973556163) * 18446744073709551616 + 1786206170242039824) * 18446744073709551616 + 8650381597240991227) * 18446744073709551616 + 1301193705755166019) * 18446744073709551616 + 13646542214925446732) * 18446744073709551616 + 4645114699032136222) * 18446744073709551616 + 798560939476999220) * 18446744073709551616 + 270377064144376047) * 18446744073709551616 + 10545309395682283930) * 18446744073709551616 + 11342541124169582358) * 18446744073709551616 + 3549785395403075920) * 18446744073709551616 + 17228679208893430643) * 18446744073709551616 + 1161261082571465351) * 18446744073709551616 + 6224893580421487872) * 18446744073709551616 + 4678767946389604411) * 18446744073709551616 + 8403186122096564522) * 18446744073709551616 + 9757774836037968345) * 18446744073709551616 + 11007057681104383032) * 18446744073709551616 + 4252689001482440376) * 18446744073709551616 + 14386566919189442953) * 18446744073709551616 + 15391193471302530339) * 18446744073709551616 + 2682598958209962894) * 18446744073709551616 + 8991442214580362802) * 18446744073709551616 + 90930302730154100) * 18446744073709551616 + 7367952500497066186) * 18446744073709551616 + 1050582292037370507) * 18446744073709551616 + 63564575934957160) * 18446744073709551616 + 8395624748496327688) * 18446744073709551616 + 508511775642759827) * 18446744073709551616 + 9878823100366776582) * 18446744073709551616 + 12714791170518027805) * 18446744073709551616 + 1839736426756247601) * 18446744073709551616 + 4794363904581787880) * 18446744073709551616 + 468462185211361576) * 18446744073709551616 + 2086026507660396344) * 18446744073709551616 + 7062659172084714576) * 18446744073709551616 + 15510568988371462112) * 18446744073709551616 + 582064718498760967) * 18446744073709551616 + 2491619217678387237) * 18446744073709551616 + 44556954710389799) * 18446744073709551616 + 9445196003088887913) * 18446744073709551616 + 9741958910556873163) * 18446744073709551616 + 10119840832295186248) * 18446744073709551616 + 4126190184948371016) * 18446744073709551616 + 7171127200275600001) * 18446744073709551616 + 14425276875457327558) * 18446744073709551616 + 2320956514273643150) * 18446744073709551616 + 1730445590237776714) * 18446744073709551616 + 4739234799884742769) * 18446744073709551616 + 450422029747499213) * 18446744073709551616 + 706048671760089985) * 18446744073709551616 + 8800525311165947560) * 18446744073709551616 + 8109070008202304536) * 18446744073709551616 + 14775756238692230403) * 18446744073709551616 + 9027854315531329536) * 18446744073709551616 + 4209356401022081563) * 18446744073709551616 + 17623726589991102564) * 18446744073709551616 + 16391978159603015902) * 18446744073709551616 + 13850942176323088788) * 18446744073709551616 + 11155632940057364180) * 18446744073709551616 + 3644354485800209488) * 18446744073709551616 + 16032905302082663808) * 18446744073709551616 + 296051795296543366) * 18446744073709551616 + 17294547593957321600) * 18446744073709551616 + 2367780974934305077) * 18446744073709551616 + 7028460617770830853) * 18446744073709551616 + 2805180800440484283) * 18446744073709551616 + 1810690318500008528) * 18446744073709551616 + 3978827035107806661) * 18446744073709551616 + 2857217934552799849) * 18446744073709551616 + 13118146616537803395) * 18446744073709551616 + 1456615552338364237) * 18446744073709551616 + 12999964509362937856) * 18446744073709551616 + 16838396197896233069) * 18446744073709551616 + 5711750239457329743) * 18446744073709551616 + 5592667573149029221) * 18446744073709551616 + 3605608794997442170) * 18446744073709551616 + 7801106699549021576) * 18446744073709551616 + 1390908632425300259) * 18446744073709551616 + 6557313279892445056) * 18446744073709551616 + 5794901439863172122) * 18446744073709551616 + 16200307043784373541) * 18446744073709551616 + 241358340081657045) * 18446744073709551616 + 15166552107386229150) * 18446744073709551616 + 11142122139015521956) * 18446744073709551616 + 275648880443690192) * 18446744073709551616 + 13691031281897845377) * 18446744073709551616 + 11103545759615731974) * 18446744073709551616 + 5635132289353623741) * 18446744073709551616 + 2359112390767362100) * 18446744073709551616 + 12800382016974301578) * 18446744073709551616 + 9677273264337060239) * 18446744073709551616 + 10146814745855518292) * 18446744073709551616 + 3810929399223356320) * 18446744073709551616 + 362153791010052425) * 18446744073709551616 + 9082723307223541443) * 18446744073709551616 + 2967785886113072909) * 18446744073709551616 + 4461525966220616730) * 18446744073709551616 + 112054737779982441) * 18446744073709551616 + 14939620434039474186) * 18446744073709551616 + 892953000031765272) * 18446744073709551616 + 3603283827461835904) * 18446744073709551616 + 6612186078690941450) * 18446744073709551616 + 5407931208664114178) * 18446744073709551616 + 18028192357661332300) * 18446744073709551616 + 12133439790590727194) * 18446744073709551616 + 7138219893757192243) * 18446744073709551616 + 4817445607395885238) * 18446744073709551616 + 9685106800914072726) * 18446744073709551616 + 1846915979511596530) * 18446744073709551616 + 7062445869779696976) * 18446744073709551616 + 14035020025579451523) * 18446744073709551616 + 1880341698899609222) * 18446744073709551616 + 10232674536237663372) * 18446744073709551616 + 15038645401050044468) * 18446744073709551616 + 4836894696838799464) * 18446744073709551616 + 404764603914969475) * 18446744073709551616 + 11025008727905808976) * 18446744073709551616 + 3749143445509065752) * 18446744073709551616 + 14305004935106736801) * 18446744073709551616 + 11464177564372195648) * 18446744073709551616 + 2895886690453817868) * 18446744073709551616 + 18323605395098224641) * 18446744073709551616 + 4720068181094328423) * 18446744073709551616 + 14939618722595612877) * 18446744073709551616 + 865016607659999999) * 18446744073709551616 + 5332650742748515432) * 18446744073709551616 + 7359783579906480513) * 18446744073709551616 + 10379939975246918658) * 18446744073709551616 + 13835517232804842438) * 18446744073709551616 + 7518724566190072853) * 18446744073709551616 + 17296651530019435619) * 18446744073709551616 + 14064206867190554827) * 18446744073709551616 + 5073401188174772522) * 18446744073709551616 + 1828686895505540724) * 18446744073709551616 + 17672892402313304320) * 18446744073709551616 + 14863761576665557904) * 18446744073709551616 + 1880755948518663813) * 18446744073709551616 + 8071157759585901440) * 18446744073709551616 + 11587008299257771059) * 18446744073709551616 + 4946102105498504489) * 18446744073709551616 + 389617731554156955) * 18446744073709551616 + 3553529497818366004) * 18446744073709551616 + 3700032659449253069) * 18446744073709551616 + 9729574417103657585) * 18446744073709551616 + 10956458320915096931) * 18446744073709551616 + 4481030545252813322) * 18446744073709551616 + 13260010562814947609) * 18446744073709551616 + 16237165990990614629) * 18446744073709551616 + 16375135180858946517) * 18446744073709551616 + 915894312698675882) * 18446744073709551616 + 63496354672576176) * 18446744073709551616 + 6133946885328868672) * 18446744073709551616 + 14559180919345955715) * 18446744073709551616 + 2103824837706301452) * 18446744073709551616 + 4635579678258080281) * 18446744073709551616 + 4671653745120332801) * 18446744073709551616 + 14062289319642341545) * 18446744073709551616 + 4627556808560099732) * 18446744073709551616 + 1816239331170780728) * 18446744073709551616 + 7193113035286747264) * 18446744073709551616 + 12161496226188765728) * 18446744073709551616 + 1015889714240055557) * 18446744073709551616 + 4756297242923602365) * 18446744073709551616 + 2360948952859155506) * 18446744073709551616 + 2642513954198944771) * 18446744073709551616 + 9663146462637801872) * 18446744073709551616 + 14501810807423329853) * 18446744073709551616 + 3513685209432853629) * 18446744073709551616 + 16899261469686372833) * 18446744073709551616 + 5332385955797029472) * 18446744073709551616 + 2896334801615442188) * 18446744073709551616 + 7892283694090754354) * 18446744073709551616 + 5873143651937057888) * 18446744073709551616 + 2747250205133148170) * 18446744073709551616 + 891124101705646869) * 18446744073709551616 + 7068833033138526322) * 18446744073709551616 + 7083098097397635202) * 18446744073709551616 + 5750038061523964723) * 18446744073709551616 + 957412420655039174) * 18446744073709551616 + 9683094612500126616) * 18446744073709551616 + 4669331335962561585) * 18446744073709551616 + 4796616046687375553) * 18446744073709551616 + 2202366197312847886) * 18446744073709551616 + 1734327904168642050) * 18446744073709551616 + 7242507389889431872) * 18446744073709551616 + 13823922552144932832) * 18446744073709551616 + 619220278638044805) * 18446744073709551616 + 18042689472369360165) * 18446744073709551616 + 5809234949255546919) * 18446744073709551616 + 10599810940269227402) * 18446744073709551616 + 9578648168738431357) * 18446744073709551616 + 5278428076501279528) * 18446744073709551616 + 2828704867228453536) * 18446744073709551616 + 7387564700540422497) * 18446744073709551616 + 8221642964423694470) * 18446744073709551616 + 2318053749768637706) * 18446744073709551616 + 2045976683810584698) * 18446744073709551616 + 11636049440049363028) * 18446744073709551616 + 13846369163479013586) * 18446744073709551616 + 852418954789077669) * 18446744073709551616 + 90473422213678696) * 18446744073709551616 + 6805590148707129113) * 18446744073709551616 + 10325457378778440194) * 18446744073709551616 + 13049647563002651014) * 18446744073709551616 + 5498652239612452375) * 18446744073709551616 + 10382215992209419828) * 18446744073709551616 + 9411117639118168252) * 18446744073709551616 + 5077911934962606100) * 18446744073709551616 + 1632785806991459752) * 18446744073709551616 + 7242516187589020816) * 18446744073709551616 + 13528928032484503257) * 18446744073709551616 + 2888886597956454853) * 18446744073709551616 + 14151386258645017368) * 18446744073709551616 + 14461212611439700265) * 18446744073709551616 + 5878345132285864965) * 18446744073709551616 + 2725804855204159860) * 18446744073709551616 + 3553542718801215528) * 18446744073709551616 + 3347903055043627924) * 18446744073709551616 + 7099188147584958529) * 18446744073709551616 + 8077523298640485522) * 18446744073709551616 + 5777616541274229515) * 18446744073709551616 + 9568396313438111794) * 18446744073709551616 + 1253013315233005659) * 18446744073709551616 + 16362750625589792781) * 18446744073709551616 + 725084783826207454) * 18446744073709551616 + 8802688704980654214) * 18446744073709551616 + 6587709820229162699) * 18446744073709551616 + 1012008955090461682) * 18446744073709551616 + 15434321265456624908) * 18446744073709551616 + 4781246242789368214) * 18446744073709551616 + 9858321586801974835) * 18446744073709551616 + 3660891006545194163) * 18446744073709551616 + 444265795324481569) * 18446744073709551616 + 10808656469906875762) * 18446744073709551616 + 230438951008632992) * 18446744073709551616 + 11745447547019864000) * 18446744073709551616 + 329791924458875525) * 18446744073709551616 + 10589232419800434688) * 18446744073709551616 + 11579261037167260716) * 18446744073709551616 + 7138229392702617605) * 18446744073709551616 + 2659376141616431431) * 18446744073709551616 + 923432694478040120) * 18446744073709551616 + 3180403445992147508) * 18446744073709551616 + 7279228983944747489) * 18446744073709551616 + 6197129765247276387) * 18446744073709551616 + 3759362334568484106) * 18446744073709551616 + 17720122438387415834) * 18446744073709551616 + 4709934806933196887) * 18446744073709551616 + 2758501576608170006) * 18446744073709551616 + 782507605387182773) * 18446744073709551616 + 7044010405813603402) * 18446744073709551616 + 6216691704983393664) * 18446744073709551616 + 14936958266932736802) * 18446744073709551616 + 12472896558762339008) * 18446744073709551616 + 10688519892020238612) * 18446744073709551616 + 6342908771920335092) * 18446744073709551616 + 5955863315768216745) * 18446744073709551616 + 5944281506320626838) * 18446744073709551616 + 1518153748886054208) * 18446744073709551616 + 7111921795335133316) * 18446744073709551616 + 12055081029992655281) * 18446744073709551616 + 11499045317981267173) * 18446744073709551616 + 3472753149705014028) * 18446744073709551616 + 6099358409339978537) * 18446744073709551616 + 3467653584500966406) * 18446744073709551616 + 369298135371036999) * 18446744073709551616 + 10312594708596296) * 18446744073709551616 + 2932294244428548644) * 18446744073709551616 + 577885733374104193) * 18446744073709551616 + 4841616582796923011) * 18446744073709551616 + 4406826790393267466) * 18446744073709551616 + 290945070416428801) * 18446744073709551616 + 5277937978168053839) * 18446744073709551616 + 9676027443153196180) * 18446744073709551616 + 713124571290665591) * 18446744073709551616 + 1905369044184024696) * 18446744073709551616 + 5657420700798751635) * 18446744073709551616 + 15062764377170653506) * 18446744073709551616 + 7724132100169833094) * 18446744073709551616 + 7659078238867857427) * 18446744073709551616 + 5354860552634294324) * 18446744073709551616 + 175669424555861143) * 18446744073709551616 + 5055373608074215828) * 18446744073709551616 + 10581423970138490046) * 18446744073709551616 + 3644074110326607200) * 18446744073709551616 + 11206761596387403153) * 18446744073709551616 + 9949412872303960708) * 18446744073709551616 + 15200847636891511704) * 18446744073709551616 + 9267034366446621734) * 18446744073709551616 + 11860813788255717767) * 18446744073709551616 + 336751834625081651) * 18446744073709551616 + 13641572177610055740) * 18446744073709551616 + 2757518069941406089) * 18446744073709551616 + 9729114623661079201) * 18446744073709551616 + 3439941525552777961) * 18446744073709551616 + 4622211231240523785) * 18446744073709551616 + 8126328498970319482) * 18446744073709551616 + 4696297151553890378) * 18446744073709551616 + 17460496875803286481) * 18446744073709551616 + 672701574846562899) * 18446744073709551616 + 10556764085009268864) * 18446744073709551616 + 5336560108533060160) * 18446744073709551616 + 15224762036315501202) * 18446744073709551616 + 151047774262819008) * 18446744073709551616 + 4190951378813715473) * 18446744073709551616 + 13370352920751806515) * 18446744073709551616 + 4747076895898616884) * 18446744073709551616 + 4616267284839666058) * 18446744073709551616 + 1139431903536063120) * 18446744073709551616 + 85797092430882048) * 18446744073709551616 + 9097467135919201760) * 18446744073709551616 + 1047702658183069954) * 18446744073709551616 + 10246835067146534924) * 18446744073709551616 + 5798173655706252575) * 18446744073709551616 + 17514515306247670056) * 18446744073709551616 + 2593108846762371234) * 18446744073709551616 + 11001224667226057025) * 18446744073709551616 + 2293623100615231781) * 18446744073709551616 + 10017294831372047009) * 18446744073709551616 + 2611331945975527200) * 18446744073709551616 + 2964600044447597065) * 18446744073709551616 + 2047348066890157848) * 18446744073709551616 + 11591140040381572633) * 18446744073709551616 + 9225659989724346375) * 18446744073709551616 + 4938199609563447878) * 18446744073709551616 + 1930088813816923688) * 18446744073709551616 + 3936190199231713376) * 18446744073709551616 + 14197263589357781296) * 18446744073709551616 + 14555705613118378270) * 18446744073709551616 + 9818730272146950674) * 18446744073709551616 + 1734104436074233857) * 18446744073709551616 + 3515341263833989264) * 18446744073709551616 + 5525995522149843372) * 18446744073709551616 + 970537027944718736) * 18446744073709551616 + 36661126282430784) * 18446744073709551616 + 10401186794005930369) * 18446744073709551616 + 10705145121411171234) * 18446744073709551616 + 4035560372361568141) * 18446744073709551616 + 6957960957614897187) * 18446744073709551616 + 14165527582669859845) * 18446744073709551616 + 7159036555271641187) * 18446744073709551616 + 9163907616924469) * 18446744073709551616 + 2342305071125629117) * 18446744073709551616 + 10026214276923267784) * 18446744073709551616 + 15351825839720896675) * 18446744073709551616 + 1451047081971224520) * 18446744073709551616 + 10486390126522009393) * 18446744073709551616 + 75167959597077027) * 18446744073709551616 + 4836603017044566213) * 18446744073709551616 + 640644075455070775) * 18446744073709551616 + 1918766539675467810) * 18446744073709551616 + 1756412802779222442) * 18446744073709551616 + 5550828538860930450) * 18446744073709551616 + 3747461991295632064) * 18446744073709551616 + 2456784000277124232) * 18446744073709551616 + 5820694729511429633) * 18446744073709551616 + 2464193029254233223) * 18446744073709551616 + 15596036729270645159) * 18446744073709551616 + 10423807590325887538) * 18446744073709551616 + 3598667579828210768) * 18446744073709551616 + 10106119646267319033) * 18446744073709551616 + 2887215371372562180) * 18446744073709551616 + 5085340256398539009) * 18446744073709551616 + 7240733331954867472) * 18446744073709551616 + 9225771136900968744) * 18446744073709551616 + 312440048677087363) * 18446744073709551616 + 9242564562346397524) * 18446744073709551616 + 2492641294783300632) * 18446744073709551616 + 153538004909599457) * 18446744073709551616 + 1415652597958722720) * 18446744073709551616 + 2961697359549432898) * 18446744073709551616 + 17294108757097325410) * 18446744073709551616 + 15062303060158468640) * 18446744073709551616 + 9447720450446660756) * 18446744073709551616 + 5225945799736996383) * 18446744073709551616 + 7043927343491712670) * 18446744073709551616 + 3738877270812493848) * 18446744073709551616 + 14358294071833527474) * 18446744073709551616 + 2110324052687354816) * 18446744073709551616 + 11111119277378242693) * 18446744073709551616 + 14412091036413405186) * 18446744073709551616 + 10453137211057521710) * 18446744073709551616 + 4577607620335524) * 18446744073709551616 + 907483314628206958) * 18446744073709551616 + 36618250154999972) * 18446744073709551616 + 4881966054971083616) * 18446744073709551616 + 292933361185712259) * 18446744073709551616 + 16484760219491568049) * 18446744073709551616 + 2343165365593061409) * 18446744073709551616 + 330469355588830211) * 18446744073709551616 + 9515705796696057980) * 18446744073709551616 + 1775593958609570112) * 18446744073709551616 + 1685219855802450640) * 18446744073709551616 + 14123829621236308584) * 18446744073709551616 + 13406217926427034086) * 18446744073709551616 + 4620942918685346376) * 18446744073709551616 + 3775038364361821306) * 18446744073709551616 + 11602887961678854678) * 18446744073709551616 + 2527681176052713869) * 18446744073709551616 + 415568271189856432) * 18446744073709551616 + 1774620617618638394) * 18446744073709551616 + 1577126424213983283) * 18446744073709551616 + 1011081386005247218) * 18446744073709551616 + 295364795928161158) * 18446744073709551616 + 2900423790992497167) * 18446744073709551616 + 6455423707046304354) * 18446744073709551616 + 143686519009879083) * 18446744073709551616 + 882776236421972366) * 18446744073709551616 + 9608646443231773650) * 18446744073709551616 + 3860147940814457972) * 18446744073709551616 + 3064180769240451731) * 18446744073709551616 + 1157416340487293443) * 18446744073709551616 + 15016392474480890904) * 18446744073709551616 + 9259189994663386378) * 18446744073709551616 + 8181368378720875717) * 18446744073709551616 + 2399400462144041134) * 18446744073709551616 + 897387607051953705) * 18446744073709551616 + 739452423542491056) * 18446744073709551616 + 14124045112362545576) * 18446744073709551616 + 17697035841640087395) * 18446744073709551616 + 3827867906789655813) * 18446744073709551616 + 6342057786733623577) * 18446744073709551616 + 12176058443115145258) * 18446744073709551616 + 11537130649765757320) * 18446744073709551616 + 382917035915690479) * 18446744073709551616 + 1821977681530716216) * 18446744073709551616 + 4536633489623617451) * 18446744073709551616 + 1533424585085993857) * 18446744073709551616 + 17458987875704273938) * 18446744073709551616 + 6350888396456568463) * 18446744073709551616 + 7549446105671527526) * 18446744073709551616 + 4750790461274771539) * 18446744073709551616 + 454931274069358888) * 18446744073709551616 + 1104249731099993040) * 18446744073709551616 + 14087623679616975188) * 18446744073709551616 + 8755158464744398401) * 18446744073709551616 + 11100891817609578146) * 18446744073709551616 + 15303795957380970764) * 18446744073709551616 + 8680370008480099612) * 18446744073709551616 + 9553838269067051205) * 18446744073709551616 + 7136061849039079604) * 18446744073709551616 + 10988849363139981140) * 18446744073709551616 + 2171626235661649796) * 18446744073709551616 + 7684073567342303392) * 18446744073709551616 + 8646990965093448678) * 18446744073709551616 + 3827042703979367750) * 18446744073709551616 + 11269451911549506818) * 18446744073709551616 + 13902190731583300664) * 18446744073709551616 + 12190147304334504328) * 18446744073709551616 + 268073870085390811) * 18446744073709551616 + 10556693870411846232) * 18446744073709551616 + 3793778117379984409) * 18446744073709551616 + 9927579290517004801) * 18446744073709551616 + 6060279903045580416) * 18446744073709551616 + 2466572132005646350) * 18446744073709551616 + 14471550460531755057) * 18446744073709551616 + 4678114735368266868) * 18446744073709551616 + 1321863266697048462) * 18446744073709551616 + 10022977597254336982) * 18446744073709551616 + 81580676996372608) * 18446744073709551616 + 8468590510979225121) * 18446744073709551616 + 9946006282451626019) * 18446744073709551616 + 11282292888411105804) * 18446744073709551616 + 8383527844451455517) * 18446744073709551616 + 4228333128177370411) * 18446744073709551616 + 4873059044136980711) * 18446744073709551616 + 2663991108218971689) * 18446744073709551616 + 1739254269330589000) * 18446744073709551616 + 7728687348204765608) * 18446744073709551616 + 16573475819993446720) * 18446744073709551616 + 1881547143798625287) * 18446744073709551616 + 2128482492644181345) * 18446744073709551616 + 14475185892811906615) * 18446744073709551616 + 5065171974788841868) * 18446744073709551616 + 14292390171212124511) * 18446744073709551616 + 3531007432345634364) * 18446744073709551616 + 4062333846105198088) * 18446744073709551616 + 992762270297490065) * 18446744073709551616 + 13691216501727325964) * 18446744073709551616 + 12265384398254351500) * 18446744073709551616 + 12162610504975632901) * 18446744073709551616 + 9317950242215184494) * 18446744073709551616 + 10545239165331129114) * 18446744073709551616 + 10059220805824807790) * 18446744073709551616 + 3693433389260308600) * 18446744073709551616 + 7872327567348603703) * 18446744073709551616 + 11821264641471071235) * 18446744073709551616 + 6787788386859530508) * 18446744073709551616 + 5779948064790359066) * 18446744073709551616 + 17519157107239535812) * 18446744073709551616 + 242127311042355414) * 18446744073709551616 + 912038574058463248) * 18446744073709551616 + 1921111303390496417) * 18446744073709551616 + 9935871809610473928) * 18446744073709551616 + 15181881085754487913) * 18446744073709551616 + 5411678152743865542) * 18446744073709551616 + 9306023694176460338) * 18446744073709551616 + 8705063545740226099) * 18446744073709551616 + 7364258003912804745) * 18446744073709551616 + 14294641422410846614) * 18446744073709551616 + 3531044815810922134) * 18446744073709551616 + 3630806305668172848) * 18446744073709551616 + 14395215677642387889) * 18446744073709551616 + 8077391437975540672) * 18446744073709551616 + 11255093783739500806) * 18446744073709551616 + 13259730086300688116) * 18446744073709551616 + 4723795147905912931) * 18446744073709551616 + 1338186367533360286) * 18446744073709551616 + 10108979201331004174) * 18446744073709551616 + 7062073135457275088) * 18446744073709551616 + 6919275257779525345) * 18446744073709551616 + 9946885969042123651) * 18446744073709551616 + 501097486377599128) * 18446744073709551616 + 15303245089525344534) * 18446744073709551616 + 15208669070645130347) * 18446744073709551616 + 213978231984488637) * 18446744073709551616 + 924467480006427412) * 18446744073709551616 + 1499748182660711252) * 18446744073709551616 + 253027680683194912) * 18446744073709551616 + 13449068300926725734) * 18446744073709551616 + 6203465636560605061) * 18446744073709551616 + 13890969176702545457) * 18446744073709551616 + 5816003748790973466) * 18446744073709551616 + 9448003574757548042) * 18446744073709551616 + 9632078937884791145) * 18446744073709551616 + 10556635650115360918) * 18446744073709551616 + 3228017801014545185) * 18446744073709551616 + 10648071690560758641) * 18446744073709551616 + 7003546777630824396) * 18446744073709551616 + 4623335679498135434) * 18446744073709551616 + 16722645451322603011) * 18446744073709551616 + 3556155923808414806) * 18446744073709551616 + 2639156588766913700) * 18446744073709551616 + 9991885882407617190) * 18446744073709551616 + 3733855831929162832) * 18446744073709551616 + 4125466763854943472) * 18446744073709551616 + 1047773029107761634) * 18446744073709551616 + 10952914045077855525) * 18446744073709551616 + 5783620828365272084) * 18446744073709551616 + 6424395839221065002) * 18446744073709551616 + 9390166581133314182) * 18446744073709551616 + 11024880110139220788) * 18446744073709551616 + 1488773972565165280) * 18446744073709551616 + 14484165959988805952) * 18446744073709551616 + 11831238030225058022) * 18446744073709551616 + 4617422857924300035) * 18446744073709551616 + 13548237719397796402) * 18446744073709551616 + 33509611087247399) * 18446744073709551616 + 14504145329173641803) * 18446744073709551616 + 316597922485764343) * 18446744073709551616 + 3530952455020946624) * 18446744073709551616 + 2913653123000699369) * 18446744073709551616 + 10521543865801638529) * 18446744073709551616 + 4790317765691983302) * 18446744073709551616 + 5917381451318300170) * 18446744073709551616 + 169171894849897012) * 18446744073709551616 + 64178084077989967) * 18446744073709551616 + 11862525026808087723) * 18446744073709551616 + 676194723364946514) * 18446744073709551616 + 10574798481691184388) * 18446744073709551616 + 4613515737361026608) * 18446744073709551616 + 1876264453052713474) * 18446744073709551616 + 8139395647143451453) * 18446744073709551616 + 1462929392820178707) * 18446744073709551616 + 3685503128364696775) * 18446744073709551616 + 16312145676281643154) * 18446744073709551616 + 10177089550588044099) * 18446744073709551616 + 1283982778073695228) * 18446744073709551616 + 7386453356513073312) * 18446744073709551616 + 8142684373032904114) * 18446744073709551616 + 6058119034079121155) * 18446744073709551616 + 17899136439296273226) * 18446744073709551616 + 11571195706748600348) * 18446744073709551616 + 14656359547576525) * 18446744073709551616 + 4885388005168283945) * 18446744073709551616 + 5377436600923293288) * 18446744073709551616 + 2672143188300531865) * 18446744073709551616 + 10179239920111596161) * 18446744073709551616 + 2738338736656893062) * 18446744073709551616 + 7501730513909230088) * 18446744073709551616 + 9912427780954539060) * 18446744073709551616 + 61644809035153480) * 18446744073709551616 + 2641400653612704542) * 18446744073709551616 + 612714963836142138) * 18446744073709551616 + 10754894092569546128) * 18446744073709551616 + 5099904482036421034) * 18446744073709551616 + 12540497260995249922) * 18446744073709551616 + 3343255415097428633) * 18446744073709551616 + 2325278509899325457) * 18446744073709551616 + 2426605158013354088) * 18446744073709551616 + 4764302497149395052) * 18446744073709551616 + 45110370647519824) * 18446744073709551616 + 1208697016592548905) * 18446744073709551616 + 9737365975221160568) * 18446744073709551616 + 9486036850267005097) * 18446744073709551616 + 3679516308880902916) * 18446744073709551616 + 606264123959869465) * 18446744073709551616 + 16753264102327348767) * 18446744073709551616 + 11759760375921760453) * 18446744073709551616 + 242072336660250873) * 18446744073709551616 + 3602996305162283704) * 18446744073709551616 + 2229075173450778537) * 18446744073709551616 + 10539497114715972576) * 18446744073709551616 + 15211260106084990052) * 18446744073709551616 + 11537672829062751623) * 18446744073709551616 + 8290638410968848484) * 18446744073709551616 + 17360024544132783162) * 18446744073709551616 + 5505119506668614416) * 18446744073709551616 + 518146794109649352) * 18446744073709551616 + 3796784186286738672) * 18446744073709551616 + 4055049581085527537) * 18446744073709551616 + 11026765467694162561) * 18446744073709551616 + 13259988026313436416) * 18446744073709551616 + 15867941144370358541) * 18446744073709551616 + 8076087384879617027) * 18446744073709551616 + 4731032030568005730) * 18446744073709551616 + 11012474595320647492) * 18446744073709551616 + 883579113272001200) * 18446744073709551616 + 14123751279671974568) * 18446744073709551616 + 7029173622038600201) * 18446744073709551616 + 3750638235669285442) * 18446744073709551616 + 12133402743101499697) * 18446744073709551616 + 29072462634052118) * 18446744073709551616 + 9665017833339644114) * 18446744073709551616 + 4820088695316103373) * 18446744073709551616 + 3659275958947187776) * 18446744073709551616 + 1838383496160740947) * 18446744073709551616 + 15349153637692617488) * 18446744073709551616 + 13193656128506966540) * 18446744073709551616 + 9373897605538582534) * 18446744073709551616 + 4095464314473909029) * 18446744073709551616 + 1208251680134609968) * 18446744073709551616 + 10995002118486361628) * 18446744073709551616 + 430748811236303226) * 18446744073709551616 + 10624198545241908404) * 18446744073709551616 + 3355841528744315777) * 18446744073709551616 + 11927142382037395041) * 18446744073709551616 + 6787294822091741909) * 18446744073709551616 + 8083150476040100363) * 18446744073709551616 + 2534125303719182535) * 18446744073709551616 + 13933683495301914710) * 18446744073709551616 + 14502764136344415311) * 18446744073709551616 + 767342040933352097) * 18446744073709551616 + 9728142453221229144) * 18446744073709551616 + 5944993576787514054) * 18446744073709551616 + 6415416265966454785) * 18446744073709551616 + 7524143457687844888) * 18446744073709551616 + 17874659721965745171) * 18446744073709551616 + 5711699861553023373) * 18446744073709551616 + 4739128353014022221) * 18446744073709551616 + 1821736339461604904) * 18446744073709551616 + 1459196009428681984) * 18446744073709551616 + 15366933293144486544) * 18446744073709551616 + 7212690888310656384) * 18446744073709551616 + 2739208954758601220) * 18446744073709551616 + 17351597491612599857) * 18446744073709551616 + 4636458875711706130) * 18446744073709551616 + 13851390888514797572) * 18446744073709551616 + 313439162588373188) * 18446744073709551616 + 7061725688161242236) * 18446744073709551616 + 488121673835219376) * 18446744073709551616 + 649877978407029216) * 18446744073709551616 + 18042352974965518488) * 18446744073709551616 + 9229501393426131203) * 18446744073709551616 + 3571214663674913795) * 18446744073709551616 + 16226470765630513227) * 18446744073709551616 + 5278259826018913357) * 18446744073709551616 + 663748801018872280) * 18446744073709551616 + 7287068500197180104) * 18446744073709551616 + 3062786467064055040) * 18446744073709551616 + 1369534108628260417) * 18446744073709551616 + 15332118849826885914) * 18446744073709551616 + 20280286088548868) * 18446744073709551616 + 16149636615801716738) * 18446744073709551616 + 160417101972275338) * 18446744073709551616 + 1839784273748117032) * 18446744073709551616 + 576492648341799096) * 18446744073709551616 + 144733850215838784) * 18446744073709551616 + 9958030769539783436) * 18446744073709551616 + 4616509962628213892) * 18446744073709551616 + 4095463214964345395) * 18446744073709551616 + 4648867791355552777) * 18446744073709551616 + 4629155471771656196) * 18446744073709551616 + 294022886980190464) * 18446744073709551616 + 14190982486208491748) * 18446744073709551616 + 2258678425156782004) * 18446744073709551616 + 11926607469614540384) * 18446744073709551616 + 17335147126453189389) * 18446744073709551616 + 4331696026902804231) * 18446744073709551616 + 3574032196584974434) * 18446744073709551616 + 9270665263123118137) * 18446744073709551616 + 48430739397836819) * 18446744073709551616 + 157635335625507270) * 18446744073709551616 + 12358124717162312400) * 18446744073709551616 + 3970301420774886790) * 18446744073709551616 + 4469456606665477377) * 18446744073709551616 + 5506601030161277464) * 18446744073709551616 + 17874941350961883149) * 18446744073709551616 + 2331182904463538180) * 18446744073709551616 + 9338858282013753444) * 18446744073709551616 + 7095475849940998258) * 18446744073709551616 + 877137622121022072) * 18446744073709551616 + 14826105487889936704) * 18446744073709551616 + 6918224123020449664) * 18446744073709551616 + 7929607709916137858) * 18446744073709551616 + 15949218161375621829) * 18446744073709551616 + 5789485383094951948) * 18446744073709551616 + 5094145962570764710) * 18446744073709551616 + 9412745603007553700) * 18446744073709551616 + 3548899182291487988) * 18446744073709551616 + 1442930933036745961) * 18446744073709551616 + 2919014891420486112) * 18446744073709551616 + 10864002034639054000) * 18446744073709551616 + 16145981486970325764) * 18446744073709551616 + 7141444749092786372) * 18446744073709551616 + 2343668409341474848) * 18446744073709551616 + 10172523278124966707) * 18446744073709551616 + 279667937550778608) * 18446744073709551616 + 7160853361690548384) * 18446744073709551616 + 2053984512070911765) * 18446744073709551616 + 6702335558228891328) * 18446744073709551616 + 15414379416009061242) * 18446744073709551616 + 2312907835484976134) * 18446744073709551616 + 456837130514166162) * 18446744073709551616 + 50885811933278251) * 18446744073709551616 + 3598399297307692096) * 18446744073709551616 + 361232461174898992) * 18446744073709551616 + 15042185929282827088) * 18446744073709551616 + 2529228660826966086) * 18446744073709551616 + 2883429833255757952) * 18446744073709551616 + 17623711746631940292) * 18446744073709551616 + 12689843886889164806) * 18446744073709551616 + 5088507941653410203) * 18446744073709551616 + 9273136759177551912) * 18446744073709551616 + 3553361102480427332) * 18446744073709551616 + 316553804479660278) * 18446744073709551616 + 2702286281466283776) * 18446744073709551616 + 1744282886176507148) * 18446744073709551616 + 15853311042215160064) * 18446744073709551616 + 8181492620023829513) * 18446744073709551616 + 16143156643931154433) * 18446744073709551616 + 21392373376352383) 18 6 13 11 1 7
def s41Data : (Nat → Nat × Nat) := fun i => decodeNode 11 24 (((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((((110146552197 * 18446744073709551616 + 1952738255887996441) * 18446744073709551616 + 9589572376731927765) * 18446744073709551616 + 109407324970287492) * 18446744073709551616 + 12401229567449401089) * 18446744073709551616 + 16465777357918159999) * 18446744073709551616 + 1865754897316405732) * 18446744073709551616 + 8942324204070796129) * 18446744073709551616 + 14157427599491519609) * 18446744073709551616 + 3595130346166235524) * 18446744073709551616 + 8510119342562899041) * 18446744073709551616 + 14155738749533787251) * 18446744073709551616 + 1849980099436419236) * 18446744073709551616 + 8300455660286669409) * 18446744073709551616 + 14155175799546774641) * 18446744073709551616 + 66552656682811620) * 18446744073709551616 + 8025947172082314496) * 18446744073709551616 + 16459867070246519916) * 18446744073709551616 + 145359155633932644) * 18446744073709551616 + 7573027525180549473) * 18446744073709551616 + 16457843556279747675) * 18446744073709551616 + 109303556943708548) * 18446744073709551616 + 5792126419113101873) * 18446744073709551616 + 309086618323534922) * 18446744073709551616 + 1865681128026092004) * 18446744073709551616 + 2522548079943748608) * 18446744073709551616 + 9509968006034285544) * 18446744073709551616 + 3594970031669837955) * 18446744073709551616 + 15492633211286308961) * 18446744073709551616 + 14107606525648954309) * 18446744073709551616 + 5324315006114941507) * 18446744073709551616 + 12991059410490208122) * 18446744073709551616 + 2571099930345694126) * 18446744073709551616 + 3531858166774843875) * 18446744073709551616 + 12466108544558803505) * 18446744073709551616 + 16404697971323167630) * 18446744073709551616 + 7053616892907499843) * 18446744073709551616 + 7593706032606701312) * 18446744073709551616 + 9467720368668099416) * 18446744073709551616 + 1865387972332689891) * 18446744073709551616 + 3126134875032327753) * 18446744073709551616 + 11751433093759238929) * 18446744073709551616 + 8809903207742405155) * 18446744073709551616 + 964266257484549145) * 18446744073709551616 + 4830955588118266634) * 18446744073709551616 + 1901373471783977091) * 18446744073709551616 + 682896808111966074) * 18446744073709551616 + 4829092327865795315) * 18446744073709551616 + 90900344684962370) * 18446744073709551616 + 16594149334258475546) * 18446744073709551616 + 4818088140180923100) * 18446744073709551616 + 8800836325081684194) * 18446744073709551616 + 15564971200242439424) * 18446744073709551616 + 9427575684980654804) * 18446744073709551616 + 93119841108779586) * 18446744073709551616 + 15211262688182325530) * 18446744073709551616 + 7120219197939466960) * 18446744073709551616 + 5351067223514356322) * 18446744073709551616 + 14878242580180683825) * 18446744073709551616 + 201670510585176768) * 18446744073709551616 + 1865263727511364162) * 18446744073709551616 + 13482056244141406306) * 18446744073709551616 + 4805985402680386224) * 18446744073709551616 + 7044386596395692330) * 18446744073709551616 + 12695931779884953601) * 18446744073709551616 + 9416210857240666796) * 18446744073709551616 + 7080410001082876386) * 18446744073709551616 + 12329134674715781730) * 18446744073709551616 + 4802810012910043814) * 18446744073709551616 + 8800777054529466786) * 18446744073709551616 + 11700988042761380121) * 18446744073709551616 + 9412860095361589918) * 18446744073709551616 + 5287962638857155138) * 18446744073709551616 + 11326978140487719193) * 18446744073709551616 + 11716530194583478936) * 18446744073709551616 + 3599106289836759370) * 18446744073709551616 + 10959688467749181185) * 18446744073709551616 + 4798438216955421334) * 18446744073709551616 + 3531549988491780674) * 18446744073709551616 + 10757483869694497633) * 18446744073709551616 + 14020630752659581587) * 18446744073709551616 + 3531546798001953266) * 18446744073709551616 + 10592539524343698017) * 18446744073709551616 + 14020349655624817298) * 18446744073709551616 + 5290201556184084922) * 18446744073709551616 + 10534370956080222769) * 18446744073709551616 + 4220489722271695506) * 18446744073709551616 + 1853954835281484122) * 18446744073709551616 + 10527510003111858712) * 18446744073709551616 + 14596756463135793810) * 18446744073709551616 + 124572475291992410) * 18446744073709551616 + 10520754603263955456) * 18446744073709551616 + 8832122139504034450) * 18446744073709551616 + 7080381413778850274) * 18446744073709551616 + 10455637118454763386) * 18446744073709551616 + 2490008331622075022) * 18446744073709551616 + 1775137444963555810) * 18446744073709551616 + 10016360211450857985) * 18446744073709551616 + 4794673214049100420) * 18446744073709551616 + 7044338113191352482) * 18446744073709551616 + 9518888335832154370) * 18446744073709551616 + 7097982948313555584) * 18446744073709551616 + 117797802318186850) * 18446744073709551616 + 9165109461573074689) * 18446744073709551616 + 9979696959264408191) * 18446744073709551616 + 1865191845323891266) * 18446744073709551616 + 8667813518040528481) * 18446744073709551616 + 14012441177250980468) * 18446744073709551616 + 3621541033114565154) * 18446744073709551616 + 5301442911922174208) * 18446744073709551616 + 9959818062687453745) * 18446744073709551616 + 8800643430572593794) * 18446744073709551616 + 2306197187150879378) * 18446744073709551616 + 9373251011254272532) * 18446744073709551616 + 7080240780434760258) * 18446744073709551616 + 394665315679730761) * 18446744073709551616 + 11670368845392159219) * 18446744073709551616 + 5305779646294661537) * 18446744073709551616 + 16285159060664343041) * 18446744073709551616 + 4744570390327214549) * 18446744073709551616 + 10556944821280113057) * 18446744073709551616 + 14627834300635138121) * 18446744073709551616 + 11657314343090971078) * 18446744073709551616 + 10556935609245827585) * 18446744073709551616 + 14051690171278148474) * 18446744073709551616 + 11656013208434688449) * 18446744073709551616 + 117587900274598337) * 18446744073709551616 + 13835517367689526833) * 18446744073709551616 + 124159506110284216) * 18446744073709551616 + 3531303704314935841) * 18446744073709551616 + 13004884661913104945) * 18446744073709551616 + 121343931543282094) * 18446744073709551616 + 3542554107408417105) * 18446744073709551616 + 12551815474732182650) * 18446744073709551616 + 11648871192802730408) * 18446744073709551616 + 117559785417052801) * 18446744073709551616 + 11961711957203068234) * 18446744073709551616 + 118220871662477731) * 18446744073709551616 + 8809501780747700929) * 18446744073709551616 + 11673683875619512417) * 18446744073709551616 + 13952152958248067487) * 18446744073709551616 + 1792888166825138401) * 18446744073709551616 + 11268746906374871905) * 18446744073709551616 + 16256643087020982682) * 18446744073709551616 + 10556887646672079441) * 18446744073709551616 + 11045519648264657201) * 18446744073709551616 + 12220852946783011224) * 18446744073709551616 + 117542194303767169) * 18446744073709551616 + 10908212627983406849) * 18446744073709551616 + 5302707952075538837) * 18446744073709551616 + 36474625925085761) * 18446744073709551616 + 10672055104120656786) * 18446744073709551616 + 9336632461503359378) * 18446744073709551616 + 5323697079201188193) * 18446744073709551616 + 10534202730389017112) * 18446744073709551616 + 11642476432710599052) * 18446744073709551616 + 8800469393655751329) * 18446744073709551616 + 10043662184273250560) * 18446744073709551616 + 9334073760338821512) * 18446744073709551616 + 5323686088647592513) * 18446744073709551616 + 9748570839187556242) * 18446744073709551616 + 9333254761581470086) * 18446744073709551616 + 3623574924125680097) * 18446744073709551616 + 9669661084381971993) * 18446744073709551616 + 3568567420871811462) * 18446744073709551616 + 5350699879771281737) * 18446744073709551616 + 9086787941610650649) * 18446744073709551616 + 5295136680177172859) * 18446744073709551616 + 10556853561809586529) * 18446744073709551616 + 8804820370402146818) * 18446744073709551616 + 4717857066473070964) * 18446744073709551616 + 1792842196713699905) * 18446744073709551616 + 8300909759400342040) * 18446744073709551616 + 16245207890512691568) * 18446744073709551616 + 3542485937683437905) * 18446744073709551616 + 8091457179883761481) * 18446744073709551616 + 16244258187307516270) * 18446744073709551616 + 3576260635470428833) * 18446744073709551616 + 7586772515760990208) * 18446744073709551616 + 16242111665594755430) * 18446744073709551616 + 117482347152040385) * 18446744073709551616 + 6917891179298250241) * 18446744073709551616 + 5284746844428126550) * 18446744073709551616 + 38654646630416705) * 18446744073709551616 + 6022017842984079946) * 18446744073709551616 + 5283366579315761490) * 18446744073709551616 + 146738626734201417) * 18446744073709551616 + 5843597888235589754) * 18446744073709551616 + 2400500280128563536) * 18446744073709551616 + 5287595614955123209) * 18446744073709551616 + 5778401240436789272) * 18446744073709551616 + 14506121480871479632) * 18446744073709551616 + 3594240844427624769) * 18446744073709551616 + 5627917668116942226) * 18446744073709551616 + 9316956012555159884) * 18446744073709551616 + 5325871912391023081) * 18446744073709551616 + 5483309894151523329) * 18446744073709551616 + 16810945929874645315) * 18446744073709551616 + 8836415938824647329) * 18446744073709551616 + 4134868748345620626) * 18446744073709551616 + 9310764112435847476) * 18446744073709551616 + 63389674134254273) * 18446744073709551616 + 3616954765824569856) * 18446744073709551616 + 16227193490931065136) * 18446744073709551616 + 10565776205501116993) * 18446744073709551616 + 2608218755240632442) * 18446744073709551616 + 11610053619628523804) * 18446744073709551616 + 8836370755766227585) * 18446744073709551616 + 1619643396006155825) * 18446744073709551616 + 78278498005958930) * 18446744073709551616 + 1873799237860424257) * 18446744073709551616 + 1232368990152626202) * 18446744073709551616 + 13911754081075634445) * 18446744073709551616 + 5305535659388848641) * 18446744073709551616 + 610977752950048586) * 18446744073709551616 + 13908965582002307332) * 18446744073709551616 + 8836347666020668033) * 18446744073709551616 + 106433831015350578) * 18446744073709551616 + 8142844924754698497) * 18446744073709551616 + 8802567471212028441) * 18446744073709551616 + 27576852776812641) * 18446744073709551616 + 13907197120559577344) * 18446744073709551616 + 5312277551559756137) * 18446744073709551616 + 20654326365618201) * 18446744073709551616 + 17942369197805377792) * 18446744073709551616 + 1776951633754749600) * 18446744073709551616 + 18409097891231629106) * 18446744073709551616 + 4683235917225427196) * 18446744073709551616 + 7043906896435884608) * 18446744073709551616 + 18048915441012766610) * 18446744073709551616 + 9292467688124883185) * 18446744073709551616 + 1918798739794827680) * 18446744073709551616 + 17294280999189933570) * 18446744073709551616 + 11595953069355032811) * 18446744073709551616 + 117349778683695744) * 18446744073709551616 + 16744876992226715648) * 18446744073709551616 + 9865269815250428135) * 18446744073709551616 + 7079911820817209504) * 18446744073709551616 + 16614483694113055817) * 18446744073709551616 + 6981760782777340132) * 18446744073709551616 + 1774669466507115040) * 18446744073709551616 + 16384685759207629665) * 18446744073709551616 + 14475521108372232419) * 18446744073709551616 + 3600877704777511320) * 18446744073709551616 + 16370875892341203738) * 18446744073709551616 + 1793305633376286947) * 18446744073709551616 + 1844473743802570968) * 18446744073709551616 + 16364014939374936954) * 18446744073709551616 + 11592962809894944994) * 18446744073709551616 + 3621141700990218816) * 18446744073709551616 + 16110080509668810289) * 18446744073709551616 + 62515898404192476) * 18446744073709551616 + 144357087627737760) * 18446744073709551616 + 15815024351247391513) * 18446744073709551616 + 9285070310871318746) * 18446744073709551616 + 117333913073443264) * 18446744073709551616 + 15657152065479170353) * 18446744073709551616 + 61109141927225561) * 18446744073709551616 + 1864728949558941856) * 18446744073709551616 + 15637184933532850433) * 18446744073709551616 + 12743218342257109208) * 18446744073709551616 + 8800271484637956600) * 18446744073709551616 + 15585103263645620274) * 18446744073709551616 + 1790235796728535256) * 18446744073709551616 + 3546822411667648768) * 18446744073709551616 + 15571785978014652441) * 18446744073709551616 + 6401894602241530072) * 18446744073709551616 + 1785914852675950752) * 18446744073709551616 + 15565030578170943489) * 18446744073709551616 + 9860633037019109592) * 18446744073709551616 + 88057688467439680) * 18446744073709551616 + 15578585353620084482) * 18446744073709551616 + 13895577377905418455) * 18446744073709551616 + 10556673241891877120) * 18446744073709551616 + 15427618004789155352) * 18446744073709551616 + 11589453340374837462) * 18446744073709551616 + 92559093232173120) * 18446744073709551616 + 15434470156954293650) * 18446744073709551616 + 9283152212739031252) * 18446744073709551616 + 1905255850123205088) * 18446744073709551616 + 15283406050679641210) * 18446744073709551616 + 2365262407810050253) * 18446744073709551616 + 8800255883436640608) * 18446744073709551616 + 14373977924827137097) * 18446744073709551616 + 11584263748223369407) * 18446744073709551616 + 8836271901182394848) * 18446744073709551616 + 13711983935922158433) * 18446744073709551616 + 13887722466341200056) * 18446744073709551616 + 8809243296178582016) * 18446744073709551616 + 12912278299364864634) * 18446744073709551616 + 4661844367469813937) * 18446744073709551616 + 10556630360935856800) * 18446744073709551616 + 12414630506581240065) * 18446744073709551616 + 11575379144014964898) * 18446744073709551616 + 8800211904848069144) * 18446744073709551616 + 11680543721921225033) * 18446744073709551616 + 11571597510975332501) * 18446744073709551616 + 1902931486295751208) * 18446744073709551616 + 10266554094837075602) * 18446744073709551616 + 9261760113232423048) * 18446744073709551616 + 1927689703805837760) * 18446744073709551616 + 9676371403046684186) * 18446744073709551616 + 613617203764961409) * 18446744073709551616 + 1918675594619406752) * 18446744073709551616 + 9223838779550236562) * 18446744073709551616 + 9258838538880475261) * 18446744073709551616 + 10556575389243498944) * 18446744073709551616 + 9028028935615052922) * 18446744073709551616 + 11563970885575172218) * 18446744073709551616 + 5390943215437873480) * 18446744073709551616 + 8839124030621514130) * 18446744073709551616 + 9833770866836658296) * 18446744073709551616 + 7043761768677001568) * 18446744073709551616 + 8582172546722985594) * 18446744073709551616 + 11562282035604799604) * 18446744073709551616 + 38408874091575840) * 18446744073709551616 + 8314287522486186849) * 18446744073709551616 + 17326299670620233843) * 18446744073709551616 + 3603001960832112872) * 18446744073709551616 + 8032909281726590514) * 18446744073709551616 + 13865793392838502509) * 18446744073709551616 + 10556555594140699256) * 18446744073709551616 + 7717296653893396602) * 18446744073709551616 + 11557724971939244132) * 18446744073709551616 + 67663475280838904) * 18446744073709551616 + 7061908511254927945) * 18446744073709551616 + 11554294529835769943) * 18446744073709551616 + 12312935468937601704) * 18446744073709551616 + 6152559572490933578) * 18446744073709551616 + 14435525992573919317) * 18446744073709551616 + 1902864519027503520) * 18446744073709551616 + 6100935294771549026) * 18446744073709551616 + 12129146284214960211) * 18446744073709551616 + 191494253431691968) * 18446744073709551616 + 5915935861632945458) * 18446744073709551616 + 12127378681732112460) * 18446744073709551616 + 3578193577027305888) * 18446744073709551616 + 5476518208951306752) * 18446744073709551616 + 9820691247521253448) * 18446744073709551616 + 1794763727615511048) * 18446744073709551616 + 5051042372308190586) * 18446744073709551616 + 2325347040982904901) * 18446744073709551616 + 5336841742300021160) * 18446744073709551616 + 4972431681822672128) * 18446744073709551616 + 15007562447245705284) * 18446744073709551616 + 7095496402100576712) * 18446744073709551616 + 4927430865651778562) * 18446744073709551616 + 6360210464680548420) * 18446744073709551616 + 92398563316990168) * 18446744073709551616 + 4914175149953008457) * 18446744073709551616 + 6936162211787833410) * 18446744073709551616 + 1846548523710021760) * 18446744073709551616 + 4790317356746293553) * 18446744073709551616 + 16735711567450562624) * 18446744073709551616 + 3605201985348835744) * 18446744073709551616 + 4618811128661688466) * 18446744073709551616 + 9817726792207857727) * 18446744073709551616 + 7086483702871450048) * 18446744073709551616 + 4560589785891618633) * 18446744073709551616 + 13276411144757143615) * 18446744073709551616 + 5287295448531284568) * 18446744073709551616 + 4553623279802793777) * 18446744073709551616 + 6358855316518545471) * 18446744073709551616 + 3533143387362237048) * 18446744073709551616 + 4547043801821626137) * 18446744073709551616 + 10970488661474992190) * 18446744073709551616 + 8800102162253105824) * 18446744073709551616 + 4488479410999017033) * 18446744073709551616 + 16734894492821839934) * 18446744073709551616 + 3530890387776215456) * 18446744073709551616 + 4515668131038903625) * 18446744073709551616 + 6934753599871340605) * 18446744073709551616 + 3551155491419527872) * 18446744073709551616 + 4402840644230331673) * 18446744073709551616 + 12122873947961729085) * 18446744073709551616 + 12312907876455434592) * 18446744073709551616 + 4337758348078234674) * 18446744073709551616 + 1169864911081285692) * 18446744073709551616 + 3575924286629359920) * 18446744073709551616 + 4323825335900585106) * 18446744073709551616 + 9816600892233906235) * 18446744073709551616 + 7086479304824676800) * 18446744073709551616 + 4265603992716327729) * 18446744073709551616 + 13275258856502528059) * 18446744073709551616 + 3530886989651575384) * 18446744073709551616 + 4251882086783793920) * 18446744073709551616 + 17886891273744449594) * 18446744073709551616 + 8800097762595719656) * 18446744073709551616 + 4199993930158717464) * 18446744073709551616 + 12122028423468156986) * 18446744073709551616 + 65365968825221240) * 18446744073709551616 + 4179419868149332627) * 18446744073709551616 + 15537199741272118) * 18446744073709551616 + 3602939187197029088) * 18446744073709551616 + 3788371932655661946) * 18446744073709551616 + 11543397235082076209) * 18446744073709551616 + 12312894787004943056) * 18446744073709551616 + 3479787383124144274) * 18446744073709551616 + 9813223192313624623) * 18446744073709551616 + 8815848472284461600) * 18446744073709551616 + 3400912812721581874) * 18446744073709551616 + 1742666522829064239) * 18446744073709551616 + 3530874416268219040) * 18446744073709551616 + 3328899195261168970) * 18446744073709551616 + 6930277453380902954) * 18446744073709551616 + 8800079853654782528) * 18446744073709551616 + 2975366597933279258) * 18446744073709551616 + 11420627941629991) * 18446744073709551616 + 3647958793337653920) * 18446744073709551616 + 2745823745829512874) * 18446744073709551616 + 16151449917118857253) * 18446744073709551616 + 3661467394941203008) * 18446744073709551616 + 2680187295788705050) * 18446744073709551616 + 14998423477866336293) * 18446744073709551616 + 1869035156638306944) * 18446744073709551616 + 2621790030747149409) * 18446744073709551616 + 14421759384617646116) * 18446744073709551616 + 5357071655797803416) * 18446744073709551616 + 2614735563724432410) * 18446744073709551616 + 8657073349578057764) * 18446744073709551616 + 1864529938613541272) * 18446744073709551616 + 2601013657791898698) * 18446744073709551616 + 11539121646433132578) * 18446744073709551616 + 8800071273517560392) * 18446744073709551616 + 2464102461735969426) * 18446744073709551616 + 9809282542403221537) * 18446744073709551616 + 7086450717520650688) * 18446744073709551616 + 2392106436061045041) * 18446744073709551616 + 13267940506671843361) * 18446744073709551616 + 3530858505426770544) * 18446744073709551616 + 2385315851837907225) * 18446744073709551616 + 16150218017347311649) * 18446744073709551616 + 1842008637378205856) * 18446744073709551616 + 2378595636373627137) * 18446744073709551616 + 13267887730110580769) * 18446744073709551616 + 90108280057168080) * 18446744073709551616 + 2377979909826945402) * 18446744073709551616 + 11537688604734758941) * 18446744073709551616 + 1848760162087285448) * 18446744073709551616 + 1808758308146780538) * 18446744073709551616 + 11536104861211953175) * 18446744073709551616 + 1927566039342092936) * 18446744073709551616 + 1626503249063843426) * 18446744073709551616 + 6347368236822151190) * 18446744073709551616 + 5366063464573192632) * 18446744073709551616 + 1605981963622553161) * 18446744073709551616 + 6923750580197939222) * 18446744073709551616 + 1853255545844574944) * 18446744073709551616 + 1547584697374086450) * 18446744073709551616 + 12688102569842700309) * 18446744073709551616 + 3578133206829208200) * 18446744073709551616 + 1482388052398052450) * 18446744073709551616 + 6346805286835175444) * 18446744073709551616 + 177914185581330872) * 18446744073709551616 + 1441600567415673600) * 18446744073709551616 + 15569641689673541649) * 18446744073709551616 + 5305258063422292392) * 18446744073709551616 + 1153185451831463826) * 18446744073709551616 + 9227313751915534350) * 18446744073709551616 + 12312856304095683240) * 18446744073709551616 + 964447676894547250) * 18446744073709551616 + 14414925094811443212) * 18446744073709551616 + 38294317643299392) * 18446744073709551616 + 840730616061233714) * 18446744073709551616 + 579304982895577098) * 18446744073709551616 + 1927551745824266656) * 18446744073709551616 + 727507304639367826) * 18446744073709551616 + 9802527142559512585) * 18446744073709551616 + 7086424329240011200) * 18446744073709551616 + 669479475915262281) * 18446744073709551616 + 13261211495108798473) * 18446744073709551616 + 5287235971820624472) * 18446744073709551616 + 655757569982728449) * 18446744073709551616 + 6343789429319671816) * 18446744073709551616 + 3661435510846927376) * 18446744073709551616 + 590516944145745969) * 18446744073709551616 + 11531469938392952840) * 18446744073709551616 + 40541822086779520) * 18446744073709551616 + 532119679093180257) * 18446744073709551616 + 14413596609801779207) * 18446744073709551616 + 168892689990222232) * 18446744073709551616 + 504570316964497042) * 18446744073709551616 + 9225169360516171782) * 18446744073709551616 + 7043636528765344360) * 18446744073709551616 + 439461629666002456) * 18446744073709551616 + 11530932380237383685) * 18446744073709551616 + 1774424380089340544) * 18446744073709551616 + 315946884094493793) * 18446744073709551616 + 14412752184824461316) * 18446744073709551616 + 3627654111434125720) * 18446744073709551616 + 302031464105509914) * 18446744073709551616 + 8648066149786433540) * 18446744073709551616 + 1844228554037139704) * 18446744073709551616 + 295223287697900568) * 18446744073709551616 + 11530343626113214467) * 18446744073709551616 + 12312845207375936184) * 18446744073709551616 + 250556724671415090) * 18446744073709551616 + 15565340606110808067) * 18446744073709551616 + 3623149414576763416) * 18446744073709551616 + 230237748579009329) * 18446744073709551616 + 577359053355407363) * 18446744073709551616 + 1925292251307776504) * 18446744073709551616 + 223394387799835416) * 18446744073709551616 + 12106547298826272771) * 18446744073709551616 + 10558692154606248568) * 18446744073709551616 + 171796503047176801) * 18446744073709551616 + 13835650107969263618) * 18446744073709551616 + 1853233555610671432) * 18446744073709551616 + 151055314473452178) * 18446744073709551616 + 9800275342611609601) * 18446744073709551616 + 7086415533146464704) * 18446744073709551616 + 79507889564680473) * 18446744073709551616 + 13258906918599608321) * 18446744073709551616 + 1776671258272924280) * 18446744073709551616 + 72541383464321280) * 18446744073709551616 + 10953036043636701184) i
def s41Tags := dagTraceTags s41Mask 64 (dagTagBases s41StockWords ((((((36946873653657447 * 18446744073709551616 + 50979435658076130) * 18446744073709551616 + 1463177897619532319) * 18446744073709551616 + 158332458152528007) * 18446744073709551616 + 73509120132599856) * 18446744073709551616 + 2896472172212002957) * 18446744073709551616 + 15332796719941768560) ((((((329698443357319109 * 18446744073709551616 + 1204536531679502270) * 18446744073709551616 + 1508510092017855262) * 18446744073709551616 + 4860089920445848641) * 18446744073709551616 + 792959156372978480) * 18446744073709551616 + 12122131743295578287) * 18446744073709551616 + 17639906409533887601) 64) 11 s41Data
def s41States := dagTrace s41Mask s41StockWords 11 s41Data
def s41MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 128 → Fin 128) × (Fin 128 → Fin 128))) := []
def s41Moves := dagMoves s41MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Autos : DagMovesOK s41Mask s41Goal 128 s41Moves := dagMovesOfCheck (by decide +kernel)
def s41Check := dagCheckNode s41Mask s41Goal s41Chart (dagKnownCloses s41Goal s41Cuts) 1375 s41States s41Moves s41Links s41Sample s41Tags
def s41RootAt (token : Nat) : Bool :=
  let s := rootState s41StockWords 11 token
  !dagAllowedRoot s41Witnesses s.2.1 || dagLocal s41Mask s41Goal s41Chart (dagKnownCloses s41Goal s41Cuts) s ||
  dagRef 1375 s41States s41Moves s41Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41RootBlock0 : treeBlock 0 64 s41RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41RootBlock64 : treeBlock 64 64 s41RootAt = true := by decide +kernel
theorem s41Roots : dagCheckRoots s41Mask s41Goal s41Chart (dagKnownCloses s41Goal s41Cuts) s41Witnesses (dagRef 1375 s41States s41Moves s41Links 0) s41StockWords 11 = true := (@treeBlock_merge 0 64 64 s41RootAt s41RootBlock0 s41RootBlock64)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block0 : treeBlock 0 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block16 : treeBlock 16 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block32 : treeBlock 32 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block48 : treeBlock 48 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block64 : treeBlock 64 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block80 : treeBlock 80 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block96 : treeBlock 96 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block112 : treeBlock 112 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block128 : treeBlock 128 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block144 : treeBlock 144 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block160 : treeBlock 160 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block176 : treeBlock 176 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block192 : treeBlock 192 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block208 : treeBlock 208 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block224 : treeBlock 224 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block240 : treeBlock 240 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block256 : treeBlock 256 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block272 : treeBlock 272 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block288 : treeBlock 288 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block304 : treeBlock 304 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block320 : treeBlock 320 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block336 : treeBlock 336 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block352 : treeBlock 352 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block368 : treeBlock 368 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block384 : treeBlock 384 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block400 : treeBlock 400 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block416 : treeBlock 416 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block432 : treeBlock 432 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block448 : treeBlock 448 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block464 : treeBlock 464 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block480 : treeBlock 480 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block496 : treeBlock 496 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block512 : treeBlock 512 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block528 : treeBlock 528 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block544 : treeBlock 544 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block560 : treeBlock 560 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block576 : treeBlock 576 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block592 : treeBlock 592 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block608 : treeBlock 608 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block624 : treeBlock 624 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block640 : treeBlock 640 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block656 : treeBlock 656 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block672 : treeBlock 672 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block688 : treeBlock 688 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block704 : treeBlock 704 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block720 : treeBlock 720 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block736 : treeBlock 736 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block752 : treeBlock 752 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block768 : treeBlock 768 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block784 : treeBlock 784 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block800 : treeBlock 800 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block816 : treeBlock 816 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block832 : treeBlock 832 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block848 : treeBlock 848 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block864 : treeBlock 864 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block880 : treeBlock 880 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block896 : treeBlock 896 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block912 : treeBlock 912 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block928 : treeBlock 928 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block944 : treeBlock 944 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block960 : treeBlock 960 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block976 : treeBlock 976 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block992 : treeBlock 992 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block1008 : treeBlock 1008 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block1024 : treeBlock 1024 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block1040 : treeBlock 1040 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block1056 : treeBlock 1056 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block1072 : treeBlock 1072 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block1088 : treeBlock 1088 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block1104 : treeBlock 1104 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block1120 : treeBlock 1120 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block1136 : treeBlock 1136 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block1152 : treeBlock 1152 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block1168 : treeBlock 1168 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block1184 : treeBlock 1184 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block1200 : treeBlock 1200 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block1216 : treeBlock 1216 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block1232 : treeBlock 1232 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block1248 : treeBlock 1248 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block1264 : treeBlock 1264 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block1280 : treeBlock 1280 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block1296 : treeBlock 1296 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block1312 : treeBlock 1312 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block1328 : treeBlock 1328 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block1344 : treeBlock 1344 16 s41Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Block1360 : treeBlock 1360 15 s41Check = true := by decide +kernel
theorem s41Blocks : treeBlock 0 1375 s41Check = true := (@treeBlock_merge 0 688 687 s41Check (@treeBlock_merge 0 336 352 s41Check (@treeBlock_merge 0 160 176 s41Check (@treeBlock_merge 0 80 80 s41Check (@treeBlock_merge 0 32 48 s41Check (@treeBlock_merge 0 16 16 s41Check s41Block0 s41Block16) (@treeBlock_merge 32 16 32 s41Check s41Block32 (@treeBlock_merge 48 16 16 s41Check s41Block48 s41Block64))) (@treeBlock_merge 80 32 48 s41Check (@treeBlock_merge 80 16 16 s41Check s41Block80 s41Block96) (@treeBlock_merge 112 16 32 s41Check s41Block112 (@treeBlock_merge 128 16 16 s41Check s41Block128 s41Block144)))) (@treeBlock_merge 160 80 96 s41Check (@treeBlock_merge 160 32 48 s41Check (@treeBlock_merge 160 16 16 s41Check s41Block160 s41Block176) (@treeBlock_merge 192 16 32 s41Check s41Block192 (@treeBlock_merge 208 16 16 s41Check s41Block208 s41Block224))) (@treeBlock_merge 240 48 48 s41Check (@treeBlock_merge 240 16 32 s41Check s41Block240 (@treeBlock_merge 256 16 16 s41Check s41Block256 s41Block272)) (@treeBlock_merge 288 16 32 s41Check s41Block288 (@treeBlock_merge 304 16 16 s41Check s41Block304 s41Block320))))) (@treeBlock_merge 336 176 176 s41Check (@treeBlock_merge 336 80 96 s41Check (@treeBlock_merge 336 32 48 s41Check (@treeBlock_merge 336 16 16 s41Check s41Block336 s41Block352) (@treeBlock_merge 368 16 32 s41Check s41Block368 (@treeBlock_merge 384 16 16 s41Check s41Block384 s41Block400))) (@treeBlock_merge 416 48 48 s41Check (@treeBlock_merge 416 16 32 s41Check s41Block416 (@treeBlock_merge 432 16 16 s41Check s41Block432 s41Block448)) (@treeBlock_merge 464 16 32 s41Check s41Block464 (@treeBlock_merge 480 16 16 s41Check s41Block480 s41Block496)))) (@treeBlock_merge 512 80 96 s41Check (@treeBlock_merge 512 32 48 s41Check (@treeBlock_merge 512 16 16 s41Check s41Block512 s41Block528) (@treeBlock_merge 544 16 32 s41Check s41Block544 (@treeBlock_merge 560 16 16 s41Check s41Block560 s41Block576))) (@treeBlock_merge 592 48 48 s41Check (@treeBlock_merge 592 16 32 s41Check s41Block592 (@treeBlock_merge 608 16 16 s41Check s41Block608 s41Block624)) (@treeBlock_merge 640 16 32 s41Check s41Block640 (@treeBlock_merge 656 16 16 s41Check s41Block656 s41Block672)))))) (@treeBlock_merge 688 336 351 s41Check (@treeBlock_merge 688 160 176 s41Check (@treeBlock_merge 688 80 80 s41Check (@treeBlock_merge 688 32 48 s41Check (@treeBlock_merge 688 16 16 s41Check s41Block688 s41Block704) (@treeBlock_merge 720 16 32 s41Check s41Block720 (@treeBlock_merge 736 16 16 s41Check s41Block736 s41Block752))) (@treeBlock_merge 768 32 48 s41Check (@treeBlock_merge 768 16 16 s41Check s41Block768 s41Block784) (@treeBlock_merge 800 16 32 s41Check s41Block800 (@treeBlock_merge 816 16 16 s41Check s41Block816 s41Block832)))) (@treeBlock_merge 848 80 96 s41Check (@treeBlock_merge 848 32 48 s41Check (@treeBlock_merge 848 16 16 s41Check s41Block848 s41Block864) (@treeBlock_merge 880 16 32 s41Check s41Block880 (@treeBlock_merge 896 16 16 s41Check s41Block896 s41Block912))) (@treeBlock_merge 928 48 48 s41Check (@treeBlock_merge 928 16 32 s41Check s41Block928 (@treeBlock_merge 944 16 16 s41Check s41Block944 s41Block960)) (@treeBlock_merge 976 16 32 s41Check s41Block976 (@treeBlock_merge 992 16 16 s41Check s41Block992 s41Block1008))))) (@treeBlock_merge 1024 176 175 s41Check (@treeBlock_merge 1024 80 96 s41Check (@treeBlock_merge 1024 32 48 s41Check (@treeBlock_merge 1024 16 16 s41Check s41Block1024 s41Block1040) (@treeBlock_merge 1056 16 32 s41Check s41Block1056 (@treeBlock_merge 1072 16 16 s41Check s41Block1072 s41Block1088))) (@treeBlock_merge 1104 48 48 s41Check (@treeBlock_merge 1104 16 32 s41Check s41Block1104 (@treeBlock_merge 1120 16 16 s41Check s41Block1120 s41Block1136)) (@treeBlock_merge 1152 16 32 s41Check s41Block1152 (@treeBlock_merge 1168 16 16 s41Check s41Block1168 s41Block1184)))) (@treeBlock_merge 1200 80 95 s41Check (@treeBlock_merge 1200 32 48 s41Check (@treeBlock_merge 1200 16 16 s41Check s41Block1200 s41Block1216) (@treeBlock_merge 1232 16 32 s41Check s41Block1232 (@treeBlock_merge 1248 16 16 s41Check s41Block1248 s41Block1264))) (@treeBlock_merge 1280 48 47 s41Check (@treeBlock_merge 1280 16 32 s41Check s41Block1280 (@treeBlock_merge 1296 16 16 s41Check s41Block1296 s41Block1312)) (@treeBlock_merge 1328 16 31 s41Check s41Block1328 (@treeBlock_merge 1344 16 15 s41Check s41Block1344 s41Block1360)))))))
theorem s41Known : Known s41Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s40Stock) s39Stock) s38Stock) s37Stock) s12Stock) s10Stock) s36Stock) s7Stock) s35Stock) s26Stock) s34Stock) s32Stock) s18Stock) s30Stock) s31Stock) s29Stock) s28Stock) s27Stock) s25Stock) s24Stock) s22Stock) s21Stock) s19Stock) s17Stock) s16Stock) s15Stock) s14Stock) s13Stock) s9Stock) s8Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Stock : Lower s41Mask s41StockWords s41Goal 12 := by
  apply lowerDag _ _ _ _ s41Autos _ _ _ s41Known _ s41Roots s41Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s41StockWords; decide +kernel
  · decide +kernel
  · simp only [s41Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem lower : ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((72340387653813559 * 18446744073709551616 + 76848402510841143) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  intro t h
  let raw : List (BitVec 128) := [(12297829382473034410 * 18446744073709551616 + 12297829382473034410), (14757395258967641292 * 18446744073709551616 + 14757395258967641292), (17361641481138401520 * 18446744073709551616 + 17361641481138401520), (18374966859414961920 * 18446744073709551616 + 18374966859414961920), (18446462603027742720 * 18446744073709551616 + 18446462603027742720), (18446744069414584320 * 18446744073709551616 + 18446744069414584320), (18446744073709551615 * 18446744073709551616 + 0)]
  let goal : BitVec 128 := (72340387653813559 * 18446744073709551616 + 76848402510841143)
  have root : Lower (fullMask 128) (raw.map BitVec.toNat) goal.toNat 12 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s41Stock
  exact hcsLower (n := 7) raw goal 12 _ (by decide +kernel) (by decide +kernel) root t h

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
def witness : Circuit := ⟨[⟨.or, [0, 1]⟩, ⟨.or, [0, 2]⟩, ⟨.or, [1, 3]⟩, ⟨.and, [7, 5]⟩, ⟨.or, [10, 8]⟩, ⟨.or, [10, 6]⟩, ⟨.or, [8, 6]⟩, ⟨.and, [9, 13]⟩, ⟨.and, [4, 12]⟩, ⟨.or, [14, 15]⟩, ⟨.and, [11, 16]⟩, ⟨.not, [17]⟩], 18⟩
end PEqualNP.Outside.V_meta_96642__k12_aux

open PEqualNP.Outside.V_meta_96642__k12_aux in
theorem PEqualNP.Outside.V_meta_96642__k12 : PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((72340387653813559 * 18446744073709551616 + 76848402510841143) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) 12 ∧
  ∀ t : ℕ, PEqualNP.MetaComplexity.HasCircuitSize 7 (fun x : Fin 7 → Bool => ((72340387653813559 * 18446744073709551616 + 76848402510841143) : ℕ).testBit (PEqualNP.MetaComplexity.tableIndex x)) t → 12 ≤ t := by
  exact ⟨⟨witness, by simp [witness, PEqualNP.MetaComplexity.FanInTwo], by decide, by decide +kernel⟩, lower⟩
