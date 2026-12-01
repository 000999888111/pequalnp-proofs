import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_100294.Checked60769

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
  List.rec 0 (fun w _ tail => (w &&& fullMask 32) ||| (tail <<< 32)) ws

def dagLaneMarks (n : Nat) : Nat :=
  Nat.rec 0 (fun _ more => 1 ||| (more <<< 32)) n

def dagOmitted (a b : Nat) (left right : Bool) : Nat :=
  (if left then 0 else 1 <<< (32*a)) ||| (if right then 0 else 1 <<< (32*b))

def dagPackedPair (mask goal packed marks erased out : Nat) (directed : Bool) (pairs : List Nat) : Bool :=
  pairs.any fun code =>
    dagForceWord code (fun code =>
      dagForceWord (code &&& 511) (fun p =>
        dagForceWord (code >>> 9) (fun n =>
          let up := (packed >>> p) &&& marks
          let down := (packed >>> n) &&& marks
          let contrast := if directed then up &&& (down ^^^ marks) else up ^^^ down
          let gateOK := if directed then !out.testBit p || out.testBit n else out.testBit p == out.testBit n
          goal.testBit p && mask.testBit n && !goal.testBit n && Nat.blt p 32 && Nat.blt n 32 &&
            gateOK && Nat.beq (contrast &&& (marks ^^^ erased)) 0)))

theorem dagPackBits {ws : List Nat} {i row : Nat} (inside : i < ws.length) (width : row < 32) :
    (dagPackWords ws).testBit (32*i+row) = (ws.getD i 0).testBit row := by
  induction ws generalizing i with
  | nil => simp at inside
  | cons w ws ih =>
    change ((w &&& fullMask 32) ||| (dagPackWords ws <<< 32)).testBit (32*i+row) = _
    rw [Nat.testBit_or, Nat.testBit_and, Nat.testBit_shiftLeft]
    rw [show (fullMask 32).testBit (32*i+row) = decide (32*i+row < 32) from Nat.testBit_two_pow_sub_one _ _]
    cases i with
    | zero => simp [width, Nat.not_le.mpr width]
    | succ i =>
      have hi : i < ws.length := by simpa using inside
      have crossed : 32 ≤ 32*i.succ+row := by omega
      have offset : 32*i.succ+row-32 = 32*i+row := by omega
      have past : ¬ 32*i.succ+row < 32 := by omega
      simp [crossed, offset, fullMask, Nat.testBit_two_pow_sub_one, past, ih hi]

theorem dagMarkBits {length i : Nat} (inside : i < length) :
    (dagLaneMarks length).testBit (32*i) = true := by
  induction length generalizing i with
  | zero => omega
  | succ length ih =>
    change (1 ||| (dagLaneMarks length <<< 32)).testBit (32*i) = true
    rw [Nat.testBit_or, Nat.testBit_shiftLeft]
    cases i with
    | zero => simp
    | succ i =>
      have hi : i < length := by omega
      have crossed : 32 ≤ 32*i.succ := by omega
      have offset : 32*i.succ-32 = 32*i := by omega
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
  have omitted : (dagOmitted a b left right).testBit (32*i) = false := by
    have cleared (j : Nat) (keep : Bool) (h : keep = true ∨ w ≠ ws.getD j 0) :
        (if keep then 0 else 1 <<< (32*j)).testBit (32*i) = false := by
      rcases h with yes | diff
      · simp [yes]
      · have ne : i ≠ j := fun same => diff (same ▸ atIndex).symm
        cases keep <;> simp [Nat.shiftLeft_eq, Nat.testBit_two_pow, show 32*j ≠ 32*i by omega]
    simp [dagOmitted, Nat.testBit_or, cleared a left leftMem.2, cleared b right rightMem.2]
  let p := code &&& 511
  let n := code >>> 9
  let marks := dagLaneMarks ws.length
  let signal := dagPackWords ws
  have mark : marks.testBit (32*i) = true := dagMarkBits inside
  have test {j : Nat} (within : j < 32) :
      ((signal >>> j) &&& marks).testBit (32*i) = w.testBit j := by
    rw [Nat.testBit_and, Nat.testBit_shiftRight, mark, Bool.and_true,
      Nat.add_comm j, dagPackBits inside within, atIndex]
  have h := congrArg (fun word => Nat.testBit word (32*i)) (Nat.beq_eq.mp closure)
  simp only [Nat.zero_testBit] at h
  change (((if directed then (signal >>> p &&& marks) &&& ((signal >>> n &&& marks) ^^^ marks)
      else (signal >>> p &&& marks) ^^^ (signal >>> n &&& marks)) &&&
    (marks ^^^ dagOmitted a b left right)).testBit (32*i)) = false at h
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

def pickedBounds {α : Type} (n : Nat) (xs : List α) : List α :=
  if n == 0 then [] else rootWordsGeneric n xs
where
  rootWordsGeneric : Nat → List α → List α
    | _, [] => []
    | v, x :: xs => if v.testBit 0 then x :: rootWordsGeneric (v/2) xs else rootWordsGeneric (v/2) xs

theorem pickedMem {α : Type} {x : α} {n : Nat} {xs : List α} (h : x ∈ pickedBounds n xs) : x ∈ xs := by
  unfold pickedBounds at h
  split at h
  · simp at h
  · rename_i hnon
    clear hnon
    induction xs generalizing n with
    | nil => exact h
    | cons a xs ih =>
      simp only [pickedBounds.rootWordsGeneric] at h
      split at h
      · rcases List.mem_cons.mp h with h | h
        · exact List.mem_cons.mpr (Or.inl h)
        · exact List.mem_cons_of_mem a (ih h)
      · exact List.mem_cons_of_mem a (ih h)

theorem dagAllNodes {mask goal : Nat} {width count : Nat}
    {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {cut : Nat → (Nat × List Nat × List (Nat × Nat × Nat)) → Bool} {states : (Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
    {tags : Nat → List (Nat × Nat)}
    (maskBounds : Masked (fullMask width) mask)
    (goalMask : Masked mask goal)
    (chartOK : ∀ c, chart = some c → ChartOK goal c)
    (cutSound : ∀ i s, WordViable mask goal s → cut i s = false)
    (autos : DagMovesOK mask goal width moves)
    (verified : treeBlock 0 count (fun i => dagCheckNode mask goal chart (cut i) count
      states moves links sample tags i) = true):
    ∀ cap i saved, i < count → states i = some saved →
      saved.1 = cap → ∀ k t, k ≤ cap → ¬LiveWord mask goal k t saved.2.1.toFinset := by
  intro cap
  induction cap using Nat.strong_induction_on with
  | ind cap ih =>
    intro i s iBound stateEq sFuel k t kBound live
    rcases s with ⟨remaining, words, history⟩
    let s : (Nat × List Nat × List (Nat × Nat × Nat)) := (remaining, words, history)
    change states i = some s at stateEq
    have checked := treeBlock_at verified (Nat.zero_le i) (by simpa using iBound)
    change dagCheckNode mask goal chart (cut i) count states moves links sample tags i = true at checked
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
    have r := dagChildAt ok ha legal eval goalMask cv nd (dagLocalOpen goalMask chartOK cv (cutSound i _ cv))
    have ⟨less,cm⟩ := childStateData eval masked
    have below : child.1 < cap := sFuel ▸ less
    obtain ⟨_,k',t',fits,clive⟩ := cv
    obtain ⟨j,dest,bound,restore,fuelEq,tail⟩ :=
      dagLinked maskBounds autos cm r clive
    exact ih child.1 below j dest bound restore fuelEq k' t' fits tail

theorem lowerDag {mask goal : Nat} {width fuel count : Nat}
    {stock : List Nat} {chart : Option ({ rows : List Nat // rows.length = 24 })}
    {states : (Nat → Option (Nat × List Nat × List (Nat × Nat × Nat)))} {picks : Nat → Nat} {moves : Array (List (List (Nat × Nat) × List (Nat × Nat)))} {links : (Nat → Nat → Option (Nat × Nat))} {sample : (Nat × Nat)}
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
      (dagRef count states moves links 0)
      stock fuel = true)
    (nodeCheck : treeBlock 0 count (fun i => dagCheckNode mask goal chart (dagKnownCloses goal (pickedBounds (picks i) bounds))
      count states moves links sample tags i) = true) :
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
    dagRef count states moves links 0 token state) = true at checked
  simp only [allowed,openRoot,Bool.not_true,Bool.false_or] at checked
  have pickedOpen (i : Nat) (z : (Nat × List Nat × List (Nat × Nat × Nat))) (hz : WordViable mask goal z) :
      dagKnownCloses goal (pickedBounds (picks i) bounds) z = false := by
    rw [dagKnownClosesEq]
    exact knownClosesSound (fun b hb => known b (pickedMem hb)) (fun b hb => submasks b (pickedMem hb)) hz
  have finish := dagAllNodes maskBounds goalMask chartOK pickedOpen autos nodeCheck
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



def noMoves : Array (List (List (Nat × Nat) × List (Nat × Nat))) := #[]

theorem noAutos (m g w : Nat) : DagMovesOK m g w noMoves := by simp [DagMovesOK,noMoves]

def compactToken (t : Nat) := ((t / 768) * 10 + t / 12 % 64) * 12 + t%12

def wideToken (t : Nat) := (t / 120 * 64 + t / 12 % 10) * 12 + t%12

def lookupFields {α : Type} (f : Nat → α) (width count data : Nat) : List α :=
  (Nat.rec (motive := fun _ => Nat → List α) (fun _ => [])
    (fun _ rest word => f (word &&& ((1 <<< width)-1)) :: rest (word >>> width)) count) data

def c0Stock : List Nat := [13, 6148, 36872]
def c0Fact : (Nat × List Nat × Nat × Nat) := (0x980d,c0Stock,4,0x1001)
def c0Cuts : List (Nat × List Nat × Nat × Nat) := []

def c0Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 12, 0, 12, 0, 12, 0, 12, 0, 12, 0, 12, 2, 3, 11, 15, 2, 3, 11, 15, 2, 3, 11, 15], rfl⟩

theorem c0Known : Known c0Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))

def c0Data (i : Nat) : Nat × Nat :=
  let v := unpack 0x8c21041c030 11 (i - 0)
  (v &&& 7, wideToken (v >>> 3))

def c0Links (i t : Nat) : Option (Nat × Nat) := dagLookupLinks 0x1084142 0x71882083806 5 2 8 3 0 2 (i - 0) (compactToken t)

def c0Tags := dagTraceTags 0x980d 8 (dagTagBases c0Stock 0xf0f00f 0xaa5533 8) 3 c0Data
def c0States := dagTrace 0x980d c0Stock 3 c0Data

def c0Picks (_ : Nat) : Nat := 0
def c0Check (i : Nat) := dagCheckNode 0x980d 0x1001 c0Chart (dagKnownCloses 0x1001 (pickedBounds (c0Picks i) c0Cuts)) 4 c0States noMoves c0Links (0x7830160c01830040c078001600018000400, 8) c0Tags i

def c0Root (t : Nat) : Bool :=
  let st := rootState c0Stock 3 t
  !dagAllowedRoot [] st.2.1 || dagLocal 0x980d 0x1001 c0Chart (dagKnownCloses 0x1001 c0Cuts) st || (dagRef 4 c0States noMoves c0Links 0) t st

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0RootB0 : treeBlock 0 8 c0Root = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0NodeB0 : treeBlock 0 4 c0Check = true := by decide +kernel

theorem c0Roots : dagCheckRoots 0x980d 0x1001 c0Chart (dagKnownCloses 0x1001 c0Cuts) [] (dagRef 4 c0States noMoves c0Links 0) c0Stock 3 = true := c0RootB0
theorem c0All : treeBlock 0 4 c0Check = true := c0NodeB0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c0Lower : Lower 0x980d c0Stock 0x1001 4 := by
  apply lowerDag (picks := c0Picks) _ _ _ _ (noAutos 0x980d 0x1001 21) _ _ _ c0Known _ c0Roots c0All
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp [c0Cuts]

def c1Stock : List Nat := [21, 10244, 270352]
def c1Fact : (Nat × List Nat × Nat × Nat) := (0x42815,c1Stock,4,0x2011)
def c1Cuts : List (Nat × List Nat × Nat × Nat) := []

def c1Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 4, 13, 0, 4, 13, 0, 4, 13, 0, 4, 13, 2, 11, 18, 2, 11, 18, 2, 11, 18, 2, 11, 18], rfl⟩

theorem c1Known : Known c1Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))

def c1Data (i : Nat) : Nat × Nat :=
  let v := unpack 0xe 4 (i - 0)
  (v &&& 1, wideToken (v >>> 1))

def c1Links (i t : Nat) : Option (Nat × Nat) := dagLookupLinks 0x9 0x7 2 1 3 1 0 1 (i - 0) (compactToken t)

def c1Tags := dagTraceTags 0x42815 9 (dagTagBases c1Stock 0x7e3803f 0x491b649 9) 3 c1Data
def c1States := dagTrace 0x42815 c1Stock 3 c1Data

def c1Picks (_ : Nat) : Nat := 0
def c1Check (i : Nat) := dagCheckNode 0x42815 0x2011 c1Chart (dagKnownCloses 0x2011 (pickedBounds (c1Picks i) c1Cuts)) 1 c1States noMoves c1Links (0x240d05834040d090101604010102400058000400, 9) c1Tags i

def c1Root (t : Nat) : Bool :=
  let st := rootState c1Stock 3 t
  !dagAllowedRoot [] st.2.1 || dagLocal 0x42815 0x2011 c1Chart (dagKnownCloses 0x2011 c1Cuts) st || (dagRef 1 c1States noMoves c1Links 0) t st

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1RootB0 : treeBlock 0 8 c1Root = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1NodeB0 : treeBlock 0 1 c1Check = true := by decide +kernel

theorem c1Roots : dagCheckRoots 0x42815 0x2011 c1Chart (dagKnownCloses 0x2011 c1Cuts) [] (dagRef 1 c1States noMoves c1Links 0) c1Stock 3 = true := c1RootB0
theorem c1All : treeBlock 0 1 c1Check = true := c1NodeB0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c1Lower : Lower 0x42815 c1Stock 0x2011 4 := by
  apply lowerDag (picks := c1Picks) _ _ _ _ (noAutos 0x42815 0x2011 21) _ _ _ c1Known _ c1Roots c1All
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp [c1Cuts]

def c2Stock : List Nat := [448, 6272, 37120]
def c2Fact : (Nat × List Nat × Nat × Nat) := (0x99c0,c2Stock,4,0x1140)
def c2Cuts : List (Nat × List Nat × Nat × Nat) := []

def c2Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 8, 12, 6, 8, 12, 6, 8, 12, 6, 8, 12, 7, 11, 15, 7, 11, 15, 7, 11, 15, 7, 11, 15], rfl⟩

theorem c2Known : Known c2Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))

def c2Data (i : Nat) : Nat × Nat :=
  let v := unpack 0xe 4 (i - 0)
  (v &&& 1, wideToken (v >>> 1))

def c2Links (i t : Nat) : Option (Nat × Nat) := dagLookupLinks 0x9 0x7 2 1 3 1 0 1 (i - 0) (compactToken t)

def c2Tags := dagTraceTags 0x99c0 9 (dagTagBases c2Stock 0x7e3803f 0x491b649 9) 3 c2Data
def c2States := dagTrace 0x99c0 c2Stock 3 c2Data

def c2Picks (_ : Nat) : Nat := 0
def c2Check (i : Nat) := dagCheckNode 0x99c0 0x1140 c2Chart (dagKnownCloses 0x1140 (pickedBounds (c2Picks i) c2Cuts)) 1 c2States noMoves c2Links (0x1e0c058300e0c078201608038201e06058180e06, 9) c2Tags i

def c2Root (t : Nat) : Bool :=
  let st := rootState c2Stock 3 t
  !dagAllowedRoot [] st.2.1 || dagLocal 0x99c0 0x1140 c2Chart (dagKnownCloses 0x1140 c2Cuts) st || (dagRef 1 c2States noMoves c2Links 0) t st

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2RootB0 : treeBlock 0 8 c2Root = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2NodeB0 : treeBlock 0 1 c2Check = true := by decide +kernel

theorem c2Roots : dagCheckRoots 0x99c0 0x1140 c2Chart (dagKnownCloses 0x1140 c2Cuts) [] (dagRef 1 c2States noMoves c2Links 0) c2Stock 3 = true := c2RootB0
theorem c2All : treeBlock 0 1 c2Check = true := c2NodeB0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c2Lower : Lower 0x99c0 c2Stock 0x1140 4 := by
  apply lowerDag (picks := c2Picks) _ _ _ _ (noAutos 0x99c0 0x1140 21) _ _ _ c2Known _ c2Roots c2All
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp [c2Cuts]

def c3Stock : List Nat := [704, 10368, 270848]
def c3Fact : (Nat × List Nat × Nat × Nat) := (0x42ac0,c3Stock,4,0x2040)
def c3Cuts : List (Nat × List Nat × Nat × Nat) := []

def c3Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 13, 6, 13, 6, 13, 6, 13, 6, 13, 6, 13, 7, 9, 11, 18, 7, 9, 11, 18, 7, 9, 11, 18], rfl⟩

theorem c3Known : Known c3Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))

def c3Data (i : Nat) : Nat × Nat :=
  let v := unpack 0x8c21041c030 11 (i - 0)
  (v &&& 7, wideToken (v >>> 3))

def c3Links (i t : Nat) : Option (Nat × Nat) := dagLookupLinks 0x1084142 0x71882083806 5 2 8 3 0 2 (i - 0) (compactToken t)

def c3Tags := dagTraceTags 0x42ac0 8 (dagTagBases c3Stock 0xf0f00f 0xaa5533 8) 3 c3Data
def c3States := dagTrace 0x42ac0 c3Stock 3 c3Data

def c3Picks (_ : Nat) : Nat := 0
def c3Check (i : Nat) := dagCheckNode 0x42ac0 0x2040 c3Chart (dagKnownCloses 0x2040 (pickedBounds (c3Picks i) c3Cuts)) 4 c3States noMoves c3Links (0x9034160d048340e0d090181606048180e06, 8) c3Tags i

def c3Root (t : Nat) : Bool :=
  let st := rootState c3Stock 3 t
  !dagAllowedRoot [] st.2.1 || dagLocal 0x42ac0 0x2040 c3Chart (dagKnownCloses 0x2040 c3Cuts) st || (dagRef 4 c3States noMoves c3Links 0) t st

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3RootB0 : treeBlock 0 8 c3Root = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3NodeB0 : treeBlock 0 4 c3Check = true := by decide +kernel

theorem c3Roots : dagCheckRoots 0x42ac0 0x2040 c3Chart (dagKnownCloses 0x2040 c3Cuts) [] (dagRef 4 c3States noMoves c3Links 0) c3Stock 3 = true := c3RootB0
theorem c3All : treeBlock 0 4 c3Check = true := c3NodeB0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c3Lower : Lower 0x42ac0 c3Stock 0x2040 4 := by
  apply lowerDag (picks := c3Picks) _ _ _ _ (noAutos 0x42ac0 0x2040 21) _ _ _ c3Known _ c3Roots c3All
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp [c3Cuts]

def c4Stock : List Nat := [15, 450, 6276, 37128]
def c4Fact : (Nat × List Nat × Nat × Nat) := (0x99cf,c4Stock,5,0x1143)
def c4Cuts : List (Nat × List Nat × Nat × Nat) := [c0Fact, c2Fact]

def c4Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 6, 8, 12, 0, 1, 6, 8, 12, 0, 1, 2, 3, 7, 11, 15, 2, 3, 7, 11, 15, 2, 3], rfl⟩

theorem c4Known : Known c4Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) c2Lower) c0Lower)

def c4Data (_ : Nat) : Nat × Nat := (0,0)

def c4Links (_ _ : Nat) : Option (Nat × Nat) := none

def c4Tags := dagTraceTags 0x99cf 25 (dagTagBases c4Stock 0xffc0007c000001fffc00003ff 0x94a52935ad6b4842108318c63 25) 4 c4Data
def c4States := dagTrace 0x99cf c4Stock 4 c4Data

def c4Picks (_ : Nat) : Nat := 0
def c4Check (i : Nat) := dagCheckNode 0x99cf 0x1143 c4Chart (dagKnownCloses 0x1143 (pickedBounds (c4Picks i) c4Cuts)) 0 c4States noMoves c4Links (0x1e0c058300e0c01830040c078201608038200608010201e06058180e06018180406078041601038040601010041e00058000e00018000400, 25) c4Tags i

def c4Root (t : Nat) : Bool :=
  let st := rootState c4Stock 4 t
  !dagAllowedRoot [] st.2.1 || dagLocal 0x99cf 0x1143 c4Chart (dagKnownCloses 0x1143 c4Cuts) st || (dagRef 0 c4States noMoves c4Links 0) t st

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4RootB0 : treeBlock 0 16 c4Root = true := by decide +kernel

theorem c4Roots : dagCheckRoots 0x99cf 0x1143 c4Chart (dagKnownCloses 0x1143 c4Cuts) [] (dagRef 0 c4States noMoves c4Links 0) c4Stock 4 = true := c4RootB0
theorem c4All : treeBlock 0 0 c4Check = true := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c4Lower : Lower 0x99cf c4Stock 0x1143 5 := by
  apply lowerDag (picks := c4Picks) _ _ _ _ (noAutos 0x99cf 0x1143 21) _ _ _ c4Known _ c4Roots c4All
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c4Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def c5Stock : List Nat := [23, 706, 10372, 270864]
def c5Fact : (Nat × List Nat × Nat × Nat) := (0x42ad7,c5Stock,5,0x2053)
def c5Cuts : List (Nat × List Nat × Nat × Nat) := [c1Fact, c3Fact]

def c5Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 4, 6, 13, 0, 1, 4, 6, 13, 0, 1, 2, 7, 9, 11, 18, 2, 7, 9, 11, 18, 2, 7], rfl⟩

theorem c5Known : Known c5Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) c3Lower) c1Lower)

def c5Data (_ : Nat) : Nat × Nat := (0,0)

def c5Links (_ _ : Nat) : Option (Nat × Nat) := none

def c5Tags := dagTraceTags 0x42ad7 25 (dagTagBases c5Stock 0xf83e007c000001f07c0007fff 0xa5294a2d6b5acc6318c108421 25) 4 c5Data
def c5States := dagTrace 0x42ad7 c5Stock 4 c5Data

def c5Picks (_ : Nat) : Nat := 0
def c5Check (i : Nat) := dagCheckNode 0x42ad7 0x2053 c5Chart (dagKnownCloses 0x2053 (pickedBounds (c5Picks i) c5Cuts)) 0 c5States noMoves c5Links (0x240d05834120d03834040d090181606048180e06010182404058101204038100404090041601048040e01010042400058001200038000400, 25) c5Tags i

def c5Root (t : Nat) : Bool :=
  let st := rootState c5Stock 4 t
  !dagAllowedRoot [] st.2.1 || dagLocal 0x42ad7 0x2053 c5Chart (dagKnownCloses 0x2053 c5Cuts) st || (dagRef 0 c5States noMoves c5Links 0) t st

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5RootB0 : treeBlock 0 16 c5Root = true := by decide +kernel

theorem c5Roots : dagCheckRoots 0x42ad7 0x2053 c5Chart (dagKnownCloses 0x2053 c5Cuts) [] (dagRef 0 c5States noMoves c5Links 0) c5Stock 4 = true := c5RootB0
theorem c5All : treeBlock 0 0 c5Check = true := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c5Lower : Lower 0x42ad7 c5Stock 0x2053 5 := by
  apply lowerDag (picks := c5Picks) _ _ _ _ (noAutos 0x42ad7 0x2053 21) _ _ _ c5Known _ c5Roots c5All
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c5Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def c6Stock : List Nat := [39, 1218, 18564, 1066016]
def c6Fact : (Nat × List Nat × Nat × Nat) := (0x104ce7,c6Stock,3,0x463)
def c6Cuts : List (Nat × List Nat × Nat × Nat) := []

def c6Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 5, 6, 10, 0, 1, 5, 6, 10, 0, 1, 2, 7, 11, 14, 20, 2, 7, 11, 14, 20, 2, 7], rfl⟩

theorem c6Known : Known c6Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))

def c6Data (_ : Nat) : Nat × Nat := (0,0)

def c6Links (_ _ : Nat) : Option (Nat × Nat) := none

def c6Tags := dagTraceTags 0x104ce7 25 (dagTagBases c6Stock 0xf83e000000003ff07c0007fff 0xc6318c3def7bc421084108421 25) 2 c6Data
def c6States := dagTrace 0x104ce7 c6Stock 2 c6Data

def c6Picks (_ : Nat) : Nat := 0
def c6Check (i : Nat) := dagCheckNode 0x104ce7 0x463 c6Chart (dagKnownCloses 0x463 (pickedBounds (c6Picks i) c6Cuts)) 0 c6States noMoves c6Links (0x280a07028160a03828040a0a0181c06058180e060101828050701416050381404050a0041c01058040e01010042800070001600038000400, 25) c6Tags i

def c6Root (t : Nat) : Bool :=
  let st := rootState c6Stock 2 t
  !dagAllowedRoot [] st.2.1 || dagLocal 0x104ce7 0x463 c6Chart (dagKnownCloses 0x463 c6Cuts) st || (dagRef 0 c6States noMoves c6Links 0) t st

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6RootB0 : treeBlock 0 16 c6Root = true := by decide +kernel

theorem c6Roots : dagCheckRoots 0x104ce7 0x463 c6Chart (dagKnownCloses 0x463 c6Cuts) [] (dagRef 0 c6States noMoves c6Links 0) c6Stock 2 = true := c6RootB0
theorem c6All : treeBlock 0 0 c6Check = true := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c6Lower : Lower 0x104ce7 c6Stock 0x463 3 := by
  apply lowerDag (picks := c6Picks) _ _ _ _ (noAutos 0x104ce7 0x463 21) _ _ _ c6Known _ c6Roots c6All
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp [c6Cuts]

def c7Stock : List Nat := [27, 834, 98568, 328208]
def c7Fact : (Nat × List Nat × Nat × Nat) := (0x5835b,c7Stock,5,0x153)
def c7Cuts : List (Nat × List Nat × Nat × Nat) := []

def c7Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 4, 6, 8, 0, 1, 4, 6, 8, 0, 1, 3, 9, 15, 16, 18, 3, 9, 15, 16, 18, 3, 9], rfl⟩

theorem c7Known : Known c7Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))

def c7Data (i : Nat) : Nat × Nat :=
  let v := unpack 0x1e 5 (i - 0)
  (v &&& 1, wideToken (v >>> 1))

def c7Links (i t : Nat) : Option (Nat × Nat) := dagLookupLinks 0x9 0xf 2 1 4 1 0 1 (i - 0) (compactToken t)

def c7Tags := dagTraceTags 0x5835b 25 (dagTagBases c7Stock 0x3e007c00003ff07c0007fff 0xd6b5ad35ad6b4421084108421 25) 4 c7Data
def c7States := dagTrace 0x5835b c7Stock 4 c7Data

def c7Picks (_ : Nat) : Nat := 0
def c7Check (i : Nat) := dagCheckNode 0x5835b 0x153 c7Chart (dagKnownCloses 0x153 (pickedBounds (c7Picks i) c7Cuts)) 1 c7States noMoves c7Links (0x2408080201e08048200608090182006078181206018182404080101e04048100604090042001078041201018042400080001e00048000600, 25) c7Tags i

def c7Root (t : Nat) : Bool :=
  let st := rootState c7Stock 4 t
  !dagAllowedRoot [] st.2.1 || dagLocal 0x5835b 0x153 c7Chart (dagKnownCloses 0x153 c7Cuts) st || (dagRef 1 c7States noMoves c7Links 0) t st

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c7RootB0 : treeBlock 0 16 c7Root = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c7NodeB0 : treeBlock 0 1 c7Check = true := by decide +kernel

theorem c7Roots : dagCheckRoots 0x5835b 0x153 c7Chart (dagKnownCloses 0x153 c7Cuts) [] (dagRef 1 c7States noMoves c7Links 0) c7Stock 4 = true := c7RootB0
theorem c7All : treeBlock 0 1 c7Check = true := c7NodeB0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c7Lower : Lower 0x5835b c7Stock 0x153 5 := by
  apply lowerDag (picks := c7Picks) _ _ _ _ (noAutos 0x5835b 0x153 21) _ _ _ c7Known _ c7Roots c7All
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp [c7Cuts]

def c8Stock : List Nat := [43, 1346, 164104, 1180704]
def c8Fact : (Nat × List Nat × Nat × Nat) := (0x12856b,c8Stock,3,0x563)
def c8Cuts : List (Nat × List Nat × Nat × Nat) := []

def c8Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 5, 6, 8, 10, 0, 1, 5, 6, 8, 10, 3, 15, 17, 20, 3, 15, 17, 20, 3, 15, 17, 20], rfl⟩

theorem c8Known : Known c8Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))

def c8Data (_ : Nat) : Nat × Nat := (0,0)

def c8Links (_ _ : Nat) : Option (Nat × Nat) := none

def c8Tags := dagTraceTags 0x12856b 24 (dagTagBases c8Stock 0xf00f000f0000fff0f0000fff 0xcccccc777777000000111111 24) 2 c8Data
def c8States := dagTrace 0x12856b c8Stock 2 c8Data

def c8Picks (_ : Nat) : Nat := 0
def c8Check (i : Nat) := dagCheckNode 0x12856b 0x563 c8Chart (dagKnownCloses 0x563 (pickedBounds (c8Picks i) c8Cuts)) 0 c8States noMoves c8Links (0xa028220a07828060a0a02022080782006080a01822060781806060a01422050781406050a00422010780406010a0002200078000600, 24) c8Tags i

def c8Root (t : Nat) : Bool :=
  let st := rootState c8Stock 2 t
  !dagAllowedRoot [] st.2.1 || dagLocal 0x12856b 0x563 c8Chart (dagKnownCloses 0x563 c8Cuts) st || (dagRef 0 c8States noMoves c8Links 0) t st

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8RootB0 : treeBlock 0 16 c8Root = true := by decide +kernel

theorem c8Roots : dagCheckRoots 0x12856b 0x563 c8Chart (dagKnownCloses 0x563 c8Cuts) [] (dagRef 0 c8States noMoves c8Links 0) c8Stock 2 = true := c8RootB0
theorem c8All : treeBlock 0 0 c8Check = true := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c8Lower : Lower 0x12856b c8Stock 0x563 3 := by
  apply lowerDag (picks := c8Picks) _ _ _ _ (noAutos 0x12856b 0x563 21) _ _ _ c8Known _ c8Roots c8All
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp [c8Cuts]

def c9Stock : List Nat := [51, 1602, 786960, 1573920]
def c9Fact : (Nat × List Nat × Nat × Nat) := (0x1c0673,c9Stock,3,0x473)
def c9Cuts : List (Nat × List Nat × Nat × Nat) := []

def c9Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 4, 5, 6, 10, 0, 1, 4, 5, 6, 10, 9, 18, 19, 20, 9, 18, 19, 20, 9, 18, 19, 20], rfl⟩

theorem c9Known : Known c9Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))

def c9Data (_ : Nat) : Nat × Nat := (0,0)

def c9Links (_ _ : Nat) : Option (Nat × Nat) := none

def c9Tags := dagTraceTags 0x1c0673 24 (dagTagBases c9Stock 0xf0f000000f00ff00f000ffff 0xcccccc777777111111000000 24) 2 c9Data
def c9States := dagTrace 0x1c0673 c9Stock 2 c9Data

def c9Picks (_ : Nat) : Nat := 0
def c9Check (i : Nat) := dagCheckNode 0x1c0673 0x473 c9Chart (dagKnownCloses 0x473 (pickedBounds (c9Picks i) c9Cuts)) 0 c9States noMoves c9Links (0xa028260a09028120a0a01826060901812060a01426050901412050a01026040901012040a00426010900412010a0002600090001200, 24) c9Tags i

def c9Root (t : Nat) : Bool :=
  let st := rootState c9Stock 2 t
  !dagAllowedRoot [] st.2.1 || dagLocal 0x1c0673 0x473 c9Chart (dagKnownCloses 0x473 c9Cuts) st || (dagRef 0 c9States noMoves c9Links 0) t st

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c9RootB0 : treeBlock 0 16 c9Root = true := by decide +kernel

theorem c9Roots : dagCheckRoots 0x1c0673 0x473 c9Chart (dagKnownCloses 0x473 c9Cuts) [] (dagRef 0 c9States noMoves c9Links 0) c9Stock 2 = true := c9RootB0
theorem c9All : treeBlock 0 0 c9Check = true := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c9Lower : Lower 0x1c0673 c9Stock 0x473 3 := by
  apply lowerDag (picks := c9Picks) _ _ _ _ (noAutos 0x1c0673 0x473 21) _ _ _ c9Known _ c9Roots c9All
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp [c9Cuts]

def c10Stock : List Nat := [29, 14340, 102408, 335888]
def c10Fact : (Nat × List Nat × Nat × Nat) := (0x5b81d,c10Stock,6,0x3011)
def c10Cuts : List (Nat × List Nat × Nat × Nat) := [c0Fact, c1Fact]

def c10Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 4, 12, 13, 0, 4, 12, 13, 0, 4, 12, 13, 2, 3, 11, 15, 16, 18, 2, 3, 11, 15, 16, 18], rfl⟩

theorem c10Known : Known c10Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) c1Lower) c0Lower)

def c10Data (i : Nat) : Nat × Nat :=
  let v := unpack 0x46129224420878 11 (i - 0)
  (v &&& 7, wideToken (v >>> 3))

def c10Links (i t : Nat) : Option (Nat × Nat) := dagLookupLinks 0xa28a28301 0x48c6528488400f 6 3 8 3 0 3 (i - 0) (compactToken t)

def c10Tags := dagTraceTags 0x5b81d 24 (dagTagBases c10Stock 0xfc0fc003f000fff000000fff 0xc30c3069a69a1451450c30c3 24) 5 c10Data
def c10States := dagTrace 0x5b81d c10Stock 5 c10Data

def c10Picks (i : Nat) : Nat :=
  let j := unpack 0x9 2 (i - 0)
  unpack 0x1c 2 (j - 0)
def c10Check (i : Nat) := dagCheckNode 0x5b81d 0x3011 c10Chart (dagKnownCloses 0x3011 (pickedBounds (c10Picks i) c10Cuts)) 5 c10States noMoves c10Links (0x9034200d07834160d01834040d09030200c07830160c01830040c090102004078101604018100404090002000078001600018000400, 24) c10Tags i

def c10Root (t : Nat) : Bool :=
  let st := rootState c10Stock 5 t
  !dagAllowedRoot [] st.2.1 || dagLocal 0x5b81d 0x3011 c10Chart (dagKnownCloses 0x3011 c10Cuts) st || (dagRef 5 c10States noMoves c10Links 0) t st

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10RootB0 : treeBlock 0 16 c10Root = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10NodeB0 : treeBlock 0 5 c10Check = true := by decide +kernel

theorem c10Roots : dagCheckRoots 0x5b81d 0x3011 c10Chart (dagKnownCloses 0x3011 c10Cuts) [] (dagRef 5 c10States noMoves c10Links 0) c10Stock 5 = true := c10RootB0
theorem c10All : treeBlock 0 5 c10Check = true := c10NodeB0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c10Lower : Lower 0x5b81d c10Stock 0x3011 6 := by
  apply lowerDag (picks := c10Picks) _ _ _ _ (noAutos 0x5b81d 0x3011 21) _ _ _ c10Known _ c10Roots c10All
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c10Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def c11Stock : List Nat := [45, 22532, 167944, 1196064]
def c11Fact : (Nat × List Nat × Nat × Nat) := (0x12d82d,c11Stock,5,0x1021)
def c11Cuts : List (Nat × List Nat × Nat × Nat) := [c0Fact]

def c11Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 5, 12, 0, 5, 12, 0, 5, 12, 0, 5, 12, 2, 3, 11, 14, 15, 17, 20, 2, 3, 11, 14, 15], rfl⟩

theorem c11Known : Known c11Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) c0Lower)

def c11Data (i : Nat) : Nat × Nat :=
  let v := unpack 0x8814610f1091041038 12 (i - 0)
  (v &&& 7, wideToken (v >>> 3))

def c11Links (i t : Nat) : Option (Nat × Nat) := dagLookupLinks 0x30c30c30341 0xb1088c61e412208007 6 3 9 3 0 3 (i - 0) (compactToken t)

def c11Tags := dagTraceTags 0x12d82d 21 (dagTagBases c11Stock 0x1fc07f0003f800003fff 0xd1a343264c868d1a0c183 21) 4 c11Data
def c11States := dagTrace 0x12d82d c11Stock 4 c11Data

def c11Picks (_ : Nat) : Nat := 0
def c11Check (i : Nat) := dagCheckNode 0x12d82d 0x1021 c11Chart (dagKnownCloses 0x1021 (pickedBounds (c11Picks i) c11Cuts)) 6 c11States noMoves c11Links (0x280c088301e0c07030160c01830040c0a0142205078141c05058140605010142800088001e00070001600018000400, 21) c11Tags i

def c11Root (t : Nat) : Bool :=
  let st := rootState c11Stock 4 t
  !dagAllowedRoot [] st.2.1 || dagLocal 0x12d82d 0x1021 c11Chart (dagKnownCloses 0x1021 c11Cuts) st || (dagRef 6 c11States noMoves c11Links 0) t st

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c11RootB0 : treeBlock 0 16 c11Root = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c11NodeB0 : treeBlock 0 6 c11Check = true := by decide +kernel

theorem c11Roots : dagCheckRoots 0x12d82d 0x1021 c11Chart (dagKnownCloses 0x1021 c11Cuts) [] (dagRef 6 c11States noMoves c11Links 0) c11Stock 4 = true := c11RootB0
theorem c11All : treeBlock 0 6 c11Check = true := c11NodeB0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c11Lower : Lower 0x12d82d c11Stock 0x1021 5 := by
  apply lowerDag (picks := c11Picks) _ _ _ _ (noAutos 0x12d82d 0x1021 21) _ _ _ c11Known _ c11Roots c11All
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c11Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def c12Stock : List Nat := [53, 26628, 794640, 1589280]
def c12Fact : (Nat × List Nat × Nat × Nat) := (0x1c6835,c12Stock,4,0x2031)
def c12Cuts : List (Nat × List Nat × Nat × Nat) := [c1Fact]

def c12Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 4, 5, 13, 0, 4, 5, 13, 0, 4, 5, 13, 2, 11, 14, 18, 19, 20, 2, 11, 14, 18, 19, 20], rfl⟩

theorem c12Known : Known c12Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) c1Lower)

def c12Data (_ : Nat) : Nat × Nat := (0,0)

def c12Links (_ _ : Nat) : Option (Nat × Nat) := none

def c12Tags := dagTraceTags 0x1c6835 24 (dagTagBases c12Stock 0x3f000fc0fc0fc000003ffff 0xd34d346186181c71c7041041 24) 3 c12Data
def c12States := dagTrace 0x1c6835 c12Stock 3 c12Data

def c12Picks (_ : Nat) : Nat := 0
def c12Check (i : Nat) := dagCheckNode 0x1c6835 0x2031 c12Chart (dagKnownCloses 0x2031 (pickedBounds (c12Picks i) c12Cuts)) 0 c12States noMoves c12Links (0xa034260d090341c0d05834040d0a0142605090141c050581404050a0102604090101c040581004040a0002600090001c00058000400, 24) c12Tags i

def c12Root (t : Nat) : Bool :=
  let st := rootState c12Stock 3 t
  !dagAllowedRoot [] st.2.1 || dagLocal 0x1c6835 0x2031 c12Chart (dagKnownCloses 0x2031 c12Cuts) st || (dagRef 0 c12States noMoves c12Links 0) t st

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12RootB0 : treeBlock 0 16 c12Root = true := by decide +kernel

theorem c12Roots : dagCheckRoots 0x1c6835 0x2031 c12Chart (dagKnownCloses 0x2031 c12Cuts) [] (dagRef 0 c12States noMoves c12Links 0) c12Stock 3 = true := c12RootB0
theorem c12All : treeBlock 0 0 c12Check = true := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c12Lower : Lower 0x1c6835 c12Stock 0x2031 4 := by
  apply lowerDag (picks := c12Picks) _ _ _ _ (noAutos 0x1c6835 0x2031 21) _ _ _ c12Known _ c12Roots c12All
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c12Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def c13Stock : List Nat := [960, 14464, 102656, 336384]
def c13Fact : (Nat × List Nat × Nat × Nat) := (0x5bbc0,c13Stock,6,0x3140)
def c13Cuts : List (Nat × List Nat × Nat × Nat) := [c2Fact, c3Fact]

def c13Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 8, 12, 13, 6, 8, 12, 13, 6, 8, 12, 13, 7, 9, 11, 15, 16, 18, 7, 9, 11, 15, 16, 18], rfl⟩

theorem c13Known : Known c13Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) c3Lower) c2Lower)

def c13Data (i : Nat) : Nat × Nat :=
  let v := unpack 0x4611d224420878 11 (i - 0)
  (v &&& 7, wideToken (v >>> 3))

def c13Links (i t : Nat) : Option (Nat × Nat) := dagLookupLinks 0xa28a28301 0x48c63a8488400f 6 3 8 3 0 3 (i - 0) (compactToken t)

def c13Tags := dagTraceTags 0x5bbc0 24 (dagTagBases c13Stock 0xfc000003ffc0fff000000fff 0xcb2cb26186181451450c30c3 24) 5 c13Data
def c13States := dagTrace 0x5bbc0 c13Stock 5 c13Data

def c13Picks (i : Nat) : Nat :=
  let j := unpack 0x9 2 (i - 0)
  unpack 0x2c 2 (j - 0)
def c13Check (i : Nat) := dagCheckNode 0x5bbc0 0x3140 c13Chart (dagKnownCloses 0x3140 (pickedBounds (c13Picks i) c13Cuts)) 5 c13States noMoves c13Links (0x9034200d07834160d048340e0d09030200c07830160c048300e0c090202008078201608048200e08090182006078181606048180e06, 24) c13Tags i

def c13Root (t : Nat) : Bool :=
  let st := rootState c13Stock 5 t
  !dagAllowedRoot [] st.2.1 || dagLocal 0x5bbc0 0x3140 c13Chart (dagKnownCloses 0x3140 c13Cuts) st || (dagRef 5 c13States noMoves c13Links 0) t st

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c13RootB0 : treeBlock 0 16 c13Root = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c13NodeB0 : treeBlock 0 5 c13Check = true := by decide +kernel

theorem c13Roots : dagCheckRoots 0x5bbc0 0x3140 c13Chart (dagKnownCloses 0x3140 c13Cuts) [] (dagRef 5 c13States noMoves c13Links 0) c13Stock 5 = true := c13RootB0
theorem c13All : treeBlock 0 5 c13Check = true := c13NodeB0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c13Lower : Lower 0x5bbc0 c13Stock 0x3140 6 := by
  apply lowerDag (picks := c13Picks) _ _ _ _ (noAutos 0x5bbc0 0x3140 21) _ _ _ c13Known _ c13Roots c13All
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c13Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel

def c14Stock : List Nat := [1472, 22656, 168192, 1197056]
def c14Fact : (Nat × List Nat × Nat × Nat) := (0x12ddc0,c14Stock,4,0x1540)
def c14Cuts : List (Nat × List Nat × Nat × Nat) := [c2Fact]

def c14Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 8, 10, 12, 6, 8, 10, 12, 6, 8, 10, 12, 7, 11, 14, 15, 17, 20, 7, 11, 14, 15, 17, 20], rfl⟩

theorem c14Known : Known c14Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) c2Lower)

def c14Data (_ : Nat) : Nat × Nat := (0,0)

def c14Links (_ _ : Nat) : Option (Nat × Nat) := none

def c14Tags := dagTraceTags 0x12ddc0 24 (dagTagBases c14Stock 0x3f000fc0fc0fc000003ffff 0xd34d346186181c71c7041041 24) 3 c14Data
def c14States := dagTrace 0x12ddc0 c14Stock 3 c14Data

def c14Picks (_ : Nat) : Nat := 0
def c14Check (i : Nat) := dagCheckNode 0x12ddc0 0x1540 c14Chart (dagKnownCloses 0x1540 (pickedBounds (c14Picks i) c14Cuts)) 0 c14States noMoves c14Links (0xa030220c078301c0c058300e0c0a028220a078281c0a058280e0a0a0202208078201c08058200e080a0182206078181c06058180e06, 24) c14Tags i

def c14Root (t : Nat) : Bool :=
  let st := rootState c14Stock 3 t
  !dagAllowedRoot [] st.2.1 || dagLocal 0x12ddc0 0x1540 c14Chart (dagKnownCloses 0x1540 c14Cuts) st || (dagRef 0 c14States noMoves c14Links 0) t st

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c14RootB0 : treeBlock 0 16 c14Root = true := by decide +kernel

theorem c14Roots : dagCheckRoots 0x12ddc0 0x1540 c14Chart (dagKnownCloses 0x1540 c14Cuts) [] (dagRef 0 c14States noMoves c14Links 0) c14Stock 3 = true := c14RootB0
theorem c14All : treeBlock 0 0 c14Check = true := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c14Lower : Lower 0x12ddc0 c14Stock 0x1540 4 := by
  apply lowerDag (picks := c14Picks) _ _ _ _ (noAutos 0x12ddc0 0x1540 21) _ _ _ c14Known _ c14Roots c14All
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c14Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def c15Stock : List Nat := [1728, 26752, 795136, 1590272]
def c15Fact : (Nat × List Nat × Nat × Nat) := (0x1c6ec0,c15Stock,5,0x2440)
def c15Cuts : List (Nat × List Nat × Nat × Nat) := [c3Fact]

def c15Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 10, 13, 6, 10, 13, 6, 10, 13, 6, 10, 13, 7, 9, 11, 14, 18, 19, 20, 7, 9, 11, 14, 18], rfl⟩

theorem c15Known : Known c15Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) c3Lower)

def c15Data (i : Nat) : Nat × Nat :=
  let v := unpack 0x8814610f1091041038 12 (i - 0)
  (v &&& 7, wideToken (v >>> 3))

def c15Links (i t : Nat) : Option (Nat × Nat) := dagLookupLinks 0x30c30c30341 0xb1088c61e412208007 6 3 9 3 0 3 (i - 0) (compactToken t)

def c15Tags := dagTraceTags 0x1c6ec0 21 (dagTagBases c15Stock 0x1fc07f0003f800003fff 0xd1a343264c868d1a0c183 21) 4 c15Data
def c15States := dagTrace 0x1c6ec0 c15Stock 4 c15Data

def c15Picks (_ : Nat) : Nat := 0
def c15Check (i : Nat) := dagCheckNode 0x1c6ec0 0x2440 c15Chart (dagKnownCloses 0x2440 (pickedBounds (c15Picks i) c15Cuts)) 6 c15States noMoves c15Links (0x280d09834240d07034160d048340e0d0a028260a090281c0a05828120a038282806098182406070181606048180e06, 21) c15Tags i

def c15Root (t : Nat) : Bool :=
  let st := rootState c15Stock 4 t
  !dagAllowedRoot [] st.2.1 || dagLocal 0x1c6ec0 0x2440 c15Chart (dagKnownCloses 0x2440 c15Cuts) st || (dagRef 6 c15States noMoves c15Links 0) t st

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c15RootB0 : treeBlock 0 16 c15Root = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c15NodeB0 : treeBlock 0 6 c15Check = true := by decide +kernel

theorem c15Roots : dagCheckRoots 0x1c6ec0 0x2440 c15Chart (dagKnownCloses 0x2440 c15Cuts) [] (dagRef 6 c15States noMoves c15Links 0) c15Stock 4 = true := c15RootB0
theorem c15All : treeBlock 0 6 c15Check = true := c15NodeB0

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c15Lower : Lower 0x1c6ec0 c15Stock 0x2440 5 := by
  apply lowerDag (picks := c15Picks) _ _ _ _ (noAutos 0x1c6ec0 0x2440 21) _ _ _ c15Known _ c15Roots c15All
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c15Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel

def c16Stock : List Nat := [31, 962, 14468, 102664, 336400]
def c16Fact : (Nat × List Nat × Nat × Nat) := (0x5bbdf,c16Stock,9,0x3153)
def c16Cuts : List (Nat × List Nat × Nat × Nat) := [c10Fact, c13Fact, c4Fact, c5Fact, c7Fact, c0Fact, c1Fact, c2Fact, c3Fact]

def c16Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 4, 6, 8, 12, 13, 0, 1, 4, 6, 8, 2, 3, 7, 9, 11, 15, 16, 18, 2, 3, 7, 9], rfl⟩

theorem c16Known : Known c16Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) c3Lower) c2Lower) c1Lower) c0Lower) c7Lower) c5Lower) c4Lower) c13Lower) c10Lower)

def c16Links (i t : Nat) : Option (Nat × Nat) := (if i < 320 then (if i < 128 then (if i < 64 then dagLookupLinks 0xf3cf3cf3cf3cf3cf3cf3cf3cf3cf3ce75d34d34d34d31b6cb2cb2cb2cb2996492486075c71955450e248208208205101 0x528002848011180084e0030400102000c1c0040e00328001228004900100400003000118a941f 6 2 10 10 1 2 (i - 0) (compactToken t) else dagLookupLinks 0x8a3051f93d270ac216221b38a610931021c4254480901202404809012024040880100200400800e21c0380610c0180288500a0104200400620c0180210400801002004008010020040080100200400440801000200000000 0x31220181940be4a85e2302e0241748c0b60905e2542e918171190b68805a2302c83c1600809cca0404681d2200e02a0500f04d0482602304408096ca0482301f8540e40808aca0444402193c1089d078460340a42084c0ec1e05209423046060100c19405e8d02e288169180b008036ca0172540a91804812032ca0162540a118060260200900a0200991803c1202a4a8132300923203d1001c4600d078058110181c010080070400383801ca000808006280030200141c 11 4 10 10 1 4 (i - 64) (compactToken t)) else (if i < 192 then dagLookupLinks 0xa4506733898cc26129944a2351188442210980be5f0f878ba5d0e870b81b2d868b41a0d0612c960a9542a150a14ca6130984c26130984c261309148208f27838988b251281404c04 0x741c0448c0224900e020085200405001f2801023007d2403c1801d0a00e06806810030180186600ba480341002ccc00c040058200519802690011240083300301c01ecc00e48006b30030a00169000a482363281a1190c68845307837025068080d68a8622300483812c12 9 3 10 10 1 3 (i - 128) (compactToken t) else (if i < 256 then dagLookupLinks 0x8484817d7c7c7674716d666157544e4c4c4c4c4c4942404040403d3c3c393534312d2c2c292828282524242117110d0c0c0c0c0c0c0c0c090805040404040100 0xd0a006a8a034460198500cc2806008032280178200b0100648c02e0d0188500b8340621402b450151500a4280381a0294600f15009c280504e027490130380801c04a4e0232500f8380959c03c0e0244501194008d24 8 2 10 10 1 2 (i - 192) (compactToken t) else dagLookupLinks 0xa8a59e969494919090909090908a85817d79757471707070706a65615d5c5c5c5c5c59585554514d4948453e36312d2925212020201a18121010100d09050401 0x21a301092405414041280290201441009c9004b0d025240141200a0cc04f040252280f8ac07a500370a024820129200921a03c2502403811c1084e080446701b038118a80640c0402401f8380f8a007a5003c2501d92809c10074480390701a2300cc1c06c0e0382401b8500d894 8 2 10 10 1 2 (i - 256) (compactToken t)))) else (if i < 512 then (if i < 384 then dagLookupLinks 0xc376cd5a95274991162418101ebc78f1e3c78f1e3c78f1e3c78e5c3870e1c3870e1c3870e1c3870e192d58a54223460a942850a142234482 0x10c01085c0842d04030a4817d240b2080580400c8390d094866084360402b338084100ae4a0552802b240080100464a01f0402a940150240a84e04649022a4814c10 7 2 10 10 1 2 (i - 320) (compactToken t) else (if i < 448 then dagLookupLinks 0xf8f8f8f1e9e8e1e0c4b2a99a918981797871696160605958585851505050494848484848483a383838383838383838383838383838383838382a1a1818111002 0x6a0902513906d148a85006a250348501281c0948a0692721f821114a00d00e44425033928198948824a43b04032020194280c81403904031838188a08c40e0600a00d8390c8940c20e431040309410bc10 8 3 10 10 1 3 (i - 384) (compactToken t) else dagLookupLinks 0xb71ad06b212c04aaaea05a51a8869b3a4d08dae1707eb9dee6f45a4c64a58285c255ab50b13854a9d1c744190273e90e6a35a0bae2c14a0824208461c2868417944c910943470a181c607001c007001a10604142048410103840e0030408202000800184060010404001000400084001 0x2d30c15e230b40645541da0809493020b3c305748c2b21b15407683025250082cd0c161254ae11940c122cb0c15b230ac06d414122c0ca15f488af232575102b85095b230ad06455c2a9900e9530464881156618ab0ca159440ac11855c082ad0c155494aa22054c8c2a41b546048a74305259429a931482ba6f9445302a2630c144678a1b324992123c88142278861183f4351ea191410987503d3101d9ba094880209fc304f99427a9113c4848e220450a222e50877280859183f035276191030a87483d3141d9bc094890209d4304cd942729111b440869424288c270190e807a6303a37812914041318609833c4bd9925c8b12d4543ca2846910224571092308106c4b0290f0140e707a6383a37412916041268608fb2844126210881252b89215a48c8c2021b0e30a8758523701e24409121046438104799423a9311c4688da324691021e5109a2308c86a46032200150f90747983436c1290c041168608ab284511a2268c877460892204449d2204890f2308706c3fc2a20e148f8074790343841298008c850208632842d1a2148c909440841222688c1fc150f7074788343801297e08c840208343041594208931034688122040491200460ff0a87f0103f6181f8cf0fb6507d22a3e5101f0570f72307b06c3d6181e8cf0f34407915c3c48c1e01b0ef078770241d8101d50c0e96787433a39d941cc908e54547222038c9d1c4460e10d870011376189bccf0de6746eb29371219b6880dc2765592c2ac951b6464da0d86d0543521819e880c72585d9182d41e1b10c0d34646722035caa18c4b0ba2305a03c35a181a48c8cd4406a95431496172460b30786a43033110192570c42585c1182c81e19eca0ce46866a3233110196550c82885b11832a18192880c82305602431e1818ccf0c56746232830d211848a8c1440601442fc8c156090bc6745db282e91a1728c8b84405b95a2d88c152090b58605a33c2cd9d164ca0b1454582202bcae15c510ad2305606c2ac1e156090aa0345481028594132460900a4458252080814ecc8a66504f92a2608c11e148a50984502520c08148cc87466051b282749512e460a20984482420c080e6cc0a16504b1182482a110090820204d3321c920132880982584b92a2588c12a130910784682220408128ca0932884911824408120ca08f468472202348c1181507166045b282291a1128c8884404393a2188c10a0f0840224122120c961064a882230408106e1950feca5b428ed613e6908d0fc460780483ea321f1102f04b9772343d9181e8120ea8c8734404f12e26c8d0e446071048368601c0940e05606f04037820098100ce8c06d07033140144100320e4520420c9281b094 14 5 10 10 1 5 (i - 448) (compactToken t))) else (if i < 576 then dagLookupLinks 0x808dfe27e89f437d01ee37a89ea07a81ea07a81ea07a81ea07a81ea07a05e427711d637581d607581d037401ce17289c436f8dba26e81ba0673d8a95ea17435b8d683581142f4e152e549151863cccec3398ce0331b4a8f25a48a620147081a1062315984e4120c4040ba4226051c00a 0x240d411f4507103845d9c9b40810d6a06d0203f1a820e560f60a076b483b1981d6900df69255838364b41a6ce0af07069350344a81804a0ae070681682fc9415a0e0be2e05e9582a8281510e0a08704fa3027a1c13a920850404e43826da41080808f490460396fe18366ce9a0650e824b4fca239e4b4a6230b306c4e82a39c0f1cd07440039360121ac088a3020e54306c11933c881c9258e386a714322700f1c80445101071a1835e8c99d440e29554ec9694a461c4078e182470910b824b1c10789b92a6708ca6a0919b442a292c4d01eb7f0c19a4429f12c4cc1eb7ecd1bf664cca206e4ad0fe565b727a9892d2848c36e195b90a63f8504c41e9a8090d4044508116f5943308856b28aa212c4c01e37aca197440de14550c9625e0f1b9860cb2215d8aeaa24b12c078dbc306d91532a8856a2baa092c6d41e3670c5aa668d93286c522346881b02a8d713d45c96a964ac772524f9185cc3535e191ad0a88683c5281d9a6090d20444e8106ae18354cf1a92b8d443069d9eac8571a6860d2b3d588363410c19f458cd220678aab264f498230b906a674323241315c07a670243341112e04199650cc23465d15b2855560288cb12a1f894932461910c8c60526082632a0d4cf0486602225808328ca193468c923264510ab45158b2564a9186401e31e0918e860c6a2161cad9f64b48e230b886c63a18318881892ba7e92d2408c31aca172464c622062caa31051186256469185bc1e3150c189440c41185b81eb0f0c187650c3220616183088c9834427a12c5fc1e0fa0e1824427a92c5f81e0f80e183464c12206001e2fa50981254c01193c0122fece97e650bea345f1102f65117a230bc83d3b8128ec08175860b9a325c9102e8554fc25a479185c6182e04a96f230b706c5b41d9ec0948c020b3c30595942d89316b468b0119324352ac1496a06a8102524808 14 5 10 10 1 5 (i - 512) (compactToken t) else (if i < 640 then dagLookupLinks 0xdc762d2f33c6f03baee1b2ebaaaa93a4282a02729c27096e51942498961282608821f3789d9745c9721c8721b36c1a266591641745513b48d12424fa38ccb2ccb02a4a8268981f06312c330a41304002 0x1ae6a0d6a61438103504a1ac0d0d30386a92434e4a1a5070d5339590b8ac6561a3462859284281c3485050c2508483868d2433ece1a2490d083960c903061259c250ce03866d983349215b07064971558ac19056553280b9b513e0942e0144f7250b6850611a89e44a17d0d0c08505ec1c9e24a17a070bb0505cda8a0e4a170100b93385bc342da205520d2ac080590ac2c650162040b0a613fc109fc08152070a734831ca02a21a0b5040a834852d2418c500b4040a5248314a01660814f660621402c81028e560b10405802052d9c15e0814a6a0601282b8102928a0bf2505682052114158201460d0a3a402b04028c1a13e880a2b30454b820a201404b0899583d02426e8c1362809a8504d21c266d413248095b4844530254561290409417049c10 10 3 10 10 1 3 (i - 576) (compactToken t) else dagLookupLinks 0x18686d6dd907ad15406a723c9548b1f073de2b388f6530af6d28da1103d9265588ef0d52122220103e086c40d8017102e00581090812001c20341048807080e00142018401080008000 0x6a28674cc30a919fd34cf29a67551b36a8995532ca6a149f50246a851b5408ba9f4454c221a74afd2a5769e28f4b943a589ed384be9425b49118a783752e1aa960c94e856a542a5380fa940794d827a4c1252608a9202148d39a2618512ca2844c74124b9ed215048ca7b4553aa21994b9d205b65d2bb3215b9c8a1c0c4e64525b12918994415201f2720d5030609742a4c814a4507b170248b81144a0428a4650da309d110c34506442590d0509101ed114e21987144b54861a85008ca734432f975918963f61424307942d38a12225070c2826a940b52849a8500ca27f4c93ba21970ba4fc556702871e92d93c95be04a624231360829a03e4fa1b2590a9318528f01e49c0ee2d0491602288c084f94e27b8893d26484530cb65d210251078399e218cf2cf2796753c3299dd264ee8d6582bb3594399c9ec9a4adef253111189ac354ce192580a92683a7bc1cc560922b04511010995a94e4cea716513824a9bd10c685c9e42e33095b7e0accd250e3a25b101189802a4900f2310493353899622403102646a931a3298910cae5d2342b5309438ec96c42462601090008091c1e46009255a712a44494e214a50c251664fbb309419449e9924e49926a20930ba49656a4a2891994278ca0c704b2492570f9189204248e1b22f048f08218da9cc6f112378851b4308d594c689923449919a348c910c605d6312bb179448c4424601b22f0a947c3287a18430ca28e49d46a46a051b4248ca7944507220a30af43a5565425efa92d77c8c5161ba010d50e0647f02a4a60f9f40791b8277a0123ce089de0214443285e1842ccf28766d0ab33a1527cf891a8645d3c22283510ccc57dff2b90a14275ca0caa4bdf625af01189c4374141aa050c90984c9481f3e60f23604ef4824798113ba0467666f39b2b835944ec91a7546f07234839194e88ba7344506a21830aacc451dfa28b3792f82495c08495dc231060649bc2b41214a040993103e7e81e46a09de5048f2822770084170c26e67d00b3a829944da93a6c46d35a22825104d457a082b93494681ca1c964bded25aed1188002a40ccea056513423699d11408885ec259018548081e3ac0e25f864ffc309799f3fcce9fd6512ea4e7f1253f68825c2bd2d956968a34b24ba58234fd11895c373f21b2560aef20527e01dc9809dee04aed81091a193ed0c24567cfab3c7d19d488cda43654f9b289092748291a4046d1fa2e7c91547c889f14411e95e7c0ae478519ef2311d86e7b836474159ed0a4f604c8e41f3d60f5e30751c0267a812bb2041e98611733e7a19e3cece9e665116a4e8b11b456889e54411515e790ae45251a2825cf192c89c9344c469e2230f083c755983c0ca22546cefa34779193ba8822428d1192e8888d3b8462210aced8548801f3b40ea1f04cec82476008b0a545d4250c28787501c3a65a1ca2d0e91287183c3a20e1b1672d5248730943960e1c72a29b9414d89426e14136072dec4070198aca5c1b82b0df141508a03764a1b60c0dd03944894368141b26a28b12944c9430818514250b085145494 15 6 10 10 1 6 (i - 640) (compactToken t)))))
def c16From1 (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be709398d594641014849c26 5 i.val)
def c16To1 (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be709398d594641014849c26 5 i.val)
def c16MoveCert : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21)) := [([([(0x114802, 0), (0x1000, 1), (0x20000, 2), (0x8000, 3), (0x10, 4), (0x24, 5), (0x9, 6)], [(0x240, 6), (0x480, 5), (0x100, 4), (0x40000, 3), (0x80000, 2), (0x2000, 1)])], c16From1, c16To1)]
def c16Moves := dagMoves c16MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16Autos : DagMovesOK 0x5bbdf 0x3153 21 c16Moves := dagMovesOfCheck (by decide +kernel)
def c16Word (i : Nat) : Nat := (if i < 64 then unpack 0x1de200ee100733e0398401c4f80e2700712e0389401c4200cf080603e030180180000af5c0578c0289f0144b80a2100502a023d2011e100884004400020100100000673c0338c01884009e5004f08022100108a0080f8040200200000bdf005e380275c0138e008df0046b80231c01180003df001ed800f68007840035b001a1000d000063e0031800181000c00003840018c000c0000400001080001f0000d8000600002e00010 21 (i - 0) else (if i < 128 then unpack 0x2c12d960064b00125800029deb14ee50a753e53a9429d4014cf48a6430532102956b948f7ca47a4523102914a14887ca442052200241ad90af5c855ae42ac02140a908f4884420402530dccf86e670373181b11f0d88c06c420333be199cf0c9ef864f28323181911f0c88d864460322101811f0c08d8604202713e1388408804040f082003e1000004cef82673c133800980d04c00024420113be089cf040a580ef7c077ac03bc6 21 (i - 64) else unpack 0xb77805bb9c2dd0816e210b703a5b8002d9ed16cc7cb66305b3082d98016af5cb4630593482c1e1160d6cb069658340 21 (i - 128)))
def c16Positive (i : Nat) : Nat :=
  let j := (if i < 64 then unpack 0xb6ab2aa67a679aea679a58df7dc7a48dd71d71a6516595535114503903871c615040f35034c2ca248348208004102102 6 (i - 0) else (if i < 128 then unpack 0x1c3040beba679af9e786592275f75c4258607a4747b2baacaea6da6d95575d654b2c8a6644d1006da61245540e3b0bee 6 (i - 64) else unpack 0xb6b9e6a26becaeaaa589835038c 6 (i - 128)))
  (if j < 32 then unpack 0xff000000ffffffff000000ff00ffff000000ff0000ff00000000000000ffffffffffff00ffffff00ffff00ffffff00ff0000ffffff00000000ffff00ffffff00ffff00ff000000ffff0000000000ff0000ffffff00ff000000ff0000ff00000000ff00ff00000000000000ffffffffff0000ffffffff000000ffff00ffff0000ffff00ff000000ffff0000000000ff00ffffff0000ff00ff00000000ff0000ff000000ff00000000000000ffffffff000000ff00ffff000000ff00000000000000ffffff00000000ff00ff00000000ff0000000000000000ff00000000000000 56 (j - 0) else unpack 0xffffffffffffffffffffffffff00ffffffff00ff00ffffffff000000ffffff00ffffffffffff00ff0000ffffff00000000ffff0000ffffffffff0000ff00ffffff0000ff0000ffff0000000000ff00ffffffffffff00ffffffff00ff00ffff00ff00ff00ff00ff0000ff0000ffffffffff0000ff000000 56 (j - 32))
def c16Negative (i : Nat) : Nat :=
  let j := (if i < 64 then unpack 0x24488902244810202c1820048911204070b16204000044810182c10606080132440811204078d18305891020509102020708002830408080 7 (i - 0) else (if i < 128 then unpack 0x6ed5ab464c99b262b962b64c172b5eb55ab54a54a84e992a548912203e7d22446890a03e7cfa03e7cf1d3470d993060b962a50c18284c912 7 (i - 64) else unpack 0x1fc17cf5e3b74e1bb76d01bb772ddbb6 7 (i - 128)))
  (if j < 32 then unpack 0x6262626262626257575757575757555555555555554c4c4c4c4c4c4c43434343434343424242424242424040404040404037373737373737343434343434343333333333333330303030303030222222222222221f1f1f1f1f1f1f1d1d1d1d1d1d1d171717171717171515151515151514141414141414111111111111110f0f0f0f0f0f0f0e0e0e0e0e0e0e0c0c0c0c0c0c0c0b0b0b0b0b0b0b0a0a0a0a0a0a0a080808080808080707070707070706060606060606050505050505050404040404040403030303030303020202020202020101010101010100000000000000 56 (j - 0) else (if j < 64 then unpack 0xfcfcfcfcfcfcfcf8f8f8f8f8f8f8f5f5f5f5f5f5f5f3f3f3f3f3f3f3f0f0f0f0f0f0f0eeeeeeeeeeeeeeecececececececebebebebebebebeaeaeaeaeaeaeae8e8e8e8e8e8e8e2e2e2e2e2e2e2e0e0e0e0e0e0e0dfdfdfdfdfdfdfdddddddddddddddcdcdcdcdcdcdccfcfcfcfcfcfcfcdcdcdcdcdcdcdcccccccccccccccbcbcbcbcbcbcbcacacacacacacac8c8c8c8c8c8c8aaaaaaaaaaaaaa9d9d9d9d9d9d9d9c9c9c9c9c9c9c919191919191918c8c8c8c8c8c8c88888888888888777777777777776f6f6f6f6f6f6f6e6e6e6e6e6e6e6767676767676763636363636363 56 (j - 32) else unpack 0xfffffffffffffffdfdfdfdfdfdfd 56 (j - 64)))
def c16Recipe (i : Nat) : Nat × Nat × Nat :=
  let t := (if i < 64 then unpack 0x370e3f370a3e3b063d37063c37043b37023a370139370038331136330435893b348937332f11322e11312e0430863b2f693b2f69372e673b2d28112c27112b6d422a6d40296d3b286d37274a42264a40254a37241e11231d11225542215a3b201d041f553b1e55371d18111c16111b6a4b1a6a4a19878718160418888817898916694a168a8a1511041411031311021282141082110f80110e0a040d89140c8a110b89110a4a11096114086111075511063714058204038904026904016d0400 24 (i - 0) else (if i < 128 then unpack 0x6e37796d37789178777411766d1e756d1d746d69736d14726e11726d11716d06706d056f6d046e916d6c50506b69116a5555695858685a5a676511666d6965616164553b6358376361046355386255376158276055285f55275e584a5d65655c554a5c55165c55145b58115b55115a5505595504585503575500565204548258538255524c3b515004514c375079554f4c114e4c044d6d554c4a044b6d6d4a6e6e49717148727247554a464404457474447878433714423b1142381141371140 24 (i - 64) else unpack 0x404916d61908937908c6d8f8c378e11118d14148c6d5a8b71558b89118b6d588a6e558a89048a7455896d55896c55889189871e1e866d52858055848011833737823838819182803b3b803c3c7f40407e41417d42427c78117b6d3c7a6d3b79 24 (i - 128)))
  (c16Word (unpack t 8 0), c16Word (unpack t 8 1), c16Word (unpack t 8 2))
def c16Codes (i : Nat) : Nat × Nat × Nat × Nat := (if i < 129 then (if i < 9 then (if i < 1 then (let j := i - 0; (2, 2, 6, unpack 0x8a6f704b4c1a821a 64 (j - 0))) else (if i < 2 then (let j := i - 1; (3, 2, 5, unpack 0x6f704b4c1a371a 56 (j - 0))) else (let j := i - 2; (3, 3, 5, unpack 0x8a6f704b4c826a4b00384166918962413b7e91151b783b1b3b427e9135784234123b7e91357834149f406572908861409f4065918f876140 64 (j - 0))))) else (if i < 10 then (let j := i - 9; (4, 3, 4, unpack 0x6f704b4c6a4b37 56 (j - 0))) else (if i < 113 then (let j := i - 10; (4, 4, 4, (if j < 64 then unpack 0x3b1e237b753b37233b876f70806d6a373b870d3f806d553f3b7e9135785534113b7e9115783b16113b7e914489433b113b7e9135897834113b7e9135783b34113b7e910989783b0a3b7e6f2f786d2f113b7e6f70786d6a3b3b7e2863785f3b113b7e1e7b78753b113b7e8791898078113b7e8291897b783b3b8a6f2f826d2f113b8a6f70826d6a3b3b766f2f716d372f3b761e7b75713b373b767e918978713b3b5b6d2d6d372d113b5b7e988b783b113b5b767e78715a3b3b057e9189783b063b05757e7870553b3b053c4b554a3c3b3b053c91896d3c3b3b053c817a6d553b3b053c867f6d553b3b053c87806d553c3b424b26553b37263b4291356d4237343b427e918978423b3b406f2f6d40372f3b4065918961403b1291151755371814126507918937080412434b265537260412436591896142041299919c8f893704123b91356d373414123b7e9189783b14123b659189613b14123b8a0f6d553b10123b045a6d593b14123b999b8e6d553b9f729016553717119f91151b916d371b9f918f18553718119f91098f8755370a9f657290886137119f65918f876137119f8a7290888255119f8a918f878255119f8a6f72826c69119f407290885540379f404b25915537259f40918f875540379f406f726c6940379f4085727e6c55379f4065726c6155409f406591918961409f408a72826c55409f9a918f8d875537 64 (j - 0) else unpack 0x91151b5e5c371b049115171b55371b189115171c55371c18910915175537180a6f4b141b4a371b046f704b194a3719046f012e326d3731016f01392e6d392e11659115176137181165913437896136046591093e89613e041d7a4546554537111d224b4c554b37228a911517825518118a6f704b826a4a0400386591896138110038911555381611003866918962381100388991898155110038896f816d691100384191895541380038416f6d694138003841847d6d5538003841666d62554100384189816d55413b6f2f336d3732043b7e9135783411043b761e7b757137043b4b0824553b24093b91151b6d3b371b3b91093e896d3e3b3b91093e89553e3b3b6f2f6b65372f113b6f2f336d3b37323b6f2f4b4a372f113b6f2f336d37322f3b6f2f336d3732113b6f704b6a4a3b373b1e8e306d372f11 64 (j - 64)))) else (let j := i - 113; (5, 4, 3, unpack 0x911517553718116f704b6a4a37048a6f70826d6a040038918955381100386f6d693811003889816d55110038416d5541383b6f2f6d372f113b6f706d6a3b373b7e9189783b113b053c6d553c3b9f7290885537119f918f875537119f6f726c6937119f8a72826c55119f40726c554037 56 (j - 0)))))) else (if i < 543 then (if i < 469 then (let j := i - 129; (5, 5, 3, (if j < 192 then (if j < 64 then unpack 0x1243656d6155420412438a826d5542041204746f5537140412045a6d5937140412999c8f6d55370412994b8c554a37041299918c896d37041299918c8955370412996f8c6d69370412999b8e6d55370412998a8c826d5504123b4b554a3b3714123b91896d3b3714123b9189553b3714123b6f6d693b3714123b1e6d3b371e14123b87806d553714123b7e786d553b14123b656d61553b14123b8a826d553b14123b78726d553b37123b436d55423b37123b046d553b1405123b998c6d553b379f918f876d5537119f918f89876d37119f9115916d3716119f910991896d370a9f918f89875537119f911591553716119f9109918955370a9f6f4b91694a37119f7e7d776d5537119f7e9191897837119f65726c615537119f659191896137119f8a88806d5537119f8a72826c5537119f8a8882806d55119f8a4b9182554a119f8a919189826d119f8a9191898255119f8a6f91826d69119f8a0e91826d550f9f7649916d5548379f7697918b716d379f766f91716d69379f768a9182716d559f5b4b915a4a37119f5b98918b6d37119f5b6d916d6737119f5b8a91826d5a119f5b7691716d5a379f404b91554a40379f409191896d40379f409191895540379f406f916d6940379f402991554037299f4085917e6d55379f4065916d6155409f408a91826d55409f9a91918d8955379f9a6f918d6d69379f9a8a918d826d55 64 (j - 0) else (if j < 128 then unpack 0x3b768780716d55373b767e78716d553b3b768a82716d553b3b5b4b5a4a3b37113b5b988b6d3b37113b5b6d6d673b37113b5b206d3b3720113b5b87806d5a37113b5b7e786d5a3b113b5b8a826d5a3b113b5b76716d5a3b373b054b554a3b37063b0591896d3b37063b0587806d5537063b057e786d553b063b058a826d553b063b0575706d553b373b053d6d553d3b373b053c6d553c3b373b422a553b372a113b42216d3b3721113b421e6d42371e113b424b554a423b373b4291896d423b373b42918955423b373b426f6d69423b373b422a55423b372a3b42216d423b37213b42837c6d553b373b421e6d423b371e3b4287806d5542373b427e786d55423b3b428a826d55423b3b4029553b3729113b40918955403b373b406f6d69403b373b401e6d403b371e3b4087806d5540373b40656d6155403b12910b6d55370c041291156d3716140412910b896d370c04129115553716140412910b8955370c04126f4b694a371404127e91897837140412659189613714041265076d55370804128a0f6d55371004128a4b82554a1404128a9189826d1404128a918982551404128a6f826d691404128a0f826d5510041278486d5547370412786f726d69370412788a82726d550412434b554a423704124391896d423704124391895542370412436f6d6942370412432a5542372a041243216d423721041243837c6d553704 64 (j - 64) else unpack 0x3b91356d553734113b91156d3b3716113b914b894a3b37113b9135896d3734113b91356d3b3734113b9109896d3b370a3b9115553b3716113b913589553734113b910989553b370a3b4d536d555137113b4d516d55503b113b4d4f6d554e3b373b6f6b65553b37113b6f9189693b37113b6f2f6d55372f113b6f4b694a3b37113b6f79736d3b37113b6f6b69653b37113b6f2f6d69372f113b6f2f6d3b372f113b6f706d6a3b37113b80506d4f3b37113b28636d5f3b37113b282c6d553b372c3b1e7b75553b37113b1e236d553b37233b1e4b4a3b371e113b1e7b756d3b37113b1e7b753b371e113b1e8e866d3b37113b1e236d3b37231e3b1e236d3b3723113b878c846d3b37113b871e806d371e113b874b80554a37113b878c84806d37113b879189806d37113b879189805537113b876f806d6937113b878b836d5537113b870d806d55370e3b7e9189783b37113b7e446d55433b113b7e4b78554a3b113b7e9189786d3b113b7e918978553b113b7e6f786d693b113b7e2878553b28113b7e1e786d3b1e113b7e8780786d55113b7e827b786d553b3b659189613b37113b8a4b82554a3b113b8a9189826d3b113b8a918982553b113b8a6f826d693b113b8a1e826d3b1e113b767e7871553b113b76496d55483b373b764b71554a3b373b76978b716d3b373b769189716d3b373b766f716d693b373b761e716d3b371e 64 (j - 128))) else (if j < 256 then unpack 0x578a826d565511003891895538371100386f6d693837110038666d62553711003889816d5537110038656d6155381100388a826d5538110038416d554138370038666d62553811003889816d553811594b4c58554b3711599513553715110459950a8a55370b045965958a61371104598a958a8255110459734a58554937115973656e6158371159738a826e585511597377726e58553759735b6e5a583711594b615d58553711594b5f5c58553711594b0858554a3709599513585537151159950a8a5855370b596e4b68554a37115991155855371611596f4b69584a37115927646d605537115927626d5e58371159272b6d5855372b5965918961583711598a4b8258554a11598a55826d555311598a958a82585511598a6e826d685511598a918982585511598a6f826d695811598a0e826d58550f59766e716d68553759766f716d69583759768a82716d5855595b4b5a584a3711595b958a5a583711595b6e6d685a3711595b8a826d5a5811595b76716d5a58373b4b4c554b3b37113b91356d373411043b6f2f6d372f11043b1e4b4a371e11043b1e7b756d3711043b1e3b6d3b371e113b7e9189783b11043b659189613b11043b8a1e826d1e11043b761e716d371e043b421e6d42371e043b7376716e553b373b4b476d463b37113b4b5f5c553b37113b4b474a463b37113b4b24554a3b24113b4b08554a3b3709 64 (j - 192) else (if j < 320 then unpack 0x6f4b146d371611046f4b144a371611046f6b6c6d696637046f6b60695c3711046f6b6c69666537046f2e326d693731046f2e316d693730116f704b6a4a3711046f704b6d6a4a37046f014b694a3711016f012e6d372e11016f01396d69393711654b4c61554b3711659115613716110465916a896437110465913489613311046591098961370a046591028961371102650691896137070465679189636137111d4b4c554b371d111d7a4555443711041d7a9289743711041d7a7c76745537041d224b554a3722041d2291896d3722041d1f4b554a371f111d1f91896d371f118a6f70826d6a37048a659189826111048a548d85825511048a5456826d5554118a911582551611048a915489825211048a91098982550a048a910289825511028a4d4e826d554d118a6f6b82655511048a6f9189826911048a6f4b82694a11048a6f7982736d11048a6f6b82696511048a6f70826d6a11048a6f01826d6911018a034b82554a11038a039189826d11038a039189825511038a036f826d6911038a0358826d5755118a0311826d551311736f4a6949371104738a4a8255491104738a6f826e691104738a0e826e550f047377486e5547370473776f726e69370473778a82726e5504735b6d6e67371104735b8a826e5a110400911555371611000065918961371100008a918982551100008a6f826d6911000057656d61563711 64 (j - 256) else unpack 0x9115176d553718119102096d55370a0291151b8955371b04911517895537181191155e5c3716110491151b55371b160491151755371816119115175537181104913437895537360491343689553735119109155537160a0491093e89553e370491090c8955370d049193098a55370a0491021555371611029102098955370a0291023a89553a371191021089553712114d51716d6b5511044d51526d55515011 64 (j - 320)))))) else (if i < 472 then (let j := i - 469; (6, 4, 2, unpack 0x6f706d6a370400386d5538119f726c553711 48 (j - 0))) else (let j := i - 472; (6, 5, 2, (if j < 64 then unpack 0x6f4b694a3711046f79736d3711046f6b69653711046f706d6a3711046f016d69371101659189613711041d7a74553711041d226d553722041d1f6d55371f118a9189825511048a6f826d6911048a03826d551103734a5549371104736f6e69371104738a826e5511047377726e553704735b6e5a37110400918955371100006f6d69371100008a826d55110000576d5655371100386d5538371159958a5537110459736e58553711594b58554a371159958a58553711596e6d6855371159918958553711596f6d69583711598a826d5855115976716d585537595b6d5a5837113b1e6d371e11043b4b554a3b37113b91896d3b37113b9189553b37113b6f6d693b37113b1e6d3b371e113b87806d5537113b7e786d553b113b8a826d553b113b76716d553b373b5b6d5a3b37113b056d553b37063b426d55423b373b406d55403b37124b554a3714041291896d37140412918955371404126f6d69371404128a826d5514041278726d55370412436d5542370412998c6d553704123b6d553b37149f4b91554a37119f9191896d37119f9191895537119f6f916d6937119f8a91826d55119f7691716d55379f5b916d5a37119f40916d5540379f9a918d6d5537 56 (j - 0) else unpack 0x9115553716110491098955370a04910289553711024d516d555011044d4e6d554d37116f6b65553711046f918969371104 56 (j - 64)))))) else (if i < 667 then (if i < 658 then (let j := i - 543; (6, 6, 2, (if j < 64 then unpack 0x59958a6d585537115991896d58553711597e786d5855371159276d585537271159686d635855371159656d6158553711598a826d585537115976716d58553711595c6d5b585537113b4b554a3b3711043b91896d3b3711043b9189553b3711043b6f6d693b3711043b1e6d3b371e11043b87806d553711043b7e786d553b11043b656d61553b11043b8a826d553b11043b76716d553b37043b5b6d5a3b3711043b426d55423b37043b406d55403b11043b736e6d553b37113b596d58553b37113b4b6d554a3b37113b91896d553b37113b4d6d554c3b37113b6f6d69553b37113b80796d553b37113b286d553b3728113b696d63553b37113b1e6d553b371e113b87806d553b37113b7e786d553b37113b656d61553b37113b76716d553b37113b5b6d5a553b37113b426d55423b37113b406d55403b37111291895537141104126f6d6937141104128a826d55141104125d6d5b5537110412436d554237110412998c6d5537110412736e6d5537141112596d5855371411123b6d553b3714111291896d55371404127e786d5537140412656d6155371404128a826d553714041278726d55371404125d6d5b5537140412436d554237140412046d553714050412998c6d553714049f9191896d5537119f7e91786d5537119f65916d615537119f8a91826d5537119f7691716d5537119f5b916d5a5537119f40916d55403711 64 (j - 0) else unpack 0x91156d55371611049102896d553711029115895537161104919d908955371104913489553733110491968b895537110491938a89553711044d516d55503711046f91896d693711046f4b6d694a3711046f6b6d69653711046f2e6d69372e1104654b61554a371104659e906d55371104656a6d64553711046591896d613711046591896155371104656f6d6961371104657e786d6155110465066d615537070465676d63615537111d4b554a371d11041d91896d371d11041d7a746d553711048a918982553711048a6f826d693711048a65826d615511048a54826d555211048a9189826d5511048a4d826d554c11048a6f826d695511047391896e55371104736f6e6d69371104737e786e55371104738a826e6d55110473948a6e55371104737f796e5537110473656e6155371104738a826e553711047377726e55371104735b6e5a5537110400656d6155371100008a826d55371100594b58554a37110459958a6d553711045991896d5837110459656d6158371104598a826d58551104595b6d5a5837110459736e6d58553711594b6d58554a3711 64 (j - 64)))) else (let j := i - 658; (7, 5, 1, unpack 0x9189553711046f6d693711048a826d551104736e55371104006d55371100596d585537113b6d553b3711126d553714049f916d553711 48 (j - 0)))) else (if i < 677 then (let j := i - 667; (7, 6, 1, unpack 0x91896d553711044d6d554c3711046f6d6955371104656d61553711041d6d55371d11048a826d55371104736e6d55371104596d58553711043b6d553b371104126d5537141104 56 (j - 0))) else (let j := i - 677; (8, 5, 0, unpack 0x6d55371104 40 (j - 0)))))))
def c16States (i : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (k, wc, hc, code) := c16Codes i
  some (k, lookupFields c16Word 8 wc code, lookupFields c16Recipe 8 hc (code >>> (8*wc)))
def c16Tags (i : Nat) : List (Nat × Nat) :=
  let (_, wc, _, code) := c16Codes i
  lookupFields (fun t => (c16Positive t, c16Negative t)) 8 wc code
def c16Picks (i : Nat) : Nat :=
  let j := (if i < 320 then (if i < 128 then (if i < 64 then unpack 0xe0000000000000000000001c0000c000000000000001020008000000000000020000004000800a100000000100000018002000000400080 7 (i - 0) else unpack 0x203c60a1c2008d0c3460b1424400001000000000000000000000010104042840000080000000000000000000000000000002000000000000 7 (i - 64)) else (if i < 192 then unpack 0x80000000000000000007000000000002960008001040400000140880c54a00004c086000000000141000004911 7 (i - 128) else (if i < 256 then unpack 0x300000008000870000006001c00000000000000004000000400000000000000025c000001020000002000000200000400000002000000204 7 (i - 192) else unpack 0x408100000000000000000000000000204080000008100003870e1c00002180000000000004c0000010001 7 (i - 256)))) else (if i < 512 then (if i < 384 then unpack 0x2140000408002046c0000000d0000100010c18d000a1840000000060000c800800001021801900000000000000000000000000000018000 7 (i - 320) else (if i < 448 then unpack 0x10404081008810002020000000001000000000000018007000000000000000000004080020600002800064305000400008000820214000 7 (i - 384) else unpack 0x14c98b05e415ae5a243131a0070e58acd8d08a94a816752a74c94ba44674fa24280f9e3a70e0000000000000000000000400000000000000 7 (i - 448))) else (if i < 576 then unpack 0xd62430250002081400010001027e982000e0004204091196ad47418021f8b7af9ebc1aedd8c5a01cba725cbb86e75b276ad0f2056705b3 7 (i - 512) else (if i < 640 then unpack 0x984c08001112b5912da804cd429600099020400002046c1350e08106360a5120122349020000000140480e1c3848e001068d14d802610382 7 (i - 576) else unpack 0x1ad57b66c39ab5eb2fab512d3494a8d09f380160cd40070400f9b9a12435506e346 7 (i - 640)))))
  (if j < 64 then unpack 0x20ab9594da6566b512c340c072bc44225d68b79949437964f1168245028178343c1f5e2787cbe172502a12080604c08582414482190d848981b29854b44a0c010120008078044000 9 (j - 0) else unpack 0x2bebfedcfc3f4b09c9eda35c561c1d240881e4221200a42b0618e0044a2 9 (j - 64))

def c16Check (i : Nat) := dagCheckNode 0x5bbdf 0x3153 c16Chart (dagKnownCloses 0x3153 (pickedBounds (c16Picks i) c16Cuts)) 678 c16States c16Moves c16Links (0x9034200d07834160d048340e0d01834040d09030200c07830160c048300e0c01830040c090202008078201608048200e08018200408090182006078181606048180e06018180406090102004078101604048100e04018100404090042001078041601048040e01018040401090002000078001600048000e00018000400, 56) c16Tags i

def c16Root (t : Nat) : Bool :=
  let st := rootState c16Stock 8 t
  !dagAllowedRoot [] st.2.1 || dagLocal 0x5bbdf 0x3153 c16Chart (dagKnownCloses 0x3153 c16Cuts) st || (dagRef 678 c16States c16Moves c16Links 0) t st

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16RootB0 : treeBlock 0 32 c16Root = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16NodeB0 : treeBlock 0 32 c16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16NodeB32 : treeBlock 32 32 c16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16NodeB64 : treeBlock 64 32 c16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16NodeB96 : treeBlock 96 32 c16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16NodeB128 : treeBlock 128 32 c16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16NodeB160 : treeBlock 160 32 c16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16NodeB192 : treeBlock 192 32 c16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16NodeB224 : treeBlock 224 32 c16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16NodeB256 : treeBlock 256 32 c16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16NodeB288 : treeBlock 288 32 c16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16NodeB320 : treeBlock 320 32 c16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16NodeB352 : treeBlock 352 32 c16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16NodeB384 : treeBlock 384 32 c16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16NodeB416 : treeBlock 416 32 c16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16NodeB448 : treeBlock 448 32 c16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16NodeB480 : treeBlock 480 32 c16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16NodeB512 : treeBlock 512 32 c16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16NodeB544 : treeBlock 544 32 c16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16NodeB576 : treeBlock 576 32 c16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16NodeB608 : treeBlock 608 32 c16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16NodeB640 : treeBlock 640 32 c16Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16NodeB672 : treeBlock 672 6 c16Check = true := by decide +kernel
theorem c16Roots : dagCheckRoots 0x5bbdf 0x3153 c16Chart (dagKnownCloses 0x3153 c16Cuts) [] (dagRef 678 c16States c16Moves c16Links 0) c16Stock 8 = true := c16RootB0
theorem c16All : treeBlock 0 678 c16Check = true := (@treeBlock_merge 0 352 326 c16Check (@treeBlock_merge 0 160 192 c16Check (@treeBlock_merge 0 64 96 c16Check (@treeBlock_merge 0 32 32 c16Check c16NodeB0 c16NodeB32) (@treeBlock_merge 64 32 64 c16Check c16NodeB64 (@treeBlock_merge 96 32 32 c16Check c16NodeB96 c16NodeB128))) (@treeBlock_merge 160 96 96 c16Check (@treeBlock_merge 160 32 64 c16Check c16NodeB160 (@treeBlock_merge 192 32 32 c16Check c16NodeB192 c16NodeB224)) (@treeBlock_merge 256 32 64 c16Check c16NodeB256 (@treeBlock_merge 288 32 32 c16Check c16NodeB288 c16NodeB320)))) (@treeBlock_merge 352 160 166 c16Check (@treeBlock_merge 352 64 96 c16Check (@treeBlock_merge 352 32 32 c16Check c16NodeB352 c16NodeB384) (@treeBlock_merge 416 32 64 c16Check c16NodeB416 (@treeBlock_merge 448 32 32 c16Check c16NodeB448 c16NodeB480))) (@treeBlock_merge 512 96 70 c16Check (@treeBlock_merge 512 32 64 c16Check c16NodeB512 (@treeBlock_merge 544 32 32 c16Check c16NodeB544 c16NodeB576)) (@treeBlock_merge 608 32 38 c16Check c16NodeB608 (@treeBlock_merge 640 32 6 c16Check c16NodeB640 c16NodeB672)))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c16Lower : Lower 0x5bbdf c16Stock 0x3153 9 := by
  apply lowerDag (picks := c16Picks) _ _ _ _ c16Autos _ _ _ c16Known _ c16Roots c16All
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c16Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def c17Stock : List Nat := [47, 1474, 22660, 168200, 1197088]
def c17Fact : (Nat × List Nat × Nat × Nat) := (0x12ddef,c17Stock,7,0x1563)
def c17Cuts : List (Nat × List Nat × Nat × Nat) := [c4Fact, c11Fact, c0Fact, c2Fact, c14Fact, c6Fact, c8Fact]

def c17Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 5, 6, 8, 10, 12, 0, 1, 5, 6, 8, 2, 3, 7, 11, 14, 15, 17, 20, 2, 3, 7, 11], rfl⟩

theorem c17Known : Known c17Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) c8Lower) c6Lower) c14Lower) c2Lower) c0Lower) c11Lower) c4Lower)

def c17Links (i t : Nat) : Option (Nat × Nat) := dagLookupLinks 0x11ddd6ba0722e41c0b80700e01b8b61684c89902f352c914dc97422c31449890120204400801002004008010020040080100200400710c21442805008210020040080100188300600c01802104008010002 0x37ceed94d64ba44334b642ac43d8656aca5f1bba2f6c469885096b05738aab0fcc1e942320223ce459c5850d25204a3e1c652878713cc14a02020f441c4b4226483c60447043d10744ca878b088c087328dc41a51328c5054c078a0e9a121410be516882a8c5024965118aa1103d187078d0919942e205258946101e1e203230509081004201c50214049c0628004390ff00f 11 4 9 6 0 4 (i - 0) (compactToken t)
def c17Moves := noMoves
theorem c17Autos : DagMovesOK 0x12ddef 0x1563 21 c17Moves := noAutos 0x12ddef 0x1563 21
def c17Word (i : Nat) : Nat := unpack 0x4b77025b0012d528962b5ca15ae50a812802992e5249339e4884104ce7826600b66305225e2910802ef78177180b15e05884026f381229c02b840102f0080400400000bde005e7002e10000bc0005600027 21 (i - 0)
def c17Positive (i : Nat) : Nat :=
  let j := unpack 0x390d39ca0610441a96a83d28385e9420e730421 5 (i - 0)
  unpack 0xffffffffffffffffffffff00ff00ffffffff000000ffffff00ff0000ffff0000ff0000ff00ff00ffffffff00ff00000000ff000000ffffffff00000000000000ffffffffffff00ffffff00ff0000ffffff00000000ff00ffffffff00ff00ff00000000ff0000ff000000000000ffffff00000000ff00ff 56 (j - 0)
def c17Negative (i : Nat) : Nat :=
  let j := unpack 0x5272946117bdcd62d4941d0739c83100c520c41 5 (i - 0)
  unpack 0xfcfcfcfcfcfcfcf8f8f8f8f8f8f8f2f2f2f2f2f2f2e2e2e2e2e2e2e2e0e0e0e0e0e0e0ddddddddddddddd0d0d0d0d0d0d09d9d9d9d9d9d9d9c9c9c9c9c9c9c7f7f7f7f7f7f7f63636363636363626262626262621f1f1f1f1f1f1f1d1d1d1d1d1d1d07070707070707050505050505050404040404040403030303030303020202020202020101010101010100000000000000 56 (j - 0)
def c17Recipe (i : Nat) : Nat × Nat × Nat :=
  let t := unpack 0x10bc52f6b0e6abb6334d6e5cec5597ad2d0852319c19280a2c2bda37b84f60dcc135435d1aa30d261220d3c186188a3013420d040 15 (i - 0)
  (c17Word (unpack t 5 0), c17Word (unpack t 5 1), c17Word (unpack t 5 2))
def c17Codes (i : Nat) : Nat × Nat × Nat × Nat := (if i < 36 then (if i < 1 then (let j := i - 0; (2, 2, 4, unpack 0x1524258b 30 (j - 0))) else (if i < 5 then (let j := i - 1; (3, 3, 3, unpack 0x900546115243143534af61c6a2b0e5 30 (j - 0))) else (let j := i - 5; (4, 4, 2, unpack 0x253b3062be37018a40a306021e0c4888683103bcb5418ae1d40615ca8e60975c41825c25070977d41c25b20f731f19c1837ca9160df7d46037ae307314561c6254a8d60d456b0e355b3060d57d41a35360f6b14b839ac1ca8c28877d40a21ba0f6087aec1821aa0d61772f5183ddfda80f6bf41cc 30 (j - 0))))) else (if i < 56 then (if i < 43 then (let j := i - 36; (5, 4, 1, unpack 0x4a8c18afa80c4b839827c60c1aa0d60c706145bf4183 25 (j - 0))) else (let j := i - 43; (5, 5, 1, unpack 0x33c830629568c18a9783062beab018975839827d63060d55835839520c18a12830622418618afa830627c60c189506b062 30 (j - 0)))) else (if i < 57 then (let j := i - 56; (6, 4, 0, unpack 0x83062 20 (j - 0))) else (let j := i - 57; (6, 5, 0, unpack 0x1583062 25 (j - 0))))))
def c17States (i : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (k, wc, hc, code) := c17Codes i
  some (k, lookupFields c17Word 5 wc code, lookupFields c17Recipe 5 hc (code >>> (5*wc)))
def c17Tags (i : Nat) : List (Nat × Nat) :=
  let (_, wc, _, code) := c17Codes i
  lookupFields (fun t => (c17Positive t, c17Negative t)) 5 wc code
def c17Picks (i : Nat) : Nat :=
  let j := unpack 0x1600000323016891a000000000000001000000000000 3 (i - 0)
  unpack 0xa368b40 4 (j - 0)

def c17Check (i : Nat) := dagCheckNode 0x12ddef 0x1563 c17Chart (dagKnownCloses 0x1563 (pickedBounds (c17Picks i) c17Cuts)) 58 c17States c17Moves c17Links (0xa030220c078301c0c058300e0c01830040c0a028220a078281c0a058280e0a01828040a0a0202208078201c08058200e080182004080a0182206078181c06058180e060181804060a0142205078141c05058140e050181404050a0042201078041c01058040e010180404010a0002200078001c00058000e00018000400, 56) c17Tags i

def c17Root (t : Nat) : Bool :=
  let st := rootState c17Stock 6 t
  !dagAllowedRoot [] st.2.1 || dagLocal 0x12ddef 0x1563 c17Chart (dagKnownCloses 0x1563 c17Cuts) st || (dagRef 58 c17States c17Moves c17Links 0) t st

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c17RootB0 : treeBlock 0 32 c17Root = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c17NodeB0 : treeBlock 0 32 c17Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c17NodeB32 : treeBlock 32 26 c17Check = true := by decide +kernel
theorem c17Roots : dagCheckRoots 0x12ddef 0x1563 c17Chart (dagKnownCloses 0x1563 c17Cuts) [] (dagRef 58 c17States c17Moves c17Links 0) c17Stock 6 = true := c17RootB0
theorem c17All : treeBlock 0 58 c17Check = true := (@treeBlock_merge 0 32 26 c17Check c17NodeB0 c17NodeB32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c17Lower : Lower 0x12ddef c17Stock 0x1563 7 := by
  apply lowerDag (picks := c17Picks) _ _ _ _ c17Autos _ _ _ c17Known _ c17Roots c17All
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c17Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def c18Stock : List Nat := [55, 1730, 26756, 795152, 1590304]
def c18Fact : (Nat × List Nat × Nat × Nat) := (0x1c6ef7,c18Stock,7,0x2473)
def c18Cuts : List (Nat × List Nat × Nat × Nat) := [c5Fact, c15Fact, c1Fact, c3Fact, c12Fact, c6Fact, c9Fact]

def c18Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 4, 5, 6, 10, 13, 0, 1, 4, 5, 6, 2, 7, 9, 11, 14, 18, 19, 20, 2, 7, 9, 11], rfl⟩

theorem c18Known : Known c18Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) c9Lower) c6Lower) c12Lower) c3Lower) c1Lower) c15Lower) c5Lower)

def c18Links (i t : Nat) : Option (Nat × Nat) := dagLookupLinks 0x11ddd6ba0722e41c0b80700e01b8b61684c89902f352c915021a62e63a44a89012020440080100200400801001c4308510a0140208400801002004008010020040080100200400800c41802104008010002 0x37ceed94d64ba4433516496c43d8656aca5f1bba2f6c4698858a3a1455a5e74b4c8c943d204a3ce459c6d40787204a3e1c552870719cc0e281420f44214f30964d1888789093d10753cd25924610127328dc41a461a126328bc556882a8c503c5849388248c28248e510881ea2391868a8c0f0e1d2c2450209ca11101d2c323050f081004201c50214049c0628004390ff00f 11 4 9 6 0 4 (i - 0) (compactToken t)
def c18Moves := noMoves
theorem c18Autos : DagMovesOK 0x1c6ef7 0x2473 21 c18Moves := noAutos 0x1c6ef7 0x2473 21
def c18Word (i : Nat) : Nat := unpack 0x71a0d78d001c6630e2339f019cf80c81c0031c365261339f0884104ce782412b1aa5184da4c22100377b81bb180d16e068840267b81331804d84022000101b80800000dee006c2003210013dc0098400037 21 (i - 0)
def c18Positive (i : Nat) : Nat :=
  let j := unpack 0x290d39c8161866025e983968395c85a0e529ca2 5 (i - 0)
  unpack 0xffffffffffffffffffff00ffff00ffffff0000ff00ffff00ffff0000ffff00ff000000ff0000ffffffffff0000ffff00ffff000000ff0000ff00000000000000ffffffffffff00ffffff00ffff00ffff0000ff0000ffff0000000000ff00ff000000000000ffffffff000000ffff00ff000000ff0000ff 56 (j - 0)
def c18Negative (i : Nat) : Nat :=
  let j := unpack 0x5272946307bdcd62d49420e739ca4080c520c41 5 (i - 0)
  unpack 0xf9f9f9f9f9f9f9f8f8f8f8f8f8f8f4f4f4f4f4f4f4e4e4e4e4e4e4e4e0e0e0e0e0e0e0dbdbdbdbdbdbdbd0d0d0d0d0d0d09b9b9b9b9b9b9b999999999999997f7f7f7f7f7f7f66666666666666646464646464641f1f1f1f1f1f1f1b1b1b1b1b1b1b07070707070707060606060606060404040404040403030303030303020202020202020101010101010100000000000000 56 (j - 0)
def c18Recipe (i : Nat) : Nat × Nat × Nat :=
  let t := unpack 0x213c52f6b0e6abb6334d6e5cec5597ad2d0852319c1928122c2bda47b80f611cc035405d1ca31130720c03c186200ba20c2015081 15 (i - 0)
  (c18Word (unpack t 5 0), c18Word (unpack t 5 1), c18Word (unpack t 5 2))
def c18Codes (i : Nat) : Nat × Nat × Nat × Nat := (if i < 36 then (if i < 1 then (let j := i - 0; (2, 2, 4, unpack 0x1724258b 30 (j - 0))) else (if i < 5 then (let j := i - 1; (3, 3, 3, unpack 0x9003460972431405b0cf6206b33105 30 (j - 0))) else (let j := i - 5; (4, 4, 2, unpack 0x253b3080be37020240a302021e0c48085830e4bcb54202e2d40607c670601f2a45807df5180166620805ca8e60166731005d71060177d41c05b20f73372f5180ddfda80152a358455b3061150941a455f506914f8c1ac5360f6b14b839ac56fd06b072a30a41df502906e83d841ebb06106b83985 30 (j - 0))))) else (if i < 56 then (if i < 43 then (let j := i - 36; (5, 4, 1, unpack 0x4a8c202fa8100f8c1805c1cc06fd0601506b083830a4 25 (j - 0))) else (let j := i - 43; (5, 5, 1, unpack 0x33c830809568c2029783080beab0201f58c1805d60e60155835849520c202128308024186202fa830807c60c2017073080 30 (j - 0)))) else (if i < 57 then (let j := i - 56; (6, 4, 0, unpack 0x83080 20 (j - 0))) else (let j := i - 57; (6, 5, 0, unpack 0x1583080 25 (j - 0))))))
def c18States (i : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (k, wc, hc, code) := c18Codes i
  some (k, lookupFields c18Word 5 wc code, lookupFields c18Recipe 5 hc (code >>> (5*wc)))
def c18Tags (i : Nat) : List (Nat × Nat) :=
  let (_, wc, _, code) := c18Codes i
  lookupFields (fun t => (c18Positive t, c18Negative t)) 5 wc code
def c18Picks (i : Nat) : Nat :=
  let j := unpack 0x1e00000223016c8c2000000000040000000000000000 3 (i - 0)
  unpack 0x63a7480 4 (j - 0)

def c18Check (i : Nat) := dagCheckNode 0x1c6ef7 0x2473 c18Chart (dagKnownCloses 0x2473 (pickedBounds (c18Picks i) c18Cuts)) 58 c18States c18Moves c18Links (0xa034260d090341c0d05834120d03834040d0a028260a090281c0a05828120a03828040a0a0182606090181c060581812060381804060a0142605090141c050581412050381404050a0102604090101c040581012040381004040a0042601090041c010580412010380404010a0002600090001c00058001200038000400, 56) c18Tags i

def c18Root (t : Nat) : Bool :=
  let st := rootState c18Stock 6 t
  !dagAllowedRoot [] st.2.1 || dagLocal 0x1c6ef7 0x2473 c18Chart (dagKnownCloses 0x2473 c18Cuts) st || (dagRef 58 c18States c18Moves c18Links 0) t st

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18RootB0 : treeBlock 0 32 c18Root = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18NodeB0 : treeBlock 0 32 c18Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18NodeB32 : treeBlock 32 26 c18Check = true := by decide +kernel
theorem c18Roots : dagCheckRoots 0x1c6ef7 0x2473 c18Chart (dagKnownCloses 0x2473 c18Cuts) [] (dagRef 58 c18States c18Moves c18Links 0) c18Stock 6 = true := c18RootB0
theorem c18All : treeBlock 0 58 c18Check = true := (@treeBlock_merge 0 32 26 c18Check c18NodeB0 c18NodeB32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c18Lower : Lower 0x1c6ef7 c18Stock 0x2473 7 := by
  apply lowerDag (picks := c18Picks) _ _ _ _ c18Autos _ _ _ c18Known _ c18Roots c18All
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c18Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def c19Stock : List Nat := [59, 1858, 229640, 852496, 1704992]
def c19Fact : (Nat × List Nat × Nat × Nat) := (0x1f877b,c19Stock,5,0x573)
def c19Cuts : List (Nat × List Nat × Nat × Nat) := [c7Fact, c8Fact, c9Fact]

def c19Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 4, 5, 6, 8, 10, 0, 1, 4, 5, 6, 3, 9, 15, 16, 17, 18, 19, 20, 3, 9, 15, 16], rfl⟩

theorem c19Known : Known c19Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) c9Lower) c8Lower) c7Lower)

def c19Data (_ : Nat) : Nat × Nat := (0,0)

def c19Links (_ _ : Nat) : Option (Nat × Nat) := none

def c19Tags := dagTraceTags 0x1f877b 56 (dagTagBases c19Stock 0xff0000ff00000000000000ff000000ff0000000000ffffff0000ff00000000ffffffff 0xd0d0d0d0d0d0d06a6a6a6a6a6a6a1d1d1d1d1d1d1d0202020202020201010101010101 56) 4 c19Data
def c19States := dagTrace 0x1f877b c19Stock 4 c19Data

def c19Picks (_ : Nat) : Nat := 0
def c19Check (i : Nat) := dagCheckNode 0x1f877b 0x573 c19Chart (dagKnownCloses 0x573 (pickedBounds (c19Picks i) c19Cuts)) 0 c19States noMoves c19Links (0xa028260a09028220a080281e0a04828060a0a0202608090202208080201e080482006080a0182606090182206080181e060481806060a0142605090142205080141e050481406050a0102604090102204080101e040481006040a0042601090042201080041e010480406010a0002600090002200080001e00048000600, 56) c19Tags i

def c19Root (t : Nat) : Bool :=
  let st := rootState c19Stock 4 t
  !dagAllowedRoot [] st.2.1 || dagLocal 0x1f877b 0x573 c19Chart (dagKnownCloses 0x573 c19Cuts) st || (dagRef 0 c19States noMoves c19Links 0) t st

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c19RootB0 : treeBlock 0 32 c19Root = true := by decide +kernel

theorem c19Roots : dagCheckRoots 0x1f877b 0x573 c19Chart (dagKnownCloses 0x573 c19Cuts) [] (dagRef 0 c19States noMoves c19Links 0) c19Stock 4 = true := c19RootB0
theorem c19All : treeBlock 0 0 c19Check = true := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c19Lower : Lower 0x1f877b c19Stock 0x573 5 := by
  apply lowerDag (picks := c19Picks) _ _ _ _ (noAutos 0x1f877b 0x573 21) _ _ _ c19Known _ c19Roots c19All
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c19Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel

def c20Stock : List Nat := [61, 30724, 233480, 860176, 1720352]
def c20Fact : (Nat × List Nat × Nat × Nat) := (0x1ff83d,c20Stock,6,0x3031)
def c20Cuts : List (Nat × List Nat × Nat × Nat) := [c10Fact, c11Fact, c0Fact, c1Fact, c12Fact]

def c20Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 4, 5, 12, 13, 0, 4, 5, 12, 13, 0, 4, 2, 3, 11, 14, 15, 16, 17, 18, 19, 20, 2, 3], rfl⟩

theorem c20Known : Known c20Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) c12Lower) c1Lower) c0Lower) c11Lower) c10Lower)

def c20Data (_ : Nat) : Nat × Nat := (0,0)

def c20Links (_ _ : Nat) : Option (Nat × Nat) := none

def c20Tags := dagTraceTags 0x1ff83d 50 (dagTagBases c20Stock 0x3ff00000ffc00003ff00000ffc0000000fffff0000000000003fffffff 0x348d2348d2348681a0681a0680721c8721c8720340d0340d0340300c0300c03 50) 5 c20Data
def c20States := dagTrace 0x1ff83d c20Stock 5 c20Data

def c20Picks (_ : Nat) : Nat := 0
def c20Check (i : Nat) := dagCheckNode 0x1ff83d 0x3031 c20Chart (dagKnownCloses 0x3031 (pickedBounds (c20Picks i) c20Cuts)) 0 c20States noMoves c20Links (0xa034260d09034220d080341e0d07034160d01834040d0a030260c09030220c080301e0c07030160c01830040c0a0142605090142205080141e050701416050181404050a0102604090102204080101e040701016040181004040a0002600090002200080001e00070001600018000400, 50) c20Tags i

def c20Root (t : Nat) : Bool :=
  let st := rootState c20Stock 5 t
  !dagAllowedRoot [] st.2.1 || dagLocal 0x1ff83d 0x3031 c20Chart (dagKnownCloses 0x3031 c20Cuts) st || (dagRef 0 c20States noMoves c20Links 0) t st

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c20RootB0 : treeBlock 0 32 c20Root = true := by decide +kernel

theorem c20Roots : dagCheckRoots 0x1ff83d 0x3031 c20Chart (dagKnownCloses 0x3031 c20Cuts) [] (dagRef 0 c20States noMoves c20Links 0) c20Stock 5 = true := c20RootB0
theorem c20All : treeBlock 0 0 c20Check = true := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c20Lower : Lower 0x1ff83d c20Stock 0x3031 6 := by
  apply lowerDag (picks := c20Picks) _ _ _ _ (noAutos 0x1ff83d 0x3031 21) _ _ _ c20Known _ c20Roots c20All
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c20Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def c21Stock : List Nat := [1984, 30848, 233728, 860672, 1721344]
def c21Fact : (Nat × List Nat × Nat × Nat) := (0x1fffc0,c21Stock,6,0x3540)
def c21Cuts : List (Nat × List Nat × Nat × Nat) := [c13Fact, c15Fact, c2Fact, c3Fact, c14Fact]

def c21Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 8, 10, 12, 13, 6, 8, 10, 12, 13, 6, 8, 7, 9, 11, 14, 15, 16, 17, 18, 19, 20, 7, 9], rfl⟩

theorem c21Known : Known c21Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) c14Lower) c3Lower) c2Lower) c15Lower) c13Lower)

def c21Data (_ : Nat) : Nat × Nat := (0,0)

def c21Links (_ _ : Nat) : Option (Nat × Nat) := none

def c21Tags := dagTraceTags 0x1fffc0 50 (dagTagBases c21Stock 0x3ff00000ffc000000000000ffc00ffc00fffff0000000000003fffffff 0x348d2348d2348689a2689a2688701c0701c0700340d0340d0340300c0300c03 50) 5 c21Data
def c21States := dagTrace 0x1fffc0 c21Stock 5 c21Data

def c21Picks (_ : Nat) : Nat := 0
def c21Check (i : Nat) := dagCheckNode 0x1fffc0 0x3540 c21Chart (dagKnownCloses 0x3540 (pickedBounds (c21Picks i) c21Cuts)) 0 c21States noMoves c21Links (0xa034260d09034220d080341e0d07034160d048340e0d0a030260c09030220c080301e0c07030160c048300e0c0a028260a09028220a080281e0a07028160a048280e0a0a0202608090202208080201e08070201608048200e080a0182606090182206080181e06070181606048180e06, 50) c21Tags i

def c21Root (t : Nat) : Bool :=
  let st := rootState c21Stock 5 t
  !dagAllowedRoot [] st.2.1 || dagLocal 0x1fffc0 0x3540 c21Chart (dagKnownCloses 0x3540 c21Cuts) st || (dagRef 0 c21States noMoves c21Links 0) t st

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c21RootB0 : treeBlock 0 32 c21Root = true := by decide +kernel

theorem c21Roots : dagCheckRoots 0x1fffc0 0x3540 c21Chart (dagKnownCloses 0x3540 c21Cuts) [] (dagRef 0 c21States noMoves c21Links 0) c21Stock 5 = true := c21RootB0
theorem c21All : treeBlock 0 0 c21Check = true := rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c21Lower : Lower 0x1fffc0 c21Stock 0x3540 6 := by
  apply lowerDag (picks := c21Picks) _ _ _ _ (noAutos 0x1fffc0 0x3540 21) _ _ _ c21Known _ c21Roots c21All
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c21Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel

def c22Stock : List Nat := [63, 1986, 30852, 233736, 860688, 1721376]
def c22Fact : (Nat × List Nat × Nat × Nat) := (0x1fffff,c22Stock,10,0x3573)
def c22Cuts : List (Nat × List Nat × Nat × Nat) := [c16Fact, c17Fact, c18Fact, c10Fact, c13Fact, c20Fact, c21Fact, c4Fact, c5Fact, c7Fact, c11Fact, c15Fact, c19Fact, c0Fact, c1Fact, c2Fact, c3Fact, c12Fact, c14Fact, c6Fact, c8Fact, c9Fact]

def c22Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 1, 4, 5, 6, 8, 10, 12, 13, 0, 1, 4, 2, 3, 7, 9, 11, 14, 15, 16, 17, 18, 19, 20], rfl⟩

theorem c22Known : Known c22Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) c9Lower) c8Lower) c6Lower) c14Lower) c12Lower) c3Lower) c2Lower) c1Lower) c0Lower) c19Lower) c15Lower) c11Lower) c7Lower) c5Lower) c4Lower) c21Lower) c20Lower) c13Lower) c10Lower) c18Lower) c17Lower) c16Lower)

def c22Links (i t : Nat) : Option (Nat × Nat) := (if i < 1920 then (if i < 960 then (if i < 448 then (if i < 192 then (if i < 64 then dagLookupLinks 0xb0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0b0a9a1a08b5e5858585858585149414039383838383838312928282828282828282119110908080801 0x44a00091400ca2001723003004003d1000711800c0780160c8034120018100000300004a0004900001280012400020c0000940001280000300004a3b3c1f 8 3 10 12 1 3 (i - 0) (compactToken t) else (if i < 128 then dagLookupLinks 0x9322448912244589060408102040810203d72c96ac58b14a850a14285088b94283860c182410000000000000000000000000000000000000 0xb4500141200289c00494000909001014001c1c00413800727000c480010280032300052800064a0010a000283000425000850000c18 7 2 10 12 1 2 (i - 64) (compactToken t) else dagLookupLinks 0xa952a54a952a54a9466cc99324c582f5cb568d1a3468c583060c18305ab162c58b16294a912214081020408101d3260a9120405080a10201 0x1c1c009a300072700200e004c9c0098380132700240800481c0090500110400225000101000712800d4600120e0041180079200100900120e003024 7 2 10 12 1 2 (i - 128) (compactToken t))) else (if i < 320 then (if i < 256 then dagLookupLinks 0xb966c58b162c55a952a549d264426ed1a3468d1a3468d1a2e52a14254878e1c3870c983060c1830548902034488102040508102040200000 0x1c0900300e00689c00d83801b2500344800102800d23000528002e4a00409c00c8300090300120c0010a000b83000a2720120e00591400aa300150400284a402494 7 2 10 12 1 2 (i - 192) (compactToken t) else dagLookupLinks 0xb976666666666666666666665444444444444444444444444444444443222221 0x320e00601000492800c2800380e007094 4 1 10 12 1 1 (i - 256) (compactToken t)) else (if i < 384 then dagLookupLinks 0xd6b5ad6b5ad6b37ad2729460f739ce739ce6b18b5294a5294a49cc6318c629084210842106100000 0x3c1000702000d07001a0e00302800902001d2800404e007c1c00f84801e06003a08404810 5 1 10 12 1 1 (i - 320) (compactToken t) else dagLookupLinks 0x829beade8cef574b38d9c06d9768c32617f4b96584aa2144c9b74c925511ce8a44322054f8a77537c1a58c8a5e62ca95509ec4b422b0f246542c6124072029012208103c410e04402001000800400200100080031018008404002001000440020000000000000000 0xbb3281694402ea4e85d1940b9a2016d2882e44b05c49581f11817007816c0902401101102004b0202c2ca054d1009d1441202302c012c0e00808f2200d00782be0905701181d81015f6502708d0475100af13a15d2302a40405719409ba3411c4402b64e83481e8270100454401940f0544120a722014d2882984b052c950a5118149064290040505100a213a12e2302861484a41e07202509e0460640405051009f12212d23028013041c1d07182509d0460620404f99409922013d23024c1503801e07c83a0230702780904ec1181801013965024a1504641d09c0241370460660404d99409aa201312302481504d01e08c03a0dc0481f008c0bc08097a3412e44025a4604b02909584c1030742460940b808094b2812844024e4604982503f83a12302023e8c84791008d84c11007823a0904701181601011565022046045194089a2011223021e04042d94082a341014401fe15042812084823039020210ca041d1008313a1032301fcca03f48c07e01a0fb0201ecca03ad15074a200d92301ea1283b9100731420232801b04603dc080363280f246a06e4603c42a06a8100e46501c68803889d06e9180e10981c012808c2406d8100d065219c8ac32d108629440bd23019e0e83299406493c0c72301901500b4080623280c34401844e83008c8350240be020164ca02309d0589180b00a412c0402ac950541180a504812a0402919404fa340994401464e81b01e02481009e65013a8802709d04d1180984401265082488c04b83405d04a048040221190112300774401184a822c8c03583c06906411409017008042b280844401064f02089d0111380802300fe0f01f8190350240540200f8ca01ed1003d13c0792300f00c814c0803b3280754680e88c81cd1003912204a2300e215409c08032b280644680c68c8189100309220602300be1501780802db280554640b48801649602c12a0572300ac06c0d80802911805102205446010808022b2803c4640768800d0a101992c02c2300741480e4260192200312300600c80b8088068490130400420e008410 13 4 10 12 1 4 (i - 384) (compactToken t)))) else (if i < 704 then (if i < 576 then (if i < 512 then dagLookupLinks 0x805f17c1f07c1e1781e0781e0781e0781e0781e0781e0781e0745c16c5a1681a0681a0681a064581601805c561581605093148520481204812048120481204812048120481204812048120264630cc03 0xaca001595802a6600528c009c10014038029490050cc00a19801386802425004ccc00949401294002428031cca0635108b813a18c23030e1486181e0c58240aa04408e040605100bf9190280203008805f88c0c101017a2322000940fc08 10 4 10 12 1 4 (i - 448) (compactToken t) else dagLookupLinks 0xe1c36ecd9b34e5c9930ddb972e59ab466cc99262c17af1cb870e1c3870d58ad58b162648850204074e1c3260c183060a9120344881014201 0x1f94003d0d007c8c00f89c01e93802a6600724e00e92401e1380320700605000ec9001d13803927005e0e009c3401c33003728006c1400d5980170200342700661200c49401783802e07005a5000b018 7 2 10 12 1 2 (i - 512) (compactToken t)) else (if i < 640 then dagLookupLinks 0x946108421083dce7358c6316a5294a5294a5294a52949398c6318c6318c52108420c200000000000 0x1081002193804266007e500104a0020a4803f07008050010124 5 1 10 12 1 1 (i - 576) (compactToken t) else dagLookupLinks 0xedbaaaaaaa976666666666666666666544322222222222222222222210000000 0x2b04008c4a0118940233300442b00889000a810 4 1 10 12 1 1 (i - 640) (compactToken t))) else (if i < 832 then (if i < 768 then dagLookupLinks 0xc5eb4a5294a5294a5294a529394a3083dce739ce739ce7358c62d4a5294a5294a49ca41884100000 0x25a3004b270094180129980249380472500904e00c81001882004704005a08010810 5 1 10 12 1 1 (i - 704) (compactToken t) else dagLookupLinks 0x80401e4e26caf154a14ca452090411e4f0632c960b05128140a049241209048208e46230180c06030180c06030148682210048040000000000000000000000000000000000000000 0x81386805e0700ba8c01543402d06805d4900b84e01643402a0380580d00a60e015c3402b1590360d00aace01509402994002a0d20a41401441c0290200510400a090013ca002783804f46009a900134a802702004d48009808013120 9 3 10 12 1 3 (i - 768) (compactToken t)) else (if i < 896 then dagLookupLinks 0xa19d9694949491908d8684817d79726d6965646461606060605d5c5958555150504d4c4c4c4c4c4c49424040404040403d393838352b2524211d19120d090501 0x2009403f92807e6700fa1401ed1803c9400786700da14016c3003b06005b0c00ee4e01d43003a0600730c00e41801c0a003783806e6600da5001b51403685006c4800d65401a82803523005b2a00ca1401a5200320680680a00ce1401841c03003805f0700c89201a1180330500674900cc1a016c30 8 2 10 12 1 2 (i - 832) (compactToken t) else dagLookupLinks 0xebd3a74e3b766cd9b366cd9b34e8d1a32e4c993261bb66c55a952a54a34284d99324c88b05eb668c5525489122140810203a64c121414201 0x1245602449404894004d48011a0e02419c04705009048011e9002343404724808d0a010c920214a0041a300824900d61401f0a0044a4807a4601124e0204a00401280792501109001a8100422300870c010c540204a0 7 2 10 12 1 2 (i - 896) (compactToken t))))) else (if i < 1408 then (if i < 1152 then (if i < 1024 then dagLookupLinks 0x958e89888581807d79757474747474747474747170707070706d6965615d595855545150505050504d4c4948423d39383835312a2521201d19120a0504040100 0x140140284a005005006a04013e5402751804d94009a2801324e01a01c0338380660700ca0e01901c0318380620700be0801b41c02f02009849012e9202581004a8500910a00b60e016810049a480590400b008015c1004a0200942b01268c015410049a480540400a608024894 8 2 10 12 1 2 (i - 960) (compactToken t) else (if i < 1088 then dagLookupLinks 0xb3568d0a13664c993264c993264c99324c891224458302040810203d78e5ab468d18ad52a14284474c9830548902040810204068c0c10080 0x710400b60e016c300540500700700de0801b8100368380a767014cce029d200532400a366013c5002943404e2480a445013650028d980512300a246014214026894 7 2 10 12 1 2 (i - 1024) (compactToken t) else dagLookupLinks 0xa8a5a19d9c9c9998989898989898989898989898989898989898989898989898928d8c897f766b6868656160605a554e463e393531271e16111010100d090501 0x16e1a02dc2805b3380b648015c8c02d0a805a8600b207015ace02cc2805a0380b54801600e02d1200599500ac2801548c02a518057b3808707010a0e02bca80420380ad0c015c0e02b52005603807f0400fc1401f41c04f1280ab0d00f80e02749403d8380aa2501520e01e02803b0380750700e80e01cc1c 8 2 10 12 1 2 (i - 1088) (compactToken t))) else (if i < 1280 then (if i < 1216 then dagLookupLinks 0x94a5294a5294a5294a528c210842108421084210841ed5a94a5294a49cc631484188421084210400 0x2e81c05d1400bb4901748c02e43405c8380b86701709002dc1c 5 1 10 12 1 1 (i - 1152) (compactToken t) else dagLookupLinks 0xa9528cd93160c08101d3260b5629509509a3054a14284468c122040810204081020408102040810204081020405081020408102040810080 0x32c9c0630500bf0721800e02f81c863a300c72b018c500108300629500c3460182140300a005f9580be28017a1202f03405d8200ba0400a09002f120 7 2 10 12 1 2 (i - 1216) (compactToken t)) else (if i < 1344 then dagLookupLinks 0xdcd6d1cdccc9c2bdbcbcbcbcbcb6b1aaa5a4a197918d8c89827a75716a65615d5955514d49454140404040403d3c3c3c3c36313030302a251e1c1614110a0501 0x562b20701a0370280752400e92701d054039c2806d8380e7280084180398a8071a300872a01ca18037c2802ab380de4901ba4a03702806d9280da2a00ec5403649c03a9500d80900e85401cca806ba400d64500dccc035d2006b2400d54600e49001283006a0680d30d01a890034c10826a400d14920d614034810068a4106a0401881441ad180611590d04501a0540339980663380cd04218214033120 8 2 10 12 1 2 (i - 1280) (compactToken t) else dagLookupLinks 0xb4d86c160b0566b158a1d027331984c2612990c8241209048241209048233188540601007cbc5d2da68b2590c86430580c06030172b8552a150a14ca28f4632c92858210c8601401 0x204560408a00809381004901fe5403f41c07e1400fb0701f49203e52407c1400fa4801f25403e0a007ab300e52b01c8140388ac0358300e12801c05603d91407ab3006b2a01be1403d0ac0799580f42701e64803c1180768500ef4600aa1a03782802d0680f04601d81403bd240771380590d01ba0e01603402b8680ed4601d85003ad98 9 3 10 12 1 3 (i - 1344) (compactToken t)))) else (if i < 1664 then (if i < 1536 then (if i < 1472 then dagLookupLinks 0x9898989591908d89827d766b656461605d5c5c5955545454545454545451504d4c4c4c4c4c4945413a35312d2c2c2c2928252424242421202020201a18120a02 0x2328c0460a008b94011607020e8c03f81c08c95011828022e08040c9408b0680fb040200920454a80898501120702220e04402408783810828020c92043810826a401000a02169004341008602010428209a90040c94083a300fe0a020a5403f41c0821400fc0a02064a03ec1c 8 2 10 12 1 2 (i - 1408) (compactToken t) else dagLookupLinks 0xb8b2b0ada9a8a59e99958b85817a7270706a62605a555454514d4945413d3935342e2c2c2c292828282524211d19151110101010100d0c0c0c0c0c0c0c0c0902 0x1c20e04fc1009c95013a04026c500460a008b8501334902669204cd9c0991380db0402624a04b49409795813028025e5604c0a00961281160702564a04a81c85fa4812825024e4a04943009203812304018808030c100910200bf04017c0804843005e8381214801b00e047c9c08f13812004023418016c3008783811b2702341a016c10 8 2 10 12 1 2 (i - 1472) (compactToken t)) else (if i < 1600 then dagLookupLinks 0xc0c0c0bab5b1ada9a2a09a958e86817d7c7975716d6c6c696564646464646461606060605d59524d4948484541403d39352e2925211d1c190f0c0c0908080501 0x989281120702b41a039c100ad0201590402b00e03a0100aca481580602ae080559200aa8201540701d408054c100981281520401900804bc940971280c60402a09004b0940a702014d0402564a0530100a582014a0402540e053c100a78390c40421860803982886103814704218a0e43041086002014609028cce0501180a28500e50702840e049c1c 8 2 10 12 1 2 (i - 1536) (compactToken t) else dagLookupLinks 0xe9c7870e1c36e9d197264c9930e0c182edcb972cd5a952a54a9528d0a1428509509eb65ca542548850203a70e1c3870e1c2c4480d1220281 0x59d200b33301654902cccc0594a80b18501642a02c6540238100a22481620402865042941c09f94013d2801ee0e04f12403594013b49028e500488a00b08201352802281404d01c826a4010c0402665004c918 7 2 10 12 1 2 (i - 1600) (compactToken t))) else (if i < 1792 then (if i < 1728 then dagLookupLinks 0xc5c4c4c4c4c4c4c4c4c4c4c4c4c4c1c0bdb6aea9a29d99928d89888885848484848484847e79756e665e595554514d46413d332a221d1c1915110d0908050100 0x2f00805dc940460201734601160805c99c0450381716702e0ce02281c0b7a3016e2802d65002941c0b52300890402ec4a4344a004402008604010a0805d11404202016f070106080594a004102016f2a02dc0802041004002016d2a00fe1405b0100b623009e2502d61a01f01004e92807b0402d44a01e81003c8200770402d24a016c300b20501630a02cece05a094 8 2 10 12 1 2 (i - 1664) (compactToken t) else dagLookupLinks 0xcccccccccccb9888766666666666666665444444443222222222222210000000 0x21fa0843f8100bd1401780702f45005e598 4 1 10 12 1 1 (i - 1728) (compactToken t)) else (if i < 1856 then dagLookupLinks 0xbdad6b5ad6b5ad6b56718421084210842108421084210842108421083dac6318c6316941cc629061 0x88112817f0402f40e05f8100beb3017d4802f81405f1180bda3110825220e4a05ec94 5 1 10 12 1 1 (i - 1792) (compactToken t) else dagLookupLinks 0xc2db2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2cb2996491b54e248208141000000 0x5402004d2a030a180610a0026928185070306080135200c21501830a030208060010 6 2 10 12 1 2 (i - 1856) (compactToken t)))))) else (if i < 2880 then (if i < 2368 then (if i < 2112 then (if i < 1984 then dagLookupLinks 0xb0b0b0adaca9a59e99929090909087817d766e696561605d56514a453e332d292524211d191511101010101010101010100d0c0c090808080808050404040100 0xc4230187460172084518940c803914504032092063d188a192816b070156084508108a092914025031e0e413c9409103914707031c4a0634940c502018948215c080628100551280a90422de4a0624a085683818948209e4a42b0108b712818825030e4a45b09489482112804224e0806181088d12811a07008a4e013c1c 8 2 10 12 1 2 (i - 1920) (compactToken t) else (if i < 2048 then dagLookupLinks 0x841e0c28095f477b11da97399bc96e09ae56915a0262ad8055c9d6665791545529538947b51454218eed3914da53398cc13110ba52b98ac12894966229872c13c8426074c1c007001c007001c007001c007001820584141050012104040c203000a102800a002800a001880410084001 0x25e6504ba8d09711012d9222592304b0150780081282202442304aecd09592512722024d2b44864609599412aa342524404924889088c11e8541df0204a8ca0930ad12512a2412304a2cc894122127a3224e4404965689008c11f86a23c0783a60409359412623424b44048c4608ec2a0ef01024566448891090d1012115a2412584804608f83511c83c1dd02047e8808f88c11e95a23c2304761a88e81d11c8102336504648d08c49d11811822f02042c4608000811733422c49444e880898ad11215422d2743284e08508c10706a2080783fe0408b194115a342212744264607f8081153282252b44465508488c10686a20a0743f80408a59411413a2112304120e864c1c0fd8102274404404888408c0fd01022665044a8d087c9d10d1181f9020448ca088d1a10f13a2222303f00408859d11032821f49443c9108651010615a2052883ec4608742a10c33421766442c9108551a10a2202132b44244b08449510811820b0d441e150810120e381020e65041a8d08309d105918202020410ca081d1010314419328040a12881008100b322004883fe8807f8ad0fe9421fc2583f64a87e88c0fc86a1f80c83ee1307d8190e38101f54943e28c87d1100f995a1f22303de9287b9190f6a201ec2b43d64607a9250f3a321e64403d25687888c0ee0241e10203be56874c8c0ef06a1dd0203b6508758950ea1181da0a4390040765990ec2331d24403ae4b073c290e30101c50203accc8755100e70521cb044388040751990e9a2c1d22843a2460734290e18101d066839e568738950e69181cc0d43920447219a0e43331c748438e8ac714aa8e31431c323038c1a8714268e20241c40443860406ed94305a361b3468bba8886bd1032514662d234b761586b82a28603e1a507a9ca0d9924130dd0241b9044a3607cc54098ca01062d654370ca18b0a316311a195230348091809950db32860146cc008b97fd110daa205fe28cbfa4f86d09d2fa11a1b1230bf81586ac292f583e1b0078ac4098698128cf823193020324500644100c91581912b031c8c0630940c5a3108a0c03148c06259c85a0210b30421640842c410 14 5 10 12 1 5 (i - 1984) (compactToken t) else dagLookupLinks 0x9e74bf65692b0932c8924411e48cac4262010b5823c04df8afa27b23c91daaea37233799b84d6669233918eebf85da2e0d688ae654aa73529088c40b9f14ddc6a430c9660a4e4e424a8f707643741838b8858428410b88043c41950c085c424a0f306182880e6007 0x6950c0d259e1a433a34765068c8a8d15101a215c33c2306861b0d08351a08543400a4332140cfc0819db3a33a6506728d0ce11919ba2033624466a460cd03619986a1980d0664150cc41e19801132f44065e46465c340cb85032e44065a460cb01e194824197040656880ca88c19482419704063a880c60a118b12d1e523064f0c0c999e192a432b14406480f0c8e1819133c2b9440640570c643618b8522fa0785ec0ec78c0894322031b2306340f0be4120cb020314860626cf0c49219622203102305c60f0bdc1218732830d288618040a811018404c30607860808c77408183b283060204aeca0c15101821182fe02045cca0c0c9d1811183010204fa880bec8c17d03c2f904832c080ba88c1728251d40205e0cc8bbd9417712a2e92305c809475808175b322ea4405d24b0ba02617383d1c80204deca0b9c08172b282e44685c6548b889d10c1182e102054046095c1d1170251d302053c4609781d1160251d20205bcca0b749d16892a29b2304ba1488ac120eb8102d72b45a04a8a648c14406a27f0c85b61488a8128ea8102ca25452e4608a4120ea81029523044e0907440815b91824d07441c0947340816bb282cd25456c460930291068251ce0205aaca0b511a16993a2d223056a040b4194167a202cd2b4598550b389e1599182870d44fc1909282916583c20a04846a08c72c081653282c94405904f0ac88c10482423404432608072c081603282c54985788d0aed1915d2202b42885881a8b0c321340542470744060947280815c3322b744056c4b0abc2613383c246046392040ab5251562322ab44055456878c1215124a2a1440550510a9ca10ca94029a2585304a8a588c1488642a60a454a1309981e1228231c7020548cc8a40261220231c5020542cc8a812214f15a2952305081a89ec3214784c243046386040a7d9914f22029c2885364b0a382613103c25904438c040a699914ca202830d44f4190a342612083b1c4020530cc8a5d1014604c1c402052ccc8a548c14584c260048386040a459914824428f44051c568a349614612a28b2305041a89e43214503c289044392040a108c11982428865050e4a8a0c8c119024285664508880a0c9614104c27007847c08878408140a202802304f64609d41213fb2827e2544f44609d01213e33227b4404f44b09e42613c03c2760463c20409e00813ba202762304eaca09d11a13993a2722304e20409c00813281026f6684dc5689ac8c13506a2630204dcca09b4a213101026c6504d21a898408135a202600204d4ca09a4a21338102666644ca91099116131a202620d44c20f098008 13 4 10 12 1 4 (i - 2048) (compactToken t))) else (if i < 2240 then (if i < 2176 then dagLookupLinks 0xfb2fbdfd2de54ee4f5d79d3c59df3eddf60fa79d03e7131dd83bbaf5c16d4d673b1a55f2a4b4c6a49d0da75332895bc95a39316683fc059e9aeb96fe35e1a4ac99613af195faa5a502a711308962492235510a8263cc9b34c1855b2558f7465628a0cf849c16e00b 0x4ad4409505092808c24e83d35b04895f0c12b9192562204a72b493e4612701e9ae0244ad6509588d12a4a225292a49e2326b40912ae1825524c4a92309320912a218253b3c4a665094a881290ae2511184a30a89300f4d6412250b3a4a065093e8d12788c24b82449d860938cf126d1024d15c4990d8930148be81e9ab83a4970209110c121d9e24333a485652900574bd08c24086a47d0745e60411c218237b3c46e4408da4611b02923583d2f10208d50c11a59e23422046723273e1491981e979010450464876881054961ea1184600d872a0f0bbc0822dc3045a48489a8c90e91022c95a4132587a44611601e0d1038449464872881048961e89184560d83421a0e441e21c22041025879c460e381e22843044f65089c9111111022614444b2747f84b1060951e211844d0c87060f0e941d0ce0382ee0208930c112194223a4444344088c4e8fec9620b92a19f250786460dec1e0cd838442860882cf11019d21fb2843e2ba5ec4b0fbc958f49183b40d46e80f0e901d0cd03843d0385d80410e11021b1543bf23085e190ba80821db284352a877c4610b83221d04c2e9020872ca10d0aa1de91843844086655108c961de11843665086a8d10d119219a204322887844610c0352168643b20a48620890b40e17401042f65085c8d10b4aa2111443bb230854cf10a1102121192530a46d20909bc082143284232306d00910959a212328423230844190ec41d17381041065082c9086812020622a4034407f4510fd48c1ab0242e502082b0c105121200a203fc2847e646104c321aa8242e40208250c1045212002203fb28433e500fc88c1aa02441065081e909039151ffa203f12306a609103a18205b324076507ee930fb91020695c35207875e088b880820643040b66480cca0fb51020515c351078808cf100d9420124c4014688008c8ffd101ff15d1e92b47ec4b0f048c1fe86d2c40d475c14c8701210c0103fa8607f2ca0fe1260cfa483f72a47ec460fd5941fa24a3f34687e48c8fc5101f81543ef2a47dc4e8fb4911e09183ec0c875a148b84081f54303e96787ccce8fa1941f3a203d723073e1a8d301e1700103e38607c4cf0f859d1f03283df4407bc570f588c1d606a34b07873c0e86641c16f8103d546433c8c0f3d101e295a3c023076a148cec128ed8103ce440798568efc8c19d0251d40207a8ca0f4d260cf2483cb2b47884a8ef88c1e904c33904a3ac040f45941e824c3ca2b47864a8ef48c1dc86c33804879e928f39101e495a3bc2307701b0cdc121e6c303c5674798ca0f2d1a1e52323c9440784460f20361d505233304873a088660108ed0103c1664780928efd101df12c3bd254778460ed8361dd84c3a9076390040ee8a11dc92a3b823076e148ed8081d9a203b0258756460e701e1d9b283b22a8762510ea48c929c303b12307610c0ebd211d72203ad230756ca0ea8ad1d49183a80d872e090e8e181d133c3a148646c880e808c1ce43039b440734460e64191cc01a39702071cca0e31151c422037a2886e4460d581e1ab02434a034674040e56181ca24439348433a900e19101c915c383284338500dc08c1aa83c355048692068ce4081c8c3039048870a880e3cae1bd94219b2806de460d501e1ae032354048690068ce0081c732838d484708880e00a21b71183680a86a60f0d6c191a982434703466e040e32181c4b2837f4986da880e2cae1b386c3500a86be128d401e1a3032336020710ca0e1d261c3234385464708880df8a21bb12c2eb230586190d982a1a782434503466a040e0a181bca4a3814643388c0e01101bf92237e2306fa1b0df0311a70243320206f50c0de59e1bc328377498336920dd88c1b206c3750946c00e8cc4081b9b3a3726506e2928dc11a1b7a3236e4406da488bac8c1b606436b0c4334180d8c2a1a682435a034660040da6181b42203672446cc460d94321b203c3630206b8ce8d6d941ad22035725867a460d64351ac0103568606aacf0d519d1a9b283524846a28ac871101a813a34f23069c1b0d3408 13 4 10 12 1 4 (i - 2112) (compactToken t) else dagLookupLinks 0xeca79cbe497809dba75c9d41b3cacc1b300c72b04cbd22ec4b912da5b416c08ac22a84a71a86b9caa5ea941e3ca8b9e1c98321f8a7a9dda87589c876e9d9b0631d72d58a144f4e95305472908a4108f29353cc292ab09c725108a51f1c7061a8c5a814904850e9c2e60a0c204049c009 0xbd50c17a5942f41425e72543604a17988c1be86a5e5034bc804178e182f13285df440bc255176c8c29403d3fc0749e4091420110d182120a020bb4ce9765942ec22a2b04405f40f175d192e9a205cc284b96488a888c2be03a52704a7e808c7f4082e92205ce2a8b94488a848c2e186457b074a4c094fc4118fd0105d6650b9a5517549d14d1185c20c8af4149494129f90231fb020ba8ca0a608c2e086452404a7e608c7f0082e9a4a5d2440ba24e86bc9c14b1185c00c8b420f148c129fa8231ff020b9cca17351a2d01445782563ee4650c4122e5b3a5ca650b8c881724a22df06459f0a8a3a0f15801d2e40231f6020b86ca17091a2e0a325c0440b7e5496f8911489185bd0a8b780e8d34129f6023202020b6d0c1671190d5a305b5440b684896cc8c2cd03c1aa070b608816b8912d49185a3020b650c16c4a92d39185a2020b60ca16bca90d71505a6230b420416ba182d5a2059f230b5a1b06b4282d53345a9650b5057169ca22d31185a50d89ec148998082d23345a3650b445116848c2d00645210a4b3e068998082cab28590454b148815ec8c2ccc30598484b10881610a10d594057a230b2cce9655942ca24459348435890161d102c0944579230aec154ec01d917010590860b16ca1601262bba2058f2b8b1c5696348c2ba06c55f0a6606041629942c4a4c588468b0e881618ae2bf944245230b0a1a95cc2a981010583860b048c86ad182c0a20580244afe4606a8282be33a57b650af48d15e5102bc15457724448a4615c42a9d6823301020aec8815d4a12ba122573230ae41486a8282b8810567860acccc9595942b0a4c560440ac85713fc1e9d782330f020aaaca1579210d4a40550454a8c8814fc9d29c918526020ab90c156d212a222055a2a8ab25486a0a829b9185300a434c141494082ac430557484a86881558aa29b1185280a4a48041555942aa242552454a8488154ca929a91852d0a8a460414d08c290810552860a9ecc952d9429f242533440a40461544362a843054f664a94ca14c91029615c51f230a9c1b15219e2a3b3a1a7670a8cca1515262a2234543464a84881504ae29e923217230a801b0ccc350cc06852b0a8a3c0414fe1829f33253d650a748814a8ae28e91853c0d8a72ca14e12629ba34536464a6a880b0caa29a144533274a6448c85c8c29886c5290a8a380414be182972321a6460a5a8814b09129591852a064a5204149d9d293328525468a488c948d101b61545222a4334541484a229013a51f244a3c460fb03228e83251c020a2ace94659428c22a517440a2c46144d9d289328511454a2088143c8c283c305064869f2884d54961aa12a4f8230a0a1b13c8290d18504ea020a08ca540915a7e2205032a434a544d58961a992a4f72329e21513a408a7b1184e8020a050c140599a7ab284ff4686a08c93f510a7695c4e7230a001b13f19427da4c4fa4943489213e51a27c2324f74405865513d8a227a93a4f42309e61b53b02a27583c2010209e30c13c19e277b284ee4983469213b4a927611934e0489d60453a594a752344ea4649d28853a0a2a7393b2012309d00f139c199a682434d044402041386182702204dc2b49b44b47c08c26c83c4710489bf0c13792626e9184d80489ac881344a126592d1ed2308e009135e182632324d54409a0569328968f711846f0489acca13551a2691444ce2563d64611b81226a4304d34989a44613461826833c4cf65099c881334ae97f9184cc0a88d809132e1826533c4c94849908813151025e1424c025a3e84611a812263c304c64649888812ecad25f92d1f12308d2091315942622344c12889724ac7c88c2340244c38609849313048c2604304bf67897c9092f51025e4304bb678974ca12e51025c15d30023273e0912de1825b33c4b56509688812ccae2591184b10a89600f4e6412 14 5 10 12 1 5 (i - 2176) (compactToken t)) else (if i < 2304 then dagLookupLinks 0xfd8fea6f90fdc4f513cc4f01bae9ea0f9a7e2277e5dd936c5d81b584d48f466ce9b324ca17188c50b0c4c112f86ba9ede6b2aac24a9ba8eca01e5d2922a3c68c962098329f4c799dd686dc1a8763b576c573546b4e1d269423d0233b2cde733a0c072a308af1b3c54c0f302a9062400c 0xe44ca1c851038d91871e668e3aca1c711038d9186e904860c041c699438ca21679258e30ce9c5d9438b2206e70a8e1cca1c291092b918305022e14ca1c2910982118304020e10cf1c091937da2159925a4a8461c1c36381430701668e00ca1bfd2237f22158425acfa4ac6ac949251186fb650df45549048c0dfa486f3254ddc461bd83237303b57604a478041bce183793286f12b8de0461ba836ab902567a0463540848e8083773286ed0c8dd2151b901191c8106ec860dd6ca1ba8113748106e6860dcaca1b908cb3082530b020dc29306fd2436a1186c1076b640949b0083699186bd076b600949ac0836c33a6d7652632091b5922369a206cf0ca8460e9aec119300106d6650d9c191b182a35c83a6d50464c8041b51943668646b80464c2041b4d103660646c5078d6e08c98c08367b286ce488d9a8c9b31103658546ca074d9208c99c08363b286c5022d8ccd5b15943631546c5230d84ca1af51035d919667048d84ca1afd1935e2206ba230d6a1559a412360c306c0668d7eca1ae08c35f06566804a61a041af59435e2206b7230d681559a8129870106bb650d74881ae4aa35c1433b1258d6e461ad8323590553b1046618041ad51035a1186b30a4d64041a699d0deb38687650d5c8c9ab510a869446ac258d564ac8dc8c35503c47b04874e0886741017e8106a2860d24cf1a199434195d50e288cda509a849635012a1be2524704619b03623d02431e442a164b1a78363300524e406874c088b1c0834c430697650d2c911a55210dea40690440cfa569a3ca233812d48a256468461a503634986468e0988f0090e94110ce0202fc020d190c1a2d94345244689440cde4b1228950cf9292352308ee09066c1033fc3067c650cfc9319ecae32f86a2f8020ceb0c19d199339b2866e440ce45719aa18334b28668498cce881998913329186640d8cc60f19880832d24262a440c1e5086d8a02eb1186590d4ab80f50481da83825229020c7eca1835250da2485d5440cae4615642a2b70521a80a2a0c0f19581232a823228020c5288178ca12ea11855807a82a0e941c1291501064e4843769018a1102e911855507a8200e94101291381064e860c8ecf18c1942fd24c5d1440c9a5718f48c2d786c5530a8ad614946c2528183c64c048c960886f01091681063c650b948814fc2a2b3852502078c8808c8800832343063b440c145086c8a02e49186450d8b741a96e4290d685053c078ac80e94001290e810644860c74ca17dd262e42205ba2ba75e5094449e3219185b80da75e14946826988810642860c80ce99059431f2345f5288b8e4616303531b8645ac0a8a760f158c1d27f02521b020c78ca17cd1a2e32202c52b8c765118e03531b0645ab0a89fa0f18e81190c810633674c64ca18c5152e29182fa0785f20906581031724c628440c4c570a848c31086a61a0c8b140e93f012908010630860c569298bd19317220625288c4e5097c0961541185890d4c3219188c2930c84c5a80789f6094854082f012a2a72309f40918ad9e3153286242b8c124a86c49414d11861f0d4c301916202927c825211020c52ca177c9514c11861e0d4c2e1913e012909010628440bdc4b0a588c30e86a6160c8b4c0f13dc1290a010626440c4a5118909630a84c5a5078b0c08c83c08311430621650c4093187d1a30f23261d440bda510a988c2db854585074a140948880830d328619498c308d185d1930b2206152b8c285697b0a21529186130a8c240e9844123080221b704243404183e1830732860d484c12881804ae3061545dc230b081a98202a29803d3fb0769e4091424118d1821209020c0ecf1811190daa305fb440bf04897c88c3030645b60a4b060e94bc129fc823207020c0b0c181194300a346032a4bf24a97bc8c2ce06a5e70a8b360e94b8129fc023206020bf6ca17e8a90d99505ee230bcc1516d41d2968253fa0464100417e2182f9a201b2280bca1b16d02929503c561074bee08c814082f93285f1498be05717bc950d89285ee230bda1a97b0322f20545b3074afe08c81008 14 5 10 12 1 5 (i - 2240) (compactToken t) else dagLookupLinks 0xb615ac6d25672b38590ec81622b08d7caba55c1ac9d606ae3570aa95542a83504a5ad11e719308944489a29d07d7c7bb6dc38d3e645b0d578eb57573aa1944c9d54c2a42112e8544029d30dea6962fd1694aaa4f624b11147723741838a5c4301890a202e408e004 0x3e21a07c0280fa0501f30d03d81407c8280f58381f16703de9807c1240f44381e00703cf0e079a1c0f2b301e48703bc0e078c100f14381e11003ba080780b80ee4391d74903ae5c072ca08e53481ca662392200724343eb91975f0a4fac0951901196e0107b0464efa8859649696d9186a707892a090684103e5c307ac4643848c1e5910b55153322258f94461ee43532883c7c90488aa088b64083e34307ab464f2a881f148cb2983c7c404a8be08cb68083e04316ae484f7e881ee0353df03c492046344080b60083dec307a0464ef8885aa09632803c7bc020f5cca1ec5263c9a2160f25ad304ac6d8949681187b00d4f3615178c1e34603b450048892088b28083d73287a945ac1c4b5a5c958da9292cf230f5a191c00292f103c68b07689e091120111648107aa860f52ca1ea1103d11527a7258f4c4a87089496711879e0d4f30151e941e3d203b44e04888e088b20083cdc3079a650f32881e60aa3c911944c0a4f2e0ed82012b478231b0042596041e51993c9b297912b6f1e554acc8c3c806a78e0c8dfc149e481ea22024443044564045e2e18bc633c78c674f16ca5e20aebc51435bf256554461e28353c40545bf07687a0910f411155010787650f0c8d1e15193c2220783244570465b642ab9b83a34d04a74008cab808b9a9435d925a556460c8c1e3bf824781860f008cdbf4adaed12d2ac2306440f1df8123bfc3077e6785ec4b07908cb9985368807a63e045dccaa94c9187720c8efa14d0ec1221c822297022ee2554a548c3b8865438048870088a54083bdb2877a46ada4515cb495949918777048ef2ca5dc0aa3bc14572c256524461dd9943baa343f02aada2511dd08c3b8a2176e2aae544aca2c8c3b503c768048ec4088adc083b9b2976f2aadf450ca308c3b382476104456c041dc9943b795528d230ecc091dc5103b71556cf25a51e461d9412bb732976f468ede8c9db910bb494576c25655e461db0293b483d42d04885a088abc083b6b2876c2a8ed6515ca09594491876a650ed2195b2c2abaa03b753046514041da1943b3a34766464eca884fc0aabaa12c764230ec6195c9c1d98e010762650ec28d10b4aab65144760230eb8ce9d6d94b8994325a230906091d699d3acb28758284eae461be42a3ab024746674e88ca1cc5103a812c6f70a8382081cc11038a94359625a49e4606fc283a1b2874b484e5e881d28a13a492d252230dec151d20120e002072e440e864f565496927118701674e7eca1cf92539ca2170c286afa4b49208c39eb3a73c650e70881ceca198b92c73a230de8151cda1837eb3a735650e68574c5c96377854733044612041cc11939722072b2a8e5e4f5c28959201186ee078766088a800839722072a2a8e364b490c8c395b286fa464e54881ca4a239412b246230dda0f1c9c1118401072567a4a2ca1c891038e9187240d8dd80f0c1c08928b28721440e38461bac1e 13 4 10 12 1 4 (i - 2304) (compactToken t)))) else (if i < 2624 then (if i < 2496 then (if i < 2432 then dagLookupLinks 0xf0f4b93c8e0ecb61a2d06832582b5d86c160b054a9341994c245208cc4621097d3e1d4e86d32990ba5c2a934984c261228240200f271349a0d068341a0b451281406830148842402 0xa1d1814343822f0405000e09f91813ec382710404ba9209601c12624823b0704948c08e81c1209402701004720809b4b81344382671004bc9809753012fc3825c4c04b6d40968ac12c9702582e04aa98094e1c12926024a460474140925a812415824787048c5c08e1201198802352804642008dd2011a14023110046d0e08c04011aa3023449045e2008ad3010303821e4804390e086d9c10d1702192704148c082524101c382021003ea1a07bc28 9 3 10 12 1 3 (i - 2368) (compactToken t) else dagLookupLinks 0xb62d8b46c2b02b9a8ea0a668aa22819ca709c27098a609826094a50926418ae21866188621884609806007e5f17a5e1781d2725c86cd9b629815ad4c4cd143d0db30cb92a8a1264831904b0cc2906803 0x2e64b05e41a0bc4281772302ed8705d8180b84101732582e00d05be140b793016eb502dc04059c8c0b68101642302d90405b00e0b54101662302d62805a8080b591815cc382cf4605a28c0b4530166a302cc4605964a082010164a3020704040c080b09a4163a4827d0f058c920ac03c1008202c2870400080b061c1604382b72e03fe080afe1c15ea482ad0c03fc080afa1c15ea601fd0405790e0ad8b81599281fc0405770e0ac8941560601fb0405750e0aac300fd0202b98705541808081015a8202b48705664a0ac8a0158c382b087055e5c0ab8101522582a92804f81e09e424151c382a26903ee180a761c14e1701f70c05365c0a521c1498482822e0526560a481c 10 3 10 12 1 3 (i - 2432) (compactToken t)) else (if i < 2560 then dagLookupLinks 0xa467b9aa6194a428ca2986a0a7e9ea785d9729c8705c06e5b16a5a168192641745894b4cd1b40cf2388d2324c8304b22a4a128099228882207a1c46914c501243a0e0310a42108020080120401004002 0x30a0d0642960bf01c1770203216706400e0bb41018486831f04063c920bac1018eb482ea0405d2080c202818e0202b88703ee180c6c9417d83925f87061c140c341c18c8202e70a06180e0c621c182850317070608140c2c2817b0502e604062d0e0c512c18aa402e5070626960b901c1893482e30a25f40e0c49a418785031104246d0e0888341810503102d0602140b841017196830f2a06001a0bc81017f8682f10406001a0c2a1c17385030c0706160e0c2c281854383090c0602080c003417f8502fe0705ca0e0bf52017e1402e40705f88c0bec3c1708202f84505ee960bdd2c17b1282f50705e81a0bcc28 10 3 10 12 1 3 (i - 2496) (compactToken t) else dagLookupLinks 0xc26e5b82d9b2ac1aae9aa0e7296e5194249922419022b8a22883208805eb7a1da745bb6e1b86a9a86698a6216c5a16854d424e52a46903390d9328b3250821e46a168581605816051124480e81c04402 0x7b05c47a4b81eb9583d62806780e0cf4101e9a303d04607741a0f55a81e39503b70d0668080f1d301e30203c58807888c0cc8101e1a4833104246d0e0f08b81980203a80a0762500ed5a81da1683ad2507340e0e7cb81d61583980a0732080e8ca01d3b483a5490744500e99a81cd8683a56707485a0e80941cd06839f2e0732200e78ac1cc08039d2e072e1a0e592c1bc9703812b06ee500e29a81c4a2834f070706ce0d38101bdb503740f069a080da8b41a20183624806c2540d80a01afb303572806bc200d74181ab83034c1006961a0cf8b819e83033c03065e4a0a184099706832b0a265a1a0ca8289960813291006521a0cb4941950382f00405de080c9c94191838321670650920c98941910383286705ec140bd410 10 3 10 12 1 3 (i - 2560) (compactToken t))) else (if i < 2752 then (if i < 2688 then dagLookupLinks 0xae2b8ae2a3a6698a4689a227a9c66298259962588f22a8a22888612809f97c5e9785d9745c9721c8705c070196609795a95a50d2442cf3388d9360c32ac931ec6a14c42100390c4290a01a0280800400 0x42b4c0858920da828215c383d96a08525a109ca01b283836404084d0e0d8c10210a584204c083e920d84281b103841f6606c00e1079a420eb48418490838d2105d2420db4841a8708350e10644020c3384176a07de5a0fe0a0204c404086a080e901019141ec1704051007f8ce0d38101fdb503cd4b069a080f8cac1a50503e22e07d6560d24281f31703e52b0690140d70101f41583470a06b6080f9cac1ef94035a0407bc500d101c1ab8203e26a07d6ce0d0c1c1f21583420a07ba080f9a201f2b503410707c85c0d00281ee0203cd2d067e0e0d74a01ee8803dc0d07b6ce0f64ac1ed3383db6a07b4d40f609419f0392f62525ea0e0f65a8 10 3 10 12 1 3 (i - 2624) (compactToken t) else dagLookupLinks 0xd4b50d4349d2341ce738cc730ca71ac2af3b6ed1ad29ba2a7a9c6629664a9062484a09822017e5e3765d16edb16a59a5f16a5854b4e9384710a3ccdb2f09c20c791c47016c4a120330a4210801904402 0x23b1693a02506ae5011d43423a1704732808e4200be82897d03846a0d26b60811a44023886935c0408dc1a11a0289ad0213570403c82011b43423385133d0408d8204e7c349cc82046b1008cc1a11a5a8238b384651008c84a118c1c2311404611008b6180e481c22733845f2508b41e11781c22ea584590c08b850115c401c78384476708aa4a11501c229a5845228089ece1144b41c10383810707000e1131181be82044b8808565c1128ac1be0503fa2506f40e0de41c2243383f92506f00e0fe0941bb83844688088a5c107cac1ba8503cd2d06e60e1108b41fa92837207079a5a0fd0941b88384444608825a0fcc941b80384434608805a0fc8941b783843f2d07e24a0db81c2222304434907404a10f43c1b60383ef4606d61410f4b41f612843c0707e05a0fc0b421b9504374c08625a10c0a8 10 3 10 12 1 3 (i - 2688) (compactToken t)) else (if i < 2816 then dagLookupLinks 0xb0aaa5a4a4a4a4a4a49e9995949190908d86817a726d6c66646461605a555454545451505050504a484848484544444444413d393838322d2c261e16110d0902 0xa4726048e10091c541235a424524848c6909170e1229a823a8514872e0912565220aca43c404896a0908ce11fc282423514742508e80e120828241a493620728e60e12092424095847c0a08fc1a12004023fa6047e4908fa5611f04023e12047b6908f09211dd249d114047a6927465011e4aca0c8804786708eed411cc28 8 2 10 12 1 2 (i - 2752) (compactToken t) else dagLookupLinks 0xeebb8e8f92def6ad4f3bcab1ac0ef2b6ec3acab0a8a92a0a6b9a26192e3388a12826087b1da6f1aa64d895e9715a55a5453b48d0b3e8ea368ca304ab2688a1e8711a4611645812841100240480200000 0x1384342578384e228098c2012b81c2628504ad0709881a1380282560384df0d0986141308402730684de0a09521a1374282608384c24c09cc9212f03425b8384bb1009b81a12d81c2678684b507099c1a12e42825a0384b31009b61a12e0282660804b10409cad213003425f8804da0d097c2013241c9588804c80d097a141274102712484d90d0938081391a827188049b0409c4ce12681024c8804d80d0960081311242702304a92b09ba501371a826d9404bb6a09b8ce12ccb826d9584bf6a09b4ce13659c24c8804d80d098cce1341a826694046b04098cce12eda825c1404660409789212dcac9ad8204bb4c096c5c4d701025ca304b42826b40812eda825994139f0726b20812c8a09ac0204b66a0970504e641017b1404b00d26ae1412b99c24d0384a76a0948501288a09ac02049628092a2012512c2499404922809222012443024824048a4628f05011dc2824844048f2e28ec8c11d828 10 3 10 12 1 3 (i - 2816) (compactToken t))))) else (if i < 3328 then (if i < 3072 then (if i < 2944 then dagLookupLinks 0xa8a92a267a9e26a94e498ea388aa288860480200801f2789d2741d0725ba6e1b865590641825e5715a55a5293346d0a420fa3a8da2f0a3280992608a1e8711a45a1284812048120330c0300882002c01 0xb18d4162d142c23385720d0afc4e15f9242be970570690ace9015bda42b72585622b0adad215b1a42b5a5856a870accd215aa1c2b4c405686a0aca8a11d0b82b1b51405100ac4ce15849c23b258560270abe901574b429706854d880a98d4152d202a5228549100a76d414e89c2983385286a06e89614544028a06851b690a321a14689428c08051107058820145c342880505160d0a1e1414562028a35050e6926a60e1424ac9aa03850d6927448c1420ac9aa83850c4b27468c4d581c9a805050b88269e0e11e59c27f85050a100a12ce1421a89a70213a025269a0813c040a770684ee0a29fe9613fca827f3504fd27069e4a13c9a8 10 3 10 12 1 3 (i - 2880) (compactToken t) else (if i < 3008 then dagLookupLinks 0xc5302bcae2b4ac2aca9ba46829ca69916398c62986a0a7cde9785d26eda36658a5e9715a54c4e93847103400f23a4cc2b09a22888220881cc701c0691a0611645112448120330c0300a4210640a02001 0xc4e9209f43c30a0604f3040b1298188d2430e05061b070c1cce53bc102ef1414ee040c169653c4103051594ed070c128c13d834a76020608460bfe8c17a434300a305e80d0bf29217d9a82faa605f4460be64814a4102f5a304f10409e00817899c2778205de2b09dc081781302efa484eb040bbc9253a4102ee1414ea040bb65017683c2750205dd480bb21e13a4102740205d80f09ce0e177118a740685db490baed416fcb41f61285d00d0b9e081731a82908685c7490b8c4817143028e0213ec250b88144e801c2dda585b5280aea1416d1242dd1705b92b0b70081621242d99405b7100ae60e16119c2b905057a490ae20e16b13029a1585ab2429d01a1670ac2cf25859b2b0b3a5c16719c2cda4859a0d0b341a1608ac2cba58592690aea1a1644b8 10 3 10 12 1 3 (i - 2944) (compactToken t) else dagLookupLinks 0xa628aa06809e66a9a25a92a489064090240902398c6298a22888620866117edf17a5d36eda3665986618a605725c15b561585614a52148505394e1384a9133ecf8370ca2cca22808b1cc5b0d41402401 0x6610a2cb808198434b2e0683b0280738081981a81cd8203ad25073408197d9832e95865e4c0cba9219701032e0506052b0c069815742832d820602280bfc5017f5242ad050658040ca8541804a0a828206544c0c1892194c102fe1405560a0ca4081414102f0a4865104282650194028327838648870c8e9618f5a82fc9586406a0bec561905a831e228539070c725618dc3029c038640880c7e9017d0a029b8386330f0a6c0e18c120319078535070c7c9814d03431e9706310f0a741418e52431a860531040b18d418e114a028386376a0c6c8a18d4b81a7838634040c569818bd242f89402c30f05861e17bca0 10 3 10 12 1 3 (i - 3008) (compactToken t))) else (if i < 3200 then (if i < 3136 then dagLookupLinks 0x9b4ba471a87c321906823ede4ed7336db0cf6330574b2582b552a24ea7138964a2450e8440a00f472369a4ca642d960b0582a9449a46208f4783c1c8e06a341a0c460270f0581c03 0x3f52506e4080fd0941b88206874807e64a0dc0101f912836f040d0c900fc4941b702066e2806da080e80942df878685040cface19e8a03350686844b0cd0141a0d2c1b40686670a0d04560d9c403330683660d0cca141990281b20806630d06c61a19882823982067f660d02d219f52434034867d670cf45619f11433da2867a2b0cc21a19e44033c348675480cee9619c0ac3379586764b0ce8d219cd141ce97150a100ce2d419c19c337b503a44b0cdc4e0d5c1023902066d4b065e0619a4343362583680d0cce140d9c403330683660d0cca140d904033186866b6a06c61a198828 9 2 10 12 1 2 (i - 3072) (compactToken t) else dagLookupLinks 0xda761d8360d8359d4750d2748d2348d2348ceb38cc729ca313bd2d4aeeb1a8a8b9b2458ca2984dfb7a9cc721ba6c59b66191609795a95a545494e92a414f236cca2e8aa2688a1cc62164430c82204802 0xd64081b203c36216847f4c0d865c1acc34b31821664042cc4081a65a8358928396040d60d21a612420a940395040d2cce1abc94354838394040d2ad419dcac1c9820392040d52961a50a0349a48413280d50081a31242091406a7100722081a95a83453386a6250d480e0e4010352a4038f040d48961a89a420814038e040cec561a8c941c68206752b0718081a45243411586722807160819c4a01c50203890425ec501a7c94344020388040d361a0e1c1032f05069046070c081a25181c2820384042832081a749434e02069b4905601e1a69a41fe1415082509c40c0e0c1034bb38382040d32961974281c08206924b0700081a45241bf8206904606fc081a3d181be88068e670d1a080feca0a8492837b0407f44a0de8101bc82068b6707f24a0de0101fc128377040d12920dd81097b140688040cd61a0dcc10 10 3 10 12 1 3 (i - 3136) (compactToken t)) else (if i < 3264 then dagLookupLinks 0x826017add3709b96e1b86e1aa685996619864590625815e57156d5154150541424e52a44d10409003c8e9384d2324b32c0a92a0a82a0a1280a028099260831c862180601805212441100390541002401 0x2b384a1be03437f2306fd2d2af44a1bf92437e0806f00d0dfb101bbc4037e1286fa670dda1a56803c23f0206e50d0dc81a5ad43437c8206f8250df0565acc34acd0216b20a0dee1e1bac343789286f5280de8081bc094377879571040dd0141b9c1c36e2606e3040dc4981b80a83702606df040dbc5a1af8a03600506dd070db85a197930ad08206db250db41e56901036c0795a2040dae1e568c1036d3486d9042b401e56803c3690606d22e2844501ad8943688506d0070d680e1acc1c 10 3 10 12 1 3 (i - 3200) (compactToken t) else dagLookupLinks 0xd96a73598c55eaf171b85a6c352a4d22833294ca2512894486412090466311888c4213017cbc5d2e16cb2982b95c2a950a15024904803c9a8d06834184b23c188a45028108643003 0x39b169579252af84a1cd4b4abd928739460e704a1bf924378038737252af05a1cc8a039895071c282af05a1cb4a8396a6072c282af05a1c9924391968720280dd40e1c7e1c38c140717280e32501ba02898b9407156a0dcc141c512c3728507134c0e240e1b901c3883307114b0e21101c3d18386c3870c4c0e160e1c24403832407066a0dfece1c05243829287044b0e065019741cada928700672b6c4a1bc834 9 3 10 12 1 3 (i - 3264) (compactToken t)))) else (if i < 3584 then (if i < 3456 then (if i < 3392 then dagLookupLinks 0x8bc2e04fd7e3cdd4e872b91c2dd6b34594bf5cae170b85c2e16ab156ab152a550a813492452150884422110884409e8de6630974ac4e249209045209007435170983c16058140200 0x3bd97042f250eec0e1de8b8217128775072da2565b40a03bb880770280ec60e4fc010b651596c9280e8e201d7c94b6114075e490eb44a1d64943af35075d0d2e26925c48ac9b1020742102b364a1be01c335838755282d745055e0b42119416bb250ea8561d4ca02111596b628076ad41208103a9128751070e965a1d3c943a703874d2b0e98081d1c403a31687416a0e8a4a1d10a8390940742100e82961d021c380a4873d250e784a1cf924abf1407016a0dea145c3124b85959581250de6141c019cac19286f20a2b044a1bc41c 9 2 10 12 1 2 (i - 3328) (compactToken t) else dagLookupLinks 0xbc2dbaf2b1aa69aa46899ce6996a519424992241902398721882a017c9db761d8761d8745d0725c1701b96a9936096b54d34450fb3c4e2310ab24c7416c4a12048104390e0380e02a0a0210641102401 0xf3a4e5130343cb85079d492d1c8c5318b83ce02079d6a298cd41e71a8b469295eb252bcc081781303cd2495ea042bd0081e6524af48215e7040f2e98575c943ca230793462f025a5758942ea038796250f2a0e174c1cae91285d2072f005a5770942ed8387922b0f228c1e41183c8a30790490df80e5e34b4ae21285d00707404a10f0101e69683a0250b9e0e5e2cb4ae0128787070f1e8c5e30b4ae0928786070f1c8c1e30b4ae1128785070f165a570c943c203878f460f1c921e241cadfa3078d2b0f040e4f34103c51695bc250ba00e1e24943c40795bd04279a5a4e80943c107968507087a5a0fb0942e78387806706400e17343cae696943a070ef8085738b43bd86077a0c2b9a5a5738b4 10 3 10 12 1 3 (i - 3392) (compactToken t)) else (if i < 3520 then dagLookupLinks 0xab64c4e0acdd46e03609b00d616913405946c816213085786b82591ac055c2ae0541aa014c2a22500a68d2488c3431a1810c08034001e8ce487203239900c806212c29584a4452027113809824a123111048803a51c08d086422c314109084421a40b10314088002 0x805669008ca200cad4b8946802289002462000354b806696f0ad2dc09a5b4093ff8107fd668ff8ca1fed254b224696346cff48d2589113fca207f82b52c255a580a34af92e95e24d2ba469fdc8c3fb06a7f50a9292099f88083f9b347f2650fe292a5211b3f82347ef464fdc881fb4ad4a39567ec2a928c519fac9d4a292e944234fd4461fa4354a18669420ad2820f9fa01e4a00127e702125ecddf859a3f0b337df48afc08cdf75103f015a7df27925c4bdf78963ef12a7dd232fb81ae4b4333ee05292d09f2580fa4b0134958127db020e8e1a119410bd9a484642508c6081ec9183eaa487d4250fa60e518410384868457040f628c1f49243e89287d0070f9e545180103e7a607ce2b0f9a08115810bda3507aa670f964a1f181cb2a1407cc250f900e1ea1183d3b387cc2b0f8e081e999c3e125945f0728bc081e959c3e41587c7040f48ce11549422a0207a3672d524a1f0c1c3e014145b070f7a081e8a203e09587c22828b40e1f09a43e0a587a149264450194028327839458040e12201ee9a83cfb3875e490f764a1a901c3dd24079e670f724a1ee0a02488387b4672bf64a581c943db861742280f6ed41eb59cb031287b60a0f6a0e5814943da351604250f664a1ec9303d5241602252c004a1ebc28aff9287990a2c024a5830a03d61285e10a0f560e1e8d2cb4a1287a2692d268c1e84a0a268387a0040ebcd21e7d2c3cf2415fc252bbc4a17781c 13 5 10 12 1 5 (i - 3456) (compactToken t) else dagLookupLinks 0xf917f6c9f3cceed4ec0be3e1e0ccdc13d7d1d2d4cdd4ca4ec497c0cfbc13b88eb490b20aae8eab8ca751a587a0d39cd0979592168cd58c0386d57f5e7a93741a704f6ad665565eda5bcc58cc558d524d4d9349cf46cc41d43e8d395533d630cc299d288428022704240c210c1f861bcf188d145110ce0e0b0acd0517028a000a 0x95c8792b70c2569a94acb3c9586752aeca2559314aaa5c9544852a6882548b94a896c9502b929e5125388c4a68827f41012981f252c364a50549490a52740724c00849fb5293e67527aca24f13149da2093a258fcc1a24e42a3f2850938878fc90e24dd3149b2329354412685ca4cca94991187e31012620f1f881c498024db149db6091a491196b622291a441b5e57b6b8abe3512f8d825b67c49e8108dc11918dad0dd2521ab1901f46b03cb0a04f0e80921c811411010d6844523288718097c6a92d8212318c00fa3541e5820278710490e208a084086c3c32924861b08cfb6199b6c2b2a923651b0893b60d23491244d67445240883608af6c0956d7d28daf84ff13897c6212d8dd256fb04a6cf093cfe91b81d231b001ba3dc356bc0569210a988c0fa2f41e46e03ab0304f0e00921bc1140e01091d861238cf353527e5d15f8ee2bb20850f10097c5e12d9fa2370324620d41e48d824d4967da90cdb51d9548d329d412bfa7a55e450aa6a3146d4527f3ee46e0508c6a006e9130c9a8815a3d82957f82786c0490d608a04c086a1a4e919443a8457f4f8abc8a955cb825f1da4b67e08dc0b118d3f0dd2241934801f48103aafe04f0da0921a811409010915651a748da4511a489a32912441a7255a444aae5a9478e928ba3e4be40495cfb11b811231a7015a4402948783cd3704d21c0924341140d01090967520eca345123681a36cfe44520688344cab484154cd928f1f450f09897c5492db3324f3d846dfe48c47a854bf907d5b609a14411413010d0f65520eca34291b683a2ecfc4452048833a8a347f144cdd27f8504be2ac96d9a9279ee236ff84633d59f67a336cf3655206ca33c927678a368f64652048833c0af6779569012a99ce51a3f4a266e13ecd325d1f24ae7a88dbfb918cee0dd1e60f2b68134280228300219cd0ca4021847fb28ce549d9c88da3f91067195ece22ad9c251b3809766f91a8fd2311e40f2fd413417811ccf8671f50c33459f668336ccf6551f4ca733927e66a46cce46d99a8bb3311147ca21ccb2bf7e84be0b88c665856bf407d5aa09a0b808664c328f886199093b31d2347ba32cbc4451ec883318af662957c2725f1544b6cd093cf691b7fa23194b0ca3d61865215eca32ad1e84ab2888d479918ca10dd1e41b32803347883bc2004f148096cc40fcf48137f50211deca3250a364791a8ed2318f415e1982947303bc3104f15e0960040864ec328f086193857b26cab64611a8eb2319341bb2643347203bc3204f160096ce00fcf90138020211deca3258a364591a8ea23190015a3a02a47183bc3304f162096ce40fcf981380402190ccfa3b594642a4e8ec4899088da3ad19475220c830dd90419a3a43263f0568e70a98e80fe1941d4710239f0026ffe0463a21863ea4e8e84438f81bb1f01f63d8128e70211cd0c31c99f472b28c7149d1c892b1b11bc27a348e34418e057b1bca363712ec6d2351c44623843663603f84f07780c09e36412c188108d56517a68da34d155e6a228cd44176051aea88d45d118b8e0ad15614ade41f45103d8610756ac09e24c12bf7010be58651b10c2f91275f1a468d748579488a329105f115ebe12ad188509f60a05d491a8b92317c01ba2a8355bc03e8a107b0c40ead5413c4a0257ef0217bf0ca35a185ef24ebdd48d79288a325105ee15ebdb2ad17a50aea08d45c118bda0dd7b219addc1f45003d8630756ba0dad501344a025b2d03f3c804dfc00846ab288d4484fb4902f551b5e42228c844177251a304a25d391a8b723173615a2bc2a5bb03e89f07b0c80ead701b5a982689304b65c07e79409bf9010ba623516a46224812469c30bcf67d78acaa33d945dc24e8c049974a88a2d11046915cb990dd15c1b2db82b44d0548a30a56b613ad381f44883db2c06d1a208e78809bf5810bc167d19aca2f012746624c8cb494fb2922efd1b4652348c9465190882ef8af46395cbb728d17e512eb0974c991a81823177a1ba318355de0668c50c973015a2b42a5c403e8a707569a09a24012d9581f9e1026fd4042ed619461c30bb449d1848c9f6118460a20bb325d18048aec88d45f918bb10dd17c1b22c8295c383e8a60756d809a26012c2e8237e8021176cea2e9945d12368b94691708ca2dd105d09568b62a974051ae7c9745a92c8b424573c46a0608c5ce8668b30c972c15a2b02a5c283e8a50756d609a25c12c2e022b5903f3c004df9c08458c30b9549d1609322bd105ca15e89e2b57264ba2b8915c911a8ad2317221be248355c803eb8f0251580422ae185c1b3e8aa679704caa2a5945c0a4eb8046d6fe8ba2a1155bf2228a74416fa57a298ae5be146b7b27d6f446a2948c45206cb6807f09c0ead1c13c168108a28616cecfa2859e45033a89f6516cc93a2792644ea42b6546d1388aad911144da20b632bd6c451a2689d5b091a8992316c01ba260365af856b5e02512e04624e185a2b3f894679128cea24d94da1a4f89249b12290ed111bda022389044168857ad0ca34491448912756844be0fc9641f92ab4124d68046a2408cd9f86f88f0d967e15a23c2a44701088b861114cf2c7527444a20b1c2bd11057221ca158d92e88625b3ba46df948c43b024885861108cf2c6927441a20b192bd104572200a158c12e88125b3bc46df988c43a82487e8610facf2c392743e220b0d2bd0f65721e8a1d5d92f83525961846a1e48c43c03d8400490e2ca2a5d1b54822286d4414e451a9a89743212ca5724d49046a1608c51403e84a079056042a9e1943a430aa649d54a91a1c11954722286c44154857aa8cab53492e8632594ac49a9188d42b918aa20dd0e619289c1f42483c82a0215430ca1ca1855024ea9f48d0de8caa3511435a20a9e2bd53a55a9a09743112ca5524d48a46a1588c42403c8716515348daa3111435220a7c28d0cc51299c9743092ca5424d48846a1548c42383ca8467d0daca2a0d2754123686c4690d68ca1a91054095ea802ad0d25529e4a3432944a6c25d48246a14c8c53f86e8680c946215a14029414810a788650cf0c29dd27433220a762bd4ea55a9d09753991a86523109e14a888134208248280210c90c29799f431b3c8626750c2ca297527430242a5c46d0be8aa96d1142f220a5a2bd4b251a174a252c11a85c2314601ba1383550f82683f04904e0428ed9f42cb3a85865147493a8e51b42ba348564650aa8828e0af42a15aa372ad46c51a8d49751a11a8532314661ba1483651785684d0a543a09a0f412bf081085186145c93a8b511428220a2c2bd09e5728ac9742712ca2a24d45246a1348c42583c84a861436cfa1259e42433a84765143493a8651b42322aa1844508a88285caf42215ca1628d0865128548d421118a140dd0821b284c2b50883e83f0794240da1001950882683f04942007a0f80d50781283d02141488a0ed1041d12c83907940c88a0e1104fa2228344410664b20b01e4133289d528d3a846a0c08c4e985682f0a905c0ea748134168249d103d3a004df8808415b2882a46937251a6e08d4149189b70ad0501526d8134138249b503d36804df84084c911a817230ffa0ea570133f98257df02104ccd209525410a208202b534e55a664974c811a8162310201aa030324b603e7fc0752b6099fc812bee8108256510488d267ca34c791a8152312ee15a00c2a3ff03a95a04cfe20924fc0f49b8127e0021362cda6c195411b2881f2b534c55a6bca34d713e81d25531a46a0508c40786a80b0c935a159fe8294ac8267f004afbc0426b1954113289ab28d3544fa070954c611a81323135215a6a0274ac0267ef04927c07a4d8093ef01082144133a4ba62c8d40911897507d0020f255c133f702493d03d26a049f740841032881f46933851a6288d40d1189740ad000151fe01d4a90267e904927807a4d009bee01098466d030cca05d224c1a3681644102a56a608a34c092e8142590264aa0488c40706a97c0cd0141926002b4bf84e8110992e40f9ffc1e4b30267f7045264049f6c0840832880f4692fc51a5f48d4071188060a8fec0ea534133fa0247e3021018ca202d1a4bd1469792350144620242a40403a97804d00e095f8c08 16 6 10 12 1 6 (i - 3520) (compactToken t))) else (if i < 3712 then (if i < 3648 then dagLookupLinks 0xe423c13b68d6a94d0e399472286231beaf77aed6cd9a9b01b5aaead453cfa59145327d6cdb0979f29323ea466b876d06c1f9a3dac7858ea35b9db58d67dac64d7c82c79555ca52d389241843e283a0f781ea23b5072a0dc49a0c31185bb4af4146c25d846a87e78e2d19582bb844986ed06f80b900b6000b 0x2f629c5ebb4cbd66757aaca2f411a5e7a2abc7441740462f50425ba88289e1017341aae04295b183cb70075688096514085e9d38bd28617a2d52f41325e3220bb32e973e462e4c425b986ab890a56c40f2dbc1d5a182594602179d10af36185e6354bcb6a51a0d42f299e5e4b3abc865178e932f191a5e2a2a8cf4517885d2ec8ae5cf118bc31057841f23383c5c906cb7e0a56c20f2db41d44c838b5a065680096510085ddd38baf6a5774cea3119c5dcb28bb845576e882eaca25d2118bb61096a420e248405cb86ab7d0a56c00f69641dd9f824b4c04711e086504085d8538baf88975d0c2eb5aa45eb50bac4417565d2e8c8c5c8084b500d570c14ad7c1ed2d03ab3f04969608a23c10ca1010baa861752cf2ea19d5d3b28ba646974a8aa64d105d215cba32891781e2e3c365bd052b5e07b4b00ead281144702194002171ad4a2a9a85ce33ab9b6516ea98ae69255cca2ab984416a45cae5cad459158b96231708152290285b503cb4904971d4e2e36225c6430b8b6a96e692ae29215c4a32b8844170e5d2d40ad5c3142b85231708212da41ed1803ab4804b3ac042de69c5bc444b778856ed0c2dd5aa5ba34ab736796e4ccadc5945b8264b6f4996dc90a28d205b6a20b6c2e96d6462da8425b486cb680d56b00d2d0812d9501d9df0216bb10ad72185adb32b5a6516b2882d60a25a312c8961016ae1b22543450383cb56a716ab112d52215a9c30b526a96a2d2ad419e5a7b28b4e48743e8d2ae919c26230a0745569a882d30ba5a595cb4a231692212d20365a386ab4207b43e0ee0fc1c5a30359c7021676ca2cd52559723593d441652512ac896442868b170790fc0e2cfa9c59e33ab3a65166898acb51ac9f220b282895624b2cf44244208088d0d162c0f21f41c59dc30b3a67966e932cc919c9da20ab02596441b222434441850b150790f80e2ce69c59c354b3744164a4b2cd84243d88088c0d1104142cd69c59a444b33861664ca2cc532ce8a20b302b9648512ab49659008488710165e1b22003458803c87f07165d4e2cb62259634ab2b651654512c7c424430808810d16534e2ca222593b28b264c964a5d2c90ad591944aaf287274462c7842587824878041108d422359c58ea4ab224416285ca1ecb859095a88c2b164050ac7c96c9c918b1e079556092c5e9c58b444b15651628992c4d25440248b124416225d2c40ad43f959abb28b3b8462c3c2ad1003da2004b080082c2a9c581b3aaff651612992c212e57aa34aed4595d2882c1cba58316dac528b5624f67108c582884ac40a96090c2bf994d7d24caf44695d88b2ba110d6a15dac628b5644f67148c57186cac30ab5fd0c6bfd9e57fb3aafe6515fa976bd92657b234ae64435f85d6becb6d6815dae028b5b450e7088c57e084afb0f95c01b2b68355680549c20215f54e2be61857c354af74655ec886b3cbad6c943abd25b382462b7c4255e03daf4a735eb112bd62157a431af36955e6ccabc994d78a64af14995e0886b38bad6f15dad82b75744b6abc92ce0118ade1095b020ab383655d03caaf069380046bb29cd76c44aed8855d90c6b3532d6ba4bac846737e886bacbac3b970aeb2b90ee562b5c4156686cac80a537e046baa21d74430aea6a75d2cf2ba59d574328ae74c55cc886b30aed6e945ad62875704b6ab892c9c118add0d95ac1aab302a55c03caae069270042b969c569b52ae46755c6ca2b892d570a4aae04415be512b789656e918adc0ab56c0f2b6e9c56d328ad94c95b08d2b5d1656b220a2c2e95aa56ead4a2d5693d9bd23158e152b529c569c44ad26a95a28cab4110567974ace25959a492b308c565884aca0a756e0f66f808563538ac588958910ab0e18561332ac1651580992afd2655f220abd2e9578572ae8a2d1094384c2815764f2ae89655c922ab823156e212ad83655a86aa110ab44214aad02655983daac06b378042aca9c558c44ab065155e8d2ab91055695aaac28b376462aac4243b0808750d344009610010555538a964c555296aa6d2554a232a824414e25caaa0b553e95aa6f2854bc4b28e48c50d83ca9ca7152cd4aa6d9d438338a9a6515268d2a2d1054c974a982d54f456a9689653192aa3623144c20a8c83550b83ca240750880e26e40854bd38a9688952b0c2a51aa437b50a934c95148829d0ba549152a6d2854b24b29889542e928a3523142c0f210c1c548c42a9086151ed4aa399e546b3aa8c651516932a291a544972a882d950e5aa1b8b453995ca582594c24aa17094529922a3423150c20aa143e51686aa150794460ea1081c4dc010a7ea714e2d4a9f59d53e328a7b4b54f492a9e510535944a602594a44929008c51606aa1407936e0429ca9c538c44a708614ded529b921536a32a6c4414d65d297c9651f918a130794d54e29a622534442a678614ccd2a99599532328a634c94c493298510530174a5f2b94a24929409151f118a2b1054220f26d80852bd38a568894ab10a95218529b28a524c94a28d29411951ea20a4f2e949c5ca16cb852695ca4c2b50b456292c8c515082a100a943c14a0f828525024a200450800826d408524c42a4886148ed4a9199e522b3aa4465148698a9092d520a20a402b947e5128f89651e924a3c1094521aa83c1e4da010a264c546492a8c51051615a84f2b14604b28bc8c50e03ca28a7144f112899aa512b28a244c9446882888ba50f944a212850985028809d50f92ca1e24543a4628704242588183b0d107614283994506a20a0c2894164b20f094c1d0808390d140e0f282594504221a0728b06a50681c965038548350a140e0f20de1c50125a9f84413dc50a79496c9a9189cf07938a0920ac10502c3aa0486140296a7f5194fba209ed2b53c84b64d88c50186c9ce0793880920a810501538a018893f8d52801324f89749eb2b53cc50a7fc9541b12993323106a0e270c124fcc3a9f86513ee8d20d0b44fb1549f02893d44ae4c88c4fa86c9d90a9060142708124148209f38613e49327c4b54f81189ef0d90501a20c4284e50249ee8613dacf27b1944f5a5a9ea4413d25767408c4eb86c82e0d13d01527241e4de8249e58613c8cf278d2d4192589e24853c28827808c4eb06c82d0d13be0f209c1c4e38249cd2b53b450a7648c4e086a8280d13b014a0c4284eb83a9d604b26204273e184e733c9cd499328882730ae4e591882c0f13941b2724294e403c9c007504e0e271c124e302393002138b0c27119e4e1a5a9c2441382572700964df92493823137c1b26f4294de03c9bb0693740426ce184122609982b536454a678a14cb12a9812312d61aa5d8294b483a94804925c04269e184d333c99b499312882694ae4d21189700d92c214a50c1e4a883a9a304934408a07810c968109a18793410c267d314cc24a99e46503a8c2675104ce17299b2d932a4b26208c4bf08297a0f93341b25cc294b003a9420492a008e4b0084ccc3099867932eca26592640e2489952b930e4625b8364b383a94104929e089fa0104960109948793270ea06e1c4c934c991675320ca263d314c724a98d4693188ca62d104c517281a2e13125b2620a24c392c97d1052f21f2618354c28648190c12da1525741d4a002494e044fce0824ec0d49581097c4412984b2034284bd83c9774c52d6929fe9244bb2329754412e85ca5cca14b91188061012ca0f1fd41c4a582496c8612d6cf25a9943ff2609694992d04ea59c954b31189650d92940924c408 15 5 10 12 1 5 (i - 3584) (compactToken t) else dagLookupLinks 0xf21ddd3ba4b7214e119ba43676e9f8ceab92d7167e054bdd773c2d97596eafd9583ea36d32aa0ed384e674cb6c935d1dca2f6444d82eefdc1f24bceb77d0eaa9ca5b7506b5acf3d916b0cb5e98b73159aaa28515899c91cba1903f207b94f511cb032785b4ca77919b1ee233d053a08130b660fb81170011 0x1b1f0c359510e96143bb925b8964ae30494cce918d770d998214aec01e62283ba9a04952e08a664086c8d38d6444398056f4a4a1dd792dc442573304634a435660052baf0798880eea581254b022998021b2110b63e186c7354d89679246ce35f9266c6973c982bba5c50eeec96e2692b8c3253340463630416c587cd020d597e14aeb81e62183ba9c04952a08a65c086c5538d84675b12ca36212e6bfa4ad634439865cf308adddd12dc4c2571844a66788c65f082d280d5ae6152eb41e62103ba9b04952808a65808ebf538d7e653ae45d72f4ade9392b995231a4e1ab5c82a65e83ba9304952608a654086bbd38d76861aead535d1946b9a649214c1ae45d35888ce4a885a990d5ae214f4ac1dddb025c4804717c08666808eb4c30d6f67bacc937240aee93143c3f2571764a66448c67e86ac3d077522092a3c114c7010d6e885adb0eb5b2186b5a4cd6a489ace8ca48118eb0173d572db2385a6ea496e1e12b8b925367448e6348c6af882d560f99781aaea01e61d83a8b807351c092a34114c6010d696a5ad0ca75951aeb0973d582db23a5a723ca2dd512dc3e2571744a6cec91cc8118d5e105aaa1f33f0295d383cc3a07516e0e6a401254602298b021acd10b596186b233cd63499240927574b9eaa16dc8a2bb87250f49495cc4118d5c105aa61f33e4356b1054c380a516a1432ec1dd45824a8a04530e043586186b033cd5f675abcca3575266ae235c882bb9f050f0d895cc3118cf60d5972152c00125430229a4021ab10c355d9e6ab33ad55651aa893354d1a6a916a91f2d390e5773dca1e1a92b8b325330a463544356a8054ba107523c0e353c126a702298a023a86ca35291ac5b169c8628ba444ae60c8c45b078cf20a7508092a0c114c1010d4c879a970c7529aa6a5265d3a2db96e56f2d8a1e9092b981231a741f32dc35690852cb6077504092a08114c0810d42651a828d35011969fa218b62d39065173c095cc01189180c19dc14b2d01e57e024a7f0453ea0434fa1869eb3dd394bb9049373bd19cbfa209182e1a3c572bec96434128d3c0d922e1a34ec1e48b038d35675a66ca34b525691a21cb02b71ca56735ca1dc612d96a23195a1530141e572824d36a71a6b0c34a53169a25ad32485a508cb48510e57972d1b2bb5f056b458a1dc592d9692318080f2b9012699c30d31485a588cb4811068d15dafa2b50cc5672c8a1c73141b8e25b2d846300c1e571824d32885a630c34c126486249cd52b5a5e4aa42c94cb4118cac0d95c40934ba9c5fc442b1d879a5b0c34a5a9661b3ad2c651a4e8d349510695974d182bb5ee56f350a1dc312dc292572ce462fe04169507ccab0a95c20928c8114ed010d24879a470c3489aa65ba4ad21465a4088347cb668b95daf62b50ca5672b8a1c71141cd32572cc4634783e65483cae004946208a7640868ed38d1c495a368cb4691068c95ad18285a2e4632a01e5ff024d11675a1eca34552d686a4acf34412145a33b0ad47f959ccf2877044b65888c652854d12a71a230c34412d685a4ad08485a028cb3c51066c172ce42b99d656b378a966b143b8325b2c646343a9c686c30d0c699a16ceb42994683242d004699f6883424ba67095cce82b799c50edf096e1112b95f2319481528b8114ea810d08885a0f0c3419a967d328d0549920c927334addbd944d0425520a4a65788c65186cd03a71a050c3405aa47bb50d004c99f2883380ba66a143b7d25b8464ae29894cb01188f40a19ff10b3fa1867eb52cbc6759f8ca33ed2667d244cf94699f05cb3dcb6482168cdf2b999850ede896e1092b8a525366448e5748c67b082ca20a97ec0ea8b4114ea010ceda719d90c3361a9675b3acea6519d296b3a125673a20cd228b99650f07c96d981259e82319421528b0114e9810cde8859bb0c337194e0f234cdb2b91f8563368a247d940ca00d99b34e33622266bc30cd66a99aa90b35119669a20cd22eb7f84b675c8c478850cc1465970882be8ad659143b9b25b2ea462fc41e56a024ccaa7198692b2f91965ba21cb12b595e50ee3496cb5918bf00795a60933129c660262cc249596c8832c4b965995aaf82877384b65d88c5f783cad20499834e33022265fc30cbe6a91eed432f53265da21c7f2e95ee50ee5c96e1a12b8b22532e64632a84247a080ad10499710c32dd9e47b338cb649996a5b71f8ae57b142cae2572e44632d04265486c8f30d15a00932ca9c658c44cb086195ed56b659e657221ca72eb5b250eff496cec118ca61091e22031b0365f503caca04995b4e32b0b565595acaa2559524632a042567882ca70d71c21a2b7c2965303bb8404b2ca04327e9c64f16ac972b592450b2108c63c882c810d58ee14b1c41ddca8259710219314e325d9d64b328c912899144632544263f86ba740a58e00eee4012e1602396e0219294e324e18649354c912e99124631f042e1806ac750a58dc0eee4412e1682396f02192110b23e18647352c8d699918ceb22d9464515cc8928974c50a2d4a0644082c870f91dc1e31ec36d39852c6d07771e0970ac11c56021b370372da0431e5a9640b3ac806518fe56b1f88c6398548e10737d60931ea9c63cc44c788618eed570c0ad63b152c752858e84631cc4263603bc2a04b3de0431821862f332c5765188a9330f91061415ac1c28b5e850a190a0da992dc0a2572ae462fc436594834ac604945008a128104e7810c6aa718d2d331a1a5470348c546518ce9931392546ea48c3c44184e5cb06ca2d7a9428632836a84b702c95cac118c661098ca1f2ca01a562824a2704509208273808632538c636998a6ca31893262324a8dc491876883068a257a9428622836aa4b302c95cac918c6110958809212010630430c5f6951bed2314994625a4cc3a441862573064a257a1428612836ac4b302895cad918c030d958609211c1061ca21b502597f01aa898114e6810c384436a44b317a9c62d430c4a6a986eca317532617974c132b983a56a368acda8944c092858b84ae5508c601084ac204908c0831622162bc30c566a98aad4a379a862a33cc536758a4ca312526620a349f94418a25cb140b661715cc2428769e4b302095ca9918c4f1098021b2fdc355f7054b2706958209289411422820a0e0393280431369c622352c4c6751bace312d9462522ac494418905d30d0ad611942c1125b5e24ae53c8c62387cbed0a9580092890114220209cc02188b4e311222621c30c426a91b8d4310510616174c292858204b2bc49542e929950231800212afc12421820c3f88587d0c30f5a961e33cc3b675874ca30e52661c234c374553f28830d8b961a96cc2b2b984250b03c9657812a85c25329c462e843e5ff86cbf60d57d8152af81251182284204141a07272c08619d38c326a9862ca30c132617a2ac2e44185a5d30b0a2615918c2a10944420a1044060306a8d90d17d6152c940e4e5010c28a7184f11309a18612b328db661848ca308d3261124cc214418405d6b60a1df912b9d22317f8212fd04160f86cc1e0c96480d2ad4124e4810c1ca7183711306a2160cc30c1869582eccb0599460aa64c1449982690a36920609220c112e982057303c8c5fd884bf31057d21b2c8c0e4e4011c0aa7381711302e21605431c09697810ca302521604221be82eb7f4576fc8ade039259c62317f4212fc8415f406cc0709907806271808602d38bf06a5808ceb00d9460122ac01441800512ffc8c5ff084abd105082202ff43546c868bfc0a57f60f2b781dda4024bfa047294042fe69c5fc354bf76517ec882fd4ba5fa15abf32895b050a138a0da392cbf2257292462b1c12425820bf1a717e1112fbdaa5f7220bed2e97d8462fac4255e06abea0a57d20f2b381dda4824be8047296042f9e9c5f325abd64957a28caefd105d7972bba2b5184562eb4a15d1118b8d1057381aae2c295b383da5e07568a09652008 15 5 10 12 1 5 (i - 3648) (compactToken t)) else (if i < 3776 then dagLookupLinks 0xcbdafd9bf02fa1bc16f00ba8ee43b78ed64b21ec42ad22aa5a71e982a50a8299d1e72198a256691a23688926202870a12582160047e11e887719d447219be56d15aa5679994560a572858a16205805565558152252914054c9d22846150c64094fa436c0c6a294485016583af073c00e 0x375e1870f33edd6679baaceb7519470ea4ee1c46dc3688b74d1070d15edd22b9c3251b860976e892ce1724dc2c46b7408c70a86edcf0d5c280fb7381e6e4810dc8669b8eca371925703236dc5469b888cb70d106e115ae052adc0851b80c9770111adc1231b801ab804336df864e000adb7c1537fc1f6de83adfe04db780937f40f6fe012dbb021b709636e1b4ec4350d88673b6e4a36dc1c6c2351bb4251aea1a3615a8dda928d740d1afed46eac945d5838d7d6d1af6546a64406b8868d7c8b1af69874a924e23a30d7a31363a5635e4106bc369bb1251ae15075be2c6b7b68d644c3ac692358d18dd1128ba2071aced47534c0dd2128ba60d17460e754938dcea30ba128150a4a356c406ad050d59071a385c71c8ac68c971c6f2b1a531032f9b4694350d274c14e86271c0b8dc3928caa0a18000e349a2c61ca60d254914e65c71b4acdc2928bff0738d85672be20657b68d166a35be627298b856f868ca60a15b808330e20660368cc26a197a8c32ac405f6838cbc8818709232ed1865d181b96251972263288405f6039cb1881962da32cda8d67959ca728159e26329c40565820c6b6c18889e313130621248a5e2817e0263010405f7868a1b04182a5028681060a140a190418b71631699862c980c1228143008313a2052d141b4b25164c0c285c10623458a592836984a285810620180a582836944a285410613c58c344c1840566b38a0df4128abd1317fa202adc10614a49ade2837f44a2af0405f5068ab604183ad230389c508820a0c03181c92701d18606988c0c2e15680e2aec10564b39aba2815741a2acc10505818bf86a1444623018b8518140a1c041679102c98a058e880b1a0d161c0e2cd22c598a48b14131642202c6434588838aaf2b15584a2c6c4c58c081abb0716169c6be13057c249ad33135a45c6b90ac569898ae41015a41a2c0e2c581258af74915e28c6b84acd60140ad10d157e142c0538578231b0031357c506ac09c580098abe0a1560122bbd14577b39ab94935dc622bb8b855c868ad94c35945c2b2524564228a212b158e26683518506941a0a1014141a2820284ff5409fd6713f89c2734404ed0689cc0713720827eea04fa1809fa2d13c04a2690404ea0689cb0713700827b5a84f49409c11013b01a26f8104f3b609e64e13a4202700284e30389bc0413bc5c2774ac4e88809bb0713b808276ea0ce81409d00d13740836e931ec524ad8a465a968876e4b9e6215bd362877ce4b66cc8c6dc882d360d598814af9c1ed55024aaa0453660474d0adedb12b92a2533644634d0416db03a92a073552092aa4114d9010db54c5b6896b6ad256d5242d87465a8e8836ccb96d015ad9d2a77ca4b66c08c6d9082d970d57be0f6a9c125508229ac021b594e36ae186d4a44da8485b088cb5ad106cf15bbe225b8ce4ae6bc8c6ca86abdc0798c40eea98125500229ab021b554e36a5aa6d4352d83675244ce35a9946d3a4ada6441b385aef84a26d292cda42552504a66b88c6ca082bdb0a9b460f36881d493839aa504953e08a6a8086d0d38da0861b3e96b679256c1232d46441b3655719896d01918b09105b261aaf681ed51024b070453520436769c6ce34ad81675a8aca366d32e32a34d9a28924c503648415ec854b060770e60e3664114928209a8021b314e365e186cb25ad95495b2890b601196a2220b092e5b2656b648a9df012d9ad2318c20f2c1412 14 5 10 12 1 5 (i - 3712) (compactToken t) else dagLookupLinks 0x6b9fc9b76d9a816c89e862ce0b19c92ae351908f50f2b199324ba30643a9801d 0x7b0e1876733fec4679d88cebb0d94f66a4eecd46dd9888bb0910f6515fec02bbd9651fb04a1f6492febf25bd9049fb148df5e918ecb0ddd821abb282b760054ec907dd7e0f3b201b763827ebe049d7c08bb180f762812ebd021d794eba1a9c75da66e7d4c5d7497ba152df3da4ae7b465d6488b9c510f5c977e5d2e7cb856f9b4a1f5312fe3f25bc0c463ae44372e882e6d0d5cb814ba981f71f83ce9604fc3c09387811703010e7ea71d7111b9f62275bc32e7c861cf6d537e5a875b266e7a4c9d6288b9d510f54977e562e9d6a57f934ad75a157e6a287d444bf8ec96f2492bde0253d3249fa308df02118ead10dcc620bacc3773c86ce4c0d5bc61a396c2975083ee3a079c900eba5413f0e824e1c045c060479e221f3b430e786a5d64cff9dd9e73bb3ae76653d6293f9d526758a36e7546bce85cfac0b7f3996ddf82d3d5057f950aef56147e62287d404bf8e496f2392bddf253c6248fa2c8df01118e74105d601fb9cc3e6fc078eac0ddcc41abaa02b72a054ea007dc720f391c1d6ef838e31065d2809f86c1270d822e8d03dd1604b80808737538eaf6adcbad4b9b59d736328eae4cdc9a98b9ad2d73524aead46dd5888b9a510755976e682ebc4e5cb748b8f2c95bde82b1d5451f97ca1f4f12fe3725bbfe4639602a74d03ee42079d1e09b88c1270a822e09021cbd4e3976226f7c40e5c6a9d5299b9312572da32ea8445cb4883a9cbbf29974e272b5cb250fa7c97f1c12de9824fd1446f8008c72c084dee101c800f388412728d38ea688dca111393e21727430ea56adc9ad53a919f72633ce4b665d46cab92994751266e494c9d4293b92126750222e47441d3e5db918ba74f15ee452b5d3a51b910a2713142dd1281d384fba6c97f1a12ce43257d2e49fa248deff118e9a10dc842139044172006ce2d069d1c09b8801270a022dce041c2407382008719d38e32889d32d5b8c59474c266e304c9c5e92ba5d1b717235e88447bfa8838b4a270f92ce2c109bb42037643471583cdd8073c534e3a5a23f15444e2a885c530c7a55ab74ab3ee94655c50ca7a4d33f13a64e9349dc4e933a491b713234e9145dc4a8b3a4111712221e212ebd1e57f88caef1115be8e28fc4051787c9ef03918e8f10dc462138884171086ce8e0adc4015387c26703810e8d655c26ca78491a709145dcd101b9a1a38442a6e6050e10861c1ecf38392d74624ee8b445c1a88372cb474515ee0c2b9c1650ba249770512ce8824dd0e46f7f08c70486cdca0d1c100f381c126e4820e84865bf70c3a0d27741246df9465cee88b7dd1074095ee802afca04bf79896f19127e0f237b8a4639fc376f786ae4f07dbca0f38a813eeb024dd5045b880437e994f3f236e76445bec887978a3ef6945e5125fbce4b78cc93f0811bdc7231cd815b7cc2972703ede4079c5209f75c126ea022dc3023ce4cff7d99473924ee7146fbee8d37dd196fb221e702bfcde55f7d4aaf2d147dea28bcd24bf7c895f0691bdc1231ce01bb9bc336fa864e690adbe414b9681f6f503ce2804fba609374c1170981ee0d025b8204399e196fa430e6667dbdeceb7cd94732a4ee6448dcc68db989116f9220e612bdbe2573980ab72f946df0287c8a4bf77496f17927e0b237b7a4637b82a72083ee2204db9e08b728086f6c30e5767dbd8ceb7ad9472b15ee5528dbc650b9508d6f5118e530ddbd21b39482bee9052de8077c8c09f77812f1801fe0c027b7c04379e1871fb3ede6679bcaceb7919471f24ee3d46dbc68d37891571e222de1441c7657b780ae71d146e39235bbe4638e0376ef06ce370adbba14b8d81f6ee03ddd1075c6a0db8d0136ed825e2e03fc1404f6f008 15 6 10 12 1 6 (i - 3776) (compactToken t)))))))
def c22From1 (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be709398d594641014849c26 5 i.val)
def c22To1 (i : Fin 21) : Fin 21 := Fin.ofNat 21 (unpack 0x148be709398d594641014849c26 5 i.val)
def c22MoveCert : List ((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 21 → Fin 21) × (Fin 21 → Fin 21)) := [([([(0x114802, 0), (0x1000, 1), (0x20000, 2), (0x8000, 3), (0x10, 4), (0x24, 5), (0x9, 6)], [(0x240, 6), (0x480, 5), (0x100, 4), (0x40000, 3), (0x80000, 2), (0x2000, 1)])], c22From1, c22To1)]
def c22Moves := dagMoves c22MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22Autos : DagMovesOK 0x1fffff 0x3573 21 c22Moves := dagMovesOfCheck (by decide +kernel)
def c22Word (i : Nat) : Nat := (if i < 192 then (if i < 64 then unpack 0x184000c0fc060300300401800009ffc04f8c0277b0111f8088400440c022040110000821004008017ca00ba4005d0002210010bf00846004228021080108000804001ffc00ff6007da003eb001f1800f84007c0003bf801dec00e8400740002ff80170000ad6005420027f8013080067e0031800181000c000052800202000df80063000300000bf00042000208001000003f0001d8000cc0003000014000050000180000800002 21 (i - 0) else (if i < 128 then unpack 0x1c89d8e443072214391081c8040e1fec7027617a8e09107044a28220101020a03fff81ffdc0ff8c07fc403fe101ff000fb8807bbf03dce01ee180f70807a8603c5f81e2dc0f1380788603c4201e2000f07e0783d03c0201e0000dfee06ef70345b81a0d40bf8405dff02ef78177180bb8805dc202ee00162fc0b10004fe7027e301379c0917e048a70244200dffc06fb4037c601be100cc6006600032080185f80c2700613403084 21 (i - 64) else unpack 0x69be934cc61a657ed329a6994a34ca41a6430d3210693ffb49feda4facd27d2693e8349f01a4efed277b693a9349d41a4738d23906915fb48a51a4524d22906911fb488eda4434d221469108348801a0ff6d077b683a9341d01a0476c6ab71ffff8fff387f37e3f98c1ecc60edf38766303b3081d8c60ec4fc762183b1081cbff8e5f3872f94397c81cbe00e5dfc72e94397481cae50e5720727383930a1c8c60e4628723103913f 21 (i - 128))) else (if i < 256 then unpack 0xfc01cfe0003ad46bd2673e377bf1bb038dcefc6e75e3739f1b3d78d06fc6835e3418f1a00389de7c07f3e033ff019cf80c813ddc896ef7cb77ae5bb892ddc096eb5cb60fe5b05b2d82996c004b379e50aff2856b942a04a00a60f9cf04fe78267fc1339e099c704cc082412c0118dff77effb9c7dbffbedf79f6fb4fb39c7d9cd3ece61f667efb31c7d98c3ecc01f0630d7fff6bfeb35ff11af57ed7a946bd4835ea01ad56ed37da 21 (i - 192) else (if i < 320 then unpack 0xfffe17fff03ffef7fff40ffe607fea53ff47fffa3dffd1cffe843ff411ffa00ffc847fe2ffff17bff884ffc407fe0ffff07bff839ffc047fe013ff001fef75ff41aff60e7f9ffffcfe7fe7e07f20f7f6ef7fb758fd98c7e9dfff4ef7fa750fd3a07e88e7f4421fa200fcbe57e5dfff2ef7f9748fcba07e4423f2011f87fffc3fdfe1f0bf0f81f877ffc3bdfe1de7f0ec7f8748fc3a27e1d0bf0e81f8579fc23dfe00fff007bf803b 21 (i - 256) else unpack 0x1fffccfffe57fff23fff8dfffc4 21 (i - 320))))
def c22Positive (i : Nat) : Nat :=
  let j := (if i < 192 then (if i < 64 then unpack 0x64dda3264c56b14e911a2448911f3c78d192a58a952a50a11224080f285080f283c9101c30509101c101141c38600040060c181020204001 7 (i - 0) else (if i < 128 then unpack 0x3a68d9a2a505334658a81870e03f80fdfbc74e5c336edda3364c9bb664c98ab4e98fa1407cf1f3c64a922048304010e14080e9c326ed1ab2 7 (i - 64) else unpack 0x84e9bb568d1a3462c57af5cb18b15eb94284e912a44e9d2a44888a14223c3278701e383501d3870f1c38427cf9e3c84f9e3e78e1b346cd1d 7 (i - 128))) else (if i < 256 then unpack 0xa0132b56a55aa56a93a64c887141c3859e4080f1e4064b972a48a121e0df121c3468b0635e3a870a13a76e9e3a74e04c384fdbb468c93c2 7 (i - 192) else (if i < 320 then unpack 0x80fe1bf7ad1bb66cd193270ddb3264ddb3664c99304c60a121e161c174c58ae58992223e8509e3c68a942840794284c90f1e407931c18286 7 (i - 256) else unpack 0x3f80fe03f 7 (i - 320))))
  (if j < 32 then unpack 0xffffffffffff000000fff000000ffffffffffff000000000000000fff000fff000ffffffffffff000fff000fff000000fff000000000fff000fff000000000fff000000fff000fff000000000000000000fff000000000ffffffffffff000fff000000000ffffff000fff000fff000000000fff000000fff000fff000000000000000fff000000fff000000000000000000000000000fffffffffffffffffffff000000fffffffffffffff000fff000000ffffffffffff000ffffff000000fffffffff000ffffff000000000fffffffff000000fff000000000fffffffff000000000000000000fff000fffffffffffffff000000fff000ffffff000ffffff000000fff000fff000000fff000000000fff000fff000000000000000000000fff000ffffffffffff000000000fff000000fff000000000000000fff000000000fff000000000000fff000000000000000000000000000000ffffffffffff000000000000000ffffff000fff000000000000000fff000ffffff000000000000000fff000000fff000000000000000000fff000000000000000000000000000fff000000000000000000000000000000 108 (j - 0) else (if j < 64 then unpack 0xfffffffffffffff000000000000fffffffff000ffffff000fffffffffffffff000fff000000000000ffffff000fff000ffffffffffffffffff000fff000000ffffff000ffffff000fff000000fff000000ffffff000fff000000000fff000ffffff000fff000000000000000ffffff000000000ffffffffffffffffff000000000ffffff000fffffffff000000000000ffffff000ffffff000000000000fff000000ffffff000000000000000fff000ffffff000000000000000000000fff000ffffffffffffffffffffffff000fffffffffffffff000ffffff000fffffffff000ffffff000fff000fffffffff000fff000000fff000fffffffff000000fff000fff000fffffffff000000000000fff000fff000ffffffffffffffffff000fff000fffffffff000ffffff000fff000fff000000000000fff000000fff000000fff000000fff000000000000fffffffffffffff000000000000ffffff000ffffff000000000000000ffffff000fff000000000000000fff000000fff000000000000000000fff000fff000000000000000000000000000ffffffffffffffffffffffff000fffffffffffffff000ffffff 108 (j - 32) else unpack 0xffffffffffffffffffffffffffffffffffffffffff000ffffff000fffffffffffffff000fff000000fffffffffffffff000000fff000 108 (j - 64)))
def c22Negative (i : Nat) : Nat :=
  let j := (if i < 192 then (if i < 64 then unpack 0x80c101003c68a1620489101408e14201070e18284043c70e1a3460c16284080e101000e1058a10206880e1c2070a1020304001010404080 7 (i - 0) else (if i < 128 then unpack 0x3c7cf1e3c94f1d3670c9a305cb972c58a18305cb972a50a94284c9122240b972844b152a50a1326549972e50a94283c70d182840a0e1c305 7 (i - 64) else unpack 0x5cb18b05eb962a62c17ae5cb96ac54a98ae62bd72e5ab162b54a982c54a962950a13a74e99122427cf9e4c992a5488d1224081322428101f 7 (i - 128))) else (if i < 256 then unpack 0xb362bd6ab529d3a5468509f3ea4e9b3264b95264478b1a34589221c28309f407ef9ebd78edd3a72e5c3970e1bb76cd5b3466cda3364c99b0 7 (i - 192) else (if i < 320 then unpack 0xdbb75e9cdbb66cd7a75e9c9a3467cd972e4c98f16ac79386edb96eddbb7aedbb776ddbc17aeddb766ce1c17efdebb76dddb96edd9b36ad59 7 (i - 256) else unpack 0x70dfbf76e 7 (i - 320))))
  (if j < 64 then (if j < 32 then unpack 0x1c31c31c31c31c31c31c31c31c31c21c21c21c21c21c21c21c21c20bf0bf0bf0bf0bf0bf0bf0bf0bf08e08e08e08e08e08e08e08e08e08b08b08b08b08b08b08b08b08b08a08a08a08a08a08a08a08a08a08208208208208208208208208203f03f03f03f03f03f03f03f03f03d03d03d03d03d03d03d03d03d03c03c03c03c03c03c03c03c03c03703703703703703703703703703503503503503503503503503503403403403403403403403403403303303303303303303303303303103103103103103103103103103003003003003003003003003000f00f00f00f00f00f00f00f00f00e00e00e00e00e00e00e00e00e00d00d00d00d00d00d00d00d00d00c00c00c00c00c00c00c00c00c00b00b00b00b00b00b00b00b00b00a00a00a00a00a00a00a00a00a009009009009009009009009009008008008008008008008008008007007007007007007007007007006006006006006006006006006005005005005005005005005005004004004004004004004004004003003003003003003003003003002002002002002002002002002001001001001001001001001001000000000000000000000000000 108 (j - 0) else unpack 0x8378378378378378378378378378358358358358358358358358358348348348348348348348348348318318318318318318318318318008008008008008008008008007ff7ff7ff7ff7ff7ff7ff7ff7ff7cf7cf7cf7cf7cf7cf7cf7cf7cf7ce7ce7ce7ce7ce7ce7ce7ce7ce7cb7cb7cb7cb7cb7cb7cb7cb7cb7ca7ca7ca7ca7ca7ca7ca7ca7ca7c87c87c87c87c87c87c87c87c86bf6bf6bf6bf6bf6bf6bf6bf6bf6bd6bd6bd6bd6bd6bd6bd6bd6bd6bc6bc6bc6bc6bc6bc6bc6bc6bc68f68f68f68f68f68f68f68f68f68e68e68e68e68e68e68e68e68e68d68d68d68d68d68d68d68d68d68c68c68c68c68c68c68c68c68c68b68b68b68b68b68b68b68b68b68a68a68a68a68a68a68a68a68a68968968968968968968968968968868868868868868868868868863d63d63d63d63d63d63d63d63d1ff1ff1ff1ff1ff1ff1ff1ff1ff1f71f71f71f71f71f71f71f71f71cf1cf1cf1cf1cf1cf1cf1cf1cf1ce1ce1ce1ce1ce1ce1ce1ce1ce1cc1cc1cc1cc1cc1cc1cc1cc1cc1cb1cb1cb1cb1cb1cb1cb1cb1cb1ca1ca1ca1ca1ca1ca1ca1ca1ca1c71c71c71c71c71c71c71c71c71c61c61c61c61c61c61c61c61c6 108 (j - 32)) else (if j < 96 then unpack 0xfccfccfccfccfccfccfccfccfccfcbfcbfcbfcbfcbfcbfcbfcbfcbfcafcafcafcafcafcafcafcafcafc9fc9fc9fc9fc9fc9fc9fc9fc9fc8fc8fc8fc8fc8fc8fc8fc8fc8fc3fc3fc3fc3fc3fc3fc3fc3fc3fc2fc2fc2fc2fc2fc2fc2fc2fc2fc0fc0fc0fc0fc0fc0fc0fc0fc0eb9eb9eb9eb9eb9eb9eb9eb9eb9e88e88e88e88e88e88e88e88e88e3de3de3de3de3de3de3de3de3de3ce3ce3ce3ce3ce3ce3ce3ce3ce39e39e39e39e39e39e39e39e39e38e38e38e38e38e38e38e38e38e35e35e35e35e35e35e35e35e35e31e31e31e31e31e31e31e31e31e30e30e30e30e30e30e30e30e30e0ce0ce0ce0ce0ce0ce0ce0ce0ce0be0be0be0be0be0be0be0be0be08e08e08e08e08e08e08e08e089f69f69f69f69f69f69f69f69f697797797797797797797797797797697697697697697697697697697597597597597597597597597597497497497497497497497497497397397397397397397397397397297297297297297297297297297097097097097097097097097094394394394394394394394394394294294294294294294294294294094094094094094094094094083d83d83d83d83d83d83d83d83d 108 (j - 64) else unpack 0xfffffffffffffffffffffffffffffeffeffeffeffeffeffeffeffeffdffdffdffdffdffdffdffdffdffcffcffcffcffcffcffcffcffcffbffbffbffbffbffbffbffbffbffaffaffaffaffaffaffaffaffaff9ff9ff9ff9ff9ff9ff9ff9ff9ff8ff8ff8ff8ff8ff8ff8ff8ff8ff7ff7ff7ff7ff7ff7ff7ff7ff7ff5ff5ff5ff5ff5ff5ff5ff5ff5ff4ff4ff4ff4ff4ff4ff4ff4ff4ff3ff3ff3ff3ff3ff3ff3ff3ff3ff2ff2ff2ff2ff2ff2ff2ff2ff2ff1ff1ff1ff1ff1ff1ff1ff1ff1ff0ff0ff0ff0ff0ff0ff0ff0ff0fcffcffcffcffcffcffcffcffcffcefcefcefcefcefcefcefcefce 108 (j - 96)))
def c22Recipe (i : Nat) : Nat × Nat × Nat :=
  let t := (if i < 192 then (if i < 64 then unpack 0x519c466a3380cd466f19adcc6325398c6227108c2287317c50e22e3e1cc5a8f338b050081620cce2b4699c5482338a91e6314a34c6283e19c4e21040984207128840a241081046210088a7c21104304c1f0e8203e1c0407e61300f42ce61e858983d0b3887616210ec14421c85880381a0406dd0210d3804c197008430160405db4210b04810156589828cd1084d9621093104c1153884200d0403d302607260420d33898180b0403012080618c4c0b31830166710828c62104c2cce07858200eee04019960802b10100446820067104008c608008841000 27 (i - 0) else (if i < 128 then unpack 0x3181cce6303198c63d3298c0a653899cc863001927c6331178106187438c12d3197e52632f16c425d2d084bafb3997229142dbecce5b7a19cb45110964ac082c3ace657759c4aceb38155d66f2a3acdc5328820a4e83194498212812c424f759749c4b04135b46726368c64b1e898943b131287c212511c104a1e884923c10920762123b2ce646659c48acb349146627220fc10436819c84d133905a66320344c63f6699c7c3d040f876081f32cce3d659947acd318f196631d8e4103a18884731d398e14e731b8cc1037519cc6ca32e8d94e711aa90e234 27 (i - 64) else unpack 0x3e0c522cb4c240f83b481f04c8f400851e8e0423d1a08479f0448e468051c7c10a34f820464f91a8b40075147c0ea24f81c441f02c873e0690c7c08a159a8d421f020844c23d067c05a0cf80a411f012813e021007c039fcf8063f9f0027e3e000fb2d3e1ecf2213d42d00793a18cf0a74d1dd8a8d3b314f87553a34e871339ccce263998c4c7331098e667109ccce20399c4107338020e66f041cce25b3918c42712f884e2630e9c4c6203818c387031084df3e399ba7c713718c346d33848d869041b0c6143598c266a31848d263081a0c608339881067 27 (i - 128))) else (if i < 320 then (if i < 256 then unpack 0x5196d82b413b017221602e042bf518b57ca7142f5462a5e28c52bb518a174a313ae596c45c29c4cb7518996ea710add68085ba9842b6518896aa410ad568015aa8c42b451881673e5a2c94e1d58a8c3cb0518755ea30c2bd461c5728c1cad5183558a3062ad4e0955b116eaa5182d54a3052a546095428c10a75181d4ca301a954601524f946a24e885430b5ba8216b44fc15689e85a9d3afb62a70f8734da34ce9b3e1c5348d31a6930214d1f0ce994018d327931a6530084c9f0c6983e12d2e7c1ca58f8364a9f066943e0c92691042492008493353091 27 (i - 192) else unpack 0x5cae5c4df0438588c4703158adf63b1dbcda31b75b4216e36810db6c021b6cb65b6998cc6cb359ad868b45aed46a35996676ab34c6d565b11a8a34c351887c6a32cc6d451a3da6a746b4d688069adcf8d365899a6cd10b4d468e692911ad25a1f9a4b53e349468d68ad0f8d165885a2a341b41547c6828d04cf51a059ca3403354e7c66b2c10cd51a4598a33f331487c6632c02cc519f1973e65b2a16cb64a8ce6c85a19d90b731b2188266431442c8519c58eb431b1d882163a78c6c65399d8aa333b154e6362a90c6c45198d88a33130e7cc5614f988c2 27 (i - 256)) else (if i < 384 then unpack 0x9f45626fe3e448ba5d88c2c4d10858861f0510c3a7d0f86988c50c85822190504430c66385990c90a32996134285c220a0183d0617069fc2e0d4085c167d0b8299ccf05341a2086934c0cdc6e813f81102379be0270384025b0b7f9c4e2ff94c2dfd3e7fbf8e6737f3d146fd7728df87c3e3ed00807d20502f941209f08341bdd08847b23118f596bede88d46bd11c8e79cf9e8f247a3de49148bc5dc21783b810ef4c261dc994cbb5d07c76360f8ec51a8dd6a4523aa80eb74a994ce99f3add0a753ba154aa73b8c10e65a2d1cab55ab927ce571add6ee3 27 (i - 320) else unpack 0x8a18e893e46d0e7c81a14f8f9429f1c6833e31d020a63a04f8433f040227c0b05cf4180c9e0542b3b94b12751931ce9c6a79ccb547389628e6f2951cd9c6a39b50a71350d86e69293e4cdfc67994c011329698e62ff31cc65263983f8c7309f4c65f29044b8422196888452ca1cb6574296cae812d950944b2a9f4b65226134a4542a940c061271c8e64c3b1dc947a3d920f87d232391e450b65c860acb90464f91f85a9e3d0b51c75c0a38ec15471c9f47636ff51c69fca38ccfa351882a362f0e3e45e16808b4501116859f22aee3e4560a7c8a4144f14 27 (i - 384))))
  (c22Word (unpack t 9 0), c22Word (unpack t 9 1), c22Word (unpack t 9 2))
def c22Codes (i : Nat) : Nat × Nat × Nat × Nat := (if i < 2011 then (if i < 36 then (if i < 2 then (let j := i - 0; (2, 2, 7, unpack 0x5c8181c4c993d0e0f4322e40e6a0713266ce743d 81 (j - 0))) else (if i < 34 then (let j := i - 2; (3, 3, 6, unpack 0x6e5183a883319cf86d29206bc703a52cc6632d939036c105791870519c0b681b6081194b35414f85540c0e2736309958867282056cec81d58dec45a1690296b0e2765909d47cce814b586264cc4c64c63d40a5a0713264f5c0731ea052d03899332b24621cd029681d86264c7f3107a8148578e14b3598cb65640a41342f1f954e66322205216cb2607151a8a18c5d0389814f84b620f44c2e4c32227369c36d30731766a26053e6ba6ccb328b9030389cf438cb338645c8181c4c993d700f44c2e40c0e264ccac9188261720607132617d884a1e8b9030386c4c98c8620f45c8181852264c1e898222e40dd447132628c7a1e1720531038993188731e8b9020c6fc4c98aa1e8985c81062aa3c53519084c2e40e6a264cd74d8c63d1720735a58993260a31e8b9039a81c4f673a6599c5c81cd40e264c94b107bb7d0c4f79b0d64d59663 81 (j - 0))) else (let j := i - 34; (4, 3, 5, unpack 0x40a5a071326310e63d172060713263107a26 72 (j - 0))))) else (if i < 451 then (if i < 403 then (let j := i - 36; (4, 4, 5, (if j < 192 then (if j < 64 then unpack 0x1720418aa8f3410667130b9020c55569eea3338985c81062a868a3338ac4c2e40831556c82a8d06261720418aa79add4683338b9039a062aa52a34199c5c81cd44f5d366599cc62e40e6a264c94a8cc63d1720735a512a8cf8670f0b9039ad2d2e60eb3e19c5c81cd696273065a8cce2e40e6b4b139832cf8671720735a5af4c1f6a3338b9039ad28be60a33389c5c81cd40f673a519f0ce2e40e6a071394b2d88671720734c889ca5969833801468148591fea33e99c00a340a42d905519f4e3b73ca2e96693e18ca808dbc0cf28089b2d886710edd214b359b67c7c319636e9044d2cd07c3194c11b7480fc88893e1b8c637dba060713264f9883d10edc5d7511db60aa33e07b6e2e4c52cd93e3e18cafb73ca2e96699f1f0c654dbb2226492ccf9969823edeeb0389db60acb620876f75b6e04e30b5196c43b7bae0f79728ac214621db8a51b4b354f8f8632aedc528dbadb60aa33e1c36eb6183df79425d18c43b75b0c1efbea1ae8c621dbad9d956b04f9fab431edd20c88995e7c98228876e90dc52cd73f3e18cadb7486f2966ba11f0c656dba42bd4b35cf9f6632b6dd21bba59ae827c3195b6e9044d2cd13e3e18ca7b74859315888c1f0e263dba42c962bf449fea331edd2164b169260ff519f36e90b262b11187f9f0c7b7486ea966ba01f0c656dba41914b35cf9307c2b6dd20c889cda7cda4c1c76e906444e9f3e7732ce3b74832226579f260e245dba41903f624f9309438edd20c8b244e7cff65a636e90badb7031485a8ce3b7485d6966b9f42cf856dba42eb83de50a2aa338edd2175dddc20ca33e1c76fa189e6f55336598c43b7d0adb7d9f95a8d1a63dbe85219bd2cc1467c38edf43bcd86b26aa33e18f6fa189ef361429c32cc7b7d0c4f37aa99cb59663 81 (j - 0) else (if j < 128 then unpack 0x172606f4b3618cae2d040b93161bf6263312318205c98b0da2fd128128cc62e4c586d1a498409467c17261914b36260f857040b930c889cd9b498398205c986444e9eee659cc102e4c32226584c1cc8c0817261904362a612a73040b930c8b0c4dfccb4c0205c98bad2cd90b3e15c102ecd44f5d369b368c6081766a2605d74d99663028bb3513029f252cb519945d9a89cda71296d9f0c62ecd1d4f1a59828cf8611766a0713d9ce99663040bb357589eba6d0b658205d9ad144f55339732cc62e40c0e264c620f44c0817205334b361f0c657040b902dcb660628a7318985c816e03154a74199c4c2e40c4c987d519947a2617206264ccac914663130b903132617d4663250f45c8189cb098d43e0f44c2e40c0e264c6218c7a2617206073d0e28cf8670c8b9030389931887c1e8985c8181c4e6cda6219c4c2e40c0e273d7032cce261720607132632d883d130b903038993188671e8985c81818bdecc45c99c4c2e40c0ed91382b2d882617206070d89b2d90c4338b903030a44d9667130445c81818515ca34299c4c2e40b2227366d260ce26172059113a7bb99667130b902c88993196981e8985c81645b2270565a604c2e40b2023136599c4c0e17206eb132642d463d130b9037511d2dd67c338785c81ba88e26cb5199c3c2e40dd44713659f0ce1e17206ea23af3ed46670f0b90375118bd4667138785c81ba88dd0b0519f0ce2e40bcc78c351a4cce2617205e63c61add4693338b902f3bab5946a03e19c5c810782d54a34199c4c2e40a62966c3e19cc6571720531132628ce6631e8b9029881c4d96c43999c5c810644c98a31e898162e40831bf1365aa8ce261720418aa89b2d0667130b9020c5537d5483338985c81062aa96eb4199c4c2e40831551e6828cce26 81 (j - 64) else unpack 0x40a5a07139eb81967333a052d0389961887333919029681c4c98cb621cc7a814b40e264c621ccce3d40a5a06377db117c7333a052d03b0e2632c43e19d029681d8626fe65b10ce814b40c5ef6622e4e66740a5a076c89c1596c439a052d75c7119467c338e10296bad2cd90b3e19cae814b5d6264c85a8ce63d40a5aea43121f0ce360f2052d751b8914667168790296bad871319859f0ce810537abc705498cb62140829bc2f1d2a4ce6318205215e381d146713197502906444cae9833914428148578e14b759c4c65b40a42bc7048a8ce4632da05202fa59acce632b09d0290178fcaa713398c8881482685e3f3998c662740a42d94b35c14f8632b205216cc09c546713196d0290b660471145198c5c81485b303bfa2451467140a42d964c0c51fea331a05216cdce068114519c502906452cd6983e19cac814832227366d260e26740a419113a7bb9967133a0520c88995d3071339150290640fd88984a1c4ce8148322c9137fb2d306740a41916cc0c51469838a0520c8b644e0acb4c1c50290bad78e10b519c4b60152242966b3f18cac08008a9036cc0c51466311004548181c4d96c4338885d138c05506cd3e1a44c2e4c32226584c118420817205b80c5529d0667108b9030389931883d130845d1302c9ca2a3200980a2e89814f84b5198c7a261744c0a7c24a8cca3b130ba26053e4d9b4a3328985d13029f2e70965a8c4c2e89814f92769a8cca261740e273d0e32cc619040ba07132493596c41f0985d038981492c41d8980a2e81c4c0a7c65b10ca261732227369c36d3063130b99113249799698250205cc8899249acb4c0f84c2ebac4e6d3885b6cf8261726207132c3108c26040b930c8899613046130205c9889cda70db3e1ccc62e4c57a966c7d98cae08 81 (j - 128))) else (if j < 256 then unpack 0x40c0e136c89c1596c76220591132496596983391d037510d78e0a33196c3a81bad78e07485a8cce5d40dd6bc70c7475465b10a06eb5e3852e16eb2d8850375af1c0e90b51974b681bad78e07485a8cba2140dd4435e3842d465b0ea06ea210436d4c7c3387502ec81d78e0c45a16c42817640c5efe62300ce2140bb2062f1d311686718205d903b65ea1cc45a1f102ecaf1c286e55198cb681760bded3f712d0ce6340bb05ef6a1b95726731a05d96c17bda0ab95a18d02ecb635211056328cf881765d6bc7085ad1465b40bb2ea2f7b42d72b433a056d56379cd468d3197502b6ab1bce6f45198cba815b558de735199cc65d40adaac6fa5bacc65a10a056d56379cd46632e96902b6ab1bce6a33197442815b40e43336bb10ce2140ada07219eb81a26710a056d039094988672088502b681d58dec45196842815b40c66f9622f0ce2140ada076c90c15a2c410a056c307bb39749a3388502b6bad58df0b5196842815b3b2ad607ead0ce6340ad9d95637ad146632d2056cec81cf5c0b44699d02b67640eacf4622d0ce815b3b20633622d0ce2a40ad9d903b641588b446a052d0389961886723085029681c4c98c4398f442814b40c5ef6622e4e62140a5a264ccac91467331a052d5ea59b1f6673195d02961bd2cd8673195c5a814b5874843981f0ce3640a5ac3a41bcc1466716a052d61c4e423f193398d0296b0e27653a8c9f0ce814b586fd898cc48ce6340a5ac313c4c65966731a052d6189931fca3318f50296b0e9313308c9f0ce814b587497e98449466740a585f4b3619cc65713a052d6cc08e54667318bd0296b652cd9053e18cae814b5b3023982a8cc62f40a5ad9b9c0d0228a339a052d03899318873318f5029681c4c98c43e1cc7a814b40e27366d310e667 81 (j - 192) else (if j < 320 then unpack 0x40b71d95e382d14e632da06273630995466731941035e381d296eb3398cba81af1c0e8423398cba3640d78e074a5bacc65d2da06bc703a108c65d2d8d9035e381d2fb115198cb681af1c0e94b7598cba2140d78e0742118cba3610a06d97a178ea1ca3318c1036c102330314519c0ce81b6081182f82a8ce02740db041134632cf87033a06d820af1c146632d871036c1057918fb519c0ce81b60805e8c519c0ce2740db302713a41546632ea06d981389d228a331975036cc09c4e8a331974b681b66e6974982ba4f82140db0408c58c15468838206d8204652e0aeb3e1c1036c10233031482a8ce081b6081191382b2d467040db0408c89c15967c38206d8204657a0afb519c1036c102307d053e1c06681b6081196682c01467c40c0e26492cb2d886723a06073d0de363a7c3386103039e86dcce0579f0ce8181c4e6c616219c982140c0e27369cb71886710a0607137abf196c45f99d030389cf66ce06d19c428181c4e7a1b7032cce1840c0e264c2db2d886724a060713264f5c0671e8850303899332b246219c428181c4c985b6219c923d40c0e264c2db10ce4910a06075e381d188a3339750303af1c27ae05196c428181d78e0746228cba5b40c0ebc703a311465d10a06062f7b4f5c0b933885030317bda7ee26219c4281818bdecfd62301726740c0ed913c8c81886710a06076c899320ac41e8850303b60bded05622e4428181db3038c8e451882140c0ed913c8c820ac410a06076c89cda0ada620850303b644e7b057032c428181db2f5138732d882140c0ed82089c1596c40e206076c103960ac4571f1030384c4e6cda63b10ce8181c26273b6f32d886740c0e13139eb8196c733a060709899318ec4338f5030384d78e0c76228cb68181c245ef663b117267 81 (j - 256) else unpack 0x44e6c19584e5b8873182227360c86a72dc3e18c2ec8a7818fd828aa8ccc216444e9e063f3b9966610b2226492ccd9b498238219113249669eee6591c10c889924b3939132d30086444c92592e32d304a23b222649269659698238f991130aa0cac982288410c889c60945a65a6090086444e30492cb3530470432193132496596994c11db9460e998ce7c3194834dca307510663e1b4a2086e5183a1e57ba10c630db728c1d0f6ae68e83e18db95ea30743cfb5398c36dcaf5183a1e7dba0c61b6e5d68c1d0f42d4e7c0db72eb460e87a16e83e06db8b64dca8a2742008410a78d4d26f4c7636cc62153b22344a2d33530480429eeb1a9a53216ec400854eecbaa81aaa34f9f0f2a75b4682c8466a35006a40c4e6c6132a8cc65004206bc703a52dd6632e821035e381d084632e8d8108181c4c993d700f4420840c0e264ccac9188210420607132616d88491e821030389930b6c424884108181c4c984e620f87a2140c0e271827b2d883e10a060713028b196c433891030384c4c98c7620f4108181810571365b10ce2340b2227369c36d306710a0591132616d9698248210375af1c0e90b5197410815b558de735198cba0840ada0721293108221042052c2fa59b0c65713821029681c4c98c4398f410816e3b240525a29cc641 81 (j - 320)))))) else (let j := i - 403; (5, 4, 4, unpack 0x6444c925965a608e086e5183a1e539f0c61b6e5183a1e741f0c61b53c6a694c76200c62140d78e0745198cba0840c0e264c620f4420840d78e0745199cc65d40d78e14b7598cb62140d78e0745198cba5b40d78e0745198cba2140db302715198cb62140db0408c82a8cf87040c0e27366d310ce2140c0e273d7032cce2140c0e264c6219c7a2140c0ebc706228cb62140c0c5ef6622e4ce2140c0ed91382b2d882140c0e131365b1d886740dd6bc7085a8cb62140bb2bc705a28cc65b40bb05ef65cad0ce6340adaac6f5198cb42140ada072168b10ce2140ad9d903622d11a6740a5a966c3e19cc65740a5a264c519ccc63d40a5ac3898c9f0ce6340a5a071365b10e66740a42bc70519c4c65b40a42d9818a28ce26340a41911365a60e2671744c0a7c65a8cca261744e6d386d9f0c62617262966c3e18cae0817261911365a60e6081766a27ae9b32cc60817206264c5198c7a2617206071365b10ce2617205911365a60ce2617206ea23519f0ce1e1720418aa51a0cce261720735a59828cf8670028d0290519f4e267dba04528d519f0e067dbdd6db818a42d4621dba42966b9f1f0c656dba4191139f32d3071 72 (j - 0)))) else (if i < 2008 then (let j := i - 451; (5, 5, 4, (if j < 768 then (if j < 384 then (if j < 192 then (if j < 64 then unpack 0xdba42ebbaa042d467c38edd2175b6c2e0aa33e1c76e90bab627d0b511f0e3b7485d6973e85bacf871dba42ebbca142d467c38edd2175c1cfa2aa33e1c76e90bac4e7d0b65a8ce3b7485d6273e85b2cf871dba42eb5e9f42df6a338edd2175ddd0616a33e1c76e90baa267d0b519f0ddb7485d4453e85a8cf81ddba42ea3f9f42cf87119edc12ddde509507c318876e096ed7a7cfb5418c43b704b777540541f0c621db825bb759f42d507c10edc12a88dcf99c7c318876e095444e7ccb4098c43b704aa37b4251a04c621db825511b9f339026310edc12a8ae4f9f2a3318876e09546ea80a34098c43b704aa2eb3e85a8d0221dbe8737aa99a8cf86310edf439bd2cc1467c318876fa1de67a56a33e18c43b7d0c4f3729659f0c621dbe86bd9b94bed466310edf435eabcf9e8a3318876fa1dd67654a33e18c43b7d09d91f3e519f0e263dbe86eb9b94c2d467c10edf43b8bacfe5b0b519f36fa15b6f2852d51a34c7b7d0adb7d4396a8d1a63dbe856dbaa04b5468d31edf42b6bacfa5b0b51a376fa14866e52a33e1c4c7b7d0e6f553396a8cf863dbe8737a5984b5467c31edf43bccf4b656a33e18f6fa1de6c28538519f0c7b7d0c4f794296b2d4663dbe86279b96ca5967c31edf43139b4fa5ada3e18f6fa1af66e5b297da8cc7b7d0d7aaf3e96bd14663dbe86bdb09f4e1f6a331edf435ea5cfa5afb7598f6fa1d3e8e7d2f519f0c7b7d0e9f794298a8cf863dbe874f139f4c5967c31edf43a7af4fa62fb5198f6fa1d3eea8131519f0c7b7d0b22273e96b2d3063dbe86eb659f3fd467c31edf4375d3cfa630b519f36fa1bae6e5b2985a8cf9b7d0dd6cb3e85bfd467cdbe86ebbca14b616a33e6df4375514fa5b0b519ef6fa1bac4e7d2d85b2cf9b7d0dd6bd3e96c2df6a3 81 (j - 0) else (if j < 128 then unpack 0xdbadaebbea1c2d468d10edd6d7590cfa16d1518876eb6bad5a7d0b7a28c43b75b6e2ad3f7a28cc621dbadb71759fc2d468d10edd6cecdf50d68a34698f6eb67655a7cf45a28cc7b75b3b375405a28d1a63dbad9d9039f311688d31edd6cecbacfa16b451a376e90a59ae7c7c3195843b74844caf3e3e18c8a21dba42c9627f28cf86310edd210389cf996c4388876e906444e7ccb4c1c443b7486e2973f759f0e263dba4371139fb2d467131edd21b81fcfcf871318cf6e90dc5927eff519f0c7b7486e2eb3f85a8cf871dba4297479f3a0f87131edd214b35cf8f8713195b6e90de52e84eb3e1c4c7b74844f794265a8ce263dba4227369f369467131edd21139b4f9b47c3898f6e908995e7c7c3898c8bb74857a973e7dbace263dba43774ba0bacf87131edd21bb89d0596a33898f6e9044d2e7ceb3e1b8c7b748226273e65a8cdc63dba4113699f409467c31edd203fde508f871318cf6e901fd7a7cfb3898c67b7480ff77413e1c4c633dba407e899f1f0dc6319edd203f624f9287c3898f6e90b2589fca33e1c4c7b748593153e8d1f0e263dba42c9bba0bfd467c31edd21641fcf9fe7c318cf6e90b258a7cfe519f0c7b748592c4ff7f28cf863dba42c8d89f3fd447c31edd2164c54fa34ff3e18f6e90b252e7cff759f0c7b74859379427fa8cf863dba42c9139f3fd96a331edd216489cf9fecb3e18f6e90b257a7cff7da8cc7b7485934d3e98bfd467cdba43754ba03acf87131edd21ba89d0196a33898f6e90dd0fe807c3898c67b7486eac9407fa8cf863dba4207139f32d887131edd20c889cf996983898f6e906452e7ceb4c1f0e3b7483229f3e7728cf871dba4191139f32d469838edd20c81fcf9307c388cf6e90645927cff51a60f9b7485d6db05519f0e263 81 (j - 64) else unpack 0xdbee2ea219fc2d467c0eedc52b5ac4f9eaa3318876e295add67d0b51a3043b714c4e6d3e6d28cc620db8a607139f32d8863106dc5375b6c15467c318836e29badb61705519f041b714dd6973e85bacf820db8a6eb139f42d96a3106dc53750fcfa16a33e0736e2975dd67d0b59a8cf9b714ad6b13e7aa8cc620db8a56b759f42d468c106dc528da5cf9d67c3818f6e2946c4e7ccb519c0c7b714a347d3e3e1c0c633db8a51b669f401467c31edc528dbacfa16a33e1c36eecdc5d67f0b5a28cf9b77650e833e71a8cf863dbbb37943a1395467c31eddd920de509a2b45198f6eec904ce7cd75a28cc7b77657a873e7db954663dbbb37543a0395467c31eddd9ba90501a2b45198f6eecbadb60ab4519f0c7b7765d7754085ad1467cdbbb2eb6d85c1568a33e6ddd975754fa16b2519f36eecbab567d0b51a7cf9b7765d6873e85b95467cdbbb2ebbca142d68a33e6ddd975904fa16d15a28f6eecbad7a7d0b7dad147b75b55aa8f2519f0c621dbadb794ba13ad1a6310edd6dbc90d09a2a3318876eb6de55a84f45198c43b75b0c379425198c5021dbad860f79f2e8f86310edd6d75de50a16a3468876eb6766f284b451a34c7b75b52e8f3e74234c621dbadb7d4ba1bad1a6310edd6d21df50da2a3318876eb690cce7cd75198c43b75b55aa8f251a34c621dbadaadbea1bd1466310edd6d56aa3d1e4a3318876eb6ab3627cf45118c43b75b55ac13e7ea8cc621dbadaad4b9f3d1d66310edd6dbaa5d01d68d318876eb6dd48680d15198c43b75b6eaad407a28cc621dbada07219f345886310edd6c30df50d4663140876eb6183de7cba4698c43b75b5d6db0551a34c621dbadaebbaa042d468d10edd6d75b6c2e0aa3468876eb6bab627d0b5123443b75b5d6973e85bad1a21 81 (j - 128))) else (if j < 256 then unpack 0xdbdd5b16d82a88f86310edeeb8ec5c6d467c318876f75a5db60aeb3e18c43b7baef2e508519f0c621dbdd7077f89a8cf86310edeeb83de50a2aa3318876f7589db60acb5198c43b7bac4edb05659f0c621dbdd6bd6d82bed466310edeebbab7415467c318876f75dd5ba1705519f043b7baeea974085bacf821dbdd77513a042d96a310edeea7945cfa16a33e1bf6f7581db60ac4519f043b7bac0e273e85b2d8821dbdd591139f42d969810edeeb7bbcc35467c318876f7510db60aa33e18c3bb7ba887754085a8cf81ddbdd4428e9f42d467c38edeea21de509467c318776f7510c4e7ccb3e18c3bb7ba886bd3e7da8cc61ddbdd443baa028cf8630eedeeb6dc0cfa290b518876f75b6e06290b82a8c43b7badb7031485a8cf821dbdd6db7a8742d467c10edeeb6d1042e0aa33e0736f756c5b61705511f043b7bae3b171b85a8cf821dbdd71d6d8ec15467c10edeeb4bb6c2e0aeb3e0876f75a5d1e7d0b741f043b7baef2e50b8428cf821dbdd7794ba142dd67c10edeeb83bfc4e16a33e0876f75c1ef2851585a8c43b7bac4f794285b2d4621dbdd6276d85c1596a310edeeb139b4fa16da518876f7589db61705659f043b7bac4e6d3e85b68f821dbdd6bd6d85c15f6a310edeeb5ea5cfa16fb758876f75bdde61b0b519f043b7ba886f73e87a8cf81ddbdd442b29f42d468910edeea21b6c2e0aa33e0776f7510b627d0b511f03bb7ba886973e85bacf81ddbdd443bca142d467c0eedeea2189cfa16cb518776f7510c4e7d0b659f03bb7ba886bd3e85bed461ddbdd442e79f42d5ea33e6deea21594fa16a3448776fb889cda7eda5198c43b7dc40e273f65b10c621dbee2eb6f8328cf86310edf7175b7c2e0ca33e0876fb8bad2e7f0b759f043b7dc5d6273f85b2d4621 81 (j - 192) else (if j < 320 then unpack 0xdbb7121649f3fd4e7c31eddb890bacfa16a73e1c76edc04b867cab3e18c43b76e025513e53a04c621dbb7342b69f4b54e8d31edd0313264f946631e8876e8181c4e7ccb6219c43b7408a6eb0b519f0ce20dba045295519f0e66731edd022946a8cf8703398f6e815b0ce7ca3318a843b740a4112a33e1b8ce63db8b8f297519f0e66310edc5c7945a8cf86f3189b6e2e0637e7caa3e18c43b717031553e51a0cc621db8b812dd9f2a0f863136dc5c09544f946813189b6e2e89c4996ca5198c4db71744e6d3e6d28cc626db8ba07139f32d8863136dc5d75b6c15467c3189b6e2eba88e7ca33e18c3db7175d6db0b82a8cf826db8baeb4b9f42dd67c136dc5d7589cfa16cb5189b6e2eba88e7d0b519f03db7173ceeb3e85add467cdb8b9308a519f0dc63136dc5c98a5cf9d67c3998f6e2e4c44e7ccb519ccc7b71726114a33e1ccdc63db8b930439f1f0e6631b6dc5c98bacfa16a33e1cf6e2e0637e7caa3e18c4db717031553e51a0cc626dbc4f7936a1369466310ede2649de50946631d8876f13249667ca33e18c8fb789cda733e6e28cc621dbc4c92599f32d466323ede26492ccf9967c3191f6f130aa0e7ccb3e1a443b7dd44e6d406d28cc621db9e605139f32d866310edcf28ba5cf9d67c3798f6e7945c4e7ccb519bcc7b73ca2c7b3e3e1bcc633db9e517679f405467c31ede0713de50996c4318876f0389cda7cda6218c43b781c4e7b3e7032cc621dbc0e26499f32d883b10ede07ba89d0196c4318876f033cc4e7ccb6218843b781c26273e65b1d8863dbb2227369f369306310edd9113a7cf9dccb318876ec8899267ccb4c0ec43b7badb7033e8a28cc621dbdd6db818a42d466310edeeb6dc0c520aa3318876f75b6dea1ca33e18c43b7badb44105519f0c61c 81 (j - 256) else unpack 0x1720418df551f0ce26058b9020c5528d067c338985c81062a9468333898162e408336d3d519f0ce261720735a59828cf867130b9039a07ca5467c318305c81cd03252a33e19c162e40e6b5d36519f0ce6317207354b94bacf867318b9039a89ca596a33398c5c81cd44e52cb3e19cc62e40e6abd297da8cce6317207342f94a8cce63138b9039ab64a60aa33e18c5c81cd6966129519f0ce2e40e6b4b30519f0ce6317207350394b11467c338b9039a644a546983e19c5c81cd5d6530b519f0ce0040a42d905519f0e2000028d21647fa8cfa63040014690bac2d467d3882000a348251467d399c4c60051a06d905519f4c6210028d037585a8cfa671080146814828cfa713398f6e798144d96c33188411b73ca2e96eb3e1bcc608db9e5171365a8cde63046dcf28b1e9f0de63198236e7945a49467c399bcc7b73ca0296eb3e19cc621db9e5011365a8cce6310ede067989b2d8862108236f033ca0188a33e19c43b7ba8844f3e519f0c61fdbdd6db818a42d4621046deeb4ba3c2dd07c108236f751089e7d0b519f03fb714a36eb0b519f0e008db8a51a93519f0e67031eddd879402d1467c3398f6eb6a5d1dd08d3188411b75b1e500a34699cc621dba429747741f0e263046dd214b35cf8f8632b0236e9044d2dd67c3718c11b74822626cb519b8c608dba407e893e1b8c633046dd203f224f8f871318df6e90baa2616a33e1b811b7482507f3e3e1ccc633dbb71d9439f3954e7c31eddb8ec904f9a2b45398f6edc765d67d0b5a29cf9b76e2d9d93e5a29d1a63dbb720b016129cf86310eddb97510cf94e7c318776edcba8867d0b539f03bb76e3ca813e71a9cf863dbb71e5759f42d6ea73e6ddb8b6ab4f9e8a7318876edc5b5d67d0b53a3443b76e240833e3e1c4c635 81 (j - 320)))) else (if j < 576 then (if j < 448 then unpack 0x17206073d7028cf867130b9030389b2d887c338985c8181d79f6c45199c4c2e40c0c5ec45199c4e2617206076c82b11467c130b9030386b2188a33e19c5c8181851467c33898222e40b2226cb4c19cc62617205914b75a60f867130b902c897351467c338985c816453ddca33e19c4c2e40b2226cb51a60ce2617205916c82a8d307c130b902c808a8cf867130385c81ba88d467c3398c3c2e40dd71d1d519f0ce2617206eb4b85bacf867130b90375c1c55467c338985c81bac4e16cb5199c4c2e40dd6270b659f0ce2617206eb5e85bed4667130b9037517c2d4667138985c81ba88e16a33e19c3c2e40dd446a33e19c4c1e17205e63c519f0ce32130b902f3a038d467c3398c5c8179d79f6b75199cc62e40bcc5eb75199cc62717205e76c82add467c318b902f31e2dd467c338c85c8179b216ea34c1f0ce2e40bceeb0b5ba8cf867172057836519f0c62c130b902bc18a8cf867148985c815e32146984799c4c2e4083c5ea33189c4c0c172041ee2559f0ce63130b9020f05a8cf8671302c5c8107c4d967c31898182e4083ebcfb5198c4c0c172041f7585a8cf826060b9020f712acf863130305c8107ed678a33e18c4c2e40a601ea33e1ccc60c17205314b759f0e667318b9029889b2d46733398c5c814c44d967c3999cc62e40a62bcfb519ccce631720530433e1ccce631b0b902981ba8ce667318b45c814c0bd46733398c4e2e40a62d905519f0e6631720531036228cf873338b90298bac2d467c3999c5c810637d547c3398c4c2e4083154a34199cc62617204194b759f0ce26058b9020c89b2d46671302c5c810644d967c33898162e40832bcfb5199c4c0b17204182f5199c4e26058b9020cb6415467c1302c5c81063cd6ea33e19c162e40831beaa519f0ce26 81 (j - 384) else (if j < 512 then unpack 0x1766aeba59842d467c040bb3575b1c2dfca33e0205d9abaeba6d0b519f0102ecd5d6972985bacf8081766aeb1394c2d96a3040bb357589ca616cb3e0205d9abad7a530b7da8c102ecd5d40f2985a8cf8071766b45aa99cb9467c318bb35a289cba52cb3e18c5d9ad157a5d297da8cc62ecd68b4b309728cf8631766b4575974a616a33e0b9b99ad74d94e7c318205cdcba88d4e7c31878102e6e5d68d0b741f04c0817372ea2385a9cf81e040b9b8f4bac2d6ea73e0205cdc4c519d07c3998c102e6e2608a7c3998c6e081737131617f29cf863040b9b898bac2d4e7c398205cdc062a94e8331898102e6e66a8d29741f0c6081737335a59829cf863040b9b99abaca616a73e0205cdccd68a5d29539f0c62e40c4c98a3318f44c0817206d9818a28cc626040b9030389b2d8867130205c81ba88d467c33878102e40a6696eb3e1ccc60817205331365a8ce663040b90299219f0e6631b0205c814cdd616a33e1cc102e4083dc4ab3e18c4c081720418aa51a0cce26040b9039ad2cc1467c338205c816e519d07c3398c4c2e40b72d905539f0c62617205b97585a9cf867130b902dc07a9cf863130305c816e0314e7c33898162e40b733529539f0ce6317206264c519f0c63d130b903139b3694667318985c818993196a3318f44c2e40c4c98a33398c7a2617206272c6a32d4667130b903139b368f867318985c8189931967c318f44c2e40c4e58d4659f0ce2617206bd4b7dbacce63130b9035e3828cce632d8985c8117d2dd6673189c4c2e408bdecb95199cc62617206d9818a28cce63130b9036c17c154663138985c81b652e0aeb3e18c4c2e40db3031482a8cc62617206d91382b2d4663130b9036c89c15967c318985c81b657a0afb5198c4c2e40c0e26cb6219cc626 81 (j - 448) else unpack 0x17262c37e893f94663040b9316189bf996a3318205c98b0c4dfccb3e18c102e4c586bcfe7da8cc60817262c3a4983f9467c040b93161b4409fca33e18c5c9881c4d96c43998c102e4c32226cb4c1ccc60817261914b75a60f873040b930c8a7bb9467c398205c986444d96a34c1cc102e4c32086983e1cc6c081726191617f28d307c040b93175a5c2dd67c398205c98bae0e2aa33e1cc102e4c5d6270b65a8ce60817262eb1385b2cf873040b93175af42df6a3398205c98ba89216a33e078102e4c5d448a33e1cc3c0817262ea43859f0e636040b931751bc2d4673168205c98ba81e16a33e1cc0e2e0637e26cb5518c4c0817031bf45739f0c626040b818df8eb415463130205c0c6fd79f6aa31898102e0637eeb0b551f04c0817031551e681f0c626040b818aa89b2d0663130205c0c5537d548331898102e062aa96eb4198c4c0817031551e6828cc626040b818aa8f3410663130205c0c55569eea331898102e062aaeb0b51a0c4c081703154f35ba8d0663040b8180e6faa8f863130305c0c072a9468331898182ecd44f5d366598c4c081766a27aa99b2cc626040bb34f3d74d96e7c318205d9a4c69660a33e1cc102ecd031bf29551f0c6081766818aa94a8d0663040bb3513d74d9967c318205d9a89cda52da5198c102ecd44f5d3694b2cc6081766a260594b2d4663028bb35139b4a5b47c318205d9a89eaa67296598c102ecd57b5d367da8cc6081766abd4b94bedd663040bb35a512a8cf8630f0205d9ad2d2e60eb3e18c102ecd696273065a8cc6081766b4b139832cf863040bb35a5af4c1f6a3318205d9ad2ea26530519f0c62ecd1d74b30519f0bc0817668ea7894a8cf863308bb3503d9ce9467c318205d9a81c4e52cb6218c102ecd322272965a60c608 81 (j - 512))) else (if j < 640 then unpack 0x175d4474b759f0c61e040baea2389b2d46630f0205d7511c4d967c31878102eba88ebcfb5198c3c08175d446e85828cf863040baea0711a8cf8630f01c5d75039fe16a33e19c4c2ebac4e6d0b6d28c4c08175d6260585b2d4626028baeb139b42db47c130205d75af52e16fb75898102eba88ef910519f03c08175d4474b85bacf81e040baea2389c2d96a30f0205d7511c4e16cb3e078102eba88ebd0b7da8c3c08175d446e885ac1467c040baeb771442d467c0f8205d75bb88e18a33e078102eba81e970b759f04c07175d40f1385b2d4626038baea0711c2d467c0f01c5cf31e30d469331898102e79c0dc0aa3e18c4c08173ce81ad9b38cf863040b9e72828add467c200205cf3af501f6e35198c102e798f186b751a4cc608173ceead651a80f863040b9e7756b42d46a03e0205cf3bad0216e3519f0102e79dd6bd0b7dadd4608173ceea0785add467c038b9792b28a8cf840130205cbc18be1767c31898102e5e32156a34198c4c0817262966c3e18cae26040b931132c28cc646130205c9889960f86323098102e4c578e4a3319704c08172606e43318d85a26040b93161b4409467c318985c9881c4d96c439898102e4c32226cb4c1cc4c0817262966c3e1ccc657040b931139b3694673318205c9889961467331918102e4c44c0acb519ccc6051726227366d1f0e663040b931132c1f0e663230205c98af52df6eb3998c102e4c578e4a33998cb80817260875e7d9ccc636040b9304362a54f873318205c981bd2dd673318b4102e4c0dc8673318d85a08172606efb5f28ce663040b93161c4c64f873318205c98b0dfa24a33998c102e4c58486fe3e18c6c0817262c2377f28cc62d040b93161b4409467c3998c5c98b0e2632fe3e18c102e4c58696fe759f0c608 81 (j - 576) else (if j < 704 then unpack 0x173716d1365a9d1a63130b9b80c5529d0663108205ca70637d54803e18c422e53e6b553351a00c6211729dd91365ad10063130b9020c5528d0667108205c816e0314e7c33884162e40c4c98a3318f44c2117206bc705198cb626108b9022f4ca8ce663138845c8181c4d96c433898422e40b2226cb4c19c4c2117206ea23519f0ce210f0b9020c5528d0667130845c81cd69660a33e19c422e40ad990a34c234ce261720414de549f0ce63130b802d989b2d4863130845c016cd29d47c31898422e00b662acc5218c4c2117005b37585a90f826108b802d9cd4a5487c318845c016cad9488d31898422e00b6520a43e1c4c62617005494b759f8c626108b802a48b3314663130845c01525d616a33f098422e00a933529519f8c621170054890519f8e263130ba27369c36d467c318985d1324979467c31928102e899249aa33e18c7c261744c2e85519f0d626040ba27369c36d96a3318985d139b4e1b6da5198c4c2e89924bccb5198c94081744c924d65a8cc63e130ba272728b2d4640130205d130ba1596a335898102e898166cda5198c4c051744c0a495198c7626028ba260593b4d4663130145d13029f196a33298c4c2e89cda70db659f0c6261744e6d386db68f863130ba26492f32cf863250205d1324935967c318f84c2e89c9ca2cb3e1004c081744c2e85659f0d626040ba073d0e28cf8630c8205d0389cd9b4c431898102e81c4e7ae06598c4c081740e264965b107626040ba071302b2d8863130145d0386c4d96c86218c102e8185226cb3189822081740c28ae51a14c626040b991139b3693063130205cc889d3ddccb31898102e6444c92cb4c0ec4c081732023136598c4c0e040b99011722b4f863130205d7581c4e16cb62098102ebab22270b65a604c08 81 (j - 640) else unpack 0xa91d923692d146630400548ecbac2d68a33f02002a44852dd67e3898c1001522422ccc519c4c60800a91203f3f1c4c633040054890b23fd467e31820022a5c52dd68e318841001152e24ad25198c4208008a9715579a8cc6210400454b8bac2d468e10820022a762e168a34718c1001152da96eb4698c4408008a96d2168a8cc6220400454b6ab3d1466311020022a5b5d616a3468881001152d9deb551a34c608008a96da09628d1a630400454b65ca8d1e8d31888022a40ad9468d3398c44011544e6cda5198c4408008aa071365b10c622040045575a5c2dd67c11020022abac4e16cb518881001153be84e4519f0c608008a9df22692d546630400454efbac2d6aa33e020022a5c52dd68e318881001152e24ad25198c4408008a9715579a8cc6220400454b8bac2d468e11020022a5c3bd6aa34718c1001152e174a347a38c622008ab40b89628d1c630400455a0d7cdd467c31820022ad052e58eb3e18c100115682272c65a8cc608008ab41759642d467c040045481a5bacf86731888022a40c4d96a33398c440115206d905519f0c622008a903036228cf86711004548177ad5467c3398c022a40ae1468e3398c440115207412c519f0ce631744c2e85519f0d621040ba27369c36cf863130845d1393945967c20084102e8985d0acb3e1ac42081744c2a83659f0d226040ba27180ab34f863130485cc808c4d966310838102e64045c8ad3e18c4208175d6ee238628cf8210f0b931132c1f0c646108205c98af1c946632e084102e4c0dc86631b0b4420817261911365a60e621040b818aa89b2d0663108205c0c5552dd68331884102e062aa3cd05198c420817031551e6820cc621040b818aaad3dd4663108205d9a89eaa66cb31884102e6e0ed7ea34898c4c21 81 (j - 704))))) else (if j < 1152 then (if j < 960 then (if j < 832 then unpack 0x40a405f4b759c4ce6313a05202f1f9c4ce631989d029017bd972a33899cc681482685ea3399c4c62740a42d9818a28ce26731a05216c17c1546713189d0290b652e0aeb3e1c4c681485b3031482a8ce26340a42d9818a28cf87131a05216c89c1596a33898d0290b644e0acb3e1c4c681485b2bd057da8ce26340a42d90b82b1d467c31a05216c1fc14f871318cd0290b65920aff519f0c681485b3734082a8cf87140a41911365a60e26731a0520c8a5bad307c3899d0290644b9a8a33e1c4ce81483229eee519f0e26740a41911365a8d307133a0520c81fa60f871338cd029064591fea34c1f0ce8148322d90551a60f87140a42eb1385b2cf87133a052175af42df6a33899d0290bab3216a34c9f0e281485d45f0b519c4ce2700bb1db2068ad5466304005214b359f0c656040040281b660628a331884020140db2e307519f0c62100a06071365b10ce2100805b3139b36948631082002d9bac4e16cb5208410016cbb286e5521f0c60800b65d92068ad1486304005b2ecbac2d68a43e02002d95b485a2a43188410016cad9d8b452234c60800b65211365a90e26304005b28189b2d48673188402d940bb168a43e19cc6016cc566ad95218c420800b66eb4a85ba8f82104005b3758ac2d98a41082002d977509c8a43e18c10016cbba44d25aa90c60800b65dd7585ad5487c04005b2b6a53a91a631082002d95b491a4a43188410016cadaacf45218c420800b656d7585a911a2104005b2b6772d5488d3182002d95b2e5488f4698c42016ca4294ea3e1c4c60800b65211566290e26304005b290201f0e2631a02002d948591fea43e18c10015245a6ad95198c420800a92071666310c621040054975a5c2dd67e1082002a4bac5a16cc518841001523b286e5519f8c608 81 (j - 768) else (if j < 896 then unpack 0x40a5ac35e7f3ed466731a052d61d4cc9fca33e18d0296b0e9260fe519f0ce814b0be96eb3999cc62740a585e433999cc63613a052c2fb0bf946673189d029617bd972a33999cc6814b5b30314519ccce6340a5ad82f82a8ce66313a052d6ca5c15d67c3998d0296b66062905519ccc6814b5b2270565a8ce66340a5ad91382b2cf87331a052d6caf415f6a33998d0296b64420ac8519f0c6814b5b087053e1ccc63640a5ad83782a8ce66316a052d6cdcd020aa33e1cd029681c4d96c43999cc6814b40e7ae0519f0e66740a5a071365b10f87333a052d03af3ed88a33999d0296818dd88a33999c5a814b40ec2fe6228cf86740a5a062f6228ce66713a052d03b641588a33e1cd02966444d96983999cc6814b5d71d1d519f0e66740a5aeb4b85bacf87333a052d7589c2d96a33999d0296bac4e16cb3e1ccce814b5d6bd0b7da8ce66740a5aea24519f0e6670f2052d758842d90a33e19d0296ba90e167c3999c6c814b5d46f0b519ccce2d40a5aeb6185bf9467c33a052d7517c2d46733389d0296badb21705519f0e68105578e0a33196c420a408285e3a5199cc6300520414deaf3ed526731885020a6f0bd52673189c42810537ad905549f0c62140829bd7585aa4f86710a0414a98e33cf86731885020a54c4d96823398c4281052a638cf4119cc62140829535b7c28cce6310a0414a91928cce6315085020a54db20aa34118c4281052a6eb0b51a08ce2140a42966b3e19cc65610a0521132b9f0ce63228850290af1c146713196c428148593151a3e19cc62140a42d97a8728cf87131a05210389b2d88713388502906444d96983899c42814844e6cda3e1c4ce6340a4226573e1c4ce6322a05211396351967c3899d0290af52df6eb3899cc68148578e0a33899cc65b 81 (j - 832) else unpack 0x40ada072168b111a6710a056d03ab3d188a33388502b6818cd88a3338a842815b40ed9056228d1a2140ad860ce51a68ce2810a056c307bae91a673188502b6bae3a3aa34699c42815b5d6970b75a34ce2140adaeb2185b45466710a056d75ab42de8a33388502b6ba82216a3468840e815b5d4670b5199c542140ad9d9567a2d1466731a056cec83315688d3398d02b6760cd68a33398c54815b3b2d9055a28d1a6340ad9d903622d11a6731a056cecbac2d68a34699d0296a59b0f8673195c42814b44cb0a33398c8c2140a5a264c519ccc63d10a052d132c1f0ce63230850296af1c946673197042814b578e0a33998cb62140a586e433398c6c2d10a052d61c4c64f867318850296b0dfa24a33398c42814b0be96eb3998c4e2140a585e433998c6c2710a052c2fb0bf9466313885029617bd972a33998c42814b5b30314519ccc62140a5a071365b10e66710a052d0317b114673138850296ba8be16a33989c42814b2d866a33998c542140a5a966c3e1ccce632ba052d132628cf873318f5029689cd9b4a33999cc6814b44cb0a33999cc64640a5a264c65a8ce6631ea052d132628ce667318f5029689cd9b47c3999cc6814b44cb07c3999cc64640a5a264c659f0e6631ea052d5ea5bedd6733398d0296af1c946733398cb8814b578e0a33999cc65b40a58875e7d9ccce631b2052c4362a54f8733398d02961bd2dd6733398c5a814b0dc86733398c6c2d40a586efb5f28ce66731a052d61c4c64f8733398d0296b0dfa24a33999cc6814b58486fe3e19cc63640a5ac2377f28cce6316a052d61d24c1467c3999d0296b0e2632fe3e19cc6814b5871319519f0ce6340a5ac34b7f3acf86731a052d61bf449fca33398d0296b0c4dfccb5199cc6814b58626fe659f0ce63 81 (j - 896))) else (if j < 1024 then unpack 0x40dd4431385b2d46670ea06ea2189c2d967c33875037510d7a16fb5199c3a81ba88410a33e19c3a0740dd4422f85a8cce270ea06ea2173c2d5ea33e19d037510aca16a34499c3a8176578e0b45198cb62140bb05efe6028cce6310a05d82f7b2e568673188502ec178e968a33398c6081765b2f50e5a28cf86340bb2073d702d0f86710a05d903af3ed88b43388502ec818bd88b43389c42817640ed905622d0f82140bb241336bad1466731a05d920292d146673190502ecaf50df6e55199cc68176578e0b45199cc65b40bb05f4372a8cce6313a05d82f7f30168a33398d02ecb660628b45199cc681765b05f055a28cc62740bb2d8d482a8d3c7c31a05d96ca1c15caa33e18d02ecb660629055a28cc681765b2410568ad1466340bb2d95e82bed68a331a05d96cdcd020ab4519f102ecbab5616a34f9f0ce81765d6870b72a8cf86740bb2eb2085b4568a333a05d975af42df6b45199d02ecba82216b4519f00e81765d45f0b5a28cce2740adaac6f519f0c65a10a056c337caf0f8673188502b681c85a2c43e19c42815b40e26cb62234ce2140ad9d903622d11a7c33a056d2199b5d46673188502b69094946673190442815b558dea34698cb42140adaad607ea8cce6310a056d56a5bd1d6673188502b6ab1bde8a33196842815b558dea33398cb42140ada0c9d519d8ce6310a056c337caf11a673188502b619d2dd667318a842815b0cdf2bc5199cc62140ad866f95e19cc62a10a056c33ccca146673188502b6b661e2ea33398c42815b5b067055198c542140adad94b82bad1a6310a056d6cc3c5e0aa33188502b6b64860ad15198c42815b5b2ad057a28cc62140adad9b9a0415468d10a056d6cbd439468d3188502b681c85a2c43398c42815b40e7ae051a34ce21 81 (j - 960) else (if j < 1088 then unpack 0x40c0e27366d32d886710a06071397b5196c433885030389bd596c45c19c428181c4e7ae065b10ce2140c0e27316ab2d886710a0607132632d88671e885030389c7da2cb6219c428181d7a7afb7028cce2140c0ebc706228cce5b10a0606cc89b2d889933885030317cf5c0a33389c4281818bc74c45199c602140c0ed98c8e310f86710a06076cc0c5188a3338850303b644e0acb6219c428181db05f056228c4e2140c0ed93d82b81467c10a06076cc64720ac43e0850303b660629056228c428181db2270565b10f82140c0ed95e82bed88a310a06076cbd43988a33e0850303b60820ac4519f0388181c2626cb63b10ce2140c0e133b6f311467c33a0607099eb818ea33e19d030384cb5a8c7519f0ce8181c2626cb63b10f86740c0e135e7db1d88a333a06070917b1d88a33389d030384db20ac76228cf8816444e6cda4c19cc62140b22274f7732cce6310a05911324b2d30671d88502c8b660628a34c18c4281645b2270565a60c62140b22071365b11306710a06eb5e3842d46632d885037581c4e16cb6219c4281bab22270b65a60ce2140dd44313659f0ce630ea06ea21af3ed4667318750375108bd46673189c3a81bac4f1d1d659f0ce2140dd6273685b69466710a06eb132642d46671e885037589cda16da3e19c4281bad7b1d1d7da8cce2140dd6bd4b85bedd66710a06eb5e3842d46672d88503750436e16a63e19c4281ba8205b0b519f0ce2540dd4114b85bacf82103a06ea0889c2d96a31081d03758363a3ac53e19c4281ba8bf1d1d5199c4e2140dd45f4b85bacce2710a06ea2f7b42d72a3338850375178ea16a3338c04281badb3031485a8cce2140dd6d82f85c15462710a06eb6c1042d467c33871037510aca16a34499c4281ba886970b759f0ce1d 81 (j - 1024) else unpack 0x40db302715199cc65b10a06d981a5c51d66731885036c89e4640a33398c4281b644c99055198c7a2140db20d818a315466310a06d82fc0451466731885036c17d2e0aeb3189c4281b60bded055ca8cc62140db05e3a82a8cc63010a06d9b9c0d0228a333885036cbd0be1ca33189c4281b608303145199cc61c40db0402f82a8cc6270e206d820dcd01467c33871036c102320aa33e1c0ce81b608226cb3e19cc61c40db0415e7da8cce630e206d82017a8cce6313871036cc09c60aa33196c4281b6607191c8a28cc62140db3034b8a415d66310a06d98138c5146632d885036cc0efe89145198c4281b644f232082a8cc62140db2273682b69466310a06d9139b415b47c31885036caf52e0afb7598c4281b66e703408a28cc62140db3734ba0415d67c10a06d9b9c0d02290551885036cdcc4e810565a8c4281b65eb03148728cc62140db2f477519f0c66010a06d97aa5c39d67c31885036cbd61a2f0e5198c4281b65ea270e65a8cc62140db2f5138732cf86310a06d97aaf439f6a331885036c102c60aa34418c4281b60811905519f0e02140db0414b82bacf8630e206d820c0c520aa331871036c1044e0acb5198c3881b60822705659f0c61c40db0415e82bed46630e206d820dcd020aa33e071036c106e680a33e18c3881b6081cb055728cf86340db040b182a8d10630e206d82046415467c3818d036c102320aa33e1c0388181c4e6cda6219cc62140c0e273d7032cce6310a06071326310ce631e88503038992596c4338ec428181d78e0c45198cb62140c0c5ef6622e4ce6310a06076c89c1596c431885030384c4d96c76219cc68181cf71b1d701f0ce2140c0e7a1b7028cf8670c20607139b369887c33885030389cf5c0cb3e19c428181c4c98c43e19c7a21 81 (j - 1088)))) else (if j < 1344 then (if j < 1216 then unpack 0x40bb05ef65cad0ce63042056d212928cc6411082102b6ab1bd46632d08410815b0ce96eb318a8420840ad866f95e28cc621042056d0390b4588671082102b6ba8ce16a31508410815b3b066b45198c540840ad9d903622d11a67042056c036d2951a67318850296a59b0f8673195c10814b44c98a33998c7a0840a5abc70519ccc65b042052c2fa5bace6631382102961790ce6631b09c10814b0bec2fe5198c4e0840a585ef65ca8ce663042052d6cc0c51467331821029681c4d96c43999c10814b32226cb4c1ccce0840a5aea2f85a8ce62704205215e3828ce25b1082102dcaf1c14ea33196c42816e5d71d1d539f0ce2140b71d94372a9cf86731a05b8eca33a1687c3398d02dc76481a2b45399cc6816e3b2bcfb5a29cce6340b71d82f5a29cce6313a05b8ecb641568a73e18d02dc764298eb4539f0ce816e3b190b453a60f86740b71d97585ad14e7c33a05b8b6762d14e8d3398d02dcb660628a73188410816e2d866a7318a8420840a9ed9818a28d006310a054f0389b2d88803388502a7482d9468d401c4ce8189930b6a33e19cc64940c4e6c615199cc64c10a0627369cb7146673188503132616d96a33398c9281899332b245199cc62140c4c985b5199cc6491ea06264c2da8cce6324885031324cb1a8a3338ec428189924b2cb5199cc64740c4c985b659f0ce6324a0626492cb2cf8673191d03130aa1d967c3618c42818985506cb3e1a4ce2140d78e14b7599cc65b10a06bc707fb05466731885035e381d1466731974b681af1c0e8a33398cba2140d78e0ff60a8cc65b10a06bc703a28cc65d2d8850306af349469c3398c428183578e0c55198cb621408bded3f7128cce6310a045ef67eb0172a33398d022f1d52dd667318c04281178eb31275199cc621 81 (j - 1152) else (if j < 1280 then unpack 0x53adaad4b7a3ad006310a9d6d1a9a3611a80318854eb68d2b59a844018c42a75b46aacf466a00c62153ada341666a35006309a9d6d5da5be9d68d318854eb6aed59f4f45198c42a75b5d6970b75a35002153adaeb5685bd1468010a9d6d755042d468d3c8854eb6bac6a16cd46a0042a75b5d6bb0b7d28d1a2153adaea2185a8d1a800ea9d6cecab3d168a34018d4eb676575f4b451a34c6a75b3b206c45a235006353ad9d97585ad1468d40206264c2da8cf8632482103139b185466326084108189930b6cb5198c920840c4c987d519947a2104206264ccac9146631082103132616d4663248f4108189930b6a331924420840c4c984e5198c7c3d10a06271827b2d46631f0850313028b196a33398c488189cda70db3e19cc62140c4c985b659f0c64904206272c26350f83d1082103138c13d967c318f84281af1c0e8a33398cba0840d78e14b7598cb62104206bc703a28cc65d2d821035e381d146632e8841081b608118a33e1c0ce0840db303848b451466310a06d82046415467c38021036c1009a0aa33e18c3e81b65db03148628cc62140c0e264c6218c7a2104206071326310f83d10821030389cd9b4c433884108181c4e7ae06599c420840c0e264c65b107a2104206071326310ce3d10821030389c619acb6219c428181c4c0acb6219c420540c0ebc706228cb62104206062f7b3117267108210303b644e0acb62084108181c2626cb63b10ce0840c0c091365b10ce2102206060415b11467c3388d02c889cd9b4983388410816444e9eee6599c420840b22264c65a607a2104205916c89c1596981082103751089d467c3398c3e81bac4c990b518f4420840dd6bc7085a8cb62104206ea2113c2d467c3387d02ec9014968a331904108176578e0b45198cb608 81 (j - 1216) else unpack 0x53b2235346c260c6210429d911a603352263108214ec88d53ddccd3188410a76446894cd4c0f0420853dd5911a85b3530210429eea218d334f8630e8214f75bbb2218a34c20042a7bac6a690b6c1f0420853dd4431a85b34f81d0429db83b23a8d007c318e54edc6440d88a74c20042a76e5183aa7401f0c61a53b728c1d74200f8630d29db83b5fa9d2280318854edc1d91d4e803e18c72a76e3228ce84c200c62153b71914f7729d006310a9db8c882b154e98400854edcbab2216a74c20042a76e5d442a7401f0c61d53b72eb4685ba1007c10a9db97510c2d4e803e0754edc79501c6a7401f0c6a76e3ca8ce85ba00f86353b71e4c85ba9d308031a9db8f2bac2d6ea7401f14edc09ab14e844018c42a76e04d04a7401f0d02153b716d4674235006310a9db8b6ab3d14e80318854edc5b5d616a746a0042a78d128b4a3401f0c64853c6a694c76335006310a9e3534a63b1b080318854f1a254c1aa803e0f042a78d128b4cd401f0c64853c6a4c5166a00f84010a9e341642335007c350854f038d12988803e0f042a7baa81950b51a64f82153dd442a0519f0f2630ea9eea214742d46803e1c54f7510c699a803e18c3aa7ba886bafa519f0c61d53dd5414b85bacf87910a9eeaa050c2d467c3d0854f758d4d216d8401f042a7bad76970b7d3acf82153dd4437b87a8d007c0ea9eea2159c2d468a3e0854f7510aca16a344a0042a7ba886970b75a00f81d53dd442a085a8cf8790ea9eea218d42d9a803e0754f7510d7616fa519f03aa7ba885cf0b57a8d007c53dd442b385a8d147c0ea9eea215942d4689400754eec9494568a3401f080a77657686fa72a8cf86353bb2eaa085ad1467c3ca9dd975aec2df4b4519f14ebb9594546803e10042a75d8c5f0bb401f0c621 81 (j - 1280))) else (if j < 1472 then (if j < 1408 then unpack 0x6e416793e70a9cf86310b720b1925314f83c10821b905af3494e9c3188410dc1dafea4f15398c42086e0ed7f0562a44c6210437076478cb34f8631c821b83b23d79f6a7318e410dc1d91d8ca74b18c72086e0ec8f979329cf86304372ea3b5fc2d4e9110821b9751d91e16a73e0e410dcba8851d0b539f0e2086e5d44346741f0c61d04372ea21af3ed4e630e821b97510ba562a73e18c10dcba8844ea73e18c3e086e5d5a6d785a9d427c04372eb460ec2d4e7c0d021b975a353616ec3e08410dcbad183b0b741f034086e5d6bd4685bedd02104372ea21bdc3d4e7c0e821b97510aca16a74488410dcba8868d0b741f03a086e5d4435e85bed4e1d04372ea2174c2d62a73e021b97510aca16a74487410dcba8844f0b539f03e086e3c878c353a4cc62104371e540d8ce5c67c31821b8f2a0511cce3539f0c6dc794a0a2b7539f080086e3cabd407db8d4e6304371e55ea33edd0b731821b8f21e30d6ea74998c10dc795d5aca7501f0c6086e3caead685a9d407c04371e575a042dc6a73e021b8f2bad1a16e85b9f010dc795d6bd0b7dadd4e086e04d59597b29cc6210437026acbac2d4e8410821b813414659a7c3408410dc09a0abcfb539a042086e04d056b8229cf821043716d46a6bb11a6310821b8b6951454e7c2008410dc5b0c1f4bd3e18c42086e2d86035539f0c62c10b716d2a28a9d1a4010821b8b64dca9a6743188410dc5b26d3ea7469e042086e2daad467a3a0c621043716cce4f234ee6310821b8b6183e97a8d3188410dc5b0c06aa74698c58216e2daeb5685bd14e210429e35349bb6d9a7c318854f1a9a531d8d83188410a78d4d26edb6c1f0c62153c6895306a9f078210429e344a2d334f863240214f1a931459a7c2008410a78d05908cd3e1a84208 81 (j - 1344) else unpack 0xba81c5a21519f0c6250edd40f139b36946631081eea0781c4d96c4318840f75038b696eb3e18c4a21ba81c5b1365a8cc62510dd627369c42db67c10822eb130a86216cb3e0842b7503dde970c759f04207ba81eef138632d462103dd40edba442dd27c10822ea076dbc216b6531f01175038b6ef0c519f04a21ba81c5b4b85bacf825045d40e2d89c2d96a312822ea0716e72550b519f0117503c4e6d0b6d28c4207ba81e273685b68f82103dd40f5ea5c2df6eb1081eea0710aca16a3448840f7503886270b659f03a07ba81c435e85bed461d03dd40edba442dd27c1081eea076d88616a63e0740f7503b6de10b5b298f807ba81d4d4b85bacfe7c10dd40ea610c2d467f3e076ea0716d2e16eb3e0944375038b6270b65a8c4a21ba81c5b1385b2cf82510dd40e2daf42df6a312886ea0716e72550b519f04375038b4430b519f04a1dba81c5b4b85bacf82503dd40e2d89c2d96a31281eea0716e72550b519f00edc89924b2a73e18c8e086e0ed7f1365a44c6210437076bf6128d247c31885b83b5fc5d98913188410dc1dafea4f15198c42086e0ec8f13659f0c639043707647af3ed46631c821b83b23b194696318e410dc1d91f2f26519f0c6086e0ec8e48519f0c63a1cb72ead36bc2d46a13e021b97510ba616b1519f010dcba885cf0b57a9cf8086e518cc6e539f0c659043728c6633a9cf86329085b9460ea214e7c3698c10dca3198dce83e18cb2086e518cc67741f0c65210b728c1d57ba10c6310821b9460e879d07c3188436dca3074cc7c3194434086e5183aaf74218c61a043728c1d443a0f86d31821b9460e879d07c3186c34dc8ccd26edb539f0c6216e4668c1d669f0c61a04372324a2d29cf86324021b95ea3075f6a73186810dcaf5183afb7418c3408 81 (j - 1408)) else (if j < 1536 then unpack 0x8985506563e18c8a210444c2a83249f0d23b10822261541cd9b47c3488411130aa0ed503659f04208898550686659f0d86910c4c2a189b368f8631085626150c6d276cb3e18c43138c128b4cb3e18c900889c62584a6a1f078210444e30492cb34f8632382227180aa0d9a7c3488410c8a781b05155198c42066453c0ca57728cfe6310b229e063f3b9467c330859113a7d7df8cb3188410c889924b2cb51a608e086444e6d3a6eb2d30210432227369d375b4981082191139b4e1b6983188410c889af982cb4c248c6216444e9f3677368c62104322274f033b996631081991132496596983191c10c8899249acb4c18c7c216444c93366d2607621043222649a7bb9963b10821911324e5a4acb4c08410c889924b2cb4c11c76086444c925965a608e2104322264926b2d303e1d88591132493596981f08410c889c7ca0cb4c0fc42086444c2a494c0ec421204322261541b2d30691082191130a8619698318842ac889c6094cb4c0f042086444e304966a6076210432020cd89b2d34630682190100944d9698318841ec864c4e6cda4ca60c62164326274e76b2d306310b219313a7bb996993188590c98992596994c0ec42c864b3626cb4d264c621bac4c925985b2cf847045d6264926c2d967c1f086eac889c4596c94c08411756444e6d0b6d2604208bab21931385b2d329810dd6ef0389c3196c410822eb776444e18cb4c084117503c0e270b65b104207ba81d911385b2d302103dd40e215928d12631081eea0710c4d967c318740f7503886bcfb5198c3a07ba81db621531f0c61d03dd40ea66442d46983f886ea0753085467f3e18c3b75039fe970b759f0ce21ba81cff1385b2d466710dd40e7f89c2d967c33886ea073fd7a16fb5199c4375039fc5f0b5199c4e21 81 (j - 1472) else unpack 0x113249372923519f0c621899249a5d519f0c64a1f44e6c6063b2d2e6310822273630191967c3193c11139b180c4cb3e18c9a2189cd8c0c76d25cc6210444e6c6032368f86327822273630189b47c3193443139b06672dc3e18c2c0889cd832b06d21cc6210444e6c190d368f8631085e26492caf596903191c1113249666cda3e18c8e0889924b3939132cf8630444c92592e32cf8632511e264926af59690318f8431324934b2cb3e18c8e3e899249b366d1f0c63e10c4c924dca48d967c31886264926975967c319287d138f940a8cb3e18c8621 81 (j - 1536)))))))) else (let j := i - 2008; (6, 4, 3, unpack 0x81af1c146632d885036cc0c51466310a06071365b10ce21 63 (j - 0)))))) else (if i < 3719 then (if i < 3515 then (if i < 2347 then (let j := i - 2011; (6, 5, 3, (if j < 192 then (if j < 64 then unpack 0xdbdd7754085a8cf821dbdd4433e519f0c61ddbdd6db0b82a8cf821dbdd5b13e85a88f821dbdd6973e85bacf821dbdd7794285a8cf821dbdd6273e85b2d4621dbdd6273e85b2cf821dbdd6bd3e85bed4621dbdd4433e85a8cf81ddbee2973f759f0c621dbee2273f65a8cc621dbee2eb3f85a8cf821db8a56b3e51a30c621db8a6973e759f0c620db8a6273e65a8cc620db8a6eb3e85a8cf820db8a5d73e59a8cf863db8a56b3e51a30c620db8a51b3e519f0e063dbbb3713f5a28cf863dbbb1d53e5928cf863dbbb2873e72a8cf863dbbb379425a28cf863dbbb2413e68ad14663dbbb2bd3e7dad14663dbbb375405a28cf863dbbb2eb3e85ad1467cdbadb794251a34c621dbad9b13e51234c621dbada973e75a34c621dbadb7d4351a34c621dbada433e68a8cc621dbadaad3e7a28cc621dbadb754051a34c621dbadaeb3e85a8d1a21dbadb713f51a34c621dbad9d93e5a28d1a63dba43713f519f0e263dba41b13e511f0e263dba42973e759f0e263dba437942519f0e263dba42273e65a8ce263dba42273e659f0e263dba42bd3e7da8ce263dba437741519f0e263dba41133e519f0dc63dba407f3e3e1c4c633dba42c93e7fa8cf863dba437540519f0e263dba41913e51a60f871dba42eb3e85a8cf871db825bb3e541f0c621db825513e51a04c621dbe873729519f0c621dbe87713f96a8cf863dbe856d3e96a8d1a63dbe87372d94a8cf863dbe87794296a8cf863dbe85453e96a8cf663dbe86273e96b2cf863dbe86bd3e96bed4663dbe874f3e98a8cf863dbe86eb3e96c2d467c 72 (j - 0) else (if j < 128 then unpack 0x1703154a34198c4c081766b5d36519f0c6081766a9729759f0c6081766a272965a8cc6081766a2729659f0c6081766abd297da8cc6081766b4b30519f0c6081766aeb2985a8cf8081766b452e94a8cf863173728ce83e18c4c0817372eb0b539f04c0817371e8b7539f0c6081737130a73e1ccc608173733529539f0c6081720532a33e1ccc60817205b8a73e19cc6261720696eb3e19cc6261720626cb5199cc6261720626cb3e19cc62617206bcfb5199cc626172045ea33398c4e2617206d905519f0c6261720606c4519f0ce261720590a34c1f0ce2617206eb0b519f0ce2617205e6b7519f0ce63172041ea33e18c4c0c1720530a33e1ccce631720418a33e19c4c0b172073529519f0ce630020520a33e1c4ce000028eeb0b519f442080028d20a33e9c4c6080028d02a33e99cc621001eae90a519f04208dbd2e8ee83e18c4208db9e516a33e1bcc608db9e500a33e19cc621db8a6eb0b519f04008db8a51aa33e1c0c608dba4112a33e1b8c608dbb71d93e5a29cf863dbb72eb3e85a9cf821dbb71e53e5ba9cf863dbb716d3e53a34c621dbb71213e539f0e263dba0452a33e19cc620db8ba973e759f0c626db8ba273e65a8cc626db8baeb3e85a8cf826db8b9e73e5ba8cf863db8b9313e519f0e663dbd2e8f3e741f0c621dbef29742759f0c621dbc4f794265a8cc621dbc4e6d3e6d28cc621dbc4e6d3e6d1f0c621dbd7a973e7dbacc621dbeea9740759f0c621dbeea274065a8cc621db9e5173e519f0de63dbc0e273e65b10c621dbb22273e65a60c621dbdd6db05519f0c621 72 (j - 64) else unpack 0x40a585ea33999cc62740a5ad905519f0e66340a5a06c4519f0e66740a5aeb0b519f0e66740829bca93e19cc6214082952a34119cc62140a4226cb3e1c4ce6340a42bcfb519c4ce6340a4198a34c9f0e26340a405ea33899cc62740a42d905519f0e26340a4190a34c1f0e26740a42eb0b519f0e26700b6626cb5218c420800b65d8b4521f0c60800b6694ea3e18c420800b662acc5218c420800b66eb0b521f0420800b65dcb5521f0c60800b656ca44698c420800b6520a43e1c4c60800a9296eb3f18c420800a922ccc5198c420800a92eb0b519f8420800a91d8b4519f8c60800a9120a33f1c4c608008a970a34718c4208008a96ca34698c4408008aa96eb3e18c4408008aa26cb5198c4408008aaeb0b519f04408008a9deb5519f0c608008a970a34718c4408008ab412c519f0c608008a902a33e19cc6221703154a34198c420817005b2a43e18c4c211700548a33f18c4c211744e6cda5198c4c081744c0acb5198c4c051744e6cda3e18c4c081757a96fb7598c4c081740e26cb6218c4c081732226cb4c18c4c08175d446a33e18c3c08175d6970b759f04c08175d6270b65a8c4c08175d6270b659f04c08175d6bd0b7da8c4c08175d4470b519f03c08175d40f0b519f04c07173ce80e3519f0c608173cebcfb5ba8cc608173ceeb0b5ba8cf8081726296eb3e1ccc6081726226cb519ccc6081726226cb3e1ccc60817262bcfb519ccc60817260867c3998c6c08172606ea33998c5a0817262c2fe519f0c6081726190a34c1f0e60817262eb0b519f0e60817031beaa3e18c4c08 72 (j - 128))) else (if j < 256 then unpack 0x40a585ea33998c4e0840b71d8b4539f0ce6340c4e6cda5199cc62140c4c98a33398c7a2140c4e6cda3e19cc62140d7a96fb7599cc62140d78e0a33398cb621408be96eb3398c4e21408bdecb95199cc621408bc74a33398c602140db303145199cc62140db05f055198c4e2140db040a33e19cc61c40db29705759f0c62140db3031482a8cc62140db30314519f0c62140db2270565a8cc62140db22705659f0c62140db2bd057da8cc62140db3734082a8cf82140db2f50e519f0c62140db04105519f0c61c40c0e26cb6219cc62140c0e7ae0519f0ce2140c0e26cb621f0ce2140c0ebcfb6228cce2140c0c5ec45199c4e2140c0ed9056228cf82140c0e12c76228cf86740b2226cb4c19cc62140dd442a33e19cc61d40dd71d1d519f0ce2140dd6970b759f0ce2140dd6270b65a8cce2140dd6270b659f0ce2140dd6bd0b7da8cce2140dd4110b519f0420740dd5990b51a64f82140dd45f0b5199c4e2140dd4430b519f0ce1d40bb206c45a1f0ce2140bb286e5519f0ce6340bb240d15a28cce6340bb2bcfb5a28cce6340bb05eb45199cc62740bb2d9055a28cf86340bb2eb0b5a28cf86740ada96eb4699cc62140ada42d15199cc62140adaacf45199cc62140ad866a33398c542140adad90551a34c62140ada06c451a34ce2140adaeb0b51a34ce2140ad9d8b451a34ce6340a585ea33998c4e2140a5a96eb3e1ccce6340a5a26cb519ccce6340a5a26cb3e1ccce6340a5abcfb519ccce6340a5a20c8519f0ce6340a58867c3999cc63640a586ea33999cc62d40a5ac2fe519f0ce63 72 (j - 192) else (if j < 320 then unpack 0xbac4e6d0b6d1f04208bad7a970b7dbac4208ba81eef0c519f04207ba81db70b531f04208ba81c5b0b519f04a08ba81e970b759f04207ba81e270b65a8c4207ba81e270b659f04207ba81ebd0b7da8c4207ba81c430b519f03a07ba81db70b531f04207ba81d4d0b519fcf821ba81c5b0b519f04a21ba81c5b0b519f04a076e0ed7ea34898c42086e0ec8ea33e18c72086e5183aa73e18c34086e51a9aec3e18c42086e5183ae83e18c34086e57a8cfb7418c42086e0ed7ea74898c42086e0ec8ea73e18c72086e5d442a73e18c3a086e5d68d0b741f042086e5d6bd0b7da9c42086e5d4430b539f03a086e3ca80e3539f0c6086e3ca8ce85b9f0c6086e3cabcfb5ba9cc6086e3caeb0b5ba9cf8086e04d58a74218c42086e04d04a73e1a042086e2daacf45398c42086e2daeb0b53a34420853c6a68d83e18c420853b2234cd4c18c420853dd6350b669f0420853b728ce8401f0c62153b7190a74c200c62153b72eb0b53a00f82153b71e4b753a00f86353b716ca746a00c62153c6a68d8401f0c62153d7696fa759f0c62153dd442a3401f0c61d53dd6970b75a00f82153dd5410b519f0f22153dd6350b66a00f82153dd6bb0b7d28cf82153dd4430b51a00f81d53bb2bafa5a28cf86353bb2eb0b5a28d007c53ada96eb46a00c62153adaacf451a00c62153ada34cd46a00c62153adabafa51a34c62153adaeb0b51a35002153ad9d8b451a35006340c4c98a3318f4420840d78e0a33196c420840db303145198c420840c0e26cb6219c420840b2226cb4c19c420840ad866a3318a84208 72 (j - 256) else unpack 0x899249aa33e18c7c2189cda70db3e18c420889924b2cb3e18c8e08899249acb3e18c7c218985506cb3e1a442088985430cb3e18c42156444e6cda4c18c42086444e9eee6598c42086444c92cb4c0ec42086432626cb4ca60c621bab22270b65a604208ba81c42a33e18c3a07ba81cff0b519f0ce21ba81e96eb3e18c4207ba81e26cb5198c4207ba81c5aa33e18c4a21 72 (j - 320)))))) else (let j := i - 2347; (6, 6, 3, (if j < 576 then (if j < 256 then (if j < 128 then (if j < 64 then unpack 0xdbadaad3e7a28cf86310edd6d139f32d468d318876eb6184f9467c318a043b75b3227ca34c234c621dbadaeb3e85a8d1a7c10edd6cec9f2d1468d3e18f6eb65a4f9468d4598c43b75b4867cd151a34c621dbadaad3e7a28d1a6310edd6c799f28d1a63310876eb681cf988a34698c43b75b33a7ca34d234c621dbad8613e51a34c62810edd6d759f42d468d318876e906c4f9447c3898c43b74852e7ceb3e1c4c621dba437942519f0e26310edd21139f32d4671318876e9089cf9967c3898c43b74857a7cfb519c4c621dba437741519f0e26310edd20899f28cf86e318876e901fcf8f871318cc43b7485927cff519f0c621dba437540519f0e26310edd20799f28cf871310876e9081cf988a33e1c443b7483227ca34c1f0e221dba42eb3e85a8cf87110edd21b89fa8cf871318876e9014cf9467c3898c41b7483b27cb4519f0e263dba416d3e51a34f87131edd20b69f28d1a71318876e9089cf996a33e1c4c7b7482267ca33e1c4dc63dba42173e63a8cf87131edd20cf9f28d347c3898f6e90b24f9fea33e1c4c7b7481e67ca33e1c4c662dba42073e6228cf87131edd20c89f28d307c3898f6e90bacfa16a33e1c4c7b704ef284a33e18c4209db826273e659f0c62104edc135e9f3ed4663108276e09dd501467c3188413b704dd67d0b519f04209db825213e519f0e26304edc12a89f28d027c318876fa1cdcfa52a33e18c43b7d0ef2852d519f0c621dbe86273e96b2cf86310edf435e9f4b5f6a3318876fa1dd5025aa33e18c43b7d09da7ca33e18cbe21dbe86eb3e96c2d467c10edf42b69f4b5468d3e18f6fa1484fa5aa33e1c4c7b7d0e6e7d2d94a8cf863dbe86273e96b2d467c31edf42769f4b5467c3197f6fa1644fa5aa34c1f0c7b7d0dd67d2d85a8cf863 81 (j - 0) else unpack 0xdbc4c933e659f0c63b10ede271f9f345967c318876f130acf9967c3188425b73cd2e7ceb3e18cc421db9e6273e65a8cc66210edcf3029f30d467c318876e79bc4fa18a33e18c43b73ca2e7ca33e1bcc662db9e5173e519f0de6310ede07009f309467c318876f039ecf9c0a33e18c43b781ef284c4519f0c621dbc0e273e65b10f86310ede075e9f3ed88a3318876f03dd50188a33e18c43b7819e67cc4519f0c421dbc0e133e63b11467c31edd914b9f3ad307c318876ec8974f9a8a33e18c43b76453e7cee519f0c621dbb22273e65a8d306310edd91039f31146983e0876f75b6cfa0aa33e18c43b7badb61705519f0c621dbdd5b13e85a88f86310edeeb8e9f475467c318876f75a5cfa16eb3e18c43b7baef2850b519f0c621dbdd7073e8aa8cf86310edeeb139f42d96a3318876f7589cfa16cb3e18c43b7bad7a7d0b7da8cc621dbdd7754085a8cf86310edeea799f42d467c310876f7581cfa16c4519f043b7bab227d0b51a60f821dbdd6f73e87a8cf86310edeea219f42d467c318776f75b6cfa1705519f043b7bae3a7d1d85a8cf821dbdd7073e8ac2d467c10edeeb139f42d96a33e0876f75bdcfa1f0b519f043b7ba8867d0b519f0421ddbee2073f6228cf86310edf71759fc2d467c318876e29bacfa16a33e08441b714a367ca33e1c0c621db8a6073e6228cf863106dc53759f42d467c318836e2946cf9467c3818c41b7766f284b4519f0c621dbbb2273e65ad0f86310eddd95e9f3ed68a3318876eecdd50168a33e18c43b77640e7cc45a1f0c621dbbb2eb3e85ad1467c10eddd9209f34568a33e18f6eec3ccf968a33e18cc5b77642a7cc75a28cf863dbbb1913e5a28d307c31eddd9759f42d68a33e18f6eb6a5cf9d68d3e18c43b75b4867cd1519f0c621 81 (j - 64)) else (if j < 192 then unpack 0xdbadaeb3e85a8d1a21046dd6cec9f2d1468d318236eb65ccf9468f4698c43b748225467c3718c4208dba40f2a33e1c4c421046dd214b9f3acf871318236e9089cf996a33898c11b748225467c389b8c608dba407f3e3e1c4c633046dd21649f3fd467c318236e90bacfa16a33e1c411b7482527ca33e1cce263db825bb3e541f0c621046dc12a89f28d0263108236e0906cf9467c3188419b7d0e6e52a33e18c4208dbb72073e6229cf86310eddb9759f42d4ea33e0876edc764f968a73e18c43b76e2da7ca751a34c621dbb71213e53a8cf87131eddb9059f3154e7c318876edcbacfa16a73e18c43b76e3ca7cb7539f0c621dbb71213e539f0e26310eddb8099f29cf863108276edcd0cfa5aa73e18c43b740d2e7ceb3e19cc621dba06273e65a8cce6310edd03069f315467c318876e8181cf988a33e19c43b740dd67d0b519f0ce21dba05d93e5a28cf86731edd02b69f28d1a67318876e814b4f9467c3999cc7b740a427ca33e1c4ce63dba05213e519f0e26710edc5d4b9f3acf863130876e2e89cf996a33189843b7171e5467c319884c21db8baeb3e85a8cf82610edc5cf39f2dd467c318876e2e4c4f9467c3998c43b7170327ca33e18c420bdb8b9d93e5a28cf863136dc5cb69f28d1a63130876e2e484f9467c3898c4db7170267ca33e18c4c09db8bb433e96a8cf863136dc5d039f311467c3189b6e2ebacfa16a33e18c4db7173ce7cb7519f0c626db8b9313e519f0e663136dc5c0c9f28cf8631302f6e2ecd4fa52a33e18c4db789cda7cda519f0c621dbc4c933e519f0c63b10ede27129f32d94a3318876f139b4f9b4cb5198c43b789cb27cd465a8cc621dbc4c933e65a8cc63b10ede271f9f34596a3318876f139b4f9b4cb3e18c43b789cb27cd4659f0c621 81 (j - 128) else unpack 0x1737018a73e18c4c0b040b9b99a94a9cf863130205c81a5bacf86731898102e40c4d96a33398c4c08172060cc5519f0c626040b9036c82a8cf863130205c8181b11467c33898102e40dd616a33e19c4c0817205e6b7519f0ce63040b90299519f0e663130205c8107a8cf86313030102e40a61467c3999cc6081720418a33e19c4c0b040b9039a94a8cf867318205c816e29d467c3398c4c2e40c4d96a33e19cc626172060cc5519f0ce63130b902cc51a64f867318985c81b6415467c3398c4c2e40c0d88a33e19cc6261720590a34c1f0ce63130b9037585a8cf867318985c8179add467c3398c4c2e40af1468f3e19cc626172041ea33e19cc626060b90298519f0e667318985c810628cf86731898162e40e6a52a33e19cc62600206d905519f0c62100001037585a8cf8671080000814b28cf8733398c000040a41467c3899cc6000028eeb0b519f4c62104000f5748528cf86310820007abac2d467c3208410003d205467c33990c621001eae90a519f0c821046de271265b294663108236f139b4f9b4a33188411b789c627ccd65a8cc621db9e696eb3e18cc421046dcf31365a8cc662108236e798130d467c3188411b73ca2d467c3798c4208dbc0e00c2519f0c621046de07139f32d8863108236f033cb11467c3108411b7badb60aa33e18c4208dbdd4433e519f0c61d046deeb6d85c15467c108236f75a5cfa16eb3e08411b7bac4e7d0b65a8c4208dbdd4433e85a8cf81d046deeb779f43216a33e0876e29bac2d467c3188011b77650e7ce5519f0c608dbbb2413e68ad14663046ddd8795a28cf863310236eecbacfa16b4519f011b7763c67cb75a28cf863dbada973e75a34c621046dd6d219f3454663108236eb6ab4f9e8a33188411b75b1e5468d319884208 81 (j - 192))) else (if j < 384 then (if j < 320 then unpack 0x1726296eb3e1ccc626040b9311365a8ce663130205c9889b2cf87331898102e4c579f6a33998c4c0817260867c3998c6c26040b93037519ccc62d130205c98b0bf9467c31898102e4c40d88a33e1cc4c081726190a34c1f0e626040b9317585a8cf873130205c9879add467c3998c102e4c2f1468f3e1ccc6081726226cb519f0e663040b931106428cf873318205c9868a8d367c3998c102e4c585fca33e1ccc6081726206c4519f0e663040b930c851a60f873318205c98bac2d467c3998c102e0652dd67c3189816081703226cb5198c4c0b040b81913659f0c626058205c0caf3ed46631302c102e065d616a33e098160817031e6b7519f0c60b040b81898519f0e663058205c0c4c28cf8731302c102e0637d54a33e18c4c0817031beaa3e18c4c0b040b818aa51a0cf863130205c0c5528d06631302c102e066da7aa33e18c4c08170301ca33e18c4c0c058bb35ae9b28cf863130205d9aa5ca5d67c31898102ecd6aa66a33e18c4c081766a272965a8cc626040bb351394b2cf863130205d9aaf4a5f6a331898102ecd69660a33e18c4c0817668eaa33e18cbc26040bb357594c2d467c130205d9a79ca56ea33e18c102ecd2f252a3479f0c608176693129519f0e663040bb340c94a8cf863058205d9ad14ba52a33e18c4c2ecd6ba6d29519f0c6081766b553394a8cf863040bb351394b2d467c318205d9ad2cc252a33e18c102ecd1d652a33e18cbc081766a07296228cf863040bb34c894a8d307c318205d9abaca616a33e18c102ecd68a5d29519f0c6081737206c4539f0c626040b9b97585a9d467c130205cdc4c29d467c3998c102e6e66a52a7519f0c608173720ac5539f0c626040b9b97585a9cf863130205cdc7a2dd4e7c31898102e6e2614e7c3998c4c08 81 (j - 256) else unpack 0x1744e6cda519f0c626040ba2649519f0c63b130205d130ba8cf86313050102e89cd9b4cb5198c4c081744e58d465a8cc626040ba264965a8cc63b130205d1393b4d96a331898102e8985d96a33189828081744e30cd65a8cc626040ba27366d32cf863130205d1396351967c31898102e89925967c318ec4c081744e4ed3659f0c626040ba2617659f0c6260a0205d039eb81467c31898102e81c4d96c43e18c4c081740ebcfb6228cc626040ba070d64311467c318205d030a28cf86313044102e6452dd6983e18c4c08173225cd4519f0c626040b9914f7728cf863130205cc889b2d469831898102e6440d88a34c1f04c081732022a33e18c4c0e040baeb8e8ea8cf863130205d75a5c2dd67c31898102ebae0e2aa33e18c4c08175d6270b65a8cc626040baeb1385b2cf863130205d75af42df6a331898102ebac0e16c4519f04c08175d5910b51a60f826040baeb7c8828cf863130205d7511c2d467c31878102eba88d467c318983c08175d6ef0c519f0c626040baea0785a8cf8631301c5d75c747616a33e098102ebae0e2b0b519f04c08175d6270b65a8cf826040baeb7c8842d467c130205d7511c2d467c13078102ebadde190b519f04c08173ce80e3519f0c626040b9e71365adcf863130205cf3af3ed6ea331898102e798f1467c318c84c08173ce06c45b9f0c626040b9e77585add467c130205cf3a038d6ea33e18c102e79ca1a6b7519f0c608173ce1cc85ba8cf863040b9e63c5ba8cf863190205cf3642dd46983e18c102e79dd616b7519f0c608172f296eb479f0c626040b9792b69a8cf863130205cbca9bc9467c31898102e5e44d96a34798c4c08172f062a33e18c5226040b978c851a611e63130205cbcbac2d468f3e098102e5e3cd6ea3479f0c608 81 (j - 320)) else (if j < 448 then unpack 0x1766b5533519f0c621040bb351394b2cf863108205d9aaf4a5f6a331884102ecd69660a33e18c42081766aeb2985a8cf821040b9b9467428cf863130845cdc89b2d4e7c31898422e6e579f6a75198c4c211737076a33e18c6226108b9b9036229cf863130845cdcbac2d4ea33e098422e6e2f14ea3479f0c6211737130a7519f0e663108b9b99a94a9d467c318845cdc5b29d468d3e18c4c2e6e519d07c31898420817372eb0b539f04c21040b9b8f45ba9cf863108205cdc4c29cf87331884102e6e0314e7c318841608173733529539f0c621040b9b8b653a34c626108205ca7a5bad007c31898422e53c699aa33e18c4c211729e26cb51a00c626108b94ec851a610063130845ca7bac2d46803e098422e53bcd6ea3401f0c6211729d30a3401f0e663108b94e0c51a00f8631082c5ca7cd4a546803e18c422e53bb168a3401f0c6261729d6ca346a00c626108b90299519f0e663108205c810628cf8671082c102e40b714e7c3398c4c211720696eb3e19cc626108b9031365a8cce63130845c8189b2cf86731898422e40d79f6a33398c4c21172045ea33398c4e26108b9036c82a8cf863130845c8181b11467c33898422e40b2146983e19c4c2117206eb0b519f0ce26108b902f35ba8cf867318845c815e28d1e7c3398c422e4083d467c3398c420c1720530a33e1ccce63108b9020c519f0ce261082c5c81cd4a5467c3398c422e40bb168a33e19cc626172056ca3469f0ce63130b902b651a34ce63130845c810528cf86731898142e40a41467c3899cc6261700696eb3e18c4c21008b8031365a8cc626108045c01bac2d467c13084022e00a61467c3998c4201170073529519f0c621008b802b651a34c626108045c014828cf87131898022e00b6548a33e18c4c21 81 (j - 384) else (if j < 512 then unpack 0xa4128a33e1cce26300805034b759f0ce6310804028189b2d466731884020140db20aa33e18c420100a0606c4519f0ce210080502ec5a28cf8673180402815b28d1a6731884020140a59467c3999cc60100b66eb0b5228cf82104005b2ec5a290f8631082002d95b291468d3188410016ca4148a33e1c4c60800b6502a4519f0ce6310805b30462290f8631082002d9772d5487c3188410016ca41487c3898c420800a9206c4519f8c6210400548ec5a28cfc631082002a44828cfc713188410011552dd67c318884208008aa26cb5198c442104004557585a8cf82210820022a77ad5467c318841001152e1468e318884208008ab412c519f0c6210400454ec5a28cf86311020022a5b28d1a6311084100115205467c3398c4421008aa06c4519f0c6220400454ef5aa8cf86311020022ad04b1467c31888102e8985d467c3188428081744e6cda3e18c4c21040ba272769b2cf863108205d130bb2cf86310850102e89c7da2cb3e18c4c081744c2acb3e18c4c12040ba271866b2cf863130845d5ea5bedd66313084102e6444d96983189842081732022a33e18c420e040baea23519f0c6210f0205d75bbc31467c31898422ebac4e16cb3e0984208175d6bd0b7da8c4c21040baea2385a8cf8210f0205d75bbc3216a33e098422eba81e16a33e0984207172f296eb479f0c621040b979537928cf863108205cbc89b2d468f31884102e5e32146984798c4208172f2eb0b51a3cf821040b93113659f0e663108205c98af3ed467331884102e4c0dd4673318b4420817262c2fe519f0c621040b930c851a60f873108205c98bac2d467c39884102e06261467c3988416081703154a34198c4c21040b81913659f0c621058205c0caf3ed46631082c102e062a946833e18c4208 81 (j - 448) else unpack 0x40a59d8b4519f0e66731a052cb651a34f8733398d02965b28d1a733398c42814b44d96a33e1ccce6340a5a20c8519f0e66731a052cd151a6cf8733398d0296b0bf9467c3999cc6814b4198aa33e1ccce6340a5998a34c9f0e66731a052d6c82a8cf8733398d029681b11467c3999cc6814b32146983e1ccce6340a5aeb0b519f0e66731a041513659f0ce6310829020aaf3ed4667318841481050bd46673189c420a4082ad905519f0c62105204157585a8cf86710829020a4b28cf8733398c1481052a546823e19cc62140a4296eb3e1c4ce6310a05211365a8ce26731885029089b2cf8713398c428148579f6a33899cc62140a4216c7519f0ce6310a05203f3e1c4ce6319885029067a8d347c3398c428148591fea33e19cc62140a405ea33899cc62710a05216c82a8cf87131885029081b11467c3899c42814832146983e1c4ce2140a42eb0b519f0e26710a0520ec5a28cf8713398d02905b28d1a7c3899cc681482d9468d3899cc62140a4014a33e1c4ce6305205211365a8cf8713398d029083315467c3899cc6814833146993e1c4ce6340a4134a33e1cce26731a05207b519f0e2673218d0290b6415467c3899cc6814832146983e1c4ce6300c4e6cda5198c42080080627146632d466310820030389b2d8863108200201bad2e16eb3e084100100dd6270b65a8c420800805d94372a8cf8630400402ec9034568a3318200201765d616b4519f0100100bb1dab55a28cf863040056d4b75a34c6210400402b690b4546631082002015b559e8a331884100100adaeb0b51a344208008056cec5a28d1a630400402b65ca8d1e8d3188402015b2dd468e4698c420800a4296eb3e1c4c60800805211365a8ce2630400402901f9f0e26319820020148591fea33e18c1001 81 (j - 512))))) else (if j < 896 then (if j < 704 then (if j < 640 then unpack 0x40dd6970b759f0ce6310a06eb1385b2d466731885037589c2d967c3398c4281bad7a16fb5199cc62140dd5990b51a64f86310a06ea2f85a8cce6313885037581c2d88a33e19c4281bab2216a34c1f0ce2140dd6270b65a8cf86710a06ea0885a8cf8671081d03758342d8aa33e19c4281bab3216a34c9f0ce2140dd6d90b82a8cf86710a06ea2185a8cf8671087502ec89b2d687c3398c428176579f6b45199cc62140bb20cc55a1f0ce6310a05d82f5a28cce631388502ecb641568a33e18c42817640d88b43e19cc62140bb2eb0b5a28cf86710a05d92068ad1467c3398d02ec87b2168a33e19cc6817633168a34c9f0ce6340bb2d9055a28cf86731a05d90a63ad1467c3398d02ec642d146983e19cc681765d616b4519f0ce6340ada96eb469f0ce6310a056d2168a8cf8673188502b6ab3d1467c3398c42815b44d96a34699cc62140ad866a33e19cc62a10a056ccc51a651a673188502b6b6415468d3e18c42815b40d88a3469f0ce2140ad990a34c234ce6310a056d7585a8d1a7c3388502b6762d1468d3e19cc6815b485a2a34699cc62140adaacf451a34ce6310a056d0662a8d1a673188502b66828d368d3398c42815b0cd468d3398c542140adad90551a34ce6310a056d036228d1a673188502b66728d348d3398c42815b0c1468d3398c502140adaeb0b51a34ce6310a052d4b759f0e66731885029689b2d46733398c42814b44d967c3999cc62140a5abcfb519ccce6310a052d106428cf867318850296219f0e667318d842814b345469b3e19cc62140a586ea33999cc62d10a052d617f28cf86731885029683315467c3998c42814b33146993e1ccc62140a585ea33999cc62710a052d6c82a8cf87331885029681b11467c3999c42814b5d616a33e1ccce21 81 (j - 576) else unpack 0x40a9d6ca346a00ce6310a054e9651a00f8733398d02a74828d007c3899c428189cd9b4a33e19cc62140c4c98a33e19cc63d10a0627366d32d466731885031398b5596a33398c42818993196a33398c7a2140c4e58d465a8cce6310a06264965a8cce631d88503138fb4596a33398c428189cd9b4cb3e19cc62140c4e62d5659f0ce6310a06264c659f0ce631e885031396351967c3398c428189925967c3398c762140c4e3ed1659f0ce6310a062615659f0ce631084903069e37d467c3398c4281832718aa33a99cc62140c1a26cb629f0ce6310a060d5e7db154667318850306863218aa33e19cc6816652dd6993e19cc62140b329ced519f0ce6310a05991365a8d32673188502cc8331546993e18c428117c198aa33398c4e2140db3191c519f0ce6310a06d94b82bacf86731885036cc0c520aa33398c4281b660628a33e19cc62140db2270565a8cce6310a06d91382b2cf86731885036caf415f6a33398c4281b641a0ac5519f0c62140db1990551a64f86310a06d82f82a8cce6313885036cdcd020aa33e19c4281b65ea1ca33e19cc62140db04105519f0ce630e206d98c8e415467c31885036cc0c520aa33e18c4281b644e0acb519f0c62140db3734082a8cf86310a06d97a87415467c31885036c10415467c31884388181cf5c0a33e19cc62140c0e26cb621f0ce6310a06075e7db11466731885030317b1146673189c428181db20ac4519f0c62140c0e12c76228cf86731a06073d70311467c33885030396b5188a33e19c428181b3188a34c9f0ce2140c0ed9056228cf86710a06070963b11467c3388502c8a5bad307c3398c4281644b9a8a33e19cc62140b229eee519f0ce6310a05911365a8d30673188502c8b641546983e18c42816440d88a34c1f0ce21 81 (j - 640)) else (if j < 768 then unpack 0x40bb1e2b75a28cf86731a056cc851a611a671082102b6a5bad1a673188410815b485a2a33398c420840adaacf45199cc621042056c335199cc62a1082102b6b6415468d3188410815b40d88a34699c420840ad99ca34d234ce21042056d7585a8d1a671082102b6762d1468d3398c10815b2e5468f4699cc62140ad806a34699cc62101a052c2f519ccc627108210296a5bacf8733398c10814b44d96a33999cc60840a5a26cb3e1ccce63042052d5e7da8ce667318210296219f0e667318d810814b0dd46733398c5a0840a5ac2fe519f0ce63042052d0662a8cf8733182102966628d327c3998c10814b0bd46733398c4e0840a5ad905519f0e663042052d036228cf8733382102966428d307c3999c10814b5d616a33e1ccce08408292ca33e1ccc60a0420414de549f0ce6310821020a54a8d04673188410814844d967c3899c420840a42bcfb519c4ce2104205202f519c4ce27108210290b6415467c38884108148009467c3899c420240b71d8b4539f0ce6304205b9467428cf8673188502dc89b2d4e7c3398c42816e579f6a75199cc62140b705ea75199cc62710a05b96c82a9d467c3188502dc6429d46983e19c42816e5d616a7519f0ce2140b71e4b753a8cf86731a05b8ec5a29cf8673188502dc5b29d468d3398c42816e2594ea33e1ccce6340b7120a7519f0e26710a05b946741f0ce631082102dc83b154e7c3188410816e5b20aa73e18c420840b72eb0b539f0ce2104205b8f25ba9cf8673182102dc5b29d1a673188410816e2594e7c3999cc60840b7120a73e1c4ce21042054f4b75a00f8673188502a78d335467c3398c428153c4d96a34019cc62140a9ed90551a00f86310a054f036228d007c3388502a7bac2d46803e19c428153bb168a3401f0ce63 81 (j - 704) else (if j < 832 then unpack 0x40c4e6cda5199cc62104206264c65a8cc63d1082103132628cce631e884108189cb1a8cb5199c420840c4e30cd65a8cce6310a06260565a8cce631081503139b368f86731884108189931967c318f4420840c4e58d4659f0ce2104206271866b2cf86731885035ea5bedd667318841081af1c146673196c4208408be96eb3398c4e21042045ef65ca8cce6310821022f1d28cce63180841081b660628a33398c420840db05f055198c4e2104206d820519f0ce630e021036cc6471467c318841081b652e0aeb3e18c420840db3031482a8cc62104206d9818a28cf86310821036c89c1596a3318841081b644e0acb3e18c420840db2bd057da8cc62104206d97a8728cf86310821036c10415467c318701081b65da1905519f0c62140c0e26cb6219cc62104206073d7028cf86710821030389b2d887c33884108181d79f6c45199c420840c0c5ec45199c4e2104206076c82b11467c10821030384b1d88a33e19c10818181188a33e19c420440b2226cb4c19cc62104205914b75a60f8671082102c897351467c3388410816453ddca33e19c420840b2226cb51a60ce2104205916c82a8d307c10821037510a8cf867318741081bae3a3aa33e19c420840dd6970b759f0ce2104206eb838aa8cf86710821037589c2d96a3338841081bac4e16cb3e19c420840dd6bd0b7da8cce2104206eb0685b15467c1082103756642d46993e0841081ba8be16a33389c420840dd6f70f519f0ce2104206ea2185a8cf8670e82102ec81b11687c3388410817650dcaa33e19cc60840bb240d15a28cce6304205d95e7dad146673182102ec87b2168a33e18c1081760bd68a33398c4e0840bb2d9055a28cf86304205d90a63ad1467c3382102ec642d146983e19c1081765d616b4519f0ce08 81 (j - 768) else unpack 0x53b7190a751a61006310a9db97585a9d46803e0854edc792dd4ea3401f0c6a76e3b168a7401f0c62153b716ca751a35006310a9db9467429d007c318854edc82b154e803e18c42a76e0ed4e803e18c622153b72eb0b53a00f86310a9db8f25ba9d007c318854edc09a9d007c3188420a78d4d1b0a3401f0c62153c6894a3401f0c63c10a9e35346c335007c318854f1a983559a803e18c42a78d1299a803e18c782153c6a4cd366a00f86310a9e341666a00f8631084d4f039eb8146803e18c42a781c699ac4401f0c62153c0ebafa6228cf86310a9e070963b1146803e18d4ecba5bad32803e18c42a765d39daa3401f0c62153b2e34cd51a64f86310a9d97036228d32803e0854f75c747546803e18c42a7bad2e16eb401f0c62153dd70b1651a00f86310a9eeaa085a8cf879318854f758d42d9a803e18c42a7bad7616fa519f0c62153dd6070b6228d007c10a9eeacb85a8d32803e0854f75bdc3d46803e18c42a7ba88616a3401f0c61d53dd71d1d85a8d007c10a9eeb858b42d46803e0854f758d42d9aa3401f042a7badee1f0b51a00f82153dd4430b51a00f8210ea9dd91a66ad1007c318854eecaebe968a33e18c42a77640d88b4401f0c62153bb2eb0b5a28d007c10a9dd92969ad146803e18d4eec65ad14699401f0c6a7765d616b451a00f86353aee96eb47a00f86310a9d772b69a8d007c318854ebba9bc946803e18c42a75dc699aa3479f0c62153aec62a3401f0c62910a9d76cb51a651e7c318854ebbbac2d468f401f042a75dbb168a347a00f86353ada42d151a35006310a9d6d1a66a8d1a80318854eb681b11468d4018c42a75b339469a46a00c62153ad996a34ca35006310a9d6d7585a8d1a80318854eb65da8d1e8d4018c428189931467c318f44208 81 (j - 832)))) else (if j < 1024 then (if j < 960 then unpack 0x6e3cabcfb5ba9cc62104371e43c539f0c63210821b8f282b156e7c3188410dc795d616b7539f042086e3ca80e35ba9cf86304371e52869add4e7c31821b8f28cb356ea73e18c10dc7943990b7539f0c6086e3c878b7539f0c63204371e50562add4e7c31821b8f2642dd4e983e18c10dc795d616b7539f0c6086e04e32cd3e18c421004370275e7da9cc62108021b813bac2d4e7c1084010dc09ab14e843e18c42086e04d04a73e1a0c621043716d4674234f86310821b8b69534d4e7c3188410dc5b559e8a73e18c42086e2da32cd53a34c621043716c30539f0c62810821b8b66429d308d3188410dc5b5d616a7469f042086e2d9e4b753a34f863043716d2a69a9d1a6310821b8b64da9d1a743188410dc5b559e8a74698c42086e2d99ca74d234c621043716c3053a34c62810821b8b6bac2d4e8d3188410dc5b2e54e8f4698c420853c6a68d8519f0c6210429e35346c334f863108214f1a983559a7c3188410a78d1299a7c318f0420853c6a4cd3669f0c6210429e3416669f0c621098214f139b36946803188410a781c699ac43e18c420853c0e26cb62200c6210429d914b75a610063108214ec89735146803188410a76453ddca34018c420853b2234cd51a60c6210429d91036228d3080108214f758d42d9a7c3188410a7bab2216a34c200420853dd442a3401f0c61d0429eeb778628d007c318854f75a5c2dd6803e08410a7bac6a16cd519f0420853dd6270b65a8d00210429eea2185a8d007c0e8214f75bbc3216a3401f042a77644d96b44018c420853ada96eb46a00c6210429d6d2168a8d0063108214eb6ab3d146803188410a75b4699aa34698c420853adaeb0b51a3500210429db9467428d007c318854edc1da8d007c318c442a76e40d88a7401f0c621 81 (j - 896) else unpack 0x6e40c08c4539f0c62102371912e6a29cf86310821b8c889b2d4e983188410dc6440d88a74c1f042086e5d71d1d539f0c62104372eb0385b114e7c10821b97569c2d469d3e08410dcbad1a16e8519f042086e5d71d1d85a9cf82104372eb1385b2d4e7c10821b975af42df6a75188410dcba88616a7519f03a086e5d40f0b53a8cf82103b71e54071a9d467c31821b8f28cb356ea33e18c10dc7944d96b7539f0c6086e3cabcfb5ba9d466304371e50562add467c31821b8f281b116ea73e18c10dc795d616b753a8cf8086e2da26cb53a34c621043728c66539f0c65110821b946333a0f8632888410dca3075d07c3188434086e46668d8539f0c62104372334674334f86310821b9192529cf8631e08410dcaf519f6e85398c42086e41678df539f0c621043720b4674314f86310821b9054e3154e753188410dc82c659ac53e18c42086e416bcfb62a9cc621043720b0c643154e7c31821b83b8cb34f8631888410dc1dd79f6a7318c442086e0ee0ac53e18c62210437076bf53a44f86310821b83b23a9cf8631c88410dc64519d0983e18c42086e3229eee539f0c62104371911966a9d306310821b8c882b154e983e08410dcbae3e3ca73e18c42086e5d68d0b741f0c62104372eb838aa9cf86310821b975af42df6a73188410dcbac1616c5539f042086e5d4770b539f0622104372eac885a9d307c10821b975bdc3d4e7c3188410dcba88616a73e18c3a086e5d6ef0c539f0c62104372eb8f8f42d4e7c10821b97569c2d4e9d3e08410dcbad1a16e8539f042086e5d7071585a9cf82104372eb1985b354e7c10821b975bdc3e16a73e08410dcba88616a73e0843a086e5d6ef0c85a9cf82104371e54071a9cf86310821b8f2a33a16e7c3188410dc794659ab73e18c4208 81 (j - 960)) else (if j < 1088 then unpack 0xbac4c930b659f07621045d6bd8e8ebed466310822eb5ea5c2df6eb3188411756444e16cb4c18c4208bab231d1d51a60f821045d5914b85bad307c10822eac89742da8a33e08411756444e16cb51a604208bab21930b51a65307c10dd6ef4b863acf86310822eb7789c3196a3318841175bbc4e18cb3e18c4208baddebd0c7da8cc621045d6ef0386311467c10822eb776443146983e084117503b6e16a63e18c4208ba81cff0b519f0ce21045d40e2d85a8cf86312822ea07a5c2dd67c318840f7503c4e16cb5198c4207ba81e270b659f0c62103dd40f5e85bed46631081eea0781c2d88a33e0840f7503b2216a34c1f04207ba81c42a33e18c421d03dd40edb85a98f8631081eea075342d467f3e18c4375038b616a33e18c4a21ba81c5b0b519f0c62503dd40f036228cf8631081eeb1388c2d92a33e084117589cda16da519f04208bac4f071585b2d4621045d6279290c2d967c10822eb1388c2d96c93e084117589cda16da659f04208bac4e3f0b68b2cf821045d6261585b2cf82109022eb138c42d9acb3e0841175af63a3b0b7da8c4208badde970c85bacf821045d6ef138642d96a310822eb7789c3216cb3e0841175bbd7a190b7da8c4208ba81e970b759f0420803dd40f1385b2d46210401eea076dc2d4ca33e0841175038b616a33e0944208ba81e270b65a8cf82103dd40e2185a8cf8210e81eea076dc2d4ca33e0840f75038b616a33e09442076e44e6cda539f0c6210437227467432cf86310821b91324a9cf8631d88410dcaf519f6e85198c42086e0ee26cb3e18c622104370775e7da8cc63110821b83b5fa8d227c3188410dc1d91d467c318e442086e40e7ae0539f0c62104372074674310f86310821b903af3ed88a73188410dc81c258ec4539f0c608 81 (j - 1024) else (if j < 1152 then unpack 0x899266cda3e18c76210444c932c6a32cf83b10822264996350f8631d884111324af59690318ec4208899272d25659f0c6210444c9259659f0c6471d82226492cb2cf86323884111324935967c318f87621899249acb3e18c7c210444e3f336bb2cf86310822271f9b369a27c3188411138f941967c318fc420889c7e58d4689f0c6210444c2b366d1f0c621090222615249f0c63b1084811130ac7da2cb3e18c24088985506cb3e1a4c6210444c2a18659f0c6210a82227189a361967c3188411138c4d9b4cd3e18c420889c6094cb3e18c78210444e312c6a334f86310822271824b34f8631d88411138c47da2cd3e18c420889c602acd3e18c4212043225d326b28cf86310821914fafbf1467c3188410c8a7d2ddceb3e18c42086453f05157728cc621043229f517828cf86310821914fa83bd467c3188410c8a7819dca33e18c42066444e6cda51a60c62104322274f7732d466310821911324b2d46981d88410c889cd9b4cb4c18c42086444d7ccb4c240c62104322274f7732d30631082191139635196983188410c8899259698318ec42086444e3ed165a60c62104322261565a60c6210902191138c33596983188410c881c4d96c44c18c42086440e9eee6228cf821043219b1365a69306310821901089b2d30631083410c808335469a3e18c1a0864041c6ac4c1f0c62104320201251a60f8631083d90c989b2d32983188410c864d2dd6994c1f0c621643269ced51a60f86310b21932e6a28d327c3188590c9a7bb946993e18c42c864c4d96a34ca60c6216432606c451a65307c10b2192cd51a69327c31886eb1388b25467c31884117589e0e2acb5198c4208bac4f2521659f0c621045d6271165b24f86310822eb139b42db47c31884117589cb216d4659f04208 81 (j - 1088) else unpack 0x89cda74dd519f0c6210444e6d386da8cf86310822264996351467c1d88411132493596a33e18c7c21899249aa33e18c7c210444e6d3a6eb2cf8631082227363032cf8632588411139b4e5b8cb3e18c420889cda70db659f0c6210444e6d3a6eb68f86310822273630368f8632588411139b4e5b8da3e18c420889cd832da3e18c42160444e6d386db68f86310822272c99359967c318841113964d9b4d43e18c4208 81 (j - 1152))))))))) else (if i < 3580 then (let j := i - 3515; (7, 5, 2, (if j < 64 then unpack 0xaf52df6eb3188410c889b2d306310822ea07519f0c62103dd6270b659f04208bad7a16fb51884117503c2d467c1081db946741f0c62104372bcfb5398c42086e5d616a73e08410dc792dd4e7c31821b8b653a34c6210429e34cd3e18c420853b714e803e18c42a7a5bad007c318854f1a66a00f86310a9ebafa519f0c62153dd616a3401f042a7762d146803e18d4eb651a35006310a0696eb3e19cc62140c4d96a33398c428189b2cf86731885035e7da8cce6310a0598a34c9f0c621408bd46673189c4281b6415467c3188503036228cf86710a06eb0b519f0ce2140bb168a33e19cc6815b28d1a67318850296519f0e66731a0520a33e1c4ce6300b65487c3188410015228cfc6310820022a519f0c622040ba96eb3e18c4c081744d96a331898102e89b2cf863130205d5e7da8cc626040baeb0b519f04c08173cd6ea33e18c102e4c28cf873318205d9a94a8cf863040b9b8a73e18c4c0817205467c3398c4c0051a8cfa6310820007a519f0c821046dc52a33e18c4008dbb727ca73e18c43b7174f9467c3189b6ed89f288f86310ede973e759f0c621dbef284a33e18c43b789cf996a3318876f139f32cf86310edebd3e7da8cc621dbeea80a33e18c43b7bacfa16a33e0876fb89fa8cf86310edc533e519f0c620dbbb27cb4519f0c7b75b4f9468d318876e909f28cf87131edf433e96a8cf863 63 (j - 0) else unpack 0x44e6cda3e18c4208 63 (j - 64)))) else (let j := i - 3580; (7, 6, 2, (if j < 64 then unpack 0x40c0d88a33e19cc62140b2146983e19cc62140dd616a33e19cc62140bb168a33e19cc62140ad9468d3e19cc62140a59467c3999cc62140829467c3398c420a40a41467c3899cc62100d2dd67c31884100100c4d96a331884100100dd616a33e084100100bb168a33e18c100100ad9468d31884100100a41467c3898c100100a05467c3398c420100b6548a33e18c4208008a9467c3188842081744d967c31898420817579f6a3318984208175d616a33e0984208172f1468f3e18c420817261467c3998c420817031467c3188416081766a52a33e18c4208173714ea33e18c4c21173714e7c3189842081729d46803e18c4c2117205467c3398c4c2117005467c3189842011744d96a33e18c4c081740d88a33e18c4c081732146983e18c4c08175d616a33e18c4c08173cd6ea33e18c4c08172f1468f3e18c4c0817261467c3998c4c0817031467c3189816081766a52a33e18c4c08173714ea33e18c4c0817205467c3398c4c08005d616a33e084100000205467c3398c4200001e9467c3218c4208dbd2e7ceb3e18c4208dbc4e7ccb5198c4208db9e5467c319884208dbdd67d0b519f04208dbbb27cb4519f0c608dbada7ca34698c4208dba427ca33e1c4c608dbb727ca7519f0c621dba067ca33e19cc621db8ba7ca33e18c4c21dbc4e7ccb519f0c621db9e67ca33e18cc421dbc0e7cc4519f0c621dbb227ca34c1f0c621dbdd67d0b519f0c621db8a67ca33e18c4220dbbb27cb4519f0c621dbada7ca3469f0c621dba427ca33e1c4c621db8267ca33e18c4209dbe867d2d519f0c621 72 (j - 0) else (if j < 128 then unpack 0x6444d96a34c18c42086440d88a34c1f042086432546994c1f0c621bae0e2aa33e18c4208bac4e16cb3e18c4208bad7a16fb5198c4208bab2216a34c1f04208badde18a33e18c4208ba81e16a33e18c4207bae0e2b0b519f04208bac4e16cb519f04208badde190b519f04208ba81e16a33e08410076e519d0a33e18c42086e44d96a73e18c42086e579f6a75198c42086e0ed467c318c442086e40d88a73e18c42086e5d616a7519f042086e3c96ea7519f0c6086e519d0a73e18c42086e4659aa73e18c42086e4158aa73e18c42086e0ed4e7c318c442086e3214e983e18c42086e5d616a73e18c42086e3c96ea73e18c42086e04d4e7c3188420086e2d94e8d3e18c420853d2dd6803e18c420853c699aa33e18c420853c4d96a34018c420853b2146984018c420853dd616a3401f0420853ad9468d4018c420853b714ea3401f0c62153c699aa3401f0c62153c0d88a3401f0c62153b2d4699401f0c62153dd616a3401f0c62153bb168a3401f0c62153aed468f401f0c62140d2dd67c3398c420840c4d96a33398c420840c4d967c3398c420840d79f6a33398c420840c198aa33e18c420840b3146993e18c4208408bd46673189c420840db20aa33e18c420840c0d88a33e19c420840b2146983e19c420840dd616a33e19c420840bb168a33e19cc60840ad9468d3398c420840a59467c3999cc60840a41467c3899c420840b714ea33e19cc62140b714e7c3398c420840a9d46803e19cc62140c4d96a33e19cc62140c198aa33e19cc62140b3146993e19cc62140db20aa33e19cc621 72 (j - 64) else unpack 0x89cd9b4a33e18c420889925467c318ec420889cd9b4cb3e18c420889cb1a8cb3e18c420889925967c318ec420889c7da2cb3e18c420889855967c31884240889c619acb3e18c42086452dd6983e18c4208644b9a8a33e18c42086453ddca33e18c4208 72 (j - 128))))))) else (if i < 3781 then (if i < 3773 then (let j := i - 3719; (7, 7, 2, unpack 0x227366d32d467c3188411139635196a33e18c42088992596a33e18c76210444e30cd65a8cf86310821912e6a28d307c3188410c8a7bb946983e18c42086440d88a34c1f0c621043219aa34d260f86310821901051a60f8631083410c864a8d32983e18c4208bac4e16cb519f0c621045d5910b51a60f86310822ea0785a8cf863108200edc8cb354ea33e18c42086e4158aa7519f0c6210437190a751a60f86310821b97585a9d467c3188410dc792dd4ea33e18c42086e2d94ea3469f0c6210429e06c451a00f863108214f7585a8d007c3188410a7762d146803e18c420840c4d96a33e19cc621042060cc5519f0ce631082102cc51a64f867318841081b6415467c3398c420840c0d88a33e19cc6210420590a34c1f0ce6310821037585a8cf867318841081762d1467c3398c420840ad9468d3e19cc621042052ca33e1ccce6310821020a519f0ce631082810814828cf8713398c420840b714ea33e19cc6210400606c4519f0c6210400402ec5a28cf8631082002014828cf8713188410011744d96a33e18c4c21040b990a34c1f0c626108205d7585a8cf86313084102e5e28d1e7c31898420817261467c3998c4c21040b818a33e18c4c21058205d9a94a8cf86313084102e6e29d467c31898420817205467c3398c4c2104002eb0b519f0c621040036f039f311467c3188411b7bacfa16a33e18c4208dbbb27cb4519f0c621046dd213e519f0e263108236e099f28cf8631082411b7d0cfa5aa33e18c4208 81 (j - 0))) else (let j := i - 3773; (8, 5, 1, unpack 0x89b2cf86310822bcfb5198c4208bac2d467c10821b8a73e18c420853a8d007c3188502a33e19cc6211728cf863130236f3e519f0c621 54 (j - 0)))) else (if i < 3791 then (let j := i - 3781; (8, 6, 1, unpack 0x226cb519f0c6210432146983e18c4208bac2d467c3188410dc53a8cf863108214ea3401f0c62104205467c3398c420800a8cf86310820022e519f0c6261082000a33e18c4208006de7ca33e18c4208 63 (j - 0))) else (let j := i - 3791; (9, 5, 0, unpack 0xa33e18c4208 45 (j - 0)))))))
def c22States (i : Nat) : Option (Nat × List Nat × List (Nat × Nat × Nat)) :=
  let (k, wc, hc, code) := c22Codes i
  some (k, lookupFields c22Word 9 wc code, lookupFields c22Recipe 9 hc (code >>> (9*wc)))
def c22Tags (i : Nat) : List (Nat × Nat) :=
  let (_, wc, _, code) := c22Codes i
  lookupFields (fun t => (c22Positive t, c22Negative t)) 9 wc code
def c22Picks (i : Nat) : Nat :=
  let j := (if i < 1920 then (if i < 960 then (if i < 448 then (if i < 192 then (if i < 64 then unpack 0x40000000000000010000000000040000000000000000000000000000000000000000000000000000000000000000000 9 (i - 0) else (if i < 128 then unpack 0xc0200000000000000000000000000000000040000 9 (i - 64) else unpack 0x20000000000000004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000400 9 (i - 128))) else (if i < 320 then (if i < 256 then unpack 0x8000000000000000000000000000000000000000000008000000000000000000000002000000000000000000000080000000000000008000201000040000000000000 9 (i - 192) else unpack 0x80000000000000000000000000000000000040000000000000000000000000000000000000000000040000000000200000000000000000000000000000000000000 9 (i - 256)) else (if i < 384 then unpack 0x80000000000000000000000000000000000080000000000000000000c00000000001000000000000000000008040000000000205000000000000000000 9 (i - 320) else unpack 0xc05c04160a8502409098442202090082200048400601078381802030081a0102008160c058080400000000000050281208038000000000000000000000000000000000000000000 9 (i - 384)))) else (if i < 704 then (if i < 576 then (if i < 512 then unpack 0xc0000018000000000002211 9 (i - 448) else unpack 0x6800190000000030000000000000000000000000000000c000000000001a0180c06060000c0000018000003000000000018003200000000003008000000 9 (i - 512)) else (if i < 640 then unpack 0x2010000000000000000000000c00000000000000000000010000400000000000000000000000000000000000000000c8003200000000000000000000008000200000000000 9 (i - 576) else unpack 0x8040200000000201000000001000000201000000000000000201000040201008040200008000201000000000000000001000000200000000000000000000000040200000000000 9 (i - 640))) else (if i < 832 then (if i < 768 then unpack 0xf0000000000d80000000000000000000000000000000000000000000000000000000008000000000000000000000000c0800000000000000000000008040201008040201 9 (i - 704) else unpack 0x80c000000800000000000000000000000000000000000000000000000000000000000000000000f0000000000003c00000000c0000 9 (i - 768)) else (if i < 896 then unpack 0x10000000000003800000000000000000000000000000000000c00000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 9 (i - 832) else unpack 0xc000000000000000000000000000000000000000000000000000070001c00070001c0e0000000010000000008000000000000000 9 (i - 896))))) else (if i < 1408 then (if i < 1152 then (if i < 1024 then unpack 0x30000000000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c00 9 (i - 960) else (if i < 1088 then unpack 0x2020000000000000000000000000000000c00030180000000000c00 9 (i - 1024) else unpack 0x74220000000000f000000000020000000000000000000000000000000000000000004000000000000100000000000000000000000000000800010000000000100000000000000 9 (i - 1088))) else (if i < 1280 then (if i < 1216 then unpack 0x600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000004000000004000100000000000000000780000 9 (i - 1152) else unpack 0x201008000000000040200000000000000000003000000000000000000000000000000000000000000400000000000000000000000000000000000003000000000000000000 9 (i - 1216)) else (if i < 1344 then unpack 0xc02000000001000000000000000000000000000000080000000000000000000000000000000000000000008000000000000001000000002000001e00000000000000000003 9 (i - 1280) else unpack 0x8000000000000000000000000008000000000000004010000000000000200010080000000000000000000000000000000000000000000000c00030180000000000200000180200 9 (i - 1344)))) else (if i < 1664 then (if i < 1536 then (if i < 1472 then unpack 0x8000000008000000030000000008040201000000000000000000000000000010040000000000000000000000000000000008040000000000200000000000 9 (i - 1408) else unpack 0x7800000000008040000000040f00804000100000020500000000000000000100000000000010000f00000000000000000000000000000000001c000000000000040000000000000 9 (i - 1472)) else (if i < 1600 then unpack 0x10000422010000400000000000010080402120000000000900000000080002000000000010080400000000000000280402010000000000180c0000000000000010000804 9 (i - 1536) else unpack 0x20000004001100842000000032000e000000000000022000000000000000041b000000000000000004000000000000003e0008818040c000000000000000000 9 (i - 1600))) else (if i < 1792 then (if i < 1728 then unpack 0x32190000000000c8000000008000000000000000000000000000000000000080800000040200008440000000000000000000400000000000000000000000000000030000000 9 (i - 1664) else unpack 0x3000900000000004600000000000000180000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 9 (i - 1728)) else (if i < 1856 then unpack 0x3c0000000001e00000000000000000000000000000000000000000000000000000000000000000 9 (i - 1792) else unpack 0x24000000000000000000000000006 9 (i - 1856)))))) else (if i < 2880 then (if i < 2368 then (if i < 2112 then (if i < 1984 then unpack 0x24000000000000000000000000000000000000000000000000000000000000400000000800000640000010000000000640000000000000000000000000000000000000000 9 (i - 1920) else (if i < 2048 then unpack 0x188e872360e0d8701c088dc6c351a0c46631140bc6032188b8602f1709c562d160ac4e2a148a05027088984c25000000000000000000000000004000000000000000000000000400 9 (i - 1984) else unpack 0x3000ba532e16cb42c27164b02c2b9587c342a8c4a853291448650279389a4c259289434248c87048239004e461a0c45431140a022452210c84411c9007c2d190fc7c361e8d8783b 9 (i - 2048))) else (if i < 2240 then (if i < 2176 then unpack 0x30104e04337870865837064324b249289404369746231140a02240361ac62310102cd4023487cd21f00000d06733998cc1b2e89c9c4032990864f318d84a041c188c20202180be5e 9 (i - 2112) else unpack 0x41848c48d4620d1689449c914894421d0c2542a11068341094700423a048e81310c4040440030047f2e850c202301f8fa043e1ecf4603d1e4f077271d8ea74249cc6849390ece21c 9 (i - 2176)) else (if i < 2304 then unpack 0x519a822a2508e022280c8a1409f252793a4a2527096281426c703c25a1934192001d32314c25c4a0b4b255284b0112c96022580800934924506154822d12892023c128e419889662 9 (i - 2240) else unpack 0x8371d064163a0e01074af050015c1c002b5580405aad563125800024b23220688b0392c96aa1a1006231140a022401404480a95429d4ca525090485d188a022a4 9 (i - 2304)))) else (if i < 2624 then (if i < 2496 then (if i < 2432 then unpack 0xe00d5c004580d5c490e010161c0d80000b4002d166490000092ab57070921c0001038002480000490e13038b059091622401924380205ac49202248e962000100c921b00009601b 9 (i - 2368) else unpack 0xe0949249001880c1c07ad8381b0018838040001000020000800000e07006ae0e1256a1b3d0100603000003800009256aae0e080360f1d06c4a0b0c80000030e0000000000000000 9 (i - 2432)) else (if i < 2560 then unpack 0x12d41e005e9a15c25079a000ae128080625128080002000080449588000400010016a02262f0d0b1002d004bc012ed74001289000045c8802870312e092b72606d5cb1002c492af 9 (i - 2496) else unpack 0xdad8001101000381b00000001c02300040c0d9fc3800310003662001fc36021d1fcc400020015602001fc08ae03010380f00000c4000d8040000002b95cbf5f000000f000000003 9 (i - 2560))) else (if i < 2752 then (if i < 2688 then unpack 0x3c080012800000f000101e066000000212481000000101004040100000c101010c46202070fe0200008001c0783c00000003c00000100000000e000001b001a1561b0d8003600 9 (i - 2624) else unpack 0x22ad7cc461988000434011840057800000000000000000000c44c02070080024870da1c01010740002018000200070000206010381c0e124741c0300000000e06c001c0e070001c 9 (i - 2688)) else (if i < 2816 then unpack 0x20115c1b0000800025f0000862003240862000015cae1080000040000190b6011255c0201008041e0100000621b80036620d9883804021898e000eaacc4110db198aab558857a25 9 (i - 2752) else unpack 0x200000000000000000000000000000000001080000000180000000000000000000022005a80806001200c00020d86c3600000e862ae0003c003a5781000cb1d0003662003295c1b 9 (i - 2816))))) else (if i < 3328 then (if i < 3072 then (if i < 2944 then unpack 0x7000ce000700802021880800010100062310096c62311880862001fc041b310115c020207000000000400006783c1e00310001ece0e0099a25021a004cc34000007f0018800ae 9 (i - 2880) else (if i < 3008 then unpack 0x80800010d810060300801a804011c00004020e9ac3a5d080e03a0e35438d40200032d30c87000040206c00015e000000400080007a103480001012ac360168345a0120033c0002 9 (i - 2944) else unpack 0x6400836020106c987f57011b21c58360c4be3106cc40b022ac081b0018808000000008000100000000100000a1030100c06000640402032b840046b880383a0200438070000038cf 9 (i - 3008))) else (if i < 3200 then (if i < 3136 then unpack 0xe130741c0e070fe000e0700800470000c040321c407f6c83c08020000000010107038216e00004020000000000236cc4000006c04040e00042216d36960010db654262010080200 9 (i - 3072) else unpack 0x5e8001e0071808000034389b80012800360570b69c01b6f80038000e00000000e07000020000804210237842bd6e80556bd0daac02010e000386201008020200000081c000100004 9 (i - 3136)) else (if i < 3264 then unpack 0x2f806040e001560200008000b1b9a0381c0d86d42495a00004620d809ca7f000100800121b404000000000bd0c80c02020000804e07206c00006a80c32190086432000c8003619 9 (i - 3200) else unpack 0xd80036003d00000000006c0000010000000000701e6802011cc0f002f0000002000460601800000002090000000285561b0001000000200000000000048000000000025f070381c 9 (i - 3264)))) else (if i < 3584 then (if i < 3456 then (if i < 3392 then unpack 0xc80800112e8017c00000014262559b492191286c06b4018003862742b968490d870080400001780002010fee70007800001200190d30106d7406020180c00000000824000004823 9 (i - 3328) else unpack 0x7480cc404020043200002c0001c012d59c6258ab8080b000095c0a0580402000106436685586c0000088e022000101000030080000cf0000006620009432040100000000c83c4a0b 9 (i - 3392)) else (if i < 3520 then unpack 0x77bb9daec7580000000002c0400000000400010000000000080002020100000000641e020783c000200001d42400064320207800001c0e00038000000092000109816020003c0402 9 (i - 3456) else unpack 0x7ac104f0325408daf814129f0f544a2602ae44ab2000b25129fefe7e894084b7e1889afb56bedf46274be5f0f878925d4f178bddeef47b189deef77bd5e8f379130728978ac89af0 9 (i - 3520))) else (if i < 3712 then (if i < 3648 then unpack 0x8eada38af8dada35198c2d8fd171a124e43b0e1c555168ac51e91189c48f3118843e1d0d582ca189d262e94d0b0e2d93ab21614de0ef2241de90a84c220b077a3d1e90682baddeee 9 (i - 3584) else unpack 0x8a50d5eeba15044d118a3d2231174c46231183d027f3e9ecf2770b9d4e671379b4d669337b4ca5f31984be5d2d954b2552a95caa52448a4a24f2692c46492388c8a423d9047e1f1e 9 (i - 3648)) else (if i < 3776 then unpack 0x312c89a6200188da02ac568c4cf0cd66b14e0255ead5512d52a752a8d429e04a70f4754da652cc54a57d2406000146a90bf021895cae3432d5d47a3111626857c468b446598996b6 9 (i - 3712) else unpack 0x313c2891aae512895b783c2880b2512dd4ac 9 (i - 3776)))))))
  (if j < 192 then (if j < 64 then unpack 0x860d4304e002d080784090005008260005020c0100e10300813800a42044000708108402c002408320c19020680054181a08050204880180804800040820840080000410008090018080c00100004002001000880414838040c400601069000880080003210202000120240080102040203000400300010400804024000000480000000840000000 17 (j - 0) else (if j < 128 then unpack 0x82090204819000510424001004328013c409a00401427881085090284614200412060902804100405030481824141208000a020582035122009104401000180032001102810100400120c1d06080303214320a000608c20671827081306040206c00360d130488a204c002e001600038201c002408031008808041836041a040c8107418260811 17 (j - 64) else unpack 0x10c00800401004088081400180828051604090003a0005001082000205800340810000f00060042e08060006028410406860b4004a201900070409c005a003100108807440802419102c240d14029a05648046807140390014120ea40210038a054481220161008010104c12a20200098a214102a220112000900e020f010610098120c09040105 17 (j - 128))) else (if j < 256 then unpack 0x96031b028480e2086120309029142e0a17048b22051102e081f060b8105c102e0c1e060fc105c08370017000f82050040d8002408821001000c2c0096001200081042808010b180004014408080040202002288018100600808500006004002082080418208010020020840240084000e00870030080022008010300814028020009002300000110 17 (j - 192) else (if j < 320 then unpack 0x240e1203d0427821c0107a00381019800c4009220710039801c40050b03c50348a100507aa068d01d280e920302038483e481f20878a23c902d2416640a49458c035e018510712838041c200e1207008784c0c2286110722048143c081c05478067c043e440e440f0a038c41d0116c0034305880350a16050fc007d103f801f020f8301f10282c07 17 (j - 256) else unpack 0x8c1e050b480181c0c0a04c002380290c244206b40c028500c30601ea003008400429451c704a10061002ca098820900848040e081e500fa886bc00c821f 17 (j - 320))))

def c22Check (i : Nat) := dagCheckNode 0x1fffff 0x3573 c22Chart (dagKnownCloses 0x3573 (pickedBounds (c22Picks i) c22Cuts)) 3792 c22States c22Moves c22Links (0xa034260d09034220d080341e0d07034160d048340e0d01834040d0a030260c09030220c080301e0c07030160c048300e0c01830040c0a028260a09028220a080281e0a07028160a048280e0a01828040a0a0202608090202208080201e08070201608048200e080182004080a0182606090182206080181e06070181606048180e060181804060a0142605090142205080141e05070141605048140e050181404050a0102604090102204080101e04070101604048100e040181004040a0042601090042201080041e01070041601048040e010180404010a0002600090002200080001e00070001600048000e00018000400, 108) c22Tags i

def c22Root (t : Nat) : Bool :=
  let st := rootState c22Stock 9 t
  !dagAllowedRoot [] st.2.1 || dagLocal 0x1fffff 0x3573 c22Chart (dagKnownCloses 0x3573 c22Cuts) st || (dagRef 3792 c22States c22Moves c22Links 0) t st

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22RootB0 : treeBlock 0 32 c22Root = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22RootB32 : treeBlock 32 32 c22Root = true := by decide +kernel

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB0 : treeBlock 0 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB32 : treeBlock 32 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB64 : treeBlock 64 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB96 : treeBlock 96 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB128 : treeBlock 128 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB160 : treeBlock 160 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB192 : treeBlock 192 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB224 : treeBlock 224 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB256 : treeBlock 256 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB288 : treeBlock 288 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB320 : treeBlock 320 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB352 : treeBlock 352 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB384 : treeBlock 384 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB416 : treeBlock 416 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB448 : treeBlock 448 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB480 : treeBlock 480 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB512 : treeBlock 512 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB544 : treeBlock 544 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB576 : treeBlock 576 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB608 : treeBlock 608 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB640 : treeBlock 640 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB672 : treeBlock 672 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB704 : treeBlock 704 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB736 : treeBlock 736 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB768 : treeBlock 768 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB800 : treeBlock 800 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB832 : treeBlock 832 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB864 : treeBlock 864 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB896 : treeBlock 896 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB928 : treeBlock 928 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB960 : treeBlock 960 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB992 : treeBlock 992 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB1024 : treeBlock 1024 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB1056 : treeBlock 1056 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB1088 : treeBlock 1088 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB1120 : treeBlock 1120 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB1152 : treeBlock 1152 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB1184 : treeBlock 1184 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB1216 : treeBlock 1216 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB1248 : treeBlock 1248 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB1280 : treeBlock 1280 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB1312 : treeBlock 1312 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB1344 : treeBlock 1344 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB1376 : treeBlock 1376 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB1408 : treeBlock 1408 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB1440 : treeBlock 1440 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB1472 : treeBlock 1472 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB1504 : treeBlock 1504 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB1536 : treeBlock 1536 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB1568 : treeBlock 1568 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB1600 : treeBlock 1600 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB1632 : treeBlock 1632 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB1664 : treeBlock 1664 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB1696 : treeBlock 1696 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB1728 : treeBlock 1728 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB1760 : treeBlock 1760 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB1792 : treeBlock 1792 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB1824 : treeBlock 1824 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB1856 : treeBlock 1856 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB1888 : treeBlock 1888 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB1920 : treeBlock 1920 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB1952 : treeBlock 1952 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB1984 : treeBlock 1984 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB2016 : treeBlock 2016 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB2048 : treeBlock 2048 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB2080 : treeBlock 2080 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB2112 : treeBlock 2112 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB2144 : treeBlock 2144 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB2176 : treeBlock 2176 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB2208 : treeBlock 2208 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB2240 : treeBlock 2240 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB2272 : treeBlock 2272 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB2304 : treeBlock 2304 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB2336 : treeBlock 2336 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB2368 : treeBlock 2368 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB2400 : treeBlock 2400 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB2432 : treeBlock 2432 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB2464 : treeBlock 2464 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB2496 : treeBlock 2496 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB2528 : treeBlock 2528 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB2560 : treeBlock 2560 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB2592 : treeBlock 2592 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB2624 : treeBlock 2624 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB2656 : treeBlock 2656 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB2688 : treeBlock 2688 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB2720 : treeBlock 2720 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB2752 : treeBlock 2752 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB2784 : treeBlock 2784 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB2816 : treeBlock 2816 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB2848 : treeBlock 2848 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB2880 : treeBlock 2880 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB2912 : treeBlock 2912 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB2944 : treeBlock 2944 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB2976 : treeBlock 2976 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB3008 : treeBlock 3008 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB3040 : treeBlock 3040 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB3072 : treeBlock 3072 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB3104 : treeBlock 3104 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB3136 : treeBlock 3136 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB3168 : treeBlock 3168 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB3200 : treeBlock 3200 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB3232 : treeBlock 3232 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB3264 : treeBlock 3264 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB3296 : treeBlock 3296 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB3328 : treeBlock 3328 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB3360 : treeBlock 3360 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB3392 : treeBlock 3392 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB3424 : treeBlock 3424 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB3456 : treeBlock 3456 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB3488 : treeBlock 3488 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB3520 : treeBlock 3520 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB3552 : treeBlock 3552 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB3584 : treeBlock 3584 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB3616 : treeBlock 3616 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB3648 : treeBlock 3648 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB3680 : treeBlock 3680 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB3712 : treeBlock 3712 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB3744 : treeBlock 3744 32 c22Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22NodeB3776 : treeBlock 3776 16 c22Check = true := by decide +kernel
theorem c22Roots : dagCheckRoots 0x1fffff 0x3573 c22Chart (dagKnownCloses 0x3573 c22Cuts) [] (dagRef 3792 c22States c22Moves c22Links 0) c22Stock 9 = true := (@treeBlock_merge 0 32 32 c22Root c22RootB0 c22RootB32)
theorem c22All : treeBlock 0 3792 c22Check = true := (@treeBlock_merge 0 1888 1904 c22Check (@treeBlock_merge 0 928 960 c22Check (@treeBlock_merge 0 448 480 c22Check (@treeBlock_merge 0 224 224 c22Check (@treeBlock_merge 0 96 128 c22Check (@treeBlock_merge 0 32 64 c22Check c22NodeB0 (@treeBlock_merge 32 32 32 c22Check c22NodeB32 c22NodeB64)) (@treeBlock_merge 96 64 64 c22Check (@treeBlock_merge 96 32 32 c22Check c22NodeB96 c22NodeB128) (@treeBlock_merge 160 32 32 c22Check c22NodeB160 c22NodeB192))) (@treeBlock_merge 224 96 128 c22Check (@treeBlock_merge 224 32 64 c22Check c22NodeB224 (@treeBlock_merge 256 32 32 c22Check c22NodeB256 c22NodeB288)) (@treeBlock_merge 320 64 64 c22Check (@treeBlock_merge 320 32 32 c22Check c22NodeB320 c22NodeB352) (@treeBlock_merge 384 32 32 c22Check c22NodeB384 c22NodeB416)))) (@treeBlock_merge 448 224 256 c22Check (@treeBlock_merge 448 96 128 c22Check (@treeBlock_merge 448 32 64 c22Check c22NodeB448 (@treeBlock_merge 480 32 32 c22Check c22NodeB480 c22NodeB512)) (@treeBlock_merge 544 64 64 c22Check (@treeBlock_merge 544 32 32 c22Check c22NodeB544 c22NodeB576) (@treeBlock_merge 608 32 32 c22Check c22NodeB608 c22NodeB640))) (@treeBlock_merge 672 128 128 c22Check (@treeBlock_merge 672 64 64 c22Check (@treeBlock_merge 672 32 32 c22Check c22NodeB672 c22NodeB704) (@treeBlock_merge 736 32 32 c22Check c22NodeB736 c22NodeB768)) (@treeBlock_merge 800 64 64 c22Check (@treeBlock_merge 800 32 32 c22Check c22NodeB800 c22NodeB832) (@treeBlock_merge 864 32 32 c22Check c22NodeB864 c22NodeB896))))) (@treeBlock_merge 928 480 480 c22Check (@treeBlock_merge 928 224 256 c22Check (@treeBlock_merge 928 96 128 c22Check (@treeBlock_merge 928 32 64 c22Check c22NodeB928 (@treeBlock_merge 960 32 32 c22Check c22NodeB960 c22NodeB992)) (@treeBlock_merge 1024 64 64 c22Check (@treeBlock_merge 1024 32 32 c22Check c22NodeB1024 c22NodeB1056) (@treeBlock_merge 1088 32 32 c22Check c22NodeB1088 c22NodeB1120))) (@treeBlock_merge 1152 128 128 c22Check (@treeBlock_merge 1152 64 64 c22Check (@treeBlock_merge 1152 32 32 c22Check c22NodeB1152 c22NodeB1184) (@treeBlock_merge 1216 32 32 c22Check c22NodeB1216 c22NodeB1248)) (@treeBlock_merge 1280 64 64 c22Check (@treeBlock_merge 1280 32 32 c22Check c22NodeB1280 c22NodeB1312) (@treeBlock_merge 1344 32 32 c22Check c22NodeB1344 c22NodeB1376)))) (@treeBlock_merge 1408 224 256 c22Check (@treeBlock_merge 1408 96 128 c22Check (@treeBlock_merge 1408 32 64 c22Check c22NodeB1408 (@treeBlock_merge 1440 32 32 c22Check c22NodeB1440 c22NodeB1472)) (@treeBlock_merge 1504 64 64 c22Check (@treeBlock_merge 1504 32 32 c22Check c22NodeB1504 c22NodeB1536) (@treeBlock_merge 1568 32 32 c22Check c22NodeB1568 c22NodeB1600))) (@treeBlock_merge 1632 128 128 c22Check (@treeBlock_merge 1632 64 64 c22Check (@treeBlock_merge 1632 32 32 c22Check c22NodeB1632 c22NodeB1664) (@treeBlock_merge 1696 32 32 c22Check c22NodeB1696 c22NodeB1728)) (@treeBlock_merge 1760 64 64 c22Check (@treeBlock_merge 1760 32 32 c22Check c22NodeB1760 c22NodeB1792) (@treeBlock_merge 1824 32 32 c22Check c22NodeB1824 c22NodeB1856)))))) (@treeBlock_merge 1888 960 944 c22Check (@treeBlock_merge 1888 480 480 c22Check (@treeBlock_merge 1888 224 256 c22Check (@treeBlock_merge 1888 96 128 c22Check (@treeBlock_merge 1888 32 64 c22Check c22NodeB1888 (@treeBlock_merge 1920 32 32 c22Check c22NodeB1920 c22NodeB1952)) (@treeBlock_merge 1984 64 64 c22Check (@treeBlock_merge 1984 32 32 c22Check c22NodeB1984 c22NodeB2016) (@treeBlock_merge 2048 32 32 c22Check c22NodeB2048 c22NodeB2080))) (@treeBlock_merge 2112 128 128 c22Check (@treeBlock_merge 2112 64 64 c22Check (@treeBlock_merge 2112 32 32 c22Check c22NodeB2112 c22NodeB2144) (@treeBlock_merge 2176 32 32 c22Check c22NodeB2176 c22NodeB2208)) (@treeBlock_merge 2240 64 64 c22Check (@treeBlock_merge 2240 32 32 c22Check c22NodeB2240 c22NodeB2272) (@treeBlock_merge 2304 32 32 c22Check c22NodeB2304 c22NodeB2336)))) (@treeBlock_merge 2368 224 256 c22Check (@treeBlock_merge 2368 96 128 c22Check (@treeBlock_merge 2368 32 64 c22Check c22NodeB2368 (@treeBlock_merge 2400 32 32 c22Check c22NodeB2400 c22NodeB2432)) (@treeBlock_merge 2464 64 64 c22Check (@treeBlock_merge 2464 32 32 c22Check c22NodeB2464 c22NodeB2496) (@treeBlock_merge 2528 32 32 c22Check c22NodeB2528 c22NodeB2560))) (@treeBlock_merge 2592 128 128 c22Check (@treeBlock_merge 2592 64 64 c22Check (@treeBlock_merge 2592 32 32 c22Check c22NodeB2592 c22NodeB2624) (@treeBlock_merge 2656 32 32 c22Check c22NodeB2656 c22NodeB2688)) (@treeBlock_merge 2720 64 64 c22Check (@treeBlock_merge 2720 32 32 c22Check c22NodeB2720 c22NodeB2752) (@treeBlock_merge 2784 32 32 c22Check c22NodeB2784 c22NodeB2816))))) (@treeBlock_merge 2848 480 464 c22Check (@treeBlock_merge 2848 224 256 c22Check (@treeBlock_merge 2848 96 128 c22Check (@treeBlock_merge 2848 32 64 c22Check c22NodeB2848 (@treeBlock_merge 2880 32 32 c22Check c22NodeB2880 c22NodeB2912)) (@treeBlock_merge 2944 64 64 c22Check (@treeBlock_merge 2944 32 32 c22Check c22NodeB2944 c22NodeB2976) (@treeBlock_merge 3008 32 32 c22Check c22NodeB3008 c22NodeB3040))) (@treeBlock_merge 3072 128 128 c22Check (@treeBlock_merge 3072 64 64 c22Check (@treeBlock_merge 3072 32 32 c22Check c22NodeB3072 c22NodeB3104) (@treeBlock_merge 3136 32 32 c22Check c22NodeB3136 c22NodeB3168)) (@treeBlock_merge 3200 64 64 c22Check (@treeBlock_merge 3200 32 32 c22Check c22NodeB3200 c22NodeB3232) (@treeBlock_merge 3264 32 32 c22Check c22NodeB3264 c22NodeB3296)))) (@treeBlock_merge 3328 224 240 c22Check (@treeBlock_merge 3328 96 128 c22Check (@treeBlock_merge 3328 32 64 c22Check c22NodeB3328 (@treeBlock_merge 3360 32 32 c22Check c22NodeB3360 c22NodeB3392)) (@treeBlock_merge 3424 64 64 c22Check (@treeBlock_merge 3424 32 32 c22Check c22NodeB3424 c22NodeB3456) (@treeBlock_merge 3488 32 32 c22Check c22NodeB3488 c22NodeB3520))) (@treeBlock_merge 3552 128 112 c22Check (@treeBlock_merge 3552 64 64 c22Check (@treeBlock_merge 3552 32 32 c22Check c22NodeB3552 c22NodeB3584) (@treeBlock_merge 3616 32 32 c22Check c22NodeB3616 c22NodeB3648)) (@treeBlock_merge 3680 64 48 c22Check (@treeBlock_merge 3680 32 32 c22Check c22NodeB3680 c22NodeB3712) (@treeBlock_merge 3744 32 16 c22Check c22NodeB3744 c22NodeB3776)))))))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem c22Lower : Lower 0x1fffff c22Stock 0x3573 10 := by
  apply lowerDag (picks := c22Picks) _ _ _ _ c22Autos _ _ _ c22Known _ c22Roots c22All
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · simp only [c22Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem checkedResult : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 9 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (101043 : ℕ).testBit (6 * min i.val j.val + max i.val j.val))) := by
  rintro ⟨C,fan,size,table⟩
  let pair (j : Fin 21) : Fin 6 × Fin 6 := [(0, 0), (0, 1), (0, 2), (0, 3), (0, 4), (0, 5), (1, 1), (1, 2), (1, 3), (1, 4), (1, 5), (2, 2), (2, 3), (2, 4), (2, 5), (3, 3), (3, 4), (3, 5), (4, 4), (4, 5), (5, 5)].getD j.val (0,0)
  let raw : List (BitVec 21) := [63, 1986, 30852, 233736, 860688, 1721376]
  let goal : BitVec 21 := 0x3573
  have lb : Lower (fullMask 21) (raw.map BitVec.toNat) goal.toNat 10 := by
    exact promiseLowerStock (stock := c22Stock) (by decide +kernel) c22Lower
  exact twolitLower pair raw goal 101043 (by decide +kernel) (by decide +kernel) lb C fan size table
end PEqualNP.Outside.L_meta_100294.Checked60769
theorem PEqualNP.Outside.L_meta_100294 : (¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 9 ∧ ∀ i j : Fin 6, C.eval (List.ofFn fun k : Fin 6 => decide (k = i ∨ k = j)) = (101043 : ℕ).testBit (6 * min i.val j.val + max i.val j.val))) := PEqualNP.Outside.L_meta_100294.Checked60769.checkedResult
