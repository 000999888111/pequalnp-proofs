import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61035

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


def s0Mask : Nat := 30278528
def s0Goal : Nat := 4457216
def s0Words : List Nat := [896, 917504, 4325504, 8651008, 17302016, 29360128]
def s0Fact : Nat × List Nat × Nat × Nat := (s0Mask, s0Words, 6, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Links := dagLookupLinks 0x868616285061408486120840610084020c2801a0008001fc27e85fa07d0df217c81f017c01f007b85e647981e417885e017801da37681c4b7085c016f85be06f05ba16e81a4b6901a406901a0267859836509940648592064818e263818e0628988162018806201842610184060098005ba56a259894cd53014a152053c64f013c04e853a04e053614d813414c093004b852c14b012a149890ae4205080418506041050403f10fa13e04f423c84f203c80f013b84ea23a80e813a00e803984e603980e413900e213598bae2e04b802e00b612d04b212c80b202c80b202c80a852a00a6129808cd23008a122808a022808432100840210084020846cb1a846a01a806811984660180c60017845e017805c116845a0168044b11004401100421100440010003e10f043c00e843a00e043800d84360082c010 0x152038ab31c5400e2b4cd15a660ab63454c9a2a18d161880af9405731e2b0cd154638a701c52814290040de630a30245100e284041360209e01c4db1427e4d13a0489c01c4d008260ca046050760103c98e2540a1280202592c27310200c789863a81314450150880a52c03a9301a49009238020ce6384001047992234040640382492c483148e9880cc63c3831d3418a2380a84c0528c01a458092280210e6508631c3780c2224d10a648840283781216c070f20187f0283f0081f00a0f60387601c0718a1d80202c628400080ab101e4c50f003c7701d3a80e1d0048e602272010388041700708a0206f3182200e0524b104c544d6204098f13cc75006285a02a090149f4068f40327001837009194020c60300e0103531019cc503203a6301a2f80916c020ce6501962831008188c70c6c50610102fb14170c70b86305d3242d98e04e4b0d8c546b62934b140e5880d063c3b31d3318a1940a8300526401d3000d178048b40105531c2b8081558a0b1268563242a18e14c0a08c020450102800c110040860384301c21008104c7094050410182280610807080020056202318f110c50860244100d1f8040124b0a2c544f6202718f134c74986282e02a0081492c0789203248012238088f80406e010340281800e0c804068650036201a18f0ccc5060022320081818e00a4b078c543b6201d18f0e4c74706283702a038148d80786a03a3101c178090b802058668286200f18a08c020460380f92c0fb1502d8a440c402a32a1499489cca04c62825012120088880203c6381e31c0b008070ca02a0381b0100cb140580702a0480c92c103150418a43ec401d32a0d192860c502e05214012098088480201c0200d32405008014040060200501c018140424b01ec540c62905b10024c941063a073140301481004804022010085301fa800f93207a9703b4881d2240e50606e6d0362c81a9480bc7a05c2d02d1580f88406c2202e0000f 14 5 12 8 1 5
def s0Data := fun i => decodeNode 8 20 0xc40a7940a763ca7330ad334a7634ab31ca7934a8634a801ca703f00028a4010a4024a101ca1010a103e009349a01c9e0249a01c9a6289b0109a03d003289803b0001d92028940109401a920129203a006298a3248f02a8a0108d01a8a0128a0088a03900934843288631c8632484028840370062a6e31e6e3146e0287e0107e01a6e0287b01c7b0196e3147101e7101d710087601c71012710117101071008710186e3186f0126e0360062a5a6295a6206a6285a31e5a328673145a02a5a01d5a6286131c620106101a5a6285f0125a3245b3185c31c5b0085a035009345301057324536285531c530285302f0062a3e018506203e31e3e31d3e3143e01e3e0284a0193e0123e0113e31e3f00c453143f0123f01c4200d3f010400083f0103e02e0062a2e6202e31e2e31d2e3142e02a2e01e2e01d2e31e32314320083201c2e31c300122e0082e02d003342c01f0032a2232922620283282231422012220112201c230082201b0062a126201231c1e32a123281b0101b3251262819314120291201c16024150121201112008120170092c0162a010100e3240d62901620010100a3250131d01314010290101c050120102803011010080100f00 i
def s0States := dagTrace s0Mask s0Words 5 s0Data
def s0Moves := @dagMoves 25 []
theorem s0Autos : DagMovesOK s0Mask s0Goal 25 s0Moves :=
  @dagMovesOfCheck 25 s0Mask s0Goal [] rfl
def s0Cut := dagKnownCloses s0Goal s0Cuts
def s0Tags := dagTraceTags s0Mask 20 (dagTagBases s0Words 0xf8000003e007c1ff800007c00003ff 0xc6318a52944210818c63318c608421 20) 5 s0Data
def s0Check := dagCheckNode s0Mask s0Goal none s0Cut 177 s0States s0Moves s0Links (0xc0582e160985822160385830120b8482612088480e120c0242e090982422090382430080b8202608088200e08,20) s0Tags
def s0Root (token : Nat) : Bool :=
  let state := rootState s0Words 5 token
  !dagAllowedRoot [] state.2.1 || dagLocal s0Mask s0Goal none s0Cut state ||
    dagRef 177 s0States s0Moves s0Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RootsCheckBlock0 : treeBlock 0 32 s0Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RootsCheckBlock32 : treeBlock 32 32 s0Root = true := by decide +kernel
theorem s0RootsCheck : treeBlock 0 64 s0Root = true := (@treeBlock_merge 0 32 32 s0Root s0RootsCheckBlock0 s0RootsCheckBlock32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock0 : treeBlock 0 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock8 : treeBlock 8 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock16 : treeBlock 16 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock24 : treeBlock 24 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock32 : treeBlock 32 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock40 : treeBlock 40 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock48 : treeBlock 48 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock56 : treeBlock 56 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock64 : treeBlock 64 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock72 : treeBlock 72 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock80 : treeBlock 80 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock88 : treeBlock 88 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock96 : treeBlock 96 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock104 : treeBlock 104 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock112 : treeBlock 112 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock120 : treeBlock 120 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock128 : treeBlock 128 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock136 : treeBlock 136 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock144 : treeBlock 144 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock152 : treeBlock 152 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock160 : treeBlock 160 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock168 : treeBlock 168 8 s0Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0NodesBlock176 : treeBlock 176 1 s0Check = true := by decide +kernel
theorem s0Nodes : treeBlock 0 177 s0Check = true := (@treeBlock_merge 0 88 89 s0Check (@treeBlock_merge 0 40 48 s0Check (@treeBlock_merge 0 16 24 s0Check (@treeBlock_merge 0 8 8 s0Check s0NodesBlock0 s0NodesBlock8) (@treeBlock_merge 16 8 16 s0Check s0NodesBlock16 (@treeBlock_merge 24 8 8 s0Check s0NodesBlock24 s0NodesBlock32))) (@treeBlock_merge 40 24 24 s0Check (@treeBlock_merge 40 8 16 s0Check s0NodesBlock40 (@treeBlock_merge 48 8 8 s0Check s0NodesBlock48 s0NodesBlock56)) (@treeBlock_merge 64 8 16 s0Check s0NodesBlock64 (@treeBlock_merge 72 8 8 s0Check s0NodesBlock72 s0NodesBlock80)))) (@treeBlock_merge 88 48 41 s0Check (@treeBlock_merge 88 24 24 s0Check (@treeBlock_merge 88 8 16 s0Check s0NodesBlock88 (@treeBlock_merge 96 8 8 s0Check s0NodesBlock96 s0NodesBlock104)) (@treeBlock_merge 112 8 16 s0Check s0NodesBlock112 (@treeBlock_merge 120 8 8 s0Check s0NodesBlock120 s0NodesBlock128))) (@treeBlock_merge 136 24 17 s0Check (@treeBlock_merge 136 8 16 s0Check s0NodesBlock136 (@treeBlock_merge 144 8 8 s0Check s0NodesBlock144 s0NodesBlock152)) (@treeBlock_merge 160 8 9 s0Check s0NodesBlock160 (@treeBlock_merge 168 8 1 s0Check s0NodesBlock168 s0NodesBlock176)))))

theorem s0Roots : dagCheckRoots s0Mask s0Goal none s0Cut []
    (dagRef 177 s0States s0Moves s0Links 0) s0Words 5 = true := s0RootsCheck
theorem s0Known : Known s0Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Stock : Lower s0Mask s0Words s0Goal 6 := by
  apply lowerDag _ _ _ _ s0Autos _ _ _ s0Known _ s0Roots s0Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s0Words; decide +kernel
  · decide +kernel
  · simp only [s0Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    exact False.elim h


def s1Mask : Nat := 30277660
def s1Goal : Nat := 4456468
def s1Words : List Nat := [28, 917504, 4325380, 8650760, 17301520, 29360128]
def s1Fact : Nat × List Nat × Nat × Nat := (s1Mask, s1Words, 6, s1Goal)
def s1Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x138cab4c5af07b9ac5a8821a50731420 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1Words s1Goal 6 := by
  apply lowerRelabelMasked s1Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s2Mask : Nat := 27033625
def s2Goal : Nat := 1343504
def s2Words : List Nat := [25, 819200, 1081345, 8650760, 17301520, 26214400]
def s2Fact : Nat × List Nat × Nat × Nat := (s2Mask, s2Words, 6, s2Goal)
def s2Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x3012d5bd311839ac5aa4f9a50731441 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2Words s2Goal 6 := by
  apply lowerRelabelMasked s2Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s3Mask : Nat := 31359005
def s3Goal : Nat := 5537812
def s3Words : List Nat := [29, 950272, 1081345, 4325380, 8650760, 17301520, 30408704]
def s3Fact : Nat × List Nat × Nat × Nat := (s3Mask, s3Words, 7, s3Goal)
def s3Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact, s2Fact]
def s3Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s3Data := fun i => decodeNode 1 2 0x0 i
def s3States := dagTrace s3Mask s3Words 6 s3Data
def s3Moves := @dagMoves 25 []
theorem s3Autos : DagMovesOK s3Mask s3Goal 25 s3Moves :=
  @dagMovesOfCheck 25 s3Mask s3Goal [] rfl
def s3Cut := dagKnownCloses s3Goal s3Cuts
def s3Tags := dagTraceTags s3Mask 36 (dagTagBases s3Words 0xfff000000000000fc0000fc0000fc000003f03f03f000000fff000000000fff 0xc30c30c30a28a28a2849249249210410410404104104130c30c30c0c30c30c3 36) 6 s3Data
def s3Check := dagCheckNode s3Mask s3Goal none s3Cut 0 s3States s3Moves s3Links (0xc0582e160985822160185800160c0502e140985022140185000140c0482e120984822120184800120c03c2e0f0983c220f0183c000f0c0102e040981022040181000040c0082e02098082202018080002,36) s3Tags
def s3Root (token : Nat) : Bool :=
  let state := rootState s3Words 6 token
  !dagAllowedRoot [] state.2.1 || dagLocal s3Mask s3Goal none s3Cut state ||
    dagRef 0 s3States s3Moves s3Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3RootsCheckBlock0 : treeBlock 0 32 s3Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3RootsCheckBlock32 : treeBlock 32 32 s3Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3RootsCheckBlock64 : treeBlock 64 32 s3Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3RootsCheckBlock96 : treeBlock 96 32 s3Root = true := by decide +kernel
theorem s3RootsCheck : treeBlock 0 128 s3Root = true := (@treeBlock_merge 0 64 64 s3Root (@treeBlock_merge 0 32 32 s3Root s3RootsCheckBlock0 s3RootsCheckBlock32) (@treeBlock_merge 64 32 32 s3Root s3RootsCheckBlock64 s3RootsCheckBlock96))

theorem s3Nodes : treeBlock 0 0 s3Check = true := rfl

theorem s3Roots : dagCheckRoots s3Mask s3Goal none s3Cut []
    (dagRef 0 s3States s3Moves s3Links 0) s3Words 6 = true := s3RootsCheck
theorem s3Known : Known s3Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s2Stock) s1Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3Words s3Goal 7 := by
  apply lowerDag _ _ _ _ s3Autos _ _ _ s3Known _ s3Roots s3Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s3Words; decide +kernel
  · decide +kernel
  · simp only [s3Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s4Mask : Nat := 29196315
def s4Goal : Nat := 3440658
def s4Words : List Nat := [27, 884736, 1081345, 2162690, 8650760, 17301520, 28311552]
def s4Fact : Nat × List Nat × Nat × Nat := (s4Mask, s4Words, 7, s4Goal)
def s4Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd6d49ca117b9ac5a928398a418440 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4Words s4Goal 7 := by
  apply lowerRelabelMasked s4Rows s3Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s5Mask : Nat := 22708245
def s5Goal : Nat := 5275668
def s5Words : List Nat := [21, 688128, 1081345, 4325380, 17301520, 22020096]
def s5Fact : Nat × List Nat × Nat × Nat := (s5Mask, s5Words, 6, s5Goal)
def s5Cuts : List (Nat × List Nat × Nat × Nat) := []
def s5Links := dagLookupLinks 0x212184060e183820e0838208380120007f85fc17f01fc07e09f807c8df207c05f007c01f007a8dd4b7501d217481d01728dca07205c806cadb206c05ae16b81ae06b05a446901a216805a0068019e1622d86161058025f857e05f057c05e856e65b816c15b016c05b016a15a8168153394c053014825185460500d3e14f053c04d8d3414c853204c053004c0130046ad1a0468116245811604489120448112043890e043810a23e24f803d08f403c84f013b08ec03a84e813a00e803908e023800de13704c2d3080c203004be12f80bc12d10b212c80b012c00ae12b80ae02b04aa12a8094b2500921248092024809202214861218084121008402084820200466d19806411900640188460117845a216045611488501140050013844e013804c113004c012843e60f803c10f003c00838010 0x154038a9010540082aa4d152050a801c56e202b0cd156650a701c52b1a10989144638a101c51c9a2818c13e6689d6344cb10184c51220103092c3031026cca934652983284118f178c75066288f02a16014a40021220384731c23314250ca1260209101c16c962598a496c409532a491929d0c788a63a75314480150c80a51e0108d3284480e224ca1192608b634451942200a10c0387001c0e8140824b10ac4c5f6204219520cc78c463a82314378150700a50203a730083b1941e4070f06507e01c3c18c0bcc70f20207a6203b18e9e0c689262872011380041d98a0e46507001c0f4961fd8a4fac4c486203e1951ecca4ee6507531e2698e9d0c50e6054220293880e9bc020dac506c028213121ae4c0d4650690283098e100070cc6383f0283280e034070c6c486132801c9619d8a4c8c4c626203018f17cc74bc6283e02a00814974074880105b31c2d00e160c70ae0382f31420004034c508e010556202a18f14cc74a4638463142880f1400749e0383f00821312124c70866384331825312124ca08e020463242198e01c07084c4806028200080fcc6005258596262b3129398909ac404c3292598f120c748a6284402a080149040747c0103b3281c00e0e0040786683a3241c98e0dc0a04a63834328059940bcc705c6301892c14b150598a454c403532a1998d0c8c506203c30012168088b00204a638266200d18e894c503e03a1d0080d31407cca03e6501d01c0bc960a98a832c52296201419509cca4486502331e1118a0840a4400241e0110e004068ca016038040280500e050c7012050080280380e0458900c038090180680e0280400e6300c6200598a010074120340801203004010ca0332581862a0bb148598802a652133260918f040c501e0540e0290281400c04804022010085301fa900f93c07a9c03b4b81d2380e50e06e800363701a9a00bcb805c3d02d1b00f8ac06c3602e0000f 14 5 12 8 1 5
def s5Data := fun i => decodeNode 8 20 0xc40a7334a7328a7934a8028a801ca801ca703f00634a503e009349f31ca101ca16309f3349f03d006349d03b0032a9832998620993289803a006298f32a8f32893010933258f01c9102a8f0088f039003288d93088634883288832889028880370001c866268132a8131e813148101d81036006296f01c7e6266f32a6f3296f620780107931a783286f6287631e6f3146f02a6f3287201d6f01c700086f035006286c0286c93069328690286902f006295d31c6501c656265d624636205d3286131e5d31d5d3145d01d5d02e0031c5a01c5a6263e31c5701c576253e6204f31e4f31d4f31c4f01e4f01d4f01c4f6243e6203e3293e31e3e624493284931d3e01047324463143e02a3e31c436244201d3e010403183f0083e02d00334373283b3243731c37010380283701f0032a2c3283431a2c3142c01e2c0122c31c2f3182e0112c0082c01b0062a1c6201c32a1c3291c62025314253281c31e1c3141c0291c0121c3281f0111c01c1d0081c017003281a92c0162a0162901620013290131c143260131e01624113140102a010290101c0d62006314060100a01a06012063180700806028013280401201011010080100f00 i
def s5States := dagTrace s5Mask s5Words 5 s5Data
def s5Moves := @dagMoves 25 []
theorem s5Autos : DagMovesOK s5Mask s5Goal 25 s5Moves :=
  @dagMovesOfCheck 25 s5Mask s5Goal [] rfl
def s5Cut := dagKnownCloses s5Goal s5Cuts
def s5Tags := dagTraceTags s5Mask 20 (dagTagBases s5Words 0xff000000f0f000f0ff0000f00000ff 0x88888ccccc22222111116666611111 20) 5 s5Data
def s5Check := dagCheckNode s5Mask s5Goal none s5Cut 174 s5States s5Moves s5Links (0xc05826160885800160c05026140885000140c03c260f0883c000f0c01026040881000040c0082602088080002,20) s5Tags
def s5Root (token : Nat) : Bool :=
  let state := rootState s5Words 5 token
  !dagAllowedRoot [] state.2.1 || dagLocal s5Mask s5Goal none s5Cut state ||
    dagRef 174 s5States s5Moves s5Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5RootsCheckBlock0 : treeBlock 0 32 s5Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5RootsCheckBlock32 : treeBlock 32 32 s5Root = true := by decide +kernel
theorem s5RootsCheck : treeBlock 0 64 s5Root = true := (@treeBlock_merge 0 32 32 s5Root s5RootsCheckBlock0 s5RootsCheckBlock32)

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5NodesBlock0 : treeBlock 0 8 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5NodesBlock8 : treeBlock 8 8 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5NodesBlock16 : treeBlock 16 8 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5NodesBlock24 : treeBlock 24 8 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5NodesBlock32 : treeBlock 32 8 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5NodesBlock40 : treeBlock 40 8 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5NodesBlock48 : treeBlock 48 8 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5NodesBlock56 : treeBlock 56 8 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5NodesBlock64 : treeBlock 64 8 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5NodesBlock72 : treeBlock 72 8 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5NodesBlock80 : treeBlock 80 8 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5NodesBlock88 : treeBlock 88 8 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5NodesBlock96 : treeBlock 96 8 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5NodesBlock104 : treeBlock 104 8 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5NodesBlock112 : treeBlock 112 8 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5NodesBlock120 : treeBlock 120 8 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5NodesBlock128 : treeBlock 128 8 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5NodesBlock136 : treeBlock 136 8 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5NodesBlock144 : treeBlock 144 8 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5NodesBlock152 : treeBlock 152 8 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5NodesBlock160 : treeBlock 160 8 s5Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5NodesBlock168 : treeBlock 168 6 s5Check = true := by decide +kernel
theorem s5Nodes : treeBlock 0 174 s5Check = true := (@treeBlock_merge 0 88 86 s5Check (@treeBlock_merge 0 40 48 s5Check (@treeBlock_merge 0 16 24 s5Check (@treeBlock_merge 0 8 8 s5Check s5NodesBlock0 s5NodesBlock8) (@treeBlock_merge 16 8 16 s5Check s5NodesBlock16 (@treeBlock_merge 24 8 8 s5Check s5NodesBlock24 s5NodesBlock32))) (@treeBlock_merge 40 24 24 s5Check (@treeBlock_merge 40 8 16 s5Check s5NodesBlock40 (@treeBlock_merge 48 8 8 s5Check s5NodesBlock48 s5NodesBlock56)) (@treeBlock_merge 64 8 16 s5Check s5NodesBlock64 (@treeBlock_merge 72 8 8 s5Check s5NodesBlock72 s5NodesBlock80)))) (@treeBlock_merge 88 40 46 s5Check (@treeBlock_merge 88 16 24 s5Check (@treeBlock_merge 88 8 8 s5Check s5NodesBlock88 s5NodesBlock96) (@treeBlock_merge 104 8 16 s5Check s5NodesBlock104 (@treeBlock_merge 112 8 8 s5Check s5NodesBlock112 s5NodesBlock120))) (@treeBlock_merge 128 24 22 s5Check (@treeBlock_merge 128 8 16 s5Check s5NodesBlock128 (@treeBlock_merge 136 8 8 s5Check s5NodesBlock136 s5NodesBlock144)) (@treeBlock_merge 152 8 14 s5Check s5NodesBlock152 (@treeBlock_merge 160 8 6 s5Check s5NodesBlock160 s5NodesBlock168)))))

theorem s5Roots : dagCheckRoots s5Mask s5Goal none s5Cut []
    (dagRef 174 s5States s5Moves s5Links 0) s5Words 5 = true := s5RootsCheck
theorem s5Known : Known s5Cuts := show Known [] from fun _ h => False.elim (List.not_mem_nil h)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Stock : Lower s5Mask s5Words s5Goal 6 := by
  apply lowerDag _ _ _ _ s5Autos _ _ _ s5Known _ s5Roots s5Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s5Words; decide +kernel
  · decide +kernel
  · simp only [s5Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    exact False.elim h


def s6Mask : Nat := 14057485
def s6Goal : Nat := 5537796
def s6Words : List Nat := [13, 425984, 1081345, 4325380, 8650760, 13631488]
def s6Fact : Nat × List Nat × Nat × Nat := (s6Mask, s6Words, 6, s6Goal)
def s6Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17c52b61cc10139ac5a928398b223c31 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6Words s6Goal 6 := by
  apply lowerRelabelMasked s6Rows s5Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s7Mask : Nat := 11894795
def s7Goal : Nat := 3440642
def s7Words : List Nat := [11, 360448, 1081345, 2162690, 8650760, 11534336]
def s7Fact : Nat × List Nat × Nat × Nat := (s7Mask, s7Words, 6, s7Goal)
def s7Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17c52d51cc110b9ac5a928398b223c50 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7Words s7Goal 6 := by
  apply lowerRelabelMasked s7Rows s5Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s8Mask : Nat := 16220175
def s8Goal : Nat := 7634950
def s8Words : List Nat := [15, 491520, 1081345, 2162690, 4325380, 8650760, 15728640]
def s8Fact : Nat × List Nat × Nat × Nat := (s8Mask, s8Words, 7, s8Goal)
def s8Cuts : List (Nat × List Nat × Nat × Nat) := [s6Fact, s7Fact]
def s8Links := dagLookupLinks 0x1860b0c06161c2078387060e044c08181030205eadbd417a06f11de01bc017786eb25d60ba83738ee705cc1b9817302e415c80b901710ae205c40b8057002df0dbe0b7076d86da0db40b6436b0ed605ac0b5056986d115a01b4016786cd1565bac815886ae1d582aac35582a155420a8034e8e9d05381a6474c829145201a38546868d05181a0d34182820cfe39f833f027c14f809e473b8a760ce829cc339826d34c0d97c32e8a5d04b8196472c825904b2096412c065804ae1935526064c0496192c12506490c92092412406432c72a8e411c8239046c38d81198e33046608c0717862e0c5a189131202230c46088c10f921e0c3c087810e861a1c34085c70b061414204838507020d0c1a08303048e080bdf97b82f58de81bc847884f085e00bba3760aeb09ce439a17340e681cd039a07112e201c4037696ec0dc0db70b6c16d04da01b4036236c02d231a4034616882ce959d0338166c2cd059a0332165c4cb818f431e063c0c68985430436080c085800afa35f02be017b0af605d0eba01730ae605cc0b9817302e225c40b881700ae005bc2b3a1660aca15848af895e0ab635682ac09570aae05582aa095022a005400a6114a129025200a385460a8a150869e953d027624e829d013a027404e809c0938027004e00982117ca2e045068a010c4216141c883810609f8a3ec2782cef09dc13b807608e729ce039c07380df41bc136886c84d901b0136006a8cd501a6234c06904d011a0033c26780ce099c0324a6404c70976c2e825c84b6196a12d405a04b3096602cc055a0ab015412a425480a8095002a005384a70146428c05180a30146028824bac97012e025444a04940120423c247808e091c022c645808a091212240438885110a020c440887d20f811e843c847808f001e003c007708ee01d823b007508de61bc037046c10d801ac235805e68bc017422e045b08b4116042c005800ae115c02b045410a8014c229805208a40148029005200a02140025184a0092112021fa43f007e00f821f003d087a00f021e003b086870d00198433006600c8217102e005a10ac415802a085400a42148028084a309400ea004c8004 0x64d8d17d028648ca1916346818a19f0286658d0b0328610c71813181b00c17301866a4b1936296658819832a604c998a31e61cc68d53145cc0997c01e574049010114940218f32863a4d196634654c717b01c648071939346458c18931c5e80718f31c6398c18331c5d40718c934628cd18931c61d8d18631c610cd1833282d8ca181634600cd17f3285ecca17b3285ed8a17d6345f0cd17a31c5e00d17701c464c911a6305d4ca17201c5c8ca1736345c40a035c386864d59e9316764b19c63666d8d5976346518c59062a6358a58b6202bccd811335620ca985326608c797e31a350c51100361dc0d57902a5d80997401e5c00696c012430045240085b80715d6345b4c6012034514cd15c3280bc0616a92c5918816932a468c954331e524c75293140400a52301d34c02142010504ca16731c598071403285924d1636304fcca03492c5858955b32a558c95273142b80a80f029348020ac0282acca0220280bcc90aa01c57a4b15d620514ca55c31d56cc50ad01e494074a901c3440213c01c4ed8a1593285600414d0104658a15001054d881313143400202f3244e0c700501c4dcca1500284d8ca14d620214c514801e4e80753501c4c00215692c51d8a9396294d18a12f620554ca954329548ca15131453c0494e011530040cf00846d8a11b624464c914801052a4c14963451ccc142010500c903292c5158a94462550cca5413264fcc50a802a0300a522011338021193184f00413a0100b8c60810084e0c51370124d8045350103340203192c4f58953b3264e4c95343244b8c50a702a0280a518011330020223284c4c71300104ca4d12f3304b8c702f6204a0c50cb0080898a0243184a18a03092c4b18a92b6294a98a12932949cc50a602a0240a4ca008494ca01093448d8d12231c4800611e0104780712032847c0d11d01c4658a11b32802004005010464c90040284698c11832800c0d11600c4540a11301c45404113010458c71140344480a0020285b24b41d92c5ad8ad6862959589d626215818815f32b568ca95732752cc954631f4f8c793331d4b4c55263144900aca502a0040a52101f47006d1701344403d100093240202001c2d8ca10e31c07c0a101634434c601e034429890ea334400ca0d30283a4ca10801c2d98a0e801c4218a0f702839c0710a9343d8cd0e6328424c710701c3d4cd0e53280724b0ff32a3f0ca4f332835cc50d202a1d80a4ae0083c0c910292c405880ea329400c74f63193fcc50d101e354074ad0083f64b0fc6203b0c78e331d378c50750292ec044b800d2b0020f46202d8c50ab0083a4c60e831c3a58a0f70103d1880b63142a80204b0183e9884f96203e0c7cf631b3d4c54f33143c807cb801b32004cc500f2c0024a90083400a0e231c3c18d0e16283bcca0cf0343b8040ec3343a4c60e80103a0c70e962839c0401b92c3a98a8e6326394c50ce02a1d00a4c70112a0020cd0283880401a92c38cca4e1326370c50cc02a1cc0a4ba01129c020b6328374c7085028204070dd62437e4c0de334370c70cb01c3640701892c3698a8d862535cc50ca02a1c80a4a6008354ca0cd31c340070cd01832cc701e62034cc74d2314344078cf019338048cc011328020c400c18c0a0c833431cc706203430c060c431c3000a0bf01c310ca0c20282f8040bf01c300ca0c201c2fc040bf01c300ca0be01c3158d0c33283040d0bd01c1d58d0bb3342e8ca0b700c12cca0b401c12cca0b301c2d8ca04101c104070b43281000a0b30102e18d04a3342dcc70b50342c80a0b03280080a0aa01c2acc50aa008049880ae3142b4078ac01d2a4070a801229c044a60084324b41392c42d8ad066274158850462040ccacfe32a3ecca4f13283b4c9ceb31f390c78e031d36cc54d63143500acc902a1c40a4c601f2f006cb90132c403caf0092940209d6341b40d0a302424d8808631e1d8c50a1026154068340120700440f0081a80a08331c27c0c0690281500604601c2758808f31d1d0c509c0261ac0787001d19c0703201206c0440c0081fcc7098620208c788831d1f8c70733142680985d01d14c068310120680440a0082580a051018258c707d0102618a0973301f0c709503414006093620248c98723142440a86601e0c0048180110240202d01c23d8a08d3240b00d065028230c708c3282358d08b328228040886341b009081010200c708502813c0308101c200c507f01a05c0444f00e010020520181f40a08692c2118808332a208ca47e3281f0c506402a0580744e01a1700444e00e00c0204d0180bc0607a334130090790100780404b00c18c040766201d4ca47431e1ccc74723141880784a00e008020706281a0ca06a0281a98904631a1a0c502d01118c020630101ba4b06d6201b0c946b31e1a4c746731c198c502c029194074640121880206002817c0701731c1758d016328170c705a0181640a05901c168ca05803415c0704601c13cc704501c148040513241100704f32810c0a02e01c0f80404d3281080a03d01c0bc0404101012cca04001c118c703b0101140602e01c10407047620118c784431410c0484200d1000203e01c0bcc603d0180ec0a05592c1518a8536291418804e31e130c644a3141240a8480290fc0a03c0120e8044390080dcca03662409cc602e01c0ccc902d31c0b80702e3180bcc902d31c0ac0a029028090c502000809d8801f3140980782501d08c070220080800401f00c0d24b03262a0c58a4306200b0ca82a31a0a0c64213180780201731c064c9017328054ca01c92c06d8a81a6290618801631e050c64120080480400701002d8a00e328018070080100140400b3240100400501c01c07005018020c90060240100701062903d8800d325030c780a31d024c5003012008020a292d2824b09e62b26d8a89962925188490620238cac8932721cc7c7b31e1e0c6c773151c4c506f02b1840a85e02716c07c5601b0e00683501307404813011044024010085bc19d0f06629019400027 15 5 12 9 1 5
def s8Data := fun i => decodeNode 9 21 0x24d6e0c519f028cfc98dc24b2e0c6d70635b84966618833065598634b831a654c732ac6370934c880e6498c322c557031cc7b186398a6e12698c620b819a624c731265570634c318e618c9ae066983328c198f5c18d2fe6697f328bf98d5c18d2f46697a628bd98e5e80aae00697701cbb8135c0ca2ea03d70634b89945c80a2e2035700670000e5b8c62db25b1062b884965a4caad2c531031cb300e59989e2126963630b1b10c41896c2c411032b8849656d882b663b5b314ad995440ca2b00215832788496530caa986534c620a9994530c529805150012a6008d318829a0214c3258849851d8d28e02148330a398fc418aa7ec4b3f3299f808508c9a7e649403149f98f441896680213c3269a0084e8c9668629350129a808cd40426a6493431d8849a4b8c7260021303309718e4b8c5620c552762993b1449cca64ec51283149398a440ca24a057106349118e48807e206511d0348e80e4780723a037103288db18460c9232651180138818e4480422a069120108981444803e20013100660018e438c621b25aa562b52c9a41cc720ec510801c83b13a958854ac40a532b52c963fd881fe63aff3147f9952964b1f8c40fc32952b10bc9881e463ef20107b98dbc8c55e4c40f43147900fbc8ca14ac68ee328770083b8c9d4a668ec31f52b153958a1ce638e801073993394c51ca63ca532970808388c99c263aa59306e19a371891ba638dc31552b1535c071b2c4ad73146b98a294ca1aa056a531d6518a32807994038d0019650093280619a022ca31c658043280a94a668c731c6380fa958d17a650c43285e80e3080d17a650be01c5f80e2f80717a036a53345d1942e804d4ac68b231c591942d80d164650b3010598142c803d4a650b00095298a2980794c03aa6314550042a80714c024a6011530042980214a0ca0002451c9680409943258010304fb158058813804c9c62a008132698a402c50953304a98e2580d12ac4201620489932440a922c4001628479958058d1146508c32845008228c9c02c688831f00c961f00a10ac407c32a3e1949f0071026287f01a3f9941f00a0fa6287c31e0099a1e4040f26360131500b101c8ca4e463c7231d3918a1c8c5002c507002b00c96189880c464a6231e313121a8c74c46286831c3118a188074c402462010318041880a8020505f01c2f8138058d0b86385c01f0099415c070b20685701c2b80d8064b072c54396291c808148c90a2c40393282798f0e4ca09a632393282598a0e40a872052396202018f1000608a628400122000690007082010400281c80e0f80607a024390281d8088e402072034013281bb120d804c032581e32419b150798a43cc401e3241698c0b8c705a6541e0281598d0780a0526321e6201100f088074446282401c11004088c603c0202000c0f804078048032581462a0a314850c9032c40143280b98f050ca02a632140110080804802402c520262001194038c940463c023240598e808c50046480401c038120100600a03804012010040080200204e00 i
def s8States := dagTrace s8Mask s8Words 6 s8Data
def s8Moves := @dagMoves 25 []
theorem s8Autos : DagMovesOK s8Mask s8Goal 25 s8Moves :=
  @dagMovesOfCheck 25 s8Mask s8Goal [] rfl
def s8Cut := dagKnownCloses s8Goal s8Cuts
def s8Tags := dagTraceTags s8Mask 35 (dagTagBases s8Words 0x1fffc000000007c0007c00003e007c00003e007c1f0000007fe000000003ff 0x10842108425294a5292108421082108421081084210858c6318c60c6318c63 35) 6 s8Data
def s8Check := dagCheckNode s8Mask s8Goal none s8Cut 418 s8States s8Moves s8Links (0x2e160885820160185800160b8542215080540615000542e140885020140185000140b8482212080480612000482e0f0883c200f0183c000f0b8082202080080602000082e01088042001018040001,35) s8Tags
def s8Root (token : Nat) : Bool :=
  let state := rootState s8Words 6 token
  !dagAllowedRoot [] state.2.1 || dagLocal s8Mask s8Goal none s8Cut state ||
    dagRef 418 s8States s8Moves s8Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8RootsCheckBlock0 : treeBlock 0 32 s8Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8RootsCheckBlock32 : treeBlock 32 32 s8Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8RootsCheckBlock64 : treeBlock 64 32 s8Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8RootsCheckBlock96 : treeBlock 96 32 s8Root = true := by decide +kernel
theorem s8RootsCheck : treeBlock 0 128 s8Root = true := (@treeBlock_merge 0 64 64 s8Root (@treeBlock_merge 0 32 32 s8Root s8RootsCheckBlock0 s8RootsCheckBlock32) (@treeBlock_merge 64 32 32 s8Root s8RootsCheckBlock64 s8RootsCheckBlock96))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock0 : treeBlock 0 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock8 : treeBlock 8 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock16 : treeBlock 16 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock24 : treeBlock 24 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock32 : treeBlock 32 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock40 : treeBlock 40 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock48 : treeBlock 48 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock56 : treeBlock 56 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock64 : treeBlock 64 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock72 : treeBlock 72 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock80 : treeBlock 80 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock88 : treeBlock 88 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock96 : treeBlock 96 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock104 : treeBlock 104 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock112 : treeBlock 112 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock120 : treeBlock 120 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock128 : treeBlock 128 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock136 : treeBlock 136 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock144 : treeBlock 144 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock152 : treeBlock 152 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock160 : treeBlock 160 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock168 : treeBlock 168 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock176 : treeBlock 176 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock184 : treeBlock 184 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock192 : treeBlock 192 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock200 : treeBlock 200 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock208 : treeBlock 208 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock216 : treeBlock 216 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock224 : treeBlock 224 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock232 : treeBlock 232 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock240 : treeBlock 240 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock248 : treeBlock 248 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock256 : treeBlock 256 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock264 : treeBlock 264 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock272 : treeBlock 272 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock280 : treeBlock 280 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock288 : treeBlock 288 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock296 : treeBlock 296 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock304 : treeBlock 304 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock312 : treeBlock 312 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock320 : treeBlock 320 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock328 : treeBlock 328 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock336 : treeBlock 336 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock344 : treeBlock 344 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock352 : treeBlock 352 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock360 : treeBlock 360 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock368 : treeBlock 368 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock376 : treeBlock 376 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock384 : treeBlock 384 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock392 : treeBlock 392 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock400 : treeBlock 400 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock408 : treeBlock 408 8 s8Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8NodesBlock416 : treeBlock 416 2 s8Check = true := by decide +kernel
theorem s8Nodes : treeBlock 0 418 s8Check = true := (@treeBlock_merge 0 208 210 s8Check (@treeBlock_merge 0 104 104 s8Check (@treeBlock_merge 0 48 56 s8Check (@treeBlock_merge 0 24 24 s8Check (@treeBlock_merge 0 8 16 s8Check s8NodesBlock0 (@treeBlock_merge 8 8 8 s8Check s8NodesBlock8 s8NodesBlock16)) (@treeBlock_merge 24 8 16 s8Check s8NodesBlock24 (@treeBlock_merge 32 8 8 s8Check s8NodesBlock32 s8NodesBlock40))) (@treeBlock_merge 48 24 32 s8Check (@treeBlock_merge 48 8 16 s8Check s8NodesBlock48 (@treeBlock_merge 56 8 8 s8Check s8NodesBlock56 s8NodesBlock64)) (@treeBlock_merge 72 16 16 s8Check (@treeBlock_merge 72 8 8 s8Check s8NodesBlock72 s8NodesBlock80) (@treeBlock_merge 88 8 8 s8Check s8NodesBlock88 s8NodesBlock96)))) (@treeBlock_merge 104 48 56 s8Check (@treeBlock_merge 104 24 24 s8Check (@treeBlock_merge 104 8 16 s8Check s8NodesBlock104 (@treeBlock_merge 112 8 8 s8Check s8NodesBlock112 s8NodesBlock120)) (@treeBlock_merge 128 8 16 s8Check s8NodesBlock128 (@treeBlock_merge 136 8 8 s8Check s8NodesBlock136 s8NodesBlock144))) (@treeBlock_merge 152 24 32 s8Check (@treeBlock_merge 152 8 16 s8Check s8NodesBlock152 (@treeBlock_merge 160 8 8 s8Check s8NodesBlock160 s8NodesBlock168)) (@treeBlock_merge 176 16 16 s8Check (@treeBlock_merge 176 8 8 s8Check s8NodesBlock176 s8NodesBlock184) (@treeBlock_merge 192 8 8 s8Check s8NodesBlock192 s8NodesBlock200))))) (@treeBlock_merge 208 104 106 s8Check (@treeBlock_merge 208 48 56 s8Check (@treeBlock_merge 208 24 24 s8Check (@treeBlock_merge 208 8 16 s8Check s8NodesBlock208 (@treeBlock_merge 216 8 8 s8Check s8NodesBlock216 s8NodesBlock224)) (@treeBlock_merge 232 8 16 s8Check s8NodesBlock232 (@treeBlock_merge 240 8 8 s8Check s8NodesBlock240 s8NodesBlock248))) (@treeBlock_merge 256 24 32 s8Check (@treeBlock_merge 256 8 16 s8Check s8NodesBlock256 (@treeBlock_merge 264 8 8 s8Check s8NodesBlock264 s8NodesBlock272)) (@treeBlock_merge 280 16 16 s8Check (@treeBlock_merge 280 8 8 s8Check s8NodesBlock280 s8NodesBlock288) (@treeBlock_merge 296 8 8 s8Check s8NodesBlock296 s8NodesBlock304)))) (@treeBlock_merge 312 56 50 s8Check (@treeBlock_merge 312 24 32 s8Check (@treeBlock_merge 312 8 16 s8Check s8NodesBlock312 (@treeBlock_merge 320 8 8 s8Check s8NodesBlock320 s8NodesBlock328)) (@treeBlock_merge 336 16 16 s8Check (@treeBlock_merge 336 8 8 s8Check s8NodesBlock336 s8NodesBlock344) (@treeBlock_merge 352 8 8 s8Check s8NodesBlock352 s8NodesBlock360))) (@treeBlock_merge 368 24 26 s8Check (@treeBlock_merge 368 8 16 s8Check s8NodesBlock368 (@treeBlock_merge 376 8 8 s8Check s8NodesBlock376 s8NodesBlock384)) (@treeBlock_merge 392 16 10 s8Check (@treeBlock_merge 392 8 8 s8Check s8NodesBlock392 s8NodesBlock400) (@treeBlock_merge 408 8 2 s8Check s8NodesBlock408 s8NodesBlock416))))))

theorem s8Roots : dagCheckRoots s8Mask s8Goal none s8Cut []
    (dagRef 418 s8States s8Moves s8Links 0) s8Words 6 = true := s8RootsCheck
theorem s8Known : Known s8Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s7Stock) s6Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8Words s8Goal 7 := by
  apply lowerDag _ _ _ _ s8Autos _ _ _ s8Known _ s8Roots s8Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s8Words; decide +kernel
  · decide +kernel
  · simp only [s8Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s9Mask : Nat := 33521695
def s9Goal : Nat := 7634966
def s9Words : List Nat := [31, 1015808, 1081345, 2162690, 4325380, 8650760, 17301520, 32505856]
def s9Fact : Nat × List Nat × Nat × Nat := (s9Mask, s9Words, 8, s9Goal)
def s9Cuts : List (Nat × List Nat × Nat × Nat) := [s3Fact, s4Fact, s8Fact]
def s9Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s9Data := fun i => decodeNode 1 2 0x0 i
def s9States := dagTrace s9Mask s9Words 7 s9Data
def s9Moves := @dagMoves 25 []
theorem s9Autos : DagMovesOK s9Mask s9Goal 25 s9Moves :=
  @dagMovesOfCheck 25 s9Mask s9Goal [] rfl
def s9Cut := dagKnownCloses s9Goal s9Cuts
def s9Tags := dagTraceTags s9Mask 56 (dagTagBases s9Words 0xfffff800000000000000001fc000000007f0000000fe000000003f8001fc000000007f0003f80fe00000000007ffe00000000000001fffff 0xc183060c183060a142850a142850448912244891221020408102040808102040810204020408102040813870e1c3870e1c060c183060c183 56) 7 s9Data
def s9Check := dagCheckNode s9Mask s9Goal none s9Cut 0 s9States s9Moves s9Links (0xc0582e160985822160805806160005830150b85426150885420150185400150c0502e140985022140805006140005030120b84826120884820120184800120c03c2e0f0983c220f0803c060f0003c30040b81026040881020040181000040c0082e020980822020800806020000830010b8042601088042001018040001,56) s9Tags
def s9Root (token : Nat) : Bool :=
  let state := rootState s9Words 7 token
  !dagAllowedRoot [] state.2.1 || dagLocal s9Mask s9Goal none s9Cut state ||
    dagRef 0 s9States s9Moves s9Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9RootsCheckBlock0 : treeBlock 0 32 s9Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9RootsCheckBlock32 : treeBlock 32 32 s9Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9RootsCheckBlock64 : treeBlock 64 32 s9Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9RootsCheckBlock96 : treeBlock 96 32 s9Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9RootsCheckBlock128 : treeBlock 128 32 s9Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9RootsCheckBlock160 : treeBlock 160 32 s9Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9RootsCheckBlock192 : treeBlock 192 32 s9Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9RootsCheckBlock224 : treeBlock 224 32 s9Root = true := by decide +kernel
theorem s9RootsCheck : treeBlock 0 256 s9Root = true := (@treeBlock_merge 0 128 128 s9Root (@treeBlock_merge 0 64 64 s9Root (@treeBlock_merge 0 32 32 s9Root s9RootsCheckBlock0 s9RootsCheckBlock32) (@treeBlock_merge 64 32 32 s9Root s9RootsCheckBlock64 s9RootsCheckBlock96)) (@treeBlock_merge 128 64 64 s9Root (@treeBlock_merge 128 32 32 s9Root s9RootsCheckBlock128 s9RootsCheckBlock160) (@treeBlock_merge 192 32 32 s9Root s9RootsCheckBlock192 s9RootsCheckBlock224)))

theorem s9Nodes : treeBlock 0 0 s9Check = true := rfl

theorem s9Roots : dagCheckRoots s9Mask s9Goal none s9Cut []
    (dagRef 0 s9States s9Moves s9Links 0) s9Words 7 = true := s9RootsCheck
theorem s9Known : Known s9Cuts := extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s8Stock) s4Stock) s3Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9Words s9Goal 8 := by
  apply lowerDag _ _ _ _ s9Autos _ _ _ s9Known _ s9Roots s9Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s9Words; decide +kernel
  · decide +kernel
  · simp only [s9Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl <;> decide +kernel


def s10Mask : Nat := 32537631
def s10Goal : Nat := 7349270
def s10Words : List Nat := [31, 31744, 1049601, 2099202, 4198404, 8396808, 16793616, 32505856]
def s10Fact : Nat × List Nat × Nat × Nat := (s10Mask, s10Words, 8, s10Goal)
def s10Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab47358b54e5183d28398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10Words s10Goal 8 := by
  apply lowerRelabelMasked s10Rows s9Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s11Mask : Nat := 30438429
def s11Goal : Nat := 5252116
def s11Words : List Nat := [29, 29696, 1049601, 4198404, 8396808, 16793616, 30408704]
def s11Fact : Nat × List Nat × Nat × Nat := (s11Mask, s11Words, 7, s11Goal)
def s11Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab47359354a307ad28398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11Words s11Goal 7 := by
  apply lowerRelabelMasked s11Rows s3Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s12Mask : Nat := 29388828
def s12Goal : Nat := 4202516
def s12Words : List Nat := [28, 28672, 4198404, 8396808, 16793616, 29360128]
def s12Fact : Nat × List Nat × Nat × Nat := (s12Mask, s12Words, 6, s12Goal)
def s12Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0xe636b4c5af39460f5a8821a50731420 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12Words s12Goal 6 := by
  apply lowerRelabelMasked s12Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s13Mask : Nat := 30306332
def s13Goal : Nat := 4464660
def s13Words : List Nat := [28, 28672, 917504, 4329476, 8658952, 17317904, 29360128]
def s13Fact : Nat × List Nat × Nat × Nat := (s13Mask, s13Words, 7, s13Goal)
def s13Cuts : List (Nat × List Nat × Nat × Nat) := [s1Fact, s12Fact]
def s13Links := dagLookupLinks 0x187030d0e124c20384030805f6dbe837d02f71dee0bd457a82f40de80bc47778aee0ddc0bb43758aeb05d41ba817486e61dc44b8436f8ade0dbc0b7816e86da1db40b6816c0ad805b00b5856a86d40da80b4c3680ed005a00b3856702cd0d65bac81578eaf055e0ab0751a6a20d402a5d34b069605263a407470a8c15161a2c1429a840d042a08141028204fe39c9b38867104e019b4734926714ce099833302650cc4398813086600cbe197c12f065b1cb6096832d02590cb2096032b865704ae0958328964f148aa91411daa3b047608e451c0638046a38d031a02330c6228c4113aa260c4c089811286221c44088810f121d0c3a087030e02191c30186010b86170428384c309061204221844108060843df97b06f48de80bd0079c2f01ddf0bbe077c0eb25d6039a97340e50dc90b9016f18de01bb0b7416d4ada81b40b6236b86d701aa235026984d285a40b4616806cd959b033416680cc85990332065c4c7a18f031a26340c6818d031a06286c12182030216002bf857f02fe05f44be817d02f815f00ba217402e805b10b5856b02d6059c8b2896312c415804b0015f0abc15742ae815c0ab23550aa985520a9c45304a585481a8e15144a205440286150449e913d027a04ec49d813b027604ec09c8939027204e02982117ca2c1450487950f021e041d08289040a04240428004f461e613c82778cee09dc03b4272a0e501c2438027000e001be137066e00da11b0235846a08d0219e133446680cc0994232426480c90190131c26380c6098c031426280c4098802f8c58b4b1016012bc25780af015c12b805684ad015a02b405680ab114a629405204a30934926804c84980930025c2481c90011e123c047048a211212240440485190a021403ea07d00f811ec23b907700ec11d423a807500e811bca37806f00dc11b4236806c08d801b0035846a08d401a4233885c58b6116822c845710ae015c026a84c0890411c2238046088c010c6218042088401080208440087e10f441e043c007610ec01d803b007600e821d0036206c00ad615802b005220a40148029004c30980130026004c00980130025084a009400ea004c8004 0x684cd19762865589020330640c90e46286764b19c62a655898ec620640c995531e3e4c754a3146180a57f01d5f0065790115c40218c0286698a18b0346640a1976286280a0c56286564d19462864c0712f6306240a18f01063d8a1909346380418c31c4b0c918b624628ca18902861a4d1840245f8071780105dc041869345d8041820106080a18433460c0d18101c5fe4d17e0345f24d17b0345dc0a1776285dd8a1799345e00d1760285d00d1730285c58a1a0c3867e4d99e93566e4d1989321ba4b1966366498c8e362a15d8a4eb620644cd98d332520ca894329548c78f631d524c518803661c0d5850296000957d01d5e8065750115c80357000858a4c16e32850c0d01f6203a8c51160081b64b0e262a1598a4e96205b0ca96b3295a8ca131029454020e131c37d8a06832859e4b155620380c794a31d378c70e83144d00a53301d44c0213f028594c713e0345900715e6281a0ca15902807d8913d0284f00a15c0104ec0a15e620270c514101e5180753a01c4480203701c4b18a15c0105658815831439c0216292c5858816031e57cc755d31c398c514002a5140a53902856c0795a01d55c0711100807d8915401c5564d153630160ca12f630540c905031c4e00a14f31c5340414f328534ca150634538ca14c0105298d04f31c4b40714631c51d8c1456244ac0712c3185040413f01005cc60440084f4c513c0124ec0453a0103500212c3240d804143620508c994031a4f8c65393180ecc513801d3480483501134c021346294d98983062033cc782e31d340c512a01d4a006923012464021349344cd8d06832814cc712c0284b40701f6240dc0412d3244b0c613192c4c18a52f6264b98804e31d32cc512b02a4a80a522012460021260104980a12833449c0d12501c1398a1230344880a12000c47c0a11f010480c711e0344740a11a028468c911b6304640a11801c194c611601c29c041120104558811432644cc751131a010c50a6012008044a80085b64b56992c5a18ad6662958d89d566265498845f620544cad4b327524c7cdd31e134c7548315394c514402b4dc0a9350294c807d2901d49006d2101347003d17009440020c5328270c70da02841a4d10e3243640d0ea31c42cca05d92c3a58a8936293898810c32a428c94ad0083f58910792c419880923293d4c74f3319384c50d801e370074ac0084124b0f96203a0c78ec31d380c50cd029330074c90192ac020df620314c50aa00820cc60c701840988501620400c7cf331b390c54de3143fc07cc901b2f404cba00f2c0024a900835c0a0e701c3f64d0e63283f0c70d60343ec0706201c3158a0613283e0070f99343dd8c0603282498d0f56283c8c90d502820d8a0f001020d8a0ef0103158a07531c1d4c70f06283bcca07431c3ce4d0f26342098a0f13283b8040ec6343a8c70d402839c040e992c3a0ca4e6326180c50d302a3400a4cb0112a0020e463413cc70df620314c50a700838a4b0e132a380ca4de328160c50d202a33c0a4a60083718a044010368060d401c35c040d4018365880d831e358c6439314354074d3012104044d20083358a42f620340c783331d33cc50c801a2f0048af00831c060cd9343318d0cb31c318060c732830c070c7628308040c101031d8a0c00103158a0c101c304c70c131c30d8a0c2028300070c9934320cd0c63283100d0bf01c2e40301901c2f64d0213282f00d0b800c2e4c70b50282d0070b96282dc0a0b301c2d0c70b56282dc040b40102d0c70b56282cc040ba9342e0c70b60342c80a0b06282bc0a0aa31429c020a701c2b5880ac31e2acc74a931c00cc50a8012020044a60084364b50992c4218ad0562a40d8a4fe6283e989cf6621165880f432b3b4c9ceb31f394c789131d38cc54dd31436c0acd102a3380a4ca01f2f806cbb0132c403cae009294020886242698a0480282664d08763028cc90a231c11c0d09392c1b58a85d629159880a032527cc742301d028020203301140a04401c270c7043028224c609a31c26e4b099620170ca486326240c748631a140c504601e1300744201c0880440900807d89085024210cc09731c2580706031c20cc609392c2498a88232613cc504102a0cc0a4210110200205c6342418a08e3240f80a08c010230ca08e634234ca08b010224c707901c220c907801c0f40707701020407017010200ca01f31c214070760101d4040836281d00408101007d890803241f00407c01c0600a07901805c0407531c1e18807731e1d8c64743140600747300821e4b08662a211894826201fcc787e31d1f4c503c02a1280a47b0121e804472010018020700281be4c06c01c1a80706531418802068620184c506701e1980746401c01402062010184c906d92c1ad8986962518d890603140ec0a83002907807404008178c903a01c16c0705d92c1718a85a625160c503902a0bc0a403008160c705201c144ca05331c0e00a05501c0dc0705201014cc90513180d80705692c1518985032a13cc503502a0b80a44e01d0080201c0100600404c62812ccc04a32406c040480100f40304401010d8803a01d0f40684000e0d80204031c0e8ca03d31c0e8c70370100dc060383180d807047620118c784531d108c70413140fc0983e01d0f00683b0120e4044350080640401801005c07031624058070336200c8c983031e0bcc742e3140b007825012068044140100340201601c078ca02c0340a8060130100a40a02901c0a8ca02803409c070250340640a01c01005c0701f6240580a01502807009017318064c501801a0580481500808e4b02262a08588020326078c781d31406c0a81a0290500a01301e030020110340400a00e3300340a00c010014c600a620024c780831401c0980601a01004803011008020a192d27a4b09d62b2618a8956272518849162023ccac8a3271c4c986e31f17cc785931d15cc544d3141240ac3402a0b40a42b01f09806c240130480440f00f02c024010085bc1e50f0712901a400059 15 5 12 9 1 5
def s13Data := fun i => decodeNode 9 21 0xcd34387170936b849adc24b338c559c934b83146640a33326570628cbb1b5c24d326c519301cc9b195c0cdae12698e628c7808638ccae06398c624c49946240a31206d70035b849a6180a6e066981034c08146080730204b70934bf01a5f8076e12697b034bd80cdc24d2ec06976628bb8145d8046e006973028b9806dc18a2e201170079001945ba4b6206556a329b51945aa4b220c571092cb3b14c40c72c8039646278849655d882ae63d5731dabb10578c72ae0215c01eab80ed5d882b06295801cabb134424d2a603954630a9b10c40cae20c694c328a7994530ca29a0214c3278831a528c7e2062b10630a298e5198928a057106209c1934e004282635380109f98cce0c52740253a0119d0084e8c627003b3802a883134d80a621269336349980fc424b254c532a626953104a8c92586312c02a95014ca80762066925034928144980724a037100349101448804e206391d0108f81a4740a23a01f106308c1924680a230039180098800e4598822264d1131d88808448c6a22011100710019243a4b54a6550a32885992c2a4b14ac56a592c833104198a94b2590462952b10bfd881fe63eff01f7fb142964d1f6638fb01c7db13a964d1ee038f86307bb10a958a1ea656a59347731a3b8ca1dcc50ef328778083b8c9d4ac68ec31f5298e3aa4b1cc652e601073993398c794ac68e431552c96378ca9bc652de6206f994378c514ac50dc02b5280c369881a463cd20106b98cb48075a4030d4012690043480a94a63ccf31467814a964d196c68cb31c6580fa964d17e668bf628639942fd8a18a068bf62860014300c7182038c001c5f80da964d178068bc01352c9a2c98a172638b20105b81a2c98a166638b4010598142c803d4ac50af02857804a958814c63ca631d5318a2a8c714c024a601c538042980214a0d2003245118e28a4b40264a9f31d4fc960058ac026389c92c4c98e26988132c540131c4b00e25989c02c420192c4931524988002c509032b00b1a22cca1166508c01045993804c71126488892c393151c80710ac4a7262841b101c8041026488031e3918e9c8c50e40387c012390089c8060f2c407331e3998c9ccc70ea62873008398081c8c9802050709303798f8064b0c00386c6263000e1a9894c0c406401e3200e990c50ca0386462430008188c90c26286031e0099217a4b0b4c545a01c2db12968c74026385831500c96138070aac4c4e32428808148c60a26544e3142700e938c5002c504a330251921280ac02020486201a98f0d4c746a020446202198e0d4c506a638400261a80e8d4c707a034350121a98e0e80446a630360181b80e0d80206a05401620171930b98906263c2e31d1718a0b80a4020682c01f0099409c070520682701c1380d8040d04a0260192c09b1504d8802664c136240f98f04cc50260481c02a0981484cc502a034153180b8090540202a0501301e098088040d0200501000f009980300a0180200c00900b10008c7804628020260100d008c600a0240201101004008020020b200 i
def s13States := dagTrace s13Mask s13Words 6 s13Data
def s13Moves := @dagMoves 25 []
theorem s13Autos : DagMovesOK s13Mask s13Goal 25 s13Moves :=
  @dagMovesOfCheck 25 s13Mask s13Goal [] rfl
def s13Cut := dagKnownCloses s13Goal s13Cuts
def s13Tags := dagTraceTags s13Mask 35 (dagTagBases s13Words 0x1fc000000000001fc000fffc000fe00000fe03f800000000fe000000003fff 0x183060c182a54a952a2142850a1142850a1460c1830603060c183010204081 35) 6 s13Data
def s13Check := dagCheckNode s13Mask s13Goal none s13Cut 418 s13States s13Moves s13Links (0x30160b8582616088581c160605806160c0482e1209848221207048181201848300d0b834260d088341c0d06034060d0c0102e040981022040701018040181030020b8082602088081c02060080602,35) s13Tags
def s13Root (token : Nat) : Bool :=
  let state := rootState s13Words 6 token
  !dagAllowedRoot [] state.2.1 || dagLocal s13Mask s13Goal none s13Cut state ||
    dagRef 418 s13States s13Moves s13Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13RootsCheckBlock0 : treeBlock 0 32 s13Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13RootsCheckBlock32 : treeBlock 32 32 s13Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13RootsCheckBlock64 : treeBlock 64 32 s13Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13RootsCheckBlock96 : treeBlock 96 32 s13Root = true := by decide +kernel
theorem s13RootsCheck : treeBlock 0 128 s13Root = true := (@treeBlock_merge 0 64 64 s13Root (@treeBlock_merge 0 32 32 s13Root s13RootsCheckBlock0 s13RootsCheckBlock32) (@treeBlock_merge 64 32 32 s13Root s13RootsCheckBlock64 s13RootsCheckBlock96))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock0 : treeBlock 0 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock8 : treeBlock 8 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock16 : treeBlock 16 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock24 : treeBlock 24 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock32 : treeBlock 32 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock40 : treeBlock 40 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock48 : treeBlock 48 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock56 : treeBlock 56 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock64 : treeBlock 64 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock72 : treeBlock 72 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock80 : treeBlock 80 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock88 : treeBlock 88 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock96 : treeBlock 96 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock104 : treeBlock 104 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock112 : treeBlock 112 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock120 : treeBlock 120 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock128 : treeBlock 128 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock136 : treeBlock 136 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock144 : treeBlock 144 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock152 : treeBlock 152 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock160 : treeBlock 160 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock168 : treeBlock 168 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock176 : treeBlock 176 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock184 : treeBlock 184 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock192 : treeBlock 192 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock200 : treeBlock 200 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock208 : treeBlock 208 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock216 : treeBlock 216 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock224 : treeBlock 224 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock232 : treeBlock 232 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock240 : treeBlock 240 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock248 : treeBlock 248 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock256 : treeBlock 256 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock264 : treeBlock 264 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock272 : treeBlock 272 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock280 : treeBlock 280 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock288 : treeBlock 288 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock296 : treeBlock 296 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock304 : treeBlock 304 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock312 : treeBlock 312 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock320 : treeBlock 320 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock328 : treeBlock 328 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock336 : treeBlock 336 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock344 : treeBlock 344 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock352 : treeBlock 352 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock360 : treeBlock 360 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock368 : treeBlock 368 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock376 : treeBlock 376 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock384 : treeBlock 384 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock392 : treeBlock 392 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock400 : treeBlock 400 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock408 : treeBlock 408 8 s13Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13NodesBlock416 : treeBlock 416 2 s13Check = true := by decide +kernel
theorem s13Nodes : treeBlock 0 418 s13Check = true := (@treeBlock_merge 0 208 210 s13Check (@treeBlock_merge 0 104 104 s13Check (@treeBlock_merge 0 48 56 s13Check (@treeBlock_merge 0 24 24 s13Check (@treeBlock_merge 0 8 16 s13Check s13NodesBlock0 (@treeBlock_merge 8 8 8 s13Check s13NodesBlock8 s13NodesBlock16)) (@treeBlock_merge 24 8 16 s13Check s13NodesBlock24 (@treeBlock_merge 32 8 8 s13Check s13NodesBlock32 s13NodesBlock40))) (@treeBlock_merge 48 24 32 s13Check (@treeBlock_merge 48 8 16 s13Check s13NodesBlock48 (@treeBlock_merge 56 8 8 s13Check s13NodesBlock56 s13NodesBlock64)) (@treeBlock_merge 72 16 16 s13Check (@treeBlock_merge 72 8 8 s13Check s13NodesBlock72 s13NodesBlock80) (@treeBlock_merge 88 8 8 s13Check s13NodesBlock88 s13NodesBlock96)))) (@treeBlock_merge 104 48 56 s13Check (@treeBlock_merge 104 24 24 s13Check (@treeBlock_merge 104 8 16 s13Check s13NodesBlock104 (@treeBlock_merge 112 8 8 s13Check s13NodesBlock112 s13NodesBlock120)) (@treeBlock_merge 128 8 16 s13Check s13NodesBlock128 (@treeBlock_merge 136 8 8 s13Check s13NodesBlock136 s13NodesBlock144))) (@treeBlock_merge 152 24 32 s13Check (@treeBlock_merge 152 8 16 s13Check s13NodesBlock152 (@treeBlock_merge 160 8 8 s13Check s13NodesBlock160 s13NodesBlock168)) (@treeBlock_merge 176 16 16 s13Check (@treeBlock_merge 176 8 8 s13Check s13NodesBlock176 s13NodesBlock184) (@treeBlock_merge 192 8 8 s13Check s13NodesBlock192 s13NodesBlock200))))) (@treeBlock_merge 208 104 106 s13Check (@treeBlock_merge 208 48 56 s13Check (@treeBlock_merge 208 24 24 s13Check (@treeBlock_merge 208 8 16 s13Check s13NodesBlock208 (@treeBlock_merge 216 8 8 s13Check s13NodesBlock216 s13NodesBlock224)) (@treeBlock_merge 232 8 16 s13Check s13NodesBlock232 (@treeBlock_merge 240 8 8 s13Check s13NodesBlock240 s13NodesBlock248))) (@treeBlock_merge 256 24 32 s13Check (@treeBlock_merge 256 8 16 s13Check s13NodesBlock256 (@treeBlock_merge 264 8 8 s13Check s13NodesBlock264 s13NodesBlock272)) (@treeBlock_merge 280 16 16 s13Check (@treeBlock_merge 280 8 8 s13Check s13NodesBlock280 s13NodesBlock288) (@treeBlock_merge 296 8 8 s13Check s13NodesBlock296 s13NodesBlock304)))) (@treeBlock_merge 312 56 50 s13Check (@treeBlock_merge 312 24 32 s13Check (@treeBlock_merge 312 8 16 s13Check s13NodesBlock312 (@treeBlock_merge 320 8 8 s13Check s13NodesBlock320 s13NodesBlock328)) (@treeBlock_merge 336 16 16 s13Check (@treeBlock_merge 336 8 8 s13Check s13NodesBlock336 s13NodesBlock344) (@treeBlock_merge 352 8 8 s13Check s13NodesBlock352 s13NodesBlock360))) (@treeBlock_merge 368 24 26 s13Check (@treeBlock_merge 368 8 16 s13Check s13NodesBlock368 (@treeBlock_merge 376 8 8 s13Check s13NodesBlock376 s13NodesBlock384)) (@treeBlock_merge 392 16 10 s13Check (@treeBlock_merge 392 8 8 s13Check s13NodesBlock392 s13NodesBlock400) (@treeBlock_merge 408 8 2 s13Check s13NodesBlock408 s13NodesBlock416))))))

theorem s13Roots : dagCheckRoots s13Mask s13Goal none s13Cut []
    (dagRef 418 s13States s13Moves s13Links 0) s13Words 6 = true := s13RootsCheck
theorem s13Known : Known s13Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s12Stock) s1Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13Words s13Goal 7 := by
  apply lowerDag _ _ _ _ s13Autos _ _ _ s13Known _ s13Roots s13Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s13Words; decide +kernel
  · decide +kernel
  · simp only [s13Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s14Mask : Nat := 13644813
def s14Goal : Nat := 5252100
def s14Words : List Nat := [13, 13312, 1049601, 4198404, 8396808, 13631488]
def s14Fact : Nat × List Nat × Nat × Nat := (s14Mask, s14Words, 6, s14Goal)
def s14Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17c52b61cc121460f72d28398ad2282c 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14Words s14Goal 6 := by
  apply lowerRelabelMasked s14Rows s5Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s15Mask : Nat := 14070797
def s15Goal : Nat := 5547012
def s15Words : List Nat := [13, 13312, 425984, 1082369, 4329476, 8658952, 13631488]
def s15Fact : Nat × List Nat × Nat × Nat := (s15Mask, s15Words, 7, s15Goal)
def s15Cuts : List (Nat × List Nat × Nat × Nat) := [s6Fact, s14Fact]
def s15Links := dagLookupLinks 0x186830c0e142c243838b0516081c101808f0105fa4bf037e02fc05f61bec17d82ee6dda1bb41750ee90dd20ba417406e51dc24b8036f86dc1db80b7016d0ada05b40b6056c02d805ac2b5436a82d40da42b4436882d105a01b3476682cc0d63babc55706a92d520aa4150a29d25381a7014e029b0d303a5854a0a9405261a4454882900d1e1a3c147068e051069edb3d067814ec29d813a86740ce809d01390a6664ca1990330125f0cbe097452e06591cb2096032b86560caa195032a025024a0093c327064d0c98192c325824a0c940928122963a5c7218bd517822e0c5c08b4316062c045808ac315822b0456089c90e2e1c0438086850c8619042a485030a02130c260840708021004200834706820d041a0834102a1eccbd237986f285e503c81774eec91d713ac17542e90dcd2b9627282e501ca039407052e081b84b7006d46da05b30b6226c40d805a46348068c2d1059d2b3a06702ce019b0b3416680cc8597131e86382c58d8b031036200c385860b0c06142bf1d7e02fa15f02bd857b02f605ec0bc897902f205e02b8216f0ade059d0b305650aca05902b0115e12ba15686ac855712ac15580aa8553129e45382a7014a229025184a28543128605082a085400a8004fc29e0d372a6e04dc09a8935026a04d409a8133126604cc095a112ca24043c687810f0218340d27f90fd11fa03f027e00fb09f033dc27b80f609dc83b427588eb01c4938427080de19b6336446c04d611ac035426798cd1198132846500ca019403280638cba697402e425c80b8096842d005984b0196002a105400a8015002a0053089e413c027424e049c0132326404c80980930025c24b8097012a223cc47808e091a122c44124810902020023e8c7d00f621e823c847900f011e003b847700ee01dc03b807608ea11c0a37846e08d821b0036006250c40188031006200c2118022f085450a80140827844f009c11380258c4b00960124424804808900120023844418880110021844208840108020843f107e00fc01aa834086800d00198430185e10bc017042e005630ac0150429085200a40140428004e109c0138026084c009420ea004c8004 0x1a131c090cc18c0286500a1933346780a19832862c0a0b3328644cd19b31c6680712a63064d89198328644c90f231c6500719592c64d89877620648ca991326380c786531d3acc517a029618075800115f4035710086280a18f31c6240d18e0100740918a0106318a18b3286240917a3346140a17f01c5d8031790285e40a1863346140d17801060c0d18201c600cd17f0345f58d17c0345e4071790285e8cd1780285d0071740285d8cd1750345cc0a1710286830e19f9366764c87692c6718d99963237d8a8636293a988197336658cd590334634cc94032a248ca55531e3fcc75413146200d9870356100a5810255f80757b0195dc0457200d5c0021513284ec0a1626245864c1506345b8ca16d3184e80d07592c3758a8626293a58816b3295a8c652b02944402167624370cd14f3284e00a16501c5958a167934598c716401c548c715a01c588c61590285740402162452cc915d0104900a15a00c5658812431d560c514e01e528064e50085864b160620534ca94932557cc795e31d390c513702a4f80a55c01e56c0755701c43c020643284a98c135028208c7134028548c615131c4cc0714e01054e4b150620370ca54d32653cc754d31a1c0c513601e4f40753101c4a00450e00851c0402201c52d8a0213285280a1460100858914731c088071466245264c1483285140414302850a4c05731c49c0712401c4fd8c13e6244f4ca12601c4ec0713201c33c0a13301c4cc030450104d1880cf01d4cc0693200e1000213a6204e4c993831d4dcc683f3144d80793501d4c4070ce0120f4044d00084900712f6260e5880cb31e0d4c74cc3144b40792501d4880711d0124500212d03449c0712302849cc912431a48cc503601131c0212b92c4a9899296204a0ca85631d320c512602a4940a522028470049130084800d11f01c0d8c70566284740d11c028468031190284640411a31c4600d1170284558c11402844c07111620440c990f31a018c510e01e2880480201128c0216c92d5a64b16862b58d89d566265558846e620550cad4c32a510c9d4131f364c785531d500c54e33144f00ad3002a4b80a52c01f4840751e01b46c04d1600f4480250d0082ccca08231c3580a0fc63442cc60d5034244ca1083281b64b0e962a2418a4dd620424c79073192a0021046243a0cd0fb3283500a0e7328408070b3628398071026283d00a0e501c4124d0f3334390ca10331c404070f23341bcca0ef3243f64b0fc6203a0ca4fb31d3ccc646c31434c078d801d29c020f992c1ad880eb31e230c74e03142e80a4b90112dc034a60081a9880b3314294020e7318398c70e76283d0040b50183dd884f66203d4c7cf331b3c8c54693143c407cb701b32404cc400f2ac024a40083480a07b31c3bd8d0866283b8ca0d10343b4040eb33439cc60e6010398c70e7628394040e992c3a18a8e43261bcc50d002a3300a4c801128c020590102ccca05831c3880a0e1930380cd05731c378c90cf01c36c070dd92c3718a8da625190c50ce02a32c0a4a2008360ca0450103580304831c348070cf31c355880d431d0f8c50d301e344064d0012138044ce00831c040386202e8ca4cc31e0ecc74cb314318078b600e2a8020c300c31c0a0c7010324cd0c831c3180d0c201830cc70bf0282f8070c33283040a0bd0102f8070bf328304070be0102f8070bf3282f4070c4634308ca0c00342f0070b500c2e98d0b933409cca0b400c2d4ca0b101c2d4ca0b001c2bc040b53282b8070b33282bc070af01c2bc070b13282c00a0ae0102dd8d0b63342d0c70b20342b40a0ab3282a80a0a5314014020a8620010c50a701e298074a401c28c0480b0112880210a92d41a4b10562b40189cff6211a1880fe32b3e8ca8f83293c0ca0ec3273a8c7ce331e23cc74df315364c50d702b3340a8ca02931407cbb01b2e004cac00f2a4024a100821d8c09f31c1400d091620084c500d0082424b07562a1b58a462620274c789c31d26cc702801d03002098624090cc07031c13c0a09731c254070973282558a098934258c709401c1bcc709131c2424b08c329218c98573141380a83b02909c0440b0081b0c706a6280a4c708d92c2318807731e1acc746931c194c502c0290ac044090081280a08a3281240d08901020d8a02931c1f0070480281ec040470281180a07f01011407083620208c504c01e14c0744401c0200202162410c0a01e01c074ca07f01c1f18807b3141e80208792c2198808531e210c748131c200c504b02a1480a4420281f80487d0111e4040070081dccd07201c1c4ca02531c1040a07401c1c8040253241c4c604001c1d64b0736261c0ca86f3140fc0a83902908c074060081a9880050081b64b06c32a1acca469328190c503e02a0e00a40400819c0a02162419a4c065334190c706101c17c0700e31416402029620160c505d01e1700745b01c00c0205901c161890216240d80a06292c1818985e625169890573140f40a8350291580740200807c0405331c150cc0523240700401d024100040480180740604c01012807045008088c604831411c04846011110040430080780401e018104c604001c1418804f31d138c504d02612c068490191080603f0120f80443d008088070223180dd8903601c0ed8802c3290e8c983931e0e0c74353140cc0781b0110600381100808cca0330340c40601a0100c00a03001c0c4ca02f0340b80702c6340accd02931c0780702531c0740a01f010088070216240780401f0240740602892c09d88026329090c982331e080c501c02a06c0a41a01e0400201601c0580a01833405c0d0150280480a01202404ccc0110280400400e018034040050100200400501c00cc600c62002cc500a0260240740701a018048040110080209e92d26a4b09962b24d89c9262123d8808e32b22cca4883271e0c987631f1b8c786831d18cc54553141440ac3c02a0d00a43201f0b406c2a0130640441400f03c024010085bc1e50c0712801a400059 15 5 12 9 1 5
def s15Data := fun i => decodeNode 9 21 0xc734387170936b801467a4cae0c6d7031ccd00e6698cae065198336b819adc24b32203994626c8995644c9b226697031cc7008638ccae0c5189328c48086280931206d70035b819a6140d30a05370034c100e608096e06697f034bf80edc18d2f80697c019b819a5e00a2f205178011b819a5cc0d2e605174028b9806dc00a2e201170079001945b4c62db25b0d329b518cdaa4b21ac570d934b218e5918a2ca039646278698c58a4b2aec415731eab98ed5c042ba03d5701dab806569882b06295801cabb134358861a6570d92ca698c548c72a2c414d31da6808538c6a9a6550d628a501452a4c28a6514531ca3b125180428a64f0d028a1c98508c7e1a62b0d6309eb124f4ca27a0570d01c9db104c4c9a6263b3131a9880f4c407662c413201a990074c8072620550d62697814c340d25a03f0d92c913134898824465522324938154880a64463523314918144880761a0691f01c8f80dc340d2380511c0138698e45c04232069170288b807c358c2260511301c89804c358821c64d0e31a8700f4380221a0e20031885c96a84c7a0e6510831983c962858ad432690131c80b1440807202c4ea162150995a864b1f6c40fb31d7d9952864b1f2652a162178b103c4c7de2020f431b7898abc407de2650a1634769943b4041da64ea13347598fa864b1c8c54e46287298e398041ca64ce431e5081438a4c1c0668e03155099237a4b1b4c54da01c6db12b68c5142650d802b508063598819c63ace01e6700e3480659c024ce31c678043380a94263ccb31465814a84cd18c638c60106381a31807d42c68bc328619942f007182068bc3285e80e2f80717a038bc01b50b1a2e4cd172026a16345699a2b4ca16a638ad3285981a2b4ca15c050ae01c578082b80a15a01ea1328550142a802542c40a201e5100ea88c514a038a201251004288021420d20031c4fc96804c793663a9b31c4dc960058ac03268943284b98e2518a12a0389462700b10804c712325890620009958064b118c408c329009942240411264e0192c3cb101e4c78f263a796204118a208c70f26287901c3f8091e4044f2c407a3143d0041e8040f264c013343b98f8064b0de03874626378081c8c60e26546f3143798f0064b0d26546932934b101a8ca0d263a0102833c98190cd0c86386431500c96158070c2c4c5601c2fb12958078b603a5b01c2db12158070b2c48583142b00e958c50026605231c299921480ac02c403d31d1e98a0f40987a0204c01a1e80e1280647a628430122180890c0208a020430082180c0f4c6080038400121e8088f40207a054016201a9930d4c786a63a356241b00e0d8c506a052010341980f804ca05c038300341700e0b806c02c682b33415809804c70532581a6200d194868c704a64c1a31e0d00e089890426281a0240e8080780603a0541a0290d00f06804402668150340a8140580a02a01e01330080120480a020020100090080c0380401ac400231401013008074040200801a010090080700a0220231801804008020020b200 i
def s15States := dagTrace s15Mask s15Words 6 s15Data
def s15Moves := @dagMoves 25 []
theorem s15Autos : DagMovesOK s15Mask s15Goal 25 s15Moves :=
  @dagMovesOfCheck 25 s15Mask s15Goal [] rfl
def s15Cut := dagKnownCloses s15Goal s15Cuts
def s15Tags := dagTraceTags s15Mask 35 (dagTagBases s15Words 0x1ff800000000f83e007c000001f07c1f07c0007fe000000003ff000000001f 0x10842108425294a529318c6318c084210842842108420842108420c6318c63 35) 6 s15Data
def s15Check := dagCheckNode s15Mask s15Goal none s15Cut 418 s15States s15Moves s15Links (0x2e160885818160185800160b8502214060500614000502e120884818120184800120b83c220f0603c060f0003c2e0d08834180d01834000d0b828220a06028060a000282e02088081802018080002,35) s15Tags
def s15Root (token : Nat) : Bool :=
  let state := rootState s15Words 6 token
  !dagAllowedRoot [] state.2.1 || dagLocal s15Mask s15Goal none s15Cut state ||
    dagRef 418 s15States s15Moves s15Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15RootsCheckBlock0 : treeBlock 0 32 s15Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15RootsCheckBlock32 : treeBlock 32 32 s15Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15RootsCheckBlock64 : treeBlock 64 32 s15Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15RootsCheckBlock96 : treeBlock 96 32 s15Root = true := by decide +kernel
theorem s15RootsCheck : treeBlock 0 128 s15Root = true := (@treeBlock_merge 0 64 64 s15Root (@treeBlock_merge 0 32 32 s15Root s15RootsCheckBlock0 s15RootsCheckBlock32) (@treeBlock_merge 64 32 32 s15Root s15RootsCheckBlock64 s15RootsCheckBlock96))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock0 : treeBlock 0 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock8 : treeBlock 8 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock16 : treeBlock 16 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock24 : treeBlock 24 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock32 : treeBlock 32 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock40 : treeBlock 40 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock48 : treeBlock 48 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock56 : treeBlock 56 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock64 : treeBlock 64 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock72 : treeBlock 72 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock80 : treeBlock 80 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock88 : treeBlock 88 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock96 : treeBlock 96 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock104 : treeBlock 104 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock112 : treeBlock 112 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock120 : treeBlock 120 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock128 : treeBlock 128 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock136 : treeBlock 136 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock144 : treeBlock 144 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock152 : treeBlock 152 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock160 : treeBlock 160 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock168 : treeBlock 168 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock176 : treeBlock 176 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock184 : treeBlock 184 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock192 : treeBlock 192 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock200 : treeBlock 200 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock208 : treeBlock 208 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock216 : treeBlock 216 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock224 : treeBlock 224 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock232 : treeBlock 232 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock240 : treeBlock 240 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock248 : treeBlock 248 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock256 : treeBlock 256 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock264 : treeBlock 264 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock272 : treeBlock 272 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock280 : treeBlock 280 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock288 : treeBlock 288 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock296 : treeBlock 296 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock304 : treeBlock 304 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock312 : treeBlock 312 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock320 : treeBlock 320 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock328 : treeBlock 328 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock336 : treeBlock 336 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock344 : treeBlock 344 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock352 : treeBlock 352 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock360 : treeBlock 360 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock368 : treeBlock 368 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock376 : treeBlock 376 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock384 : treeBlock 384 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock392 : treeBlock 392 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock400 : treeBlock 400 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock408 : treeBlock 408 8 s15Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15NodesBlock416 : treeBlock 416 2 s15Check = true := by decide +kernel
theorem s15Nodes : treeBlock 0 418 s15Check = true := (@treeBlock_merge 0 208 210 s15Check (@treeBlock_merge 0 104 104 s15Check (@treeBlock_merge 0 48 56 s15Check (@treeBlock_merge 0 24 24 s15Check (@treeBlock_merge 0 8 16 s15Check s15NodesBlock0 (@treeBlock_merge 8 8 8 s15Check s15NodesBlock8 s15NodesBlock16)) (@treeBlock_merge 24 8 16 s15Check s15NodesBlock24 (@treeBlock_merge 32 8 8 s15Check s15NodesBlock32 s15NodesBlock40))) (@treeBlock_merge 48 24 32 s15Check (@treeBlock_merge 48 8 16 s15Check s15NodesBlock48 (@treeBlock_merge 56 8 8 s15Check s15NodesBlock56 s15NodesBlock64)) (@treeBlock_merge 72 16 16 s15Check (@treeBlock_merge 72 8 8 s15Check s15NodesBlock72 s15NodesBlock80) (@treeBlock_merge 88 8 8 s15Check s15NodesBlock88 s15NodesBlock96)))) (@treeBlock_merge 104 48 56 s15Check (@treeBlock_merge 104 24 24 s15Check (@treeBlock_merge 104 8 16 s15Check s15NodesBlock104 (@treeBlock_merge 112 8 8 s15Check s15NodesBlock112 s15NodesBlock120)) (@treeBlock_merge 128 8 16 s15Check s15NodesBlock128 (@treeBlock_merge 136 8 8 s15Check s15NodesBlock136 s15NodesBlock144))) (@treeBlock_merge 152 24 32 s15Check (@treeBlock_merge 152 8 16 s15Check s15NodesBlock152 (@treeBlock_merge 160 8 8 s15Check s15NodesBlock160 s15NodesBlock168)) (@treeBlock_merge 176 16 16 s15Check (@treeBlock_merge 176 8 8 s15Check s15NodesBlock176 s15NodesBlock184) (@treeBlock_merge 192 8 8 s15Check s15NodesBlock192 s15NodesBlock200))))) (@treeBlock_merge 208 104 106 s15Check (@treeBlock_merge 208 48 56 s15Check (@treeBlock_merge 208 24 24 s15Check (@treeBlock_merge 208 8 16 s15Check s15NodesBlock208 (@treeBlock_merge 216 8 8 s15Check s15NodesBlock216 s15NodesBlock224)) (@treeBlock_merge 232 8 16 s15Check s15NodesBlock232 (@treeBlock_merge 240 8 8 s15Check s15NodesBlock240 s15NodesBlock248))) (@treeBlock_merge 256 24 32 s15Check (@treeBlock_merge 256 8 16 s15Check s15NodesBlock256 (@treeBlock_merge 264 8 8 s15Check s15NodesBlock264 s15NodesBlock272)) (@treeBlock_merge 280 16 16 s15Check (@treeBlock_merge 280 8 8 s15Check s15NodesBlock280 s15NodesBlock288) (@treeBlock_merge 296 8 8 s15Check s15NodesBlock296 s15NodesBlock304)))) (@treeBlock_merge 312 56 50 s15Check (@treeBlock_merge 312 24 32 s15Check (@treeBlock_merge 312 8 16 s15Check s15NodesBlock312 (@treeBlock_merge 320 8 8 s15Check s15NodesBlock320 s15NodesBlock328)) (@treeBlock_merge 336 16 16 s15Check (@treeBlock_merge 336 8 8 s15Check s15NodesBlock336 s15NodesBlock344) (@treeBlock_merge 352 8 8 s15Check s15NodesBlock352 s15NodesBlock360))) (@treeBlock_merge 368 24 26 s15Check (@treeBlock_merge 368 8 16 s15Check s15NodesBlock368 (@treeBlock_merge 376 8 8 s15Check s15NodesBlock376 s15NodesBlock384)) (@treeBlock_merge 392 16 10 s15Check (@treeBlock_merge 392 8 8 s15Check s15NodesBlock392 s15NodesBlock400) (@treeBlock_merge 408 8 2 s15Check s15NodesBlock408 s15NodesBlock416))))))

theorem s15Roots : dagCheckRoots s15Mask s15Goal none s15Cut []
    (dagRef 418 s15States s15Moves s15Links 0) s15Words 6 = true := s15RootsCheck
theorem s15Known : Known s15Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s14Stock) s6Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : Lower s15Mask s15Words s15Goal 7 := by
  apply lowerDag _ _ _ _ s15Autos _ _ _ s15Known _ s15Roots s15Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s15Words; decide +kernel
  · decide +kernel
  · simp only [s15Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s16Mask : Nat := 31388701
def s16Goal : Nat := 5547028
def s16Words : List Nat := [29, 29696, 950272, 1082369, 4329476, 8658952, 17317904, 30408704]
def s16Fact : Nat × List Nat × Nat × Nat := (s16Mask, s16Words, 8, s16Goal)
def s16Cuts : List (Nat × List Nat × Nat × Nat) := [s3Fact, s11Fact, s13Fact, s15Fact]
def s16Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s16Data := fun i => decodeNode 1 2 0x0 i
def s16States := dagTrace s16Mask s16Words 7 s16Data
def s16Moves := @dagMoves 25 []
theorem s16Autos : DagMovesOK s16Mask s16Goal 25 s16Moves :=
  @dagMovesOfCheck 25 s16Mask s16Goal [] rfl
def s16Cut := dagKnownCloses s16Goal s16Cuts
def s16Tags := dagTraceTags s16Mask 64 (dagTagBases s16Words 0xffff000000000000000000000000ff000000ff00ff000000ff000000000000ff00ff00ff00ff00000000ffff0000000000000000ffff0000000000000000ffff 0xc0c0c0c0c0c0c0c0a8a8a8a8a8a8a8a842424242424242421414141414141414010101010101010130303030303030300c0c0c0c0c0c0c0c0303030303030303 64) 7 s16Data
def s16Check := dagCheckNode s16Mask s16Goal none s16Cut 0 s16States s16Moves s16Links (0xc0582e160985822160705818160185800160c0502e140985022140705018140185000140c0482e120984822120704818120184800120c03c2e0f0983c220f0703c180f0183c000f0c0342e0d09834220d07034180d01834000d0c0282e0a09828220a07028180a01828000a0c0102e040981022040701018040181000040c0082e02098082202070081802018080002,64) s16Tags
def s16Root (token : Nat) : Bool :=
  let state := rootState s16Words 7 token
  !dagAllowedRoot [] state.2.1 || dagLocal s16Mask s16Goal none s16Cut state ||
    dagRef 0 s16States s16Moves s16Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16RootsCheckBlock0 : treeBlock 0 32 s16Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16RootsCheckBlock32 : treeBlock 32 32 s16Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16RootsCheckBlock64 : treeBlock 64 32 s16Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16RootsCheckBlock96 : treeBlock 96 32 s16Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16RootsCheckBlock128 : treeBlock 128 32 s16Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16RootsCheckBlock160 : treeBlock 160 32 s16Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16RootsCheckBlock192 : treeBlock 192 32 s16Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16RootsCheckBlock224 : treeBlock 224 32 s16Root = true := by decide +kernel
theorem s16RootsCheck : treeBlock 0 256 s16Root = true := (@treeBlock_merge 0 128 128 s16Root (@treeBlock_merge 0 64 64 s16Root (@treeBlock_merge 0 32 32 s16Root s16RootsCheckBlock0 s16RootsCheckBlock32) (@treeBlock_merge 64 32 32 s16Root s16RootsCheckBlock64 s16RootsCheckBlock96)) (@treeBlock_merge 128 64 64 s16Root (@treeBlock_merge 128 32 32 s16Root s16RootsCheckBlock128 s16RootsCheckBlock160) (@treeBlock_merge 192 32 32 s16Root s16RootsCheckBlock192 s16RootsCheckBlock224)))

theorem s16Nodes : treeBlock 0 0 s16Check = true := rfl

theorem s16Roots : dagCheckRoots s16Mask s16Goal none s16Cut []
    (dagRef 0 s16States s16Moves s16Links 0) s16Words 7 = true := s16RootsCheck
theorem s16Known : Known s16Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s15Stock) s13Stock) s11Stock) s3Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Stock : Lower s16Mask s16Words s16Goal 8 := by
  apply lowerDag _ _ _ _ s16Autos _ _ _ s16Known _ s16Roots s16Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s16Words; decide +kernel
  · decide +kernel
  · simp only [s16Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel


def s17Mask : Nat := 29223963
def s17Goal : Nat := 3449874
def s17Words : List Nat := [27, 27648, 884736, 1082369, 2164738, 8658952, 17317904, 28311552]
def s17Fact : Nat × List Nat × Nat × Nat := (s17Mask, s17Words, 8, s17Goal)
def s17Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd6d49ca117b9ab62928398a418440 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Stock : Lower s17Mask s17Words s17Goal 8 := by
  apply lowerRelabelMasked s17Rows s16Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s18Mask : Nat := 15744015
def s18Goal : Nat := 7349254
def s18Words : List Nat := [15, 15360, 1049601, 2099202, 4198404, 8396808, 15728640]
def s18Fact : Nat × List Nat × Nat × Nat := (s18Mask, s18Words, 7, s18Goal)
def s18Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49b58b54a307b928398a418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Stock : Lower s18Mask s18Words s18Goal 7 := by
  apply lowerRelabelMasked s18Rows s8Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s19Mask : Nat := 11906059
def s19Goal : Nat := 3449858
def s19Words : List Nat := [11, 11264, 360448, 1082369, 2164738, 8658952, 11534336]
def s19Fact : Nat × List Nat × Nat × Nat := (s19Mask, s19Words, 7, s19Goal)
def s19Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd6d49ca117b9ab62928398a418440 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Stock : Lower s19Mask s19Words s19Goal 7 := by
  apply lowerRelabelMasked s19Rows s15Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s20Mask : Nat := 16235535
def s20Goal : Nat := 7644166
def s20Words : List Nat := [15, 15360, 491520, 1082369, 2164738, 4329476, 8658952, 15728640]
def s20Fact : Nat × List Nat × Nat × Nat := (s20Mask, s20Words, 8, s20Goal)
def s20Cuts : List (Nat × List Nat × Nat × Nat) := [s8Fact, s18Fact, s15Fact, s19Fact]
def s20Links := dagLookupLinks 0x4de126f0137429b814db866cc936609b20cd78e6b8335a19a734cd3661a930639820cc10260432fe297e0cbb9e5dc12ec197604bb025d812e6396c3cacce55492a81952149dde4e0726a39312498824bc525c192264908647c5238391a148b1245812244912048902448120eb90514820640471fa48fc0c7b963d831e828f21479023c811d868eb0c740e365f18768c20c5f8e2f8317a18ba1c5c862e0316658b11458822b871373899144b0e258112c089224480a23c311e088a2c440a21c310e08832437d21b830d828691c340615290a61853042982121708c28460422861141078983a141b8e0dc106e082d54158a0a8305028251c12820903048081e340f020781038281c0409a60482ff967fc03fd85fec0ff607f05bf785fb44fd247e80bf401f84efbe27c9b3e481f240f9207bf53df05ef80f7a17bc0bde01eec2f60b7af0bd781e916f4617a20bd085e802f3e179f03cf81e782f30678e53c701e380f1c078d0bc681e340f1a078d03c1a9e0c0f00377f0bbf81df82efa177d03be05dc56ee0177003b611dac2ec0b75463a811d346e98174b0ba581d2c0e86874303a00dcfc2e76473b039d05ce80e629731039615cac2e5607281b9211c900e4237200b9001c800e3e17164b8151c080e0216ff137f05be0cdf006f70b7991bc82de406f013768dbb02dd806e6337301b980dca16e5037205b884dc406d8536c01b584da446d013649dad68d6626b1135615aa84d5406aa035409a88cd40269f0b4f81a554d281694034811a3c2d18368b0b4489a240d10168613418da082d0216800b40019f84cf06678033b859d82cec06750b3a819cc4ce606730339819cc0ce226710338059a8ccbeb65f032f8197c0cbe065d132e819512ca61653032905934ac734639031b0d8d80c6c063413169d8b02c58062c0314118a00c4e16222b11018804c3c261b1b0d058680c34061a030c0983d2c1c160e030701824abeb45f502f90d7c04bde15eb22f5817a82bce35e60af28577ccba4d5d202e8097384b9c05cc12e5097280b9405c14ae0057000b7845bc02dd856e82b7405b90adb896d44b6a05b502da056d00b6615b302d9816c82b5a55a352d1816844b3a459d02ce8166c4b0f458702c20d6100b0805811abe155ec2af415771abb055bceade056e0ab6855b40ada056d02b50d58ceac4155f1aaf055780aba155b12ad8156c0ab415590aab8955c0aac155032a7855306a96154b02a5055204a6b3535029a054cc2a62252a3a94094908a4805211a900547c2a326519028c8144cca26050f2287814154a0a050312808940029fc24fd0a7c913e029f004f51a7a813d029c144e0026f8537449b624db026d0536809b214d9026c8136029a654c9526405320099004c32a6089300298004c0025ba52dc096a24b5025a052c4696204b00a58012a8c95214a9025481294894a04a40a51092880944049d2a4e8126c4936049b024d05268093024951a462522c2912248902430d21429081482124101208090404820241012080902147a3a3d011e428f01478023c011d848ea146e3a37011b808d8246c02348d1a408d204690234811a028cc246602328519408c814630a2e1d122888e1447022305104a882043e1a1f010e0c86c24350a1a810c4885e242b2215050a8085214223a110108808367419120c05058482a14131207150304818040c020601028480863f0a1f708fb427d813e729f190f8447b853da11ed00f6047ac23d031e518f24279203c521e204f0c277e43bf01df04eec676e43ac59d584e98a74a13a219cf8ce78273a139a19ca94e540726239209c808e3c271e038e09c228e0846fe337e09bd8cde826ee337609ba84dc866e2137101b804db846d2536901b404d9c26cc136601b284d9406ca036311b180d8c06c0336001ab28cfee67a233a199b8ccd066661332099884c9d464c1324119108c80463e131e098d8cc68262e3316098a84c44861e230d118680c340616230b018298c1025eed2f5117a04bc845da52eb11740cb9c25cc12e5097280b9405c812e4017184b8825c402e1097080b8405b662cd716604b28459402c9096388b08a58212c1015f88af8257822b9195c04adc256c12b5095a04ad0055c62ad095680ab4055a02ac095600aac255602aa095500aa8055402aa015408aa005446294714984a4825240291094788a3444f15277093a0c9c464de226d1136049ac24c2a260092d9496824b02254212a0094c24a0324c212600924648c3246012300914248a02431121808e5446e2236091a088cc2462222d2116808b40456222b0115048a80450222801140089c244c1226010ea48740438121b090d8086444320218090c00860042c2212210884844041c320c110584820640e120609020880c240412020100847f863f251e2b8f00877083b041d518ea0474c23a411c850e28c70c438031be10dd8c6e0636e11b608da846d4036811a958d404698434631a208d0086708336119a08cc846602330019610cb00640c320018e10c1306080304018200bf105f042f4217908bb885cc82e6017208b9005c802e4017200b78c5bc02de016f00b7805bc02c8b16308b18058442c2016008ad9456822b2115900ab8855822aa115408a88c5348298114918a388514428a014408a2004f8c27a113d009e044ec22722137109b044d8026c01360098184c0025e112d1096804b40258112a1095004a4225201290094804a4024e2127009098449e222111008878443c021c110c10848c3cec1e600f11078803b861d820eb087504394a1c810e4007200378c1bc00de006f0037801bc00de006f0035141a800d1186804334619810cc00658432c019600cb006580324419200c9006404320018270c10060802fc417c10bd085e802f0217230b9005c802e4016c30b5085a042d0016610b0184ecc27401362099104c04258412c00950847982344118108c00441021461081083083f901f440fa0078283b081d420ea00702837841bc00de006f0037801a4c0ce206700338019c00be805e082f0017420ba005b102d0416800b21058082b8415c00ae00551025a812c0096004818240011c208e0046082300118008a1045002014100007e103e081f000f8007c0039281c800dc406e0037001b040cc606600320819000c80064002e200d5000720001 0x3c03342a632433231c26303439c63442831c3aa3342fa3282620283c26340cc33442532826103426002842333442232825f03425e02825d02832f62029231426601e28601d25c01c0500083c192c3da6200d832a3c23290c932842031e41f31d41e31c29b31426502a28502925b02804f00840b9354089313d992c3c36363cb6353bf63436d63133162a2f96292ad62042932a42732642631e42431a42131941d31826403628403525a03404e0083c163032d62841a32441931c41932841a6344183282f76343d892c13762035032a2f83292f63282a131404c0084143344106202a731404b0083d792c2a662041232a41132940f3282a531404a0083e692d3d692c34f62b32c62a2f56292dd6212a962041b32b41732741631f41531e41331b40e3191e902b1a302714501f0fd01b0870090490084049303bc6342a631825403432963440331825201c40cc3840b92c4076264066254026243e562040a33634e33532833413d3313bd32a3ca3293ba32832331e34931d29a3141e803513a03125502a2800292510281e301d04400831c6343fa6283f002831b3343b93283ef01c3223343213283f831c3ee01c4053283ed0283ec01040492c40062040332a3483293173283fe31e3fc31d2993143f601e3f201d3eb01c04300831631c40162431532840093438d3343143281c66283f50101e09343fe6341c56283f40100cc9343fc6340aa62833e3343fa92c0d862a33e6290c96283f96203f83290c131d3e431425002a27f0290420083130283f50101b631c1ba6283f53281b531c3f693438c0343120283f40103113283f29340c563438b3343103281b003430f32830e0283b801c32002831f01c3ed6203ea3143ec01e34701d30b01c29800830a01c3ea62838802830901c3f092c3ef62a3ee6293eb6283e36200d732a1b03293e93143b702a3a402938702831e01e34601d30801c297008408c384079364069354029343e292c3ff6203b63363a333538633431d32a3453293073283fd31e3fb31d3f731c29631424f03627e0353f301e3f101d3e801c0410083056343043343b532824e0280ca6283830283823343e43283e302838132830301c3b33343023283b431c24d0343e001c37f33430132837e6342073343dd0343e6c383e59363e29323e16363df6323b23363a233537d33430632a34432930032829531424c0362060351e20291a20253de01d3dc0190400080ca32824b0283b06343da31824a0342936203d831e3d731903f0083d462437a32837931c3d49343ae3343af31c2490343d301c3773343d00183763283756342053343d03283cf0343d992d3d692c3d562b3d26273c932b3ad32a3a032937432836c3272d031528e31427d02b24802a2040293d101f3ce01b1440130fc00f08300903e0083696303aa31c3c23181e462433f3341353303683243ccc383cb92c34e6351e66313ca6293a36253c962036b32636a32536732434231e2f031d2ce3141430351d003124302a2780291340110fb00d0390082cf3282ab92c3bb62938f6253b162029b32a3c63293c531e0d831424202a2770290380082a633024102832f3282ab92c3296293b06203c23263c13253c031e39c31a0d831403700831b32438e3183249343b931824001c3bc92c33f6290d86253bb6203b931a3b53141e102912e0251df0110360081c66283b80101b631c30e3283b831c31b6343b96283b70101393283046343b56283826243b43303813283b33243796280ca3283b192c3b06203af32537a31d3ae3190d831423f01e27501d0350080e10243c792d3c492c3c36213bf6203be32b3283293b63273bd31f3ba31d3b631b3863193b23153ad3143ac02b0fb02727a01f23e01e27401d1de0131a100f07f0090340083aa31c3a192c34062a2ef6292ac62014631e3a831d0cc31413201d0f90193a701103200834862434762833d01c34893433c32833e31c3a401c33b3283a192c0cc6202cb3141400291310110f800d0310080e90240f700c3a992d3a692c3a562b3a36273a26213a062034131f33a31e2ee31d2cd3152ca31439f02b13f0290fa0271dd01f1a001b13301312c0110fa00f0f600d07c00902f00839162938f62537c62039d31e39c31a3720290f902539b0112b200d02b00839831839862839500c39531c38562137b62039931f39731b0c93141dc01f19f01b39601339400f07900902a00831862439292c39162038e31a3223193173183843141db02933702537101d1d701102600838a01c38901031562831362831162830a31c38a62038931e32031d30b31c38331438800838f92c38e62a32262931762838262038d31438c01238b01138701002500838301c38592c38462a38262638132a3803261d601d19e01937f01137e00d0240080cb6200ca31402300837931837962837600c37631c37c62137b62037a31f37831b0c931437001f0f801b37701337500f0760090220080de02412a6242703181280241d40100dd01837392c3726201db32927632537131d3703140f701a0e60190dc0181d301207500839a62139362039031f38631b37d31537431436f01f0f601b1d201319c00f0740090210082eb93436263414631c35601c36863423b03435501035401036032836992c36862036631e36431d35e31435c0123580110200083663340c132823a03435b01036463411f62823903435a01023802836292c3616203603290aa31d2c931423d02a27302923702801f00813793035e3342a63242ea31c23603435b01c35b32811131c11502835c6342e962811433435a0283586342e86280c53342e76282e601035692c35562035432a33931e2ed31d2e531c2c83140d702a35300836dc3836c92c36b63636a63536763433862a2ec6292e46282c762036532a36332935f32835d31423c03627203523503435901235701135201001e00835031c34862433f32834b32834a63413e6283433341e732823403434d02834b01c13e63034a62411f33023302834701c34762833d02834893433c33434601c33b3343246341e763033f6283436241c533033c3241c63181b631c1c662833d01034092c33f62a33e62633c32633b31412b02912f01d3370191cd01101d0082320343390101283281cc31c12a0280b801c12a3281cb01c3376341ff3341ca32812731c3360341ce02812901c34fc3834e93634c93234963634563234462034233634133533a3343383322c43142310361fe03513c0293350251c901d19a0191260110f500d01c0082a731c2300282a731822f02832993431c63033332433231c22e03432e62832f32832f62432e32430562033032532d31d0c13141c801d01b00832762431a32431862432a92c32962031b31a32231931731830431422d01e27101d1c701101a0081c63183279341c531822c03432601c1c631832463432132422a0283200101c662831f0101b631c32062831f32832293432163431e01030f01c30e01030d01031931c30c01c31862031531431301231101130b0100180083163183156283136283116281a902830c31430a00830a31c30f62030e31e30d31d30b31c1a901d30900831c92c31b62a31a62931762831431422902a26e02931201231001130801001700822802830301030592c30462a3023260aa31a0c131422702a1fc0293010110160082fe0181c30101fb3342fe3281c231c2fd0340ab01c33192d32c92c32b62b32862a32562732332b31d32730732630631530031426d02b22602a1fa0292ff01f2fc01b1cf0131c101119b00f0720090150082eb6302fa31c22503411c3140130082bf6202f831e2f731d2f631c0aa31412101d0120082f36242f393411f3182240342f201c12231c2ef92c2c13141250291240110100082210342ed01012231c2e701c11c6242a73182200281103282e76202e60082eb92c2ea31422202a26b02921f0282e90122e80112e501000f0082e20181f83342e232811a31c2e103411e01c2f992d2f592c2f462b2f16272f032b2ee3292ec3272e43262c03152b631426a02b21e02a1f70292e301f2e001b1230131190110f400f07000900e0082bf6282de3302a131c2cf32821d0282be0102cc3340d83282bd31c2db0282bc0102d93282bb31c2d80282ba0102b931c04d6202d23142c60122c30112b80101ee00814692c2d16202cc32a0cc3290c93282c531e2c231d2b731c28d3142d602a2d50292d402800c0080ca3282d20282d19302cb3342cf6282cc6241379302c131c2ac92c2cc62628d6250cc6202cb3141180292b501d2b201900b00821c02829b3282c931c21b0342c80102c60282c59302c302811c6241393182c29302c13342be01c2bc01c0143141226202ba01e2b901d2b801c00a0082bf92c2bd6262bb6252b76240aa6200c131921a02a1f40292b401d00900811c6241f30281379302b53342b431c1f20342b26342b10342ddc382dc9362da9322d79312d39302d06202ce3362cd3352ca3342c73322c431e2c031d2b631c2190361f10352b30292b00251170110f300d0080082a59342ae3242180342946201393140070082936202ac3262ab3252aa32400600821602821501c1393282a731c2140280cb3242a692c2a562029131421701e26901d21301c0050082a301c0cb32413862029e31429000813792c2a162028f3142a001e29f01d29d01c00400821201c29b63429932421102829801029832829963429701029432421001c29232420f01c29001c29392c29162a28f62520e02a1ef0290030081ee01c28d9301ec03428b01828a02828a01c28b3282890342ad92d2a992c2a862b2a462a2a262729c62529a32b29632729531528e31426802b20d02a1eb02928c01f28801b1c001319900f06f00900200828631c28531812a6281be01028193413b63427633426f32828331c1bd0281bf01c2703281bc01c13b9302816242713341bb01c26e32827f31c1b001c27532811301027963426c6281d133427c32811201c11601010d9341d19301303282793240d30300f200c27062812a3281b901c1ba01027792c13062a0cd6262713291e131d2763192753140f20261b801206e00826b6282733282703181b70101b60102706281b50101a901027162826f33026e3241b401011101026c33026b32410f01026962828492c1e863528263128062927e62527d62014333527b33127a32a27832927432827232526d31e26a31d2683141b301e19801a10e0120f100e06d00826601024132826500c21401822f01026201c26001c21000824b31425e01225d01125c01021200824a62022e31e22531d2183140c502626301e26100e25f00d25b00c0d700825832425863425362817a32822b01c25701022d03424001c21400c25492c17a62525331a24e31425202a11402522a01223301121100822901c25001022801c24e62824d32422701c24b00c24a6202493190d731423f01e23b01920e00824602424633422331c11402424501c21201c21402413901824292c24131422d02924001123f00822231c23d01c11031c23831421c00813862421401822001023b62023231e22131d21f31c21b31423a01e23901d23701c23600811531c11532411002423462423332823202421501021500c23001822f01022801822e62022d31e22c31922b02622a01d22901a22700811000c11001811d31821500c22000822562022431922302622201a22101921f01821a00821201c21c01021d62821b02421a01021501021462020f00821232821001820f31c21862021731e21631d21331c0d731421101d20e00826462125a62025932b25632725531f25131d24f31b24c31524831424702b24402724301f23e01e23c01b23501923101322601221e01121900920d00820a6241ae01020a9341fd32820931c1ad0281b001c1fc3281ac0282070180c56201403291ef31420501a0ef00e06a0082023240ee00c0d200c2026341f96282013280d300c1283280b701c12b3341ff0241aa01c0ed00c1a90100a30101fd3261fc3141fb01a1ab0121b20111a70100670081253291f93261f43141f801a10c0110ec00e0650081f531c13802811d01c1f56241f301c11d3181386241f30101f69301183341f431c1f20280eb00c1ed0281ee01c1ee6241ed3241f06250c56201ef3141ec01e1a601206400820b62b20862720662120462020332b13f3292003271fe31f1fa31e1f731d1f13151eb3141b101f1a501e19701b10b0130f000f0ea00e06c0090630081c86281920241e13281396281e49341e03341c53281e731c1bf01c1d93341c43281af0341900241c63281bc01c1e46241c73341df3281080301bb0281d63341ac0341c66281ba0101393241070241e16281e06241c73341df3281b802818f00c12f3280d43241cd31c10a03418e01810601018d0181d86280b831c1d50281ba01018b0181b60100b83241d83181cc0241d401c09c01010231809c0181b600c1ba3241d53181b90241d401c1dc92c1db62a1da6261d96201d732a1d63141d302a19600e19400d18900c0620081393280d46340d333410531c1d10341ce0281ab0340b83280b70281040100b83181030281cc01810201c10201c1cc3281cb0281010101ce6241cd3341aa0341ca0241000101c63181b701c1b60101c66281b50101a80281c30281c892c1c762a1c53260ab31a1c43141b402a1b20291a70281c201a0610081a603418800c1bc6281ba0281b501c10231c1093281b90281be0101b601c1096241bc3181b70281b631c10201c1ba3181b70281b90181b600c1b631c1b731c1b50241bf6301bd3301bb3281b80281b40101b231c1a901c1a801c1ae0100b73181030281a901a0a300e1a80081b06261af6201ad3261ac31410a0290d30191ab0121aa0111a70101a60081e9c381e89361e69321e592c1e36361e26201de3361dd3351d233413c3291d03251cf31e1c931d1c131c1c03141b30361b10351a503419501a1930191870180ff01206000819233416502819e63417f03416401c18f31c16303418602818e32817103417001c18d32816002818a01019f92c19e62019631e19431d18931c05f31419d02a16b02915f02814d00817d03417c03411e01c18831c17b03417a02815d01015c01c15b02819633417903415a01015902819463417803415801c15701c18c01c18b32817602819101c15601015502818501c16f02816e01015201c18c01018d62018b31418a01e16a01d15101c14a00817402819292c19062018f32a18e32918932818831418402a18202917302816d01216901114f01014900812a62818501010231c15502818501c1633341863280d703417a02818401c16a32816801016b63418232816701c17702816032817501017401015b02815932815201c17762017631417501e16f01d15101c17400818092c17f62017e32a17132915f32817d31e17c31d17b31417a02a0c502917901e17801d17301c05e00816f01c12a32816e01c10201c16f32816e0281716340aa62817033411e32816d02816a31c16a32816802810201c12a32816801c16b63416932816703415702816032815501015401c15301c16162016031415b01215901115101005d00815001015b02815932815201c15331415200815762015631415501e15401d15101c15000816592c16462016332a16232915f3280c131e11e31d15e31415d02a15c02915a01e15801d14f01c05c00814a01014b01c14b01814c32414a01c14d32814901c1a3c381a292c1a16361a063519c63419b62a19a62919962019833619733519532a19332918732805b31418303618103517203416c01e16601d14e01c1480081223281216341463280e30181406341313340e200c1303280e100c1203280e000c0de0180dd00c14192c14062012b31e12531d11831410a01e0e900e0e600d0dc00c05a00811502813563411f62813e32811403411601012f33412a32810901c12e63410832813b03412901c11d01013932811c31c13802813793012d33411b31c0da00c13032813532410503010d6341243280e800c0d201810731c12a02813292c13162013032a0cc32612f31e12e31a12d3140e802610601e05900812801810301010201012a32810101c09c01012832810401c12b33412932412702410001c12563412433412231c11002811101011d01c11c62412192c12032911f32611e31a11b31410f02a10c02911a01a05800811833411131c11031c11501c11301c11102411001811633011432411203010f01c0d200c10d63410c3280e500c0d201810301010201c10732810902810101010201c10700c0d232810401c09c01c09c00c10201c10431810302810101810a33410831810603410502410001c145c3814492c14363614263513f63413d63213c62a13a62613662013433613333512c33412632a12332911932811731410e03610b0350ff02a0e700e0e400d0d900c0570080e33280b30340f86340ef3340e231c0ce0340e13340f23280cd0280b101c0e93340e831c0b00280af0280dd3280ad0100f992c0f86200f732a0e63290dc3280563140c201e0bc01d0ac01c08f0080ed3340c80340ab01c0ec3340c70340eb3340c60340a901c0d26280a80100e13340f23280a701c0e66340e531c0a60280dd3280a40100a30100a20100ef6200ee32a0e93290dc3280ed31e0ec31d0eb3140c001e0bb01d0a101c08e0080a001c0d232809f01c0e96340e833409e02809d01c0d232809b01c0e66340e53340c403409a0280990280dd32809701009601c09501c0df0100de6200dd3140bf0120ba01109301008b0080db01c0920100e392c0e26200e132a0e03290dc3280da3140d602a0d10290be01e0b901d09101c08a0080d83340cd3280d70340d60100d23280b801c0d23280b701c09c0100d23280b601c0d46340d33340d131c0b50280ca3280cb6200ca31400d0080cf92c0ce6200cd32a0cc3290c93280c831e0c731d0c63140c50290c40110550080bf0280bf0280a30100bf0280c23340c13280ab31c0c00340be0100ba3280ba3280ba3280b602809c01c09c01c09c01c0b83280b70280b60100bc6340bb3340b931c0b503409901c0ae3280a50280980100970280a801c0a002809f01009401c0af6200ae3140ad01e09d01d09301c0540080a30280a202809c31c0970280a801c09d32809b01009401c0a53140a401e0a001d09301c0a30120a200809c01c0a032809f02809c01c09d32809b02809401c09531409400809962009831409701e09601d09301c0920080b392c0b26200b132a0b03290ac3280ab31e0aa31d0a93140a702a0a60290a102809e01209a01109101005300808b01c08b01c08c01c08c31808d02408b01c08f32808e02808a0100fdc380fc92c0fb6360fa6350f66340f562a0f46290f36200f13360f03350ea3340e731e0e431d0d931c0523140d50360d00350c30340bd02a0b402909002808900807832806b02807733407332808531c07632806a02807b32806902807d63407162807e33408132806803406e01c07e93007b33407d33005a02805901005600c07b62907a62507962007832907732507631407501e05601a06201205f00e07333006702806101006602807133006502805801006402806e01c06631c06901c06602406b32906a31406802505a01d06701206501106400806202806101005d01c05d01c05d01c05f32805e02805c01005a32805902805801c05401000d01c05401c05632805502805301c08792c08663508463108362008233508033107f32a07c32907432807231e07031d06f31406d02a06c02906302806001e05b01a05701205200e00d01c05001003732804f00c01401c04d32401301c04b01c03f62001b31e01231d00631404c01204a00d04732402901c02801c04763402702801901c04601004331801a02803601c01801c00d31c04362802502801701c04201002402801601c03f62003501e03101d02201c00300803c02402e01c02d01c03c33403032801131c03302803b01c02001803862003731401a01d03601102500d03500802d02800d01c03362603262003131402e02a03002601d01201001100b00802d31802d62802331400d00802801802832801800c01831c02331400d00802e31f02c31b02b31502a31402901f02701b02601302500f02400902200802032800f31c01f01c01d02801800c01831c01b62001a31e01902601701a01600801401801301001262001102601001d00f01a00900800d01c00a01000a31800c62400b02800901000701800662000531e00431900300804e62104962004832b04532704431f04131b04031503e31403d02b03a02703901f03401e02f01d02101c01e01b01c01301501200e01100800900200841c92d40d92c40962b3e76273db6213cd6203c832b3ab32a39e32936e32835132733431f2fb31e2df31d2af31528731426702b20c02a1ea0291a401f14701b0fe01308800f0510090010080000c9 17 5 12 11 1 5
def s20Data := fun i => decodeNode 11 23 0xcaa0e98e42832683a63d074ca21298d41d334844651088c660e98f41e31d83c639078c620ec9680132b81cc69060ca20c99441832781c63f038c7a0719a41431b81c65503cca607b1041032881e63303a4b000e1c40a92c81466d0298ac00e1c3e89367d126afa0ca202c9640332a807268fa189200c9a4006207d0c68ff8c79f431a3fc31d7d1258fe1881fc194bf831c7d1268fd0ca1fa8083f401e7d1268fc8075f44963e962a7d2c52fa5881f600f3ec6287d2c50fa8c51f480e3e8627003870f724d9ee1943e30287c7264f718d9ee00e3e06327b803af700d1ee80cbdc621002630f6a4b5e718f3d73197af258f398ade749a3d301c7a6c4ef3807de71943cf03479e036f3988000e1c3c992c792c52f25881e499580192d758652f14c79e2c963ac62175864cf00c95e018f3c0620758656eb0c7dd64963bb62077663aeb18a1db98e3b801076e636eb18a1d99983b332476662aeb24b1d73103ae32575c632eb8c51d6015bac32a002638eaa4b5cf98eba701174f258e7d8adcf80e3a462773ec42e7e4b1d0b1039f02b73e652004c79cd98d39b011736c42dbcc7dca31439831b728026e50c71ca807b946206df258e45881c898fb6f92c70ec54e1cc51c380938701170ec40e20c79c400438801070e636dbe4b1bf31537e01c706c4cdf8ca9bf19337e0116fc01adf8c55b7b10b756206ea63edd58a1bc98db750136ea638dd803dba98a36f92c6e0c40dc0c75b818a37001f6de6500070e1a94963526366a4c6ad4a4b1b43103686346a4668d98ca9a931a3643296a5258d81881b0194b603286a4668d78c51a931a35a3286b6050d68049a931a3580116a5258d4d881a99953530086a6020d48c9c0098e350c3866b26ccd40a1a6c9933501c696c48d298d99ac9a34662868e038d198c99ab1033562468666ccd4cd59ac9633b62a676c4ccec0419e99333b314676668cd40419c99933563466c068cd80959a98f801324664638cca4b57e192b2d62465c648cb8c7596c962fc62b5f9258ca588194b152fc93464c038c9989d7e31a32432b5f9268c798d18f31431f32863e020c78c9d7e49630862a610c52c20c718cb10318628610630c598a18a98a308628626024c218a188808b0862061263cc24c758498a30c31c612638c28021848083083265f862abf24b180b1530101060664cc040458098a2fc01f5f8650bf40d17e80dafc31e002638bea4b57018f2f631d5ec638bda4b170315ae09345e4038bc989d70195ae092c5de652b8004176993ae092c5ca628b9404972808ae56205cc010b98041729932e001f5c0650b840d17080dae031d002660b7b0e15849b2b00285b7264ac0ca16c0142d8931560054b500a56a0142d4930560050b4a4c168b102b062859e66cac0cd5583132cb314596668ac0c71640082c8332560050b1a4c16298f2b0028587260b04cd16098eab092c56e038af98995b80e2bc62556e03cae00755c00e2b862456e638ac0cd15a18e2b4029560c68ac40d158812ab0315002648aba4b5441932aa325554648aaa4b144315a8831c54f258a9588152b1528801c546c4ea218814e80f29d01d53a628a780714eb12a88634536656a218d14b99429801052e64ea20c554419229492c51e648a498a94780e29062551e628a224c14680fa88328512038a280d14480da88314002638a18c6142c9626831c506c629a189140b14a6831c4fec4a9a18813419427c3314d06549a0c913c994a6892c4ea6329d4c513a9942683284e664a9a18a1373142703304dc6489b8c793419826b3244d663a9a18a13498a26802b00202099803132b10a0d01e4b60389880392d80e26000d4b60249700452e00825c00c4b6c40834cad06b1a2570104ae64e834c7d06c9625231a4a4054948c750680825031b41ac50934c912698aa0d00c496c40924c652498a20d02b41a66891407122813a0d01f41b2588fcc511f808a3f00847e03c8340711e80da0d62046c03c8d80751b18a23801c46c0108d806506b122323284640488c804d0680c22f01045ec4089cc791398ca2702644e03a89c0691380c22800844e0248358810f98ca1f02643e03487c0650f80422001843e0228358a10d00821c02443402086802506b1020e31e41c63a8380410ab1021431c41c6508480750700c21031c41e0108380210681500162b3d7268824c7104b139eb01840ec427ac06902b101eb32b3d6c68804ca1009939eb0243fe63e7acc98fd98a1fb01a3f663c7acc98fc00d1f831d3d72607c9890fa98e1f20103e60507c8c54f5b129ec3143d8c487b4c90f680f1ec3143d60520070e0d2c9b1a531c3cf2646964b0d2b121e463634ac406958a0efb121df3283be66c694cd4d2c961d362a3a6c4c74d880e998c1d832a3a662874cc60ea00e1d402a3a66686940d0e89929a531e34ac48728cd0e51941cb028396048728c74d2c961c262a384c50718c98e118a1c2028386034708c70d298a1a56303680206f8cc0da18c1bc3283686306e4060dc8141b431c36a6386d8090da8081b403634a6386c80d4d2b131a662034c0206b8c98d318a1a601234c022698068d40041a801034c0106980d0d280f801c382912585218d8a431a94892c33ac406740a8ceb1a14862a290c52521880a419b148335290668658ca8a431a194329291258620070c8b1018832a310652621880c500818c31431403c628ca0c418a188328290650610070c280e1840362906506080d4a44961736202e66545ccc78b998e9733142e60545cc078b980e9736202e86285d0078ba00417401c2e60685218d0b699a16d3282dc0505b80a0b680f1486342ce6505a8ca0b380e1680342ce03a5224b0a7b1014f32a29e65253d880b018a16032829e62853c0a8a781494f0282b603c53cca0ac80e94f6202a0628540078a800e9503142a4010548070a800415001c29e038520ca0a499214a018296038528070a480414801b00265051b0e07fc960ff6361fec6a3fe4b0a03101406341fe6504f98c87fb150ff034276c4c3fcca09c01413893026ec403fcc909a99b0ff3351ff2584b58809699512d31e25a6344b4c509699a0ff33424e6504a8c909399412802424e6543fd8d09219a1243291fe63848a4b08d19491a3262346344680708eb1211c314234034468ca07f99a1183141fe66043c0708a99210f01c22606043c0908800c11001c21e06c3fd8d08619410c0351fe6684000a08498c10000c20e0684000908018c1010282020384080608080e10002a1fe0260070e044c96089636112c6a2264b07bb100f732a1eec682258a844b148896201126503c8cd84499a8896201d66543acc787598e8eb3141d66682258d07419a0e831e112c68394cd07298e88992c1b4c40368ca86d1948da0101bec40374c506e9940da01c1b6628368c704499a0d60341ac0203580d844b1a0d13341a2650348c706881a88992c188c40310ca8621948c4620194628328ca06218f0c431d1886283100a4620088c40341126682f8ca05f01a0be02817e0202f80a844b1a0b533416a6502e8c705a9940b602816c0202d80d05a81488992c122c40244ca84899489162015a6282b40785699409131e12263a244c504880e0a802a122052244c505100f0a20121440102880a04899409f02813e024244ca04d80e09c0281360222458804918a09201e12403a248c504a00409401c124010248040488140893281140502280904598c08c01c1160202280204480780192c0a4c6a148c7042b188526200a466a148ca04099885232a0a52601f4cc03e9948526290eac4a1d58803a9948753250ea6281d40783a9940523300e663c148cc03898e8523140a40381b80a8290148523290c8628190070348128640120c8048198044320040640280a40501840403080f0523280b80501700702e80805c01a0a46501600a02c00e0580120a465014c0a02980e05401c0a601c1480240080805000c09ec42008c902680904a01c09601a1298800119580263408c020118c9c0118f802628084020108c6c0118a80262007e6280080ac0119a03b01c07604e00807c0131003531406a0220d40201a80f002626060c400c0c501801303001d00463e0898a01698d82231504462808807c1119402801b04402608803c110048223140460100880700119401f01c03e0360080a00e80980262002c63c0580980b18e01801a02c0100580480100c014010026c4003c0980780e80f01a01e02200807006b120090280126300280400480480201800ec4000cc780198c80300800601000802000864800 i
def s20States := dagTrace s20Mask s20Words 7 s20Data
def s20Moves := @dagMoves 25 []
theorem s20Autos : DagMovesOK s20Mask s20Goal 25 s20Moves :=
  @dagMovesOfCheck 25 s20Mask s20Goal [] rfl
def s20Cut := dagKnownCloses s20Goal s20Cuts
def s20Tags := dagTraceTags s20Mask 63 (dagTagBases s20Words 0xfffff8000000000000000fe03f800003f80000000001fc000fe00000000007f0003f80fe03f800000000fffc0000000000000007ffe0000000000000003fff 0x81020408102040810a142850a142850942850a142850a14142850a142850a140204081020408102c183060c183060c060c183060c1830603060c183060c183 63) 7 s20Data
def s20Check := dagCheckNode s20Mask s20Goal none s20Cut 1066 s20States s20Moves s20Links (0x2e160885820160605816160185800160b8542215080541815058540615000542e140885020140605016140185000140b8482212080481812058480612000482e0f0883c200f0603c160f0183c000f0b834220d08034180d05834060d000342e0a08828200a06028160a01828000a0b8082202080081802058080602000082e01088042001060041601018040001,63) s20Tags
def s20Root (token : Nat) : Bool :=
  let state := rootState s20Words 7 token
  !dagAllowedRoot [] state.2.1 || dagLocal s20Mask s20Goal none s20Cut state ||
    dagRef 1066 s20States s20Moves s20Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20RootsCheckBlock0 : treeBlock 0 32 s20Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20RootsCheckBlock32 : treeBlock 32 32 s20Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20RootsCheckBlock64 : treeBlock 64 32 s20Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20RootsCheckBlock96 : treeBlock 96 32 s20Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20RootsCheckBlock128 : treeBlock 128 32 s20Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20RootsCheckBlock160 : treeBlock 160 32 s20Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20RootsCheckBlock192 : treeBlock 192 32 s20Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20RootsCheckBlock224 : treeBlock 224 32 s20Root = true := by decide +kernel
theorem s20RootsCheck : treeBlock 0 256 s20Root = true := (@treeBlock_merge 0 128 128 s20Root (@treeBlock_merge 0 64 64 s20Root (@treeBlock_merge 0 32 32 s20Root s20RootsCheckBlock0 s20RootsCheckBlock32) (@treeBlock_merge 64 32 32 s20Root s20RootsCheckBlock64 s20RootsCheckBlock96)) (@treeBlock_merge 128 64 64 s20Root (@treeBlock_merge 128 32 32 s20Root s20RootsCheckBlock128 s20RootsCheckBlock160) (@treeBlock_merge 192 32 32 s20Root s20RootsCheckBlock192 s20RootsCheckBlock224)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock0 : treeBlock 0 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock8 : treeBlock 8 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock16 : treeBlock 16 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock24 : treeBlock 24 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock32 : treeBlock 32 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock40 : treeBlock 40 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock48 : treeBlock 48 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock56 : treeBlock 56 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock64 : treeBlock 64 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock72 : treeBlock 72 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock80 : treeBlock 80 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock88 : treeBlock 88 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock96 : treeBlock 96 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock104 : treeBlock 104 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock112 : treeBlock 112 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock120 : treeBlock 120 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock128 : treeBlock 128 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock136 : treeBlock 136 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock144 : treeBlock 144 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock152 : treeBlock 152 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock160 : treeBlock 160 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock168 : treeBlock 168 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock176 : treeBlock 176 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock184 : treeBlock 184 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock192 : treeBlock 192 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock200 : treeBlock 200 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock208 : treeBlock 208 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock216 : treeBlock 216 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock224 : treeBlock 224 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock232 : treeBlock 232 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock240 : treeBlock 240 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock248 : treeBlock 248 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock256 : treeBlock 256 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock264 : treeBlock 264 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock272 : treeBlock 272 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock280 : treeBlock 280 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock288 : treeBlock 288 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock296 : treeBlock 296 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock304 : treeBlock 304 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock312 : treeBlock 312 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock320 : treeBlock 320 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock328 : treeBlock 328 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock336 : treeBlock 336 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock344 : treeBlock 344 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock352 : treeBlock 352 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock360 : treeBlock 360 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock368 : treeBlock 368 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock376 : treeBlock 376 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock384 : treeBlock 384 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock392 : treeBlock 392 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock400 : treeBlock 400 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock408 : treeBlock 408 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock416 : treeBlock 416 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock424 : treeBlock 424 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock432 : treeBlock 432 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock440 : treeBlock 440 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock448 : treeBlock 448 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock456 : treeBlock 456 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock464 : treeBlock 464 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock472 : treeBlock 472 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock480 : treeBlock 480 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock488 : treeBlock 488 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock496 : treeBlock 496 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock504 : treeBlock 504 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock512 : treeBlock 512 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock520 : treeBlock 520 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock528 : treeBlock 528 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock536 : treeBlock 536 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock544 : treeBlock 544 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock552 : treeBlock 552 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock560 : treeBlock 560 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock568 : treeBlock 568 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock576 : treeBlock 576 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock584 : treeBlock 584 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock592 : treeBlock 592 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock600 : treeBlock 600 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock608 : treeBlock 608 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock616 : treeBlock 616 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock624 : treeBlock 624 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock632 : treeBlock 632 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock640 : treeBlock 640 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock648 : treeBlock 648 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock656 : treeBlock 656 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock664 : treeBlock 664 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock672 : treeBlock 672 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock680 : treeBlock 680 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock688 : treeBlock 688 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock696 : treeBlock 696 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock704 : treeBlock 704 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock712 : treeBlock 712 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock720 : treeBlock 720 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock728 : treeBlock 728 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock736 : treeBlock 736 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock744 : treeBlock 744 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock752 : treeBlock 752 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock760 : treeBlock 760 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock768 : treeBlock 768 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock776 : treeBlock 776 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock784 : treeBlock 784 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock792 : treeBlock 792 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock800 : treeBlock 800 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock808 : treeBlock 808 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock816 : treeBlock 816 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock824 : treeBlock 824 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock832 : treeBlock 832 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock840 : treeBlock 840 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock848 : treeBlock 848 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock856 : treeBlock 856 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock864 : treeBlock 864 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock872 : treeBlock 872 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock880 : treeBlock 880 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock888 : treeBlock 888 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock896 : treeBlock 896 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock904 : treeBlock 904 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock912 : treeBlock 912 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock920 : treeBlock 920 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock928 : treeBlock 928 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock936 : treeBlock 936 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock944 : treeBlock 944 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock952 : treeBlock 952 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock960 : treeBlock 960 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock968 : treeBlock 968 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock976 : treeBlock 976 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock984 : treeBlock 984 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock992 : treeBlock 992 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock1000 : treeBlock 1000 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock1008 : treeBlock 1008 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock1016 : treeBlock 1016 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock1024 : treeBlock 1024 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock1032 : treeBlock 1032 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock1040 : treeBlock 1040 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock1048 : treeBlock 1048 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock1056 : treeBlock 1056 8 s20Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20NodesBlock1064 : treeBlock 1064 2 s20Check = true := by decide +kernel
theorem s20Nodes : treeBlock 0 1066 s20Check = true := (@treeBlock_merge 0 536 530 s20Check (@treeBlock_merge 0 264 272 s20Check (@treeBlock_merge 0 128 136 s20Check (@treeBlock_merge 0 64 64 s20Check (@treeBlock_merge 0 32 32 s20Check (@treeBlock_merge 0 16 16 s20Check (@treeBlock_merge 0 8 8 s20Check s20NodesBlock0 s20NodesBlock8) (@treeBlock_merge 16 8 8 s20Check s20NodesBlock16 s20NodesBlock24)) (@treeBlock_merge 32 16 16 s20Check (@treeBlock_merge 32 8 8 s20Check s20NodesBlock32 s20NodesBlock40) (@treeBlock_merge 48 8 8 s20Check s20NodesBlock48 s20NodesBlock56))) (@treeBlock_merge 64 32 32 s20Check (@treeBlock_merge 64 16 16 s20Check (@treeBlock_merge 64 8 8 s20Check s20NodesBlock64 s20NodesBlock72) (@treeBlock_merge 80 8 8 s20Check s20NodesBlock80 s20NodesBlock88)) (@treeBlock_merge 96 16 16 s20Check (@treeBlock_merge 96 8 8 s20Check s20NodesBlock96 s20NodesBlock104) (@treeBlock_merge 112 8 8 s20Check s20NodesBlock112 s20NodesBlock120)))) (@treeBlock_merge 128 64 72 s20Check (@treeBlock_merge 128 32 32 s20Check (@treeBlock_merge 128 16 16 s20Check (@treeBlock_merge 128 8 8 s20Check s20NodesBlock128 s20NodesBlock136) (@treeBlock_merge 144 8 8 s20Check s20NodesBlock144 s20NodesBlock152)) (@treeBlock_merge 160 16 16 s20Check (@treeBlock_merge 160 8 8 s20Check s20NodesBlock160 s20NodesBlock168) (@treeBlock_merge 176 8 8 s20Check s20NodesBlock176 s20NodesBlock184))) (@treeBlock_merge 192 32 40 s20Check (@treeBlock_merge 192 16 16 s20Check (@treeBlock_merge 192 8 8 s20Check s20NodesBlock192 s20NodesBlock200) (@treeBlock_merge 208 8 8 s20Check s20NodesBlock208 s20NodesBlock216)) (@treeBlock_merge 224 16 24 s20Check (@treeBlock_merge 224 8 8 s20Check s20NodesBlock224 s20NodesBlock232) (@treeBlock_merge 240 8 16 s20Check s20NodesBlock240 (@treeBlock_merge 248 8 8 s20Check s20NodesBlock248 s20NodesBlock256)))))) (@treeBlock_merge 264 136 136 s20Check (@treeBlock_merge 264 64 72 s20Check (@treeBlock_merge 264 32 32 s20Check (@treeBlock_merge 264 16 16 s20Check (@treeBlock_merge 264 8 8 s20Check s20NodesBlock264 s20NodesBlock272) (@treeBlock_merge 280 8 8 s20Check s20NodesBlock280 s20NodesBlock288)) (@treeBlock_merge 296 16 16 s20Check (@treeBlock_merge 296 8 8 s20Check s20NodesBlock296 s20NodesBlock304) (@treeBlock_merge 312 8 8 s20Check s20NodesBlock312 s20NodesBlock320))) (@treeBlock_merge 328 32 40 s20Check (@treeBlock_merge 328 16 16 s20Check (@treeBlock_merge 328 8 8 s20Check s20NodesBlock328 s20NodesBlock336) (@treeBlock_merge 344 8 8 s20Check s20NodesBlock344 s20NodesBlock352)) (@treeBlock_merge 360 16 24 s20Check (@treeBlock_merge 360 8 8 s20Check s20NodesBlock360 s20NodesBlock368) (@treeBlock_merge 376 8 16 s20Check s20NodesBlock376 (@treeBlock_merge 384 8 8 s20Check s20NodesBlock384 s20NodesBlock392))))) (@treeBlock_merge 400 64 72 s20Check (@treeBlock_merge 400 32 32 s20Check (@treeBlock_merge 400 16 16 s20Check (@treeBlock_merge 400 8 8 s20Check s20NodesBlock400 s20NodesBlock408) (@treeBlock_merge 416 8 8 s20Check s20NodesBlock416 s20NodesBlock424)) (@treeBlock_merge 432 16 16 s20Check (@treeBlock_merge 432 8 8 s20Check s20NodesBlock432 s20NodesBlock440) (@treeBlock_merge 448 8 8 s20Check s20NodesBlock448 s20NodesBlock456))) (@treeBlock_merge 464 32 40 s20Check (@treeBlock_merge 464 16 16 s20Check (@treeBlock_merge 464 8 8 s20Check s20NodesBlock464 s20NodesBlock472) (@treeBlock_merge 480 8 8 s20Check s20NodesBlock480 s20NodesBlock488)) (@treeBlock_merge 496 16 24 s20Check (@treeBlock_merge 496 8 8 s20Check s20NodesBlock496 s20NodesBlock504) (@treeBlock_merge 512 8 16 s20Check s20NodesBlock512 (@treeBlock_merge 520 8 8 s20Check s20NodesBlock520 s20NodesBlock528))))))) (@treeBlock_merge 536 264 266 s20Check (@treeBlock_merge 536 128 136 s20Check (@treeBlock_merge 536 64 64 s20Check (@treeBlock_merge 536 32 32 s20Check (@treeBlock_merge 536 16 16 s20Check (@treeBlock_merge 536 8 8 s20Check s20NodesBlock536 s20NodesBlock544) (@treeBlock_merge 552 8 8 s20Check s20NodesBlock552 s20NodesBlock560)) (@treeBlock_merge 568 16 16 s20Check (@treeBlock_merge 568 8 8 s20Check s20NodesBlock568 s20NodesBlock576) (@treeBlock_merge 584 8 8 s20Check s20NodesBlock584 s20NodesBlock592))) (@treeBlock_merge 600 32 32 s20Check (@treeBlock_merge 600 16 16 s20Check (@treeBlock_merge 600 8 8 s20Check s20NodesBlock600 s20NodesBlock608) (@treeBlock_merge 616 8 8 s20Check s20NodesBlock616 s20NodesBlock624)) (@treeBlock_merge 632 16 16 s20Check (@treeBlock_merge 632 8 8 s20Check s20NodesBlock632 s20NodesBlock640) (@treeBlock_merge 648 8 8 s20Check s20NodesBlock648 s20NodesBlock656)))) (@treeBlock_merge 664 64 72 s20Check (@treeBlock_merge 664 32 32 s20Check (@treeBlock_merge 664 16 16 s20Check (@treeBlock_merge 664 8 8 s20Check s20NodesBlock664 s20NodesBlock672) (@treeBlock_merge 680 8 8 s20Check s20NodesBlock680 s20NodesBlock688)) (@treeBlock_merge 696 16 16 s20Check (@treeBlock_merge 696 8 8 s20Check s20NodesBlock696 s20NodesBlock704) (@treeBlock_merge 712 8 8 s20Check s20NodesBlock712 s20NodesBlock720))) (@treeBlock_merge 728 32 40 s20Check (@treeBlock_merge 728 16 16 s20Check (@treeBlock_merge 728 8 8 s20Check s20NodesBlock728 s20NodesBlock736) (@treeBlock_merge 744 8 8 s20Check s20NodesBlock744 s20NodesBlock752)) (@treeBlock_merge 760 16 24 s20Check (@treeBlock_merge 760 8 8 s20Check s20NodesBlock760 s20NodesBlock768) (@treeBlock_merge 776 8 16 s20Check s20NodesBlock776 (@treeBlock_merge 784 8 8 s20Check s20NodesBlock784 s20NodesBlock792)))))) (@treeBlock_merge 800 136 130 s20Check (@treeBlock_merge 800 64 72 s20Check (@treeBlock_merge 800 32 32 s20Check (@treeBlock_merge 800 16 16 s20Check (@treeBlock_merge 800 8 8 s20Check s20NodesBlock800 s20NodesBlock808) (@treeBlock_merge 816 8 8 s20Check s20NodesBlock816 s20NodesBlock824)) (@treeBlock_merge 832 16 16 s20Check (@treeBlock_merge 832 8 8 s20Check s20NodesBlock832 s20NodesBlock840) (@treeBlock_merge 848 8 8 s20Check s20NodesBlock848 s20NodesBlock856))) (@treeBlock_merge 864 32 40 s20Check (@treeBlock_merge 864 16 16 s20Check (@treeBlock_merge 864 8 8 s20Check s20NodesBlock864 s20NodesBlock872) (@treeBlock_merge 880 8 8 s20Check s20NodesBlock880 s20NodesBlock888)) (@treeBlock_merge 896 16 24 s20Check (@treeBlock_merge 896 8 8 s20Check s20NodesBlock896 s20NodesBlock904) (@treeBlock_merge 912 8 16 s20Check s20NodesBlock912 (@treeBlock_merge 920 8 8 s20Check s20NodesBlock920 s20NodesBlock928))))) (@treeBlock_merge 936 64 66 s20Check (@treeBlock_merge 936 32 32 s20Check (@treeBlock_merge 936 16 16 s20Check (@treeBlock_merge 936 8 8 s20Check s20NodesBlock936 s20NodesBlock944) (@treeBlock_merge 952 8 8 s20Check s20NodesBlock952 s20NodesBlock960)) (@treeBlock_merge 968 16 16 s20Check (@treeBlock_merge 968 8 8 s20Check s20NodesBlock968 s20NodesBlock976) (@treeBlock_merge 984 8 8 s20Check s20NodesBlock984 s20NodesBlock992))) (@treeBlock_merge 1000 32 34 s20Check (@treeBlock_merge 1000 16 16 s20Check (@treeBlock_merge 1000 8 8 s20Check s20NodesBlock1000 s20NodesBlock1008) (@treeBlock_merge 1016 8 8 s20Check s20NodesBlock1016 s20NodesBlock1024)) (@treeBlock_merge 1032 16 18 s20Check (@treeBlock_merge 1032 8 8 s20Check s20NodesBlock1032 s20NodesBlock1040) (@treeBlock_merge 1048 8 10 s20Check s20NodesBlock1048 (@treeBlock_merge 1056 8 2 s20Check s20NodesBlock1056 s20NodesBlock1064))))))))

theorem s20Roots : dagCheckRoots s20Mask s20Goal none s20Cut []
    (dagRef 1066 s20States s20Moves s20Links 0) s20Words 7 = true := s20RootsCheck
theorem s20Known : Known s20Cuts := extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s19Stock) s15Stock) s18Stock) s8Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Stock : Lower s20Mask s20Words s20Goal 8 := by
  apply lowerDag _ _ _ _ s20Autos _ _ _ s20Known _ s20Roots s20Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s20Words; decide +kernel
  · decide +kernel
  · simp only [s20Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel


def s21Mask : Nat := 33553439
def s21Goal : Nat := 7644182
def s21Words : List Nat := [31, 31744, 1015808, 1082369, 2164738, 4329476, 8658952, 17317904, 32505856]
def s21Fact : Nat × List Nat × Nat × Nat := (s21Mask, s21Words, 9, s21Goal)
def s21Cuts : List (Nat × List Nat × Nat × Nat) := [s9Fact, s10Fact, s16Fact, s17Fact, s20Fact]
def s21Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s21Data := fun i => decodeNode 1 2 0x0 i
def s21States := dagTrace s21Mask s21Words 8 s21Data
def s21Moves := @dagMoves 25 []
theorem s21Autos : DagMovesOK s21Mask s21Goal 25 s21Moves :=
  @dagMovesOfCheck 25 s21Mask s21Goal [] rfl
def s21Cut := dagKnownCloses s21Goal s21Cuts
def s21Tags := dagTraceTags s21Mask 100 (dagTagBases s21Words 0xfffffffc00000000000000000000000000000000003ff0000000000003ff003ff0000000000ffc00000000000000000ffc00003ff000000000000000003ff00000ffc00ffc00ffc000000000000003ffffc0000000000000000000000003ffffc0000000000000000000000003fffffff 0xc0300c0300c0300c0300c0300a4290a4290a4290a4290a42904090240902409024090240902120481204812048120481204809024090240902409024090240040100401004010040100401380e0380e0380e0380e0380e00701c0701c0701c0701c0701c00c0300c0300c0300c0300c03 100) 8 s21Data
def s21Check := dagCheckNode s21Mask s21Goal none s21Cut 0 s21States s21Moves s21Links (0xc0582e16098582216080581c160605816160185800160c0542e15098542215080541c150605416150185400150c0502e14098502214080501c140605016140185000140c0482e12098482212080481c120604816120184800120c03c2e0f0983c220f0803c1c0f0603c160f0183c000f0c0342e0d09834220d080341c0d06034160d01834000d0c0282e0a09828220a080281c0a06028160a01828000a0c0102e04098102204080101c040601016040181000040c0082e02098082202080081c020600816020180800020c0042e01098042201080041c01060041601018040001,100) s21Tags
def s21Root (token : Nat) : Bool :=
  let state := rootState s21Words 8 token
  !dagAllowedRoot [] state.2.1 || dagLocal s21Mask s21Goal none s21Cut state ||
    dagRef 0 s21States s21Moves s21Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21RootsCheckBlock0 : treeBlock 0 32 s21Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21RootsCheckBlock32 : treeBlock 32 32 s21Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21RootsCheckBlock64 : treeBlock 64 32 s21Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21RootsCheckBlock96 : treeBlock 96 32 s21Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21RootsCheckBlock128 : treeBlock 128 32 s21Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21RootsCheckBlock160 : treeBlock 160 32 s21Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21RootsCheckBlock192 : treeBlock 192 32 s21Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21RootsCheckBlock224 : treeBlock 224 32 s21Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21RootsCheckBlock256 : treeBlock 256 32 s21Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21RootsCheckBlock288 : treeBlock 288 32 s21Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21RootsCheckBlock320 : treeBlock 320 32 s21Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21RootsCheckBlock352 : treeBlock 352 32 s21Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21RootsCheckBlock384 : treeBlock 384 32 s21Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21RootsCheckBlock416 : treeBlock 416 32 s21Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21RootsCheckBlock448 : treeBlock 448 32 s21Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21RootsCheckBlock480 : treeBlock 480 32 s21Root = true := by decide +kernel
theorem s21RootsCheck : treeBlock 0 512 s21Root = true := (@treeBlock_merge 0 256 256 s21Root (@treeBlock_merge 0 128 128 s21Root (@treeBlock_merge 0 64 64 s21Root (@treeBlock_merge 0 32 32 s21Root s21RootsCheckBlock0 s21RootsCheckBlock32) (@treeBlock_merge 64 32 32 s21Root s21RootsCheckBlock64 s21RootsCheckBlock96)) (@treeBlock_merge 128 64 64 s21Root (@treeBlock_merge 128 32 32 s21Root s21RootsCheckBlock128 s21RootsCheckBlock160) (@treeBlock_merge 192 32 32 s21Root s21RootsCheckBlock192 s21RootsCheckBlock224))) (@treeBlock_merge 256 128 128 s21Root (@treeBlock_merge 256 64 64 s21Root (@treeBlock_merge 256 32 32 s21Root s21RootsCheckBlock256 s21RootsCheckBlock288) (@treeBlock_merge 320 32 32 s21Root s21RootsCheckBlock320 s21RootsCheckBlock352)) (@treeBlock_merge 384 64 64 s21Root (@treeBlock_merge 384 32 32 s21Root s21RootsCheckBlock384 s21RootsCheckBlock416) (@treeBlock_merge 448 32 32 s21Root s21RootsCheckBlock448 s21RootsCheckBlock480))))

theorem s21Nodes : treeBlock 0 0 s21Check = true := rfl

theorem s21Roots : dagCheckRoots s21Mask s21Goal none s21Cut []
    (dagRef 0 s21States s21Moves s21Links 0) s21Words 8 = true := s21RootsCheck
theorem s21Known : Known s21Cuts := extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s20Stock) s17Stock) s16Stock) s10Stock) s9Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Stock : Lower s21Mask s21Words s21Goal 9 := by
  apply lowerDag _ _ _ _ s21Autos _ _ _ s21Known _ s21Roots s21Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s21Words; decide +kernel
  · decide +kernel
  · simp only [s21Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel


def s22Mask : Nat := 28115776
def s22Goal : Nat := 2360064
def s22Words : List Nat := [832, 851968, 2162752, 8651008, 17302016, 27262976]
def s22Fact : Nat × List Nat × Nat × Nat := (s22Mask, s22Words, 6, s22Goal)
def s22Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd6d49ca117b9ac5a92831ca418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Stock : Lower s22Mask s22Words s22Goal 6 := by
  apply lowerRelabelMasked s22Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)


def s23Mask : Nat := 32441280
def s23Goal : Nat := 6554368
def s23Words : List Nat := [960, 983040, 2162752, 4325504, 8651008, 17302016, 31457280]
def s23Fact : Nat × List Nat × Nat × Nat := (s23Mask, s23Words, 7, s23Goal)
def s23Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact, s22Fact]
def s23Links := dagLookupLinks 0x1860b0c06161c2078403070e0a2c141818b0306003c0017e12fb0df60bdc97b06f605ec0bd817b02f605ec0ba5b7406e805ce1b9c1720ee30dc22b8037002e005be1b7076d86d915b01b6016b86d515a81b4c36982d20d9e3b3c16782cd1565bac435692ab15560aa835502a90d4c3a981518ea305460a8074ba69325241a481488691051c3a343450e8815100a1c33eaa7d04fa09cd539067204e219b8736866c0cd8099113186620cc0297c32f82564caa195412a065404a23938726864c0c8e591832302450c8a090c521824304860908321023c347808ec31c8a39047208d871a8633144cd89811302241446188c1100e1f0c3e087c10f061c143808701092a110c220840308020d1c1a083030586081bdf97b82f609ea13bcc7742ee05d91bb0175c2eb05d4139e573c0e781c7438647082e101c10b8206f86df01bd0b7246e40dc05b70b6456c80d885b1036016956d205a30b32a6640cc81961b2c06580cb018e431c06342c6058c0316162c0c5058a031406280c50188130466080c101810afe25fc0bf05754aea05d02b8116f0ade05bc0b7056b1ad2259c4b1916302c2257c4af815e0aba15740ae815c0ab425642ac055802ae155c0ab055602aa15540a7994f0284d5080a085410282050029f093d0a7814f009e013b0a7604ec09d053a027404d889b012b5a5604ac09489280a4e148c89105220242147868f011e023a147408e051a1234046808920f9c9f013d46790cf109e203c02749ce809d0039c27304de41ac835806a08d40198832c26580cb0196032c06580c24984030805ca4b9016c32d425a80b5016432c4252b0a31146028825100a10938526c24d8097212a224c4490490111e1238246848d0118122464214830900320003e8c7c08f801ec23d807a08f401e423c807900e471c8039006e20d821a8434846808ca3194032045f28bc117422c905710ac114c6290450109e113c027044c109041200238447008c11142228045008a011402280431086010c0210441087280e401c8038087000dc21b0436006a10cc4198032085480a80150028105000a00140027084e009c0138027004a209400ea004c8004 0x6618a1933280e98a1a062863ccd19f328674ca196628634ca19a634630cd198634624c617d01c6598d184328608c617701c62cc719363463d8c0a80245ec0600e3340aa4b19062963d8958e620634ca58c325610c758b3144440a84e0295ec0697601251402188328620c718962861ccd18631c5d4041846285d004180010600c7182628604ca17f0104740317d31c4840917a0105e80717b3285e40717501c5d40717531c5dcca1760285d0041720285c404029c386864d59e9316724b19b6356658c59762a6558a594620260cd80c335648ca991329628ca18532660cc797e31a384c51100361340d57c02a5e00997301e5c00696e012438045490080340d16c624560c71210302480a16b31c5a40716b3285a4ca16c9345a8c716801c55cca13e024598070286202a8c514d00809e4b14c3142440a80b0295900796301d588071230123580215f324550c709003447c0415e31c578ca15f634574ca15c0104780415a0244f00611c0104740908d01c4740302692c560ca9573142300a80a0295580693d00e50c0353b00c3540202592c550ca95131422c0a8090294980755301a46c0491800d34c0215000c540c715131c53c0911a0103640314d0100924b14c3142280a80802952c069460114e8038d1008514070070340140a0dc01c0100a02392c51d8812631d518c514502a0180a403028494049110085080a14231c50d8a141034500071350283700712c0104d00a1330280898813901e4dc0753201c4a4021310284e40413731c4b80407f31421d881353144d0049330114c8041310082380411d31c4b80a0216204b0c512b008288060aa3244a40402092c4f98813d31e4f0c753b31c4e8c513802a4d80a5300284bc0492d0114a8041280084998a125028370c711d31c2540a11e0102a8c608e01c4780611d00c07e4b123620240ca92231d484c692031447c0a91c01e46c0751a00845c0a11731c4618a1160344540a11331c2a8c91126300080a11101c5ba4b41b92c5b58ad6762759588561620580cad5b327564c7d5531e548c754e315528c514902b2240a80102952007d4401d4fc06d2701a49004d1901245003d100093400201c0343d8c70a80303d18a0870104324b1076203d4c78f931d3ccc70e73141300a4c702633c074c701a2b004892008318030aa318428c70c50244240710501c30c090c43184158a0f201c41e4d1066303c4ca0c20244100701a92c409894e63143580a848029404078ab012244020fe3243b4c70a9034298040fd31c3f4ca0fe6343f0ca0fb010294040f96343e0090bf018290040c100c1fc040f462011c074c101a3c00388d0083c8040f03280664b0f632a3d4ca4f33283c4c50d502a1180a4ef01a338044c000e230020a10282800401892c3b4ca8ea31434c0a8450293b0068a30122b80449e01022c020ea31c3a40909d01005e4b0e7329398c50d102a1100a4e501a2f80388a00838cc70e2630380040de010078c50d9008075880dc31436c048da011360040d2008288040d43242840a0d2024071880df326374c94d7324358c50a9029354048d3011344020473281324d0cf634338c70cc018328040ca01c330ca0cb034324070c131c2d8040bd01c288040c631c2f00a0aa01c2d4040c401c2d0040c36242cc040c1328280040bd0102a8c90bc3182e0040a001c2e00a0a20102d0c60136202d8c74b531a2ccc50a00112c80201292c31d8a4c5626309880c031e2fcc74be3142ec0a8ba0292e4048b70112c4040b00082b8ca0a20102a8c90a10102940409f010294060a2018045880a101e2800389f0080424b0ac6292ad880a932a2a0c68a73142980a8a401e28c0749e01c2740209b0342680a00202825007093628254ca08f01c25c0408e0102500409562424cc908d0102380708e31823c0908d01c03588096325248c74913142400a48c01222c0448a00843a4b40f92c4358ad0b62942189d03621401880ff32b3e8c9cf731f3b8c78eb31d3a0c54e43143840acd002a10c0a4cd01f32006caf01a2b404c9c01226403c980092240207f31c1f98a03a32821c0407d6341d0cd0863240a0040830101e188084329208c984831409c0481a01102c020723281fc0407e3181f58807331e190c6446314108074260120640440a0081e98805e32916cc64453140dc07425012060044090081e98a0693281e18807131e1b8c746731c110c502401205c0440800818cc907592c1d18807331e1c8c74713140580a44101d0fc064070081be4b05e6291b98805d31e168c684e31408c0482a0110180203a6201a0c5005008164c603a6201a0c50040080540606c6211ad8806a31f168c6c6931519cc506601f0fc06c360130d003c0e00900c0202201c184040210101858a06493418d8d06232808007060010164c605e934174cd05831807c0405962815804059628154040540101658a0530100e8ca05431c150c705431c1598a05532814cc705b9341698d05862815ccd052010078040506280e8ca01d01013e4c04e3280700404731c12cc704962411cca04c62912989848620118c784531d110c50020081098a016334104ca03e024054ca03d01c054ca03c01c0500701401c0f4ca03c02804c0403a3280fd8d03e334048c703b0280e4070110100cc030376340d8cd0320180400403331c0bc0a02e01c0ccca0310280b40402e01c0bcca03101c0b80402e01c0bcca02d01c0d18d0323280c00d02c01c0a8cd028028088060226280840701e31c0758902792c0998a825629091880230290800981f01e0700201101c054060140100500701532804c0701132806a4b01962a0618a417620058ca8120260400780d008038ca00d010010040053140100200b620028c780931d020c500701e0180740301c0080208592d2064b08062b1f18a87b6291e5884776201d8cac7032a1b4ca46532817cc9c5c31f144c6c4d31510cc504002b0e009c3501f0ac06c2901306c0480f011030024010085bc1cd0f0722201c400033 15 5 12 9 1 5
def s23Data := fun i => decodeNode 9 21 0x24d6e0c519f328cfc98dc0ca33b25970635b831a6698c6e0c699862ab831a6598a6e0c4170634c99955c0ca6e0c538b625c5b1062cca71664b8b314c59945c18a30c63988334c318e618c9ae0c518431eb83145fcca2fe63980010bf98d5c0c72fa05570328bc80e5e8072f204d70328ba0145d0c72ea0217401eb80145c4042e20357007300496c418ae2126968328b598e5a0ca2d2039686278800e5998862003d6201db100e5898822065710634ae194578ca2b80215c32788012568c7e2065556314ab00d558c7a206555301aa998ec40c729e63950024a798ac400429a6294b01aa598a4400ae2003f10620a298a5140aa8a03b10628a018e5080d2800394001b883104a0c7a5063b2831c9418a4a0042720552831c9b814ca0c526202531011988084c40226205128012940144b8046506292b008958084a0042520112801a883144940a24a027106208d18ec68c6a346291a02a8d00c4740323a03d1a01d8d00446804a20c511531c8b81a4540a22a01f1031c89b18444072220131007200496a258ad132590c6294498e42407212c4e89934823184118a20a0390462144b12c0407a02c408932b44b1a3ecca1fa650fb0107d993a258d1f0048f831f449953bcca5dec40f4328778083c8c51de650f001a7798f224ca9d8034ec31d4498e3a4091d262a893297298a394069ca6288931c71b183880ad12020e032668808378c95a2628d80126c008b60021b2020d83246898a344049a2648d401168812348021a2054896346718e33807d12650c90346480e32807192036896295818e31989960038c462461b102c0ca18263cb031d5818a2c00417a630bc02a58014ac004960050b80115818eac8c6964630b4314590042c804160010b001a449942b804d12c529d6204e9922a8ca93a6349d3144e8152740614a03c9d01d4e80c2880793e01c9f0084f80e2740213a024890344d01426803d12012890104b992a2989126020943244998ea28c51140528a0244698c2380711a0248a01145004228021120e2000104399221a4b402652820104199320a4b002c56010103f98c1f9880fac540162900b141e988402c4078620009958064b0e2c407131e3898e9c4c50e26540192c373101b8ca402c42666203318f998c54cc628683143300f998ca00326860634301941818a0c20206032700c9a174cd0ba63e019342931a1498a0b2c50523342931414cca0a66385431c29808148c6c02c505093027194138c5402c524431c25b1311189092c40443282398f110c74886284431400b14104ca082056016341c99a0e4ca0780503c0281c9940e80707204e016341b19a0d807c02c682c328199940b0070620682c3281680e0b80705a0382c01b0099a0a804c020502892c0e3150718a438c401c0290e3140840704204c1c01e0e18e0798903a0101c01200c960418a820c521062008195040ca0260381401c09813040ca02203c10011009940340401a012016200118f008c74046280201e0100e808c50080100401c010040080200206600 i
def s23States := dagTrace s23Mask s23Words 6 s23Data
def s23Moves := @dagMoves 25 []
theorem s23Autos : DagMovesOK s23Mask s23Goal 25 s23Moves :=
  @dagMovesOfCheck 25 s23Mask s23Goal [] rfl
def s23Cut := dagKnownCloses s23Goal s23Cuts
def s23Tags := dagTraceTags s23Mask 35 (dagTagBases s23Words 0x1fff80000000001fc00001fc07ffe000000003f800000000fe000000003fff 0x183060c182850a1428204081020142850a14142850a14e1c3870e03060c183 35) 6 s23Data
def s23Check := dagCheckNode s23Mask s23Goal none s23Cut 418 s23States s23Moves s23Links (0x30160b8582616088582016038580c160c0542e15098542215080540e150305430120b8482612088482012038480c120c0242e09098242209080240e090302430080b8202608088202008038200c08,35) s23Tags
def s23Root (token : Nat) : Bool :=
  let state := rootState s23Words 6 token
  !dagAllowedRoot [] state.2.1 || dagLocal s23Mask s23Goal none s23Cut state ||
    dagRef 418 s23States s23Moves s23Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23RootsCheckBlock0 : treeBlock 0 32 s23Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23RootsCheckBlock32 : treeBlock 32 32 s23Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23RootsCheckBlock64 : treeBlock 64 32 s23Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23RootsCheckBlock96 : treeBlock 96 32 s23Root = true := by decide +kernel
theorem s23RootsCheck : treeBlock 0 128 s23Root = true := (@treeBlock_merge 0 64 64 s23Root (@treeBlock_merge 0 32 32 s23Root s23RootsCheckBlock0 s23RootsCheckBlock32) (@treeBlock_merge 64 32 32 s23Root s23RootsCheckBlock64 s23RootsCheckBlock96))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock0 : treeBlock 0 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock8 : treeBlock 8 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock16 : treeBlock 16 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock24 : treeBlock 24 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock32 : treeBlock 32 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock40 : treeBlock 40 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock48 : treeBlock 48 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock56 : treeBlock 56 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock64 : treeBlock 64 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock72 : treeBlock 72 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock80 : treeBlock 80 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock88 : treeBlock 88 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock96 : treeBlock 96 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock104 : treeBlock 104 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock112 : treeBlock 112 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock120 : treeBlock 120 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock128 : treeBlock 128 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock136 : treeBlock 136 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock144 : treeBlock 144 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock152 : treeBlock 152 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock160 : treeBlock 160 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock168 : treeBlock 168 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock176 : treeBlock 176 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock184 : treeBlock 184 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock192 : treeBlock 192 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock200 : treeBlock 200 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock208 : treeBlock 208 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock216 : treeBlock 216 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock224 : treeBlock 224 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock232 : treeBlock 232 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock240 : treeBlock 240 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock248 : treeBlock 248 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock256 : treeBlock 256 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock264 : treeBlock 264 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock272 : treeBlock 272 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock280 : treeBlock 280 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock288 : treeBlock 288 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock296 : treeBlock 296 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock304 : treeBlock 304 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock312 : treeBlock 312 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock320 : treeBlock 320 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock328 : treeBlock 328 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock336 : treeBlock 336 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock344 : treeBlock 344 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock352 : treeBlock 352 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock360 : treeBlock 360 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock368 : treeBlock 368 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock376 : treeBlock 376 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock384 : treeBlock 384 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock392 : treeBlock 392 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock400 : treeBlock 400 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock408 : treeBlock 408 8 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23NodesBlock416 : treeBlock 416 2 s23Check = true := by decide +kernel
theorem s23Nodes : treeBlock 0 418 s23Check = true := (@treeBlock_merge 0 208 210 s23Check (@treeBlock_merge 0 104 104 s23Check (@treeBlock_merge 0 48 56 s23Check (@treeBlock_merge 0 24 24 s23Check (@treeBlock_merge 0 8 16 s23Check s23NodesBlock0 (@treeBlock_merge 8 8 8 s23Check s23NodesBlock8 s23NodesBlock16)) (@treeBlock_merge 24 8 16 s23Check s23NodesBlock24 (@treeBlock_merge 32 8 8 s23Check s23NodesBlock32 s23NodesBlock40))) (@treeBlock_merge 48 24 32 s23Check (@treeBlock_merge 48 8 16 s23Check s23NodesBlock48 (@treeBlock_merge 56 8 8 s23Check s23NodesBlock56 s23NodesBlock64)) (@treeBlock_merge 72 16 16 s23Check (@treeBlock_merge 72 8 8 s23Check s23NodesBlock72 s23NodesBlock80) (@treeBlock_merge 88 8 8 s23Check s23NodesBlock88 s23NodesBlock96)))) (@treeBlock_merge 104 48 56 s23Check (@treeBlock_merge 104 24 24 s23Check (@treeBlock_merge 104 8 16 s23Check s23NodesBlock104 (@treeBlock_merge 112 8 8 s23Check s23NodesBlock112 s23NodesBlock120)) (@treeBlock_merge 128 8 16 s23Check s23NodesBlock128 (@treeBlock_merge 136 8 8 s23Check s23NodesBlock136 s23NodesBlock144))) (@treeBlock_merge 152 24 32 s23Check (@treeBlock_merge 152 8 16 s23Check s23NodesBlock152 (@treeBlock_merge 160 8 8 s23Check s23NodesBlock160 s23NodesBlock168)) (@treeBlock_merge 176 16 16 s23Check (@treeBlock_merge 176 8 8 s23Check s23NodesBlock176 s23NodesBlock184) (@treeBlock_merge 192 8 8 s23Check s23NodesBlock192 s23NodesBlock200))))) (@treeBlock_merge 208 104 106 s23Check (@treeBlock_merge 208 48 56 s23Check (@treeBlock_merge 208 24 24 s23Check (@treeBlock_merge 208 8 16 s23Check s23NodesBlock208 (@treeBlock_merge 216 8 8 s23Check s23NodesBlock216 s23NodesBlock224)) (@treeBlock_merge 232 8 16 s23Check s23NodesBlock232 (@treeBlock_merge 240 8 8 s23Check s23NodesBlock240 s23NodesBlock248))) (@treeBlock_merge 256 24 32 s23Check (@treeBlock_merge 256 8 16 s23Check s23NodesBlock256 (@treeBlock_merge 264 8 8 s23Check s23NodesBlock264 s23NodesBlock272)) (@treeBlock_merge 280 16 16 s23Check (@treeBlock_merge 280 8 8 s23Check s23NodesBlock280 s23NodesBlock288) (@treeBlock_merge 296 8 8 s23Check s23NodesBlock296 s23NodesBlock304)))) (@treeBlock_merge 312 56 50 s23Check (@treeBlock_merge 312 24 32 s23Check (@treeBlock_merge 312 8 16 s23Check s23NodesBlock312 (@treeBlock_merge 320 8 8 s23Check s23NodesBlock320 s23NodesBlock328)) (@treeBlock_merge 336 16 16 s23Check (@treeBlock_merge 336 8 8 s23Check s23NodesBlock336 s23NodesBlock344) (@treeBlock_merge 352 8 8 s23Check s23NodesBlock352 s23NodesBlock360))) (@treeBlock_merge 368 24 26 s23Check (@treeBlock_merge 368 8 16 s23Check s23NodesBlock368 (@treeBlock_merge 376 8 8 s23Check s23NodesBlock376 s23NodesBlock384)) (@treeBlock_merge 392 16 10 s23Check (@treeBlock_merge 392 8 8 s23Check s23NodesBlock392 s23NodesBlock400) (@treeBlock_merge 408 8 2 s23Check s23NodesBlock408 s23NodesBlock416))))))

theorem s23Roots : dagCheckRoots s23Mask s23Goal none s23Cut []
    (dagRef 418 s23States s23Moves s23Links 0) s23Words 6 = true := s23RootsCheck
theorem s23Known : Known s23Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s22Stock) s0Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Stock : Lower s23Mask s23Words s23Goal 7 := by
  apply lowerDag _ _ _ _ s23Autos _ _ _ s23Known _ s23Roots s23Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s23Words; decide +kernel
  · decide +kernel
  · simp only [s23Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s24Mask : Nat := 31359904
def s24Goal : Nat := 5538592
def s24Words : List Nat := [928, 950272, 1081376, 4325504, 8651008, 17302016, 30408704]
def s24Fact : Nat × List Nat × Nat × Nat := (s24Mask, s24Words, 7, s24Goal)
def s24Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact]
def s24Links := dagLookupLinks 0x14a0a40d08e841401a004f867c13c1992cc066013009614a0a4c3260920c9024051a38d046062c3122880c30a1810a1850428210300480040020010008004001fc2fe07743b05d80ea17312fd1744ba05b12d816c0b225902b89544aa0540aa01484a0250027853c09c14e0258d282940490a4812408e247023051808a145022811408a045022811408a03b51d80e8274039091d88c044121090808403e21e08f007423a01c08e007003611a08d006423201710b805822c01508a80122004 0x739347031c6e0286c01c703346e3346c3347293c716406f3286d0346b0285001c686286701c6131c590185e31c4e0106131c4d0105c31c4c01c470105e328480105c3284901c4b01058028550105831c5531c59628570345601c54010480100592c506204f3144e02a4d01e4c01d490114b0084801c480104931c4702804c386992c666326562a6462963620623366032a5f3295d31e5b31d5a3141a03601035530265201e5101d4a01c460122f0083e6282601c430282501c416284001c3e6343931c3631c2a01c220103931c210103231c2001c363283462833630323281d01c1f0102801c2d01c2c0102a328280280392c26629256202431d233142202a2101e2001d1d0111f0081d31c1b63002c38449354292c3f6323d62a3c6293b6203a3363832a373293531e3131d303142f036090352e0292b0262901e2701d1e01c1c0121a0081462811628146280c3280f628116340f6340c32805010070280703403010050280302818c3817936169351592c13636126351062a0e6290d6200b3360a3290931408035060290401202011010086a07b4507a190790003b 13 5 12 7 1 5
def s24Data := fun i => decodeNode 7 19 0x934e7279ad903599a70328d6669b80d3599a6c028d60f6024b233146701ccec65198aa3314c66208c66d18c730995463298c65178c7a31945c31d8c629198a2a18e58034a803950c72a808540268c03d1807633104b314960552c07a580ecb0089603918c723808480288e025181e8049a9a02887258698a2000e4063234c68f98a8d3149a6203466c68c71c9951a32934650d8c78d3143463064650c8c74d18a1a036340526807160082c02634650a8078d0142801d34c527d880f98e9f3143e0547c078f80e9f0083e03868c70e8091a63036010681e4061c019360326a064b00b141463602c6a058d08b15016341ec520588009940c3360265204c50081a810340e052040a02809010280602204020081d80 i
def s24States := dagTrace s24Mask s24Words 6 s24Data
def s24Moves := @dagMoves 25 []
theorem s24Autos : DagMovesOK s24Mask s24Goal 25 s24Moves :=
  @dagMovesOfCheck 25 s24Mask s24Goal [] rfl
def s24Cut := dagKnownCloses s24Goal s24Cuts
def s24Tags := dagTraceTags s24Mask 35 (dagTagBases s24Words 0x1ff800000000003e00001f003e0f800000000f83e007c00ffc000000007fff 0x18c6318c6294a5294a21084210818c6318c6000000000c6318c63042108421 35) 6 s24Data
def s24Check := dagCheckNode s24Mask s24Goal none s24Cut 116 s24States s24Moves s24Links (0x30160b8582616088580e160c0502e140985022140385030120b8482612088480e120c03c2e0f0983c220f0383c30090b8242609088240e090c0202e080982022080382030050b8142605088140e05,35) s24Tags
def s24Root (token : Nat) : Bool :=
  let state := rootState s24Words 6 token
  !dagAllowedRoot [] state.2.1 || dagLocal s24Mask s24Goal none s24Cut state ||
    dagRef 116 s24States s24Moves s24Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24RootsCheckBlock0 : treeBlock 0 32 s24Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24RootsCheckBlock32 : treeBlock 32 32 s24Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24RootsCheckBlock64 : treeBlock 64 32 s24Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24RootsCheckBlock96 : treeBlock 96 32 s24Root = true := by decide +kernel
theorem s24RootsCheck : treeBlock 0 128 s24Root = true := (@treeBlock_merge 0 64 64 s24Root (@treeBlock_merge 0 32 32 s24Root s24RootsCheckBlock0 s24RootsCheckBlock32) (@treeBlock_merge 64 32 32 s24Root s24RootsCheckBlock64 s24RootsCheckBlock96))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock0 : treeBlock 0 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock8 : treeBlock 8 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock16 : treeBlock 16 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock24 : treeBlock 24 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock32 : treeBlock 32 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock40 : treeBlock 40 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock48 : treeBlock 48 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock56 : treeBlock 56 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock64 : treeBlock 64 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock72 : treeBlock 72 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock80 : treeBlock 80 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock88 : treeBlock 88 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock96 : treeBlock 96 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock104 : treeBlock 104 8 s24Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24NodesBlock112 : treeBlock 112 4 s24Check = true := by decide +kernel
theorem s24Nodes : treeBlock 0 116 s24Check = true := (@treeBlock_merge 0 56 60 s24Check (@treeBlock_merge 0 24 32 s24Check (@treeBlock_merge 0 8 16 s24Check s24NodesBlock0 (@treeBlock_merge 8 8 8 s24Check s24NodesBlock8 s24NodesBlock16)) (@treeBlock_merge 24 16 16 s24Check (@treeBlock_merge 24 8 8 s24Check s24NodesBlock24 s24NodesBlock32) (@treeBlock_merge 40 8 8 s24Check s24NodesBlock40 s24NodesBlock48))) (@treeBlock_merge 56 32 28 s24Check (@treeBlock_merge 56 16 16 s24Check (@treeBlock_merge 56 8 8 s24Check s24NodesBlock56 s24NodesBlock64) (@treeBlock_merge 72 8 8 s24Check s24NodesBlock72 s24NodesBlock80)) (@treeBlock_merge 88 16 12 s24Check (@treeBlock_merge 88 8 8 s24Check s24NodesBlock88 s24NodesBlock96) (@treeBlock_merge 104 8 4 s24Check s24NodesBlock104 s24NodesBlock112))))

theorem s24Roots : dagCheckRoots s24Mask s24Goal none s24Cut []
    (dagRef 116 s24States s24Moves s24Links 0) s24Words 6 = true := s24RootsCheck
theorem s24Known : Known s24Cuts := extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s0Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Stock : Lower s24Mask s24Words s24Goal 7 := by
  apply lowerDag _ _ _ _ s24Autos _ _ _ s24Known _ s24Roots s24Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s24Words; decide +kernel
  · decide +kernel
  · simp only [s24Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    subst b
    decide +kernel


def s25Mask : Nat := 33522656
def s25Goal : Nat := 7635744
def s25Words : List Nat := [992, 1015808, 1081376, 2162752, 4325504, 8651008, 17302016, 32505856]
def s25Fact : Nat × List Nat × Nat × Nat := (s25Mask, s25Words, 8, s25Goal)
def s25Cuts : List (Nat × List Nat × Nat × Nat) := [s23Fact, s24Fact]
def s25Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s25Data := fun i => decodeNode 1 2 0x0 i
def s25States := dagTrace s25Mask s25Words 7 s25Data
def s25Moves := @dagMoves 25 []
theorem s25Autos : DagMovesOK s25Mask s25Goal 25 s25Moves :=
  @dagMovesOfCheck 25 s25Mask s25Goal [] rfl
def s25Cut := dagKnownCloses s25Goal s25Cuts
def s25Tags := dagTraceTags s25Mask 56 (dagTagBases s25Words 0xfffff800000000000000001fc000000007f0003f80fe00000000000001fc00000000000003f80fe0007f000007ffe00000000000001fffff 0xc183060c183060a142850a14285040810204081020142850a142850a0a142850a14285000000000000003870e1c3870e1c060c183060c183 56) 7 s25Data
def s25Check := dagCheckNode s25Mask s25Goal none s25Cut 0 s25States s25Moves s25Links (0xc0582e16098582216080580e160305830150b8542615088542015038540c150c0502e14098502214080500e140305030120b8482612088482012038480c120c03c2e0f0983c220f0803c0e0f0303c30090b8242609088242009038240c090c0202e08098202208080200e080302030050b8142605088142005038140c05,56) s25Tags
def s25Root (token : Nat) : Bool :=
  let state := rootState s25Words 7 token
  !dagAllowedRoot [] state.2.1 || dagLocal s25Mask s25Goal none s25Cut state ||
    dagRef 0 s25States s25Moves s25Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25RootsCheckBlock0 : treeBlock 0 32 s25Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25RootsCheckBlock32 : treeBlock 32 32 s25Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25RootsCheckBlock64 : treeBlock 64 32 s25Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25RootsCheckBlock96 : treeBlock 96 32 s25Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25RootsCheckBlock128 : treeBlock 128 32 s25Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25RootsCheckBlock160 : treeBlock 160 32 s25Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25RootsCheckBlock192 : treeBlock 192 32 s25Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25RootsCheckBlock224 : treeBlock 224 32 s25Root = true := by decide +kernel
theorem s25RootsCheck : treeBlock 0 256 s25Root = true := (@treeBlock_merge 0 128 128 s25Root (@treeBlock_merge 0 64 64 s25Root (@treeBlock_merge 0 32 32 s25Root s25RootsCheckBlock0 s25RootsCheckBlock32) (@treeBlock_merge 64 32 32 s25Root s25RootsCheckBlock64 s25RootsCheckBlock96)) (@treeBlock_merge 128 64 64 s25Root (@treeBlock_merge 128 32 32 s25Root s25RootsCheckBlock128 s25RootsCheckBlock160) (@treeBlock_merge 192 32 32 s25Root s25RootsCheckBlock192 s25RootsCheckBlock224)))

theorem s25Nodes : treeBlock 0 0 s25Check = true := rfl

theorem s25Roots : dagCheckRoots s25Mask s25Goal none s25Cut []
    (dagRef 0 s25States s25Moves s25Links 0) s25Words 7 = true := s25RootsCheck
theorem s25Known : Known s25Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s24Stock) s23Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Stock : Lower s25Mask s25Words s25Goal 8 := by
  apply lowerDag _ _ _ _ s25Autos _ _ _ s25Known _ s25Roots s25Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s25Words; decide +kernel
  · decide +kernel
  · simp only [s25Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s26Mask : Nat := 33522687
def s26Goal : Nat := 7635766
def s26Words : List Nat := [31, 992, 1015808, 1081377, 2162754, 4325508, 8651016, 17302032, 32505856]
def s26Fact : Nat × List Nat × Nat × Nat := (s26Mask, s26Words, 9, s26Goal)
def s26Cuts : List (Nat × List Nat × Nat × Nat) := [s25Fact, s9Fact]
def s26Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s26Data := fun i => decodeNode 1 2 0x0 i
def s26States := dagTrace s26Mask s26Words 8 s26Data
def s26Moves := @dagMoves 25 []
theorem s26Autos : DagMovesOK s26Mask s26Goal 25 s26Moves :=
  @dagMovesOfCheck 25 s26Mask s26Goal [] rfl
def s26Cut := dagKnownCloses s26Goal s26Cuts
def s26Tags := dagTraceTags s26Mask 99 (dagTagBases s26Words 0x7ffffff000000000000000000000000000007fc0000ff800000000003fe00007fc000000003fe000000000000000001ff00003fe000000000000000001ff00003fe00ff80001ff00000000000003ffff0000000000000000000000001ffffffc0000000000000000000000007ffffff 0x6030180c06030180c06030180a05028140a05028140a05028082412090482412090482412085028140a05028140a050281405028140a05028140a0502814008040201008040201008040270381c0e070381c0e070381c0180c06030180c06030180c0600c06030180c06030180c0603 99) 8 s26Data
def s26Check := dagCheckNode s26Mask s26Goal none s26Cut 0 s26States s26Moves s26Links (0x30160b8582616088582016038580c160185800160c0542e15098542215080540e150305406150005430140b8502614088502014038500c140185000140c0482e12098482212080480e1203048061200048300f0b83c260f0883c200f0383c0c0f0183c000f0c0242e09098242209080240e090302406090002430080b8202608088202008038200c080182000080c0142e05098142205080140e050301406050001430040b8102604088102004038100c040181000040c0082e02098082202080080e020300806020000830010b8042601088042001038040c01018040001,99) s26Tags
def s26Root (token : Nat) : Bool :=
  let state := rootState s26Words 8 token
  !dagAllowedRoot [] state.2.1 || dagLocal s26Mask s26Goal none s26Cut state ||
    dagRef 0 s26States s26Moves s26Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock0 : treeBlock 0 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock32 : treeBlock 32 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock64 : treeBlock 64 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock96 : treeBlock 96 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock128 : treeBlock 128 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock160 : treeBlock 160 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock192 : treeBlock 192 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock224 : treeBlock 224 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock256 : treeBlock 256 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock288 : treeBlock 288 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock320 : treeBlock 320 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock352 : treeBlock 352 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock384 : treeBlock 384 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock416 : treeBlock 416 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock448 : treeBlock 448 32 s26Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26RootsCheckBlock480 : treeBlock 480 32 s26Root = true := by decide +kernel
theorem s26RootsCheck : treeBlock 0 512 s26Root = true := (@treeBlock_merge 0 256 256 s26Root (@treeBlock_merge 0 128 128 s26Root (@treeBlock_merge 0 64 64 s26Root (@treeBlock_merge 0 32 32 s26Root s26RootsCheckBlock0 s26RootsCheckBlock32) (@treeBlock_merge 64 32 32 s26Root s26RootsCheckBlock64 s26RootsCheckBlock96)) (@treeBlock_merge 128 64 64 s26Root (@treeBlock_merge 128 32 32 s26Root s26RootsCheckBlock128 s26RootsCheckBlock160) (@treeBlock_merge 192 32 32 s26Root s26RootsCheckBlock192 s26RootsCheckBlock224))) (@treeBlock_merge 256 128 128 s26Root (@treeBlock_merge 256 64 64 s26Root (@treeBlock_merge 256 32 32 s26Root s26RootsCheckBlock256 s26RootsCheckBlock288) (@treeBlock_merge 320 32 32 s26Root s26RootsCheckBlock320 s26RootsCheckBlock352)) (@treeBlock_merge 384 64 64 s26Root (@treeBlock_merge 384 32 32 s26Root s26RootsCheckBlock384 s26RootsCheckBlock416) (@treeBlock_merge 448 32 32 s26Root s26RootsCheckBlock448 s26RootsCheckBlock480))))

theorem s26Nodes : treeBlock 0 0 s26Check = true := rfl

theorem s26Roots : dagCheckRoots s26Mask s26Goal none s26Cut []
    (dagRef 0 s26States s26Moves s26Links 0) s26Words 8 = true := s26RootsCheck
theorem s26Known : Known s26Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s9Stock) s25Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Stock : Lower s26Mask s26Words s26Goal 9 := by
  apply lowerDag _ _ _ _ s26Autos _ _ _ s26Known _ s26Roots s26Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s26Words; decide +kernel
  · decide +kernel
  · simp only [s26Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


def s27Mask : Nat := 33554431
def s27Goal : Nat := 7644982
def s27Words : List Nat := [31, 992, 31744, 1015808, 1082401, 2164802, 4329604, 8659208, 17318416, 32505856]
def s27Fact : Nat × List Nat × Nat × Nat := (s27Mask, s27Words, 10, s27Goal)
def s27Cuts : List (Nat × List Nat × Nat × Nat) := [s21Fact, s26Fact]
def s27Links := dagLookupLinks 0x0 0x0 1 1 1 1 1 0
def s27Data := fun i => decodeNode 1 2 0x0 i
def s27States := dagTrace s27Mask s27Words 9 s27Data
def s27Moves := @dagMoves 25 []
theorem s27Autos : DagMovesOK s27Mask s27Goal 25 s27Moves :=
  @dagMovesOfCheck 25 s27Mask s27Goal [] rfl
def s27Cut := dagKnownCloses s27Goal s27Cuts
def s27Tags := dagTraceTags s27Mask 156 (dagTagBases s27Words 0xfffffffff000000000000000000000000000000000000000000000000000fff000000fff000000000000000fff000fff000000fff000000000000fff000000000000000000000000000000fff000000fff000000000000000000000000000000fff000000fff000fff000fff000000fff000000000000000000ffffff000000000000000000000000000000000000000ffffff000000000000000000000000000000000000000fffffffff000000000000000000000000000000000000000fffffffff 0xc00c00c00c00c00c00c00c00c00c00c00c00c00a40a40a40a40a40a40a40a40a40a40a40a40a4040240240240240240240240240240240240240212812812812812812812812812812812812812809409409409409409409409409409409409409400100100100100100100100100100100100100138038038038038038038038038038038038038007007007007007007007007007007007007007000c00c00c00c00c00c00c00c00c00c00c00c00c003003003003003003003003003003003003003 156) 9 s27Data
def s27Check := dagCheckNode s27Mask s27Goal none s27Cut 0 s27States s27Moves s27Links (0xc0582e16098582216080581c16060581616038580c160185800160c0542e15098542215080541c15060541615038540c150185400150c0502e14098502214080501c14060501614038500c140185000140c0482e12098482212080481c12060481612038480c120184800120c03c2e0f0983c220f0803c1c0f0603c160f0383c0c0f0183c000f0c0342e0d09834220d080341c0d06034160d038340c0d01834000d0c0282e0a09828220a080281c0a06028160a038280c0a01828000a0c0242e09098242209080241c09060241609038240c090182400090c0202e08098202208080201c08060201608038200c080182000080c0142e05098142205080141c05060141605038140c050181400050c0102e04098102204080101c04060101604038100c040181000040c0082e02098082202080081c02060081602038080c020180800020c0042e01098042201080041c01060041601038040c01018040001,156) s27Tags
def s27Root (token : Nat) : Bool :=
  let state := rootState s27Words 9 token
  !dagAllowedRoot [] state.2.1 || dagLocal s27Mask s27Goal none s27Cut state ||
    dagRef 0 s27States s27Moves s27Links 0 token state

set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27RootsCheckBlock0 : treeBlock 0 32 s27Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27RootsCheckBlock32 : treeBlock 32 32 s27Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27RootsCheckBlock64 : treeBlock 64 32 s27Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27RootsCheckBlock96 : treeBlock 96 32 s27Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27RootsCheckBlock128 : treeBlock 128 32 s27Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27RootsCheckBlock160 : treeBlock 160 32 s27Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27RootsCheckBlock192 : treeBlock 192 32 s27Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27RootsCheckBlock224 : treeBlock 224 32 s27Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27RootsCheckBlock256 : treeBlock 256 32 s27Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27RootsCheckBlock288 : treeBlock 288 32 s27Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27RootsCheckBlock320 : treeBlock 320 32 s27Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27RootsCheckBlock352 : treeBlock 352 32 s27Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27RootsCheckBlock384 : treeBlock 384 32 s27Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27RootsCheckBlock416 : treeBlock 416 32 s27Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27RootsCheckBlock448 : treeBlock 448 32 s27Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27RootsCheckBlock480 : treeBlock 480 32 s27Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27RootsCheckBlock512 : treeBlock 512 32 s27Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27RootsCheckBlock544 : treeBlock 544 32 s27Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27RootsCheckBlock576 : treeBlock 576 32 s27Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27RootsCheckBlock608 : treeBlock 608 32 s27Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27RootsCheckBlock640 : treeBlock 640 32 s27Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27RootsCheckBlock672 : treeBlock 672 32 s27Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27RootsCheckBlock704 : treeBlock 704 32 s27Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27RootsCheckBlock736 : treeBlock 736 32 s27Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27RootsCheckBlock768 : treeBlock 768 32 s27Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27RootsCheckBlock800 : treeBlock 800 32 s27Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27RootsCheckBlock832 : treeBlock 832 32 s27Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27RootsCheckBlock864 : treeBlock 864 32 s27Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27RootsCheckBlock896 : treeBlock 896 32 s27Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27RootsCheckBlock928 : treeBlock 928 32 s27Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27RootsCheckBlock960 : treeBlock 960 32 s27Root = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27RootsCheckBlock992 : treeBlock 992 32 s27Root = true := by decide +kernel
theorem s27RootsCheck : treeBlock 0 1024 s27Root = true := (@treeBlock_merge 0 512 512 s27Root (@treeBlock_merge 0 256 256 s27Root (@treeBlock_merge 0 128 128 s27Root (@treeBlock_merge 0 64 64 s27Root (@treeBlock_merge 0 32 32 s27Root s27RootsCheckBlock0 s27RootsCheckBlock32) (@treeBlock_merge 64 32 32 s27Root s27RootsCheckBlock64 s27RootsCheckBlock96)) (@treeBlock_merge 128 64 64 s27Root (@treeBlock_merge 128 32 32 s27Root s27RootsCheckBlock128 s27RootsCheckBlock160) (@treeBlock_merge 192 32 32 s27Root s27RootsCheckBlock192 s27RootsCheckBlock224))) (@treeBlock_merge 256 128 128 s27Root (@treeBlock_merge 256 64 64 s27Root (@treeBlock_merge 256 32 32 s27Root s27RootsCheckBlock256 s27RootsCheckBlock288) (@treeBlock_merge 320 32 32 s27Root s27RootsCheckBlock320 s27RootsCheckBlock352)) (@treeBlock_merge 384 64 64 s27Root (@treeBlock_merge 384 32 32 s27Root s27RootsCheckBlock384 s27RootsCheckBlock416) (@treeBlock_merge 448 32 32 s27Root s27RootsCheckBlock448 s27RootsCheckBlock480)))) (@treeBlock_merge 512 256 256 s27Root (@treeBlock_merge 512 128 128 s27Root (@treeBlock_merge 512 64 64 s27Root (@treeBlock_merge 512 32 32 s27Root s27RootsCheckBlock512 s27RootsCheckBlock544) (@treeBlock_merge 576 32 32 s27Root s27RootsCheckBlock576 s27RootsCheckBlock608)) (@treeBlock_merge 640 64 64 s27Root (@treeBlock_merge 640 32 32 s27Root s27RootsCheckBlock640 s27RootsCheckBlock672) (@treeBlock_merge 704 32 32 s27Root s27RootsCheckBlock704 s27RootsCheckBlock736))) (@treeBlock_merge 768 128 128 s27Root (@treeBlock_merge 768 64 64 s27Root (@treeBlock_merge 768 32 32 s27Root s27RootsCheckBlock768 s27RootsCheckBlock800) (@treeBlock_merge 832 32 32 s27Root s27RootsCheckBlock832 s27RootsCheckBlock864)) (@treeBlock_merge 896 64 64 s27Root (@treeBlock_merge 896 32 32 s27Root s27RootsCheckBlock896 s27RootsCheckBlock928) (@treeBlock_merge 960 32 32 s27Root s27RootsCheckBlock960 s27RootsCheckBlock992)))))

theorem s27Nodes : treeBlock 0 0 s27Check = true := rfl

theorem s27Roots : dagCheckRoots s27Mask s27Goal none s27Cut []
    (dagRef 0 s27States s27Moves s27Links 0) s27Words 9 = true := s27RootsCheck
theorem s27Known : Known s27Cuts := extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s26Stock) s21Stock
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Stock : Lower s27Mask s27Words s27Goal 10 := by
  apply lowerDag _ _ _ _ s27Autos _ _ _ s27Known _ s27Roots s27Nodes
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s27Words; decide +kernel
  · decide +kernel
  · simp only [s27Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h

    rcases h with rfl | rfl <;> decide +kernel


end PEqualNP.Outside.L_meta_61035

open PEqualNP.Outside.L_meta_61035 in
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem PEqualNP.Outside.L_meta_61035 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 9 ∧ PEqualNP.Represents.Represents (fun u v : Fin 5 => (7644982 : ℕ).testBit (5 * u.val + v.val)) C) := by
  let raw : List (BitVec (5 * 5)) := [31, 992, 31744, 1015808, 32505856, 1082401, 2164802, 4329604, 8659208, 17318416]
  let target : BitVec (5 * 5) := 7644982
  have root := promiseLowerStock (raw := raw.map BitVec.toNat) (by decide +kernel) s27Stock
  refine promiseLower raw target _ ?_ ?_ root (by decide +kernel)
  · decide +kernel
  · decide +kernel
