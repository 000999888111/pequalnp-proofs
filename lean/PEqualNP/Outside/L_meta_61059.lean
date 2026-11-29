import PEqualNP.Defs

namespace PEqualNP.Outside.L_meta_61059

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
def sGoal : Nat := 0x32885d
def s0Mask : Nat := 0x63
abbrev s0Goal : Nat := sGoal &&& s0Mask
abbrev s0StockWords : List Nat := projectDAGStock s0Mask sBase [0, 1, 5, 6]
def s0Fact : (Nat × List Nat × Nat × Nat) := (s0Mask, s0StockWords, 3, s0Goal)
def s0Cuts : List (Nat × List Nat × Nat × Nat) := []
def s0Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s0Sample : (Nat × Nat) := (0x8180a00028180200, 4)
def s0Witnesses := unpackWitnesses s0StockWords []
def s0Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x820804 0x94a4b05 6 3 4 2 1 4
def s0Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x498a i
def s0Tags := dagTraceTags s0Mask 4 (dagTagBases s0StockWords 0xa5a5 0x9669 4) 2 s0Data
def s0States := dagTrace s0Mask s0StockWords 2 s0Data
def s0Move0Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a92838024188a6 5 i.val)
def s0Move0Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a92838024188a6 5 i.val)
def s0MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x2, 4), (0x1, 6)], [(0x40, 6), (0x20, 4)])], s0Move0Map, s0Move0Inverse)]
def s0Moves := dagMoves s0MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Autos : DagMovesOK s0Mask s0Goal 25 s0Moves := dagMovesOfCheck (by decide +kernel)
def s0Check := dagCheckNode s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) 3 s0States s0Moves s0Links s0Sample s0Tags
def s0RootAt (token : Nat) : Bool :=
  let s := rootState s0StockWords 2 token
  !dagAllowedRoot s0Witnesses s.2.1 || dagLocal s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s ||
  dagRef 3 s0States s0Moves s0Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0RootBlock0 : treeBlock 0 16 s0RootAt = true := by decide +kernel
theorem s0Roots : dagCheckRoots s0Mask s0Goal s0Chart (dagKnownCloses s0Goal s0Cuts) s0Witnesses (dagRef 3 s0States s0Moves s0Links 0) s0StockWords 2 = true := s0RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s0Block0 : treeBlock 0 3 s0Check = true := by decide +kernel
theorem s0Blocks : treeBlock 0 3 s0Check = true := s0Block0
theorem s0Known : Known s0Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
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
  · simp [s0Cuts]
def s1Mask : Nat := 0x14a
abbrev s1Goal : Nat := sGoal &&& s1Mask
abbrev s1StockWords : List Nat := projectDAGStock s1Mask sBase [0, 1, 6, 8]
def s1Fact : (Nat × List Nat × Nat × Nat) := (s1Mask, s1StockWords, 3, s1Goal)
def s1Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a9272990410023 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s1Stock : Lower s1Mask s1StockWords s1Goal 3 := by
  apply lowerRelabelMasked s1Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s2Mask : Nat := 0x18060
abbrev s2Goal : Nat := sGoal &&& s2Mask
abbrev s2StockWords : List Nat := projectDAGStock s2Mask sBase [1, 3, 5, 6]
def s2Fact : (Nat × List Nat × Nat × Nat) := (s2Mask, s2StockWords, 3, s2Goal)
def s2Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca2e6b16a4a0e41be02080a6 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s2Stock : Lower s2Mask s2StockWords s2Goal 3 := by
  apply lowerRelabelMasked s2Rows s0Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s3Mask : Nat := 0xe7
abbrev s3Goal : Nat := sGoal &&& s3Mask
abbrev s3StockWords : List Nat := projectDAGStock s3Mask sBase [0, 1, 5, 6, 7]
def s3Fact : (Nat × List Nat × Nat × Nat) := (s3Mask, s3StockWords, 4, s3Goal)
def s3Cuts : List (Nat × List Nat × Nat × Nat) := [s0Fact]
def s3Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 6, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 7, 1, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s3Sample : (Nat × Nat) := (0xa06008080e00008180e02028000e06028080200, 9)
def s3Witnesses := unpackWitnesses s3StockWords []
def s3Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xa28a28a05 0x4e3d2b1a09 6 3 4 3 1 4
def s3Data : (Nat → Nat × Nat) := fun i => decodeNode 1 5 0x1cd5a92 i
def s3Tags := dagTraceTags s3Mask 9 (dagTagBases s3StockWords 0x929212648db 0x5450c2abca1 9) 3 s3Data
def s3States := dagTrace s3Mask s3StockWords 3 s3Data
def s3MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s3Moves := dagMoves s3MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Autos : DagMovesOK s3Mask s3Goal 25 s3Moves := dagMovesOfCheck (by decide +kernel)
def s3Check := dagCheckNode s3Mask s3Goal s3Chart (dagKnownCloses s3Goal s3Cuts) 5 s3States s3Moves s3Links s3Sample s3Tags
def s3RootAt (token : Nat) : Bool :=
  let s := rootState s3StockWords 3 token
  !dagAllowedRoot s3Witnesses s.2.1 || dagLocal s3Mask s3Goal s3Chart (dagKnownCloses s3Goal s3Cuts) s ||
  dagRef 5 s3States s3Moves s3Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3RootBlock0 : treeBlock 0 32 s3RootAt = true := by decide +kernel
theorem s3Roots : dagCheckRoots s3Mask s3Goal s3Chart (dagKnownCloses s3Goal s3Cuts) s3Witnesses (dagRef 5 s3States s3Moves s3Links 0) s3StockWords 3 = true := s3RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Block0 : treeBlock 0 5 s3Check = true := by decide +kernel
theorem s3Blocks : treeBlock 0 5 s3Check = true := s3Block0
theorem s3Known : Known s3Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s0Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s3Stock : Lower s3Mask s3StockWords s3Goal 4 := by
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
    rcases h with rfl <;> decide +kernel
def s4Mask : Nat := 0x16b
abbrev s4Goal : Nat := sGoal &&& s4Mask
abbrev s4StockWords : List Nat := projectDAGStock s4Mask sBase [0, 1, 5, 6, 8]
def s4Fact : (Nat × List Nat × Nat × Nat) := (s4Mask, s4StockWords, 4, s4Goal)
def s4Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac5a927418a410c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s4Stock : Lower s4Mask s4StockWords s4Goal 4 := by
  apply lowerRelabelMasked s4Rows s3Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s5Mask : Nat := 0x700007
abbrev s5Goal : Nat := sGoal &&& s5Mask
abbrev s5StockWords : List Nat := projectDAGStock s5Mask sBase [0, 4, 5, 6, 7]
def s5Fact : (Nat × List Nat × Nat × Nat) := (s5Mask, s5StockWords, 4, s5Goal)
def s5Cuts : List (Nat × List Nat × Nat × Nat) := []
def s5Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 20, 21, 0, 0, 0, 0, 0, 0, 0, 0, 1, 22, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s5Sample : (Nat × Nat) := (0x8542c14008082c000b05402140b0080200, 8)
def s5Witnesses := unpackWitnesses s5StockWords []
def s5Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xe38e38c46 0x242f4798b1545c0d 6 3 5 3 1 4
def s5Data : (Nat → Nat × Nat) := fun i => decodeNode 1 6 0x21caa71a i
def s5Tags := dagTraceTags s5Mask 8 (dagTagBases s5StockWords 0x228855cc33 0x5aa5005aa5 8) 3 s5Data
def s5States := dagTrace s5Mask s5StockWords 3 s5Data
def s5Move0Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b84409ca307b9ac5a928398a41d6d4 5 i.val)
def s5Move0Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b84409ca307b9ac5a928398a41d6d4 5 i.val)
def s5MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x1, 20), (0x4, 19), (0x2, 21)], [(0x100000, 20), (0x400000, 21), (0x200000, 19)])], s5Move0Map, s5Move0Inverse)]
def s5Moves := dagMoves s5MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Autos : DagMovesOK s5Mask s5Goal 25 s5Moves := dagMovesOfCheck (by decide +kernel)
def s5Check := dagCheckNode s5Mask s5Goal s5Chart (dagKnownCloses s5Goal s5Cuts) 5 s5States s5Moves s5Links s5Sample s5Tags
def s5RootAt (token : Nat) : Bool :=
  let s := rootState s5StockWords 3 token
  !dagAllowedRoot s5Witnesses s.2.1 || dagLocal s5Mask s5Goal s5Chart (dagKnownCloses s5Goal s5Cuts) s ||
  dagRef 5 s5States s5Moves s5Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5RootBlock0 : treeBlock 0 32 s5RootAt = true := by decide +kernel
theorem s5Roots : dagCheckRoots s5Mask s5Goal s5Chart (dagKnownCloses s5Goal s5Cuts) s5Witnesses (dagRef 5 s5States s5Moves s5Links 0) s5StockWords 3 = true := s5RootBlock0
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s5Block0 : treeBlock 0 5 s5Check = true := by decide +kernel
theorem s5Blocks : treeBlock 0 5 s5Check = true := s5Block0
theorem s5Known : Known s5Cuts := (show Known [] from fun _ h => False.elim (List.not_mem_nil h))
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
  · simp [s5Cuts]
def s6Mask : Nat := 0xb0000b
abbrev s6Goal : Nat := sGoal &&& s6Mask
abbrev s6StockWords : List Nat := projectDAGStock s6Mask sBase [0, 4, 5, 6, 8]
def s6Fact : (Nat × List Nat × Nat × Nat) := (s6Mask, s6StockWords, 4, s6Goal)
def s6Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b5eb49ca307b9ac5a928398a410c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s6Stock : Lower s6Mask s6StockWords s6Goal 4 := by
  apply lowerRelabelMasked s6Rows s5Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s7Mask : Nat := 0xe0000e
abbrev s7Goal : Nat := sGoal &&& s7Mask
abbrev s7StockWords : List Nat := projectDAGStock s7Mask sBase [0, 4, 6, 7, 8]
def s7Fact : (Nat × List Nat × Nat × Nat) := (s7Mask, s7StockWords, 4, s7Goal)
def s7Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18a4e5183dcd62d4941cc5bd6c400c22 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s7Stock : Lower s7Mask s7StockWords s7Goal 4 := by
  apply lowerRelabelMasked s7Rows s3Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s8Mask : Nat := 0x738000
abbrev s8Goal : Nat := sGoal &&& s8Mask
abbrev s8StockWords : List Nat := projectDAGStock s8Mask sBase [3, 4, 5, 6, 7]
def s8Fact : (Nat × List Nat × Nat × Nat) := (s8Mask, s8StockWords, 4, s8Goal)
def s8Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c9cd62d4941cc520c410460f 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s8Stock : Lower s8Mask s8StockWords s8Goal 4 := by
  apply lowerRelabelMasked s8Rows s5Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s9Mask : Nat := 0xc63
abbrev s9Goal : Nat := sGoal &&& s9Mask
abbrev s9StockWords : List Nat := projectDAGStock s9Mask sBase [0, 1, 2, 5, 6]
def s9Fact : (Nat × List Nat × Nat × Nat) := (s9Mask, s9StockWords, 4, s9Goal)
def s9Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b9ac4a0e4500a312c26 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s9Stock : Lower s9Mask s9StockWords s9Goal 4 := by
  apply lowerRelabelMasked s9Rows s3Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s10Mask : Nat := 0x294a
abbrev s10Goal : Nat := sGoal &&& s10Mask
abbrev s10StockWords : List Nat := projectDAGStock s10Mask sBase [0, 1, 2, 6, 8]
def s10Fact : (Nat × List Nat × Nat × Nat) := (s10Mask, s10StockWords, 4, s10Goal)
def s10Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b98a49ca468d0202c26 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s10Stock : Lower s10Mask s10StockWords s10Goal 4 := by
  apply lowerRelabelMasked s10Rows s3Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s11Mask : Nat := 0x18063
abbrev s11Goal : Nat := sGoal &&& s11Mask
abbrev s11StockWords : List Nat := projectDAGStock s11Mask sBase [0, 1, 3, 5, 6]
def s11Fact : (Nat × List Nat × Nat × Nat) := (s11Mask, s11StockWords, 4, s11Goal)
def s11Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca2e6b16a4a0e48182313ca0 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s11Stock : Lower s11Mask s11StockWords s11Goal 4 := by
  apply lowerRelabelMasked s11Rows s3Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s12Mask : Nat := 0x18c60
abbrev s12Goal : Nat := sGoal &&& s12Mask
abbrev s12StockWords : List Nat := projectDAGStock s12Mask sBase [1, 2, 3, 5, 6]
def s12Fact : (Nat × List Nat × Nat × Nat) := (s12Mask, s12StockWords, 4, s12Goal)
def s12Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca2e6b1283906253ca102e06 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s12Stock : Lower s12Mask s12StockWords s12Goal 4 := by
  apply lowerRelabelMasked s12Rows s3Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s13Mask : Nat := 0x300063
abbrev s13Goal : Nat := sGoal &&& s13Mask
abbrev s13StockWords : List Nat := projectDAGStock s13Mask sBase [0, 1, 4, 5, 6]
def s13Fact : (Nat × List Nat × Nat × Nat) := (s13Mask, s13StockWords, 4, s13Goal)
def s13Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b84d5b4e5183dcd62d4941c83100b4 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s13Stock : Lower s13Mask s13StockWords s13Goal 4 := by
  apply lowerRelabelMasked s13Rows s5Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s14Mask : Nat := 0x6000c6
abbrev s14Goal : Nat := sGoal &&& s14Mask
abbrev s14StockWords : List Nat := projectDAGStock s14Mask sBase [0, 1, 4, 6, 7]
def s14Fact : (Nat × List Nat × Nat × Nat) := (s14Mask, s14StockWords, 4, s14Goal)
def s14Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd2728c1ee6b16a4a0a4b08e305426 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s14Stock : Lower s14Mask s14StockWords s14Goal 4 := by
  apply lowerRelabelMasked s14Rows s3Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s15Mask : Nat := 0x630006
abbrev s15Goal : Nat := sGoal &&& s15Mask
abbrev s15StockWords : List Nat := projectDAGStock s15Mask sBase [0, 3, 4, 6, 7]
def s15Fact : (Nat × List Nat × Nat × Nat) := (s15Mask, s15StockWords, 4, s15Goal)
def s15Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd2727b9ac5a928398a485423046c2 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s15Stock : Lower s15Mask s15StockWords s15Goal 4 := by
  apply lowerRelabelMasked s15Rows s3Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s16Mask : Nat := 0x318060
abbrev s16Goal : Nat := sGoal &&& s16Mask
abbrev s16StockWords : List Nat := projectDAGStock s16Mask sBase [1, 3, 4, 5, 6]
def s16Fact : (Nat × List Nat × Nat × Nat) := (s16Mask, s16StockWords, 4, s16Goal)
def s16Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bc0d5b4e517358b5250720c4103cb4 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s16Stock : Lower s16Mask s16StockWords s16Goal 4 := by
  apply lowerRelabelMasked s16Rows s5Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s17Mask : Nat := 0x6300c0
abbrev s17Goal : Nat := sGoal &&& s17Mask
abbrev s17StockWords : List Nat := projectDAGStock s17Mask sBase [1, 3, 4, 6, 7]
def s17Fact : (Nat × List Nat × Nat × Nat) := (s17Mask, s17StockWords, 4, s17Goal)
def s17Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd2727b9ac5a92829062b44e105606 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s17Stock : Lower s17Mask s17StockWords s17Goal 4 := by
  apply lowerRelabelMasked s17Rows s3Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s18Mask : Nat := 0xf0000f
abbrev s18Goal : Nat := sGoal &&& s18Mask
abbrev s18StockWords : List Nat := projectDAGStock s18Mask sBase [0, 4, 5, 6, 7, 8]
def s18Fact : (Nat × List Nat × Nat × Nat) := (s18Mask, s18StockWords, 5, s18Goal)
def s18Cuts : List (Nat × List Nat × Nat × Nat) := [s7Fact]
def s18Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 3, 20, 21, 0, 0, 0, 0, 0, 0, 0, 1, 22, 23, 1, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s18Sample : (Nat × Nat) := (0x2150b8502c03008082e000b8542c140080c2e020b0002c15008502e030b0080200, 15)
def s18Witnesses := unpackWitnesses s18StockWords []
def s18Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x1083522 0x78a162820e8039 5 2 11 2 1 3
def s18Data : (Nat → Nat × Nat) := fun i => decodeNode 2 13 0xc5162841d00e4 i
def s18Tags := dagTraceTags s18Mask 15 (dagTagBases s18StockWords 0x8420842842094a718c1ce7 0x1322113291120001bbb4889 15) 4 s18Data
def s18States := dagTrace s18Mask s18StockWords 4 s18Data
def s18MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s18Moves := dagMoves s18MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Autos : DagMovesOK s18Mask s18Goal 25 s18Moves := dagMovesOfCheck (by decide +kernel)
def s18Check := dagCheckNode s18Mask s18Goal s18Chart (dagKnownCloses s18Goal s18Cuts) 4 s18States s18Moves s18Links s18Sample s18Tags
def s18RootAt (token : Nat) : Bool :=
  let s := rootState s18StockWords 4 token
  !dagAllowedRoot s18Witnesses s.2.1 || dagLocal s18Mask s18Goal s18Chart (dagKnownCloses s18Goal s18Cuts) s ||
  dagRef 4 s18States s18Moves s18Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18RootBlock0 : treeBlock 0 32 s18RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18RootBlock32 : treeBlock 32 32 s18RootAt = true := by decide +kernel
theorem s18Roots : dagCheckRoots s18Mask s18Goal s18Chart (dagKnownCloses s18Goal s18Cuts) s18Witnesses (dagRef 4 s18States s18Moves s18Links 0) s18StockWords 4 = true := (@treeBlock_merge 0 32 32 s18RootAt s18RootBlock0 s18RootBlock32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Block0 : treeBlock 0 4 s18Check = true := by decide +kernel
theorem s18Blocks : treeBlock 0 4 s18Check = true := s18Block0
theorem s18Known : Known s18Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s7Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s18Stock : Lower s18Mask s18StockWords s18Goal 5 := by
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
    rcases h with rfl <;> decide +kernel
def s19Mask : Nat := 0x1b0001b
abbrev s19Goal : Nat := sGoal &&& s19Mask
abbrev s19StockWords : List Nat := projectDAGStock s19Mask sBase [0, 4, 5, 6, 8, 9]
def s19Fact : (Nat × List Nat × Nat × Nat) := (s19Mask, s19StockWords, 5, s19Goal)
def s19Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x16c5eb49ca307b9ac5a928398a220c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s19Stock : Lower s19Mask s19StockWords s19Goal 5 := by
  apply lowerRelabelMasked s19Rows s18Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s20Mask : Nat := 0x18c63
abbrev s20Goal : Nat := sGoal &&& s20Mask
abbrev s20StockWords : List Nat := projectDAGStock s20Mask sBase [0, 1, 2, 3, 5, 6]
def s20Fact : (Nat × List Nat × Nat × Nat) := (s20Mask, s20StockWords, 5, s20Goal)
def s20Cuts : List (Nat × List Nat × Nat × Nat) := [s9Fact, s11Fact]
def s20Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 11, 15, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 10, 16, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s20Sample : (Nat × Nat) := (0x503c0a0b0081820000283c020b0801814000083c200b050180a000803c140b028180200, 16)
def s20Witnesses := unpackWitnesses s20StockWords []
def s20Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s20Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s20Tags := dagTraceTags s20Mask 16 (dagTagBases s20StockWords 0x666699998888444422221111 0x36c9c9361248812448122481 16) 4 s20Data
def s20States := dagTrace s20Mask s20StockWords 4 s20Data
def s20MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s20Moves := dagMoves s20MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Autos : DagMovesOK s20Mask s20Goal 25 s20Moves := dagMovesOfCheck (by decide +kernel)
def s20Check := dagCheckNode s20Mask s20Goal s20Chart (dagKnownCloses s20Goal s20Cuts) 0 s20States s20Moves s20Links s20Sample s20Tags
def s20RootAt (token : Nat) : Bool :=
  let s := rootState s20StockWords 4 token
  !dagAllowedRoot s20Witnesses s.2.1 || dagLocal s20Mask s20Goal s20Chart (dagKnownCloses s20Goal s20Cuts) s ||
  dagRef 0 s20States s20Moves s20Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20RootBlock0 : treeBlock 0 32 s20RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20RootBlock32 : treeBlock 32 32 s20RootAt = true := by decide +kernel
theorem s20Roots : dagCheckRoots s20Mask s20Goal s20Chart (dagKnownCloses s20Goal s20Cuts) s20Witnesses (dagRef 0 s20States s20Moves s20Links 0) s20StockWords 4 = true := (@treeBlock_merge 0 32 32 s20RootAt s20RootBlock0 s20RootBlock32)
theorem s20Blocks : treeBlock 0 0 s20Check = true := rfl
theorem s20Known : Known s20Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s11Stock) s9Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s20Stock : Lower s20Mask s20StockWords s20Goal 5 := by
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
    rcases h with rfl | rfl <;> decide +kernel
def s21Mask : Nat := 0x318063
abbrev s21Goal : Nat := sGoal &&& s21Mask
abbrev s21StockWords : List Nat := projectDAGStock s21Mask sBase [0, 1, 3, 4, 5, 6]
def s21Fact : (Nat × List Nat × Nat × Nat) := (s21Mask, s21StockWords, 5, s21Goal)
def s21Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18804d5bda728b9ac5a92839062780b4 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s21Stock : Lower s21Mask s21StockWords s21Goal 5 := by
  apply lowerRelabelMasked s21Rows s18Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s22Mask : Nat := 0x6300c6
abbrev s22Goal : Nat := sGoal &&& s22Mask
abbrev s22StockWords : List Nat := projectDAGStock s22Mask sBase [0, 1, 3, 4, 6, 7]
def s22Fact : (Nat × List Nat × Nat × Nat) := (s22Mask, s22StockWords, 5, s22Goal)
def s22Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bd2727b9b08b16aad928298e418022 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s22Stock : Lower s22Mask s22StockWords s22Goal 5 := by
  apply lowerRelabelMasked s22Rows s20Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s23Mask : Nat := 0x5816b
abbrev s23Goal : Nat := sGoal &&& s23Mask
abbrev s23StockWords : List Nat := projectDAGStock s23Mask sBase [0, 1, 3, 5, 6, 8]
def s23Fact : (Nat × List Nat × Nat × Nat) := (s23Mask, s23StockWords, 6, s23Goal)
def s23Cuts : List (Nat × List Nat × Nat × Nat) := [s4Fact, s1Fact, s2Fact]
def s23Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 3, 6, 15, 0, 0, 0, 0, 0, 0, 0, 0, 1, 5, 8, 16, 18, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s23Sample : (Nat × Nat) := (0x403c0a060080c24000283c02060900c20000083c24060800c10000903c20060400c0a000803c10060280c0200, 20)
def s23Witnesses := unpackWitnesses s23StockWords []
def s23Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x8a1142284508a1142284418630c2184308610c210c2084108208c017e2fc1f83f07c2f45e0bb1760ec1c1b806c4d458a2f2568ac13a2614a2905111f334a6087c80f 0x2e01cda051b00a351942d31c5ac50b004563142a01c54021a9881598a2a00852650a0c72f99a5b3344e060980a1280e2433446068624b0f3102231e420533d8a6b994d63284003c7d8d0f3151d328a6c5270078db1a1a32832050618a8b995163282a03a3c044a00e93011a72593d882918e933142405544078880e9001c1e010380f8681e8c03b1606e280d8481a880330e05e180b828168402b0603e08078080e8001b 11 4 12 6 1 6
def s23Data : (Nat → Nat × Nat) := fun i => decodeNode 6 17 0x1ca314378a16628880845941ec70f0606828340e1acd0c068631e2c14960789c68462a1d940c0785c6823281014098a836541b280c0e860742628082a040e820701010083e001e800ec006e0036001a800cc005e002e0016800ac003e001e000e8006c0 i
def s23Tags := dagTraceTags s23Mask 20 (dagTagBases s23StockWords 0x222224444499999888884444433333 0x925a425a4948012136c8c813624801 20) 5 s23Data
def s23States := dagTrace s23Mask s23StockWords 5 s23Data
def s23Move0Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca281b9ac5a93039824788a0 5 i.val)
def s23Move0Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca281b9ac5a93039824788a0 5 i.val)
def s23MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x40041, 0), (0x2, 4), (0x8, 12), (0x100, 8)], [(0x20, 4), (0x8000, 12), (0x10000, 8)])], s23Move0Map, s23Move0Inverse)]
def s23Moves := dagMoves s23MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Autos : DagMovesOK s23Mask s23Goal 25 s23Moves := dagMovesOfCheck (by decide +kernel)
def s23Check := dagCheckNode s23Mask s23Goal s23Chart (dagKnownCloses s23Goal s23Cuts) 47 s23States s23Moves s23Links s23Sample s23Tags
def s23RootAt (token : Nat) : Bool :=
  let s := rootState s23StockWords 5 token
  !dagAllowedRoot s23Witnesses s.2.1 || dagLocal s23Mask s23Goal s23Chart (dagKnownCloses s23Goal s23Cuts) s ||
  dagRef 47 s23States s23Moves s23Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23RootBlock0 : treeBlock 0 32 s23RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23RootBlock32 : treeBlock 32 32 s23RootAt = true := by decide +kernel
theorem s23Roots : dagCheckRoots s23Mask s23Goal s23Chart (dagKnownCloses s23Goal s23Cuts) s23Witnesses (dagRef 47 s23States s23Moves s23Links 0) s23StockWords 5 = true := (@treeBlock_merge 0 32 32 s23RootAt s23RootBlock0 s23RootBlock32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Block0 : treeBlock 0 16 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Block16 : treeBlock 16 16 s23Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Block32 : treeBlock 32 15 s23Check = true := by decide +kernel
theorem s23Blocks : treeBlock 0 47 s23Check = true := (@treeBlock_merge 0 16 31 s23Check s23Block0 (@treeBlock_merge 16 16 15 s23Check s23Block16 s23Block32))
theorem s23Known : Known s23Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s2Stock) s1Stock) s4Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s23Stock : Lower s23Mask s23StockWords s23Goal 6 := by
  apply lowerDag _ _ _ _ s23Autos _ _ _ s23Known _ s23Roots s23Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s23StockWords; decide +kernel
  · decide +kernel
  · simp only [s23Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def s24Mask : Nat := 0x5ac0b
abbrev s24Goal : Nat := sGoal &&& s24Mask
abbrev s24StockWords : List Nat := projectDAGStock s24Mask sBase [0, 2, 3, 5, 6, 8]
def s24Fact : (Nat × List Nat × Nat × Nat) := (s24Mask, s24StockWords, 6, s24Goal)
def s24Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b98941ccd2ad4418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s24Stock : Lower s24Mask s24StockWords s24Goal 6 := by
  apply lowerRelabelMasked s24Rows s23Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s25Mask : Nat := 0x7000e7
abbrev s25Goal : Nat := sGoal &&& s25Mask
abbrev s25StockWords : List Nat := projectDAGStock s25Mask sBase [0, 1, 4, 5, 6, 7]
def s25Fact : (Nat × List Nat × Nat × Nat) := (s25Mask, s25StockWords, 6, s25Goal)
def s25Cuts : List (Nat × List Nat × Nat × Nat) := [s3Fact, s5Fact, s13Fact, s14Fact]
def s25Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 6, 20, 21, 0, 0, 0, 0, 0, 0, 0, 1, 5, 7, 22, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s25Sample : (Nat × Nat) := (0xb0540e140281802020b0000e150285002060b0080e000285402140b0180e020280002150b0500e06028080200, 20)
def s25Witnesses := unpackWitnesses s25StockWords []
def s25Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x2c0b02c0b02c0b02c0b02b1a86a0a4681a02809c6709c2709c261982428c61278db360d715856058142501223cc0f 0xc6041181c478a1162043880f81040c50f81eaac70f3343aca0e33436ca2d01c358a0cb34300d0bb28acc78b0292b8a0a31c26ca0902822ca8801d1eca8701d1a070603e160f4503b120de2036800d440330e0bc302e0a0b4202b0607c101e02074001b 10 4 11 6 1 6
def s25Data : (Nat → Nat × Nat) := fun i => decodeNode 5 16 0xc519c418c415628e03ce668c650c668b650bc50a668a068a65090529c508638765040504654203a2654103a1038107c007a0076006e0066005e005c005a0056003e003c003a00360 i
def s25Tags := dagTraceTags s25Mask 20 (dagTagBases s25StockWords 0x10842a52944a529c63182108418c63 0xccccc1111122222888886666611111 20) 5 s25Data
def s25States := dagTrace s25Mask s25StockWords 5 s25Data
def s25Move0Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b94149ca307b9ac5a92838ac419835 5 i.val)
def s25Move0Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b94149ca307b9ac5a92838ac419835 5 i.val)
def s25MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x100082, 0), (0x4, 4), (0x1, 21), (0x20, 17)], [(0x200000, 21), (0x40, 4), (0x400000, 17)])], s25Move0Map, s25Move0Inverse)]
def s25Moves := dagMoves s25MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Autos : DagMovesOK s25Mask s25Goal 25 s25Moves := dagMovesOfCheck (by decide +kernel)
def s25Check := dagCheckNode s25Mask s25Goal s25Chart (dagKnownCloses s25Goal s25Cuts) 36 s25States s25Moves s25Links s25Sample s25Tags
def s25RootAt (token : Nat) : Bool :=
  let s := rootState s25StockWords 5 token
  !dagAllowedRoot s25Witnesses s.2.1 || dagLocal s25Mask s25Goal s25Chart (dagKnownCloses s25Goal s25Cuts) s ||
  dagRef 36 s25States s25Moves s25Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25RootBlock0 : treeBlock 0 32 s25RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25RootBlock32 : treeBlock 32 32 s25RootAt = true := by decide +kernel
theorem s25Roots : dagCheckRoots s25Mask s25Goal s25Chart (dagKnownCloses s25Goal s25Cuts) s25Witnesses (dagRef 36 s25States s25Moves s25Links 0) s25StockWords 5 = true := (@treeBlock_merge 0 32 32 s25RootAt s25RootBlock0 s25RootBlock32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Block0 : treeBlock 0 16 s25Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Block16 : treeBlock 16 16 s25Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Block32 : treeBlock 32 4 s25Check = true := by decide +kernel
theorem s25Blocks : treeBlock 0 36 s25Check = true := (@treeBlock_merge 0 16 20 s25Check s25Block0 (@treeBlock_merge 16 16 4 s25Check s25Block16 s25Block32))
theorem s25Known : Known s25Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s14Stock) s13Stock) s5Stock) s3Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s25Stock : Lower s25Mask s25StockWords s25Goal 6 := by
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
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s26Mask : Nat := 0xb0016b
abbrev s26Goal : Nat := sGoal &&& s26Mask
abbrev s26StockWords : List Nat := projectDAGStock s26Mask sBase [0, 1, 4, 5, 6, 8]
def s26Fact : (Nat × List Nat × Nat × Nat) := (s26Mask, s26StockWords, 6, s26Goal)
def s26Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18b5eb49ca307b9ac5a927418a410c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s26Stock : Lower s26Mask s26StockWords s26Goal 6 := by
  apply lowerRelabelMasked s26Rows s25Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s27Mask : Nat := 0x738007
abbrev s27Goal : Nat := sGoal &&& s27Mask
abbrev s27StockWords : List Nat := projectDAGStock s27Mask sBase [0, 3, 4, 5, 6, 7]
def s27Fact : (Nat × List Nat × Nat × Nat) := (s27Mask, s27StockWords, 5, s27Goal)
def s27Cuts : List (Nat × List Nat × Nat × Nat) := [s15Fact]
def s27Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 15, 17, 20, 21, 0, 0, 0, 0, 0, 0, 1, 16, 22, 1, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s27Sample : (Nat × Nat) := (0x805402140b044200f008082c00008542c1408044020f0b00820000b0542014008442c0f080080200, 18)
def s27Witnesses := unpackWitnesses s27StockWords []
def s27Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x2850a14284982ad084 0x1141e8332544841101ec2d43a033 7 3 6 4 1 4
def s27Data : (Nat → Nat × Nat) := fun i => decodeNode 3 9 0x144a1b291481d86a34198 i
def s27Tags := dagTraceTags s27Mask 18 (dagTagBases s27StockWords 0x28a2a0820555570c3030c3030c3 0x252936b5b0000094a4909492909 18) 4 s27Data
def s27States := dagTrace s27Mask s27StockWords 4 s27Data
def s27MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s27Moves := dagMoves s27MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Autos : DagMovesOK s27Mask s27Goal 25 s27Moves := dagMovesOfCheck (by decide +kernel)
def s27Check := dagCheckNode s27Mask s27Goal s27Chart (dagKnownCloses s27Goal s27Cuts) 9 s27States s27Moves s27Links s27Sample s27Tags
def s27RootAt (token : Nat) : Bool :=
  let s := rootState s27StockWords 4 token
  !dagAllowedRoot s27Witnesses s.2.1 || dagLocal s27Mask s27Goal s27Chart (dagKnownCloses s27Goal s27Cuts) s ||
  dagRef 9 s27States s27Moves s27Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27RootBlock0 : treeBlock 0 32 s27RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27RootBlock32 : treeBlock 32 32 s27RootAt = true := by decide +kernel
theorem s27Roots : dagCheckRoots s27Mask s27Goal s27Chart (dagKnownCloses s27Goal s27Cuts) s27Witnesses (dagRef 9 s27States s27Moves s27Links 0) s27StockWords 4 = true := (@treeBlock_merge 0 32 32 s27RootAt s27RootBlock0 s27RootBlock32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s27Block0 : treeBlock 0 9 s27Check = true := by decide +kernel
theorem s27Blocks : treeBlock 0 9 s27Check = true := s27Block0
theorem s27Known : Known s27Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s15Stock)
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
    rcases h with rfl <;> decide +kernel
def s28Mask : Nat := 0xe7000e
abbrev s28Goal : Nat := sGoal &&& s28Mask
abbrev s28StockWords : List Nat := projectDAGStock s28Mask sBase [0, 3, 4, 6, 7, 8]
def s28Fact : (Nat × List Nat × Nat × Nat) := (s28Mask, s28StockWords, 6, s28Goal)
def s28Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18a4dee6c9908ad4941cd72d6c418022 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s28Stock : Lower s28Mask s28StockWords s28Goal 6 := by
  apply lowerRelabelMasked s28Rows s23Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s29Mask : Nat := 0x7380e0
abbrev s29Goal : Nat := sGoal &&& s29Mask
abbrev s29StockWords : List Nat := projectDAGStock s29Mask sBase [1, 3, 4, 5, 6, 7]
def s29Fact : (Nat × List Nat × Nat × Nat) := (s29Mask, s29StockWords, 6, s29Goal)
def s29Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c9cd62d4941062398a10460f 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s29Stock : Lower s29Mask s29StockWords s29Goal 6 := by
  apply lowerRelabelMasked s29Rows s25Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s30Mask : Nat := 0xb58160
abbrev s30Goal : Nat := sGoal &&& s30Mask
abbrev s30StockWords : List Nat := projectDAGStock s30Mask sBase [1, 3, 4, 5, 6, 8]
def s30Fact : (Nat × List Nat × Nat × Nat) := (s30Mask, s30StockWords, 5, s30Goal)
def s30Cuts : List (Nat × List Nat × Nat × Nat) := [s16Fact]
def s30Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 15, 20, 21, 6, 6, 6, 6, 6, 6, 6, 6, 5, 8, 16, 18, 23, 5, 5, 5, 5, 5, 5, 5], rfl⟩
def s30Sample : (Nat × Nat) := (0x805410140283c2e06040540a140b83c2406028542e140903c20060b85424140803c10060905420140403c0a06, 20)
def s30Witnesses := unpackWitnesses s30StockWords []
def s30Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xccc3 0x5e3d1b 4 2 5 2 1 4
def s30Data : (Nat → Nat × Nat) := fun i => decodeNode 1 6 0x3ceb6 i
def s30Tags := dagTraceTags s30Mask 20 (dagTagBases s30StockWords 0x9999966666ccccc2222211111 0x5b6da8012424801124808136c6c813 20) 4 s30Data
def s30States := dagTrace s30Mask s30StockWords 4 s30Data
def s30MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s30Moves := dagMoves s30MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Autos : DagMovesOK s30Mask s30Goal 25 s30Moves := dagMovesOfCheck (by decide +kernel)
def s30Check := dagCheckNode s30Mask s30Goal s30Chart (dagKnownCloses s30Goal s30Cuts) 3 s30States s30Moves s30Links s30Sample s30Tags
def s30RootAt (token : Nat) : Bool :=
  let s := rootState s30StockWords 4 token
  !dagAllowedRoot s30Witnesses s.2.1 || dagLocal s30Mask s30Goal s30Chart (dagKnownCloses s30Goal s30Cuts) s ||
  dagRef 3 s30States s30Moves s30Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30RootBlock0 : treeBlock 0 32 s30RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30RootBlock32 : treeBlock 32 32 s30RootAt = true := by decide +kernel
theorem s30Roots : dagCheckRoots s30Mask s30Goal s30Chart (dagKnownCloses s30Goal s30Cuts) s30Witnesses (dagRef 3 s30States s30Moves s30Links 0) s30StockWords 4 = true := (@treeBlock_merge 0 32 32 s30RootAt s30RootBlock0 s30RootBlock32)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Block0 : treeBlock 0 3 s30Check = true := by decide +kernel
theorem s30Blocks : treeBlock 0 3 s30Check = true := s30Block0
theorem s30Known : Known s30Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s16Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s30Stock : Lower s30Mask s30StockWords s30Goal 5 := by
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
    rcases h with rfl <;> decide +kernel
def s31Mask : Nat := 0x318c63
abbrev s31Goal : Nat := sGoal &&& s31Mask
abbrev s31StockWords : List Nat := projectDAGStock s31Mask sBase [0, 1, 2, 3, 4, 5, 6]
def s31Fact : (Nat × List Nat × Nat × Nat) := (s31Mask, s31StockWords, 6, s31Goal)
def s31Cuts : List (Nat × List Nat × Nat × Nat) := [s20Fact]
def s31Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 6, 11, 15, 20, 21, 0, 0, 0, 0, 0, 0, 1, 5, 10, 16, 1, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s31Sample : (Nat × Nat) := (0x85420140503c0a0b0081820000805414140283c020b080181400050540a140083c200b050180a000285402140803c140b028180200, 24)
def s31Witnesses := unpackWitnesses s31StockWords []
def s31Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x18ac542 0x1838c1058e10a209e02f 5 2 10 2 1 3
def s31Data : (Nat → Nat × Nat) := fun i => decodeNode 2 12 0x42c710a10bc i
def s31Tags := dagTraceTags s31Mask 24 (dagTagBases s31StockWords 0x9a69a6659659c30c30208208104104082082041041 0xce6319319ce6000000462108211884108462884211 24) 5 s31Data
def s31States := dagTrace s31Mask s31StockWords 5 s31Data
def s31Move0Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bda959ca2a5b9ac7c12838024188a6 5 i.val)
def s31Move0Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bda959ca2a5b9ac7c12838024188a6 5 i.val)
def s31MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x802, 4), (0x401, 6), (0x100000, 1)], [(0x10040, 6), (0x8020, 4), (0x200000, 1)])], s31Move0Map, s31Move0Inverse)]
def s31Moves := dagMoves s31MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Autos : DagMovesOK s31Mask s31Goal 25 s31Moves := dagMovesOfCheck (by decide +kernel)
def s31Check := dagCheckNode s31Mask s31Goal s31Chart (dagKnownCloses s31Goal s31Cuts) 4 s31States s31Moves s31Links s31Sample s31Tags
def s31RootAt (token : Nat) : Bool :=
  let s := rootState s31StockWords 5 token
  !dagAllowedRoot s31Witnesses s.2.1 || dagLocal s31Mask s31Goal s31Chart (dagKnownCloses s31Goal s31Cuts) s ||
  dagRef 4 s31States s31Moves s31Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31RootBlock0 : treeBlock 0 32 s31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31RootBlock32 : treeBlock 32 32 s31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31RootBlock64 : treeBlock 64 32 s31RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31RootBlock96 : treeBlock 96 32 s31RootAt = true := by decide +kernel
theorem s31Roots : dagCheckRoots s31Mask s31Goal s31Chart (dagKnownCloses s31Goal s31Cuts) s31Witnesses (dagRef 4 s31States s31Moves s31Links 0) s31StockWords 5 = true := (@treeBlock_merge 0 64 64 s31RootAt (@treeBlock_merge 0 32 32 s31RootAt s31RootBlock0 s31RootBlock32) (@treeBlock_merge 64 32 32 s31RootAt s31RootBlock64 s31RootBlock96))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Block0 : treeBlock 0 4 s31Check = true := by decide +kernel
theorem s31Blocks : treeBlock 0 4 s31Check = true := s31Block0
theorem s31Known : Known s31Cuts := (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s20Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s31Stock : Lower s31Mask s31StockWords s31Goal 6 := by
  apply lowerDag _ _ _ _ s31Autos _ _ _ s31Known _ s31Roots s31Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s31StockWords; decide +kernel
  · decide +kernel
  · simp only [s31Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl <;> decide +kernel
def s32Mask : Nat := 0x781ef
abbrev s32Goal : Nat := sGoal &&& s32Mask
abbrev s32StockWords : List Nat := projectDAGStock s32Mask sBase [0, 1, 3, 5, 6, 7, 8]
def s32Fact : (Nat × List Nat × Nat × Nat) := (s32Mask, s32StockWords, 6, s32Goal)
def s32Witnesses := unpackWitnesses s32StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s32Stock : Lower s32Mask s32StockWords s32Goal 6 := by
  apply essentialLift (witnesses := s32Witnesses) (cut := s23Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s23StockWords) (by decide +kernel)
  · exact s23Stock
  · decide +kernel
def s33Mask : Nat := 0xd837b
abbrev s33Goal : Nat := sGoal &&& s33Mask
abbrev s33StockWords : List Nat := projectDAGStock s33Mask sBase [0, 1, 3, 5, 6, 8, 9]
def s33Fact : (Nat × List Nat × Nat × Nat) := (s33Mask, s33StockWords, 6, s33Goal)
def s33Witnesses := unpackWitnesses s33StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s33Stock : Lower s33Mask s33StockWords s33Goal 6 := by
  apply essentialLift (witnesses := s33Witnesses) (cut := s23Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s23StockWords) (by decide +kernel)
  · exact s23Stock
  · decide +kernel
def s34Mask : Nat := 0xf001ef
abbrev s34Goal : Nat := sGoal &&& s34Mask
abbrev s34StockWords : List Nat := projectDAGStock s34Mask sBase [0, 1, 4, 5, 6, 7, 8]
def s34Fact : (Nat × List Nat × Nat × Nat) := (s34Mask, s34StockWords, 6, s34Goal)
def s34Witnesses := unpackWitnesses s34StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s34Stock : Lower s34Mask s34StockWords s34Goal 6 := by
  apply essentialLift (witnesses := s34Witnesses) (cut := s25Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s25StockWords) (by decide +kernel)
  · exact s25Stock
  · decide +kernel
def s35Mask : Nat := 0x1b0037b
abbrev s35Goal : Nat := sGoal &&& s35Mask
abbrev s35StockWords : List Nat := projectDAGStock s35Mask sBase [0, 1, 4, 5, 6, 8, 9]
def s35Fact : (Nat × List Nat × Nat × Nat) := (s35Mask, s35StockWords, 6, s35Goal)
def s35Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x16c5eb49ca307b9ac5a8e9418a220c20 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s35Stock : Lower s35Mask s35StockWords s35Goal 6 := by
  apply lowerRelabelMasked s35Rows s34Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s36Mask : Nat := 0xf7800f
abbrev s36Goal : Nat := sGoal &&& s36Mask
abbrev s36StockWords : List Nat := projectDAGStock s36Mask sBase [0, 3, 4, 5, 6, 7, 8]
def s36Fact : (Nat × List Nat × Nat × Nat) := (s36Mask, s36StockWords, 7, s36Goal)
def s36Cuts : List (Nat × List Nat × Nat × Nat) := [s28Fact, s27Fact, s6Fact, s8Fact, s15Fact]
def s36Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 3, 15, 17, 20, 21, 0, 0, 0, 0, 0, 1, 16, 18, 22, 23, 1, 1, 1, 1, 1, 1, 1], rfl⟩
def s36Sample : (Nat × Nat) := (0x2150b8502c110903c2003008082e000b8542c1409044200f0080c2e020b0002c150905020110083c2e030b0082400090542014008442e0f0b00c2402080002015008502e110b03c2403080080200, 35)
def s36Witnesses := unpackWitnesses s36StockWords []
def s36Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x320c8320c8320c8320c8320c8320c8320c8320c82f3b86d1b06a2a468194e418c630886117c9e17458560180601443d46910804 0x1318e2702848038998a12b142462846068800a110142101c46c5289881098ea06343a068700d0d8141f3343c02068070ec9a1c62936c4068c74c814980082ec5058cd0a8201403426c6a49880898e900281e03c3a4d46c960c63516c4028c94498e8802a0e050180782b1a84620060ee081d8083a80073 10 4 12 6 1 5
def s36Data : (Nat → Nat × Nat) := fun i => decodeNode 5 17 0x28c3145d8a2cc5156298b1044c762c69033458082e4d12c528620418ea00a500108628219a10100806846351b100cc746050301e1c9a8a4b04c6a2620119288c7440542028100f098d42c401077003b001d400e60 i
def s36Tags := dagTraceTags s36Mask 35 (dagTagBases s36StockWords 0x1020408109122448940810204052a54a95383060c180c183060c070e1c387 0xa69259450821841044618618e3000000000c71c61860618638e3420820821 35) 6 s36Data
def s36States := dagTrace s36Mask s36StockWords 6 s36Data
def s36MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s36Moves := dagMoves s36MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Autos : DagMovesOK s36Mask s36Goal 25 s36Moves := dagMovesOfCheck (by decide +kernel)
def s36Check := dagCheckNode s36Mask s36Goal s36Chart (dagKnownCloses s36Goal s36Cuts) 40 s36States s36Moves s36Links s36Sample s36Tags
def s36RootAt (token : Nat) : Bool :=
  let s := rootState s36StockWords 6 token
  !dagAllowedRoot s36Witnesses s.2.1 || dagLocal s36Mask s36Goal s36Chart (dagKnownCloses s36Goal s36Cuts) s ||
  dagRef 40 s36States s36Moves s36Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36RootBlock0 : treeBlock 0 32 s36RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36RootBlock32 : treeBlock 32 32 s36RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36RootBlock64 : treeBlock 64 32 s36RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36RootBlock96 : treeBlock 96 32 s36RootAt = true := by decide +kernel
theorem s36Roots : dagCheckRoots s36Mask s36Goal s36Chart (dagKnownCloses s36Goal s36Cuts) s36Witnesses (dagRef 40 s36States s36Moves s36Links 0) s36StockWords 6 = true := (@treeBlock_merge 0 64 64 s36RootAt (@treeBlock_merge 0 32 32 s36RootAt s36RootBlock0 s36RootBlock32) (@treeBlock_merge 64 32 32 s36RootAt s36RootBlock64 s36RootBlock96))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Block0 : treeBlock 0 16 s36Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Block16 : treeBlock 16 16 s36Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Block32 : treeBlock 32 8 s36Check = true := by decide +kernel
theorem s36Blocks : treeBlock 0 40 s36Check = true := (@treeBlock_merge 0 16 24 s36Check s36Block0 (@treeBlock_merge 16 16 8 s36Check s36Block16 s36Block32))
theorem s36Known : Known s36Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s15Stock) s8Stock) s6Stock) s27Stock) s28Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s36Stock : Lower s36Mask s36StockWords s36Goal 7 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s37Mask : Nat := 0x1ef001e
abbrev s37Goal : Nat := sGoal &&& s37Mask
abbrev s37StockWords : List Nat := projectDAGStock s37Mask sBase [0, 3, 4, 6, 7, 8, 9]
def s37Fact : (Nat × List Nat × Nat × Nat) := (s37Mask, s37StockWords, 6, s37Goal)
def s37Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x147b9ac9c9708a92839b172d6c418022 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s37Stock : Lower s37Mask s37StockWords s37Goal 6 := by
  apply lowerRelabelMasked s37Rows s33Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s38Mask : Nat := 0xf781e0
abbrev s38Goal : Nat := sGoal &&& s38Mask
abbrev s38StockWords : List Nat := projectDAGStock s38Mask sBase [1, 3, 4, 5, 6, 7, 8]
def s38Fact : (Nat × List Nat × Nat × Nat) := (s38Mask, s38StockWords, 7, s38Goal)
def s38Cuts : List (Nat × List Nat × Nat × Nat) := [s29Fact, s30Fact, s16Fact, s17Fact]
def s38Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[6, 15, 17, 20, 21, 6, 6, 6, 6, 6, 6, 6, 5, 7, 8, 16, 18, 22, 23, 5, 5, 5, 5, 5], rfl⟩
def s38Sample : (Nat × Nat) := (0x2015040500e110283c2e06040540e14028442e0f0b0180e15028502e110b03c2406028542e140b044240f080182e150b05024110803c10060b054241408044100f0381824150805010110383c0a06, 35)
def s38Witnesses := unpackWitnesses s38StockWords []
def s38Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x4e09c1382704e09c1382704e09c1382704e09c1382704e09c1382704e09c138268ca392320638c708c31820ac10803002004007e2fc1e93c1762ec1d0b91702dc5a9341662b1d602b1560ac15827439646c26804 0x1d9943a63472068e00a1c81a380286ec68d98d1ac963462066628c80757004316345c020bc0a1800e2f0345c050ac0a1698e2902850068b4cd1381a260284a038b24b15b102a32a52628a00753809260084a06891901199a2204042050824b0fb1a9e6203a66a70cd0d99506314340524404820089200833258618d4bb10163352a63c14c50a01a9301d240242c04488041092c1ec6a3988069948c31e16628280d4481a0802a0e03a180482808840080607e080f8081e8003b 11 4 12 6 1 5
def s38Data : (Nat → Nat × Nat) := fun i => decodeNode 6 18 0x328958d240348c0a22634858d1f92c75881d31474075d6346c0715034500a13334364b0a62028ca8a31428074a01228020a034219004334101004028124b036350d88033350ccd0332a0c0a4392c098d4262008cd4231e080d4201d0804820080a4b0163505880132904c781314040d41034040a8101d04048101104020103f000f8003d000ec0 i
def s38Tags := dagTraceTags s38Mask 35 (dagTagBases s38StockWords 0x8421084246318c6315294a52958c6318c60c6318c63042108421 0x991555550899111114000088881111000021199988020008cccc3b9880467 35) 6 s38Data
def s38States := dagTrace s38Mask s38StockWords 6 s38Data
def s38MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s38Moves := dagMoves s38MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Autos : DagMovesOK s38Mask s38Goal 25 s38Moves := dagMovesOfCheck (by decide +kernel)
def s38Check := dagCheckNode s38Mask s38Goal s38Chart (dagKnownCloses s38Goal s38Cuts) 60 s38States s38Moves s38Links s38Sample s38Tags
def s38RootAt (token : Nat) : Bool :=
  let s := rootState s38StockWords 6 token
  !dagAllowedRoot s38Witnesses s.2.1 || dagLocal s38Mask s38Goal s38Chart (dagKnownCloses s38Goal s38Cuts) s ||
  dagRef 60 s38States s38Moves s38Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38RootBlock0 : treeBlock 0 32 s38RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38RootBlock32 : treeBlock 32 32 s38RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38RootBlock64 : treeBlock 64 32 s38RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38RootBlock96 : treeBlock 96 32 s38RootAt = true := by decide +kernel
theorem s38Roots : dagCheckRoots s38Mask s38Goal s38Chart (dagKnownCloses s38Goal s38Cuts) s38Witnesses (dagRef 60 s38States s38Moves s38Links 0) s38StockWords 6 = true := (@treeBlock_merge 0 64 64 s38RootAt (@treeBlock_merge 0 32 32 s38RootAt s38RootBlock0 s38RootBlock32) (@treeBlock_merge 64 32 32 s38RootAt s38RootBlock64 s38RootBlock96))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Block0 : treeBlock 0 16 s38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Block16 : treeBlock 16 16 s38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Block32 : treeBlock 32 16 s38Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Block48 : treeBlock 48 12 s38Check = true := by decide +kernel
theorem s38Blocks : treeBlock 0 60 s38Check = true := (@treeBlock_merge 0 32 28 s38Check (@treeBlock_merge 0 16 16 s38Check s38Block0 s38Block16) (@treeBlock_merge 32 16 12 s38Check s38Block32 s38Block48))
theorem s38Known : Known s38Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s17Stock) s16Stock) s30Stock) s29Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s38Stock : Lower s38Mask s38StockWords s38Goal 7 := by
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
    rcases h with rfl | rfl | rfl | rfl <;> decide +kernel
def s39Mask : Nat := 0x5ad6b
abbrev s39Goal : Nat := sGoal &&& s39Mask
abbrev s39StockWords : List Nat := projectDAGStock s39Mask sBase [0, 1, 2, 3, 5, 6, 8]
def s39Fact : (Nat × List Nat × Nat × Nat) := (s39Mask, s39StockWords, 7, s39Goal)
def s39Cuts : List (Nat × List Nat × Nat × Nat) := [s23Fact, s24Fact, s10Fact, s12Fact]
def s39Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 3, 6, 11, 15, 0, 0, 0, 0, 0, 0, 0, 1, 5, 8, 10, 13, 16, 18, 1, 1, 1, 1, 1], rfl⟩
def s39Sample : (Nat × Nat) := (0x140f0402c0a060080c24000403c0a0b008182403080000a0f0082c24060800c1a000083c240b080181a0305000240f0802c1a060500c10000803c1a0b050181003028001a0f0502c10060280c0200, 35)
def s39Witnesses := unpackWitnesses s39StockWords []
def s39Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0xa8a8a8a8a8a1a099988a7a6a68614b412404 0x401040123c28b81c3c2a341c381e341033342f1f2b14241223281c2b181d141110080c79086904590039 8 3 10 5 1 4
def s39Data : (Nat → Nat × Nat) := fun i => decodeNode 4 14 0x12a0a9c1e6041b344c7cf143048f2820ac41d104440811e406901640390 i
def s39Tags := dagTraceTags s39Mask 35 (dagTagBases s39StockWords 0x2108421098c6318c646318c631842108420842108420842108420c6318c63 0x99155555045551100d110088aa08cccc40100046666198800233088880001 35) 6 s39Data
def s39States := dagTrace s39Mask s39StockWords 6 s39Data
def s39Move0Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b90c3152d3ad4418820 5 i.val)
def s39Move0Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307b90c3152d3ad4418820 5 i.val)
def s39MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x5800b, 0), (0x160, 5)], [(0x2c00, 5)])], s39Move0Map, s39Move0Inverse)]
def s39Moves := dagMoves s39MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39Autos : DagMovesOK s39Mask s39Goal 25 s39Moves := dagMovesOfCheck (by decide +kernel)
def s39Check := dagCheckNode s39Mask s39Goal s39Chart (dagKnownCloses s39Goal s39Cuts) 17 s39States s39Moves s39Links s39Sample s39Tags
def s39RootAt (token : Nat) : Bool :=
  let s := rootState s39StockWords 6 token
  !dagAllowedRoot s39Witnesses s.2.1 || dagLocal s39Mask s39Goal s39Chart (dagKnownCloses s39Goal s39Cuts) s ||
  dagRef 17 s39States s39Moves s39Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39RootBlock0 : treeBlock 0 32 s39RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39RootBlock32 : treeBlock 32 32 s39RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39RootBlock64 : treeBlock 64 32 s39RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39RootBlock96 : treeBlock 96 32 s39RootAt = true := by decide +kernel
theorem s39Roots : dagCheckRoots s39Mask s39Goal s39Chart (dagKnownCloses s39Goal s39Cuts) s39Witnesses (dagRef 17 s39States s39Moves s39Links 0) s39StockWords 6 = true := (@treeBlock_merge 0 64 64 s39RootAt (@treeBlock_merge 0 32 32 s39RootAt s39RootBlock0 s39RootBlock32) (@treeBlock_merge 64 32 32 s39RootAt s39RootBlock64 s39RootBlock96))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39Block0 : treeBlock 0 16 s39Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39Block16 : treeBlock 16 1 s39Check = true := by decide +kernel
theorem s39Blocks : treeBlock 0 17 s39Check = true := (@treeBlock_merge 0 16 1 s39Check s39Block0 s39Block16)
theorem s39Known : Known s39Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s12Stock) s10Stock) s24Stock) s23Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s39Stock : Lower s39Mask s39StockWords s39Goal 7 := by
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
def s40Mask : Nat := 0x739ce
abbrev s40Goal : Nat := sGoal &&& s40Mask
abbrev s40StockWords : List Nat := projectDAGStock s40Mask sBase [0, 1, 2, 3, 6, 7, 8]
def s40Fact : (Nat × List Nat × Nat × Nat) := (s40Mask, s40StockWords, 7, s40Goal)
def s40Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49c9f08b9aa5b128298e418022 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s40Stock : Lower s40Mask s40StockWords s40Goal 7 := by
  apply lowerRelabelMasked s40Rows s39Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s41Mask : Nat := 0xb5816b
abbrev s41Goal : Nat := sGoal &&& s41Mask
abbrev s41StockWords : List Nat := projectDAGStock s41Mask sBase [0, 1, 3, 4, 5, 6, 8]
def s41Fact : (Nat × List Nat × Nat × Nat) := (s41Mask, s41StockWords, 7, s41Goal)
def s41Cuts : List (Nat × List Nat × Nat × Nat) := [s23Fact, s26Fact]
def s41Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 3, 6, 15, 20, 21, 0, 0, 0, 0, 0, 0, 1, 5, 8, 16, 18, 23, 1, 1, 1, 1, 1, 1], rfl⟩
def s41Sample : (Nat × Nat) := (0x905420140403c0a060080c2e000805410140283c02060b80c2400040540a140083c2e060900c20000285402140b83c24060800c1000008542e140903c20060400c0a000b85424140803c10060280c0200, 36)
def s41Witnesses := unpackWitnesses s41StockWords []
def s41Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s41Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s41Tags := dagTraceTags s41Mask 36 (dagTagBases s41StockWords 0x82082082924924924659659659c30c30c302082082081041041040c30c30c3 0xa5398d6b44a4252909108420042042108420c210c6318318c210c6084210801 36) 6 s41Data
def s41States := dagTrace s41Mask s41StockWords 6 s41Data
def s41MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s41Moves := dagMoves s41MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Autos : DagMovesOK s41Mask s41Goal 25 s41Moves := dagMovesOfCheck (by decide +kernel)
def s41Check := dagCheckNode s41Mask s41Goal s41Chart (dagKnownCloses s41Goal s41Cuts) 0 s41States s41Moves s41Links s41Sample s41Tags
def s41RootAt (token : Nat) : Bool :=
  let s := rootState s41StockWords 6 token
  !dagAllowedRoot s41Witnesses s.2.1 || dagLocal s41Mask s41Goal s41Chart (dagKnownCloses s41Goal s41Cuts) s ||
  dagRef 0 s41States s41Moves s41Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41RootBlock0 : treeBlock 0 32 s41RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41RootBlock32 : treeBlock 32 32 s41RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41RootBlock64 : treeBlock 64 32 s41RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41RootBlock96 : treeBlock 96 32 s41RootAt = true := by decide +kernel
theorem s41Roots : dagCheckRoots s41Mask s41Goal s41Chart (dagKnownCloses s41Goal s41Cuts) s41Witnesses (dagRef 0 s41States s41Moves s41Links 0) s41StockWords 6 = true := (@treeBlock_merge 0 64 64 s41RootAt (@treeBlock_merge 0 32 32 s41RootAt s41RootBlock0 s41RootBlock32) (@treeBlock_merge 64 32 32 s41RootAt s41RootBlock64 s41RootBlock96))
theorem s41Blocks : treeBlock 0 0 s41Check = true := rfl
theorem s41Known : Known s41Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s26Stock) s23Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s41Stock : Lower s41Mask s41StockWords s41Goal 7 := by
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
    rcases h with rfl | rfl <;> decide +kernel
def s42Mask : Nat := 0x739ce0
abbrev s42Goal : Nat := sGoal &&& s42Mask
abbrev s42StockWords : List Nat := projectDAGStock s42Mask sBase [1, 2, 3, 4, 5, 6, 7]
def s42Fact : (Nat × List Nat × Nat × Nat) := (s42Mask, s42StockWords, 6, s42Goal)
def s42Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18515f4bce4e6a5041882c3c6c059a15 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s42Stock : Lower s42Mask s42StockWords s42Goal 6 := by
  apply lowerRelabelMasked s42Rows s34Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s43Mask : Nat := 0xf83ff
abbrev s43Goal : Nat := sGoal &&& s43Mask
abbrev s43StockWords : List Nat := projectDAGStock s43Mask sBase [0, 1, 3, 5, 6, 7, 8, 9]
def s43Fact : (Nat × List Nat × Nat × Nat) := (s43Mask, s43StockWords, 7, s43Goal)
def s43Cuts : List (Nat × List Nat × Nat × Nat) := [s32Fact, s33Fact]
def s43Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 3, 4, 6, 15, 17, 0, 0, 0, 0, 0, 1, 5, 7, 8, 9, 16, 18, 19, 1, 1, 1, 1], rfl⟩
def s43Sample : (Nat × Nat) := (0x281802040980c2402080000e110283c020609810240308008120002844020f0981824040800c12020400002110983c2406080101203040080e0009844240f0801812040400c0e020280024110803c1206040100e03028080200, 40)
def s43Witnesses := unpackWitnesses s43StockWords []
def s43Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s43Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s43Tags := dagTraceTags s43Mask 40 (dagTagBases s43StockWords 0x40810204082040810204142850a14281020408100a142850a1060c183060810204081078f1e3c78f 0x2092492410104124924804000041044924920821820800008238e38e3860861861c79e4104100001 40) 6 s43Data
def s43States := dagTrace s43Mask s43StockWords 6 s43Data
def s43MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s43Moves := dagMoves s43MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Autos : DagMovesOK s43Mask s43Goal 25 s43Moves := dagMovesOfCheck (by decide +kernel)
def s43Check := dagCheckNode s43Mask s43Goal s43Chart (dagKnownCloses s43Goal s43Cuts) 0 s43States s43Moves s43Links s43Sample s43Tags
def s43RootAt (token : Nat) : Bool :=
  let s := rootState s43StockWords 6 token
  !dagAllowedRoot s43Witnesses s.2.1 || dagLocal s43Mask s43Goal s43Chart (dagKnownCloses s43Goal s43Cuts) s ||
  dagRef 0 s43States s43Moves s43Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43RootBlock0 : treeBlock 0 64 s43RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43RootBlock64 : treeBlock 64 64 s43RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43RootBlock128 : treeBlock 128 64 s43RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43RootBlock192 : treeBlock 192 64 s43RootAt = true := by decide +kernel
theorem s43Roots : dagCheckRoots s43Mask s43Goal s43Chart (dagKnownCloses s43Goal s43Cuts) s43Witnesses (dagRef 0 s43States s43Moves s43Links 0) s43StockWords 6 = true := (@treeBlock_merge 0 128 128 s43RootAt (@treeBlock_merge 0 64 64 s43RootAt s43RootBlock0 s43RootBlock64) (@treeBlock_merge 128 64 64 s43RootAt s43RootBlock128 s43RootBlock192))
theorem s43Blocks : treeBlock 0 0 s43Check = true := rfl
theorem s43Known : Known s43Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s33Stock) s32Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s43Stock : Lower s43Mask s43StockWords s43Goal 7 := by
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
    rcases h with rfl | rfl <;> decide +kernel
def s44Mask : Nat := 0x1ff801f
abbrev s44Goal : Nat := sGoal &&& s44Mask
abbrev s44StockWords : List Nat := projectDAGStock s44Mask sBase [0, 3, 4, 5, 6, 7, 8, 9]
def s44Fact : (Nat × List Nat × Nat × Nat) := (s44Mask, s44StockWords, 7, s44Goal)
def s44Witnesses := unpackWitnesses s44StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s44Stock : Lower s44Mask s44StockWords s44Goal 7 := by
  apply essentialLift (witnesses := s44Witnesses) (cut := s36Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s36StockWords) (by decide +kernel)
  · exact s36Stock
  · decide +kernel
def s45Mask : Nat := 0x1ff83e0
abbrev s45Goal : Nat := sGoal &&& s45Mask
abbrev s45StockWords : List Nat := projectDAGStock s45Mask sBase [1, 3, 4, 5, 6, 7, 8, 9]
def s45Fact : (Nat × List Nat × Nat × Nat) := (s45Mask, s45StockWords, 7, s45Goal)
def s45Witnesses := unpackWitnesses s45StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s45Stock : Lower s45Mask s45StockWords s45Goal 7 := by
  apply essentialLift (witnesses := s45Witnesses) (cut := s38Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s38StockWords) (by decide +kernel)
  · exact s38Stock
  · decide +kernel
def s46Mask : Nat := 0xb5ad6b
abbrev s46Goal : Nat := sGoal &&& s46Mask
abbrev s46StockWords : List Nat := projectDAGStock s46Mask sBase [0, 1, 2, 3, 4, 5, 6, 8]
def s46Fact : (Nat × List Nat × Nat × Nat) := (s46Mask, s46StockWords, 8, s46Goal)
def s46Cuts : List (Nat × List Nat × Nat × Nat) := [s39Fact, s41Fact]
def s46Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 3, 6, 11, 15, 20, 21, 0, 0, 0, 0, 0, 1, 5, 8, 10, 13, 16, 18, 23, 1, 1, 1, 1], rfl⟩
def s46Sample : (Nat × Nat) := (0x283c020b0b818240308000101502850020f0b82c24060800c1a000285402140b83c240b080181a030500002150b850240f0802c1a060500c10000b85424140803c1a0b050181003028002415080501a0f0502c10060280c0200, 40)
def s46Witnesses := unpackWitnesses s46StockWords []
def s46Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s46Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s46Tags := dagTraceTags s46Mask 40 (dagTagBases s46StockWords 0x102040810264c993264c8b162c58b1060c183060810204081040810204082040810204183060c183 0x34d34d75544924920821820820828a20820820001861861860001061861886080041864104100001 40) 7 s46Data
def s46States := dagTrace s46Mask s46StockWords 7 s46Data
def s46MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s46Moves := dagMoves s46MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Autos : DagMovesOK s46Mask s46Goal 25 s46Moves := dagMovesOfCheck (by decide +kernel)
def s46Check := dagCheckNode s46Mask s46Goal s46Chart (dagKnownCloses s46Goal s46Cuts) 0 s46States s46Moves s46Links s46Sample s46Tags
def s46RootAt (token : Nat) : Bool :=
  let s := rootState s46StockWords 7 token
  !dagAllowedRoot s46Witnesses s.2.1 || dagLocal s46Mask s46Goal s46Chart (dagKnownCloses s46Goal s46Cuts) s ||
  dagRef 0 s46States s46Moves s46Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46RootBlock0 : treeBlock 0 64 s46RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46RootBlock64 : treeBlock 64 64 s46RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46RootBlock128 : treeBlock 128 64 s46RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46RootBlock192 : treeBlock 192 64 s46RootAt = true := by decide +kernel
theorem s46Roots : dagCheckRoots s46Mask s46Goal s46Chart (dagKnownCloses s46Goal s46Cuts) s46Witnesses (dagRef 0 s46States s46Moves s46Links 0) s46StockWords 7 = true := (@treeBlock_merge 0 128 128 s46RootAt (@treeBlock_merge 0 64 64 s46RootAt s46RootBlock0 s46RootBlock64) (@treeBlock_merge 128 64 64 s46RootAt s46RootBlock128 s46RootBlock192))
theorem s46Blocks : treeBlock 0 0 s46Check = true := rfl
theorem s46Known : Known s46Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s41Stock) s39Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s46Stock : Lower s46Mask s46StockWords s46Goal 8 := by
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
    rcases h with rfl | rfl <;> decide +kernel
def s47Mask : Nat := 0xdef7b
abbrev s47Goal : Nat := sGoal &&& s47Mask
abbrev s47StockWords : List Nat := projectDAGStock s47Mask sBase [0, 1, 2, 3, 5, 6, 8, 9]
def s47Fact : (Nat × List Nat × Nat × Nat) := (s47Mask, s47StockWords, 7, s47Goal)
def s47Witnesses := unpackWitnesses s47StockWords []
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s47Stock : Lower s47Mask s47StockWords s47Goal 7 := by
  apply essentialLift (witnesses := s47Witnesses) (cut := s39Mask)
  · unfold properWord; decide +kernel
  · exact stockMaskedOfCheck (by decide +kernel)
  · decide +kernel
  · decide +kernel
  · unfold properWord; decide +kernel
  · exact suppliesOfCheck (old := s39StockWords) (by decide +kernel)
  · exact s39Stock
  · decide +kernel
def s48Mask : Nat := 0xf781ef
abbrev s48Goal : Nat := sGoal &&& s48Mask
abbrev s48StockWords : List Nat := projectDAGStock s48Mask sBase [0, 1, 3, 4, 5, 6, 7, 8]
def s48Fact : (Nat × List Nat × Nat × Nat) := (s48Mask, s48StockWords, 8, s48Goal)
def s48Cuts : List (Nat × List Nat × Nat × Nat) := [s36Fact, s38Fact]
def s48Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 3, 6, 15, 17, 20, 21, 0, 0, 0, 0, 1, 5, 7, 8, 16, 18, 22, 23, 1, 1, 1, 1], rfl⟩
def s48Sample : (Nat × Nat) := (0x40540e1402844020f0b8182c03090082000038540a14008442e0f0b01824030800810000285402140b8442c0f090182003040080e00008542e140b044240f080181003038080a000b8542c1409044200f040180e03028080200, 40)
def s48Witnesses := unpackWitnesses s48StockWords []
def s48Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s48Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s48Tags := dagTraceTags s48Mask 40 (dagTagBases s48StockWords 0x404040404222222222288888888885151515151c0c0c0c0c0303030303008080808080707070707 0x8a152a54a84488112244112244881120408001020c183060c003060c1830e0c183070e1020408001 40) 7 s48Data
def s48States := dagTrace s48Mask s48StockWords 7 s48Data
def s48MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s48Moves := dagMoves s48MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Autos : DagMovesOK s48Mask s48Goal 25 s48Moves := dagMovesOfCheck (by decide +kernel)
def s48Check := dagCheckNode s48Mask s48Goal s48Chart (dagKnownCloses s48Goal s48Cuts) 0 s48States s48Moves s48Links s48Sample s48Tags
def s48RootAt (token : Nat) : Bool :=
  let s := rootState s48StockWords 7 token
  !dagAllowedRoot s48Witnesses s.2.1 || dagLocal s48Mask s48Goal s48Chart (dagKnownCloses s48Goal s48Cuts) s ||
  dagRef 0 s48States s48Moves s48Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48RootBlock0 : treeBlock 0 64 s48RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48RootBlock64 : treeBlock 64 64 s48RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48RootBlock128 : treeBlock 128 64 s48RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48RootBlock192 : treeBlock 192 64 s48RootAt = true := by decide +kernel
theorem s48Roots : dagCheckRoots s48Mask s48Goal s48Chart (dagKnownCloses s48Goal s48Cuts) s48Witnesses (dagRef 0 s48States s48Moves s48Links 0) s48StockWords 7 = true := (@treeBlock_merge 0 128 128 s48RootAt (@treeBlock_merge 0 64 64 s48RootAt s48RootBlock0 s48RootBlock64) (@treeBlock_merge 128 64 64 s48RootAt s48RootBlock128 s48RootBlock192))
theorem s48Blocks : treeBlock 0 0 s48Check = true := rfl
theorem s48Known : Known s48Cuts := (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s38Stock) s36Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s48Stock : Lower s48Mask s48StockWords s48Goal 8 := by
  apply lowerDag _ _ _ _ s48Autos _ _ _ s48Known _ s48Roots s48Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s48StockWords; decide +kernel
  · decide +kernel
  · simp only [s48Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl <;> decide +kernel
def s49Mask : Nat := 0x17b82f7
abbrev s49Goal : Nat := sGoal &&& s49Mask
abbrev s49StockWords : List Nat := projectDAGStock s49Mask sBase [0, 1, 3, 4, 5, 6, 7, 9]
def s49Fact : (Nat × List Nat × Nat × Nat) := (s49Mask, s49StockWords, 8, s49Goal)
def s49Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17c5ab494e307b9ac5a909398a320820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s49Stock : Lower s49Mask s49StockWords s49Goal 8 := by
  apply lowerRelabelMasked s49Rows s48Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s50Mask : Nat := 0x1ef03de
abbrev s50Goal : Nat := sGoal &&& s50Mask
abbrev s50StockWords : List Nat := projectDAGStock s50Mask sBase [0, 1, 3, 4, 6, 7, 8, 9]
def s50Fact : (Nat × List Nat × Nat × Nat) := (s50Mask, s50StockWords, 7, s50Goal)
def s50Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x147b9ac9c9708e2eaad928298e418022 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s50Stock : Lower s50Mask s50StockWords s50Goal 7 := by
  apply lowerRelabelMasked s50Rows s47Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s51Mask : Nat := 0x1ff83ff
abbrev s51Goal : Nat := sGoal &&& s51Mask
abbrev s51StockWords : List Nat := projectDAGStock s51Mask sBase [0, 1, 3, 4, 5, 6, 7, 8, 9]
def s51Fact : (Nat × List Nat × Nat × Nat) := (s51Mask, s51StockWords, 9, s51Goal)
def s51Cuts : List (Nat × List Nat × Nat × Nat) := [s48Fact, s49Fact, s50Fact, s45Fact, s33Fact, s35Fact, s37Fact, s29Fact, s19Fact, s21Fact, s22Fact]
def s51Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 3, 4, 6, 15, 17, 20, 21, 0, 0, 0, 1, 5, 7, 8, 9, 16, 18, 19, 22, 23, 24, 1], rfl⟩
def s51Sample : (Nat × Nat) := (0x981024030800812000085430140b8442c0f0981824040800c12020400030150b8502c110983c2406080101203040080e000b8542c1409844240f0801812040400c0e02028002c150985024110803c1206040100e03028080200, 40)
def s51Witnesses := unpackWitnesses s51StockWords []
def s51Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x5e42f21790bc85e42f21790bc85e42f21790bc85e42f21790bc85e42f21790bc85e42f21790bc85e42f21790bc85e42f21790bc85e42f21790bc85e42f21790bc85e42f21790bc85e42f21790bc85e42f21790bc85e42f21790bc85e42f03771bb85dc2ee1761ba8dd42e65721b905c82e41720b905c0ae016e2b705b0ad456a0b48da42ce5652b20d8c6c25601af1570ab45582aa9d48ea41511a80d3c69a54c1a5152829414a0a48d1ca8c3451a195086841411a00cfc67873b19d0ce82705335990cc466032f19694aca5432a0948ca42503280938c9864a325092849424a1241918c8864412118f947863c11e08e146c63431738b0c50a263130890c446203100878c3c21a50a3848c2060c505182841420a10508194086004ff17f0bf45f46f917b1bc19da6eb2741b85db12d5367b329586ebd65bb2c9558ca8451326dd2e88e9459a28514087341a2048fc67c23d89d94e666d634a198cc846042cb94d898e48422990c87e83c31ab8b243fa19609b031c0ae005 0xe431c7180e3958c1c8650e46207100f384071c6638e20107199a384041c4068e101c6982032c0d194050df0286400e3764b1c0054c701c6f994364cd1a4068d96286f01a304071a4c50de0286701a3140a1bac40dc01e6dca0360d01aa668da9406b8203500d1b3880d993466820360c51ae024c20286b01a3040a198068d56206a00f34cca1a5880d29346801a344c71a2668d09406799a33a5019a080cc034668203300d195880cb3286549632588190654c431e638153040a186638c694062ca031250186680c294060c9a300d0181880c0c405fb202f8cd57b880bc9345db142f58a17ac68bcc385dc9b2d41017466ab73145b3102e4cd175870b93365c18a2e0cd16f870b69365ae202d710168668b43405818a2cccd55e628b3c385919b2c4c5164680b13405849aabe4b15a650ae6345080e2800715ac509f01c4f00e2ba5015ac80a96205398f27c0a93c050ac62954310298c7959258ab62a55310294c79486389d02a55b2028cc7136050aa6345118e2a58a550c409a01e53c9aa9a4b14a66aa433451995288c5132054a19355049627d8d53cc409d3354e192a6cc7534628990124bfa6204d00e208196c4c4c314220d31006807c04c3802025fd332b89890c40439a61ec1312d870959364a31b24d8d12466c91036378142424d11e6808e3343f994234100dc0508c94c429a61f8cd0f0098740403581a22e50114c40843403e99a22407911e8887c42434a1214d09086807304241ca620a500ec0986903440e20a030e0ff26c7e3363e99a1c80d8f9e887bc423d4a11e58d4f06847731e3b0211d6530e86807304c3901a1c7104e18706f9403749b1b5904d8c406b3363518f1a40d8d188467c40331a1194d00d188267c403219b19b104cb870649363198a188c54c262860c422fe2056650abd29958940aeca0183104bf8815c940abc9b15a4d0bd25a5d92c2e31516fd10b5884599352c49615d8a8acc5055c422a6201301088c0685304c258201140d0a4080440342ae20953100a20804a03629e1c94b0e0a326c5033727994938c549a6284cc4125e1c12a4d892682483292398a11a4d48b25a4492c2199a908cac8262a403141fc9b0fa4d07066c340281e9a00dccd0660503c334190140fe5047d2803b3401a9950f64b4792583b62a1d6208e70e0712823792c1b31b0d58a8580383493519c968ca4b062c6a3062b17b108b98805a63c2c02a15fa68abd10538842894c13ca10999084ac802434c119a1088cd042098200420f81a07b1043b8721cc380dc9b068cd83266818c410be1c85b0e02b26c1464009b1b04b1042387210c3807c9b0381001a06c0c02805e2082b0e41387008936039a0018cd80a0500407f0183f0081f4020f600077 13 4 12 8 1 5
def s51Data : (Nat → Nat × Nat) := fun i => decodeNode 8 20 0x630a8620a53349c0349a01c9a02a94328920288e6208c01e8c9408b9408a934873148501285034836207e01e7e3287d9347b3347894077334769407504074034733287192c706207032a7002a709406d9406c9406b3406b9406a9346ac4065640633356263458c385793657c3850336503344fc384e9364ec404b34049c384434043340429354192c41940376403692c3264031634306292f6202f9352e92c2e3352e3342e32a2e3142e9352d92c2d6352d6202d3352d3252d31d2d3142d0122d6282bf4c2ac382993629636296342933629036299342834028334280402894c27940266202601e26f4425c422594225342253402594c2494024c4123c3823936233362333423f4422c422294222635223422231e220422294c213402104c2103421c4120c3820940209362064120620203362031e2003620c411cc401cc411bc381b9361b3141b3151a3141ac4116c401692d1592c1562a15f4414c42149351492c1462a1462814c4110c4010c390fc380f9360f3370f3290f3150f3140fc410ec380e9360e3410e3290e3140e9350d92d0d92c0d3350d32b0d3150d3140d941099400992d0892c0862a08c4107c38079410792c076360762a079350692d0692c066350662b06621066200631e0602a06f4d05f4405c420594c0594205642056400534c05342053340504c050420503405c4104c3904c3804936043360433404c4103c3903c3803936036400363603c4102c3902c380293602040020360202802c4101c3901c38019360134001336010280107f0007e0007d0007b0007700 i
def s51Tags := dagTraceTags s51Mask 40 (dagTagBases s51StockWords 0x8040201008402010080422110884420884422110150a8542a10c06030180030180c0600080402010f0783c1e0f 0x9494909090424a4a48480101050504282020202100000002020707030100e0e0e0e0e010181c1e1e0800000001 40) 8 s51Data
def s51States := dagTrace s51Mask s51StockWords 8 s51Data
def s51Move0Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17c5ab494e307b9ac5a909398a320820 5 i.val)
def s51Move0Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17c5ab494e307b9ac5a909398a320820 5 i.val)
def s51MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x7380e7, 0), (0x840108, 1)], [(0x1080210, 1)])], s51Move0Map, s51Move0Inverse)]
def s51Moves := dagMoves s51MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Autos : DagMovesOK s51Mask s51Goal 25 s51Moves := dagMovesOfCheck (by decide +kernel)
def s51Check := dagCheckNode s51Mask s51Goal s51Chart (dagKnownCloses s51Goal s51Cuts) 230 s51States s51Moves s51Links s51Sample s51Tags
def s51RootAt (token : Nat) : Bool :=
  let s := rootState s51StockWords 8 token
  !dagAllowedRoot s51Witnesses s.2.1 || dagLocal s51Mask s51Goal s51Chart (dagKnownCloses s51Goal s51Cuts) s ||
  dagRef 230 s51States s51Moves s51Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51RootBlock0 : treeBlock 0 64 s51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51RootBlock64 : treeBlock 64 64 s51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51RootBlock128 : treeBlock 128 64 s51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51RootBlock192 : treeBlock 192 64 s51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51RootBlock256 : treeBlock 256 64 s51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51RootBlock320 : treeBlock 320 64 s51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51RootBlock384 : treeBlock 384 64 s51RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51RootBlock448 : treeBlock 448 64 s51RootAt = true := by decide +kernel
theorem s51Roots : dagCheckRoots s51Mask s51Goal s51Chart (dagKnownCloses s51Goal s51Cuts) s51Witnesses (dagRef 230 s51States s51Moves s51Links 0) s51StockWords 8 = true := (@treeBlock_merge 0 256 256 s51RootAt (@treeBlock_merge 0 128 128 s51RootAt (@treeBlock_merge 0 64 64 s51RootAt s51RootBlock0 s51RootBlock64) (@treeBlock_merge 128 64 64 s51RootAt s51RootBlock128 s51RootBlock192)) (@treeBlock_merge 256 128 128 s51RootAt (@treeBlock_merge 256 64 64 s51RootAt s51RootBlock256 s51RootBlock320) (@treeBlock_merge 384 64 64 s51RootAt s51RootBlock384 s51RootBlock448)))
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
theorem s51Block224 : treeBlock 224 6 s51Check = true := by decide +kernel
theorem s51Blocks : treeBlock 0 230 s51Check = true := (@treeBlock_merge 0 112 118 s51Check (@treeBlock_merge 0 48 64 s51Check (@treeBlock_merge 0 16 32 s51Check s51Block0 (@treeBlock_merge 16 16 16 s51Check s51Block16 s51Block32)) (@treeBlock_merge 48 32 32 s51Check (@treeBlock_merge 48 16 16 s51Check s51Block48 s51Block64) (@treeBlock_merge 80 16 16 s51Check s51Block80 s51Block96))) (@treeBlock_merge 112 64 54 s51Check (@treeBlock_merge 112 32 32 s51Check (@treeBlock_merge 112 16 16 s51Check s51Block112 s51Block128) (@treeBlock_merge 144 16 16 s51Check s51Block144 s51Block160)) (@treeBlock_merge 176 32 22 s51Check (@treeBlock_merge 176 16 16 s51Check s51Block176 s51Block192) (@treeBlock_merge 208 16 6 s51Check s51Block208 s51Block224))))
theorem s51Known : Known s51Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s22Stock) s21Stock) s19Stock) s29Stock) s37Stock) s35Stock) s33Stock) s45Stock) s50Stock) s49Stock) s48Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s51Stock : Lower s51Mask s51StockWords s51Goal 9 := by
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
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
def s52Mask : Nat := 0x1fffc1f
abbrev s52Goal : Nat := sGoal &&& s52Mask
abbrev s52StockWords : List Nat := projectDAGStock s52Mask sBase [0, 2, 3, 4, 5, 6, 7, 8, 9]
def s52Fact : (Nat × List Nat × Nat × Nat) := (s52Mask, s52StockWords, 9, s52Goal)
def s52Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x18bdab49ca307a507315cd62d4418820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s52Stock : Lower s52Mask s52StockWords s52Goal 9 := by
  apply lowerRelabelMasked s52Rows s51Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s53Mask : Nat := 0xf7bdef
abbrev s53Goal : Nat := sGoal &&& s53Mask
abbrev s53StockWords : List Nat := projectDAGStock s53Mask sBase [0, 1, 2, 3, 4, 5, 6, 7, 8]
def s53Fact : (Nat × List Nat × Nat × Nat) := (s53Mask, s53StockWords, 9, s53Goal)
def s53Cuts : List (Nat × List Nat × Nat × Nat) := [s48Fact, s46Fact, s40Fact]
def s53Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 3, 6, 11, 15, 17, 20, 21, 0, 0, 0, 1, 5, 7, 8, 10, 12, 13, 16, 18, 22, 23, 1], rfl⟩
def s53Sample : (Nat × Nat) := (0x80181a03060081400008542e140b044240f0802c1a060600c1402040002e150b05024110803c1a0b060181403040080e000b0542414080441a0f0602c14060400c0e02028002415080501a110603c140b040180e03028080200, 40)
def s53Witnesses := unpackWitnesses s53StockWords []
def s53Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x0 0x0 2 1 1 1 1 2
def s53Data : (Nat → Nat × Nat) := fun i => decodeNode 1 2 0x0 i
def s53Tags := dagTraceTags s53Mask 40 (dagTagBases s53StockWords 0x4020100804221108844288c4623118150a8542a10c06030180030180c0600080402010804020100870381c0e07 0x454d49494822222624248880808081101010121206060200008181818180707070707000080c0e0e0800000001 40) 8 s53Data
def s53States := dagTrace s53Mask s53StockWords 8 s53Data
def s53MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := []
def s53Moves := dagMoves s53MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Autos : DagMovesOK s53Mask s53Goal 25 s53Moves := dagMovesOfCheck (by decide +kernel)
def s53Check := dagCheckNode s53Mask s53Goal s53Chart (dagKnownCloses s53Goal s53Cuts) 0 s53States s53Moves s53Links s53Sample s53Tags
def s53RootAt (token : Nat) : Bool :=
  let s := rootState s53StockWords 8 token
  !dagAllowedRoot s53Witnesses s.2.1 || dagLocal s53Mask s53Goal s53Chart (dagKnownCloses s53Goal s53Cuts) s ||
  dagRef 0 s53States s53Moves s53Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53RootBlock0 : treeBlock 0 64 s53RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53RootBlock64 : treeBlock 64 64 s53RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53RootBlock128 : treeBlock 128 64 s53RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53RootBlock192 : treeBlock 192 64 s53RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53RootBlock256 : treeBlock 256 64 s53RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53RootBlock320 : treeBlock 320 64 s53RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53RootBlock384 : treeBlock 384 64 s53RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53RootBlock448 : treeBlock 448 64 s53RootAt = true := by decide +kernel
theorem s53Roots : dagCheckRoots s53Mask s53Goal s53Chart (dagKnownCloses s53Goal s53Cuts) s53Witnesses (dagRef 0 s53States s53Moves s53Links 0) s53StockWords 8 = true := (@treeBlock_merge 0 256 256 s53RootAt (@treeBlock_merge 0 128 128 s53RootAt (@treeBlock_merge 0 64 64 s53RootAt s53RootBlock0 s53RootBlock64) (@treeBlock_merge 128 64 64 s53RootAt s53RootBlock128 s53RootBlock192)) (@treeBlock_merge 256 128 128 s53RootAt (@treeBlock_merge 256 64 64 s53RootAt s53RootBlock256 s53RootBlock320) (@treeBlock_merge 384 64 64 s53RootAt s53RootBlock384 s53RootBlock448)))
theorem s53Blocks : treeBlock 0 0 s53Check = true := rfl
theorem s53Known : Known s53Cuts := (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s40Stock) s46Stock) s48Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s53Stock : Lower s53Mask s53StockWords s53Goal 9 := by
  apply lowerDag _ _ _ _ s53Autos _ _ _ s53Known _ s53Roots s53Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s53StockWords; decide +kernel
  · decide +kernel
  · simp only [s53Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl <;> decide +kernel
def s54Mask : Nat := 0x17bdef7
abbrev s54Goal : Nat := sGoal &&& s54Mask
abbrev s54StockWords : List Nat := projectDAGStock s54Mask sBase [0, 1, 2, 3, 4, 5, 6, 7, 9]
def s54Fact : (Nat × List Nat × Nat × Nat) := (s54Mask, s54StockWords, 9, s54Goal)
def s54Rows (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17c5ab494e307b5cc5a909398a320820 5 i.val)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s54Stock : Lower s54Mask s54StockWords s54Goal 9 := by
  apply lowerRelabelMasked s54Rows s53Stock
  · decide +kernel
  · decide +kernel
  · exact suppliesOfCheck (by decide +kernel)
def s55Mask : Nat := 0x1ffffff
abbrev s55Goal : Nat := sGoal &&& s55Mask
abbrev s55StockWords : List Nat := projectDAGStock s55Mask sBase [0, 1, 2, 3, 4, 5, 6, 7, 8, 9]
def s55Fact : (Nat × List Nat × Nat × Nat) := (s55Mask, s55StockWords, 10, s55Goal)
def s55Cuts : List (Nat × List Nat × Nat × Nat) := [s51Fact, s52Fact, s54Fact, s47Fact, s43Fact, s44Fact, s45Fact, s40Fact, s35Fact, s42Fact, s31Fact]
def s55Chart : Option ({ rows : List Nat // rows.length = 24 }) := some ⟨[0, 2, 3, 4, 6, 11, 15, 17, 20, 21, 0, 0, 1, 5, 7, 8, 9, 10, 12, 13, 14, 16, 18, 19], rfl⟩
def s55Sample : (Nat × Nat) := (0xb054261409044200f0702c1a06060101403048081000098542414080441c0f0682c1806050101203040080e00090542014070441a0f0602c1406048101003038080a00080541c1406844180f0502c1206040100e03028080200, 40)
def s55Witnesses := unpackWitnesses s55StockWords []
def s55Links : (Nat → Nat → Option (Nat × Nat)) :=
  dagLookupLinks 0x80e02038080e02038080e02036180d82036080d82036080d06030280c0202c280b0202a180a06028080a0202618090602408090202408090202408090202408090202408090202408090202408090202408090202408090202408088602208088202208088202208088202208088202208088202208088202208088202208088202208088202208088202208088202208088202208088202208080602008080202008080202008080202008080202008080202008080202008080201e18078201e08078201e08078201e08078201e08078201e08078201c18070201c08070201c08070201c08070201c08070201c08070201c08070201c08068601818060201808060201618050601218048201018040200e18030600a180282008180202008080202006180182006080182006080106004080102004080086002080005ffc27ff01ffa17fe05ff807fd85ff227fc81ff207fc81ff207fc81ff207fc81ff017fc01fee17fb05fec07fb01fea17fa05fe617f981fe607f905fe407f901fe407f901fe027f785fde07f705fdc07f685fda07f681fd817f585fd417f501fd407f501fd407f501fd407f501fd407f501fd407f501fd407f501fd407f501fd407f501fd027f401fce17f381fca27f205fc047ee8dfb627ed81fb607ed81fb417ec85fb207eb0dfaa17ea81fa627e889fa017e785f9c17e685f9a07e605f9617e40df9007e401f8e17e305f8a17e281f8817e185f8417e085f8017df85f7c17df01f7a17de81f7a07de05f7617dd81f7607dd81f7607dd81f7607dd05f7407dd01f7407dd01f7407dc85f7017dc01f7007dc01f7007dc01f6e17db81f6e07db05f6a17da81f6a07da81f6a07da05f6617d905f6407d885f6017d801f6007d785f5c17d701f5a17d681f5a07d681f5a07d681f5a07d589f5607d581f5417d501f5407d501f5407d501f5407d485f5017d401f4e17d381f4c17d301f4a17d281f4817d185f4417d009f3c27ce09f3427cc09f2e17cb05f2a17ca81f2817c985f2227c805f1e17c705f1c07c701f1c07c701f1c07c701f1a17c681f1a07c681f1817c601f1617c581f1607c391f0e07c305f0827c185f0417c085f0207be91ef817be01ef807be01ef807be01ef807be01ef047bb85eec17ba85ee817ba01ee807ba01ee807ba01ee807ba01ee617b791eda27b605ed617b505ed217b405ecc27b301ec637b105ec217b005ec007af85ebc17af01eb827ae01eb807ae01eb807ae01eb807ae01eb807ae01eb807ae01eb617ad05eb027ac01eb007ac01eae17ab05eac07ab01eaa17aa81ea817aa01ea807aa01ea807a985ea417a901ea407a901ea217a881ea207a881ea017a785e9e07a781e9e07a781e9e07a781e9e07a781e9e07a781e9e07a781e9c17a701e9c07a685e9817a601e9807a601e9807a601e9617a505e9217a481e9207a405e8c27a209e8807a185e8607a181e8607a105e8407a085e8017a001e7e179f05e7a179e05e76179d81e76079d81e76079d81e76079d81e76079d81e76079d81e76079d81e76079c89e70179c01e6e179b81e6c179b01e6a179a81e6a079a05e68079985e64179901e64079901e64079901e62179805e60079785e5c179701e5c079685e58179601e58079601e56179581e56079581e56079505e54079501e52179481e50179401e4e179381e4e079381e4e079381e4c179285e48179201e48079201e48079201e4617900de3c278e85e36278c89e30178b85e2c178a09e26178889e1e278689e18178509e12178405e0c278285e0a078205e06178105e00278001dfe177f81dfe077f81dfc177f01dfc077e09df4277c85df2077b89dec177b01dec077a85de8177985de6077981de4177885dde27760ddd6177505dd2177405dce177381dcc177285dca077205dc8077201dc8077201dc8077201dc8077201dc8077185dc4177101dc2177005dc0077001dbe176f05dbc076f01dba176d89db2276c05dac276a85daa076a05da8076909da2176881da2076805da0076785d9c176609d96176581d94176485d8e276305d8c076285d8a076281d8a076281d88176201d8807608dd80175f85d7c175f01d7c075e09d78075e01d78075d09d74075c85d6e275a89d68175a01d64275885d62075805d5e175781d5e075781d5c175685d56275505d54075501d54075409d4e175305d4a175281d48175201d46175181d46075181d46075181d46075181d46075181d46075105d44075085d42075005d3a374e05d34274c85d2e274b05d2a174a05d28074985d26074905d20274709d1a174681d16274505d12174405d10074401d10074401d10074401d10074401d10074401d0e174381d0e074381d0e074381d0c174301d0a174205d06174181d06074181d02273f0dcfa173d89cf0373c01cf0073821cda37350dcd2173481cd2073291cca073189cc2272f89cba272d0dcae372a89ca4372809c9e172781c9c172609c92372405c90072401c90072401c84672101c84072085c82071d1dc74071921c62171615c48870e9dc36270c89c2e270b05c28270985c20370611c10470309c0637000dbfa36fc91bec36fa85be436f809bde16f60dbd426f38dbbe86ef05bb826ec8dbae26ea89ba626e905ba026e785b9a26e589b9416e409b8a36e205b8426e009b7c26dc19b6c26d98db6226d789b5836d509b5026d309b4a16cf99b3c16cc95b3016cb09b2636c905b2216c789b1c16c685b1a06c589b1226c389b0a26c205b0616c105b0216bf89aee86ba89ae436b695ad816b601ad616b40dacc26b209ac426b101abe36af05abc06ae85ab816ad09aac46aa85aa436a711a9826a585a9416a219a8616a105a80269d95a6e469a89a64369809a5c26958da4e46920da40468c9da2c36898da20368611a1616840da0e16820da042680859fe267e899f6267d059f0267b859ea2679899e41678099dc2676099d046728d9c43670859be266f059b8266c8d9ae266a899a436680999c266609994266501992166389988366109980265e11978065d85974165c0996a36590d95e36560d95236538994a265189940364f09934464b8d92c16498d92226470d9163641a1900363e8d8f4363b8d8ea2639898e036368d8d43634098ca3632058c4262f8d8ba262d0d8b0262b858aa2629898a22628818a016278588e86230588c062285886262105882161f8987c161e85874361c09868461811858461319848261109834860b1181a96050d80c45ff217f445fb117e065f5957cc55f2097ace5e98d7a225e61579425e38d78835e10978025df0977445db1175c85d49574e25d19173e45cd1572e35c99172225c70d71825c41170c25c20970235bf896fe05bc996ee25ba896e435b7116d825b48d6cc35b0956ba45ae056b235ab0d69e75a0b967c359b2166a15979965a259589642a58f0d62c85881961c25858d60875808d5fc357aa55e43574295ca356f1d5b8256d095b0256a115a235678959645648958e25628958625608957e255e89576255b9156a25598956225578955835529d544354f8d536454c0d52a35490d52025451950e354305504453f8d4f8353b954ea253a054e42538854e01537094d825348d4cc3531114c0252f854b6452c894ac352a094a425288548cb51c3946c2516a545435112143c450b2141c85060941425012140024fd953f224f91d3de34f41d3ca34f0913bc34ed8d3b224ec053aa34e9893a034e68d39624e48938c34e09538014df8537a24dd0d37214dc0536e14db0536c04db0136634d80d35c24d68535434d50134e34d19134224cf0d33064cb0932634c80d31654c50531404c48531014c40130a34bf992f834bd852f224bb892e834b9092e024b68d2d054b2112c614b0892be24af812b834ab952ac14a9112a024a70929824a50929024a30928824a08d27c349d11270249a1125e54968925a04950d25024911923a548d8923034899522034870921444831120a148189200347e8d1f6247d051ec447a851e62478891dc3476851da0475891d60475051d02473851c64470891ba446b991a834688d1a204670d19824660118e54620d182345e91178145d0916e345a8916624598115c54560914884508d140144e11136144c0d12e14499111c54458d10e4441150fa543c910ee2439910e22434a10ca4430150b2742a150a044259508c542209082341ab106244161505424140904654100d038440b9502644079101a24050d00a540205004240008ffa33fc14fe273f2b0fc243ed98faa63e988f9e43e688f9243e214f8613df90f7833db94f5e83d590f4c53d110f3863cc10f2a33c988f2033c784f1073c28cf0243bc24edca3b418eca33b10ceb863ad08eaa53a890e9e23a704e8e739ea8e76239a98e64339520e4c43918ce3c538e84e30538b08e2a138a04e26138888e1a438604e1423838ce0e038304e0a138204e00437f84dfc137e08df0437c00df0037c00dee137b80dea237a80de8137a00de4237808dde13760cdd2337388dc2636a34d9e536514d90235f28d76335c88d70135918d62135234d32b346b0d06a33ca8cdcb33320cb2d32b88c94d31e38c5af30f3cc38230830c04e2fb30be632f790bcaa2ef98b9742e21cb70c2d994b5e42d514b3eb2cd90b22a2c804b1842c220af882bb94adaa2b414aca32b204ab4a2ab10a92d2a290a7c729a28a6422978ca4aa29014a2ab2890ca1a5282a09fa8278b09d66270a89acb26150978625830946d24f9092aa246a0906a23ca88ea4235a88ca622f988b07225b4888721c30864621428844620e1882e5208988185203187f0e1f5b47c871ed28798e1dccc75ac1d39874261ca3471881c1a46f2a1b9986d491ac4869101a28c66ee194b864a418d2c628618430604617ca45e091768c5d05172105bc616b9c589315e9c56e61589854ea14f24534414a1852231451c508613e9c4e2c1351c4c0a12c20498c12394488311e204669113b0444510d9c42c51091040cc0ff203e6b0f3343be70ed143a290e3a8372e0da1435690d29834050c8bc306e0bb342d2d0b0a02bc30ad102a670a61c284a09f8c278309c10266508f5421b1080341e2f071b8197805d4415eb04fc0128b040500d9402ccc08f201c3c056d00eb8026a000c80001 0x65c01065b02865801c65b01065802865a01065901065902865802865801065732465601065601c65601062901061b01062801061a01062701061901062601062501062401062301062201061f01065502865563465403463301061d01061c0106320106540286310105ef00861501c61401061301064a01061201064a01c65301c63001062f01064a02860f01060e01060d01060c01064103462d01064063464303460801060701065133465003464902865201c65131c64802860601064003460501065001064063464f31c64803460401060201063f034601010e4003460001064e02863d03463c03463b03464e33064702864c31c64d03462c01063903463803464c930636034635034637634637034637634e3503464163464363464b01064033464a01c63f334e4033464a02863d63463b63464a02864a634639934636328637334e3501c643634640334648634649010643634648330e40334e4032864733063733463731c5fb0106460106450285fa01c64401c5f701064301c5f601064201c5f501064101c62b0105f40105f30105f201063e01063d01c63c01c62a01063a01063701063601063e01c64601c64693464592c64362064031463700864493464493064363464363464363464262864262563f31464101d63600864163464032963f31463b01163500864063464063463f33463a01c63a02863d62063b31463e02a63901263d63463c62863801063b63463a62863902863801c63993463802863732963631463500863763463762863632863532863432862b03462d01ce2a02863431c631034633028632930631630e2b32862f63063033062f93062e33c62d93462d02862c93062b02862b63462a62862931c61e02862962861c03462902861c93462963462633462831c62601c61d03462702862802a62731c62762862631c62693461d334626934626634626628626934625628625328624634623034622628e22328622328e2101d621628620c4061f03461c31c61d31c61e01c61d32861d33461c62961b31c6183285f802860901c5f903460a01c61b6285f203461b0285f293461b63460c3285f663460c6345f463460f33461a31c5f603460801c5f403460f01c5f303460e02861503461403461902861a02a61931c61463461962861562861331c5f663461331c5f493460e32860f31c60d31c5f00345fe01c5f10345ff01c5f193461831c5fd01c616034617930616630df63346159345f6334df463460e62861592c61462a61262061431c61331c61331c61231c6133286133286139346106306129346126285f06285f1334611330610930df633460f9345f333460f934df43345f633460f6345f433460c33460f62860f93460e32860e31c60d31c60d328df632860e934df462860e628e0c33460d32860d934e0c62860c31c60c93460b33c5fd32860a02860901c60863460863460131460532960131460862060531460863460663460733460633060231c6056346043306023286030286023286029346003286019346006296016206009345ff0345fe01c5ff6285ff9345fe6345fd0245fc9305fb31c5fb9345f231c5fa92c5f66205f431e5f331c5f90345f801c5f79345f79305f66345f66345f66345f56285f56255f43295f49345f33285f49345f33345f26295f10345f001c5f19345f19345f09345ef0085ef31c5ef0285ef0105ef3285ee6284960105ed62859701c4390104930105ee9344920105ed9345960284360105cc3355ee3295c731451b0355ed02949101243501137a0085ccc405ee94049001051bc405ed9404340105ec32851e03559501d4d50113790085ec33448f0105e364048e0105ec33448d01057d01c48c0105a763459401c43301052094054101c4320105a794043101051d9405ac64043001052a01c4d40105e63345ea9345e962848a0105e862859201c42f0105eb9345c631452003559101d48901242e0113780085eb9405e331d5c531451d0355ac01d48801242d0113770085ebc385cd3355c431451c0355a902948701242c0113760085eac405c36205bf03548601e42b01d3750085ea92c5e73295c23145be0355e502948501242a0113740085e932b5c13145e802b4d30134840124290113730085e76284830105e79344820105e36284810104800105e631c47f01c47e0105e562858c01c4280105be9405e59345bc0284270105bf9345e403458b02842601c58a01c4250105bb62856601c42401052094056b01c4230105bb62859f01c42201051dc405a96345a301c4210104d202855401c4d10105bc31c5ac62858701c41f01053d01c41e0105a331c5e404053b02841d01c53a01c41c0105a862853601c41b0105e4c385bd92c5aa62059f32a59d31e5c80354d201d5c00084740105dc3284730105e3c405cd6404720105e3c404710105dc3344700105e394046f01046e0105e393446d01046c0105e3c4046b0105de31c46a01c4690105e29344680105540284d201c4cc0104670105e26344660105e19404650105dc3344620105e032a51803558001d4cb01146101037200857d0284600105df3405de31c45f01c5db93445e0105510285dd01c5dd03457c01c43e0105dc32845d010ddb63445c0105db63445b0105da9405d931ed180355800294ca01145a01037100845901057f035d170294c90114580103700085d894057d0344560105d703457c028c3e01045001044f0105d634044e01c44d01044c0105cc62844b0105d503444a0105cd6284490105d4c3c4480104460104450104440104430105d30284420105d29355d192c5ce6355c90355d002a5cf0294c701136f0085cd6344410105ce93c5cd6404400105cc9355cb0364c601143f01036e0085cb31c5cb3285c802857901c4c501054d01c4c40105cac3c4c30105c993c4c20105c803452901c4c10105c86405c7628dc63285c4934dc56285c76295c162851202936d0085c664051403557301136c0085c53355c133451303536b0085159405710105c36285c231c5c66205c531e5c131c51503557001136a0085c431c5c66405c59405c43285c3c385c26365c16345ad01d3690085159405ad31c5c001c56f0105c0028526010d2064056b03440e01056403440d01054d0344c0010d1e63456d0404bf0105bfc405a204056c03440b01c52064056b02840a010d1d9405a99345a30344090105bfc385be9365b992c5ad3145bc0364be0124080105be62856a01c4070105bb6285660284060105bb62859f0284050105b96285bd02856901c4040105bc6285bb6345660344030104020105bb63459f0344010105bbc404000103ff0105b093c4bd0105650283fd0105640283fc0103fb01056301c3fa0103f901056201c3f80105ba32856001c3f701055f0283f601055e0403f50105b9c403f40105b993459e03455d0283f30105540344bc01c4bb0105b83345b732859a0405af3285b63285530345520405510345b301c5b53405b43345b2028d186345500405b33345b232459903454e0284ba01054d0284b90105b163c4b80105b0c3c4b701054c01c4b60105af3405ae33454a0285af6405ae634549040d143285460345ad934d136285ad62851534059802854501c54401c54302853d0343ea010d206405410343e90105acc4051c6403e80105acc40d1d6403e70105206405410283e60105ac94051d6403e50105a76403e401054001c3e301052a0284b50105ac93453e0283e201053d0283e10105acc405a96345a30343e00105a962853c01c3df0105a36285ab04053b0343de01c53a0283dd0105a86285360283dc0105aa02853901c3db0105abc385a192c59f62a59d31d5aa3145a50354d20115a40085a86345360343da010d206345350403d90105a9c40d1d9343d80105a99345340283d70105330283d6010da76403d50105a863459d0343d40105a8c40da79343d30105a76285320283d201053101c3d10105a7c405a60343d00105a631c5300283cf01059b03452f0283ce01052a0344b20105a50345290284b101052801c4b00105a594051534052701c5a402852601c51531c5250285a3c405a39345a2c3859f6295a162059d3295a03145990354bc01159800859fc4059e94059dc4059c33459c32859b94059963459a624599c40598634d050405970283c9010d059345966345919404ff0405350283c7010595c4056d040cfb0344af0105919405010405410283c60105836205953295733144fc0344ae0123c50104f80403c40104f60403c301058d63558362057e31d5723144f303459301e4ad0123c20104e90404ac03452a0284ab01059493550493454092c5876355416205933144ac02952a01d57100858b04053b0343c001c56a04058c03453a0283bf01059192c58d62057031459203650403458702a4aa0123be01050304053c03453d0283bd01059194050004056b0283bc01058e94059064058f31c5890405380343bb01058e63c5856284fa04052e0283ba01058d9404f204058802853701c3b901056a94058c93458bc3856a93658a93550493456992c56662a53c62956b62058933155c31d58831457903555401d56f008587c4053c93453d6344f90403b801058663c585634cfa04052e0343b7010cf80403b501058563455c0343b4010585c40cf70343b3010cf60403b20105840343b1010cf50343b0010582634cf103452b01c3af010583c4055a040cf00343ae01058293558392c57e32956e314cf303452d02a4a90123ad010582c40cf204055903452c0283ac0105580343ab010ce904052a0344ac0284a60104e80405540344a70284a501058092c57e62057731e4e603457d02a58163c55103457c028580c4057f940550040ce503457631c4e404057ec4054f040ce303457dc4057c63457b63c5790345290284a40105280344a301054d0284a201057ac3c57531c4a10105780284a001054c92c57963552862954d6205783145740125289345296405773344e1040576340d75334ce0034577c405763405480404df034575334574034570628cdb02852501c573934546034cda0285706355736205723144dd03457101e5709404dc04056f02852601ccd902856e634542034cd801c56bc40535640d016345646354fc63455e62055a31454d03556d02954600856cc3856b92c56a63656563550463453c62a56662956962056833155c32956731454e035554029545008566c40565934d6363456593556492c56362a56262056131455302956001d54400855f63455ec3855d936556314552035d4c02954300855cc40cf893455b934cf663455ac3855993655862952b336557329cf332855631454f035555029542008554c40ce993454e6345539354e693455292c55163555062054f31454902a54801254e93554d92c52862a54c62054b31454701254a6345490404e193454804054703454692c54562a52532a54431d4dd31c54331454200853dc4053e934d03634541c40535640d0063453e93554192c53263550463454062053f31452a0294ac01d52700853ec4053d93453c63453bc3853a93653662953962053833152e3295373145290354a701d526008536c40532934d31634535c3853493653362950462852b314d28029525008532c4053163453094052f93452ec40cfa63452d94052c93452b340cf232852ac405299344e86345299405286345276345266285253344dc31c51102839d01c51002839c01050f02839b01c50e01c39a01051932850d01c50c01c39901050b02839801c50a01c39701052462852332850901c39601050801c395010524c40394010523c4050701050601c39301051b62850501c392010522c3852092c51d62a51531450401c49f01239101051c62850301c390010521c4050201c38e010521c3c52094050101c38d01052094050001c38c0105209404ff01c38b01051f9344fe01c38a0104fd01c38901051f93151e3295143144fc01c49e01238801051e9404fb01c49d01038701051d63551331449c01238601051dc4051c63438501051dc4051c64038401051b93551a33651231449b0123830105163284ef01c4ee01051a31c4ed0104ec01051a3284e901c49a0104e801c4990105163344e701c49801051892c5193364e601c5189405179344e501c4970105169344e20104de01051563551462051331e4dd0105159404dc01051593451231c4db0105146344da010513934512328510c40511c3851092c50663550c6295096254fd6204f43144ee02a4ef0294e701d4de00850f92d50e62b5046295096275016214fc6204f831f4f63154f331450d02b4e901f4e601d4e10134dd00850694050c93450bc3850a9365049345036295006204fa3294f23144e801d4dc008509c4050863450701c5069365059355049345036354ff6204f13144ed0364db008502c3c5019405006404ff6284fe9314fd6364fc6344f931d4f03144ec0364fb0294da0084fa6354f96204f731e4f53144eb0364e401d4e00114d90084f8c404f73344f69404f53284f46364f36344f23354f131d4f03144ea0364e30114d80084ef9344e201c4ee62a4ed31d4ec3144eb01d4ea0084e9c404e86404e79364e69344e56204e43294e33144e20364df0124e1c404e03344df0284de62a4dd6284dc3294db31d4da3144d901d4d80084c86284d73344d6328cd59404bf0404af034c9d0284d3c404c634049b0404d533449e0404ae0284d394049c0404ac01c49a0404d40284ab01c4cb92c48c02a49fc404cf3244d40284d393449f0404aa0284d3c404be0344d20344a701c4990404d10344a501c49fc404be6284d23284c50404d10284c10404a80284d00344a70284cd3404ce3284cf0344cd6284ce9404cdc404b3034c9a0404b20344a6028c990404cc0344a50284cb62046001e43e01c4ca9404c9640c970284c50344c10284a401c4c66284c83304b00344a301c4c40284a201c4c793c4c66344c20344b692c4c56354b06294c46204c332a4c231e4b09344c1640c9e6344c00344bf0284bec40c9c9344b80344be93449f6404bc3344ba0404bb0344bd034cb60284bc9404bb940c9a6284ba3284ba9354b992c4b862a4b032a4b731d4b631449f6404b43304b50344b104049f628cb00284b49404b30084b29404b1628c993284b19404b03344aa934ca30344aec40ca20344af0284aa9354ae92c4ad6204ac32a4ab02a4aac404a73284a40404a5028ca10344a9940ca00284a89404a79344a69404a59344a46284a46354a36294a26204a13294a031449802849f93549e92c49c62a49a02a49fc4049902849fc4049b62849e94049d03449cc4049b63449ac40499640498936497620c4803449301c491934c4b04049601c447328495034494028490c40c4b628493334492328c89634c44034487c40c88934472040c4003449193548493447633543f03449002a48994048f02848863548463448e01e47d32448c02846e92c48163548f62048e31e48c01d47c01948d62146162048c01f48b01b47500948693447f33448562848303447e02848992c48862a48462848a03648102a487628449040480028489940445040488c4048763444104046b01c486c3848593648493448203643e04048393448231c481c4048063446b31c47fc3847e93646862047b330456034c3e04047d63447c33447904047a02847b940479628c3c02847a94043b028479c4043d04047802847662847793c47663445762045203443a01c475028472c4047494046d628c49328473940c45328472c4047194046b934c4132846d93547092c46f62a46e31446002946402546dc4046c93446b62846ac3846993646831446764046663446534046494046302846231546131446001345500f45100945fc3845e31443e01145d94045c64045b32845a634459335458334c5701d457314456940c3e328455940454028453008452c4045163445003444f01c44ec3844962944562044131e43e01d44d63444c31c44b93544a93244963544462044832a44031e43f31c447025446c3c44564044462844393144263244133544032943f32843e64043d04043c03443b01c43a934435934b920403c902843901c4146284383344373283c803438f028434c40b92628436328c2e6343c7040b8b0343d901c42cc40c2d9343e8040b840343d802843593542993441233538303443402a42e94038d0404320283c601c3880343c501c42d63542963438603443001e3820403c101c4339353919343e392c41f63543262043132a43031e41901942b93442604041d0343c002842a62840704042803441c0283bf01c42e92c42d62a42962842f03639103441f02a3be01c42c6283900403df03441e0283bd01c42e94038c0404230283bc01c42dc4042c6343850404210343e001c42bc3842a9364299344270364080284200343a901c40794042893442731c426c3840793642593539193440492c42462a3df62942362042232a42131e40831c42001d41fc403df93441e6343e031c41dc3841c93641b6293db6203d431eb820403aa02841a0343a90284173404183283810404190343a80284176283a7034b7f0284189403f104037e0283a501c417c403800404160344150283a601c3ef0403cb0343a402837d01c4126284143303ca0343a301c4110283a201c41393c41263440f0343eb92c3ca62941162041032a40f31e3ca93439f02837c01c37b04039e01c40e9403d9340b8d32840233540d329b883283f531440c0294099364089343d86363fb629b866283f46203ed02940bc3840a92c40962a4086284073363fd3353913343df32a40632940531d4043143f20294039403fd628400334bfa328402c384019364003363ff3293f73143fe0293fd9353fc92c3fb62a3fa32a3f931d3f83143f73343f63283f5c383f49363f3636beb01d3f2940b826283816283f10343f00283ef0083ee92c3ed62a3ca32a3ec31d3eb31437b31c3e8c403ea9403e2628b903283e99403d9340b8c3283e8c403e79403e09343d8340b853283e29353e692c3e562a3d23353913343e431d3e33143cd0253e2c403e19343e06283df3343dec383dd9363dc3293d431d3db3143da9403d26283d3334bd13283d9c383d89363d76363d631d39131cbca01d3d59403d49343d3340bd03283d2c403d13343d031c3cf6403ce6343cd9403cc0283cb0083ca3343c7c38bbd9363c96293be6283af314ba30293c80193c7c40bc6940bbc9343c59343b83353ae314ba20293be6293c66213c56203c431f3c33153c23143c101f3a801b39e0093c0c383bf9363be9343bd6293bc6203bb3313ba3293b431d3b93143a901d3b8c383b79363b33363b0314ba10293b60193b59403b49343b33403b29403b16283b03403af9353ae92c3ad6343ac62a3ab31dba001d3aa9403a99343a89403a70403a60283a501c3a40083a36293a26203a13293a031439fc4039e63439cc4039dc3839c92c39363539962939662538962038731e39b92d39a62b39162939662738d62138862038631e38201f38101b37b009393940399934398c3839793639193439062938c62038531e396c4039563439431c39393639293539193439063538b62038431e38331c38f02538ec3c38d94038c64038b62838a931389636388634387936386934385335384329383328382c40381c4038004037f03437e01c37d00837c94037b93437a628b78328b79634376934b7762837a62937362836e02936d00837863437901d36c00837732937332836b00837262037562837431c37862037731e37331c36a00837631c37863437793437632837592c37462a37362836900837231437163437033436e31c36f63036e32836d62836a010b6c32836d628b6b32836931c36a32936c31436b01236a634369010b47c42368635af533536331d2e1314181012367c3835f93635e934366629af834136531d2e03149fb04126302936401d18001213e0110e500835df4caf893436364036263417e01035cf4c9fb93436163426204013c010b45c4cb46634360635b43634af23352df3142610419f503528401d17d01213b0110e4008b5b94cb42940305340b5a94cb41940b59c4cb589402cc0412600359f10291c60110e3008b57c4cb3dc4233cc4035f935b3e93431e341aed3352de3142960419ed03528302917c01213a0110e200835e9353389342ec33535d32b2dd3141ec03535c02b1c501317b0121390110e100834694134394035b3353563292dc3141f704135a03535102925f01d17a0121380110e000835932b3583292db3141f203535702b25e01d1c40131790121370110df00833e63533863435531f2da3141ef03534f01f1c30131780121360110de00831ac3833594135692c35562a1e60411c203534e02925a01d1c10111760100dd00835492d30e92c1e303535302b23e01d1c00111750100dc008352c411fac40291c3832794135192c35063634f62a1c233534e3292d931425901c1bf01213401034bf4c33b934348c4134093633a9343336352d862034d31e32f04132403525802917401e13301d34c0110db00834bc3834492c33f62a3396283373353323292d73142c704133103532302925701d1730121320110da00834692d34392c33e62a33862834a33733532b2d63143490371fa03532702b25601d1be0131720121310110d9008348f4434592c34763633d62a33c6282f63413343292d53141f904128c03532602925501d1710121300110d8008346c4c3459343449423439402f33413423352d43141f604134103532c02925401d17001212f0110d7008340f4433fc4233ec4033d63533c6342ee34131731d2d33141ee04132a03528d01d16f01212e0110d600833bc3933ac383399363389343363372d23143300372c80291bd01316e01212d0110d5008337c4033662816c010335f4c33494031762816b010333f44332c4231492c1e50413290351bc02923f01d1bb01116a0100d40082c7c4c331c4033062832803425001c12b01032ff442c7c4232ec411fac402c4c3832d93628c93532c92c32b63632a62a2c86282e83413293292d131432804232502a32102824f01c1ba01212a010327f4c28cc4032694028d62832504024e01c129010324f44323c4232293528792c27f62a2e33411bc3292d031432103421201c1b901212801031ef4c320c4c319934af663415b01031fc4caf363430532815a01031ef4c31dc4c317c40aee634159010319c4131cc3831b93631a6209e60412770352400291c201d1af0111580100d3008319f4c318c40317934157010316f44315c423146209e504131303523f0291bc01d1ae0111560100d200815501031294c31194031064c15401030f62130e6209e303523e02930d01f1ad0111510100d100830cf4430b62030a03523d02930901d1ac0111500100d0008308c4c30794c30663430532814f01030494030364130264030131e2a904123c0359e20291ab01114e0100cf008300c4c2ff6342a804c23904014c0102fe3402fd32814901c1480102fcf442f69352f392c2ee62a2e80352e302923801d1a90111470100ce0082fb9402fa6282f90281460102f8c412f7c3e2f69412f292c2f56362ed62a2ec6282eb04227503523701d1a80111450100cd0082f4f482f394c2f29341440102f1c3d2ea0422e702923601d1a70111430100cc0082f093e2ef93c2ee6412ed6352ec6342e90422e50351a60111420100cb0082e403423301c2eb6292ea6202e931e2a3c382e89412759352e792c2e66362e562a2e40422e202a23201c1a5010275c402e394c2e204023101c1a40102dfc382de9362dd934ad56362e13292e031d2d631c22c0299dd01d2710110ca0082dfc40adc640ad4634adb63429e03522b0299dc01d0c90082de9352dd934ada634ad362a2d262829d0359db01d0c80082d66352dc6212db6202da31e1df0352d901f22a0110c70082d8f442d79422d69402d56292d46202d331e2d231c1de0412d10292d001d2290110c60082cfc4c28464c9f763427004c2260401190102c16412ce6359f26342b36202cd3352cc32929e3142250401a30121180102c9c422c8c402839422ba9359ef9342b292c2a533529d31426f0421a20121170102cbf442cac382c99362c89342c76422bc6411fa64028c6362c66352c56292c46202a73412b033529c3142c304226e03626d0342240281a10121160102c2c4c2bc9342bf640ab96342230401150102c1f442c0c422bf6422be6352b56202ae3412bd3352a131d29b31426c0421a00121140102bcc412bbc382ba9362b96362b86292b76202ad3352b631d29a31426b03622202819f0121130102b56402b46342210401120102b3f442b2c422b19422ac341aa332929931426a04222003419e0121110102b0c4c9e69342a76342af62426604c21c04019d01c19b0102ae9412ad9359e39342ac92c2ab6352aa6252a962029f32a21b0402a801e2a7c412a6c382a59362756362a46292a36202a204226503621a02819a0102a16402a063429f34c21904029ec3829d93629c63627133629b32929a31d1df31c299314264036217028296f4c298c4c28f9349f963421604010c010297c4c28464c9f663427004c21504010b010296f4c295c4c28dc4028364c9ee63426f04c10a01028fc41294c3829393627d6411fa6402926292916202903351c231d27331421402819901210901028ff4c28ec4028d93428c64028b04021302810801028af44289c4228863527f6292876202763411bc31d272314286034212028198012107010285c4c27d93427e640a7c634211040106010284f44283c422829422816291fa628a75329271314210034197012105010280c4c27fc4027e64ca7b63426904c10401027df4c27c64027b62827a04020f02810301027994c27894026704c20e034102010277c4c2769349e563426604c20b040195010276c4c27564027404020a0281940102736402726342713401de31c264040209028270f4426fc4226e94226d94026c63526b62926a62026933526832926731426604126502919d011264008261f44a55c42263935256934245620a3733522c3142160429d403426202a2100281930120ff010261f4ca5fc4ca54c4022604c2150409d30340fe01025ec4024d641244620a3633526032922b3142250409d20341920120fd01025693525f92d25e92c25d62b25c62125b62025a32b23e32923031f22a3141d803425902a1910120fc010258f44257c42256c4025593525492c25363d25263524a62925162023834123f3292293142500421d604024f03424e02a2120281900120fb01024df4424cc4224964224662023b341a3533522f31d22831420d0429d103418f0120fa01024bc4c24ac4024964c21f04c9d00340f9010248c4c24793424664c21e04c9cf0340f8010245c41244c3824394024293624162923a335a3432922731421d04020c0369ce02818e0120f7010240c4c23fc4023893421c04c20b0409cb03418d02818b01023ec4023d93523c92c23b64123a62022e31e21b0401ca03423902a23894123793523692c23563523462022d31e23304223203423102a18a010230c4c22f64c22e34022d33421804c1c903422c93522b92c22a63422962a22833522731421703420902a1c801c226c39225c382249362236372106362226291d862822162122062021f33721e31521d31421c03721b03521a02921901f218013217008216c41215c3821494021393621293421164121064020f6291d662820e62020d34120c31420b03520a02918d01d209008207f4c1da0280f2010208f44207c381fc9412039352009311f392c1f062a1ea3361eb3351e43291e03141d901c1890120f1010206c392059371fa9352009331f792d1f292c1ef62a2043371e632b1e33291df3141d801c1880120f00101fcc4c203c401d701c0ef010202f44201c421fac401f99351f692c1ee62a1e53291de3141d601c1870120ee010200f4c1ff9401fe6281fd3281d501c0ed0101fcc421fbc411fac401f99411f592c1ed62a1ec6281e93421dd3141d401c1860120ec0101f8f481f7c4c1f694c1f59341d301c0eb0101f4c3d1f39421f29401e83421f13351dc3141d201c1850120ea0101f0c421efc401ee6411ed6351ec6341e73421db3141840120e90101ebc401e13281cd01c1ea9361e96291e86201e731e1cc0101e6f4c1e594c1cb01c1830101e4c421e3c401e292c1e13421ca01c1820101e09361df9341de6351dd6291dc6201db31e1c80101dac391d99361d89341d76371d66351d56331d46291d36211d26201d13291d031f1cf3151ce3141cd0371cc0361cb01f1ca01d1c90131c80081c5f4c1be9341c76249a83341930409860341970289c4c4c9a73341c63281a304c1920409850341c5f4c9c3c4c1bdc409a63341a204c9840341bec411c4c381c39361c26361b66321c13361c03341880401bf0361910281bef4c1bd9341bc6341a934c1bb33418704c1ba0401b90341900281b894c1b794019d04c18d0341b694c1b534c1b43341b33281b23141960401b13341b004018c0281af94c1ae9401a962819b04c19504018b0349830281ad9401ac6291ab6201aa32998202814c01e1a99411a89351a792c1a662a1a50341a402a18a01c1a3f441a2c421a19421976421a063519f62918862819e62019d34219c32919b04219a02819994c19894019764c18762819633c195040194028193c41192c3819194019093618f64118e62018d33618c32918b03618a028189c42188c4018794118693518592c18462a18302a18202817df4417cc4217bc4097194218163518062917262896232917f31915b04294502817e01e17df4c97a94c97094015a04094402897994096132994302817cc4117bc4097894096f93616e93496032915903694202817293517a92d17992c17862a17732b16732715c31517602a175028174f44173c42172c4017193517092c16f62a16e62816d32916c04214704016b02a16a02816994c16894016633c14c04094102816794c16664015334014032816504c16403416302816293516192c16062a15f02a15e02815df4c15c64014a03413f01c15bc4115ac3815993615864015763615663415531d14731c15431414c03515303115201d15163415031d14f31514e31414d01d14c01314b00f14a009149c3914863714763514663314562914462114362014231e14101f14001b13f00913bf4413ac42139c4093094213e62913162892032913d31910c0420ff0348ec02813c01e10501c13bf4c93894c92f94011904c10b0400fe0348eb02893794091f3291180400fd0348ea02813ac41139c4093694092e93612d93491e32911704010a0368e902813193513892d13792c13662a13532b12532711a3150f003413402a0fc01c133f44132c42131c4013093512f92c12e62a12d62812c32912b0420ee04012a03412902a1280280fb01c12794c12694011004c0f60348e802812594c12434c12333412232812131410f04c1010400f50340e702812093511f92c11e62a11d03411c02a0f401c11bf4c11a64010d0400f30280e601c119c39118c3811793611663611533710533611432911331d0f031c11231511131411003710f03310e01d10d00910cc4110bc3810a93610964010863610763410634110534010432910331d0ee31c10231410103110001d0ff9350fe92d0fd92c0fc6340fb62a0fa3350f932b0f83150f73140f602b0f50270f401d0f30090f2c390f19360f09340ef6370ee6350ed6330ec6290eb6210ea6200e931e0e801f0e701b0e60090e4c380e29360e19348d86360e531d0d931c8cd01d0ca0080e4c408e06408d76348df6348cc01d0e30110c90080e29350e19348de6348d662a0d56288cb01d0c80080d96290e06210df6200de31e0dd01f0dc01d0c70080dbc380da9360d99340d86290d76200d631e0d531c0ce0350d401d0c60080d36400d26340ce31c0d16340d031d0cf3140ce6350cd6290cc6200cb31e0ca6290c96200c831e0c70280c601e0c1f450c0f440bac420b9c408ae9420c56350c46290af6280a23438913290c331f0893140750430660358500290c201f06e01d04601303701202a01101c0080c1f4d0c0f4c8b894c8ad9428ac9400a13418903290bf31d08831408304d07404106503584f0290be01d03601202901101b0088b794088f3290bd31f0bc31d08731408204106403584e0290bb01f04501303501202801101a0080bac410b9c408b69408ab9360aa9340a033788e32908631408104107303784d0290440130340120270110190080af9350b892d0b792c0b662a0b532b0b43290853140540350b302b06301d0430130330120260110180080b2f450b1f440b0c420afc400ae9350ad92d0ac92c0ab62a0aa6280a93430933410a832b0a73290843140a60430520410a50350a402b0a302906201d0420130320120250110170080a2f4d0a1f440a0c4209f94c09e94209d94009c62909362809b62007a04d06a04105d03584a02904101d03e01102d01001600809a94009962909862109762007904105c03584902909601f03d01102c010015008095f4509494309394109293f09193509092d08f92c08e62a08d04308c04208b03508a02b05b01d03c01102b01001400808993508892d08792c08662a08533408432a07603506802b05901d048011013008083f45082f44081c4208094207f64306e64207e63507d62905462807c62107b62007a34307934107832907731f07631406704205803403b012020010075f4d074f44073c4207294c07194207094006f64d06e64c06d63506c62905262806b62006a34106932904131d06831406704c05703403a01201f010066c41065c39064c3806394006293606164106063705f62105e62005d33705c33505b32905a31f05931405804005703604702803901201e010056f45055c42054c4005394305294105193f05093504f92d04e92c04d62a04c34304b34204a32b04932904831404701c03801201d010046f4d045f44044c4204394c04294204164204063e03f62903e34203d34003c32803b04c03a042039034038028037c41036c39035c3803493603364003263603133703033302f31d02e31502d03602c03402b01c02ac41029c39028c3802793602664002563602433702333302231d02131502004001f03601e02801d01c01c93501b92d01a92c01962a01833401732a01602b015029014011013008012c41011c39010c3800f93600e64000d63600c33700b33500a31d00931400804100703700602900501d0040130030120020110010080000f9 18 5 12 11 1 6
def s55Data : (Nat → Nat × Nat) := fun i => decodeNode 11 23 0x8658010ca40219400a326808649324c6a0217f98d2e88145ca01cb64039640c72c780858a31cb0e6615f40d2bdc98576010ad2c695280429c99852f330a552694224b282c98502634a00c4b3f58d27e31a4f23349e205539d8d2733144e66349c8c5138e4d2700144e06289b865136cca26c98e4c90289912613118c2619984b99309706792d00a257c984a263493cc512618d2488154856289072691b0ca233b1a4660348c06511718a22c62045403489e039120cd220b14c4063486a0550a98a21418e415930822c610424b20498e408934802c50fd0cc1f74983ed9347c2c50f624d1ea49a3d133c798050f24071e4b1a3bd334778660eed8d1dd1983b802876f268ed1881d749a3ad93474ec68e98091d24983a293472b258e480d1c800e39093071cc68e31895c4c9a38533470ac52e124d1c049a37f3286d5280d7a501ae99a355c3867b258ce8cad9c815b3993466e638cd24d198e1c322c40630c68c4a5018899530f34061a638c340d18519430963460f280c18c7982ca0302034600680bf40d17c61e2f60285e326abc24b1780152f00295e1278bb99017749aaed3285d5878b9e4f1733202e36295bcc80b565016a1942d4c385a6c6cb4d8d1698142d1c38592c50b200a162b142c4c40580650ade4d15919a2b0328560650ab8d015599a2ab334552648aa58f15361e2a5640540c68a818a14ee2028ec3850e628a1e4d141e2027fc404f86389ee5013a8142739344df8709b98813718a26ec404db2809af101351942699404d0c4899f1013331a2650284c8c6898cca52fc9aa5a3144b406c95e5012ab2025431c4a8c7894e5012949a251c384a126a940cc52818a250c4049ec789371012501a24892c48988090d8f11f62023d94047b8808ef1011d31a23a63c4738788d98d51998a233c4045e6808bccd11701a22e6204566288ac07915ca022a028454c688a00a51361c22592c44ac6c89588112998a2531444b8808924d511c9622362a446c4088cc511180ea236344458708864d910e2022093443f87087a4d90f314a1e32943c6288780a50f62021d9354392588718d50e31021c31443926a86e4b10db1021b314436c688681010d0202190344332588618a90c18ea183144300108624b10ab1021531442b8808524d10a31a214c3842726c84d88109998a1331442788084b0e108c9b2116294238808418d1084a020f93441f88083a50106c9a20d34041b88083250105b1a20b634414c50828cd1056201ffc403fd8707ef0f0fc4a01f69313e72807cb100f73201ee9353da6507a0cd8f24a01e39343c726878a4d0ef31a1dd9343b86507730e0ed4961da92d3b2c567640acecc9a1d8c383af26c75f100eb31a1d601c3ad26c7564d4eac9a1d56353ab878752500ea3201d46283a926274d8d8e9b1a1d30293a6c6a749880e96201d13343a3280740ca0e831b1cf63439e66a73cc74e798a1cf93439cc54734c74e698a1cd01d39a010737100e63201cc93639726872d880e59949cb31439606c72f100e519a1ca028394c547258a0e49949c931d392628724074e48041c9334390650720cd0e28141c0c4037c6506ec0a0dd81a1b803436f2806d7100da01a1af62035d2806b1900d61981a993c34ec6869d8d4d33101a632a34c63c699900d281a1a40283492686880d0d0ca019e94033926a66e4b0cdb1519b31d33662866c0d0cd4a019700832f28065a500ca99a195028327258649880c919519202a325880646500c7ca018e93431d2806324d0c631a98b629316c4062cca4c598a18bc4030f2806180d0c362018563430b880611900c249b1836203060386040d0c00141803342fe6505fe4d4be01517c6202ee63c5dd884bb00f97601b2ec06c5ce500b8e201706342e18705be4d8b7c9a16f9342da6385b7100b631a16cc382d726c5ad8d0b419a1689402cf280597100b201416493c2c2c685840a0aeca015c9402b788056a500ad49615962a2b2628567100ac49a1586282b187055e4d8ab98a1576402aac68554d00aaca01540282a862a548c50a9009952c382a2628546500a83201503282a0c6853ccd4a799a14f31429d280536500a601414c00829988052d8d0a581a14a01c2958705218d0a398e14793528d2645198d4a319514602528d878515900a2b14145931288c6450ccd4a1994943328286c80508100a081a14101c2832685000709f99a13e32827c6504f64d49d01513a93526ac404d4ca89a98f1350362652804c310097b1a12fc3825d26c4ba4d09749a12c31c2598704ae4d495b1512b6202566544acc789580e92bc40254c684ab0e094c9b12962925206849c0d0934a0124c4024606848c0a09199812193c23ec6847d8808f19511e31e23d280468ca48c814919c3822f25845d8a88bb1411733622e65245cc748b98a11794022d8704564d88a99b11532922a0524564d48a49611462a228654450c748a18a11433422665044f0e08949b1126362252804440d08801411000822125843d8a88798e90f31421f2804365008662010b9402172584298a88518e90a3142158804264d084b141093342138704224d88419490831421128041f0e08349b10663620c63a41a50082c9a10534020b880410cd08218e104640206c6840e500810141020082046684058a48000c900c401fec423f58807e98f8fd3151fa6283f407c7ee1c0fc9361f92683f18a47e3100fc3311f86523f0c507e61c0fb9361f60323ee5007d49a0fa3401f52803e58a07c9a00f99351f12583e18d07c3150f831d1f12803de4d07bca00f60401ec0503d80707b0040f66291eac403d4ca47a98a0f5c401e8c683d30e0794960f292d1e2c563c64d07861c0ef9361df8803b98d07718e0ee9361db26a3b64d076b1a8ed0251db8783b2500763200ec6281d92623ad8d875b1a0eb9361d52683a8cd4751948ea3281d58803a7100740200e80341d00383a0020744a00e79341cec523880747031a0d89341ae65035e4b06b3150d66281ac6283498d06819a0d06301986503318a06498a0c8012190c6831c04063b1a8c6c3818ac52314c746280e8c5640188c683118d061b1a8c193517726a2e8cac5d0158ba33517206a2e4cac5c1948b802b1712582d98a85b4968b502b16b8822d24b05a31b0b462a1686522d0c78590088b2c3816266e2c00dc587a20af63615f8982ba4d0574a10ad94015a66a2b40d456fa20acc421598802b18d45631a0acc391578702ae4d855c9a0abc40154c502abd3054ca00a9f441518842a310053b140a7f4414d88229a4d8534960a663614cc54298ca4530210a6f4c14b28029410052fa20a4c4214926a2900d0526260a3c4c145e9828713050e1c0a0936140c40283d304fe2009f93413fe8827b1084f31009e03513d2982725004e32609c621136c4026c07c4dfa209a62013406a2680744d62609994c132c68264ca04cca0098641130c80260c784c62609763412e680258ca04b7a2094940126c5024c0a049e20892c3e1252822498d8497a409194c1232682470f44849f08f93c11ec8223d8d447b1a08f62911ac40234c7846ca088c92c118c6c2318a84602108c94c11608022cca44518e88ac4011326a21e4d043b1088662010c63c21807c437a208594210b2802158a442b1008531e10a6382140a44280e885c4c108c6a20ccd441994883f441038702064d840c9a081642102c6a2058a440b10081042103898203d103fe2107f6420fec6a1fccd43fe2087ec380fd26c1f98d83f31487e6200fc63a1f99003eb1a07df440f98841f25083e62607b6240f72821ea4d43d49607a6350f4c4a1e98803d00f07ac410f38701e64d83cb148796200f20841e59003c31a07834c0f18701de4d83bb1b0773290ee63a1dcc503be26076c4c0ebe981d31303a61c0739360e6c521cd8803999a873f4c0e58801ca4d0393200720400e5e881c710838b1a8716200e20681c7130387a206fc420df2841bd8a437e2606ec400dcc981bbd3036b2006d6280da0801b6530364a006cc4c0d78981a99003502006a6400d2c681a4d0034fa2068c420d12841a25003431a8686290d0c401a0cd4341948683140d00821a00a4340040689350ce05419fd303319486592d0c92581918ac323108646200c86561900a8327a2063c420c788018e4d431c9606363d0c6c6a18d880318210630340c605418fd1031621062c4c0c388018593030e260609340c0c981831042fe1c05f9400bf26c17d8a42fe2605ec400bd8801764d42ec9605d6410bac401740a82eca085c9350b92581718d42e31005c0420b80681700a82e62605b64c0b668016ccd02dc9a85a92c0b4c681698a82d19a85a3140b58721670e02cc9b0596370b2c521658842cb100593370b262a164c502c81b8590350b205216407c2c8098590080b38821630e02c4a00589360b12681619042c3200586290b0c40160d042c18a0580350b00521600202c7a2056c380ad8721564dc2a99b855c400a9e8814f10829fa60529400a4c50148ca029621051c410a388014650428fa4050c4c0a12981424d02861e84f94209f28013ccd427e2104ec4009cc821398d42731a04ec4009b26c1318a42631004c31e099e9812e53025e2104ac40095258128d082549b049934092c6a1258a424b1004931e0938721224d82449a048637090c6a1218cc24314848621090c40120ca42418f8483150906281200dc2401b04801f09003a12004c2400404862408e65011bd3022e1c044936088c6c110cd82219a044036089e9810e4d021b1a04333408608010c0d021ca6042940085298104d302099a041328082628104cd02002004094c07f2800fe5001f31483e62007c6520fa5041ec9a83d92c07ac540f40d01e81503df440798840f25081e31a83c629078c400f0d081e19483c0420780500f25301dca003b64c0766780ec1001d81403bc410758700ea5001d49b03a641074c400e8cd81d19483a0360740500eb1081ce2003994107326a0e64b01cb1503902a0720500e58d41c31483831907003c0e3d301be20835c4006b25a0d24b01a31503432b0680540d00a01a7a2033c420678800ce4d419c9603362a066c500ccca41982103302a0660500ce530194a003294c062c800c41301881a03102806326a0c24b01831503002a0600500c3d3017b2002fc4105d8700ba4d81732002e63605cc680b8c741718a02e03105c03a0b98d01698e82d31505a6280b40741680982d00f05a0120b70e41631b82c635058c660b18a41631082c62005863c0b007c1600d82c009058c520acc641580f02bf4c0558820a31001449682792c04ec5409ccac13815027f4404d88409b1001349a82692c04cc540998a01319482604204c0680980a81301402694c04b280096530121a6024334048650090c501249a82392c046c5408c0d011815023f4c044c8008b0e410e1c021936042c6c084cdc1099482131d04262a084c501081b82103304203a08402410e20820c3804126c0819001031b020634040682080d001019482031d0406280800c41000e82093503f25a07e4b00fb1a01f62a03e66a07ccac0f98a81f31403e05607c09c0f80e81f00903f87207a4d80f49a01e63703cc6a0798cc0f31481e62103cc40078c780f00f81e01b03c012078c740ee2001c01103726a06a4d00d31081962003263c06407c0c80e819c3803126c0624d00c31481862003063c060c700c00e81864002ec6805d8d00b18e81631402cc6a0558a40ab1001531e02ac520518800a18f01402802803c0518d409b1481331f02603e04fd34097a601231d02403a048c7c0898e81101f0238820431000849680f92c01ec5403ccac0799480f02b01fe8a03bd100762100ec4001d26a03a4b40749600e62a01cc50038d0c0719580e32901c0860380d40701580e02901de9a037d1006e2100d94c01b28403650006b1480d62001b2800318a40631080c62001803e033d1405ca180b94101727e02e4d405c9680b92c016c5402c10c0582100b03501605602e4d40549680a92c014c54028cd00519500af45013e8802710804ca1009643012c6a0258a404b10809620012686024d040499480931f012628027d34047a2008c42011298022508044a000864d010c980218d404314808620010682020ca40418a00804c01188201f0e403e1c00794000f26c01d90403b1b80762100ec4001ccdc0399a80732900e63e01cc500382000703600fe8a01b1080362000694300d28201a4fc0349a80692d00d2580198a8031a180634200c656018ca40318a00601c00de9a017d1002e2100594c00b28401590802b1f00562900a684014d000299400504c00a0840140d002814005c410098720130e00249b004640008c6c010cdc0219980431d00862a0100d80201a00401c00988200f0e401e1c003936006c8000d8d80199b80333300663a00cc540182000303600605000c07001c9a80292d0052580098a80119a00232a0040560080a4010088020080058820070e400e1c001936002c800058d80099b80133500263a004c5000820801037002052004074008098010120020220040200087c800 i
def s55Tags := dagTraceTags s55Mask 40 (dagTagBases s55StockWords 0x200802008010040100420882208828c2308c2305054150541c0300c0300300c0300c00802008020040100401003c0f03c0f 0x48a44221102452291088820110884410080402010100804422800000000070380c02000f0783c1e000c0703c1e0000000001 40) 9 s55Data
def s55States := dagTrace s55Mask s55StockWords 9 s55Data
def s55Move0Map (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17c5ab494e307b5cc5a909398a320820 5 i.val)
def s55Move0Inverse (i : Fin 25) : Fin 25 := Fin.ofNat 25 (unpack 0x17c5ab494e307b5cc5a909398a320820 5 i.val)
def s55MoveCert : List (((List (List (Nat × Nat) × List (Nat × Nat))) × (Fin 25 → Fin 25) × (Fin 25 → Fin 25))) := [([([(0x739ce7, 0), (0x842108, 1)], [(0x1084210, 1)])], s55Move0Map, s55Move0Inverse)]
def s55Moves := dagMoves s55MoveCert
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Autos : DagMovesOK s55Mask s55Goal 25 s55Moves := dagMovesOfCheck (by decide +kernel)
def s55Check := dagCheckNode s55Mask s55Goal s55Chart (dagKnownCloses s55Goal s55Cuts) 1629 s55States s55Moves s55Links s55Sample s55Tags
def s55RootAt (token : Nat) : Bool :=
  let s := rootState s55StockWords 9 token
  !dagAllowedRoot s55Witnesses s.2.1 || dagLocal s55Mask s55Goal s55Chart (dagKnownCloses s55Goal s55Cuts) s ||
  dagRef 1629 s55States s55Moves s55Links 0 token s
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55RootBlock0 : treeBlock 0 64 s55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55RootBlock64 : treeBlock 64 64 s55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55RootBlock128 : treeBlock 128 64 s55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55RootBlock192 : treeBlock 192 64 s55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55RootBlock256 : treeBlock 256 64 s55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55RootBlock320 : treeBlock 320 64 s55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55RootBlock384 : treeBlock 384 64 s55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55RootBlock448 : treeBlock 448 64 s55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55RootBlock512 : treeBlock 512 64 s55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55RootBlock576 : treeBlock 576 64 s55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55RootBlock640 : treeBlock 640 64 s55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55RootBlock704 : treeBlock 704 64 s55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55RootBlock768 : treeBlock 768 64 s55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55RootBlock832 : treeBlock 832 64 s55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55RootBlock896 : treeBlock 896 64 s55RootAt = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55RootBlock960 : treeBlock 960 64 s55RootAt = true := by decide +kernel
theorem s55Roots : dagCheckRoots s55Mask s55Goal s55Chart (dagKnownCloses s55Goal s55Cuts) s55Witnesses (dagRef 1629 s55States s55Moves s55Links 0) s55StockWords 9 = true := (@treeBlock_merge 0 512 512 s55RootAt (@treeBlock_merge 0 256 256 s55RootAt (@treeBlock_merge 0 128 128 s55RootAt (@treeBlock_merge 0 64 64 s55RootAt s55RootBlock0 s55RootBlock64) (@treeBlock_merge 128 64 64 s55RootAt s55RootBlock128 s55RootBlock192)) (@treeBlock_merge 256 128 128 s55RootAt (@treeBlock_merge 256 64 64 s55RootAt s55RootBlock256 s55RootBlock320) (@treeBlock_merge 384 64 64 s55RootAt s55RootBlock384 s55RootBlock448))) (@treeBlock_merge 512 256 256 s55RootAt (@treeBlock_merge 512 128 128 s55RootAt (@treeBlock_merge 512 64 64 s55RootAt s55RootBlock512 s55RootBlock576) (@treeBlock_merge 640 64 64 s55RootAt s55RootBlock640 s55RootBlock704)) (@treeBlock_merge 768 128 128 s55RootAt (@treeBlock_merge 768 64 64 s55RootAt s55RootBlock768 s55RootBlock832) (@treeBlock_merge 896 64 64 s55RootAt s55RootBlock896 s55RootBlock960))))
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block0 : treeBlock 0 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block16 : treeBlock 16 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block32 : treeBlock 32 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block48 : treeBlock 48 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block64 : treeBlock 64 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block80 : treeBlock 80 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block96 : treeBlock 96 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block112 : treeBlock 112 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block128 : treeBlock 128 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block144 : treeBlock 144 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block160 : treeBlock 160 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block176 : treeBlock 176 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block192 : treeBlock 192 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block208 : treeBlock 208 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block224 : treeBlock 224 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block240 : treeBlock 240 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block256 : treeBlock 256 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block272 : treeBlock 272 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block288 : treeBlock 288 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block304 : treeBlock 304 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block320 : treeBlock 320 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block336 : treeBlock 336 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block352 : treeBlock 352 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block368 : treeBlock 368 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block384 : treeBlock 384 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block400 : treeBlock 400 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block416 : treeBlock 416 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block432 : treeBlock 432 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block448 : treeBlock 448 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block464 : treeBlock 464 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block480 : treeBlock 480 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block496 : treeBlock 496 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block512 : treeBlock 512 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block528 : treeBlock 528 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block544 : treeBlock 544 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block560 : treeBlock 560 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block576 : treeBlock 576 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block592 : treeBlock 592 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block608 : treeBlock 608 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block624 : treeBlock 624 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block640 : treeBlock 640 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block656 : treeBlock 656 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block672 : treeBlock 672 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block688 : treeBlock 688 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block704 : treeBlock 704 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block720 : treeBlock 720 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block736 : treeBlock 736 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block752 : treeBlock 752 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block768 : treeBlock 768 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block784 : treeBlock 784 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block800 : treeBlock 800 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block816 : treeBlock 816 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block832 : treeBlock 832 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block848 : treeBlock 848 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block864 : treeBlock 864 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block880 : treeBlock 880 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block896 : treeBlock 896 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block912 : treeBlock 912 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block928 : treeBlock 928 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block944 : treeBlock 944 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block960 : treeBlock 960 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block976 : treeBlock 976 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block992 : treeBlock 992 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block1008 : treeBlock 1008 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block1024 : treeBlock 1024 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block1040 : treeBlock 1040 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block1056 : treeBlock 1056 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block1072 : treeBlock 1072 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block1088 : treeBlock 1088 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block1104 : treeBlock 1104 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block1120 : treeBlock 1120 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block1136 : treeBlock 1136 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block1152 : treeBlock 1152 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block1168 : treeBlock 1168 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block1184 : treeBlock 1184 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block1200 : treeBlock 1200 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block1216 : treeBlock 1216 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block1232 : treeBlock 1232 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block1248 : treeBlock 1248 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block1264 : treeBlock 1264 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block1280 : treeBlock 1280 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block1296 : treeBlock 1296 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block1312 : treeBlock 1312 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block1328 : treeBlock 1328 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block1344 : treeBlock 1344 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block1360 : treeBlock 1360 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block1376 : treeBlock 1376 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block1392 : treeBlock 1392 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block1408 : treeBlock 1408 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block1424 : treeBlock 1424 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block1440 : treeBlock 1440 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block1456 : treeBlock 1456 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block1472 : treeBlock 1472 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block1488 : treeBlock 1488 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block1504 : treeBlock 1504 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block1520 : treeBlock 1520 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block1536 : treeBlock 1536 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block1552 : treeBlock 1552 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block1568 : treeBlock 1568 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block1584 : treeBlock 1584 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block1600 : treeBlock 1600 16 s55Check = true := by decide +kernel
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Block1616 : treeBlock 1616 13 s55Check = true := by decide +kernel
theorem s55Blocks : treeBlock 0 1629 s55Check = true := (@treeBlock_merge 0 816 813 s55Check (@treeBlock_merge 0 400 416 s55Check (@treeBlock_merge 0 192 208 s55Check (@treeBlock_merge 0 96 96 s55Check (@treeBlock_merge 0 48 48 s55Check (@treeBlock_merge 0 16 32 s55Check s55Block0 (@treeBlock_merge 16 16 16 s55Check s55Block16 s55Block32)) (@treeBlock_merge 48 16 32 s55Check s55Block48 (@treeBlock_merge 64 16 16 s55Check s55Block64 s55Block80))) (@treeBlock_merge 96 48 48 s55Check (@treeBlock_merge 96 16 32 s55Check s55Block96 (@treeBlock_merge 112 16 16 s55Check s55Block112 s55Block128)) (@treeBlock_merge 144 16 32 s55Check s55Block144 (@treeBlock_merge 160 16 16 s55Check s55Block160 s55Block176)))) (@treeBlock_merge 192 96 112 s55Check (@treeBlock_merge 192 48 48 s55Check (@treeBlock_merge 192 16 32 s55Check s55Block192 (@treeBlock_merge 208 16 16 s55Check s55Block208 s55Block224)) (@treeBlock_merge 240 16 32 s55Check s55Block240 (@treeBlock_merge 256 16 16 s55Check s55Block256 s55Block272))) (@treeBlock_merge 288 48 64 s55Check (@treeBlock_merge 288 16 32 s55Check s55Block288 (@treeBlock_merge 304 16 16 s55Check s55Block304 s55Block320)) (@treeBlock_merge 336 32 32 s55Check (@treeBlock_merge 336 16 16 s55Check s55Block336 s55Block352) (@treeBlock_merge 368 16 16 s55Check s55Block368 s55Block384))))) (@treeBlock_merge 400 208 208 s55Check (@treeBlock_merge 400 96 112 s55Check (@treeBlock_merge 400 48 48 s55Check (@treeBlock_merge 400 16 32 s55Check s55Block400 (@treeBlock_merge 416 16 16 s55Check s55Block416 s55Block432)) (@treeBlock_merge 448 16 32 s55Check s55Block448 (@treeBlock_merge 464 16 16 s55Check s55Block464 s55Block480))) (@treeBlock_merge 496 48 64 s55Check (@treeBlock_merge 496 16 32 s55Check s55Block496 (@treeBlock_merge 512 16 16 s55Check s55Block512 s55Block528)) (@treeBlock_merge 544 32 32 s55Check (@treeBlock_merge 544 16 16 s55Check s55Block544 s55Block560) (@treeBlock_merge 576 16 16 s55Check s55Block576 s55Block592)))) (@treeBlock_merge 608 96 112 s55Check (@treeBlock_merge 608 48 48 s55Check (@treeBlock_merge 608 16 32 s55Check s55Block608 (@treeBlock_merge 624 16 16 s55Check s55Block624 s55Block640)) (@treeBlock_merge 656 16 32 s55Check s55Block656 (@treeBlock_merge 672 16 16 s55Check s55Block672 s55Block688))) (@treeBlock_merge 704 48 64 s55Check (@treeBlock_merge 704 16 32 s55Check s55Block704 (@treeBlock_merge 720 16 16 s55Check s55Block720 s55Block736)) (@treeBlock_merge 752 32 32 s55Check (@treeBlock_merge 752 16 16 s55Check s55Block752 s55Block768) (@treeBlock_merge 784 16 16 s55Check s55Block784 s55Block800)))))) (@treeBlock_merge 816 400 413 s55Check (@treeBlock_merge 816 192 208 s55Check (@treeBlock_merge 816 96 96 s55Check (@treeBlock_merge 816 48 48 s55Check (@treeBlock_merge 816 16 32 s55Check s55Block816 (@treeBlock_merge 832 16 16 s55Check s55Block832 s55Block848)) (@treeBlock_merge 864 16 32 s55Check s55Block864 (@treeBlock_merge 880 16 16 s55Check s55Block880 s55Block896))) (@treeBlock_merge 912 48 48 s55Check (@treeBlock_merge 912 16 32 s55Check s55Block912 (@treeBlock_merge 928 16 16 s55Check s55Block928 s55Block944)) (@treeBlock_merge 960 16 32 s55Check s55Block960 (@treeBlock_merge 976 16 16 s55Check s55Block976 s55Block992)))) (@treeBlock_merge 1008 96 112 s55Check (@treeBlock_merge 1008 48 48 s55Check (@treeBlock_merge 1008 16 32 s55Check s55Block1008 (@treeBlock_merge 1024 16 16 s55Check s55Block1024 s55Block1040)) (@treeBlock_merge 1056 16 32 s55Check s55Block1056 (@treeBlock_merge 1072 16 16 s55Check s55Block1072 s55Block1088))) (@treeBlock_merge 1104 48 64 s55Check (@treeBlock_merge 1104 16 32 s55Check s55Block1104 (@treeBlock_merge 1120 16 16 s55Check s55Block1120 s55Block1136)) (@treeBlock_merge 1152 32 32 s55Check (@treeBlock_merge 1152 16 16 s55Check s55Block1152 s55Block1168) (@treeBlock_merge 1184 16 16 s55Check s55Block1184 s55Block1200))))) (@treeBlock_merge 1216 208 205 s55Check (@treeBlock_merge 1216 96 112 s55Check (@treeBlock_merge 1216 48 48 s55Check (@treeBlock_merge 1216 16 32 s55Check s55Block1216 (@treeBlock_merge 1232 16 16 s55Check s55Block1232 s55Block1248)) (@treeBlock_merge 1264 16 32 s55Check s55Block1264 (@treeBlock_merge 1280 16 16 s55Check s55Block1280 s55Block1296))) (@treeBlock_merge 1312 48 64 s55Check (@treeBlock_merge 1312 16 32 s55Check s55Block1312 (@treeBlock_merge 1328 16 16 s55Check s55Block1328 s55Block1344)) (@treeBlock_merge 1360 32 32 s55Check (@treeBlock_merge 1360 16 16 s55Check s55Block1360 s55Block1376) (@treeBlock_merge 1392 16 16 s55Check s55Block1392 s55Block1408)))) (@treeBlock_merge 1424 96 109 s55Check (@treeBlock_merge 1424 48 48 s55Check (@treeBlock_merge 1424 16 32 s55Check s55Block1424 (@treeBlock_merge 1440 16 16 s55Check s55Block1440 s55Block1456)) (@treeBlock_merge 1472 16 32 s55Check s55Block1472 (@treeBlock_merge 1488 16 16 s55Check s55Block1488 s55Block1504))) (@treeBlock_merge 1520 48 61 s55Check (@treeBlock_merge 1520 16 32 s55Check s55Block1520 (@treeBlock_merge 1536 16 16 s55Check s55Block1536 s55Block1552)) (@treeBlock_merge 1568 32 29 s55Check (@treeBlock_merge 1568 16 16 s55Check s55Block1568 s55Block1584) (@treeBlock_merge 1600 16 13 s55Check s55Block1600 s55Block1616)))))))
theorem s55Known : Known s55Cuts := (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (extendKnown (show Known [] from fun _ h => False.elim (List.not_mem_nil h)) s31Stock) s42Stock) s35Stock) s40Stock) s45Stock) s44Stock) s43Stock) s47Stock) s54Stock) s52Stock) s51Stock)
set_option maxRecDepth 100000 in
set_option maxHeartbeats 0 in
theorem s55Stock : Lower s55Mask s55StockWords s55Goal 10 := by
  apply lowerDag _ _ _ _ s55Autos _ _ _ s55Known _ s55Roots s55Blocks
  · unfold Masked; decide +kernel
  · unfold Masked; decide +kernel
  · unfold properWord; decide +kernel
  · exact chartOfCheck (by decide +kernel)
  · exact stockMaskedOfCheck (by decide +kernel)
  · unfold s55StockWords; decide +kernel
  · decide +kernel
  · simp only [s55Cuts, List.mem_cons, List.not_mem_nil, or_false]
    intro b h
    rcases h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel
end PEqualNP.Outside.L_meta_61059

open PEqualNP.Outside.L_meta_61059 in
theorem PEqualNP.Outside.L_meta_61059 : ¬ (∃ C : PEqualNP.CircuitLowerBounds.Circuit, PEqualNP.MetaComplexity.FanInTwo C ∧ C.size ≤ 9 ∧ PEqualNP.Represents.Represents (fun u v : Fin 5 => (3311709 : ℕ).testBit (5 * u.val + v.val)) C) := by
  let raw : List (BitVec (5 * 5)) := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210]
  let target : BitVec (5 * 5) := 0x32885d
  let stock : List Nat := [0x1f, 0x3e0, 0x7c00, 0xf8000, 0x1f00000, 0x108421, 0x210842, 0x421084, 0x842108, 0x1084210]
  have checked : Lower (fullMask (5 * 5)) (stock) target.toNat 10 :=
    hcsLowerEq (by decide +kernel) (by decide +kernel) (by decide +kernel) s55Stock
  have root := promiseLowerStock (raw := raw.map BitVec.toNat) (by decide +kernel) checked
  refine promiseLower raw target _ ?_ ?_ root (by decide +kernel)
  · decide +kernel
  · decide +kernel
